/*
 * Independent LRAT proof checker (plain unit propagation over the hint list, no solver code).
 *
 * Usage: lrat_check <cnf_file> <lrat_file>
 *
 * Reads a DIMACS CNF file (clauses indexed 1..M in order) and an ASCII LRAT proof file.
 * Supports:
 *   - Clause deletion lines: <id> d <cid1> <cid2> ... 0
 *   - RUP clause addition lines: <cid> <l1> ... <lk> 0 <h1> ... <hr> 0
 *   - RAT clause addition lines: <cid> <p> <l2> ... <lk> 0 <rup_hints> -<rid1> <sub_hints> ... 0
 *   - Empty clause derivation: <cid> 0 <h1> ... <hr> 0
 *
 * Exits 0 iff every step is valid and the empty clause is derived.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int *lits;
    int len;
    int active;
} Clause;

static Clause *db = NULL;
static int64_t db_cap = 0;
static int64_t max_cid = 0;
static int nvars = 0;

/* Assignment table indexed by lit + max_var; value 1 = true, 0 = unassigned. */
static unsigned char *val = NULL;
static int val_max_var = 0;
static int *trail = NULL;
static int trail_len = 0;
static int trail_cap = 0;

static void die(const char *msg, int64_t line_no) {
    if (line_no > 0)
        fprintf(stderr, "LRAT CHECK FAILED (line %lld): %s\n", (long long)line_no, msg);
    else
        fprintf(stderr, "LRAT CHECK FAILED: %s\n", msg);
    exit(1);
}

static void ensure_var(int v) {
    if (v <= 0) die("non-positive variable index", 0);
    if (v <= val_max_var) return;
    int new_max = val_max_var ? val_max_var * 2 : 1024;
    while (new_max < v) new_max *= 2;
    unsigned char *nval = (unsigned char *)calloc((size_t)(2 * new_max + 3), 1);
    if (!nval) die("out of memory (val)", 0);
    if (val) {
        for (int i = -val_max_var; i <= val_max_var; i++) {
            nval[i + new_max] = val[i + val_max_var];
        }
        free(val);
    }
    val = nval;
    val_max_var = new_max;
}

static inline unsigned char is_true(int lit) {
    return val[lit + val_max_var];
}

static inline unsigned char is_false(int lit) {
    return val[-lit + val_max_var];
}

static void assign_true(int lit) {
    int av = lit > 0 ? lit : -lit;
    ensure_var(av);
    if (is_true(lit)) return;
    if (trail_len == trail_cap) {
        trail_cap = trail_cap ? trail_cap * 2 : 1024;
        trail = (int *)realloc(trail, (size_t)trail_cap * sizeof(int));
        if (!trail) die("out of memory (trail)", 0);
    }
    val[lit + val_max_var] = 1;
    trail[trail_len++] = lit;
}

static void undo_to(int mark) {
    while (trail_len > mark) {
        int lit = trail[--trail_len];
        val[lit + val_max_var] = 0;
    }
}

static void ensure_db(int64_t cid) {
    if (cid < db_cap) return;
    int64_t new_cap = db_cap ? db_cap * 2 : 4096;
    while (new_cap <= cid) new_cap *= 2;
    Clause *ndb = (Clause *)realloc(db, (size_t)new_cap * sizeof(Clause));
    if (!ndb) die("out of memory (db)", 0);
    memset(ndb + db_cap, 0, (size_t)(new_cap - db_cap) * sizeof(Clause));
    db = ndb;
    db_cap = new_cap;
}

static void add_clause(int64_t cid, const int *lits, int len, int64_t line_no) {
    if (cid <= 0) die("non-positive clause id", line_no);
    ensure_db(cid);
    if (db[cid].active || db[cid].lits != NULL) die("duplicate clause id", line_no);
    int *copy = NULL;
    if (len > 0) {
        copy = (int *)malloc((size_t)len * sizeof(int));
        if (!copy) die("out of memory (clause)", line_no);
        memcpy(copy, lits, (size_t)len * sizeof(int));
    }
    db[cid].lits = copy;
    db[cid].len = len;
    db[cid].active = 1;
    if (cid > max_cid) max_cid = cid;
}

static void del_clause(int64_t cid, int64_t line_no) {
    if (cid <= 0 || cid >= db_cap || !db[cid].active) {
        die("deleting inactive or unknown clause id", line_no);
    }
    free(db[cid].lits);
    db[cid].lits = NULL;
    db[cid].len = 0;
    db[cid].active = 0;
}

/* Parse DIMACS CNF file. */
static int64_t load_cnf(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) die("cannot open CNF file", 0);

    int expected_vars = 0;
    int64_t expected_clauses = 0;
    int saw_header = 0;

    int *buf = NULL;
    int buf_len = 0, buf_cap = 0;
    int64_t cid = 0;

    int ch;
    while ((ch = fgetc(f)) != EOF) {
        if (isspace(ch)) continue;
        if (ch == 'c') {
            while ((ch = fgetc(f)) != EOF && ch != '\n') {}
            continue;
        }
        if (ch == 'p') {
            char fmt[16];
            if (fscanf(f, "%15s %d %lld", fmt, &expected_vars, (long long *)&expected_clauses) != 3 ||
                strcmp(fmt, "cnf") != 0) {
                die("malformed DIMACS header", 0);
            }
            if (expected_vars > 0) ensure_var(expected_vars);
            nvars = expected_vars;
            saw_header = 1;
            continue;
        }
        ungetc(ch, f);
        int lit;
        if (fscanf(f, "%d", &lit) != 1) die("malformed literal in CNF", 0);
        if (lit == 0) {
            cid++;
            add_clause(cid, buf, buf_len, 0);
            buf_len = 0;
        } else {
            int av = lit > 0 ? lit : -lit;
            if (saw_header && av > expected_vars) die("CNF variable exceeds header bound", 0);
            ensure_var(av);
            if (av > nvars) nvars = av;
            if (buf_len == buf_cap) {
                buf_cap = buf_cap ? buf_cap * 2 : 64;
                buf = (int *)realloc(buf, (size_t)buf_cap * sizeof(int));
                if (!buf) die("out of memory (cnf buf)", 0);
            }
            buf[buf_len++] = lit;
        }
    }
    if (buf_len != 0) die("unterminated clause at end of CNF", 0);
    if (!saw_header) die("missing DIMACS p cnf header", 0);
    if (cid != expected_clauses) die("CNF clause count mismatch with header", 0);
    free(buf);
    fclose(f);
    return cid;
}

/*
 * Run unit propagation over a sequence of positive hint clause IDs.
 * Returns 1 if a conflict clause (all literals false) is reached at the last hint, 0 otherwise.
 * Fails immediately if any hint is inactive, already satisfied, or has >= 2 unassigned literals.
 */
static int check_rup_hints(const int64_t *hints, int nhints, int64_t line_no) {
    for (int i = 0; i < nhints; i++) {
        int64_t hid = hints[i];
        if (hid <= 0 || hid >= db_cap || !db[hid].active) {
            die("hint refers to inactive or non-existent clause", line_no);
        }
        const Clause *cl = &db[hid];
        int unassigned = 0;
        int unit_lit = 0;
        for (int j = 0; j < cl->len; j++) {
            int u = cl->lits[j];
            if (is_true(u)) {
                die("hint clause is already satisfied", line_no);
            }
            if (!is_false(u)) {
                if (unassigned == 0) {
                    unit_lit = u;
                    unassigned = 1;
                } else if (u != unit_lit) {
                    die("hint clause is not unit (multiple unassigned literals)", line_no);
                }
            }
        }
        if (unassigned == 0) {
            /* Conflict reached. */
            if (i != nhints - 1) {
                die("extra hints after conflict in RUP chain", line_no);
            }
            return 1;
        }
        assign_true(unit_lit);
    }
    return 0;
}

/* Read one non-comment, non-empty line of LRAT proof. */
static char *read_line(FILE *f, size_t *cap_out) {
    size_t cap = *cap_out ? *cap_out : 1024;
    char *line = (char *)malloc(cap);
    if (!line) die("out of memory (line)", 0);
    size_t len = 0;
    int ch;
    while ((ch = fgetc(f)) != EOF) {
        if (len + 2 >= cap) {
            cap *= 2;
            line = (char *)realloc(line, cap);
            if (!line) die("out of memory (line grow)", 0);
        }
        line[len++] = (char)ch;
        if (ch == '\n') break;
    }
    if (len == 0 && ch == EOF) {
        free(line);
        return NULL;
    }
    line[len] = '\0';
    *cap_out = cap;
    return line;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <cnf_file> <lrat_file>\n", argv[0]);
        return 2;
    }

    int64_t orig_clauses = load_cnf(argv[1]);

    FILE *pf = fopen(argv[2], "r");
    if (!pf) die("cannot open LRAT proof file", 0);

    int *cl_buf = NULL;
    int cl_cap = 0;
    int64_t *hint_buf = NULL;
    int hint_cap = 0;
    unsigned char *rat_seen = NULL;
    int64_t rat_seen_cap = 0;

    int derived_empty = 0;
    int64_t line_no = 0;
    int64_t add_steps = 0, del_steps = 0;
    size_t lcap = 1024;
    char *line;

    while ((line = read_line(pf, &lcap)) != NULL) {
        line_no++;
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') {
            free(line);
            continue;
        }
        if (derived_empty) {
            /* Allow trailing deletions or comments? Better: ignore only comments/blank lines. */
            /* Actually CaDiCaL stops immediately after empty clause; fail on unexpected tokens. */
            die("unexpected proof line after empty clause derivation", line_no);
        }

        char *endp = NULL;
        int64_t cid = strtoll(p, &endp, 10);
        if (endp == p || cid <= 0) die("expected positive clause id at start of line", line_no);
        p = endp;
        while (*p && isspace((unsigned char)*p)) p++;

        if (*p == 'd') {
            /* Deletion line: <id> d <del1> <del2> ... 0 */
            p++;
            int saw_zero = 0;
            while (1) {
                while (*p && isspace((unsigned char)*p)) p++;
                if (*p == '\0') break;
                int64_t did = strtoll(p, &endp, 10);
                if (endp == p) die("malformed clause id in deletion line", line_no);
                p = endp;
                if (did == 0) {
                    saw_zero = 1;
                    break;
                }
                del_clause(did, line_no);
            }
            if (!saw_zero) die("deletion line missing terminating 0", line_no);
            del_steps++;
            free(line);
            continue;
        }

        /* Addition line: <cid> <l1> ... <lk> 0 <h1> ... <hr> 0 */
        if (cid <= max_cid) die("addition clause id must increase strictly", line_no);
        int cl_len = 0;
        int saw_cl_zero = 0;
        while (1) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '\0') break;
            int64_t v = strtoll(p, &endp, 10);
            if (endp == p) die("malformed literal in addition line", line_no);
            p = endp;
            if (v == 0) {
                saw_cl_zero = 1;
                break;
            }
            int lit = (int)v;
            int av = lit > 0 ? lit : -lit;
            ensure_var(av);
            if (cl_len == cl_cap) {
                cl_cap = cl_cap ? cl_cap * 2 : 64;
                cl_buf = (int *)realloc(cl_buf, (size_t)cl_cap * sizeof(int));
                if (!cl_buf) die("out of memory (cl_buf)", line_no);
            }
            cl_buf[cl_len++] = lit;
        }
        if (!saw_cl_zero) die("addition line missing 0 after clause literals", line_no);

        int hint_len = 0;
        int saw_hint_zero = 0;
        while (1) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '\0') break;
            int64_t h = strtoll(p, &endp, 10);
            if (endp == p) die("malformed hint in addition line", line_no);
            p = endp;
            if (h == 0) {
                saw_hint_zero = 1;
                break;
            }
            if (hint_len == hint_cap) {
                hint_cap = hint_cap ? hint_cap * 2 : 64;
                hint_buf = (int64_t *)realloc(hint_buf, (size_t)hint_cap * sizeof(int64_t));
                if (!hint_buf) die("out of memory (hint_buf)", line_no);
            }
            hint_buf[hint_len++] = h;
        }
        if (!saw_hint_zero) die("addition line missing 0 after hints", line_no);
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p != '\0') die("trailing garbage after hint terminator", line_no);

        /* Verify addition by RUP / RAT. */
        int base_mark = trail_len;
        int taut = 0;
        for (int i = 0; i < cl_len; i++) {
            int l = cl_buf[i];
            if (is_true(l)) {
                taut = 1;
                break;
            }
            assign_true(-l);
        }
        if (taut) {
            undo_to(base_mark);
            die("tautological clause in proof", line_no);
        }

        /* Find first negative hint (separating RUP prefix from RAT resolution blocks). */
        int first_neg = 0;
        while (first_neg < hint_len && hint_buf[first_neg] > 0) first_neg++;

        int conflict = check_rup_hints(hint_buf, first_neg, line_no);
        if (first_neg == hint_len) {
            if (!conflict) die("RUP check did not reach conflict", line_no);
        } else {
            if (conflict) die("RAT hints given after RUP already reached conflict", line_no);
            if (cl_len == 0) die("RAT hints given for empty clause", line_no);
            int pivot = cl_buf[0];

            if (max_cid + 1 > rat_seen_cap) {
                rat_seen_cap = max_cid + 1024;
                rat_seen = (unsigned char *)realloc(rat_seen, (size_t)rat_seen_cap);
                if (!rat_seen) die("out of memory (rat_seen)", line_no);
            }
            memset(rat_seen, 0, (size_t)(max_cid + 1));

            int pos = first_neg;
            while (pos < hint_len) {
                if (hint_buf[pos] >= 0) die("expected negative RAT clause id", line_no);
                int64_t rid = -hint_buf[pos++];
                if (rid <= 0 || rid >= db_cap || !db[rid].active) {
                    die("RAT target clause is inactive or non-existent", line_no);
                }
                int sub_start = pos;
                while (pos < hint_len && hint_buf[pos] > 0) pos++;
                int sub_len = pos - sub_start;

                /* Verify -pivot is in db[rid]. */
                const Clause *rcl = &db[rid];
                int has_neg_pivot = 0;
                int sub_mark = trail_len;
                int already_blocked = 0;
                for (int j = 0; j < rcl->len; j++) {
                    int u = rcl->lits[j];
                    if (u == -pivot) {
                        has_neg_pivot = 1;
                    } else if (is_true(u)) {
                        already_blocked = 1;
                    } else if (!is_false(u)) {
                        assign_true(-u);
                    }
                }
                if (!has_neg_pivot) die("RAT target clause does not contain negated pivot", line_no);
                if (already_blocked) {
                    if (sub_len != 0) die("sub-hints given for already-blocked RAT clause", line_no);
                } else {
                    if (!check_rup_hints(hint_buf + sub_start, sub_len, line_no)) {
                        die("RAT sub-chain did not reach conflict", line_no);
                    }
                }
                undo_to(sub_mark);
                rat_seen[rid] = 1;
            }

            /* Check completeness: every active clause containing -pivot must be covered. */
            for (int64_t id = 1; id <= max_cid; id++) {
                if (!db[id].active || rat_seen[id]) continue;
                const Clause *dcl = &db[id];
                int has_np = 0;
                int blocked = 0;
                for (int j = 0; j < dcl->len; j++) {
                    if (dcl->lits[j] == -pivot) has_np = 1;
                    else if (is_true(dcl->lits[j])) blocked = 1;
                }
                if (has_np && !blocked) {
                    die("active clause containing negated pivot missing from RAT hints", line_no);
                }
            }
        }

        undo_to(base_mark);
        add_steps++;
        if (cl_len == 0) {
            derived_empty = 1;
        } else {
            add_clause(cid, cl_buf, cl_len, line_no);
        }
        free(line);
    }

    fclose(pf);
    if (!derived_empty) die("proof ended without deriving the empty clause", line_no);

    printf("VERIFIED LRAT: cnf_clauses=%lld adds=%lld dels=%lld\n",
           (long long)orig_clauses, (long long)add_steps, (long long)del_steps);

    for (int64_t i = 1; i <= max_cid; i++) free(db[i].lits);
    free(db);
    free(val);
    free(trail);
    free(cl_buf);
    free(hint_buf);
    free(rat_seen);
    return 0;
}
