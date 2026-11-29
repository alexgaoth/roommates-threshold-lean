/*
 * Independent witness profile checker (shares no code with kg.py).
 *
 * Model (Fanelli & Moscardelli, ECAI 2025, Section 2):
 *   - Finite simple graph G = (V, E), V = {0, ..., n-1}.
 *   - Agent i strictly ranks its deg(i) neighbours 1..deg(i); being single has rank deg(i)+1.
 *   - Edge {i, j} k-blocks matching mu iff mu(i) != j,
 *     rank_i(j) + k <= rank_i(mu(i)) and rank_j(i) + k <= rank_j(mu(j)).
 *
 * Verifies that a stored profile is a valid strict profile on G and that EVERY matching of G
 * (by exhaustive recursive backtracking) has at least one k-blocking edge.
 *
 * Usage:
 *   check_witness <file>
 *
 * File format (one or more records, separated by blank lines or one per block):
 *   GRAPH n=<N> k=<K> edges=<u1-v1,u2-v2,...>
 *   LISTS 0:<j1 j2 ...>; 1:<...>; ...; <N-1>:<...>
 *
 * Lines starting with '#' are comments.
 * Exits 0 iff EVERY record in <file> is valid and has 0 k-stable matchings.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 32

static int N, K;
static int adj[MAXN][MAXN];
static int deg[MAXN];
static int nbr[MAXN][MAXN];
static int rk[MAXN][MAXN];
static int mu[MAXN];
static uint64_t total_matchings = 0;
static int found_stable = 0;
static int stable_mu[MAXN];

static int is_k_stable_current(void) {
    for (int i = 0; i < N; i++) {
        int mi = mu[i];
        int r_i_mi = rk[i][mi];
        for (int t = 0; t < deg[i]; t++) {
            int j = nbr[i][t];
            if (j <= i) continue;
            if (mi == j) continue;
            if (rk[i][j] + K <= r_i_mi && rk[j][i] + K <= rk[j][mu[j]]) {
                return 0; /* blocked by {i, j} */
            }
        }
    }
    return 1;
}

static void dfs_matchings(int idx) {
    if (found_stable) return;
    while (idx < N && mu[idx] != -1) idx++;
    if (idx == N) {
        total_matchings++;
        if (is_k_stable_current()) {
            found_stable = 1;
            memcpy(stable_mu, mu, (size_t)N * sizeof(int));
        }
        return;
    }
    /* Option 1: idx remains single. */
    mu[idx] = idx;
    dfs_matchings(idx + 1);
    if (found_stable) {
        mu[idx] = -1;
        return;
    }
    /* Option 2: pair idx with an unmatched neighbour j > idx. */
    for (int t = 0; t < deg[idx]; t++) {
        int j = nbr[idx][t];
        if (j > idx && mu[j] == -1) {
            mu[idx] = j;
            mu[j] = idx;
            dfs_matchings(idx + 1);
            mu[j] = -1;
            if (found_stable) {
                mu[idx] = -1;
                return;
            }
        }
    }
    mu[idx] = -1;
}

static void fail_rec(int rec_no, const char *msg) {
    fprintf(stderr, "WITNESS CHECK FAILED (record %d): %s\n", rec_no, msg);
    exit(1);
}

static void parse_and_check_record(int rec_no, const char *gline, const char *lline) {
    memset(adj, 0, sizeof(adj));
    memset(deg, 0, sizeof(deg));
    memset(rk, 0, sizeof(rk));

    const char *pn = strstr(gline, "n=");
    const char *pk = strstr(gline, "k=");
    const char *pe = strstr(gline, "edges=");
    if (!pn || !pk || !pe) fail_rec(rec_no, "malformed GRAPH line (need n= k= edges=)");

    N = atoi(pn + 2);
    K = atoi(pk + 2);
    if (N <= 0 || N > MAXN) fail_rec(rec_no, "invalid N");
    if (K <= 0) fail_rec(rec_no, "invalid K");

    /* Parse edges=<u-v,u-v,...> */
    const char *p = pe + 6;
    while (*p && !isspace((unsigned char)*p)) {
        if (*p == ',') { p++; continue; }
        char *e1 = NULL, *e2 = NULL;
        long u = strtol(p, &e1, 10);
        if (e1 == p || *e1 != '-') fail_rec(rec_no, "malformed edge (expected u-v)");
        long v = strtol(e1 + 1, &e2, 10);
        if (e2 == e1 + 1) fail_rec(rec_no, "malformed edge second vertex");
        if (u < 0 || u >= N || v < 0 || v >= N || u == v) {
            fail_rec(rec_no, "edge endpoint out of range or self-loop");
        }
        if (adj[u][v]) fail_rec(rec_no, "duplicate edge");
        adj[u][v] = adj[v][u] = 1;
        nbr[u][deg[u]++] = (int)v;
        nbr[v][deg[v]++] = (int)u;
        p = e2;
        if (*p == ',') p++;
    }

    /* Parse LISTS 0:...; 1:...; ... */
    const char *pl = strstr(lline, "LISTS");
    if (!pl) fail_rec(rec_no, "missing LISTS line");
    p = pl + 5;

    int seen_agent[MAXN];
    memset(seen_agent, 0, sizeof(seen_agent));

    while (*p) {
        while (*p && (isspace((unsigned char)*p) || *p == ';')) p++;
        if (*p == '\0') break;
        char *ec = NULL;
        long ag = strtol(p, &ec, 10);
        if (ec == p || *ec != ':') fail_rec(rec_no, "malformed agent header in LISTS");
        if (ag < 0 || ag >= N) fail_rec(rec_no, "agent id out of range in LISTS");
        if (seen_agent[ag]) fail_rec(rec_no, "duplicate agent in LISTS");
        seen_agent[ag] = 1;
        p = ec + 1;

        int seen_nb[MAXN];
        memset(seen_nb, 0, sizeof(seen_nb));
        int pos = 0;
        while (*p && *p != ';' && *p != '\n' && *p != '\r') {
            while (*p && (*p == ' ' || *p == '\t')) p++;
            if (*p == '\0' || *p == ';' || *p == '\n' || *p == '\r') break;
            char *en = NULL;
            long nb = strtol(p, &en, 10);
            if (en == p) fail_rec(rec_no, "malformed neighbour entry in LISTS");
            if (nb < 0 || nb >= N) fail_rec(rec_no, "neighbour id out of range");
            if (!adj[ag][nb]) fail_rec(rec_no, "non-neighbour listed in preference list");
            if (seen_nb[nb]) fail_rec(rec_no, "duplicate neighbour in preference list");
            seen_nb[nb] = 1;
            pos++;
            rk[ag][nb] = pos;
            p = en;
        }
        if (pos != deg[ag]) fail_rec(rec_no, "preference list length != degree");
        rk[ag][ag] = deg[ag] + 1;
    }

    for (int i = 0; i < N; i++) {
        if (!seen_agent[i]) fail_rec(rec_no, "missing agent in LISTS");
    }

    /* Exhaustive enumeration of all matchings. */
    for (int i = 0; i < N; i++) mu[i] = -1;
    total_matchings = 0;
    found_stable = 0;
    dfs_matchings(0);

    if (found_stable) {
        fprintf(stderr, "WITNESS CHECK FAILED (record %d): found %d-stable matching:", rec_no, K);
        for (int i = 0; i < N; i++) fprintf(stderr, " %d->%d", i, stable_mu[i]);
        fprintf(stderr, "\n");
        exit(1);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <witness_file>\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "r");
    if (!f) {
        fprintf(stderr, "Cannot open witness file: %s\n", argv[1]);
        return 2;
    }

    char line[65536];
    char gline[65536];
    int have_g = 0;
    int records = 0;
    uint64_t sum_matchings = 0;

    while (fgets(line, sizeof(line), f)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == '#') continue;
        if (strncmp(p, "GRAPH", 5) == 0) {
            if (have_g) fail_rec(records + 1, "GRAPH line without matching LISTS line");
            strcpy(gline, p);
            have_g = 1;
        } else if (strncmp(p, "LISTS", 5) == 0) {
            if (!have_g) fail_rec(records + 1, "LISTS line without preceding GRAPH line");
            records++;
            parse_and_check_record(records, gline, p);
            sum_matchings += total_matchings;
            have_g = 0;
        } else {
            fail_rec(records + 1, "unrecognized line prefix (expected GRAPH or LISTS)");
        }
    }
    if (have_g) fail_rec(records + 1, "trailing GRAPH line without LISTS");
    if (records == 0) {
        fprintf(stderr, "WITNESS CHECK FAILED: no records found\n");
        return 1;
    }
    fclose(f);
    printf("VERIFIED WITNESSES: records=%d total_matchings_checked=%llu\n",
           records, (unsigned long long)sum_matchings);
    return 0;
}
