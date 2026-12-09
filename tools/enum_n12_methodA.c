/*
 * Method A: Exact enumeration of all edge-maximal graphs G on n = 12 vertices
 * with Delta(G) <= 8, via their complements H = K_12 - G (edge-minimal with
 * delta(H) >= 3, i.e., S = {v : deg_H(v) >= 4} is an independent set in H).
 *
 * Partition V(H) = R u S where R = {v : deg_H(v) = 3}, |S| = s in {0..5},
 * |R| = r = 12 - s.
 * Step 1: Enumerate all non-isomorphic graphs H_R on r vertices with
 *         3 - s <= deg_{H_R}(u) <= 3 and E_B = 3r - 2|E(H_R)| >= 4s.
 * Step 2: For each H_R, assign each u in R a subset of S of size b_u = 3 - deg_{H_R}(u)
 *         such that every w in S gets degree >= 4.
 * Step 3: Canonicalize each 12-vertex graph H and deduplicate in a hash table.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>

#define MAXN 12

/* ---------- Canonical form for n <= 12 simple graphs ---------- */
/* Stored as 64-bit integer: bits 0..(n*(n-1)/2 - 1) for upper triangle (i < j).
 * For n = 12, n*(n-1)/2 = 66 bits, so we use two uint64_t (hi, lo). */
typedef struct {
    uint64_t lo;
    uint64_t hi;
} Key128;

static inline bool key_eq(Key128 a, Key128 b) {
    return a.lo == b.lo && a.hi == b.hi;
}
static inline bool key_lt(Key128 a, Key128 b) {
    return (a.hi != b.hi) ? (a.hi < b.hi) : (a.lo < b.lo);
}
static inline uint64_t key_hash(Key128 k) {
    uint64_t x = k.lo ^ (k.hi * 0x9e3779b97f4a7c15ULL);
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

static Key128 encode_perm(int n, const uint16_t adj[MAXN], const int perm[MAXN]) {
    Key128 k = {0, 0};
    int bit = 0;
    for (int i = 0; i < n; i++) {
        uint16_t row = adj[perm[i]];
        for (int j = i + 1; j < n; j++) {
            if ((row >> perm[j]) & 1) {
                if (bit < 64) k.lo |= (1ULL << bit);
                else k.hi |= (1ULL << (bit - 64));
            }
            bit++;
        }
    }
    return k;
}

static void refine_colors(int n, const uint16_t adj[MAXN], int col[MAXN]) {
    uint64_t sig[MAXN];
    int order[MAXN];
    for (int iter = 0; iter < n; iter++) {
        int maxc = 0;
        for (int i = 0; i < n; i++) if (col[i] > maxc) maxc = col[i];
        if (maxc == n - 1) return;
        for (int i = 0; i < n; i++) {
            /* count neighbor colors: n <= 12, maxc < 12, 4 bits per color = 48 bits */
            uint64_t cnt = 0;
            uint16_t nb = adj[i];
            while (nb) {
                int j = __builtin_ctz(nb);
                nb &= nb - 1;
                cnt += (1ULL << (4 * col[j]));
            }
            sig[i] = ((uint64_t)col[i] << 48) | cnt;
            order[i] = i;
        }
        /* insertion sort order by sig */
        for (int i = 1; i < n; i++) {
            int key_v = order[i];
            uint64_t key_s = sig[key_v];
            int j = i - 1;
            while (j >= 0 && sig[order[j]] > key_s) {
                order[j + 1] = order[j];
                j--;
            }
            order[j + 1] = key_v;
        }
        int newc = 0;
        col[order[0]] = 0;
        for (int i = 1; i < n; i++) {
            if (sig[order[i]] != sig[order[i - 1]]) newc++;
            col[order[i]] = newc;
        }
        if (newc == maxc) return;
    }
}

static void canon_rec(int n, const uint16_t adj[MAXN], const int col[MAXN],
                      Key128 *best, bool *has_best) {
    int cnt[MAXN] = {0};
    int cells[MAXN][MAXN];
    int maxc = 0;
    for (int i = 0; i < n; i++) {
        int c = col[i];
        cells[c][cnt[c]++] = i;
        if (c > maxc) maxc = c;
    }
    /* Find smallest non-singleton cell */
    int pick_c = -1;
    int pick_sz = MAXN + 1;
    for (int c = 0; c <= maxc; c++) {
        if (cnt[c] > 1 && cnt[c] < pick_sz) {
            pick_sz = cnt[c];
            pick_c = c;
        }
    }
    if (pick_c == -1) {
        int perm[MAXN];
        for (int c = 0; c < n; c++) perm[c] = cells[c][0];
        Key128 k = encode_perm(n, adj, perm);
        if (!(*has_best) || key_lt(k, *best)) {
            *best = k;
            *has_best = true;
        }
        return;
    }
    for (int idx = 0; idx < cnt[pick_c]; idx++) {
        int v = cells[pick_c][idx];
        int nc[MAXN];
        for (int i = 0; i < n; i++) {
            if (col[i] < pick_c) nc[i] = col[i];
            else if (col[i] > pick_c) nc[i] = col[i] + 1;
            else nc[i] = (i == v) ? pick_c : (pick_c + 1);
        }
        refine_colors(n, adj, nc);
        canon_rec(n, adj, nc, best, has_best);
    }
}

static Key128 canonical_key(int n, const uint16_t adj[MAXN]) {
    int col[MAXN];
    for (int i = 0; i < n; i++) col[i] = __builtin_popcount(adj[i]);
    /* Normalize initial colors to 0..k */
    int map[MAXN + 1];
    memset(map, -1, sizeof(map));
    int nc = 0;
    for (int d = 0; d <= n; d++) {
        for (int i = 0; i < n; i++) {
            if (col[i] == d) {
                if (map[d] == -1) map[d] = nc++;
            }
        }
    }
    for (int i = 0; i < n; i++) col[i] = map[col[i]];
    refine_colors(n, adj, col);
    Key128 best = {0, 0};
    bool has_best = false;
    canon_rec(n, adj, col, &best, &has_best);
    return best;
}

/* ---------- Open-addressing hash set for Key128 ---------- */
typedef struct {
    Key128 *keys;
    uint8_t *used;
    size_t cap;
    size_t size;
} KeySet;

static void ks_init(KeySet *ks, size_t init_cap) {
    ks->cap = init_cap;
    ks->size = 0;
    ks->keys = (Key128 *)calloc(init_cap, sizeof(Key128));
    ks->used = (uint8_t *)calloc(init_cap, sizeof(uint8_t));
}
static void ks_free(KeySet *ks) {
    free(ks->keys);
    free(ks->used);
}
static void ks_grow(KeySet *ks) {
    size_t ncap = ks->cap * 2;
    Key128 *nkeys = (Key128 *)calloc(ncap, sizeof(Key128));
    uint8_t *nused = (uint8_t *)calloc(ncap, sizeof(uint8_t));
    size_t mask = ncap - 1;
    for (size_t i = 0; i < ks->cap; i++) {
        if (ks->used[i]) {
            size_t pos = key_hash(ks->keys[i]) & mask;
            while (nused[pos]) pos = (pos + 1) & mask;
            nused[pos] = 1;
            nkeys[pos] = ks->keys[i];
        }
    }
    free(ks->keys);
    free(ks->used);
    ks->keys = nkeys;
    ks->used = nused;
    ks->cap = ncap;
}
static bool ks_insert(KeySet *ks, Key128 k) {
    if ((ks->size + 1) * 10 >= ks->cap * 7) ks_grow(ks);
    size_t mask = ks->cap - 1;
    size_t pos = key_hash(k) & mask;
    while (ks->used[pos]) {
        if (key_eq(ks->keys[pos], k)) return false;
        pos = (pos + 1) & mask;
    }
    ks->used[pos] = 1;
    ks->keys[pos] = k;
    ks->size++;
    return true;
}

/* ---------- Step 1: Enumerate all non-isomorphic H_R on r vertices ---------- */
typedef struct {
    uint16_t adj[MAXN];
} Graph;

typedef struct {
    Graph *arr;
    size_t len;
    size_t cap;
} GraphList;

static void gl_init(GraphList *gl) {
    gl->len = 0;
    gl->cap = 1024;
    gl->arr = (Graph *)malloc(gl->cap * sizeof(Graph));
}
static void gl_push(GraphList *gl, const uint16_t adj[MAXN]) {
    if (gl->len == gl->cap) {
        gl->cap *= 2;
        gl->arr = (Graph *)realloc(gl->arr, gl->cap * sizeof(Graph));
    }
    memcpy(gl->arr[gl->len].adj, adj, sizeof(uint16_t) * MAXN);
    gl->len++;
}
static void gl_free(GraphList *gl) {
    free(gl->arr);
}

static int g_r;
static int g_target[MAXN];
static uint16_t g_adj[MAXN];
static int g_curdeg[MAXN];
static KeySet g_hr_set;
static GraphList g_hr_list;

/* Choose `need` neighbors of vertex u from candidates > u with prefix symmetry breaking. */
static void choose_nbrs(int u, int v, int need, const int equiv_prev[MAXN]) {
    if (need == 0) {
        /* Advance to u + 1 */
        int nu = u + 1;
        while (nu < g_r && g_curdeg[nu] == g_target[nu]) nu++;
        if (nu == g_r) {
            Key128 k = canonical_key(g_r, g_adj);
            if (ks_insert(&g_hr_set, k)) {
                gl_push(&g_hr_list, g_adj);
            }
            return;
        }
        /* Feasibility check: remaining vertices must be able to fill remaining degrees */
        int rem_sum = 0;
        for (int i = nu; i < g_r; i++) {
            int rem_i = g_target[i] - g_curdeg[i];
            if (rem_i < 0) return;
            rem_sum += rem_i;
        }
        if (rem_sum & 1) return;
        int need_nu = g_target[nu] - g_curdeg[nu];
        int avail = 0;
        for (int i = nu + 1; i < g_r; i++) if (g_curdeg[i] < g_target[i]) avail++;
        if (need_nu > avail) return;

        /* Precompute equivalence classes among vertices > nu:
         * w1 and w2 are equivalent iff g_target[w1]==g_target[w2] and g_adj[w1]==g_adj[w2]. */
        int ep[MAXN];
        for (int i = nu + 1; i < g_r; i++) {
            ep[i] = -1;
            for (int j = i - 1; j > nu; j--) {
                if (g_target[j] == g_target[i] && g_adj[j] == g_adj[i]) {
                    ep[i] = j;
                    break;
                }
            }
        }
        choose_nbrs(nu, nu + 1, need_nu, ep);
        return;
    }
    if (v >= g_r) return;
    /* Count remaining available candidates from v..g_r-1 */
    int avail = 0;
    for (int i = v; i < g_r; i++) if (g_curdeg[i] < g_target[i]) avail++;
    if (avail < need) return;

    /* Option 1: pick v if valid and respects prefix rule */
    if (g_curdeg[v] < g_target[v]) {
        bool ok = true;
        if (equiv_prev[v] != -1) {
            /* Only pick v if equiv_prev[v] was picked in this row */
            if (!((g_adj[u] >> equiv_prev[v]) & 1)) ok = false;
        }
        if (ok) {
            g_adj[u] |= (1U << v);
            g_adj[v] |= (1U << u);
            g_curdeg[u]++;
            g_curdeg[v]++;
            choose_nbrs(u, v + 1, need - 1, equiv_prev);
            g_adj[u] &= ~(1U << v);
            g_adj[v] &= ~(1U << u);
            g_curdeg[u]--;
            g_curdeg[v]--;
        }
    }
    /* Option 2: skip v */
    choose_nbrs(u, v + 1, need, equiv_prev);
}

static void enum_hr_for_s(int s, GraphList *out) {
    int r = 12 - s;
    g_r = r;
    ks_init(&g_hr_set, 1 << 14);
    gl_init(&g_hr_list);

    /* Iterate over all valid degree counts (n3, n2, n1, n0) summing to r */
    int dmin = (3 - s > 0) ? (3 - s) : 0;
    for (int n3 = 0; n3 <= r; n3++) {
        for (int n2 = 0; n2 <= r - n3; n2++) {
            for (int n1 = 0; n1 <= r - n3 - n2; n1++) {
                int n0 = r - n3 - n2 - n1;
                if (dmin > 0 && n0 > 0) continue;
                if (dmin > 1 && n1 > 0) continue;
                if (dmin > 2 && n2 > 0) continue;
                int sum_hr = 3 * n3 + 2 * n2 + n1;
                if (sum_hr & 1) continue;
                int eb = 3 * r - sum_hr;
                if (eb < 4 * s) continue;
                if (s > 0 && (r - n3) < 4) continue;
                /* Also check max possible degree of any w in S:
                 * each w in S can connect to at most (r - n3) vertices in R,
                 * and sum of min(b_u, s) = sum b_u = eb >= 4*s. */
                int idx = 0;
                for (int i = 0; i < n3; i++) g_target[idx++] = 3;
                for (int i = 0; i < n2; i++) g_target[idx++] = 2;
                for (int i = 0; i < n1; i++) g_target[idx++] = 1;
                for (int i = 0; i < n0; i++) g_target[idx++] = 0;

                memset(g_adj, 0, sizeof(g_adj));
                memset(g_curdeg, 0, sizeof(g_curdeg));
                if (sum_hr == 0) {
                    Key128 k = canonical_key(r, g_adj);
                    if (ks_insert(&g_hr_set, k)) gl_push(&g_hr_list, g_adj);
                } else {
                    int ep[MAXN];
                    ep[1] = -1;
                    for (int i = 2; i < r; i++) {
                        ep[i] = (g_target[i] == g_target[i - 1]) ? (i - 1) : -1;
                    }
                    choose_nbrs(0, 1, g_target[0], ep);
                }
            }
        }
    }
    ks_free(&g_hr_set);
    *out = g_hr_list;
}

/* ---------- Step 2: Assign bipartite edges B between R and S ---------- */
static int g_s;
static int g_b[MAXN];      /* b[u] = 3 - deg_{H_R}(u) for u in 0..r-1 */
static int g_brem[MAXN];   /* suffix sum of b[u] from u..r-1 */
static int g_sdeg[5];
static uint16_t g_hadj[MAXN];
static KeySet g_all_H;
static FILE *g_out_fp = NULL;

/* Precomputed subsets of {0..s-1} of each size k in 0..3 */
static int g_subs[6][4][16];
static int g_nsub[6][4];

static void init_subsets(void) {
    for (int s = 0; s <= 5; s++) {
        for (int k = 0; k <= 3; k++) g_nsub[s][k] = 0;
        for (int mask = 0; mask < (1 << s); mask++) {
            int k = __builtin_popcount(mask);
            if (k <= 3) g_subs[s][k][g_nsub[s][k]++] = mask;
        }
    }
}

/* Order R vertices with b_u > 0 first for tighter branching */
static int g_rorder[MAXN];
static int g_rpos_cnt;

static void assign_B(int idx, int used_s_max) {
    if (idx == g_rpos_cnt) {
        for (int w = 0; w < g_s; w++) if (g_sdeg[w] < 4) return;
        Key128 k = canonical_key(12, g_hadj);
        if (ks_insert(&g_all_H, k)) {
            if (g_out_fp) {
                /* Write complement edges H as hex or pairs */
                fprintf(g_out_fp, "%d", g_s);
                for (int i = 0; i < 12; i++) {
                    for (int j = i + 1; j < 12; j++) {
                        if ((g_hadj[i] >> j) & 1) fprintf(g_out_fp, " %d-%d", i, j);
                    }
                }
                fprintf(g_out_fp, "\n");
            }
        }
        return;
    }
    int rem_verts = g_rpos_cnt - idx;
    /* Lower bound check: each w in S needs max(0, 4 - g_sdeg[w]) more edges,
     * and can get at most 1 edge from each remaining vertex in R_pos! */
    int need_tot = 0;
    for (int w = 0; w < g_s; w++) {
        int nd = 4 - g_sdeg[w];
        if (nd > 0) {
            if (nd > rem_verts) return;
            need_tot += nd;
        }
    }
    if (need_tot > g_brem[idx]) return;

    int u = g_rorder[idx];
    int k = g_b[u];
    int nsub = g_nsub[g_s][k];
    int r = 12 - g_s;
    for (int si = 0; si < nsub; si++) {
        int mask = g_subs[g_s][k][si];
        /* Symmetry breaking on unused S vertices:
         * any newly introduced S vertices must be a prefix starting at used_s_max */
        int new_used = used_s_max;
        bool sym_ok = true;
        for (int w = used_s_max; w < g_s; w++) {
            if ((mask >> w) & 1) {
                if (w != new_used) { sym_ok = false; break; }
                new_used++;
            }
        }
        if (!sym_ok) continue;

        /* Apply mask */
        for (int w = 0; w < g_s; w++) {
            if ((mask >> w) & 1) {
                g_hadj[u] |= (1U << (r + w));
                g_hadj[r + w] |= (1U << u);
                g_sdeg[w]++;
            }
        }
        assign_B(idx + 1, new_used);
        /* Undo mask */
        for (int w = 0; w < g_s; w++) {
            if ((mask >> w) & 1) {
                g_hadj[u] &= ~(1U << (r + w));
                g_hadj[r + w] &= ~(1U << u);
                g_sdeg[w]--;
            }
        }
    }
}

int main(int argc, char **argv) {
    init_subsets();
    if (argc > 1) {
        g_out_fp = fopen(argv[1], "w");
        if (!g_out_fp) { perror("fopen"); return 1; }
    }
    size_t total_all = 0;
    for (int s = 0; s <= 5; s++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        GraphList hrs;
        enum_hr_for_s(s, &hrs);
        g_s = s;
        ks_init(&g_all_H, 1 << 16);
        int r = 12 - s;
        for (size_t gi = 0; gi < hrs.len; gi++) {
            memset(g_hadj, 0, sizeof(g_hadj));
            for (int i = 0; i < r; i++) g_hadj[i] = hrs.arr[gi].adj[i];
            g_rpos_cnt = 0;
            for (int i = 0; i < r; i++) {
                g_b[i] = 3 - __builtin_popcount(g_hadj[i]);
                if (g_b[i] > 0) g_rorder[g_rpos_cnt++] = i;
            }
            /* Sort g_rorder by descending g_b[u] */
            for (int i = 1; i < g_rpos_cnt; i++) {
                int v = g_rorder[i];
                int j = i - 1;
                while (j >= 0 && g_b[g_rorder[j]] < g_b[v]) {
                    g_rorder[j + 1] = g_rorder[j];
                    j--;
                }
                g_rorder[j + 1] = v;
            }
            g_brem[g_rpos_cnt] = 0;
            for (int i = g_rpos_cnt - 1; i >= 0; i--) {
                g_brem[i] = g_brem[i + 1] + g_b[g_rorder[i]];
            }
            memset(g_sdeg, 0, sizeof(g_sdeg));
            assign_B(0, 0);
        }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("s=%d (r=%2d): H_R count = %7zu, edge-minimal H count = %7zu (%.2fs)\n",
               s, r, hrs.len, g_all_H.size, dt);
        fflush(stdout);
        total_all += g_all_H.size;
        gl_free(&hrs);
        ks_free(&g_all_H);
    }
    printf("TOTAL edge-maximal (n=12, Delta<=8) graphs: %zu (94 regular + %zu non-regular)\n",
           total_all, total_all - 94);
    if (g_out_fp) fclose(g_out_fp);
    return 0;
}
