/*
 * Method B (independent cross-check of Method A):
 * Enumerate all edge-minimal graphs H on n = 12 vertices with delta(H) >= 3
 * in the OPPOSITE order from Method A:
 *   1. Iterate over all sorted degree sequences (d_0 >= d_1 >= ... >= d_{s-1} >= 4)
 *      on the independent set S = {0, ..., s-1} (s in {0..5}) with
 *      sum(d_i) <= 3*(12 - s) and (3*(12 - s) - sum(d_i)) even.
 *   2. Fill the bipartite edges B from S = {0..s-1} to R = {s..11} first
 *      (each vertex in R receives degree <= 3), using prefix symmetry breaking
 *      on equivalent vertices in R.
 *   3. Fill the remaining edges inside R so every vertex in R reaches degree 3,
 *      with prefix symmetry breaking on equivalent vertices in R.
 *   4. Canonicalize H using an independent WL + backtracking canonicalizer and
 *      compare exact canonical sets against Method A.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdbool.h>
#include <time.h>

#define MAXN 12

typedef struct {
    uint64_t lo;
    uint64_t hi;
} Key128;

static inline bool key_eq(Key128 a, Key128 b) { return a.lo == b.lo && a.hi == b.hi; }
static inline bool key_lt(Key128 a, Key128 b) {
    return (a.hi != b.hi) ? (a.hi < b.hi) : (a.lo < b.lo);
}
static inline uint64_t key_hash(Key128 k) {
    uint64_t x = (k.lo * 0xbf58476d1ce4e5b9ULL) ^ (k.hi * 0x94d049bb133111ebULL);
    x ^= x >> 31;
    x *= 0x369dea0f31a53f85ULL;
    x ^= x >> 27;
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

static void refine(int n, const uint16_t adj[MAXN], int col[MAXN]) {
    uint64_t sig[MAXN];
    int ord[MAXN];
    for (int it = 0; it < n; it++) {
        int maxc = 0;
        for (int i = 0; i < n; i++) if (col[i] > maxc) maxc = col[i];
        if (maxc == n - 1) return;
        for (int i = 0; i < n; i++) {
            uint64_t cnt = 0;
            uint16_t nb = adj[i];
            while (nb) {
                int j = __builtin_ctz(nb);
                nb &= nb - 1;
                cnt += (1ULL << (4 * col[j]));
            }
            sig[i] = ((uint64_t)col[i] << 48) | cnt;
            ord[i] = i;
        }
        for (int i = 1; i < n; i++) {
            int kv = ord[i];
            uint64_t ks = sig[kv];
            int j = i - 1;
            while (j >= 0 && sig[ord[j]] > ks) { ord[j + 1] = ord[j]; j--; }
            ord[j + 1] = kv;
        }
        int nc = 0;
        col[ord[0]] = 0;
        for (int i = 1; i < n; i++) {
            if (sig[ord[i]] != sig[ord[i - 1]]) nc++;
            col[ord[i]] = nc;
        }
        if (nc == maxc) return;
    }
}

static void canon_dfs(int n, const uint16_t adj[MAXN], const int col[MAXN],
                      Key128 *best, bool *has_best) {
    int cnt[MAXN] = {0}, cells[MAXN][MAXN], maxc = 0;
    for (int i = 0; i < n; i++) {
        int c = col[i];
        cells[c][cnt[c]++] = i;
        if (c > maxc) maxc = c;
    }
    int pc = -1, psz = MAXN + 1;
    for (int c = 0; c <= maxc; c++) {
        if (cnt[c] > 1 && cnt[c] < psz) { psz = cnt[c]; pc = c; }
    }
    if (pc == -1) {
        int perm[MAXN];
        for (int c = 0; c < n; c++) perm[c] = cells[c][0];
        Key128 k = encode_perm(n, adj, perm);
        if (!(*has_best) || key_lt(k, *best)) { *best = k; *has_best = true; }
        return;
    }
    for (int i = 0; i < cnt[pc]; i++) {
        int v = cells[pc][i];
        int nc[MAXN];
        for (int u = 0; u < n; u++) {
            if (col[u] < pc) nc[u] = col[u];
            else if (col[u] > pc) nc[u] = col[u] + 1;
            else nc[u] = (u == v) ? pc : (pc + 1);
        }
        refine(n, adj, nc);
        canon_dfs(n, adj, nc, best, has_best);
    }
}

static Key128 canonical_key(int n, const uint16_t adj[MAXN]) {
    int col[MAXN], map[MAXN + 1];
    memset(map, -1, sizeof(map));
    for (int i = 0; i < n; i++) col[i] = __builtin_popcount(adj[i]);
    int nc = 0;
    for (int d = 0; d <= n; d++)
        for (int i = 0; i < n; i++)
            if (col[i] == d && map[d] == -1) map[d] = nc++;
    for (int i = 0; i < n; i++) col[i] = map[col[i]];
    refine(n, adj, col);
    Key128 best = {0, 0};
    bool hb = false;
    canon_dfs(n, adj, col, &best, &hb);
    return best;
}

typedef struct {
    Key128 *keys;
    uint8_t *used;
    size_t cap, size;
} KeySet;

static void ks_init(KeySet *ks, size_t cap) {
    ks->cap = cap; ks->size = 0;
    ks->keys = (Key128 *)calloc(cap, sizeof(Key128));
    ks->used = (uint8_t *)calloc(cap, sizeof(uint8_t));
}
static void ks_free(KeySet *ks) { free(ks->keys); free(ks->used); }
static void ks_grow(KeySet *ks) {
    size_t nc = ks->cap * 2;
    Key128 *nk = (Key128 *)calloc(nc, sizeof(Key128));
    uint8_t *nu = (uint8_t *)calloc(nc, sizeof(uint8_t));
    size_t mask = nc - 1;
    for (size_t i = 0; i < ks->cap; i++) {
        if (ks->used[i]) {
            size_t p = key_hash(ks->keys[i]) & mask;
            while (nu[p]) p = (p + 1) & mask;
            nu[p] = 1; nk[p] = ks->keys[i];
        }
    }
    free(ks->keys); free(ks->used);
    ks->keys = nk; ks->used = nu; ks->cap = nc;
}
static bool ks_insert(KeySet *ks, Key128 k) {
    if ((ks->size + 1) * 10 >= ks->cap * 7) ks_grow(ks);
    size_t mask = ks->cap - 1;
    size_t p = key_hash(k) & mask;
    while (ks->used[p]) {
        if (key_eq(ks->keys[p], k)) return false;
        p = (p + 1) & mask;
    }
    ks->used[p] = 1; ks->keys[p] = k; ks->size++;
    return true;
}
static bool ks_contains(const KeySet *ks, Key128 k) {
    size_t mask = ks->cap - 1;
    size_t p = key_hash(k) & mask;
    while (ks->used[p]) {
        if (key_eq(ks->keys[p], k)) return true;
        p = (p + 1) & mask;
    }
    return false;
}

/* ---------- Method B generation ---------- */
static int g_s;
static int g_sdeg[5];
static uint16_t g_adj[MAXN];
static int g_deg[MAXN];
static KeySet g_found;
static KeySet g_bseen; /* dedup bipartite prefix (S, R, B) before filling H_R! */

static void fill_R_row(int u, int v, int need, const int ep[MAXN]);

static void start_R_vertex(int u) {
    while (u < 12 && g_deg[u] == 3) u++;
    if (u == 12) {
        Key128 k = canonical_key(12, g_adj);
        ks_insert(&g_found, k);
        return;
    }
    /* Feasibility check on remaining R vertices */
    int rem_sum = 0, avail = 0;
    int need_u = 3 - g_deg[u];
    for (int i = u; i < 12; i++) {
        int r = 3 - g_deg[i];
        if (r < 0) return;
        rem_sum += r;
        if (i > u && r > 0) avail++;
    }
    if ((rem_sum & 1) || need_u > avail) return;
    /* Two vertices i, j > u in R are equivalent iff g_adj[i] == g_adj[j]
     * (which includes both their S-neighbors and their earlier R-neighbors!). */
    int ep[MAXN];
    for (int i = u + 1; i < 12; i++) {
        ep[i] = -1;
        for (int j = i - 1; j > u; j--) {
            if (g_adj[j] == g_adj[i]) { ep[i] = j; break; }
        }
    }
    fill_R_row(u, u + 1, need_u, ep);
}

static void fill_R_row(int u, int v, int need, const int ep[MAXN]) {
    if (need == 0) {
        start_R_vertex(u + 1);
        return;
    }
    if (v >= 12) return;
    int avail = 0;
    for (int i = v; i < 12; i++) if (g_deg[i] < 3) avail++;
    if (avail < need) return;

    if (g_deg[v] < 3) {
        bool ok = true;
        if (ep[v] != -1 && !((g_adj[u] >> ep[v]) & 1)) ok = false;
        if (ok) {
            g_adj[u] |= (1U << v);
            g_adj[v] |= (1U << u);
            g_deg[u]++;
            g_deg[v]++;
            fill_R_row(u, v + 1, need - 1, ep);
            g_adj[u] &= ~(1U << v);
            g_adj[v] &= ~(1U << u);
            g_deg[u]--;
            g_deg[v]--;
        }
    }
    fill_R_row(u, v + 1, need, ep);
}

static void fill_S_row(int w, int v, int need, const int ep[MAXN]);

static void start_S_vertex(int w) {
    if (w == g_s) {
        /* Check if remaining degrees in R are graphical-feasible (even sum & max <= sum_others) */
        int rem_sum = 0, max_r = 0, pos_cnt = 0;
        for (int i = g_s; i < 12; i++) {
            int r = 3 - g_deg[i];
            if (r < 0) return;
            rem_sum += r;
            if (r > max_r) max_r = r;
            if (r > 0) pos_cnt++;
        }
        if ((rem_sum & 1) || (pos_cnt > 0 && max_r > pos_cnt - 1)) return;
        /* Dedup the bipartite graph B up to isomorphism (color S vs R) */
        Key128 bk = canonical_key(12, g_adj);
        if (!ks_insert(&g_bseen, bk)) return;
        start_R_vertex(g_s);
        return;
    }
    /* Remaining S-edges sum check */
    int rem_s_sum = 0;
    for (int j = w; j < g_s; j++) rem_s_sum += g_sdeg[j];
    int cap_r = 0, avail_r = 0;
    for (int i = g_s; i < 12; i++) {
        int cap = 3 - g_deg[i];
        if (cap > 0) {
            cap_r += (cap < (g_s - w)) ? cap : (g_s - w);
            avail_r++;
        }
    }
    if (rem_s_sum > cap_r || g_sdeg[w] > avail_r) return;

    int ep[MAXN];
    for (int i = g_s; i < 12; i++) {
        ep[i] = -1;
        for (int j = i - 1; j >= g_s; j--) {
            if (g_adj[j] == g_adj[i]) { ep[i] = j; break; }
        }
    }
    fill_S_row(w, g_s, g_sdeg[w], ep);
}

static void fill_S_row(int w, int v, int need, const int ep[MAXN]) {
    if (need == 0) {
        start_S_vertex(w + 1);
        return;
    }
    if (v >= 12) return;
    int avail = 0;
    for (int i = v; i < 12; i++) if (g_deg[i] < 3) avail++;
    if (avail < need) return;

    if (g_deg[v] < 3) {
        bool ok = true;
        if (ep[v] != -1 && !((g_adj[w] >> ep[v]) & 1)) ok = false;
        if (ok) {
            g_adj[w] |= (1U << v);
            g_adj[v] |= (1U << w);
            g_deg[w]++;
            g_deg[v]++;
            fill_S_row(w, v + 1, need - 1, ep);
            g_adj[w] &= ~(1U << v);
            g_adj[v] &= ~(1U << w);
            g_deg[w]--;
            g_deg[v]--;
        }
    }
    fill_S_row(w, v + 1, need, ep);
}

static void enum_s_degseqs(int idx, int max_d, int sum_so_far) {
    int r = 12 - g_s;
    if (idx == g_s) {
        int rem = 3 * r - sum_so_far;
        if (rem < 0 || (rem & 1)) return;
        memset(g_adj, 0, sizeof(g_adj));
        memset(g_deg, 0, sizeof(g_deg));
        start_S_vertex(0);
        return;
    }
    int rem_s = g_s - idx - 1;
    int d_hi = max_d < r ? max_d : r;
    int max_rem = 3 * r - sum_so_far - 4 * rem_s;
    if (d_hi > max_rem) d_hi = max_rem;
    for (int d = d_hi; d >= 4; d--) {
        g_sdeg[idx] = d;
        enum_s_degseqs(idx + 1, d, sum_so_far + d);
    }
}

int main(int argc, char **argv) {
    KeySet all_B;
    ks_init(&all_B, 1 << 16);
    size_t total_all = 0;
    for (int s = 0; s <= 5; s++) {
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        g_s = s;
        ks_init(&g_found, 1 << 15);
        ks_init(&g_bseen, 1 << 15);
        enum_s_degseqs(0, 12 - s, 0);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("Method B s=%d (r=%2d): edge-minimal H count = %7zu (bipartite prefixes=%zu, %.2fs)\n",
               s, 12 - s, g_found.size, g_bseen.size, dt);
        fflush(stdout);
        for (size_t i = 0; i < g_found.cap; i++) {
            if (g_found.used[i]) ks_insert(&all_B, g_found.keys[i]);
        }
        total_all += g_found.size;
        ks_free(&g_found);
        ks_free(&g_bseen);
    }
    printf("Method B TOTAL: %zu (unique across s: %zu)\n", total_all, all_B.size);

    /* Cross-check against Method A output file if provided */
    if (argc > 1) {
        FILE *fp = fopen(argv[1], "r");
        if (!fp) { perror("fopen"); return 1; }
        KeySet all_A;
        ks_init(&all_A, 1 << 16);
        char line[1024];
        size_t lines = 0, missing_in_B = 0;
        while (fgets(line, sizeof(line), fp)) {
            uint16_t adj[MAXN] = {0};
            char *p = line;
            strtol(p, &p, 10); /* skip s */
            while (*p) {
                while (*p == ' ' || *p == '\t' || *p == '\n') p++;
                if (!*p) break;
                int u = (int)strtol(p, &p, 10);
                if (*p == '-') p++;
                int v = (int)strtol(p, &p, 10);
                adj[u] |= (1U << v);
                adj[v] |= (1U << u);
            }
            /* Independently verify edge-minimal delta(H) >= 3 */
            for (int i = 0; i < 12; i++) {
                int d = __builtin_popcount(adj[i]);
                if (d < 3) { fprintf(stderr, "ERROR: deg < 3\n"); return 2; }
                if (d >= 4) {
                    for (int j = 0; j < 12; j++) {
                        if (((adj[i] >> j) & 1) && __builtin_popcount(adj[j]) >= 4) {
                            fprintf(stderr, "ERROR: non-minimal edge %d-%d\n", i, j);
                            return 2;
                        }
                    }
                }
            }
            Key128 k = canonical_key(12, adj);
            ks_insert(&all_A, k);
            if (!ks_contains(&all_B, k)) missing_in_B++;
            lines++;
        }
        fclose(fp);
        size_t missing_in_A = 0;
        for (size_t i = 0; i < all_B.cap; i++) {
            if (all_B.used[i] && !ks_contains(&all_A, all_B.keys[i])) missing_in_A++;
        }
        printf("CROSS-CHECK A vs B: A_lines=%zu A_unique=%zu B_unique=%zu missing_in_B=%zu missing_in_A=%zu\n",
               lines, all_A.size, all_B.size, missing_in_B, missing_in_A);
        if (missing_in_B != 0 || missing_in_A != 0 || all_A.size != all_B.size) {
            fprintf(stderr, "MISMATCH BETWEEN METHOD A AND METHOD B!\n");
            return 1;
        }
        printf("EXACT SET IDENTITY VERIFIED!\n");
        ks_free(&all_A);
    }
    ks_free(&all_B);
    return 0;
}
