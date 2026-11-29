#!/usr/bin/env python3
"""Independent verification of:
1. Connected graph dataset completeness & non-isomorphism for n = 3..8 (no code shared with
   gen.py/mono.py/kg.py). Reads `data/resultsN.jsonl.gz` (or unpacked `resultsN.jsonl`).
2. Monotonicity under edge deletion and vertex deletion for all connected graphs on n <= 8,
   plus exact subgraph-minimal K = 2 and K = 3 graphs.
3. Exact minimum vertex cover tau(G) distribution across all 12,111 connected graphs on n <= 8.
4. Exact Conjecture A / B structural boundary counts on n <= 8 (degeneracy, feedback vertex
   number fvs, odd-cycle transversal oct).
5. Independent verification of all 182 bipartite 2-colorings on n = 8 and explicit bijective
   subgraph embeddings of all 7,349 K = 2 graphs on n = 8 into the 309 edge-maximal K <= 2
   graphs on n = 8.
"""
import gzip
import itertools
import json
import os
from collections import Counter, defaultdict, deque

BASE = os.path.dirname(os.path.abspath(__file__))

# OEIS A001349: number of connected unlabeled simple graphs on n vertices
OEIS_A001349 = {3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}


def open_results(n):
    gz_path = os.path.join(BASE, "data", f"results{n}.jsonl.gz")
    raw_path = os.path.join(BASE, f"results{n}.jsonl")
    if os.path.exists(gz_path):
        return gzip.open(gz_path, "rt", encoding="utf-8")
    if os.path.exists(raw_path):
        return open(raw_path, "r", encoding="utf-8")
    raise FileNotFoundError(f"Neither {gz_path} nor {raw_path} found.")


def parse_edges(n, estr):
    edges = []
    seen = set()
    for tok in estr.split(","):
        if not tok:
            continue
        a_s, b_s = tok.split("-")
        a, b = int(a_s), int(b_s)
        assert 0 <= a < n and 0 <= b < n and a != b
        e = (a, b) if a < b else (b, a)
        assert e not in seen, f"duplicate edge {e}"
        seen.add(e)
        edges.append(e)
    return edges


def adj_sets(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def connected_components(n, adj):
    vis = [False] * n
    comps = []
    for s in range(n):
        if vis[s]:
            continue
        comp = []
        queue = [s]
        vis[s] = True
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            comp.append(u)
            for v in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    queue.append(v)
        comps.append(sorted(comp))
    return comps


def wl_colors(n, adj):
    """4-round Weisfeiler-Lehman color refinement (completely different algorithm from gen.py)."""
    col = [len(adj[v]) for v in range(n)]
    for _ in range(4):
        sigs = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(n)]
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        col = [uniq[s] for s in sigs]
    return col


def canon_signature(n, adj):
    """Canonical lexicographically smallest upper-triangular adjacency tuple,
    computed by partitioning vertices by WL colors and enumerating color-preserving permutations."""
    col = wl_colors(n, adj)
    groups = defaultdict(list)
    for v, c in enumerate(col):
        groups[c].append(v)
    ordered_groups = [groups[c] for c in sorted(groups)]

    best = None
    group_perms = [list(itertools.permutations(g)) for g in ordered_groups]
    for prod in itertools.product(*group_perms):
        perm = [v for tup in prod for v in tup]
        bits = []
        for i in range(n):
            ui = perm[i]
            ai = adj[ui]
            for j in range(i + 1, n):
                bits.append(1 if perm[j] in ai else 0)
        t = tuple(bits)
        if best is None or t < best:
            best = t
    return best


def find_iso_perm(n, adj1, adj2):
    """Find bijection perm: V(adj1) -> V(adj2) witnessing adj1 ~= adj2."""
    col1 = wl_colors(n, adj1)
    col2 = wl_colors(n, adj2)
    g1, g2 = defaultdict(list), defaultdict(list)
    for v in range(n):
        g1[col1[v]].append(v)
        g2[col2[v]].append(v)
    assert sorted(g1.keys()) == sorted(g2.keys())
    order = sorted(g1.keys())
    src = [v for c in order for v in g1[c]]
    dst_groups = [list(itertools.permutations(g2[c])) for c in order]
    for prod in itertools.product(*dst_groups):
        dst = [v for tup in prod for v in tup]
        perm = [0] * n
        for u, w in zip(src, dst):
            perm[u] = w
        ok = True
        for i in range(n):
            pi = perm[i]
            for j in adj1[i]:
                if perm[j] not in adj2[pi]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return perm
    raise RuntimeError("No isomorphism found between graphs with equal canonical signature")


def min_vertex_cover(n, edges):
    """Exact minimum vertex cover via branch-and-bound on uncovered edges."""
    best = [n]

    def bnb(idx, chosen):
        if len(chosen) >= best[0]:
            return
        while idx < len(edges) and (edges[idx][0] in chosen or edges[idx][1] in chosen):
            idx += 1
        if idx == len(edges):
            best[0] = len(chosen)
            return
        u, v = edges[idx]
        chosen.add(u)
        bnb(idx + 1, chosen)
        chosen.remove(u)
        chosen.add(v)
        bnb(idx + 1, chosen)
        chosen.remove(v)

    bnb(0, set())
    return best[0]


def graph_degeneracy(n, adj):
    """Exact degeneracy via iterative minimum-degree peeling."""
    rem = set(range(n))
    deg = {v: len(adj[v]) for v in rem}
    dmax = 0
    while rem:
        v = min(rem, key=lambda u: deg[u])
        if deg[v] > dmax:
            dmax = deg[v]
        rem.remove(v)
        for u in adj[v]:
            if u in rem:
                deg[u] -= 1
    return dmax


def is_forest(verts, adj):
    """True iff induced subgraph on `verts` is acyclic."""
    vset = set(verts)
    vis = set()
    for s in verts:
        if s in vis:
            continue
        vis.add(s)
        q = deque([(s, -1)])
        while q:
            u, par = q.popleft()
            for w in adj[u]:
                if w not in vset:
                    continue
                if w not in vis:
                    vis.add(w)
                    q.append((w, u))
                elif w != par:
                    return False
    return True


def is_bipartite_subset(verts, adj):
    """Return 2-coloring dict if induced subgraph on `verts` is bipartite, else None."""
    vset = set(verts)
    col = {}
    for s in verts:
        if s in col:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in vset:
                    continue
                if w not in col:
                    col[w] = 1 - col[u]
                    q.append(w)
                elif col[w] == col[u]:
                    return None
    return col


def feedback_vertex_number(n, adj):
    """Exact minimum feedback vertex set size (n <= 8)."""
    all_v = list(range(n))
    for k in range(n):
        for rem in itertools.combinations(all_v, k):
            rset = set(rem)
            if is_forest([v for v in all_v if v not in rset], adj):
                return k
    return n


def odd_cycle_transversal(n, adj):
    """Exact minimum odd-cycle transversal size (n <= 8)."""
    all_v = list(range(n))
    for k in range(n):
        for rem in itertools.combinations(all_v, k):
            rset = set(rem)
            if is_bipartite_subset([v for v in all_v if v not in rset], adj) is not None:
                return k
    return n


def main():
    K_table = {}   # (n, sig) -> K
    E_table = {}   # (n, sig) -> (edges, estr, idx)
    by_n_idx = {}  # (n, idx) -> (edges, K)
    tau_table = Counter()  # (tau, K) -> count
    tau_totals = Counter()

    # Conjecture A / B boundary counters
    deg2_k3 = 0
    deg3_k3_total = 0
    deg3_k3_n7 = 0
    deg3_k3_n7_by_m = Counter()
    fvs_le1_k3 = 0
    fvs_eq2_k3 = 0
    oct_eq1_k3 = 0
    oct_eq1_k3_min_n = None

    for N in range(3, 9):
        seen_sigs = set()
        count = 0
        with open_results(N) as f:
            for idx, line in enumerate(f):
                r = json.loads(line)
                edges = parse_edges(N, r["e"])
                adj = adj_sets(N, edges)
                comps = connected_components(N, adj)
                assert len(comps) == 1, f"n={N} idx={idx} is disconnected!"
                sig = canon_signature(N, adj)
                assert sig not in seen_sigs, f"n={N} idx={idx} duplicate isomorphism class!"
                seen_sigs.add(sig)
                K_val = r["K"]
                K_table[(N, sig)] = K_val
                E_table[(N, sig)] = (edges, r["e"], idx)
                by_n_idx[(N, idx)] = (edges, K_val)
                tau = min_vertex_cover(N, edges)
                tau_table[(tau, K_val)] += 1
                tau_totals[tau] += 1
                if K_val == 3:
                    d = graph_degeneracy(N, adj)
                    if d <= 2:
                        deg2_k3 += 1
                    elif d == 3:
                        deg3_k3_total += 1
                        if N == 7:
                            deg3_k3_n7 += 1
                            deg3_k3_n7_by_m[len(edges)] += 1
                    fvs = feedback_vertex_number(N, adj)
                    if fvs <= 1:
                        fvs_le1_k3 += 1
                    elif fvs == 2:
                        fvs_eq2_k3 += 1
                    oct_val = odd_cycle_transversal(N, adj)
                    if oct_val == 1:
                        oct_eq1_k3 += 1
                        if oct_eq1_k3_min_n is None or N < oct_eq1_k3_min_n:
                            oct_eq1_k3_min_n = N
                count += 1
        assert count == OEIS_A001349[N], f"n={N}: got {count}, expected OEIS {OEIS_A001349[N]}"
        print(f"[enum] n={N}: {count} pairwise non-isomorphic connected graphs (matches OEIS A001349)", flush=True)

    # 2. Check monotonicity & subgraph-minimal graphs
    def K_general(n, adj):
        ans = 1
        for comp in connected_components(n, adj):
            if len(comp) <= 2:
                continue
            pos = {v: i for i, v in enumerate(comp)}
            sub = [set() for _ in range(len(comp))]
            for v in comp:
                for u in adj[v]:
                    if u in pos:
                        sub[pos[v]].add(pos[u])
            ans = max(ans, K_table[(len(comp), canon_signature(len(comp), sub))])
        return ans

    viol_edge = 0
    viol_vert = 0
    minimal = defaultdict(list)
    deg3_k3_n7_min = 0
    for (N, sig), k in sorted(K_table.items(), key=lambda x: (x[0][0], E_table[x[0]][2])):
        edges, estr, idx = E_table[(N, sig)]
        adj = adj_sets(N, edges)
        is_min = True
        for a, b in edges:
            adj[a].remove(b)
            adj[b].remove(a)
            k2 = K_general(N, adj)
            adj[a].add(b)
            adj[b].add(a)
            if k2 > k:
                viol_edge += 1
            if k2 >= k:
                is_min = False
        for v in range(N):
            rem = [u for u in range(N) if u != v]
            pos = {u: i for i, u in enumerate(rem)}
            sub = [set() for _ in range(N - 1)]
            for u in rem:
                for w in adj[u]:
                    if w != v:
                        sub[pos[u]].add(pos[w])
            k2 = K_general(N - 1, sub)
            if k2 > k:
                viol_vert += 1
            if k2 >= k:
                is_min = False
        if is_min and k >= 2:
            minimal[k].append((N, len(edges), sorted(len(x) for x in adj), estr, sig))
            if k == 3 and N == 7 and graph_degeneracy(N, adj) == 3:
                deg3_k3_n7_min += 1

    print(f"[mono] edge-deletion violations: {viol_edge}, vertex-deletion violations: {viol_vert}", flush=True)
    assert viol_edge == 0 and viol_vert == 0
    for k in sorted(minimal):
        by_n = Counter(x[0] for x in minimal[k])
        print(f"[minimal K={k}] total={len(minimal[k])} by_n={dict(sorted(by_n.items()))}", flush=True)
    assert len(minimal[2]) == 3 and len(minimal[3]) == 45

    # Optional cross-check against local mono8.log when present
    mono_log = os.path.join(BASE, "mono8.log")
    if os.path.exists(mono_log):
        mono_sigs = defaultdict(set)
        cur_k = None
        with open(mono_log) as f:
            for line in f:
                line = line.strip()
                if line.startswith("subgraph-minimal graphs with K = "):
                    cur_k = int(line.split("=")[1].split(":")[0].strip())
                elif line.startswith("n="):
                    parts = line.split()
                    nn = int(parts[0].split("=")[1])
                    estr = parts[-1]
                    es = parse_edges(nn, estr)
                    mono_sigs[cur_k].add((nn, canon_signature(nn, adj_sets(nn, es))))
        for k in [2, 3]:
            ours = {(x[0], x[4]) for x in minimal[k]}
            assert ours == mono_sigs[k], f"Mismatch with mono8.log for K={k}!"
            print(f"[cross-check mono8.log] K={k}: EXACT ISOMORPHISM MATCH ({len(ours)} graphs)", flush=True)

    # 3. Print exact tau(G) distribution for tau = 1..7
    print("[tau distribution across all 12,111 connected graphs on n <= 8]:", flush=True)
    tot_check = 0
    for tau in sorted(tau_totals):
        c1 = tau_table[(tau, 1)]
        c2 = tau_table[(tau, 2)]
        c3 = tau_table[(tau, 3)]
        tot = tau_totals[tau]
        tot_check += tot
        assert c1 + c2 + c3 == tot
        print(f"  tau={tau}: total={tot:5d} (K=1: {c1:3d}, K=2: {c2:4d}, K=3: {c3:4d})", flush=True)
    assert tot_check == 12111

    # 4. Conjecture A / B boundary counts on n <= 8
    assert deg2_k3 == 0 and deg3_k3_n7 == 57 and deg3_k3_n7_min == 27 and deg3_k3_total == 1889
    assert fvs_le1_k3 == 0 and fvs_eq2_k3 == 110 and oct_eq1_k3 == 35 and oct_eq1_k3_min_n == 7
    print(
        f"[conjectures n<=8] 2-deg K=3: {deg2_k3}; 3-deg K=3: {deg3_k3_total} "
        f"(n=7: {deg3_k3_n7}, by_m={dict(sorted(deg3_k3_n7_by_m.items()))}, minimal={deg3_k3_n7_min}); "
        f"fvs<=1 K=3: {fvs_le1_k3}; fvs=2 K=3: {fvs_eq2_k3}; oct=1 K=3: {oct_eq1_k3} (min_n={oct_eq1_k3_min_n})",
        flush=True,
    )

    # 5. Independently verify n = 8 bipartite 2-colorings and K = 2 subgraph embeddings
    n8_by_sig = {}
    for (N, sig), k in K_table.items():
        if N == 8:
            edges, estr, idx = E_table[(8, sig)]
            n8_by_sig[sig] = (idx, adj_sets(8, edges), edges, k)

    # 5a. Check all 182 K = 1 bipartite 2-colorings directly
    k1_cnt = 0
    for sig, (idx, adj, edges, k) in n8_by_sig.items():
        if k == 1:
            col = is_bipartite_subset(list(range(8)), adj)
            assert col is not None, f"n=8 idx={idx} K=1 is not bipartite!"
            for a, b in edges:
                assert col[a] != col[b]
            k1_cnt += 1
    assert k1_cnt == 182

    # 5b. Find all 309 edge-maximal K <= 2 graphs on n = 8 and embed all 7,349 K = 2 graphs
    max_sigs = []
    next_edge = {}
    for sig, (idx, adj, edges, k) in n8_by_sig.items():
        if k > 2:
            continue
        found = None
        for a in range(8):
            for b in range(a + 1, 8):
                if b not in adj[a]:
                    adj[a].add(b)
                    adj[b].add(a)
                    sig2 = canon_signature(8, adj)
                    if n8_by_sig[sig2][3] <= 2:
                        found = (sig2, [set(s) for s in adj])
                    adj[a].remove(b)
                    adj[b].remove(a)
                    if found is not None:
                        break
            if found is not None:
                break
        if found is None:
            max_sigs.append(sig)
        else:
            next_edge[sig] = found

    max_sigs.sort(key=lambda s: n8_by_sig[s][0])
    assert len(max_sigs) == 309, f"expected 309 maximal K<=2 graphs on n=8, got {len(max_sigs)}"
    max_id_of_sig = {s: i for i, s in enumerate(max_sigs)}
    max_edge_sets = [set(n8_by_sig[s][2]) for s in max_sigs]
    lean_tau3_max = sum(1 for s in max_sigs if min_vertex_cover(8, n8_by_sig[s][2]) <= 3)
    assert lean_tau3_max == 1

    memo = {}

    def get_embed(sig):
        if sig in memo:
            return memo[sig]
        if sig in max_id_of_sig:
            res = (max_id_of_sig[sig], list(range(8)))
            memo[sig] = res
            return res
        sig2, adj_plus = next_edge[sig]
        adj_target = n8_by_sig[sig2][1]
        iso = find_iso_perm(8, adj_plus, adj_target)
        mid, perm2 = get_embed(sig2)
        comp = [perm2[iso[v]] for v in range(8)]
        memo[sig] = (mid, comp)
        return mid, comp

    k2_verified = 0
    for sig, (idx, adj, edges, k) in n8_by_sig.items():
        if k != 2:
            continue
        mid, perm = get_embed(sig)
        assert sorted(perm) == list(range(8))
        target = max_edge_sets[mid]
        for a, b in edges:
            u, v = perm[a], perm[b]
            e = (u, v) if u < v else (v, u)
            assert e in target, f"invalid embedding for n=8 idx={idx} into max_id={mid}"
        k2_verified += 1
    assert k2_verified == 7349
    print(
        f"[n=8 embeddings] INDEPENDENTLY VERIFIED {k1_cnt} K=1 2-colorings and {k2_verified} K=2 "
        f"subgraph embeddings into {len(max_sigs)} edge-maximal K<=2 graphs "
        f"({lean_tau3_max} LEAN tau=3 + {len(max_sigs) - lean_tau3_max} LRAT)!",
        flush=True,
    )


if __name__ == "__main__":
    main()
