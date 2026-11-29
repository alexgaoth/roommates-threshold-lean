#!/usr/bin/env python3
"""Independent verification of:
1. Connected graph dataset completeness & non-isomorphism for n = 3..8 (no code shared with gen.py/mono.py/kg.py).
2. Monotonicity under edge deletion and vertex deletion for all connected graphs on n <= 8.
3. Subgraph-minimal K = 2 and K = 3 graphs on n <= 8 (cross-checked against mono8.log).
4. Exact minimum vertex cover tau(G) distribution across all 12,111 connected graphs on n <= 8.
5. Independent verification of certs/embed_n8_k1.jsonl (182 2-colorings) and certs/embed_n8_k2.jsonl
   (7,349 subgraph embeddings into the 309 certified edge-maximal K<=2 graphs on n = 8).
"""
import itertools
import json
import os
from collections import Counter, defaultdict

BASE = os.path.dirname(os.path.abspath(__file__))
CERTS = os.path.join(BASE, "certs")

# OEIS A001349: number of connected unlabeled simple graphs on n vertices
OEIS_A001349 = {3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}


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
    """3-round Weisfeiler-Lehman color refinement (completely different algorithm from gen.py)."""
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

    # Generate all permutations respecting WL color classes (tiny for n <= 8).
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


def min_vertex_cover(n, edges):
    """Exact minimum vertex cover via branch-and-bound on uncovered edges (independent of combinations)."""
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


def main():
    K_table = {}   # (n, sig) -> K
    E_table = {}   # (n, sig) -> (edges, estr, idx)
    by_n_idx = {}  # (n, idx) -> (edges, K)
    tau_table = Counter()  # (tau, K) -> count
    tau_totals = Counter()

    for N in range(3, 9):
        path = os.path.join(BASE, f"results{N}.jsonl")
        seen_sigs = set()
        count = 0
        with open(path) as f:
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

    print(f"[mono] edge-deletion violations: {viol_edge}, vertex-deletion violations: {viol_vert}", flush=True)
    assert viol_edge == 0 and viol_vert == 0
    for k in sorted(minimal):
        by_n = Counter(x[0] for x in minimal[k])
        print(f"[minimal K={k}] total={len(minimal[k])} by_n={dict(sorted(by_n.items()))}", flush=True)

    # Cross-check minimal K=2 and K=3 sets against mono8.log by isomorphism signature!
    mono_sigs = defaultdict(set)
    cur_k = None
    with open(os.path.join(BASE, "mono8.log")) as f:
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

    # 4. Independently check n = 8 certificate embeddings against certs/lrat_n8.log!
    max_edges_by_id = {}
    with open(os.path.join(CERTS, "lrat_n8.log")) as f:
        for line in f:
            toks = line.strip().split()
            tag = toks[0]  # n8_maxXXX_k2
            m_id = int(tag.split("max")[1].split("_")[0])
            estr = [t for t in toks if t.startswith("edges=")][0].split("=", 1)[1]
            es = set(parse_edges(8, estr))
            assert ("LEAN" in line) or ("VERIFIED LRAT:" in line), f"Uncertified max graph {tag}"
            max_edges_by_id[m_id] = es
    assert len(max_edges_by_id) == 309

    # Check K=1 2-colorings
    k1_seen = set()
    with open(os.path.join(CERTS, "embed_n8_k1.jsonl")) as f:
        for line in f:
            row = json.loads(line)
            idx = row["idx"]
            edges, K_val = by_n_idx[(8, idx)]
            assert K_val == 1
            col = row["bip_col"]
            assert len(col) == 8 and all(c in (0, 1) for c in col)
            for a, b in edges:
                assert col[a] != col[b], f"invalid 2-coloring for n=8 idx={idx}"
            k1_seen.add(idx)
    assert len(k1_seen) == 182

    # Check K=2 subgraph embeddings
    k2_seen = set()
    with open(os.path.join(CERTS, "embed_n8_k2.jsonl")) as f:
        for line in f:
            row = json.loads(line)
            idx = row["idx"]
            edges, K_val = by_n_idx[(8, idx)]
            assert K_val == 2
            perm = row["perm"]
            assert sorted(perm) == list(range(8))
            m_es = max_edges_by_id[row["max_id"]]
            for a, b in edges:
                u, v = perm[a], perm[b]
                e = (u, v) if u < v else (v, u)
                assert e in m_es, f"invalid embedding for n=8 idx={idx} into max_id={row['max_id']}"
            k2_seen.add(idx)
    assert len(k2_seen) == 7349
    print(f"[n=8 embeddings] INDEPENDENTLY VERIFIED 182 K=1 2-colorings and 7,349 K=2 subgraph embeddings into 309 certified edge-maximal graphs!", flush=True)


if __name__ == "__main__":
    main()
