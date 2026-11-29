#!/usr/bin/env python3
"""Exact enumeration of all edge-maximal graphs on n = 11 vertices with max degree <= 8.
A graph G on n vertices is edge-maximal with Delta(G) <= n - 3 iff its complement H = K_n - G
is edge-minimal with minimum degree delta(H) >= 2 (equivalently, every edge of H has at least one
endpoint of degree 2, so the set A of vertices of degree >= 3 in H is independent).

Cross-checks connected component counts for c = 3..8 directly against results3..8.jsonl.
"""
import gzip
import itertools
import json
import os
from collections import Counter

BASE = os.path.dirname(os.path.abspath(__file__))


def open_results(n):
    gz_path = os.path.join(BASE, "data", f"results{n}.jsonl.gz")
    raw_path = os.path.join(BASE, f"results{n}.jsonl")
    if os.path.exists(gz_path):
        return gzip.open(gz_path, "rt", encoding="utf-8")
    if os.path.exists(raw_path):
        return open(raw_path, "r", encoding="utf-8")
    raise FileNotFoundError(f"Neither {gz_path} nor {raw_path} found.")


def complement_components(n, h_edges):
    h_set = {(min(a, b), max(a, b)) for a, b in h_edges}
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in h_set:
                adj[i].add(j)
                adj[j].add(i)
    vis = [False] * n
    comps = []
    for s in range(n):
        if vis[s]:
            continue
        comp = []
        st = [s]
        vis[s] = True
        while st:
            u = st.pop()
            comp.append(u)
            for v in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    st.append(v)
        comps.append(sorted(comp))
    degs = sorted(len(adj[i]) for i in range(n))
    return comps, degs


def canon(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    col = [len(adj[i]) for i in range(n)]
    for _ in range(5):
        sigs = [(col[i], tuple(sorted(col[j] for j in adj[i]))) for i in range(n)]
        mp = {s: k for k, s in enumerate(sorted(set(sigs)))}
        col = [mp[s] for s in sigs]

    def rec(c_vec):
        gs = {}
        for i, c in enumerate(c_vec):
            gs.setdefault(c, []).append(i)
        sgs = [gs[c] for c in sorted(gs)]
        if all(len(g) == 1 for g in sgs):
            perm = [g[0] for g in sgs]
            return tuple(1 if perm[j] in adj[perm[i]] else 0 for i in range(n) for j in range(i + 1, n))
        idx = next(k for k, g in enumerate(sgs) if len(g) > 1)
        best = None
        for v in sgs[idx]:
            nc = list(c_vec)
            nc[v] = max(c_vec) + 1
            for _ in range(4):
                sigs = [(nc[i], tuple(sorted(nc[j] for j in adj[i]))) for i in range(n)]
                mp = {s: k for k, s in enumerate(sorted(set(sigs)))}
                nc = [mp[s] for s in sigs]
            cand = rec(nc)
            if best is None or cand < best:
                best = cand
        return best

    return rec(col)


def enumerate_connected(max_c=11):
    conn_by_c = {c: {} for c in range(3, max_c + 1)}
    for c in range(3, max_c + 1):
        es = [(i, (i + 1) % c) for i in range(c)]
        conn_by_c[c][canon(c, es)] = es

    for c in range(5, max_c + 1):
        for a in range(1, 5):
            b = c - a
            if b < (3 * a + 1) // 2:
                continue
            types = []
            for u in range(a):
                for v in range(u, a):
                    lmin = 2 if u == v else 1
                    for l in range(lmin, b + 1):
                        types.append((u, v, l))

            def dfs(t_idx, rem_b, degA, chosen):
                if rem_b == 0:
                    if any(d < 3 for d in degA):
                        return
                    if a > 1:
                        adjA = [set() for _ in range(a)]
                        for u, v, _ in chosen:
                            if u != v:
                                adjA[u].add(v)
                                adjA[v].add(u)
                        vis = {0}
                        st = [0]
                        while st:
                            x = st.pop()
                            for y in adjA[x]:
                                if y not in vis:
                                    vis.add(y)
                                    st.append(y)
                        if len(vis) < a:
                            return
                    es = []
                    nxt = a
                    for u, v, l in chosen:
                        prev = u
                        for _ in range(l):
                            es.append((min(prev, nxt), max(prev, nxt)))
                            prev = nxt
                            nxt += 1
                        es.append((min(prev, v), max(prev, v)))
                    assert nxt == c
                    sig = canon(c, es)
                    if sig not in conn_by_c[c]:
                        conn_by_c[c][sig] = es
                    return
                if t_idx == len(types):
                    return
                need_deg = sum(max(0, 3 - d) for d in degA)
                if (need_deg + 1) // 2 > rem_b:
                    return
                u, v, l = types[t_idx]
                dfs(t_idx + 1, rem_b, degA, chosen)
                if l <= rem_b:
                    degA[u] += 1
                    degA[v] += 1
                    chosen.append((u, v, l))
                    dfs(t_idx, rem_b - l, degA, chosen)
                    chosen.pop()
                    degA[u] -= 1
                    degA[v] -= 1

            dfs(0, b, [0] * a, [])
    return conn_by_c


def partitions(n, min_p=3):
    if n == 0:
        yield []
        return
    for p in range(min_p, n + 1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def main():
    conn_by_c = enumerate_connected(11)
    # Cross-check c = 3..8 against data/results3..8.jsonl.gz (or results3..8.jsonl)
    for N in range(3, 9):
        cnt = 0
        with open_results(N) as f:
            for line in f:
                r = json.loads(line)
                if min(r["deg"]) < 2:
                    continue
                es = [tuple(int(x) for x in p.split("-")) for p in r["e"].split(",")]
                deg = [0] * N
                for a, b in es:
                    deg[a] += 1
                    deg[b] += 1
                if all(deg[a] == 2 or deg[b] == 2 for a, b in es):
                    cnt += 1
        assert cnt == len(conn_by_c[N]), f"Mismatch at c={N}: {cnt} vs {len(conn_by_c[N])}"
        print(f"c={N:2d}: {cnt} connected edge-minimal delta>=2 (matches results{N})")
    for c in range(9, 12):
        print(f"c={c:2d}: {len(conn_by_c[c])} connected edge-minimal delta>=2")

    # Enumerate all 253 complement graphs H (disjoint unions of connected components summing to 11)
    # and check connectivity of every graph G = K_11 - H directly.
    by_mH = Counter()
    total = 0
    reg8_conn = 0
    nonreg_conn = 0
    disconnected = []
    for part in partitions(11):
        pc = Counter(part)
        size_choices = []
        for sz, mult in sorted(pc.items()):
            es_list = list(conn_by_c[sz].values())
            size_choices.append((sz, list(itertools.combinations_with_replacement(es_list, mult))))
        for prod in itertools.product(*(ch for _, ch in size_choices)):
            h_edges = []
            offset = 0
            for (sz, _), comp_tuple in zip(size_choices, prod):
                for es in comp_tuple:
                    for a, b in es:
                        h_edges.append((a + offset, b + offset))
                    offset += sz
            assert offset == 11
            mH = len(h_edges)
            by_mH[mH] += 1
            total += 1
            comps, degs = complement_components(11, h_edges)
            assert max(degs) <= 8
            if len(comps) > 1:
                disconnected.append((part, mH, 55 - mH, [len(c) for c in comps], degs))
            elif mH == 11:
                reg8_conn += 1
            else:
                nonreg_conn += 1

    print(f"TOTAL edge-maximal (n=11, Delta<=8) graphs: {total}")
    for mH, cnt in sorted(by_mH.items()):
        print(f"  m(H)={mH:2d} (m(G)={55 - mH:2d}): {cnt}")
    print(
        f"Connectivity of G = K_11 - H: {reg8_conn} 8-regular (connected), "
        f"{nonreg_conn} connected non-regular, {len(disconnected)} disconnected "
        f"({reg8_conn + nonreg_conn} connected total)"
    )
    for part, mH, mG, csizes, degs in disconnected:
        print(f"  disconnected G: H_parts={part} m(H)={mH} m(G)={mG} G_comp_sizes={sorted(csizes)} G_degs={degs}")


if __name__ == "__main__":
    main()
