#!/usr/bin/env python3
"""Monotonicity of K under edge deletion and vertex deletion, and minimal graphs with K >= t.
Usage: python3 mono.py NMAX"""
import json, sys
import gen, kg

NMAX = int(sys.argv[1])
K = {}      # (n, canon key) -> K, connected graphs
E = {}
for N in range(3, NMAX + 1):
    for l in open(f"results{N}.jsonl"):
        r = json.loads(l)
        n, e = kg.parse(r["e"])
        adj = [0] * n
        for a, b in e:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        K[(n, gen.canon(adj, n))] = r["K"]
        E[(n, gen.canon(adj, n))] = r["e"]


def comps(adj, n):
    seen, out = 0, []
    for s in range(n):
        if not seen >> s & 1:
            comp, st = [s], [s]
            seen |= 1 << s
            while st:
                v = st.pop()
                for u in range(n):
                    if adj[v] >> u & 1 and not seen >> u & 1:
                        seen |= 1 << u
                        comp.append(u)
                        st.append(u)
            out.append(sorted(comp))
    return out


def Kof(adj, n):
    """K of a possibly disconnected graph given by bitmasks on n vertices."""
    best = 1
    for c in comps(adj, n):
        if len(c) <= 2:
            continue
        idx = {v: t for t, v in enumerate(c)}
        sub = [0] * len(c)
        for v in c:
            for u in c:
                if adj[v] >> u & 1:
                    sub[idx[v]] |= 1 << idx[u]
        best = max(best, K[(len(c), gen.canon(sub, len(c)))])
    return best


viol_e, viol_v = [], []
minimal = {}
for (n, key), k in sorted(K.items(), key=lambda t: t[0][0]):
    n_, e = kg.parse(E[(n, key)])
    adj = [0] * n
    for a, b in e:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    is_min = True
    for a, b in e:      # edge deletion
        adj[a] ^= 1 << b
        adj[b] ^= 1 << a
        k2 = Kof(adj, n)
        adj[a] ^= 1 << b
        adj[b] ^= 1 << a
        if k2 > k:
            viol_e.append((E[(n, key)], k, (a, b), k2))
        if k2 >= k:
            is_min = False
    for v in range(n):  # vertex deletion
        rest = [u for u in range(n) if u != v]
        idx = {u: t for t, u in enumerate(rest)}
        sub = [0] * (n - 1)
        for u in rest:
            for w in rest:
                if adj[u] >> w & 1:
                    sub[idx[u]] |= 1 << idx[w]
        k2 = Kof(sub, n - 1)
        if k2 > k:
            viol_v.append((E[(n, key)], k, v, k2))
        if k2 >= k:
            is_min = False
    if is_min and k >= 2:
        minimal.setdefault(k, []).append((n, E[(n, key)]))

print("edge-deletion violations (K increases when an edge is removed):", len(viol_e))
for x in viol_e[:10]:
    print("   ", x)
print("vertex-deletion violations:", len(viol_v))
for x in viol_v[:10]:
    print("   ", x)
for k in sorted(minimal):
    print(f"subgraph-minimal graphs with K = {k}: {len(minimal[k])}")
    for n, e in minimal[k]:
        nb = kg.adjacency(n, kg.parse(e)[1])
        print(f"    n={n} m={len(kg.parse(e)[1])} deg={sorted(len(x) for x in nb)}  {e}")
