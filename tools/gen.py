#!/usr/bin/env python3
"""All graphs on n vertices up to isomorphism (no external library).
A graph is a tuple of adjacency bitmasks.  canon() returns a canonical edge code.
Usage: python3 gen.py N  ->  writes graphsN.txt, one connected graph per line as 'a-b,c-d,...'."""
import itertools
import sys


def invariant(adj, n):
    deg = [bin(a).count("1") for a in adj]
    inv = []
    for v in range(n):
        nd = sorted(deg[u] for u in range(n) if adj[v] >> u & 1)
        tri = sum(bin(adj[v] & adj[u]).count("1") for u in range(n) if adj[v] >> u & 1)
        inv.append((deg[v], tuple(nd), tri))
    return inv


def canon(adj, n):
    inv = invariant(adj, n)
    order = sorted(range(n), key=lambda v: inv[v])
    cells = []
    for v in order:
        if cells and inv[cells[-1][0]] == inv[v]:
            cells[-1].append(v)
        else:
            cells.append([v])
    best = None
    for perm_cells in itertools.product(*[itertools.permutations(c) for c in cells]):
        perm = [v for c in perm_cells for v in c]      # perm[newlabel] = old vertex
        code = 0
        bit = 0
        for a in range(n):
            ra = adj[perm[a]]
            for b in range(a + 1, n):
                if ra >> perm[b] & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
    return (tuple(inv[v] for v in order), best)


def decode(code, n):
    edges = []
    bit = 0
    for a in range(n):
        for b in range(a + 1, n):
            if code >> bit & 1:
                edges.append((a, b))
            bit += 1
    return edges


def all_graphs(n):
    level = {((), 0): (0,) * 0}
    graphs = [()]
    for m in range(1, n + 1):
        seen = {}
        for adj in graphs:
            for mask in range(1 << (m - 1)):
                new = [adj[v] | ((mask >> v & 1) << (m - 1)) for v in range(m - 1)] + [mask]
                key = canon(new, m)
                if key not in seen:
                    seen[key] = tuple(new)
        graphs = list(seen.values())
    return graphs


def connected(adj, n):
    seen = 1
    stack = [0]
    while stack:
        v = stack.pop()
        for u in range(n):
            if adj[v] >> u & 1 and not seen >> u & 1:
                seen |= 1 << u
                stack.append(u)
    return seen == (1 << n) - 1


if __name__ == "__main__":
    n = int(sys.argv[1])
    gs = all_graphs(n)
    conn = [g for g in gs if connected(g, n)]
    print(f"n={n}: {len(gs)} graphs, {len(conn)} connected", file=sys.stderr)
    with open(f"graphs{n}.txt", "w") as f:
        for g in conn:
            f.write(",".join(f"{a}-{b}" for a in range(n) for b in range(a + 1, n) if g[a] >> b & 1) + "\n")
