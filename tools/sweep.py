#!/usr/bin/env python3
"""K(G) for every graph in graphsN.txt, in parallel.  Usage: python3 sweep.py N [procs]
Writes resultsN.jsonl: {"e": edges, "n":, "m":, "deg": sorted degrees, "bip": bool, "K": K, "w": witness}."""
import json
import sys
from multiprocessing import Pool

import kg

# K(K_n) for n >= 7: an upper bound for every graph on n vertices (subgraph monotonicity).
CAP = {7: 3, 8: 3}


def bipartite(n, nb):
    col = [None] * n
    for s in range(n):
        if col[s] is None:
            col[s] = 0
            st = [s]
            while st:
                v = st.pop()
                for u in nb[v]:
                    if col[u] is None:
                        col[u] = 1 - col[v]
                        st.append(u)
                    elif col[u] == col[v]:
                        return False
    return True


def work(line):
    n, e = kg.parse(line)
    nb = kg.adjacency(n, e)
    K, w = kg.threshold(n, e, timeout=600, cap=CAP.get(n))
    return json.dumps({"e": line.strip(), "n": n, "m": len(e), "deg": sorted(len(x) for x in nb),
                       "bip": bipartite(n, nb), "K": K, "w": w})


if __name__ == "__main__":
    N = int(sys.argv[1])
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    lines = [l for l in open(f"graphs{N}.txt") if l.strip()]
    with Pool(procs) as p, open(f"results{N}.jsonl", "w") as f:
        for i, r in enumerate(p.imap(work, lines, chunksize=4)):
            f.write(r + "\n")
            if (i + 1) % 200 == 0:
                print(i + 1, "/", len(lines), flush=True)
