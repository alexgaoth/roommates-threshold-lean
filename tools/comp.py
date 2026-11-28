#!/usr/bin/env python3
"""bad_profile for the complement of a given graph on n vertices.
Usage: python3 comp.py n k name 'edges of the complement' [timeout]"""
import sys, time
import kg
n, k, name, spec = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
timeout = int(sys.argv[5]) if len(sys.argv) > 5 else None
ce = set(tuple(sorted(int(t) for t in p.split("-"))) for p in spec.split(",")) if spec != "-" else set()
e = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in ce]
nb = kg.adjacency(n, e)
t0 = time.time()
st, w = kg.bad_profile(n, e, k, timeout=timeout)
print(f"{name}: n={n} m={len(e)} deg={sorted(len(x) for x in nb)} matchings={len(kg.matchings(n, nb))} k={k}: {st} ({time.time()-t0:.0f}s)", flush=True)
if w:
    print("   " + "; ".join(f"{i}:{' '.join(map(str, row))}" for i, row in enumerate(w)), flush=True)
