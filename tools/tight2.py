#!/usr/bin/env python3
"""The tight family T_k (product form, no modular arithmetic except Z_3).

Agents: party b_0, b_1, b_2 and pads (c, i, e), c in Z_3, i in {0..k-2}, e in {0,1}.  6k-3 agents,
every degree 2k.
  pad (c,i,e):   mate (c,i,1-e) | (c+1,j,e) j=0..k-2 | (c-1,j,e) j=0..k-2 | b_c
  party b_r:     b_{r+1} | (r,j,0) j=0..k-2 | b_{r+2} | (r,j,1) j=0..k-2
Usage: python3 tight2.py k"""
import sys
from tight import check


def instance(k):
    pads = [(c, i, e) for c in range(3) for i in range(k - 1) for e in range(2)]
    idx = {p: t for t, p in enumerate(pads)}
    P = len(pads)
    B = [P, P + 1, P + 2]
    lists = []
    for (c, i, e) in pads:
        lists.append([idx[(c, i, 1 - e)]] + [idx[((c + 1) % 3, j, e)] for j in range(k - 1)]
                     + [idx[((c - 1) % 3, j, e)] for j in range(k - 1)] + [B[c]])
    for r in range(3):
        lists.append([B[(r + 1) % 3]] + [idx[(r, j, 0)] for j in range(k - 1)] + [B[(r + 2) % 3]]
                     + [idx[(r, j, 1)] for j in range(k - 1)])
    return P + 3, lists


if __name__ == "__main__":
    k = int(sys.argv[1])
    n, lists = instance(k)
    print(f"k={k}: n={n}, degrees {sorted(set(len(l) for l in lists))}", flush=True)
    print(f"   {k}-stable matching:", check(n, lists, k), flush=True)
    print(f"   {k+1}-stable matching:", check(n, lists, k + 1), flush=True)
