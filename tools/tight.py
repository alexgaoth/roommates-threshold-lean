#!/usr/bin/env python3
"""The tight family G_k: a graph of maximum degree 2k and a profile with no k-stable matching.

Agents: party b0,b1,b2 and pads Z_M, M = 6(k-1) (k >= 2).  Pad x: mate x+M/2 first; then
x+1..x+k-1; then x-1..x-(k-1); then its one party neighbour.  Party b_r: b_{r+1}; k-1 pads;
b_{r+2}; k-1 pads (its pads are x with x // (2k-2) == r).
Usage: python3 tight.py k   -> prints the instance and checks by exhaustive search that no
k-stable matching exists (and, as a control, that a (k+1)-stable matching exists)."""
import sys


def instance(k):
    if k == 1:
        return 3, [[1, 2], [2, 0], [0, 1]]
    M = 6 * (k - 1)
    B = [M, M + 1, M + 2]
    lists = []
    for x in range(M):
        r = x // (2 * k - 2)
        lists.append([(x + M // 2) % M] + [(x + d) % M for d in range(1, k)] + [(x - d) % M for d in range(1, k)] + [B[r]])
    for r in range(3):
        pads = [x for x in range(M) if x // (2 * k - 2) == r]
        lists.append([B[(r + 1) % 3]] + pads[:k - 1] + [B[(r + 2) % 3]] + pads[k - 1:])
    return M + 3, lists


def check(n, lists, k):
    """Exhaustive search (depth first, with pruning) for a k-stable matching.  Returns one or None."""
    nb = [set(l) for l in lists]
    for i in range(n):
        assert len(nb[i]) == len(lists[i]) and i not in nb[i]
        for j in lists[i]:
            assert i in nb[j], "not symmetric"
    rk = [dict((j, p + 1) for p, j in enumerate(l)) for l in lists]
    for i in range(n):
        rk[i][i] = len(lists[i]) + 1
    mu = [None] * n

    def blocks(a, b):
        return b in nb[a] and mu[a] != b and rk[a][b] + k <= rk[a][mu[a]] and rk[b][a] + k <= rk[b][mu[b]]

    def go():
        i = 0
        while i < n and mu[i] is not None:
            i += 1
        if i == n:
            return True
        for j in lists[i] + [i]:
            if j != i and mu[j] is not None:
                continue
            mu[i] = j
            mu[j] = i
            ok = True
            for a in range(n):
                if mu[a] is None or a == i or a == j:
                    continue
                if blocks(a, i) or (j != i and blocks(a, j)):
                    ok = False
                    break
            if ok and go():
                return True
            mu[i] = None
            mu[j] = None
        return False

    return list(mu) if go() else None


if __name__ == "__main__":
    k = int(sys.argv[1])
    n, lists = instance(k)
    deg = sorted(set(len(l) for l in lists))
    print(f"k={k}: n={n}, degrees {deg}")
    if n <= 15:
        for i, l in enumerate(lists):
            print(f"   {i}: {' '.join(map(str, l))}")
    print(f"   {k}-stable matching:", check(n, lists, k))
    print(f"   {k+1}-stable matching:", check(n, lists, k + 1))
