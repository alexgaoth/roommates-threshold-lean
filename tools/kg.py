#!/usr/bin/env python3
"""Exact threshold K(G) of approximate stability on an acceptability graph G.

Model (Fanelli-Moscardelli, ECAI 2025, Section 2): agent i ranks its neighbours 1..deg(i);
being single has rank deg(i)+1.  The edge {i,j} k-blocks the matching mu when mu(i) != j,
rank_i(j) + k <= rank_i(mu(i)) and rank_j(i) + k <= rank_j(mu(j)).
K(G) = least k >= 1 such that EVERY profile on G has a matching with no k-blocking edge.

bad_profile(n, edges, k) asks CaDiCaL for a profile in which every matching has a k-blocking
edge.  SAT answers are checked again by brute force (independent of the encoding).
"""
import itertools
import os
import shutil
import subprocess
import sys
import tempfile


def find_cadical():
    """Locate the CaDiCaL binary via the CADICAL environment variable, then PATH."""
    env_bin = os.environ.get("CADICAL")
    if env_bin:
        return env_bin
    path_bin = shutil.which("cadical")
    if path_bin:
        return path_bin
    raise FileNotFoundError(
        "CaDiCaL binary not found: set the CADICAL environment variable or add `cadical` to PATH."
    )


CADICAL = os.environ.get("CADICAL") or shutil.which("cadical") or "cadical"


def adjacency(n, edges):
    nb = [[] for _ in range(n)]
    for a, b in edges:
        nb[a].append(b)
        nb[b].append(a)
    return [sorted(x) for x in nb]


def matchings(n, nb):
    """All matchings of the graph, as tuples mu with mu[i] = partner or i."""
    out = []
    mu = [None] * n

    def rec(i):
        while i < n and mu[i] is not None:
            i += 1
        if i == n:
            out.append(tuple(mu))
            return
        mu[i] = i
        rec(i + 1)
        for j in nb[i]:
            if j > i and mu[j] is None:
                mu[i], mu[j] = j, i
                rec(i + 1)
                mu[j] = None
        mu[i] = None

    rec(0)
    return out


def ranks(n, nb, lists):
    rk = [dict() for _ in range(n)]
    for i in range(n):
        for pos, j in enumerate(lists[i]):
            rk[i][j] = pos + 1
        rk[i][i] = len(nb[i]) + 1
    return rk


def blocking_edge(n, nb, rk, mu, k):
    for i in range(n):
        for j in nb[i]:
            if j > i and mu[i] != j and rk[i][j] + k <= rk[i][mu[i]] and rk[j][i] + k <= rk[j][mu[j]]:
                return (i, j)
    return None


def stable_matchings(n, nb, lists, k, mus=None):
    rk = ranks(n, nb, lists)
    if mus is None:
        mus = matchings(n, nb)
    return [mu for mu in mus if blocking_edge(n, nb, rk, mu, k) is None]


def least_k(n, nb, lists, mus=None):
    """Least k with a k-stable matching, for one profile."""
    k = 1
    while not stable_matchings(n, nb, lists, k, mus):
        k += 1
    return k


def encode(n, nb, k, fix=None):
    nv = 0
    clauses = []

    def new():
        nonlocal nv
        nv += 1
        return nv

    x = {}
    for i in range(n):
        d = len(nb[i])
        R = range(1, d + 1)
        for j in nb[i]:
            for r in R:
                x[i, j, r] = new()
        for j in nb[i]:
            clauses.append([x[i, j, r] for r in R])
            for r1, r2 in itertools.combinations(R, 2):
                clauses.append([-x[i, j, r1], -x[i, j, r2]])
        for r in R:
            clauses.append([x[i, j, r] for j in nb[i]])
            for j1, j2 in itertools.combinations(nb[i], 2):
                clauses.append([-x[i, j1, r], -x[i, j2, r]])
    if fix:
        for (i, j, r) in fix:
            clauses.append([x[i, j, r]])
    # g[i,j,p] => rank_i(j) + k <= rank_i(p)   (p == i: single, rank deg(i)+1)
    g = {}
    for i in range(n):
        d = len(nb[i])
        for j in nb[i]:
            for p in nb[i] + [i]:
                if p == j:
                    continue
                v = new()
                g[i, j, p] = v
                for r in range(1, d + 1):
                    if p == i:
                        if r + k > d + 1:
                            clauses.append([-v, -x[i, j, r]])
                    else:
                        clauses.append([-v, -x[i, j, r]] + [x[i, p, r2] for r2 in range(r + k, d + 1)])
    b = {}

    def bvar(i, j, a, c):
        key = (i, j, a, c)
        if key not in b:
            v = new()
            b[key] = v
            clauses.append([-v, g[i, j, a]])
            clauses.append([-v, g[j, i, c]])
        return b[key]

    mus = matchings(n, nb)
    for mu in mus:
        lits = []
        for i in range(n):
            for j in nb[i]:
                if j > i and mu[i] != j:
                    lits.append(bvar(i, j, mu[i], mu[j]))
        clauses.append(lits)
    return nv, clauses, x, mus


def add_sym_order_clauses(clauses, nb, x, sym_orders):
    """Enforce rank_v(a) < rank_v(b) for consecutive pairs in each (v, slist).
    Sound whenever permuting slist is a graph automorphism fixing v."""
    for v, slist in sym_orders:
        d = len(nb[v])
        for idx in range(len(slist) - 1):
            a, b = slist[idx], slist[idx + 1]
            for r1 in range(1, d + 1):
                for r2 in range(1, r1):
                    clauses.append([-x[v, a, r1], -x[v, b, r2]])


def bad_profile(n, edges, k, fix=None, sym_orders=None, timeout=None, cnf_path=None, lrat_path=None):
    """Returns (status, lists).  status 'SAT': lists is a profile with no k-stable matching.
    status 'UNSAT': every profile has a k-stable matching.  status 'UNKNOWN': time limit.
    If cnf_path is given, keep the DIMACS CNF at cnf_path.
    If lrat_path is given, invoke CaDiCaL with --lrat --no-binary and write the LRAT proof there
    (removing it if the result is not UNSAT)."""
    nb = adjacency(n, edges)
    nv, clauses, x, mus = encode(n, nb, k, fix)
    if sym_orders:
        add_sym_order_clauses(clauses, nb, x, sym_orders)
    if cnf_path is not None:
        path = cnf_path
        with open(path, "w") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
        cleanup_cnf = False
    else:
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for c in clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
            path = f.name
        cleanup_cnf = True
    try:
        args = [find_cadical(), "-q"]
        if timeout:
            args += ["-t", str(timeout)]
        if lrat_path is not None:
            args += ["--lrat", "--no-binary", path, lrat_path]
        else:
            args += [path]
        res = subprocess.run(args, capture_output=True, text=True)
    finally:
        if cleanup_cnf:
            os.unlink(path)
    status, model = None, []
    for line in res.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            model += [int(t) for t in line[2:].split()]
    if status == "UNSATISFIABLE":
        return "UNSAT", None
    if lrat_path is not None and os.path.exists(lrat_path):
        os.unlink(lrat_path)
    if status != "SATISFIABLE":
        return "UNKNOWN", None
    pos = set(v for v in model if v > 0)
    lists = []
    for i in range(n):
        row = [None] * len(nb[i])
        for j in nb[i]:
            for r in range(1, len(nb[i]) + 1):
                if x[i, j, r] in pos:
                    row[r - 1] = j
        lists.append(row)
    assert not stable_matchings(n, nb, lists, k, mus), "encoding error: model has a k-stable matching"
    return "SAT", lists


def threshold(n, edges, timeout=None, cap=None):
    """K(G) and a witness profile for K(G)-1 (None when K(G) = 1).
    cap: a known upper bound for K(G) (for example K(K_n), by monotonicity)."""
    nb = adjacency(n, edges)
    delta = max(len(x) for x in nb)
    top = (delta + 2) // 2          # ceil((delta+1)/2): the degree bound
    if cap is not None:
        top = min(top, cap)
    for k in range(top - 1, 0, -1):
        st, lists = bad_profile(n, edges, k, timeout=timeout)
        if st == "SAT":
            return k + 1, lists
        if st == "UNKNOWN":
            return None, k
    return 1, None


def parse(spec):
    """'K5', 'C7', 'W6' (hub + 6-cycle), 'K2,2,2' (complete multipartite), 'K6-M' (minus perfect
    matching), 'K6-e', 'P' (Petersen), or an edge list '0-1,1-2,2-0'."""
    s = spec.strip()
    if s == "P":
        e = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
        return 10, e
    if s[0] == "K" and "," in s:
        parts = [int(t) for t in s[1:].split(",")]
        n = sum(parts)
        part = []
        for idx, p in enumerate(parts):
            part += [idx] * p
        return n, [(a, b) for a in range(n) for b in range(a + 1, n) if part[a] != part[b]]
    if s[0] == "K" and s.endswith("-M"):
        n = int(s[1:-2])
        return n, [(a, b) for a in range(n) for b in range(a + 1, n) if not (a % 2 == 0 and b == a + 1)]
    if s[0] == "K" and s.endswith("-e"):
        n = int(s[1:-2])
        return n, [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) != (0, 1)]
    if s[0] == "K":
        n = int(s[1:])
        return n, [(a, b) for a in range(n) for b in range(a + 1, n)]
    if s[0] == "C" and "(" not in s:
        n = int(s[1:])
        return n, [(i, (i + 1) % n) if i + 1 < n else (0, i) for i in range(n)]
    if s[0] == "C":   # circulant C9(1,2)
        n = int(s[1:s.index("(")])
        js = [int(t) for t in s[s.index("(") + 1:-1].split(",")]
        e = set()
        for i in range(n):
            for d in js:
                a, b = i, (i + d) % n
                if a != b:
                    e.add((min(a, b), max(a, b)))
        return n, sorted(e)
    if s[0] == "W":
        m = int(s[1:])
        return m + 1, [(0, i) for i in range(1, m + 1)] + [(i, i % m + 1) if i < m else (1, m) for i in range(1, m + 1)]
    e = [tuple(sorted(int(t) for t in p.split("-"))) for p in s.split(",")]
    return 1 + max(max(p) for p in e), e


def format_witness_record(n, edges, k, lists):
    estr = ",".join(f"{a}-{b}" for a, b in edges)
    lstr = "; ".join(f"{i}:{' '.join(map(str, row))}" for i, row in enumerate(lists))
    return f"GRAPH n={n} k={k} edges={estr}\nLISTS {lstr}\n"


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description="Compute K(G) or certify a single k via SAT/LRAT.")
    ap.add_argument("specs", nargs="+", help="Graph specs (e.g. K5, K2,2,2, or edge list)")
    ap.add_argument("--k", type=int, default=None, help="Test a single k instead of full threshold")
    ap.add_argument("--cnf", type=str, default=None, help="Keep CNF at this path (requires --k)")
    ap.add_argument("--lrat", type=str, default=None, help="Write LRAT proof on UNSAT (requires --k)")
    ap.add_argument("--witness", type=str, default=None, help="Write witness record on SAT (requires --k)")
    ap.add_argument("--fix", action="append", default=[], help="Fix rank_u(v)=r as u,v,r (repeatable, requires --k)")
    ap.add_argument("--sym-order", action="append", default=[], help="Break twin symmetry as v:a,b,c,... enforcing rank_v(a)<rank_v(b)<... (repeatable, requires --k)")
    ap.add_argument("--timeout", type=int, default=None, help="CaDiCaL timeout in seconds")
    args = ap.parse_args()

    fix_list = None
    if args.fix:
        fix_list = []
        for item in args.fix:
            u, v, r = (int(t) for t in item.split(","))
            fix_list.append((u, v, r))
    sym_list = None
    if args.sym_order:
        sym_list = []
        for item in args.sym_order:
            v_str, rest = item.split(":")
            sym_list.append((int(v_str), [int(t) for t in rest.split(",")]))

    for spec in args.specs:
        n, e = parse(spec)
        nb = adjacency(n, e)
        if args.k is not None:
            st, w = bad_profile(
                n,
                e,
                args.k,
                fix=fix_list,
                sym_orders=sym_list,
                timeout=args.timeout,
                cnf_path=args.cnf,
                lrat_path=args.lrat,
            )
            print(f"{spec}: n={n} m={len(e)} maxdeg={max(len(x) for x in nb)} k={args.k} -> {st}", flush=True)
            if st == "SAT" and w is not None:
                rec = format_witness_record(n, e, args.k, w)
                if args.witness:
                    with open(args.witness, "w") as wf:
                        wf.write(rec)
                print("   " + rec.splitlines()[1])
        else:
            K, w = threshold(n, e, timeout=args.timeout)
            print(f"{spec}: n={n} m={len(e)} maxdeg={max(len(x) for x in nb)} K={K}", flush=True)
            if w and K is not None:
                print("   profile with no %d-stable matching: %s" % (K - 1, "; ".join(f"{i}:{' '.join(map(str, row))}" for i, row in enumerate(w))))
