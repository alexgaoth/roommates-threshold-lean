#!/usr/bin/env python3
"""Construct and verify the 2k-regular (6k - 9)-vertex SmallTight.G k family (k >= 4).

Matches RoommatesGraph/SmallTight.lean vertex-for-vertex and rank-for-rank:
  Vertex indices 0 .. 6k-10:
    0..2               : party B = {b 0, b 1, b 2}
    3 .. k+1           : T0 (k - 1 vertices, t0 j at 3 + j)
    k+2 .. 2k          : W0 (k - 1 vertices, w0 j at (k + 2) + j)
    2k+1 .. 3k-2       : T2 (k - 2 vertices, t2 j at (2k + 1) + j)
    3k-1 .. 4k-4       : W2 (k - 2 vertices, w2 j at (3k - 1) + j)
    4k-3 .. 6k-10      : O  (2k - 6 vertices, o j at (4k - 3) + j)

Every preference band is ordered by strictly increasing vertex index, matching
`posInBand idx B y = (B.filter (fun z => idx z < idx y)).card` in SmallTight.lean.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Set, Tuple


def vertex_offsets(k: int) -> Dict[str, int]:
    return {
        "B": 0,
        "T0": 3,
        "W0": k + 2,
        "T2": 2 * k + 1,
        "W2": 3 * k - 1,
        "O": 4 * k - 3,
    }


def build_smalltight(k: int):
    """Build SmallTight.G k and its exact band preference profile for k >= 4."""
    if k < 4:
        raise ValueError(f"SmallTight requires k >= 4, got {k}")
    n = 6 * k - 9
    off = vertex_offsets(k)
    b = [off["B"] + r for r in range(3)]
    T0 = [off["T0"] + j for j in range(k - 1)]
    W0 = [off["W0"] + j for j in range(k - 1)]
    T2 = [off["T2"] + j for j in range(k - 2)]
    W2 = [off["W2"] + j for j in range(k - 2)]
    O = [off["O"] + j for j in range(2 * k - 6)]
    W = W0 + W2
    T = T0 + T2
    pads = T0 + W0 + T2 + W2 + O
    assert len(pads) == n - 3

    # Mate involution on pads
    mate: Dict[int, int] = {}
    for j in range(k - 1):
        mate[T0[j]] = W0[j]
        mate[W0[j]] = T0[j]
    for j in range(k - 2):
        mate[T2[j]] = W2[j]
        mate[W2[j]] = T2[j]
    for j in range(0, 2 * k - 6, 2):
        mate[O[j]] = O[j + 1]
        mate[O[j + 1]] = O[j]

    # Exact closed-form layer functions matching SmallTight.lean
    def dT(i: int) -> int:
        if k == 4:
            if i == 0:
                return 1
            if i < 3:
                return 2
            if i == 3:
                return 1
            return 2
        if i < 4:
            return k - 2
        if i < k - 1:
            return k - 1
        if i < k + 1:
            return k - 3
        if i < 2 * k - 4:
            return k - 2
        return k - 1

    def t0ToW2(i: int, j: int) -> bool:
        if k == 4:
            return (i == 0 and j in (0, 1)) or (i == 1 and j == 1) or (i == 2 and j == 1)
        return (i == 0 and j == k - 4) or (i in (1, 2, 3) and j == k - 3)

    def t2ToW0(i: int, j: int) -> bool:
        if k == 4:
            return (i == 0 and j in (0, 1)) or (i == 1 and j == 0)
        return (i in (0, 1) and j in (0, 1)) or (2 <= i <= k - 4 and j == i)

    # Prefix sums for cyclicHit(dT)
    mO = 2 * k - 6
    dT_vals = [dT(i) for i in range(2 * k - 3)]
    pref = [0] * (2 * k - 3)
    acc = 0
    for i in range(2 * k - 3):
        pref[i] = acc
        acc += dT_vals[i]
    assert acc == k * mO, f"sum(dT) = {acc} != {k * mO}"

    def cyclic_hit(i: int, x: int) -> bool:
        s = pref[i]
        d = dT_vals[i]
        return any((s + t) % mO == x for t in range(d))

    def oToW(j: int, t: int) -> bool:
        mW = 2 * k - 3
        return (1 + j <= t < 1 + j + (k - 1)) or (1 + j <= t + mW < 1 + j + (k - 1))

    def wToW(i: int, t: int) -> bool:
        return (1 <= i and t == i - 1) or (k + 1 <= i and t == i - (k - 1))

    # Directed padOut edges
    pad_out: Dict[int, Set[int]] = {v: set() for v in range(n)}
    pad_in: Dict[int, Set[int]] = {v: set() for v in range(n)}

    def add_pad_out(u: int, v: int) -> None:
        pad_out[u].add(v)
        pad_in[v].add(u)

    # W0 -> T0 (i != j), W2 -> T2 (i != j)
    for i in range(k - 1):
        for j in range(k - 1):
            if i != j:
                add_pad_out(W0[i], T0[j])
    for i in range(k - 2):
        for j in range(k - 2):
            if i != j:
                add_pad_out(W2[i], T2[j])
    # T0 -> W2, T2 -> W0
    for i in range(k - 1):
        for j in range(k - 2):
            if t0ToW2(i, j):
                add_pad_out(T0[i], W2[j])
    for i in range(k - 2):
        for j in range(k - 1):
            if t2ToW0(i, j):
                add_pad_out(T2[i], W0[j])
    # T -> O via cyclicHit
    for i in range(2 * k - 3):
        u = T[i]
        for x in range(mO):
            if cyclic_hit(i, x):
                add_pad_out(u, O[x])
    # O -> W via oToW
    for j in range(mO):
        for t in range(2 * k - 3):
            if oToW(j, t):
                add_pad_out(O[j], W[t])
    # W -> W via wToW
    for i in range(2 * k - 3):
        for t in range(2 * k - 3):
            if wToW(i, t):
                add_pad_out(W[i], W[t])

    # Party-to-pad edges and R-edges
    party_pad: Dict[int, Set[int]] = {r: set() for r in range(3)}
    for j in range(k - 1):
        party_pad[0].add(T0[j])
        if j == k - 2:
            party_pad[1].add(T0[j])
        else:
            party_pad[2].add(T0[j])
    for j in range(k - 1):
        party_pad[1].add(W0[j])
        if j == 0:
            party_pad[0].add(W0[j])
    for j in range(k - 2):
        for r in range(3):
            party_pad[r].add(T2[j])
    for j in (0, 1):
        party_pad[2].add(W2[j])

    R_sets: Dict[int, Set[int]] = {
        0: {W0[0]},
        1: set(),
        2: {W2[0], W2[1]},
    }
    T_sets: Dict[int, Set[int]] = {
        0: set(T0),
        1: set(),
        2: set(T2),
    }

    # Undirected adjacency
    adj: List[Set[int]] = [set() for _ in range(n)]

    def add_edge(u: int, v: int) -> None:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)

    for r in range(3):
        for s in range(r + 1, 3):
            add_edge(b[r], b[s])
        for x in party_pad[r]:
            add_edge(b[r], x)
    for x in pads:
        add_edge(x, mate[x])
        for y in pad_out[x]:
            add_edge(x, y)

    # Exact bands per vertex (each band sorted by increasing vertex index!)
    bands: Dict[int, List[List[int]]] = {}
    bands[b[0]] = [[b[1]], sorted(T0), [b[2]], sorted(T2), [W0[0]]]
    bands[b[1]] = [[b[2]], sorted(W0), [b[0]], sorted([T0[k - 2]] + T2)]
    bands[b[2]] = [
        [b[0]],
        sorted(T2),
        [T0[0]],
        [b[1]],
        sorted(T0[1 : k - 2]),
        sorted([W2[0], W2[1]]),
    ]
    for x in pads:
        r_parties = [b[r] for r in range(3) if x in R_sets[r]]
        bot_parties = [b[r] for r in range(3) if x in party_pad[r] and x not in R_sets[r]]
        if x in T_sets[0]:
            other_bot = [y for y in bot_parties if y != b[0]]
            bands[x] = [[mate[x]], sorted(pad_out[x]), [b[0]], sorted(list(pad_in[x]) + other_bot)]
        elif x in T_sets[2]:
            other_bot = [y for y in bot_parties if y != b[2]]
            bands[x] = [[mate[x]], sorted(pad_out[x]), [b[2]], sorted(list(pad_in[x]) + other_bot)]
        else:
            bands[x] = [
                [mate[x]],
                sorted(list(pad_out[x]) + r_parties),
                sorted(list(pad_in[x]) + bot_parties),
            ]

    lists: List[List[int]] = []
    rank: List[Dict[int, int]] = []
    for v in range(n):
        flat: List[int] = []
        for band in bands[v]:
            flat.extend(band)
        lists.append(flat)
        rk = {u: idx + 1 for idx, u in enumerate(flat)}
        rk[v] = len(flat) + 1
        rank.append(rk)

    edges = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    return {
        "k": k,
        "n": n,
        "edges": edges,
        "adj": adj,
        "lists": lists,
        "rank": rank,
        "b": b,
        "pads": set(pads),
        "mate": mate,
        "T": T_sets,
        "R": R_sets,
    }


def check_trap_hypotheses(inst) -> None:
    """Directly verify 6k - 9 vertices, 2k-regularity, profile validity,
    and every hypothesis of Roommates.not_graphBound_of_traps."""
    k = inst["k"]
    n = inst["n"]
    adj = inst["adj"]
    lists = inst["lists"]
    rank = inst["rank"]
    b = inst["b"]
    pads = inst["pads"]
    mate = inst["mate"]
    T = inst["T"]
    R = inst["R"]

    assert n == 6 * k - 9
    for v in range(n):
        assert len(adj[v]) == 2 * k, f"deg({v}) = {len(adj[v])} != {2 * k}"
        assert len(lists[v]) == 2 * k and set(lists[v]) == adj[v], f"invalid list at {v}"
        assert rank[v][v] == 2 * k + 1

    # hb: injective b
    assert len(set(b)) == 3
    # hbb, hb1, hb2
    for r in range(3):
        r1 = (r + 1) % 3
        r2 = (r + 2) % 3
        assert b[r1] in adj[b[r]]
        assert rank[b[r]][b[r1]] + k <= rank[b[r]][b[r2]]
        assert rank[b[r]][b[r2]] + k <= rank[b[r]][b[r]]
    # hbn, hpn, hpb
    b_set = set(b)
    for r in range(3):
        for y in adj[b[r]]:
            assert y in b_set or y in pads
    for x in pads:
        assert x not in b_set
        for y in adj[x]:
            assert y in b_set or y in pads
    # hm, hself
    for x in pads:
        m = mate[x]
        assert m in pads and mate[m] == x and m in adj[x] and rank[x][m] == 1
        assert k < rank[x][x]
    # hT_pad, hT_disj, hT_disj_mate
    for r in range(3):
        for a in T[r]:
            assert a in pads
        for s in range(3):
            if r != s:
                assert T[r].isdisjoint(T[s])
            for a in T[r]:
                assert mate[a] not in T[s]
    # hR_sub, hR_good, hR_low
    for r in range(3):
        r1 = (r + 1) % 3
        for w in R[r]:
            assert w in pads and mate[w] in T[r]
            assert b[r] in adj[w] and rank[w][b[r]] <= k
            assert rank[b[r]][b[r1]] + k <= rank[b[r]][w]
    # hlow
    for x in pads:
        for y in adj[x]:
            if y != mate[x] and rank[x][y] <= k:
                ok_pad = (y in pads) and (k < rank[y][x])
                ok_r = any(y == b[r] and x in R[r] for r in range(3))
                assert ok_pad or ok_r, f"hlow failed for ({x}, {y})"
    # hT_block, hT_closed, hT_no_hijack
    for r in range(3):
        r1 = (r + 1) % 3
        r2 = (r + 2) % 3
        for a in T[r]:
            for w in R[r]:
                assert a in adj[b[r]]
                assert rank[b[r]][a] + k <= rank[b[r]][w]
                assert rank[a][b[r]] + k <= rank[a][a]
            for y in pads:
                if y != mate[a] and a in adj[y] and rank[y][a] <= k:
                    assert mate[y] in T[r], f"hT_closed failed for r={r}, a={a}, y={y}"
            if a in adj[b[r1]]:
                assert rank[b[r1]][b[r2]] + k <= rank[b[r1]][a], f"hT_no_hijack failed for r={r}, a={a}"


def format_witness_record(inst) -> str:
    edges_s = ",".join(f"{u}-{v}" for u, v in inst["edges"])
    lists_s = "; ".join(f"{i}:{' '.join(map(str, inst['lists'][i]))}" for i in range(inst["n"]))
    return f"GRAPH n={inst['n']} k={inst['k']} edges={edges_s}\nLISTS {lists_s}\n"


def write_kstable_cnf(inst, cnf_path: str) -> Tuple[int, int]:
    """Write DIMACS CNF encoding 'this fixed profile admits a k-stable matching'.
    UNSAT proves no k-stable matching exists."""
    n = inst["n"]
    k = inst["k"]
    edges = inst["edges"]
    adj = inst["adj"]
    rank = inst["rank"]

    edge_var: Dict[Tuple[int, int], int] = {}
    for idx, (u, v) in enumerate(edges, start=1):
        edge_var[(u, v)] = idx
        edge_var[(v, u)] = idx

    clauses: List[List[int]] = []
    # Matching constraints: at most one incident edge per vertex
    for u in range(n):
        inc = sorted(adj[u])
        for a in range(len(inc)):
            for b_idx in range(a + 1, len(inc)):
                clauses.append([-edge_var[(u, inc[a])], -edge_var[(u, inc[b_idx])]])

    # No-k-blocking constraint for every edge {u, v}
    for u, v in edges:
        r_uv = rank[u][v]
        r_vu = rank[v][u]
        if r_uv + k > rank[u][u] or r_vu + k > rank[v][v]:
            continue  # edge can never k-block even if endpoints are single
        cl = [edge_var[(u, v)]]
        for w in sorted(adj[u]):
            if w != v and rank[u][w] < r_uv + k:
                cl.append(edge_var[(u, w)])
        for z in sorted(adj[v]):
            if z != u and rank[v][z] < r_vu + k:
                cl.append(edge_var[(v, z)])
        clauses.append(cl)

    with open(cnf_path, "w") as f:
        f.write(f"p cnf {len(edges)} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return len(edges), len(clauses)


def find_cadical() -> str:
    env = os.environ.get("CADICAL")
    if env and os.path.isfile(env) and os.access(env, os.X_OK):
        return env
    p = shutil.which("cadical")
    if p:
        return p
    raise RuntimeError("CaDiCaL not found; set CADICAL or put cadical on PATH")


def verify_cake_lpr(cake_lpr: str, cnf_path: str, lrat_path: str) -> None:
    res = subprocess.run([cake_lpr, cnf_path, lrat_path], capture_output=True, text=True)
    lines = [ln.strip() for ln in res.stdout.splitlines()]
    if res.returncode != 0 or "s VERIFIED UNSAT" not in lines:
        raise RuntimeError(
            f"cake_lpr rejected {cnf_path} {lrat_path}: rc={res.returncode} "
            f"stdout={res.stdout[:200]!r} stderr={res.stderr[:200]!r}"
        )


def verify_lrat_unsat(
    inst,
    lrat_check_bin: str,
    cadical: str,
    cake_lpr: str | None = None,
    keep_dir: str | None = None,
) -> Dict[str, object]:
    k = inst["k"]
    tmp_obj = None
    if keep_dir is None:
        tmp_obj = tempfile.TemporaryDirectory(prefix=f"smalltight_k{k}_")
        work_dir = tmp_obj.name
    else:
        os.makedirs(keep_dir, exist_ok=True)
        work_dir = keep_dir
    try:
        cnf_path = os.path.join(work_dir, f"smalltight_k{k}.cnf")
        lrat_path = os.path.join(work_dir, f"smalltight_k{k}.lrat")
        nvars, nclauses = write_kstable_cnf(inst, cnf_path)
        t0 = time.monotonic()
        res = subprocess.run(
            [cadical, "-q", "--lrat", "--no-binary", cnf_path, lrat_path],
            capture_output=True,
            text=True,
        )
        solve_s = time.monotonic() - t0
        if res.returncode != 20:
            raise RuntimeError(f"CaDiCaL did not return UNSAT (20) for k={k}: rc={res.returncode}")
        chk = subprocess.run([lrat_check_bin, cnf_path, lrat_path], capture_output=True, text=True)
        if chk.returncode != 0:
            raise RuntimeError(f"lrat_check failed for k={k}: {chk.stdout} {chk.stderr}")
        cake_ok = False
        if cake_lpr:
            verify_cake_lpr(cake_lpr, cnf_path, lrat_path)
            cake_ok = True
        return {
            "k": k,
            "n": inst["n"],
            "vars": nvars,
            "clauses": nclauses,
            "solve_s": round(solve_s, 4),
            "lrat_check": chk.stdout.strip(),
            "cake_lpr_ok": cake_ok,
        }
    finally:
        if tmp_obj is not None:
            tmp_obj.cleanup()


def main() -> int:
    ap = argparse.ArgumentParser(description="Build and verify SmallTight.G k (6k - 9 vertices).")
    ap.add_argument("--k-min", type=int, default=4)
    ap.add_argument("--k-max", type=int, default=30)
    ap.add_argument("--write-witness", type=int, default=0, help="Write check_witness record for this k to --out")
    ap.add_argument("--out", type=str, default="")
    ap.add_argument("--lrat-ks", type=str, default="", help="Comma-separated k values to prove UNSAT + LRAT")
    ap.add_argument("--lrat-check", type=str, default="", help="Path to compiled lrat_check binary")
    ap.add_argument("--keep-dir", type=str, default="", help="Optional directory to keep CNF/LRAT files")
    ap.add_argument("--dump-profile", type=int, default=0, help="Print deterministic adjacency + lists for Lean diff")
    args = ap.parse_args()

    if args.dump_profile:
        inst = build_smalltight(args.dump_profile)
        check_trap_hypotheses(inst)
        print(format_witness_record(inst), end="")
        return 0

    for k in range(args.k_min, args.k_max + 1):
        inst = build_smalltight(k)
        check_trap_hypotheses(inst)
    print(
        f"SmallTight trap-hypothesis check PASS for all k = {args.k_min}..{args.k_max} "
        f"(n = {6 * args.k_min - 9}..{6 * args.k_max - 9}, 2k-regular, all TrapObstruction hypotheses verified)."
    )

    if args.write_witness:
        inst = build_smalltight(args.write_witness)
        rec = format_witness_record(inst)
        if args.out:
            with open(args.out, "w") as f:
                f.write(f"# SmallTight.G {args.write_witness} (n={inst['n']}, {2*args.write_witness}-regular)\n")
                f.write(rec)
            print(f"Wrote witness for k={args.write_witness} to {args.out}")
        else:
            print(rec, end="")

    if args.lrat_ks:
        cadical = find_cadical()
        cake_lpr = os.environ.get("CAKE_LPR") or None
        if not args.lrat_check:
            raise RuntimeError("--lrat-check path is required with --lrat-ks")
        keep = args.keep_dir or None
        for ks in args.lrat_ks.split(","):
            k = int(ks.strip())
            inst = build_smalltight(k)
            info = verify_lrat_unsat(inst, args.lrat_check, cadical, cake_lpr=cake_lpr, keep_dir=keep)
            print(
                f"SmallTight k={k} (n={info['n']}): UNSAT ({info['vars']} vars, {info['clauses']} clauses, "
                f"{info['solve_s']:.4f}s), lrat_check=[{info['lrat_check']}], cake_lpr={info['cake_lpr_ok']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
