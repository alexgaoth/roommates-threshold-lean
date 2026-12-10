#!/usr/bin/env python3
"""Construct and verify the 2k-regular (6k - 11)-vertex InterlockingTight.G k family (k = 4 and k >= 6).

Matches RoommatesGraph/InterlockingTight.lean vertex-for-vertex and rank-for-rank:
  Vertex indices 0 .. 6k-12 (writing m = k - 4):
    0..2                 : party B = {b 0, b 1, b 2}
    3..12                : 10 core pads [r0a, t0a, r0b, t0b, r1, t1, r2, t2, s1, s2]
    13 .. 13+3m-1        : extA r j at 13 + r*m + j  (r in {0, 1, 2}, 0 <= j < m)
    13+3m .. 13+6m-1     : extW r j at 13 + 3*m + r*m + j

Every preference band is ordered by strictly increasing vertex index (`toIdx`), matching
`graphProfileOfBands (G k) toIdx toIdx_injective (bands k)` in InterlockingTight.lean.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Set, Tuple

CORES = ("r0a", "t0a", "r0b", "t0b", "r1", "t1", "r2", "t2", "s1", "s2")
CORE_TO_FIN = {c: i for i, c in enumerate(CORES)}
CORE_MATE = {
    "r0a": "t0a", "t0a": "r0a",
    "r0b": "t0b", "t0b": "r0b",
    "r1": "t1", "t1": "r1",
    "r2": "t2", "t2": "r2",
    "s1": "s2", "s2": "s1",
}


def to_idx(k: int, v: Tuple) -> int:
    m = k - 4
    tag = v[0]
    if tag == "b":
        return v[1]
    if tag == "core":
        return 3 + CORE_TO_FIN[v[1]]
    if tag == "extA":
        return 13 + v[1] * m + v[2]
    if tag == "extW":
        return 13 + 3 * m + v[1] * m + v[2]
    raise ValueError(f"Unknown vertex {v!r}")


def mate_pad(p: Tuple) -> Tuple:
    if p[0] == "core":
        return ("core", CORE_MATE[p[1]])
    if p[0] == "extA":
        return ("extW", p[1], p[2])
    if p[0] == "extW":
        return ("extA", p[1], p[2])
    raise ValueError(f"Not a pad: {p!r}")


def in_t(r: int, p: Tuple) -> bool:
    if p[0] == "core":
        c = p[1]
        if r == 0:
            return c in ("t0a", "t0b")
        if r == 1:
            return c in ("t1", "r0a", "s1")
        if r == 2:
            return c in ("t2", "r0b", "s2")
        return False
    if p[0] == "extA":
        return p[1] == r
    return False


def in_r(r: int, p: Tuple) -> bool:
    if p[0] == "core":
        c = p[1]
        if r == 0:
            return c in ("r0a", "r0b")
        if r == 1:
            return c == "r1"
        if r == 2:
            return c == "r2"
    return False


def party_pad(r: int, p: Tuple) -> bool:
    if r == 0:
        return (
            in_t(0, p)
            or p == ("core", "t1")
            or p == ("core", "t2")
            or (p[0] == "extW" and p[1] == 0)
            or in_r(0, p)
        )
    if r == 1:
        return in_t(1, p) or in_t(0, p) or in_r(1, p)
    return in_t(2, p) or in_t(0, p) or in_r(2, p)


def trap_arc(p: Tuple, q: Tuple) -> bool:
    mp = mate_pad(p)
    mq = mate_pad(q)
    if in_t(0, q) and in_t(0, mp) and p != mq:
        return True
    if in_t(1, q) and ((in_t(1, mp) and p != mq) or (q != ("core", "t1") and p == ("core", "t1"))):
        return True
    if in_t(2, q) and ((in_t(2, mp) and p != mq) or (q != ("core", "t2") and p == ("core", "t2"))):
        return True
    return False


def shift3(m: int, j: int, i: int) -> bool:
    return i == j or i == (j + 1) % m or i == (j + 2) % m


def extra_arc6(p: Tuple, q: Tuple) -> bool:
    if p[0] == "core":
        cp = p[1]
        if q[0] == "core":
            return (cp, q[1]) in {("t0a", "r1"), ("r0b", "r1"), ("t0b", "r2"), ("r0a", "r2")}
        if q[0] == "extW":
            _, rq, jq = q
            return (
                (cp == "t2" and rq == 1 and jq == 0)
                or (cp == "s2" and rq == 1 and jq == 1)
                or (cp == "t1" and rq == 2 and jq == 0)
                or (cp == "s1" and rq == 2 and jq == 1)
            )
        return False
    if p[0] == "extA":
        _, rp, jp = p
        if q[0] == "core":
            cq = q[1]
            return (
                (rp == 0 and cq == "r1" and jp == 0)
                or (rp == 0 and cq == "r2" and jp == 1)
                or (rp == 1 and cq == "r2")
                or (rp == 2 and cq == "r1")
            )
        if q[0] == "extW":
            return rp != q[1]
        return False
    if p[0] == "extW":
        _, rp, jp = p
        if q[0] == "core":
            cq = q[1]
            return (rp == 1 and cq == "r2" and jp == 0) or (rp == 2 and cq == "r1" and jp == 1)
        if q[0] == "extW":
            _, rq, jq = q
            return (
                (rp == 0 and rq in (1, 2) and jp == jq)
                or (rp == 1 and rq == 0 and jp == 1 and jq == 0)
                or (rp == 2 and rq == 0 and jp == 0 and jq == 1)
            )
    return False


def extra_arc_gen(k: int, p: Tuple, q: Tuple) -> bool:
    m = k - 4
    if p[0] == "core":
        if q[0] == "core":
            return (p[1], q[1]) in {
                ("t0a", "r1"), ("r0b", "r1"), ("t2", "r1"), ("s2", "r1"),
                ("t0b", "r2"), ("r0a", "r2"), ("t1", "r2"), ("s1", "r2"),
            }
        return False
    if p[0] == "extA":
        _, rp, jp = p
        if q[0] == "extW":
            _, rq, jq = q
            if (rp, rq) in ((0, 1), (1, 2), (2, 0)):
                return True
            if (rp, rq) in ((0, 2), (1, 0), (2, 1)):
                return shift3(m, jp, jq)
        return False
    if p[0] == "extW":
        _, rp, jp = p
        if q[0] == "core":
            return (rp == 1 and q[1] == "r2") or (rp == 2 and q[1] == "r1")
        if q[0] == "extW":
            _, rq, jq = q
            return rp == 0 and rq in (1, 2) and jp == jq
    return False


def pad_out(k: int, p: Tuple, q: Tuple) -> bool:
    ea = extra_arc6(p, q) if k == 6 else extra_arc_gen(k, p, q)
    return trap_arc(p, q) or ea


def build_interlocking(k: int):
    """Build InterlockingTight.G k and its exact band preference profile for k = 4 or k >= 6."""
    if not (k == 4 or k >= 6):
        raise ValueError(f"InterlockingTight requires k = 4 or k >= 6, got {k}")
    m = k - 4
    n = 6 * k - 11
    vs: List[Tuple] = [("b", r) for r in range(3)]
    vs += [("core", c) for c in CORES]
    for r in range(3):
        for j in range(m):
            vs.append(("extA", r, j))
    for r in range(3):
        for j in range(m):
            vs.append(("extW", r, j))
    assert len(vs) == n

    idx_of = {v: to_idx(k, v) for v in vs}
    assert sorted(idx_of.values()) == list(range(n))
    v_of_idx = [None] * n
    for v, i in idx_of.items():
        v_of_idx[i] = v

    pads = [v for v in vs if v[0] != "b"]
    b = [idx_of[("b", r)] for r in range(3)]
    pad_idxs = {idx_of[p] for p in pads}
    mate = {idx_of[p]: idx_of[mate_pad(p)] for p in pads}
    T_sets = {r: {idx_of[p] for p in pads if in_t(r, p)} for r in range(3)}
    R_sets = {r: {idx_of[p] for p in pads if in_r(r, p)} for r in range(3)}

    adj: List[Set[int]] = [set() for _ in range(n)]
    for i in range(n):
        u = v_of_idx[i]
        for j in range(i + 1, n):
            w = v_of_idx[j]
            if u[0] == "b" and w[0] == "b":
                is_adj = True
            elif u[0] == "b":
                is_adj = party_pad(u[1], w)
            elif w[0] == "b":
                is_adj = party_pad(w[1], u)
            else:
                is_adj = (w == mate_pad(u)) or pad_out(k, u, w) or pad_out(k, w, u)
            if is_adj:
                adj[i].add(j)
                adj[j].add(i)

    lists: List[List[int]] = [[] for _ in range(n)]
    rank: List[Dict[int, int]] = [{} for _ in range(n)]
    for i in range(n):
        x = v_of_idx[i]
        if x == ("b", 0):
            band_sets = [
                [("b", 1)],
                [p for p in pads if in_t(0, p)],
                [("core", "t1")],
                [("b", 2)],
                [p for p in pads if p == ("core", "t2") or (p[0] == "extW" and p[1] == 0)],
                [p for p in pads if in_r(0, p)],
            ]
        elif x == ("b", 1):
            band_sets = [
                [("b", 2)],
                [p for p in pads if in_t(1, p)],
                [("b", 0)],
                [p for p in pads if in_t(0, p)],
                [p for p in pads if in_r(1, p)],
            ]
        elif x == ("b", 2):
            band_sets = [
                [("b", 0)],
                [p for p in pads if in_t(2, p)],
                [("b", 1)],
                [p for p in pads if in_t(0, p)],
                [p for p in pads if in_r(2, p)],
            ]
        else:
            b0 = [mate_pad(x)]
            b1 = [
                y for y in vs
                if (y[0] != "b" and pad_out(k, x, y)) or (y[0] == "b" and in_r(y[1], x))
            ]
            b2 = [y for y in vs if y[0] == "b" and in_t(y[1], x)]
            b3 = [
                y for y in vs
                if (y[0] != "b" and pad_out(k, y, x))
                or (y[0] == "b" and party_pad(y[1], x) and not in_r(y[1], x) and not in_t(y[1], x))
            ]
            band_sets = [b0, b1, b2, b3]

        flat: List[int] = []
        seen: Set[int] = set()
        for band in band_sets:
            band_idxs = sorted(idx_of[y] for y in band)
            for yi in band_idxs:
                assert yi not in seen, f"duplicate vertex {yi} across bands at {x}"
                seen.add(yi)
                flat.append(yi)
        assert seen == adj[i], f"bands mismatch adjacency at {x}"
        lists[i] = flat
        rk = {u: pos + 1 for pos, u in enumerate(flat)}
        rk[i] = len(flat) + 1
        rank[i] = rk

    edges = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    return {
        "k": k,
        "n": n,
        "edges": edges,
        "adj": adj,
        "lists": lists,
        "rank": rank,
        "b": b,
        "pads": pad_idxs,
        "mate": mate,
        "T": T_sets,
        "R": R_sets,
    }


def check_interlocking_trap_hypotheses(inst) -> None:
    """Directly verify 6k - 11 vertices, 2k-regularity, profile validity, and every hypothesis
    of Roommates.not_isKStable_of_interlocking_traps."""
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

    assert n == 6 * k - 11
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
        m_x = mate[x]
        assert m_x in pads and mate[m_x] == x and m_x in adj[x] and rank[x][m_x] == 1
        assert k < rank[x][x]
    # hT_pad, hT_disj (NO mate-disjointness required by not_isKStable_of_interlocking_traps)
    for r in range(3):
        for a in T[r]:
            assert a in pads
        for s in range(3):
            if r != s:
                assert T[r].isdisjoint(T[s])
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
    # hT_block, hT_closed (relaxed: mate[y] in T[r] or y == mate[w]), hT_no_hijack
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
                        assert (mate[y] in T[r]) or (y == mate[w]), (
                            f"relaxed hT_closed failed for r={r}, w={w}, a={a}, y={y}"
                        )
            if a in adj[b[r1]]:
                assert rank[b[r1]][b[r2]] + k <= rank[b[r1]][a], (
                    f"hT_no_hijack failed for r={r}, a={a}"
                )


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
    for u in range(n):
        inc = sorted(adj[u])
        for a in range(len(inc)):
            for b_idx in range(a + 1, len(inc)):
                clauses.append([-edge_var[(u, inc[a])], -edge_var[(u, inc[b_idx])]])

    for u, v in edges:
        r_uv = rank[u][v]
        r_vu = rank[v][u]
        if r_uv + k > rank[u][u] or r_vu + k > rank[v][v]:
            continue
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
        tmp_obj = tempfile.TemporaryDirectory(prefix=f"interlocking_k{k}_")
        work_dir = tmp_obj.name
    else:
        os.makedirs(keep_dir, exist_ok=True)
        work_dir = keep_dir
    try:
        cnf_path = os.path.join(work_dir, f"interlocking_k{k}.cnf")
        lrat_path = os.path.join(work_dir, f"interlocking_k{k}.lrat")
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


def valid_ks(k_max: int) -> List[int]:
    ks = [4] if k_max >= 4 else []
    ks.extend(range(6, k_max + 1))
    return ks


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Build and verify InterlockingTight.G k (6k - 11 vertices, k = 4 and k >= 6)."
    )
    ap.add_argument("--k-max", type=int, default=30)
    ap.add_argument("--write-witness", type=int, default=0, help="Write check_witness record for this k to --out")
    ap.add_argument("--out", type=str, default="")
    ap.add_argument("--lrat-ks", type=str, default="", help="Comma-separated k values to prove UNSAT + LRAT")
    ap.add_argument("--lrat-check", type=str, default="", help="Path to compiled lrat_check binary")
    ap.add_argument("--keep-dir", type=str, default="", help="Optional directory to keep CNF/LRAT files")
    ap.add_argument("--dump-profile", type=int, default=0, help="Print deterministic adjacency + lists for Lean diff")
    args = ap.parse_args()

    if args.dump_profile:
        inst = build_interlocking(args.dump_profile)
        check_interlocking_trap_hypotheses(inst)
        print(format_witness_record(inst), end="")
        return 0

    ks = valid_ks(args.k_max)
    for k in ks:
        inst = build_interlocking(k)
        check_interlocking_trap_hypotheses(inst)
    print(
        f"InterlockingTight trap-hypothesis check PASS for k = 4 and k = 6..{args.k_max} "
        f"({len(ks)} instances, n = 13 and {6 * 6 - 11}..{6 * args.k_max - 11}, 2k-regular, "
        f"all not_isKStable_of_interlocking_traps hypotheses verified)."
    )

    if args.write_witness:
        inst = build_interlocking(args.write_witness)
        rec = format_witness_record(inst)
        if args.out:
            with open(args.out, "w") as f:
                f.write(
                    f"# InterlockingTight.G {args.write_witness} "
                    f"(n={inst['n']}, {2 * args.write_witness}-regular)\n"
                )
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
        for ks_tok in args.lrat_ks.split(","):
            k = int(ks_tok.strip())
            inst = build_interlocking(k)
            info = verify_lrat_unsat(inst, args.lrat_check, cadical, cake_lpr=cake_lpr, keep_dir=keep)
            print(
                f"InterlockingTight k={k} (n={info['n']}): UNSAT ({info['vars']} vars, "
                f"{info['clauses']} clauses, {info['solve_s']:.4f}s), "
                f"lrat_check=[{info['lrat_check']}], cake_lpr={info['cake_lpr_ok']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
