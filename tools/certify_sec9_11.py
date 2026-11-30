#!/usr/bin/env python3
"""Standalone portable verifier for all 14 Section 9 and Section 11 LRAT proofs in GRAPHS.md:

1. Section 9 (8 fixed-shape UNSAT probes at k = 4 on the six 8-regular 11-vertex graphs):
   Vertices 0..10 are ordered so the complement H = K_11 - G is a disjoint union of cycles on
   consecutive blocks of lengths `lens`.
   - Six cyclic 3-party + 4 mutual-first mate-pair placements (one per 8-regular graph):
       C11:       party=(0,3,7), mates=[(1,4),(2,5),(6,9),(8,10)]
       C8+C3:     party=(0,2,8), mates=[(1,3),(4,6),(5,9),(7,10)]
       C7+C4:     party=(0,2,7), mates=[(1,3),(4,6),(5,9),(8,10)]
       C6+C5:     party=(0,2,6), mates=[(1,3),(4,7),(5,9),(8,10)]
       C5+C3+C3:  party=(0,5,8), mates=[(1,3),(2,4),(6,9),(7,10)]
       C4+C4+C3:  party=(0,4,8), mates=[(1,3),(2,5),(6,9),(7,10)]
   - Two cyclic 5-party-only placements (no mates fixed):
       C5+C6:     5-party=[0,2,4,1,3]
       C5+C3+C3:  5-party=[0,2,4,1,3]
   In each party cycle (p_0, ..., p_{L-1}), we fix rank_{p_r}(p_{r+1}) = 1 and
   rank_{p_r}(p_{r-1}) = 5 (for k = 4); for each mate pair (u, v), rank_u(v) = rank_v(u) = 1.

2. Section 11 (6 complete multipartite upper bounds at k = 3):
   - Plain CNF (no symmetry breaking): K_{1,3,5}, K_{2,2,5}, K_{2,3,4}.
   - Twin-part automorphism symmetry breaking: K_{1,1,1,1,5} (v=0 orders last part 4..8),
     K_{1,3,6} (v=0 orders last part 4..9), K_{2,2,6} (v=0 orders last part 4..9).
     Soundness: every permutation of the last independent part P_r fixing V(G) \\ P_r pointwise is
     a graph automorphism of G; since 0 not in P_r, sorting 0's preference ranks on P_r preserves
     G and the existence of a profile with no 3-stable matching.

Usage:
    python3 certify_sec9_11.py [--jobs 4] [--keep-lrat DIR]
"""
import argparse
import gzip
from multiprocessing import Pool
import os
import shutil
import subprocess
import tempfile
import time

import kg

BASE = os.path.dirname(os.path.abspath(__file__))

SEC9_3PARTY_SPECS = [
    ("C11", [11], (0, 3, 7), [(1, 4), (2, 5), (6, 9), (8, 10)]),
    ("C8+C3", [8, 3], (0, 2, 8), [(1, 3), (4, 6), (5, 9), (7, 10)]),
    ("C7+C4", [7, 4], (0, 2, 7), [(1, 3), (4, 6), (5, 9), (8, 10)]),
    ("C6+C5", [6, 5], (0, 2, 6), [(1, 3), (4, 7), (5, 9), (8, 10)]),
    ("C5+C3+C3", [5, 3, 3], (0, 5, 8), [(1, 3), (2, 4), (6, 9), (7, 10)]),
    ("C4+C4+C3", [4, 4, 3], (0, 4, 8), [(1, 3), (2, 5), (6, 9), (7, 10)]),
]

SEC9_5PARTY_SPECS = [
    ("C5+C6", [5, 6], [0, 2, 4, 1, 3]),
    ("C5+C3+C3", [5, 3, 3], [0, 2, 4, 1, 3]),
]

SEC11_LRAT_SPECS = [
    # (spec, k, sym_orders or None)
    ("K1,3,5", 3, None),
    ("K2,2,5", 3, None),
    ("K2,3,4", 3, None),
    ("K1,1,1,1,5", 3, [(0, [4, 5, 6, 7, 8])]),
    ("K1,3,6", 3, [(0, [4, 5, 6, 7, 8, 9])]),
    ("K2,2,6", 3, [(0, [4, 5, 6, 7, 8, 9])]),
]


def comp_cycles(lens):
    n = sum(lens)
    F = set()
    cur = 0
    for L in lens:
        for i in range(L):
            a, b = cur + i, cur + (i + 1) % L
            F.add((min(a, b), max(a, b)))
        cur += L
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in F]
    return n, edges, F


def build_jobs():
    jobs = []
    for name, lens, (b0, b1, b2), mates in SEC9_3PARTY_SPECS:
        n, edges, F = comp_cycles(lens)
        # Sanity-check party triangle and mate pairs are edges of G and partition V(G).
        for u, v in [(b0, b1), (b1, b2), (b2, b0)] + mates:
            assert (min(u, v), max(u, v)) not in F, f"{name}: non-edge {(u, v)}"
        used = [b0, b1, b2] + [v for pair in mates for v in pair]
        assert sorted(used) == list(range(n)), f"{name}: bad vertex partition {used}"
        fix = (
            [(b0, b1, 1), (b0, b2, 5), (b1, b2, 1), (b1, b0, 5), (b2, b0, 1), (b2, b1, 5)]
            + [(u, v, 1) for u, v in mates]
            + [(v, u, 1) for u, v in mates]
        )
        tag = f"sec9_k11_{name.replace('+', '_')}_3party_mates"
        jobs.append(("sec9", tag, n, edges, 4, fix, None, 120))

    for name, lens, cyc in SEC9_5PARTY_SPECS:
        n, edges, F = comp_cycles(lens)
        fix = []
        for r in range(5):
            a, b = cyc[r], cyc[(r + 1) % 5]
            assert (min(a, b), max(a, b)) not in F, f"{name}: non-edge {(a, b)}"
            fix += [(cyc[r], cyc[(r + 1) % 5], 1), (cyc[r], cyc[(r - 1) % 5], 5)]
        tag = f"sec9_k11_{name.replace('+', '_')}_5party_only"
        jobs.append(("sec9", tag, n, edges, 4, fix, None, 120))

    for spec, k, sym in SEC11_LRAT_SPECS:
        n, edges = kg.parse(spec)
        if sym:
            # Verify the symmetry set is an independent twin class of G adjacent to v.
            edge_set = set(edges)
            for v, slist in sym:
                assert v not in slist
                v_nb = {b if a == v else a for a, b in edges if a == v or b == v}
                for a in slist:
                    assert a in v_nb
                for i, a in enumerate(slist):
                    for b in slist[i + 1 :]:
                        assert (min(a, b), max(a, b)) not in edge_set
                nbs = [{y if x == a else x for x, y in edges if x == a or y == a} for a in slist]
                for nb_a in nbs[1:]:
                    assert nb_a == nbs[0], f"{spec}: not a twin class"
        kind = "sec11_sym" if sym else "sec11_plain"
        mode = "twinsym" if sym else "plain"
        tag = f"sec11_{spec.replace(',', '_')}_k{k}_{mode}"
        jobs.append((kind, tag, n, edges, k, None, sym, 180))

    assert len(jobs) == 14
    return jobs


_WORKER_LRAT_BIN = None
_WORKER_TMP = None
_WORKER_KEEP = None
_WORKER_CAKE_LPR = None


def _init_worker(lrat_bin, tmp_dir, keep_dir, cake_lpr=None):
    global _WORKER_LRAT_BIN, _WORKER_TMP, _WORKER_KEEP, _WORKER_CAKE_LPR
    _WORKER_LRAT_BIN = lrat_bin
    _WORKER_TMP = tmp_dir
    _WORKER_KEEP = keep_dir
    _WORKER_CAKE_LPR = cake_lpr


def verify_cake_lpr(cake_lpr, cnf_path, lrat_path):
    """Run cake_lpr; accept ONLY exact stdout line 's VERIFIED UNSAT' (cake_lpr exits 0 on reject)."""
    chk = subprocess.run([cake_lpr, cnf_path, lrat_path], capture_output=True, text=True)
    lines = [ln.strip() for ln in chk.stdout.splitlines()]
    if chk.returncode != 0 or "s VERIFIED UNSAT" not in lines:
        raise RuntimeError(
            f"cake_lpr REJECTED {cnf_path} {lrat_path}: rc={chk.returncode} "
            f"stdout={chk.stdout[:200]!r} stderr={chk.stderr[:200]!r}"
        )


def _run_one(job):
    kind, tag, n, edges, k, fix, sym, timeout = job
    cnf_path = os.path.join(_WORKER_TMP, f"{tag}.cnf")
    lrat_path = os.path.join(_WORKER_TMP, f"{tag}.lrat")
    t0 = time.time()
    try:
        st, _ = kg.bad_profile(
            n,
            edges,
            k,
            fix=fix,
            sym_orders=sym,
            timeout=timeout,
            cnf_path=cnf_path,
            lrat_path=lrat_path,
        )
        if st != "UNSAT":
            raise RuntimeError(f"{tag}: expected UNSAT, got {st}")
        chk = subprocess.run([_WORKER_LRAT_BIN, cnf_path, lrat_path], capture_output=True, text=True)
        if chk.returncode != 0:
            raise RuntimeError(f"{tag}: lrat_check failed: {chk.stderr}")
        if _WORKER_CAKE_LPR:
            verify_cake_lpr(_WORKER_CAKE_LPR, cnf_path, lrat_path)
        dt = time.time() - t0
        if _WORKER_KEEP:
            os.makedirs(_WORKER_KEEP, exist_ok=True)
            for src, name in ((cnf_path, f"{tag}.cnf.gz"), (lrat_path, f"{tag}.lrat.gz")):
                with open(src, "rb") as fin, gzip.open(os.path.join(_WORKER_KEEP, name), "wb", compresslevel=6) as fout:
                    shutil.copyfileobj(fin, fout)
        return kind, tag, dt, chk.stdout.strip()
    finally:
        for p in (cnf_path, lrat_path):
            if os.path.exists(p):
                os.unlink(p)


def verify_sec9_11(lrat_check_bin, jobs=4, keep_dir=None, verbose=False, cake_lpr=None):
    if cake_lpr is None:
        cake_lpr = os.environ.get("CAKE_LPR") or None
    all_jobs = build_jobs()
    t0 = time.time()
    counts = {"sec9": 0, "sec11_plain": 0, "sec11_sym": 0}
    with tempfile.TemporaryDirectory(prefix="sec9_11_") as work:
        with Pool(
            processes=jobs,
            initializer=_init_worker,
            initargs=(lrat_check_bin, work, keep_dir, cake_lpr),
        ) as pool:
            for kind, tag, dt, out in pool.imap_unordered(_run_one, all_jobs):
                counts[kind] += 1
                if verbose:
                    print(f"  [OK] {tag:40s} ({dt:5.2f}s) {out}", flush=True)
    assert counts["sec9"] == 8 and counts["sec11_plain"] == 3 and counts["sec11_sym"] == 3
    return counts["sec9"], counts["sec11_plain"], counts["sec11_sym"], time.time() - t0


def main():
    ap = argparse.ArgumentParser(description="Regenerate and LRAT-check all 14 Section 9 & 11 proofs.")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel worker processes (default: 4)")
    ap.add_argument("--keep-lrat", type=str, default=None, help="Optional directory to save gzipped CNF/LRAT files")
    args = ap.parse_args()

    cadical = kg.find_cadical()
    print(f"Using CaDiCaL: {cadical}", flush=True)
    with tempfile.TemporaryDirectory(prefix="sec9_11_bin_") as bindir:
        lrat_bin = os.path.join(bindir, "lrat_check")
        subprocess.run(
            ["cc", "-O3", "-Wall", "-Wextra", "-Werror", "-o", lrat_bin, os.path.join(BASE, "lrat_check.c")],
            check=True,
        )
        n9, n11p, n11s, dt = verify_sec9_11(lrat_bin, jobs=args.jobs, keep_dir=args.keep_lrat, verbose=True)
        print(
            f"VERIFIED {n9 + n11p + n11s} Section 9/11 LRAT proofs "
            f"({n9} sec9 fixed-shape probes + {n11p} sec11 plain + {n11s} sec11 twin-part symmetry) in {dt:.1f}s.",
            flush=True,
        )


if __name__ == "__main__":
    main()
