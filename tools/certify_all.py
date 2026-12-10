#!/usr/bin/env python3
"""Regenerate and independently verify every computed certificate cited in README.md.

Checks:
  1. Compiles standalone C checkers `check_witness.c` and `lrat_check.c` with
     `cc -O3 -Wall -Wextra` into a temporary directory (zero warnings).
  2. Loads all 12,111 connected graphs on 3 <= n <= 8 from `data/resultsN.jsonl.gz`
     (or unpacked `resultsN.jsonl`), checks connectivity, simplicity, bipartite 2-colorings
     for all 252 K=1 graphs, and exact counts per order.
  3. Extracts all 11,859 lower-bound witnesses (924 for n<=7, 10,935 for n=8) and checks
     every witness via `check_witness` (exhaustive matching enumeration).
  4. Checks extra witness files if present (`data/r9_witnesses.txt`,
     `data/sec11_witnesses.txt`, `data/sharp_twohighdeg_k2.wit`).
  5. Regenerates DIMACS CNF + CaDiCaL ASCII LRAT proofs and checks every proof via
     `lrat_check` for all 550 directly LRAT-checked graphs on n <= 7:
     70 bipartite K=1 graphs at k=1 (also covered by Bipartite.lean) and 480 K=2 graphs with
     maxdeg>=4 and tau>=4 at k=2 (of which 216 are also covered by TwoHighDeg.lean, leaving
     264 without a Lean upper bound). The remaining 444 n <= 7 graphs are covered directly in
     Lean by Upper.lean, VertexCover.lean, and Card.lean.
  6. Finds all 309 edge-maximal K<=2 graphs on n = 8 (1 LEAN with tau=3, 308 LRAT-checked),
     constructs and independently verifies explicit bijective subgraph embeddings for all
     7,349 K=2 graphs on n = 8, and regenerates + LRAT-checks all 308 maximal graphs.
  7. Regenerates and LRAT-checks all 14 Section 9 and Section 11 proofs (8 fixed-shape
     11-vertex 8-regular probes at k = 4, plus 6 complete multipartite upper bounds at k = 3:
     3 plain CNF and 3 with twin-part automorphism symmetry breaking).
  8. Verifies the explicit `6k - 9` family (`smalltight.py`): trap-obstruction hypotheses for
     `k = 4..30`, exhaustive `check_witness` verification for `k = 4` (`n = 15`), and CaDiCaL
     LRAT UNSAT proofs for `k = 4, 5, 6`.
  9. Positive control for the generalized `(n, k)` certifier (`certify_n11.py`): certifies all
     four 6-regular 9-vertex graphs at `k = 3`, both with the default split and with every
     `|U| = 3` case forced through `TRI3` clauses, verifying that all 8 runs return `SAT` with
     witnesses accepted by `check_witness`.
 10. Verifies the 8-regular 12-vertex settlement data (`certify_n12_reg8.py`): re-enumerates
     all 94 simple cubic 12-vertex complements (85 connected + 9 disconnected, matching OEIS
     A002851), verifies the 6 LEAN Theorem 20 claw-free split and 1-to-1 isomorphism + orbit
     bijection against `data/results_n12_reg8.jsonl.gz` (88/88 `LRAT_UNSAT`, 303 `K_3 u K_1` +
     2 `K_3 u K_3` = 305 orbits, 97,934,219 LRAT adds, `cake_lpr_checked = True`), and runs
     the `n = 12, k = 4` `K_3 u K_1` positive control (`SAT` + `check_witness` PASS).
 11. Verifies the explicit `6k - 11` interlocking family (`interlocking.py`): interlocking
     trap-obstruction hypotheses for `k = 4` and `k = 6..30`, exhaustive `check_witness`
     verification for `k = 4` (`n = 13`, `88,973` matchings), and CaDiCaL LRAT UNSAT proofs
     for `k = 4, 6`.

When the environment variable `CAKE_LPR` is set to the `cake_lpr` executable, every LRAT proof in
steps 5–8 and 11 is also verified by `cake_lpr` (accepting ONLY the exact stdout line `s VERIFIED UNSAT`).

By default deletes each temporary `.cnf`/`.lrat` file immediately after verification succeeds
so disk usage stays negligible. Pass `--keep-lrat DIR` to retain `.cnf` and `.lrat.gz` files.
Uses at most 4 worker processes (`--jobs N`, capped at 4 by default).
"""
import argparse
import gzip
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import deque
from itertools import combinations
from multiprocessing import Pool

BASE = os.path.dirname(os.path.abspath(__file__))
if BASE not in sys.path:
    sys.path.insert(0, BASE)

import certify_n11
import certify_n12_reg8
import certify_sec9_11
import gen
import interlocking
import kg
import smalltight

OEIS_A001349 = {3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117}

# Worker globals (initialized via Pool initializer)
_LRAT_CHECK = None
_WORK_DIR = None
_KEEP_DIR = None
_CAKE_LPR = None


def _init_worker(lrat_check_bin, work_dir, keep_dir, cake_lpr=None):
    global _LRAT_CHECK, _WORK_DIR, _KEEP_DIR, _CAKE_LPR
    _LRAT_CHECK = lrat_check_bin
    _WORK_DIR = work_dir
    _KEEP_DIR = keep_dir
    _CAKE_LPR = cake_lpr


def verify_cake_lpr(cake_lpr, cnf_path, lrat_path):
    """Run cake_lpr; accept ONLY exact stdout line 's VERIFIED UNSAT' (cake_lpr exits 0 on reject)."""
    chk = subprocess.run([cake_lpr, cnf_path, lrat_path], capture_output=True, text=True)
    lines = [ln.strip() for ln in chk.stdout.splitlines()]
    if chk.returncode != 0 or "s VERIFIED UNSAT" not in lines:
        raise RuntimeError(
            f"cake_lpr REJECTED {cnf_path} {lrat_path}: rc={chk.returncode} "
            f"stdout={chk.stdout[:200]!r} stderr={chk.stderr[:200]!r}"
        )


def open_results(n):
    gz_path = os.path.join(BASE, "data", f"results{n}.jsonl.gz")
    raw_path = os.path.join(BASE, f"results{n}.jsonl")
    if os.path.exists(gz_path):
        return gzip.open(gz_path, "rt", encoding="utf-8")
    if os.path.exists(raw_path):
        return open(raw_path, "r", encoding="utf-8")
    raise FileNotFoundError(f"Neither {gz_path} nor {raw_path} found.")


def parse_edges(n, estr):
    edges = []
    seen = set()
    for tok in estr.split(","):
        if not tok:
            continue
        a_s, b_s = tok.split("-")
        a, b = int(a_s), int(b_s)
        assert 0 <= a < n and 0 <= b < n and a != b
        e = (a, b) if a < b else (b, a)
        assert e not in seen
        seen.add(e)
        edges.append(e)
    return edges


def adj_bitmask(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def check_connected_and_bipartite(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    col = [-1] * n
    col[0] = 0
    q = deque([0])
    bip = True
    while q:
        u = q.popleft()
        for v in adj[u]:
            if col[v] == -1:
                col[v] = 1 - col[u]
                q.append(v)
            elif col[v] == col[u]:
                bip = False
    assert all(c != -1 for c in col), "disconnected graph"
    if bip:
        assert all(col[a] != col[b] for a, b in edges)
    return bip, col if bip else None


def min_vertex_cover(n, edges):
    for sz in range(n + 1):
        for comb in combinations(range(n), sz):
            s = set(comb)
            if all(u in s or v in s for u, v in edges):
                return sz
    return n


def find_iso_perm(adj1, adj2, n):
    deg1 = [bin(adj1[i]).count("1") for i in range(n)]
    deg2 = [bin(adj2[i]).count("1") for i in range(n)]
    order = sorted(range(n), key=lambda i: -deg1[i])
    used = [False] * n
    p = [-1] * n

    def rec(idx):
        if idx == n:
            return True
        u = order[idx]
        du = deg1[u]
        for v in range(n):
            if used[v] or deg2[v] != du:
                continue
            ok = True
            for k in range(idx):
                u2 = order[k]
                v2 = p[u2]
                if ((adj1[u] >> u2) & 1) != ((adj2[v] >> v2) & 1):
                    ok = False
                    break
            if ok:
                p[u] = v
                used[v] = True
                if rec(idx + 1):
                    return True
                used[v] = False
                p[u] = -1
        return False

    assert rec(0), "isomorphism not found"
    return p


def run_lrat_job(job):
    tag, n, estr, k = job
    edges = parse_edges(n, estr)
    cnf_path = os.path.join(_WORK_DIR, f"{tag}.cnf")
    lrat_path = os.path.join(_WORK_DIR, f"{tag}.lrat")
    t0 = time.time()
    try:
        st, _ = kg.bad_profile(n, edges, k, timeout=600, cnf_path=cnf_path, lrat_path=lrat_path)
        if st != "UNSAT":
            raise RuntimeError(f"{tag}: expected UNSAT at k={k}, got {st}")
        chk = subprocess.run([_LRAT_CHECK, cnf_path, lrat_path], capture_output=True, text=True)
        if chk.returncode != 0:
            raise RuntimeError(f"{tag}: lrat_check failed: {chk.stderr}")
        if _CAKE_LPR:
            verify_cake_lpr(_CAKE_LPR, cnf_path, lrat_path)
        if _KEEP_DIR:
            os.makedirs(_KEEP_DIR, exist_ok=True)
            shutil.copy2(cnf_path, os.path.join(_KEEP_DIR, f"{tag}.cnf"))
            with open(lrat_path, "rb") as fin, gzip.open(
                os.path.join(_KEEP_DIR, f"{tag}.lrat.gz"), "wb", compresslevel=6
            ) as fout:
                shutil.copyfileobj(fin, fout)
    finally:
        for p in (cnf_path, lrat_path):
            if os.path.exists(p):
                os.unlink(p)
    return tag, time.time() - t0


def parse_witness_stdout(s):
    m = re.search(r"records=(\d+)\s+total_matchings_checked=(\d+)", s)
    if not m:
        raise RuntimeError(f"Unexpected check_witness output: {s!r}")
    return int(m.group(1)), int(m.group(2))


def main():
    ap = argparse.ArgumentParser(description="Regenerate and verify all computed certificates.")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel worker processes (default: 4)")
    ap.add_argument("--keep-lrat", default=None, help="Optional directory to retain CNF + .lrat.gz")
    args = ap.parse_args()

    t_start = time.time()
    cadical_bin = kg.find_cadical()
    cake_lpr = os.environ.get("CAKE_LPR") or None
    print(f"Using CaDiCaL: {cadical_bin} (cake_lpr: {cake_lpr or 'OFF'})", flush=True)

    with tempfile.TemporaryDirectory(prefix="certify_all_") as tmpdir:
        check_witness_bin = os.path.join(tmpdir, "check_witness")
        lrat_check_bin = os.path.join(tmpdir, "lrat_check")
        lrat_work = os.path.join(tmpdir, "lrat_work")
        os.makedirs(lrat_work, exist_ok=True)

        # 1. Compile independent C checkers cleanly.
        for src, dst in [
            (os.path.join(BASE, "check_witness.c"), check_witness_bin),
            (os.path.join(BASE, "lrat_check.c"), lrat_check_bin),
        ]:
            res = subprocess.run(
                ["cc", "-O3", "-Wall", "-Wextra", "-Werror", "-o", dst, src],
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Failed compiling {src}:\n{res.stderr}")
        print("[1/11] Compiled check_witness.c and lrat_check.c (-Wall -Wextra -Werror clean).", flush=True)

        # 2. Load all 12,111 connected graphs on 3 <= n <= 8 and check basic properties.
        by_n = {}
        total_graphs = 0
        bip_counts = {n: 0 for n in range(3, 9)}
        k_counts = {n: {1: 0, 2: 0, 3: 0} for n in range(3, 9)}
        le7_wit_lines = []
        n8_wit_lines = []
        le7_lrat_jobs = []
        le7_lean_k2_upper_only = 0
        le7_lean_k2_vc_only = 0
        le7_lean_k2_both = 0
        le7_lean_k3_upper = 0
        le7_lean_k3_card = 0
        le7_lrat_k2_twohigh = 0

        for n in range(3, 9):
            recs = []
            with open_results(n) as f:
                for idx, line in enumerate(f):
                    r = json.loads(line)
                    edges = parse_edges(n, r["e"])
                    bip, col = check_connected_and_bipartite(n, edges)
                    K = r["K"]
                    assert bip == (K == 1), f"n={n} idx={idx}: bip={bip} != (K==1) with K={K}"
                    if bip:
                        bip_counts[n] += 1
                    k_counts[n][K] += 1
                    recs.append((idx, r["e"], edges, K, r["w"]))
                    if K >= 2:
                        assert r["w"] is not None
                        lstr = "; ".join(f"{i}:" + " ".join(map(str, row)) for i, row in enumerate(r["w"]))
                        rec = f"GRAPH n={n} k={K-1} edges={r['e']}\nLISTS {lstr}\n"
                        if n <= 7:
                            le7_wit_lines.append(rec)
                        else:
                            n8_wit_lines.append(rec)
                    if n <= 7:
                        if K == 1:
                            le7_lrat_jobs.append((f"n{n}_i{idx:04d}_k1", n, r["e"], 1))
                        elif K == 2:
                            degs = [0] * n
                            for a, b in edges:
                                degs[a] += 1
                                degs[b] += 1
                            ok_upper = max(degs) <= 3
                            ok_vc = min_vertex_cover(n, edges) <= 3
                            if ok_upper or ok_vc:
                                if ok_upper and ok_vc:
                                    le7_lean_k2_both += 1
                                elif ok_upper:
                                    le7_lean_k2_upper_only += 1
                                else:
                                    le7_lean_k2_vc_only += 1
                            else:
                                if sum(1 for d in degs if d >= 4) <= 2:
                                    le7_lrat_k2_twohigh += 1
                                le7_lrat_jobs.append((f"n{n}_i{idx:04d}_k2", n, r["e"], 2))
                        else:
                            if n <= 6:
                                le7_lean_k3_upper += 1
                            else:
                                le7_lean_k3_card += 1
            assert len(recs) == OEIS_A001349[n], f"n={n}: got {len(recs)}, expected {OEIS_A001349[n]}"
            by_n[n] = recs
            total_graphs += len(recs)

        assert total_graphs == 12111
        print(
            f"[2/11] Loaded {total_graphs} connected graphs (n=3..8, OEIS A001349 exact; "
            f"bipartite K=1: {sum(bip_counts.values())}, all 2-colorings verified).",
            flush=True,
        )

        # 3. Verify all 11,859 lower-bound witnesses for n <= 8 via check_witness.
        p7 = os.path.join(tmpdir, "witnesses_le7.txt")
        p8 = os.path.join(tmpdir, "witnesses_8.txt")
        with open(p7, "w") as f:
            f.writelines(le7_wit_lines)
        with open(p8, "w") as f:
            f.writelines(n8_wit_lines)
        r7 = subprocess.run([check_witness_bin, p7], capture_output=True, text=True, check=True)
        r8 = subprocess.run([check_witness_bin, p8], capture_output=True, text=True, check=True)
        rec7, m7 = parse_witness_stdout(r7.stdout)
        rec8, m8 = parse_witness_stdout(r8.stdout)
        assert rec7 == 924 and rec8 == 10935 and rec7 + rec8 == 11859
        print(
            f"[3/11] Verified {rec7 + rec8} lower-bound witnesses (n<=7: {rec7}, n=8: {rec8}; "
            f"total matchings checked: {m7 + m8}).",
            flush=True,
        )

        # 4. Verify extra witness files (r9, sec11, sharp_twohighdeg_k2) if present.
        extra_summary = []
        for label, fname, expected_recs in [
            ("r9", "r9_witnesses.txt", 4),
            ("sec11", "sec11_witnesses.txt", 9),
            ("twohighdeg_k2", "sharp_twohighdeg_k2.wit", 1),
        ]:
            cand = None
            for sub in ("data", "certs"):
                p = os.path.join(BASE, sub, fname)
                if os.path.exists(p):
                    cand = p
                    break
            if cand is not None:
                res = subprocess.run([check_witness_bin, cand], capture_output=True, text=True, check=True)
                rc, mc = parse_witness_stdout(res.stdout)
                assert rc == expected_recs, f"{fname}: got {rc}, expected {expected_recs}"
                extra_summary.append(f"{label}={rc} ({mc} matchings)")
        print(f"[4/11] Extra witnesses verified: {', '.join(extra_summary) or 'none present'}.", flush=True)

        # 5. Regenerate and LRAT-check all 550 directly LRAT-checked n <= 7 upper bounds.
        le7_lean_k2 = le7_lean_k2_upper_only + le7_lean_k2_vc_only + le7_lean_k2_both
        le7_lean_k3 = le7_lean_k3_upper + le7_lean_k3_card
        assert len(le7_lrat_jobs) == 550, f"expected 550 n<=7 LRAT jobs, got {len(le7_lrat_jobs)}"
        assert (
            le7_lean_k2_upper_only == 40
            and le7_lean_k2_vc_only == 227
            and le7_lean_k2_both == 33
            and le7_lean_k2 == 300
            and le7_lean_k3_upper == 6
            and le7_lean_k3_card == 138
            and le7_lean_k3 == 144
            and le7_lrat_k2_twohigh == 216
        )
        t5 = time.time()
        keep_le7 = os.path.join(args.keep_lrat, "lrat_le7") if args.keep_lrat else None
        with Pool(
            processes=args.jobs,
            initializer=_init_worker,
            initargs=(lrat_check_bin, lrat_work, keep_le7, cake_lpr),
        ) as pool:
            done = 0
            for _ in pool.imap_unordered(run_lrat_job, le7_lrat_jobs):
                done += 1
        print(
            f"[5/11] Regenerated & LRAT-checked {done} proofs for n<=7 in {time.time()-t5:.1f}s "
            f"(70 K=1 bipartite [also Bipartite.lean] + 480 K=2 [216 also TwoHighDeg.lean, "
            f"264 LRAT-only]; omitted 444 LEAN: 300 K=2 [40 Upper.lean only, 227 VertexCover.lean "
            f"only, 33 both] + 144 K=3 [6 Upper.lean on n<=6, 138 Card.lean on n=7]).",
            flush=True,
        )

        # 6. Build n=8 maximal K<=2 graphs, verify all 7,349 K=2 embeddings, and LRAT-check all 308 non-LEAN.
        t6 = time.time()
        Kmap = {}
        Emap = {}
        n8_recs = []
        for idx, estr, edges, K, _ in by_n[8]:
            adj = adj_bitmask(8, edges)
            key = gen.canon(adj, 8)
            assert key not in Kmap, "duplicate isomorphism class on n=8"
            Kmap[key] = K
            Emap[key] = (idx, adj, edges, estr)
            n8_recs.append((idx, key, adj, edges, K))

        max_keys = []
        next_edge = {}
        for key, K in Kmap.items():
            if K > 2:
                continue
            idx, adj, edges, estr = Emap[key]
            found = None
            for a in range(8):
                for b in range(a + 1, 8):
                    if not ((adj[a] >> b) & 1):
                        adj[a] |= 1 << b
                        adj[b] |= 1 << a
                        key2 = gen.canon(adj, 8)
                        if Kmap[key2] <= 2:
                            found = (key2, list(adj))
                        adj[a] ^= 1 << b
                        adj[b] ^= 1 << a
                        if found is not None:
                            break
                if found is not None:
                    break
            if found is None:
                max_keys.append(key)
            else:
                next_edge[key] = found

        max_keys.sort(key=lambda k: Emap[k][0])
        assert len(max_keys) == 309, f"expected 309 maximal K<=2 graphs on n=8, got {len(max_keys)}"
        max_id_of_key = {k: i for i, k in enumerate(max_keys)}
        max_edge_sets = [set(Emap[k][2]) for k in max_keys]

        memo = {}

        def get_embed(key):
            if key in memo:
                return memo[key]
            if key in max_id_of_key:
                res = (max_id_of_key[key], list(range(8)))
                memo[key] = res
                return res
            key2, adj_plus = next_edge[key]
            adj_target = Emap[key2][1]
            iso = find_iso_perm(adj_plus, adj_target, 8)
            mid, perm2 = get_embed(key2)
            comp = [perm2[iso[v]] for v in range(8)]
            memo[key] = (mid, comp)
            return mid, comp

        # Independently verify all 7,349 K=2 embeddings on n = 8.
        n8_k2_verified = 0
        for idx, key, adj, edges, K in n8_recs:
            if K != 2:
                continue
            mid, perm = get_embed(key)
            assert sorted(perm) == list(range(8)), "embedding is not a bijection"
            target_edges = max_edge_sets[mid]
            for a, b in edges:
                pa, pb = perm[a], perm[b]
                e = (pa, pb) if pa < pb else (pb, pa)
                assert e in target_edges, f"n=8 idx={idx}: edge {(a,b)} -> {e} missing in maximal {mid}"
            n8_k2_verified += 1
        assert n8_k2_verified == 7349, f"expected 7349 K=2 embeddings, got {n8_k2_verified}"

        # Classify the 309 maximal K<=2 graphs: 1 LEAN (tau=3) + 308 LRAT.
        n8_lrat_jobs = []
        n8_lean_max = 0
        for mid, key in enumerate(max_keys):
            idx, adj, edges, estr = Emap[key]
            if min_vertex_cover(8, edges) <= 3:
                n8_lean_max += 1
            else:
                n8_lrat_jobs.append((f"n8_max{mid:03d}_k2", 8, estr, 2))
        assert n8_lean_max == 1 and len(n8_lrat_jobs) == 308

        keep_n8 = os.path.join(args.keep_lrat, "lrat_n8") if args.keep_lrat else None
        with Pool(
            processes=args.jobs,
            initializer=_init_worker,
            initargs=(lrat_check_bin, lrat_work, keep_n8, cake_lpr),
        ) as pool:
            done8 = 0
            for _ in pool.imap_unordered(run_lrat_job, n8_lrat_jobs):
                done8 += 1
        print(
            f"[6/11] Verified {n8_k2_verified} n=8 K=2 embeddings and regenerated & LRAT-checked "
            f"{done8} maximal proofs (of 309; {n8_lean_max} LEAN tau=3) in {time.time()-t6:.1f}s.",
            flush=True,
        )

        # 7. Regenerate and LRAT-check all 14 Section 9 & 11 proofs.
        keep_sec9_11 = os.path.join(args.keep_lrat, "sec9_11") if args.keep_lrat else None
        n9, n11p, n11s, dt7 = certify_sec9_11.verify_sec9_11(
            lrat_check_bin, jobs=args.jobs, keep_dir=keep_sec9_11, cake_lpr=cake_lpr
        )
        done911 = n9 + n11p + n11s
        print(
            f"[7/11] Regenerated & LRAT-checked {done911} Section 9/11 proofs "
            f"({n9} sec9 fixed-shape probes + {n11p} sec11 plain + {n11s} sec11 twin-part symmetry) "
            f"in {dt7:.1f}s.",
            flush=True,
        )

        # 8. Verify SmallTight.G k (6k - 9 family): trap hypotheses k=4..30, check_witness k=4, LRAT k=4,5,6.
        t8 = time.time()
        for k_st in range(4, 31):
            inst_st = smalltight.build_smalltight(k_st)
            smalltight.check_trap_hypotheses(inst_st)
        inst_k4 = smalltight.build_smalltight(4)
        st_k4_wit = os.path.join(tmpdir, "smalltight_k4.wit")
        with open(st_k4_wit, "w") as f:
            f.write(smalltight.format_witness_record(inst_k4))
        st_wres = subprocess.run([check_witness_bin, st_k4_wit], capture_output=True, text=True, check=True)
        st_recs, st_m = parse_witness_stdout(st_wres.stdout)
        assert st_recs == 1, f"smalltight k=4 check_witness records={st_recs}"
        keep_st = os.path.join(args.keep_lrat, "smalltight") if args.keep_lrat else None
        st_lrat_done = 0
        for k_st in (4, 5, 6):
            inst_st = smalltight.build_smalltight(k_st)
            smalltight.verify_lrat_unsat(
                inst_st, lrat_check_bin, cadical_bin, cake_lpr=cake_lpr, keep_dir=keep_st
            )
            st_lrat_done += 1
        print(
            f"[8/11] Verified SmallTight 6k-9 family (k=4..30 trap hypotheses, k=4 check_witness "
            f"[{st_m} matchings], k=4,5,6 LRAT{' + cake_lpr' if cake_lpr else ''}) in {time.time()-t8:.1f}s.",
            flush=True,
        )

        # 9. Positive control: generalized certify_n11.py on all four 6-regular 9-vertex graphs at k = 3
        #    (both default split and forced TRI3).
        t9 = time.time()
        pos_ctrl_dir = os.path.join(tmpdir, "pos_ctrl_n9_k3")
        os.makedirs(pos_ctrl_dir, exist_ok=True)
        r9_specs = [("C9", [9]), ("C6_3", [6, 3]), ("C5_4", [5, 4]), ("C3_3_3", [3, 3, 3])]
        pos_ctrl_ok = 0
        for name, lens in r9_specs:
            n_g, h_edges = certify_n11.comp_cycles_h_edges(lens)
            assert n_g == 9
            for force_tri3 in (False, True):
                mode = "tri3" if force_tri3 else "default"
                rec = certify_n11.certify_single_graph(
                    f"pos_{name}_{mode}",
                    9,
                    3,
                    h_edges,
                    jobs=args.jobs,
                    out_dir=pos_ctrl_dir,
                    force_tri3=force_tri3,
                    cake_lpr=cake_lpr,
                    lrat_check_bin=lrat_check_bin,
                    check_witness_bin=check_witness_bin,
                )
                if rec["status"] != "SAT" or rec.get("check_witness_rc") != 0:
                    raise RuntimeError(f"Positive control FAILED for {name} ({mode}): {rec}")
                pos_ctrl_ok += 1
        assert pos_ctrl_ok == 8
        print(
            f"[9/11] Positive control PASS: all 4 6-regular 9-vertex graphs at k=3 returned SAT + "
            f"check_witness PASS in both default and forced-TRI3 modes (8/8 runs) in {time.time()-t9:.1f}s.",
            flush=True,
        )

        # 10. Verify 8-regular 12-vertex enumeration, shipped data bijection, and n=12 positive control.
        n12_dir = os.path.join(tmpdir, "n12_reg8_verify")
        os.makedirs(n12_dir, exist_ok=True)
        n12_sum = certify_n12_reg8.verify_shipped_data(
            cadical_bin, lrat_check_bin, check_witness_bin, cake_lpr, n12_dir
        )
        print(
            f"[10/11] Verified n=12 8-regular settlement data ({n12_sum['total_cubic']} cubic graphs: "
            f"{n12_sum['lean_thm20']} LEAN Thm 20 + {n12_sum['open_certified']} LRAT_UNSAT, "
            f"{n12_sum['k3k1_orbits']} K3K1 + {n12_sum['k3k3_orbits']} K3K3 = {n12_sum['total_orbits']} orbits, "
            f"{n12_sum['total_lrat_adds']:,} LRAT adds) + positive control PASS ({n12_sum['pos_ctrl_out']}) "
            f"in {n12_sum['elapsed_s']:.1f}s.",
            flush=True,
        )

        # 11. Verify InterlockingTight.G k (6k - 11 family): trap hypotheses k=4 and k=6..30,
        #     check_witness k=4 (88,973 matchings), and CaDiCaL LRAT k=4,6.
        t11 = time.time()
        for k_it in interlocking.valid_ks(30):
            inst_it = interlocking.build_interlocking(k_it)
            interlocking.check_interlocking_trap_hypotheses(inst_it)
        inst_it_k4 = interlocking.build_interlocking(4)
        it_k4_wit = os.path.join(tmpdir, "interlocking_k4.wit")
        with open(it_k4_wit, "w") as f:
            f.write(interlocking.format_witness_record(inst_it_k4))
        it_wres = subprocess.run([check_witness_bin, it_k4_wit], capture_output=True, text=True, check=True)
        it_recs, it_m = parse_witness_stdout(it_wres.stdout)
        assert it_recs == 1 and it_m == 88973, f"interlocking k=4 check_witness records={it_recs} matchings={it_m}"
        keep_it = os.path.join(args.keep_lrat, "interlocking") if args.keep_lrat else None
        it_lrat_done = 0
        for k_it in (4, 6):
            inst_it = interlocking.build_interlocking(k_it)
            interlocking.verify_lrat_unsat(
                inst_it, lrat_check_bin, cadical_bin, cake_lpr=cake_lpr, keep_dir=keep_it
            )
            it_lrat_done += 1
        print(
            f"[11/11] Verified InterlockingTight 6k-11 family (k=4,6..30 trap hypotheses, k=4 check_witness "
            f"[{it_m} matchings], k=4,6 LRAT{' + cake_lpr' if cake_lpr else ''}) in {time.time()-t11:.1f}s.",
            flush=True,
        )

        print("\n=== CERTIFICATION SUMMARY ===")
        print(f"connected_graphs_le8      = {total_graphs}")
        print(f"witnesses_checked_le8     = {rec7 + rec8} (n<=7: {rec7}, n=8: {rec8}; matchings: {m7 + m8})")
        print(
            f"lrat_checked_le7          = {done} (70 K=1 bipartite [also Bipartite.lean] + "
            f"480 K=2 [{le7_lrat_k2_twohigh} also TwoHighDeg.lean, {480 - le7_lrat_k2_twohigh} LRAT-only]; "
            f"omitted 444 LEAN: 300 K=2 [40 Upper.lean, 227 VertexCover.lean, 33 both] + "
            f"144 K=3 [6 Upper.lean, 138 Card.lean])"
        )
        print(f"n8_k2_embeddings_verified = {n8_k2_verified}")
        print(f"lrat_checked_n8_maximal   = {done8} (of 309 edge-maximal K<=2; {n8_lean_max} LEAN tau=3)")
        print(
            f"lrat_checked_sec9_11      = {done911} ({n9} sec9 fixed-shape probes + "
            f"{n11p} sec11 plain + {n11s} sec11 twin-part symmetry)"
        )
        print(f"lrat_checked_smalltight   = {st_lrat_done} (k=4,5,6; k=4..30 trap check; k=4 check_witness {st_m} matchings)")
        print(f"lrat_checked_interlocking = {it_lrat_done} (k=4,6; k=4,6..30 trap check; k=4 check_witness {it_m} matchings)")
        print(f"positive_control_n9_k3    = {pos_ctrl_ok}/8 (4 6-regular graphs x default + force_tri3)")
        print(
            f"n12_reg8_verified         = {n12_sum['total_cubic']} cubic ({n12_sum['lean_thm20']} LEAN + "
            f"{n12_sum['open_certified']} LRAT_UNSAT, {n12_sum['total_orbits']} orbits, "
            f"{n12_sum['total_lrat_adds']} adds; pos_ctrl: {n12_sum['pos_ctrl_out']})"
        )
        print(f"total_lrat_checked        = {done + done8 + done911 + st_lrat_done + it_lrat_done}")
        print(f"cake_lpr_checked          = {bool(cake_lpr)}")
        print(f"n8_lean_k1_bipartite      = {bip_counts[8]}")
        print(f"n8_lean_k3_card           = {k_counts[8][3]}")
        if extra_summary:
            print(f"extra_witnesses_checked   = {', '.join(extra_summary)}")
        print(f"elapsed_seconds           = {time.time() - t_start:.1f}")
        print("ALL CERTIFICATES VERIFIED")


if __name__ == "__main__":
    main()
