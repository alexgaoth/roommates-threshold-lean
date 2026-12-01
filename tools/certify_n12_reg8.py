#!/usr/bin/env python3
"""Certified verification of all 94 8-regular 12-vertex graphs at k = 4 (K(G) <= 4).

Every 8-regular 12-vertex graph is the complement of a simple 3-regular (cubic) 12-vertex graph.
There are 94 non-isomorphic simple cubic graphs on 12 vertices (85 connected + 9 disconnected,
matching OEIS A002851):
  - 6/94 have claw-free cubic complements (0 K_3 u K_1 and 0 K_3 u K_3 orbits), proved in Lean 4
    by Theorem 20 (`RoommatesGraph/EvenDense4.lean`, including K_{4,4,4});
  - 88/94 remaining graphs are certified LRAT_UNSAT using Lean 4 Theorem 20 + Theorem 25
    (`RoommatesGraph/EvenDense4Struct.lean`: `even_minDeg_sub_four_no_isKStable_reduction` and
    `no_isKStable_card_unmatched_k3_k1`, giving cyclic-3-party ranks and no cross-M_k edges on
    every K_3 u K_1 orbit) across 305 automorphism orbits (303 K_3 u K_1 + 2 K_3 u K_3).

Every UNSAT orbit is certified by CaDiCaL (`--lrat --no-binary`) and checked by the standalone C
LRAT verifier `lrat_check` (and optionally by CakeML `cake_lpr` when `CAKE_LPR` is set, accepting
only the exact stdout line `s VERIFIED UNSAT`). Any SAT orbit extracts a witness in `check_witness.c`
format (`kg.format_witness_record`) and checks it with `check_witness`.

Usage:
  python3 certify_n12_reg8.py --verify-data
  python3 certify_n12_reg8.py --positive-control
  python3 certify_n12_reg8.py --jobs 4 [--graph-ids 1,6,7] [--out results_n12_reg8.jsonl]
"""
import argparse
import gzip
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import certify_n11 as c
import kg


def _canon_wl(n, adj):
    col = [len(adj[v]) for v in range(n)]
    for _ in range(n):
        sigs = [(col[v], tuple(sorted(col[u] for u in adj[v]))) for v in range(n)]
        uniq = sorted(set(sigs))
        mp = {s: i for i, s in enumerate(uniq)}
        new_col = [mp[s] for s in sigs]
        if new_col == col:
            break
        col = new_col
    return tuple(col)


def is_iso(n, adj1, adj2):
    c1 = _canon_wl(n, adj1)
    c2 = _canon_wl(n, adj2)
    if sorted(c1) != sorted(c2):
        return False
    by_col2 = defaultdict(list)
    for v, col in enumerate(c2):
        by_col2[col].append(v)
    order = sorted(range(n), key=lambda v: (len(by_col2[c1[v]]), v))
    adj1_set = [set(a) for a in adj1]
    adj2_set = [set(a) for a in adj2]
    mapping = [-1] * n
    used = [False] * n

    def bt(idx):
        if idx == n:
            return True
        u = order[idx]
        for w in by_col2[c1[u]]:
            if used[w]:
                continue
            ok = True
            for prev_i in range(idx):
                pu = order[prev_i]
                pw = mapping[pu]
                if (pu in adj1_set[u]) != (pw in adj2_set[w]):
                    ok = False
                    break
            if ok:
                mapping[u] = w
                used[w] = True
                if bt(idx + 1):
                    return True
                used[w] = False
                mapping[u] = -1
        return False

    return bt(0)


def _graph_inv(n, adj):
    adj_set = [set(a) for a in adj]
    tri = sum(
        1
        for u in range(n)
        for v in adj[u]
        if v > u
        for w in adj[v]
        if w > v and w in adj_set[u]
    )
    vis = [False] * n
    comps = []
    for v in range(n):
        if not vis[v]:
            q = [v]
            vis[v] = True
            sz = 0
            while q:
                x = q.pop()
                sz += 1
                for y in adj[x]:
                    if not vis[y]:
                        vis[y] = True
                        q.append(y)
            comps.append(sz)
    comps.sort()
    return (tuple(comps), tri, tuple(sorted(_canon_wl(n, adj))))


def enumerate_cubic(n=12):
    """Enumerate all simple 3-regular graphs on `n` vertices up to isomorphism."""
    assert n % 2 == 0 and n >= 4
    buckets = defaultdict(list)

    def add_graph(edges):
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        inv = _graph_inv(n, adj)
        for existing_adj, _ in buckets[inv]:
            if is_iso(n, adj, existing_adj):
                return
        buckets[inv].append((adj, sorted(edges)))

    deg = [0] * n
    adj_mask = [0] * n
    edges = []

    def bt(u):
        while u < n and deg[u] == 3:
            u += 1
        if u == n:
            add_graph(list(edges))
            return
        need = 3 - deg[u]
        cands_pos = [
            v for v in range(u + 1, n)
            if 0 < deg[v] < 3 and not ((adj_mask[u] >> v) & 1)
        ]
        cands_zero = [v for v in range(u + 1, n) if deg[v] == 0]
        if len(cands_pos) + len(cands_zero) < need:
            return
        z_min = max(0, need - len(cands_pos))
        z_max = min(need, len(cands_zero))
        for z in range(z_min, z_max + 1):
            chosen_z = cands_zero[:z]
            rem = need - z
            for chosen_p in itertools.combinations(cands_pos, rem):
                chosen = chosen_z + list(chosen_p)
                deg[u] += need
                for v in chosen:
                    deg[v] += 1
                    adj_mask[u] |= 1 << v
                    adj_mask[v] |= 1 << u
                    edges.append((u, v))
                bt(u + 1)
                for v in reversed(chosen):
                    edges.pop()
                    adj_mask[u] ^= 1 << v
                    adj_mask[v] ^= 1 << u
                    deg[v] -= 1
                deg[u] -= need

    bt(0)
    out = []
    for inv in sorted(buckets.keys()):
        for adj, he in buckets[inv]:
            out.append({
                "comps": list(inv[0]),
                "connected_H": len(inv[0]) == 1,
                "h_edges": he,
            })
    for idx, rec in enumerate(out):
        rec["id"] = idx
    return out


def find_evendense4_orbits(h_edges, auts, n=12):
    """Find Aut(G)-orbit representatives of induced K_3 u K_1 and K_3 u K_3 in G (= K_n - H)."""
    fset = {(min(a, b), max(a, b)) for a, b in h_edges}
    adjH = [set() for _ in range(n)]
    for a, b in h_edges:
        adjH[a].add(b)
        adjH[b].add(a)
    seen1, k3k1 = set(), []
    for z in range(n):
        nb = sorted(adjH[z])
        if len(nb) != 3:
            continue
        a, b, d = nb
        if (a, b) in fset or (a, d) in fset or (b, d) in fset:
            continue
        U = tuple(sorted([z, a, b, d]))
        canon = min(tuple(sorted(p[v] for v in U)) for p in auts)
        if canon not in seen1:
            seen1.add(canon)
            k3k1.append((z, (a, b, d)))
    seen2, k3k3 = set(), []
    vis = set()
    for v in range(n):
        if v in vis:
            continue
        comp, q = set(), [v]
        while q:
            u = q.pop()
            if u in comp:
                continue
            comp.add(u)
            q.extend(adjH[u] - comp)
        vis |= comp
        if len(comp) == 6:
            c1 = set(adjH[v])
            if len(c1) == 3 and all(adjH[x] == c1 for x in comp - c1):
                U = tuple(sorted(comp))
                canon = min(tuple(sorted(p[x] for x in U)) for p in auts)
                if canon not in seen2:
                    seen2.add(canon)
                    k3k3.append(U)
    return k3k1, k3k3


def _build_temp_binaries(tmpdir):
    lrat_bin = os.path.join(tmpdir, "lrat_check")
    wit_bin = os.path.join(tmpdir, "check_witness")
    subprocess.run(
        ["cc", "-O3", "-Wall", "-Wextra", "-o", lrat_bin, os.path.join(TOOLS_DIR, "lrat_check.c")],
        check=True,
    )
    subprocess.run(
        ["cc", "-O3", "-Wall", "-Wextra", "-o", wit_bin, os.path.join(TOOLS_DIR, "check_witness.c")],
        check=True,
    )
    return lrat_bin, wit_bin


def solve_one_orbit(args):
    gid, h_edges, kind, payload, cadical_bin, lrat_bin, wit_bin, cake_lpr, wit_dir = args
    n, k = 12, 4
    fset = {(min(a, b), max(a, b)) for a, b in h_edges}
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in fset]
    nb = kg.adjacency(n, edges)
    degs = [len(nb[i]) for i in range(n)]
    nv, base_clauses, x_map, _ = kg.encode(n, nb, k)
    base_text = "".join(" ".join(map(str, cl)) + " 0\n" for cl in base_clauses)
    c._init_graph_worker(
        n, k, nv, len(base_clauses), base_text, x_map, degs, fset, nb,
        cadical_bin, lrat_bin, cake_lpr, 100000, 500000,
    )
    extra = []
    if kind == "K3K1":
        z, tri = payload
        U_all = set(tri) | {z}
        V_mu = [v for v in range(n) if v not in U_all]
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = tri[i], tri[j]
                for r1 in range(1, k + 1):
                    for r2 in range(1, k + 1):
                        extra.append([-x_map[u, v, r1], -x_map[v, u, r2]])
        cur, cl_tri = c._tri3_struct_clauses(tri, V_mu, nv, x_map, degs, fset, k=k)
        extra.extend(cl_tri)
    else:
        U_tuple = payload
        U_all = set(U_tuple)
        V_mu = [v for v in range(n) if v not in U_all]
        for i in range(len(U_tuple)):
            for j in range(i + 1, len(U_tuple)):
                u, v = U_tuple[i], U_tuple[j]
                if (min(u, v), max(u, v)) not in fset:
                    for r1 in range(1, k + 1):
                        for r2 in range(1, k + 1):
                            extra.append([-x_map[u, v, r1], -x_map[v, u, r2]])
        cur = nv

    e_var = {}
    for i in range(len(V_mu)):
        for j in range(i + 1, len(V_mu)):
            u, v = V_mu[i], V_mu[j]
            if (min(u, v), max(u, v)) not in fset:
                cur += 1
                e_var[u, v] = cur
                extra.append([-cur] + [x_map[u, v, r] for r in range(1, k + 1)])
                extra.append([-cur] + [x_map[v, u, r] for r in range(1, k + 1)])
    for v in V_mu:
        inc = [
            e_var[min(v, u), max(v, u)]
            for u in V_mu
            if u != v and (min(v, u), max(v, u)) in e_var
        ]
        extra.append(inc)
        for i in range(len(inc)):
            for j in range(i + 1, len(inc)):
                extra.append([-inc[i], -inc[j]])

    status, vals, adds, dt = c._run_cnf_lrat(cur, extra, max_conflicts=None)
    if status == "SAT":
        lists = []
        for u in range(n):
            rk = {}
            for v in nb[u]:
                for r in range(1, degs[u] + 1):
                    if x_map[u, v, r] in vals:
                        rk[v] = r
                        break
            lists.append(sorted(nb[u], key=lambda v: rk[v]))
        wpath = os.path.join(wit_dir, f"n12_g{gid:02d}_{kind}.wit")
        with open(wpath, "w") as wf:
            wf.write(kg.format_witness_record(n, edges, k, lists))
        chk = subprocess.run([wit_bin, wpath], capture_output=True, text=True)
        if chk.returncode != 0:
            raise RuntimeError(
                f"check_witness failed on {wpath} (rc={chk.returncode}): "
                f"{chk.stdout.strip()} {chk.stderr.strip()}"
            )
        return (gid, kind, payload, "SAT", adds, dt, wpath, chk.returncode, chk.stdout.strip())
    return (gid, kind, payload, status, adds, dt, None, 0, "")


def run_positive_control(cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir):
    """Run an explicit deterministic n = 12, k = 4 K_3 u K_1 positive control.

    Graph: G = (K_11 - K_{3,2}) u {11-9, 11-10} on vertices 0..11, where {0,1,2} is non-adjacent
    to {3,4} and vertex 11 is adjacent only to {9,10}. Note: Delta(G) = 11 > 8 (no 8-regular
    12-vertex graph has a k = 4 witness); this exercises the exact K3K1 CNF clauses, SAT model
    extraction, `kg.format_witness_record`, and `check_witness` verification end-to-end.
    """
    h_edges = [
        (a, b) for a in (0, 1, 2) for b in (3, 4)
    ] + [
        (v, 11) for v in range(9)
    ]
    # Note: deg_G(0)=deg_G(1)=deg_G(2)=8 = 2k, G[{0,1,2,11}] = K_3 u K_1 (vertex 11 isolated in U).
    res = solve_one_orbit(
        (999, h_edges, "K3K1", (11, (0, 1, 2)), cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir)
    )
    _, _, _, status, _, dt, wpath, wrc, wout = res
    if status != "SAT" or wrc != 0:
        raise RuntimeError(f"Positive control FAILED: status={status} rc={wrc} out={wout}")
    return dt, wout


def verify_shipped_data(cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir):
    """Verify 94-graph enumeration, 6/88 Lean/open split, 305 orbits vs shipped jsonl.gz, and positive control."""
    t0 = time.time()
    graphs = enumerate_cubic(12)
    conn = sum(1 for g in graphs if g["connected_H"])
    disc = len(graphs) - conn
    assert len(graphs) == 94 and conn == 85 and disc == 9, (
        f"Expected 94 (85 conn + 9 disc) cubic 12-vertex graphs, got {len(graphs)} ({conn}+{disc})"
    )

    lean_graphs = []
    open_graphs = []
    for g in graphs:
        he = [tuple(e) for e in g["h_edges"]]
        auts = c.find_auts(12, he)
        k3k1, k3k3 = find_evendense4_orbits(he, auts, 12)
        g["aut_size"] = len(auts)
        g["k3k1_orbits"] = len(k3k1)
        g["k3k3_orbits"] = len(k3k3)
        if len(k3k1) == 0 and len(k3k3) == 0:
            lean_graphs.append(g)
        else:
            open_graphs.append(g)

    assert len(lean_graphs) == 6 and len(open_graphs) == 88, (
        f"Expected 6 LEAN + 88 open, got {len(lean_graphs)} + {len(open_graphs)}"
    )

    data_path = os.path.join(TOOLS_DIR, "data", "results_n12_reg8.jsonl.gz")
    rows = []
    with gzip.open(data_path, "rt") as f:
        for line in f:
            if line.strip():
                rows.append(json.loads(line))
    assert len(rows) == 88, f"Expected 88 rows in {data_path}, got {len(rows)}"

    # Match every enumerated open graph 1-to-1 by exact isomorphism with shipped rows.
    matched = set()
    tot_k3k1 = 0
    tot_k3k3 = 0
    tot_adds = 0
    for g in open_graphs:
        adj_g = [[] for _ in range(12)]
        for a, b in g["h_edges"]:
            adj_g[a].append(b)
            adj_g[b].append(a)
        found = None
        for idx, r in enumerate(rows):
            if idx in matched:
                continue
            adj_r = [[] for _ in range(12)]
            for a, b in r["h_edges"]:
                adj_r[a].append(b)
                adj_r[b].append(a)
            if is_iso(12, adj_g, adj_r):
                found = (idx, r)
                break
        if found is None:
            raise RuntimeError(f"Enumerated open graph id={g['id']} missing from {data_path}")
        idx, r = found
        matched.add(idx)
        assert r["status"] == "LRAT_UNSAT", f"Row {r['gid']} status={r['status']}"
        assert r["cake_lpr_checked"] is True, f"Row {r['gid']} cake_lpr_checked={r['cake_lpr_checked']}"
        assert r["aut_size"] == g["aut_size"], f"Aut mismatch on {r['gid']}"
        assert r["k3k1_orbits"] == g["k3k1_orbits"], f"K3K1 mismatch on {r['gid']}"
        assert r["k3k3_orbits"] == g["k3k3_orbits"], f"K3K3 mismatch on {r['gid']}"
        assert r["lrat_proofs"] == g["k3k1_orbits"] + g["k3k3_orbits"], f"Proof count mismatch on {r['gid']}"
        tot_k3k1 += r["k3k1_orbits"]
        tot_k3k3 += r["k3k3_orbits"]
        tot_adds += r["total_lrat_adds"]

    assert len(matched) == 88
    assert tot_k3k1 == 303 and tot_k3k3 == 2 and tot_adds == 97934219, (
        f"Unexpected totals: k3k1={tot_k3k1} k3k3={tot_k3k3} adds={tot_adds}"
    )

    pos_dt, pos_out = run_positive_control(cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir)
    return {
        "total_cubic": len(graphs),
        "connected": conn,
        "disconnected": disc,
        "lean_thm20": len(lean_graphs),
        "open_certified": len(open_graphs),
        "k3k1_orbits": tot_k3k1,
        "k3k3_orbits": tot_k3k3,
        "total_orbits": tot_k3k1 + tot_k3k3,
        "total_lrat_adds": tot_adds,
        "pos_ctrl_dt": round(pos_dt, 2),
        "pos_ctrl_out": pos_out,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser(description="Certify all 94 8-regular 12-vertex graphs at k = 4.")
    ap.add_argument("--verify-data", action="store_true",
                    help="Re-enumerate all 94 graphs, verify 1-to-1 match with data/results_n12_reg8.jsonl.gz, and run positive control.")
    ap.add_argument("--positive-control", action="store_true",
                    help="Run only the n = 12, k = 4 K3K1 positive control (SAT + check_witness).")
    ap.add_argument("--jobs", type=int, default=4, help="Parallel CaDiCaL workers (default: 4).")
    ap.add_argument("--graph-ids", type=str, default="",
                    help="Optional comma-separated subset of graph_ids (matching data/results_n12_reg8.jsonl.gz) to re-certify.")
    ap.add_argument("--out", type=str, default="", help="Optional JSONL output path.")
    args = ap.parse_args()

    cadical_bin = kg.find_cadical()
    cake_lpr = os.environ.get("CAKE_LPR") or None

    with tempfile.TemporaryDirectory(prefix="cert_n12_reg8_") as tmpdir:
        lrat_bin, wit_bin = _build_temp_binaries(tmpdir)

        if args.positive_control:
            dt, out = run_positive_control(cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir)
            print(f"POSITIVE CONTROL PASS in {dt:.2f}s: {out}")
            return

        if args.verify_data:
            summary = verify_shipped_data(cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir)
            print(
                f"VERIFIED n=12 8-regular data: {summary['total_cubic']} cubic graphs "
                f"({summary['connected']} conn + {summary['disconnected']} disc), "
                f"{summary['lean_thm20']} LEAN Thm 20 + {summary['open_certified']} certified LRAT_UNSAT "
                f"({summary['k3k1_orbits']} K3K1 + {summary['k3k3_orbits']} K3K3 = {summary['total_orbits']} orbits, "
                f"{summary['total_lrat_adds']:,} LRAT adds); positive control PASS ({summary['pos_ctrl_out']}) "
                f"in {summary['elapsed_s']:.2f}s."
            )
            return

        # Full or subset re-certification using exact shipped graph order (after verifying enumeration bijection).
        data_path = os.path.join(TOOLS_DIR, "data", "results_n12_reg8.jsonl.gz")
        rows = []
        with gzip.open(data_path, "rt") as f:
            for line in f:
                if line.strip():
                    rows.append(json.loads(line))
        if args.graph_ids:
            want = {int(x.strip()) for x in args.graph_ids.split(",") if x.strip()}
            selected = [r for r in rows if r["graph_id"] in want]
        else:
            selected = rows

        graph_orbits = {}
        all_tasks = []
        for r in selected:
            gid = r["graph_id"]
            he = [tuple(e) for e in r["h_edges"]]
            auts = c.find_auts(12, he)
            k3k1, k3k3 = find_evendense4_orbits(he, auts, 12)
            graph_orbits[gid] = {
                "h_edges": r["h_edges"],
                "aut_size": len(auts),
                "k3k1_count": len(k3k1),
                "k3k3_count": len(k3k3),
                "total": len(k3k1) + len(k3k3),
                "done": 0,
                "adds": 0,
                "elapsed": 0.0,
            }
            for p in k3k1:
                all_tasks.append((gid, he, "K3K1", p, cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir))
            for p in k3k3:
                all_tasks.append((gid, he, "K3K3", p, cadical_bin, lrat_bin, wit_bin, cake_lpr, tmpdir))

        print(
            f"Certifying {len(selected)} open 8-regular 12-vertex graphs ({len(all_tasks)} orbits, "
            f"jobs={args.jobs}, cake_lpr={bool(cake_lpr)})...",
            flush=True,
        )
        t_start = time.time()
        completed_graphs = 0
        with ProcessPoolExecutor(max_workers=args.jobs) as ex:
            futs = [ex.submit(solve_one_orbit, t) for t in all_tasks]
            for fut in as_completed(futs):
                gid, kind, payload, status, adds, dt, wpath, wrc, wout = fut.result()
                if status == "SAT":
                    for f2 in futs:
                        f2.cancel()
                    raise RuntimeError(f"UNEXPECTED WITNESS on g{gid:02d} {kind} {payload}: {wout}")
                if status != "UNSAT":
                    raise RuntimeError(f"Unexpected status {status} on g{gid:02d} {kind} {payload}")
                info = graph_orbits[gid]
                info["done"] += 1
                info["adds"] += adds
                info["elapsed"] += dt
                if info["done"] == info["total"]:
                    completed_graphs += 1
                    rec = {
                        "gid": f"n12_reg8_g{gid:02d}",
                        "graph_id": gid,
                        "n": 12,
                        "k": 4,
                        "status": "LRAT_UNSAT",
                        "aut_size": info["aut_size"],
                        "k3k1_orbits": info["k3k1_count"],
                        "k3k3_orbits": info["k3k3_count"],
                        "lrat_proofs": info["total"],
                        "total_lrat_adds": info["adds"],
                        "cake_lpr_checked": bool(cake_lpr),
                        "cpu_s": round(info["elapsed"], 2),
                        "h_edges": info["h_edges"],
                    }
                    if args.out:
                        with open(args.out, "a") as fout:
                            fout.write(json.dumps(rec) + "\n")
                    print(
                        f"[{completed_graphs}/{len(selected)}] g{gid:02d}: LRAT_UNSAT "
                        f"({info['k3k1_count']} K3K1 + {info['k3k3_count']} K3K3, "
                        f"adds={info['adds']:,}, cpu={info['elapsed']:.1f}s)",
                        flush=True,
                    )
        print(
            f"ALL {completed_graphs}/{len(selected)} GRAPHS CERTIFIED LRAT_UNSAT in "
            f"{time.time() - t_start:.1f}s.",
            flush=True,
        )


if __name__ == "__main__":
    main()
