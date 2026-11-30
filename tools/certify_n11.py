#!/usr/bin/env python3
"""LRAT-certified solver and independent enumerator cross-check for all 251 connected
edge-maximal graphs on n = 11, Delta <= 8, at k = 4.

Soundness of the maximal-M_4-matching + factor-critical cube-and-conquer split is formally proved
in Lean 4 (`RoommatesGraph/MaxDegBound.lean`: `no_isKStable_imp_exists_uncovered_max_good` and
`no_isKStable_card_unmatched_eq_three`) combined with graph-automorphism invariance
(`RoommatesGraph/Transport.lean`: `GraphBound.of_equiv`) and subgraph monotonicity
(`RoommatesGraph/Main.lean`: `graphThreshold_mono`, `graphThreshold_le_of_injective`).

Every UNSAT cube is certified by CaDiCaL (`--lrat --no-binary`) and independently checked by the
standalone C verifier `lrat_check`, deleting temporary `.cnf`/`.lrat` files immediately after each
check succeeds. If any cube is SAT, the witness is extracted and verified via `check_witness`.

Usage:
  python3 certify_n11.py --verify-enum --enum-only
  python3 certify_n11.py --verify-enum --jobs 4 [--only-regular] [--limit N] [--out results.jsonl]
"""
import argparse
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import enum_n11_max as em
import kg

LRAT_CHECK = os.path.join(TOOLS_DIR, "lrat_check")
CHECK_WITNESS = os.path.join(TOOLS_DIR, "check_witness")
LRAT_RE = re.compile(r"VERIFIED LRAT: cnf_clauses=(\d+) adds=(\d+) dels=(\d+)")


def ensure_binaries():
    """Compile standalone C verifiers `lrat_check` and `check_witness` if not already built."""
    for name in ("lrat_check", "check_witness"):
        bin_path = os.path.join(TOOLS_DIR, name)
        src_path = os.path.join(TOOLS_DIR, name + ".c")
        if not os.path.exists(bin_path):
            subprocess.run(
                ["cc", "-O3", "-Wall", "-Wextra", "-o", bin_path, src_path],
                check=True,
            )


def enumerate_251():
    """Return all 251 connected edge-maximal (n=11, Delta<=8) graphs deterministically."""
    conn_by_c = em.enumerate_connected(11)

    def int_partitions(n, min_part=3):
        def rec(rem, mn, cur):
            if rem == 0:
                yield tuple(cur)
                return
            for x in range(mn, rem + 1):
                if rem - x == 0 or rem - x >= x:
                    yield from rec(rem - x, x, cur + [x])
        yield from rec(n, min_part, [])

    graphs = []
    seen_canon = set()
    for part in int_partitions(11, 3):
        groups = []
        for c, g in itertools.groupby(part):
            cnt = len(list(g))
            groups.append((c, cnt, list(conn_by_c[c].values())))
        opts = [list(itertools.combinations_with_replacement(gl, cnt)) for c, cnt, gl in groups]
        for prod in itertools.product(*opts):
            h_edges = []
            off = 0
            for (c, cnt, _), chosen in zip(groups, prod):
                for es in chosen:
                    for a, b in es:
                        h_edges.append((min(off + a, off + b), max(off + a, off + b)))
                    off += c
            h_edges.sort()
            comps, degs = em.complement_components(11, h_edges)
            if len(comps) != 1:
                continue
            assert max(degs) <= 8
            h_deg = [0] * 11
            for a, b in h_edges:
                h_deg[a] += 1
                h_deg[b] += 1
            assert min(h_deg) >= 2
            assert all(h_deg[a] == 2 or h_deg[b] == 2 for a, b in h_edges)
            sig = em.canon(11, h_edges)
            assert sig not in seen_canon
            seen_canon.add(sig)
            graphs.append({
                "part": list(part),
                "mH": len(h_edges),
                "degs": degs,
                "h_edges": h_edges,
            })
    assert len(graphs) == 251, f"Expected 251 graphs, got {len(graphs)}"
    return graphs


def indep_verify_enumeration(graphs_251):
    """Second independent enumerator (subdivided multigraphs on B = {v : d_H(v) >= 3} + pure cycles,
    with independent Weisfeiler-Lehman individualization-refinement canonicalization).
    Shares zero code with `enum_n11_max.py`."""
    N = 11

    def indep_canon(edges):
        adj = [0] * N
        for a, b in edges:
            adj[a] |= (1 << b)
            adj[b] |= (1 << a)

        def refine(part):
            while True:
                new_part = []
                masks = [sum(1 << x for x in c) for c in part]
                for cell in part:
                    if len(cell) <= 1:
                        new_part.append(cell)
                        continue
                    groups = {}
                    for v in cell:
                        sig = tuple(bin(adj[v] & cm).count("1") for cm in masks)
                        groups.setdefault(sig, []).append(v)
                    for s in sorted(groups):
                        new_part.append(groups[s])
                if len(new_part) == len(part):
                    return new_part
                part = new_part

        def dfs(part):
            part = refine(part)
            if all(len(c) == 1 for c in part):
                pos = [0] * N
                for i, c in enumerate(part):
                    pos[c[0]] = i
                return tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a, b in edges))
            for idx, c in enumerate(part):
                if len(c) > 1:
                    best = None
                    for v in c:
                        rest = [x for x in c if x != v]
                        es = dfs(part[:idx] + [[v], rest] + part[idx + 1:])
                        if best is None or es < best:
                            best = es
                    return best

        return dfs([list(range(N))])

    def is_comp_conn(h_edges):
        hset = {(min(a, b), max(a, b)) for a, b in h_edges}
        vis = {0}
        stk = [0]
        while stk:
            u = stk.pop()
            for v in range(N):
                if v != u and v not in vis and (min(u, v), max(u, v)) not in hset:
                    vis.add(v)
                    stk.append(v)
        return len(vis) == N

    def cycle_parts(rem, mn=3):
        if rem == 0:
            yield ()
            return
        for c in range(mn, rem + 1):
            for rest in cycle_parts(rem - c, c):
                yield (c,) + rest

    all_canons = {}

    def record(edges):
        degs = [0] * N
        eset = set()
        for a, b in edges:
            assert 0 <= a < b < N and (a, b) not in eset
            eset.add((a, b))
            degs[a] += 1
            degs[b] += 1
        assert min(degs) >= 2 and all(degs[a] == 2 or degs[b] == 2 for a, b in eset)
        c = indep_canon(list(eset))
        if c not in all_canons:
            all_canons[c] = sorted(eset)

    for b in range(0, 5):
        rem_s = N - b
        thread_types = [
            (i, j, L)
            for i in range(b)
            for j in range(i, b)
            for L in range(2 if i == j else 1, rem_s + 1)
        ]

        def rec(t_idx, rem, degs_b, chosen):
            if all(d >= 3 for d in degs_b) and (rem == 0 or rem >= 3):
                for cycs in cycle_parts(rem):
                    edges = []
                    nxt = b
                    for i, j, L in chosen:
                        prev = i
                        for _ in range(L):
                            v = nxt
                            nxt += 1
                            edges.append((min(prev, v), max(prev, v)))
                            prev = v
                        edges.append((min(prev, j), max(prev, j)))
                    for cl in cycs:
                        vs = list(range(nxt, nxt + cl))
                        nxt += cl
                        for k_i in range(cl):
                            u, v = vs[k_i], vs[(k_i + 1) % cl]
                            edges.append((min(u, v), max(u, v)))
                    assert nxt == N
                    record(edges)
            if rem == 0 or t_idx == len(thread_types):
                return
            deficit = sum(max(0, 3 - d) for d in degs_b)
            if rem < (deficit + 1) // 2:
                return
            i, j, L = thread_types[t_idx]
            rec(t_idx + 1, rem, degs_b, chosen)
            if L <= rem:
                nd = list(degs_b)
                nd[i] += 1
                nd[j] += 1
                rec(t_idx, rem - L, nd, chosen + [(i, j, L)])

        rec(0, rem_s, [0] * b, [])

    conn = {c: es for c, es in all_canons.items() if is_comp_conn(es)}
    disc = {c: es for c, es in all_canons.items() if not is_comp_conn(es)}
    reg = {c: es for c, es in conn.items() if len(es) == 11}
    assert len(all_canons) == 253 and len(conn) == 251 and len(reg) == 6 and len(disc) == 2
    c251 = {indep_canon(g["h_edges"]) for g in graphs_251}
    assert len(c251) == 251 and c251 == set(conn.keys())
    print(
        "INDEPENDENT ENUMERATION CHECK PASS: 253 total "
        "(6 8-regular + 245 connected non-regular + 2 disconnected); "
        "exact 1-to-1 isomorphism bijection with enumerate_251().",
        flush=True,
    )


def find_auts(n, h_edges):
    """Compute exact Aut(H) = Aut(G) and verify every permutation preserves H."""
    h_set = set(h_edges)
    adj = [set() for _ in range(n)]
    for a, b in h_edges:
        adj[a].add(b)
        adj[b].add(a)
    degs = [len(adj[i]) for i in range(n)]
    col = list(degs)
    for _ in range(4):
        sigs = [(col[i], tuple(sorted(col[j] for j in adj[i]))) for i in range(n)]
        mp = {s: k for k, s in enumerate(sorted(set(sigs)))}
        col = [mp[s] for s in sigs]
    by_col = {}
    for i, c in enumerate(col):
        by_col.setdefault(c, []).append(i)
    auts = []
    perm = [-1] * n
    used = [False] * n
    order = sorted(range(n), key=lambda i: (len(by_col[col[i]]), -degs[i]))

    def rec(idx):
        if idx == n:
            auts.append(tuple(perm))
            return
        u = order[idx]
        for v in by_col[col[u]]:
            if used[v]:
                continue
            if all((order[k_i] in adj[u]) == (perm[order[k_i]] in adj[v]) for k_i in range(idx)):
                perm[u] = v
                used[v] = True
                rec(idx + 1)
                used[v] = False

    rec(0)
    for p in auts:
        assert len(set(p)) == n
        for a, b in h_edges:
            u, v = p[a], p[b]
            assert (min(u, v), max(u, v)) in h_set
    return auts


def has_covering_matching(U, Fset, degs):
    """True iff G[U] admits a matching covering every non-isolated deg-8 vertex of G[U]."""
    U_list = list(U)
    adjU = {u: [] for u in U_list}
    for i in range(len(U_list)):
        for j in range(i + 1, len(U_list)):
            a, b = U_list[i], U_list[j]
            if (min(a, b), max(a, b)) not in Fset:
                adjU[a].append(b)
                adjU[b].append(a)
    must = [u for u in U_list if degs[u] == 8 and adjU[u]]
    if not must:
        return True
    used = set()

    def rec(idx):
        while idx < len(must) and must[idx] in used:
            idx += 1
        if idx == len(must):
            return True
        u = must[idx]
        used.add(u)
        for v in adjU[u]:
            if v not in used:
                used.add(v)
                if rec(idx + 1):
                    return True
                used.remove(v)
        used.remove(u)
        return False

    return rec(0)


def pm_on_subset(verts, Fset):
    res = []

    def rec(vs, cur):
        if not vs:
            res.append(tuple(cur))
            return
        u = vs[0]
        for i in range(1, len(vs)):
            v = vs[i]
            if (min(u, v), max(u, v)) not in Fset:
                rec(vs[1:i] + vs[i + 1:], cur + [(u, v)])

    rec(list(verts), [])
    return res


def build_cubes(h_edges, auts):
    """Build complete, sound orbit-reduced list of U-cubes (|U|>=5), TRI3-cubes, and M4-cubes (|U|=3)."""
    n = 11
    Fset = {(min(a, b), max(a, b)) for a, b in h_edges}
    degs = [10 - sum(1 for a, b in h_edges if a == v or b == v) for v in range(n)]
    u_cubes = []
    tri3_Us = []
    legacy_tri_Us = []
    for u_sz in [3, 5, 7, 9, 11]:
        seen = set()
        for comb in itertools.combinations(range(n), u_sz):
            best = min(tuple(sorted(p[v] for v in comb)) for p in auts)
            if best not in seen:
                seen.add(best)
                V_mu = [v for v in range(n) if v not in best]
                if not pm_on_subset(V_mu, Fset):
                    continue
                if has_covering_matching(best, Fset, degs):
                    continue
                if u_sz == 3:
                    legacy_tri_Us.append(best)
                    a, b, c = best
                    # By Lean `no_isKStable_card_unmatched_eq_three`, |U|=3 must be a deg-8 triangle.
                    if ((a, b) not in Fset and (a, c) not in Fset and (b, c) not in Fset
                            and degs[a] == 8 and degs[b] == 8 and degs[c] == 8):
                        tri3_Us.append(best)
                else:
                    u_cubes.append(best)
    # For each deg-8 triangle orbit U, compute Aut(G)-orbit-reduced M4 matchings;
    # if <= 12 M4 orbits (high symmetry), dispatch individual M4 cubes directly, else collapsed TRI3 cube!
    tri3_cubes = []
    m4_cubes = []
    seen_m_tri = set()
    for U in tri3_Us:
        V_mu = [v for v in range(n) if v not in U]
        local_orbits = []
        for m in pm_on_subset(V_mu, Fset):
            best = min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in m)) for p in auts)
            if best not in seen_m_tri:
                seen_m_tri.add(best)
                local_orbits.append(best)
        if not local_orbits:
            continue
        if len(local_orbits) <= 12:
            m4_cubes.extend(local_orbits)
        else:
            tri3_cubes.append((U, local_orbits))
    seen_m = set()
    for U in legacy_tri_Us:
        V_mu = [v for v in range(n) if v not in U]
        for m in pm_on_subset(V_mu, Fset):
            best = min(tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in m)) for p in auts)
            seen_m.add(best)
    return u_cubes, tri3_cubes, m4_cubes, len(seen_m)


_G_NV = None
_G_BASE_LEN = None
_G_BASE_TEXT = None
_G_X = None
_G_DEGS = None
_G_FSET = None
_G_NB = None
_G_CADICAL = None


def _init_graph_worker(nv, base_len, base_text, x_map, degs, fset, nb, cadical_bin):
    global _G_NV, _G_BASE_LEN, _G_BASE_TEXT, _G_X, _G_DEGS, _G_FSET, _G_NB, _G_CADICAL
    _G_NV = nv
    _G_BASE_LEN = base_len
    _G_BASE_TEXT = base_text
    _G_X = x_map
    _G_DEGS = degs
    _G_FSET = fset
    _G_NB = nb
    _G_CADICAL = cadical_bin


def _run_cnf_lrat(nv, extra_clauses, timeout_s=90):
    fd_c, cnf_path = tempfile.mkstemp(prefix="n11_", suffix=".cnf")
    lrat_path = cnf_path + ".lrat"
    try:
        with os.fdopen(fd_c, "w") as f:
            f.write(f"p cnf {nv} {_G_BASE_LEN + len(extra_clauses)}\n")
            f.write(_G_BASE_TEXT)
            for c in extra_clauses:
                f.write(" ".join(map(str, c)) + " 0\n")
        t0 = time.time()
        res = subprocess.run(
            [_G_CADICAL, "-q", "--lrat", "--no-binary", "-t", str(timeout_s), cnf_path, lrat_path],
            capture_output=True, text=True,
        )
        dt_sol = time.time() - t0
        status = next((l[2:].strip() for l in res.stdout.splitlines() if l.startswith("s ")), "UNKNOWN")
        if status == "SATISFIABLE":
            vals = set()
            for l in res.stdout.splitlines():
                if l.startswith("v "):
                    for tok in l[2:].split():
                        v = int(tok)
                        if v > 0:
                            vals.add(v)
            return ("SAT", vals, 0, dt_sol)
        if status != "UNSATISFIABLE":
            return (status, None, 0, dt_sol)
        chk = subprocess.run([LRAT_CHECK, cnf_path, lrat_path], capture_output=True, text=True)
        if chk.returncode != 0:
            raise RuntimeError(f"lrat_check FAILED (rc={chk.returncode}): {chk.stdout} {chk.stderr}")
        m = LRAT_RE.search(chk.stdout)
        if not m:
            raise RuntimeError(f"Unexpected lrat_check output: {chk.stdout}")
        adds = int(m.group(2))
        return ("UNSAT", None, adds, time.time() - t0)
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)
        if os.path.exists(lrat_path):
            os.unlink(lrat_path)


def _tri3_struct_clauses(U, V_mu, nv_start, x, degs, Fset):
    """Clauses formally proved necessary by Lean `no_isKStable_card_unmatched_eq_three`."""
    a, b, c = U
    extra = []
    cyc = nv_start + 1
    for lit in (x[a, b, 1], x[b, c, 1], x[c, a, 1], x[a, c, 5], x[b, a, 5], x[c, b, 5]):
        extra.append([-cyc, lit])
    for lit in (x[a, c, 1], x[c, b, 1], x[b, a, 1], x[a, b, 5], x[c, a, 5], x[b, c, 5]):
        extra.append([cyc, lit])
    for u in U:
        for v in V_mu:
            if (min(u, v), max(u, v)) not in Fset:
                for r1 in range(1, min(4, degs[u]) + 1):
                    for r2 in range(1, min(4, degs[v]) + 1):
                        extra.append([-x[u, v, r1], -x[v, u, r2]])
    return cyc, extra


def _solve_cube_task(task):
    kind, obj = task
    x = _G_X
    degs = _G_DEGS
    Fset = _G_FSET
    nv = _G_NV
    if kind == "M4":
        m = obj
        used = {v for e in m for v in e}
        U = tuple(v for v in range(11) if v not in used)
        V_mu = sorted(used)
        extra = []
        for u, v in m:
            extra.append([x[u, v, r] for r in range(1, min(4, degs[u]) + 1)])
            extra.append([x[v, u, r] for r in range(1, min(4, degs[v]) + 1)])
        nv2, s_clauses = _tri3_struct_clauses(U, V_mu, nv, x, degs, Fset)
        extra.extend(s_clauses)
        st, vals, adds, dt = _run_cnf_lrat(nv2, extra, timeout_s=90)
        return (kind, obj, st, vals, adds, dt)

    if kind == "TRI3":
        U, fallback_m4 = obj
    else:
        U, fallback_m4 = obj, None

    V_mu = [v for v in range(11) if v not in U]
    pms = pm_on_subset(V_mu, Fset)
    extra = []
    me = {}
    for i in range(len(V_mu)):
        for j in range(i + 1, len(V_mu)):
            u, v = V_mu[i], V_mu[j]
            if (min(u, v), max(u, v)) not in Fset:
                nv += 1
                mv = nv
                me[(u, v)] = mv
                extra.append([-mv] + [x[u, v, r] for r in range(1, min(4, degs[u]) + 1)])
                extra.append([-mv] + [x[v, u, r] for r in range(1, min(4, degs[v]) + 1)])
    pvs = []
    for pm in pms:
        nv += 1
        pv = nv
        pvs.append(pv)
        for u, v in pm:
            extra.append([-pv, me[(u, v)]])
    extra.append(pvs)
    if kind == "TRI3":
        nv, s_clauses = _tri3_struct_clauses(U, V_mu, nv, x, degs, Fset)
        extra.extend(s_clauses)
        st, vals, adds, dt = _run_cnf_lrat(nv, extra, timeout_s=30)
    else:
        for i in range(len(U)):
            for j in range(i + 1, len(U)):
                a, b = U[i], U[j]
                if (min(a, b), max(a, b)) not in Fset:
                    for r1 in range(1, min(4, degs[a]) + 1):
                        for r2 in range(1, min(4, degs[b]) + 1):
                            extra.append([-x[a, b, r1], -x[b, a, r2]])
        st, vals, adds, dt = _run_cnf_lrat(nv, extra, timeout_s=90)
    if st == "UNKNOWN":
        tot_adds = 0
        tot_dt = dt
        fb_list = fallback_m4 if kind == "TRI3" else pms
        for pm in fb_list:
            used_pm = {v for e in pm for v in e}
            U_pm = tuple(v for v in range(11) if v not in used_pm)
            V_pm = sorted(used_pm)
            ex2 = []
            for u, v in pm:
                ex2.append([x[u, v, r] for r in range(1, min(4, degs[u]) + 1)])
                ex2.append([x[v, u, r] for r in range(1, min(4, degs[v]) + 1)])
            nv2 = _G_NV
            if kind == "TRI3":
                nv2, s2 = _tri3_struct_clauses(U_pm, V_pm, nv2, x, degs, Fset)
                ex2.extend(s2)
            else:
                for i in range(len(U_pm)):
                    for j in range(i + 1, len(U_pm)):
                        a, b = U_pm[i], U_pm[j]
                        if (min(a, b), max(a, b)) not in Fset:
                            for r1 in range(1, min(4, degs[a]) + 1):
                                for r2 in range(1, min(4, degs[b]) + 1):
                                    ex2.append([-x[a, b, r1], -x[b, a, r2]])
            st2, vals2, adds2, dt2 = _run_cnf_lrat(nv2, ex2, timeout_s=90)
            tot_dt += dt2
            if st2 == "SAT":
                return (kind, obj, "SAT", vals2, tot_adds, tot_dt)
            if st2 != "UNSAT":
                return (kind, obj, st2, None, tot_adds, tot_dt)
            tot_adds += adds2
        return (kind, obj, "UNSAT", None, tot_adds, tot_dt)
    return (kind, obj, st, vals, adds, dt)


def verify_and_save_witness(gid, nb, x, vals, out_dir, k=4):
    n = len(nb)
    edges = [(i, j) for i in range(n) for j in nb[i] if i < j]
    lists = []
    for i in range(n):
        d = len(nb[i])
        rk = {}
        for j in nb[i]:
            for r in range(1, d + 1):
                if x[i, j, r] in vals:
                    rk[j] = r
        lists.append(sorted(nb[i], key=lambda j: rk[j]))
    wit_path = os.path.join(out_dir, f"WITNESS_{gid}.txt")
    with open(wit_path, "w") as f:
        f.write(kg.format_witness_record(n, edges, k, lists))
    chk = subprocess.run([CHECK_WITNESS, wit_path], capture_output=True, text=True)
    if chk.returncode != 0:
        raise RuntimeError(
            f"check_witness rejected {wit_path} (rc={chk.returncode}): "
            f"{chk.stdout.strip()} {chk.stderr.strip()}"
        )
    return wit_path, chk.returncode, chk.stdout.strip()


def solve_graph(gid, g, jobs, cadical_bin, out_dir):
    t0 = time.time()
    h_edges = g["h_edges"]
    Fset = {(min(a, b), max(a, b)) for a, b in h_edges}
    edges = [(a, b) for a in range(11) for b in range(a + 1, 11) if (a, b) not in Fset]
    nb = kg.adjacency(11, edges)
    degs = [len(nb[i]) for i in range(11)]
    auts = find_auts(11, h_edges)
    u_cubes, tri3_cubes, m4_cubes, _ = build_cubes(h_edges, auts)

    nv, base_clauses, x, _ = kg.encode(11, nb, 4)
    base_text = "".join(" ".join(map(str, c)) + " 0\n" for c in base_clauses)
    tasks = [("U", U) for U in u_cubes] + [("TRI3", t) for t in tri3_cubes] + [("M4", m) for m in m4_cubes]

    total_adds = 0
    u_done = 0
    tri3_done = 0
    m4_done = 0
    with ProcessPoolExecutor(
        max_workers=jobs,
        initializer=_init_graph_worker,
        initargs=(nv, len(base_clauses), base_text, x, degs, Fset, nb, cadical_bin),
    ) as ex:
        futs = [ex.submit(_solve_cube_task, t) for t in tasks]
        for fut in as_completed(futs):
            kind, obj, st, vals, adds, dt = fut.result()
            if st == "SAT":
                wit_path, rc, out = verify_and_save_witness(gid, nb, x, vals, out_dir)
                return {
                    "gid": gid,
                    "status": "SAT",
                    "witness_path": wit_path,
                    "check_witness_rc": rc,
                    "check_witness_out": out,
                    "cube": [kind, str(obj)],
                    "mH": g["mH"],
                    "degs": g["degs"],
                    "h_edges": h_edges,
                    "elapsed_s": round(time.time() - t0, 2),
                }
            if st != "UNSAT":
                raise RuntimeError(f"Graph {gid} cube {kind} {obj} returned {st}!")
            total_adds += adds
            if kind == "U":
                u_done += 1
            elif kind == "TRI3":
                tri3_done += 1
            else:
                m4_done += 1

    return {
        "gid": gid,
        "status": "LRAT_UNSAT",
        "mH": g["mH"],
        "degs": g["degs"],
        "part": g["part"],
        "aut_size": len(auts),
        "u_cubes": u_done,
        "tri3_cubes": tri3_done,
        "m4_cubes": m4_done,
        "total_lrat_adds": total_adds,
        "h_edges": h_edges,
        "elapsed_s": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=4, help="Parallel CaDiCaL workers (capped at 4)")
    ap.add_argument("--verify-enum", action="store_true", help="Cross-check 253/251 enumeration via independent algorithm")
    ap.add_argument("--enum-only", action="store_true", help="Run enumeration (and --verify-enum) without solving")
    ap.add_argument("--only-regular", action="store_true", help="Certify only the 6 8-regular 11-vertex graphs")
    ap.add_argument("--limit", type=int, default=0, help="Stop after certifying N graphs")
    ap.add_argument("--out", default=os.path.join(TOOLS_DIR, "results_n11.jsonl"))
    args = ap.parse_args()
    if args.jobs > 4:
        args.jobs = 4

    graphs = enumerate_251()
    if args.verify_enum:
        indep_verify_enumeration(graphs)
    if args.enum_only:
        return

    ensure_binaries()
    cadical_bin = kg.find_cadical()

    scored = []
    for raw_idx, g in enumerate(graphs):
        auts = find_auts(11, g["h_edges"])
        u_c, tri3_c, m4_c, legacy_m4 = build_cubes(g["h_edges"], auts)
        is_reg = 0 if g["mH"] == 11 else 1
        scored.append(((is_reg, len(u_c) + legacy_m4, g["mH"], raw_idx), g, len(auts), len(u_c), len(tri3_c), len(m4_c)))
    scored.sort(key=lambda t: t[0])

    done = set()
    if os.path.exists(args.out):
        with open(args.out) as f:
            for line in f:
                if line.strip():
                    done.add(json.loads(line)["gid"])

    out_dir = os.path.dirname(os.path.abspath(args.out))
    print(f"Loaded 251 connected edge-maximal (n=11, Delta<=8) graphs. Already done: {len(done)}.", flush=True)
    t_all = time.time()
    ran = 0
    for idx, (_, g, aut_sz, nu, ntri, nm4) in enumerate(scored):
        gid = f"g{idx:03d}"
        if args.only_regular and g["mH"] != 11:
            continue
        if gid in done:
            continue
        if args.limit and ran >= args.limit:
            break
        rec = solve_graph(gid, g, args.jobs, cadical_bin, out_dir)
        with open(args.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
        ran += 1
        print(
            f"[{len(done)+ran:3d}/251] {gid} mH={g['mH']:2d} |Aut|={aut_sz:5d} "
            f"(U={nu:3d}, TRI3={ntri:3d}, M4={nm4:3d}) -> {rec['status']} "
            f"in {rec['elapsed_s']:6.2f}s (adds={rec.get('total_lrat_adds', 0):,})",
            flush=True,
        )
        if rec["status"] == "SAT":
            print(f"!!! WITNESS FOUND FOR {gid}: {rec['witness_path']} ({rec['check_witness_out']}) !!!", flush=True)
            sys.exit(0)

    print(f"Finished batch ({ran} graphs) in {time.time() - t_all:.1f}s.", flush=True)


if __name__ == "__main__":
    main()
