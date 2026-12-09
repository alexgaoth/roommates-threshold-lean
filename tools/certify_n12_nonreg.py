#!/usr/bin/env python3
"""Certified solver library for 12-vertex Delta(G) <= 8 graphs at k = 4.

Every pruning rule and added clause type follows from a NAMED public Lean theorem in
RoommatesGraph/:
  1. MaxDegBound.no_isKStable_imp_exists_uncovered_max_good & isKStable_union_of_covers_highDeg
     + Tri3Bound.no_isKStable_even_card_unmatched_ge_four:
       Existence of maximal M_4-matching mu_0 with even unmatched set U (|U| >= 4),
       PM on V \\ U in M_4, no edge inside U in M_4, and no matching in G[U] covering
       all non-isolated degree-8 vertices of G[U].
  2. Single-profile (p, mu_0) transport under Aut(G) (following the construction inside
     Transport.GraphBound.of_equiv, Transport.lean:35-73; note IsMaxGoodMatching.of_equiv
     is not itself a standalone named Lean lemma in the public repository):
       Automorphism orbit reduction on U, and orientation fixing on K_3 u K_1 whenever
       Stab_{Aut(G)}(U) contains an odd permutation of the triangle vertices.
  3. EvenDense5.isKStable_union_of_bipartite_unmatched:
       Prunes any U for which G[U] is bipartite.
  4. EvenDense5.isKStable_union_of_bipartite_cover_edges:
       Prunes any U admitting A <= U with B = U \\ A independent in G such that every
       a in A with deg_G(a) = 8 and an A-neighbor satisfies |A| <= |N_G(a) n B|.
  5. EvenDense4Struct.no_isKStable_card_unmatched_k3_k1 (combined with 1 and 3):
       Every surviving |U| = 4 set induces K_3 u K_1; its triangle vertices all have
       deg_G = 8, form a cyclic 3-party (rank 1 forward, rank 5 backward), and have
       no cross-M_4 edge to V \\ U.

CNF soundness note:
  The CNF encoding uses the exact variable semantics of public tools/kg.py (x[i,j,r],
  g[i,j,p], b[i,j,a,c]). Primary solve pass restricts the matching-blocked clauses to
  maximal matchings M_max <= AllMatchings(G). Since CNF(M_max) is a clause subset of
  CNF(AllMatchings) up to renaming of auxiliary Tseitin variables (g, b, cyc, e), any UNSAT
  LRAT proof of CNF(M_max) proves UNSAT of CNF(AllMatchings).
  If CNF(M_max) ever returns SAT or UNKNOWN, the solver automatically escalates to
  CNF(AllMatchings) (and splits on PMs of V \\ U if needed); UNKNOWN is always returned
  as UNKNOWN, never as UNSAT.

Proof-retention note:
  Each LRAT refutation is live-checked by lrat_check and, when CAKE_LPR is set, by
  HOL4-verified cake_lpr immediately after CaDiCaL exits, its SHA-256 hash is recorded,
  and the temporary .cnf and .lrat files are deleted. Proofs are deterministically
  reproducible with the same CaDiCaL binary, not archived on disk.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)
import certify_n11 as cn11
import kg

N = 12
K = 4
TWO_K = 8
ALL_MASK = (1 << N) - 1

CADICAL = os.environ.get("CADICAL") or kg.CADICAL
LRAT_CHECK = os.path.join(TOOLS_DIR, "lrat_check")
CHECK_WITNESS = os.path.join(TOOLS_DIR, "check_witness")
CAKE_LPR = os.environ.get("CAKE_LPR") or None
LRAT_RE = re.compile(r"VERIFIED LRAT: cnf_clauses=(\d+) adds=(\d+) dels=(\d+)")


def is_bipartite_sub(gadj, mask):
    col = {}
    rem = mask
    while rem:
        s = (rem & -rem).bit_length() - 1
        col[s] = 0
        st = [s]
        rem &= ~(1 << s)
        while st:
            u = st.pop()
            c = col[u]
            nb = gadj[u] & mask
            while nb:
                v = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                if v in col:
                    if col[v] == c:
                        return False
                else:
                    col[v] = 1 - c
                    rem &= ~(1 << v)
                    st.append(v)
    return True


def has_pm(gadj, mask):
    if mask == 0:
        return True
    if mask.bit_count() & 1:
        return False
    u = (mask & -mask).bit_length() - 1
    nb = gadj[u] & mask
    while nb:
        v = (nb & -nb).bit_length() - 1
        nb &= nb - 1
        if has_pm(gadj, mask & ~(1 << u) & ~(1 << v)):
            return True
    return False


def covers_req_matching(gadj, umask, req_mask):
    req = umask & req_mask
    if req == 0:
        return True
    u = (req & -req).bit_length() - 1
    nb = gadj[u] & umask
    while nb:
        v = (nb & -nb).bit_length() - 1
        nb &= nb - 1
        if covers_req_matching(
            gadj,
            umask & ~(1 << u) & ~(1 << v),
            req & ~(1 << u) & ~(1 << v),
        ):
            return True
    return False


def has_bipartite_cover_edges(gadj, umask, rmask):
    """Exact check for public Lean `EvenDense5.isKStable_union_of_bipartite_cover_edges`."""
    verts = [v for v in range(len(gadj)) if (umask >> v) & 1]
    u_sz = len(verts)
    found = False

    def bt(idx, b_mask, b_sz):
        nonlocal found
        if found:
            return
        a_mask = umask ^ b_mask
        a_sz = u_sz - b_sz
        ok = True
        tmp = a_mask & rmask
        while tmp:
            a = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if gadj[a] & a_mask:
                if (gadj[a] & b_mask).bit_count() < a_sz:
                    ok = False
                    break
        if ok:
            found = True
            return
        for j in range(idx, u_sz):
            v = verts[j]
            if (gadj[v] & b_mask) == 0:
                bt(j + 1, b_mask | (1 << v), b_sz + 1)
                if found:
                    return

    bt(0, 0, 0)
    return found


def build_enhanced_cubes(h_edges, auts, n=N, k=K):
    """Fast exact orbit-reduced cubes backed strictly by named public Lean theorems."""
    assert n % 2 == 0 and k >= 1, f"build_enhanced_cubes requires even n and k >= 1, got n={n}, k={k}"
    all_mask = (1 << n) - 1
    two_k = 2 * k
    hadj = [0] * n
    for u, v in h_edges:
        hadj[u] |= 1 << v
        hadj[v] |= 1 << u
    gadj = [all_mask ^ (1 << i) ^ hadj[i] for i in range(n)]
    degs = [gadj[i].bit_count() for i in range(n)]
    assert max(degs) <= two_k, f"Delta(G)={max(degs)} > 2k={two_k}"
    rmask = sum((1 << i) for i in range(n) if degs[i] == two_k)

    # Precompute bit-image tables for fast orbit marking (avoids O(|Aut| * C(n,u)) slowdown)
    cubes = []
    for u_sz in range(4, n + 1, 2):
        seen_masks = set()
        for comb in itertools.combinations(range(n), u_sz):
            umask = 0
            for v in comb:
                umask |= 1 << v
            if umask in seen_masks:
                continue
            # Mark entire Aut(G)-orbit of umask and pick canonical (lex-smallest tuple) rep
            best_comb = comb
            for p in auts:
                im = 0
                for v in comb:
                    im |= 1 << p[v]
                if im not in seen_masks:
                    seen_masks.add(im)
                    t = tuple(v for v in range(n) if (im >> v) & 1)
                    if t < best_comb:
                        best_comb = t
            best_mask = 0
            for v in best_comb:
                best_mask |= 1 << v

            if not has_pm(gadj, all_mask ^ best_mask):
                continue
            # Rule 1: MaxDegBound.isKStable_union_of_covers_highDeg
            req = 0
            tmp = best_mask & rmask
            while tmp:
                u = (tmp & -tmp).bit_length() - 1
                tmp &= tmp - 1
                if gadj[u] & best_mask:
                    req |= 1 << u
            if covers_req_matching(gadj, best_mask, req):
                continue
            # Rule 3: EvenDense5.isKStable_union_of_bipartite_unmatched
            if is_bipartite_sub(gadj, best_mask):
                continue
            # Rule 4: EvenDense5.isKStable_union_of_bipartite_cover_edges
            if has_bipartite_cover_edges(gadj, best_mask, rmask):
                continue

            if u_sz == 4:
                degs_u = [(v, (gadj[v] & best_mask).bit_count()) for v in best_comb]
                iso = [v for v, dv in degs_u if dv == 0]
                tri = tuple(sorted(v for v, dv in degs_u if dv == 2))
                assert len(iso) == 1 and len(tri) == 3, f"Unexpected |U|=4 shape: {degs_u}"
                # Rule 5: EvenDense4Struct.no_isKStable_card_unmatched_k3_k1
                if not all(degs[v] == two_k for v in tri):
                    continue
                cubes.append(("K3K1", (tri, iso[0])))
            else:
                cubes.append(("U", best_comb))
    return cubes


def has_odd_tri_aut(auts, tri, iso):
    """True iff some sigma in Aut(G) fixes iso, preserves tri as a set, and is an odd perm of tri."""
    a, b, c = tri
    tset = {a, b, c}
    for p in auts:
        if p[iso] == iso and {p[a], p[b], p[c]} == tset:
            if (p[a], p[b], p[c]) not in ((a, b, c), (b, c, a), (c, a, b)):
                return True
    return False


def encode_subset_matchings(n, nb, k, mus):
    """Exact kg.encode semantics with lazy gvar/bvar creation for any subset mus <= AllMatchings(G)."""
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

    g = {}

    def gvar(i, j, p):
        key = (i, j, p)
        if key not in g:
            v = new()
            g[key] = v
            d = len(nb[i])
            for r in range(1, d + 1):
                if p == i:
                    if r + k > d + 1:
                        clauses.append([-v, -x[i, j, r]])
                else:
                    clauses.append([-v, -x[i, j, r]] + [x[i, p, r2] for r2 in range(r + k, d + 1)])
        return g[key]

    b = {}

    def bvar(i, j, a, c):
        key = (i, j, a, c)
        if key not in b:
            v = new()
            b[key] = v
            clauses.append([-v, gvar(i, j, a)])
            clauses.append([-v, gvar(j, i, c)])
        return b[key]

    for mu in mus:
        lits = []
        for i in range(n):
            for j in nb[i]:
                if j > i and mu[i] != j:
                    lits.append(bvar(i, j, mu[i], mu[j]))
        clauses.append(lits)
    return nv, clauses, x


def build_cube_extra_clauses(kind, payload, nv, x, degs, fset, auts, n=N, k=K, fixed_pm=None):
    """Build Lean-backed extra clauses for one cube (either full PM encoding or a fixed_pm split)."""
    extra = []
    if kind == "K3K1":
        tri, iso = payload
        U = tuple(sorted(tri + (iso,)))
        V_mu = [v for v in range(n) if v not in U]
        # Maximality inside U
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = tri[i], tri[j]
                for r1 in range(1, k + 1):
                    for r2 in range(1, k + 1):
                        extra.append([-x[u, v, r1], -x[v, u, r2]])
        # Rule 5 (EvenDense4Struct.no_isKStable_card_unmatched_k3_k1) + Rule 6 (Transport odd aut)
        a, b, c = tri
        if fixed_pm is None and has_odd_tri_aut(auts, tri, iso):
            for lit in (x[a, b, 1], x[b, c, 1], x[c, a, 1], x[a, c, k + 1], x[b, a, k + 1], x[c, b, k + 1]):
                extra.append([lit])
            for u in tri:
                for v in V_mu:
                    if (min(u, v), max(u, v)) not in fset:
                        for r1 in range(1, min(k, degs[u]) + 1):
                            for r2 in range(1, min(k, degs[v]) + 1):
                                extra.append([-x[u, v, r1], -x[v, u, r2]])
            cur = nv
        else:
            cur, s_cl = cn11._tri3_struct_clauses(tri, V_mu, nv, x, degs, fset, k=k)
            extra.extend(s_cl)
    else:
        U = payload
        V_mu = [v for v in range(n) if v not in U]
        for i in range(len(U)):
            for j in range(i + 1, len(U)):
                u, v = U[i], U[j]
                if (min(u, v), max(u, v)) not in fset:
                    for r1 in range(1, min(k, degs[u]) + 1):
                        for r2 in range(1, min(k, degs[v]) + 1):
                            extra.append([-x[u, v, r1], -x[v, u, r2]])
        cur = nv

    if fixed_pm is not None:
        for u, v in fixed_pm:
            extra.append([x[u, v, r] for r in range(1, min(k, degs[u]) + 1)])
            extra.append([x[v, u, r] for r in range(1, min(k, degs[v]) + 1)])
    else:
        e_var = {}
        for i in range(len(V_mu)):
            for j in range(i + 1, len(V_mu)):
                u, v = V_mu[i], V_mu[j]
                if (min(u, v), max(u, v)) not in fset:
                    cur += 1
                    e_var[u, v] = cur
                    extra.append([-cur] + [x[u, v, r] for r in range(1, min(k, degs[u]) + 1)])
                    extra.append([-cur] + [x[v, u, r] for r in range(1, min(k, degs[v]) + 1)])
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
    return cur, extra


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_cnf_and_check(
    nv,
    base_len,
    base_text,
    extra_clauses,
    max_conflicts,
    run_cake=False,
    cadical_bin=CADICAL,
    lrat_bin=LRAT_CHECK,
    cake_bin=CAKE_LPR,
):
    """Run CaDiCaL with deterministic -c limit, hash LRAT proof, run lrat_check (+ optional cake_lpr), delete files."""
    fd, cnf_path = tempfile.mkstemp(prefix="f4c_", suffix=".cnf")
    lrat_path = cnf_path + ".lrat"
    try:
        with os.fdopen(fd, "w") as f:
            f.write(f"p cnf {nv} {base_len + len(extra_clauses)}\n")
            f.write(base_text)
            for cl in extra_clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        t0 = time.time()
        cmd = [cadical_bin, "-q", "--lrat", "--no-binary"]
        if max_conflicts is not None:
            cmd += ["-c", str(max_conflicts)]
        cmd += [cnf_path, lrat_path]
        res = subprocess.run(cmd, capture_output=True, text=True)
        sol_s = time.time() - t0
        status = next((l[2:].strip() for l in res.stdout.splitlines() if l.startswith("s ")), "UNKNOWN")
        if status == "SATISFIABLE":
            vals = set()
            for l in res.stdout.splitlines():
                if l.startswith("v "):
                    for tok in l[2:].split():
                        v = int(tok)
                        if v > 0:
                            vals.add(v)
            return {
                "status": "SAT",
                "vals": vals,
                "sol_s": sol_s,
                "lrat_s": 0.0,
                "cake_s": 0.0,
                "adds": 0,
                "sha256": None,
                "lrat_ok": False,
                "cake_ok": None,
            }
        if status != "UNSATISFIABLE":
            return {
                "status": "UNKNOWN",
                "vals": None,
                "sol_s": sol_s,
                "lrat_s": 0.0,
                "cake_s": 0.0,
                "adds": 0,
                "sha256": None,
                "lrat_ok": False,
                "cake_ok": None,
            }

        proof_hash = sha256_file(lrat_path)
        t1 = time.time()
        chk = subprocess.run([lrat_bin, cnf_path, lrat_path], capture_output=True, text=True)
        lrat_s = time.time() - t1
        if chk.returncode != 0:
            raise RuntimeError(f"lrat_check FAILED (rc={chk.returncode}): {chk.stdout} {chk.stderr}")
        m = LRAT_RE.search(chk.stdout)
        if not m:
            raise RuntimeError(f"Unexpected lrat_check output: {chk.stdout}")
        adds = int(m.group(2))

        cake_s = 0.0
        cake_ok = None
        if run_cake:
            t2 = time.time()
            ck = subprocess.run([cake_bin, cnf_path, lrat_path], capture_output=True, text=True)
            cake_s = time.time() - t2
            lines = [ln.strip() for ln in ck.stdout.splitlines()]
            if ck.returncode != 0 or "s VERIFIED UNSAT" not in lines:
                raise RuntimeError(
                    f"cake_lpr REJECTED proof (rc={ck.returncode}): {ck.stdout[:200]!r} {ck.stderr[:200]!r}"
                )
            cake_ok = True

        return {
            "status": "UNSAT",
            "vals": None,
            "sol_s": sol_s,
            "lrat_s": lrat_s,
            "cake_s": cake_s,
            "adds": adds,
            "sha256": proof_hash,
            "lrat_ok": True,
            "cake_ok": cake_ok,
        }
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)
        if os.path.exists(lrat_path):
            os.unlink(lrat_path)


def extract_and_verify_witness(gid, edges, nb, x, vals, out_dir, n=N, k=K):
    lists = []
    for i in range(n):
        d = len(nb[i])
        rk = {}
        for j in nb[i]:
            for r in range(1, d + 1):
                if x[i, j, r] in vals:
                    rk[j] = r
                    break
        lists.append(sorted(nb[i], key=lambda j: rk[j]))
    wpath = os.path.join(out_dir, f"WITNESS_{gid}.txt")
    with open(wpath, "w") as f:
        f.write(kg.format_witness_record(n, edges, k, lists))
    chk = subprocess.run([CHECK_WITNESS, wpath], capture_output=True, text=True)
    if chk.returncode != 0:
        raise RuntimeError(f"check_witness FAILED on {wpath}: {chk.stdout} {chk.stderr}")
    return wpath, chk.stdout.strip()


def certify_graph_enhanced(
    gid,
    h_edges,
    out_dir=TOOLS_DIR,
    max_conflicts=500000,
    all_conflicts=1000000,
    split_conflicts=1000000,
    cake_mode="none",  # "all", "none", or callable(gid, cube_idx, kind, adds_hint) -> bool
    cake_sample_prob=0.0,
    cake_rng=None,
    n=N,
    k=K,
):
    """Certify one graph on 1 worker process. Deterministic conflict limits; UNKNOWN stays UNKNOWN."""
    t0 = time.time()
    fset = {(min(a, b), max(a, b)) for a, b in h_edges}
    edges = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in fset]
    nb = kg.adjacency(n, edges)
    nb_set = [set(a) for a in nb]
    degs = [len(nb[i]) for i in range(n)]
    auts = cn11.find_auts(n, h_edges)
    cubes = build_enhanced_cubes(h_edges, auts, n=n, k=k)

    if len(cubes) == 0:
        return {
            "gid": gid,
            "n": n,
            "k": k,
            "edges": len(edges),
            "h_edges": [list(e) for e in h_edges],
            "degs": sorted(degs),
            "s": sum(1 for d in degs if d < 2 * k),
            "aut_size": len(auts),
            "status": "LEAN_ZERO_CUBES",
            "cubes": 0,
            "k3k1_cubes": 0,
            "u_cubes": 0,
            "proofs": 0,
            "split_cubes": 0,
            "clause_additions": 0,
            "proof_hashes": [],
            "lrat_checked": 0,
            "cake_checked": 0,
            "seconds": round(time.time() - t0, 3),
            "sol_s": 0.0,
            "lrat_s": 0.0,
            "cake_s": 0.0,
            "conflict_limits": {"max": max_conflicts, "all": all_conflicts, "split": split_conflicts},
            "modes_used": {},
        }

    all_mus = kg.matchings(n, nb)

    def is_max(mu):
        unm = [i for i in range(n) if mu[i] == i]
        for idx in range(len(unm)):
            u = unm[idx]
            for jdx in range(idx + 1, len(unm)):
                if unm[jdx] in nb_set[u]:
                    return False
        return True

    max_mus = [mu for mu in all_mus if is_max(mu)]
    base_cache = {}

    def get_base(mode):
        if mode not in base_cache:
            mus = max_mus if mode == "max" else all_mus
            nv, cl, x = encode_subset_matchings(n, nb, k, mus)
            txt = "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
            base_cache[mode] = (nv, len(cl), txt, x)
        return base_cache[mode]

    proof_hashes = []
    tot_adds = 0
    tot_proofs = 0
    lrat_checked = 0
    cake_checked = 0
    split_cubes = 0
    tot_sol_s = 0.0
    tot_lrat_s = 0.0
    tot_cake_s = 0.0
    modes_used = {}
    k3k1_cnt = sum(1 for c in cubes if c[0] == "K3K1")
    u_cnt = len(cubes) - k3k1_cnt
    any_unknown = False

    def want_cake():
        if cake_mode == "all":
            return True
        if cake_mode == "sample" and cake_rng is not None:
            return cake_rng.random() < cake_sample_prob
        return False

    for ci, (kind, payload) in enumerate(cubes):
        # Pass 1: maximal matchings (clause subset of AllMatchings up to auxiliary Tseitin variable renaming)
        nv, blen, btxt, x = get_base("max")
        cur, extra = build_cube_extra_clauses(kind, payload, nv, x, degs, fset, auts, n=n, k=k)
        do_cake = want_cake()
        r = run_cnf_and_check(cur, blen, btxt, extra, max_conflicts=max_conflicts, run_cake=do_cake)
        tot_sol_s += r["sol_s"]
        tot_lrat_s += r["lrat_s"]
        tot_cake_s += r["cake_s"]
        if r["status"] == "UNSAT":
            tot_adds += r["adds"]
            tot_proofs += 1
            lrat_checked += 1
            if r["cake_ok"]:
                cake_checked += 1
            proof_hashes.append({"cube": ci, "kind": kind, "mode": "max", "adds": r["adds"], "sha256": r["sha256"], "cake": bool(r["cake_ok"])})
            modes_used["max"] = modes_used.get("max", 0) + 1
            continue

        # Pass 2: escalate to AllMatchings (required if Pass 1 gave SAT or UNKNOWN)
        nv_a, blen_a, btxt_a, x_a = get_base("all")
        cur_a, extra_a = build_cube_extra_clauses(kind, payload, nv_a, x_a, degs, fset, auts, n=n, k=k)
        r2 = run_cnf_and_check(cur_a, blen_a, btxt_a, extra_a, max_conflicts=all_conflicts, run_cake=do_cake)
        tot_sol_s += r2["sol_s"]
        tot_lrat_s += r2["lrat_s"]
        tot_cake_s += r2["cake_s"]
        if r2["status"] == "SAT":
            wpath, wout = extract_and_verify_witness(gid, edges, nb, x_a, r2["vals"], out_dir, n=n, k=k)
            return {
                "gid": gid,
                "n": n,
                "k": k,
                "edges": len(edges),
                "h_edges": [list(e) for e in h_edges],
                "degs": sorted(degs),
                "s": sum(1 for d in degs if d < 2 * k),
                "aut_size": len(auts),
                "status": "SAT_WITNESS",
                "witness_path": wpath,
                "check_witness_out": wout,
                "cube": ci,
                "seconds": round(time.time() - t0, 3),
            }
        if r2["status"] == "UNSAT":
            tot_adds += r2["adds"]
            tot_proofs += 1
            lrat_checked += 1
            if r2["cake_ok"]:
                cake_checked += 1
            proof_hashes.append({"cube": ci, "kind": kind, "mode": "all", "adds": r2["adds"], "sha256": r2["sha256"], "cake": bool(r2["cake_ok"])})
            modes_used["all"] = modes_used.get("all", 0) + 1
            continue

        # Pass 3: deterministic split over PMs of V \ U (on AllMatchings)
        split_cubes += 1
        U = tuple(sorted(payload[0] + (payload[1],))) if kind == "K3K1" else payload
        V_mu = [v for v in range(n) if v not in U]
        pms = cn11.pm_on_subset(V_mu, fset)
        split_ok = True
        for pmi, pm in enumerate(pms):
            cur_s, extra_s = build_cube_extra_clauses(kind, payload, nv_a, x_a, degs, fset, auts, n=n, k=k, fixed_pm=pm)
            rs = run_cnf_and_check(cur_s, blen_a, btxt_a, extra_s, max_conflicts=split_conflicts, run_cake=do_cake)
            tot_sol_s += rs["sol_s"]
            tot_lrat_s += rs["lrat_s"]
            tot_cake_s += rs["cake_s"]
            if rs["status"] == "SAT":
                wpath, wout = extract_and_verify_witness(gid, edges, nb, x_a, rs["vals"], out_dir, n=n, k=k)
                return {
                    "gid": gid,
                    "n": n,
                    "k": k,
                    "edges": len(edges),
                    "h_edges": [list(e) for e in h_edges],
                    "degs": sorted(degs),
                    "s": sum(1 for d in degs if d < 2 * k),
                    "aut_size": len(auts),
                    "status": "SAT_WITNESS",
                    "witness_path": wpath,
                    "check_witness_out": wout,
                    "cube": ci,
                    "split_pm": pmi,
                    "seconds": round(time.time() - t0, 3),
                }
            if rs["status"] != "UNSAT":
                split_ok = False
                any_unknown = True
                break
            tot_adds += rs["adds"]
            tot_proofs += 1
            lrat_checked += 1
            if rs["cake_ok"]:
                cake_checked += 1
            proof_hashes.append({"cube": ci, "split": pmi, "kind": kind, "mode": "split_all", "adds": rs["adds"], "sha256": rs["sha256"], "cake": bool(rs["cake_ok"])})
        if split_ok:
            modes_used["split_all"] = modes_used.get("split_all", 0) + 1
        else:
            break

    status = "UNKNOWN" if any_unknown else "LRAT_UNSAT"
    return {
        "gid": gid,
        "n": n,
        "k": k,
        "edges": len(edges),
        "h_edges": [list(e) for e in h_edges],
        "degs": sorted(degs),
        "s": sum(1 for d in degs if d < 2 * k),
        "aut_size": len(auts),
        "status": status,
        "cubes": len(cubes),
        "k3k1_cubes": k3k1_cnt,
        "u_cubes": u_cnt,
        "proofs": tot_proofs,
        "split_cubes": split_cubes,
        "clause_additions": tot_adds,
        "proof_hashes": proof_hashes,
        "lrat_checked": lrat_checked,
        "cake_checked": cake_checked,
        "seconds": round(time.time() - t0, 3),
        "sol_s": round(tot_sol_s, 3),
        "lrat_s": round(tot_lrat_s, 3),
        "cake_s": round(tot_cake_s, 3),
        "conflict_limits": {"max": max_conflicts, "all": all_conflicts, "split": split_conflicts},
        "modes_used": modes_used,
    }


def run_positive_control(run_cake=True):
    """Three-part positive control required at the start of every batch part:
      1a) End-to-end cube pipeline control on 12-vertex Delta <= 2k bad graph K_{3,3,3} u K_3
          at k = 3 (Delta = 6 = 2k): exercises certify_graph_enhanced, find_auts,
          build_enhanced_cubes, covers_req_matching, is_bipartite_sub, has_bipartite_cover_edges,
          has_odd_tri_aut, CNF encoding, CaDiCaL, and check_witness.
      1b) Direct k = 4 K3K1 CNF control on 12-vertex K(G)=5 graph (K_11 - K_{3,2}) u {11-9, 11-10}
          (note: Delta = 11 > 8, so it tests k = 4 K3K1 extra clauses + witness extraction only).
      2) Corrupted LRAT proof: mutate one hint in a real UNSAT LRAT proof and assert BOTH
         lrat_check AND (if run_cake) cake_lpr REJECT it.
    """
    t0 = time.time()
    # Part 1a: End-to-end Delta <= 2k control via certify_graph_enhanced on K_{3,3,3} u K_3 (n=12, k=3)
    k333_k3_edges = {
        (a, b) for a in range(9) for b in range(a + 1, 9) if a // 3 != b // 3
    } | {(9, 10), (10, 11), (9, 11)}
    k333_k3_he = [(a, b) for a in range(12) for b in range(a + 1, 12) if (a, b) not in k333_k3_edges]
    with tempfile.TemporaryDirectory(prefix="f4_pc1a_") as td:
        r1a = certify_graph_enhanced(
            "POS_CTRL_K333_K3", k333_k3_he, out_dir=td,
            max_conflicts=200000, all_conflicts=500000, split_conflicts=500000,
            cake_mode="none", n=12, k=3,
        )
        if r1a["status"] != "SAT_WITNESS":
            raise RuntimeError(f"Positive control Part 1a FAILED: expected SAT_WITNESS, got {r1a['status']}")
        wout_e2e = r1a["check_witness_out"]

    # Part 1b: Direct k = 4 K3K1 CNF witness check on 12-vertex K(G)=5 graph (Delta=11)
    pc_he = [(a, b) for a in (0, 1, 2) for b in (3, 4)] + [(v, 11) for v in range(9)]
    fset = {(min(a, b), max(a, b)) for a, b in pc_he}
    edges = [(a, b) for a in range(N) for b in range(a + 1, N) if (a, b) not in fset]
    nb = kg.adjacency(N, edges)
    degs = [len(nb[i]) for i in range(N)]
    all_mus = kg.matchings(N, nb)
    nv, cl, x = encode_subset_matchings(N, nb, K, all_mus)
    btxt = "".join(" ".join(map(str, c)) + " 0\n" for c in cl)
    cur, extra = build_cube_extra_clauses("K3K1", ((0, 1, 2), 11), nv, x, degs, fset, [], n=N, k=K)
    r = run_cnf_and_check(cur, len(cl), btxt, extra, max_conflicts=500000, run_cake=False)
    if r["status"] != "SAT":
        raise RuntimeError(f"Positive control Part 1b FAILED: expected SAT, got {r['status']}")
    with tempfile.TemporaryDirectory(prefix="f4_pc1b_") as td:
        _, wout = extract_and_verify_witness("POS_CTRL_K4", edges, nb, x, r["vals"], td, n=N, k=K)

    # Part 2: Generate a REAL UNSAT LRAT proof (K_5 at k=3), verify both checkers ACCEPT it,
    # then delete one hint from the final empty-clause derivation and assert both checkers REJECT it.
    k5_edges = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    k5_nb = kg.adjacency(5, k5_edges)
    k5_mus = kg.matchings(5, k5_nb)
    k5_nv, k5_cl, _ = encode_subset_matchings(5, k5_nb, 3, k5_mus)
    with tempfile.TemporaryDirectory(prefix="f4_pc2_") as td:
        cnf_p = os.path.join(td, "k5_k3.cnf")
        real_lrat = os.path.join(td, "k5_k3.lrat")
        bad_lrat = os.path.join(td, "k5_k3_corrupt.lrat")
        with open(cnf_p, "w") as f:
            f.write(f"p cnf {k5_nv} {len(k5_cl)}\n")
            for c in k5_cl:
                f.write(" ".join(map(str, c)) + " 0\n")
        rcad = subprocess.run(
            [CADICAL, "-q", "--lrat", "--no-binary", cnf_p, real_lrat],
            capture_output=True, text=True,
        )
        if "s UNSATISFIABLE" not in rcad.stdout:
            raise RuntimeError(f"Positive control Part 2 FAILED: expected UNSAT on K_5 k=3, got {rcad.stdout[:200]!r}")
        chk_ok = subprocess.run([LRAT_CHECK, cnf_p, real_lrat], capture_output=True, text=True)
        if chk_ok.returncode != 0:
            raise RuntimeError(f"Positive control Part 2 FAILED: lrat_check rejected valid real proof: {chk_ok.stdout}")
        if run_cake:
            ck_ok = subprocess.run([CAKE_LPR, cnf_p, real_lrat], capture_output=True, text=True)
            if ck_ok.returncode != 0 or "s VERIFIED UNSAT" not in [ln.strip() for ln in ck_ok.stdout.splitlines()]:
                raise RuntimeError(f"Positive control Part 2 FAILED: cake_lpr rejected valid real proof: {ck_ok.stdout[:200]!r}")
        with open(real_lrat) as f:
            lrat_lines = f.readlines()
        corrupted = False
        for idx in range(len(lrat_lines) - 1, -1, -1):
            toks = lrat_lines[idx].strip().split()
            if len(toks) >= 4 and toks[1] == "0" and toks[-1] == "0":
                lrat_lines[idx] = " ".join(toks[:2] + toks[3:]) + "\n"
                corrupted = True
                break
        if not corrupted:
            raise RuntimeError("Positive control Part 2 FAILED: could not find empty-clause hint to mutate")
        with open(bad_lrat, "w") as f:
            f.writelines(lrat_lines)
        chk = subprocess.run([LRAT_CHECK, cnf_p, bad_lrat], capture_output=True, text=True)
        if chk.returncode == 0:
            raise RuntimeError("Positive control Part 2 FAILED: lrat_check accepted 1-hint-corrupted real proof!")
        if run_cake:
            ck = subprocess.run([CAKE_LPR, cnf_p, bad_lrat], capture_output=True, text=True)
            if "s VERIFIED UNSAT" in [ln.strip() for ln in ck.stdout.splitlines()]:
                raise RuntimeError("Positive control Part 2 FAILED: cake_lpr accepted 1-hint-corrupted real proof!")

    return {
        "ok": True,
        "witness_check_e2e": wout_e2e,
        "witness_check": wout,
        "corrupt_lrat_rejected": True,
        "corrupt_cake_rejected": run_cake,
        "seconds": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--positive-control", action="store_true")
    ap.add_argument("--gid", default=None, help="Re-certify one graph from data/results_n12_nonreg.jsonl.gz and compare hashes")
    ap.add_argument("--data", default=os.path.join(TOOLS_DIR, "data", "results_n12_nonreg.jsonl.gz"))
    ap.add_argument("--out-dir", default=".")
    args = ap.parse_args()
    cn11.ensure_binaries()
    use_cake = bool(CAKE_LPR)
    if args.positive_control or args.gid is None:
        pc = run_positive_control(run_cake=use_cake)
        print("POSITIVE CONTROL PASS:", json.dumps(pc))
        if args.gid is None:
            return
    target = None
    with gzip.open(args.data, "rt", encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if r["gid"] == args.gid:
                target = r
                break
    if target is None:
        raise SystemExit(f"Graph id not found in {args.data}: {args.gid}")
    he = [tuple(e) for e in target["h_edges"]]
    res = certify_graph_enhanced(
        args.gid, he, out_dir=args.out_dir,
        cake_mode=("all" if use_cake else "none"),
    )
    hash_match = [p["sha256"] for p in res["proof_hashes"]] == [p["sha256"] for p in target["proof_hashes"]]
    print(json.dumps({
        "gid": args.gid, "status": res["status"], "cubes": res["cubes"], "proofs": res["proofs"],
        "clause_additions": res["clause_additions"], "seconds": res["seconds"],
        "status_match": res["status"] == target["status"],
        "cubes_match": res["cubes"] == target["cubes"],
        "proof_hashes_match": hash_match,
    }, indent=2))
    if not (res["status"] == target["status"] and res["cubes"] == target["cubes"] and hash_match):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
