#!/usr/bin/env python3
"""Classify all 16,393 edge-maximal (n=12, Delta<=8) graphs against named Lean theorems in
RoommatesGraph/ and write the 16,275 open connected non-regular graphs."""
import argparse
import json
import os
import sys
from collections import Counter

N = 12
K = 4
TWO_K = 2 * K
ALL_MASK = (1 << N) - 1


def components_of(adj, mask=ALL_MASK):
    comps = []
    rem = mask
    while rem:
        s = (rem & -rem).bit_length() - 1
        c = 1 << s
        st = [s]
        rem &= ~(1 << s)
        while st:
            u = st.pop()
            nb = adj[u] & rem
            while nb:
                v = (nb & -nb).bit_length() - 1
                nb &= nb - 1
                c |= 1 << v
                rem &= ~(1 << v)
                st.append(v)
        comps.append(c)
    return comps


def is_bipartite_sub(adj, mask):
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
            nb = adj[u] & mask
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


def is_complete_multipartite(gadj):
    # G is complete multipartite iff non-adjacency in G is an equivalence relation.
    for u in range(N):
        non_u = ALL_MASK ^ gadj[u]
        for v in range(u + 1, N):
            if not ((gadj[u] >> v) & 1):
                if (ALL_MASK ^ gadj[v]) != non_u:
                    return False
    return True


def has_maxdeg_claw(gadj, degs):
    """True iff there exist pairwise distinct a,b,c,d with deg(a)=deg(b)=deg(c)=8,
    {a,b,c} a triangle in G, and d non-adjacent to a,b,c in G."""
    # Equivalently in H: d has 3 pairwise non-adjacent neighbors a,b,c in R.
    hadj = [(ALL_MASK ^ (1 << i) ^ gadj[i]) for i in range(N)]
    for d in range(N):
        nb_r = [v for v in range(N) if ((hadj[d] >> v) & 1) and degs[v] == TWO_K]
        m = len(nb_r)
        for i in range(m):
            a = nb_r[i]
            for j in range(i + 1, m):
                b = nb_r[j]
                if not ((gadj[a] >> b) & 1):
                    continue
                for l in range(j + 1, m):
                    c = nb_r[l]
                    if ((gadj[a] >> c) & 1) and ((gadj[b] >> c) & 1):
                        return True
    return False


def has_any_claw(gadj):
    """True iff G contains an induced K_3 u K_1 (any degrees)."""
    hadj = [(ALL_MASK ^ (1 << i) ^ gadj[i]) for i in range(N)]
    for d in range(N):
        nb = [v for v in range(N) if (hadj[d] >> v) & 1]
        m = len(nb)
        for i in range(m):
            a = nb[i]
            for j in range(i + 1, m):
                b = nb[j]
                if not ((gadj[a] >> b) & 1):
                    continue
                for l in range(j + 1, m):
                    c = nb[l]
                    if ((gadj[a] >> c) & 1) and ((gadj[b] >> c) & 1):
                        return True
    return False


def has_triangle_in(adj):
    for u in range(N):
        nb = adj[u]
        tmp = nb
        while tmp:
            v = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if v > u and (nb & adj[v]):
                return True
    return False


def all_indep_sets(gadj):
    """Enumerate all independent sets I of G (equivalently all cliques of H)."""
    res = []

    def bt(v, cur, cand):
        res.append(cur)
        m = cand
        while m:
            u = (m & -m).bit_length() - 1
            m &= m - 1
            bt(u + 1, cur | (1 << u), m & ~gadj[u])

    bt(0, 0, ALL_MASK)
    return res


def check_thm28_vc_large_indep(gadj, degs, indeps):
    r"""EvenDense5.graphThreshold_le_of_vertexCover_large_indep:
    exists A (with V\A independent) s.t. deg(a)<=8 and
    for all a in A with deg(a)=8 and N(a) n A != empty: |A| <= |N(a) \ A|."""
    for I in indeps:
        A = ALL_MASK ^ I
        cardA = A.bit_count()
        ok = True
        tmp = A
        while tmp:
            a = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if degs[a] == TWO_K and (gadj[a] & A):
                if (gadj[a] & I).bit_count() < cardA:
                    ok = False
                    break
        if ok:
            return True
    return False


def check_thm34_vc_internal_deg(gadj, indeps):
    r"""VertexCoverGeneral.graphThreshold_le_of_vertexCover_internal_deg:
    exists S (with V\S independent) s.t. for all u in S: deg_{G[S]}(u) + |S| <= 8."""
    for I in indeps:
        S = ALL_MASK ^ I
        cardS = S.bit_count()
        if cardS > TWO_K:
            continue
        ok = True
        tmp = S
        while tmp:
            u = (tmp & -tmp).bit_length() - 1
            tmp &= tmp - 1
            if (gadj[u] & S).bit_count() + cardS > TWO_K:
                ok = False
                break
        if ok:
            return True
    return False


def check_thm31_even_bipartite_join(hadj, gadj):
    """EvenBipartiteJoin.graphThreshold_le_of_even_bipartite_join:
    exists partition c : V -> beta with all cross-part edges in G and each part bipartite in G.
    Since cross-part edges in G <=> no cross-part edges in H, the finest valid partition
    is the connected components of H! Merging parts only adds edges inside parts, never helping
    bipartiteness. Thus G satisfies Thm 31 iff for every connected component C of H, G[C] is bipartite."""
    for comp in components_of(hadj):
        if not is_bipartite_sub(gadj, comp):
            return False
    return True


def check_thm33_core(gadj, degs, indeps):
    r"""CoreClique.lean (k=4, 2k=8):
    1) graphThreshold_le_of_core_nonAdj_le_one: H_core={v: deg>=4}, |H_core|<=8, max non-adj in H_core <= 1
    2) graphThreshold_le_of_core_clique_of_three_le: H_core is a clique
    3) graphThreshold_le_of_split_clique_le_add_one: exists clique C (|C|<=5) with V\C independent"""
    core = sum((1 << i) for i in range(N) if degs[i] >= K)
    card_core = core.bit_count()
    is_core_clique = True
    max_nonadj = 0
    tmp = core
    while tmp:
        u = (tmp & -tmp).bit_length() - 1
        tmp &= tmp - 1
        nonadj = (core & ~(1 << u) & ~gadj[u]).bit_count()
        if nonadj > 0:
            is_core_clique = False
        if nonadj > max_nonadj:
            max_nonadj = nonadj
    if is_core_clique:
        return "Thm33_CoreClique"
    if card_core <= TWO_K and max_nonadj <= 1:
        return "Thm33_CoreNonAdjLeOne"
    for I in indeps:
        C = ALL_MASK ^ I
        if C.bit_count() <= K + 1:
            clique = True
            t2 = C
            while t2:
                u = (t2 & -t2).bit_length() - 1
                t2 &= t2 - 1
                if (gadj[u] & C) != (C & ~(1 << u)):
                    clique = False
                    break
            if clique:
                return "Thm33_SplitClique"
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--in", dest="in_path", default="n12_edge_max_A.txt")
    ap.add_argument("--out-open", default="open_graphs.txt")
    ap.add_argument("--out-summary", default="classification_summary.json")
    args = ap.parse_args()
    in_path, out_open, out_summary = args.in_path, args.out_open, args.out_summary

    graphs = []
    with open(in_path) as f:
        for idx, line in enumerate(f):
            parts = line.strip().split()
            if not parts:
                continue
            s = int(parts[0])
            h_edges = []
            hadj = [0] * N
            for tok in parts[1:]:
                u, v = map(int, tok.split("-"))
                h_edges.append((min(u, v), max(u, v)))
                hadj[u] |= 1 << v
                hadj[v] |= 1 << u
            h_edges.sort()
            gadj = [(ALL_MASK ^ (1 << i) ^ hadj[i]) for i in range(N)]
            graphs.append((idx, s, h_edges, hadj, gadj))

    print(f"Loaded {len(graphs)} edge-maximal (n=12, Delta<=8) graphs.")

    reach_all = Counter()
    reach_conn_nonreg = Counter()
    seq_settled = Counter()
    by_s_total = Counter()
    by_s_open = Counter()
    disc_details = []
    settled_examples = {}
    open_list = []

    for idx, s, h_edges, hadj, gadj in graphs:
        by_s_total[s] += 1
        degs = [gadj[i].bit_count() for i in range(N)]
        assert max(degs) <= TWO_K
        min_d = min(degs)
        rmask = sum((1 << i) for i in range(N) if degs[i] == TWO_K)
        assert (ALL_MASK ^ rmask).bit_count() == s

        g_comps = components_of(gadj)
        conn = (len(g_comps) == 1)
        indeps = all_indep_sets(gadj)
        alpha_le_2 = not has_triangle_in(hadj)  # alpha(G) <= 2 <=> H is triangle-free
        no_maxdeg_claw = not has_maxdeg_claw(gadj, degs)

        hits = []
        if s == 0:
            hits.append("Public_Reg8_94")
        if not conn:
            hits.append("LEAN_DisjointUnion_n11")
            disc_details.append((idx, s, sorted([c.bit_count() for c in g_comps])))
        if max(degs) <= 7:
            hits.append("LEAN_Thm1_Upper")
        if is_bipartite_sub(gadj, ALL_MASK):
            hits.append("LEAN_Bipartite")
        if rmask.bit_count() <= 2:
            hits.append("LEAN_Thm8_TwoHighDeg")
        if is_complete_multipartite(gadj):
            hits.append("LEAN_Thm19_EvenMultipartite")
        if min_d >= 8 and not has_any_claw(gadj):
            hits.append("LEAN_Thm20_EvenDense4")
        if is_bipartite_sub(gadj, rmask):
            hits.append("LEAN_Thm27_HighDegBipartite")
        if min_d >= 7 and no_maxdeg_claw:
            hits.append("LEAN_Thm28_EvenDense5_NoMaxDegClaw")
        if check_thm28_vc_large_indep(gadj, degs, indeps):
            hits.append("LEAN_Thm28_VertexCoverLargeIndep")
        if check_thm31_even_bipartite_join(hadj, gadj):
            hits.append("LEAN_Thm31_EvenBipartiteJoin")
        if alpha_le_2 and no_maxdeg_claw:
            hits.append("LEAN_Thm32_EvenAlphaTwo_NoMaxDegClaw")
        c33 = check_thm33_core(gadj, degs, indeps)
        if c33 is not None:
            hits.append(f"LEAN_{c33}")
        if check_thm34_vc_internal_deg(gadj, indeps):
            hits.append("LEAN_Thm34_VertexCoverGeneral")

        for h in hits:
            reach_all[h] += 1
        if s > 0 and conn:
            for h in hits:
                reach_conn_nonreg[h] += 1
                if h not in settled_examples:
                    settled_examples[h] = (idx, s, sorted(degs))

        if hits:
            seq_settled[hits[0]] += 1
        else:
            by_s_open[s] += 1
            open_list.append((idx, s, h_edges, degs))

    print("\n=== Disconnected non-regular graphs ===")
    for idx, s, cs in disc_details:
        print(f"  raw_idx={idx:05d} s={s} comp_sizes={cs}")

    print("\n=== Per-theorem reach (non-exclusive, ALL 16,393 graphs) ===")
    for k, v in sorted(reach_all.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"  {k:40s}: {v:5d}")

    print("\n=== Per-theorem reach (non-exclusive, 16,291 connected non-regular graphs) ===")
    for k, v in sorted(reach_conn_nonreg.items(), key=lambda kv: (-kv[1], kv[0])):
        ex = settled_examples[k]
        print(f"  {k:40s}: {v:5d}  (e.g. raw_idx={ex[0]:05d} s={ex[1]} degs={ex[2]})")

    print("\n=== Sequential pruning breakdown (disjoint partition of 16,393) ===")
    for k, v in seq_settled.most_common():
        print(f"  {k:40s}: {v:5d}")
    print(f"  {'OPEN':40s}: {len(open_list):5d}")
    assert sum(seq_settled.values()) + len(open_list) == len(graphs)

    print("\n=== By s = |{v : deg_G(v) < 8}| ===")
    for s in range(6):
        print(f"  s={s}: total={by_s_total[s]:5d}, open={by_s_open[s]:5d}")

    mindeg_open = Counter(min(d) for _, _, _, d in open_list)
    print("\n=== Min degree of G among OPEN graphs ===")
    for md, c in sorted(mindeg_open.items()):
        print(f"  min_deg={md}: {c}")

    # Write open_graphs.txt: one deterministic ID per graph
    # Format: <graph_id> <s> <u-v ...>
    with open(out_open, "w") as f:
        for idx, s, h_edges, degs in open_list:
            gid = f"n12_nr_{idx:05d}"
            he_str = " ".join(f"{u}-{v}" for u, v in h_edges)
            f.write(f"{gid} {s} {he_str}\n")

    summary = {
        "total_edge_maximal": len(graphs),
        "regular_s0": by_s_total[0],
        "non_regular": len(graphs) - by_s_total[0],
        "disconnected_non_regular": len(disc_details),
        "disconnected_details": disc_details,
        "connected_non_regular": len(graphs) - by_s_total[0] - len(disc_details),
        "reach_all": dict(reach_all),
        "reach_conn_nonreg": dict(reach_conn_nonreg),
        "sequential_settled": dict(seq_settled),
        "open_total": len(open_list),
        "by_s_total": {str(k): v for k, v in sorted(by_s_total.items())},
        "by_s_open": {str(k): v for k, v in sorted(by_s_open.items())},
        "open_by_mindeg": {str(k): v for k, v in sorted(mindeg_open.items())},
    }
    with open(out_summary, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nWrote {len(open_list)} open graphs to {out_open} and summary to {out_summary}.")


if __name__ == "__main__":
    main()
