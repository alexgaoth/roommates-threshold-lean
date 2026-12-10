# Approximate stability on acceptability graphs: the degree bound is attained for every degree

Status (2026-12-10): hand proofs audited; Lean library `RoommatesGraph/` complete (66 modules,
96,798 lines, standard axioms `[propext, Classical.choice, Quot.sound]` only; see Section 8); all
computed results certified by independent C witness/LRAT checkers (`check_witness`, `lrat_check`,
and CakeML `cake_lpr`) and independent enumeration implementations (one-command census verifier:
`python3 tools/certify_all.py`; `(n = 11, Δ ≤ 8)` verifier:
`python3 tools/certify_n11.py --verify-enum --jobs 4`; `8`-regular `12`-vertex verifier:
`python3 tools/certify_n12_reg8.py --verify-data`; `12`-vertex non-regular log verifier: `python3 tools/summarize_n12_nonreg.py` (single-graph / replay verifiers: `tools/certify_n12_nonreg.py`, `tools/run_n12_nonreg_batch.py`); `6k − 9` family verifier:
`python3 tools/smalltight.py`; `6k − 11` family verifier: `python3 tools/interlocking.py`). Every claim below carries a label:
**LEAN**, **HAND**, **COMPUTED**, **EXTERNAL (not built here)**, or **SEARCH (no conclusion)**.
No external human referee has reviewed this text.

## 0. Summary

Model: A. Fanelli and L. Moscardelli, *Approximately Stable Matching*, ECAI 2025,
doi:10.3233/FAIA251234, Section 2. The agents are the vertices of a finite graph `G`. Agent `i`
ranks its neighbours `1, …, d_i` (`d_i` = degree, no ties). Being single has rank `d_i + 1`. An
edge `{i, j}` *k-blocks* a matching when each of `i` and `j` gains at least `k` rank positions if
they leave their partners for each other. `K(G)` is the least `k ≥ 1` such that each preference
profile on `G` has a matching with no `k`-blocking edge (a *k-stable* matching).

Known before this text:

- `K(G) ≤ ⌈(Δ + 1)/2⌉`, `Δ` = maximum degree (Fanelli–Moscardelli, Theorem 1; static form:
  Y. Chen, preprint 2026, doi:10.5281/zenodo.24593322, "General Graph Degree Bound").
- `K(G) = 1` if and only if `G` is bipartite (Gale and Shapley, 1962; Abeledo and Isaak, Math.
  Social Sci. 22, 1991). Both directions are formalized here (`RoommatesGraph/Bipartite.lean` and
  `RoommatesGraph/EdgeBipartization.lean`, **LEAN**).
- `K = 2` for odd cycles (Chen).
- Complete graphs: `K(K_N) = ⌈N/2⌉` for `N ≤ 6` and `⌊(N − 1)/2⌋` for `N ≥ 7` (five groups,
  November 2026; see the README of `alexgaoth/roommates-threshold-lean`). Thus `K_{Δ+1}` attains
  the degree bound only for `Δ ≤ 5`.
- Fanelli and Moscardelli list as open (Section 5): the value of `k` that guarantees existence
  "in general graph topologies".

New in this text (prior-work novelty checked 2026-12-10 16:26 UTC; see `README.md`):

1. **Theorem 2 (the degree bound is attained for every degree) [LEAN + HAND].** For each `k ≥ 1`
   there is a `2k`-regular graph `T_k` with `6k − 3` vertices and a profile with no `k`-stable
   matching. Thus, for each `Δ ≥ 0`,
   `max { K(G) : G has maximum degree at most Δ } = ⌈(Δ + 1)/2⌉`.
   For `Δ ≥ 6` the complete graph `K_{Δ+1}` does not attain this maximum.
2. **Theorem 3 (monotonicity) [LEAN + HAND].** If `H` is a subgraph of `G`, then `K(H) ≤ K(G)`.
3. **Corollary 4 [LEAN + HAND].** Each graph with `n ≥ 7` vertices has `K(G) ≤ ⌊(n − 1)/2⌋`. A
   profile with no `k`-stable matching, `k ≥ 3`, has at least `2k + 3` agents. For `k = 3` this is
   sharp (`K_{3,3,3}` and the other three 6-regular 9-vertex graphs, **COMPUTED** + **LEAN**).
4. **Theorem 4 (minimum order of Lemma O obstructions) [LEAN + HAND].** Every graph of maximum
   degree `≤ 2k` (`k ≥ 1`) admitting a Lemma O obstruction has at least `6k − 3` vertices.
5. **Theorem 5 (vertex cover at most 3) [LEAN + HAND].** `τ(G) ≤ 3 ⇒ K(G) ≤ 2` (sharp at `K_5`).
6. **Theorems 6 and 7 (complete multipartite graphs) [LEAN + HAND].** `K(K_{a_1,…,a_r}) = 2`
   whenever `r ≥ 3`, `a_i ≥ 1`, and cover `≤ 3`; and `t ≤ K(K_{t,t,t}) ≤ t + 1` for all `t ≥ 3`.
7. **Theorem 8 (at most two high-degree vertices) [LEAN + HAND].** For every `k ≥ 1`, if at most
   two vertices of `G` have degree `≥ 2k`, then `K(G) ≤ k` (generalizing Theorem 1 from `0` to `2`
   unrestricted vertices; sharp at 3 vertices for `k = 1` [**LEAN**] and `k = 2` [**COMPUTED**]).
8. **Theorems 9–11 (factor-critical extension, cocktail party family, and independent high-degree
   sets) [LEAN + HAND].** Formal soundness of the maximal-`M_k` + factor-critical cube-and-conquer
   split and exact `|U| = 3` cyclic-3-party structure (Theorem 9); `K(G) ≤ k` for even-order graphs
   with `|V| − 2 ≤ d_G(v) ≤ 2k`, in particular `K(K_{2k+2} − M) ≤ k` for all `k ≥ 1` (Theorem 10);
   and `K(G) ≤ k` whenever `{v : d_G(v) ≥ 2k}` is an independent set, with no degree cap on those
   vertices (Theorem 11).
9. **Theorems 12–14 (`|U| = 3` pad-to-party mate constraint, master order-edge-count bound, and
   even-order `|U| ≥ 4`) [LEAN + HAND].** Whenever `|U| = 3`, every pad-to-party top-`k` arc
   `(v → u)` forces `u` adjacent to `w = μ_0(v)`, `d_G(w) = 2k`, `rank_w(u) = k + 1`, and
   `rank_u(w) + k ≤ rank_u(v)` (so each pad targets at most one party vertex in its top `k`,
   Theorem 12); double-counting pad degrees yields `6k − 3 ≤ |V(G)| + 2|R| + |Q|`, recovering
   `|V(G)| ≥ 6k − 3` whenever `R = Q = ∅` and forcing a mate-pair collision at the critical order
   `|V(G)| = 2k + 3` for all `k ≥ 4` when `Q = ∅` (Theorem 13); and for every even-order graph
   with `Δ(G) ≤ 2k`, every maximal `M_k`-matching leaves an even unmatched set `|U| ≥ 4`
   (Theorem 14).
10. **Theorems 15–16 (even-order `|V| − 3` dense bound, sharpness, and near-perfect shielding)
    [LEAN + HAND].** Every even-order graph with `|V(G)| − 3 ≤ d_G(v) ≤ 2k` satisfies `K(G) ≤ k`
    (covering every `K_{2k+2} − H` with `1 ≤ d_H(v) ≤ 2`, including `K_{2k+2} − C_{2k+2}` and all
    `2`-factor complements; sharp in minimum degree at `K_3 ⊔ K_3` [**LEAN**] and in parity at
    `K_3, K_5` [**LEAN**] and `K_7 − C_7` [**COMPUTED**], Theorem 15); plus a general near-perfect
    shielding criterion and forced-blocker obstruction when `G[U \ {u}]` admits a perfect matching
    (Theorem 16).
11. **Theorems 17–18 (`|U| = 3` `Q`-edge propagation and odd-order dense unmatched-set bounds)
    [LEAN + HAND].** For arbitrary `Q` at `|U| = 3`, every non-mate mutual-top-`k` pair
    `(μ_0(v), x) ∈ Q` linked to a pad-to-party arc `(μ_0(x), u) ∈ R` forces `G.Adj u v`,
    `d_G(v) = 2k`, `rank_v(u) = k + 1`, `rank_u(v) + k ≤ rank_u(μ_0(x))`, and party-vertex
    uniqueness (`u_1 = u_2`, Theorem 17). For odd-order dense graphs with `|V| − 3 ≤ d_G(v) ≤ 2k`,
    any maximum-cardinality good matching `μ_0` with `|U| ≥ 9` (or `|U| ≥ 7` when `α(G) ≤ 2`)
    induces a bijection `f : U → U` with `rank_v(f⁻¹(v)) = 1`, `rank_v(f(v)) = k + 1`, zero
    cross-`M_k` edges between `U` and `V \ U`, the unconditional linear bound
    `|U|(2k − 1) ≤ k|V|` (arbitrary `Q`), and the quadratic bound `|U|(|U| − 4) ≤ |V| + |Q|`,
    ruling out `|U| ≥ 8` for all `k ≤ 6, |V| ≤ 2k + 3` and `|U| ≥ 6` for all
    `k ≤ 4, |V| ≤ 2k + 3, α(G) ≤ 2` (Theorem 18).
12. **Theorem 19 (even-order complete multipartite graphs and exact `K(K_{2m,2m,2m}) = 2m`)
    [LEAN + HAND].** Every even-order complete multipartite graph `G` with `Δ(G) ≤ 2k` satisfies
    `K(G) ≤ k`. In particular, for every even `t ≥ 2`, `K(K_{t,t,t}) = t` (resolving the even half
    of Theorem 7 and proving `K(K_{4,4,4}) = 4`, ruling out `K_{4,4,4}` as a 12-vertex `Δ ≤ 8`
    counterexample, in contrast with odd `t = 3` where `K(K_{3,3,3}) = 4`).
13. **Theorem 20 (even-order `|V| − 4` dense dichotomy and claw-free complement bound)
    [LEAN + HAND].** Every even-order graph with `|V(G)| − 4 ≤ d_G(v) ≤ 2k` and a counterexample
    profile forces every maximal `M_k`-matching `μ_0` to leave either `|U| = 4` with
    `G[U] ≅ K_3 ⊔ K_1`, or `|U| = 6` with `G[U] ≅ K_3 ⊔ K_3` (`EvenDense4.lean`). Consequently,
    if the complement `G^c` is claw-free (no induced `K_3 ⊔ K_1` in `G`), then `K(G) ≤ k`; in
    particular, every `2k`-regular graph on `2k + 4` vertices with claw-free cubic complement
    satisfies `K(G) ≤ k` (sharp at `k = 1`, `K_3 ⊔ K_3`; settling `6` of the `94` cubic
    complements at `n = 12, k = 4` — now upgraded to all `94/94` at `k = 4`, and all `6 / 21 / 94 / 540 / 4,207 / 42,110` (`46,978` total) cubic complements across `2 ≤ k ≤ 7`, purely in Lean by Theorem 63).
14. **Theorem 21 (`|U| = 3` `Q`-reachability zones and `Q`-degree bounds) [LEAN + HAND].**
    For arbitrary `Q` at `|U| = 3`, the zones `D_u := R_u ∪ S_u` (`u ∈ U`) are pairwise disjoint
    across `U` and disjoint from `μ_0(R_u)`; `μ_0(R_u)` is an independent set in the `Q`-graph;
    `|R_u ∪ S_u| ≤ k − 1` for each `u ∈ U`, with `∑_{u ∈ U} |R_u ∪ S_u| ≤ min(3(k − 1), |V| − 3)`;
    and every `x ∈ μ_0(R_u)` has at most `k − 2` `Q`-neighbours in `P` (`Tri3QBound.lean`).
15. **Theorem 22 (multi-trap obstruction lemma) [LEAN + HAND].** Generalizing Lemma O to nonempty
    pad-to-party top-`k` edge sets `R_0, R_1, R_2` paired with closed trap sets `T_0, T_1, T_2`:
    whenever every `w ∈ R_r` has `mate(w) ∈ T_r`, `b_r` blocks `w` with every `a ∈ T_r`, `T_r` is
    closed under incoming non-mate top-`k` pad arcs, and `b_{r+1}` cannot hijack `T_r` above
    `b_{r+2}`, no `k`-stable matching exists (`TrapObstruction.lean`: `not_isKStable_of_traps`,
    `not_graphBound_of_traps`, `graphThreshold_eq_of_traps`). This breaks the `6k − 3` order
    barrier (which holds for Lemma O with `R` empty only).
16. **Theorem 23 (explicit `2k`-regular `6k − 9` family for `k ≥ 4`, and `f(4) ≤ 15`)
    [LEAN + HAND + COMPUTED].** For every `k ≥ 4`, the explicit `2k`-regular graph
    `SmallTight.G k` on `6k − 9` vertices (constructed via Theorem 22 with `|R_0| = 1`, `|R_2| = 2`)
    has `K(SmallTight.G k) = k + 1` (`SmallTight.lean`: `SmallTight.card_V`,
    `SmallTight.degree_eq`, `SmallTight.not_graphBound`, `SmallTight.graphThreshold_eq`,
    `exists_regular_card_six_mul_sub_nine`, `exists_eight_regular_fifteen_threshold_five`),
    strictly improving `f(k) ≤ 6k − 3` to **`f(k) ≤ 6k − 9`** for every `k ≥ 4` (now further
    improved to `f(k) ≤ 6k − 11` for `k = 4` and `k ≥ 6` and exact `f(4) = 13` by Theorem 60 in
    item 53; `SmallTight.G 5` remains the current best bound `f(5) ≤ 21` at `k = 5`). Independently corroborated by `tools/smalltight.py`
    (byte-for-byte identical graph and profile to `SmallTight.lean` on `k = 4, 5, 6`; direct
    trap-hypothesis check on `k = 4..30`; exhaustive `check_witness` verification on `k = 4`,
    `520,206` matchings; and CaDiCaL LRAT UNSAT proofs verified by both `lrat_check` and
    `cake_lpr` for `k = 4, 5, 6`).
17. **Theorem 24 (exact `6k − 9` minimality of `SmallTight.G k` among Theorem 22 obstructions)
    [LEAN + HAND].** Every finite simple graph `G` with `Δ(G) ≤ 2k` (`k ≥ 4`) admitting a
    Theorem 22 multi-trap obstruction satisfies `|V(G)| ≥ 6k − 9` (`TrapObstructionMin.lean`:
    `card_ge_of_trap_obstruction`).
18. **Theorem 25 (`K_3 ⊔ K_1` cyclic-`3`-party & no-cross-`M_k` structure, and complete even
    `|V| − 4` reduction) [LEAN + HAND].** In any unstable profile with `Δ(G) ≤ 2k`, if a maximal
    `M_k`-matching `μ_0` leaves `U ≅ K_3 ⊔ K_1`, then all three triangle vertices have degree `2k`
    with cyclic-`3`-party ranks `(1, k + 1)` and zero cross-`M_k` edges to `V \ U`
    (`EvenDense4Struct.lean`: `no_isKStable_card_unmatched_k3_k1`,
    `even_minDeg_sub_four_no_isKStable_reduction`).
19. **Theorem 26 (even-order `|V| − 4 ≤ d_G(v) ≤ 2k` stability without maximum-degree
    obstructions, and `|V| = 2k + 2` without isolated `K_{1,3}`) [LEAN + HAND].** Every
    even-order graph with `|V| − 4 ≤ d_G(v) ≤ 2k` (`k ≥ 1`) satisfies `K(G) ≤ k` if no induced
    `K_3 ⊔ K_1` has all three triangle vertices of degree `2k` and either `|V| < 2k + 4` or `G`
    has no induced `K_3 ⊔ K_3`; in particular, every graph on `|V| = 2k + 2` vertices with
    `2k − 2 ≤ d_G(v) ≤ 2k` whose complement `G^c` contains no isolated `K_{1,3}` component
    satisfies `K(G) ≤ k` (`EvenDense4MaxDeg.lean`).
20. **Theorem 27 (asymmetric bipartite high-degree subgraphs, bipartite maximum-degree
    subgraphs, and asymmetric complete multipartite bounds) [LEAN + HAND].** For every `k ≥ 1`,
    if the high-degree induced subgraph `G[{v : d_G(v) ≥ 2k}]` is bipartite (`H = A ⊔ B`) and
    every vertex of `B` has `d_G(v) ≤ 2k` (with no degree cap on `A`), then `K(G) ≤ k`
    (strictly generalizing Theorem 11). In particular, if `Δ(G) ≤ 2k` and the maximum-degree
    subgraph `G[{v : d_G(v) = 2k}]` is bipartite, then `K(G) ≤ k` (equivalently, every graph
    with `Δ(G) ≤ 2k` and `K(G) = k + 1` contains an odd cycle of degree-`2k` vertices). For
    complete multipartite graphs `K_{a_0,…,a_{r-1}}` (`N = ∑ a_j`), if at most two parts `i_0, i_1`
    have degree `N − a_i ≥ 2k` and `N − a_{i_1} ≤ 2k` (unrestricted `i_0`), then `K ≤ k`; in
    particular, every complete tripartite graph `K_{a,b,c}` with `a + c ≤ 2k` and `a + b < 2k`
    satisfies `K(K_{a,b,c}) ≤ k` (giving pure Lean proofs of `K(K_{2,3,4}) ≤ 3` and
    `K(K_{1,3,5}) ≤ 3`, sharp against `K(K_{3,3,3}) = 4`, `HighDegBipartite.lean`).
21. **Theorem 28 (bipartite-extension lemmas, large-independent-set vertex cover bound, and
    even-order `|V| − 5` bound without max-degree `K_3 ⊔ K_1`) [LEAN + HAND].** Two general
    bipartite extension lemmas (`isKStable_union_of_bipartite_unmatched`,
    `isKStable_union_of_bipartite_cover_edges`) yield: (a) if `A` is a vertex cover with
    `d_G(a) ≤ 2k` on `A` and `|N_G(a) \ A| ≥ |A|` whenever `d_G(a) = 2k` and `a` has a neighbor
    in `A`, then `K(G) ≤ k` (with no degree cap outside `A`); and (b) for every even-order graph
    with `|V(G)| − 5 ≤ d_G(v) ≤ 2k` (`k ≥ 1`) containing no induced `K_3 ⊔ K_1` whose triangle
    consists of three degree-`2k` vertices, `K(G) ≤ k` — strictly generalizing Theorems 20 and 26
    by lowering the minimum-degree threshold from `|V| − 4` to `|V| − 5` and dropping the
    `K_3 ⊔ K_3` hypothesis completely, including the claw-free complement and
    `|V| = 2k + 4, 2k − 1 ≤ d_G(v) ≤ 2k` specializations (`EvenDense5.lean`).
22. **Theorem 29 (sharpness of Theorems 8 and 27: odd-cycle maximum-degree subgraphs for all
    `k ≥ 1` and even-order sharpness for all `k ≥ 2`) [LEAN + HAND].** Using a `2k`-vertex
    blocker gadget `H_k` (`k ≥ 2`) of maximum degree `2k − 1` whose root can never match its
    cycle neighbor in any `k`-stable matching, attaching `2k − 2` copies of `H_k` to each vertex
    of `C_{2m+1}` (with an optional parity leaf for `k ≥ 2`) produces, for every `k ≥ 1` and
    `m ≥ 1`, a connected graph `G` with `Δ(G) = 2k`, `G[{v : d_G(v) = 2k}] ≅ C_{2m+1}` (and
    even order `|V(G)|` for every `k ≥ 2`), and `K(G) = k + 1` (`HighDegSharp.lean`). Setting
    `m = 1` proves Theorem 8 (`|{d = 2k}| ≤ 2 ⇒ K(G) ≤ k`) is sharp at `|{d = 2k}| = 3` for
    every `k ≥ 1` (and for connected even-order graphs for every `k ≥ 2`); setting `m = 2`
    proves bipartiteness of `G[{d = 2k}]` in Theorem 27 cannot be relaxed to triangle-freeness
    for any `k ≥ 1`.
23. **Theorem 30 (`K(K_{3,3,3}) = 4` and exact complete tripartite threshold family) [LEAN + HAND].**
    An explicit `3`-fold cyclically symmetric preference profile on `completeTripartite 3`
    (`Fin 3 × Fin 3`) admits no `3`-stable matching via a short three-case domino refutation
    (`OddTripartiteThree.lean`), proving `K(K_{3,3,3}) = 4` in pure Lean (resolving the exact
    odd-parity contrast to Theorem 19's `K(K_{2m,2m,2m}) = 2m` and sharpness of Theorem 27's
    `K(K_{2,3,4}) ≤ 3`, `K(K_{1,3,5}) ≤ 3`). Combined with subgraph monotonicity and Theorem 27,
    every `K_{a,b,c}` with `a, b, c ≥ 3` satisfies `K(K_{a,b,c}) ≥ 4`, and whenever `a + c ≤ 8`
    and `a + b < 8` (covering `K_{3,3,4}`, `K_{3,3,5}`, `K_{3,4,4}`, `K_{3,4,5}`),
    `K(K_{a,b,c}) = 4`.
24. **Theorem 31 (Even-order joins of arbitrary bipartite graphs) [LEAN + HAND].**
    Every even-order finite simple graph `G` with `Δ(G) ≤ 2k` (`k ≥ 1`) that is a complete join of
    arbitrary bipartite graphs (`c : α → β` with `c u ≠ c v → G.Adj u v`, each `G[c⁻¹(b)]`
    bipartite) satisfies `K(G) ≤ k` (`EvenBipartiteJoin.lean`), strictly generalizing Theorem 19
    (`EvenMultipartite.lean`) and covering infinite `2k`-regular non-multipartite families of
    order up to `4k` (e.g., `C_{2m} ∨ C_{2m}`, `|V| = 4k − 4`, and even-order `4`-colorable graphs
    with complete `{0,1}`–`{2,3}` cross edges). Even parity is sharp via Theorem 30
    (`K(K_{3,3,3}) = 4`).
25. **Theorem 32 (`α(G) ≤ 2` elementary Sumner dichotomy, co-bipartite & disconnected bounds) [LEAN + HAND].**
    A self-contained augmenting-path proof (without Tutte's theorem) establishes that every
    even-order induced subgraph with `α(G[S]) ≤ 2` either has a perfect matching or decomposes
    into two disjoint odd cliques `K_{2a+1} ⊔ K_{2b+1}` (`EvenAlphaTwo.lean`), yielding Sumner's
    theorem for `α ≤ 2` (`exists_pm_of_connected_even_alpha_le_two`). Consequently, with **no
    minimum-degree hypothesis**, every even-order graph `G` with `Δ(G) ≤ 2k` (`k ≥ 1`),
    `α(G) ≤ 2`, and no `4`-vertex induced `K_3 ⊔ K_1` whose triangle vertices all have degree
    `2k` satisfies `K(G) ≤ k` (including all even-order co-bipartite graphs without max-degree
    `K_3 ⊔ K_1`). Moreover, for every `k ≥ 3`, every disconnected graph (even or odd order) with
    `α(G) ≤ 2` and `Δ(G) ≤ 2k` satisfies `K(G) ≤ k`, sharp at `k = 1` (`K_3 ⊔ K_3`) and `k = 2`
    (`K_5 ⊔ K_5`).
26. **Theorem 33 (Degree-`≥ k` core bounds and split-graph thresholds) [LEAN + HAND].**
    Using `< k`-immunity (every vertex `w` with `d_G(w) < k` satisfies `rank_w(μ(w)) ≤ k` in every
    acceptable matching `μ`) together with a lexicographic maximal mutual-top-`k` matching
    maximizing `(|matched|, |matched ∩ H|)` for the core `H = {v : d_G(v) ≥ k}`, we prove five
    threshold bounds on graphs of arbitrary order (even or odd) with `Δ(G) ≤ 2k`
    (`CoreClique.lean`): (a) if `k ≥ 1`, `|H| ≤ 2k`, and every `u ∈ H` has at most one
    non-neighbor in `H`, then `K(G) ≤ k` (including `H` a clique of size `≤ 2k`); (b) for `k ≥ 3`,
    if `H` is a clique of any size, then `K(G) ≤ k` (sharp at `k = 1` via `K_3` and `k = 2` via
    `K_5`); (c) for split graphs `V = C ⊔ I` (`C` clique, `I` independent) with `k ≥ 1`,
    `|C| ≤ 2k`, and `d_G(y) < k` on `I`, `K(G) ≤ k`; and (d) for split graphs `V = C ⊔ I` with
    `k ≥ 2` and `|C| ≤ k + 1` (no degree bound on `I`, arbitrary order), `K(G) ≤ k` (sharp on
    `k ≥ 2` via `K_3` and on `|C| ≤ k + 1` via `K_5`).
27. **Theorem 34 (General vertex-cover threshold bound `K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` and
    `K(G) ≤ τ(G)` with no degree cap) [LEAN + HAND].**
    Combining a maximal mutual-top-`k` matching `ν_S` inside a vertex cover `S` (`V \ S`
    independent) with a Gale–Shapley `1`-stable matching `μ_B` on `G[S', V \ S]` (`S' = {s ∈ S :
    ν_S(s) = s}`), every `s ∈ S'` satisfies `rank_s(μ(s)) ≤ d_{G[S]}(s) + |S'| ≤ d_{G[S]}(s) + |S|`,
    proving six pure end statements with **no maximum-degree cap `Δ(G)`** (`VertexCoverGeneral.lean`):
    (a) `d_{G[S]}(u) + |S| ≤ 2k` for all `u ∈ S` (`k ≥ 1`) ⇒ `K(G) ≤ k` (sharp at `2k + 1` via `K_3`);
    (b) `τ(G) ≤ k` ⇒ `K(G) ≤ k` (so `K(G) ≤ τ(G)` for every graph with at least one edge);
    (c) `|S| ≤ k + 1` and `Δ(G[S]) ≤ k - 1` ⇒ `K(G) ≤ k`;
    (d) near-bipartite vertex covers (`|S| ≤ 2k - 1`, `Δ(G[S]) ≤ 1`) ⇒ `K(G) ≤ k`;
    (e) complete multipartite graphs `K_{a_0, …, a_{r-1}}` with one completely unrestricted part
    `a_{i_0}` and `2 ∑_{l ≠ i_0} a_l - a_j ≤ 2k` for all `j ≠ i_0` ⇒ `K ≤ k`; and
    (f) complete tripartite graphs `K_{a, b, c}` with `c` completely unrestricted and
    `a + 2b ≤ 2k, 2a + b ≤ 2k` ⇒ `K(K_{a, b, c}) ≤ k` (e.g., `K(K_{2, 2, c}) ≤ 3` and
    `K(K_{2m, 2m, c}) ≤ 3m` for every `c ≥ 1`, beating Theorem 1 by an unbounded gap).
28. **Theorem 35 (Exact sharpness of the one-sided degree cap in Theorem 27 for every `k ≥ 1`)
    [LEAN + HAND].** Settles whether the one-sided cap `d_G(v) ≤ 2k` on one side of a bipartite
    high-degree induced subgraph `G[{v : d_G(v) ≥ 2k}]` in Theorem 27 (`HighDegBipartite.lean`)
    is necessary (`HighDegCapSharp.lean`): (a) at `k = 1`, no degree cap is needed at all —
    whenever `G[{v : d_G(v) ≥ 2}]` is bipartite, `G` itself is bipartite and `K(G) = 1`
    (`graphThreshold_eq_one_of_highDeg_bipartite`); (b) for every `k ≥ 2`, dropping the
    one-sided cap fails on explicit connected graphs `capGraph k false` (`5 + 2k(11k - 11)`
    vertices) and even-order `capGraph k true` (`6 + 2k(11k - 11)` vertices) formed from a
    5-vertex house core (`C_4` plus triangle `{c_1, c_3, c_4}`) and `11k - 11` copies of the
    Theorem 29 blocker gadget `H_k`, with `Δ(G) = 3k`, `H = {v : d_G(v) ≥ 2k}` of size `4`
    inducing `C_4 = K_{2,2}` (degrees `2k, 3k` on each side), and exact threshold `K(G) = k + 1`
    (`HighDegCapSharp.graphThreshold_capGraph`,
    `exists_connected_bipartite_highDeg_graphThreshold_eq`,
    `exists_connected_even_bipartite_highDeg_graphThreshold_eq`).
29. **Theorem 36 (Exact apex complete tripartite thresholds `K(K_{1,b,b}) = ⌊(b + 3) / 2⌋`,
    `K(K_{2,2k-1,2k-1}) = k + 1`, and `3 / 4` complete-split / vertex-cover lower bound)
    [LEAN + HAND].** Determines the exact threshold of `K_{1, b, b}` for every `b ≥ 1` and
    `K_{2, 2k - 1, 2k - 1}` for every `k ≥ 1`, and establishes an explicit `3 / 4` lower bound on
    the vertex-cover threshold function `V(τ) := max { K(G) : τ(G) ≤ τ }` (`ApexTripartite.lean`):
    (a) for all `k ≥ 1`, `a ≥ 1`, `b ≥ 2k − 1`, `c ≥ 2k − 1`, `K(K_{a, b, c}) ≥ k + 1`
    (`graphThreshold_completeTripartite_ge_of_apex`); (b) matching against Theorem 8
    (`TwoHighDeg.lean`) yields the exact formula `K(K_{1, b, b}) = ⌊(b + 3) / 2⌋` for every
    `b ≥ 1` (`graphThreshold_completeTripartite_one_balanced_eq`) and
    `K(K_{2, 2k - 1, 2k - 1}) = k + 1` for every `k ≥ 1`
    (`graphThreshold_completeTripartite_two_odd_balanced_eq`); (c) an explicit Lemma O
    (`Obstruction.lean`) construction on the complete split graph `S_{r + 3, r}` with
    `r = ⌊(4k + 1) / 3⌋` proves `K(S_{r + 3, r}) ≥ k + 1` (`graphThreshold_completeSplit_ge`),
    giving `K(S_{t, m}) ≥ ⌊(3t − 4) / 4⌋` for all `t ≥ 4, m ≥ t − 3`
    (`graphThreshold_completeSplit_ge_of_clique`) and hence `V(τ) ≥ ⌊(3τ − 4) / 4⌋` for all
    `τ ≥ 4` (with no maximum-degree cap, complementing Theorem 34's `V(τ) ≤ τ`,
    `exists_vertexCover_graphThreshold_ge`).
30. **Theorem 37 (Unbounded stability threshold on `2`-degenerate, treewidth-`≤ 2`,
    `3`-colorable graphs; full attainment of `degreeThreshold Δ`) [LEAN + HAND].** Refutes
    Conjecture A (`2`-degenerate `⇒ K(G) ≤ 2`) in the strongest possible form
    (`TwoDegenerateUnbounded.lean`): using a `(k² + 1)`-vertex `2`-degenerate `k`-blocker gadget
    `B_k` attached `2(k − 1)` times to each vertex of a core triangle (`3 + 6(k − 1)(k² + 1)`
    vertices for `k ≥ 2`, `3` for `k = 1`, and `4 + 6(k − 1)(k² + 1)` for even order),
    constructs connected `2`-degenerate, `3`-colorable graphs of treewidth `≤ 2` (explicit
    bag-size-`≤ 3` tree decomposition, hence `K_4`-minor-free, series-parallel, and planar) with
    `Δ(G) ≤ 2k` and exact threshold `K(G) = k + 1` for all `k ≥ 1`
    (`exists_twoDegenerate_treewidth_two_graphThreshold_eq`), of even order for all `k ≥ 2`
    (`exists_even_twoDegenerate_treewidth_two_graphThreshold_eq`), and attaining
    `K(G) = degreeThreshold Δ = ⌈(Δ + 1)/2⌉` for every `Δ ≥ 0`
    (`exists_twoDegenerate_treewidth_two_attains_degreeThreshold`).
31. **Theorem 38 (Tight vertex-cover bounds, exact `V(4) = 3`, and exact `K(S_{6,3}) = 4`)
    [LEAN + HAND].** Sharpens Theorem 34's degree-plus-cover sum by `2` with no degree cap on
    `G` (`VertexCoverTight.lean`): for `k ≥ 1` and any vertex cover `S` with `|S| ≤ 2k − 1` and
    `d_{G[S]}(u) + |S| ≤ 2k + 2` for all `u ∈ S`, `K(G) ≤ k`
    (`graphBound_of_vertexCover_tight`, `graphThreshold_le_of_vertexCover_tight`). Corollaries:
    `K(G) ≤ τ(G) − 1` for all `τ(G) ≥ 3` (`graphThreshold_le_vertexCover_sub_one`, strictly
    improving Theorem 34's `K(G) ≤ τ(G)` by `1`); `K(G) ≤ ⌊(|S| + d − 1)/2⌋` whenever
    `d_{G[S]}(u) ≤ d` with `d ≥ 3` (`graphThreshold_le_of_vertexCover_internal_deg_tight`);
    exact `V(4) = max { K(G) : τ(G) ≤ 4 } = 3` (`graphThreshold_le_three_of_vertexCover_le_four`,
    `exists_vertexCover_four_graphThreshold_eq_three`); and tightened unrestricted-part complete
    multipartite bound (`graphThreshold_completeMultipartite_le_of_cover_parts_tight`). Also
    proves exact `K(S_{6, 3}) = 4` in pure Lean (`3`-fold symmetric profile on `Fin 9`, `9`-leaf
    refutation tree (`3` leaves per case), zero `native_decide`; `graphThreshold_completeSplit_six_three`), improving
    Theorem 36's lower bound `⌊(3·6 − 4)/4⌋ = 3` at `t = 6` and yielding `V(6) ≥ 4`
    (`exists_vertexCover_six_graphThreshold_eq_four`).
32. **Theorem 39 (Asymmetric 3-colorable bounds and exact `K(K_{1,b,c})` for all `b, c ≥ 1`)
    [LEAN + HAND].** Via a two-stage Gale–Shapley cascade with **no degree cap on `G`** and **no
    size cap on `C`** (`ThreeColorableBound.lean`): every proper `3`-coloring `(A, B, C)` with
    `2|A| + |B| ≤ 2k` (`k ≥ 1`) satisfies `K(G) ≤ k` (`graphBound_of_threeColorable`,
    `graphThreshold_le_of_threeColorable`, `graphThreshold_le_of_threeColorable_parts`, plus local
    degree form `graphBound_of_threeColorable_local`), which is **exactly sharp at
    `2|A| + |B| = 2k + 1` for every `k ≥ 1`** via `K_{1, 2k − 1, 2k − 1}`
    (`exists_threeColorable_sharp`). Corollaries: `2a + b ≤ 2k ⇒ K(K_{a, b, c}) ≤ k` with `c`
    unrestricted (`graphThreshold_completeTripartite_le_asymmetric`); **exact threshold of the
    entire infinite two-parameter family `K_{1, b, c}`**:
    `K(K_{1, b, c}) = ⌊(min(b, c) + 3) / 2⌋` for all `b, c ≥ 1`
    (`graphThreshold_completeTripartite_one_eq`, generalizing Theorem 36's diagonal `b = c`); and
    within-`1` sandwich `⌊(min(b, c) + 3) / 2⌋ ≤ K(K_{2, b, c}) ≤ ⌊(min(b, c) + 5) / 2⌋` for
    all `b, c ≥ 1` (`graphThreshold_completeTripartite_two_sandwich`).
33. **Theorem 40 (Sharp symmetric 3-colorable bound, unified 1-exception tripartite obstruction, and
    exact `K(K_{a, b, c})` for `c ≥ 2⌊(a + b)/2⌋ − 1`) [LEAN + HAND].** Via a 3-stage construction
    (Stage 0: maximal mutual-top-`k` matching `ν` on `G`; Stage 1: Gale–Shapley between `A₁` and
    `B₁ ∪ C₁` with rank cutoff `2k` on `B₁` and `k` on `C₁`; Stage 2: Gale–Shapley on remaining
    `G[B₂, C₂]`) with **no degree cap on `G`** and **no size cap on `C`**
    (`ThreeColorableSharp.lean`): every proper `3`-coloring `(A, B, C)` with
    `d_A(y) + |A| + |B| ≤ 3k` on `B` and `d_G(z) ≤ 2k − 1` on `C` (`k ≥ 1`) satisfies `K(G) ≤ k`
    (`graphBound_of_threeColorable_sharp_local`, `graphThreshold_le_of_threeColorable_sharp_local`).
    Consequently, **`|A| + |B| ≤ 2k − 1 ⇒ K(G) ≤ k`** (`graphBound_of_threeColorable_sum`,
    `graphThreshold_le_of_threeColorable_sum`, `graphThreshold_le_of_threeColorable_sum_parts`),
    strictly improving Theorem 39's `2|A| + |B| ≤ 2k` whenever `|A| ≥ 3`, or `|A| = 2` and `|B|` is odd (and matching Theorem 39 when `|A| = 2` and `|B|` is even), and implying the universal
    3-colorable order bound `K(G) ≤ ⌊|V(G)| / 3⌋ + 1` (`graphThreshold_le_card_div_three_add_one`)
    and `K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋` (`graphThreshold_completeTripartite_le_sum`).
    Conversely, a unified 1-exception tripartite obstruction proves `K(K_{a, b, c}) ≥ k + 1`
    whenever `k ≥ 1`, `a, b ≥ 1`, `a + b ≥ 2k`, and `c ≥ 2k − 1`
    (`graphThreshold_completeTripartite_ge_of_sum`), establishing **exact pointwise sharpness of
    `|A| + |B| ≤ 2k − 1` for every `k ≥ 1` and every split `a + b = 2k` (`a, b ≥ 1`)** via
    `K_{a, b, 2k − 1}` (`exists_threeColorable_sum_sharp`), the **exact threshold
    `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋` for all `a, b ≥ 1` and `c ≥ 2⌊(a + b) / 2⌋ − 1`**
    (`graphThreshold_completeTripartite_eq_of_large_third`), exact `K(K_{t, t, c}) = t + 1` for
    all `t ≥ 1, c ≥ 2t − 1` (`graphThreshold_completeTripartite_sym_third_eq`), and exact
    `K(K_{2, b, c}) = ⌊(b + 4) / 2⌋` for all `1 ≤ b ≤ c` with `b` odd or `b < c`
    (`graphThreshold_completeTripartite_two_eq`, resolving Theorem 39's `K_{2, b, c}` sandwich
    everywhere except the even diagonal `b = c = 2m`).
34. **Theorem 41 (Even-order complete tripartite bound via Discrete IVT and complete exact
    `K(K_{2, b, c})` classification) [LEAN + HAND].** Introducing a bipartite one-edge deletion
    sensitivity lemma (deleting one edge changes the matchedness status of at most `2` vertices
    between any two `1`-stable matchings) and a Discrete Intermediate Value Theorem interpolating
    one non-hot `U_A`–`U_B` edge at a time between `H_full` and `G_BC` (`EvenTripartite.lean`):
    every even-order complete tripartite graph `K_{|A|, |B|, |C|}` (`2 ∣ |V(G)|`) with `k ≥ 1`,
    `|A| + |B| ≤ 2k`, and `|A| + |C| ≤ 2k` (**no degree cap on part `A`**, which may have degree up
    to `4k − 4` when `|A| ≥ 2`) satisfies `K(G) ≤ k` (`graphBound_of_even_completeTripartite`,
    `graphThreshold_le_of_even_completeTripartite`, `graphThreshold_completeTripartite_le_even`).
    Corollaries: `K(K_{2r, 2m, 2m}) ≤ r + m` for all `1 ≤ r + m`
    (`graphThreshold_completeTripartite_even_diag_le`, strictly improving Theorem 40's `r + m + 1`
    across the entire two-parameter even diagonal `1 ≤ r ≤ m` and recovering Theorem 19's
    `K(K_{2m, 2m, 2m}) = 2m` at `r = m`); exact `K(K_{2, 2m, 2m}) = m + 1` for every `m ≥ 1`
    (`graphThreshold_completeTripartite_two_even_eq`), closing the sole remaining gap of Theorem 40;
    complete exact formula `K(K_{2, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 1 else ⌊(min(b, c) + 4) / 2⌋`
    for **every** `b, c ≥ 1` (`graphThreshold_completeTripartite_two_eq_all`,
    `graphThreshold_completeTripartite_two_eq_all_sym`); and explicit parity-jump plateau
    `K(K_{2, 2m − 1, 2m − 1}) = K(K_{2, 2m, 2m}) = m + 1 < m + 2 = K(K_{2, 2m, 2m + 1})`
    (`graphThreshold_completeTripartite_two_even_jump`).
35. **Theorem 42 (Balanced-orientation universal minimum-degree lower bounds, exact 2-parameter
    even-diagonal `K(K_{2r, 2m, 2m}) = r + m`, exact `K(K_{2m, 2m, 2m, 2m}) = 3m`, and universal
    within-1 complete multipartite sandwiches) [LEAN + HAND].** Combining a classical balanced
    graph orientation (`exists_balanced_orientation`: every finite simple graph `H` admits an
    asymmetric orientation with `d^+(v) ≥ ⌊deg_H(v) / 2⌋`, derived internally from
    `|d^+(v) - d^-(v)| ≤ 1`) with a triangle and pad-matching obstruction
    (`not_graphBound_of_triangle_pad_matching`, `graphThreshold_ge_of_triangle_pad_matching`,
    `BalancedOrientation.lean`):
    - **Universal dense minimum-degree lower bounds:** every odd-order graph `G` with
      `|V| + 3 ≤ 2d` and `δ(G) ≥ d` satisfies `K(G) ≥ ⌊d / 2⌋` (`graphThreshold_ge_of_odd_minDeg`),
      every nonempty even-order graph `G` with `|V| + 4 ≤ 2d` and `δ(G) ≥ d` satisfies
      `K(G) ≥ ⌊(d − 1) / 2⌋` (`graphThreshold_ge_of_even_minDeg`), and every nonempty dense
      `d`-regular graph is pinned to within `1` (or within `2` when both `|V|` and `d` are even;
      `graphThreshold_regular_dense_sandwich`).
    - **Complete tripartite graphs:** for every `1 ≤ a ≤ b ≤ c` with `a + b` odd and
      (`2 ∣ c ∨ b < c`), `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋`
      (`graphThreshold_completeTripartite_eq_of_odd_sum`); across the entire two-parameter even
      diagonal left open by Theorem 41 (`1 ≤ r ≤ m`), `K(K_{2r, 2m, 2m}) = r + m`
      (`graphThreshold_completeTripartite_even_diag_eq`) with explicit parity-jump plateau
      `K(K_{2r − 1, 2m, 2m}) = r + m = K(K_{2r, 2m, 2m}) < r + m + 1 = K(K_{2r + 1, 2m, 2m})`
      for all `1 ≤ r < m` (`graphThreshold_completeTripartite_even_diag_jump`); and **every**
      complete tripartite graph `1 ≤ a ≤ b ≤ c` satisfies the universal within-1 sandwich
      `max(2, ⌊(a + b) / 2⌋) ≤ K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋`
      (`graphThreshold_completeTripartite_sandwich_all`).
    - **Balanced complete `r`-partite graphs (`r ≥ 4`):** exact `K(K_{2m, 2m, 2m, 2m}) = 3m` for
      every `m ≥ 1` (`graphThreshold_completeQuadripartite_even_eq`), universal within-1 sandwich
      `(r − 1)m − 1 ≤ K(K_{(2m)^r}) ≤ (r − 1)m` for all `r ≥ 3, m ≥ 1`
      (`graphThreshold_completeMultipartite_balanced_even_sandwich`), and universal within-1
      sandwich `⌊(r − 1)t / 2⌋ ≤ K(K_{t^r}) ≤ ⌊(r − 1)t / 2⌋ + 1` for all `r ≥ 4` and odd `t ≥ 1`
      (`graphThreshold_completeMultipartite_balanced_odd_sandwich`).
36. **Theorem 43 (Relaxed-orientation / Hakimi-cut universal minimum-degree lower bounds, width-1
    dense even regular graphs, exact `K_{(2m)^r}` for `(r − 4)m ≤ 3` and cocktail party `K_{2^r}`
    for `3 ≤ r ≤ 7`, and exact complete tripartite `K(K_{a, b, c})` outside seven one-parameter
    diagonal lines) [LEAN + HAND].** Generalizing Hakimi's (1965) orientation criterion to allow
    bounded external donations (`exists_relaxed_orientation_of_cut`) and upgrading Lemma O to
    **Relaxed Lemma O** (`not_isKStable_of_party_relaxed`: pads may rank a party vertex `b_r` at
    `≤ k` whenever `b_r` ranks them at `≥ rank(b_r, b_{r + 2}) + k`) yields a cut criterion
    (`not_graphBound_of_triangle_pad_matching_cut`, `graphThreshold_ge_of_triangle_pad_matching_cut`,
    `RelaxedOrientation.lean`) that removes balanced-orientation parity/slack losses:
    - **Universal dense minimum-degree lower bounds and width-1 even regular graphs:** odd `|V|`
      with `3m − 5 ≤ |V| ≤ 4m − 5` and `δ(G) ≥ 2m − 1` implies `K(G) ≥ m`
      (`graphThreshold_ge_of_odd_minDeg_relaxed`); nonempty even `|V|` with `8m − 6 ≤ 3|V|`,
      `|V| + 4 ≤ 4m`, and `δ(G) ≥ 2m` implies `K(G) ≥ m`
      (`graphThreshold_ge_of_even_minDeg_relaxed`); and every nonempty even-order `d`-regular graph
      with even `d ≥ 4`, `|V| + 4 ≤ 2d`, and `4d − 6 ≤ 3|V|` satisfies
      `d / 2 ≤ K(G) ≤ d / 2 + 1` (`graphThreshold_regular_even_width_one`, tightening Theorem 42c's
      width-`2` sandwich to width `1`).
    - **Balanced even complete `r`-partite graphs and cocktail party graphs:**
      `K(K_{(2m)^r}) = (r − 1)m` for all `r ≥ 3, m ≥ 1` with `(r − 4)m ≤ 3`
      (`graphThreshold_completeMultipartite_even_eq`, settling `K_{2^5}, K_{4^5}, K_{6^5}, K_{2^6},
      K_{2^7}` beyond `r = 3, 4`), and exact cocktail party `K(K_{2^r}) = r − 1` for `3 ≤ r ≤ 7`
      (`graphThreshold_cocktailParty_eq`).
    - **Complete tripartite graphs:** a general odd-order surplus lower bound
      (`graphThreshold_completeTripartite_ge_of_surplus`) determines the exact formula
      `K(K_{a, b, c}) = (a + b) / 2` if `2 ∣ a ∧ 2 ∣ b ∧ b = c` and `⌊(a + b + 2) / 2⌋` otherwise
      for **every** `1 ≤ a ≤ b ≤ c` outside seven one-parameter diagonal lines (`K_{a, a, a}`,
      `K_{a, a, a + 1}` for odd `a ≥ 5`; `K_{a, a, a + 1}`, `K_{a, a, a + 2}`, `K_{a, a + 1, a + 1}`
      for even `a ≥ 6`; `K_{a, a + 2, a + 2}`, `K_{a, a + 2, a + 3}` for odd `a ≥ 3`;
      `graphThreshold_completeTripartite_eq_except_seven_lines`). Corollaries settle **all**
      `1 ≤ a ≤ b ≤ c` with spread `c ≥ a + 4`
      (`graphThreshold_completeTripartite_eq_of_spread_ge_four`), all `K_{4, b, c}` with `b, c ≥ 3`
      (`graphThreshold_completeTripartite_four_eq`, which together with Theorems 39 and 41 for
      `min(b, c) ≤ 2` settles all `b, c ≥ 1` with zero exceptions), all `K_{3, b, c}` with
      `3 ≤ b ≤ c` except `(5, 5)` and `(5, 6)` (`graphThreshold_completeTripartite_three_eq_of_ne`,
      with `min(b, c) ≤ 2` likewise settled by Theorems 39 and 41),
      the odd-sum diagonal `K(K_{2r, 2m + 1, 2m + 1}) = r + m + 1` for `1 ≤ r ≤ m` with `r < m ∨ r ≤ 2`
      (`graphThreshold_completeTripartite_odd_sum_diag_eq`), and the even-sum odd diagonal
      `K(K_{2r + 1, 2m + 1, 2m + 1}) = r + m + 2` for `1 ≤ r`, `r + 2 ≤ m`
      (`graphThreshold_completeTripartite_even_sum_odd_diag_eq`).
37. **Theorem 44 (Tighter vertex-cover bound `K(G) ≤ τ(G) − 2`, sharp `3 / 4` complete-split lower
    bounds, exact `V(5) = 3, V(6) = 4, V(7) = 5`, and exact complete split thresholds)
    [LEAN + HAND].** With **no maximum-degree cap on `G`** (`VertexCoverSubTwo.lean`):
    - **Upper bound (`K(G) ≤ τ(G) − 2`):** for every `k ≥ 3` and every finite simple graph `G` with
      a vertex cover `S` of size `|S| ≤ k + 2`, `K(G) ≤ k` (`graphBound_of_vertexCover_le_add_two`),
      hence `K(G) ≤ τ(G) − 2` for every `τ(G) ≥ 5` (`graphThreshold_le_vertexCover_sub_two`,
      strictly improving Theorem 38's `τ(G) − 1` by `1` across all `τ ≥ 5`). Immediate corollaries:
      `τ(G) ≤ 5 ⇒ K(G) ≤ 3`, `τ(G) ≤ 6 ⇒ K(G) ≤ 4`, `τ(G) ≤ 7 ⇒ K(G) ≤ 5`
      (`graphThreshold_le_three_of_vertexCover_le_five`,
      `graphThreshold_le_four_of_vertexCover_le_six`,
      `graphThreshold_le_five_of_vertexCover_le_seven`), and for every complete multipartite graph
      with one unrestricted part `a_{i_0}` and `∑_{l ≠ i_0} a_l ≥ 5`,
      `K(K_{a_0, …, a_{r-1}}) ≤ (∑_{l ≠ i_0} a_l) − 2`
      (`graphThreshold_completeMultipartite_le_of_cover_sub_two`).
    - **Sharp `3 / 4` complete-split lower bound via Relaxed Lemma O:** applying Theorem 43.2 to
      `S_{p + 3, p}` (`p ≥ 1`) improves Theorem 36's `⌊(3t − 4) / 4⌋` lower bound to
      `K(S_{p + 3, p}) ≥ ⌊(3p + 4) / 4⌋ + 1` (`graphThreshold_completeSplit_ge_relaxed`), yielding
      `K(S_{t, m}) ≥ ⌊(3t − 1) / 4⌋` for all `t ≥ 4, m ≥ t − 3`
      (`graphThreshold_completeSplit_ge_of_clique_relaxed`) and hence `V(t) ≥ ⌊(3t − 1) / 4⌋` for
      all `t ≥ 4` (`exists_vertexCover_graphThreshold_ge_relaxed`).
    - **Three consecutive exact vertex-cover extrema (`V(5) = 3, V(6) = 4, V(7) = 5`):** combining
      the upper and lower bounds closes `V(5) = 3` (attained by `S_{5, 2}`,
      `exists_vertexCover_five_graphThreshold_eq_three`), `V(6) = 4` (attained by `S_{6, 3}`,
      pairing `graphThreshold_le_four_of_vertexCover_le_six` with Theorem 38's
      `exists_vertexCover_six_graphThreshold_eq_four`), and `V(7) = 5` (attained by `S_{7, 4}`,
      `exists_vertexCover_seven_graphThreshold_eq_five`) with zero gap.
    - **Exact complete split thresholds:** applying Relaxed Lemma O to `S_{3 + a + 2c, a}`
      (`1 ≤ a ≤ 4, c ≥ 0`) yields the exact closed form `K(S_{t, a}) = ⌊(t + a − 1) / 2⌋` for all
      `1 ≤ a ≤ 4`, `a + 3 ≤ t`, and `t + a ≥ 7` (`graphThreshold_completeSplit_eq_of_indep_le_four`),
      together with complete exact formulas for **every `m ≥ 0`**:
      `K(S_{5, m}) = 3` (`graphThreshold_completeSplit_five_eq`),
      `K(S_{6, m}) = if m ≤ 2 then 3 else 4` (`graphThreshold_completeSplit_six_eq`), and
      `K(S_{7, m}) = if m ≤ 1 then 3 else if m ≤ 3 then 4 else 5`
      (`graphThreshold_completeSplit_seven_eq`).
38. **Theorem 45 (Odd-cycle obstructions, triangle-free `10k − 5` family, arbitrary-girth
    `3`-colorable `2k`-regular degree-threshold extremals, and non-existence of finite
    forbidden-subgraph characterizations) [LEAN + HAND].** Generalizing Relaxed Lemma O and
    Hakimi-cut lower bounds from triangles to arbitrary odd cycles `C_{2s+1}` (`HighGirthThreshold.lean`):
    - **Odd-cycle relaxed obstruction & Hakimi-cut criterion:** `not_isKStable_of_oddCycle_relaxed`,
      `not_graphBound_of_oddCycle_pad_matching_cut`, `graphThreshold_ge_of_oddCycle_pad_matching_cut`.
    - **Explicit triangle-free `2k`-regular family on `10k − 5` vertices:** for every `k ≥ 1`, a
      connected, triangle-free, `2k`-regular graph on `Fin (10k − 5)` attains `K(G) = k + 1`
      (`exists_connected_triangleFree_regular_threshold_eq`), so connected triangle-free graphs
      attain `degreeThreshold Δ` for every `Δ : ℕ`
      (`exists_connected_triangleFree_attains_degreeThreshold`).
    - **Universal `ℤ_2^E` girth-doubling lift & arbitrary-girth `3`-colorable extremals:**
      iterated edge-flip lifts construct finite connected `d`-regular bipartite graphs with a
      perfect matching and extended girth `≥ g` (`exists_connected_regular_bipartite_matching_of_girth_ge`).
      Attaching `k − 1` edge-deleted copies to each vertex of `C_{2g+1}` yields, for every `k ≥ 1`
      and `g ≥ 3`, a connected, `3`-colorable, `2k`-regular graph with `egirth ≥ g`, `girth ≥ g`,
      and `K(G) = k + 1` (`exists_connected_regular_highGirth_threeColorable_threshold_eq`, and full
      `degreeThreshold Δ` attainment for every `Δ ≥ 2, g ≥ 3`,
      `exists_connected_highGirth_threeColorable_attains_degreeThreshold`; the `k = 1` case `C_{2g+1}`
      matches Chen's odd-cycle result).
    - **Infinitude of minimal forbidden subgraphs & non-existence of finite characterizations:**
      for every `k ≥ 1` and `g ≥ 3`, there exists a connected, `3`-colorable, edge-minimal and
      vertex-minimal forbidden subgraph `H` for `GraphBound · k` with `egirth ≥ g`, `girth ≥ g`,
      `Δ(H) ≤ 2k`, and `K(H) = k + 1` (`exists_minimal_forbidden_subgraph_girth_ge`). Consequently,
      for every `k ≥ 1` (resolving the finiteness question for `{G : K(G) ≤ 2}` and all higher `k`),
      `{G : K(G) ≤ k}` admits neither a finite forbidden-subgraph characterization
      (`no_finite_forbidden_subgraph_characterization`) nor a finite forbidden-induced-subgraph
      characterization (`no_finite_forbidden_induced_subgraph_characterization`).
39. **Theorem 46 (Complete exact matching-number extremal theorem `max { K(G) : ν(G) ≤ m } = if m ≤ 2 then m + 1 else m` and Master High-Degree + Residual-Matching Bound) [LEAN + HAND].** With **no maximum-degree cap** and **no vertex-order cap** (`MatchingNumber.lean`):
    - **Master High-Degree + Residual-Matching Bound:** for every `k ≥ 1` and every `X ⊆ V(G)` containing all vertices of degree `≥ 2k`, if `|X| + ν(G − X) ≤ k + 1`, then `K(G) ≤ k` (`graphBound_of_highDeg_residualMatching_le_add_one`, `graphThreshold_le_of_highDeg_residualMatching`, `graphThreshold_le_of_highDegVerts_residualMatching`).
    - **Tutte–Berge formula (classical helper derived from Mathlib's `SimpleGraph.tutte`) & connected-component decomposition:** `matchingNumber_le_barrier`, `exists_tutteBerge_barrier`, and `graphBound_of_connectedComponents`.
    - **Complete exact matching-number extremal theorem (all `m ≥ 0`):** `K(G) ≤ if ν(G) ≤ 2 then ν(G) + 1 else ν(G)` (`graphBound_of_matchingNumber_le`, `graphThreshold_le_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_eq_zero`, `graphThreshold_le_of_matchingNumber`), attained universally for every `m ≥ 0` by `K_{2m+1}` (`exists_matchingNumber_graphThreshold_eq`), closing `max { K(G) : ν(G) ≤ m } = 1, 2, 3, 3, 4, 5, …` with zero gap.
    - **Exact small-matching-number dichotomies & connected sharpenings:** for `ν(G) ≤ 1`, `K(G) = 2 ↔ ¬ G.CliqueFree 3` (`graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`, `graphThreshold_eq_two_iff_of_matchingNumber_le_one`) and `K(G) = 1` for every connected `G` with `|V| ≥ 4` (`graphThreshold_eq_one_of_connected_matchingNumber_le_one`); for `ν(G) ≤ 2`, `K(G) = 3 ↔ ¬ G.CliqueFree 5` (`graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`, `graphThreshold_eq_three_iff_of_matchingNumber_le_two`) and `K(G) ≤ 2` for every connected `G` with `|V| ≥ 6` (`graphThreshold_le_two_of_connected_matchingNumber_le_two`).
40. **Theorem 47 (Complete exact block-degree, cactus, block-order, and circumference stability threshold theory) [LEAN + HAND].** With **no maximum-degree cap** and **no vertex-order cap** (`BlockBound.lean`):
    - **Master Block-Parent Bound (`graphBound_of_blockParent`, `graphThreshold_le_of_blockParent`):** any finite simple graph admitting a well-founded adhesion-`1` parent map `par : V → Option V` whose non-child degree at every vertex is at most `k − 1` (`k ≥ 1`) satisfies `GraphBound G k` (hence `K(G) ≤ k`), via a direct top-down alternating matching leaving at most one non-`k`-immune vertex per block.
    - **Complete exact block-degree extremal theorem (all `d ≥ 0`):** if every `2`-connected induced subgraph of `G` has maximum degree at most `d` (`BlockMaxDegLe G d`, i.e., `Δ_block(G) ≤ d`), then `K(G) ≤ if d ≤ 1 then 1 else d + 1` (`graphBound_of_blockMaxDegLe`, `isAcyclic_of_blockMaxDegLe_one`, `graphThreshold_eq_one_of_blockMaxDegLe_one`, `graphThreshold_le_of_blockMaxDegLe`), attained with zero gap for every `d ≥ 0` (`exists_blockMaxDegLe_graphThreshold_eq`: `K_1` for `d ≤ 1`, `TwoDeg.G d false` for `d ≥ 2`).
    - **Complete exact cactus graph theorem:** a finite simple graph is a cactus (every edge belongs to at most one simple cycle, `IsCactus G`) if and only if `BlockMaxDegLe G 2` (`isCactus_iff_blockMaxDegLe_two`); every finite cactus graph satisfies `K(G) ≤ 3` (`graphBound_three_of_isCactus`, `graphThreshold_le_three_of_isCactus`), with exact maximum `3` attained by the connected `33`-vertex triangle cactus `TwoDeg.G 2 false` (`exists_cactus_graphThreshold_eq_three`).
    - **Complete exact block-order extremal theorem (all `b ≥ 0`):** if every `2`-connected induced subgraph of `G` has at most `b` vertices (`BlockMaxOrderLe G b`), then `K(G) ≤ if b ≤ 2 then 1 else b` (`blockMaxDegLe_of_blockMaxOrderLe`, `graphThreshold_le_of_blockMaxOrderLe`), attained with zero gap for every `b ≥ 0` (`exists_blockMaxOrderLe_graphThreshold_eq`: `K_1` for `b ≤ 2`, `TwoDeg.G (b − 1) false` for `b ≥ 3`).
    - **Sharp circumference phase transition (`c(G) ≤ 3` bounded vs `c(G) ≤ 4` unbounded):** `c(G) ≤ 2 ⇒ K(G) = 1` (`graphThreshold_eq_one_of_circumferenceLe_two`); `c(G) ≤ 3 ⇒ BlockMaxOrderLe G 3` and `K(G) ≤ 3` (`blockMaxOrderLe_three_of_circumferenceLe_three`, `graphThreshold_le_three_of_circumferenceLe_three`) with exact maximum `3` on `33` vertices (`exists_circumferenceLe_three_graphThreshold_eq_three`); whereas `c(G) ≤ 4` has unbounded threshold `K(G) = k + 1` for every `k ≥ 1` (`exists_circumferenceLe_four_graphThreshold_eq`) and attains `degreeThreshold Δ` for every `Δ ≥ 0` (`exists_circumferenceLe_four_attains_degreeThreshold`).
41. **Theorem 48 (Strong-`3`-coloring / bounded-treewidth + `K_{2,c+1}`-free stability bounds, chordal `K_{2,c+1}`-free bounds, and outerplanar thresholds) [LEAN + HAND].** With **no maximum-degree cap** and **no vertex-order cap** (`TreewidthCodegree.lean`), establishing the double-necessity dichotomy contrasting Theorem 37 (treewidth `≤ 2` unbounded) and Theorem 45 (`C_4`-free / high-girth unbounded):
    - **Master Strong-`3`-Coloring + Codegree Bound (`graphBound_of_strongReach3_codegree`, `graphBound_one_of_codegreeLe_zero`, `graphThreshold_eq_one_of_codegreeLe_zero`, `graphThreshold_le_of_strongColoring3Le_codegreeLe`):** if `G` admits a linear ordering `e` with at most `s₂` strongly `2`-reachable and at most `s₃` strongly `3`-reachable earlier vertices per vertex and `CodegreeLe G c` (`K_{2,c+1}`-free), then `K(G) ≤ s₂ + c · s₃ + 1`; hence `StrongColoring3Le G s ∧ CodegreeLe G c ⇒ K(G) ≤ if c = 0 then 1 else s(c + 1) + 1`, and `CodegreeLe G 0 ⇒ K(G) = 1`.
    - **Bounded-Treewidth + `K_{2,c+1}`-Free (`strongColoring3Le_of_treewidthLe`, `graphBound_one_of_treewidthLe_one`, `graphThreshold_eq_one_of_treewidthLe_one`, `graphBound_of_treewidthLe_codegreeLe`, `graphThreshold_le_of_treewidthLe_codegreeLe`, `graphThreshold_le_five_of_treewidthLe_two_c4Free`):** `TreewidthLe G w ⇒ StrongColoring3Le G w`, `TreewidthLe G 1 ⇒ K(G) = 1`, and `TreewidthLe G w ∧ CodegreeLe G c ⇒ K(G) ≤ if w ≤ 1 ∨ c = 0 then 1 else w(c + 1) + 1` (in particular, `C_4`-free graphs of treewidth `≤ 2` satisfy `K(G) ≤ 5`).
    - **Chordal + `K_{2,c+1}`-Free (`treewidthLe_of_isChordal_codegreeLe`, `graphThreshold_le_of_isChordal_codegreeLe`, `blockMaxOrderLe_three_of_isChordal_c4Free`, `graphThreshold_le_three_of_isChordal_c4Free`, `exists_chordal_c4Free_graphThreshold_eq_three`):** every chordal `K_{2,c+1}`-free graph has `TreewidthLe G (c + 1)` and `K(G) ≤ if c = 0 then 1 else (c + 1)^2 + 1`; every `C_4`-free chordal graph has `BlockMaxOrderLe G 3` and `K(G) ≤ 3`, with exact maximum `3` attained by the `33`-vertex connected witness `TwoDeg.G 2 false`.
    - **Outerplanar Thresholds (`codegreeLe_two_of_isOuterplanar`, `treewidthLe_two_of_isOuterplanar`, `graphBound_seven_of_isOuterplanar`, `graphThreshold_le_seven_of_isOuterplanar`, `graphThreshold_le_five_of_isOuterplanar_c4Free`, `twoDeg_two_isOuterplanar`, `exists_outerplanar_c4Free_graphThreshold_eq_three`, `OuterK5.*`, `exists_outerplanar_graphThreshold_eq_five`):** every outerplanar graph (`IsOuterplanar G`) has `CodegreeLe G 2` and `TreewidthLe G 2`, hence `K(G) ≤ 7` (and `K(G) ≤ 5` when `C_4`-free); conversely, the explicit `417`-vertex connected outerplanar graph `OuterK5.G` (`Δ(G) ≤ 8`) satisfies `K(OuterK5.G) = 5` (so `5 ≤ max_{outerplanar} K(G) ≤ 7`), and `TwoDeg.G 2 false` gives `3 ≤ max_{C_4-free outerplanar} K(G) ≤ 5`.
    - **Double-Necessity Dichotomy & Quantitative Sharpness (`twoDeg_isChordal`, `twoDeg_treewidthLe_two`, `twoDeg_codegreeLe`, `exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq`, `exists_chordal_treewidthLe_two_graphThreshold_eq`, `codegreeLe_one_of_five_le_egirth`, `exists_c4Free_graphThreshold_eq`):** dropping `CodegreeLe` yields connected chordal `tw ≤ 2` (`StrongColoring3Le G 2`) graphs with `K(G) = k + 1` (`k ≥ 2`); dropping `TreewidthLe` / `StrongColoring3Le` yields connected `C_4`-free graphs with `K(G) = k + 1` (`k ≥ 1`); keeping both (`IsChordal ∧ TreewidthLe · 2 ∧ CodegreeLe · c`) still attains `K(G) = c + 2` for every `c ≥ 1`.
42. **Theorem 49 (Explicit `C_4`-free outerplanar graph with `K(G) = 4`, separating `C_4`-free outerplanar from `C_4`-free chordal) [LEAN + HAND].** Constructs a `207`-vertex connected `C_4`-free (`CodegreeLe · 1`) outerplanar graph `OuterC4FreeK4.G` (`Δ(G) ≤ 7`) attaining **`K(OuterC4FreeK4.G) = 4`** (`OuterC4FreeK4.lean`: `OuterC4FreeK4.card_V`, `OuterC4FreeK4.isOuterplanar_G`, `OuterC4FreeK4.codegreeLe_one_G`, `OuterC4FreeK4.connected_G`, `OuterC4FreeK4.degree_le_seven`, `OuterC4FreeK4.not_graphBound_three_G`, `OuterC4FreeK4.graphBound_four_G`, `OuterC4FreeK4.graphThreshold_G`, `exists_outerplanar_c4Free_graphThreshold_eq_four`, `exists_treewidthLe_two_c4Free_graphThreshold_eq_four`). This narrows both `max_{C_4-free outerplanar} K(G)` and `max_{tw ≤ 2, C_4-free} K(G)` from `[3, 5]` (Theorem 48) to **`{4, 5}`** and strictly separates `C_4`-free outerplanar (`≥ 4`) from `C_4`-free chordal (`= 3`, Theorem 48.3).
43. **Theorem 50 (Universal `2`-core stability reduction, exact `2`-core degree and pseudoforest thresholds, and feedback edge number bounds) [LEAN + HAND].** Via a universal `2`-core pendant-forest extension (`exists_twoCore_extension`, `bestOutRank_le_twoCoreDeg_add_one`) with **no cap on `Δ(G)` or `|V(G)|`** (`TwoCoreThreshold.lean`):
    - **Master `2`-Core Asymmetric Bipartite High-Degree Bound (`graphBound_of_twoCore_highDeg_bipartite_asym`, `graphThreshold_le_of_twoCore_highDeg_bipartite_asym`, `graphThreshold_le_of_twoCore_maxDeg_bipartite`):** for `k ≥ 2`, if `{v ∈ twoCore G : 2k ≤ twoCoreDeg G v}` is `2`-colorable (`A ⊔ B`) with `twoCoreDeg G v ≤ 2k` on `B` (unrestricted `twoCoreDeg` on `A` and unrestricted `G.degree` everywhere), then `K(G) ≤ k`.
    - **Exact `2`-Core Maximum-Degree Threshold (`graphBound_of_twoCoreDeg_le`, `graphThreshold_le_of_twoCoreDeg_le`, `exists_connected_twoCoreDeg_le_graphThreshold_eq`):** `Δ(twoCore G) ≤ d ⇒ K(G) ≤ d / 2 + 1` for every `d ≥ 0` (generalizing Fanelli–Moscardelli's degree bound from `Δ(G)` to `Δ(twoCore G)`), attained for every `d ≥ 2` by connected graphs of arbitrarily large `Δ(G) ≥ M`.
    - **Exact Pseudoforest & Subcubic-`2`-Core Thresholds (`graphBound_two_of_isPseudoforest`, `graphThreshold_le_two_of_isPseudoforest`, `graphBound_two_of_twoCoreDeg_le_three`, `graphThreshold_le_two_of_twoCoreDeg_le_three`, `exists_pseudoforest_graphThreshold_eq_two`):** `max { K(G) : G pseudoforest } = max { K(G) : Δ(twoCore G) ≤ 3 } = 2`, attained at arbitrarily large `Δ(G)` (`K_3` with `M` pendant leaves; generalizing Chen's `K(C_{2m+1}) = 2` on odd cycles).
    - **Feedback Edge Number (Cyclomatic Number) Bounds (`card_edgeFinset_add_one_le_of_isAcyclic`, `sum_twoCoreDeg_sub_two_le`, `graphBound_one_of_feedbackEdgeLe_zero`, `graphThreshold_eq_one_of_feedbackEdgeLe_zero`, `isPseudoforest_of_feedbackEdgeLe_one`, `graphBound_of_feedbackEdgeLe_odd`, `graphThreshold_le_two_of_feedbackEdgeLe_three`, `graphThreshold_le_of_feedbackEdgeLe`, `exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three`):** `fen(G) = 0 ⇒ K(G) = 1`; `fen(G) ≤ 1 ⇒ IsPseudoforest G`; `fen(G) ≤ 2k − 1 ⇒ K(G) ≤ k` (`k ≥ 2`), giving exact `max { K(G) : fen(G) ≤ e } = 2` for `e ∈ {1, 2, 3}`, general `K(G) ≤ max(2, ⌊e / 2⌋ + 1)` for all `e`, and connected `fen(G) ≤ 6` witnesses with `K(G) = 3` at arbitrarily large `Δ(G)` (`K_5` with `M` pendant leaves).
44. **Theorem 51 (Exact power-law exponent separation between edge count `Θ(m^{1/2})` and feedback edge number `Θ(e^{2/3})`) [LEAN + HAND].** Resolves the asymptotic scaling of `K(G)` by both edge count `|E(G)|` and feedback edge number `fen(G)` with **no cap on `Δ(G)` or `|V(G)|`** (`FeedbackEdgeThreshold.lean`), refuting the naive `O(e^{1/2})` expectation for `fen(G)` (predicted by `K_n` and `|E(G)|`) because pendant leaves contribute `0` to `fen(G)` while absorbing `k` rank positions on high-degree core cliques:
    - **Master Degree-Exceedance Bound & Exact `Θ(m^{1/2})` Edge-Count Scaling (`graphBound_of_card_deg_gt`, `graphThreshold_le_of_card_deg_gt`, `graphBound_of_card_edgeFinset_sq`, `two_mul_graphThreshold_sq_add_le_six_mul_edges`, `graphThreshold_sq_lt_three_mul_edges`, `graphThreshold_eq_one_of_card_edgeFinset_le_two`, `graphBound_two_of_card_edgeFinset_le_nine`, `graphThreshold_le_two_of_card_edgeFinset_le_nine`, `exists_connected_card_edgeFinset_le_graphThreshold_ge`):** if `k ≥ 1` and `3 · |{v : G.degree v > k}| ≤ 2k + 2`, then `K(G) ≤ k`. Double-counting gives `6 |E(G)| < (2k + 3)(k + 1) ⇒ K(G) ≤ k`, hence `2 K(G)^2 + K(G) ≤ 6 |E(G)|` and `K(G)^2 < 3 |E(G)|` whenever `2 ≤ K(G)`. Conversely, for every `m ≥ 3`, odd cliques `K_{2r+1}` give a connected graph with `|E(G)| ≤ m` and `m < 4 K(G)^2`. Exact low-edge jump points: `|E(G)| ≤ 2 ⇒ K(G) = 1` (sharp at `K_3`, `3` edges) and `|E(G)| ≤ 9 ⇒ K(G) ≤ 2` (sharp at `K_5`, `10` edges).
    - **Exact `O(e^{2/3})` Feedback-Edge Upper Bound (`graphBound_of_feedbackEdgeLe_poly`, `graphThreshold_le_of_feedbackEdgeLe_poly`, `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`):** combining a greedy min-`twoCoreDeg` independent transversal inside `twoCore G` with the universal `2`-core extension (Theorem 50) gives `(4e + k − 3)^2 ≤ (4k + 1)(k − 1)^2 ⇒ K(G) ≤ k` for every `k ≥ 3`, hence `(K(G))^3 ≤ 8 e^2` for all `e ≥ 1` (sharp with exact equality `8 = 8` at `K_3`, `e = 1, K = 2`).
    - **Matching `Ω(e^{2/3})` Connected Family & Refutation of `O(e^{1/2})` (`exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`, `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq`, `exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq`, `exists_connected_feedbackEdgeLe_graphThreshold_cube_ge`, `exists_connected_feedbackEdgeLe_super_sqrt`):** an explicit connected two-parameter family (`t` disjoint triangles completely joined to `t − 1` cliques `K_{2m}`, each clique vertex carrying `(t − 1)m + 1` pendant leaves) satisfies `FeedbackEdgeLe G ((3t − 1)(2(t − 1)m) + (t − 1)m(2m − 1) + 1)` and `K(G) ≥ (t − 1)m + 2` (exact equality whenever `2m + 3t ≤ 2(t − 1)m + 3`). Balancing at `(t, m) = (s + 1, 3s)` (`s ≥ 2`) yields `FeedbackEdgeLe G (36 s^3 + 9 s^2 + 1)` with exact `K(G) = 3 s^2 + 2` (`e^2 / K(G)^3 → 48`), proving `e^2 ≤ 845 K(G)^3` for every `e ≥ 1` and `∀ C, ∃ e ≥ 1, G connected, FeedbackEdgeLe G e ∧ C · e < K(G)^2`.
45. **Theorem 52 (`2`-Core two-high-degree bound, improved linear feedback-edge bound `fen ≤ 3k − 3`, and exact small-`fen` thresholds for `0 ≤ e ≤ 6`) [LEAN + HAND].** Lifts the two-high-degree theorem (Theorem 8) to `twoCore G`, sharpens the linear feedback-edge bound by a factor of `3 / 2`, and settles the exact small-`fen` threshold table for all `0 ≤ e ≤ 6` with **no cap on `Δ(G)` or `|V(G)|`** (`SmallFeedbackEdge.lean`):
    - **`2`-Core Two-High-Degree Bound (`graphBound_of_twoCore_two_high_degree`, `graphThreshold_le_of_twoCore_two_high_degree`):** for every `k ≥ 2`, if at most `2` vertices of `twoCore G` have `twoCoreDeg G v ≥ 2k`, then `GraphBound G k` (`K(G) ≤ k`), with no restriction on `Δ(G)` or on `twoCoreDeg` at those `≤ 2` vertices.
    - **Improved Linear Feedback-Edge Bound & Exact `fen ≤ 6` (`graphBound_of_feedbackEdgeLe_three_mul`, `graphThreshold_le_of_feedbackEdgeLe_div_three`, `graphThreshold_le_three_of_feedbackEdgeLe_six`):** for every `k ≥ 2`, `FeedbackEdgeLe G (3k − 3) ⇒ GraphBound G k`, giving `K(G) ≤ max(2, ⌈e / 3⌉ + 1)` (`max 2 ((e + 2) / 3 + 1)`) for all `e` and exact `max { K(G) : fen(G) ≤ 6 } = 3` (sharp via `K_5`).
    - **Sharp `fen(G) ≤ 5 ⇒ K(G) ≤ 2` (`graphBound_two_of_feedbackEdgeLe_five`, `graphThreshold_le_two_of_feedbackEdgeLe_five`):** every finite graph with `FeedbackEdgeLe G 5` satisfies `GraphBound G 2` (`K(G) ≤ 2`), proved via an oriented ear decomposition of `D_2 = {w ∈ twoCore G : twoCoreDeg G w = 2}`, a `5`-state deterministic finite automaton on arbitrary-length ears, private-rank excess accounting, and resolution of the unique tight `(|H|, |Q|) = (3, 2)` residual configuration (`Subcase42Data`). Together with `K_5` (`fen = 6, K = 3`), this settles `max { K(G) : fen(G) ≤ e } = 1, 2, 2, 2, 2, 2, 3` for `e = 0, 1, 2, 3, 4, 5, 6`.
46. **Theorem 53 (Linear stability-threshold bounds via feedback vertex set and exact `fvs ≤ 1` threshold) [LEAN + HAND].** Contrasts Theorem 37 (treewidth `≤ 2` / `2`-degenerate unboundedness) by showing that bounding the **feedback vertex set number** `fvs(G)` restores a linear bound with **no cap on `Δ(G)` or `|V(G)|`** (`FeedbackVertexSet.lean`):
    - **Forests (`graphThreshold_eq_one_of_isAcyclic`):** `G.IsAcyclic ⇒ K(G) = 1`, so `F(0) = 1`.
    - **Linear `fvs` Upper Bound (`graphBound_of_feedbackVertexSet`, `graphThreshold_le_of_feedbackVertexSet`):** via the Forest Independent Transversal Lemma (`|L_i| ≥ 2r − 1`) and rooted-tree matching recursion on `G − (S ∪ W)`, every nonempty feedback vertex set `S` gives `K(G) ≤ max(2|S| + 1, 3|S| − 2)` with no degree cap.
    - **Exact `fvs ≤ 1` Maximum Threshold (`graphThreshold_le_three_of_feedbackVertexSet_le_one`, `exists_feedbackVertexSet_one_graphThreshold_eq_three`):** `F(1) = max { K(G) : fvs(G) ≤ 1 } = 3`, attained by an explicit connected `21`-vertex graph (`fvs1Graph`), **refuting Conjecture B** (`fvs ≤ 1 ⇒ K ≤ 2`).
    - **Linear `fvs` Lower Bound (`exists_feedbackVertexSet_graphThreshold_ge`):** for every `t ≥ 3`, `S_{t + 1, t − 2}` has an `fvs` of size `t` and `K(G) ≥ ⌊(3t − 1) / 4⌋`.
47. **Theorem 54 (Tighter feedback vertex set bounds `F(t) ∈ [t + 2, max(2t + 1, ⌊(5t − 3) / 2⌋)]`, `F(2) ∈ {4, 5}`, and strict separation `V(t) < F(t)`) [LEAN + HAND].** Strengthens both sides of Theorem 53 with **no cap on `Δ(G)` or `|V(G)|`** (`FeedbackVertexTight.lean`), shrinking the asymptotic slope interval `F(t) / t` from `[3 / 4, 3]` to **`[1, 5 / 2]`**:
    - **Asymmetric Forest Independent Transversal (`exists_indep_transversal_of_isAcyclic_asym`):** in any finite acyclic graph `G`, `n` lists `L_i` with `|L_i| ≥ n + i` (`0 ≤ i < n`) admit an injective independent transversal.
    - **Tighter `fvs` Upper Bound (`graphBound_of_feedbackVertexSet_tight`, `graphThreshold_le_of_feedbackVertexSet_tight`, `graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`):** pairing a maximal mutual-top-`k` matching inside `S`, sorting the residual high-degree vertices by internal top-`k` out-degree (`2 d(e_i) + i + 2 ≤ 2r`), and applying Theorem 54a + rooted-tree recursion gives **`K(G) ≤ max(2|S| + 1, ⌊(5|S| − 3) / 2⌋)`** for every nonempty feedback vertex set `S` (cutting the upper slope from `3` to `5 / 2`) and **`K(G) ≤ 2|S| + 1` for all `1 ≤ |S| ≤ 6`**.
    - **Connected `F(t) ≥ t + 2` Family, `F(2) ∈ {4, 5}`, & Universal `V(t) < F(t)` Separation (`FvsLower.*`, `exists_connected_feedbackVertexSet_graphThreshold_ge_add_two`, `exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five`, `graphThreshold_vertexCover_add_two_le_fvsLower`, `graphThreshold_vertexCover_add_four_le_fvsLower`):** an explicit connected `3t(2t^2 + 4t + 1)`-vertex family `FvsLower.G t` (`t` disjoint triangles with `2t` `(t + 2)`-vertex gadgets per core vertex) has `fvs(G t) = t` and `K(G t) ≥ t + 2` for every `t ≥ 1` (raising the lower slope from `3 / 4` to `1`, recovering `K(G 1) = 3` on `21` vertices, narrowing `F(2)` to **`{4, 5}`** via a `102`-vertex witness, and proving universal strict separation **`V(t) + 2 ≤ F(t)`** for all `t ≥ 1` and **`V(t) + 4 ≤ F(t)`** for all `t ≥ 5`).
48. **Theorem 55 (Exact `K(G) = 1` equivalence and sharp `0 → 1` phase transition for edge-bipartization `eb(G)`, odd-cycle transversal `oct(G)`, unique odd cycle, and block-threshold `BlockThresholdLe G b`) [LEAN + HAND].** Formalizes both directions of the classical Gale–Shapley / Abeledo–Isaak characterization and proves that relaxing bipartiteness by even a single edge (`eb(G) = 1`), a single vertex (`oct(G) = 1`), a single odd cycle of arbitrary odd length `2s + 1`, or raising every `2`-connected block's threshold from `1` to `2` immediately drives `K(G)` to infinity and attains `degreeThreshold Δ` for every `Δ` (`EdgeBipartization.lean`):
    - **Induced-Subgraph Monotonicity & Full `K(G) = 1` Characterization (`GraphBound.induce`, `graphThreshold_induce_le`, `exists_bipartite_of_no_odd_cycle`, `odd_cycle_induce_isTwoConnected_and_ge_two`, `graphThreshold_eq_one_iff_bipartite`, `graphThreshold_eq_one_iff_colorable_two`, `graphThreshold_eq_one_iff_no_odd_cycle`):** `K(G[S]) ≤ K(G)` for every induced subgraph, and `K(G) = 1 ↔ G is bipartite ↔ G is 2-colorable ↔ every simple cycle of G has even length` (classical characterization; both directions now formalized in Lean).
    - **Zero-Parameter Equivalences (`oddCycleTransversalLe_of_edgeBipartizationLe`, `edgeBipartizationLe_zero_iff_graphThreshold_eq_one`, `oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`, `blockThresholdLe_one_iff_graphThreshold_eq_one`):** always `oct(G) ≤ eb(G)`, and `eb(G) = 0 ↔ oct(G) = 0 ↔ BlockThresholdLe G 1 ↔ K(G) = 1`.
    - **Sharp Phase Transition at `eb = 1`, `oct = 1`, Unique Odd Cycle `C_{2s+1}`, and `BlockThresholdLe G 2` (`EdgeBip.*`, `EdgeBipEven.*`, `exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq`, `exists_edgeBipartization_one_attains_degreeThreshold`, `exists_connected_even_edgeBipartization_one_blockThreshold_two_eq`):** for every `k ≥ 1` and `s ≥ 1`, the explicit connected `(2s + 1)(6k^2 − 8k + 3)`-vertex graph `EdgeBip.G k s` (a core odd cycle `C_{2s+1}` with `2k − 2` bipartite `K_{k,k}` + `(k − 1)`-leaf gadgets attached to each core vertex by single bridges) satisfies `Δ ≤ 2k`, `eb(G) = 1`, `oct(G) = 1`, `BlockThresholdLe G 2` (every `2`-connected block is either the unique core `C_{2s+1}` with `K = 2` or bipartite with `K = 1`), a unique simple odd cycle of length `2s + 1`, and **`K(G) = k + 1`**. In particular, `EdgeBip.G ⌊Δ / 2⌋ s` attains `K(G) = degreeThreshold Δ` for every `Δ ≥ 2` and every `s ≥ 1` (with `K_1`, which has `eb = oct = 0 ≤ 1` and no odd cycle, handling `Δ ≤ 1`; contrasting Theorem 53–54 where `fvs(G) ≤ t` keeps `K(G)` linearly bounded and Theorem 47 where bounding block degree or block order caps `K(G)`). Attaching one pendant leaf on a `right` vertex gives the connected **even-order** family `EdgeBipEven.G k s` (`k ≥ 2`, `s ≥ 1`, `(2s + 1)(6k^2 − 8k + 3) + 1` vertices) with the exact same properties and `K(G) = k + 1` (`k ≥ 2` is sharp because every connected even-order graph with `Δ ≤ 2` is bipartite).
49. **Theorem 56 (Sharp two-tier degree-exceedance bounds, exact `K(G)^2 ≤ |E(G)|` edge-count law, `[1/√2, 1]` asymptotic constant, and connected shared-blocker extremals) [LEAN + HAND].** Substantially sharpens the degree-exceedance and edge-count theory of Theorem 51 (`FeedbackEdgeThreshold.lean`) with **no cap on `Δ(G)` or `|V(G)|`** (`DegreeExceedance.lean`):
    - **Master Local & Global Two-Tier Degree-Exceedance Bounds (`graphBound_of_highDeg_degInGt_add_card`, `graphThreshold_le_of_highDeg_degInGt_add_card`, `graphBound_of_card_deg_gt_add_highDeg`, `graphThreshold_le_of_card_deg_gt_add_highDeg`, `graphBound_of_card_deg_gt_le`, `graphThreshold_le_of_card_deg_gt_le`):** for `k ≥ 1`, letting `S = {v : k < d_G(v)}` and `H = {v : 2k ≤ d_G(v)} ⊆ S`, if every `u ∈ H` satisfies `|N_G(u) ∩ S| + |H| ≤ 2k`, then `K(G) ≤ k` (with no cap on `|S|` outside `N_G(H)`). In particular, **`|S| + |H| ≤ 2k + 1 ⇒ K(G) ≤ k`** and **`|S| ≤ k ⇒ K(G) ≤ k`** (raising Theorem 51a's `3|S| ≤ 2k + 2` asymptotic constant by `1.5×` from `2/3` to `1`, strictly improving Theorem 51a for every `k ≥ 3`, and up to `3×` when `|H|` is small; at `k = 2`, the separate theorem below raises `2` to `3`).
    - **Small-`k` Degree-Exceedance Thresholds (`graphThreshold_eq_one_of_card_deg_gt_one_le_two`, `graphBound_two_of_card_deg_gt_two_le_three`, `graphThreshold_le_two_of_card_deg_gt_two_le_three`):** `D(1) = min { |{v : 1 < d_G(v)}| : K(G) > 1 } = 3` (sharp at `K_3`), and **`|{v : 2 < d_G(v)}| ≤ 3 ⇒ K(G) ≤ 2`**, narrowing `D(2)` from `[3, 5]` to **`{4, 5}`**.
    - **Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law & `[1/√2, 1]` Asymptotic Constant (`graphBound_of_card_edgeFinset_lt_sq`, `graphThreshold_le_of_card_edgeFinset_lt_sq`, `graphThreshold_sq_le_card_edgeFinset`, `graphThreshold_sq_le_card_edgeFinset_add_one`, `graphThreshold_mul_pred_le_card_edgeFinset`, `card_edgeFinset_completeTripartite_three`, `exists_connected_card_edgeFinset_le_two_mul_sq`):** for every `k ≥ 2`, **`|E(G)| < (k + 1)^2 ⇒ K(G) ≤ k`** (in particular `|E(G)| ≤ 15 ⇒ K(G) ≤ 3`, tripling Theorem 51b's `|E(G)| ≤ 5` and bounding `16 ≤ e(4) ≤ 27`, where `|E(K_{3,3,3})| = 27` and `K(K_{3,3,3}) = 4`). Consequently, **`K(G)^2 ≤ |E(G)|`** whenever `K(G) ≥ 3` (`3×` sharper than Theorem 51b's `K(G)^2 < 3|E(G)|`), and unconditionally **`K(G)^2 ≤ |E(G)| + 1`** (exact equality at `K_1` and `K_3`) and **`K(G)(K(G) − 1) ≤ |E(G)|`**. Conversely, for every `m ≥ 3` there is a connected graph (`K_3`, `K_5`, `K_{3,3,3}`, or `K_{2r+1}`) with `|E(G)| ≤ m` and `m < 2 K(G)^2 + 5 K(G) + 3`, shrinking the asymptotic edge-count constant `max { K(G) : |E(G)| ≤ m } / √m` from `[1/2, √3]` to **`[1/√2, 1]`**.
    - **Explicit Connected Shared-Blocker Extremals `DegExc.G k` (`DegExc.connected_G`, `DegExc.card_deg_gt`, `DegExc.card_deg_ge_two_mul`, `DegExc.not_graphBound_G`, `DegExc.graphThreshold_G_eq`, `exists_connected_card_deg_gt_two_mul_add_one`):** for every `k ≥ 2`, the connected `(3 + (2k − 2)(3k − 1))`-vertex shared-blocker graph `DegExc.G k` (a core triangle `K_3` completely joined to `2k − 2` shared hubs of degree `2k + 2`, each carrying a `K_{k, k−1}` gadget plus `k − 1` rank-padding leaves) has `|{v : k < d_G(v)}| = |{v : 2k ≤ d_G(v)}| = 2k + 1` and exact threshold **`K(DegExc.G k) = k + 1`** (strictly beating `K_{2k+3}`'s `2k + 3` for every `k ≥ 2`, with the upper bound proved directly from Theorem 56a). Pairing with `K_3` at `k = 1` pins `D(k) ∈ [k + 1, 2k + 1]` for all `k ≥ 1`.
50. **Theorem 57 (Exact treedepth boundedness phase transition: uniform `K(G) ≤ 9` for `td(G) ≤ 6` vs. unbounded `K(G)` and full `degreeThreshold Δ` attainment at `td(G) = 7`) [LEAN + HAND].** Settles the exact treedepth boundary between uniformly bounded and unbounded stability thresholds, with **no cap on `Δ(G)` or `|V(G)|`** (`TreedepthThreshold.lean`, `TreedepthSix.lean`):
    - **Elimination-Forest Treedepth API (`ElimForest`, `TreedepthLe`, `TreedepthLe.mono`, `TreedepthLe.of_le`, `treedepthLe_zero_iff`, `treedepthLe_one_iff`, `treedepthLe_completeGraph`):** `TreedepthLe G d` certifies an elimination forest of height `≤ d` (every vertex has a level in `{0, …, d − 1}`, every non-root has a parent one level above with `(level p).val + 1 = (level v).val`, and every edge joins an ancestor–descendant pair); monotone in `d` and under subgraphs, with `td(K_d) ≤ d`.
    - **Small Treedepth `td(G) ≤ 5` (`graphBound_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_one`, `graphBound_two_of_treedepthLe_three`, `graphThreshold_le_two_of_treedepthLe_three`, `exists_treedepthLe_three_graphThreshold_eq_two`, `graphBound_three_of_treedepthLe_four`, `graphThreshold_le_three_of_treedepthLe_four`, `graphBound_five_of_treedepthLe_five`, `graphThreshold_le_five_of_treedepthLe_five`):**
      - `td(G) ≤ 2 ⇒ K(G) = 1` (bipartite: levels `0` and `1` form a proper `2`-coloring; exact).
      - `td(G) ≤ 3 ⇒ K(G) ≤ 2` (exact maximum `2`, attained by `K_3`).
      - `td(G) ≤ 4 ⇒ K(G) ≤ 3` (bottom-up leaf pre-matching + level-0/level-1 `v*(u)` tie-breaking with swap-to-`v*(w)` and immunity for levels `2, 3`).
      - `td(G) ≤ 5 ⇒ K(G) ≤ 5` (multi-level rematching across levels `0..4`, making levels `2, 4` and forbidden level-`3` vertices `5`-immune).
    - **Critical Uniform Bound at `td(G) ≤ 6` (`graphBound_nine_of_treedepthLe_six`, `graphThreshold_le_nine_of_treedepthLe_six`):** every finite graph with `td(G) ≤ 6` satisfies **`K(G) ≤ 9`**, regardless of maximum degree `Δ(G)` or order `|V(G)|`, via a 5-stage elimination-forest matching pipeline (`Top_5(v)` / `Z*(v)` level-3 subtree reservation, coordinated 8-branch level-`0`/`1` rematching with `S_u` and `forbid_L3_extra` / `forbid_L4_step4` shielding, level-`2` choice with rank `≤ 7`, and bottom-up level-`3`/`4` completion) ensuring all level-`2`, level-`5`, Step-3-unmatched level-`3`, and Step-4-unmatched level-`4` vertices achieve rank `≤ 9`, and ruling out every remaining blocking pair among `(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (3, 4)`.
    - **Sharp Phase Transition at `td(G) = 7` (`twoDeg_treedepthLe_seven`, `exists_treedepthLe_seven_graphThreshold_eq`, `exists_even_treedepthLe_seven_graphThreshold_eq`, `exists_treedepthLe_seven_attains_degreeThreshold`):** the connected `2`-degenerate, treewidth-`≤ 2` graphs `TwoDeg.G k` (Theorem 37) all satisfy **`td(G) ≤ 7`** (placing the three core party vertices `core c` at levels `c = 0, 1, 2` and each independent gadget block attached to `core c` in a depth-`4` subtree at levels `c + 1 .. c + 4`, at most `6`). Consequently, for every `k ≥ 1` there is a connected graph with `td(G) ≤ 7`, `Δ(G) ≤ 2k`, and `K(G) = k + 1` (and even-order for `k ≥ 2`), attaining `K(G) = degreeThreshold Δ` for every `Δ ≥ 0`. Thus `td = 6` vs. `td = 7` is the **exact** boundedness phase transition for `K(G)` by treedepth (contrasting `tw = 1 ⇒ K = 1` vs. `tw = 2` unbounded from Theorem 37).
51. **Theorem 58 (Pathwidth stability thresholds and separation from treewidth: uniform `K(G) ≤ 7` for `pw(G) ≤ 2` and `K(G) ≤ 16` for `pw(G) ≤ 3` vs. unbounded `K(G)` and full `degreeThreshold Δ` attainment at `pw(G) ≤ 5`) [LEAN + HAND].** Establishes the first uniform constant bounds and pathwidth-vs-treewidth separation for `K(G)`, with **no cap on `Δ(G)` or `|V(G)|`** (`PathwidthThreshold.lean`):
    - **Pathwidth API (`PathDecomp`, `PathwidthLe`, `PathwidthLe.mono`, `PathwidthLe.of_le`, `PathDecomp.ofIntervals`, `pathwidthLe_zero_iff`, `pathwidthLe_completeGraph`):** `PathwidthLe G p` certifies a standard Robertson–Seymour path decomposition of width `≤ p` (finite bag sequence of cardinality `≤ p + 1`, covering all vertices and edges, with contiguous vertex intervals); monotone in `p` and under subgraphs, with `pw(G) = 0 ↔ G = ⊥` and `pw(K_n) ≤ n − 1` for `n ≥ 1`.
    - **Acyclic regime `pw(G) ≤ 1` (`isAcyclic_of_pathwidthLe_one`, `graphThreshold_eq_one_of_pathwidthLe_one`, `graphThreshold_eq_one_of_pathwidthLe_zero`):** every graph of pathwidth `≤ 1` is `1`-degenerate (ordered by interval left endpoint), hence acyclic (a caterpillar forest) and bipartite, so **`K(G) = 1`** (exact).
    - **Uniform bound `pw(G) ≤ 2 ⇒ K(G) ≤ 7` and separation from treewidth (`graphBound_seven_of_pathwidthLe_two`, `graphThreshold_le_seven_of_pathwidthLe_two`, `exists_pathwidthLe_two_graphThreshold_eq_two`):** every finite graph with `pw(G) ≤ 2` satisfies **`K(G) ≤ 7`** uniformly (no cap on `Δ(G)` or `|V(G)|`), via a two-stage interval-containment greedy matching (`D_0` left-to-right with forbidden set `|pw2Forb| ≤ 4 + 2 = 6` keeping degree-`> 2` targets pairwise non-adjacent, followed by free `D_1` picking private degree-`≤ 2` targets in `D_2` with `|B_2| ≤ 3 + 1 = 4`). Lower bound `K ≥ 2` is attained by `K_3`. Contrasts sharply with Theorem 37 (`tw(G) = 2` is already unbounded).
    - **Uniform bound `pw(G) ≤ 3 ⇒ K(G) ≤ 16` (`graphBound_sixteen_of_pathwidthLe_three`, `graphThreshold_le_sixteen_of_pathwidthLe_three`, `fvs1Graph_pathwidthLe_three`, `exists_pathwidthLe_three_graphThreshold_eq_three`):** every finite graph with `pw(G) ≤ 3` satisfies **`K(G) ≤ 16`** uniformly (no cap on `Δ(G)` or `|V(G)|`), via a three-stage interval-containment greedy matching (`D_0` left-to-right with `|pw3Forb1| ≤ 6 + 3 · 3 = 15`, free `D_1` left-to-right with `|pw3Forb2| ≤ 5 + 3 + 2 + 2 = 12` keeping all degree-`> 3` targets across Steps 1–2 mutually independent, and free `D_2` picking private degree-`≤ 3` targets in `D_3` with `|B_3| ≤ 4 + 2 = 6`). Lower bound `K ≥ 3` is attained by the connected `21`-vertex witness `fvs1Graph` (`pw ≤ 3`, `K = 3`).
    - **Unbounded `K(G)` and full `degreeThreshold Δ` attainment at `pw(G) ≤ 5` (`twoDeg_pathwidthLe_five`, `exists_pathwidthLe_five_graphThreshold_eq`, `exists_even_pathwidthLe_five_graphThreshold_eq`, `exists_pathwidthLe_five_attains_degreeThreshold`):** the connected `2`-degenerate, treewidth-`≤ 2` graphs `TwoDeg.G k withExtra` (Theorem 37) admit an explicit `(3C + 1)`-bag interval decomposition of max bag size `6`, so **`pw(TwoDeg.G k withExtra) ≤ 5`**. Hence for every `k ≥ 1` there is a connected graph with `pw(G) ≤ 5`, `Δ(G) ≤ 2k`, and `K(G) = k + 1` (and even-order for `k ≥ 2`), attaining `K(G) = degreeThreshold Δ` for every `Δ ≥ 0`. Thus the pathwidth boundedness phase transition `p* = max { p : sup_{pw(G) ≤ p} K(G) < ∞ }` satisfies **`p* ∈ {3, 4}`** (leaving only `pw = 4` open).
52. **Theorem 59 (Local `3`-factor-critical unmatched-set bounds, Ore/Dirac PM, nonemptiness of `M_k(p)`, and odd-order pruning for `n = 13, Δ ≤ 8`) [LEAN + HAND].** Removes Theorem 17's global `|V| − 3 ≤ d_G(v)` minimum-degree requirement and isolates local `3`-factor-criticality of the unmatched set `U` of a maximal `M_k`-matching `μ₀` in arbitrary graphs with `Δ(G) ≤ 2k` (`FactorCriticalBound.lean`):
    - **Ore's induced-subgraph PM and Dirac local `3`-factor-criticality (`exists_pm_of_ore_subset`, `locally3FC_of_minDeg_subset`):** for even `S`, `∀ u ≠ v ∈ S, ¬G.Adj u v → |S| ≤ deg_{G[S]}(u) + deg_{G[S]}(v)` implies `HasPMOn G S`; for odd `U`, `∀ v ∈ U, |U| + 3 ≤ 2 deg_{G[U]}(v)` implies `IsLocallyThreeFactorCritical G U`.
    - **Local `3`-factor-critical bijection and induced-degree cap (`locally3FC_unmatched_bijection`, `locally3FC_unmatched_deg_le`):** for any counterexample profile `p` under `Δ(G) ≤ 2k` and maximal `M_k`-matching `μ₀` with `IsLocallyThreeFactorCritical G U`, every `v ∈ U` has `G.degree v = 2k`, **`deg_{G[U]}(v) ≤ k + 1`**, and **`k − 1 ≤ |N_G(v) \ U|`** (so `k − 1 ≤ |V| − |U|`).
    - **General 1-swap no-cross-`M_k` and cardinality bound (`locally3FC_swap_unmatched_card_bound`):** for a maximum-cardinality `M_k`-matching `μ₀`, if `U` and every 1-swap unmatched set `insert (μ₀ x) (U.erase u)` (`u ∈ U, x ∉ U, G.Adj u x`) are locally `3`-factor-critical, then no cross-`M_k` edge connects `U` to `V \ U` and unconditionally **`|U|(2k − 1) ≤ k|V|`**.
    - **Nonemptiness of `M_k(p)` under Dirac degree (`exists_goodEdge_of_dirac`):** every counterexample profile under `Δ(G) ≤ 2k` with either even `|V| ≤ 2 δ(G)` or odd `|V| + 3 ≤ 2 δ(G)` and `2 ≤ k` has `M_k(p) ≠ ∅`.
    - **Pure graph-only pruning theorem (`graphBound_of_locally3FC_prune`, `graphThreshold_le_of_locally3FC_prune`):** combines `MaxDegBound`, `EvenDense5`, the local `3`-FC degree cap, and the 1-swap cardinality bound into a single pure graph criterion implying `K(G) ≤ k`.
53. **Theorem 60 (Interlocking multi-trap obstruction, explicit `2k`-regular `6k − 11` family for `k = 4` and `k ≥ 6`, and exact settlement `f(4) = 13`) [LEAN + HAND + COMPUTED].** Breaks the `6k − 9` minimality barrier of disjoint-mate traps (Theorem 24) by `2` vertices (`TrapObstruction.lean`, `InterlockingTight.lean`):
    - **Interlocking multi-trap obstruction lemma (`not_isKStable_of_interlocking_traps`, `not_graphBound_of_interlocking_traps` in `TrapObstruction.lean`):** drops Theorem 22's mate-disjointness hypothesis `mate(a) ∉ T_s` (requiring only pairwise disjointness `T_r ∩ T_s = ∅` for `r ≠ s`) and relaxes trap closure for active `w ∈ R_r` to `mate(y) ∈ T_r ∨ y = mate(w)` (using a fast-path case split on `mate(w) ∈ Good`, which directly puts `mate(w) ∈ D ∩ T_r ∩ Both`). This replaces `2 ∑ |A_r ∩ Both| ≤ |Both|` by `∑ |A_r ∩ Both| ≤ |Both|`, which is still strong enough to force `SD = ∅`, `D_0 = ⋃_{r ∈ Active} (A_r ∩ D_0)`, and `|Active| + |NonR| ∈ {0, 2}`, ruling out every `k`-stable matching. Theorem 22 (`not_isKStable_of_traps`) becomes a direct `3`-line corollary.
    - **Explicit `2k`-regular `6k − 11` family (`InterlockingTight.G k` in `InterlockingTight.lean`):** uses `|R_0| = 2`, `|R_1| = 1`, `|R_2| = 1` with `3` straddling mate pairs (`(r0a, t0a)` across `T_1, T_0`; `(r0b, t0b)` across `T_2, T_0`; `(s1, s2)` across `T_1, T_2`) on `10` core pads plus `3(k − 4)` extension mate pairs `(extA r j, extW r j)`, totaling `3 + 10 + 6(k − 4) = 6k − 11` vertices (`InterlockingTight.card_V`, `4 ≤ k`). For `k = 4` and every `k ≥ 6`, every vertex has exact degree `2k` (`InterlockingTight.degree_eq`), `InterlockingTight.profile k` admits no `k`-stable matching (`InterlockingTight.not_graphBound`), and **`K(InterlockingTight.G k) = k + 1`** (`InterlockingTight.graphThreshold_eq`, `exists_regular_card_six_mul_sub_eleven`). This improves the best general upper bound on `f(k)` to **`f(k) ≤ 6k − 11`** for `k = 4` and all `k ≥ 6` (leaving `SmallTight.G 5` as the current best at `k = 5`, `f(5) ≤ 21`).
    - **Exact settlement `f(4) = 13` (`exists_eight_regular_thirteen_threshold_five` [LEAN] + item 57 [COMPUTED]):** at `k = 4`, `InterlockingTight.G 4` is an explicit `8`-regular `13`-vertex graph (complement `K_{13} − G` is `4`-regular with `26` edges) with `K(InterlockingTight.G 4) = 5` (**LEAN**, standard axioms only; independently corroborated via `tools/interlocking.py` and `tools/certify_all.py` [step 11]: `tools/check_witness.c` across all `88,973` matchings, plus CaDiCaL LRAT + `lrat_check` + `cake_lpr` UNSAT proofs at `k = 4, 6` and trap-hypothesis checks for `k = 4, 6..30`). Combined with the `12`-vertex `Δ ≤ 8` lower bound `f(4) ≥ 13` (**COMPUTED** + Lean reductions, item 57), this settles **`f(4) = 13`**.
54. **Theorem 61 (Exact minimality of `InterlockingTight.G k` and exact `k = 5` obstruction for interlocking multi-trap profiles) [LEAN + HAND].** Proves that the `(6k − 11)`-vertex family of Theorem 60 and `SmallTight.G 5` (`21` vertices) achieve the **exact minimum possible vertex count** among all graphs of maximum degree at most `2k` admitting an interlocking multi-trap obstruction (`not_isKStable_of_interlocking_traps` in `TrapObstruction.lean`), for every `k ≥ 4` (`InterlockingTrapMin.lean`):
    - **General `k ≥ 4` exact lower bound (`card_ge_of_interlocking_trap_obstruction`):** every finite simple graph `G` with `Δ(G) ≤ 2k` (`k ≥ 4`) admitting a profile satisfying `not_isKStable_of_interlocking_traps` (without `hT_disj_mate` and with relaxed trap closure `mate(y) ∈ T_r ∨ y = mate(w)`) has **`|V(G)| ≥ 6k − 11`**. Defining `T'_r = T_r` if `R_r ≠ ∅` else `∅`, pad-degree slack `s(x) = 2k − (1 + deg_B(x) + |outM(x)| + |inM(x)|)`, `u_r = ∑_{a ∈ T'_r} s(a)`, `db_r = ∑_{a ∈ T'_r} deg_B(a)`, and overlap `q_r = |T'_r ∩ Rall|` (`Rall = R_0 ∪ R_1 ∪ R_2`), any trap with `|R_r| ≥ 2` contains two distinct vertices with distinct mates and therefore still obeys strict trap closure `inM(a) ⊆ mate(T'_r \ {a})`, yielding `|T'_r|(k + 1) + q_r ≤ db_r + |T'_r|^2 + u_r`; the overlap term `q_r` cancels against the no-hijack slot bound `db_r + |R_{r+1}| ≤ 2|T'_r| + (k − 1) + q_r`, forcing `2(|R_0| + |R_1| + |R_2|) ≤ u_0 + u_1 + u_2 + 9` and hence `m ≥ 3k − 7` by parity (`|V| ≥ 3 + 2m ≥ 6k − 11`).
    - **Exact `k = 5` obstruction (`card_ge_of_interlocking_trap_obstruction_five`):** at `k = 5`, no graph with `Δ(G) ≤ 10` on fewer than **`21` vertices** admits a `not_isKStable_of_interlocking_traps` profile (`21 ≤ Fintype.card α`). Combining the total party-pad edge bound `db_0 + db_1 + db_2 + |Rall| ≤ 24 + (q_0 + q_1 + q_2)` with the exact `|R_r| = 1` incoming-arc bound `5|T'_r| + 1 + q_r ≤ db_r + |T'_r|^2 + u_r` eliminates every `m = 8` (`19`-vertex) parameter tuple except cyclic rotations `(i_0, j, l)` of `(r, t) = ((2, 1, 1), (3, 4, 4))` with zero trap slack (`u_0 = u_1 = u_2 = 0`), `db_{i_0} = 9`, `q_{i_0} = 0`, `db_j = 5 + q_j`, and `db_l ≤ 6 + q_l`; in that unique survivor, saturation of `T'_{i_0}` (`∑ |inM| = 6`) and `T'_j` (`∑ |inM| = 15`), near-saturation of `T'_l` (`14 ≤ ∑ |inM| ≤ 15`), and antisymmetry of top-`5` pad-pad arcs bound each part of `T'_j = U_j ∪ E_0 ∪ E_l` (classifying `a ∈ T'_j` by `mate(a) ∈ M \ Tall`, `T'_{i_0}`, or `T'_l`) by `≤ 1`, contradicting `|T'_j| = 4`. Thus the omission of `k = 5` from `InterlockingTight.G k` is forced by the interlocking trap axioms, and `SmallTight.G 5` (`21` vertices) is exact minimum-order at `k = 5`.
55. **Theorem 62 (Unified relaxed-donation + interlocking multi-trap obstruction, exact `K(K_{3, 5, 5}) = K(K_{3, 5, 6}) = 5`, and complete zero-exception classification of `K_{3, b, c}` and all `a ≤ 4` complete tripartite graphs) [LEAN + HAND].** Combines relaxed party donations (Theorem 43.1) and interlocking multi-traps (Theorem 60a) on neighborhood-closed instances (`hpn : N(M) ⊆ B ∪ M`) into a single lower-bound obstruction theorem (`RelaxedTrapObstruction.lean`):
    - **Unified obstruction lemma (`not_isKStable_of_relaxed_interlocking_traps`, `not_graphBound_of_relaxed_interlocking_traps`):** allows each party vertex `b_r` to simultaneously hold low-rank donation slots `w ∈ Don_r` (`rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(w)`) requiring no trap and mid-rank trapped slots `w ∈ R_r` (`rank_{b_r}(b_{r+1}) + k ≤ rank_{b_r}(w)`) protected by a closed trap `T_r ∋ mate(w)`. Strictly generalizes `not_isKStable_of_interlocking_traps` (Theorem 60a, taking `Don_r = ∅` and weakening pairwise trap disjointness `Disjoint (T_r) (T_s)` to cross-trap mate separation `r ≠ s ⇒ ∀ w ∈ R_r, mate(w) ∉ T_s`), and generalizes `not_isKStable_of_party_relaxed` (Theorem 43.1, taking `T_r = R_r = ∅`) on instances satisfying `hpn` (`N(M) ⊆ B ∪ M`, which is genuinely required when `T_r ≠ ∅`), via a single union-trap pigeonhole bound on `U_NG = ⋃_{r ∈ ActTrapNG} T_r` and the vulnerability set `Vuln = {r : μ(b_r) = b_r ∨ μ(b_r) ∈ Don_r}` (`|Vuln| ≤ 1`).
    - **Exact settlement of `K_{3, 5, 5}` and `K_{3, 5, 6}` (`not_graphBound_completeTripartite_three_five_five_four`, `graphThreshold_completeTripartite_three_five_five`, `graphThreshold_completeTripartite_three_five_six`):** an explicit `13`-vertex profile on `K_{3, 5, 5}` at `k = 4` with `T_0 = {6, 7, 8}` (in color class `1`, making `hT_no_hijack` vacuous), `R_0 = {10}`, `Don_0 = {5, 9}`, and `T_1 = T_2 = R_1 = R_2 = Don_1 = Don_2 = ∅` satisfies every hypothesis, proving `¬ GraphBound K_{3, 5, 5} 4` and hence **`K(K_{3, 5, 5}) = 5`** and **`K(K_{3, 5, 6}) = 5`** (independently corroborated by CaDiCaL `UNSAT` on the exact `13`-vertex profile).
    - **Complete zero-exception classification of `K_{3, b, c}` and `a ≤ 4` complete tripartite graphs (`graphThreshold_completeTripartite_three_eq`, `graphThreshold_completeTripartite_three_eq_all`, `graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`, `graphThreshold_completeTripartite_le_four_eq`):** closes the last two `a = 3` exceptions of Theorem 43j, giving **`K(K_{3, b, c}) = ⌊(min(b, c) + 5) / 2⌋`** for all `b, c ≥ 3` and **`K(K_{3, b, c}) = ⌊(3 + b + c − max(3, b, c) + 2) / 2⌋`** for **all** `b, c ≥ 1`. Sharpens Theorem 43g so all seven remaining open complete tripartite lines satisfy **`a ≥ 5`**, giving a complete zero-exception closed form for every `K_{a, b, c}` with `1 ≤ a ≤ b ≤ c` and **`a ≤ 4`**.
56. **Theorem 63 (Pure Lean proof of `K(G) ≤ k` for all `2k`-regular `(2k + 4)`-vertex graphs / cubic complements for `2 ≤ k ≤ 7`, upgrading `94/94` at `k = 4`, settling `540/540` at `k = 5`, `4,207/4,207` at `k = 6`, and `42,110/42,110` at `k = 7`) [LEAN + HAND].** Proves purely in Lean (`RoommatesGraph/CubicComplementBound.lean`, standard axioms only, zero SAT/LRAT, zero `native_decide`) that every `2k`-regular finite simple graph `G` on `|V(G)| = 2k + 4` vertices (equivalently, every complement of a `3`-regular graph on `2k + 4` vertices) satisfies `K(G) ≤ k` for every `2 ≤ k ≤ 7` (sharp at `k = 1`, where `K_3 ⊔ K_3 = K_{3,3}^c` has `K = 2`, Theorem 15):
    - **Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 9` (`k3k3_forces_ge_ten`, corollaries `k3k3_forces_ge_nine`, `k3k3_forces_ge_six`):** in any `2k`-regular `(2k + 4)`-vertex graph (`k ≥ 2`) with no `k`-stable matching, if a maximum-size `M_k`-matching `μ_0` leaves an unmatched set `U` inducing `K_3 ⊔ K_3`, then `U` is complete to `M = V \ U`, no `M_k`-edge crosses between `U` and `M`, no `u ∈ M` ranks any `w ∈ U` in its top `k`, `4`- and `5`-edge perfect-matching patches (`k3k3_mate_gap`, `k3k3_Q_mate`, and one-way rank-gap laws `k3k3_oneWay_kill` / `k3k3_oneWay_kill_qswap`) force a `4`-vertex rank gap yielding `|Qnbrs(u)| ≤ k - 4` and a mutual-bottom lower bound `|Qnbrs(u)| ≤ 2 + |BotNbrs(u)| + |IP(u)|` for every `u ∈ M`; combining the `Q`-mate involution bound `2 ∑ |IP(u)| ≤ ∑ |Qnbrs(u)|` with exact mutual-bottom double-counting `5(2k - 2) + ∑ |BotNbrs(u)| = ∑ |Qnbrs(u)|` cancels `2k - 2 > 0` to force **`10 ≤ k`**.
    - **Elimination of `K_3 ⊔ K_1` and full settlement for `2 ≤ k ≤ 7` (`graphBound_of_twoK_regular_order_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_order_add_four_le_seven`, with `_le_six` and `_le_five` corollaries):** for `U = B ⊔ {d}` (`B = {a, b, c}` cyclic `3`-party, `d` isolated in `G[U]` and complete to `M`), six matching-swap and counting laws (`no_top_B`, `Rd_mate`, `not_Rd_of_adjB_pair`, `Q_mate`, `Rd_Q_killer`, exact mutual-bottom double-counting `6k - 6 + ∑_{v ∈ M} deg_Bot(v) = ∑_{v ∈ M} deg_Q(v) + 2|R_d|`, sharpened one-way rank-gap laws `oneWay_kill_wB*`, sharpened `degBot_of_Sgood` with exact `W2_out` cancellation removing the `Z \ R_d` error term, `degBot_at_Z` at `Z`-vertices, swap-to-Pure-Good cap `degQ_add_eU_le_of_Qnbr_pg`, Pure-Good `Q`-involution bound `two_mul_sum_IP_le`, and `M''`-neighborhood disjointness `z2_disj_AB`) and case analysis on `Z = {v ∈ M : N(v) ∩ B = ∅}` (`|Z| ∈ {0, 1, 2}`, reducing the `|Z| = 2` mated case with `R_d = ∅` to the non-mated case via `swapTwo_maxGood`) eliminate `K_3 ⊔ K_1` for every `2 ≤ k ≤ 7`. This settles purely in Lean all `6` (`k = 2`), `21` (`k = 3`), **`94` (`k = 4`, upgrading the former `88`-graph / `305`-orbit / `97.9M`-add LRAT proof in item 57 to pure Lean)**, **`540` (`k = 5`, complements of the `509` connected + `31` disconnected `3`-regular `14`-vertex graphs, OEIS A002851 / A005638, directly on the open `f(5)` frontier)**, **`4,207` (`k = 6`, complements of the `4,060` connected + `147` disconnected `3`-regular `16`-vertex graphs, OEIS A002851 / A005638)**, and **`42,110` (`k = 7`, complements of the `41,301` connected + `809` disconnected `3`-regular `18`-vertex graphs, OEIS A002851 / A005638)** cubic complements (**`46,978`** graphs total).
    - **Even-order `|V| ≤ 2k + 4` corollary (`graphBound_of_twoK_regular_even_card_le_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven`, with `_le_six` and `_le_five` corollaries):** combining with the `|V| = 2k + 2` case (`G^c` is `1`-regular, Theorem 20), every even-order `2k`-regular graph with `|V(G)| ≤ 2k + 4` and `2 ≤ k ≤ 7` satisfies `K(G) ≤ k`.
57. **Certified data, `(n = 11, Δ ≤ 8)` settlement, `94/94` `8`-regular `12`-vertex corroboration,
    and `12`-vertex `Δ ≤ 8` (`f(4) ≥ 13`) computation [COMPUTED + LEAN].** Exact `K(G)` for all `12,111` connected graphs on
    `3 ≤ n ≤ 8` vertices (`tools/certify_all.py`); a complete proof that **every graph `G`
    on `|V(G)| ≤ 11` vertices with `Δ(G) ≤ 8` satisfies `K(G) ≤ 4`** (`253` edge-maximal graphs:
    `2` disconnected **LEAN** + `251/251` connected `LRAT_UNSAT` across `18,359` cubes and
    `1,185,296,837` verified LRAT clause additions, `tools/certify_n11.py`; in a supervisor run
    of 2026-11-30 with the public tools at `fac02bf`, 18,906 LRAT proofs covered the 18,359 cubes;
    `lrat_check` and `cake_lpr` (commit `033aad5`) accepted each proof); and independent computational corroboration of
    **every `8`-regular `12`-vertex graph satisfying `K(G) ≤ 4`** (now proved purely in **LEAN** by Theorem 63; previously certified across all `94` cubic complements as `6/94`
    **LEAN** Theorem 20 + `88/94` `LRAT_UNSAT` via Theorem 25 across `305` orbits = `303`
    `K_3 ⊔ K_1` + `2` `K_3 ⊔ K_3`, `97,934,219` LRAT additions, all `305/305` accepted by both
    `lrat_check` and `cake_lpr` commit `033aad5`, reproducible via `tools/certify_n12_reg8.py` and
    `tools/data/results_n12_reg8.jsonl.gz`).

    **12-vertex `Δ(G) ≤ 8` lower bound at `k = 4` (`f(4) ≥ 13`; combined with Theorem 60, `f(4) = 13`) [COMPUTED + LEAN reductions].**
    Conditional on the audited Python CNF encoder and two independently written, cross-checked C graph enumerators, `f(4) ≥ 13` is COMPUTED on top of Lean-proved structural reductions, with all 310,243 LRAT proofs live-checked by `lrat_check` and HOL4-verified `cake_lpr` (commit `033aad5`), SHA-256-logged, and deleted (deterministically reproducible with CaDiCaL `2.1.2`, not archived on disk). Every finite simple graph on `12` vertices with maximum degree at most `8` admits a `4`-stable matching for every strict preference profile (`f(4) ≥ 13`); combined with the **LEAN** upper bound `f(4) ≤ 13` of Theorem 60 (`Roommates.exists_eight_regular_thirteen_threshold_five` in `RoommatesGraph/InterlockingTight.lean`, improving `f(4) ≤ 15` of `SmallTight.lean`; no earlier result found), this settles **`f(4) = 13`**.
    The structural reductions are proved in Lean 4 (standard axioms `[propext, Classical.choice, Quot.sound]` only): isomorphism invariance (`Roommates.GraphBound.of_equiv` in `RoommatesGraph/Transport.lean`), subgraph monotonicity (`Roommates.GraphBound.mono` in `RoommatesGraph/Mono.lean`, `Roommates.graphThreshold_mono` in `RoommatesGraph/Main.lean`), disjoint-union decomposition and small-order/degree bounds (`Roommates.graphThreshold_disjointUnion`, `Roommates.graphThreshold_le_of_card`, `Roommates.graphThreshold_le_of_degree` in `RoommatesGraph/Main.lean`), direct graph bounds (`Roommates.graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw` in `RoommatesGraph/EvenDense5.lean`, `Roommates.graphThreshold_le_of_even_bipartite_join` in `RoommatesGraph/EvenBipartiteJoin.lean`), and cube-pruning/structural rules (`Roommates.exists_max_good_matching`, `Roommates.isKStable_union_of_covers_highDeg`, `Roommates.no_isKStable_imp_exists_uncovered_max_good` in `RoommatesGraph/MaxDegBound.lean`; `Roommates.no_isKStable_even_card_unmatched_ge_four` in `RoommatesGraph/Tri3Bound.lean`; `Roommates.isKStable_union_of_bipartite_unmatched`, `Roommates.isKStable_union_of_bipartite_cover_edges` in `RoommatesGraph/EvenDense5.lean`; `Roommates.no_isKStable_card_unmatched_k3_k1` in `RoommatesGraph/EvenDense4Struct.lean`; single-profile `Aut(G)` orbit and triangle-orientation transport follows the construction inside `Roommates.GraphBound.of_equiv` in `RoommatesGraph/Transport.lean`, lines `35–73`).
    The two C enumerators produce the identical canonical set of `16,393` edge-maximal `(n = 12, Δ ≤ 8)` graphs: `94` `8`-regular (all `94/94` now proved purely in **LEAN** by Theorem 63, `RoommatesGraph/CubicComplementBound.lean`; historically `6` Lean Theorem 20/28 + `88` independently corroborated in `tools/data/results_n12_reg8.jsonl.gz`), `8` disconnected non-regular (`2` Lean `[2,10]`/`[3,9]` + `6` `[1,11]` matching `tools/data/results_n11.jsonl.gz`), `15` connected non-regular by Lean Theorem 28 (`RoommatesGraph/EvenDense5.lean`), `1` connected non-regular by Lean Theorem 31 only (`RoommatesGraph/EvenBipartiteJoin.lean`), and `16,275` open connected non-regular graphs (`tools/data/results_n12_nonreg.jsonl.gz`).
    Among the `16,275` open graphs, `3` (`n12_nr_00470`, `n12_nr_01426`, `n12_nr_01479`) have zero surviving cubes after the Lean-proved pruning rules (`0` LRAT proofs, `cake_lpr_checked: false`; independently checked `LRAT_UNSAT` by plain `tools/certify_n11.py` across `274` dual-checked proofs and `6,918,820` clause additions), and all `16,272` remaining graphs returned `LRAT_UNSAT` across `306,976` cubes (`208,224` `K_3 ⊔ K_1` + `98,752` `U`, `82` splits) and `310,243` LRAT refutations totaling `22,596,396,645` clause additions with `0` rejections and `0` `UNKNOWN` results (`41.8` hours wall time on `4` cores of an Apple M5 Pro (15 cores, 48 GiB RAM); `580,491.801 s` = `161.25` CPU-hours: `297,585.609 s` CaDiCaL, `116,250.316 s` `lrat_check`, `162,266.856 s` `cake_lpr`).
    Because the raw `.cnf`/`.lrat` files would total roughly `12.1 TB` raw or `2.8 TB` gzipped (extrapolated from `535.91` B/add raw and `123.25` B/add gzipped measured on `3` cubes / `938,708` additions of `n12_nr_00100`), only each proof's SHA-256 hash is kept in `tools/data/results_n12_nonreg.jsonl.gz`; deterministic conflict limits (`-c 500000` / `-c 1000000`) make every proof and hash reproducible. The unverified program components to inspect are the Python CNF encoder (`tools/kg.py`, `tools/certify_n11.py`, `tools/certify_n12_nonreg.py`), the two cross-checked C enumerators (`tools/enum_n12_methodA.c`, `tools/enum_n12_methodB.c`), and the batch runner (`tools/run_n12_nonreg_batch.py`).

Credits for the method: the obstruction (an odd cyclic party, with pads between its agents) is
from Fanelli and Moscardelli (Theorem 3). The party of three agents, the pads in pairs of mates
and the counting argument of Lemma O are from Y. Chen's proof for complete graphs (preprint,
"Circulant-Tournament Lower Bound"); Lemma O states what that argument uses. The construction
`T_k` for bounded degree is new.

## 1. Notation

`rank_i(j)` is the rank of the neighbour `j` for agent `i`; `rank_i(i) = d_i + 1`. A matching `μ`
is an involution with `μ(i) = i` (single) or `μ(i)` adjacent to `i`. The edge `{i, j}` k-blocks
`μ` when `μ(i) ≠ j`, `rank_i(j) + k ≤ rank_i(μ(i))` and `rank_j(i) + k ≤ rank_j(μ(j))`. By
convention, `K(G) = graphThreshold G` is the least `k ≥ 1` such that every strict profile on `G`
admits a `k`-stable matching (so `K(G) ≥ 1` even on edgeless or empty graphs, matching
`stabilityThreshold`).

## 2. Theorem 1 (degree bound; known)

**Theorem 1.** If `d_i ≤ 2k − 1` for each agent, a `k`-stable matching exists.

*Proof.* Call a matching *good* when each matched agent has a partner of rank at most `k`. Take a
good matching `μ` with the largest number of matched agents. A matched agent gains at most
`k − 1` positions, so it is in no `k`-blocking edge. Let `{i, j}` be a `k`-blocking edge. Then
`i` and `j` are single, and `rank_i(j) + k ≤ d_i + 1 ≤ 2k` gives `rank_i(j) ≤ k`; also
`rank_j(i) ≤ k`. Then `μ` with the pair `{i, j}` added is good and larger. Contradiction. ∎

## 3. Lemma O (obstruction)

**Lemma O [LEAN + HAND].** Let `k ≥ 1`. Let `b_0, b_1, b_2` be three **pairwise distinct** agents
(the *party*) and let `M` be a set of agents disjoint from `{b_0, b_1, b_2}` (the *pads*), with a
map `mate : M → M`. Assume:

- (B1) `b_r` and `b_{r+1}` are adjacent (indices mod 3); `rank_{b_r}(b_{r+1}) + k ≤
  rank_{b_r}(b_{r+2})` and `rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(b_r)`.
- (B2) each neighbour of a party agent is a party agent or a pad.
- (M) for each pad `x`: `mate(x)` is a pad adjacent to `x`, `mate(mate(x)) = x`, and
  `rank_x(mate(x)) = 1`.
- (S) for each pad `x`: `rank_x(x) > k`.
- (L) for each pad `x` and each neighbour `y ≠ mate(x)` of `x` with `rank_x(y) ≤ k`: `y` is a pad
  and `rank_y(x) > k`.

Then no matching is `k`-stable.

*Proof.* Let `μ` be `k`-stable.

*Step 1: a party agent is matched to a pad.* If not, then by (B2) `μ` maps the party to itself,
and some `b_r` is single. Let `c = b_{r+2}`, the agent that ranks `b_r` first among the party.
Then `μ(c)` is `c` or `b_{r+1}`, and in both cases `rank_c(b_r) + k ≤ rank_c(μ(c))` by (B1). Also
`rank_{b_r}(c) + k ≤ rank_{b_r}(b_r)` by (B1). So `{c, b_r}` k-blocks `μ`. Contradiction. Let
`b*` be a party agent with `y* = μ(b*)` a pad.

*Step 2: count.* Let `W` be the set of pads `x` with `μ(x) ≠ mate(x)`, and `H` the set of
`x ∈ W` with `rank_x(μ(x)) ≤ k`.

- `mate` maps `W` to `W`. For `x ∈ W`, `x ∈ H` or `mate(x) ∈ H`: if not, both have a partner (or
  are single) at rank `> k`, and by (M) the edge `{x, mate(x)}` k-blocks. Thus
  `|W| ≤ 2|H|`.
- For `x ∈ H`: `μ(x) ≠ x` by (S), `μ(x) ≠ mate(x)`, so by (L) `μ(x)` is a pad and
  `rank_{μ(x)}(x) > k`. Thus `μ(x) ∈ W` and `μ(x) ∉ H`.
- `y* ∈ W` (its partner `b*` is not a pad). `y* ∉ H`: if `rank_{y*}(b*) ≤ k`, then (L) says
  that `b*` is a pad. `y* ∉ μ(H)`: `μ(y*) = b*` is not a pad.

So `H`, `μ(H)` and `{y*}` are disjoint subsets of `W`, and `2|H| + 1 ≤ |W| ≤ 2|H|`.
Contradiction. ∎

## 4. The graphs `T_k`

Let `k ≥ 1`. Agents: the party `b_0, b_1, b_2` and the pads `(c, i, e)` with `c ∈ Z_3`,
`i ∈ {1, …, k − 1}`, `e ∈ {0, 1}`. There are `6k − 3` agents. The lists, best first:

- pad `(c, i, e)`: its mate `(c, i, 1 − e)`; then the pads `(c + 1, j, e)`, `j = 1, …, k − 1`;
  then the pads `(c − 1, j, e)`, `j = 1, …, k − 1`; then `b_c`.
- party agent `b_r`: `b_{r+1}`; then the pads `(r, j, 0)`, `j = 1, …, k − 1`; then `b_{r+2}`;
  then the pads `(r, j, 1)`, `j = 1, …, k − 1`.

"`y` is in the list of `x`" is a symmetric relation, so this is a profile on a graph `T_k`.
Each list has `2k` entries: `T_k` is `2k`-regular. `T_1` is the triangle with cyclic
preferences.

Ranks: a pad has its mate at 1, the pads `(c + 1, ·, e)` at `2, …, k`, the pads `(c − 1, ·, e)`
at `k + 1, …, 2k − 1`, its party agent at `2k`, and single at `2k + 1`. A party agent has
`b_{r+1}` at 1, `b_{r+2}` at `k + 1`, and single at `2k + 1`.

**Theorem 2.** This profile on `T_k` has no `k`-stable matching. Thus `K(T_k) = k + 1`.

*Proof.* The hypotheses of Lemma O hold. (B1): `1 + k ≤ k + 1` and `(k + 1) + k ≤ 2k + 1`.
(B2), (M): by the definition. (S): `2k + 1 > k`. (L): the entries at rank `≤ k` in the list of
the pad `x = (c, i, e)`, other than its mate, are the pads `y = (c + 1, j, e)`; in the list of
`y`, the pad `x = ((c + 1) − 1, i, e)` has rank `k + i > k`. So no `k`-stable matching exists,
and `K(T_k) ≥ k + 1`. Theorem 1 with `k + 1` gives `K(T_k) ≤ k + 1`. ∎

**Corollary (degree threshold).** Let `D(Δ)` be the least `k ≥ 1` such that each profile on each
graph of maximum degree at most `Δ` has a `k`-stable matching. Then `D(Δ) = ⌈(Δ + 1)/2⌉` for
each `Δ ≥ 0`.

*Proof.* `D(Δ) ≤ ⌈(Δ + 1)/2⌉` is Theorem 1. For the other direction let `k = ⌊Δ/2⌋`. If `k = 0`
there is nothing to prove. If `k ≥ 1`, `T_k` has maximum degree `2k ≤ Δ` and a profile with no
`k`-stable matching, so `D(Δ) ≥ k + 1 = ⌈(Δ + 1)/2⌉`. ∎

**Corollary (complete graphs are not extremal).** For `Δ ≥ 6`,
`K(K_{Δ+1}) ≤ ⌊Δ/2⌋ < ⌈(Δ + 1)/2⌉ = D(Δ)` **[LEAN + HAND]** (via
`stabilityThreshold_lt_degreeThreshold`, from Part 1's upper bound and Theorem 2); moreover the
exact equality `K(K_{Δ+1}) = ⌊Δ/2⌋` is **[LEAN]** here via `stabilityThreshold_eq_half`,
formalizing Y. Chen's 2026 lower bound in `CompleteLower.lean`.

Checks by computer (`tools/tight2.py`, exhaustive search over all matchings): for
`k = 1, 2, 3, 4` the profile has no `k`-stable matching and has a `(k + 1)`-stable matching.

## 5. Theorem 3 (monotonicity)

**Theorem 3 [LEAN + HAND].** Let `H` be a subgraph of `G` (some edges and vertices deleted). Then
`K(H) ≤ K(G)`.

*Proof.* It is sufficient to show: if a profile `P` on `H` has no `k`-stable matching, some
profile on `G` has no `k`-stable matching. Define `P'` on `G`: each agent of `H` keeps its list
and puts its new neighbours below, in any order; the agents not in `H` have any lists. Let `μ` be
a matching of `G`. Delete from `μ` each pair that is not an edge of `H`; the result `μ'` is a
matching of `H`, so some edge `{i, j}` of `H` k-blocks `μ'` in `P`. In `P'` the ranks of `j` for
`i` and of `i` for `j` are the same as in `P`. The rank of the partner did not decrease: if
`μ(i) = μ'(i)` is an `H`-neighbour, it is the same; if not, `μ'(i) = i` has rank `d_i(H) + 1`
in `P`, and in `P'` the agent `i` is single (rank `d_i(G) + 1 ≥ d_i(H) + 1`) or has a new
neighbour (rank `≥ d_i(H) + 1`). Also `μ(i) ≠ j`, because `{i, j}` is an edge of `H` and
`μ'(i) ≠ j`. So `{i, j}` k-blocks `μ` in `P'`. ∎

**Proposition 3a (Disjoint union) [LEAN + HAND].** For any finite simple graphs `G` and `H`,
`K(G ⊔ H) = max(K(G), K(H))`.

*Proof.* Since both `G` and `H` embed into `G ⊔ H` as subgraphs via the left and right component
inclusions, Theorem 3 gives `K(G) ≤ K(G ⊔ H)` and `K(H) ≤ K(G ⊔ H)`, hence
`max(K(G), K(H)) ≤ K(G ⊔ H)`. Conversely, set `k = max(K(G), K(H))` and let `P` be any strict
preference profile on `G ⊔ H`. Because no edge joins `V(G)` to `V(H)`, every vertex's neighbour
list in `G ⊔ H` stays inside its own component, so `P` restricts to profiles `P_G` on `G` and
`P_H` on `H`. By definition of `k`, there exist a `k`-stable matching `μ_G` for `P_G` and a
`k`-stable matching `μ_H` for `P_H`. Their disjoint union `μ = μ_G ⊔ μ_H` is a matching of
`G ⊔ H`, and every edge of `G ⊔ H` lies wholly inside `G` or wholly inside `H` with the exact
same endpoint ranks as in `P_G` or `P_H`; hence no edge `k`-blocks `μ`. Thus `K(G ⊔ H) ≤ k`. ∎

The Lean proof covers general subgraph embeddings (both edge and vertex deletion) via an injective
adjacency-preserving map `f : α → β` (`GraphBound.of_injective` in `Mono.lean`,
`graphThreshold_le_of_injective` in `Main.lean`), the spanning-subgraph special case
(`GraphBound.mono`, `graphThreshold_mono`), isomorphism transport (`GraphBound.of_equiv`), and
disjoint-union decomposition `K(G ⊔ H) = max(K(G), K(H))` (`GraphBound.disjointUnion` in
`Mono.lean`, `graphThreshold_disjointUnion` in `Main.lean`).

**Corollary 4.** (a) Each graph with `n ≥ 7` vertices has `K(G) ≤ ⌊(n − 1)/2⌋`. (b) If a
profile on a graph has no `k`-stable matching and `k ≥ 3`, the graph has at least `2k + 3`
vertices.

*Proof.* (a) `G` is a subgraph of `K_n`, and `K(K_n) ≤ ⌊(n − 1)/2⌋` for `n ≥ 7`
(`Roommates.even_case`, `Roommates.odd_case`). (b) Let `n ≤ 2k + 2`. If `n ≥ 7`, by (a) a
`⌊(n − 1)/2⌋`-stable matching exists and `⌊(n − 1)/2⌋ ≤ k`. If `n ≤ 6`, each degree is at most
5, and Theorem 1 gives a 3-stable matching. ∎

Thus the complete-graph theorem gives the smallest possible order of a graph of maximum degree
`2k` that attains the degree bound: at least `2k + 3` vertices for `k ≥ 3`.

- `k = 3`: sharp [**COMPUTED** + **LEAN**]. Each of the four 6-regular graphs with 9 vertices
  has a profile with no 3-stable matching (lower bounds in `tools/data/r9_witnesses.txt`, all 4
  verified by independent C checker `check_witness`, 4,497 matchings checked; upper bound `K ≤ 4`
  is **LEAN** via Theorem 1 and Corollary 4). Example on `K_{3,3,3}` with parts `{0,1,2}`,
  `{3,4,5}`, `{6,7,8}`:
  `0: 3 7 6 8 4 5; 1: 7 3 4 5 6 8; 2: 4 7 5 8 3 6; 3: 0 8 6 7 2 1; 4: 8 0 7 2 6 1;`
  `5: 6 1 0 2 7 8; 6: 5 1 2 0 3 4; 7: 1 5 3 4 2 0; 8: 2 0 1 4 5 3`.
- `k = 1, 2`: the smallest examples are `K_3` and `K_5` (fewer than `2k + 3` vertices).
- `k = 4`: settled, **`f(4) = 13`** (`InterlockingTight.G 4` on `13` vertices in Section 58 [**LEAN**] + `f(4) ≥ 13` across all `12`-vertex `Δ ≤ 8` graphs in Section 9 / Summary item 57 [**COMPUTED** + Lean reductions, with all `94/94` `8`-regular `12`-vertex graphs now purely **LEAN** by Section 61 / Theorem 63]).
- `k ≥ 5`: open. `SmallTight.G 5` (Section 21) gives `f(5) ≤ 21`, and `InterlockingTight.G k` (Section 58) gives `f(k) ≤ 6k − 11` for every `k ≥ 6` (improving `SmallTight.G k`'s `6k − 9` and `T_k`'s `6k − 3`). Section 59 (Theorem 61) proves in Lean that both are exact minimum-order among all interlocking multi-trap obstructions: `|V| ≥ 6k − 11` for all `k ≥ 4` and `|V| ≥ 21` at `k = 5`. For `2 ≤ k ≤ 7`, Section 61 (Theorem 63) proves purely in Lean that every even-order `2k`-regular graph on at most `2k + 4` vertices satisfies `K(G) ≤ k` (in particular all `540` `10`-regular `14`-vertex cubic complements at `k = 5`, all `4,207` `12`-regular `16`-vertex cubic complements at `k = 6`, and all `42,110` `14`-regular `18`-vertex cubic complements at `k = 7`, i.e., `46,978` cubic complements across `2 ≤ k ≤ 7`).

## 6. Data: all connected graphs with at most 8 vertices [COMPUTED + LEAN]

Programs: `tools/gen.py`, `kg.py`, `sweep.py`, `mono.py`, and independent verification
tools `tools/check_witness.c`, `tools/lrat_check.c`, `tools/mono_indep.py`, and
`tools/certify_all.py` (reading `tools/data/resultsN.jsonl.gz`).

Certification of all `12,111` connected graphs on `3 ≤ n ≤ 8`:
- *Enumeration & non-isomorphism*: independently confirmed by `tools/mono_indep.py`
  (Weisfeiler–Lehman canonical signatures; counts `2, 6, 21, 112, 853, 11,117` match OEIS A001349).
- *Lower bounds (`K ≥ 2` and `K = 3`)*: all `11,859` witnesses (`924` on `n ≤ 7`, `51,508`
  matchings; `10,935` on `n = 8`, `1,505,415` matchings) verified by independent C checker
  `tools/check_witness.c` via `python3 tools/certify_all.py`.
- *Upper bounds*: all `3,730` `K = 3` graphs are **LEAN** (Theorem 1 / Corollary 4); all `252`
  bipartite `K = 1` graphs are **LEAN** (`RoommatesGraph/Bipartite.lean`, plus 70 direct LRAT
  proofs on `n ≤ 7` and 182 verified 2-colorings on `n = 8`); on `n ≤ 7`, the `780` `K = 2`
  graphs split into `300` **LEAN** (`Δ ≤ 3` or `τ ≤ 3`) and `480` directly CNF + CaDiCaL LRAT
  checked proofs verified by `./lrat_check` (of which `216` are also covered by **LEAN**
  `TwoHighDeg.lean`, leaving `264` truly without a Lean upper bound; total `550` direct `n ≤ 7`
  LRAT proofs = `70` bipartite + `480` `K = 2`); on `n = 8`, all `7,349` `K = 2` graphs are
  explicitly embedded (independently verified by `mono_indep.py` and `certify_all.py`) into the
  `309` edge-maximal `K ≤ 2` graphs on 8 vertices (`1` **LEAN** with `τ = 3`, and `308` direct
  CNF + CaDiCaL LRAT proofs verified by `./lrat_check`, combined with **LEAN**
  `graphThreshold_mono` / `graphThreshold_le_of_injective`).

| Vertices | Connected graphs | `K = 1` | `K = 2` | `K = 3` |
|---|---|---|---|---|
| 3 | 2 | 1 | 1 | 0 |
| 4 | 6 | 3 | 3 | 0 |
| 5 | 21 | 5 | 15 | 1 |
| 6 | 112 | 17 | 90 | 5 |
| 7 | 853 | 44 | 671 | 138 |
| 8 | 11,117 | 182 | 7,349 | 3,586 |

For 7 and 8 vertices the search used `K(G) ≤ 3` (Corollary 4, from Part 1's upper bound
`K(K_7) ≤ 3`, `K(K_8) ≤ 3` and Theorem 3).

Observations:

- `K = 1` exactly for the bipartite graphs (in agreement with Abeledo–Isaak).
- No violation of monotonicity (deletion of one edge or one vertex) for the graphs with at most
  8 vertices. (This is a check of Theorem 3, not a part of its proof.)
- The graphs with `K = 3` that are minimal under deletion of edges and vertices, up to 8
  vertices: `K_5`, 28 graphs with 7 vertices (5 with 13 edges, 23 with 14 edges; 6 are
  `K_4`-free) and 16 graphs with 8 vertices (12 of them have a vertex of degree 1). Across all
  138 graphs with 7 vertices and `K = 3`, 17 have no 4-clique. A simple description of the graphs
  with `K ≤ 2` is not known.
- Of the two 4-regular graphs with 7 vertices, the complement of `C_7` has `K = 3` and the
  complement of `C_3 + C_4` has `K = 2`.

## 7. Open questions

1. Which graphs have `K(G) ≤ 2`? (Monotone property; all 45 minimal excluded graphs up to 8
   vertices are in the certified dataset, and Theorems 5 and 8 give partial structure. Of the two
   historical sparse-graph conjectures in Section 12, Conjecture A is now **DISPROVED IN LEAN**
   by Theorem 37, Section 35, and Conjecture B is now **DISPROVED IN LEAN** by Theorem 53, Section 51 (`max { K(G) : fvs(G) ≤ 1 } = 3` on `21` vertices). Moreover, Theorem 45 (Section 43) proves **IN LEAN** that for every `k ≥ 1` — in particular `k = 2` — `{G : K(G) ≤ k}` has infinitely many connected `3`-colorable edge- and vertex-minimal forbidden subgraphs of arbitrarily large girth and `Δ ≤ 2k`, and therefore admits **no finite forbidden-subgraph or forbidden-induced-subgraph characterization**.)
2. What is the minimum order `f(k)` of a graph with `Δ(G) ≤ 2k` and `K(G) = k + 1`? At `k = 3`,
   `f(3) = 9 = 2k + 3` (all four 6-regular 9-vertex graphs). At `k = 4`, **`f(4) = 13`** is now
   settled: Section 58 (Theorem 60) constructs an explicit `8`-regular `13`-vertex graph
   `InterlockingTight.G 4` with `K = 5` (**LEAN**), matching the `12`-vertex `Δ ≤ 8` computation
   (`tools/data/results_n12_nonreg.jsonl.gz`, **COMPUTED** + Lean reductions, `f(4) ≥ 13`). For
   general `k`, `InterlockingTight.G k` gives `f(k) ≤ 6k − 11` for `k = 4` and all `k ≥ 6`
   (breaking Theorem 24's `6k − 9` disjoint-mate trap barrier by `2` vertices via straddling mate
   pairs), while `SmallTight.G 5` gives `f(5) ≤ 21` (with `f(5) ≥ 13` from Corollary 4); Section 59
   (Theorem 61) proves both are exact minimum-order among interlocking multi-trap obstructions
   (`|V| ≥ 6k − 11` for `k ≥ 4` and `|V| ≥ 21` at `k = 5`), so any further improvement to `f(k)`
   must move beyond interlocking multi-trap profiles. For `2 ≤ k ≤ 7`, Section 61 (Theorem 63) proves
   purely in Lean that every even-order `2k`-regular graph on at most `2k + 4` vertices (all
   `540/540` `10`-regular `14`-vertex cubic complements at `k = 5`, all `4,207/4,207` `12`-regular
   `16`-vertex cubic complements at `k = 6`, all `42,110/42,110` `14`-regular `18`-vertex cubic
   complements at `k = 7`, and upgrading all `94/94` `8`-regular `12`-vertex graphs at `k = 4` to
   pure Lean; `46,978` cubic complements total) satisfies `K(G) ≤ k`, narrowing any `14`-vertex
   witness for `f(5)` to non-regular graphs. Open:
   determine `f(5) ∈ [13, 21]`, whether `f(k) > 2k + 3` holds for all `k ≥ 4`, whether Theorem 63
   extends to `k ≥ 8` (with `K_3 ⊔ K_3` already eliminated for `k ≤ 9`), and the asymptotic
   growth `liminf_{k → ∞} f(k) / k ∈ [2, 6]`.
3. `K` for the complete multipartite graphs. Proved in Sections 11 and 17: `K(K_{a_1,…,a_r}) = 2`
   whenever `r ≥ 3`, `a_i ≥ 1`, and cover `≤ 3` (Theorem 6); `t ≤ K(K_{t,t,t}) ≤ t + 1` for
   `t ≥ 3` (Theorem 7); **`K(K_{t,t,t}) = t` for all even `t ≥ 2` (in particular
   `K(K_{4,4,4}) = 4`)** and `K(G) ≤ ⌈Δ/2⌉` (equivalently `Δ(G) ≤ 2k ⇒ K(G) ≤ k`, so `K(G) ≤ Δ/2`
   whenever `Δ` is even) for all even-order complete multipartite graphs (Theorem 19); plus exact
   certified values `K(K_{2,2,2}) = 2`, `K(K_{3,3,3}) = 4` (also pure Lean, Theorem 30),
   `K(K_{2,2,2,3}) = 4`, and `K = 3` on eight 3- to 5-partite graphs; plus complete exact
   determinations of `K(K_{1,b,c})` (Theorem 39), `K(K_{a,b,c}) = ⌊(a + b + 2) / 2⌋` for all
   `c ≥ 2⌊(a + b) / 2⌋ − 1` (Theorem 40), and `K(K_{2,b,c})` for all `b, c ≥ 1` alongside
   `K(K_{2r,2m,2m}) ≤ r + m` (Theorem 41). Theorem 42 (Section 40) now resolves the entire
   two-parameter even diagonal `K(K_{2r,2m,2m}) = r + m` (`1 ≤ r ≤ m`), establishes exact
   `K(K_{a,b,c}) = ⌊(a + b + 2) / 2⌋` whenever `a + b` is odd and (`2 ∣ c` or `b < c`), sandwiches
   **every** complete tripartite graph within `1`
   (`max(2, ⌊(a + b) / 2⌋) ≤ K(K_{a,b,c}) ≤ ⌊(a + b + 2) / 2⌋`), proves exact
   `K(K_{2m,2m,2m,2m}) = 3m`, and sandwiches every balanced complete `r`-partite graph
   `K_{(2m)^r}` (`r ≥ 3`) and `K_{t^r}` (`r ≥ 4`, odd `t`) within `1`. Theorem 43 (Section 41)
   further settles **every** complete tripartite graph `1 ≤ a ≤ b ≤ c` outside **seven
   one-parameter diagonal lines** (`K_{a, a, a}` and `K_{a, a, a + 1}` for odd `a ≥ 5`;
   `K_{a, a, a + 1}`, `K_{a, a, a + 2}`, and `K_{a, a + 1, a + 1}` for even `a ≥ 6`;
   `K_{a, a + 2, a + 2}` and `K_{a, a + 2, a + 3}` for odd `a ≥ 3` — leaving zero open triples with
   `a ≤ 2`, `a = 4`, or `c ≥ a + 4`, and only `(3, 5, 5), (3, 5, 6)` with `a = 3`), and settles
   balanced even `K(K_{(2m)^r}) = (r − 1)m` for all `(r − 4)m ≤ 3` (in particular cocktail party
   `K(K_{2^r}) = r − 1` for `3 ≤ r ≤ 7`). Theorem 62 (Section 60) now closes `(3, 5, 5)` and
   `(3, 5, 6)` (`K(K_{3, 5, 5}) = K(K_{3, 5, 6}) = 5`), settling **all** `K_{3, b, c}` (`b, c ≥ 1`)
   and **all** `K_{a, b, c}` (`1 ≤ a ≤ b ≤ c`, `a ≤ 4`) with zero exceptions and sharpening all
   seven remaining open lines to `a ≥ 5` (`K_{a, a + 2, a + 2}` and `K_{a, a + 2, a + 3}` now for
   odd `a ≥ 5`). Open: close the remaining `1`-unit gaps on those seven `a ≥ 5` complete
   tripartite diagonal lines, on balanced even `K_{(2m)^r}` with `(r − 4)m ≥ 4` (first cases
   `K_{8^5}, K_{4^6}, K_{2^8}`), and on balanced odd `K_{t^r}` for `r ≥ 4` (other than `K_4`).
4. Convergence (Fanelli–Moscardelli, Section 5): strong `k`-convergence on general graphs is
   settled in Part 5 (`Convergence/StrongChar.lean`, `strongConvBound_iff_highDeg_acyclic`:
   every strict profile on `G` strongly converges for `k ≥ 1` iff `G[{v : d(v) ≥ 2k}]` is
   acyclic). Still open (per `Convergence/README.md`): characterizing the graphs on which every
   strict profile converges *weakly*, and determining the exact worst-case dynamics length on
   strong-convergence graphs (between `≈ (2/7) n²` and `n²`).
5. Vertex-cover threshold function `V(τ) = max { K(G) : τ(G) ≤ τ }` and complete split graphs
   `S_{t, m}`: Theorems 5, 38, and 44 determine `V(τ)` exactly for all `τ ≤ 7`
   (`V(0..7) = 1, 1, 2, 2, 3, 3, 4, 5`) and prove `⌊(3τ − 1) / 4⌋ ≤ V(τ) ≤ τ − 2` for every
   `τ ≥ 5`, together with exact `K(S_{t, m})` for all `t ∈ {5, 6, 7}, m ≥ 0` and all `1 ≤ a ≤ 4`
   (`a + 3 ≤ t, t + a ≥ 7`). Open: determine the exact value of `V(8) ∈ {5, 6}`, the asymptotic
   ratio `lim_{τ → ∞} V(τ) / τ ∈ [3 / 4, 1]`, and `K(S_{t, m})` for `t ≥ 8, m ≥ 5`.
6. Feedback vertex set threshold function `F(t) = max { K(G) : fvs(G) ≤ t }`: Theorems 53 and 54
   establish exact `F(0) = 1` and `F(1) = 3`, narrow `F(2) ∈ {4, 5}`, prove
   `t + 2 ≤ F(t) ≤ max(2t + 1, ⌊(5t − 3) / 2⌋)` for all `t ≥ 1` (with `F(t) ≤ 2t + 1` for
   `1 ≤ t ≤ 6`), and prove strict separation `V(t) + 2 ≤ F(t)` (`V(t) + 4 ≤ F(t)` for `t ≥ 5`).
   Open: determine the exact value of `F(2) ∈ {4, 5}` and the asymptotic slope
   `lim_{t → ∞} F(t) / t ∈ [1, 5 / 2]`.

## 8. Lean

Library `RoommatesGraph/` (66 modules, 96,798 lines; Lean 4.24.0, Mathlib `v4.24.0`), on top of
`RoommatesEven/`. Audited in `Audit.lean` (`[propext, Classical.choice, Quot.sound]`
only; zero `sorry`, zero `axiom`, zero `native_decide`).

| This text | Module | Declarations |
|---|---|---|
| Section 1 | `Defs` | `GraphProfile`, `GraphBound`, `graphThreshold`, `DegreeBound`, `degreeThreshold` |
| Theorem 1 | `Upper` | `exists_isKStable_of_rank_self_le` |
| Bipartite (`K = 1`) | `Bipartite` | `graphBound_one_of_bipartite`, `graphThreshold_eq_one_of_bipartite` |
| Lemma O | `Obstruction` | `not_isKStable_of_party` |
| Section 4 | `Tight`, `TightStable` | `Tight.G`, `Tight.profile`, `Tight.degree_eq`, `Tight.no_stable` |
| Theorem 3 & disjoint union | `Mono`, `Transport`, `Main` | `GraphBound.mono`, `GraphBound.of_equiv`, `GraphBound.of_injective`, `GraphBound.disjointUnion`, `graphThreshold_mono`, `graphThreshold_le_of_injective`, `graphThreshold_disjointUnion` |
| Complete graphs (exact `K(K_N)` for all `N ≥ 1`) | `Complete`, `CompleteLower` | `graphThreshold_top`, `graphBound_top`, `not_graphBound_top_two_mul_add_three`, `stabilityThreshold_mono`, `half_le_stabilityThreshold`, `stabilityThreshold_eq_half`, `stabilityThreshold_le_ceil_half`, `not_graphBound_top_three`, `not_graphBound_top_five`, `stabilityThreshold_one`..`stabilityThreshold_six`, `stabilityThreshold_eq_of_le_six`, `stabilityThreshold_eq`, `graphThreshold_top_eq` |
| Corollary 4 | `Card`, `Main` | `graphBound_of_card`, `graphThreshold_le_of_card`, `card_ge_of_no_stable` |
| Theorem 4 | `ObstructionMin` | `card_ge_of_party_obstruction` |
| Theorem 5 | `VertexCover` | `graphBound_two_of_vertexCover_le_three`, `graphThreshold_le_two_of_vertexCover_le_three` |
| Theorems 6–7 | `Multipartite` | `two_le_graphThreshold_of_triangle`, `graphThreshold_completeMultipartite_eq_two`, `completeTripartite_degree`, `graphThreshold_completeTripartite_le`, `graphThreshold_completeTripartite_ge` |
| Theorem 8 | `TwoHighDeg` | `graphBound_of_two_high_degree`, `graphThreshold_le_of_two_high_degree` |
| Theorems 9–11 | `MaxDegBound` | `exists_max_good_matching`, `unionDisjoint_apply_of_moved`, `unionDisjoint_apply_of_fixed`, `isAcceptable_unionDisjoint`, `isKStable_union_of_covers_highDeg`, `no_isKStable_imp_exists_uncovered_max_good`, `no_isKStable_card_unmatched_eq_three`, `graphBound_of_even_minDegree_sub_two`, `graphThreshold_le_of_even_minDegree_sub_two`, `cocktailParty_degree`, `graphBound_cocktailParty`, `graphThreshold_cocktailParty_le`, `graphBound_of_highDeg_indep`, `graphThreshold_le_of_highDeg_indep` |
| Theorems 12–14 | `Tri3Bound` | `no_isKStable_card_unmatched_eq_three_pad_to_party`, `no_isKStable_card_unmatched_eq_three_pad_unique_party`, `no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched`, `no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul`, `no_isKStable_card_unmatched_eq_three_master_bound`, `card_ge_six_mul_sub_three_of_card_unmatched_eq_three`, `pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three`, `exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three`, `no_isKStable_even_card_unmatched_ge_four` |
| Theorems 15–16 | `DenseBound` | `exists_pm_of_minDeg_sub_three`, `graphBound_of_even_minDeg_sub_three`, `graphThreshold_le_of_even_minDeg_sub_three`, `graphThreshold_le_of_order_twoK_add_two`, `not_graphBound_twoTrianglesGraph_one`, `two_le_graphThreshold_twoTrianglesGraph`, `isKStable_union_nearPerfect`, `no_stable_nearPerfect_blocker` |
| Theorems 17–18 | `OddDenseBound` | `tri3_qEdge_pad_to_party`, `tri3_qEdge_same_party`, `tri3_qEdge_unique_party`, `exists_pm_of_minDeg_sub_three_alpha_le_two`, `dense_odd_unmatched_bijection`, `dense_alpha2_unmatched_bijection`, `dense_odd_unmatched_card_le`, `dense_odd_unmatched_quad_bound`, `dense_odd_unmatched_le_seven`, `dense_alpha2_unmatched_card_le`, `dense_alpha2_unmatched_quad_bound`, `dense_alpha2_unmatched_le_five` |
| Theorem 19 | `EvenMultipartite` | `graphBound_of_even_multipartite`, `graphBound_completeMultipartite_of_even`, `graphThreshold_completeMultipartite_le_even`, `graphBound_completeTripartite_of_even`, `graphThreshold_completeTripartite_eq_even`, `graphThreshold_completeTripartite_four` |
| Theorem 20 | `EvenDense4` | `exists_pm_of_minDeg_half`, `exists_pm_of_minDeg_sub_four`, `even_four_trichotomy`, `even_six_minDeg_two_trichotomy`, `even_minDeg_sub_four_unmatched_dichotomy`, `graphBound_of_even_minDeg_sub_four_clawFree`, `graphThreshold_le_of_even_minDeg_sub_four_clawFree`, `graphThreshold_le_of_order_twoK_add_four_clawFree` |
| Theorem 21 | `Tri3QBound` | `tri3_qReach_disjoint_party`, `tri3_qReach_disjoint_mates`, `tri3_mates_R_qIndep`, `tri3_card_qReach_le`, `tri3_sum_card_qReach_le`, `tri3_qDeg_le_of_mate_in_R` |
| Theorem 22 | `TrapObstruction` | `not_isKStable_of_traps`, `not_graphBound_of_traps`, `graphThreshold_eq_of_traps` |
| Theorem 23 | `SmallTight` | `SmallTight.card_V`, `SmallTight.degree_eq`, `SmallTight.not_graphBound`, `SmallTight.graphThreshold_eq`, `exists_regular_card_six_mul_sub_nine`, `exists_eight_regular_fifteen_threshold_five` |
| Theorem 24 | `TrapObstructionMin` | `card_ge_of_trap_obstruction` |
| Theorem 25 | `EvenDense4Struct` | `no_isKStable_card_unmatched_k3_k1`, `even_minDeg_sub_four_no_isKStable_reduction` |
| Theorem 26 | `EvenDense4MaxDeg` | `even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction`, `graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction`, `even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw`, `graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw` |
| Theorem 27 | `HighDegBipartite` | `graphBound_of_highDeg_bipartite_asym`, `graphThreshold_le_of_highDeg_bipartite_asym`, `graphBound_of_maxDeg_bipartite`, `graphThreshold_le_of_maxDeg_bipartite`, `completeMultipartite_degree`, `graphBound_completeMultipartite_of_two_large_parts`, `graphThreshold_completeMultipartite_le_of_two_large_parts`, `graphThreshold_completeTripartite_le_of_sum_le` |
| Theorem 28 | `EvenDense5` | `isKStable_union_of_bipartite_unmatched`, `isKStable_union_of_bipartite_cover_edges`, `graphBound_of_vertexCover_large_indep`, `graphThreshold_le_of_vertexCover_large_indep`, `graphBound_of_even_minDeg_sub_five_no_maxDeg_claw`, `graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw`, `graphBound_of_even_minDeg_sub_five_clawFree`, `graphThreshold_le_of_even_minDeg_sub_five_clawFree`, `graphThreshold_le_of_order_twoK_add_four_minDeg_sub_five_no_maxDeg_claw` |
| Theorem 29 | `HighDegSharp` | `HighDegSharp.graphThreshold_sharpGraph`, `exists_connected_oddCycle_maxDeg_graphThreshold_eq`, `exists_connected_even_oddCycle_maxDeg_graphThreshold_eq`, `exists_connected_three_maxDeg_graphThreshold_eq`, `exists_connected_even_three_maxDeg_graphThreshold_eq`, `exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq` |
| Theorem 30 | `OddTripartiteThree` | `graphThreshold_completeTripartite_three`, `graphThreshold_completeMultipartite_three`, `four_le_graphThreshold_completeTripartite_of_ge_three`, `graphThreshold_completeTripartite_eq_four` |
| Theorem 31 | `EvenBipartiteJoin` | `graphBound_of_even_bipartite_join`, `graphThreshold_le_of_even_bipartite_join`, `graphThreshold_le_of_even_two_bipartite_join`, `graphThreshold_joinGraph_le_of_even_bipartite`, `graphThreshold_le_of_even_four_coloring_cross_complete` |
| Theorem 32 | `EvenAlphaTwo` | `even_alpha_le_two_dichotomy`, `exists_pm_of_connected_even_alpha_le_two`, `graphBound_of_even_alpha_le_two_no_maxDeg_claw`, `graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw`, `graphThreshold_le_of_even_coBipartite_no_maxDeg_claw`, `graphThreshold_le_of_disconnected_alpha_le_two` |
| Theorem 33 | `CoreClique` | `graphBound_of_core_nonAdj_le_one`, `graphThreshold_le_of_core_nonAdj_le_one`, `graphThreshold_le_of_core_clique`, `graphThreshold_le_of_core_clique_of_three_le`, `graphThreshold_le_of_split_small_indep_deg`, `graphThreshold_le_of_split_clique_le_add_one` |
| Theorem 34 | `VertexCoverGeneral` | `graphBound_of_vertexCover_internal_deg`, `graphThreshold_le_of_vertexCover_internal_deg`, `graphThreshold_le_of_vertexCover_le`, `graphThreshold_le_of_vertexCover_add_one_maxDeg`, `graphThreshold_le_of_vertexCover_matching`, `graphThreshold_completeMultipartite_le_of_cover_parts`, `graphThreshold_completeTripartite_le_of_two_parts` |
| Theorem 35 | `HighDegCapSharp` | `graphThreshold_eq_one_of_highDeg_bipartite`, `HighDegCapSharp.graphThreshold_capGraph`, `exists_connected_bipartite_highDeg_graphThreshold_eq`, `exists_connected_even_bipartite_highDeg_graphThreshold_eq` |
| Theorem 36 | `ApexTripartite` | `graphThreshold_completeTripartite_ge_of_apex`, `graphThreshold_completeTripartite_one_balanced_eq`, `graphThreshold_completeTripartite_two_odd_balanced_eq`, `graphThreshold_completeSplit_ge`, `graphThreshold_completeSplit_ge_of_clique`, `exists_vertexCover_graphThreshold_ge` |
| Theorem 37 | `TwoDegenerateUnbounded` | `exists_twoDegenerate_treewidth_two_graphThreshold_eq`, `exists_even_twoDegenerate_treewidth_two_graphThreshold_eq`, `exists_twoDegenerate_treewidth_two_attains_degreeThreshold` |
| Theorem 38 | `VertexCoverTight` | `graphBound_of_vertexCover_tight`, `graphThreshold_le_of_vertexCover_tight`, `graphThreshold_le_vertexCover_sub_one`, `graphThreshold_le_of_vertexCover_internal_deg_tight`, `graphThreshold_le_three_of_vertexCover_le_four`, `exists_vertexCover_four_graphThreshold_eq_three`, `graphThreshold_completeMultipartite_le_of_cover_parts_tight`, `graphThreshold_completeSplit_six_three`, `exists_vertexCover_six_graphThreshold_eq_four` |
| Theorem 39 | `ThreeColorableBound` | `graphBound_of_threeColorable_local`, `graphThreshold_le_of_threeColorable_local`, `graphBound_of_threeColorable`, `graphThreshold_le_of_threeColorable`, `graphThreshold_le_of_threeColorable_parts`, `graphThreshold_completeTripartite_le_asymmetric`, `graphThreshold_completeTripartite_one_eq`, `graphThreshold_completeTripartite_two_sandwich`, `exists_threeColorable_sharp` |
| Theorem 40 | `ThreeColorableSharp` | `graphBound_of_threeColorable_sharp_local`, `graphThreshold_le_of_threeColorable_sharp_local`, `graphBound_of_threeColorable_sum`, `graphThreshold_le_of_threeColorable_sum`, `graphThreshold_le_of_threeColorable_sum_parts`, `graphThreshold_le_card_div_three_add_one`, `graphThreshold_completeTripartite_le_sum`, `graphThreshold_completeTripartite_ge_of_sum`, `graphThreshold_completeTripartite_eq_of_large_third`, `graphThreshold_completeTripartite_two_eq`, `graphThreshold_completeTripartite_sym_third_eq`, `exists_threeColorable_sum_sharp` |
| Theorem 41 | `EvenTripartite` | `graphBound_of_even_completeTripartite`, `graphThreshold_le_of_even_completeTripartite`, `graphThreshold_completeTripartite_le_even`, `graphThreshold_completeTripartite_even_diag_le`, `graphThreshold_completeTripartite_two_even_eq`, `graphThreshold_completeTripartite_two_eq_all`, `graphThreshold_completeTripartite_two_eq_all_sym`, `graphThreshold_completeTripartite_two_even_jump` |
| Theorem 42 | `BalancedOrientation` | `exists_balanced_orientation`, `not_graphBound_of_triangle_pad_matching`, `graphThreshold_ge_of_triangle_pad_matching`, `graphThreshold_ge_of_odd_minDeg`, `graphThreshold_ge_of_even_minDeg`, `graphThreshold_regular_dense_sandwich`, `graphThreshold_completeMultipartite_ge_odd`, `graphThreshold_completeTripartite_eq_of_odd_sum`, `graphThreshold_completeTripartite_even_diag_eq`, `graphThreshold_completeTripartite_even_diag_jump`, `graphThreshold_completeTripartite_sandwich_all`, `graphThreshold_completeQuadripartite_even_eq`, `graphThreshold_completeMultipartite_balanced_even_sandwich`, `graphThreshold_completeMultipartite_balanced_odd_sandwich` |
| Theorem 43 | `RelaxedOrientation` | `exists_relaxed_orientation_of_cut`, `not_isKStable_of_party_relaxed`, `not_graphBound_of_triangle_pad_matching_cut`, `graphThreshold_ge_of_triangle_pad_matching_cut`, `graphThreshold_ge_of_odd_minDeg_relaxed`, `graphThreshold_ge_of_even_minDeg_relaxed`, `graphThreshold_regular_even_width_one`, `graphThreshold_completeMultipartite_even_eq`, `graphThreshold_cocktailParty_eq`, `graphThreshold_completeTripartite_ge_of_surplus`, `graphThreshold_completeTripartite_eq_except_seven_lines`, `graphThreshold_completeTripartite_eq_of_spread_ge_four`, `graphThreshold_completeTripartite_four_eq`, `graphThreshold_completeTripartite_three_eq_of_ne`, `graphThreshold_completeTripartite_odd_sum_diag_eq`, `graphThreshold_completeTripartite_even_sum_odd_diag_eq` |
| Theorem 44 | `VertexCoverSubTwo` | `graphBound_of_vertexCover_le_add_two`, `graphThreshold_le_vertexCover_sub_two`, `graphThreshold_le_three_of_vertexCover_le_five`, `graphThreshold_le_four_of_vertexCover_le_six`, `graphThreshold_le_five_of_vertexCover_le_seven`, `graphThreshold_completeMultipartite_le_of_cover_sub_two`, `graphThreshold_completeSplit_ge_relaxed`, `graphThreshold_completeSplit_ge_of_clique_relaxed`, `exists_vertexCover_graphThreshold_ge_relaxed`, `exists_vertexCover_five_graphThreshold_eq_three`, `exists_vertexCover_seven_graphThreshold_eq_five`, `graphThreshold_completeSplit_eq_of_indep_le_four`, `graphThreshold_completeSplit_five_eq`, `graphThreshold_completeSplit_six_eq`, `graphThreshold_completeSplit_seven_eq` |
| Theorem 45 | `HighGirthThreshold` | `not_isKStable_of_oddCycle_relaxed`, `not_graphBound_of_oddCycle_pad_matching_cut`, `graphThreshold_ge_of_oddCycle_pad_matching_cut`, `exists_connected_triangleFree_regular_threshold_eq`, `exists_connected_triangleFree_attains_degreeThreshold`, `exists_connected_regular_bipartite_matching_of_girth_ge`, `exists_connected_regular_highGirth_threeColorable_threshold_eq`, `exists_connected_highGirth_threeColorable_attains_degreeThreshold`, `exists_minimal_forbidden_subgraph_girth_ge`, `no_finite_forbidden_subgraph_characterization`, `no_finite_forbidden_induced_subgraph_characterization` |
| Theorem 46 | `MatchingNumber` | `graphBound_of_highDeg_residualMatching_le_add_one`, `graphThreshold_le_of_highDeg_residualMatching`, `graphThreshold_le_of_highDegVerts_residualMatching`, `graphBound_of_connectedComponents`, `graphBound_of_matchingNumber_le`, `graphThreshold_le_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_eq_zero`, `graphThreshold_le_of_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`, `graphThreshold_eq_two_iff_of_matchingNumber_le_one`, `graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`, `graphThreshold_eq_three_iff_of_matchingNumber_le_two`, `graphThreshold_eq_one_of_connected_matchingNumber_le_one`, `graphThreshold_le_two_of_connected_matchingNumber_le_two`, `exists_matchingNumber_graphThreshold_eq` (+ audited classical Tutte–Berge & matching-number helpers) |
| Theorem 47 | `BlockBound` | `graphBound_of_blockParent`, `graphThreshold_le_of_blockParent`, `graphBound_of_blockMaxDegLe`, `isAcyclic_of_blockMaxDegLe_one`, `graphThreshold_eq_one_of_blockMaxDegLe_one`, `graphThreshold_le_of_blockMaxDegLe`, `isCactus_iff_blockMaxDegLe_two`, `graphBound_three_of_isCactus`, `graphThreshold_le_three_of_isCactus`, `blockMaxDegLe_of_blockMaxOrderLe`, `graphThreshold_le_of_blockMaxOrderLe`, `graphThreshold_eq_one_of_circumferenceLe_two`, `blockMaxOrderLe_three_of_circumferenceLe_three`, `graphThreshold_le_three_of_circumferenceLe_three`, `twoDeg_blockMaxOrderLe`, `twoDeg_blockMaxDegLe`, `twoDeg_isCactus_two`, `twoDeg_circumferenceLe`, `exists_blockMaxDegLe_graphThreshold_eq`, `exists_cactus_graphThreshold_eq_three`, `exists_blockMaxOrderLe_graphThreshold_eq`, `exists_circumferenceLe_three_graphThreshold_eq_three`, `exists_circumferenceLe_four_graphThreshold_eq`, `exists_circumferenceLe_four_attains_degreeThreshold` |
| Theorem 48 | `TreewidthCodegree` | `graphBound_of_strongReach3_codegree`, `graphBound_one_of_codegreeLe_zero`, `graphThreshold_eq_one_of_codegreeLe_zero`, `graphThreshold_le_of_strongColoring3Le_codegreeLe`, `strongColoring3Le_of_treewidthLe`, `graphBound_one_of_treewidthLe_one`, `graphThreshold_eq_one_of_treewidthLe_one`, `graphBound_of_treewidthLe_codegreeLe`, `graphThreshold_le_of_treewidthLe_codegreeLe`, `graphThreshold_le_five_of_treewidthLe_two_c4Free`, `treewidthLe_of_isChordal_codegreeLe`, `graphThreshold_le_of_isChordal_codegreeLe`, `blockMaxOrderLe_three_of_isChordal_c4Free`, `graphThreshold_le_three_of_isChordal_c4Free`, `codegreeLe_two_of_isOuterplanar`, `treewidthLe_two_of_isOuterplanar`, `graphBound_seven_of_isOuterplanar`, `graphThreshold_le_seven_of_isOuterplanar`, `graphThreshold_le_five_of_isOuterplanar_c4Free`, `twoDeg_isChordal`, `twoDeg_treewidthLe_two`, `twoDeg_codegreeLe`, `exists_chordal_c4Free_graphThreshold_eq_three`, `exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq`, `exists_chordal_treewidthLe_two_graphThreshold_eq`, `codegreeLe_one_of_five_le_egirth`, `exists_c4Free_graphThreshold_eq`, `twoDeg_two_isOuterplanar`, `exists_outerplanar_c4Free_graphThreshold_eq_three`, `OuterK5.card_V`, `OuterK5.isOuterplanar_G`, `OuterK5.connected_G`, `OuterK5.degree_le_eight`, `OuterK5.not_graphBound_four_G`, `OuterK5.graphBound_five_G`, `OuterK5.graphThreshold_G`, `exists_outerplanar_graphThreshold_eq_five` |
| Theorem 49 | `OuterC4FreeK4` | `OuterC4FreeK4.card_V`, `OuterC4FreeK4.isOuterplanar_G`, `OuterC4FreeK4.codegreeLe_one_G`, `OuterC4FreeK4.connected_G`, `OuterC4FreeK4.degree_le_seven`, `OuterC4FreeK4.not_graphBound_three_G`, `OuterC4FreeK4.graphBound_four_G`, `OuterC4FreeK4.graphThreshold_G`, `exists_outerplanar_c4Free_graphThreshold_eq_four`, `exists_treewidthLe_two_c4Free_graphThreshold_eq_four` |
| Theorem 50 | `TwoCoreThreshold` | `exists_twoCore_peeling_list`, `exists_two_coloring_of_twoCore_eq_empty`, `twoCore_eq_empty_of_isAcyclic`, `graphBound_one_of_twoCore_eq_empty`, `graphBound_one_of_isAcyclic`, `bestOutRank_le_twoCoreDeg_add_one`, `exists_twoCore_extension`, `graphBound_of_twoCore_highDeg_bipartite_asym`, `graphThreshold_le_of_twoCore_highDeg_bipartite_asym`, `graphBound_of_twoCoreDeg_le`, `graphThreshold_le_of_twoCoreDeg_le`, `graphThreshold_le_of_twoCore_maxDeg_bipartite`, `graphBound_two_of_twoCoreDeg_le_three`, `graphThreshold_le_two_of_twoCoreDeg_le_three`, `graphBound_two_of_isPseudoforest`, `graphThreshold_le_two_of_isPseudoforest`, `card_edgeFinset_add_one_le_of_isAcyclic`, `sum_twoCoreDeg_sub_two_le`, `graphBound_one_of_feedbackEdgeLe_zero`, `graphThreshold_eq_one_of_feedbackEdgeLe_zero`, `isPseudoforest_of_feedbackEdgeLe_one`, `graphBound_of_feedbackEdgeLe_odd`, `graphThreshold_le_two_of_feedbackEdgeLe_three`, `graphThreshold_le_of_feedbackEdgeLe`, `exists_pseudoforest_graphThreshold_eq_two`, `exists_connected_twoCoreDeg_le_graphThreshold_eq`, `exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three` |
| Theorem 51 | `FeedbackEdgeThreshold` | `graphBound_of_card_deg_gt`, `graphThreshold_le_of_card_deg_gt`, `graphBound_of_card_edgeFinset_sq`, `two_mul_graphThreshold_sq_add_le_six_mul_edges`, `graphThreshold_sq_lt_three_mul_edges`, `graphThreshold_eq_one_of_card_edgeFinset_le_two`, `graphBound_two_of_card_edgeFinset_le_nine`, `graphThreshold_le_two_of_card_edgeFinset_le_nine`, `exists_connected_card_edgeFinset_le_graphThreshold_ge`, `graphBound_of_feedbackEdgeLe_poly`, `graphThreshold_le_of_feedbackEdgeLe_poly`, `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`, `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`, `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq`, `exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq`, `exists_connected_feedbackEdgeLe_graphThreshold_cube_ge`, `exists_connected_feedbackEdgeLe_super_sqrt` |
| Theorem 52 | `SmallFeedbackEdge` | `graphBound_of_twoCore_two_high_degree`, `graphThreshold_le_of_twoCore_two_high_degree`, `graphBound_of_feedbackEdgeLe_three_mul`, `graphThreshold_le_of_feedbackEdgeLe_div_three`, `graphThreshold_le_three_of_feedbackEdgeLe_six`, `graphBound_two_of_feedbackEdgeLe_five`, `graphThreshold_le_two_of_feedbackEdgeLe_five` |
| Theorem 53 | `FeedbackVertexSet` | `graphThreshold_eq_one_of_isAcyclic`, `graphBound_of_feedbackVertexSet`, `graphThreshold_le_of_feedbackVertexSet`, `graphThreshold_le_three_of_feedbackVertexSet_le_one`, `exists_feedbackVertexSet_one_graphThreshold_eq_three`, `exists_feedbackVertexSet_graphThreshold_ge` |
| Theorem 54 | `FeedbackVertexTight` | `exists_indep_transversal_of_isAcyclic_asym`, `graphBound_of_feedbackVertexSet_tight`, `graphThreshold_le_of_feedbackVertexSet_tight`, `graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`, `FvsLower.isAcyclic_induce_compl_S`, `FvsLower.connected_G`, `FvsLower.not_graphBound`, `FvsLower.graphThreshold_ge`, `FvsLower.graphThreshold_one`, `exists_connected_feedbackVertexSet_graphThreshold_ge_add_two`, `exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five`, `graphThreshold_vertexCover_add_two_le_fvsLower`, `graphThreshold_vertexCover_add_four_le_fvsLower` |
| Theorem 55 | `EdgeBipartization` | `GraphBound.induce`, `graphThreshold_induce_le`, `exists_bipartite_of_no_odd_cycle`, `odd_cycle_induce_isTwoConnected_and_ge_two`, `graphThreshold_eq_one_iff_bipartite`, `graphThreshold_eq_one_iff_colorable_two`, `graphThreshold_eq_one_iff_no_odd_cycle`, `oddCycleTransversalLe_of_edgeBipartizationLe`, `edgeBipartizationLe_zero_iff_graphThreshold_eq_one`, `oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`, `blockThresholdLe_one_iff_graphThreshold_eq_one`, `EdgeBip.G_connected`, `EdgeBip.G_degree_le`, `EdgeBip.G_edgeBipartizationLe_one`, `EdgeBip.G_oddCycleTransversalLe_one`, `EdgeBip.G_unique_odd_cycle`, `EdgeBip.G_blockThresholdLe_two`, `EdgeBip.G_not_graphBound`, `EdgeBip.G_threshold_eq`, `EdgeBipEven.G_card_even`, `EdgeBipEven.G_connected`, `EdgeBipEven.G_degree_le`, `EdgeBipEven.G_edgeBipartizationLe_one`, `EdgeBipEven.G_oddCycleTransversalLe_one`, `EdgeBipEven.G_unique_odd_cycle`, `EdgeBipEven.G_blockThresholdLe_two`, `EdgeBipEven.G_threshold_eq`, `exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq`, `exists_edgeBipartization_one_attains_degreeThreshold`, `exists_connected_even_edgeBipartization_one_blockThreshold_two_eq` |
| Theorem 56 | `DegreeExceedance` | `graphBound_of_highDeg_degInGt_add_card`, `graphThreshold_le_of_highDeg_degInGt_add_card`, `graphBound_of_card_deg_gt_add_highDeg`, `graphThreshold_le_of_card_deg_gt_add_highDeg`, `graphBound_of_card_deg_gt_le`, `graphThreshold_le_of_card_deg_gt_le`, `graphThreshold_eq_one_of_card_deg_gt_one_le_two`, `graphBound_two_of_card_deg_gt_two_le_three`, `graphThreshold_le_two_of_card_deg_gt_two_le_three`, `graphBound_of_card_edgeFinset_lt_sq`, `graphThreshold_le_of_card_edgeFinset_lt_sq`, `graphThreshold_sq_le_card_edgeFinset`, `graphThreshold_sq_le_card_edgeFinset_add_one`, `graphThreshold_mul_pred_le_card_edgeFinset`, `card_edgeFinset_completeTripartite_three`, `exists_connected_card_edgeFinset_le_two_mul_sq`, `DegExc.connected_G`, `DegExc.card_deg_gt`, `DegExc.card_deg_ge_two_mul`, `DegExc.not_graphBound_G`, `DegExc.graphThreshold_G_eq`, `exists_connected_card_deg_gt_two_mul_add_one` |
| Theorem 57 | `TreedepthThreshold`, `TreedepthSix` | `TreedepthLe.mono`, `TreedepthLe.of_le`, `treedepthLe_zero_iff`, `treedepthLe_one_iff`, `treedepthLe_completeGraph`, `graphBound_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_one`, `graphBound_two_of_treedepthLe_three`, `graphThreshold_le_two_of_treedepthLe_three`, `exists_treedepthLe_three_graphThreshold_eq_two`, `graphBound_three_of_treedepthLe_four`, `graphThreshold_le_three_of_treedepthLe_four`, `graphBound_five_of_treedepthLe_five`, `graphThreshold_le_five_of_treedepthLe_five`, `graphBound_nine_of_treedepthLe_six`, `graphThreshold_le_nine_of_treedepthLe_six`, `twoDeg_treedepthLe_seven`, `exists_treedepthLe_seven_graphThreshold_eq`, `exists_even_treedepthLe_seven_graphThreshold_eq`, `exists_treedepthLe_seven_attains_degreeThreshold` |
| Theorem 58 | `PathwidthThreshold` | `PathwidthLe.mono`, `PathwidthLe.of_le`, `pathwidthLe_zero_iff`, `pathwidthLe_completeGraph`, `isAcyclic_of_pathwidthLe_one`, `graphThreshold_eq_one_of_pathwidthLe_one`, `graphThreshold_eq_one_of_pathwidthLe_zero`, `graphBound_seven_of_pathwidthLe_two`, `graphThreshold_le_seven_of_pathwidthLe_two`, `exists_pathwidthLe_two_graphThreshold_eq_two`, `graphBound_sixteen_of_pathwidthLe_three`, `graphThreshold_le_sixteen_of_pathwidthLe_three`, `fvs1Graph_pathwidthLe_three`, `exists_pathwidthLe_three_graphThreshold_eq_three`, `twoDeg_pathwidthLe_five`, `exists_pathwidthLe_five_graphThreshold_eq`, `exists_even_pathwidthLe_five_graphThreshold_eq`, `exists_pathwidthLe_five_attains_degreeThreshold` |
| Theorem 59 | `FactorCriticalBound` | `exists_pm_of_ore_subset`, `locally3FC_of_minDeg_subset`, `locally3FC_unmatched_bijection`, `locally3FC_unmatched_deg_le`, `locally3FC_swap_unmatched_card_bound`, `exists_goodEdge_of_dirac`, `graphBound_of_locally3FC_prune`, `graphThreshold_le_of_locally3FC_prune` |
| Theorem 60 | `TrapObstruction`, `InterlockingTight` | `not_isKStable_of_interlocking_traps`, `not_graphBound_of_interlocking_traps`, `InterlockingTight.card_V`, `InterlockingTight.degree_eq`, `InterlockingTight.not_graphBound`, `InterlockingTight.graphThreshold_eq`, `exists_regular_card_six_mul_sub_eleven`, `exists_eight_regular_thirteen_threshold_five` |
| Theorem 61 | `InterlockingTrapMin` | `card_ge_of_interlocking_trap_obstruction`, `card_ge_of_interlocking_trap_obstruction_five` |
| Theorem 62 | `RelaxedTrapObstruction` | `not_isKStable_of_relaxed_interlocking_traps`, `not_graphBound_of_relaxed_interlocking_traps`, `not_graphBound_completeTripartite_three_five_five_four`, `graphThreshold_completeTripartite_three_five_five`, `graphThreshold_completeTripartite_three_five_six`, `graphThreshold_completeTripartite_three_eq`, `graphThreshold_completeTripartite_three_eq_all`, `graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`, `graphThreshold_completeTripartite_le_four_eq` |
| Theorem 63 | `CubicComplementBound` | `k3k3_forces_ge_ten`, `k3k3_forces_ge_nine`, `k3k3_forces_ge_six`, `graphBound_of_twoK_regular_order_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_order_add_four_le_seven`, `graphBound_of_twoK_regular_even_card_le_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven`, `graphBound_of_twoK_regular_order_add_four_le_six`, `graphThreshold_le_of_twoK_regular_order_add_four_le_six`, `graphBound_of_twoK_regular_even_card_le_add_four_le_six`, `graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_six`, `graphBound_of_twoK_regular_order_add_four_le_five`, `graphThreshold_le_of_twoK_regular_order_add_four_le_five`, `graphBound_of_twoK_regular_even_card_le_add_four_le_five`, `graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_five` |
| End statements | `Main` | `degreeBound_of_le`, `not_degreeBound`, `degreeThreshold_eq`, `stabilityThreshold_lt_degreeThreshold`, `graphThreshold_mono`, `graphThreshold_le_of_injective`, `graphThreshold_disjointUnion`, `graphThreshold_le_of_degree`, `graphThreshold_le_of_card`, `graphThreshold_tight` |

```lean
theorem Roommates.degreeThreshold_eq (Δ : ℕ) : degreeThreshold Δ = (Δ + 2) / 2

theorem Roommates.stabilityThreshold_lt_degreeThreshold {Δ : ℕ} (hΔ : 6 ≤ Δ) :
    stabilityThreshold (Δ + 1) < degreeThreshold Δ

theorem Roommates.stabilityThreshold_eq {N : ℕ} (hN : 1 ≤ N) :
    stabilityThreshold N = if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2
```

## 9. Minimum vertex count of Lemma O obstructions and search at `k = 4` (T3)

**Theorem 4 (minimum order for Lemma O).** Let `k ≥ 1`, let `G` be a finite simple graph with
maximum degree at most `2k`, and let `P` be a preference profile on `G` satisfying the hypotheses
(B1), (B2), (M), (S), (L) of Lemma O. Then `|V(G)| ≥ 6k − 3`. In particular, `T_k` (which has
`6k − 3` vertices) has the smallest possible vertex count among all graphs of maximum degree at
most `2k` admitting a party-and-pads obstruction of Lemma O.

*Proof.* Let `B = {b_0, b_1, b_2}` (`|B| = 3`) and let `M` be the set of pads (`m = |M|`). Since
no pad is in `B`, `|V(G)| ≥ 3 + m`.

1. By (B1) and `rank_{b_r}(b_{r+1}) ≥ 1`, each party agent satisfies
   `2k + 1 ≤ rank_{b_r}(b_r) = d(b_r) + 1`, so `d(b_r) ≥ 2k` (hence `d(b_r) = 2k`). By (B2),
   every neighbour of `b_r` outside `B` is in `M`, so `b_r` has at least `2k − 2` neighbours in
   `M`. Double-counting edges between `B` and `M` gives
   `∑_{x ∈ M} |N(x) ∩ B| = ∑_{r=0}^2 |N(b_r) ∩ M| ≥ 3(2k − 2) = 6k − 6`.
2. For each `x ∈ M`, define
   `S_out(x) = { y ∈ N(x) : y ≠ mate(x) ∧ rank_x(y) ≤ k }` and
   `S_in(x) = { y ∈ N(x) ∩ M : x ≠ mate(y) ∧ rank_y(x) ≤ k }`.
   By (S), `d(x) ≥ k`, so ranks `2, …, k` are all realized by neighbours of `x` distinct from
   `mate(x)` (which has rank 1 by (M)); hence `|S_out(x)| ≥ k − 1`. By (L), `y ∈ S_out(x)` implies
   `y ∈ M` and `rank_y(x) > k`. Therefore `x ∈ S_out(y)` if and only if `y ∈ S_in(x)` (for
   `x, y ∈ M`), so double-counting gives `∑_{x ∈ M} |S_in(x)| = ∑_{x ∈ M} |S_out(x)| ≥ m(k − 1)`.
3. For each `x ∈ M`, the four subsets `N(x) ∩ B`, `{mate(x)}`, `S_out(x)`, and `S_in(x)` of `N(x)`
   are pairwise disjoint: `{mate(x)}`, `S_out(x)`, and `S_in(x)` lie in `M` (disjoint from `B`),
   `mate(x)` is excluded from `S_out(x)` and `S_in(x)` (since `mate(mate(x)) = x`), and
   `S_out(x) ∩ S_in(x) = ∅` by (L). Since `d(x) ≤ 2k`,
   `|N(x) ∩ B| + 1 + |S_out(x)| + |S_in(x)| ≤ 2k`.
4. Summing over `x ∈ M` yields `(6k − 6) + m + 2m(k − 1) ≤ 2km`, so `6k − 6 ≤ m` and
   `|V(G)| ≥ 3 + m ≥ 6k − 3`. ∎

Lean: `RoommatesGraph/ObstructionMin.lean` (`Roommates.card_ge_of_party_obstruction`).

**Partial/negative findings for `k = 4`, `Δ ≤ 8`, `n < 21`:**

- **[COMPUTED]** At `k = 3`, `n = 9 < 15 = 6(3) − 3`, all four 6-regular witnesses
  (`tools/data/r9_witnesses.txt`, verified by `check_witness`) consist of a cyclic 3-party plus 3 mate
  pairs in which exactly 3 pad-to-party edges lie at rank `≤ 3` and 0 mutual non-mate pad–pad
  edges lie in both pads' top 3, violating (L).
- **[HAND]** At `k = 4`, `n = 11 = 2k + 3`, in any 8-regular graph with a triangle party `B`
  (`|B| = 3`) and 4 mate pairs covering `M = V \ B` (`|M| = 8`), each party vertex has 6
  neighbours in `M`, so `|E(B, M)| = 18` and `|E(M, M) \ mates| = (64 − 18)/2 − 4 = 19`. Since
  the 8 pads have `8 × 3 = 24` non-mate rank-`{2, 3, 4}` slots, at least `24 − 19 = 5` slots must
  either go to `B` or create mutual top-4 pad–pad pairs (in either case violating (L)).
- **[COMPUTED]** Fixed-shape LRAT proofs (reproduced and verified by `tools/certify_sec9_11.py`
  and `tools/certify_all.py` via `tools/lrat_check.c`): label the `11` vertices `0, …, 10` so
  that the complement `H = K_{11} − G` is a disjoint union of cycles on consecutive vertex blocks
  of lengths given by the cycle partition. At `k = 4`, fixing a cyclic party `(p_0, …, p_{L−1})`
  means enforcing `rank_{p_r}(p_{r+1}) = 1` and `rank_{p_r}(p_{r−1}) = 5` (indices mod `L`), and
  fixing a mate pair `(u, v)` means enforcing `rank_u(v) = rank_v(u) = 1`. All `8` probes below
  are UNSAT (LRAT-verified):
  - Six cyclic 3-party + 4-mate placements (one per 8-regular graph):
    `H = C_{11}`: party `(0, 3, 7)`, mates `{(1,4), (2,5), (6,9), (8,10)}`;
    `H = C_8+C_3`: party `(0, 2, 8)`, mates `{(1,3), (4,6), (5,9), (7,10)}`;
    `H = C_7+C_4`: party `(0, 2, 7)`, mates `{(1,3), (4,6), (5,9), (8,10)}`;
    `H = C_6+C_5`: party `(0, 2, 6)`, mates `{(1,3), (4,7), (5,9), (8,10)}`;
    `H = C_5+C_3+C_3`: party `(0, 5, 8)`, mates `{(1,3), (2,4), (6,9), (7,10)}`;
    `H = C_4+C_4+C_3`: party `(0, 4, 8)`, mates `{(1,3), (2,5), (6,9), (7,10)}`.
  - Two cyclic 5-party-only placements (no mates fixed):
    `H = C_5+C_6` (first block `0..4` is `C_5`, second `5..10` is `C_6`) and `H = C_5+C_3+C_3`
    (blocks `0..4`, `5..7`, `8..10`), both with fixed cyclic 5-party `(0, 2, 4, 1, 3)`.
  These proofs rule out only those explicit fixed placements, not arbitrary profiles.
- **[COMPUTED + LEAN]** Exact enumeration of edge-maximal `(n = 11, Δ ≤ 8)` graphs
  (`tools/enum_n11_max.py`, cross-checked on `c = 3..8` against `results3..8`: `1, 1, 3, 4, 10, 18`,
  and independently cross-checked by a second subdivided-multigraph + Weisfeiler–Lehman enumerator
  in `tools/certify_n11.py --verify-enum`): a graph `G` on 11 vertices is edge-maximal with
  `Δ(G) ≤ 8` iff its complement `H = K_{11} − G` is edge-minimal with `δ(H) ≥ 2` (equivalently,
  every vertex of `H` has degree `≥ 2` and `{ v : d_H(v) ≥ 3 }` is an independent set). There are
  exact `253` such graphs: `6` 8-regular (all connected, `m(G) = 44`), `245` connected non-regular
  (`38 ≤ m(G) ≤ 43`), and `2` disconnected (`K_{11} − K_{2,9} = K_9 ⊔ K_2`, `m(G) = 37`, and
  `K_{11} − F_5 = K_1 ⊔ (K_{10} − 5K_2)`, `m(G) = 40`, where `F_5` is the 5-triangle friendship
  graph), leaving `251` connected candidates. Both disconnected graphs satisfy `K ≤ 4` by **LEAN**
  (`graphThreshold_disjointUnion` + Corollary 4 on each component of order `≤ 10` and Theorem 1 on
  `K_1, K_2`; `K_{10} − 5K_2 = cocktailParty 5` also satisfies `K ≤ 4` by Theorem 10), and
  `K(K_9 ⊔ K_2) = 4` is also **LEAN** (`graphThreshold_disjointUnion` + `graphThreshold_top_eq` on
  `N = 9, 2`).
- **[COMPUTED + LEAN] Complete settlement of `(n = 11, Δ ≤ 8)` at `k = 4`:** *Every finite simple
  graph `G` on `|V(G)| ≤ 11` vertices with `Δ(G) ≤ 8` satisfies `K(G) ≤ 4`.* Thus the vertex-order
  bound `|V(G)| ≥ 2k + 3` of Corollary 4 (sharp at `k = 3` for all four 6-regular 9-vertex graphs)
  is **strictly exceeded** for `Δ ≤ 2k` at `k = 4`: the minimum order of a graph with `Δ(G) ≤ 8`
  and `K(G) = 5` is **`f(4) = 13`** (lower bound `13` **COMPUTED** via `tools/data/results_n12_nonreg.jsonl.gz`; matching upper bound `13` proved in Lean in Section 58, improving Section 21's `15`).
  *Proof chain:*
  1. For `|V(G)| ≤ 10`, `K(G) ≤ 4` by **LEAN** (Theorem 1 for `|V| ≤ 6`, Corollary 4 for
     `7 ≤ |V| ≤ 10`).
  2. For `|V(G)| = 11`, `G` embeds into one of the `253` edge-maximal `(n = 11, Δ ≤ 8)` graphs
     (verified by two independent enumerators); by **LEAN** Theorem 3 (`graphThreshold_mono` +
     `graphThreshold_le_of_injective`), it suffices to prove `K(G*) ≤ 4` for each of the `253`
     edge-maximal graphs.
  3. The `2` disconnected edge-maximal graphs satisfy `K ≤ 4` by **LEAN** (above).
  4. For each of the `251` connected edge-maximal graphs `G*`, by **LEAN** Theorem 9(2)
     (`Roommates.no_isKStable_imp_exists_uncovered_max_good`), any profile with no `4`-stable
     matching admits a maximal mutual-top-`4` matching `μ_0` whose unmatched set `U` has odd size
     `|U| ∈ {3, 5, 7, 9, 11}`, admits a perfect matching on `V \ U`, and admits no matching in
     `G*[U]` covering all non-isolated degree-`8` vertices of `G*[U]`. By **LEAN** automorphism
     invariance (`Roommates.GraphBound.of_equiv`), it suffices to refute one representative per
     `Aut(G*)`-orbit (every permutation in `Aut(G*)` is explicitly verified to preserve `G*`).
     For `|U| ≥ 5`, each orbit is encoded as a single `U`-cube asserting existence of a perfect
     matching of `G*[V \ U]` inside `M_4(p)` and no edge of `G*[U]` inside `M_4(p)`. For `|U| = 3`,
     the shipped `tools/certify_n11.py --verify-enum --jobs 4` adaptively uses collapsed degree-`8`
     triangle `TRI3` cubes backed by **LEAN** Theorem 9(3)
     (`Roommates.no_isKStable_card_unmatched_eq_three`: `U` is a degree-`8` triangle forming a
     cyclic `3`-party with no cross-`M_4` edge to `V \ U`) alongside `M4` matching-orbit cubes.
     Every one of the `18,359` cubes (`9,052` `U`-cubes, `2,049` `TRI3`-cubes, `7,258` `M4`-cubes)
     returned `UNSAT` in CaDiCaL (`--lrat --no-binary`) and passed the independent C verifier
     `lrat_check` (`1,185,296,837` verified LRAT clause additions total, `5,971.7 s` = `99.5 min`
     wall time on `2` concurrent jobs, `5,971.33 s` summed per-graph `elapsed_s`; `K_{11} − C_{11}`
     in `195.80 s` across `51 U + 5 TRI3 + 0 M4` cubes and `29,792,474` adds; all `6` 8-regular
     graphs in `308` cubes and `69,958,128` adds). Full normalized 12-key per-graph log produced
     directly by the shipped `tools/certify_n11.py` is in `tools/data/results_n11.jsonl.gz`.
     In a supervisor run of 2026-11-30 with the public tools at `fac02bf`, 18,906 LRAT proofs
     covered the 18,359 cubes; `lrat_check` and `cake_lpr` (commit `033aad5`) accepted each proof
     (`0` rejected, `exit=0`; because the earlier `fac02bf` certifier split timed-out cubes on
     wall-clock seconds, the proof count exceeded `18,359`, whereas the cube counts are fixed; the
     updated general certifier uses a deterministic conflict limit `cadical -c` so the cube count,
     split-cube count, and proof count are all fixed across runs).
- **[SEARCH (no conclusion)]** Earlier unconstrained CaDiCaL on `K_{11} − C_{11}` at `k = 4` timed
  out (`UNKNOWN` after 6000 s; superseded by the certified LRAT proof above).
  Simulated-annealing local search (local harness `gls.c`, not in this repository) on 8-regular
  graphs on `13, 15, 17, 19` vertices found no 0-cost profile (best counts `18–31` at
  `n = 13, 15, 17`, `51` and `764` on warm-start `n = 15, 19`). These searches prove nothing;
  Section 21 below proves `f(4) ≤ 15` (`8`-regular `15`-vertex witness in Lean) and Section 58 proves the tight upper bound `f(4) ≤ 13` (`8`-regular `13`-vertex witness `InterlockingTight.G 4` in Lean); combined
  with the `12`-vertex `Δ ≤ 8` computation (`tools/data/results_n12_nonreg.jsonl.gz`, **COMPUTED**, `f(4) ≥ 13`), this settles **`f(4) = 13`** (Theorem 19 below rules out `K_{4,4,4}` on `12` vertices
  by proving `K(K_{4,4,4}) = 4`).

## 10. Vertex-cover bound: `τ(G) ≤ 3` implies `K(G) ≤ 2` (T5)

Let `τ(G)` denote the minimum size of a vertex cover of `G` (a set `S ⊆ V(G)` meeting every edge,
so `I = V(G) \ S` is an independent set).

**Lemma (size-2 cover with degree-at-most-3 independent set).** Let `G = (V, E)` be a finite simple
graph with a preference profile, and let `V = B ⊔ S' ⊔ I'` be a partition such that:
(i) `I'` is an independent set and `d_G(u) ≤ 3` for every `u ∈ I'`;
(ii) `|S'| ≤ 2`;
(iii) `μ_0` is an acceptable matching supported on `B` (mapping `B` to `B` and fixing `V \ B`)
such that `rank_x(μ_0(x)) ≤ 2` for every `x ∈ B` (either matched at rank `≤ 2`, or single with
`d_G(x) ≤ 1`).
Then there exists a `2`-stable matching `μ` of `G` that agrees with `μ_0` on `B`.

*Proof.* Every `x ∈ B` has `rank_x(μ_0(x)) ≤ 2`, so no edge incident to `B` can `2`-block any
extension `μ` of `μ_0` (as `rank_x(y) + 2 ≥ 3 > 2`). It suffices to avoid `2`-blocking edges
inside `S' ∪ I'`.

- If `S' = ∅`, `μ_0` itself is `2`-stable (as `I'` is independent).
- If `S' = {b}`, match `b` to its best neighbour in `I'` (if any). Then `b` prefers its partner
  to all neighbours in `I'`, and `I'` has no edges.
- If `S' = {b, c}` (`b ≠ c`):
  1. Let `μ'` be a `1`-stable matching of the bipartite subgraph `G[S', I']` under `G`'s ranks.
     Explicitly: let `w_b` (resp. `w_c`) be the best neighbour of `b` (resp. `c`) in `I'` if one
     exists. If `w_b` and `w_c` are not the same vertex, match each of `b, c` to its best neighbour
     in `I'`. If `w_b = w_c = w`, match `w` to whichever of `b, c` it prefers, and match the other
     to its best neighbour in `I' \ {w}` (if any).
  2. Extend `μ_0` by `μ'` to a matching `μ_1`. No edge between `S'` and `I'` even `1`-blocks `μ_1`.
     If `{b, c}` does not `2`-block `μ_1` (or is not an edge), then `μ_1` is `2`-stable.
  3. Otherwise `{b, c} ∈ E` `2`-blocks `μ_1`, so `rank_b(c) + 2 ≤ rank_b(μ_1(b))` and
     `rank_c(b) + 2 ≤ rank_c(μ_1(c))`. Extend `μ_0` by `{b, c}` to a matching `ν` (leaving `I'`
     unmatched). If `ν` is `2`-stable, we are done.
  4. Otherwise some edge `{x, w}` (`x ∈ {b, c}`, `w ∈ I'`) `2`-blocks `ν`. Let `y` be the other
     vertex of `{b, c}`. Since `w` is unmatched in `ν` and `d_G(w) ≤ 3`, `rank_w(w) ≤ 4`, so
     `rank_w(x) + 2 ≤ rank_w(w) ≤ 4` gives `rank_w(x) ≤ 2` and `rank_w(x) + 1 < rank_w(w)`.
     Also `rank_x(w) + 2 ≤ rank_x(y) < rank_x(μ_1(x)) = rank_x(μ'(x))`, which forces `μ'(x) ≠ w`
     and `rank_x(w) + 1 ≤ rank_x(μ'(x))`. If `w` were unmatched in `μ'`, then `{x, w}` would
     `1`-block `μ'` in `G[S', I']`, contradicting `1`-stability of `μ'`. Thus `w` is matched in
     `μ'` to a vertex of `S'` other than `x`, hence `w = μ'(y)`.
  5. Extend `μ_0` by `{x, w}` and `{y, v}` (where `v` is `y`'s best neighbour in `I' \ {w}`, if
     any) to a matching `σ`. Check every edge inside `S' ∪ I'`:
     - `{x, y}`: `rank_x(w) < rank_x(y)`, so `x` prefers `w` to `y`.
     - `{y, w}`: `rank_w(x) ≤ 2`, so `w` cannot `2`-block.
     - `{x, z}` (`z ∈ I' \ {w}`): if `rank_x(z) < rank_x(w)`, then `rank_x(z) < rank_x(μ_1(x))`,
       so by `1`-stability of `μ'` in `G[S', I']`, `z` must be matched to `y` in `μ'`, forcing
       `z = μ'(y) = w`, contradiction. Thus `rank_x(w) < rank_x(z)`.
     - `{y, z}` (`z ∈ I' \ {w}`): by choice of `v`, `rank_y(σ(y)) ≤ rank_y(z)`.
     - Edges inside `I'`: none (`I'` is independent).
     Hence `σ` is `2`-stable. ∎

**Theorem 5 (vertex cover at most 3).** If a finite simple graph `G` has a vertex cover `S` of
size `|S| ≤ 3`, then every preference profile on `G` admits a `2`-stable matching (that is,
`K(G) ≤ 2`).

*Proof.* Let `I = V \ S`. Every `u ∈ I` has `N(u) ⊆ S`, so `d_G(u) ≤ |S| ≤ 3`. If `|S| ≤ 2`, apply
the Lemma with `B = ∅`. Now assume `S = {a, b, c}` with `a, b, c` distinct.

- **Case 0:** Some `x ∈ S` has `d_G(x) ≤ 1`. Then `rank_x(x) ≤ 2`; apply the Lemma with `B = {x}`,
  `μ_0 = id`, `S' = S \ {x}`, `I' = I`.
- **Case 1:** Some edge `{x, y} ∈ E` is *good*, meaning `rank_x(y) ≤ 2` and `rank_y(x) ≤ 2`. Since
  `S` is a vertex cover, at least one of `x, y` lies in `S`, so `|S \ {x, y}| ≤ 2`. Apply the Lemma
  with `B = {x, y}`, `μ_0` swapping `x` and `y`, `S' = S \ {x, y}`, `I' = I \ {x, y}`.
- **Case 2:** Every `x ∈ S` has `d_G(x) ≥ 2` and no edge of `G` is good.
  *Claim:* No `u ∈ I` lies in the top 2 of two distinct vertices `x, y ∈ S`.
  *Proof:* Otherwise `rank_x(u) ≤ 2` and `rank_y(u) ≤ 2`. Since `d_G(u) ≤ 3`, `rank_u(x)` and
  `rank_u(y)` are distinct elements of `{1, 2, 3}`, so at least one is `≤ 2`, giving a good edge.
  - **Subcase 2.1:** Every `x ∈ S` has a neighbour `u_x ∈ I` with `rank_x(u_x) ≤ 2`. By the Claim,
    `u_a, u_b, u_c` are pairwise distinct. Matching `{a, u_a}, {b, u_b}, {c, u_c}` gives every
    vertex of `S` rank `≤ 2`. Since every edge of `G` meets `S`, this matching is `2`-stable.
  - **Subcase 2.2:** Some vertex of `S` (say `a`) has no neighbour in `I` among its top 2 choices.
    Since `d_G(a) ≥ 2` and `a` has at most 2 neighbours in `S`, `a`'s top 2 neighbours are `b` and
    `c` (`rank_a(b) ≤ 2`, `rank_a(c) ≤ 2`). Because no edge is good, neither `b` nor `c` has `a`
    in its top 2, and at most one of `b, c` has the other in its top 2. Without loss of generality
    `b` does not have `c` in its top 2. Then both top-2 neighbours `u_1, u_2` of `b` lie in `I`,
    and `c` (having `d_G(c) ≥ 2` and `a` outside its top 2) has at least one top-2 neighbour
    `u_c ∈ I`. By the Claim, `u_c ∉ {u_1, u_2}`.

    Define `eff(w) = rank_a(w)` if `{a, w} ∈ E` and `eff(w) = d_G(a) + 1` otherwise, and label
    `{u_1, u_2} = {p, q}` so that `eff(q) ≤ eff(p)` (if `p ∈ N(a)` then `q ∈ N(a)` and
    `rank_a(q) < rank_a(p)`). Let `u_a` be `a`'s best neighbour in `I \ {p, u_c}` if one exists,
    and set `μ = {{b, p}, {c, u_c}}` together with `{a, u_a}` if `u_a` exists.

    Since `rank_b(p) ≤ 2` and `rank_c(u_c) ≤ 2`, no edge incident to `b` or `c` can `2`-block `μ`.
    Every remaining edge is `{a, w}` with `w ∈ I`. Suppose `{a, w}` `2`-blocks `μ`; then
    `rank_a(w) + 2 ≤ rank_a(μ(a)) ≤ d_G(a) + 1`.
    - `w ∉ I \ {p, u_c}`, since `μ(a)` is `a`'s best neighbour in `I \ {p, u_c}` (so
      `rank_a(μ(a)) ≤ rank_a(w)`).
    - `w ≠ p`, since `p ∈ N(a)` implies `q ∈ N(a) ∩ (I \ {p, u_c})` with
      `rank_a(μ(a)) ≤ rank_a(q) < rank_a(p)`.
    - Hence `w = u_c`. Let `r = rank_a(u_c) + 1`. Then `1 ≤ r ≤ d_G(a)`, so `a` has a neighbour
      `v` with `rank_a(v) = r`, satisfying `rank_a(u_c) < rank_a(v) < rank_a(μ(a))`. Since
      `rank_a(b), rank_a(c) ≤ 2 < rank_a(u_c) < r`, we have `v ∉ {b, c, u_c}`, so `v ∈ I \ {u_c}`.
      Because `rank_a(v) < rank_a(μ(a))` (whether `μ(a) = u_a` or `μ(a) = a`), `v ∉ I \ {p, u_c}`,
      forcing `v = p`. Then `p ∈ N(a)`, so `q ∈ N(a) ∩ (I \ {p, u_c})` has
      `rank_a(q) < rank_a(p) < rank_a(μ(a))`, contradicting the choice of `μ(a)`. Hence `μ` is
      `2`-stable. ∎

**Sharpness and `n ≤ 8` data [COMPUTED (`mono_indep.py`) + LEAN]:** Theorem 5 is sharp because
`K_5` (**LEAN** `Roommates.stabilityThreshold_five`, also **COMPUTED** in
`tools/data/results5.jsonl.gz`; known Fanelli–Moscardelli 2025) and
`K_{1,3,3}` (**COMPUTED** + **LEAN** upper bound) have `τ = 4` and `K = 3`. Across all
`12,111` connected graphs on `3 ≤ n ≤ 8` vertices (verified independently by `mono_indep.py`):
- `τ = 1`: 6 graphs (`K = 1`: 6, `K = 2`: 0, `K = 3`: 0).
- `τ = 2`: 71 graphs (`K = 1`: 37, `K = 2`: 34, `K = 3`: 0).
- `τ = 3`: 793 graphs (`K = 1`: 127, `K = 2`: 666, `K = 3`: 0).
- `τ = 4`: 4,867 graphs (`K = 1`: 82, `K = 2`: 4,232, `K = 3`: 553).
- `τ = 5`: 5,967 graphs (`K = 1`: 0, `K = 2`: 3,173, `K = 3`: 2,794).
- `τ = 6`: 406 graphs (`K = 1`: 0, `K = 2`: 24, `K = 3`: 382).
- `τ = 7`: 1 graph (`K_8`: `K = 3`).

Lean: `RoommatesGraph/VertexCover.lean` (`Roommates.graphBound_two_of_vertexCover_le_three`,
`Roommates.graphThreshold_le_two_of_vertexCover_le_three`).

## 11. Complete multipartite graphs (T4)

Let `K_{a_1, …, a_r}` denote the complete `r`-partite graph with parts of sizes `a_1, …, a_r ≥ 1`,
and `K_{t,t,t}` the balanced complete tripartite graph (`3t` vertices, `2t`-regular).

**Theorem 6 (complete multipartite graphs with vertex cover at most 3).** If `r ≥ 3`, every
`a_i ≥ 1`, and for some `i_0` we have `∑_{i ≠ i_0} a_i ≤ 3`, then `K(K_{a_1, …, a_r}) = 2`. In
particular, for every `m ≥ 1`,
`K(K_{1,1,m}) = K(K_{1,2,m}) = K(K_{1,1,1,m}) = 2`.

*Proof.* The union of all parts except part `i_0` is a vertex cover of size `≤ 3`, so Theorem 5
gives `K ≤ 2`. Picking one vertex from each of three distinct parts gives a triangle `K_3` as a
subgraph, and `K(K_3) = K(T_1) = 2`, so Theorem 3 (monotonicity) gives `K ≥ 2`. ∎

**Theorem 7 (balanced complete tripartite graphs).** For every `t ≥ 3`,
`t ≤ K(K_{t,t,t}) ≤ t + 1`.

*Proof.*
- *Upper bound:* `K_{t,t,t}` is `2t`-regular, so Theorem 1 gives `K(K_{t,t,t}) ≤ ⌈(2t + 1)/2⌉ = t + 1`.
- *Lower bound:* We apply Lemma O with `k = t − 1 ≥ 2`. Label the vertices of `K_{t,t,t}` as
  `(c, j)` with `c ∈ Z_3` and `0 ≤ j < t`. Take the party `b_c = (c, 0)` (`c ∈ Z_3`).
  - **Odd `t = 2m + 1` (`m ≥ 1`):** Let all remaining `6m` vertices `(c, j)` (`1 ≤ j ≤ 2m`) be
    pads. Pair them into `3m` mate pairs across parts:
    - `(0, j)` with `(1, j)` for `1 ≤ j ≤ m`;
    - `(1, m + j)` with `(2, m + j)` for `1 ≤ j ≤ m`;
    - `(2, j)` with `(0, m + j)` for `1 ≤ j ≤ m`.
    Orient every non-mate pad–pad edge cyclically `c → c + 1`. Each pad in part `c` has `2m`
    pad neighbours in part `c + 1`, at most one of which is its mate, so it has at least
    `2m − 1 = t − 2 = k − 1` out-neighbours in part `c + 1`. Each pad puts its mate at rank 1,
    its `k − 1` chosen out-neighbours (all in part `c + 1`) at ranks `2, …, k`, and all remaining
    neighbours (including all pads in part `c + 2` and the two party neighbours) at ranks `> k`.
    Each party agent `b_c` has degree `2t = 2k + 2 ≥ 2k`, and puts `b_{c+1}` at rank 1 and
    `b_{c+2}` at rank `k + 1`. Every condition of Lemma O holds, so no `(t − 1)`-stable matching
    exists.
  - **Even `t = 2m` (`m ≥ 2`):** Consider the subgraph `H ≤ K_{t,t,t}` obtained by isolating the
    single vertex `(0, 2m − 1)` (deleting all its incident edges). Take all remaining `6m − 4`
    non-party vertices as pads: `(0, j)` (`1 ≤ j ≤ 2m − 2`) and `(c, j)` (`c ∈ {1, 2}`,
    `1 ≤ j ≤ 2m − 1`). Pair them into `3m − 2` mate pairs across parts:
    - `(0, j)` with `(1, j)` for `1 ≤ j ≤ m − 1`;
    - `(0, m − 1 + j)` with `(2, j)` for `1 ≤ j ≤ m − 1`;
    - `(1, m − 1 + j)` with `(2, m − 1 + j)` for `1 ≤ j ≤ m`.
    Orient every non-mate pad–pad edge of `H` cyclically `c → c + 1`, EXCEPT reverse the `m − 1`
    edges `{(1, j), (2, j)}` (`1 ≤ j ≤ m − 1`) to `(2, j) → (1, j)`. Every pad has at least
    `2m − 2 = t − 2 = k − 1` out-neighbours:
    - each pad in part 0 has `2m − 1` pad neighbours in part 1, at most one its mate (`≥ 2m − 2`);
    - `(1, j)` (`1 ≤ j ≤ m − 1`, mate in part 0) has `2m − 1` pad neighbours in part 2, minus the
      single reversed edge to `(2, j)` (`= 2m − 2`);
    - `(1, m − 1 + j)` (`1 ≤ j ≤ m`, mate in part 2) has `2m − 2` non-mate pad neighbours in
      part 2, none reversed (`= 2m − 2`);
    - `(2, j)` (`1 ≤ j ≤ m − 1`, mate in part 0) has `2m − 3` non-mate pad neighbours in part 0
      plus the reversed edge to `(1, j)` (`= 2m − 2`);
    - `(2, m − 1 + j)` (`1 ≤ j ≤ m`, mate in part 1) has all `2m − 2` pads of part 0 (`= 2m − 2`).
    No undirected edge is oriented both ways, so choosing `k − 1` out-neighbours for ranks `2, …, k`
    of each pad satisfies (L). Since `(0, 2m − 1)` is isolated in `H`, every neighbour of a party
    agent in `H` is a party agent or a pad, so (B2) holds. Each party agent has degree `2t` or
    `2t − 1 ≥ 2k`, and each pad has degree `2t` or `2t − 1 = 2k + 1 > k`. By Lemma O, `H` has no
    `(t − 1)`-stable matching; by Theorem 3 (monotonicity), `K(K_{t,t,t}) ≥ K(H) ≥ t`. ∎

Lean: `RoommatesGraph/Multipartite.lean` (`Roommates.graphThreshold_completeMultipartite_eq_two`,
`Roommates.graphThreshold_completeTripartite_le`, `Roommates.graphThreshold_completeTripartite_ge`).

**Additional computed complete multipartite values (witnesses in `tools/data/sec11_witnesses.txt`; LRAT proofs reproduced and verified by `tools/certify_sec9_11.py` and `tools/certify_all.py`):**
- **[LEAN]** `K(K_{1,1,m}) = K(K_{1,2,m}) = K(K_{1,1,1,m}) = 2` for all `m ≥ 1` (Theorem 6).
- **[COMPUTED + LEAN]** `K(K_{1,3,3}) = K(K_{2,2,3}) = 3` (`k = 2` witnesses verified by
  `check_witness` in `tools/data/sec11_witnesses.txt`; `K ≤ 3` is **LEAN** by Corollary 4).
- **[COMPUTED]** `K(K_{1,3,5}) = K(K_{2,2,5}) = K(K_{2,3,4}) = 3` (`k = 2` witnesses verified by
  `check_witness` in `tools/data/sec11_witnesses.txt`; `k = 3` upper bounds verified by plain-CNF
  CaDiCaL LRAT + `./lrat_check`).
- **[COMPUTED]** `K(K_{1,1,1,1,5}) = K(K_{1,3,6}) = K(K_{2,2,6}) = 3` (`k = 2` witnesses verified
  by `check_witness` in `tools/data/sec11_witnesses.txt`; `k = 3` upper bounds verified by CaDiCaL
  LRAT + `./lrat_check` with twin-part symmetry breaking enforcing `rank_0(u) < rank_0(v)` for
  `u < v` in the last independent part `P_r`, namely `{4..8}` for `K_{1,1,1,1,5}` and `{4..9}`
  for `K_{1,3,6}` and `K_{2,2,6}`). *Soundness of symmetry breaking:* in a complete multipartite
  graph `G`, all vertices of `P_r` are pairwise non-adjacent and share the exact same
  neighbourhood `V(G) \ P_r`, so every permutation `π ∈ Sym(P_r)` fixing `V(G) \ P_r` pointwise
  is a graph automorphism of `G`. Since `0 ∉ P_r`, every vertex of `P_r` is a neighbour of `0`;
  given any profile `P` on `G` with no `3`-stable matching, relabelling `P` by the unique
  `π ∈ Sym(P_r)` that sorts `0`'s preference ranks on `P_r` into increasing index order preserves
  `G` and the absence of a `3`-stable matching. Hence adding these ordering clauses loses no
  counterexample.
- **[COMPUTED + LEAN]** `K(K_{2,2,2,3}) = 4` (`k = 3` witness verified by `check_witness` in
  `tools/data/sec11_witnesses.txt`; `K ≤ 4` is **LEAN** by Theorem 1 for `Δ = 7`).
- **[LEAN]** `K(K_{4,4,4}) = 4` and more generally `K(K_{t,t,t}) = t` for every even `t ≥ 2`
  (Theorem 19, `RoommatesGraph/EvenMultipartite.lean`: `graphThreshold_completeTripartite_four`,
  `graphThreshold_completeTripartite_eq_even`, closing the earlier `K(K_{4,4,4}) ∈ {4, 5}` gap).

## 12. At most two high-degree vertices and `K(G) ≤ 2` structure (W6b)

**Theorem 8 (at most two high-degree vertices) [LEAN + HAND].** Let `k ≥ 1`, and let `G` be a
finite simple graph having a vertex subset `S` of size `|S| ≤ 2` such that every vertex
`u ∈ V(G) \ S` satisfies `d_G(u) ≤ 2k − 1`. Then every preference profile on `G` admits a
`k`-stable matching (that is, `K(G) ≤ k`).

*Proof.* Let `p` be a profile on `G`. Call a matching `μ_0` *good* if it fixes every vertex of
`S` and satisfies `rank_x(μ_0(x)) ≤ k` for every matched vertex `x`. Pick a good matching `μ_0`
maximizing the number of matched vertices, and let `U = { u ∈ V \ S : μ_0(u) = u }`.

- By maximality of `μ_0`, no edge `{u, v}` with `u, v ∈ U` satisfies both `rank_u(v) ≤ k` and
  `rank_v(u) ≤ k`.
- For **any** acceptable matching `μ` agreeing with `μ_0` on every `μ_0`-matched vertex `x`:
  1. No edge incident to a `μ_0`-matched vertex `x` can `k`-block `μ` (since `rank_x(μ(x)) ≤ k`).
  2. No edge `{u, v}` with both `u, v ∈ U` can `k`-block `μ`: since `u, v ∉ S`,
     `rank_u(μ(u)) ≤ d_G(u) + 1 ≤ 2k` and `rank_v(μ(v)) ≤ 2k`, so `k`-blocking would force
     `rank_u(v) ≤ k` and `rank_v(u) ≤ k`, impossible.
- Thus it suffices to extend `μ_0` inside `S ∪ U` so no edge meeting `S` `k`-blocks:
  - If `S = ∅`, `μ_0` is `k`-stable.
  - If `S = {a}`, match `a` to its best neighbour in `U` (if any).
  - If `S = {a, b}` (`a ≠ b`), form a `1`-stable matching `μ_1` of the bipartite subgraph between
    `{a, b}` and `U` extending `μ_0`. If `{a, b}` does not `k`-block `μ_1`, we are done. Otherwise
    set `ν = μ_0 ∪ {{a, b}}`. If `ν` is not `k`-stable, some edge `{x, w}` (`x ∈ {a, b}`, `w ∈ U`)
    `k`-blocks `ν`; let `y` be the other vertex of `{a, b}`. Then `rank_w(x) + k ≤ d_G(w) + 1 ≤ 2k`
    gives `rank_w(x) ≤ k`, and `rank_x(w) + k ≤ rank_x(y) < rank_x(μ_1(x))` forces `μ_1(w) = y`
    by `1`-stability of `μ_1`. Extending `μ_0` by `{x, w}` and `{y, v}` (`v` = best neighbour of
    `y` in `U \ {w}`, if any) yields a `k`-stable matching `σ` by the same edge check as Step 5 of
    the Lemma in Section 10. ∎

Lean: `RoommatesGraph/TwoHighDeg.lean` (`Roommates.graphBound_of_two_high_degree`,
`Roommates.graphThreshold_le_of_two_high_degree`).

**Sharpness:** Theorem 8 generalizes Theorem 1 (`|S| = 0`) to `|S| ≤ 2`, and is sharp at `|S| = 3`:
- At `k = 1`, `K_3` has `3` vertices of degree `2` and `K(K_3) = 2` (**LEAN**).
- At `k = 2`, the `9`-vertex graph with triangle `{0, 1, 2}` of degree `6`, six vertices `{3,…,8}`
  of degree `3` (edges `0-{3,4,5,6}`, `1-{3,4,7,8}`, `2-{5,6,7,8}`, plus matching
  `3-5, 4-7, 6-8`) has `K ≥ 3` (**COMPUTED**, `tools/data/sharp_twohighdeg_k2.wit`, 294 matchings
  verified by `./check_witness`). Across all `12,111` connected graphs on `n ≤ 8`, `0` graphs with
  `≤ 3` vertices of degree `≥ 4` have `K = 3`, so `n = 9` is the minimum order for sharpness at
  `k = 2`. This also refutes the natural relaxation of Theorem 5 (`τ(G) ≤ 3`) to
  `|{v : d_G(v) ≥ 4}| ≤ 3`, demonstrating that patterns holding for all `n ≤ 8` can fail at `n = 9`.

**Historical candidate conjectures for `K(G) ≤ 2`:** Screening all `12,111` certified graphs on
`n ≤ 8` together with exploratory `n = 9..11` probes originally motivated two natural candidate
theorems:
1. *Conjecture A (`2`-degenerate graphs) — **DISPROVED IN LEAN (Theorem 37, Section 35)**:*
   Conjectured that every `2`-degenerate graph (hence every outerplanar, series-parallel, or
   treewidth-`≤ 2` graph) has `K(G) ≤ 2`. Historical `n ≤ 8` screening found `0` counterexamples on
   `n ≤ 8` (**COMPUTED**, `mono_indep.py`) and quick UNSAT probes on `9`-, `10`-, `11`-vertex
   maximal `2`-trees (**SEARCH**), while `3`-degenerate failed on `57` graphs on `n = 7` starting
   at `13` edges (`5` with `13`, `37` with `14`, `15` with `15`, of which `27` are minimal) and
   `1,889` total on `n ≤ 8` (**COMPUTED**, `mono_indep.py`). **Refutation**: Theorem 37
   (`TwoDegenerateUnbounded.lean`, Section 35) proves `K(G)` is unbounded and attains
   `degreeThreshold Δ = ⌈(Δ + 1)/2⌉` for every `Δ ≥ 0` already on connected `2`-degenerate,
   treewidth-`≤ 2`, `3`-colorable graphs.
2. *Conjecture B (feedback vertex number `≤ 1`) — **DISPROVED IN LEAN (Theorem 53, Section 51)**:*
   Conjectured that every graph with feedback vertex number `≤ 1` (deleting one vertex leaves a
   forest) has `K(G) ≤ 2`. Historical `n ≤ 8` screening found `0` counterexamples on `n ≤ 8`
   (**COMPUTED**, `mono_indep.py`) and quick UNSAT probes on `W_8` (`n = 9`) and `K_1 + T_9`
   (`n = 10`) (**SEARCH**), while `fvs = 2` failed on `110` graphs on `n ≤ 8` and odd-cycle
   transversal `oct = 1` failed on `35` graphs on `n ≤ 8` starting at `n = 7` (**COMPUTED**,
   `mono_indep.py`). **Refutation**: Theorem 53 (`FeedbackVertexSet.lean`, Section 51) proves
   `max { K(G) : fvs(G) ≤ 1 } = 3`, attained on an explicit connected `21`-vertex graph
   (`fvs1Graph`).

## 13. Factor-critical extension, cocktail party graphs, and independent high-degree sets

The maximal mutual-top-`k` matching method extends cleanly to three further general theorems for all
`k ≥ 1`, all formalized in `RoommatesGraph/MaxDegBound.lean`.

Let `M_k(p)` denote the set of *mutual-top-`k`* (or *good*) edges `{u, v} ∈ E(G)` satisfying both
`rank_u(v) ≤ k` and `rank_v(u) ≤ k`. A matching `μ_0` is *maximal good* if every edge of `μ_0` lies
in `M_k(p)` and no edge of `M_k(p)` has both endpoints unmatched by `μ_0`. Every strict profile on
a finite graph admits a maximal good matching `μ_0` (`Roommates.exists_max_good_matching`).

**Theorem 9 (factor-critical extension and `|U| = 3` structure) [LEAN + HAND].** Let `k ≥ 1`, let
`G = (V, E)` be a finite simple graph with `Δ(G) ≤ 2k`, and let `p` be a strict profile on `G`.

1. *(Extension lemma)* Let `μ_0` be a maximal good matching for `p` with unmatched set
   `U = { x ∈ V : μ_0(x) = x }`. Suppose `ν` is an acceptable matching supported on `U` such that
   every `ν`-unmatched vertex `u ∈ U` of degree `2k` is isolated in `G[U]`. Then `μ_0 ∪ ν` is
   `k`-stable.
2. *(Cube-and-conquer soundness)* Consequently, if `p` admits **no** `k`-stable matching, then
   there exists a maximal good matching `μ_0` whose unmatched set `U` satisfies `|U| ≥ 3` and
   admits no matching `ν` in `G[U]` covering all non-isolated degree-`2k` vertices of `G[U]`.
3. *(Exact `|U| = 3` structure)* If `|U| = 3` in (2), then `U = {a, b, c}` is a triangle of
   degree-`2k` vertices in `G`, no edge between `U` and `V \ U` lies in `M_k(p)`, and after
   reordering `(a, b, c)` the triangle forms a cyclic `3`-party:
   - `rank_a(b) = 1`, `rank_b(c) = 1`, `rank_c(a) = 1`, and
   - `rank_a(c) = k + 1`, `rank_b(a) = k + 1`, `rank_c(b) = k + 1`.

*Proof.*
- *(1)* Let `μ = μ_0 ∪ ν`, and suppose `{i, j} ∈ E(G)` `k`-blocks `μ`. Neither `i` nor `j` can be
  matched by `μ_0`, since any `μ_0`-matched vertex `x` has `rank_x(μ(x)) = rank_x(μ_0(x)) ≤ k`,
  making `rank_x(y) + k ≤ rank_x(μ(x))` impossible (`rank_x(y) ≥ 1`). Thus `i, j ∈ U`. Both `i`
  and `j` are non-isolated in `G[U]`, so by hypothesis any `ν`-unmatched endpoint of `{i, j}` has
  degree `≤ 2k − 1`, hence `rank_x(x) = d_G(x) + 1 ≤ 2k`. Any `ν`-matched endpoint `x` has
  `rank_x(ν(x)) ≤ d_G(x) ≤ 2k`. Therefore both `rank_i(μ(i)) ≤ 2k` and `rank_j(μ(j)) ≤ 2k`, so
  `k`-blocking forces `rank_i(j) ≤ k` and `rank_j(i) ≤ k`, contradicting maximality of `μ_0`.
- *(2)* Take any maximal good matching `μ_0`. By (1), no covering matching `ν` exists in `G[U]`.
  If `|U| ≤ 2`, then either `U` has no edge (all vertices of `G[U]` are isolated, covered by
  `ν = id`) or `U = {a, b}` is an edge (covered by `ν = {{a, b}}`), contradiction.
- *(3)* When `U = {a, b, c}`, first suppose some pair (say `{a, b}`) is not an edge of `G`. If
  neither `{a, c}` nor `{b, c}` is an edge, all vertices of `U` are isolated in `G[U]` and
  `ν = id` covers them. If only one (say `{a, c}`) is an edge, `ν = {{a, c}}` leaves `b` isolated
  in `G[U]`. If both `{a, c}` and `{b, c}` are edges, let `x ∈ {a, b}` be the neighbour preferred
  by `c` (so `rank_c(x) < rank_c(y)` for the other vertex `y ∈ {a, b}`). Matching `ν = {{c, x}}`
  leaves no `k`-blocking edge inside `U`: `{a, b}` is not an edge, `{c, x}` is matched, and
  `{c, y}` cannot `k`-block because `rank_c(x) < rank_c(y)`. Hence `μ_0 ∪ ν` is `k`-stable,
  contradiction. Thus `G[U]` is a triangle. If any `u ∈ U` had `d_G(u) < 2k`, matching the other
  two vertices of `U` covers all degree-`2k` vertices of `U`, contradicting (1). Thus every vertex
  of `U` has degree `2k`. Next, `μ_0 ∪ {{b, c}}` is not `k`-stable, so either `{a, b}` or `{a, c}`
  `k`-blocks it; since `a` is unmatched (`rank_a(a) = 2k + 1`), the `k`-blocking edge `{a, x}`
  satisfies `rank_a(x) ≤ k + 1` and `rank_x(a) + k ≤ rank_x(y) ≤ 2k`, forcing `rank_x(a) ≤ k` and
  `rank_a(x) = k + 1` (as `rank_a(x) ≤ k` would place `{a, x}` in `M_k(p)`, contradicting
  maximality of `μ_0`). Applying the same argument to `μ_0 ∪ {{a, c}}` and `μ_0 ∪ {{a, b}}` gives
  a directed `3`-cycle on `{a, b, c}` where every backward rank is `k + 1` and every forward rank
  is `≤ k`. If any forward rank (say `rank_a(b)`) were `≥ 2`, then in `μ_0 ∪ {{a, c}}` we would
  have `rank_a(c) = k + 1 < rank_a(b) + k`, so `{a, b}` could not `k`-block, nor could `{b, c}`
  (since `rank_c(b) = k + 1` and `rank_c(a) = 1 < k + 1`), contradicting instability of
  `μ_0 ∪ {{a, c}}`. Thus all three forward ranks equal `1` and all three backward ranks equal
  `k + 1`. Finally, suppose some cross edge `{u, v} ∈ M_k(p)` connects `u ∈ U` to `v ∈ V \ U`,
  and let `w = μ_0(v) ∈ V \ U`. Let `U \ {u} = {x, y}` ordered so `rank_x(y) = 1`, `rank_y(x) = k + 1`,
  and `rank_y(u) = 1`. Consider the matching `μ' = (μ_0 \ {{v, w}}) ∪ {{u, v}, {x, y}}`: every
  vertex except `w` and `y` is matched at rank `≤ k`, so only `{w, y}` could `k`-block `μ'`,
  which would require `rank_y(w) + k ≤ rank_y(x) = k + 1`, hence `rank_y(w) = 1 = rank_y(u)`,
  contradicting strictness of `p` (`w ≠ u`). Hence no edge between `U` and `V \ U` lies in
  `M_k(p)`. ∎

Lean: `RoommatesGraph/MaxDegBound.lean` (`Roommates.exists_max_good_matching`,
`Roommates.isKStable_union_of_covers_highDeg`, `Roommates.no_isKStable_imp_exists_uncovered_max_good`,
`Roommates.no_isKStable_card_unmatched_eq_three`).

**Theorem 10 (even-order dense graphs and the cocktail party family) [LEAN + HAND].** Let `k ≥ 1`
and let `G` be a finite simple graph on an even number of vertices `|V(G)|` such that
`|V(G)| − 2 ≤ d_G(v) ≤ 2k` for every `v ∈ V(G)`. Then `K(G) ≤ k`. In particular, for every
`k ≥ 1`, the unique `2k`-regular graph on `2k + 2` vertices — the cocktail party graph
`K_{2k+2} − M` (`cocktailParty (k + 1)`) — satisfies `K(K_{2k+2} − M) ≤ k`.

*Proof.* Take a maximal good matching `μ_0` with unmatched set `U`. Since `|V(G)|` is even and
`V(G) \ U` is partitioned into `μ_0`-pairs, `|U| = 2m` is even. Every vertex `u ∈ U` misses at
most one vertex of `V(G) \ {u}`, hence at most one vertex of `U \ {u}`. We construct an acceptable
matching `ν` of `G[U]` covering every non-isolated vertex of `G[U]` by cases on `m`:
- If `m = 0` (`U = ∅`), take `ν = id`.
- If `m = 1` (`|U| = 2`, `U = {a, b}`): if `{a, b} ∈ E(G)`, match `{a, b}`; otherwise take
  `ν = id` (both vertices are isolated in `G[U]`).
- For all `m ≥ 2` (`|U| = 2m ≥ 4`), we prove by induction on `m` that `G[U]` admits a perfect
  matching:
  - *Base `m = 2` (`|U| = 4`):* pick any `a ∈ U`. Since `a` has at most one non-neighbour in
    `U \ {a}`, it has at least two neighbours `b, c ∈ U`; let `d` be the fourth vertex of `U`. If
    `{c, d} ∈ E(G)`, take `{{a, b}, {c, d}}`. Otherwise `{c, d} ∉ E(G)`; then `c` and `d` are each
    other's unique non-neighbour in `U`, so `{a, d} ∈ E(G)` and `{b, c} ∈ E(G)`, giving the
    perfect matching `{{a, d}, {b, c}}`.
  - *Step `m ≥ 3`:* pick any `a ∈ U`. Since `|U \ {a}| = 2m − 1 ≥ 5 > 1`, `a` has a neighbour
    `v ∈ U`. In `U' = U \ {a, v}` (`|U'| = 2(m − 1) ≥ 4`), every vertex still has at most one
    non-neighbour, so by the induction hypothesis `G[U']` admits a perfect matching `ν'`; adding
    `{a, v}` gives a perfect matching of `G[U]`.
In every case `ν` covers every non-isolated vertex of `G[U]`, so `μ_0 ∪ ν` is `k`-stable by
Theorem 9(1). ∎

Lean: `RoommatesGraph/MaxDegBound.lean` (`Roommates.graphBound_of_even_minDegree_sub_two`,
`Roommates.graphThreshold_le_of_even_minDegree_sub_two`, `Roommates.cocktailParty_degree`,
`Roommates.graphBound_cocktailParty`, `Roommates.graphThreshold_cocktailParty_le`).

**Theorem 11 (independent high-degree set) [LEAN + HAND].** Let `k ≥ 1`, and let `G = (V, E)` be a
finite simple graph in which the high-degree set `H = { v ∈ V : d_G(v) ≥ 2k }` is an independent
set (equivalently, every edge of `G` has at least one endpoint of degree `≤ 2k − 1`, with no degree
bound on vertices of `H`). Then `K(G) ≤ k`.

*Proof.* Let `p` be a strict profile on `G`, and let `μ_0` be a maximal good matching of `G` with
unmatched set `U = { x ∈ V : μ_0(x) = x }`. Let `B` be the bipartite spanning subgraph of `G` whose
edges are all edges of `G[U]` with one endpoint in `H ∩ U` and the other in `U \ H`. Restrict `p`
to a strict profile `p_B` on `B` preserving each vertex's relative order on its `B`-neighbours. By
Gale–Shapley (`Roommates.graphBound_one_of_bipartite`), `B` admits a `1`-stable matching `ν` for
`p_B`. Set `μ = μ_0 ∪ ν`. Suppose `{i, j} ∈ E(G)` `k`-blocks `μ`:
- Neither `i` nor `j` can be `μ_0`-matched (rank `≤ k`), so `i, j ∈ U`.
- Not both `i, j` lie in `H` (since `H` is independent).
- If one lies in `H` and the other in `U \ H`, then `{i, j} ∈ E(B)` strictly improves both `i` and
  `j` in `p`, hence strictly improves both in `p_B`, contradicting `1`-stability of `ν` in `B`.
- If neither lies in `H`, then `d_G(i), d_G(j) ≤ 2k − 1`, so `rank_i(μ(i)), rank_j(μ(j)) ≤ 2k`,
  forcing `rank_i(j) ≤ k` and `rank_j(i) ≤ k`, contradicting maximality of `μ_0`.
Hence `μ` is `k`-stable. ∎

Lean: `RoommatesGraph/MaxDegBound.lean` (`Roommates.graphBound_of_highDeg_indep`,
`Roommates.graphThreshold_le_of_highDeg_indep`).

*Sharpness:* Theorem 11 generalizes Theorem 1 (`H = ∅`) and allows arbitrarily many vertices of
arbitrarily high degree as long as they are pairwise non-adjacent. It is sharp as soon as `H`
contains a triangle (failing with `|H| = 3` forming a `K_3` at `k = 1` via `K_3` [**LEAN**] and
at `k = 2` via the `9`-vertex sharpness witness of Section 12 [**COMPUTED**]). Across all `12,111`
connected graphs on `n ≤ 8`, Theorem 11 covers `219` `K = 2` graphs on `n = 7` and `1,084` on
`n = 8` (including `3` graphs on `n = 8` with `|H| ≥ 3` not covered by Theorem 8).

## 14. Structure of `|U| = 3` obstructions and even-order `|U| ≥ 4` (Theorems 12–14)

In the regime `Δ(G) ≤ 2k`, Theorem 9(3) establishes that whenever a maximal mutual-top-`k` matching
`μ_0` leaves `|U| = 3`, the unmatched set `U` is a triangle of degree-`2k` vertices forming a cyclic
`3`-party with no cross-`M_k` edge to the matched pad `P = V(G) \ U`. The next three theorems
quantify how `U` interacts with `P` and derive an exact counting bound linking `|V(G)|`, the
pad-to-party top-`k` arcs, and non-mate mutual-top-`k` edges inside `P`.

Let `P = { v ∈ V(G) : μ_0(v) ≠ v }` be the matched pad, let
`R = { (v, u) ∈ P × U : {v, u} ∈ E(G) ∧ rank_v(u) ≤ k }` be the set of pad-to-party top-`k` arcs,
and let
`Q = { (v, x) ∈ P × P : {v, x} ∈ E(G) ∧ x ≠ μ_0(v) ∧ rank_v(x) ≤ k ∧ rank_x(v) ≤ k }` be the set
of ordered non-mate mutual-top-`k` pairs inside `P`.

**Theorem 12 (pad-to-party mate constraint and uniqueness for `|U| = 3`) [LEAN + HAND].** Let
`k ≥ 1`, let `G = (V, E)` have `Δ(G) ≤ 2k`, and let `p` be a strict profile on `G` with no
`k`-stable matching. Let `μ_0` be a maximal good matching whose unmatched set `U` has `|U| = 3`.
For every `v ∈ P` (with mate `w = μ_0(v)`) and every `u ∈ U`:
1. If `{v, u} ∈ E(G)` and `rank_v(u) ≤ k`, then `{u, w} ∈ E(G)`, `d_G(w) = 2k`, `rank_w(u) = k + 1`,
   and `rank_u(w) + k ≤ rank_u(v)` (in particular `rank_u(w) ≤ k` and `k + 2 ≤ rank_u(v)`).
2. Every `v ∈ P` ranks at most one `u ∈ U` in its top `k` (hence `|R| ≤ |P|`).
3. Furthermore `|R| ≤ 3(k − 1)`.

*Proof.*
(1) By Theorem 9(3), orient `U = {a, b, c}` with `a = u` so that `rank_a(b) = rank_b(c) = rank_c(a) = 1`,
`rank_a(c) = rank_b(a) = rank_c(b) = k + 1`, `d_G(a) = d_G(b) = d_G(c) = 2k`, and no cross-edge
between `U` and `P` lies in `M_k(p)`. Form the acceptable matching
`μ' = (μ_0 \ {{v, w}}) ∪ {{a, v}, {b, c}}` (leaving only `w` unmatched). Since `p` has no
`k`-stable matching, `μ'` has a `k`-blocking edge `{s, t}`.
- Every vertex outside `{a, c, w}` is matched in `μ'` to a neighbour of rank `≤ k` (`rank_v(a) ≤ k`,
  `rank_b(c) = 1 ≤ k`, and every other `z ∈ P` keeps its `μ_0`-mate of rank `≤ k`), so it cannot
  improve by `k`. Hence `s, t ∈ {a, c, w}`.
- `{a, c}` cannot `k`-block `μ'`: since `rank_a(c) = k + 1` and `rank_a(v) ≤ d_G(a) = 2k`, we have
  `rank_a(c) + k = 2k + 1 > rank_a(v)`.
- `{c, w}` cannot `k`-block `μ'`: since `rank_c(b) = k + 1` and `rank_c(a) = 1`, strictness forces
  `rank_c(w) ≥ 2` (as `w ≠ a`), so `rank_c(w) + k ≥ k + 2 > rank_c(b)`.
Therefore `{s, t} = {a, w}`. Thus `{a, w} ∈ E(G)`, `rank_a(w) + k ≤ rank_a(v) ≤ 2k` (giving
`rank_a(w) ≤ k`), and `rank_w(a) + k ≤ rank_w(w) = d_G(w) + 1 ≤ 2k + 1` (giving `rank_w(a) ≤ k + 1`).
Because `{a, w}` is a cross-edge between `U` and `P`, it cannot lie in `M_k(p)`, so `rank_w(a) ≥ k + 1`.
Hence `rank_w(a) = k + 1` and `d_G(w) = 2k`. Finally, `rank_a(w) ≠ 1 = rank_a(b)` (as `w ≠ b`)
implies `rank_a(w) ≥ 2`, so `rank_a(v) ≥ k + 2`.

(2) Suppose `v ∈ P` ranks two distinct `u_1, u_2 ∈ U` in its top `k`. By (1), `w = μ_0(v)` satisfies
`rank_w(u_1) = k + 1` and `rank_w(u_2) = k + 1`, contradicting strictness of `w`'s ranking. Thus
each `v ∈ P` appears as the first coordinate of at most one `(v, u) ∈ R`, so `|R| ≤ |P|`.

(3) Fix `u ∈ U`. For each `(v, u) ∈ R`, part (1) gives `rank_u(μ_0(v)) ∈ {2, …, k}` (excluding
rank `1`, which is held by `u`'s cyclic successor in `U`). Since `μ_0` is injective on `P` and `u`'s
ranking is strict, at most `k − 1` vertices `v ∈ P` satisfy `(v, u) ∈ R`. Summing over the `3`
vertices `u ∈ U` gives `|R| ≤ 3(k − 1)`. ∎

Lean: `RoommatesGraph/Tri3Bound.lean` (`Roommates.no_isKStable_card_unmatched_eq_three_pad_to_party`,
`Roommates.no_isKStable_card_unmatched_eq_three_pad_unique_party`,
`Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched`,
`Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul`).

**Theorem 13 (master order-edge-count bound for `|U| = 3` and critical-order collision) [LEAN + HAND].**
Under the hypotheses of Theorem 12 (`Δ(G) ≤ 2k`, no `k`-stable matching, `|U| = 3`), with `R` and
`Q` defined as above:
1. `6k − 3 ≤ |V(G)| + 2|R| + |Q|`.
2. In particular, if `R = ∅` and `Q = ∅`, then `|V(G)| ≥ 6k − 3` (matching `Tight.G k` sharply
   without assuming the party-pad axioms of `Obstruction.lean`).
3. At the critical order `|V(G)| = 2k + 3`, every `|U| = 3` counterexample satisfies
   `4k − 6 ≤ 2|R| + |Q|`. Moreover, if `k ≥ 4` and `Q = ∅` (i.e. `M_k(p) = μ_0`), there exists a
   mate pair `{v, μ_0(v)} ⊆ P` whose endpoints rank two distinct party vertices `u_1 ≠ u_2 ∈ U` in
   their top `k`.

*Proof.*
(1) Each `u ∈ U` has degree `2k` (Theorem 9(3)), `2` neighbours in `U`, and hence `2k − 2`
neighbours in `P`. Thus the number of edges between `P` and `U` is `3(2k − 2) = 6k − 6`. Partition
these edges into `R = { (v, u) ∈ P × U : {v, u} ∈ E(G) ∧ rank_v(u) ≤ k }` and
`A = { (v, u) ∈ P × U : {v, u} ∈ E(G) ∧ rank_v(u) ≥ k + 1 }`, so `|A| + |R| = 6k − 6`. For each
`v ∈ P`, partition `N_G(v)` into its top-`k` set `T_v = { y ∈ N_G(v) : rank_v(y) ≤ k }` and its
bottom set `B_v = { y ∈ N_G(v) : rank_v(y) ≥ k + 1 }`. Because `d_G(v) ≤ 2k`, we have
`|B_v| ≤ |T_v|` for every `v ∈ P` (`|B_v| = 0 ≤ |T_v|` if `d_G(v) ≤ k`, and
`|B_v| = d_G(v) − k ≤ k = |T_v|` if `k < d_G(v) ≤ 2k`). Now let
`N = { (v, x) ∈ P × P : {v, x} ∈ E(G) ∧ x ≠ μ_0(v) ∧ rank_v(x) ≤ k ∧ rank_x(v) ≥ k + 1 }`.
- Every `(v, u) ∈ A` contributes `u ∈ B_v ∩ U`, and every `(x, v) ∈ N` contributes `x ∈ B_v ∩ P`
  (disjoint from `B_v ∩ U`). Summing over `v ∈ P` gives `|A| + |N| ≤ ∑_{v ∈ P} |B_v|`.
- On the other hand, for each `v ∈ P`, `T_v` is the disjoint union of `{μ_0(v)}`,
  `{ u ∈ U : (v, u) ∈ R }`, `{ x ∈ P : (v, x) ∈ Q }`, and `{ x ∈ P : (v, x) ∈ N }`. Summing over
  `v ∈ P` gives `∑_{v ∈ P} |T_v| = |P| + |R| + |Q| + |N|`.
Combining `|A| + |N| ≤ ∑_{v ∈ P} |B_v| ≤ ∑_{v ∈ P} |T_v| = |P| + |R| + |Q| + |N|` and cancelling
`|N|` yields `|A| ≤ |P| + |R| + |Q|`. Substituting `|A| = 6k − 6 − |R|` and `|P| = |V(G)| − 3`
gives `6k − 3 ≤ |V(G)| + 2|R| + |Q|`.

(2) Immediate from (1) with `|R| = |Q| = 0`.

(3) Substituting `|V(G)| = 2k + 3` into (1) gives `4k − 6 ≤ 2|R| + |Q|`. If `Q = ∅` and `k ≥ 4`,
then `|R| ≥ 2k − 3 > k = |P| / 2`, where `P` is partitioned into `k` mate pairs `{v, μ_0(v)}`.
Since each `v ∈ P` lies in at most one pair of `R` (Theorem 12(2)), the set of vertices
`S = { v ∈ P : ∃ u ∈ U, (v, u) ∈ R }` has `|S| = |R| > k`, so by pigeonhole some mate pair
`{v, w}` satisfies both `v ∈ S` and `w ∈ S`. Let `(v, u_1), (w, u_2) ∈ R`. If `u_1 = u_2`, then
Theorem 12(1) applied to `(v, u_1)` forces `rank_w(u_1) = k + 1`, contradicting `(w, u_1) ∈ R`
(`rank_w(u_1) ≤ k`). Hence `u_1 ≠ u_2`. ∎

Lean: `RoommatesGraph/Tri3Bound.lean` (`Roommates.no_isKStable_card_unmatched_eq_three_master_bound`,
`Roommates.card_ge_six_mul_sub_three_of_card_unmatched_eq_three`,
`Roommates.pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three`,
`Roommates.exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three`).

**Theorem 14 (even-order `|U| ≥ 4`) [LEAN + HAND].** Let `k ≥ 1`, let `G = (V, E)` be an
even-order graph (`2 ∣ |V(G)|`) with `Δ(G) ≤ 2k`, and let `p` be a strict profile on `G` with no
`k`-stable matching. Then every maximal good matching `μ_0` leaves an unmatched set `U` of even
size `|U| ≥ 4`.

*Proof.* The matched set `P = V \ U` is partitioned into `μ_0`-pairs, so `|P|` is even and hence
`|U| = |V| − |P|` is even. If `|U| = 0`, then `μ_0` is a perfect good matching, hence `k`-stable.
If `|U| = 2`, say `U = {a, b}`, take `ν` to match `{a, b}` if `{a, b} ∈ E(G)` and `ν = id`
otherwise; then `ν` covers every non-isolated vertex of `G[U]`, so `μ_0 ∪ ν` is `k`-stable by
Theorem 9(1), contradiction. Thus `|U| ≥ 4` and `2 ∣ |U|`. ∎

Lean: `RoommatesGraph/Tri3Bound.lean` (`Roommates.no_isKStable_even_card_unmatched_ge_four`).

## 15. Even-order dense bound `|V| − 3 ≤ d_G(v) ≤ 2k` and near-perfect shielding (Theorems 15–16)

Theorem 10 established `K(G) ≤ k` for even-order graphs with `|V(G)| − 2 ≤ d_G(v) ≤ 2k` (covering
`K_{2k+2} − M`, where each vertex misses at most `1` other vertex). Allowing each vertex to miss
up to `2` other vertices (that is, `|V(G)| − 3 ≤ d_G(v) ≤ 2k`, covering `K_{2k+2}` minus any
spanning subgraph `H` with `1 ≤ d_H(v) ≤ 2` for every vertex, such as `K_{2k+2} − C_{2k+2}` or any
`2`-factor complement) breaks the naive perfect-matching induction at `|U| = 4` (since `U` can induce
`K_{1,3}`, which has no perfect matching), yet the bound `K(G) ≤ k` still holds for every `k ≥ 1`
and is sharp in both hypotheses.

**Theorem 15 (even-order `|V| − 3` dense bound and sharpness) [LEAN + HAND].**
1. *(Perfect matching for `|S| ≥ 6`)* Let `G = (V, E)` be a finite simple graph with
   `|V| − 3 ≤ d_G(v)` for every `v ∈ V`, and let `S ⊆ V` have even cardinality `|S| ≥ 6`. Then
   `G[S]` admits a perfect matching.
2. *(Even-order threshold bound)* For every `k ≥ 1` and every even-order finite simple graph `G`
   satisfying `|V(G)| − 3 ≤ d_G(v) ≤ 2k` for all `v ∈ V(G)`, we have `K(G) ≤ k`. In particular,
   every graph on `2k + 2` vertices with `2k − 1 ≤ d_G(v) ≤ 2k` (such as `K_{2k+2} − C_{2k+2}` or
   any `2`-factor complement on `2k + 2` vertices) satisfies `K(G) ≤ k`.
3. *(Sharpness in both hypotheses)*
   - The minimum-degree bound `|V| − 3` cannot be relaxed to `|V| − 4`: the even-order `6`-vertex
     graph `K_3 ⊔ K_3` (`twoTrianglesGraph`) has `d_G(v) = 2 = 6 − 4 = 2 · 1` for every vertex
     yet satisfies `K(K_3 ⊔ K_3) ≥ 2 > 1` (**LEAN**).
   - The even-order hypothesis cannot be dropped: `K_3` (`k = 1`, `|V| = 3`, `d = 2`), `K_5`
     (`k = 2`, `|V| = 5`, `d = 4`), and `K_7 − C_7` (`k = 2`, `|V| = 7`, `d = 4 = 7 − 3`) all
     satisfy `|V| − 3 ≤ d_G(v) ≤ 2k` with `K(G) = k + 1` (`K_3, K_5` **LEAN**, `K_7 − C_7`
     **COMPUTED**).

*Proof.*
(1) Every vertex `u ∈ S` misses at most `2` vertices in `V \ {u}`, hence at most `2` vertices in
`S \ {u}`. We first show that on any `4`-vertex set `T` with at most `2` non-neighbours per vertex,
either `G[T]` has a perfect matching or `T` contains an independent triple (`3` pairwise
non-adjacent vertices): label `T = {a, b, c, d}`; if `{a, b}` and `{c, d}` are edges, or `{a, c}`
and `{b, d}`, or `{a, d}` and `{b, c}`, we have a perfect matching; otherwise at least one edge
from each of the three pairings is missing, and checking all `8` combinations yields either a
vertex with `3` non-neighbours in `T` (contradiction) or an independent triple in `T`. Now prove
(1) by induction on `m ≥ 3` where `|S| = 2m`.
- *Base `m = 3` (`|S| = 6`):* If `S` contains an independent triple `{x, y, z}`, then each of
  `x, y, z` has already used both of its allowed non-neighbours inside `{x, y, z}`, so every
  vertex of `{x, y, z}` is adjacent to all `3` vertices of `S \ {x, y, z}`, yielding a perfect
  matching pairing `{x, y, z}` bijectively with `S \ {x, y, z}`. If `S` contains no independent
  triple, pick any edge `{a, b}` in `S` (any `a ∈ S` misses at most `2` of the `5` vertices in
  `S \ {a}`): on the `4`-vertex set `S \ {a, b}`, the dichotomy gives a perfect matching (no
  independent triple exists), which together with `{a, b}` is a perfect matching of `G[S]`.
- *Step `m ≥ 4` (`|S| = 2m ≥ 8`):* Pick any `a ∈ S` and any neighbour `v ∈ S` of `a` (possible as
  `|S \ {a}| ≥ 7 > 2`). Then `S' = S \ {a, v}` has size `2(m − 1) ≥ 6`, so by induction `G[S']`
  has a perfect matching, which extends by `{a, v}` to a perfect matching of `G[S]`.

(2) Let `p` be a strict profile on `G` and suppose for contradiction `p` has no `k`-stable
matching. Take a maximal good matching `μ_0` with unmatched set `U`. By Theorem 14, `|U|` is even
and `|U| ≥ 4`.
- If `|U| ≥ 6`, part (1) gives a perfect matching `ν` of `G[U]`, so `μ_0 ∪ ν` is `k`-stable by
  Theorem 9(1), contradiction.
- If `|U| = 4`, the `4`-vertex dichotomy either gives a perfect matching `ν` of `G[U]` (again
  making `μ_0 ∪ ν` `k`-stable by Theorem 9(1)) or partitions `U = {x, y, z, w}` with `{x, y, z}`
  an independent set in `G`. If `w` has no neighbour in `{x, y, z}`, then `U` is independent in
  `G` and `μ_0` itself is `k`-stable by Theorem 9(1). Otherwise, let `t ∈ {x, y, z}` be `w`'s
  most-preferred neighbour in `{x, y, z}`, and set `μ = μ_0 ∪ {{w, t}}`. No `μ_0`-matched vertex
  can lie in a `k`-blocking pair, so any `k`-blocking edge must lie in `G[U]`; since `{x, y, z}`
  is independent, the edge must be `{w, q}` for some `q ∈ {x, y, z} \ {t}`, which cannot `k`-block
  because `rank_w(t) < rank_w(q)`. Thus `μ` is `k`-stable, contradiction.

(3) On `K_3 ⊔ K_3` (`Fin 6`, `d_G(v) = 2 = 6 − 4`), placing the cyclic `3`-agent profile on each
triangle forces every acceptable matching to leave at least one vertex of `{0, 1, 2}` unmatched,
producing a `1`-blocking edge inside `{0, 1, 2}` in all cases. ∎

Lean: `RoommatesGraph/DenseBound.lean` (`Roommates.exists_pm_of_minDeg_sub_three`,
`Roommates.graphBound_of_even_minDeg_sub_three`,
`Roommates.graphThreshold_le_of_even_minDeg_sub_three`,
`Roommates.graphThreshold_le_of_order_twoK_add_two`,
`Roommates.not_graphBound_twoTrianglesGraph_one`,
`Roommates.two_le_graphThreshold_twoTrianglesGraph`).

**Theorem 16 (near-perfect shielding and forced blocker) [LEAN + HAND].** Let `k ≥ 1`, let `G`
have `Δ(G) ≤ 2k`, let `p` be a strict profile on `G`, and let `μ_0` be a maximal good matching
with unmatched set `U`.
1. *(Near-perfect shielding)* Suppose `u ∈ U` and `ν` is an acceptable matching supported on
   `U \ {u}` covering every vertex of `U \ {u}` such that for every `v ∈ U \ {u}` adjacent to `u`
   with `rank_u(v) = k + 1` and `rank_v(u) ≤ k`, we have `rank_v(ν(v)) < rank_v(u) + k`. Then
   `μ_0 ∪ ν` is `k`-stable.
2. *(Forced blocker)* Consequently, if `p` admits no `k`-stable matching and `G[U \ {u}]` admits
   a perfect matching, then `d_G(u) = 2k`, there is a unique `v ∈ U \ {u}` with `{u, v} ∈ E(G)`,
   `rank_u(v) = k + 1`, and `rank_v(u) ≤ k`, and for every `w ∈ U \ {u, v}` adjacent to `v` with
   `rank_v(w) < rank_v(u) + k`, the subgraph `G[U \ {u, v, w}]` admits no perfect matching.

*Proof.*
(1) Any `k`-blocking edge `{i, j}` of `μ = μ_0 ∪ ν` must have `i, j ∈ U` (since `μ_0`-matched
vertices have rank `≤ k`). If neither `i` nor `j` equals `u`, both are `ν`-matched at rank `≤ 2k`,
forcing `rank_i(j) ≤ k` and `rank_j(i) ≤ k`, contradicting maximality of `μ_0`. Otherwise one
endpoint is `u` (unmatched, `rank_u(u) = d_G(u) + 1 ≤ 2k + 1`) and the other is `v ∈ U \ {u}`
(`ν`-matched, `rank_v(ν(v)) ≤ 2k`). Blocking forces `rank_v(u) ≤ k`, hence `rank_u(v) ≥ k + 1`
(by maximality of `μ_0`) and `rank_u(v) ≤ k + 1` (from `rank_u(v) + k ≤ 2k + 1`), so
`rank_u(v) = k + 1`; the shielding inequality then contradicts `rank_v(u) + k ≤ rank_v(ν(v))`.

(2) Since `μ_0 ∪ ν` is not `k`-stable for the given perfect matching `ν` of `G[U \ {u}]`, part (1)
forces at least one `v ∈ U \ {u}` with `{u, v} ∈ E(G)`, `rank_u(v) = k + 1`, and `rank_v(u) ≤ k`
(unique by strictness of `u`'s ranking), and the blocking edge `{u, v'}` of `μ_0 ∪ ν` forces
`2k + 1 = (k + 1) + k ≤ rank_u(u) = d_G(u) + 1 ≤ 2k + 1`, so `d_G(u) = 2k`. Finally, if some
`w ∈ U \ {u, v}` adjacent to `v` with `rank_v(w) < rank_v(u) + k` allowed a perfect matching `ν'`
of `G[U \ {u, v, w}]`, then `ν_1 = ν' ∪ {{v, w}}` would be a perfect matching of `G[U \ {u}]`
satisfying the shielding condition of (1) at the unique `v`, making `μ_0 ∪ ν_1` `k`-stable,
contradiction. ∎

Lean: `RoommatesGraph/DenseBound.lean` (`Roommates.isKStable_union_nearPerfect`,
`Roommates.no_stable_nearPerfect_blocker`).

## 16. `|U| = 3` `Q`-edge propagation and odd-order dense unmatched-set bounds (Theorems 17–18)

**Theorem 17 (`|U| = 3` `Q`-edge propagation for arbitrary `Q`) [LEAN + HAND].** Let `k ≥ 1`,
`Δ(G) ≤ 2k`, `p` a counterexample profile with no `k`-stable matching, and `μ_0` a maximal good
matching whose unmatched set `U = {a, b, c}` has size `3`. Let `v, x ∈ P = V \ U` belong to
disjoint mate pairs (`x ≠ v` and `x ≠ μ_0(v)`), and suppose `(μ_0(v), x) ∈ Q` (an ordered
non-mate mutual-top-`k` pair in `P × P`, i.e., `G.Adj (μ_0(v)) x` with `rank_{μ_0(v)}(x) ≤ k` and
`rank_x(μ_0(v)) ≤ k`) and `(μ_0(x), u) ∈ R` (i.e. `u ∈ U`, `G.Adj (μ_0(x)) u`,
`rank_{μ_0(x)}(u) ≤ k`). Then:
1. *(Pad-to-party constraint along `Q`)* `G.Adj u v`, `d_G(v) = 2k`, `rank_v(u) = k + 1`,
   `rank_u(v) + k ≤ rank_u(μ_0(x))`, `rank_u(v) ≤ k`, and `k + 2 ≤ rank_u(μ_0(x))`.
2. *(Same-party forcing)* If in addition `(μ_0(v), u_1) ∈ R` (`u_1 ∈ U`), then `u_1 = u`.
3. *(Unique `Q`-propagated target)* If `(μ_0(v), x_1), (μ_0(v), x_2) ∈ Q` (for `x_1, x_2` outside
   `{v, μ_0(v)}`) and `(μ_0(x_1), u_1), (μ_0(x_2), u_2) ∈ R`, then `u_1 = u_2`.

*Proof.* By Theorem 9(3), `U = {a, b, c}` forms a cyclic `3`-party (WLOG `u = a`, `a → b → c → a`
at rank `1` forward and `k + 1` backward). Form the augmented matching `μ_1` from `μ_0` by
replacing the two mate edges `{v, μ_0(v)}` and `{x, μ_0(x)}` with `{μ_0(v), x}` (still in `M_k`),
`{μ_0(x), a}`, and `{b, c}`, leaving only `v` unmatched. Every vertex outside `{v, μ_0(x), a, b, c}`
has rank `≤ k`; `μ_0(x)` has `rank_{μ_0(x)}(a) ≤ k`; `b` has `rank_b(c) = 1 ≤ k`; and `c` has
`rank_c(b) = k + 1` (with `a` matched at `rank_a(μ_0(x))`, `b` at rank `1`, and no edge from `c`
to `v` in `M_k`). Since `p` has no `k`-stable matching, `μ_1` must admit a `k`-blocking edge.
The only unmatched vertex is `v`, and every matched vertex except `a` and `c` has rank `≤ k`.
An edge `{c, v}` cannot `k`-block because `rank_c(v) + k ≤ rank_c(b) = k + 1` would force
`rank_c(v) = 1 = rank_c(a)`, contradicting strictness. Thus the blocking edge must be `{a, v}`,
forcing `G.Adj a v`, `rank_a(v) + k ≤ rank_a(μ_0(x))`, and `rank_v(a) + k ≤ d_G(v) + 1 ≤ 2k + 1`;
combined with `rank_v(a) ≥ k + 1` (no cross-`M_k` edge from `U` to `P` by Theorem 9(3)), this
gives `rank_v(a) = k + 1` and `d_G(v) = 2k`. Parts (2) and (3) follow immediately by strictness
of `v`'s ranking at rank `k + 1` (combining (1) with Theorem 12(1) for (2)). ∎

Lean: `RoommatesGraph/OddDenseBound.lean` (`Roommates.tri3_qEdge_pad_to_party`,
`Roommates.tri3_qEdge_same_party`, `Roommates.tri3_qEdge_unique_party`).

**Theorem 18 (odd-order dense unmatched-set bijection and bounds) [LEAN + HAND].** Let `k ≥ 1`,
`G` a finite simple graph with `|V(G)| − 3 ≤ d_G(v) ≤ 2k` for all `v`, `p` a counterexample
profile with no `k`-stable matching, and `μ_0` a **maximum-cardinality** good matching
(`IsMaximumGoodMatching`) with unmatched set `U` (`P = V \ U`). Assume either `|U| ≥ 9`, or
(`|U| ≥ 7` and `α(G) ≤ 2`, i.e., `G` contains no independent triple).
1. *(Perfect matching lemma for `α(G) ≤ 2`)* When `|V| − 3 ≤ d_G(v)` and `α(G) ≤ 2`, every even
   subset `S ⊆ V` with `|S| ≥ 4` admits a perfect matching in `G[S]`.
2. *(Bijection and zero cross-`M_k` edges)* There exists a bijection `f : V ≃ V` mapping `U` onto
   `U` such that every `v ∈ U` satisfies `d_G(v) = 2k`, `G.Adj v (f(v))`, `G.Adj v (f⁻¹(v))`,
   `rank_v(f⁻¹(v)) = 1`, `rank_v(f(v)) = k + 1`, and no edge between `U` and `P` lies in `M_k`.
3. *(Unconditional linear bound, arbitrary `Q`)* `|U| · (2k − 1) ≤ k · |V(G)|`. In particular,
   whenever `|V(G)| ≤ 2k + 3`:
   - `|U| ≤ 7` for all `k ≤ 6` (arbitrary `Q`);
   - `|U| ≤ 5` for all `k ≤ 4` when `α(G) ≤ 2` (arbitrary `Q`, covering `K_7 − C_7`, `K_9 − C_9`,
     and `K_{11} − C_{11}`).
4. *(Quadratic bound)* `|U| · (|U| − 4) ≤ |V(G)| + |Q|`, where `Q` is the set of ordered non-mate
   mutual-top-`k` pairs in `P × P`.

*Proof.*
(1) Combine Theorem 15(1) for `|S| ≥ 6` with the `4`-vertex dichotomy of Theorem 15 for `|S| = 4`
(no independent triple exists when `α(G) ≤ 2`).

(2) Since `μ_0` is maximum-cardinality, `|U|` must be odd (if `|U|` were even and `≥ 6`, Theorem 15(1)
would give a perfect matching on `U`, making `μ_0 ∪ ν` `k`-stable). For every `u ∈ U`,
`|U \ {u}|` is even and `≥ 8` (resp. `≥ 6`), so Theorem 15(1) (resp. part (1)) guarantees a
perfect matching on `U \ {u}`, and even on `U \ {u, v, w}` for any triple `{u, v, w} ⊆ U` since
`|U \ {u, v, w}| ≥ 6` (resp. `≥ 4`). Applying Theorem 16(2) (`no_stable_nearPerfect_blocker`) to
every `u ∈ U` yields a unique `f(u) ∈ U \ {u}` with `G.Adj u (f(u))`, `d_G(u) = 2k`,
`rank_u(f(u)) = k + 1`, `rank_{f(u)}(u) ≤ k`, and forbids any `w ∈ U \ {u, f(u)}` adjacent to
`f(u)` from having `rank_{f(u)}(w) < rank_{f(u)}(u) + k`. Thus `u` is the unique neighbour of
`v = f(u)` in `U` with `rank_v(u) ≤ k`, forcing `f` injective on the finite set `U` and hence a
bijection on `U`. Moreover, `f(v) ≠ f⁻¹(v)` (since `rank_v(f(v)) = k + 1` while
`rank_v(f⁻¹(v)) ≤ k`), so applying the same inequality to `w = f(v) ∈ U \ {v, f⁻¹(v)}` immediately
gives `k + 1 = rank_v(f(v)) ≥ rank_v(f⁻¹(v)) + k`, hence `rank_v(f⁻¹(v)) = 1`. Finally, if a
cross-`M_k` edge `{v, w}` (`v ∈ U, w ∈ P`) existed, swapping `{w, μ_0(w)}` for `{v, w}` yields
another maximum-cardinality good matching `μ_1` with unmatched set `U' = (U \ {v}) ∪ {μ_0(w)}` of
size `|U|`; since `G[U \ {v}] = G[U' \ {μ_0(w)}]` has a perfect matching, Theorem 16(2) forces a
near-perfect blocker at `μ_0(w)`, contradicting `v`'s forced rank-`1` partner `f⁻¹(v) ∈ U \ {v}`.

(3)–(4) For each `v ∈ U`, every `w ∈ U \ {f⁻¹(v), v}` adjacent to `v` satisfies
`rank_v(w) ≥ rank_v(f⁻¹(v)) + k = k + 1`. Since `v` has degree `2k` and `rank_v(f(v)) = k + 1`,
every rank `2, …, k` of `v` (all `k − 1` of them) must be occupied by a neighbour `w ∈ P`! Because
there are no cross-`M_k` edges between `U` and `P`, every such `w ∈ P` satisfies `rank_w(v) ≥ k + 1`.
Double-counting arcs `(v → w)` from `U` to `P` with `rank_v(w) ≤ k` and `rank_w(v) ≥ k + 1`:
each `v ∈ U` contributes `k − 1` arcs, while each `w ∈ P` has at most `d_G(w) − k ≤ k` neighbours
at rank `≥ k + 1`. Hence `(k − 1)|U| ≤ k|P| = k(|V| − |U|)`, giving `|U|(2k − 1) ≤ k|V|`.
For the quadratic bound, each `v ∈ U` misses at most `2` vertices in `U \ {v}` (since
`d_G(v) ≥ |V| − 3`), so at least `|U| − 4` vertices of `U \ {f⁻¹(v), v}` are adjacent to `v` and
occupy ranks `k + 1, …, 2k`; thus at most `k − (|U| − 4)` of `v`'s high-rank (`≥ k + 1`) slots
remain available for `P`. Combining this with the `k` low-rank slots of each `w ∈ P` (at most `1`
mate + `|Q_w|` ordered non-mate `M_k`-pairs `(w, y) ∈ Q`) yields `|U|(|U| − 4) ≤ |V| + |Q|`. ∎

Lean: `RoommatesGraph/OddDenseBound.lean` (`Roommates.exists_pm_of_minDeg_sub_three_alpha_le_two`,
`Roommates.dense_odd_unmatched_bijection`, `Roommates.dense_alpha2_unmatched_bijection`,
`Roommates.dense_odd_unmatched_card_le`, `Roommates.dense_odd_unmatched_quad_bound`,
`Roommates.dense_odd_unmatched_le_seven`, `Roommates.dense_alpha2_unmatched_card_le`,
`Roommates.dense_alpha2_unmatched_quad_bound`, `Roommates.dense_alpha2_unmatched_le_five`).

## 17. Even-order complete multipartite graphs and exact `K(K_{2m,2m,2m}) = 2m` (Theorem 19)

Theorem 7 (`Multipartite.lean`) established `t ≤ K(K_{t,t,t}) ≤ t + 1` for all `t ≥ 3`, while
`K(K_{3,3,3}) = 4 = t + 1` for odd `t = 3`. For **even** total order, every complete multipartite
graph with `Δ(G) ≤ 2k` satisfies `K(G) ≤ k` (equivalently `K(G) ≤ ⌈Δ/2⌉`, and `K(G) ≤ Δ/2`
whenever `Δ` is even), completely resolving the even half of Theorem 7 and ruling out `K_{4,4,4}`
as a 12-vertex `Δ ≤ 8` counterexample.

**Theorem 19 (even-order complete multipartite graphs) [LEAN + HAND].**
1. *(General even-order complete multipartite bound)* Let `G` be an even-order finite simple graph
   (`2 ∣ |V(G)|`) with `Δ(G) ≤ 2k` admitting a coloring `c : V(G) → β` such that
   `G.Adj u v ↔ c(u) ≠ c(v)` (equivalently, `G` is a complete multipartite graph of even order).
   Then `K(G) ≤ k`.
2. *(Exact threshold of `K_{t,t,t}` for all even `t ≥ 2`)* For every even integer `t ≥ 2`,
   `K(K_{t,t,t}) = t`. In particular, `K(K_{4,4,4}) = 4`.

*Proof.*
(1) Let `p` be any strict profile on `G`, and take a maximal good matching `μ_0` with unmatched
set `U`. Since `|V(G)|` and `|V(G) \ U|` are even, `|U| = 2m` is even.
- *Case 1 (balanced color classes):* Every color class `U_col = {x ∈ U : c(x) = col}` has size
  `≤ m`. We prove by induction on `m` that `G[U]` admits a perfect matching `ν`: for `m = 0`,
  `U = ∅`; for `m = r + 1`, let `c_1` and `c_2` be two distinct color classes of maximum and
  second-maximum size in `U` (`c_2` exists since `|U_{c_1}| ≤ r + 1 < 2r + 2 = |U|`), match one
  vertex `x ∈ U_{c_1}` with one vertex `y ∈ U_{c_2}`, and pass to `U' = U \ {x, y}` of size `2r`.
  Classes `c_1` and `c_2` drop to size `≤ r`, and no third class `col ∉ {c_1, c_2}` can have size
  `≥ r + 1` (else `|U_{c_1}| + |U_{c_2}| + |U_{col}| ≥ 3(r + 1) > 2r + 2 = |U|`). By Theorem 9(1),
  `μ_0 ∪ ν` is `k`-stable.
- *Case 2 (dominant color class):* Some color class `A = U_{col_0}` has size `> m`, so
  `B = U \ A` satisfies `|B| < |A|`, `A` is an independent set, and every `b ∈ B` is adjacent to
  every `a ∈ A`. Greedily match each `b ∈ B` in turn to its highest-ranked available vertex in `A`,
  yielding a matching `ν` covering `B` into `A` such that `rank_b(ν(b)) < rank_b(a)` for every
  `b ∈ B` and every `ν`-unmatched `a ∈ A`. In `μ = μ_0 ∪ ν`, no edge incident to `V \ U` can
  `k`-block (rank `≤ k`); no edge with both endpoints matched by `ν` can `k`-block (it would lie
  in `M_k` inside `U`, contradicting maximality of `μ_0`); no edge joins two `ν`-unmatched
  vertices (both lie in the independent set `A`); and no edge `{b, a}` with `b ∈ B` matched and
  `a ∈ A` unmatched can `k`-block because `rank_b(ν(b)) < rank_b(a)`. Thus `μ` is `k`-stable.

(2) `K_{t,t,t}` is `2t`-regular on `3t` vertices (even when `2 ∣ t`), so part (1) gives
`K(K_{t,t,t}) ≤ t`. The matching lower bound `t ≤ K(K_{t,t,t})` is Theorem 7 for `t ≥ 3` and the
triangle lower bound (`two_le_graphThreshold_of_triangle`) for `t = 2`. ∎

Lean: `RoommatesGraph/EvenMultipartite.lean` (`Roommates.graphBound_of_even_multipartite`,
`Roommates.graphBound_completeMultipartite_of_even`,
`Roommates.graphThreshold_completeMultipartite_le_even`,
`Roommates.graphBound_completeTripartite_of_even`,
`Roommates.graphThreshold_completeTripartite_eq_even`,
`Roommates.graphThreshold_completeTripartite_four`).

## 18. Even-order `|V| − 4` dense graphs and claw-free cubic complements (Theorem 20)

Theorem 15 (`DenseBound.lean`) proved `K(G) ≤ k` for every even-order graph with
`|V(G)| − 3 ≤ d_G(v) ≤ 2k` and showed that weakening `|V(G)| − 3` to `|V(G)| − 4` fails in general
at `K_3 ⊔ K_3` (`|V| = 6`, `d = 2 = |V| − 4`, `K = 2 > 1`). Pushing one step further into the
`|V(G)| − 4` regime (including all `2k`-regular graphs on `2k + 4` vertices, whose complements are
cubic graphs — e.g. the `94` cubic complements on `12` vertices for `k = 4`) reveals an exact
structural dichotomy for the unmatched set `U` of every maximal `M_k`-matching, and yields a new
infinite family of `2k`-regular `K(G) ≤ k` graphs.

**Theorem 20 (even-order `|V| − 4` dense dichotomy and claw-free complement bound) [LEAN + HAND].**
Let `G` be a finite simple graph on `V`.
1. *(Dirac perfect matching for induced subgraphs)* If `S ⊆ V` has even cardinality and every
   `u ∈ S` has at least `|S| / 2` neighbours in `S`, then `G[S]` admits a perfect matching.
2. *(Dense `|V| − 4` perfect matching)* If `|V| − 4 ≤ d_G(v)` for all `v`, then every even subset
   `S ⊆ V` with `|S| ≥ 8` admits a perfect matching in `G[S]`.
3. *(`4`-vertex and `6`-vertex trichotomies)*
   - Every `4`-vertex subset `S ⊆ V` either admits a perfect matching in `G[S]`, contains an
     independent triple `I ⊆ S` (`|I| = 3`), or induces `K_3 ⊔ K_1` (a triangle plus an isolated
     vertex in `G[S]`, i.e., an induced claw `K_{1,3}` in the complement `G^c`).
   - Every `6`-vertex subset `S ⊆ V` with `d_{G[S]}(u) ≥ 2` for all `u ∈ S` either admits a perfect
     matching in `G[S]`, contains an independent `4`-set `I ⊆ S` complete to `S \ I`, or induces
     `K_3 ⊔ K_3` (two vertex-disjoint triangles with no edges between them, which also contains an
     induced `K_3 ⊔ K_1`).
4. *(Unmatched-set dichotomy)* Suppose `k ≥ 1`, `2 ∣ |V|`, `|V| − 4 ≤ d_G(v) ≤ 2k` for all `v`,
   `p` has no `k`-stable matching, and `μ_0` is any maximal `M_k`-matching with unmatched set `U`.
   Then either:
   - `|U| = 4` and `G[U] ≅ K_3 ⊔ K_1`, or
   - `|U| = 6` and `G[U] ≅ K_3 ⊔ K_3`.
5. *(Claw-free complement theorem)* If `k ≥ 1`, `2 ∣ |V|`, `|V| − 4 ≤ d_G(v) ≤ 2k` for all `v`, and
   the complement `G^c` is claw-free (equivalently, `G` contains no induced `K_3 ⊔ K_1`), then
   `K(G) ≤ k`.
6. *(Corollary: `2k`-regular graphs on `2k + 4` vertices with claw-free cubic complement)* For
   every `k ≥ 1`, every `2k`-regular graph `G` on `2k + 4` vertices whose cubic complement `G^c` is
   claw-free satisfies `K(G) ≤ k`.

*Proof.*
(1) Take a maximum-cardinality matching `ν` of `G[S]`. If `ν` leaves two distinct vertices
`u, v ∈ S` unmatched, they cannot be adjacent (else add `{u, v}`), so every neighbour of `u` or `v`
in `S` is `ν`-matched. Counting `ν`-pairs by how many endpoints are adjacent to `u` or `v`: since
`d_{G[S]}(u) + d_{G[S]}(v) ≥ |S| > 2 · (|S|/2 − 1) ≥ 2 · |ν|`, some `ν`-pair `{a, b}` has
`3` or `4` edges to `{u, v}`, giving an augmenting path `u – a – b – v` (or `u – b – a – v`) that
increases `|ν|`, contradiction.

(2) Each `u ∈ S` misses at most `3` vertices in `V \ {u}`, hence at most `3` in `S \ {u}`, so
`d_{G[S]}(u) ≥ |S| − 4 ≥ |S| / 2` whenever `|S| ≥ 8`; apply (1).

(3) On `4` vertices, if `G[S]` has no matching of size `2`, every pair of disjoint vertex pairs
lacks an edge; elementary case analysis on the maximum degree of `G[S]` yields either an
independent triple (no triangle) or `K_3 ⊔ K_1` (triangle + isolated vertex). On `6` vertices with
`δ(G[S]) ≥ 2`, take a maximum matching `ν` of `G[S]`. If `|ν| ≤ 2` (in fact `|ν| = 2`, leaving two
non-adjacent unmatched vertices `u, v`), no augmenting path of length `3` can exist across either
`ν`-pair `{a, b}` or `{c, d}`. Since `u, v` each have `≥ 2` neighbours inside `{a, b, c, d}`,
either `u` and `v` share the exact same two neighbours (one from each pair, forcing the other two
endpoints to form an independent `4`-set with `u, v` that is complete to the shared pair), or `u`
is adjacent to both ends of `{a, b}` and `v` to both ends of `{c, d}` (giving `K_3 ⊔ K_3`, because
any cross edge between `{a, b}` and `{c, d}` creates a `5`-edge augmenting path `u – a – b – c – d – v`).

(4) Since `2 ∣ |V|`, `|U|` is even; `|U| ≥ 4` by Theorem 14 (`Tri3Bound.lean`), and `|U| ≤ 6` by
(2) + Theorem 9(1). If `|U| = 4`, an independent triple `I ⊆ U` leaves a single vertex `x ∈ U \ I`;
matching `x` to its highest-ranked neighbour in `I` (if any) yields a `k`-stable extension of `μ_0`
(same greedy argument as Theorem 15). If `|U| = 6`, every `u ∈ U` has `d_{G[U]}(u) ≥ 6 − 4 = 2`,
so (3) applies; if `U` has an independent `4`-set `I` complete to `{x, y} = U \ I`, greedily
matching `x` then `y` to their best available vertices in `I` yields a `k`-stable extension of
`μ_0` (exactly as in Theorem 19 Case 2). Hence `G[U]` must be `K_3 ⊔ K_1` (`|U| = 4`) or
`K_3 ⊔ K_3` (`|U| = 6`).

(5)–(6) Since `K_3 ⊔ K_3` contains an induced `K_3 ⊔ K_1`, forbidding induced `K_3 ⊔ K_1`
eliminates both alternatives of (4). Part (6) is the special case `|V| = 2k + 4`, `d_G(v) = 2k`.
Sharpness: at `k = 1` (`n = 6`), there are two cubic complements: `Prism_6` (claw-free, giving
`K(K_6 − Prism_6) ≤ 1`) and `K_{3,3}` (contains claws, complement `K_3 ⊔ K_3`, which has `K = 2 > 1`
by Theorem 15). At `k = 4` (`n = 12`), Theorem 20(6) immediately proves `K(G) ≤ 4` for all `6` of
the `94` `8`-regular `12`-vertex graphs whose cubic complement is claw-free (and for an infinite
family of `2k`-regular graphs for every `k ≥ 1`). ∎

Lean: `RoommatesGraph/EvenDense4.lean` (`Roommates.exists_pm_of_minDeg_half`,
`Roommates.exists_pm_of_minDeg_sub_four`, `Roommates.even_four_trichotomy`,
`Roommates.even_six_minDeg_two_trichotomy`,
`Roommates.even_minDeg_sub_four_unmatched_dichotomy`,
`Roommates.graphBound_of_even_minDeg_sub_four_clawFree`,
`Roommates.graphThreshold_le_of_even_minDeg_sub_four_clawFree`,
`Roommates.graphThreshold_le_of_order_twoK_add_four_clawFree`).

## 19. `|U| = 3` `Q`-reachability zones and `Q`-degree bounds (Theorem 21)

Continuing Theorem 12 (`Tri3Bound.lean`) and Theorem 17 (`OddDenseBound.lean`), for a
counterexample profile `p` under `Δ(G) ≤ 2k` and a maximal `M_k`-matching `μ_0` leaving
`U = {a, b, c}` (`P = V \ U`), define for each party vertex `u ∈ U`:
- `R_u := {w ∈ P : G.Adj w u ∧ rank_w(u) ≤ k}` (pad vertices ranking `u` in their top `k`),
- `S_u := {y ∈ P : ∃ x ∈ P, x ≠ y ∧ x ≠ μ_0(y) ∧ (y, x) ∈ Q ∧ μ_0(x) ∈ R_u}` (the `Q`-neighbours
  of the mate image `μ_0(R_u)`),
- `D_u := R_u ∪ S_u` (the `Q`-reachable zone of `u`).

Theorem 12 proved `|R_u| ≤ k − 1` and `|R| ≤ 3(k − 1)`. Theorem 21 strictly strengthens this by
charging *both* `R_u` and all `Q`-neighbours of `μ_0(R_u)` against `u`'s `k − 1` non-party top-`k`
slots, proving that the three zones `D_a, D_b, D_c` are pairwise disjoint, disjoint from their own
mate sets `μ_0(R_u)`, and force `μ_0(R_u)` to be an independent set in the `Q`-graph.

**Theorem 21 (`|U| = 3` `Q`-reachability partition and degree bounds) [LEAN + HAND].** Let `k ≥ 1`,
`Δ(G) ≤ 2k`, `p` a counterexample profile with no `k`-stable matching, and `μ_0` a maximal good
matching leaving `U = {a, b, c}` (`P = V \ U`). Then:
1. *(Pairwise disjointness)* For distinct `u_1 ≠ u_2 ∈ U`, `D_{u_1} ∩ D_{u_2} = ∅`.
2. *(Mate disjointness and `Q`-independence of `μ_0(R_u)`)* For every `u ∈ U`,
   `D_u ∩ μ_0(R_u) = ∅`. In particular, no `Q`-edge joins two vertices of `μ_0(R_u)`.
3. *(Per-party zone bound)* For every `u ∈ U`, `|R_u ∪ S_u| ≤ k − 1` (strictly sharpening
   `|R_u| ≤ k − 1` by `|S_u \ R_u|`).
4. *(Global zone sum bound)* `∑_{u ∈ U} |R_u ∪ S_u| ≤ min(3(k − 1), |V(G)| − 3)`.
5. *(`Q`-degree bound on mates of `R`)* Every `x ∈ μ_0(R_u)` has at most `k − 2` `Q`-neighbours in
   `P`.

*Proof.*
(1) Combining `no_isKStable_card_unmatched_eq_three_pad_unique_party` (Theorem 12) for
`R_{u_1} ∩ R_{u_2}`, `tri3_qEdge_same_party` (Theorem 17(2)) for `R_{u_1} ∩ S_{u_2}` and
`S_{u_1} ∩ R_{u_2}`, and `tri3_qEdge_unique_party` (Theorem 17(3)) for `S_{u_1} ∩ S_{u_2}` shows
every `y ∈ D_u` uniquely determines `u` as the rank-`k + 1` neighbour of `μ_0(y)`.

(2) If `μ_0(w) ∈ D_u` with `w ∈ R_u`, then applying Theorem 12(1) (if `μ_0(w) ∈ R_u`) or
Theorem 17(1) (if `μ_0(w) ∈ S_u`) to `v = w` yields `rank_w(u) = k + 1`, contradicting
`rank_w(u) ≤ k`. If a `Q`-edge joined `x, y ∈ μ_0(R_u)`, then `y ∈ S_u ∩ μ_0(R_u) ⊆ D_u ∩ μ_0(R_u)`,
contradiction.

(3) Every `y ∈ D_u` has `G.Adj u (μ_0(y))` and `rank_u(μ_0(y)) ≤ k` (by Theorem 12(1) on `R_u` and
Theorem 17(1) on `S_u`). Because `u`'s rank-`1` neighbour lies in `U` (Theorem 9(3)) whereas
`μ_0(y) ∈ P`, the map `y ↦ rank_u(μ_0(y))` injects `D_u` into `{2, …, k}`, giving `|D_u| ≤ k − 1`.

(4) Sum (3) over `U` for `3(k − 1)`, and apply (1) with `⋃_{u ∈ U} D_u ⊆ P` for `|V(G)| − 3`.

(5) For `x ∈ μ_0(R_u)`, we have `μ_0(x) ∈ R_u ⊆ D_u`, whereas every `Q`-neighbour `y` of `x` lies
in `S_u ⊆ D_u` with `y ≠ μ_0(x)`, so `N_Q(x) ⊆ D_u \ {μ_0(x)}` and
`|N_Q(x)| ≤ |D_u| − 1 ≤ k − 2`. ∎

Lean: `RoommatesGraph/Tri3QBound.lean` (`Roommates.tri3_qReach_disjoint_party`,
`Roommates.tri3_qReach_disjoint_mates`, `Roommates.tri3_mates_R_qIndep`,
`Roommates.tri3_card_qReach_le`, `Roommates.tri3_sum_card_qReach_le`,
`Roommates.tri3_qDeg_le_of_mate_in_R`).

## 20. Multi-trap obstruction lemma (Theorem 22)

Theorem 4 (`ObstructionMin.lean`) shows that any Lemma O party-and-pads obstruction (`R = ∅`,
where no pad ranks a party agent in its top `k`) requires at least `6k − 3` vertices under
`Δ(G) ≤ 2k`. Allowing nonempty pad-to-party top-`k` edge sets `R_r` unlocks smaller graphs:
when a party agent `b_r` matches to a pad `w ∈ R_r`, `w`'s mate `a = mate(w)` is left free to
block `b_r` — and if `a` is instead paired with some non-mate pad `y`, a closed *trap set*
`T_r` forces a chain of blocking edges until `T_r` cannot be simultaneously stabilized.

**Theorem 22 (multi-trap obstruction lemma) [LEAN + HAND].** Let `k ≥ 1`, let `G = (V, E)` be a
finite simple graph with strict profile `p`, and let `B = {b_0, b_1, b_2}` be three distinct
party vertices forming a cyclic `3`-party (`G.Adj b_r b_{r+1}`,
`rank_{b_r}(b_{r+1}) + k ≤ rank_{b_r}(b_{r+2})`, and `rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(b_r)`).
Let `P ⊆ V \ B` be a set of *pads* with a fixed-point-free involution `mate : P → P` such that
every `x ∈ P` satisfies `G.Adj x (mate x)`, `rank_x(mate x) = 1`, `k < rank_x(x)`, and every
neighbour of any vertex in `B ∪ P` lies in `B ∪ P`. Let `T_0, T_1, T_2 ⊆ P` (the *traps*) and
`R_0, R_1, R_2 ⊆ P` satisfy:
1. *(Disjoint traps)* `T_0, T_1, T_2` are pairwise disjoint, and `mate(a) ∉ T_s` for all
   `a ∈ T_r` and all `r, s ∈ Fin 3`.
2. *(Top-`k` `R`-sets)* For each `r ∈ Fin 3` and every `w ∈ R_r`: `mate(w) ∈ T_r`,
   `G.Adj w b_r`, `rank_w(b_r) ≤ k`, and `rank_{b_r}(b_{r+1}) + k ≤ rank_{b_r}(w)`.
3. *(Low-rank condition, generalizing (L) to `R ≠ ∅`)* For every `x ∈ P` and every neighbour
   `y ≠ mate(x)` with `rank_x(y) ≤ k`, either `(y ∈ P ∧ k < rank_y(x))` or
   `(∃ r, y = b_r ∧ x ∈ R_r)`.
4. *(Trap blocking)* For each `r`, every `w ∈ R_r`, and every `a ∈ T_r`: `G.Adj b_r a`,
   `rank_{b_r}(a) + k ≤ rank_{b_r}(w)`, and `rank_a(b_r) + k ≤ rank_a(a)`.
5. *(Trap closure)* For each `r`, every `a ∈ T_r`, and every `y ∈ P` with `y ≠ mate(a)`,
   `G.Adj y a`, and `rank_y(a) ≤ k`: `mate(y) ∈ T_r`.
6. *(No hijack from `b_{r+1}`)* For each `r` and every `a ∈ T_r`, if `G.Adj b_{r+1} a`, then
   `rank_{b_{r+1}}(b_{r+2}) + k ≤ rank_{b_{r+1}}(a)`.

Then `p` admits **no** `k`-stable matching (`not_isKStable_of_traps`), so `¬ GraphBound G k`
(`not_graphBound_of_traps`), and if `Δ(G) ≤ 2k`, then `K(G) = k + 1`
(`graphThreshold_eq_of_traps`).

*Proof idea.* Suppose `μ` is `k`-stable. Partition the displaced pads
`D = {x ∈ P : μ(x) ≠ mate(x)}` into `SD` (unmatched), `DR` (matched to `b_r` with `x ∈ R_r`),
`D0` (matched to `b_r` with `x ∉ R_r`), `E0` (matched inside `D` with neither endpoint in `Good`),
and `E1` (matched inside `D` with one endpoint in `Good`, where `Good = {x ∈ D : rank_x(μ(x)) ≤ k}`).
Condition (3) forces every `E1`-edge to have exactly one endpoint in `Good`, yielding the exact
balance identity `|SD| + |D0| + |E0| + |Both| = |Active|`, where
`Active = {r ∈ Fin 3 : μ(b_r) ∈ R_r}` and `Both = {x ∈ D : x ∈ Good ∧ mate(x) ∈ Good}`.
On the other hand, for each active `r ∈ Active`, trap closure (5) and trap blocking (4) force at
least one displaced vertex in `A_r = D ∩ T_r` to fall into `Both ∪ E0 ∪ D0` (via
`1 ≤ |A_r ∩ Both| + |A_r ∩ E0| + |A_r ∩ D0|`). Since `T_0, T_1, T_2` are pairwise disjoint and
disjoint from `mate(T_0 ∪ T_1 ∪ T_2)` by (1), the sets `A_r = D ∩ T_r` are pairwise disjoint and
disjoint from `mate(A_r)`, so each element of `A_r ∩ Both` contributes two distinct elements to
`Both` (`2 ∑_{r ∈ Active} |A_r ∩ Both| ≤ |Both|`). Summing over `Active` cancels `|Active|` against
`|Both| + |E0| + |D0|`, forcing `SD = ∅`, `Both = ∅`, `D0 = ⋃_{r ∈ Active} (A_r ∩ D0) ⊆ ⋃_r T_r`,
and `|Active| + |NonR|` even, reducing every remaining case via (6) to a `k`-blocking edge inside
`{b_0, b_1, b_2}`. ∎

Lean: `RoommatesGraph/TrapObstruction.lean` (`Roommates.not_isKStable_of_traps`,
`Roommates.not_graphBound_of_traps`, `Roommates.graphThreshold_eq_of_traps`).

## 21. Explicit `2k`-regular `6k − 9` family for `k ≥ 4` (Theorem 23)

Applying Theorem 22 with nonempty `R_0` (`|R_0| = 1`) and `R_2` (`|R_2| = 2`) breaks the `6k − 3`
barrier of Lemma O (`Tight.G k`) by `6` vertices for every `k ≥ 4`.

**Theorem 23 (`6k − 9` tight `2k`-regular family and `f(4) ≤ 15`) [LEAN + HAND + COMPUTED].**
For every `k ≥ 4`, define the explicit `2k`-regular graph `SmallTight.G k` on `6k − 9` vertices:
- **Vertices:** `3` party vertices `B = {b_0, b_1, b_2}` plus `3k − 6` mate pairs (`6k − 12`
  pads) partitioned into five blocks:
  - `T_0` (`k − 1` vertices) mated one-to-one with `W_0` (`k − 1` vertices), where
    `R_0 = {W_0[0]}` (`|R_0| = 1`) ranks `b_0` in its top `k`;
  - `T_2` (`k − 2` vertices) mated one-to-one with `W_2` (`k − 2` vertices), where
    `R_2 = {W_2[0], W_2[1]}` (`|R_2| = 2`) rank `b_2` in their top `k` (with `T_1 = R_1 = ∅`);
  - `O` (`2k − 6` remaining pads, paired internally as `k − 3` mate pairs);
  total `3 + 2(k − 1) + 2(k − 2) + (2k − 6) = 6k − 9` vertices (explicitly constructed in
  `RoommatesGraph/SmallTight.lean` with computable `posInBand`, `bandRankAux`, `cyclicHit`,
  `padOut`, and `DecidableRel (SmallTight.G k).Adj`).
- **Directed pad-to-pad non-mate arcs (`padOut`):** `W_0 → T_0` (non-mate), `W_2 → T_2`
  (non-mate), closed-form `t0ToW2` (`T_0 → W_2`) and `t2ToW0` (`T_2 → W_0`), cyclic interval
  cover `cyclicHit (dT k)` (`T_0 ∪ T_2 → O`), cyclic shift `oToW` (`O → W_0 ∪ W_2`), and strictly
  decreasing `wToW` inside `W_0 ∪ W_2`. No undirected non-mate pad edge is oriented both ways,
  every trap `T_r` is closed under incoming non-mate top-`k` pad arcs (only `W_r` sends arcs into
  `T_r`, and `mate(W_r) = T_r`), and every vertex has exact degree `2k`.
- **Exact properties [LEAN]:**
  1. `|V(SmallTight.G k)| = 6k − 9` (`SmallTight.card_V`);
  2. Every vertex of `SmallTight.G k` has exact degree `2k` (`SmallTight.degree_eq`);
  3. `SmallTight.profile k` admits no `k`-stable matching (`SmallTight.not_graphBound`), hence
     `K(SmallTight.G k) = k + 1` (`SmallTight.graphThreshold_eq`);
  4. In particular, `f(k) ≤ 6k − 9` for every `k ≥ 4`
     (`exists_regular_card_six_mul_sub_nine`), and at `k = 4`, there is an explicit `8`-regular
     `15`-vertex graph with `K(G) = 5` (`exists_eight_regular_fifteen_threshold_five`), giving
     `f(4) ≤ 15` (now sharpened to `f(k) ≤ 6k − 11` for `k = 4` and `k ≥ 6` and exact **`f(4) = 13`** by Theorem 60 in Section 58, while `SmallTight.G 5` remains the sharpest bound `f(5) ≤ 21` at `k = 5`).
- **Independent computational corroboration [COMPUTED]:** `tools/smalltight.py` reproduces
  `SmallTight.G k` and `SmallTight.profile k` **byte-for-byte** against Lean `#eval` for
  `k = 4, 5, 6`, checks `6k − 9` vertices, `2k`-regularity, and all Theorem 22 hypotheses for
  `k = 4..30` (`n = 15..171`), verifies `k = 4` (`n = 15`) exhaustively via `./check_witness`
  (`520,206` matchings in `0.12 s`), and certifies `k = 4, 5, 6` (`n = 15, 21, 27`) UNSAT via
  CaDiCaL LRAT checked by both `./lrat_check` and `cake_lpr` (`s VERIFIED UNSAT`):
  - `k = 4` (`n = 15`): `60` vars, `441` clauses, `581` adds / `142` dels, `0.006 s`, `cake_lpr` OK;
  - `k = 5` (`n = 21`): `105` vars, `975` clauses, `10,747` adds / `3,785` dels, `0.064 s`, `cake_lpr` OK;
  - `k = 6` (`n = 27`): `162` vars, `1,821` clauses, `116,063` adds / `42,029` dels, `1.05 s`, `cake_lpr` OK.

Lean: `RoommatesGraph/SmallTight.lean` (`Roommates.SmallTight.card_V`,
`Roommates.SmallTight.degree_eq`, `Roommates.SmallTight.not_graphBound`,
`Roommates.SmallTight.graphThreshold_eq`, `Roommates.exists_regular_card_six_mul_sub_nine`,
`Roommates.exists_eight_regular_fifteen_threshold_five`).

## 22. Exact `6k − 9` minimality of `SmallTight.G k` under Theorem 22 (Theorem 24)

**Theorem 24 (`SmallTight.G k` is minimum order for Theorem 22) [LEAN + HAND].**
Let `k ≥ 4`, and let `G = (V, E)` be a finite simple graph with `Δ(G) ≤ 2k` admitting a strict
profile `p` that satisfies all hypotheses of Theorem 22 (`not_isKStable_of_traps`). Then
`|V| ≥ 6k − 9`. In particular, for every `k ≥ 4`, `SmallTight.G k` (`6k − 9` vertices,
Theorem 23) achieves the exact minimum possible vertex count among all graphs of maximum degree
`≤ 2k` admitting a Theorem 22 multi-trap obstruction, and no Theorem 22 obstruction exists at
`k = 4` on `12, 13`, or `14` vertices.

*Proof idea.* Let `M` be the mated pad set (`|M| = 2m`) and replace inactive traps (`R_r = ∅`)
by `∅`, writing `t_r = |T'_r|`, `r_r = |R_r|`, and `db_r = ∑_{a ∈ T'_r} deg_B(a)`.
1. Disjointness of `T'_r` and `mate(T'_r)` inside `M` gives `t_0 + t_1 + t_2 ≤ m`.
2. Rank separation at each party vertex `b_r` (`rank_{b_r}(b_{r+1}) = 1`, `rank_{b_r}(b_{r+2}) = k + 1`,
   `deg(b_r) = 2k`) gives `r_r ≤ t_r` and `t_r + r_r ≤ k` whenever `r_r > 0`, as well as
   `∑_{x ∈ M} deg_B(x) = 6k − 6` and the total party-degree bound `db_0 + db_1 + db_2 + r_0 + r_1 + r_2 ≤ 6k − 6`.
3. Non-hijacking `(6)` together with `(2)` forces `(N(b_{r+1}) ∩ T'_r) ⊔ R_{r+1}` into the `k − 1`
   bottom ranks `[k + 2, 2k]` of `b_{r+1}`, yielding `db_r + r_{r+1} ≤ 2 t_r + (k − 1)`.
4. Counting oriented non-mate top-`k` arcs inside `M` gives per-vertex slack
   `s(x) = 2k − (1 + deg_B(x) + |out_M(x)| + |in_M(x)|) ≥ 0` summing over `M` to
   `2m + 2(r_0 + r_1 + r_2) − (6k − 6)`, so `u_r = ∑_{a ∈ T'_r} s(a)` satisfies
   `6k − 6 + (u_0 + u_1 + u_2) ≤ 2m + 2(r_0 + r_1 + r_2)`.
5. By trap closure `(5)`, every `a ∈ T'_r` has `|in_M(a)| ≤ t_r − 1`, giving the quadratic trap
   inequality `t_r (k + 1) ≤ db_r + t_r^2 + u_r`.
6. Assuming `m ≤ 3k − 7`, the slack bound forces `u_0 + u_1 + u_2 + 8 ≤ 2(r_0 + r_1 + r_2)`, and
   cyclic case analysis over `(r_0, r_1, r_2)` (ruling out any `r_i ≥ 4`, then `r_i = 3`, then all
   remaining patterns in `{0, 1, 2}^3`) yields a contradiction (`trap_arith_min`). Hence
   `m ≥ 3k − 6` and `|V| ≥ 3 + 2m ≥ 6k − 9`. ∎

Lean: `RoommatesGraph/TrapObstructionMin.lean` (`Roommates.card_ge_of_trap_obstruction`).

## 23. Cyclic-3-party and no-cross-`M_k` structure for `K_3 ⊔ K_1` unmatched sets (Theorem 25)

**Theorem 25 (`K_3 ⊔ K_1` structure and complete even-order `|V| − 4` reduction) [LEAN + HAND].**
Let `k ≥ 1`, let `G = (V, E)` be a finite simple graph with `Δ(G) ≤ 2k`, and let `p` be a strict
profile with no `k`-stable matching.
1. (`no_isKStable_card_unmatched_k3_k1`): If `μ_0` is a maximal `M_k`-matching whose unmatched set
   is `U = {a, b, c, d}` where `a, b, c` form a triangle and `d` is isolated in `G[U]`, then:
   - `d_G(a) = d_G(b) = d_G(c) = 2k`;
   - `{a, b, c}` is a cyclic `3`-party (`rank = 1` forward, `rank = k + 1` backward); and
   - no edge between `{a, b, c}` and any `μ_0`-matched vertex `y` lies in `M_k(p)`.
2. (`even_minDeg_sub_four_no_isKStable_reduction`): If `|V|` is even and
   `|V| − 4 ≤ d_G(v) ≤ 2k` for all `v`, then there exists a maximal `M_k`-matching `μ_0` whose
   unmatched set `U` is either `K_3 ⊔ K_1` with `{a, b, c}` a cyclic `3`-party of degree-`2k`
   vertices and no cross-`M_k` edge to `V \ U`, or `K_3 ⊔ K_3`.

*Proof idea.* Since `d` is isolated in `G[U]` and every vertex in `V \ U` is shielded by
`μ_0 ∈ M_k`, `d` cannot participate in any `k`-blocking pair of `μ_0 ∪ {e}` (`e ⊂ {a, b, c}`).
Thus matching any one edge of `{a, b, c}` forces the remaining vertex to block inside `{a, b, c}`,
yielding `d_G(a) = d_G(b) = d_G(c) = 2k` and the cyclic-3-party ranks exactly as in Theorem 9.
For the no-cross-`M_k` property, suppose `{a, y} ∈ M_k` with `x = μ_0(y)` (`a → b → c → a`).
Form `μ_1 = (μ_0 \ {x, y}) ∪ {{a, y}, {b, c}}`: every vertex outside `{c, x, d}` is shielded
(`rank ≤ k`), `c` cannot block with `d` (non-adjacent) or with `x` (`rank_c(x) = 1` contradicts
`rank_c(a) = 1`), so `{x, d}` must block `μ_1` (in particular `{x, d} ∈ E`). Then
`μ_2 = μ_1 ∪ {{x, d}}` leaves `{x, d}` matched while preserving all shielding and blocking
exclusions on `{c, x, d}`, so `μ_2` is `k`-stable, contradiction. Part (2) combines Part (1)
with Theorem 20(1) (`even_minDeg_sub_four_unmatched_dichotomy`). ∎

Lean: `RoommatesGraph/EvenDense4Struct.lean` (`Roommates.no_isKStable_card_unmatched_k3_k1`,
`Roommates.even_minDeg_sub_four_no_isKStable_reduction`).

## 24. Even-order `|V| − 4` stability without maximum-degree obstructions (Theorem 26)

**Theorem 26 (even-order `|V| − 4` stability without maximum-degree obstructions) [LEAN + HAND].**
Let `k ≥ 1` and let `G = (V, E)` be a finite simple graph of even order `|V|` with
`|V| − 4 ≤ d_G(v) ≤ 2k` for every vertex `v`.
1. (`even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction`,
   `graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction`): If `G` contains no
   `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices all have degree `2k`, AND either
   `|V| < 2k + 4` or `G` contains no `6`-vertex induced `K_3 ⊔ K_3`, then `K(G) ≤ k`.
2. (`even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw`,
   `graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw`): In particular, if
   `|V| = 2k + 2`, `2k − 2 ≤ d_G(v) ≤ 2k` for all `v`, and the complement `G^c` contains no
   isolated `K_{1,3}` connected component, then `K(G) ≤ k`.

*Proof.* Suppose `p` has no `k`-stable matching, and apply Theorem 25(2)
(`even_minDeg_sub_four_no_isKStable_reduction`) to obtain a maximal `M_k`-matching `μ_0`.
- If `U ≅ K_3 ⊔ K_1`, Theorem 25(1) forces `d_G(a) = d_G(b) = d_G(c) = 2k` on the triangle
  `{a, b, c}`, contradicting the hypothesis.
- If `U ≅ K_3 ⊔ K_3` and `|V| < 2k + 4`, then since `μ_0` is not `k`-stable, some edge `{x, y}`
  inside `U` `k`-blocks `μ_0` (every `μ_0`-matched vertex is shielded at rank `≤ k`). Since
  `{x, y} ∉ M_k`, at least one of `x, y` must have degree `2k`. Yet every vertex of `U` is
  non-adjacent to the `3` vertices of the other triangle, so `d_G(u) ≤ |V| − 4 < 2k`,
  contradiction.
For Part (2), when `|V| = 2k + 2`, `|V| < 2k + 4` holds automatically, and any triangle vertex
`a` of degree `2k` non-adjacent to `d` is adjacent to every vertex other than `a` and `d`
(degree `1` in `G^c`), so `{a, b, c, d}` is an isolated `K_{1,3}` component in `G^c`. ∎

This strictly generalizes Theorem 20 (`EvenDense4.lean`): for example, for every `k ≥ 4` the
graph `K_{2k+2} − K_{3,3} − (k − 2) K_2` (which has `2(k − 2) ≥ 4` vertices of degree `2k`) and
every `K_{2k+2} − T` where `T` is a tree on `2k + 2 ≥ 6` vertices with `Δ(T) ≤ 3` and at least
`3` leaves satisfies Theorem 26(2) while lying outside Theorems 20 (`G^c` has `K_{3,3}` or
`K_{1,3}`), `TwoHighDeg` (`≥ 3` vertices of degree `2k`), `DenseBound` (`δ = |V| − 4`), and
`MaxDegBound` (`Δ = 2k`).

Lean: `RoommatesGraph/EvenDense4MaxDeg.lean`
(`Roommates.even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction`,
`Roommates.graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction`,
`Roommates.even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw`,
`Roommates.graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw`).

## 25. Bipartite high-degree subgraphs and asymmetric complete multipartite bounds (Theorem 27)

Theorem 11 (`MaxDegBound.lean`) proved `K(G) ≤ k` whenever the high-degree set
`H = {v ∈ V : d_G(v) ≥ 2k}` is an independent set, using a single Gale–Shapley pass on the
bipartite edges between `H` and `L = V \ H`. A two-stage Gale–Shapley extension strictly
generalizes this to any graph whose high-degree subgraph `G[H]` is bipartite (`H = A ⊔ B`) with
degree cap `d_G(v) ≤ 2k` on one color class `B` and **no** degree cap on `A`.

**Theorem 27 (asymmetric bipartite high-degree bound, bipartite maximum-degree bound, and
asymmetric complete multipartite bounds) [LEAN + HAND].** Let `k ≥ 1` and let `G = (V, E)` be a
finite simple graph.

1. *(Asymmetric bipartite high-degree bound)* Suppose `col : V → Bool` properly `2`-colors the
   induced subgraph on `H = {v : d_G(v) ≥ 2k}` (so `A = {v ∈ H : col(v) = true}` and
   `B = {v ∈ H : col(v) = false}` are independent sets in `G`) and every `b ∈ B` satisfies
   `d_G(b) ≤ 2k` (while vertices in `A` have arbitrary degree). Then `K(G) ≤ k`
   (`graphBound_of_highDeg_bipartite_asym`, `graphThreshold_le_of_highDeg_bipartite_asym`).
2. *(Bipartite maximum-degree subgraph bound)* In particular, if `Δ(G) ≤ 2k` and the subgraph
   induced by the maximum-degree vertices `{v : d_G(v) = 2k}` is bipartite, then `K(G) ≤ k`
   (`graphBound_of_maxDeg_bipartite`, `graphThreshold_le_of_maxDeg_bipartite`). Equivalently,
   every graph with `Δ(G) ≤ 2k` and `K(G) = k + 1` must contain an odd cycle consisting entirely
   of degree-`2k` vertices.
3. *(Asymmetric complete multipartite and complete tripartite bounds)* For any complete
   `r`-partite graph `G = K_{a_0,…,a_{r-1}}` (`N = ∑_{l} a_l`), if at most two parts `i_0, i_1`
   satisfy `N − a_i ≥ 2k` and part `i_1` satisfies `N − a_{i_1} ≤ 2k` (with no cap on part
   `i_0`), then `K(G) ≤ k` (`graphBound_completeMultipartite_of_two_large_parts`,
   `graphThreshold_completeMultipartite_le_of_two_large_parts`). In particular, for any
   `a, b, c : ℕ` with `a + c ≤ 2k` and `a + b < 2k` (no cap on `b + c`), the complete tripartite
   graph satisfies `K(K_{a,b,c}) ≤ k` (`graphThreshold_completeTripartite_le_of_sum_le`).

*Proof.* Let `p` be any strict profile on `G`. Pick a maximal mutual-top-`k` matching `μ_0`
(`exists_max_good_matching`), and let `U = {x ∈ V : μ_0(x) = x}`. Partition `V = A ⊔ B ⊔ L`
where `A = {v : d_G(v) ≥ 2k ∧ col(v) = true}`, `B = {v : d_G(v) ≥ 2k ∧ col(v) = false}`, and
`L = {v : d_G(v) < 2k}`.

- **Stage 1 (Gale–Shapley for `A`).** Define the bipartite subgraph `B_1 ≤ G` supported on `U`
  whose edges are:
  - all `G`-edges between `A ∩ U` and `B ∩ U`, and
  - all `G`-edges `{a, c}` between `A ∩ U` and `L ∩ U` satisfying `rank_c(a) ≤ k`.
  Because `A` is independent, `c_1(v) = [v ∈ A]` properly `2`-colors `B_1`. Let `ν_1` be a
  `1`-stable matching of `(B_1, p|_{B_1})` (`graphBound_one_of_bipartite`).
- **Stage 2 (Gale–Shapley for remaining `B`).** Let `U' = {x ∈ U : ν_1(x) = x}`. Define the
  bipartite subgraph `B_2 ≤ G` supported on `U'` whose edges are all `G`-edges `{b, c}` between
  `B ∩ U'` and `L ∩ U'` satisfying `rank_c(b) ≤ k`. Because `B` is independent, `c_2(v) = [v ∈ B]`
  properly `2`-colors `B_2`. Let `ν_2` be a `1`-stable matching of `(B_2, p|_{B_2})`.
- **Combined matching `μ = μ_0 ∪ ν_1 ∪ ν_2`.** All three matchings have pairwise disjoint supports,
  so `μ` is an acceptable matching of `G`. Suppose for contradiction that an edge `{i, j} ∈ E(G)`
  `k`-blocks `μ`.
  1. Neither `i` nor `j` can be `μ_0`-matched (else `rank_x(μ(x)) ≤ k`), so `i, j ∈ U`.
  2. Every `c ∈ L ∩ U` matched in `ν_1` or `ν_2` satisfies `rank_c(μ(c)) ≤ k` by construction of
     `B_1` and `B_2`. Hence any `c ∈ L ∩ U` participating in a `k`-blocking pair `{c, y}` must be
     unmatched in `μ` (`ν_1(c) = ν_2(c) = c`), and since `d_G(c) ≤ 2k − 1`,
     `rank_c(y) + k ≤ rank_c(c) = d_G(c) + 1 ≤ 2k` forces `rank_c(y) ≤ k`.
  3. Because `A` and `B` are independent sets in `G`, `{i, j}` cannot lie in `A × A` or `B × B`.
     Four edge types remain:
     - **`L × L`:** by (2), both `rank_i(j) ≤ k` and `rank_j(i) ≤ k`, contradicting maximality
       of `μ_0` on `U`.
     - **`A × B`** (say `i ∈ A`, `j ∈ B`): `i` is not moved by `ν_2`, so `μ(i) = ν_1(i)`. Also
       `{i, j} ∈ E(B_1)`. If `ν_1(j) = j`, then `j` is unmatched in `ν_1` and `i` strictly prefers
       `j` to `ν_1(i)`, so `{i, j}` `1`-blocks `ν_1` in `B_1`. If `ν_1(j) ≠ j`, then
       `μ(j) = ν_1(j)`, so both `i` and `j` strictly prefer each other to their `ν_1`-partners,
       again `1`-blocking `ν_1` in `B_1`.
     - **`A × L`** (say `i ∈ A`, `j ∈ L`): by (2), `ν_1(j) = j` and `rank_j(i) ≤ k`, so
       `{i, j} ∈ E(B_1)`. Since `μ(i) = ν_1(i)`, `{i, j}` `1`-blocks `ν_1` in `B_1`.
     - **`B × L`** (say `i ∈ B`, `j ∈ L`): by (2), `ν_1(j) = ν_2(j) = j` and `rank_j(i) ≤ k`.
       - If `ν_1(i) = i`, then `{i, j} ∈ E(B_2)` and `μ(i) = ν_2(i)`, so `{i, j}` `1`-blocks
         `ν_2` in `B_2`.
       - If `ν_1(i) ≠ i`, then `μ(i) = ν_1(i)` is a neighbour of `i` in `G` (crucially, NOT
         single!). Using the degree cap `d_G(i) ≤ 2k`, we obtain
         `rank_i(μ(i)) ≤ d_G(i) ≤ 2k`, so `rank_i(j) + k ≤ rank_i(μ(i)) ≤ 2k` forces
         `rank_i(j) ≤ k`. Together with `rank_j(i) ≤ k`, `{i, j}` is a mutual-top-`k` edge inside
         `U`, contradicting maximality of `μ_0`.

Part (2) is the specialization of Part (1) when `Δ(G) ≤ 2k`. For Part (3), each vertex `(i, j)` of
`K_{a_0,…,a_{r-1}}` has degree `N − a_i` (`completeMultipartite_degree`); coloring part `i_0`
`true` and all other parts `false` puts `H ⊆ P_{i_0} ⊔ P_{i_1}`, which is bipartite with degree
cap `N − a_{i_1} ≤ 2k` on `P_{i_1}`. Taking `r = 3`, `i_0 = 0`, `i_1 = 1` gives
`K(K_{a,b,c}) ≤ k` whenever `a + c ≤ 2k` and `a + b < 2k`. ∎

**Sharpness & reach:**
- Setting `B = ∅` recovers Theorem 11 (`HighDegIndep`). Across all `12,111` connected graphs on
  `3 ≤ n ≤ 8` vertices at `k = 2`, Theorem 27(1) settles `3,464` graphs (`0` violations),
  including `719` non-bipartite graphs (`27` on `n = 7` and `692` on `n = 8`, all `K = 2`) not
  covered by `Bipartite`, `Upper`, `TwoHighDeg`, `HighDegIndep`, or `VertexCover` (**COMPUTED**).
- Theorem 27(2) is sharp for `2`-colorability of `{v : d_G(v) = 2k}` at every `k ≥ 1`: every
  `2k`-regular graph with `K(G) = k + 1` (such as `K_3` at `k = 1`, `K_5` at `k = 2`, `K_{3,3,3}`
  at `k = 3`, and `Tight.G k` / `SmallTight.G k` for general `k`) has non-bipartite
  degree-`2k` subgraph. Whether the one-sided degree cap `d_G(b) ≤ 2k` on `B` in Part (1) can be
  dropped altogether remains open (`0` counterexamples on `n ≤ 8` at `k = 2`, **COMPUTED**).
- For complete tripartite graphs at `k = 3`, Theorem 27(3) gives pure Lean proofs of
  `K(K_{2,3,4}) ≤ 3` and `K(K_{1,3,5}) ≤ 3` (matching the earlier SAT/LRAT upper bounds in
  Section 11 with no computer search), and is sharp against `K(K_{3,3,3}) = 4` (`a + c = a + b = 6`,
  failing `a + b < 6`).

Lean: `RoommatesGraph/HighDegBipartite.lean`
(`Roommates.graphBound_of_highDeg_bipartite_asym`,
`Roommates.graphThreshold_le_of_highDeg_bipartite_asym`,
`Roommates.graphBound_of_maxDeg_bipartite`,
`Roommates.graphThreshold_le_of_maxDeg_bipartite`,
`Roommates.completeMultipartite_degree`,
`Roommates.graphBound_completeMultipartite_of_two_large_parts`,
`Roommates.graphThreshold_completeMultipartite_le_of_two_large_parts`,
`Roommates.graphThreshold_completeTripartite_le_of_sum_le`).

---

## 26. Theorem 28: bipartite extension, large-independent-set vertex covers, and even-order `|V| − 5` stability [LEAN + HAND]

**Theorem 28.** Let `G = (V, E)` be a finite simple graph and `k ≥ 1`.

1. *(Large-independent-set vertex cover bound.)* Suppose `A ⊆ V` is a vertex cover of `G` such
   that `d_G(a) ≤ 2k` for all `a ∈ A`, and whenever `a ∈ A` has `d_G(a) = 2k` and at least one
   neighbor in `A`, we have `|N_G(a) \ A| ≥ |A|`. (Vertices outside `A` may have arbitrary degree.)
   Then `K(G) ≤ k`.
2. *(Even-order `|V| − 5` bound without max-degree `K_3 ⊔ K_1`.)* Suppose `|V|` is even,
   `|V| − 5 ≤ d_G(v) ≤ 2k` for all `v ∈ V`, and `G` contains no four vertices `a, b, c, d` with
   `d_G(a) = d_G(b) = d_G(c) = 2k`, `{a, b, c}` a triangle, and `d` non-adjacent to `a, b, c`.
   Then `K(G) ≤ k`.
3. *(Claw-free complement corollary.)* Every even-order graph with `|V| − 5 ≤ d_G(v) ≤ 2k` whose
   complement `G^c` is claw-free (no induced `K_3 ⊔ K_1` in `G`) satisfies `K(G) ≤ k`.
4. *(Order `2k + 4` near-regular specialization.)* Every graph on `|V| = 2k + 4` vertices with
   `2k − 1 ≤ d_G(v) ≤ 2k` and no degree-`2k` `K_3 ⊔ K_1` satisfies `K(G) ≤ k`.

*Proof.* We first establish two general bipartite-extension lemmas for a maximal mutual-top-`k`
matching `μ_0` (`U := {x : μ_0(x) = x}`):

- **Bipartite-unmatched extension (`isKStable_union_of_bipartite_unmatched`):** If `G[U]` is
  bipartite, let `ν` be a `1`-stable matching of `G[U]` under the induced profile (`Bipartite.lean`).
  Since every `μ_0`-matched vertex has rank `≤ k` and `k ≥ 1`, no edge touching `V \ U` can
  `k`-block `μ_0 ∪ ν`, and any `k`-blocking edge inside `U` would `1`-block `ν` in `G[U]`.
- **Bipartite-cover extension (`isKStable_union_of_bipartite_cover_edges`):** If `A ⊆ U` has
  `B := U \ A` independent, `d_G(a) ≤ 2k` for all `a ∈ A` with a neighbor in `A`, and
  `|N_G(a) ∩ B| ≥ |A|` whenever `a ∈ A` has `d_G(a) = 2k` and a neighbor in `A`, take a `1`-stable
  matching `ν` of the bipartite cross-graph `G[A, B]`. Any `a ∈ A` with `|N_G(a) ∩ B| ≥ |A|` must
  be matched by `ν`: if `ν(a) = a`, every `b ∈ N_G(a) ∩ B` would have to be matched by `ν` into
  `A \ {a}` (else `{a, b}` `1`-blocks `ν`), contradicting `|N_G(a) ∩ B| ≥ |A| > |A \ {a}|`. Then
  `μ_0 ∪ ν` is `k`-stable: cross-edges `{a, b}` cannot `k`-block by `1`-stability of `ν`, `B` is
  independent, and any internal edge `{a, a'}` inside `A` is not mutual-top-`k` (maximality of
  `μ_0`), so one endpoint (say `a`) ranks `a'` strictly above `k`, and because `a` either has
  `d_G(a) < 2k` or is matched in `ν` (so `rank_a(μ(a)) ≤ d_G(a) ≤ 2k`), `a` cannot gain `k`.

Part (1) follows by taking a maximal mutual-top-`k` matching `μ_0` inside `G[A]` and extending via
`ν` on the bipartite graph `G[A', V \ A]` (`A' := {a ∈ A : μ_0(a) = a}`), using the same
pigeonhole argument `|N_G(a) \ A| ≥ |A| ≥ |A'| > |A' \ {a}|`.

For Part (2), fix a profile `p` and a maximal mutual-top-`k` matching `μ_0` with unmatched set `U`
(`|U|` even) and `R := {u ∈ U : d_G(u) = 2k}`. If `|U| ≤ 2`, `G[U]` is bipartite, so the
bipartite-unmatched extension finishes. Otherwise `|U| ≥ 4`; since `|V|` is even and
`|V| − 5 ≤ d_G(v) ≤ 2k`, we have `|V| ≤ 2k + 4`, whence every `v ∈ U` has `≥ |U| − 5` neighbors
in `U` and every `u ∈ R` has `≥ |U| − 4` neighbors in `U`:

- **`|U| ≥ 8` (`even_ge_eight_exists_R_cover`):** Choose a matching `ν` in `G[U]` maximizing
  `|V(ν) ∩ R| ⋅ (|V| + 1) + |V(ν)|`. If some `u_0 ∈ R` is unmatched, the unmatched set
  `F = U \ V(ν)` has even size `≥ 2` and is independent, so pick `v_0 ∈ F \ {u_0}`. Both
  `N_U(u_0)` and `N_U(v_0)` lie in `M = V(ν)`, giving `|M| ≥ |U| − 4` and `|F| ∈ {2, 4}`. If
  `|F| = 4`, then `N_U(u_0) = M` and `|N_U(v_0)| ≥ |U| − 5 ≥ 3 > 0`, yielding a length-3
  augmenting path `v_0 − x − ν(x) − u_0`. If `|F| = 2`, `A_1 = N_U(u_0) ⊆ M` (`|A_1| ≥ |U| − 4`)
  and `A_2 = ν(N_U(v_0)) ⊆ M` (`|A_2| ≥ |U| − 5`) satisfy
  `|A_1| + |A_2| ≥ 2|U| − 9 > |U| − 2 = |M|` (as `|U| ≥ 8`), so `A_1 ∩ A_2 ≠ ∅`, again yielding an
  augmenting path. Thus `ν` covers `R` and Theorem 9 (`isKStable_union_of_covers_highDeg`) applies.
- **`|U| = 6` (`even_six_case`):** Take the same lexicographically optimal matching `ν` in `G[U]`.
  If `u_0 ∈ R` is unmatched, `|N_U(u_0)| ≥ 2` and `|N_U(v)| ≥ 1` force `|M| = 4` (if `|M| = 2`,
  `N_U(u_0) = M` and any neighbor of `v_0 ∈ F \ {u_0}` augments). Write `F = {u_0, v_0}`
  (non-adjacent). If `u_0` is adjacent to both ends of some matched edge `{x, ν(x)}`, then neither
  `x` nor `ν(x)` can lie outside `R` (else swapping `{x, ν(x)}` for `{u_0, ν(x)}` strictly raises
  `|V(ν) ∩ R|`), and `v_0` cannot be adjacent to `x` or `ν(x)` (augmenting path), producing a
  degree-`2k` `K_3 ⊔ K_1`, contradiction. Otherwise `u_0` is adjacent to one endpoint `x_1, x_2` of
  each matched edge `{x_1, y_1}, {x_2, y_2}`, `v_0` is non-adjacent to `y_1, y_2` and adjacent to
  some `x_i`. If `y_1 ∼ y_2`, `{(v_0, x_i), (u_0, x_{3−i}), (y_1, y_2)}` is a perfect matching of
  `U` covering `R`. If `y_1 ≁ y_2`, then `A = {x_1, x_2}` has `B = {u_0, v_0, y_1, y_2}`
  independent and `|N_B(x_i)| ≥ 2 = |A|` (`u_0, y_i ∈ N_B(x_i)`), so the bipartite-cover extension
  applies! (Notice that `K_3 ⊔ K_3` is handled directly inside this `|U| = 6` case: two triangles
  have a `3`-edge perfect matching!)
- **`|U| = 4` (`even_four_case`):** Either `G[U]` has a `2`-edge perfect matching (covering `R`),
  or `G[U]` contains a triangle `{a, b, c}` with `d` isolated (then some vertex of `{a, b, c}` is
  not in `R` by the no-max-degree-`K_3 ⊔ K_1` hypothesis, so a single edge covers all non-isolated
  `R`-vertices), or `G[U]` is triangle-free with no `2`-edge matching, hence a star plus isolated
  vertices (bipartite), so the bipartite-unmatched extension applies.

Parts (3) and (4) are immediate specializations of Part (2). ∎

**Sharpness & reach:**
- Part (2) strictly generalizes both Theorem 20 (`EvenDense4.lean`) and Theorem 26
  (`EvenDense4MaxDeg.lean`): it lowers the even-order minimum-degree threshold from `|V| − 4` to
  `|V| − 5` and eliminates the `K_3 ⊔ K_3` hypothesis completely. Across all `12,111` connected
  graphs on `3 ≤ n ≤ 8` vertices, Part (1) covers `89 / 1,682 / 10,571` graphs at `k = 1, 2, 3`
  with `0` violations, and Part (2) covers `4 / 156 / 2,176` even-order graphs at `k = 1, 2, 3`
  (and `6 / 110 / 2,525` graphs by order `n = 4, 6, 8` when evaluated at `k = ⌈Δ(G)/2⌉`) with
  `0` violations, as well as all `6` claw-free `8`-regular `12`-vertex graphs from
  `tools/certify_n12_reg8.py` (**COMPUTED**).

Lean: `RoommatesGraph/EvenDense5.lean`
(`Roommates.isKStable_union_of_bipartite_unmatched`,
`Roommates.isKStable_union_of_bipartite_cover_edges`,
`Roommates.graphBound_of_vertexCover_large_indep`,
`Roommates.graphThreshold_le_of_vertexCover_large_indep`,
`Roommates.graphBound_of_even_minDeg_sub_five_no_maxDeg_claw`,
`Roommates.graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw`,
`Roommates.graphBound_of_even_minDeg_sub_five_clawFree`,
`Roommates.graphThreshold_le_of_even_minDeg_sub_five_clawFree`,
`Roommates.graphThreshold_le_of_order_twoK_add_four_minDeg_sub_five_no_maxDeg_claw`).

---

## 27. Theorem 29: sharpness of Theorems 8 and 27 for all `k ≥ 1` [LEAN + HAND]

Theorem 8 (`TwoHighDeg.lean`) shows that `Δ(G) ≤ 2k` and `|{v : d_G(v) = 2k}| ≤ 2` imply
`K(G) ≤ k`. Theorem 27 (`HighDegBipartite.lean`) generalizes this to: if `Δ(G) ≤ 2k` and
`G[R]` is bipartite on `R = {v : d_G(v) = 2k}`, then `K(G) ≤ k`. Theorem 29 proves that both
hypotheses are exact for every `k ≥ 1` (and even for connected **even-order** graphs for every
`k ≥ 2`), and that bipartiteness of `G[R]` cannot be relaxed to triangle-freeness or to any
forbidden finite family of odd cycles.

**Theorem 29 (`HighDegSharp.lean`).**
1. *(Odd-cycle sharpness for every `k ≥ 1, m ≥ 1`.)* For every `k ≥ 1` and `m ≥ 1`, there exists
   a connected graph `G` with `Δ(G) ≤ 2k`, `|{v : d_G(v) = 2k}| = 2m + 1`, induced maximum-degree
   subgraph `G[{v : d_G(v) = 2k}] ≅ C_{2m+1}`, and `K(G) = k + 1`
   (`exists_connected_oddCycle_maxDeg_graphThreshold_eq`).
2. *(Even-order odd-cycle sharpness for every `k ≥ 2, m ≥ 1`.)* For every `k ≥ 2` and `m ≥ 1`,
   the same holds with `2 ∣ |V(G)|` (`exists_connected_even_oddCycle_maxDeg_graphThreshold_eq`).
3. *(Exact sharpness of Theorem 8 for every `k ≥ 1` and even order for every `k ≥ 2`.)* Setting
   `m = 1` gives connected graphs with `Δ(G) ≤ 2k`, `|{v : d_G(v) = 2k}| = 3`, and `K(G) = k + 1`
   for all `k ≥ 1` (`exists_connected_three_maxDeg_graphThreshold_eq`), and of even order for all
   `k ≥ 2` (`exists_connected_even_three_maxDeg_graphThreshold_eq`). Note that at `k = 1`, no
   connected even-order graph with `Δ ≤ 2` has `K > 1` (every connected even graph with `Δ ≤ 2`
   is a path or even cycle, hence bipartite), so `k ≥ 2` is exact for the even-order statement.
4. *(Triangle-free `G[R]` does not suffice for any `k ≥ 1`.)* Setting `m = 2` (`G[R] ≅ C_5`) gives
   connected graphs with `Δ(G) ≤ 2k`, no triangle of degree-`2k` vertices, and `K(G) = k + 1` for
   every `k ≥ 1` (`exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq`).

**Proof.** For `k = 1` (`withLeaf = false`), `2k − 2 = 0` so `sharpGraph 1 m false` is simply
the odd cycle `C_{2m+1}` (`2`-regular, connected, `K(C_{2m+1}) = 2`). For `k ≥ 2`, construct a
`2k`-vertex blocker gadget `H_k` on `{root} ⊔ {x_0, …, x_{k-2}} ⊔ {y_0, …, y_{k-2}} ⊔ {yLast}`:
* `root` is adjacent to `core s`, all `x_i`, and all `y_j` (degree `2k − 1`);
* each `x_i` is adjacent to `root`, all `y_j`, and `yLast` (degree `k + 1 ≤ 2k − 1`);
* `{y_0, …, y_{k-2}, yLast}` forms a clique `K_k`, with each `y_j` also adjacent to `root` and
  all `x_i` (degree `2k − 1`), and `yLast` adjacent to all `x_i` and `y_j` (degree `2k − 2`, or
  `2k − 1` when an optional degree-`1` parity leaf is attached to `yLast` in copy `(0, 0)`).

Attach `2k − 2` disjoint copies of `H_k` to each vertex `core s` (`s ∈ Fin (2m + 1)`) of an odd
cycle `C_{2m+1}`. Every `core s` has degree `2 + (2k − 2) = 2k`, while every non-core vertex has
degree `≤ 2k − 1`. Total order is `(2m + 1)(1 + (2k − 2)(2k))` (odd, `27` at `k = 2, m = 1`),
or `+ 1` (even, `28` at `k = 2, m = 1`) when the parity leaf is attached.

In the profile `sharpProfile`:
* `root` ranks `x_0, …, x_{k-2}` at `1, …, k − 1`, `y_0, …, y_{k-2}` at `k, …, 2k − 2`, and
  `core s` last at `2k − 1`.
* Each `x_i` ranks `root` at `1`, `y_0, …, y_{k-2}` at `2, …, k`, and `yLast` at `k + 1`.
* Each `y_j` ranks `yLast` at `1`, the other `y_{j'}` at `2, …, k − 1`, `root` at `k`, and
  `x_0, …, x_{k-2}` at `k + 1, …, 2k − 1`.
* `yLast` ranks `y_0, …, y_{k-2}` at `1, …, k − 1`, `x_0, …, x_{k-2}` at `k, …, 2k − 2`, and
  (if present) the parity leaf at `2k − 1`.
* `core s` ranks `core (s + 1)` at `1`, `k − 1` gadget roots at `2, …, k`, `core (s − 1)` at
  `k + 1`, and the remaining `k − 1` gadget roots at `k + 2, …, 2k`.

If a `k`-stable matching `μ` matched `root` to `core s`, then `root` would `k`-prefer every `x_i`
to `core s` (`(i + 1) + k ≤ 2k − 1`), forcing every `x_i` to match at rank `≤ k` (neither single
nor `yLast` nor `root`), hence into `{y_0, …, y_{k-2}}`. By pigeonhole on `Fin (k − 1)`, every
`y_j` matches some `x_i` (rank `≥ k + 1`), so `y_0` `k`-prefers `yLast` (rank `1`) to `μ(y_0)`.
Meanwhile `yLast` cannot match any `x_i` or `y_j`, so `yLast` is single or matched to the parity
leaf (rank `≥ 2k − 1 ≥ 1 + k`), whence `{y_0, yLast}` `k`-blocks `μ`. Thus `μ` restricts to an
involution on the odd cycle `C_{2m+1}`, which has a fixed point `core s_0`; then
`{core s_0, core (s_0 − 1)}` `k`-blocks `μ`. Therefore `¬ GraphBound G k`, and `Δ(G) ≤ 2k` gives
`K(G) = k + 1`. ∎

Lean: `RoommatesGraph/HighDegSharp.lean`
(`Roommates.HighDegSharp.graphThreshold_sharpGraph`,
`Roommates.exists_connected_oddCycle_maxDeg_graphThreshold_eq`,
`Roommates.exists_connected_even_oddCycle_maxDeg_graphThreshold_eq`,
`Roommates.exists_connected_three_maxDeg_graphThreshold_eq`,
`Roommates.exists_connected_even_three_maxDeg_graphThreshold_eq`,
`Roommates.exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq`).

---

## 28. Theorem 30: exact threshold `K(K_{3,3,3}) = 4` and complete tripartite sharpness [LEAN + HAND]

Theorem 19 (`EvenMultipartite.lean`) proved `K(K_{2m,2m,2m}) = 2m` for all even `2m ≥ 2`, while
Theorem 27 (`HighDegBipartite.lean`) proved `K(K_{a,b,c}) ≤ k` whenever `a + c ≤ 2k` and
`a + b < 2k` (covering `K_{2,3,4}` and `K_{1,3,5}` at `k = 3`). Previously `K(K_{3,3,3}) = 4`
rested on a computed SAT witness (`tools/data/r9_witnesses.txt`). Theorem 30 establishes
`K(K_{3,3,3}) = 4` in pure Lean via an explicit `3`-fold cyclically symmetric profile and a short
domino refutation, upgrading `K(K_{3,3,3}) = 4` from COMPUTED to LEAN + HAND and determining exact
thresholds for an additional family of complete tripartite graphs.

**Theorem 30 (`OddTripartiteThree.lean`).**
1. `K(K_{3,3,3}) = 4` (`graphThreshold_completeTripartite_three` and
   `graphThreshold_completeMultipartite_three`).
2. For all `a, b, c ≥ 3`, `K(K_{a,b,c}) ≥ 4`
   (`four_le_graphThreshold_completeTripartite_of_ge_three`).
3. For all `a, b, c ≥ 3` with `a + c ≤ 8` and `a + b < 8` (covering `K_{3,3,4}`, `K_{3,3,5}`,
   `K_{3,4,4}`, `K_{3,4,5}`), `K(K_{a,b,c}) = 4` (`graphThreshold_completeTripartite_eq_four`).

**Proof.** On `completeTripartite 3` (`Fin 3 × Fin 3`), label part `s ∈ Fin 3` by
`p s = (s, 0)`, `x (s + 2) = (s, 1)`, `y (s + 1) = (s, 2)` (so `x s ∈ A_{s+1}`, `y s ∈ A_{s+2}`
are mates) and define the `3`-fold shift-invariant preference lists:
* `p s`: `[p (s+1), x s, x (s+1), p (s+2), y (s+2), y s]`,
* `x s`: `[y s, y (s+1), x (s+2), p s, x (s+1), p (s+2)]`,
* `y s`: `[x s, y (s+1), p s, x (s+2), y (s+2), p (s+1)]`.

Suppose `μ` is `3`-stable. Because `|V| = 9` is odd, `μ` has a fixed point; conjugating by the
cyclic shift `(r, j) ↦ (r + 1, j)` (which preserves `G` and `rank`), we may assume the fixed
point is `p 0`, `x 0`, or `y 0`:
* **If `μ(p 0) = p 0`:** `{p 0, p 2}` forces `μ(p 2) ∈ {x 2, x 0}`.
  - If `μ(p 2) = x 2`, then `{x 2, y 2}` forces `μ(y 2) = y 0`, `{x 0, y 0}` forces
    `μ(x 0) = y 1`, and `{x 1, y 1}` forces `μ(x 1) ∈ {y 1, y 2, x 0}`, all unavailable.
  - If `μ(p 2) = x 0`, then `{x 0, y 0}` forces `μ(y 0) = y 1`, `{x 1, y 1}` forces
    `μ(x 1) = y 2`, and `{x 2, y 2}` forces `μ(x 2) ∈ {y 2, y 0, x 1}`, all unavailable.
* **If `μ(x 0) = x 0`:** `{x 0, y 0}` forces `μ(y 0) ∈ {y 1, p 0}`. If `μ(y 0) = p 0`, then
  `{x 0, p 0}` `3`-blocks `μ`; if `μ(y 0) = y 1`, the same chain forces `μ(x 1) = y 2`,
  contradicting `x 2`.
* **If `μ(y 0) = y 0`:** `{x 0, y 0}` forces `μ(x 0) ∈ {y 1, x 2}`. If `μ(x 0) = x 2`, then
  `{y 0, x 2}` `3`-blocks `μ`; if `μ(x 0) = y 1`, `{x 1, y 1}` forces `μ(x 1) = y 2`,
  contradicting `x 2`.

Thus `¬ GraphBound (completeTripartite 3) 3`; since `Δ = 6`, `K(K_{3,3,3}) = 4`. Parts (2) and
(3) follow from `GraphBound.of_injective` (`K_{3,3,3} ↪ K_{a,b,c}`) and Theorem 27
(`graphThreshold_completeTripartite_le_of_sum_le`). ∎

Lean: `RoommatesGraph/OddTripartiteThree.lean`
(`Roommates.graphThreshold_completeTripartite_three`,
`Roommates.graphThreshold_completeMultipartite_three`,
`Roommates.four_le_graphThreshold_completeTripartite_of_ge_three`,
`Roommates.graphThreshold_completeTripartite_eq_four`).

---

## 29. Theorem 31: even-order joins of arbitrary bipartite graphs [LEAN + HAND]

Theorem 19 (`EvenMultipartite.lean`) proved `K(G) ≤ k` for every even-order complete multipartite
graph `G = \overline{K_{a_1}} ∨ ⋯ ∨ \overline{K_{a_r}}` with `Δ(G) ≤ 2k`. Theorem 31 replaces
every edgeless part by an **arbitrary bipartite graph**.

**Theorem 31 (`EvenBipartiteJoin.lean`).** Let `G` be an even-order finite simple graph with
`Δ(G) ≤ 2k` (`k ≥ 1`) admitting a partition `c : V → β` with `c(u) ≠ c(v) ⇒ uv ∈ E(G)` such that
each induced part `G[c⁻¹(b)]` is bipartite. Then `K(G) ≤ k`. In particular:
1. For any two bipartite graphs `G₁, G₂` with `|V(G₁)| + |V(G₂)|` even and
   `Δ(G₁ ∨ G₂) ≤ 2k`, `K(G₁ ∨ G₂) ≤ k` (`graphThreshold_joinGraph_le_of_even_bipartite`,
   `graphThreshold_le_of_even_two_bipartite_join`).
2. Every even-order `4`-colorable graph whose color pairs `{0,1}` and `{2,3}` are complete to each
   other with `Δ(G) ≤ 2k` satisfies `K(G) ≤ k`
   (`graphThreshold_le_of_even_four_coloring_cross_complete`).

*Proof.* Take a maximal mutual-top-`k` matching `μ₀`; its unmatched set `U` has even order `2m`.
If every part `U ∩ c⁻¹(b)` has size `≤ m`, induction on `m` (peeling one vertex from each of two
largest parts) gives a perfect matching `ν` of `G[U]`, and `μ₀ ∪ ν` is `k`-stable. Otherwise some
part `U₁ = U ∩ c⁻¹(b₀)` has `|U₁| > |U₂|` where `U₂ = U \ U₁`. Since `G[U₁]` is bipartite,
Gale–Shapley on the induced preference order yields a `1`-stable matching `ν₁` of `G[U₁]` leaving
an independent set `I ⊆ U₁` such that every `ν₁`-matched `x ∈ U₁ \ I` strictly prefers `ν₁(x)` to
every `G`-neighbor in `I`. If `|I| ≤ |U₂|`, then `|U₂| − |I|` is even and `< |U₁ \ I|`; deleting
`(|U₂| − |I|)/2` edges of `ν₁` and matching the resulting `|U₂|` uncovered vertices of `U₁`
bijectively to `U₂` gives a perfect matching of `G[U]`. If `|I| > |U₂|`, greedily covering `U₂`
into `I` gives `ν₂` such that every `b ∈ U₂` strictly prefers `ν₂(b)` to every `ν₂`-unmatched
vertex of `I`; then `μ₀ ∪ ν₁ ∪ ν₂` is `k`-stable (no pair in `I` is adjacent; no `U₁ \ I` or `U₂`
vertex prefers an unmatched vertex of `I`; and any two `ν`-matched vertices have rank `≤ Δ ≤ 2k`,
contradicting maximality of `μ₀`). ∎

Even parity is sharp via Theorem 30 (`K(K_{3,3,3}) = 4`). On the `n ≤ 8` census, Theorem 31 covers
`6 / 172 / 308` even graphs at `k = 1, 2, 3` (`5 / 164 / 288` non-multipartite), and covers
infinite `2k`-regular non-multipartite families up to order `4k` such as `C_{2m} ∨ C_{2m}`
(`|V| = 4k − 4`, `k = m + 1`).

Lean: `RoommatesGraph/EvenBipartiteJoin.lean`
(`Roommates.graphBound_of_even_bipartite_join`,
`Roommates.graphThreshold_le_of_even_bipartite_join`,
`Roommates.graphThreshold_le_of_even_two_bipartite_join`,
`Roommates.graphThreshold_joinGraph_le_of_even_bipartite`,
`Roommates.graphThreshold_le_of_even_four_coloring_cross_complete`).

---

## 30. Theorem 32: `α(G) ≤ 2` elementary Sumner dichotomy and co-bipartite / disconnected bounds [LEAN + HAND]

Whereas Theorems 18, 20, 26, and 28 required strong minimum-degree lower bounds
(`|V| − 3`, `|V| − 4`, `|V| − 5`), Theorem 32 replaces minimum degree entirely by bounded
independence number `α(G) ≤ 2` (equivalently, triangle-free complement `G^c`), using a
self-contained augmenting-path proof without Tutte's theorem.

**Theorem 32 (`EvenAlphaTwo.lean`).**
1. *(Elementary Sumner dichotomy for `α ≤ 2`.)* Every even-order subset `S ⊆ V(G)` with
   `α(G[S]) ≤ 2` either admits a perfect matching in `G[S]` or partitions into two disjoint odd
   cliques `A ⊔ B` with no edges between `A` and `B` (`even_alpha_le_two_dichotomy`). In
   particular, every connected even-order graph with `α(G) ≤ 2` has a perfect matching
   (`exists_pm_of_connected_even_alpha_le_two`).
2. *(Even-order `α(G) ≤ 2` without max-degree `K_3 ⊔ K_1`.)* Let `G` be an even-order graph with
   `Δ(G) ≤ 2k` (`k ≥ 1`), `α(G) ≤ 2`, and no `4`-vertex induced `K_3 ⊔ K_1` whose three triangle
   vertices all have degree `2k`. Then `K(G) ≤ k`
   (`graphBound_of_even_alpha_le_two_no_maxDeg_claw`,
   `graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw`). In particular, this holds for all
   even-order co-bipartite graphs without max-degree `K_3 ⊔ K_1`
   (`graphThreshold_le_of_even_coBipartite_no_maxDeg_claw`).
3. *(Disconnected `α(G) ≤ 2` for `k ≥ 3`.)* For every `k ≥ 3`, every disconnected graph `G` (even
   or odd order) with `α(G) ≤ 2` and `Δ(G) ≤ 2k` satisfies `K(G) ≤ k`
   (`graphThreshold_le_of_disconnected_alpha_le_two`). This is sharp at `k = 1` (`K_3 ⊔ K_3`,
   `K = 2`) and `k = 2` (`K_5 ⊔ K_5`, `K = 3`).

*Proof.*
For (1), take a maximum acceptable matching `ν` of `G[S]` leaving an even independent set `W`. If
`W ≠ ∅`, then `α(G[S]) ≤ 2` forces `W = {u, v}` with `uv ∉ E(G)`. Every matched vertex is adjacent
to `u` or `v`, and no matched pair `(x, ν(x))` can have `u ~ x` and `v ~ ν(x)` (which would give a
length-3 augmenting path `u − x − ν(x) − v`). Setting `A = {u} ∪ (N(u) ∩ M)` and
`B = {v} ∪ (N(v) ∩ M)` partitions `S` into two odd sets. Any edge `ab` between `A \ {u}` and
`B \ {v}` would produce a length-5 augmenting path `u − ν(a) − a − b − ν(b) − v`, contradicting
maximality of `ν`; thus `E(A, B) = ∅`. Applying `α(G[S]) ≤ 2` with `v ∈ B` (resp. `u ∈ A`) forces
both `A` and `B` to be cliques.

For (2), take a maximal mutual-top-`k` matching `μ₀` leaving even `U` and apply (1) to `G[U]`. If
`G[U]` has a perfect matching `ν`, then `μ₀ ∪ ν` is `k`-stable. Otherwise `G[U] = A ⊔ B` is two
disjoint odd cliques. If `|A| = 1`, its sole vertex is isolated in `G[U]`; if `|A| ≥ 3`, pick any
`b₀ ∈ B`: since `G` has no degree-`2k` `K_3 ⊔ K_1`, at most two vertices of `A` have degree `2k`,
so some `a* ∈ A` has degree `< 2k` and the even clique `A \ {a*}` has a perfect matching `ν_A`.
Matching `B` symmetrically and combining `ν = ν_A ∪ ν_B` covers every non-isolated degree-`2k`
vertex of `G[U]`, so `μ₀ ∪ ν` is `k`-stable.

For (3), a disconnected `α(G) ≤ 2` graph with `Δ(G) ≤ 2k` partitions into two cliques of orders
`≤ 2k + 1` with no cross edges, embedding into `K_{2k+1} ⊔ K_{2k+1}`; for `k ≥ 3`,
`K(K_{2k+1}) = k`, so `GraphBound.disjointUnion` and `GraphBound.of_injective` give `K(G) ≤ k`. ∎

Lean: `RoommatesGraph/EvenAlphaTwo.lean`
(`Roommates.even_alpha_le_two_dichotomy`,
`Roommates.exists_pm_of_connected_even_alpha_le_two`,
`Roommates.graphBound_of_even_alpha_le_two_no_maxDeg_claw`,
`Roommates.graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw`,
`Roommates.graphThreshold_le_of_even_coBipartite_no_maxDeg_claw`,
`Roommates.graphThreshold_le_of_disconnected_alpha_le_two`).

## 31. Theorem 33: degree-`≥ k` core bounds and split-graph thresholds [LEAN + HAND]

Let `H = {v ∈ V(G) : d_G(v) ≥ k}` be the degree-`≥ k` core of `G`. Every vertex `w ∉ H` has
`d_G(w) < k`, so `rank_w(μ(w)) ≤ d_G(w) + 1 ≤ k` in every acceptable matching `μ`: vertices
outside `H` can never participate in a `k`-blocking pair, whether matched or single.

**Theorem 33 (`CoreClique.lean`).** Let `G` be a finite simple graph of arbitrary order (even or
odd) with `Δ(G) ≤ 2k`, and let `H = {v : d_G(v) ≥ k}`.

1. *(Near-clique core.)* If `k ≥ 1`, `|H| ≤ 2k`, and every `u ∈ H` has at most one non-neighbor
   in `H`, then `K(G) ≤ k` (`graphBound_of_core_nonAdj_le_one`,
   `graphThreshold_le_of_core_nonAdj_le_one`). In particular, if `H` is a clique of size `≤ 2k`,
   then `K(G) ≤ k` (`graphThreshold_le_of_core_clique`).
2. *(Unconditional `k ≥ 3` core-clique bound.)* If `k ≥ 3` and `H` is a clique (of any size),
   then `K(G) ≤ k` (`graphThreshold_le_of_core_clique_of_three_le`). Sharp at `k = 1` (`K_3`)
   and `k = 2` (`K_5`).
3. *(Split graphs with low-degree independent set.)* If `k ≥ 1` and `G` is a split graph
   `V = C ⊔ I` (`C` a clique of size `≤ 2k`, `I = Cᶜ` an independent set) with `d_G(y) < k` for
   all `y ∈ I`, then `K(G) ≤ k` (`graphThreshold_le_of_split_small_indep_deg`).
4. *(Split graphs with clique size `≤ k + 1`.)* If `k ≥ 2` and `G` is a split graph `V = C ⊔ I`
   with `|C| ≤ k + 1` (no degree bound on `I`, arbitrary order), then `K(G) ≤ k`
   (`graphThreshold_le_of_split_clique_le_add_one`). Sharp on `k ≥ 2` at `k = 1` (`K_3`,
   `|C| = 2`) and on `|C| ≤ k + 1` at `k = 2` (`K_5`, `|C| = 4`).

*Proof.*
For (1), choose a mutual-top-`k` matching `μ_0` maximizing `(|matched(μ_0)|, |matched(μ_0) ∩ H|)`
lexicographically, and set `S = {x ∈ H : μ_0(x) = x}`. Every vertex outside `S` is either
`μ_0`-matched (`rank ≤ k`) or outside `H` (`< k`-immune), so any `k`-blocking pair of an
extension of `μ_0` lies inside `S`.
- If `|S| ≤ 1`, or `|S| = 2` with no edge, `μ_0` itself is `k`-stable.
- If `|S| ≥ 2` is even (with an edge when `|S| = 2`), induction on `|S|` yields a perfect
  matching `ν` of `G[S]`, so `μ_0 ∪ ν` is `k`-stable.
- If `|S| = 3` and `S` has a non-edge `{a, b}`, the third vertex `c` is adjacent to both `a, b`;
  matching `c` to whichever of `a, b` it ranks better gives a `k`-stable matching.
- Otherwise `|S| ≥ 3` is odd and deleting any `u_0 ∈ S` leaves an even set admitting a perfect
  matching `ν'`. If some `u_0 ∈ S` has `d_G(u_0) < 2k`, leaving `u_0` single gives
  `rank_{u_0}(u_0) ≤ 2k`, so `μ_0 ∪ ν'` is `k`-stable. If every `u ∈ S` has `d_G(u) = 2k`,
  `|H \ {u_0}| ≤ 2k − 1 < d_G(u_0)` forces a neighbor `w ∉ H` of `u_0`:
  - if `w` is `μ_0`-unmatched, matching `(u_0, w)` and `ν'` covers `S`;
  - if `w` is `μ_0`-matched to `y ∉ H`, deleting `(w, y)` leaves `y` (`< k`-immune) single while
    matching `(u_0, w)` and `ν'` covers `S`;
  - if `w` is `μ_0`-matched to `y ∈ H`, then `T = S ∪ {y} ⊆ H` has even size `|S| + 1 ≥ 4` and
    admits a perfect matching `ν`; deleting `(w, y)` and adding `ν` is `k`-stable because any
    `k`-blocking pair `(y, j)` with `j ∈ S` would have both ranks `≤ k`, allowing `μ_0` to swap
    `(w, y)` for `(j, y)` and strictly increase `|matched ∩ H|` at the same matching size.

For (2), if `|H| > 2k`, every `u ∈ H` has `|H| − 1 ≥ 2k = Δ(G)` neighbors inside `H`, so
`|H| = 2k + 1` and `H` is an isolated `K_{2k+1}` component; since `k ≥ 3`, `K(K_{2k+1}) = k`
(`graphBound_top`), while every vertex of `Hᶜ` has degree `< k` (so the empty matching is
`k`-stable on `G[Hᶜ]`), and `GraphBound.disjointUnion` finishes.

For (3), `d_G(y) < k` on `I` implies `H ⊆ C`, so (1) applies directly.

For (4), every `w ∈ I` has `N_G(w) ⊆ C`, hence `d_G(w) ≤ |C| ≤ k + 1 < 2k` (as `k ≥ 2`), so
every degree-`2k` vertex lies in `C`. Take a maximal mutual-top-`k` matching `μ_0` and set
`S = {x ∈ C : μ_0(x) = x}`. If `|S|` is even, a perfect matching of the clique `S` covers all
unmatched degree-`2k` vertices. If `|S|` is odd and some `u_0 ∈ S` has `d_G(u_0) = 2k`: if `u_0`
has a `μ_0`-unmatched neighbor `w ∈ I`, matching `(u_0, w)` together with a perfect matching of
`S \ {u_0}` covers `S`; otherwise every neighbor of `u_0` in `I` is `μ_0`-matched into `C \ S`,
so `2k = d_G(u_0) ≤ (|C| − 1) + (|C| − |S|) ≤ 2k + 1 − |S|`, forcing `S = {u_0}` with no
`μ_0`-unmatched neighbors of `u_0`, so `μ_0` itself is `k`-stable. ∎

Lean: `RoommatesGraph/CoreClique.lean`
(`Roommates.graphBound_of_core_nonAdj_le_one`,
`Roommates.graphThreshold_le_of_core_nonAdj_le_one`,
`Roommates.graphThreshold_le_of_core_clique`,
`Roommates.graphThreshold_le_of_core_clique_of_three_le`,
`Roommates.graphThreshold_le_of_split_small_indep_deg`,
`Roommates.graphThreshold_le_of_split_clique_le_add_one`).

## 32. Theorem 34: general vertex-cover threshold bound `K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` [LEAN + HAND]

Fanelli–Moscardelli's Theorem 1 bounds `K(G) ≤ ⌈(Δ(G) + 1) / 2⌉` in terms of maximum degree.
The following result gives a complementary general bound in terms of any vertex cover `S` and its
internal degree `Δ(G[S])`, with **no maximum-degree cap on `G`** (vertices of `S` may have
arbitrarily many neighbors in `I = V(G) \ S`).

**Theorem 34 (`VertexCoverGeneral.lean`).** Let `G` be any finite simple graph, `k ≥ 1`, and
`S ⊆ V(G)` a vertex cover (`I = V(G) \ S` an independent set).

1. *(Master vertex-cover bound.)* If `d_{G[S]}(u) + |S| ≤ 2k` for every `u ∈ S`, then `K(G) ≤ k`
   (`graphBound_of_vertexCover_internal_deg`, `graphThreshold_le_of_vertexCover_internal_deg`).
   Sharp at `2k + 1` (`K_3` at `k = 1`, `|S| = 2, d_{G[S]} = 1`).
2. *(`K(G) ≤ τ(G)`.)* If `|S| ≤ k`, then `K(G) ≤ k` (`graphThreshold_le_of_vertexCover_le`).
3. *(`|S| ≤ k + 1` with `Δ(G[S]) ≤ k − 1`.)* If `|S| ≤ k + 1` and `d_{G[S]}(u) ≤ k − 1` for all
   `u ∈ S`, then `K(G) ≤ k` (`graphThreshold_le_of_vertexCover_add_one_maxDeg`).
4. *(Near-bipartite vertex covers.)* If `|S| ≤ 2k − 1` and `d_{G[S]}(u) ≤ 1` for all `u ∈ S`
   (`G[S]` is a matching plus isolated vertices), then `K(G) ≤ k`
   (`graphThreshold_le_of_vertexCover_matching`).
5. *(Complete multipartite with one unrestricted part.)* In `K_{a_0, …, a_{r-1}}`, for any part
   `i_0` of completely unrestricted size `a_{i_0}`, letting `S_sz = ∑_{l ≠ i_0} a_l`, if
   `2 S_sz − a_j ≤ 2k` for every `j ≠ i_0`, then `K(K_{a_0, …, a_{r-1}}) ≤ k`
   (`graphThreshold_completeMultipartite_le_of_cover_parts`).
6. *(Complete tripartite independent of `c`.)* For all `a, b, c ≥ 0` (with `c` unrestricted) and
   `k ≥ 1`, if `a + 2b ≤ 2k` and `2a + b ≤ 2k`, then `K(K_{a, b, c}) ≤ k`
   (`graphThreshold_completeTripartite_le_of_two_parts`). In particular `K(K_{2, 2, c}) ≤ 3` and
   `K(K_{2m, 2m, c}) ≤ 3m` for every `c ≥ 1`, beating Theorem 1 by an unbounded gap as `c → ∞`.

*Proof.*
Let `p` be any strict profile on `G`. Choose a maximal mutual-top-`k` matching `ν_S` supported
inside `S`, and set `S' = {s ∈ S : ν_S(s) = s}`. Let `B` be the bipartite subgraph of `G` with
all edges between `S'` and `I = V \ S`, and let `μ_B` be a `1`-stable matching of `B` under the
restriction of `p` (`Bipartite.lean`, Gale–Shapley). Set `μ = ν_S ∪ μ_B`.

For any `s ∈ S'`, let `Better(s) = {x ∈ N_G(s) : rank_s(x) < rank_s(μ(s))}`, so
`rank_s(μ(s)) ≤ |Better(s)| + 1`. Partition `Better(s)` into `Better(s) ∩ S` (at most `d_{G[S]}(s)`
vertices) and `Better(s) \ S`. Every `w ∈ Better(s) \ S` is an `I`-neighbor strictly preferred by
`s` to `μ_B(s)`; by `1`-stability of `μ_B`, `w` must be matched by `μ_B` to a vertex
`μ_B(w) ∈ S' \ {s}`. Since `μ_B` is injective, `|Better(s) \ S| ≤ |S'| − 1`. Hence
`rank_s(μ(s)) ≤ d_{G[S]}(s) + |S'| ≤ d_{G[S]}(s) + |S| ≤ 2k`.

Now suppose `(i, j)` `k`-blocks `μ`. Neither endpoint can be `ν_S`-matched (rank `≤ k`), and `I`
is independent. If one endpoint lies in `S'` and the other in `I`, then `(i, j)` is a `B`-edge,
so `1`-stability of `μ_B` prevents either vertex from gaining even `1` rank simultaneously with
the other. Thus both `i, j ∈ S'`; since `rank_i(μ(i)), rank_j(μ(j)) ≤ 2k`, both `rank_i(j) ≤ k`
and `rank_j(i) ≤ k`, contradicting maximality of `ν_S`. Corollaries (2)–(6) follow immediately
by bounding `d_{G[S]}(u) + |S|` (taking `S = V \ P_{i_0}` for (5) and `i_0 = 2` for (6)). ∎

Lean: `RoommatesGraph/VertexCoverGeneral.lean`
(`Roommates.graphBound_of_vertexCover_internal_deg`,
`Roommates.graphThreshold_le_of_vertexCover_internal_deg`,
`Roommates.graphThreshold_le_of_vertexCover_le`,
`Roommates.graphThreshold_le_of_vertexCover_add_one_maxDeg`,
`Roommates.graphThreshold_le_of_vertexCover_matching`,
`Roommates.graphThreshold_completeMultipartite_le_of_cover_parts`,
`Roommates.graphThreshold_completeTripartite_le_of_two_parts`).

---

## 33. Exact sharpness of the one-sided degree cap in Theorem 27 [LEAN + HAND]

Theorem 27 (`HighDegBipartite.lean`) proves that for every `k ≥ 1`, if the high-degree induced
subgraph `G[H]` on `H = {v : d_G(v) ≥ 2k}` is bipartite (`H = A ⊔ B`) and every vertex of `B`
satisfies `d_G(v) ≤ 2k` (with no degree cap on `A`), then `K(G) ≤ k`. Here we determine whether
that one-sided degree cap on `B` can be dropped: the answer is a sharp dichotomy between `k = 1`
(no cap needed) and every `k ≥ 2` (cap strictly necessary, even with `|H| = 4`, `G[H] ≅ C_4`,
and `Δ(G) = 3k`).

**Theorem 35 (`HighDegCapSharp.lean`).**

1. *(`k = 1`: no degree cap needed.)* For any finite simple graph `G`, if the induced subgraph
   `G[{v : d_G(v) ≥ 2}]` is bipartite, then `G` itself is bipartite and hence `K(G) = 1`
   (`graphThreshold_eq_one_of_highDeg_bipartite`).
2. *(`k ≥ 2`: one-sided degree cap is strictly necessary, odd and even order.)* For every `k ≥ 2`,
   there exist connected finite simple graphs — both `capGraph k false` on `5 + 2k(11k − 11)`
   vertices and even-order `capGraph k true` on `6 + 2k(11k − 11)` vertices — such that:
   - `Δ(G) = 3k` (and `d_G(v) ≤ 3k` for every `v`);
   - the high-degree set `H = {v : d_G(v) ≥ 2k}` has size `4` and induces the bipartite graph
     `C_4 = K_{2,2}` (with one vertex of degree `3k` and one of degree `2k` on each side of
     `C_4`, and every vertex outside `H` of degree `≤ 2k − 1`); and
   - `K(G) = k + 1` (`HighDegCapSharp.graphThreshold_capGraph`,
     `exists_connected_bipartite_highDeg_graphThreshold_eq`,
     `exists_connected_even_bipartite_highDeg_graphThreshold_eq`).

*Proof.*
**(1)** Let `col : V → Bool` properly `2`-color `G[H]` where `H = {v : d_G(v) ≥ 2}`. Fix a linear
ordering `e : V ≃ Fin |V|`. Define `col' : V → Bool` by setting `col'(v) = col(v)` for `v ∈ H`;
for `v ∉ H`, `d_G(v) ≤ 1`, so if `v` has a unique neighbor `w`, set `col'(v) = !col(w)` when
`w ∈ H` and `col'(v) = decide (e(v) < e(w))` when `w ∉ H` (otherwise `false`). Every edge
`{u, v}` of `G` receives opposite colors under `col'`: if `u, v ∈ H`, by hypothesis; if one lies
in `H` and the other outside `H`, the degree-`1` endpoint has that `H`-vertex as its unique
neighbor; if both lie outside `H`, `{u, v}` is an isolated `K_2` and `e(u) < e(v)` is asymmetric.
Thus `G` is bipartite and `Bipartite.lean` gives `K(G) = 1`.

**(2)** Fix `k ≥ 2`. Start from the `5`-vertex house graph on `{c_0, c_1, c_2, c_3, c_4}` with
edges `C_4 = {c_0 c_2, c_0 c_3, c_1 c_2, c_1 c_3}` plus the triangle `{c_1 c_3, c_1 c_4, c_3 c_4}`.
To each core vertex `c_i`, attach `numGad(k, i)` disjoint copies of the `2k`-vertex blocker
gadget `H_k` (`HighDegSharp.GadgetV k`, Section 27) via their roots, with
`numGad(k, 0) = numGad(k, 2) = 2k − 2`, `numGad(k, 1) = numGad(k, 3) = 3k − 3`, and
`numGad(k, 4) = k − 1` (a total of `11k − 11` gadgets, giving `5 + 2k(11k − 11)` vertices). For
the even-order version (`withLeaf = true`), attach one pendant leaf to the `yLast` vertex of
gadget copy `(0, 0)`, giving `6 + 2k(11k − 11)` vertices.

Check degrees: `d(c_0) = d(c_2) = 2 + (2k − 2) = 2k`, `d(c_1) = d(c_3) = 3 + (3k − 3) = 3k`,
`d(c_4) = 2 + (k − 1) = k + 1 ≤ 2k − 1` (since `k ≥ 2`), every gadget vertex has degree at most
`2k − 1` (even after adding the pendant leaf to `yLast`, whose degree rises from `2k − 2` to
`2k − 1`), and the leaf has degree `1`. Thus `capGraph k withLeaf` is connected, `Δ(G) = 3k`, and
`H = {v : d(v) ≥ 2k} = {c_0, c_1, c_2, c_3}` has size `4` and induces `C_4` with proper
`2`-coloring `{c_0, c_1} ⊔ {c_2, c_3}`.

*Upper bound `K(G) ≤ k + 1`.* Only `c_1` and `c_3` have degree `≥ 2(k + 1)` (`d(c_0) = d(c_2) =
2k < 2k + 2`), so Theorem 8 (`TwoHighDeg.lean`) immediately yields `K(G) ≤ k + 1`.

*Lower bound `K(G) ≥ k + 1`.* Equip every copy of `H_k` with the blocker preference profile of
Section 27 (putting the attached core vertex last, at rank `2k − 1`, in the root's list, and the
optional pendant leaf last, at rank `2k − 1`, in `yLast`'s list). By the same counting argument as
in Section 27 (`gadget_root_ne_core`), in any `k`-stable matching `μ`, no gadget root can be
matched to its core vertex `c_i`: otherwise `root` would `k`-prefer every `x_a` to `c_i`
(`(a + 1) + k ≤ 2k − 1`), forcing all `k − 1` vertices `x_a` to match at rank `≤ k` (neither
single, nor `yLast`, nor `root`), hence into the `k − 1` vertices `{y_0, …, y_{k-2}}`. By
pigeonhole on `Fin (k − 1)`, every `y_b` matches some `x_a` (rank `≥ k + 1`), so `y_0`
`k`-prefers `yLast` (rank `1`) to `μ(y_0)`, while `yLast` cannot match any `x_a` or `y_b` and is
therefore single or matched to the pendant leaf (rank `≥ 2k − 1 ≥ 1 + k`), whence `(y_0, yLast)`
`k`-blocks `μ`. Therefore `μ` maps the `5`-vertex house `{c_0, …, c_4}` into itself.

On each core vertex `c_i`, interleave its `numGad(k, i)` gadget roots into its preference list so
that its house neighbors receive exact ranks:
- `c_0`: `c_2` at rank `1`, `c_3` at rank `k + 1`, single at `2k + 1`;
- `c_1`: `c_3` at rank `1`, `c_4` at rank `k + 1`, `c_2` at rank `2k + 1`, single at `3k + 1`;
- `c_2`: `c_1` at rank `1`, `c_0` at rank `k + 1`, single at `2k + 1`;
- `c_3`: `c_0` at rank `1`, `c_4` at rank `k + 1`, `c_1` at rank `2k + 1`, single at `3k + 1`;
- `c_4`: `c_1` at rank `1`, `c_3` at rank `2`, single at `k + 2`.

Inspect the three possible values of `μ(c_4) ∈ {c_4, c_1, c_3}`:
- *`μ(c_4) = c_4` (rank `k + 2`):* if `μ(c_1) ∈ {c_1, c_2}` (rank `≥ 2k + 1`), then `(c_1, c_4)`
  `k`-blocks (`k + 1 + k ≤ 2k + 1` and `1 + k ≤ k + 2`); otherwise `μ(c_1) = c_3`, so
  `μ(c_3) = c_1` (rank `2k + 1`) and `(c_3, c_4)` `k`-blocks (`k + 1 + k ≤ 2k + 1` and
  `2 + k ≤ k + 2`).
- *`μ(c_4) = c_1` (so `μ(c_1) = c_4`, rank `k + 1`):* if `μ(c_0) = c_0`, then `μ(c_2) = c_2` and
  `(c_0, c_2)` `k`-blocks; if `μ(c_0) = c_2`, then `μ(c_3) = c_3` (rank `3k + 1`) and
  `(c_1, c_3)` `k`-blocks (`1 + k ≤ k + 1` and `2k + 1 + k ≤ 3k + 1`); if `μ(c_0) = c_3`
  (rank `k + 1`), then `μ(c_2) = c_2` (rank `2k + 1`) and `(c_0, c_2)` `k`-blocks
  (`1 + k ≤ k + 1` and `k + 1 + k ≤ 2k + 1`).
- *`μ(c_4) = c_3` (so `μ(c_3) = c_4`, rank `k + 1`):* if `μ(c_2) ∈ {c_2, c_1}`, then
  `μ(c_0) = c_0` (rank `2k + 1`) and `(c_0, c_3)` `k`-blocks (`k + 1 + k ≤ 2k + 1` and
  `1 + k ≤ k + 1`); if `μ(c_2) = c_0` (rank `k + 1`), then `μ(c_1) = c_1` (rank `3k + 1`) and
  `(c_1, c_2)` `k`-blocks (`2k + 1 + k ≤ 3k + 1` and `1 + k ≤ k + 1`).

Every matching of the house has a `k`-blocking edge, so `K(G) ≥ k + 1`, hence `K(G) = k + 1`. ∎

Lean: `RoommatesGraph/HighDegCapSharp.lean`
(`Roommates.graphThreshold_eq_one_of_highDeg_bipartite`,
`Roommates.HighDegCapSharp.graphThreshold_capGraph`,
`Roommates.exists_connected_bipartite_highDeg_graphThreshold_eq`,
`Roommates.exists_connected_even_bipartite_highDeg_graphThreshold_eq`).

---

## 34. Exact apex tripartite thresholds and `3 / 4` vertex-cover lower bound (Theorem 36) [LEAN + HAND]

Theorem 27 (`HighDegBipartite.lean`) yields sharp upper bounds for asymmetric complete tripartite
graphs (`K(K_{a, b, c}) ≤ k` whenever `a + c ≤ 2k` and `a + b < 2k`), while Theorem 8
(`TwoHighDeg.lean`) yields `K(K_{1, b, b}) ≤ ⌊(b + 3) / 2⌋` and `K(K_{2, 2k − 1, 2k − 1}) ≤ k + 1`
because the vertices of degree `≥ 2k + 2` lie only in the small part of size `≤ 2`. Meanwhile,
Theorem 34 (`VertexCoverGeneral.lean`) proves `K(G) ≤ τ(G)` with no maximum-degree cap on `G`,
bracketing the vertex-cover threshold function `V(τ) := max { K(G) : τ(G) ≤ τ }` above by `τ`
(while `K_{τ + 1}` alone only gives `V(τ) ≥ ⌊τ / 2⌋`). Here we prove exact matching lower bounds
for `K_{1, b, b}` and `K_{2, 2k − 1, 2k − 1}`, and raise the vertex-cover lower bound to slope
`3 / 4` via complete split graphs.

**Theorem 36 (`ApexTripartite.lean`).**

1. *(Apex complete tripartite lower bound.)* For every `k ≥ 1` and all `a ≥ 1`, `b ≥ 2k − 1`,
   `c ≥ 2k − 1`, `K(K_{a, b, c}) ≥ k + 1` (`graphThreshold_completeTripartite_ge_of_apex`).
2. *(Exact threshold of `K_{1, b, b}` for every `b ≥ 1`.)* For every `b ≥ 1`,
   `K(K_{1, b, b}) = ⌊(b + 3) / 2⌋` (`graphThreshold_completeTripartite_one_balanced_eq`).
3. *(Exact threshold of `K_{2, 2k − 1, 2k − 1}` for every `k ≥ 1`.)* For every `k ≥ 1`,
   `K(K_{2, 2k − 1, 2k − 1}) = k + 1` (`graphThreshold_completeTripartite_two_odd_balanced_eq`).
4. *(Complete split lower bound by threshold `k`.)* Define the complete split graph
   `completeSplit t m` (`S_{t, m} = K_t ∨ I_m` on `Fin t ⊕ Fin m`, where `Fin t` is a clique,
   `Fin m` is an independent set, and every edge between `Fin t` and `Fin m` is present). For
   every `k ≥ 1`, letting `r = ⌊(4k + 1) / 3⌋`, `K(S_{r + 3, r}) ≥ k + 1`
   (`graphThreshold_completeSplit_ge`).
5. *(Complete split lower bound by clique size `t`.)* For every `t ≥ 4` and `m ≥ t − 3`,
   `K(S_{t, m}) ≥ ⌊(3t − 4) / 4⌋` (`graphThreshold_completeSplit_ge_of_clique`).
6. *(`3 / 4` lower bound on `V(τ)`.)* For every `t ≥ 4`, there exists a finite simple graph `G`
   admitting a vertex cover `S` of exact size `t` (with no maximum-degree cap on `G`) such that
   `K(G) ≥ ⌊(3t − 4) / 4⌋` (`exists_vertexCover_graphThreshold_ge`). Combined with Theorem 34
   (`K(G) ≤ τ(G)`), `⌊(3τ − 4) / 4⌋ ≤ V(τ) ≤ τ` for every `τ ≥ 4`.

*Proof.*
**(1)** For `k = 1`, `K_{a, b, c}` with `a, b, c ≥ 1` contains a triangle `K_3`, so `K ≥ 2` by
`two_le_graphThreshold_of_triangle`. For `k ≥ 2`, by subgraph monotonicity it suffices to prove
`K(K_{1, 2k − 1, 2k − 1}) ≥ k + 1`.

Label the `4k − 1` vertices of `K_{1, 2k − 1, 2k − 1}` (`ApexV k`) by: part `0` = `{a*}` (degree
`4k − 2`), part `1` = `{b*} ∪ {x_i : i ∈ Fin(2k − 2)}` (each of degree `2k`), and part `2` =
`{c*} ∪ {y_j : j ∈ Fin(2k − 2)}` (each of degree `2k`). Let `P = {x_i, y_j}` be the `4k − 4` pads
with mate involution `mate(x_i) = y_i`, `mate(y_i) = x_i`, and let
`d(i, j) = (j − i) mod (2k − 2)` be cyclic distance on `Fin(2k − 2)` (note `d(i, j) + d(j, i) =
2k − 2` for `i ≠ j`). Define the strict profile `apexProfile hk` (`apexRank k`) as follows:
- `a*` (degree `4k − 2`, single at `4k − 1`): `b*` at rank `1`; `y_j` at `2 + j` (`j < k − 1`)
  and `3 + j` (`j ≥ k − 1`), occupying `{2, …, 2k} \ {k + 1}`; `c*` at `k + 1`; and `x_i` at
  `2k + 1 + i` (`2k + 1, …, 4k − 2`).
- `b*` (degree `2k`, single at `2k + 1`): `c*` at rank `1`; `y_j` at `2 + j` (`j < k − 1`) and
  `3 + j` (`j ≥ k − 1`); `a*` at `k + 1`.
- `c*` (degree `2k`, single at `2k + 1`): `a*` at rank `1`; `x_i` at `2 + i` (`i < k − 1`) and
  `3 + i` (`i ≥ k − 1`); `b*` at `k + 1`.
- `x_i` (degree `2k`, single at `2k + 1`): mate `y_i` at rank `1`; `a*` at rank `2`; `y_j`
  (`j ≠ i`) at `2 + d(i, j)` (`3, …, 2k − 1`); `c*` at `2k`.
- `y_j` (degree `2k`, single at `2k + 1`): `x_i` at `1 + d(j, i)` (mate `x_j` at `1`, others at
  `2, …, 2k − 2`); `a*` at `2k − 1`; `b*` at `2k`.

Observe two immediate properties of `apexRank k`:
- *(Non-mate rank sum)* For every adjacent pair `(u, v) ∈ P × P` with `v ≠ mate(u)`,
  `rank_u(v) + rank_v(u) = (2 + d(i, j)) + (1 + d(j, i)) = 2k + 1`, so `u` and `v` cannot both
  rank each other `≤ k`.
- *(Happy-partner restriction)* For every `u ∈ P` and neighbor `v` with `rank_u(v) ≤ k`, either
  `v ∈ P`, or `u = x_i` and `v = a*` (since `rank_{x_i}(c*) = 2k > k`, `rank_{y_j}(a*) = 2k − 1 > k`,
  and `rank_{y_j}(b*) = 2k > k`).

Suppose for contradiction that `μ` is a `k`-stable matching for `apexProfile hk`. Partition `P`
into `H = {v ∈ P : rank_v(μ(v)) ≤ k}` and `L = P \ H`, and further partition `H` into three
disjoint sets: `H_mate = {v ∈ H : μ(v) ∈ H}`, `H_pad = {v ∈ H : μ(v) ∈ L}`, and
`H_party = {v ∈ H : μ(v) = a*}` (complete by the happy-partner restriction).
- Every `v ∈ H_mate` satisfies `μ(v) = mate(v)` (by the non-mate rank-sum property), and `μ` is a
  fixed-point-free involution on `H_mate`, so `|H_mate|` is even; similarly `|P| = 4k − 4` is even.
- Every `v ∈ L` has `mate(v) ∈ H` (else `(v, mate(v))` would `k`-block `μ`, as both mates rank
  each other `1`). Moreover `mate(v) ∉ H_mate` (else `μ(mate(v)) = v ∈ H`, contradicting `v ∈ L`).
  Thus `mate` injects `L` into `H_pad ∪ H_party`, giving `|L| ≤ |H_pad| + |H_party|`.
- On the other hand, `μ` injects `H_pad` into `L` with image `L_used := μ(H_pad) ⊆ L`, giving
  `|H_pad| = |L_used| ≤ |L|`. Also `H_party ⊆ {μ(a*)}`, so `|H_party| ≤ 1`.

Now split on `|H_party| ∈ {0, 1}`:
- *Case 1 (`|H_party| = 0`):* Then `|L| = |H_pad| = |L_used|`, so `L_used = L` and `μ` maps `P`
  into `P`, hence maps `{a*, b*, c*}` into itself. On `{a*, b*, c*}`, `a*, b*, c*` cyclically rank
  `(b*, c*, a*)` at `(1, k + 1, ≥ 2k + 1)` (gap `≥ k` at every step), so every matching of
  `{a*, b*, c*}` is `k`-blocked: `(a*, b*)` if `μ(a*) = a*, μ(b*) = b*` or `μ(a*) = c*, μ(b*) = b*`;
  `(c*, a*)` if `μ(a*) = a*, μ(b*) = c*`; and `(b*, c*)` if `μ(a*) = b*, μ(c*) = c*`.
- *Case 2 (`|H_party| = 1`):* Then `μ(a*) = x_{i_0}` for some `i_0`, so
  `rank_{a*}(μ(a*)) = 2k + 1 + i_0 ≥ 2k + 1`. Because `|P| = |H_mate| + |H_pad| + 1 + |L|` and
  both `|P|` and `|H_mate|` are even, `|H_pad|` and `|L|` have opposite parity; since
  `|H_pad| ≤ |L| ≤ |H_pad| + 1`, we obtain `|L| = |H_pad| + 1`, so `|L \ L_used| = 1`.
  - If `μ(c*) ∉ P`, then `μ(c*) ∈ {b*, c*}` (it cannot be `a*`), so `rank_{c*}(μ(c*)) ≥ k + 1`
    and `(a*, c*)` `k`-blocks `μ` (`rank_{a*}(c*) + k = 2k + 1 ≤ rank_{a*}(μ(a*))` and
    `rank_{c*}(a*) + k = k + 1 ≤ rank_{c*}(μ(c*))`). Thus `μ(c*) ∈ P`; since every pad ranks `c*`
    at `2k > k` (or is non-adjacent), `μ(c*) ∈ L`, and since `c* ∉ P`, `μ(c*) ∈ L \ L_used`.
  - Consequently `μ(b*)` cannot be `a*` (matched to `x_{i_0}`), cannot be `c*` (matched into `P`),
    cannot be any `x_i` (same part `1`), and cannot be any `y_j` (else `y_j ∈ L \ L_used`, forcing
    `y_j = μ(c*)` as `|L \ L_used| = 1`, contradicting `b* ≠ c*`). Thus `μ(b*) = b*` (rank
    `2k + 1`), and `(a*, b*)` `k`-blocks `μ` (`1 + k ≤ 2k + 1` and `k + 1 + k ≤ 2k + 1`),
    contradiction.

**(2)–(3)** For `K_{1, b, b}` (`b ≥ 1`), set `k = ⌊(b + 1) / 2⌋ ≥ 1`, so `2k − 1 ≤ b ≤ 2k` and
`k + 1 = ⌊(b + 3) / 2⌋`. The lower bound `k + 1 ≤ K(K_{1, b, b})` is (1); the upper bound
`K(K_{1, b, b}) ≤ k + 1` holds by Theorem 8 (`TwoHighDeg.lean`) with the singleton high-degree
set `S = {(0, 0)}` (the unique apex vertex in part `0`), since every vertex in parts `1` and `2`
has degree `1 + b ≤ 2k + 1 = 2(k + 1) − 1`. Similarly, for `K_{2, 2k − 1, 2k − 1}` (`k ≥ 1`), (1)
gives `k + 1 ≤ K`, while Theorem 8 with the `2`-vertex set `S = part 0` gives `K ≤ k + 1` because
every vertex in parts `1` and `2` has degree `2 + (2k − 1) = 2k + 1 = 2(k + 1) − 1`.

**(4)–(6)** Fix `k ≥ 1` and set `r = ⌊(4k + 1) / 3⌋`, `h = ⌊(r − 1) / 2⌋`, `g = r − k`. Elementary
division arithmetic gives `k ≤ r` and `2k − 1 ≤ r + h`, equivalently `1 + g + h ≥ k`. Build the
complete split graph `splitObsGraph k ≅ S_{r + 3, r}` on vertex set `SplitObsV k` consisting of:
`3` party vertices `party t` (`t ∈ Fin 3`) and `r` clique pads `s_i` (`i ∈ Fin r`) forming the
clique `K_{r + 3}` (degree `2r + 2`), plus `r` independent-set pads `w_i` (`i ∈ Fin r`, degree
`r + 3`). Using cyclic distance `d(i, j) = (j − i) mod r` on `Fin r`, define strict preferences
`splitObsProfile hk` (`splitObsRank k`):
- `party t` (degree `2r + 2`, single at `2r + 3`): `party(t + 1)` at rank `1`; `party(t + 2)` at
  `k + 1`; `s_i` at `2 + i` (`i < k − 1`) and `3 + i` (`i ≥ k − 1`), occupying
  `{2, …, r + 2} \ {k + 1}`; `w_i` at `r + 3 + i` (`r + 3, …, 2r + 2`).
- `s_i` (degree `2r + 2`, single at `2r + 3`): mate `w_i` at rank `1`; `w_j` (`1 ≤ d(i, j) ≤ g`)
  at `1 + d(i, j)` (`2, …, 1 + g`); `s_j` (`1 ≤ d(i, j) ≤ h`) at `1 + g + d(i, j)`
  (`2 + g, …, 1 + g + h`); `w_j` (`g < d(i, j) ≤ r − 1`) at `1 + h + d(i, j)`
  (`2 + g + h, …, r + h`); `s_j` (`h < d(i, j) ≤ r − 1`) at `r + d(i, j)`
  (`r + h + 1, …, 2r − 1`); and `party t` at `2r + t` (`2r, 2r + 1, 2r + 2`).
- `w_i` (degree `r + 3`, single at `r + 4`): `s_j` at `1 + d(i, j)` (mate `s_i` at `1`, others at
  `2, …, r`); `party t` at `r + 1 + t` (`r + 1, r + 2, r + 3`).

Verify all hypotheses of Lemma O (`Obstruction.not_isKStable_of_party`) with party `party 0, 1, 2`,
pads `{s_i, w_i}`, and involution `mate(s_i) = w_i`, `mate(w_i) = s_i`:
- *(B1) & (B2):* `1 + k ≤ k + 1` and `(k + 1) + k = 2k + 1 ≤ 2r + 3` (since `r ≥ k`).
- *(M) & (S):* `rank_{s_i}(w_i) = rank_{w_i}(s_i) = 1`, and single ranks `2r + 3 > k`, `r + 4 > k`.
- *(L):* All party vertices appear at ranks `≥ 2r > k` on `s_i` and `≥ r + 1 > k` on `w_i`. For
  non-mate pad pairs:
  - if `rank_{s_i}(s_j) ≤ k` (`i ≠ j`), then `d(i, j) ≤ h` (since `r + d > k`), so
    `d(j, i) = r − d(i, j) > h`, hence `rank_{s_j}(s_i) = r + d(j, i) > r ≥ k`;
  - if `rank_{s_i}(w_j) ≤ k` (`i ≠ j`), then `d(i, j) ≤ g = r − k` (since `1 + h + d ≥ 2 + g + h > k`),
    so `d(j, i) = r − d(i, j) ≥ k`, hence `rank_{w_j}(s_i) = 1 + d(j, i) ≥ k + 1 > k`;
  - if `rank_{w_i}(s_j) ≤ k` (`i ≠ j`), then `d(i, j) ≤ k − 1`, so
    `d(j, i) = r − d(i, j) ≥ r − k + 1 = g + 1 > g`, hence
    `rank_{s_j}(w_i) = 1 + h + d(j, i) ≥ 2 + g + h > k`.

Hence `splitObsProfile hk` admits no `k`-stable matching (`splitObs_no_stable`), giving
`K(S_{r + 3, r}) ≥ k + 1` (part 4). For part (5), given `t ≥ 4` and `m ≥ t − 3`, set
`k = ⌊(3(t − 3) + 1) / 4⌋ ≥ 1`; then `r = ⌊(4k + 1) / 3⌋ ≤ t − 3 ≤ m` and `k + 1 = ⌊(3t − 4) / 4⌋`,
so `S_{r + 3, r}` embeds into `S_{t, m}` and subgraph monotonicity yields
`K(S_{t, m}) ≥ ⌊(3t − 4) / 4⌋`. Finally, `S_{t, t − 3}` has vertex cover `Fin t` of exact size `t`,
proving (6). ∎

Lean: `RoommatesGraph/ApexTripartite.lean`
(`Roommates.graphThreshold_completeTripartite_ge_of_apex`,
`Roommates.graphThreshold_completeTripartite_one_balanced_eq`,
`Roommates.graphThreshold_completeTripartite_two_odd_balanced_eq`,
`Roommates.graphThreshold_completeSplit_ge`,
`Roommates.graphThreshold_completeSplit_ge_of_clique`,
`Roommates.exists_vertexCover_graphThreshold_ge`).

## 35. Unbounded stability threshold on 2-degenerate, treewidth-2, 3-colorable graphs (Theorem 37)

**Theorem 37 [LEAN].**
1. *(Unbounded threshold on sparse graphs)* For every `k ≥ 1`, there exists a finite connected,
   `2`-degenerate, `3`-colorable graph `G` of treewidth `≤ 2` (hence `K_4`-minor-free,
   series-parallel, and planar) with maximum degree `Δ(G) ≤ 2k` and exact stability threshold
   `K(G) = k + 1`.
2. *(Even-order family)* For every `k ≥ 2`, there exists an even-order finite connected,
   `2`-degenerate, `3`-colorable graph `G` of treewidth `≤ 2` with `Δ(G) ≤ 2k` and
   `K(G) = k + 1`. (For `k = 1`, every connected even-order graph with `Δ ≤ 2` is a path or
   even cycle and hence bipartite with `K(G) = 1`, so `k ≥ 2` is sharp.)
3. *(Attainment of the full degree threshold)* For every `Δ ≥ 0`, there exists a finite
   connected, `2`-degenerate, `3`-colorable graph `G` of treewidth `≤ 2` with `Δ(G) ≤ Δ`
   such that `K(G) = degreeThreshold Δ = ⌈(Δ + 1)/2⌉`.

In particular, `K(G)` is unbounded on `2`-degenerate graphs, on treewidth-`≤ 2` (series-parallel,
`K_4`-minor-free) graphs, on planar graphs, and on `3`-colorable graphs — refuting the conjecture
that `2`-degeneracy, bounded treewidth, or planarity bounds `K(G)` by a constant (and showing
that no sparsity condition weaker than a bounded feedback vertex set or bounded vertex cover can
beat Fanelli–Moscardelli's general degree bound `⌈(Δ + 1)/2⌉`).

*Proof.*
For `k = 1` in (1), `K_3` is connected, has `Δ = 2`, is `2`-degenerate and `3`-colorable,
admits the single-bag tree decomposition `({0, 1, 2})` of width `2`, and satisfies
`K(K_3) = 2`. For `Δ ∈ {0, 1}` in (3), `K_1` satisfies `Δ(K_1) = 0 ≤ Δ` and
`K(K_1) = 1 = degreeThreshold Δ`; for `Δ ≥ 2`, applying (1) to `k = ⌊Δ/2⌋ ≥ 1` gives a
witness with `Δ(G) ≤ 2k ≤ Δ` and `K(G) = k + 1 = ⌊(Δ + 2)/2⌋ = degreeThreshold Δ`.

Now fix `k ≥ 2` and `withExtra ∈ {false, true}`. We construct the graph
`G = TwoDeg.G k withExtra` as follows.

**1. Blocker gadget `B_k` and global graph `G`.**
A single `2`-degenerate `k`-blocker gadget `B_k` (`GadgetV k`, `k² + 1` vertices) has:
- a root `r` (`root`) and center `w` (`center`), adjacent to each other;
- `k − 1` spine vertices `s_0, …, s_{k−2}` (`spine i`), each adjacent to both `r` and `w`;
- `k − 1` root leaves `a_0, …, a_{k−2}` (`rleaf j`), each adjacent only to `r`;
- `(k − 1)²` spine leaves `b_{i, j}` (`sleaf i j`, `0 ≤ i, j < k − 1`), with `b_{i, j}`
  adjacent only to `s_i`.

The core of `G` (`CoreV k`) consists of a triangle `C = {c_0, c_1, c_2}` (`core c`, `c ∈ Fin 3`)
together with `2(k − 1)` disjoint copies `B_k^{(c, g)}` (`g ∈ Fin (2(k − 1))`) attached to each
core vertex `c` by the single edge `{c, r^{(c, g)}}`. When `withExtra = false`, `V(G) = CoreV k`
has odd order `3 + 6(k − 1)(k² + 1)`. When `withExtra = true`, we attach one extra pendant leaf
`e` (`Sum.inr 0`) to the anchor vertex `a_0^{(0, 0)}` (`gad 0 0 (rleaf 0)`), yielding even order
`4 + 6(k − 1)(k² + 1)`.

**2. Structural properties.**
- *Connectivity*: Every vertex in `B_k^{(c, g)}` has a path of length `≤ 2` to `r^{(c, g)}`,
  hence to `c`, hence to `c_0`; the optional leaf `e` is adjacent to `a_0^{(0, 0)}`.
- *Degrees*: `d(c) = 2 + 2(k − 1) = 2k`; `d(r) = 1 + 1 + (k − 1) + (k − 1) = 2k`;
  `d(w) = 1 + (k − 1) = k`; `d(s_i) = 2 + (k − 1) = k + 1`; `d(b_{i, j}) = 1`;
  `d(a_j) = 1` except `d(a_0^{(0, 0)}) = 2` when `withExtra = true`; `d(e) = 1`. Hence
  `Δ(G) = 2k`.
- *`2`-degeneracy*: Define the elimination height `ord : V(G) → ℕ` by `ord(e) = 0`,
  `ord(b_{i, j}) = 1`, `ord(a_j) = 2`, `ord(s_i) = 3`, `ord(w) = 4`, `ord(r) = 5`, and
  `ord(c) = 6 + c` (`c ∈ {0, 1, 2}`). Adjacent vertices always have distinct `ord` values, and
  every vertex `v` has at most `2` neighbors `u` with `ord(v) < ord(u)`: `e` has `1`
  (`a_0^{(0, 0)}`), `b_{i, j}` has `1` (`s_i`), `a_j` has `1` (`r`), `s_i` has `2`
  (`r` and `w`), `w` has `1` (`r`), `r` has `1` (`c`), and `c` has at most `2`
  (`{c_1, c_2}`). Thus in any nonempty `S ⊆ V(G)`, a vertex minimizing `ord` on `S` has at
  most `2` neighbors in `S`.
- *`3`-colorability*: Assign `color3(c) = c`, `color3(r^{(c, g)}) = c + 1`,
  `color3(w^{(c, g)}) = c + 2`, `color3(s_i^{(c, g)}) = c`, `color3(a_j^{(c, g)}) = c`,
  `color3(b_{i, j}^{(c, g)}) = c + 1` (arithmetic in `Fin 3`), and `color3(e) = 1`. Because
  `a_0^{(0, 0)}` has color `0 ≠ 1`, every edge is properly colored.
- *Treewidth `≤ 2`*: Define a rooted tree `T = bagTree` (`BagIdx k withExtra`) by parent
  pointers with strictly decreasing depth (`isAcyclic_of_parent` proves acyclicity for any
  parent-depth pair by rotating a putative cycle to a vertex of maximum depth and observing that
  both incident cycle edges must point to its unique parent):
  - root bag `core` (depth `0`): `{c_0, c_1, c_2}` (size `3`);
  - for each `(c, g)`: `gRoot` (parent `core`, depth `1`): `{c, r}` (size `2`);
    `gCenter` (parent `gRoot`, depth `2`): `{r, w}` (size `2`);
    `gRleaf j` (parent `gRoot`, depth `2`): `{r, a_j}` (size `2`);
    `gSpine i` (parent `gCenter`, depth `3`): `{r, w, s_i}` (size `3`);
    `gSleaf i j` (parent `gSpine i`, depth `4`): `{s_i, b_{i, j}}` (size `2`);
  - when `withExtra = true`: `extra 0` (parent `(0, 0, gRleaf 0)`, depth `3`):
    `{a_0^{(0, 0)}, e}` (size `2`).
  Every bag has size `≤ 3`, every edge of `G` lies inside a bag, and for every vertex `v`
  the bags containing `v` form a connected subtree of depth `≤ 2` rooted at `rootBag v`.

**3. Exact threshold `K(G) = k + 1`.**
Since `Δ(G) ≤ 2k`, Theorem 1 (`exists_isKStable_of_rank_self_le`) gives `K(G) ≤ k + 1`. For
the lower bound `K(G) ≥ k + 1`, define the strict preference profile `profile k hk withExtra`
on `G` by:
- Core `c ∈ Fin 3`: `c + 1` at rank `1`; `r^{(c, 0)}, …, r^{(c, k−2)}` at ranks `2, …, k`;
  `c + 2` at rank `k + 1`; `r^{(c, k−1)}, …, r^{(c, 2k−3)}` at ranks `k + 2, …, 2k`;
  self at rank `2k + 1`.
- Gadget root `r = r^{(c, g)}`: `w` at rank `1`; `s_0, …, s_{k−2}` at ranks `2, …, k`;
  `a_0, …, a_{k−2}` at ranks `k + 1, …, 2k − 1`; core `c` at rank `2k`; self at rank `2k + 1`.
- Gadget center `w`: `r` at rank `1`; `s_0, …, s_{k−2}` at ranks `2, …, k`; self at rank `k + 1`.
- Spine `s_i`: `r` at rank `1`; `b_{i, 0}, …, b_{i, k−2}` at ranks `2, …, k`; `w` at rank
  `k + 1`; self at rank `k + 2`.
- Leaves `a_j`, `b_{i, j}`, `e`: unique parent at rank `1` (and for `a_0^{(0, 0)}` when
  `withExtra = true`, `e` at rank `2`, self at rank `3`).

Suppose for contradiction that `μ` is a `k`-stable matching for this profile.
- *Gadget blocking lemma (`gadget_root_ne_core`)*: No gadget root `r = r^{(c, g)}` can match
  its core vertex `c`. Indeed, suppose `μ(r) = c`, so `rank_r(μ(r)) = 2k`. Consider `w`:
  - If `w` is unmatched (`rank_w(w) = k + 1`), then `(r, w)` `k`-blocks `μ`, since
    `rank_r(w) + k = 1 + k ≤ 2k` and `rank_w(r) + k = 1 + k ≤ k + 1`.
  - Otherwise `w` is matched to a neighbor; since `μ(r) = c ≠ w`, we must have `μ(w) = s_i`
    for some `i ∈ Fin (k − 1)`, so `μ(s_i) = w` has `rank_{s_i}(w) = k + 1`. Then
    `(r, s_i)` `k`-blocks `μ`, since `rank_r(s_i) + k = (2 + i) + k ≤ 2k` (as `i ≤ k − 2`)
    and `rank_{s_i}(r) + k = 1 + k ≤ k + 1`.
- *Core triangle contradiction (`no_kStable`)*: Because no core vertex `c` can match any gadget
  root `r^{(c, g)}`, the involution `μ` restricts to the core triangle `{c_0, c_1, c_2}`.
  Suppose some `c` is unmatched (`μ(c) = c`, rank `2k + 1`). Look at `c + 1`:
  - If `c + 1` is also unmatched (rank `2k + 1`), then `(c, c + 1)` `k`-blocks `μ`
    (`1 + k ≤ 2k + 1` for `c` and `(k + 1) + k = 2k + 1` for `c + 1`).
  - Otherwise `μ(c + 1) = c + 2`, so `μ(c + 2) = c + 1` (rank `k + 1` on `c + 2`), and
    `(c + 2, c)` `k`-blocks `μ` (`1 + k ≤ k + 1` for `c + 2` and `(k + 1) + k = 2k + 1`
    for `c`).
  Thus `μ` restricts to a fixed-point-free involution on the `3`-element set `Fin 3`,
  impossible.

Therefore no `k`-stable matching exists, proving `K(G) = k + 1`. ∎

Lean: `RoommatesGraph/TwoDegenerateUnbounded.lean`
(`Roommates.exists_twoDegenerate_treewidth_two_graphThreshold_eq`,
`Roommates.exists_even_twoDegenerate_treewidth_two_graphThreshold_eq`,
`Roommates.exists_twoDegenerate_treewidth_two_attains_degreeThreshold`).

## 36. Tight vertex-cover bounds, exact `V(4) = 3`, and exact `K(S_{6,3}) = 4` (Theorem 38) [LEAN + HAND]

Theorem 34 (Section 32) proved `K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` and `K(G) ≤ τ(G)` with no
degree cap on `G`, leaving a gap of `1` at `τ = 4` (`V(4) ∈ {3, 4}`, since `K_5` has `τ = 4` and
`K(K_5) = 3`) and a linear gap `⌊(3τ − 4) / 4⌋ ≤ V(τ) ≤ τ` for `τ ≥ 4`. Theorem 38 tightens
Theorem 34's degree-plus-cover sum by `2` across all `k ≥ 1` (saving `1` unit of threshold for
every `τ ≥ 3` and settling `V(4) = 3` exactly), and also determines the exact threshold
`K(S_{6, 3}) = 4` in pure Lean (improving Theorem 36's lower bound `⌊(3·6 − 4)/4⌋ = 3` at `t = 6`).

**Theorem 38 (tight vertex-cover bounds, exact `V(4) = 3`, and exact `K(S_{6, 3}) = 4`)
[LEAN + HAND].**
Let `G` be a finite simple graph with vertex cover `S ⊆ V(G)`.

1. *(Tight general vertex-cover bound, `graphBound_of_vertexCover_tight` /
   `graphThreshold_le_of_vertexCover_tight`.)* Let `k ≥ 1`. If `|S| ≤ 2k − 1` and
   `d_{G[S]}(u) + |S| ≤ 2k + 2` for every `u ∈ S` (with **no maximum-degree cap on `G`**), then
   `K(G) ≤ k`.
2. *(Strict `τ − 1` bound for `τ ≥ 3`, `graphThreshold_le_vertexCover_sub_one`.)* If `|S| ≥ 3`,
   then `K(G) ≤ |S| − 1` (strictly improving Theorem 34's `K(G) ≤ τ(G)` by `1` for every
   `τ ≥ 3`).
3. *(Tight internal-degree bound, `graphThreshold_le_of_vertexCover_internal_deg_tight`.)* If
   `d_{G[S]}(u) ≤ d` for all `u ∈ S` with `d ≥ 3`, then `K(G) ≤ ⌊(|S| + d − 1) / 2⌋`.
4. *(Exact `V(4) = 3`, `graphThreshold_le_three_of_vertexCover_le_four` and
   `exists_vertexCover_four_graphThreshold_eq_three`.)* Every graph with `τ(G) ≤ 4` satisfies
   `K(G) ≤ 3`, and equality is attained by `K_5` (`τ(K_5) = 4, K(K_5) = 3`). Thus
   `V(4) = max { K(G) : τ(G) ≤ 4 } = 3`.
5. *(Tightened unrestricted-part complete multipartite bound,
   `graphThreshold_completeMultipartite_le_of_cover_parts_tight`.)* For any complete multipartite
   graph `K_{a_0, …, a_{r−1}}` and any part `i₀` of unrestricted size `a_{i₀}`, letting
   `S_sz = ∑_{l ≠ i₀} a_l`, if `S_sz ≤ 2k − 1` and `2 S_sz − a_j ≤ 2k + 2` for every `j ≠ i₀`,
   then `K(K_{a_0, …, a_{r−1}}) ≤ k`.
6. *(Exact `K(S_{6, 3}) = 4` and `V(6) ≥ 4`, `graphThreshold_completeSplit_six_three` and
   `exists_vertexCover_six_graphThreshold_eq_four`.)* `K(S_{6, 3}) = 4` (pure Lean, zero
   `native_decide`), strictly sharpening Theorem 36's lower bound `⌊(3·6 − 4)/4⌋ = 3` at `t = 6`
   and giving `V(6) ≥ 4`.

*Proof of parts 1–5.* Fix a strict profile `p` on `G` and let `I = V \ S` (an independent set).
Take a maximal mutual-top-`k` matching `ν` on **all of `G`** (`exists_max_good_matching G p k`):
every vertex `x` moved by `ν` satisfies `p.rank x (ν x) ≤ k`, and no two `ν`-fixed adjacent
vertices `u, v ∈ V` satisfy both `p.rank u v ≤ k` and `p.rank v u ≤ k`. Let
`S_m = {x ∈ S : ν x ≠ x}`, `I_m = {x ∈ I : ν x ≠ x}`, `S' = {x ∈ S : ν x = x}`, and
`I' = {x ∈ I : ν x = x}`. Then `|S'| + |S_m| = |S|`. Moreover, because `I` is independent, `ν`
maps `I_m` injectively into `S_m`, so `|I_m| ≤ |S_m|`.

**Bipartite rank-bound lemma (`exists_bipartite_rank_bound`).** For any subset `T ⊆ S'`, let
`B = G[T, I']` be the bipartite subgraph of `G` between `T` and `I'`, and let `μ_B` be a
`1`-stable matching on `B` under the restricted profile `p|_B` (`Bipartite.lean`). Then:
1. For every edge `{u, v} ∈ E(G)` with `u ∈ T` and `v ∈ I'`, if `p.rank u v < p.rank u (μ_B u)`
   then `v` is matched by `μ_B` into `T` with `p.rank v (μ_B v) ≤ p.rank v u`.
2. For every `s ∈ T`, partition the neighbors of `s` in `G` strictly preferred to `μ_B s` into
   three disjoint sets: neighbors in `S` (at most `d_{G[S]}(s)`), neighbors in `I_m` (at most
   `|I_m| ≤ |S_m|`), and neighbors `w ∈ I'`. By (1), every such `w ∈ I'` is matched by `μ_B` to a
   distinct vertex `μ_B w ∈ T \ {s}` (`μ_B w ≠ s` because `p.rank s w < p.rank s (μ_B s)`), so
   there are at most `|T| − 1` of them. Since `p.rank s (μ_B s)` is at most `1` plus the number of
   strictly preferred neighbors,
   `p.rank s (μ_B s) ≤ d_{G[S]}(s) + |S_m| + (|T| − 1) + 1 = d_{G[S]}(s) + |S_m| + |T|`.

**Stage 1 (`T = S'`).** Apply the lemma with `T = S'` to obtain `μ_{B0}`, and form the disjoint
union `μ_0 = ν ∪ μ_{B0}`. Since `|S_m| + |S'| = |S|`, every `s ∈ S'` satisfies
`p.rank s (μ_0 s) = p.rank s (μ_{B0} s) ≤ d_{G[S]}(s) + |S| ≤ 2k + 2`.
If `μ_0` is `k`-stable, we are done. Otherwise, let `{a, b}` be a `k`-blocking edge of `μ_0`.
- Neither `a` nor `b` is moved by `ν` (any `ν`-moved vertex has partner rank `≤ k`, so it cannot
  improve by `k` to a positive rank). Thus `ν a = a` and `ν b = b`.
- `{a, b}` cannot lie in `I'` (`I` is independent) and cannot cross between `S'` and `I'` (by
  property (1) of `μ_{B0}` and `k ≥ 1`).
- Therefore `a, b ∈ S'` are distinct adjacent vertices. In particular, `2 ≤ |S'| ≤ |S| ≤ 2k − 1`,
  forcing `k ≥ 2`.
- Because `{a, b}` `k`-blocks `μ_0`,
  `p.rank a b + k ≤ p.rank a (μ_0 a) ≤ d_{G[S]}(a) + |S| ≤ 2k + 2`,
  giving `p.rank a b ≤ k + 2`, and symmetrically `p.rank b a ≤ k + 2`.

**Stage 2 (`T = S' \ {a, b}`, pairing `(a, b)`).** Set `T = S' \ {a, b}`, so `|T| + 2 = |S'|` and
`|S_m| + |T| = |S| − 2`. Apply the lemma to `T` to obtain `μ_{B1}` on `G[T, I']`, and form the
disjoint union `μ_1 = ν ∪ {(a, b)} ∪ μ_{B1}`. Every vertex `x` fixed by `ν` and outside `{a, b}`
now satisfies `p.rank x (μ_1 x) ≤ 2k`:
- if `x ∈ T`, then `p.rank x (μ_1 x) = p.rank x (μ_{B1} x) ≤ d_{G[S]}(x) + |S_m| + |T| = d_{G[S]}(x) + |S| − 2 ≤ 2k`;
- if `x ∈ I'`, then `N_G(x) ⊆ S` (since `I` is independent), so `d_G(x) ≤ |S| ≤ 2k − 1` and
  `p.rank x (μ_1 x) ≤ d_G(x) + 1 ≤ 2k`.

We verify that no edge `{i, j} ∈ E(G)` can `k`-block `μ_1`:
- Neither `i` nor `j` can be moved by `ν` (partner rank `≤ k`). Thus `ν i = i` and `ν j = j`.
- `{i, j} ≠ {a, b}`, since `a` and `b` are matched to each other in `μ_1`.
- If one endpoint `x ∈ {a, b}` and the other `y ∉ {a, b}` (`ν y = y`): since
  `p.rank x (μ_1 x) ≤ k + 2` and `k ≥ 2`, `p.rank x y + k ≤ p.rank x (μ_1 x)` forces
  `p.rank x y ≤ 2 ≤ k`. By **maximality of `ν` on all of `G`**, `p.rank y x ≥ k + 1`, whence
  `p.rank y x + k ≥ 2k + 1 > 2k ≥ p.rank y (μ_1 y)`, contradiction.
- If both `i, j ∉ {a, b}` (`ν i = i`, `ν j = j`):
  - if `i, j ∈ T`, then `p.rank i (μ_1 i) ≤ 2k` and `p.rank j (μ_1 j) ≤ 2k` force
    `p.rank i j ≤ k` and `p.rank j i ≤ k`, contradicting maximality of `ν` on `G`;
  - if one lies in `T` and one in `I'`, property (1) of `μ_{B1}` (`k ≥ 1`) gives a contradiction;
  - if both lie in `I'`, this contradicts independence of `I`.
Hence `μ_1` is `k`-stable.

Parts 2–5 follow directly by arithmetic from Part 1:
- For Part 2 (`|S| ≥ 3`): set `k = |S| − 1`; then `|S| ≤ 2k − 1` and
  `d_{G[S]}(u) + |S| ≤ (|S| − 1) + |S| = 2|S| − 1 ≤ 2k + 2`.
- For Part 3 (`d_{G[S]}(u) ≤ d`, `d ≥ 3`): set `k = ⌊(|S| + d − 1) / 2⌋`; since
  `|S| + d − 1 ≥ 2`, we have `k ≥ 1`, and `2⌊m / 2⌋ ≥ m − 1` yields
  `2k ≥ |S| + d − 2`, giving both `2k + 2 ≥ |S| + d` and `2k − 1 ≥ |S| + d − 3 ≥ |S|`.
- For Part 4: `|S| ≤ 4` gives `K(G) ≤ 3` (by Part 2 for `|S| = 3, 4` and Theorem 5 for `|S| ≤ 3`),
  and `K_5` has vertex cover `4` and `K(K_5) = 3` (`stabilityThreshold_five`).
- For Part 5: take `S = V \ P_{i₀}`; then `|S| = S_sz` and every `u ∈ P_j` (`j ≠ i₀`) has
  `d_{G[S]}(u) = S_sz − a_j`, so `d_{G[S]}(u) + |S| = 2 S_sz − a_j ≤ 2k + 2`.

*Proof of Part 6 (`K(S_{6, 3}) = 4`).* Upper bound: `S_{6, 3}` has `9 ≥ 7` vertices, so
Corollary 4 (`graphBound_of_card`) gives `K(S_{6, 3}) ≤ ⌊(9 − 1) / 2⌋ = 4`.
Lower bound: Label `V(S_{6, 3}) = Fin 9` with clique `{0, 1, 2, 3, 4, 5}` (two `3`-orbits
`{0, 1, 2}` and `{3, 4, 5}`) and independent set `{6, 7, 8}` (one `3`-orbit), invariant under
the order-`3` automorphism `σ = (0 1 2)(3 4 5)(6 7 8)`. Define the `σ`-invariant strict profile
on `Fin 9` by its orbit representatives (all other lists obtained by applying `σ` and `σ²`):
- `0`: `[7, 8, 4, 1, 5, 2, 3, 6]` (self rank `9`),
- `3`: `[4, 8, 0, 5, 1, 6, 7, 2]` (self rank `9`),
- `6`: `[2, 0, 5, 4, 3, 1]` (self rank `7`).

Suppose `μ` is a `3`-stable matching for this profile. Because `9` is odd, `μ` has a fixed point
`u ∈ Fin 9` (`exists_fixed_fin9`). Conjugating `μ` by `σ` or `σ²` preserves `3`-stability
(`s63Conj_isKStable`), so without loss of generality `μ(u) = u` for `u ∈ {0, 3, 6}`. Each of the
three cases yields a short forced propagation tree (9 leaves total, 3 per case, verified in pure Lean by
`s63_case0`, `s63_case3`, `s63_case6`):
- `μ(0) = 0` (`s63_case0`): `(0, 7)` forces `μ(7) ∈ {1, 3}`. If `μ(7) = 1`, `(1, 8)` forces
  `μ(8) ∈ {2, 4}`; `μ(8) = 2` lets `(0, 2)` `3`-block, while `μ(8) = 4` forces via `(4, 3)` that
  `μ(3)` has rank `< 4` yet `μ(3) ∉ {0, 4, 8}`, impossible. If `μ(7) = 3`, `(3, 5)` forces
  `μ(5) = 2`, and `(0, 2)` `3`-blocks.
- `μ(3) = 3` (`s63_case3`): `(3, 5)` forces `μ(5) ∈ {7, 2}`. If `μ(5) = 7`, `(7, 0)` forces
  `μ(0) ∈ {8, 4}`; `μ(0) = 8` forces `μ(1) = 6` via `(8, 1)`, leaving no valid partner of rank
  `< 4` for `2` via `(6, 2)`, while `μ(0) = 4` lets `(3, 4)` `3`-block. If `μ(5) = 2`, `(2, 6)`
  forces `μ(6) = 0`, `(0, 7)` forces `μ(7) = 1`, and `(1, 3)` `3`-blocks.
- `μ(6) = 6` (`s63_case6`): `(6, 2)` forces `μ(2) ∈ {7, 3}`. If `μ(2) = 7`, `(7, 0)` forces
  `μ(0) ∈ {8, 4}`; `μ(0) = 8` forces `μ(1) = 5` via `(8, 1)`, leaving no valid partner of rank
  `< 4` for `4` via `(5, 4)`, while `μ(0) = 4` lets `(4, 6)` `3`-block. If `μ(2) = 3`, `(3, 5)`
  forces `μ(5) = 7`, `(6, 4)` forces `μ(4) = 1`, and `(1, 8)` leaves no valid partner of rank
  `< 4` for `8`.

Thus no `3`-stable matching exists, so `K(S_{6, 3}) = 4`. ∎

Lean: `RoommatesGraph/VertexCoverTight.lean`
(`Roommates.graphBound_of_vertexCover_tight`, `Roommates.graphThreshold_le_of_vertexCover_tight`,
`Roommates.graphThreshold_le_vertexCover_sub_one`,
`Roommates.graphThreshold_le_of_vertexCover_internal_deg_tight`,
`Roommates.graphThreshold_le_three_of_vertexCover_le_four`,
`Roommates.exists_vertexCover_four_graphThreshold_eq_three`,
`Roommates.graphThreshold_completeMultipartite_le_of_cover_parts_tight`,
`Roommates.graphThreshold_completeSplit_six_three`,
`Roommates.exists_vertexCover_six_graphThreshold_eq_four`).

## 37. Asymmetric 3-colorable bounds and exact `K(K_{1,b,c})` (Theorem 39) [LEAN + HAND]

Theorem 36 (Section 34) settled the diagonal 1-apex complete tripartite family
`K(K_{1, b, b}) = ⌊(b + 3) / 2⌋` (`b ≥ 1`) by bounding the maximum degree `Δ = b + 1` outside the
apex (Theorem 8, `TwoHighDeg.lean`). That approach fails as soon as `c > b`, because vertices in
the `b`-part have degree `1 + c` (unbounded in `c`). Meanwhile, Theorems 34 and 38 treat
`A ∪ B` as a vertex cover and give `K(K_{1, b, c}) ≤ b`—twice the true value. Theorem 39 introduces
a two-stage Gale–Shapley cascade on any 3-colorable graph `(A, B, C)` with **no degree cap on `G`**
and **no size cap on `C`**, cutting the slope on `|B|` in half to `2|A| + |B| ≤ 2k ⇒ K(G) ≤ k`,
which is **exactly sharp at `2|A| + |B| = 2k + 1` for every `k ≥ 1`** and settles the entire
infinite two-parameter family `K_{1, b, c}` for all `b, c ≥ 1`.

**Theorem 39 (asymmetric 3-colorable stability threshold bounds and exact `K(K_{1, b, c})`)
[LEAN + HAND].**
Let `G` be a finite simple graph with a proper `3`-coloring `(A, B, C)` (pairwise disjoint
independent sets covering `V(G)`), with **no maximum-degree cap on `G`** and **no size cap on
`C`**.

1. *(Local asymmetric 3-colorable bound, `graphBound_of_threeColorable_local` /
   `graphThreshold_le_of_threeColorable_local`.)* Let `k ≥ 1`. If every `y ∈ B` satisfies
   `d_A(y) + |A| + |B| ≤ 2k` and every `z ∈ C` satisfies `d_G(z) ≤ 2k − 1`, then `K(G) ≤ k`.
2. *(Global asymmetric 3-colorable bound, `graphBound_of_threeColorable` /
   `graphThreshold_le_of_threeColorable` / `graphThreshold_le_of_threeColorable_parts`.)* For
   every `k ≥ 1`, if `2|A| + |B| ≤ 2k`, then `K(G) ≤ k`. Equivalently,
   `K(G) ≤ max(1, ⌊(2|A| + |B| + 1) / 2⌋)`.
3. *(Exact sharpness for every `k ≥ 1`, `exists_threeColorable_sharp`.)* For every `k ≥ 1`,
   `K_{1, 2k − 1, 2k − 1}` has a proper 3-coloring with `|A| = 1`, `|B| = 2k − 1` (so
   `2|A| + |B| = 2k + 1`) and `K(G) = k + 1`.
4. *(Asymmetric complete tripartite bound, `graphThreshold_completeTripartite_le_asymmetric`.)*
   For all `a, b, c ≥ 0` (`c` unrestricted) and `k ≥ 1`, if `2a + b ≤ 2k`, then
   `K(K_{a, b, c}) ≤ k`.
5. *(Exact threshold of ALL 1-apex complete tripartite graphs `K_{1, b, c}`,
   `graphThreshold_completeTripartite_one_eq`.)* For every `b ≥ 1` and `c ≥ 1` (arbitrary and
   unbalanced),
   `K(K_{1, b, c}) = ⌊(min(b, c) + 3) / 2⌋`.
6. *(Within-1 sandwich for ALL 2-apex complete tripartite graphs `K_{2, b, c}`,
   `graphThreshold_completeTripartite_two_sandwich`.)* For every `b ≥ 1` and `c ≥ 1`,
   `⌊(min(b, c) + 3) / 2⌋ ≤ K(K_{2, b, c}) ≤ ⌊(min(b, c) + 5) / 2⌋`.

*Proof.* For Part 1, fix a strict profile `p` on `G` and let `BC = B ∪ C`.
- *Stage 1*: Form the bipartite subgraph `G₁ ≤ G` between `A` and `BC` keeping only edges
  `{x, y}` (`x ∈ A, y ∈ BC`) with `p.rank y x ≤ k`. By Gale–Shapley (`Bipartite.lean`) on `G₁`
  under the restricted profile `p|_{G₁}`, obtain a `1`-stable matching `μ₁` of `G₁`. Every vertex
  `y ∈ BC` matched by `μ₁` satisfies `p.rank y (μ₁ y) ≤ k`, so `y` can never gain `k` ranks by
  switching to any neighbor (`p.rank y z + k ≥ 1 + k > p.rank y (μ₁ y)`).
- *Stage 2*: Let `B' = {y ∈ B : μ₁(y) = y}` and `C' = {z ∈ C : μ₁(z) = z}`. Form the bipartite
  subgraph `G₂ = G[B', C']` and run Gale–Shapley under `p|_{G₂}` to obtain a `1`-stable matching
  `μ₂` of `G₂`. Since `μ₁` and `μ₂` have disjoint supports, set `μ = μ₁ ∪ μ₂` (`unionDisjoint`).

We check that no edge `{u, v}` of `G` can `k`-block `μ`:
- *`B`-`C` edges*: If either endpoint is matched by `μ₁`, its partner has rank `≤ k`, impossible.
  Otherwise `u ∈ B'`, `v ∈ C'` (or symmetric), so `{u, v} ∈ E(G₂)`; because `μ₂` is `1`-stable
  on `G₂` under `p|_{G₂}`, `{u, v}` cannot `1`-block `μ₂`, hence cannot `k`-block `μ`.
- *`A`-`BC` edges `{x, y}` (`x ∈ A, y ∈ BC`)*: If `y` is matched by `μ₁`, `p.rank y (μ y) ≤ k`,
  impossible. Otherwise `μ₁(y) = y`:
  - If `p.rank y x ≤ k`, then `{x, y} ∈ E(G₁)`. Because `y` is unmatched in `μ₁` and `μ₁` is
    `1`-stable on `G₁`, `x` must be matched by `μ₁` to a partner it strictly prefers to `y`, so
    `p.rank x (μ x) = p.rank x (μ₁ x) < p.rank x y`, contradicting that `{x, y}` `k`-blocks `μ`.
  - If `p.rank y x ≥ k + 1`, then `k`-blocking forces `p.rank y (μ y) ≥ p.rank y x + k ≥ 2k + 1`.
    - If `y ∈ C'`, then `p.rank y (μ y) ≤ d_G(y) + 1 ≤ (2k − 1) + 1 = 2k`, contradiction.
    - If `y ∈ B'`, then `p.rank y (μ y) = |W| + 1`, where
      `W = {w ∈ N_G(y) : p.rank y w < p.rank y (μ y)}` (`rank_eq_card_lt_add_one`). Since `B` is
      independent, `W ⊆ (N_G(y) ∩ A) ∪ (C \ C') ∪ (W ∩ C')`. We have `|N_G(y) ∩ A| = d_A(y)`,
      `|C \ C'| ≤ |A|` (since `μ₁` injects `C \ C'` into `A`), and `|W ∩ C'| ≤ |B' \ {y}| ≤ |B| − 1`
      (for every `z ∈ W ∩ C'`, `y` strictly prefers `z` to `μ₂(y)` in `G₂`, so `1`-stability of
      `μ₂` forces `μ₂(z) ∈ B' \ {y}`, giving an injection `μ₂ : W ∩ C' → B' \ {y}`). Hence
      `p.rank y (μ y) = |W| + 1 ≤ d_A(y) + |A| + (|B| − 1) + 1 = d_A(y) + |A| + |B| ≤ 2k`,
      contradiction!

For Part 2: if `A = ∅`, then `G` is bipartite on `(B, C)` so `K(G) = 1 ≤ k`; otherwise `|A| ≥ 1`,
so every `y ∈ B` has `d_A(y) + |A| + |B| ≤ 2|A| + |B| ≤ 2k` and every `z ∈ C` has
`d_G(z) ≤ |A| + |B| ≤ 2|A| + |B| − 1 ≤ 2k − 1`, applying Part 1. Parts 3–6 follow by applying
Part 2 (plus swapping the `b` and `c` parts when `c < b`) together with Theorem 36a's lower bound
`K(K_{a, b, c}) ≥ k + 1` for `a ≥ 1, b, c ≥ 2k − 1`. ∎

Lean: `RoommatesGraph/ThreeColorableBound.lean`
(`Roommates.graphBound_of_threeColorable_local`,
`Roommates.graphThreshold_le_of_threeColorable_local`,
`Roommates.graphBound_of_threeColorable`, `Roommates.graphThreshold_le_of_threeColorable`,
`Roommates.graphThreshold_le_of_threeColorable_parts`,
`Roommates.graphThreshold_completeTripartite_le_asymmetric`,
`Roommates.graphThreshold_completeTripartite_one_eq`,
`Roommates.graphThreshold_completeTripartite_two_sandwich`,
`Roommates.exists_threeColorable_sharp`).

## 38. Sharp symmetric 3-colorable bound and exact unbalanced complete tripartite thresholds (Theorem 40) [LEAN + HAND]

Theorem 39 proved `2|A| + |B| ≤ 2k ⇒ K(G) ≤ k`, which is optimal when `|A| = 1`
(`K_{1, 2k − 1, 2k − 1}` has `K = k + 1`), but already leaves a gap of `1` on `K_{2, b, c}` and
degrades linearly in `|A|` rather than `(|A| + |B|) / 2`. Theorem 40 removes the asymmetry
completely: by adding a Stage-0 maximal mutual-top-`k` matching `ν` on `G` and raising Stage 1's
`A₁`-`B₁` rank cutoff from `k` to `2k`, the local bound on `B` jumps from `2k` to `3k`, giving
the sharp symmetric bound `|A| + |B| ≤ 2k − 1 ⇒ K(G) ≤ k`—strictly stronger than Theorem 39
whenever `|A| ≥ 3`, or `|A| = 2` and `|B|` is odd (matching Theorem 39 when `|A| = 2` and `|B|` is even)—and matching it at **every split `a + b = 2k` (`a, b ≥ 1`)** via a unified
1-exception tripartite obstruction.

**Theorem 40 (sharp symmetric 3-colorable bound and exact unbalanced complete tripartite
thresholds) [LEAN + HAND].** Let `G` be a finite simple graph with a proper 3-coloring
`(A, B, C)` (`A, B, C` independent sets partitioning `V(G)`).

1. *(Local 3-stage bound, `graphBound_of_threeColorable_sharp_local` /
   `graphThreshold_le_of_threeColorable_sharp_local`.)* For every `k ≥ 1`, if every `y ∈ B`
   satisfies `d_A(y) + |A| + |B| ≤ 3k` and every `z ∈ C` satisfies `d_G(z) ≤ 2k − 1`, then
   `GraphBound G k` (hence `K(G) ≤ k`), with no degree cap on `A ∪ B` and no size cap on `C`.
2. *(Global symmetric 3-colorable bound, `graphBound_of_threeColorable_sum` /
   `graphThreshold_le_of_threeColorable_sum` / `graphThreshold_le_of_threeColorable_sum_parts`.)*
   For every `k ≥ 1`, if `|A| + |B| ≤ 2k − 1`, then `K(G) ≤ k`. Equivalently,
   `K(G) ≤ ⌊(|A| + |B| + 2) / 2⌋` for every proper 3-coloring `(A, B, C)` of `G`.
3. *(Universal 3-colorable order bound, `graphThreshold_le_card_div_three_add_one`.)* Every
   3-colorable graph `G` (of arbitrary order and degree) satisfies `K(G) ≤ ⌊|V(G)| / 3⌋ + 1`.
4. *(Symmetric complete tripartite upper bound, `graphThreshold_completeTripartite_le_sum`.)* For
   all `a, b, c ≥ 0` (`c` unrestricted), `K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋`.
5. *(Matching lower bound at every split, `graphThreshold_completeTripartite_ge_of_sum`.)* For
   every `k ≥ 1`, `a ≥ 1`, `b ≥ 1`, `a + b ≥ 2k`, and `c ≥ 2k − 1`, `K(K_{a, b, c}) ≥ k + 1`.
6. *(Exact threshold for all large-third complete tripartite graphs,
   `graphThreshold_completeTripartite_eq_of_large_third`.)* For all `a ≥ 1`, `b ≥ 1`, and
   `c ≥ 2⌊(a + b) / 2⌋ − 1`, `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋`.
7. *(Exact `K(K_{2, b, c})` and `K(K_{t, t, c})`, `graphThreshold_completeTripartite_two_eq` /
   `graphThreshold_completeTripartite_sym_third_eq`.)* For all `1 ≤ b ≤ c` with `b` odd or
   `b < c`, `K(K_{2, b, c}) = ⌊(b + 4) / 2⌋` (closing Theorem 39's sandwich everywhere except the
   even diagonal `b = c = 2m`, where e.g. `K(K_{2, 2, 2}) = 2` while `K(K_{2, 2, c}) = 3` for all
   `c ≥ 3`). For all `t ≥ 1` and `c ≥ 2t − 1`, `K(K_{t, t, c}) = t + 1`.
8. *(Exact pointwise sharpness at every split, `exists_threeColorable_sum_sharp`.)* For every
   `k ≥ 1` and every split `a + b = 2k` (`a ≥ 1, b ≥ 1`), `K_{a, b, 2k − 1}` has `|A| = a`,
   `|B| = b`, `|C| = 2k − 1`, and `K(K_{a, b, 2k − 1}) = k + 1`.

*Proof.*
- *Upper bound (Part 1).* Fix a strict profile `p` on `G`.
  - *Stage 0*: Pick a maximal matching `ν` of the mutual top-`k` subgraph `M_k` on all of `G`
    (edges `{u, v}` with `p.rank u v ≤ k` and `p.rank v u ≤ k`). Every vertex matched by `ν` has
    rank `≤ k` and can never participate in a `k`-blocking pair. Partition `A = A₀ ⊔ A₁`,
    `B = B₀ ⊔ B₁`, `C = C₀ ⊔ C₁` into `ν`-matched (`A₀, B₀, C₀`) and `ν`-unmatched
    (`A₁, B₁, C₁`) vertices. By maximality of `ν`, no edge `{u, v}` inside `A₁ ∪ B₁ ∪ C₁` has both
    `p.rank u v ≤ k` and `p.rank v u ≤ k`.
  - *Stage 1*: Form the bipartite subgraph `G₁ ≤ G` between `A₁` and `B₁ ∪ C₁` keeping `A₁`-`B₁`
    edges `{x, y}` (`x ∈ A₁, y ∈ B₁`) with `p.rank y x ≤ 2k` and `A₁`-`C₁` edges `{x, z}`
    (`x ∈ A₁, z ∈ C₁`) with `p.rank z x ≤ k`. Run Gale–Shapley under `p|_{G₁}` to obtain a
    `1`-stable matching `μ₁` of `G₁`.
  - *Stage 2*: Let `B₂ = {y ∈ B₁ : μ₁(y) = y}` and `C₂ = {z ∈ C₁ : μ₁(z) = z}`. Run
    Gale–Shapley on `G₂ = G[B₂, C₂]` under `p|_{G₂}` to obtain a `1`-stable matching `μ₂` of
    `G₂`. Set `μ = ν ∪ μ₁ ∪ μ₂` (`unionDisjoint`).

  Check that no edge `{u, v}` inside `A₁ ∪ B₁ ∪ C₁` can `k`-block `μ`:
  - *`A₁`-`C₁` edge `{x, z}`*: If `z` is matched by `μ₁`, `p.rank z (μ z) ≤ k`, impossible.
    Otherwise `z ∈ C₂`: if `p.rank z x ≤ k`, then `{x, z} ∈ E(G₁)` and `1`-stability of `μ₁`
    forces `p.rank x (μ₁ x) < p.rank x z`, impossible; if `p.rank z x ≥ k + 1`, then `k`-blocking
    forces `p.rank z (μ z) ≥ 2k + 1`, contradicting `d_G(z) ≤ 2k − 1`.
  - *`B₁`-`C₁` edge `{y, z}`*: If `z` is matched by `μ₁`, `p.rank z (μ z) ≤ k`, impossible. If
    `y ∈ B₂, z ∈ C₂`, then `{y, z} ∈ E(G₂)` and `1`-stability of `μ₂` rules out `k`-blocking.
    If `y` is matched by `μ₁`, then `p.rank y (μ y) ≤ 2k`, so `k`-blocking forces
    `p.rank y z ≤ k`; by Stage-0 maximality of `ν`, `p.rank z y ≥ k + 1`, forcing
    `p.rank z (μ z) ≥ 2k + 1`, contradicting `d_G(z) ≤ 2k − 1`.
  - *`A₁`-`B₁` edge `{x, y}`*: If `p.rank y x ≤ 2k`, then `{x, y} ∈ E(G₁)`. If `y ∈ B₂`,
    `1`-stability of `μ₁` contradicts `k`-blocking. If `y` is matched by `μ₁`, then both `x` and
    `y` have `μ₁`-partners (or `x` is unmatched in `μ₁`) and `1`-stability of `μ₁` forbids `x` and
    `y` from both improving strictly over `μ₁`, hence forbids `k`-blocking. Finally, if
    `p.rank y x ≥ 2k + 1`, then `y ∈ B₂` (since `μ₁`-matched vertices of `B₁` have rank `≤ 2k`
    and cannot improve by `k` to a rank-`≥ 2k + 1` neighbor), and `k`-blocking forces
    `p.rank y (μ y) ≥ 3k + 1`. Yet `p.rank y (μ y) = |W| + 1`, where
    `W = {w ∈ N_G(y) : p.rank y w < p.rank y (μ y)}` partitions into four disjoint sets:
    `W_A ⊆ N_G(y) ∩ A`, `W_{C0} ⊆ C₀` (injected by `ν` into `A₀ ∪ B₀`, so
    `|W_{C0}| ≤ |A₀| + |B₀|`), `W_{C1m} ⊆ C₁ \ C₂` (injected by `μ₁` into `A₁`, so
    `|W_{C1m}| ≤ |A₁|`), and `W_{C2} ⊆ C₂` (injected by `μ₂` into `B₂ \ {y}`, so
    `|W_{C2}| ≤ |B₂| − 1 ≤ |B₁| − 1`). Thus
    `p.rank y (μ y) = |W| + 1 ≤ d_A(y) + (|A₀| + |B₀|) + |A₁| + (|B₁| − 1) + 1 = d_A(y) + |A| + |B| ≤ 3k`,
    contradiction!

- *Global upper bounds (Parts 2–4).* If `|A| + |B| ≤ 2k − 1`, then every `z ∈ C` has
  `d_G(z) ≤ |A| + |B| ≤ 2k − 1`, and assuming without loss of generality `|A| ≤ |B|` (swapping
  `A, B` if needed) we have `|A| ≤ k − 1`, hence for every `y ∈ B`,
  `d_A(y) + |A| + |B| ≤ 2|A| + |B| ≤ (k − 1) + (2k − 1) = 3k − 2 ≤ 3k`, applying Part 1. For
  Part 3, order the three color classes so `|C| ≥ |A|, |B|`; then `|A| + |B| ≤ ⌊2|V| / 3⌋`, so
  `⌊(|A| + |B| + 2) / 2⌋ ≤ ⌊|V| / 3⌋ + 1`.

- *Lower bound & exact thresholds (Parts 5–8).*
  1. *Unified 1-exception obstruction lemma (`not_isKStable_of_party_one_exc`).* Suppose a graph `G`
     and ranking `rank` (`k ≥ 1`) have three distinct party vertices `b₀, b₁, b₂` (indices in
     `Fin 3`) with `G.Adj b_r b_{r+1}`, `rank(b_r, b_{r+1}) + k ≤ rank(b_r, b_{r+2})`, and
     `rank(b_r, b_{r+2}) + k ≤ rank(b_r, b_r)`; a set `P` of pads disjoint from `{b₀, b₁, b₂}`
     containing every non-party neighbor of every `b_r`; a fixed-point-free involution
     `mate : P → P` with `G.Adj x (mate x)` and `rank(x, mate x) = 1`; `rank(x, x) > k` for all
     `x ∈ P`; and a distinguished pad `x₀ ∈ P` satisfying `rank(b₀, b₂) + k ≤ rank(b₀, x₀)` such
     that every `x ∈ P` and neighbor `y ≠ mate x` with `rank(x, y) ≤ k` satisfies either
     `(x, y) = (x₀, b₀)` or (`y ∈ P` and `rank(y, x) > k`). Then no `k`-stable matching `μ` exists.

     *Proof of lemma.* Suppose `μ` is `k`-stable, and let `U = {x ∈ P : rank(x, μ x) > k}` and
     `H = {x ∈ P : μ x ≠ mate x ∧ rank(x, μ x) ≤ k}`. For each `x ∈ U`, `μ(x) ≠ mate(x)` (since
     `rank(x, mate x) = 1 ≤ k`), and `rank(mate x, μ(mate x)) ≤ k` (otherwise `{x, mate x}`
     `k`-blocks `μ` since both rank each other `1` and their partners `> k`); thus `mate` injects
     `U` into `H`, giving `|U| ≤ |H|`. Moreover, for any `h ∈ H` with `(h, μ h) ≠ (x₀, b₀)`,
     `μ(h) ≠ h` (as `rank(h, h) > k`), so `{h, μ h} ∈ E(G)` and the 1-exception hypothesis forces
     `μ(h) ∈ P` and `rank(μ h, h) > k`, i.e. `μ(h) ∈ U`. In particular, any pad `x ∈ P` with
     `μ(x) ∉ P` satisfies either `x ∈ U` or `(x, μ x) = (x₀, b₀)`.
     - *Case 1 (`μ(x₀) ≠ b₀`):* `μ` injects all of `H` into `U`, so `|H| ≤ |U| ≤ |H|` and
       `μ(H) = U`. No party vertex `b_r` can match a pad `p ∈ P`, since then `p ∈ U = μ(H)` would
       force `b_r = μ(p) ∈ H ⊆ P`, impossible. Hence `μ` restricts to an involution of the 3-element
       set `{b₀, b₁, b₂}`, which must fix some `b_r` (`μ(b_r) = b_r`). Then
       `μ(b_{r+2}) ∈ {b_{r+1}, b_{r+2}}`, so `{b_{r+2}, b_r}` `k`-blocks `μ` because
       `rank(b_{r+2}, b_r) + k ≤ rank(b_{r+2}, b_{r+1}) ≤ rank(b_{r+2}, b_{r+2})` and
       `rank(b_r, b_{r+2}) + k ≤ rank(b_r, b_r)`.
     - *Case 2 (`μ(x₀) = b₀`):* Set `H' = H \ {x₀}` and `U_hit = μ(H')`. Because `x₀ ∉ H'`, `μ`
       injects `H'` into `U`, so `U_hit ⊆ U` and `|U_hit| = |H'| ≥ |H| − 1 ≥ |U| − 1`, giving
       `|U \ U_hit| ≤ 1`. Any `b_r` (`r ∈ {1, 2}`) matched to a pad `p ∈ P` cannot have
       `(p, b_r) = (x₀, b₀)`, so `p ∈ U`, and `p ∉ U_hit` (else `b_r = μ(p) ∈ H' ⊆ P`), so
       `μ(b_r) ∈ U \ U_hit`. Meanwhile neither `b₁` nor `b₂` can match `b₀ = μ(x₀)`. If
       `μ(b₁) = b₁`, then `{b₀, b₁}` `k`-blocks `μ` since
       `rank(b₀, b₁) + k ≤ rank(b₀, b₂) < rank(b₀, b₂) + k ≤ rank(b₀, x₀) = rank(b₀, μ b₀)` and
       `rank(b₁, b₀) + k ≤ rank(b₁, b₁)`. If `μ(b₂) ∈ {b₁, b₂}` (which also covers `μ(b₁) = b₂`),
       then `{b₀, b₂}` `k`-blocks `μ` since `rank(b₀, b₂) + k ≤ rank(b₀, x₀) = rank(b₀, μ b₀)` and
       `rank(b₂, b₀) + k ≤ rank(b₂, b₁) ≤ rank(b₂, b₂)`. Hence **both** `b₁` and `b₂` must match
       pads (forcing a third pad outside `P`, alongside `x₀`), putting two distinct vertices
       `μ(b₁), μ(b₂)` into `U \ U_hit` and yielding `2 ≤ |U \ U_hit| ≤ 1`, contradiction.

  2. *Explicit `triRank` construction and verification.* By monotonicity it suffices to prove
     `K(K_{a, b, 2k − 1}) ≥ k + 1` for `k ≥ 1` and `a + b = 2k` (`a, b ≥ 1`). The cases `a = 1` or
     `b = 1` are Theorem 36a (`graphThreshold_completeTripartite_ge_of_apex`). For `2 ≤ a ≤ 2k − 2`
     (so `k ≥ 2`, `b = 2k − a ≥ 2`), set `pA = a − 1 ≥ 1`, `pB = b − 1 ≥ 1`, and
     `m = pA + pB = 2k − 2`. Label the three parts of `K_{pA + 1, pB + 1, m + 1}` as:
     - part `0` (`deg = m + pB + 2 = 2k + pB`): `{a*, A_0, …, A_{pA − 1}}`;
     - part `1` (`deg = m + pA + 2 = 2k + pA`): `{b*, B_0, …, B_{pB − 1}}`;
     - part `2` (`deg = m + 2 = 2k`): `{c*, C_0, …, C_{m − 1}}`.
     Set party vertices `b₀ = a*`, `b₁ = b*`, `b₂ = c*`, pads `P = {A_i, B_j, C_t}`, distinguished
     exception pad `x₀ = B_0`, index map `ι(A_i) = i ∈ {0,…,pA−1}`,
     `ι(B_j) = pA + j ∈ {pA,…,m−1}`, and mate pairs `A_i ↔ C_i` and `B_j ↔ C_{pA + j}`. Define the
     cyclic distance `d(u, v) = (v + m − u) mod m ∈ {0,…,m−1}` on `ℤ/mℤ`; then `d(u, v) = 0 ⇔ u = v`,
     `v ↦ d(u, v)` is bijective for each `u`, and `d(u, v) + d(v, u) = m = 2k − 2` for `u ≠ v`.
     Define `triRank` (with self-rank `deg + 1`) explicitly by:
     - `a*` (`deg = 2k + pB ≥ 2k + 1` since `pB ≥ 1`): `b* ↦ 1`; `C_t ↦ 2 + t` (`t < k − 1`),
       `c* ↦ k + 1`, `C_t ↦ 3 + t` (`k − 1 ≤ t < m`, covering `k + 2 … 2k`);
       `B_j ↦ m + 3 + j = 2k + 1 + j` (covering `2k + 1 … 2k + pB`).
     - `b*` (`deg = 2k + pA`): `c* ↦ 1`; `C_t ↦ 2 + t` (`t < k − 1`), `a* ↦ k + 1`, `C_t ↦ 3 + t`
       (`k − 1 ≤ t < m`, covering `k + 2 … 2k`); `A_i ↦ m + 3 + i = 2k + 1 + i` (covering
       `2k + 1 … 2k + pA`).
     - `c*` (`deg = 2k`): `a* ↦ 1`; each `x ∈ {A_i, B_j}` with `u = ι(x) ∈ {0,…,m−1}` gets
       `2 + u` (`u < k − 1`) or `3 + u` (`k − 1 ≤ u < m`), with `b* ↦ k + 1`.
     - `C_t` (`deg = 2k`): `x ∈ {A_i, B_j}` gets `1 + d(t, ι(x))` (covering `{1,…,m}` with mate at
       `1`), `a* ↦ m + 1 = 2k − 1`, `b* ↦ m + 2 = 2k`.
     - `A_i` (`deg = 2k + pB`): `C_t` with `d = d(i, t)` gets `1 + d` if `d < k − 1` (covering
       `1 … k − 1`, mate at `1`) and `1 + pB + d` if `k − 1 ≤ d < m` (covering `k + pB … 2k + pB − 2`);
       `B_j ↦ k + j` (covering `k … k + pB − 1`); `b* ↦ 2k + pB − 1`; `c* ↦ 2k + pB`.
     - `B_0` (`deg = 2k + pA`): `C_t` with `d = d(pA, t)` gets `1 + d` if `d < k − 1` (covering
       `1 … k − 1`, mate at `1`) and `2 + d` if `k − 1 ≤ d < m` (covering `k + 1 … 2k − 1`);
       `a* ↦ k` (the unique exception!); `A_i ↦ m + 2 + i = 2k + i` (covering `2k … 2k + pA − 1`);
       `c* ↦ 2k + pA`.
     - `B_j` (`j ≥ 1`, `deg = 2k + pA`): `C_t` with `d = d(pA + j, t)` gets `1 + d` if `d < k − 1`
       (covering `1 … k − 1`, mate at `1`) and `1 + pA + d` if `k − 1 ≤ d < m` (covering
       `k + pA … 2k + pA − 2`); `A_i ↦ k + i` (covering `k … k + pA − 1`); `a* ↦ 2k + pA − 1`;
       `c* ↦ 2k + pA`.

     *Verification of strictness and obstruction hypotheses.* Every vertex's list partitions
     `{1,…,deg}` into pairwise disjoint integer intervals of the exact right sizes (using bijectivity
     of `d(u, ·)` and `m = 2k − 2`), so `triRank` is a strict profile. Each party vertex `b_r` has
     `rank(b_r, b_{r+1}) = 1`, `rank(b_r, b_{r+2}) = k + 1`, and `rank(b_r, b_r) ≥ 2k + 1`; for
     `b₀ = a*` and `x₀ = B_0`, `deg(a*) = 2k + pB ≥ 2k + 1` ensures
     `rank(a*, c*) + k = 2k + 1 = rank(a*, B_0)`. Every pad ranks its mate at `1` and itself at
     `deg + 1 ≥ 2k + 1 > k`. For the 1-exception condition on non-mate pairs `(x, y)` with `x ∈ P`
     and `rank(x, y) ≤ k`:
     - *Pad to party:* every pad ranks `b*, c*` at `≥ 2k − 1 > k`, and ranks `a*` at `≥ 2k − 1 > k`
       except `B_0` which ranks `a*` at `k`, yielding `(x, y) = (B_0, a*) = (x₀, b₀)`.
     - *`A_i` to `B_j` and vice versa:* `rank(A_i, B_j) = k + j ≤ k ⇔ j = 0`, and `B_0` ranks every
       `A_i` at `2k + i ≥ 2k > k`. Conversely, for `j ≥ 1`, `rank(B_j, A_i) = k + i ≤ k ⇔ i = 0`,
       and `A_0` ranks `B_j` (`j ≥ 1`) at `k + j ≥ k + 1 > k`.
     - *`{A_i, B_j}` to non-mate `C_t`:* if `x` (index `u`) ranks `C_t` (`t ≠ u`) at `≤ k`, then
       `1 ≤ d(u, t) ≤ k − 2`, so `d(t, u) = (2k − 2) − d(u, t) ≥ k` and
       `rank(C_t, x) = 1 + d(t, u) ≥ k + 1 > k`.
     - *`C_t` to non-mate `x ∈ {A_i, B_j}`:* if `rank(C_t, x) = 1 + d(t, u) ≤ k` (`u ≠ t`), then
       `1 ≤ d(t, u) ≤ k − 1`, so `d(u, t) = (2k − 2) − d(t, u) ≥ k − 1`, placing `C_t` in `x`'s
       second block with rank `≥ (k − 1) + 2 = k + 1 > k`.
     Applying `not_isKStable_of_party_one_exc` gives `K(K_{a, b, 2k − 1}) ≥ k + 1`. Parts 6–8 then
     follow immediately from Parts 4 and 5. ∎

Lean: `RoommatesGraph/ThreeColorableSharp.lean`
(`Roommates.graphBound_of_threeColorable_sharp_local`,
`Roommates.graphThreshold_le_of_threeColorable_sharp_local`,
`Roommates.graphBound_of_threeColorable_sum`,
`Roommates.graphThreshold_le_of_threeColorable_sum`,
`Roommates.graphThreshold_le_of_threeColorable_sum_parts`,
`Roommates.graphThreshold_le_card_div_three_add_one`,
`Roommates.graphThreshold_completeTripartite_le_sum`,
`Roommates.graphThreshold_completeTripartite_ge_of_sum`,
`Roommates.graphThreshold_completeTripartite_eq_of_large_third`,
`Roommates.graphThreshold_completeTripartite_two_eq`,
`Roommates.graphThreshold_completeTripartite_sym_third_eq`,
`Roommates.exists_threeColorable_sum_sharp`).

## 39. Even-order complete tripartite bound via Discrete IVT and complete `K(K_{2, b, c})` classification (Theorem 41) [LEAN + HAND]

Theorem 40 determined `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋` for all `c ≥ 2⌊(a + b) / 2⌋ − 1`,
leaving open the near-balanced regime `a ≤ b ≤ c < 2⌊(a + b) / 2⌋ − 1` — in particular the
even-diagonal family `K_{2, 2m, 2m}` (`m ≥ 1`), where Theorem 40 yields only `m + 1 ≤ K ≤ m + 2`.
Theorem 41 settles the entire even-order regime `2 ∣ (a + b + c)` with `a + b ≤ 2k`, `a + c ≤ 2k`
(with **no degree cap on part `A`**), closing `K(K_{2, b, c})` completely for all `b, c ≥ 1` and
strictly improving Theorem 40 across the two-parameter even diagonal `K_{2r, 2m, 2m}` (`1 ≤ r ≤ m`).

**Theorem 41 (even-order complete tripartite bound and complete `K(K_{2, b, c})` classification).**
Let `G` be a finite simple graph on `V` with `2 ∣ |V|`, let `k ≥ 1`, and let `V = A ⊔ B ⊔ C` be a
partition into pairwise disjoint independent sets that are pairwise complete to one another (so
`G ≅ K_{|A|, |B|, |C|}`).

1. *(General graph and complete tripartite upper bound)* If `|A| + |B| ≤ 2k` and `|A| + |C| ≤ 2k`,
   then `GraphBound G k` and `K(G) ≤ k`. Consequently, for all `a, b, c : ℕ` with `2 ∣ (a + b + c)`,
   `k ≥ 1`, `a + b ≤ 2k`, and `a + c ≤ 2k`, `K(K_{a, b, c}) ≤ k`.
2. *(Two-parameter even diagonal)* For all `r, m : ℕ` with `1 ≤ r + m`,
   `K(K_{2r, 2m, 2m}) ≤ r + m` (strictly improving Theorem 40's `r + m + 1` for all `1 ≤ r ≤ m`,
   and recovering Theorem 19's `K(K_{2m, 2m, 2m}) = 2m` at `r = m`).
3. *(Exact even diagonal `a = 2`)* For every `m ≥ 1`, `K(K_{2, 2m, 2m}) = m + 1`.
4. *(Complete classification of `K(K_{2, b, c})`)* For all `b, c ≥ 1`,
   `K(K_{2, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 1 else ⌊(min(b, c) + 4) / 2⌋`.
5. *(Explicit parity-jump plateau)* For every `m ≥ 1`,
   `K(K_{2, 2m − 1, 2m − 1}) = K(K_{2, 2m, 2m}) = m + 1 < m + 2 = K(K_{2, 2m, 2m + 1})`.

*Proof.*

**Step 1 (Bipartite one-edge deletion sensitivity).** Let `H' ≤ H ≤ G` be bipartite graphs sharing
a proper `2`-coloring `col : V → Bool` such that every edge of `H` other than one deleted edge
`{a₀, w₀}` lies in `H'`. Let `μ` be `1`-stable on `(H, p|_H)` and `μ'` be `1`-stable on
`(H', p|_{H'})`, and let `D = {v ∈ V : (μ(v) ≠ v ∧ μ'(v) = v) ∨ (μ(v) = v ∧ μ'(v) ≠ v)}` be the
set of vertices whose matchedness status differs between `μ` and `μ'`. We prove `|D| ≤ 2`.

- *One-stability step:* if `K ≤ G`, `ν` is `1`-stable on `(K, p|_K)`, `K.Adj u v`, and `u` strictly
  prefers `v` over `ν(u)` (either `ν(u) = u` or `p.rank u v < p.rank u (ν(u))`), then `ν(v) ≠ v`
  and `p.rank v (ν(v)) < p.rank v u` (otherwise `{u, v}` `1`-blocks `ν` on `K`).
- *Deterministic backward walk:* for any `x ∈ V`, define `backWalk(x, 0) = x` and
  `backWalk(x, n + 1) = μ'(backWalk(x, n))` if `n` is even, `μ(backWalk(x, n))` if `n` is odd.
  Say `Reaches(x, v)` holds if there exists `j ≥ 0` with `backWalk(x, j) = v` and both
  `μ(backWalk(x, t)) ≠ backWalk(x, t)` and `μ'(backWalk(x, t)) ≠ backWalk(x, t)` for all `t < j`.
  For any fixed `x`, at most one `v ∈ D` satisfies `Reaches(x, v)`: if `v₁, v₂ ∈ D` have witnesses
  `j₁, j₂`, then `j₁ < j₂` is impossible because `v₁ = backWalk(x, j₁)` is unmatched in either `μ`
  or `μ'` while `j₂`'s witness requires `backWalk(x, t)` to be matched in both for all `t < j₂`;
  symmetrically `¬(j₂ < j₁)`, so `j₁ = j₂` and `v₁ = v₂`.
- *Forward walk from `v₀ ∈ D` with `μ(v₀) ≠ v₀, μ'(v₀) = v₀` (`fwdDrop`):* define `x_0 = v₀`,
  `x_{2i+1} = μ(x_{2i})`, `x_{2i+2} = μ'(x_{2i+1})`. By induction on `n`, as long as no earlier
  `μ`-edge `{x_{2i}, x_{2i+1}}` (`i < n`) equals `{a₀, w₀}`, every `x_{2i} x_{2i+1}` lies in `H'`
  and alternating applications of the one-stability step on `μ'` and `μ` yield: `μ(x_{2n}) ≠ x_{2n}`,
  `H'.Adj x_{2i} x_{2i+1}`, `H'.Adj x_{2i+1} x_{2i+2}`, `p.rank(x_{2i+1}, x_{2i+2}) < p.rank(x_{2i+1}, x_{2i})`,
  `p.rank(x_{2i+2}, x_{2i+3}) < p.rank(x_{2i+2}, x_{2i+1})`, and `μ'(x_t) ≠ x_t` for all
  `1 ≤ t ≤ 2n`. All edges along the walk lie in `H`, so `col(x_t)` alternates with `t mod 2`.
  Hence `x_a = x_b` (`0 ≤ a ≤ b ≤ 2n`) forces `a ≡ b (mod 2)`; applying the same involution
  (`μ` or `μ'`) repeatedly decreases `(a, b)` until `a = 0`, where `b > 0` contradicts `μ'(x_0) = x_0`
  vs `μ'(x_b) ≠ x_b`. Thus `x_0, …, x_{2n}` are pairwise distinct. By finiteness of `V`, there is a
  minimal `m` with `{x_{2m}, x_{2m+1}} = {a₀, w₀}`. Then `x_{2m} ∈ {a₀, w₀}`,
  `backWalk(x_{2m}, 2m - t) = x_t` for all `0 ≤ t ≤ 2m` (in particular `backWalk(x_{2m}, 2m) = v₀`),
  and every `x_t` with `1 ≤ t ≤ 2m` is matched in both `μ` and `μ'`. Thus `Reaches(a₀, v₀) ∨ Reaches(w₀, v₀)`.
- *Forward walk from `v₀ ∈ D` with `μ(v₀) = v₀, μ'(v₀) ≠ v₀` (`fwdGain`):* symmetrically define
  `y_0 = v₀`, `y_{2i+1} = μ'(y_{2i})`, `y_{2i+2} = μ(y_{2i+1})`. The first step `H'.Adj y_0 y_1`
  lies in `H`, giving `μ(y_1) ≠ y_1` and `p.rank(y_1, y_2) < p.rank(y_1, y_0)`. While no earlier
  `μ`-edge `{y_{2i+1}, y_{2i+2}}` equals `{a₀, w₀}`, alternating one-stability steps keep
  `y_0, …, y_{2n+1}` distinct (by `col` parity and `μ(y_0) = y_0` vs `μ(y_t) ≠ y_t` for `t ≥ 1`).
  At the minimal `m` with `{y_{2m+1}, y_{2m+2}} = {a₀, w₀}`, `y_{2m+1} ∈ {a₀, w₀}`,
  `backWalk(y_{2m+1}, 2m + 1) = v₀`, and `backWalk(y_{2m+1}, j) = y_{2m+1-j}` is matched in both
  `μ` and `μ'` for all `j < 2m + 1`, giving `Reaches(a₀, v₀) ∨ Reaches(w₀, v₀)`.
- Combining uniqueness at `a₀` and `w₀` yields `|D| ≤ 1 + 1 = 2`. For any disjoint `U_B, U_C ⊆ V`
  and imbalance `δ(ν) := |{z ∈ U_C : ν(z) = z}| − |{y ∈ U_B : ν(y) = y}| ∈ ℤ`,
  `δ(μ) − δ(μ') ≤ |{z ∈ U_C : μ(z) = z ∧ μ'(z) ≠ z}| + |{y ∈ U_B : μ(y) ≠ y ∧ μ'(y) = y}| ≤ |D| ≤ 2`.

**Step 2 (Even parity of positive imbalance).** Let `U_A, U_B, U_C` be pairwise disjoint with
`2 ∣ (|U_A| + |U_B| + |U_C|)`, and let `H ≤ G` be bipartite between `U_A` and `U_B ∪ U_C` containing
all `U_A`–`U_C` edges. If `μ₁` is `1`-stable on `(H, p|_H)` and `δ(μ₁) > 0`, then `U_C` has an
unmatched vertex `z₀`. Since `H.Adj a z₀` for every `a ∈ U_A`, `1`-stability forces every `a ∈ U_A`
to be matched in `μ₁`. Because `μ₁` matches `U_A` bijectively onto `(U_B ∪ U_C) ∩ V(μ₁)`,
`|{y ∈ U_B : μ₁(y) = y}| + |{z ∈ U_C : μ₁(z) = z}| = |U_B| + |U_C| − |U_A| ≡ |U_A| + |U_B| + |U_C| ≡ 0 (mod 2)`.
Hence `δ(μ₁)` is even and positive, so `δ(μ₁) ≥ 2`.

**Step 3 (Discrete Intermediate Value Theorem and Stage 1+2 gluing).** Given a strict profile `p`
on `G`, note `deg_G(y) = |A| + |C| ≤ 2k` for all `y ∈ B` and `deg_G(z) = |A| + |B| ≤ 2k` for all
`z ∈ C`. Let `μ₀` be a maximal mutual-top-`k` matching of `(G, p)` (`exists_max_good_matching`),
and let `U_A, U_B, U_C` be the `μ₀`-unmatched subsets of `A, B, C`. Since `|V(μ₀)|` and `|V|` are
even, `2 ∣ (|U_A| + |U_B| + |U_C|)`.

For any `S ⊆ U_A × U_B`, define the bipartite subgraph `H_S ≤ G` between `U_A` and `U_B ∪ U_C`
containing: all `U_A`–`U_C` edges, all hot `U_A`–`U_B` edges (`p.rank y a ≤ k`), and all pairs in
`S`. Let `μ_full` be a `1`-stable matching of `H_{U_A × U_B}` (which is the complete bipartite graph
between `U_A` and `U_B ∪ U_C`, symmetric in `B` and `C`). By swapping `B` and `C` if necessary, we
may assume `δ(μ_full) ≥ 0`.

We show by strong induction on `|S|` that starting from any `S ⊆ U_A × U_B` admitting a `1`-stable
matching `μ` of `H_S` with `δ(μ) ≥ 0`, either `H_∅ = G_BC` has a `1`-stable matching with `δ ≥ 0`,
or some `S' ⊆ S` has a `1`-stable matching with `δ = 0`:
- If `δ(μ) = 0`, take `S' = S`. If `S = ∅`, then `H_∅` already has `δ(μ) ≥ 0`.
- Otherwise `S ≠ ∅` and `δ(μ) > 0`, so Step 2 gives `δ(μ) ≥ 2`. Pick `e ∈ S`, set `S₁ = S \ {e}`,
  and let `μ₁` be a `1`-stable matching of `H_{S₁}` (by Gale–Shapley, `graphBound_one_of_bipartite`).
  By Step 1, `δ(μ) − δ(μ₁) ≤ 2`, so `δ(μ₁) ≥ 0`, and the induction hypothesis applies to `S₁`.

In either outcome we obtain a subgraph `H = H_{S*}` and a `1`-stable matching `μ₁` on `(H, p|_H)`
with `B₂ = {y ∈ U_B : μ₁(y) = y}` and `C₂ = {z ∈ U_C : μ₁(z) = z}` satisfying `|B₂| ≤ |C₂|`, where
either `|B₂| = |C₂|` (balanced) or `S* = ∅` (so every `U_A`–`U_B` edge of `H` satisfies
`p.rank y a ≤ k`). Let `μ₂` be a `1`-stable matching on the complete bipartite subgraph
`G₂ = G[B₂, C₂]`, and form the disjoint union `μ = μ₀ ∪ μ₁ ∪ μ₂`. Because `G₂` is complete bipartite
with `|B₂| ≤ |C₂|`, `1`-stability forces `μ₂` to match every `y ∈ B₂` (and every `z ∈ C₂` as well
when `|B₂| = |C₂|`). Thus every `y ∈ U_B` is matched in `μ`.

We verify that no edge `{u, v}` of `G` `k`-blocks `μ`:
- *Either endpoint matched in `μ₀`:* its partner has rank `≤ k`, so it cannot gain `k` (all neighbor
  ranks are `≥ 1`). Thus `u, v ∈ U_A ∪ U_B ∪ U_C`, and by maximality of `μ₀`,
  `¬(p.rank u v ≤ k ∧ p.rank v u ≤ k)`.
- *`u = a ∈ U_A`, `v = w ∈ U_B ∪ U_C`:*
  - If `H.Adj a w`: since `μ(a) = μ₁(a)` and `p.rank w (μ(w)) ≤ p.rank w (μ₁(w))` (being matched in
    `μ₂` only improves `w`'s rank over being unmatched in `μ₁`), `{a, w}` `k`-blocking `μ` (`k ≥ 1`)
    would `1`-block `μ₁` on `H`, contradiction.
  - If `¬ H.Adj a w`: then `w ∈ U_B` (all `U_A`–`U_C` edges lie in `H`) and `p.rank w a > k` (all
    hot edges lie in `H`). Since `w ∈ U_B` is matched in `μ` and `deg_G(w) ≤ 2k`, gaining `k` forces
    `p.rank w a ≤ deg_G(w) − k ≤ k`, contradiction.
- *`u = y ∈ U_B`, `v = z ∈ U_C`:* since `y ∈ U_B` is matched in `μ` and `deg_G(y) ≤ 2k`, gaining `k`
  forces `p.rank y z ≤ k`.
  - If `z` is matched in `μ`: similarly `p.rank z y ≤ deg_G(z) − k ≤ k`, contradicting maximality
    of `μ₀`.
  - If `z` is unmatched in `μ`: then `z ∈ C₂` is unmatched in `μ₂`, which rules out the balanced
    case `|B₂| = |C₂|`, so we are in the `S* = ∅` (`G_BC`) case. If `y ∈ B₂`, then `G₂.Adj y z`,
    `μ₂(z) = z`, and `y` gains `k ≥ 1` over `μ(y) = μ₂(y)`, so `{y, z}` `1`-blocks `μ₂` on `G₂`,
    contradiction. If `y ∉ B₂`, then `y` is matched in `μ₁` to some `a ∈ U_A` along an edge of
    `H_∅ = G_BC`, so `p.rank y (μ(y)) = p.rank y a ≤ k`, making it impossible for `y` to gain `k`.

Hence `μ` is `k`-stable, proving Part 1.

**Step 4 (Corollaries, Parts 2–5).**
- *Part 2:* set `(a, b, c, k) = (2r, 2m, 2m, r + m)` in Part 1 (`2 ∣ (2r + 4m)` and
  `2r + 2m = 2(r + m)`).
- *Part 3:* `K(K_{2, 2m, 2m}) ≤ m + 1` by Part 2 with `r = 1`, and `K(K_{2, 2m, 2m}) ≥ m + 1` by
  Theorem 40 (`graphThreshold_completeTripartite_ge_of_sum` with `a = 2, b = 2m, c = 2m, k = m`).
- *Parts 4–5:* combine Part 3 (`b = c` even) with Theorem 40's exact formula
  `graphThreshold_completeTripartite_two_eq` (`b` odd or `b < c`) and `b ↔ c` symmetry. ∎

Lean: `RoommatesGraph/EvenTripartite.lean`
(`Roommates.graphBound_of_even_completeTripartite`,
`Roommates.graphThreshold_le_of_even_completeTripartite`,
`Roommates.graphThreshold_completeTripartite_le_even`,
`Roommates.graphThreshold_completeTripartite_even_diag_le`,
`Roommates.graphThreshold_completeTripartite_two_even_eq`,
`Roommates.graphThreshold_completeTripartite_two_eq_all`,
`Roommates.graphThreshold_completeTripartite_two_eq_all_sym`,
`Roommates.graphThreshold_completeTripartite_two_even_jump`).
## 40. Balanced-orientation lower bounds, dense minimum-degree thresholds, and complete multipartite sandwiches (Theorem 42) [LEAN + HAND]

Previous lower-bound proofs in this repository (`TightStable.lean`, `CompleteLower.lean`,
`Multipartite.lean`, `ApexTripartite.lean`, `ThreeColorableSharp.lean`) built the non-mate
rank-`≤ k` tournament on the pad set `P` by hand using explicit circulant or modular arithmetic.
Theorem 42 replaces those ad-hoc constructions with a general **balanced-orientation method** that
works on *any* graph possessing a triangle and a high-degree pad matching, immediately yielding
universal minimum-degree lower bounds and resolving both the entire two-parameter even tripartite
diagonal `K_{2r, 2m, 2m}` (left open by Theorem 41) and all balanced complete `r`-partite graphs
to within `1` (exact for `K_{2m, 2m, 2m, 2m}`).

### 40.1. Balanced orientation of any finite simple graph (classical helper)

**Lemma 42.1 (`exists_balanced_orientation`, classical).** Every finite simple graph `H = (V, E)`
admits an asymmetric orientation `dir : V × V → Bool` of its edges (`dir u v = true ⇒ H.Adj u v`,
`dir u v = true ⇒ dir v u = false`, `H.Adj u v ⇒ dir u v ∨ dir v u`) such that
`d^+(v) ≥ ⌊deg_H(v) / 2⌋` for every `v ∈ V` (the proof below internally establishes the stronger
imbalance bound `|d^+(v) − d^-(v)| ≤ 1`, and the exported Lean lemma exposes
`H.degree v / 2 ≤ d^+(v)`).

*Proof.* Among the finite nonempty set of all valid asymmetric orientations of `H`, choose one
minimizing the quadratic imbalance potential `Φ(dir) = ∑_{v ∈ V} (d^+(v) − d^-(v))^2`. Suppose for
contradiction that some vertex `u` has `|d^+(u) − d^-(u)| ≥ 2`; by symmetry assume
`d^+(u) − d^-(u) ≥ 2` (otherwise reverse the orientation, which preserves `Φ`). Let `R` be the set
of vertices reachable from `u` along directed edges of `dir`. Since every edge leaving `R` must end
in `R`, summing `d^+(v) − d^-(v)` over `v ∈ R` counts only arcs entering `R` from `V \ R` with a
negative sign, so `∑_{v ∈ R} (d^+(v) − d^-(v)) ≤ 0`. Because `d^+(u) − d^-(u) ≥ 2`, there must exist `w ∈ R` with `d^+(w) − d^-(w) ≤ −1`. Reversing
every arc along a simple (`Nodup`) directed path `u = v_0 → v_1 → … → v_ℓ = w` leaves
`d^+ − d^-` unchanged on all interior vertices, decreases `a = d^+(u) − d^-(u) ≥ 2` by `2`, and
increases `b = d^+(w) − d^-(w) ≤ −1` by `2`. The net change in potential is
`((a − 2)^2 + (b + 2)^2) − (a^2 + b^2) = 4(b − a + 2) ≤ 4(−1 − 2 + 2) = −4 < 0`.
Thus reversing all arcs along a simple (`Nodup`) directed path from `u` to `w` produces a valid
asymmetric orientation with strictly smaller potential `Φ`, contradicting minimality. Hence
`|d^+(v) − d^-(v)| ≤ 1` everywhere, and since `d^+(v) + d^-(v) = deg_H(v)`, we obtain
`2 d^+(v) ≥ deg_H(v) − 1`, i.e., `d^+(v) ≥ ⌊deg_H(v) / 2⌋`. □

### 40.2. General Triangle + Pad-Matching lower bound

**Proposition 42.2 (`not_graphBound_of_triangle_pad_matching`, `graphThreshold_ge_of_triangle_pad_matching`).**
Let `G` be a finite simple graph and `k ≥ 1`. Suppose `G` contains a triangle `b : Fin 3 → V(G)`
with `deg_G(b_r) ≥ 2k` for each `r ∈ Fin 3`, and its complement `P = V(G) \ {b_0, b_1, b_2}`
admits a perfect matching `mate` inside `G[P]` such that every `x ∈ P` has at least `2k − 1`
neighbors in `P`. Then `¬ GraphBound G k`, hence `K(G) ≥ k + 1`.

*Proof.* Form the graph `H = G[P] \ mate` obtained by deleting the matching edges from `G[P]`. Every
`x ∈ P` has `deg_H(x) ≥ (2k − 1) − 1 = 2(k − 1)`. Apply Lemma 42.1 to `H` to obtain an asymmetric
orientation `dir` with `d_H^+(x) ≥ ⌊deg_H(x) / 2⌋ ≥ k − 1` for every `x ∈ P`. Construct a strict
`GraphProfile G` using a 4-block rank builder (`exists_fourBlock_ranking`):
- For each triangle vertex `b_r`: rank `b_{r+1}` at `1`, choose `k − 1` other neighbors arbitrarily
  for ranks `2, …, k` (possible since `deg_G(b_r) ≥ 2k ≥ k + 1`), rank `b_{r+2}` at `k + 1`, and
  place the remaining neighbors at ranks `k + 2, …, deg_G(b_r)`. Then
  `rank(b_r, b_{r+1}) + k = k + 1 = rank(b_r, b_{r+2})` and
  `rank(b_r, b_{r+2}) + k = 2k + 1 ≤ deg_G(b_r) + 1 = rank(b_r, b_r)`.
- For each pad vertex `x ∈ P`: rank `mate(x)` at `1`, choose `k − 1` out-neighbors of `x` in `dir`
  for ranks `2, …, k` (possible since `d_H^+(x) ≥ k − 1`), and place all remaining neighbors of `x`
  (including every edge to `{b_0, b_1, b_2}` and every in-neighbor in `dir`) at ranks `> k`.

Then whenever `x ∈ P` ranks a non-mate neighbor `y` at `≤ k`, we have `dir x y = true`, hence
`y ∈ P` and `dir y x = false`, so `y` ranks `x` strictly above `k`. Also `rank(x, x) = deg_G(x) + 1
≥ 2k > k`. Therefore Lemma O (`not_isKStable_of_party`) rules out every `k`-stable matching. □

### 40.3. Universal dense minimum-degree lower bounds (Theorems 42a–42c)

**Theorem 42a (`graphThreshold_ge_of_odd_minDeg`).** Let `G` be a finite simple graph of odd order
`n = |V(G)|` with minimum degree `δ(G) ≥ d` satisfying `n + 3 ≤ 2d`. Then `K(G) ≥ ⌊d / 2⌋`.

*Proof.* Since `n` is odd and `2d ≥ n + 3` while `d ≤ n − 1`, we have `n ≥ 5` and `d ≥ 4`. Pick
any edge `u_0 v_0` in `G`. Because `|N(u_0)| + |N(v_0)| ≥ 2d ≥ n + 3 > n`, `u_0` and `v_0` share
a common neighbor `w_0`, giving a triangle `B = {u_0, v_0, w_0}`. Let `P = V \ B`; then `|P| = n − 3`
is even, and every `x ∈ P` has `deg_{G[P]}(x) ≥ d − 3 ≥ (n − 3) / 2 = |P| / 2`. By Dirac's
perfect-matching lemma (`exists_pm_of_minDeg_half`, `EvenDense4.lean`), `G[P]` has a perfect
matching `mate`. Applying Proposition 42.2 with `k = ⌊(d − 2) / 2⌋ ≥ 1` (checking `2k ≤ d` and
`2k − 1 ≤ d − 3`) yields `K(G) ≥ k + 1 = ⌊d / 2⌋`. □

**Theorem 42b (`graphThreshold_ge_of_even_minDeg`).** Let `G` be a nonempty finite simple graph of
even order `n = |V(G)|` with minimum degree `δ(G) ≥ d` satisfying `n + 4 ≤ 2d`. Then
`K(G) ≥ ⌊(d − 1) / 2⌋`.

*Proof.* Delete one vertex `v_0 ∈ V(G)`. The induced subgraph `H = G − v_0` has odd order `n − 1`
and minimum degree `δ(H) ≥ d − 1`, satisfying `(n − 1) + 3 = n + 2 ≤ 2(d − 1)`. Theorem 42a gives
`K(H) ≥ ⌊(d − 1) / 2⌋`, and subgraph monotonicity (`GraphBound.of_injective`) gives
`K(G) ≥ K(H)`. (The nonemptiness hypothesis is necessary: on the empty graph, `∀ v, d ≤ deg(v)`
holds vacuously while `K(∅) = 1`.) □

**Theorem 42c (`graphThreshold_regular_dense_sandwich`).** Combining Theorems 42a–42b with the
degree upper bound `K(G) ≤ ⌊(d + 2) / 2⌋` pins every nonempty `d`-regular graph with
`n + 3 ≤ 2d` (odd `n`) or `n + 4 ≤ 2d` (even `n`) to an interval of width at most `1` (or `2` when
`n` is even and `d` is even, where Theorem 19 / even-dense bounds further sharpen the upper end on
multipartite and dense families). □

### 40.4. Complete multipartite perfect matchings and exact/within-1 thresholds (Theorems 42d–42j)

**Lemma 42.3 (`exists_multipartite_pm`).** Any finite colored set `S` of even cardinality in which
every color class has size at most `|S| / 2` admits a proper (color-changing) perfect matching.

*Proof.* By strong induction on `|S|`: pick a color `c_1` of maximum cardinality, match one vertex
`x` of color `c_1` with any vertex `y ∈ S` of color `c_2 ≠ c_1` (exists since `2 |c_1| ≤ |S|`),
and delete `{x, y}`. No remaining color `c ∉ {c_1, c_2}` can exceed `(|S| − 2) / 2`: otherwise
`2 |c| = |S|`, forcing `|c_1| = |c| = |S| / 2`, which partitions all of `S` into colors `c_1` and
`c`, contradicting `col(y) = c_2 ∉ {c_1, c}`. □

Combining Lemma 42.3 with Proposition 42.2 gives the odd-order complete multipartite lower bound
`graphThreshold_completeMultipartite_ge_odd`, from which Theorems 42d–42j follow directly:

- **Theorem 42d (`graphThreshold_completeTripartite_eq_of_odd_sum`):** For `1 ≤ a ≤ b ≤ c` with
  `a + b` odd and `2 ∣ c`, either `c ≥ a + b` (settled by Theorem 40f) or `c ≤ a + b − 1`, in
  which case `K_{a, b, c}` has odd order `a + b + c`, balanced pad `P` (`2(c − 1) ≤ a + b + c − 3`),
  and minimum pad-degree `a + b − 2 = 2k − 1` for `k = (a + b − 1) / 2`, giving
  `K(K_{a, b, c}) = k + 1 = ⌊(a + b + 2) / 2⌋`. If instead `b < c` and `c` is odd, monotonicity from
  the subgraph `K_{a, b, c − 1}` (which has `b ≤ c − 1` and even `c − 1`) yields the same exact
  value `⌊(a + b + 2) / 2⌋`.
- **Theorem 42e (`graphThreshold_completeTripartite_even_diag_eq`):** For every `1 ≤ r ≤ m`,
  Theorem 41d gives `K(K_{2r, 2m, 2m}) ≤ r + m`, while subgraph monotonicity from
  `K_{2r − 1, 2m, 2m}` (Theorem 42d) gives `K(K_{2r, 2m, 2m}) ≥ r + m`, resolving the entire
  two-parameter even diagonal left open by Theorem 41.
- **Theorem 42f (`graphThreshold_completeTripartite_even_diag_jump`):** For every `1 ≤ r < m`,
  `K(K_{2r − 1, 2m, 2m}) = r + m = K(K_{2r, 2m, 2m}) < r + m + 1 = K(K_{2r + 1, 2m, 2m})`.
- **Theorem 42g (`graphThreshold_completeTripartite_sandwich_all`):** Case analysis over the parities
  of `(a + b, c)` combining Theorems 39, 40e, 40f, 42d, 42e, and `graphThreshold_completeMultipartite_ge_odd`
  proves `max(2, ⌊(a + b) / 2⌋) ≤ K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋` for **every** `1 ≤ a ≤ b ≤ c`.
- **Theorem 42h (`graphThreshold_completeQuadripartite_even_eq`):** For every `m ≥ 1`, Theorem 19
  gives `K(K_{2m, 2m, 2m, 2m}) ≤ 3m`, while deleting one vertex from part `3` gives the odd-order
  subgraph `K_{2m, 2m, 2m, 2m − 1}` whose triangle `(0, 1, 2)` leaves a perfectly balanced pad `P`
  with `2m − 1` vertices in every part (`deg_{G[P]}(x) = 6m − 3 = 2(3m − 1) − 1`), giving
  `K(K_{2m, 2m, 2m, 2m}) ≥ 3m`.
- **Theorem 42i (`graphThreshold_completeMultipartite_balanced_even_sandwich`):** For all `r ≥ 3,
  m ≥ 1`, Theorem 19 gives `K(K_{(2m)^r}) ≤ (r − 1)m`, while Theorem 42e (`r = 3`) and Theorem 42b
  (`r ≥ 4`, where `2mr + 4 ≤ 4(r − 1)m`) give `K(K_{(2m)^r}) ≥ (r − 1)m − 1`.
- **Theorem 42j (`graphThreshold_completeMultipartite_balanced_odd_sandwich`):** For all `r ≥ 4` and
  odd `t ≥ 1`, the degree upper bound gives `K(K_{t^r}) ≤ ⌊(r − 1)t / 2⌋ + 1`, while Theorem 42a
  (odd `r ≥ 5`), Theorem 42b (even `r ≥ 4` with `(r, t) ≠ (4, 1)`), and the triangle lower bound
  (`r = 4, t = 1`, `K_4`) give `K(K_{t^r}) ≥ ⌊(r − 1)t / 2⌋`.

Lean: `RoommatesGraph/BalancedOrientation.lean`
(`Roommates.exists_balanced_orientation`,
`Roommates.not_graphBound_of_triangle_pad_matching`,
`Roommates.graphThreshold_ge_of_triangle_pad_matching`,
`Roommates.graphThreshold_ge_of_odd_minDeg`,
`Roommates.graphThreshold_ge_of_even_minDeg`,
`Roommates.graphThreshold_regular_dense_sandwich`,
`Roommates.graphThreshold_completeMultipartite_ge_odd`,
`Roommates.graphThreshold_completeTripartite_eq_of_odd_sum`,
`Roommates.graphThreshold_completeTripartite_even_diag_eq`,
`Roommates.graphThreshold_completeTripartite_even_diag_jump`,
`Roommates.graphThreshold_completeTripartite_sandwich_all`,
`Roommates.graphThreshold_completeQuadripartite_even_eq`,
`Roommates.graphThreshold_completeMultipartite_balanced_even_sandwich`,
`Roommates.graphThreshold_completeMultipartite_balanced_odd_sandwich`).

## 41. Relaxed-orientation (Hakimi-cut) lower bounds, width-1 dense regular graphs, exact complete multipartite graphs, and complete tripartite thresholds outside seven diagonal lines (Theorem 43) [LEAN + HAND]

Theorem 42 (Section 40) required every pad vertex `x ∈ P` to attain out-degree at least `k − 1` in
a balanced orientation of `H = G[P] − M`, which costs up to a factor of `1/2` on each non-matching
pad edge and ignores the surplus degree of the three party vertices `b_0, b_1, b_2`. **Theorem 43**
removes both losses via two general upgrades: (i) a **relaxed orientation criterion** generalizing
Hakimi's (1965) orientation theorem to include bounded external donation sources, and (ii) **Relaxed
Lemma O**, which lets each party vertex `b_r` donate up to `deg_G(b_r) − 2k` low-rank slots to
adjacent pads.

### 41.1 Generalized Hakimi orientation with bounded donations

**Theorem 43.0 (`exists_relaxed_orientation_of_cut`).** Let `H = (V, E)` be a finite simple graph,
`ι` a finite index set of donation sources with capacities `cap : ι → ℕ` and eligibility predicates
`canDonate : ι → V → Prop`, and `t : V → ℕ` a target vector. Write `touchEdges(H, S)` for the
number of edges of `H` having at least one endpoint in `S`. If every subset `S ⊆ V` satisfies the
cut condition

```
∑_{x ∈ S} t(x) ≤ touchEdges(H, S) + ∑_{r ∈ ι} min(cap(r), |{x ∈ S : canDonate(r, x)}|),
```

then there exist an orientation `dir` of `H` and donation indicators `don : ι → V → Bool` with
`don(r, x) ⇒ canDonate(r, x)`, `|{x : don(r, x)}| ≤ cap(r)`, and
`d^+(x) + |{r : don(r, x)}| ≥ t(x)` for every `x ∈ V`.

*Proof.* Among all valid pairs `(dir, don)` over the finite search space, pick one minimizing the
total deficit `Φ(dir, don) = ∑_{x ∈ V} max(0, t(x) − score(x))`, where
`score(x) = d^+(x) + |{r : don(r, x)}|`. Suppose for contradiction that `Φ > 0`, and let `v_0` have
`score(v_0) < t(v_0)`. Define the closure `S ⊆ V` of `{v_0}` under backward augmenting moves:
- if `y ∈ S` and `dir(x, y) = true` (edge directed `x → y`), add `x` to `S`;
- if `y ∈ S`, `canDonate(r, y)`, `don(r, y) = false`, and `don(r, x) = true` for some `x`, add `x` to `S`.

By minimality of `Φ`, no vertex `u ∈ S` can have `score(u) > t(u)` (reversing the directed /
donation-swap path from `u` to `v_0` lowers `score(u)` by `1` and raises `score(v_0)` by `1`,
strictly decreasing `Φ`), and no source `r` with `canDonate(r, y)` for some `y ∈ S` and
`don(r, y) = false` can have `|{x : don(r, x)}| < cap(r)` (otherwise adding `don(r, y) := true`
and augmenting along the path to `v_0` strictly decreases `Φ`).

Consequently:
1. Every edge of `H` touching `S` is oriented out of `S` (if `u ∉ S, v ∈ S` and `u → v`, then
   `u ∈ S` by closure), so `∑_{x ∈ S} d^+(x) = touchEdges(H, S)`.
2. For each `r ∈ ι`, if every eligible `y ∈ S` already has `don(r, y) = true`, then
   `|{x ∈ S : don(r, x)}| = |{x ∈ S : canDonate(r, x)}|`; otherwise some eligible `y ∈ S` has
   `don(r, y) = false`, so by closure every `x` with `don(r, x) = true` lies in `S` and by
   minimality `|{x : don(r, x)}| = cap(r)`, giving `|{x ∈ S : don(r, x)}| = cap(r)`. In both cases
   `|{x ∈ S : don(r, x)}| ≥ min(cap(r), |{x ∈ S : canDonate(r, x)}|)`; indeed equality holds since
   both upper bounds are trivial.
3. Since `score(x) ≤ t(x)` for all `x ∈ S` and `score(v_0) < t(v_0)`, summing gives

```
∑_{x ∈ S} t(x) > ∑_{x ∈ S} score(x) = touchEdges(H, S) + ∑_{r ∈ ι} min(cap(r), |{x ∈ S : canDonate(r, x)}|),
```

contradicting the cut hypothesis. (Setting `ι = ∅` recovers the classical orientation theorem of
S. L. Hakimi, *J. Franklin Inst.* 279 (1965), 290–308.) □

### 41.2 Relaxed Lemma O and the triangle + pad-matching cut obstruction

**Lemma 43.1 (Relaxed Lemma O, `not_isKStable_of_party_relaxed`).** Keep all hypotheses of Lemma O
(`not_isKStable_of_party`, Section 4) for a triangle `b_0, b_1, b_2` and a pad set `P` paired by an
involution `mate`, except relax the pad low-rank condition to: for every `x ∈ P` and every neighbor
`y ≠ mate(x)` with `rank_x(y) ≤ k`, either
- `y ∈ P` and `rank_y(x) > k`, or
- `y = b_r` for some `r ∈ Fin 3` and `rank_{b_r}(x) ≥ rank_{b_r}(b_{r + 2}) + k`.

Then no matching `μ` is `k`-stable.

*Proof.* Suppose `μ` is `k`-stable. Step 1 (some party vertex `b_r` is matched to a pad) is
identical to Lemma O. Let `W = {x ∈ P : μ(x) ≠ mate(x)}`, `H = {x ∈ W : rank_x(μ(x)) ≤ k}`,
`H_P = {x ∈ H : μ(x) ∈ P}`, `B_bad = {r : μ(b_r) ∈ H}`, and `B_good = {r : μ(b_r) ∈ P \ H}`.
As in Lemma O, `W` is closed under `mate` and each mate pair in `W` has at least one member in `H`,
so `|W| ≤ 2|H|`. By the relaxed low-rank condition:
- `|H| = |H_P| + |B_bad|`;
- for every `x ∈ H_P`, `μ(x) ∈ W \ H`, and `μ(B_good) ⊆ W \ H` is disjoint from `μ(H_P)` (since
  party vertices are not pads), giving `|W| = |H| + |W \ H| ≥ |H| + |H_P| + |B_good| = 2|H| − |B_bad| + |B_good|`.

We claim `|B_bad| + 1 ≤ |B_good|`. If `B_bad = ∅`, Step 1 gives `|B_good| ≥ 1`. Otherwise pick
`r_0 ∈ B_bad`; then `rank_{b_{r_0}}(μ(b_{r_0})) ≥ rank_{b_{r_0}}(b_{r_0 + 2}) + k`.
- Since `(b_{r_0 + 2}, b_{r_0})` cannot `k`-block `μ`, `rank_{b_{r_0 + 2}}(μ(b_{r_0 + 2})) < rank_{b_{r_0 + 2}}(b_{r_0}) + k`.
  Because `b_{r_0 + 2}` ranks `b_{r_0}`, `b_{r_0 + 1}`, and itself separated by at least `k`,
  `μ(b_{r_0 + 2})` must be a pad and cannot lie in `H` (otherwise `rank_{b_{r_0 + 2}}(μ(b_{r_0 + 2})) ≥ rank_{b_{r_0 + 2}}(b_{r_0 + 1}) + k`), so `r_0 + 2 ∈ B_good`.
- Similarly, `(b_{r_0}, b_{r_0 + 1})` cannot `k`-block `μ`, so `rank_{b_{r_0 + 1}}(μ(b_{r_0 + 1})) < rank_{b_{r_0 + 1}}(b_{r_0}) + k`,
  forcing `μ(b_{r_0 + 1})` to be a pad outside `H`, hence `r_0 + 1 ∈ B_good`.

Thus `B_bad = {r_0}` and `B_good = {r_0 + 1, r_0 + 2}`, so `|B_bad| + 1 = 2 = |B_good|`.
Therefore `|W| ≥ 2|H| + 1`, contradicting `|W| ≤ 2|H|`. □

**Theorem 43.2 (`not_graphBound_of_triangle_pad_matching_cut`, `graphThreshold_ge_of_triangle_pad_matching_cut`).**
Let `k ≥ 1`, let `b_0, b_1, b_2` be a triangle in `G` with `deg_G(b_r) ≥ 2k`, and let `mate` be a
perfect matching on `P = V \ {b_0, b_1, b_2}`. Set `H = G[P] − M`. If every `S ⊆ P` satisfies

```
(k − 1)|S| ≤ touchEdges(H, S) + ∑_{r = 0}^2 min(deg_G(b_r) − 2k, |N_G(b_r) ∩ S|),
```

then `¬ GraphBound G k`, and hence `K(G) ≥ k + 1`.

*Proof.* Apply Theorem 43.0 to `H` with `ι = Fin 3`, `cap(r) = deg_G(b_r) − 2k`,
`canDonate(r, x) ↔ G.Adj(b_r, x)`, and `t(x) = k − 1` on `P` (`t(b_r) = 0`), obtaining `(dir, don)`.
Construct a strict preference profile on `G`:
- Each party vertex `b_r` ranks `b_{r + 1}` at rank `1`, puts `k − 1` non-donated pad neighbors at
  ranks `2, …, k`, puts `b_{r + 2}` at rank `k + 1`, puts `k − 1` further non-donated pad neighbors
  at ranks `k + 2, …, 2k`, and puts all `≤ deg_G(b_r) − 2k` donated pad neighbors `{x : don(r, x)}`
  at ranks `2k + 1, …, deg_G(b_r)` (which all satisfy `≥ (k + 1) + k = rank_{b_r}(b_{r + 2}) + k`).
- Each pad `x ∈ P` ranks `mate(x)` at rank `1`, then places `k − 1` distinct neighbors chosen from
  `{y ∈ P : dir(x, y)} ∪ {b_r : don(r, x)}` (which has size `≥ k − 1`) at ranks `2, …, k`, and all
  remaining neighbors at ranks `> k`.

Then every hypothesis of Relaxed Lemma O holds, so no matching is `k`-stable. □

### 41.3 Universal dense minimum-degree lower bounds, width-1 even regular graphs, and exact `K_{(2m)^r}`

For any graph `G` with a triangle `b_0, b_1, b_2`, pad `P = V \ {b_0, b_1, b_2}` of size `p = n − 3`,
and perfect matching `M` on `P`, if `δ(G) ≥ d` then every `x ∈ P` has `deg_H(x) ≥ d − 4` and every
`S ⊆ P` of size `s` satisfies
`touchEdges(H, S) = ∑_{x ∈ S} deg_H(x) − |E_H(S)| ≥ s(d − 4) − s(s − 1)/2` and
`touchEdges(H, S) ≥ |E(H)| − |E_H(P \ S)| ≥ p(d − 4)/2 − (p − s)(p − s − 1)/2`
(as well as exact degree counting when `s = p`), while each `b_r` has donation capacity
`cap(r) ≥ d − 2k` and misses at most `n − 1 − d` vertices of `S`, so
`min(cap(r), |N(b_r) ∩ S|) ≥ min(d − 2k, s − (n − 1 − d))`. Maximizing the quadratic shortfall over
`0 ≤ s ≤ p` gives:

- **Theorem 43a (`graphThreshold_ge_of_odd_minDeg_relaxed`):** Let `G` have odd order `n`, `m ≥ 2`,
  `3m − 5 ≤ n`, `n + 5 ≤ 4m`, and `δ(G) ≥ 2m − 1`. Then `K(G) ≥ m`.
  (Since `n + 5 ≤ 4m` and `δ(G) ≥ 2m − 1`, `G` has a triangle and a perfect matching on `P` via
  Dirac's theorem; setting `k = m − 1`, the party donation capacity `3(2m − 1 − 2(m − 1)) = 3`
  covers the `s = p` deficit whenever `n ≥ 3m − 5`, improving Theorem 42a by `+1` across the
  window `3m − 5 ≤ n ≤ 4m − 5`.)
- **Theorem 43b (`graphThreshold_ge_of_even_minDeg_relaxed`):** Let `G` be nonempty of even order
  `n`, `m ≥ 2`, `8m − 6 ≤ 3n`, `n + 4 ≤ 4m`, and `δ(G) ≥ 2m`. Deleting a minimum-degree vertex
  `v_0` leaves an odd-order graph `H = G − v_0` of order `n − 1`, minimum degree `≥ 2m − 1`, and
  degree sum `∑_{v ≠ v_0} deg_H(v) = ∑_{v ≠ v_0} deg_G(v) − deg_G(v_0) ≥ (n − 2) · deg_G(v_0) ≥ (n − 2)(2m)`.
  Together with `8m − 6 ≤ 3n`, this guarantees the `3`-donation cut condition for `k = m − 1` at
  `S = P` as well as at all intermediate subset sizes `s`, giving `K(G) ≥ m` by subgraph
  monotonicity.
- **Theorem 43c (`graphThreshold_regular_even_width_one`):** For every nonempty even-order
  `d`-regular graph `G` with even `d ≥ 4`, `n + 4 ≤ 2d`, and `4d − 6 ≤ 3n`, Theorem 43b (`m = d/2`)
  and the degree upper bound give `d / 2 ≤ K(G) ≤ d / 2 + 1`, tightening Theorem 42c's width-`2`
  even-order regular sandwich to **width `1`**.
- **Theorem 43d (`graphThreshold_completeMultipartite_even_eq`):** For all `r ≥ 3` and `m ≥ 1` with
  `(r − 4)m ≤ 3`, `K(K_{(2m)^r}) = (r − 1)m`. The upper bound is Theorem 19 (`Δ = 2(r − 1)m`). For
  `r = 3, 4` the lower bound is Theorems 42e and 42h; for `r ≥ 5` delete one vertex from part `r − 1`
  to obtain `K_{(2m)^{r − 1}, 2m − 1}` (`n = 2rm − 1`, `δ = 2(r − 1)m − 1`). Pick a triangle across
  parts `0, 1, 2` and a perfect matching `M` on `P`; for `k = (r − 1)m − 1`, the three party
  vertices each have donation capacity `deg(b_r) − 2k = 1` (total `3`), and the complete-multipartite
  cut quadratic `touchEdges(H, S) + ∑_r min(1, |N(b_r) ∩ S|) − (k − 1)|S|` is nonnegative for every
  `S ⊆ P` precisely when `(r − 4)m ≤ 3` (covering `K_{2^5}, K_{4^5}, K_{6^5}, K_{2^6}, K_{2^7}`).
- **Theorem 43e (`graphThreshold_cocktailParty_eq`):** Specializing Theorem 43d to `m = 1` gives
  exact cocktail party thresholds `K(K_{2^r}) = r − 1` for every `3 ≤ r ≤ 7`.

### 41.4 Complete tripartite surplus criterion and settlement outside seven diagonal lines

**Theorem 43f (`graphThreshold_completeTripartite_ge_of_surplus`).** Let `a, b, c, k ≥ 1` with
`a + b + c` odd, `2k ≤ b + c, a + c, a + b`, and pad sizes `p_0 = a − 1, p_1 = b − 1, p_2 = c − 1`
(`P = p_0 + p_1 + p_2 = a + b + c − 3` even) satisfying the triangle inequality `2p_i ≤ P` for each
`i ∈ {0, 1, 2}`. If

```
2kP + 12k ≤ 2(p_0 p_1 + p_0 p_2 + p_1 p_2) + 5P + 12,
```

then `K(K_{a, b, c}) ≥ k + 1`.

*Proof.* Take one party vertex `b_i` from each part `i ∈ {0, 1, 2}`. Because `P` is even and
`2p_i ≤ P`, the complete tripartite pad graph `K_{p_0, p_1, p_2}` admits a perfect matching `M`
(using `m_{ij} = (p_i + p_j − p_l)/2` matching edges between parts `i` and `j`). Set `H = G[P] − M`;
each pad `x ∈ P_i` has `deg_H(x) = (P − p_i) − 1`, and `|E(H)| = p_0 p_1 + p_0 p_2 + p_1 p_2 − P/2`.
We verify the cut inequality of Theorem 43.2 for every `S ⊆ P` with `s_i = |S ∩ P_i|` and
`s = s_0 + s_1 + s_2`. If `k = 1` or `s = 0`, the left-hand side `(k − 1)s = 0` holds trivially.
Assume `k ≥ 2` and `s ≥ 1`:
1. **`s = 1`.** `S` has no internal edges, so `touchEdges(H, S) = deg_H(x) ≥ (2k − 2) − 1 = 2k − 3 ≥ k − 1 = (k − 1)s`.
2. **`2 ≤ s < P/2`** (so `2s + 2 ≤ P` since `P` is even). Using `|E_H(S)| ≤ s_0 s_1 + s_0 s_2 + s_1 s_2 ≤ s^2 / 3`,
   we obtain `touchEdges(H, S) = ∑_{x ∈ S} deg_H(x) − |E_H(S)| ≥ s_0(p_1 + p_2) + s_1(p_0 + p_2) + s_2(p_0 + p_1) − s − s^2 / 3`.
   - If `s ≤ 3k − 6`, then `p_j + p_l ≥ 2k − 2` gives `3 · touchEdges(H, S) ≥ 3s(2k − 2) − 3s − s^2 = 3s(k − 1) + s(3k − 6 − s) ≥ 3s(k − 1)`.
   - If `s > 3k − 6`, then `3(k − 1) ≤ 2s` and `2p_i ≤ P` yields `2(s_0(p_1 + p_2) + s_1(p_0 + p_2) + s_2(p_0 + p_1)) ≥ sP ≥ s(2s + 2)`,
     so `6 · touchEdges(H, S) ≥ 3s(2s + 2) − 6s − 2s^2 = 4s^2 ≥ 2s · 3(k − 1) = 6s(k − 1)`.
   Thus `touchEdges(H, S) ≥ (k − 1)s` without using any party donations.
3. **`P/2 ≤ s`.** Let `T = P \ S` with `t = |T| = P − s = t_0 + t_1 + t_2`. Since
   `|E_H(T)| ≤ t_0 t_1 + t_0 t_2 + t_1 t_2 ≤ t^2 / 3`, we have
   `6 · touchEdges(H, S) = 6(|E(H)| − |E_H(T)|) ≥ 6(p_0 p_1 + p_0 p_2 + p_1 p_2) − 3P − 2t^2`.
   - **Subcase 3a (`t ≤ 2k − 2`).** For each `i ∈ {0, 1, 2}`,
     `|N_G(b_i) ∩ S| = s − s_i = (P − p_i) − (t − t_i) ≥ (P − p_i) − t = (deg_G(b_i) − 2) − t ≥ deg_G(b_i) − 2k`,
     so every donation source reaches its full capacity `deg_G(b_i) − 2k`, contributing
     `(b + c − 2k) + (a + c − 2k) + (a + b − 2k) = 2P + 6 − 6k` in total. Since `t ≤ 2k − 2 ≤ 3(k − 1)`,
     we have `2t^2 ≤ 6t(k − 1)`, and multiplying the surplus hypothesis by `3` gives
     `6 · (touchEdges(H, S) + 2P + 6 − 6k) ≥ 6(p_0 p_1 + p_0 p_2 + p_1 p_2) + 9P + 36 − 36k − 6t(k − 1) ≥ 6(P − t)(k − 1) = 6s(k − 1)`.
   - **Subcase 3b (`t ≥ 2k − 1`).** From `2p_i ≤ P` we have `P^2 ≤ 4(p_0 p_1 + p_0 p_2 + p_1 p_2)`,
     so `12 · touchEdges(H, S) ≥ 3P^2 − 6P − 4t^2 = 3s^2 + 6st − t^2 − 6s − 6t = 6s(t − 1) + 3(s^2 − t^2) + 2t(t − 3)`.
     Because `t ≥ 2k − 1 ≥ 3` and `t ≤ s`, each term is bounded below (`6s(t − 1) ≥ 12s(k − 1)`, `s^2 ≥ t^2`, `t ≥ 3`),
     giving `touchEdges(H, S) ≥ (k − 1)s` with zero donations needed.

Applying Theorem 43.2 yields `K(K_{a, b, c}) ≥ k + 1`. □

Combining Theorem 43f (applied either directly to odd-sum `K_{a, b, c}` or via subgraph
monotonicity to `K_{a, b, c − 1}` when `a + b + c` is even and `b < c`, or to `K_{a − 1, b, c}` /
`K_{a, b − 1, c}` when `b = c`) with the upper bounds of Theorems 39–41 and the odd-sum /
even-diagonal results of Theorem 42 yields:

- **Theorem 43g (`graphThreshold_completeTripartite_eq_except_seven_lines`):** For **every**
  `1 ≤ a ≤ b ≤ c` outside the seven one-parameter diagonal lines
  - `K_{a, a, a}` and `K_{a, a, a + 1}` (odd `a ≥ 5`),
  - `K_{a, a, a + 1}`, `K_{a, a, a + 2}`, and `K_{a, a + 1, a + 1}` (even `a ≥ 6`),
  - `K_{a, a + 2, a + 2}` and `K_{a, a + 2, a + 3}` (odd `a ≥ 3`),

  we have the exact closed form
  `K(K_{a, b, c}) = (a + b) / 2` if `2 ∣ a ∧ 2 ∣ b ∧ b = c`, and `⌊(a + b + 2) / 2⌋` otherwise.
- **Theorem 43h (`graphThreshold_completeTripartite_eq_of_spread_ge_four`):** Every `1 ≤ a ≤ b ≤ c`
  with `c ≥ a + 4` avoids all seven lines and satisfies the exact formula.
- **Theorem 43i (`graphThreshold_completeTripartite_four_eq`):** For all `b, c ≥ 3`,
  `K(K_{4, b, c}) = b / 2 + 2` if `b = c ∧ 2 ∣ b` and `⌊min(b, c) / 2⌋ + 3` otherwise (together
  with Theorems 39 and 41 for `min(b, c) ≤ 2`, settling all `K_{4, b, c}` for `b, c ≥ 1` with zero
  exceptions).
- **Theorem 43j (`graphThreshold_completeTripartite_three_eq_of_ne`):** For all `3 ≤ b ≤ c` except
  `(5, 5)` and `(5, 6)`, `K(K_{3, b, c}) = ⌊(b + 5) / 2⌋`.
- **Theorem 43k (`graphThreshold_completeTripartite_odd_sum_diag_eq`):** For all `1 ≤ r ≤ m` with
  `r < m ∨ r ≤ 2`, `K(K_{2r, 2m + 1, 2m + 1}) = r + m + 1`.
- **Theorem 43l (`graphThreshold_completeTripartite_even_sum_odd_diag_eq`):** For all `1 ≤ r` and
  `r + 2 ≤ m`, `K(K_{2r + 1, 2m + 1, 2m + 1}) = r + m + 2`.

Lean: `RoommatesGraph/RelaxedOrientation.lean`
(`Roommates.exists_relaxed_orientation_of_cut`,
`Roommates.not_isKStable_of_party_relaxed`,
`Roommates.not_graphBound_of_triangle_pad_matching_cut`,
`Roommates.graphThreshold_ge_of_triangle_pad_matching_cut`,
`Roommates.graphThreshold_ge_of_odd_minDeg_relaxed`,
`Roommates.graphThreshold_ge_of_even_minDeg_relaxed`,
`Roommates.graphThreshold_regular_even_width_one`,
`Roommates.graphThreshold_completeMultipartite_even_eq`,
`Roommates.graphThreshold_cocktailParty_eq`,
`Roommates.graphThreshold_completeTripartite_ge_of_surplus`,
`Roommates.graphThreshold_completeTripartite_eq_except_seven_lines`,
`Roommates.graphThreshold_completeTripartite_eq_of_spread_ge_four`,
`Roommates.graphThreshold_completeTripartite_four_eq`,
`Roommates.graphThreshold_completeTripartite_three_eq_of_ne`,
`Roommates.graphThreshold_completeTripartite_odd_sum_diag_eq`,
`Roommates.graphThreshold_completeTripartite_even_sum_odd_diag_eq`).

## 42. Tighter vertex-cover bound `K(G) ≤ τ(G) − 2`, sharp `3 / 4` split lower bounds, exact `V(5), V(6), V(7)`, and exact complete split thresholds (Theorem 44) [LEAN + HAND]

Theorem 38 proved `K(G) ≤ τ(G) − 1` for all `τ(G) ≥ 3` (no maximum-degree cap) and closed
`V(4) = 3`, while Theorem 36 gave the lower bound `V(τ) ≥ ⌊(3τ − 4) / 4⌋`. Here we sharpen **both**
sides simultaneously: the upper bound drops by a full unit to `K(G) ≤ τ(G) − 2` for every
`τ(G) ≥ 5`, and Relaxed Lemma O (Theorem 43.2) tightens the complete-split lower bound to
`⌊(3τ − 1) / 4⌋`, closing three consecutive vertex-cover extrema (`V(5) = 3, V(6) = 4, V(7) = 5`)
and yielding exact complete split thresholds for `t ∈ {5, 6, 7}` (all `m ≥ 0`) and for `1 ≤ a ≤ 4`.

### 42.1 Upper bound `K(G) ≤ τ(G) − 2` with no maximum-degree cap

**Theorem 44a (`graphBound_of_vertexCover_le_add_two`).** Let `k ≥ 3` and let `G` be a finite
simple graph with a vertex cover `S` (`V \ S` independent) of size `|S| ≤ k + 2`. Then
`GraphBound G k` (i.e., `K(G) ≤ k`), with **no maximum-degree cap on `G`**.

*Proof.* If `|S| ≤ k + 1`, then every `u ∈ S` has internal degree `d_{G[S]}(u) ≤ |S| − 1 ≤ k`, so
`d_{G[S]}(u) + |S| ≤ 2k + 1 ≤ 2k + 2` and `|S| ≤ 2k − 1` (as `k ≥ 3`), and Theorem 38a
(`graphBound_of_vertexCover_tight`) applies directly. Assume now `|S| = k + 2` and fix a profile `p`
on `G`.

Choose a maximal mutual-top-`k` matching `ν` on `G` (`exists_max_good_matching`). Partition `S` into
`S' = {x ∈ S : ν(x) = x}` and `MS = S \ S'`, and partition `I = V \ S` into
`I' = {x ∈ I : ν(x) = x}` and `MI = I \ I'`. Every `x ∈ I'` has `d_G(x) ≤ |S| = k + 2`, hence
`rank_x(μ(x)) ≤ k + 3 ≤ 2k` (since `k ≥ 3`) for every acceptable matching `μ`.

Two reusable primitives govern extensions of `ν`:
1. **Bipartite rank bound.** For any subset `T ⊆ S'`, let `μ_B` be a Gale–Shapley `1`-stable
   matching on the bipartite graph `G[T, I']`. Every `s ∈ T` satisfies
   `rank_s(μ_B(s)) ≤ (|S| − 1) + |MI| + |T|`: every neighbor of `s` ranked strictly ahead of
   `μ_B(s)` lies in `S \ {s}` (size `|S| − 1`), in `MI` (size `|MI|`), or in `I'` where `1`-stability
   forces it to be matched by `μ_B` to some vertex of `T \ {s}` (size `≤ |T| − 1`). Furthermore,
   equality `rank_s(μ_B(s)) = (|S| − 1) + |MI| + |T|` forces `s` to be adjacent to every vertex of
   `(S \ {s}) ∪ MI` at ranks strictly below `rank_s(μ_B(s))`.
2. **Rank-`2k` sufficiency.** Any acceptable matching `μ` agreeing with `ν` on `V(ν)` such that
   `rank_v(μ(v)) ≤ 2k` for all `v ∉ V(ν)` is `k`-stable: vertices in `V(ν)` have rank `≤ k` and
   cannot participate in a `k`-blocking pair, while any `k`-blocking pair `(u, w)` outside `V(ν)`
   would have `rank_u(w) ≤ k` and `rank_w(u) ≤ k`, contradicting maximality of `ν`.

Now split on the structure of `ν` and the mutual-top-`2k` graph `H` on `S'`:

- **Case 0 (`ν` contains an edge inside `S`).** Then `|MI| ≤ |MS| − 2`, so
  `(|S| − 1) + |MI| + |S'| ≤ (k + 1) + (k + 2 − 2) = 2k + 1`. Let `μ_0 = ν ∪ μ_B(S', I')`. If
  `μ_0` is `k`-stable, we are done. Otherwise a `k`-blocking pair `(a, b)` must lie in `S'` (since
  `V(ν)` cannot block and `I'`–`S'` edges are blocked by `1`-stability of `μ_B` plus `rank_{I'} ≤ 2k`
  and maximality of `ν`), so `rank_a(b), rank_b(a) ≤ (2k + 1) − k = k + 1 ≤ 2k`. Setting
  `T = S' \ {a, b}` drops the rank bound on `T` to `(|S| − 1) + |MI| + (|S'| − 2) ≤ 2k − 1 ≤ 2k`,
  so `μ_1 = ν ∪ μ_B(T, I') ∪ {(a, b)}` satisfies rank `≤ 2k` outside `V(ν)` and is `k`-stable.

- **Remaining cases (`ν` has no edge inside `S`).** Then `ν` matches `MS` bijectively onto `MI`, so
  `|MI| = |MS|` and `|MI| + |S'| = |S| = k + 2`. Define the simple graph `H` on `S'` by
  `H.Adj u v ↔ u, v ∈ S' ∧ G.Adj u v ∧ rank_u(v) ≤ 2k ∧ rank_v(u) ≤ 2k`.

  - **Case 1 (`H` has two vertex-disjoint edges `(a_1, b_1)` and `(a_2, b_2)`).** Let
    `T = S' \ {a_1, b_1, a_2, b_2}`. Every `s ∈ T` has
    `rank_s(μ_B(s)) ≤ (k + 1) + (k + 2) − 4 = 2k − 1 ≤ 2k`, and `a_i, b_i` have mutual ranks
    `≤ 2k`, so `ν ∪ μ_B(T, I') ∪ {(a_1, b_1), (a_2, b_2)}` is `k`-stable.

  - **Case 2 (`H` has no edge).** Set `μ = ν ∪ μ_B(S', I')`. Every `s ∈ S'` satisfies
    `rank_s(μ_B(s)) ≤ (k + 1) + (k + 2) = 2k + 3`, so any `k`-blocking pair `(a, b)` in `S'`
    would satisfy `rank_a(b), rank_b(a) ≤ k + 3 ≤ 2k` (as `k ≥ 3`), contradicting `E(H) = ∅`.

  - **Star-or-triangle trichotomy.** Any finite simple graph with at least one edge and no two
    vertex-disjoint edges is either a star or a triangle.
    - **Case 3 (`H` is a star centered at `v_0 ∈ S'`).** Pick `b ∈ N_H(v_0)` minimizing
      `rank_{v_0}(b)` and set `T = S' \ {v_0, b}` and `μ = ν ∪ μ_B(T, I') ∪ {(v_0, b)}`. Every
      `s ∈ T` has `rank_s(μ(s)) ≤ (k + 1) + (k + 2) − 2 = 2k + 1`, and `v_0, b` have rank `≤ 2k`.
      Hence any `k`-blocking pair `(u, w)` lies in `S'` with mutual ranks `≤ k + 1 ≤ 2k`, so
      `H.Adj u w`, forcing `v_0 ∈ {u, w}` and contradicting the minimality of `rank_{v_0}(b)`.

    - **Case 4 (`H` is a triangle `{x_0, x_1, x_2}`).** Assume for contradiction that no `k`-stable
      matching exists. For each `r ∈ Fin 3`, test `μ_r = ν ∪ μ_B(S' \ {x_{r + 1}, x_{r + 2}}, I') ∪ {(x_{r + 1}, x_{r + 2})}`.
      Every vertex of `T_r = S' \ {x_{r + 1}, x_{r + 2}}` has rank `≤ 2k + 1`, so any `k`-blocker
      must be an edge of `H` between `x_r` and some `x_s` (`s ∈ {r + 1, r + 2}`), forcing
      `rank_{x_s}(x_r) ≤ k`, hence `rank_{x_r}(x_s) ≥ k + 1` (by maximality of `ν`), hence
      exact saturation `rank_{x_r}(μ_B(x_r)) = 2k + 1` and `rank_{x_r}(x_s) = k + 1`, together with
      `rank_{x_r}(w) ≤ 2k` for every `w ∈ (S \ {x_r}) ∪ MI`. Orienting the triangle consistently
      (reversing the cyclic order if necessary) yields a cyclic indexing `y_0, y_1, y_2` of the
      triangle with `rank_{y_r}(y_{r + 1}) = 1` and `rank_{y_r}(y_{r + 2}) = k + 1` for all
      `r ∈ Fin 3`.

      - **Subcase C2a (`Y := S' \ {y_0, y_1, y_2}` is nonempty).** Match `y_2` to its best neighbor
        in `I'` (obtaining `μ_{y_2}` with `rank_{y_2}(μ_{y_2}(y_2)) ≤ (k + 1) + |MI| + 1 = 2k + 4 − |S'| ≤ 2k`
        since `|S'| = 3 + |Y| ≥ 4`), then run Gale–Shapley `μ_Y` between `Y` and
        `J = I' \ {μ_{y_2}(y_2)}`. Every `y ∈ Y` achieves `rank_y(μ_Y(y)) ≤ 2k`: indeed, suppose
        for contradiction that `rank_y(μ_Y(y)) ≥ 2k + 1`; then `deg_G(y) ≥ 2k`, so
        `L_y = {w ∈ N_G(y) : rank_y(w) ≤ 2k}` has exact size `2k`. Since `H` has no edge incident
        to `Y` while every `y_r` ranks `y` at `≤ 2k`, `L_y` avoids `{y_0, y_1, y_2, y}`, giving
        `|L_y ∩ S| ≤ |S| − 4 = k − 2`. Meanwhile every `w ∈ L_y \ S` lies in `MI`, equals
        `μ_{y_2}(y_2)`, or lies in `J` strictly ahead of `μ_Y(y)` (hence is matched by `μ_Y` into
        `Y \ {y}`), giving `|L_y \ S| ≤ |MI| + 1 + (|Y| − 1)`. Because
        `|MI| + |Y| = |MS| + (|S'| − 3) = |S| − 3 = k − 1`, summing yields
        `2k = |L_y| ≤ (|S| − 4) + |MI| + 1 + (|Y| − 1) = 2k − 3`, a contradiction. Adding
        `(y_0, y_1)` (ranks `1` and `k + 1 ≤ 2k`) makes `ν ∪ {(y_0, y_1)} ∪ μ_{y_2} ∪ μ_Y`
        satisfy rank `≤ 2k` outside `V(ν)`, hence `k`-stable.

      - **Subcase C2b (`Y = ∅`, so `S' = {y_0, y_1, y_2}`, `|MS| = |MI| = k − 1`, and
        `W := S ∪ MI` has exact order `2k + 1`).** For every `v ∈ MS` with `z = ν(v) ∈ MI`, `z` has
        degree `≤ |S| = k + 2` and is adjacent to all three `{y_0, y_1, y_2}` (from `y_r`'s top-`2k`
        saturation), so by pigeonhole some `r ∈ Fin 3` has `rank_z(y_r) ≤ k`. We deduce exact
        top-`2k` saturation of `v` via a two-stage swap:
        - *Stage 1:* Delete `(v, z)` from `ν`, pair `(y_r, z)` and `(y_{r + 1}, y_{r + 2})`, and
          match `v` to its best neighbor in `I'` (`μ_v`), forming
          `μ* = (ν \ {(v, z)}) ∪ {(y_r, z), (y_{r + 1}, y_{r + 2})} ∪ μ_v`. Every neighbor of `v`
          ranked strictly ahead of `μ_v(v)` lies in `(S \ {v}) ∪ MI` (size `2k`), so
          `rank_v(μ_v(v)) ≤ 2k + 1`. In `μ*`, `z` (rank `≤ k`), `y_{r + 1}` (rank `1`), and every
          `w ∈ V(ν) \ {v, z}` (rank `≤ k`) cannot block; `y_{r + 2}` (rank `k + 1`) can only
          improve by `k` to its rank-`1` neighbor `y_r`, which is matched to `z` at rank `≤ 2k`
          while `rank_{y_r}(y_{r + 2}) = k + 1`, so `y_{r + 2}` cannot block either; and no
          `a ∈ I'` can block with `y_r` (by maximality of `ν` and `rank_a(μ*(a)) ≤ k + 3 ≤ 2k`) or
          with `v` (by Gale–Shapley optimality of `μ_v`). Hence the unique possible `k`-blocking
          pair of `μ*` is `(v, y_r)`, forcing `rank_{y_r}(v) ≤ k` and
          `rank_v(y_r) + k ≤ rank_v(μ_v(v)) ≤ 2k + 1`.
        - *Stage 2:* Form `μ** = (ν \ {(v, z)}) ∪ {(y_{r + 1}, y_{r + 2}), (y_r, v)}`, leaving `z`
          single. Now `y_r` (rank `≤ k`), `y_{r + 1}` (rank `1`), `y_{r + 2}` (whose unique
          rank-`1` neighbor `y_r` is at rank `≤ k`), and every `w ∈ V(ν) \ {v, z}` (rank `≤ k`)
          cannot block. Because `V \ S` is independent, any `k`-blocking pair of `μ**` must be
          `(v, w)` with `w ∉ S`, forcing `rank_v(y_r) ≥ rank_v(w) + k ≥ k + 1`. Combining with
          Stage 1 gives `rank_v(y_r) = k + 1` and exact rank saturation `rank_v(μ_v(v)) = 2k + 1`
          (and `rank_v(z) = 1`), so `v` is adjacent to all `2k` vertices of `W \ {v}` at ranks
          `≤ 2k`.

        Thus **every** `u ∈ S` has `W \ {u}` as its exact top-`2k` neighborhood (so every neighbor
        `w ∉ W` of `u` has `rank_u(w) ≥ 2k + 1`), while `MI` has no neighbors outside `S`. Because
        `|W| = 2k + 1 ≥ 7` (`k ≥ 3`), Corollary 4 (`card_ge_of_no_stable`) produces a `k`-stable
        matching on the induced profile `(G[W], p_W)`. Choose a `k`-stable matching `μ_0` on `G[W]`
        **maximizing the number of matched vertices**. Then no two unmatched vertices of `μ_0` are
        adjacent in `G[W]` (adding such a pair strictly improves both endpoints and preserves
        `k`-stability); since `S` is a clique in `G[W]`, at most one vertex `v ∈ S` is unmatched
        in `μ_0`. Let `μ_lift` extend `μ_0` by leaving `V \ W = I'` single:
        - If no `v ∈ S` is unmatched in `μ_0`, or if the unique unmatched `v ∈ S` has
          `deg_G(v) = 2k` (no neighbors outside `W`), then `μ_lift` itself is `k`-stable on `G`:
          every `u ∈ W` has the exact same rank in `G` under `μ_lift` as in `G[W]` under `μ_0`,
          `I'` is independent, and every `u ∈ S` adjacent to some `w ∉ W` is matched in `W` at
          rank `≤ 2k < 2k + 1 ≤ rank_u(w)`.
        - If the unique unmatched `v ∈ S` has `deg_G(v) > 2k`, then `v` has a unique neighbor
          `w_best` at rank `2k + 1`, which must lie in `I' = V \ W`. Setting
          `μ = μ_lift ∪ {(v, w_best)}` gives `rank_v(μ(v)) = 2k + 1 = rank_{G[W], v}(μ_0(v))`, so
          every `u ∈ W` preserves its exact `G[W]`-rank (ruling out blockers inside `W`) while
          every `u ∈ S` satisfies `rank_u(μ(u)) ≤ 2k + 1 ≤ rank_u(w)` for every `w ∉ W` adjacent
          to `u` (ruling out blockers touching `I'`). Hence `μ` is `k`-stable on `G`. □

Immediate consequences (with no degree cap on `G`):
- **Theorem 44b (`graphThreshold_le_vertexCover_sub_two`):** `|S| ≥ 5 ⇒ K(G) ≤ |S| − 2`.
- **Theorems 44c–44e (`graphThreshold_le_three_of_vertexCover_le_five`,
  `graphThreshold_le_four_of_vertexCover_le_six`, `graphThreshold_le_five_of_vertexCover_le_seven`):**
  `|S| ≤ 5 ⇒ K(G) ≤ 3`, `|S| ≤ 6 ⇒ K(G) ≤ 4`, and `|S| ≤ 7 ⇒ K(G) ≤ 5`.
- **Theorem 44f (`graphThreshold_completeMultipartite_le_of_cover_sub_two`):** for any complete
  `r`-partite graph `K_{a_0, …, a_{r-1}}` and any index `i_0` (part `a_{i_0}` completely
  unrestricted) with `∑_{l ≠ i_0} a_l ≥ 5`, `K(K_{a_0, …, a_{r-1}}) ≤ (∑_{l ≠ i_0} a_l) − 2`.

### 42.2 Sharp `3 / 4` complete-split lower bounds, exact `V(5), V(6), V(7)`, and exact complete split thresholds

**Theorem 44g (`graphThreshold_completeSplit_ge_relaxed`).** For every `p ≥ 1`, the complete split
graph `S_{p + 3, p}` (clique `K_{p + 3}` joined to an independent set of size `p`) satisfies
`K(S_{p + 3, p}) ≥ ⌊(3p + 4) / 4⌋ + 1`.

*Proof.* Set `k = ⌊(3p + 4) / 4⌋` (`1 ≤ k ≤ p` and `4k ≤ 3p + 4`). Choose three party vertices
`b_0, b_1, b_2` inside the clique (each of degree `2p + 2 ≥ 2k`, so each has donation capacity
`2p + 2 − 2k` and is adjacent to every pad). Pair the remaining `p` clique vertices `Y` bijectively
with the `p` independent-set vertices `Z` as the perfect pad matching `M`, and let
`H = G[Y ∪ Z] − M`. For any `S ⊆ Y ∪ Z` of size `s = |S|`, let `T = (Y ∪ Z) \ S` have
`y' = |T ∩ Y| ≤ p`, `z' = |T ∩ Z|`, `q = y' + z' = 2p − s`, and `m_T` equal to the number of
`M`-edges inside `T`:
- Since `|M| = p`, pigeonhole gives `y' + z' ≤ p + m_T`. Also `|E(H)| = 3p(p − 1)/2` and
  `|E(H[T])| = y'(y' − 1)/2 + y' z' − m_T`, so
  `2 · touchEdges(H, S) = 3p(p − 1) − y'(y' − 1) − 2 y' z' + 2 m_T`.
- *Case `s ≤ p`:* Substituting `m_T ≥ y' + z' − p = p − s` and `z' = 2p − s − y'` with
  `d = p − y' ≥ 0` yields
  `2 · touchEdges(H, S) − 2s(p − 1) ≥ d(d − 1) + 2d(p − s) ≥ 0`,
  so `touchEdges(H, S) ≥ s(p − 1) ≥ s(k − 1)` already holds without party donations.
- *Case `s > p`:* For `p = 1`, `k = 1` and the RHS is `0`. For `p ≥ 2`, `q = 2p − s < p` and
  `4k ≥ 3p + 1` implies `2k ≥ p + 2`, so `min(2p + 2 − 2k, s) = 2p + 2 − 2k`. Dropping
  `+ 2 m_T ≥ 0` and noting `y'(y' − 1) + 2 y' z' = q(q − 1) − (q − y')(q − y' − 1) ≤ q(q − 1)`
  gives `2 · touchEdges(H, S) ≥ 3p(p − 1) − q(q − 1)`. Therefore
  `2 · (LHS − RHS) ≥ 3p(p − 1) − q(q − 1) + 6(2p + 2 − 2k) − 2(2p − q)(k − 1) = (p + 3)(3p + 4 − 4k) + q(2k − 1 − q) ≥ 0`,
  since `4k ≤ 3p + 4` and `q < p ≤ 2k − 2 < 2k − 1`.

Applying Theorem 43.2 (`graphThreshold_ge_of_triangle_pad_matching_cut`) gives
`K(S_{p + 3, p}) ≥ k + 1 = ⌊(3p + 4) / 4⌋ + 1`. □

Combining Theorem 44g, subgraph monotonicity, Theorem 44a–e, and an analogous Relaxed Lemma O cut
verification on `S_{3 + a + 2c, a}` (`1 ≤ a ≤ 4, c ≥ 0`, where `a` clique pads pair with the `a`
independent vertices and the remaining `2c` clique pads pair among themselves, giving
`K(S_{3 + a + 2c, a}) ≥ a + c + 1` matching Corollary 4's `⌊(t + a − 1)/2⌋` upper bound) yields:

- **Theorem 44h (`graphThreshold_completeSplit_ge_of_clique_relaxed`):** For all `t ≥ 4` and
  `m ≥ t − 3`, `K(S_{t, m}) ≥ ⌊(3t − 1) / 4⌋` (improving Theorem 36's `⌊(3t − 4) / 4⌋` by `+1` on
  three out of every four residue classes mod `4`: `t ≡ 1, 2, 3 (mod 4)`).
- **Theorem 44i (`exists_vertexCover_graphThreshold_ge_relaxed`):** For every `t ≥ 4`, there exists
  a finite simple graph with vertex cover of exact size `t` and `K(G) ≥ ⌊(3t − 1) / 4⌋`.
- **Theorems 44j–44k (Exact `V(5) = 3, V(6) = 4, V(7) = 5`):** `S_{5, 2}` has vertex cover `5` and
  `K(S_{5, 2}) = 3` (`exists_vertexCover_five_graphThreshold_eq_three`), `S_{6, 3}` has vertex cover
  `6` and `K(S_{6, 3}) = 4` (Theorem 44d + Theorem 38), and `S_{7, 4}` has vertex cover `7` and
  `K(S_{7, 4}) = 5` (`exists_vertexCover_seven_graphThreshold_eq_five`). Thus the vertex-cover
  extremum `V(τ) = max { K(G) : τ(G) ≤ τ }` is now known **exactly** for every `τ ≤ 7`:
  `V(0..7) = 1, 1, 2, 2, 3, 3, 4, 5`.
- **Theorem 44l (`graphThreshold_completeSplit_eq_of_indep_le_four`):** For all `1 ≤ a ≤ 4`,
  `a + 3 ≤ t`, and `t + a ≥ 7`, `K(S_{t, a}) = ⌊(t + a − 1) / 2⌋`.
- **Theorems 44m–44o (Complete exact formulas for `S_{5, m}`, `S_{6, m}`, `S_{7, m}` for every `m ≥ 0`):**
  - `K(S_{5, m}) = 3` (`graphThreshold_completeSplit_five_eq`),
  - `K(S_{6, m}) = if m ≤ 2 then 3 else 4` (`graphThreshold_completeSplit_six_eq`),
  - `K(S_{7, m}) = if m ≤ 1 then 3 else if m ≤ 3 then 4 else 5`
    (`graphThreshold_completeSplit_seven_eq`).

Lean: `RoommatesGraph/VertexCoverSubTwo.lean`
(`Roommates.graphBound_of_vertexCover_le_add_two`,
`Roommates.graphThreshold_le_vertexCover_sub_two`,
`Roommates.graphThreshold_le_three_of_vertexCover_le_five`,
`Roommates.graphThreshold_le_four_of_vertexCover_le_six`,
`Roommates.graphThreshold_le_five_of_vertexCover_le_seven`,
`Roommates.graphThreshold_completeMultipartite_le_of_cover_sub_two`,
`Roommates.graphThreshold_completeSplit_ge_relaxed`,
`Roommates.graphThreshold_completeSplit_ge_of_clique_relaxed`,
`Roommates.exists_vertexCover_graphThreshold_ge_relaxed`,
`Roommates.exists_vertexCover_five_graphThreshold_eq_three`,
`Roommates.exists_vertexCover_seven_graphThreshold_eq_five`,
`Roommates.graphThreshold_completeSplit_eq_of_indep_le_four`,
`Roommates.graphThreshold_completeSplit_five_eq`,
`Roommates.graphThreshold_completeSplit_six_eq`,
`Roommates.graphThreshold_completeSplit_seven_eq`).

---

## 43. Odd-cycle obstructions, high-girth regular extremals, and non-existence of finite forbidden-subgraph characterizations (Theorem 45) [LEAN + HAND]

All prior degree-threshold extremals (`Tight.G k`, `SmallTight.G k`, `TwoDegenerateUnbounded`)
rely on a triangle (`C_3`) as their party core, leaving open whether high girth (or even
triangle-freeness) bounds `K(G)` below the full degree threshold `⌈(Δ + 1) / 2⌉` — and whether the
monotone graph classes `{G : K(G) ≤ k}` (`k ≥ 2`, Open Question 1 / T5) admit finite
forbidden-subgraph characterizations. Theorem 45 resolves both questions completely: for every
`k ≥ 1` and every girth `g ≥ 3`, the full degree threshold `K(G) = k + 1 = ⌈(2k + 1) / 2⌉` is
already attained by connected `3`-colorable `2k`-regular graphs of girth at least `g`; consequently,
for every `k ≥ 1`, `{G : K(G) ≤ k}` has infinitely many connected `3`-colorable edge- and
vertex-minimal forbidden subgraphs of arbitrarily large girth and admits neither a finite
forbidden-subgraph characterization nor a finite forbidden-induced-subgraph characterization.

### 43.1 Odd-cycle (`C_{2s+1}`) relaxed obstruction and pad-matching Hakimi-cut theorem

**Theorem 45.0 (`HighGirthThreshold.lean`: `not_isKStable_of_oddCycle_relaxed`,
`not_graphBound_of_oddCycle_pad_matching_cut`, `graphThreshold_ge_of_oddCycle_pad_matching_cut`).**

1. *(Odd-cycle Relaxed Obstruction Lemma, `not_isKStable_of_oddCycle_relaxed`.)* Let `s ≥ 1`,
   `k : ℕ`, `b : Fin (2s + 1) → α` injective, `pad : α → Prop`, and `mate : α → α`. Suppose:
   - `b r` is adjacent to `b (r + 1)` for every `r : Fin (2s + 1)`, with
     `rank(b r, b(r + 1)) + k ≤ rank(b r, b(r − 1))`,
     `rank(b r, b(r − 1)) + k ≤ rank(b r, b r)`, and for every party chord `b r ∼ b t`
     (`t ∉ {r + 1, r − 1}`), `rank(b r, b(r − 1)) + k ≤ rank(b r, b t)`;
   - every neighbor of `b r` is either a party vertex `b t` or a pad (`pad y`), and no pad equals
     any `b r`;
   - `mate` is a fixed-point-free adjacency-preserving involution on pads with `rank(x, mate x) = 1`
     and `k < rank(x, x)` for every pad `x`; and
   - for every pad `x` and neighbor `y ≠ mate x` with `rank(x, y) ≤ k`, either `pad y` with
     `k < rank(y, x)`, or `y = b r` with `rank(b r, b(r − 1)) + k ≤ rank(b r, x)`.
   Then no acceptable matching `μ` is `k`-stable.
2. *(Odd-cycle Pad-Matching Hakimi-Cut Theorem, `not_graphBound_of_oddCycle_pad_matching_cut`,
   `graphThreshold_ge_of_oddCycle_pad_matching_cut`.)* Let `s ≥ 1`, `k ≥ 1`, and suppose `G`
   contains an odd cycle `b : Fin (2s + 1) → α` (injective, `G.Adj (b r) (b (r + 1))`) whose
   complement `P = V \ Im(b)` admits a perfect matching `mate` (`M`), and every `b r` has
   `padDeg(r) := |N_G(b r) ∩ P| ≥ 2k − 2`. Set `H = G[P] − M`. If every `S ⊆ P` satisfies
   `|S|(k − 1) ≤ touchEdges(H, S) + ∑_{r ∈ Fin(2s+1)} min(padDeg(r) − (2k − 2), |N_G(b r) ∩ S|)`,
   then `¬ GraphBound G k`, and hence `K(G) ≥ k + 1`.

*Proof.*
**(1)** Suppose `μ` is `k`-stable. Define `W = {x : pad x ∧ μ(x) ≠ mate x}`,
`H = {x ∈ W : rank(x, μ(x)) ≤ k}`, `HP = {x ∈ H : pad(μ(x))}`, and `HB = {x ∈ H : ∃ r, μ(x) = b r}`.
Every `x ∈ W \ H` has `mate(x) ∈ H` (else `(x, mate x)` `k`-blocks `μ`, since
`1 + k ≤ rank(x, μ(x))` and `1 + k ≤ rank(mate x, μ(mate x))`), so `mate` injects `W \ H` into `H`,
yielding `|W| ≤ 2|H|`. Every `x ∈ H` has `μ(x) ≠ x` (since `rank(x, x) > k`) and `μ(x) ≠ mate x`,
so by the low-rank hypothesis `H = HP ⊔ HB`.

Partition `Fin (2s + 1)` into four pairwise disjoint sets:
- `Bbad = {r : μ(b r) ∈ H}` (`|Bbad| = |HB|` via `μ`),
- `Bself = {r : μ(b r) = b r}`,
- `Bgood = {r : pad(μ(b r)) ∧ μ(b r) ∉ H}`, and
- `Bint = {r : ∃ t ≠ r, μ(b r) = b t}` (`|Bint|` is even because `μ` acts as a fixed-point-free
  involution on `Bint`).

For every `r ∈ Bbad ∪ Bself`, `rank(b r, b(r − 1)) + k ≤ rank(b r, μ(b r))` (by the low-rank
hypothesis if `r ∈ Bbad`, and by `hb2` if `r ∈ Bself`), and `μ(b(r − 1)) ≠ b r`. Since
`(b(r − 1), b r)` does not `k`-block `μ`, we must have
`rank(b(r − 1), μ(b(r − 1))) < rank(b(r − 1), b r) + k`. This rules out `μ(b(r − 1)) = b t` for
every `t` (`t = r − 1` by `hb2`, `t = r` above, `t = r − 2` by `hb1`, any other `t` by `hb_chord`),
so `μ(b(r − 1))` is a pad, and also rules out `μ(b(r − 1)) ∈ H` (by the low-rank hypothesis plus
`hb1`). Thus `r − 1 ∈ Bgood`. Injectivity of `r ↦ r − 1` yields `|Bbad| + |Bself| ≤ |Bgood|`.
Because `|Bbad| + |Bself| + |Bgood| = (2s + 1) − |Bint|` is odd, strict inequality holds:
`|Bbad| + |Bself| + 1 ≤ |Bgood|`, hence `|Bbad| + 1 ≤ |Bgood|`.

Now `H`, `I₁ = μ(HP)`, and `I₂ = μ(Bgood)` are three pairwise disjoint subsets of `W`:
`I₁ ⊆ W \ H` (for `x ∈ HP`, the low-rank condition gives `k < rank(μ(x), x)`), `I₂ ⊆ W \ H` (by
definition of `Bgood`, and `μ(μ(b r)) = b r` is a party vertex while `mate(μ(b r))` is a pad, so
`μ(μ(b r)) ≠ mate(μ(b r))`), and `I₁ ∩ I₂ = ∅` by injectivity
of `μ` (no `x ∈ HP` equals any `b r`). Hence
`2|H| + 1 = |H| + |HP| + |Bbad| + 1 ≤ |H| + |HP| + |Bgood| = |H| + |I₁| + |I₂| ≤ |W| ≤ 2|H|`,
contradiction.

**(2)** Apply the generalized Hakimi orientation lemma (`exists_relaxed_orientation_of_cut`, Theorem
43.1) to `H` with target `k − 1` on `P`, donation sources `Fin(2s + 1)`, capacity
`padDeg(r) − (2k − 2)`, and `canDonate r x ↔ x ∈ P ∧ G.Adj (b r) x`. This produces an asymmetric
orientation of `H` and donation sets `D_r ⊆ N_G(b r) ∩ P` (`|D_r| ≤ padDeg(r) − (2k − 2)`) such
that every `x ∈ P` receives total credit `outdeg_H(x) + |{r : x ∈ D_r}| ≥ k − 1`. Construct strict
rankings via `5`-block partitions:
- For each party vertex `b r`: rank `b(r + 1)` at `1`; `k − 1` non-donating pad neighbors in
  `{2, …, k}`; `b(r − 1)` at `k + 1`; `k − 1` additional non-donating pad neighbors in
  `{k + 2, …, 2k}` (possible since `|N_G(b r) ∩ P \ D_r| ≥ 2k − 2`); and all remaining neighbors
  (including `D_r` and any party chords `b t`) at ranks `≥ 2k + 1 = rank(b r, b(r − 1)) + k`.
- For each pad `x ∈ P`: rank `mate(x)` at `1`; choose exactly `k − 1` vertices from
  `out_H(x) ∪ {b r : x ∈ D_r}` to fill ranks `{2, …, k}`; and rank all other neighbors at `≥ k + 1`.
Asymmetry of the orientation of `H` and the party placement of `D_r` at `≥ 2k + 1` verify every
hypothesis of part (1), so `¬ GraphBound G k` and `K(G) ≥ k + 1`. □

### 43.2 Explicit triangle-free `2k`-regular extremal family on `10k − 5` vertices

**Theorem 45a–b (`HighGirthThreshold.lean`: `exists_connected_triangleFree_regular_threshold_eq`,
`exists_connected_triangleFree_attains_degreeThreshold`).**

1. For every `k ≥ 1`, there exists a connected, triangle-free, `2k`-regular simple graph `G` on
   `Fin (10k − 5)` with `K(G) = k + 1` (`exists_connected_triangleFree_regular_threshold_eq`).
2. For every `Δ : ℕ`, there exists a connected triangle-free graph `G` with `Δ(G) ≤ Δ` attaining
   the full degree threshold `K(G) = degreeThreshold Δ = ⌈(Δ + 1) / 2⌉`
   (`exists_connected_triangleFree_attains_degreeThreshold`).

*Proof.*
For `k ≥ 1`, define `tfGraph k` on `Fin 5 ⊕ (Fin 5 × Fin (k − 1)) ⊕ (Fin 5 × Fin (k − 1))`
(`5 + 5(k − 1) + 5(k − 1) = 10k − 5` vertices), with party `C_5` (`r ↔ r ± 1`), pads `A_r, B_r`
(`|A_r| = |B_r| = k − 1`), party-pad edges `r ↔ A_r` and `r ↔ B_r`, and bipartite `A`–`B` edges:
`(r, i) ∈ A_r` adjacent to `(r + 1, i) ∈ B_{r + 1}` (the mate edge), to all `(r + 2, j) ∈ B_{r + 2}`,
and to all `(r + 3, j) ∈ B_{r + 3}`.

- *Degrees:* every `r ∈ C_5` has degree `2 + 2(k − 1) = 2k`; every `A_{r, i}` (and symmetrically
  `B_{r, i}`) has degree `1 + 1 + 2(k − 1) = 2k`.
- *Connectedness:* `C_5` is connected, and every pad in `A_r ∪ B_r` is adjacent to `r ∈ C_5`.
- *Triangle-freeness:* `A` and `B` are independent sets, so no triangle lies in `A ∪ B`; `C_5` is
  triangle-free; adjacent `r, r + 1 ∈ C_5` have disjoint pad neighborhoods `A_r ∪ B_r` and
  `A_{r+1} ∪ B_{r+1}`; and `r`'s neighborhood `A_r ∪ B_r` has no internal edges because `A_r`
  connects only to `B_{r+1}, B_{r+2}, B_{r+3}`.
- *Exact threshold:* `K(tfGraph k) ≤ k + 1` by the degree bound (`Δ = 2k`). For `K ≥ k + 1`, apply
  Theorem 45.0(2) with party `C_5` and pad matching `mate(A_{r, i}) = B_{r+1, i}`: every pad has
  degree `2k − 2` in `H = G[P] − M`, so summing degrees over any `S ⊆ P` gives
  `2 · touchEdges(H, S) ≥ ∑_{v ∈ S} deg_H(v) = (2k − 2)|S|`, hence `touchEdges(H, S) ≥ (k − 1)|S|`
  with zero party donations needed. Part (2) follows by setting `k = ⌊Δ / 2⌋` for `Δ ≥ 2` and taking
  `K_1` for `Δ ≤ 1`. □

### 43.3 Universal `ℤ_2^E` girth-doubling lift and arbitrary-girth `3`-colorable `2k`-regular extremals

**Theorem 45c (`HighGirthThreshold.lean`: `exists_connected_regular_bipartite_matching_of_girth_ge`).**
For every `d ≥ 1` and `g : ℕ`, there exists a finite connected, `d`-regular, bipartite simple graph
`D` admitting a perfect matching (`mate`) with extended girth `(g : ℕ∞) ≤ D.egirth`.

*Proof.* For any finite simple graph `G` on `V`, define the `ℤ_2^E` edge-flip covering graph
`edgeFlipLift G` on `V × (Sym2 V → Bool)` by `(u, f) ∼ (v, f')` iff `G.Adj u v` and
`f' = Function.update f s(u, v) (!(f s(u, v)))`. Clearly `edgeFlipLift G` preserves exact degrees,
proper `2`-colorings (`col'(u, f) = col u`), and perfect matchings
(`mate'(u, f) = (mate u, flip s(u, mate u) f)`). For any cycle `W` in `edgeFlipLift G`, its
projection `π(W)` in `G` has the same length, is non-backtracking (consecutive repeated edges in
`π(W)` would flip `f` back to the same vertex in `edgeFlipLift G`, contradicting `W.IsCycle`), and
traverses every edge `e` an even number of times (since `f` returns to its starting value), hence
at least twice for every `e ∈ π(W).edges`. Taking a minimal repeated-vertex subwalk of `π(W)`
extracts a simple cycle `C` in `G` whose distinct edges all appear in `π(W).edges`, each with
multiplicity `≥ 2`; hence `W.length = π(W).edges.length ≥ 2 · C.length ≥ 2 · G.egirth`. Starting
from `K_{d, d}` (`d`-regular, bipartite, perfect matching `i ↔ i`, `egirth ≥ 4 ≥ 3`), iterating
`edgeFlipLift` `g` times gives `egirth ≥ 3 · 2^g ≥ g`; taking one connected component preserves
`d`-regularity, bipartiteness, the perfect matching, and `egirth ≥ g`. □

**Theorems 45d–e (`HighGirthThreshold.lean`:
`exists_connected_regular_highGirth_threeColorable_threshold_eq`,
`exists_connected_highGirth_threeColorable_attains_degreeThreshold`).**

1. For every `k ≥ 1` and `g ≥ 3`, there exists a finite connected, `3`-colorable, `2k`-regular
   simple graph `G` on `Fin n` with `(g : ℕ∞) ≤ G.egirth`, `g ≤ G.girth`, and `K(G) = k + 1`.
2. For every `Δ ≥ 2` and `g ≥ 3`, there exists a finite connected, `3`-colorable simple graph `G` on
   `Fin n` with `(g : ℕ∞) ≤ G.egirth`, `g ≤ G.girth`, `Δ(G) ≤ Δ`, and
   `K(G) = degreeThreshold Δ = ⌈(Δ + 1) / 2⌉`.

*Proof.* For `k = 1`, take `C_{2g+1}` (`oddCycleGraph g`: connected, `2`-regular, `3`-colorable,
`egirth = girth = 2g + 1 ≥ g`, and `K(C_{2g+1}) = 2`, matching Chen's odd-cycle result). For
`k ≥ 2`, let `D` be a connected `2k`-regular bipartite graph with a perfect matching `mate` and
`(g : ℕ∞) ≤ D.egirth` (Theorem 45c). Pick any vertex `u₀` and a non-matching neighbor `v₀ ≠ mate u₀`
(possible since `deg_D(u₀) = 2k ≥ 4`), and set `D₀ = D − {u₀ v₀}`.
- *Connectedness of `D₀`:* Suppose `D₀` disconnected into a component `C` containing `u₀` and not
  `v₀`. Let `C₀, C₁` be the two bipartition sides of `C` with `u₀ ∈ C₀`. Every vertex of `C` has
  `D₀`-degree `2k` except `u₀`, which has degree `2k − 1`. Counting edges of `C` from both sides
  gives `2k|C₀| − 1 = |E(C)| = 2k|C₁|`, impossible modulo `2k ≥ 4`.
- *Construction of `G = hgGraph g k D u₀ v₀`:* Take the odd cycle `C_{2g+1}` (`Sum.inl r`), attach
  `k − 1` disjoint copies of `D₀` to each vertex `r` (`Sum.inr (r, j, x)`), and join `Sum.inl r` to
  both portals `(r, j, u₀)` and `(r, j, v₀)` in each of its `k − 1` copies.
- *Regularity, connectedness, `3`-colorability:* Each `Sum.inl r` has degree `2 + 2(k − 1) = 2k`;
  each portal `(r, j, u₀)` or `(r, j, v₀)` has degree `(2k − 1) + 1 = 2k`; every non-portal has
  degree `2k`. Connectedness follows from connectedness of `C_{2g+1}` and `D₀`. For `3`-colorability,
  properly `3`-color `C_{2g+1}` by `c_B : Fin(2g+1) → Fin 3`; inside copy `(r, j)` of the bipartite
  graph `D₀`, color the two bipartition sides with the two colors in `Fin 3 \ {c_B(r)}`.
- *Girth `≥ g`:* Let `W` be any cycle in `G`. If `W` stays inside `C_{2g+1}`, then
  `|W| ≥ 2g + 1 ≥ g`. If `W` stays inside a single copy `(r₀, j₀)` of `D₀ ≤ D`, then
  `|W| ≥ D.egirth ≥ g`. Otherwise, `W` visits some `(r₀, j₀, x₀)` and some `Sum.inl r₁`. Since
  `Sum.inl r₀` is the unique cut-vertex separating copy `(r₀, j₀)` from the rest of `G`, `W` must
  visit `Sum.inl r₀`. Rotating `W` to start at `Sum.inl r₀` decomposes `W` as
  `(Sum.inl r₀) → y₁ →_R y₂ → (Sum.inl r₀)`, where `R` is a simple path of length `|W| − 2 ≥ 1`
  avoiding `Sum.inl r₀` and containing `(r₀, j₀, x₀)`, hence staying entirely inside copy `(r₀, j₀)`
  of `D₀`. Its endpoints `y₁ ≠ y₂` must be the two distinct portals `(r₀, j₀, u₀)` and
  `(r₀, j₀, v₀)`. Lifting `R` to a path `R_D` in `D₀ ≤ D` (which does not use the deleted edge
  `s(u₀, v₀)`) and closing it with `s(u₀, v₀)` gives a cycle in `D` of length `|R| + 1 = |W| − 1`,
  so `g ≤ |W| − 1 < |W|`. Since `G` is `2k`-regular (`2k ≥ 2`), `G` is not acyclic, so `g ≤ G.girth`.
- *Exact threshold `K(G) = k + 1`:* `K(G) ≤ k + 1` by `2k`-regularity. For `K(G) ≥ k + 1`, apply
  Theorem 45.0(2) with party `C_{2g+1}` and pad matching `mate` inside each copy of `D₀` (valid
  since `u₀ v₀` is not a `mate`-edge). Every pad has degree `2k − 1` or `2k` inside `G[P]`, hence
  degree `≥ 2k − 2` in `H = G[P] − M`, giving `2 · touchEdges(H, S) ≥ (2k − 2)|S|` with zero party
  donations needed. Part (2) follows by setting `k = ⌊Δ / 2⌋`. □

### 43.4 Minimal forbidden subgraphs of arbitrary girth and non-existence of finite characterizations

**Theorems 45f–h (`HighGirthThreshold.lean`: `exists_minimal_forbidden_subgraph_girth_ge`,
`no_finite_forbidden_subgraph_characterization`,
`no_finite_forbidden_induced_subgraph_characterization`).**

1. *(Arbitrary-girth minimal forbidden subgraphs, `exists_minimal_forbidden_subgraph_girth_ge`.)*
   For every `k ≥ 1` and `g ≥ 3`, there exists a finite connected, `3`-colorable graph `H` on
   `Fin m` with `(g : ℕ∞) ≤ H.egirth`, `g ≤ H.girth`, `Δ(H) ≤ 2k`, and `K(H) = k + 1` (hence
   `¬ GraphBound H k`), which is both **edge-minimal** (`∀ H' < H, GraphBound H' k`) and
   **vertex-minimal** (`∀ v, GraphBound (H − v) k`).
2. *(No finite forbidden-subgraph characterization, `no_finite_forbidden_subgraph_characterization`.)*
   For every `k ≥ 1` and every finite family `ℱ = (F_0, …, F_{t-1})` of finite graphs with
   `¬ GraphBound F_i k`, there exists a finite connected, `3`-colorable, `2k`-regular graph `G`
   with `K(G) = k + 1` (`¬ GraphBound G k`) that contains no `F_i` as a subgraph (no injective
   graph homomorphism `F_i →g G`).
3. *(No finite forbidden-induced-subgraph characterization,
   `no_finite_forbidden_induced_subgraph_characterization`.)* Same conclusion ruling out induced
   subgraph embeddings `F_i ↪g G` for every `i`.

*Proof.*
**(1)** Let `G` be the graph from Theorem 45d (`k ≥ 1, g ≥ 3`). Choose `H₁ ≤ G` minimizing
`|E(H₁)|` subject to `¬ GraphBound H₁ k`. By induction on vertex count using
`GraphBound.disjointUnion`, `H₁` has a connected component `H = H₁[S]` with `¬ GraphBound H k`.
Since `H` embeds injectively into `G`, `H` is `3`-colorable with `Δ(H) ≤ 2k`, `(g : ℕ∞) ≤ H.egirth`,
and `K(H) = k + 1`. Because every finite acyclic graph is `2`-colorable (`K = 1 ≤ k`), `H` is not
acyclic, so `g ≤ H.girth`. For any strict subgraph `H' < H`, pushing `H'` forward onto `S ⊆ V(H₁)`
with zero edges outside `S` yields `H₂ ≤ H₁` with `|E(H₂)| < |E(H₁)|`, so `GraphBound H₂ k` by
edge-minimality of `H₁`, and hence `GraphBound H' k` by `GraphBound.of_injective`. Finally, since
`H` is connected and has at least one edge, every vertex `v` has a neighbor `w`; deleting `v`
embeds injectively into `H − {vw} < H`, giving `GraphBound (H − v) k`.

**(2)–(3)** Each `F_i` satisfies `¬ GraphBound F_i k`, so `F_i` is not acyclic and has a finite
cycle of length `F_i.girth`. Set `g = max(3, 1 + max_i F_i.girth)` and apply Theorem 45d to obtain
`G` with `(g : ℕ∞) ≤ G.egirth` and `K(G) = k + 1`. Any injective homomorphism `f : F_i →g G` (a
fortiori any induced embedding `F_i ↪g G`) maps a shortest cycle of `F_i` to a cycle in `G` of
length `F_i.girth < g`, contradicting `(g : ℕ∞) ≤ G.egirth`. □

Lean: `RoommatesGraph/HighGirthThreshold.lean`
(`Roommates.not_isKStable_of_oddCycle_relaxed`,
`Roommates.not_graphBound_of_oddCycle_pad_matching_cut`,
`Roommates.graphThreshold_ge_of_oddCycle_pad_matching_cut`,
`Roommates.exists_connected_triangleFree_regular_threshold_eq`,
`Roommates.exists_connected_triangleFree_attains_degreeThreshold`,
`Roommates.exists_connected_regular_bipartite_matching_of_girth_ge`,
`Roommates.exists_connected_regular_highGirth_threeColorable_threshold_eq`,
`Roommates.exists_connected_highGirth_threeColorable_attains_degreeThreshold`,
`Roommates.exists_minimal_forbidden_subgraph_girth_ge`,
`Roommates.no_finite_forbidden_subgraph_characterization`,
`Roommates.no_finite_forbidden_induced_subgraph_characterization`).

## 44. Matching-number stability threshold bounds and high-degree + residual-matching theorem (Theorem 46) [LEAN + HAND]

Theorem 44 bounded `K(G)` by vertex cover (`K(G) ≤ τ(G) − 2` for `τ(G) ≥ 5`), leaving open the exact
extremal threshold as a function of the **matching number** `ν(G)` (the maximum number of edges in a
matching of `G`), which satisfies `ν(G) ≤ τ(G) ≤ 2ν(G)` and can be half as large as `τ(G)` (for
example, `K_{2m+1}` has `τ = 2m` and `ν = m`). Theorem 46 solves the matching-number extremal problem
**completely for every `m ≥ 0` with zero gap**, with **no maximum-degree cap** and **no
vertex-order cap**, by combining a new two-stage high-degree + residual-matching stability theorem
with the Tutte–Berge formula (derived here in Lean directly from Mathlib's `SimpleGraph.tutte`).

### 44.1 Master High-Degree + Residual-Matching Bound

**Theorem 46.1 (`MatchingNumber.lean`: `graphBound_of_highDeg_residualMatching_le_add_one`,
`graphThreshold_le_of_highDeg_residualMatching`,
`graphThreshold_le_of_highDegVerts_residualMatching`).**
Let `k ≥ 1`, let `G` be a finite simple graph on `α`, and let `X ⊆ V(G)` be any vertex subset
containing all vertices of degree `≥ 2k` (i.e., `∀ v ∉ X, d_G(v) ≤ 2k − 1`). If
`|X| + ν(G − X) ≤ k + 1`, then `GraphBound G k` holds (hence `K(G) ≤ k`). In particular, letting
`H = {v ∈ V(G) : d_G(v) ≥ 2k}`, if `|H| + ν(G − H) ≤ k + 1`, then `K(G) ≤ k`.

*Proof.* Fix a strict profile `p` on `G`, and let `ν₀` be a maximal mutual-top-`k` matching on `G`
(`exists_max_mutual_top_k`): every `x` moved by `ν₀` satisfies `p.rank x (ν₀ x) ≤ k`, and no two
adjacent `ν₀`-fixed vertices `u, v` satisfy both `p.rank u v ≤ k` and `p.rank v u ≤ k`. Define
`T = {x ∈ X : ν₀ x = x}` and `R = {x ∉ X : ν₀ x = x}`, and partition the `ν₀`-moved vertices of `G`
into three disjoint sets:
- `X_m = {x ∈ X : ν₀ x ≠ x}` (so `|X_m| + |T| = |X|`),
- `R_cross = {x ∉ X : ν₀ x ∈ X}` (mapped injectively into `X_m` by `ν₀`, hence `|R_cross| ≤ |X_m|`),
- `R_int = {x ∉ X : ν₀ x ≠ x ∧ ν₀ x ∉ X}`. Restricting `ν₀` to `G − X` yields an acceptable matching
  whose moved vertices are precisely `R_int`, so by `Matching.two_mul_edgeCount` and
  `edgeCount_le_matchingNumber`, `|R_int| ≤ 2ν(G − X)`.

**Bipartite rank-bound lemma (`rank_bound_on_T'_MN`).** For any subset `T' ⊆ T`, let `μ_B` be a
`1`-stable matching on the bipartite subgraph `G[T', R]` under the restricted profile `p|_{G[T', R]}`
(`exists_bipartite_oneStable_MN`, via `Bipartite.lean`), and let `μ` be any acceptable matching on
`G` agreeing with `μ_B` on `T'`. For every `u ∈ T'`, every neighbor `w ∈ N_G(u)` strictly preferred
by `u` to `μ(u)` (`p.rank u w < p.rank u (μ u)`) belongs to one of four pairwise disjoint sets:
1. `X \ {u}` (size `≤ |X| − 1`),
2. `R_cross` (size `≤ |X_m|`),
3. `R_int` (size `≤ 2ν(G − X)`),
4. `R_pref = {r ∈ R : G.Adj u r ∧ p.rank u r < p.rank u (μ u)}`. For each `r ∈ R_pref`, `1`-stability
   of `μ_B` on `G[T', R]` forces `r` to be matched by `μ_B` to a vertex `μ_B(r) ∈ T' \ {u}` (since
   `p.rank u r < p.rank u (μ_B u)` implies `μ_B(r) ≠ u`), so `μ_B` injects `R_pref` into `T' \ {u}`
   and `|R_pref| ≤ |T'| − 1`.

Since `p.rank u (μ u) = 1 + |{w ∈ N_G(u) : p.rank u w < p.rank u (μ u)}|` and
`|X_m| + |T'| + |T \ T'| = |X|`, summing yields
`p.rank u (μ u) ≤ 1 + (|X| − 1) + |X_m| + 2ν(G − X) + (|T'| − 1) = 2(|X| + ν(G − X)) − 1 − |T \ T'|`.
By hypothesis `|X| + ν(G − X) ≤ k + 1`, so
`p.rank u (μ u) ≤ 2k + 1 − |T \ T'|`.

Note also two general observations for any acceptable matching `μ` agreeing with `ν₀` on `ν₀`-moved
vertices:
- No `ν₀`-moved vertex `x` can participate in a `k`-blocking pair (`p.rank x (μ x) = p.rank x (ν₀ x) ≤ k`,
  while any neighbor `y` has `p.rank x y ≥ 1`, so `p.rank x y + k ≥ k + 1 > p.rank x (μ x)`).
- Every `r ∈ R` satisfies `d_G(r) ≤ 2k − 1`, hence `p.rank r (μ r) ≤ d_G(r) + 1 ≤ 2k`.
- Consequently, if **every** `ν₀`-fixed vertex `x` satisfies `p.rank x (μ x) ≤ 2k`, then `μ` is
  `k`-stable: any `k`-blocking pair `{i, j}` would have both endpoints `ν₀`-fixed and satisfy
  `p.rank i j ≤ 2k − k = k` and `p.rank j i ≤ 2k − k = k`, contradicting maximality of `ν₀`.

*Stage 1 (`T' = T`, `|T \ T'| = 0`).* Run Gale–Shapley on `G[T, R]` to obtain `μ_B`, and set
`μ₁ = ν₀ ∪ μ_B`. Every `u ∈ T` has `p.rank u (μ₁ u) ≤ 2k + 1` and every `r ∈ R` has
`p.rank r (μ₁ r) ≤ 2k`. If `μ₁` is `k`-stable, we are done. Otherwise, let `{u₁, u₂}` be a
`k`-blocking pair of `μ₁`. Neither `u₁` nor `u₂` is moved by `ν₀`; `{u₁, u₂}` cannot cross between
`T` and `R` (by `1`-stability of `μ_B` and `k ≥ 1`); and `{u₁, u₂}` cannot lie in `R` (since both
endpoints would have rank `≤ 2k`, forcing mutual top-`k` and contradicting maximality of `ν₀`).
Therefore `u₁, u₂ ∈ T` are distinct adjacent vertices, and `k`-blocking gives
`p.rank u₁ u₂ ≤ (2k + 1) − k = k + 1 ≤ 2k` and `p.rank u₂ u₁ ≤ k + 1 ≤ 2k` (since `k ≥ 1`).

*Stage 2 (`T' = T \ {u₁, u₂}`, `|T \ T'| = 2`).* Run Gale–Shapley on `G[T', R]` to obtain `μ_{B2}`,
and form the disjoint union `μ₂ = ν₀ ∪ {(u₁, u₂)} ∪ μ_{B2}`. Every `ν₀`-fixed vertex `x` now satisfies
`p.rank x (μ₂ x) ≤ 2k`:
- if `x ∈ {u₁, u₂}`, then `p.rank x (μ₂ x) ≤ k + 1 ≤ 2k`;
- if `x ∈ T'`, then the rank-bound lemma with `|T \ T'| = 2` gives
  `p.rank x (μ₂ x) ≤ 2k + 1 − 2 = 2k − 1 ≤ 2k`;
- if `x ∈ R`, then `p.rank x (μ₂ x) ≤ d_G(x) + 1 ≤ 2k`.

By the third observation above, `μ₂` is `k`-stable. □

### 44.2 Tutte–Berge Formula and Connected-Component Decomposition

**Classical helper (`MatchingNumber.lean`: `matchingNumber_le_barrier`, `exists_tutteBerge_barrier`;
Berge 1958, derived from Mathlib's `SimpleGraph.tutte`, Tutte 1947).**
For every finite simple graph `G` on `α`,
`ν(G) = min_{X ⊆ V(G)} (|X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋)`.

*Proof.* For the upper bound (`matchingNumber_le_barrier`), any acceptable matching `μ` on `G` has
every matched pair either incident to `X` (contributing at most `|X|` edges) or contained inside a
single connected component `C` of `G − X` (contributing at most `⌊|C| / 2⌋` edges), so
`edgeCount μ ≤ |X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋`. For attainment (`exists_tutteBerge_barrier`),
let `m = ν(G)`. If `|V(G)| ≤ 2m + 1`, then `X = ∅` already satisfies
`2 ∑_{C ∈ comp(G)} ⌊|C| / 2⌋ ≤ |V(G)| ≤ 2m + 1`, giving `∑_C ⌊|C| / 2⌋ ≤ m`. Otherwise
`2(m + 1) ≤ |V(G)|`; set `d = |V(G)| − 2(m + 1)` and form the join graph `G' = G ∨ K_d` on
`α ⊕ Fin d`, which has even order `|V(G)| + d = 2(|V(G)| − (m + 1))`. If `G'` admitted a perfect
matching `M`, restricting `M` to edges inside `α` would yield an acceptable matching `μ_G` of `G`
whose moved vertices `S_G` satisfy `|S_G| = 2 · edgeCount μ_G ≤ 2m`, while its fixed vertices `S_C`
must each be matched by `M` to a distinct vertex of `Fin d`, giving `|S_C| ≤ d` and hence
`|V(G)| = |S_C| + |S_G| ≤ d + 2m = |V(G)| − 2`, contradiction. By Mathlib's `SimpleGraph.tutte`,
`G'` therefore admits a Tutte violator `U ⊆ α ⊕ Fin d` with `|oddComp(G' − U)| > |U|`. Because
`|V(G')|` is even, parity `|oddComp(G' − U)| ≡ |U| (mod 2)` forces `|oddComp(G' − U)| ≥ |U| + 2 ≥ 2`.
If any universal vertex `.inr i₀` lay outside `U`, then `G' − U` would be connected and have at
most `1` odd component, contradiction. Thus `Fin d ⊆ U`. Setting `X = {a ∈ α : .inl a ∈ U}`, we
have `|U| = |X| + d`, `G' − U ≅ G − X`, and `|oddComp(G − X)| ≥ |X| + d + 2 = |X| + |V(G)| − 2m`.
Combining this with the identity `2 ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋ + |oddComp(G − X)| = |V(G)| − |X|`
gives `|X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋ ≤ m`. Combined with `matchingNumber_le_barrier`, equality
holds. □

**Theorem 46.2 (`MatchingNumber.lean`: `graphBound_of_connectedComponents`).**
If `GraphBound (G.induce C.supp) k` holds for every connected component `C` of `G`, then
`GraphBound G k`.

*Proof.* Every vertex `v ∈ C.supp` keeps its exact `G`-neighborhood inside `C.supp`, so any strict
profile `p` on `G` restricts directly to a strict profile `p_C` on `G[C.supp]` with identical ranks
and degrees. Assembling the `k`-stable component matchings `μ_C` yields an acceptable matching `μ` on
`G` with no `k`-blocking pair (any edge lies inside a single component). □

### 44.3 Complete Exact Matching-Number Threshold Theory

**Theorems 46.3–46.6 (`MatchingNumber.lean`: `graphBound_of_matchingNumber_le`,
`graphThreshold_le_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_eq_zero`,
`graphThreshold_le_of_matchingNumber`,
`graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`,
`graphThreshold_eq_two_iff_of_matchingNumber_le_one`,
`graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`,
`graphThreshold_eq_three_iff_of_matchingNumber_le_two`,
`graphThreshold_eq_one_of_connected_matchingNumber_le_one`,
`graphThreshold_le_two_of_connected_matchingNumber_le_two`,
`exists_matchingNumber_graphThreshold_eq`).**
Let `G` be a finite simple graph with matching number `ν(G)` (**no maximum-degree cap** and **no
vertex-order cap**).

1. *(Unified sharp matching-number bound, `graphBound_of_matchingNumber_le`,
   `graphThreshold_le_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_eq_zero`,
   `graphThreshold_le_of_matchingNumber`.)*
   - For every `k ≥ 3`, `ν(G) ≤ k ⇒ GraphBound G k` (so `ν(G) ≥ 3 ⇒ K(G) ≤ ν(G)`).
   - If `ν(G) = 0`, then `K(G) = 1`.
   - For every finite simple graph `G`,
     `K(G) ≤ if ν(G) ≤ 2 then ν(G) + 1 else ν(G)`.
2. *(Exact small-matching-number clique dichotomies,
   `graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`,
   `graphThreshold_eq_two_iff_of_matchingNumber_le_one`,
   `graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`,
   `graphThreshold_eq_three_iff_of_matchingNumber_le_two`.)*
   - If `ν(G) ≤ 1`, then `K(G) = 2 ↔ ¬ G.CliqueFree 3` (equivalently, `K(G) = 1` iff `G` is
     triangle-free).
   - If `ν(G) ≤ 2`, then `K(G) = 3 ↔ ¬ G.CliqueFree 5` (equivalently, `K(G) ≤ 2` iff `G` is
     `K_5`-free).
3. *(Connected large-order sharpenings,
   `graphThreshold_eq_one_of_connected_matchingNumber_le_one`,
   `graphThreshold_le_two_of_connected_matchingNumber_le_two`.)*
   - Every connected graph with `ν(G) ≤ 1` and `|V(G)| ≥ 4` satisfies `K(G) = 1`.
   - Every connected graph with `ν(G) ≤ 2` and `|V(G)| ≥ 6` satisfies `K(G) ≤ 2`.
4. *(Universal exact sharpness across all `m ≥ 0`, `exists_matchingNumber_graphThreshold_eq`.)*
   For every `m : ℕ`, the complete graph `K_{2m+1}` has `ν(K_{2m+1}) = m` and
   `K(K_{2m+1}) = if m ≤ 2 then m + 1 else m`. Consequently, for **every** `m ≥ 0`,
   `max { K(G) : ν(G) ≤ m } = if m ≤ 2 then m + 1 else m` (`1, 2, 3, 3, 4, 5, …`).

*Proof.* Take a Tutte–Berge barrier `X ⊆ V(G)` satisfying
`|X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋ = ν(G)`.

**Nonempty-barrier reduction (`graphBound_of_nonempty_barrier`).** Suppose `k ≥ 1`, `X ≠ ∅`, and
`|X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋ ≤ k`. For every `v ∉ X`, let `C` be the connected component of
`G − X` containing `v`. Then `⌊|C| / 2⌋ ≤ k − |X|`, so `|C| ≤ 2(k − |X|) + 1`. Since every neighbor
of `v` in `G` lies in `X ∪ (C \ {v})`,
`d_G(v) ≤ |X| + (|C| − 1) ≤ |X| + 2(k − |X|) = 2k − |X| ≤ 2k − 1` (using `|X| ≥ 1`).
Moreover, applying `matchingNumber_le_barrier` with empty barrier to `G − X` gives
`|X| + ν(G − X) ≤ |X| + ∑_{C ∈ comp(G − X)} ⌊|C| / 2⌋ ≤ k ≤ k + 1`.
Therefore Theorem 46.1 immediately implies `GraphBound G k`!

**Empty-barrier analysis (`X = ∅`).** When `X = ∅`, every connected component `C` of `G` satisfies
`⌊|C| / 2⌋ ≤ ν(G)`, hence `|C| ≤ 2ν(G) + 1` (`card_comp_le_of_empty_barrier`).
- **(Part 1, `ν(G) ≤ k`, `k ≥ 3`):** Each component `C` has `|C| ≤ 2k + 1`. If `|C| ≥ 7`, Corollary 4
  (`graphBound_of_card`) gives `GraphBound (G[C]) ⌊(|C| − 1) / 2⌋`, hence `GraphBound (G[C]) k`; if
  `|C| ≤ 6`, then every `v ∈ C` has `d_{G[C]}(v) ≤ |C| − 1 ≤ 5 ≤ 2k − 1`, giving `GraphBound (G[C]) k`
  by Theorem 1. Theorem 46.2 assembles `GraphBound G k`.
- **(Part 1, `ν(G) = 0`):** `G` is edgeless (`matchingNumber_eq_zero_iff`), so `d_G(v) = 0` and
  `K(G) = 1`.
- **(Part 1, `ν(G) ∈ {1, 2}`):** If `X ≠ ∅`, the nonempty-barrier reduction gives `K(G) ≤ ν(G) ≤ ν(G) + 1`.
  If `X = ∅`, every component `C` has `|C| ≤ 2ν(G) + 1`, so `d_{G[C]}(v) ≤ 2ν(G) < 2(ν(G) + 1)`,
  giving `K(G) ≤ ν(G) + 1` via Theorem 1 and Theorem 46.2.
- **(Part 2, `ν(G) ≤ 1`):** If `G` contains `K_3`, monotonicity (`CompleteLower.lean`) gives
  `2 = K(K_3) ≤ K(G) ≤ 2`. Conversely, if `G.CliqueFree 3` and `X = ∅`, every component `C` has
  `|C| ≤ 3`. If `|C| ≤ 2`, `d_{G[C]}(v) ≤ 1` gives `GraphBound (G[C]) 1`. If `|C| = 3`, `K_3`-freeness
  provides two distinct non-adjacent vertices `u, v ∈ C`; coloring `{u, v}` with `true` and the third
  vertex with `false` properly `2`-colors `G[C]`, giving `GraphBound (G[C]) 1` (`Bipartite.lean`).
  Theorem 46.2 gives `K(G) = 1`.
- **(Part 2, `ν(G) ≤ 2`):** If `G` contains `K_5`, monotonicity gives `3 = K(K_5) ≤ K(G) ≤ 3`.
  Conversely, if `G.CliqueFree 5` and `X = ∅`, every component `C` has `|C| ≤ 5`. If `|C| ≤ 4`,
  `d_{G[C]}(v) ≤ 3 = 2 · 2 − 1` gives `GraphBound (G[C]) 2`. If `|C| = 5`, `K_5`-freeness provides
  distinct non-adjacent `u, v ∈ C`; setting `S = C \ {u, v}` (`|S| = 3`) gives `ν(G[C] − S) = 0` and
  `d_{G[C]}(w) ≤ |S| = 3 = 2 · 2 − 1` for `w ∈ {u, v}`, so Theorem 46.1 (`|S| + 0 = 3 = 2 + 1`) gives
  `GraphBound (G[C]) 2`. Theorem 46.2 gives `K(G) ≤ 2`.
- **(Part 3, connected `G`):** If `G` is connected with `ν(G) ≤ m` and `|V(G)| ≥ 2m + 2`
  (`m ∈ {1, 2}`), then `X = ∅` is impossible since the single component `C` satisfies
  `|V(G)| = |C| ≤ 2m + 1`. Thus `X ≠ ∅`, and the nonempty-barrier reduction gives `K(G) ≤ m`.
- **(Part 4, universal sharpness):** By `matchingNumber_top`, `ν(K_{2m+1}) = (2m + 1) / 2 = m`, and
  by `graphThreshold_top_eq` (`CompleteLower.lean` + Part 1),
  `K(K_{2m+1}) = if 2m + 1 ≤ 6 then (2m + 2) / 2 else 2m / 2 = if m ≤ 2 then m + 1 else m`. □

Lean: `RoommatesGraph/MatchingNumber.lean` (`Roommates.graphBound_of_highDeg_residualMatching_le_add_one`,
`Roommates.graphThreshold_le_of_highDeg_residualMatching`,
`Roommates.graphThreshold_le_of_highDegVerts_residualMatching`,
`Roommates.graphBound_of_connectedComponents`, `Roommates.graphBound_of_matchingNumber_le`,
`Roommates.graphThreshold_le_matchingNumber`,
`Roommates.graphThreshold_eq_one_of_matchingNumber_eq_zero`,
`Roommates.graphThreshold_le_of_matchingNumber`,
`Roommates.graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`,
`Roommates.graphThreshold_eq_two_iff_of_matchingNumber_le_one`,
`Roommates.graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`,
`Roommates.graphThreshold_eq_three_iff_of_matchingNumber_le_two`,
`Roommates.graphThreshold_eq_one_of_connected_matchingNumber_le_one`,
`Roommates.graphThreshold_le_two_of_connected_matchingNumber_le_two`,
`Roommates.exists_matchingNumber_graphThreshold_eq`; plus audited matching-number & classical
Tutte–Berge helpers `Matching.two_mul_edgeCount`, `edgeCount_le_matchingNumber`,
`exists_acceptable_edgeCount_eq_matchingNumber`, `matchingNumber_le_iff`, `matchingNumber_mono`,
`matchingNumber_le_half_card`, `matchingNumber_top`, `matchingNumber_le_of_vertexCover`,
`matchingNumber_eq_zero_iff`, `matchingNumber_le_barrier`, `exists_tutteBerge_barrier`).

## 45. Exact block-degree, cactus, block-order, and circumference stability threshold theory (Theorem 47) [LEAN + HAND]

Theorem 37 showed that `2`-degenerate, treewidth-`≤ 2`, `3`-colorable graphs have unbounded
stability threshold `K(G)` and already attain the full degree threshold `degreeThreshold Δ`.
Theorem 47 pinpoints the exact structural boundary inside this sparse regime: bounding the maximum
degree or order **within each `2`-connected component (block)** — with **no cap on the global
maximum degree `Δ(G)`**, **no cap on `|V(G)|`**, and **no cap on `fvs(G)`, `τ(G)`, or `ν(G)`** —
completely determines the worst-case stability threshold with **zero gap** for every parameter value,
solves cactus graphs completely (`max K = 3`), and establishes an exact circumference phase
transition between `c(G) ≤ 3` (bounded by `3`, sharp) and `c(G) ≤ 4` (unbounded, attains
`degreeThreshold Δ`).

### 45.1 Master Block-Parent Bound

**Theorem 47.1 (`BlockBound.lean`: `graphBound_of_blockParent`, `graphThreshold_le_of_blockParent`).**
Let `k ≥ 1` and let `G` be a finite simple graph on `V` admitting a parent map `par : V → Option V`
and depth `h : V → ℕ` such that:
1. *(Well-foundedness)* `par v = some u → h u < h v`;
2. *(Adhesion `≤ 1`)* for every edge `G.Adj x y`, `par x = par y ∨ par y = some x ∨ par x = some y`;
3. *(Non-child degree bound)* for every `v ∈ V`, `|{u ∈ N_G(v) : par u ≠ some v}| ≤ k − 1`.

Then `GraphBound G k` holds (and hence `K(G) ≤ k`).

*Proof.* Fix any strict preference profile `p` on `G`. For each `v ∈ V`, let
`children(v) = {u ∈ N_G(v) : par u = some v}`. When `children(v)` is nonempty, choose `bestChild(v)`
minimizing `p.rank v u` over `u ∈ children(v)`. Every neighbor `u` of `v` strictly preferred to
`bestChild(v)` satisfies `par u ≠ some v`, so by (3) there are at most `k − 1` such neighbors and
hence `p.rank v (bestChild(v)) ≤ k`. When `children(v) = ∅`, all neighbors of `v` satisfy
`par u ≠ some v`, so `d_G(v) ≤ k − 1` and `p.rank v v = d_G(v) + 1 ≤ k`.

Define `used : V → Bool` by strong recursion on `h(v)`:
- `used v = false` if `par v = none`;
- `used v = (!used u) && (bestChild u == some v)` if `par v = some u`.

Define `μ(v) = u` if `used v = true` (with `par v = some u`), `μ(v) = bestChild(v)` if
`used v = false` and `children(v)` is nonempty, and `μ(v) = v` otherwise. By definition, `μ` is an
acceptable matching (involution) in `G`, and every vertex `v` with `used v = false` satisfies
`p.rank v (μ(v)) ≤ k` (hence cannot improve by `k` to any neighbor, since `p.rank v u ≥ 1`).

Finally, no edge `G.Adj x y` can have `used x = true` and `used y = true`: by (2),
- if `par x = par y = some u`, then `bestChild u = some x` and `bestChild u = some y`, contradicting
  `x ≠ y`;
- if `par y = some x`, then `used y = true` forces `used x = false`;
- if `par x = some y`, then `used x = true` forces `used y = false`.

Hence every edge has at least one endpoint with `used = false`, so `μ` has no `k`-blocking pair. □

### 45.2 Cut-Vertex Decomposition and Exact Block-Degree Extremal Theorem

Define `IsTwoConnected H` by `3 ≤ |V(H)|`, `H.Connected`, and `∀ v, (H − v).Connected`. Define
`BlockMaxDegLe G d` (`Δ_block(G) ≤ d`) to mean that every `2`-connected induced subgraph `G[S]`
has maximum degree `≤ d` (and `G` is edgeless when `d = 0`).

**Theorem 47.2 (`BlockBound.lean`: `graphBound_of_blockMaxDegLe`, `isAcyclic_of_blockMaxDegLe_one`,
`graphThreshold_eq_one_of_blockMaxDegLe_one`, `graphThreshold_le_of_blockMaxDegLe`,
`exists_blockMaxDegLe_graphThreshold_eq`).**
1. For every `d : ℕ` and every finite simple graph `G` with `BlockMaxDegLe G d`,
   `K(G) ≤ if d ≤ 1 then 1 else d + 1`.
2. For every `d : ℕ`, there exists a finite connected graph `G` with `BlockMaxDegLe G d` attaining
   equality `K(G) = if d ≤ 1 then 1 else d + 1`.

*Proof.* For `d ≤ 1`, every simple cycle induces a `2`-connected subgraph of minimum degree `≥ 2`,
so `BlockMaxDegLe G 1` implies `G.IsAcyclic`, which is `2`-colorable and has `K(G) = 1`.
For `d ≥ 1`, by connected-component decomposition (`graphBound_of_connectedComponents`), assume `G`
is connected. By strong induction on `|V(G)|`, every connected `G` with `BlockMaxDegLe G d` and
designated root `r` admits `(par, h)` satisfying (1)–(3) for `k = d + 1` together with
`par r = none`, `h r = 0`, `∀ v ≠ r, h v > 0`, and `∀ u, G.Adj r u → par u = some r`:
- If `|V(G)| ≤ 2` or `G` has no cut vertex, then `Δ(G) ≤ d` (using `BlockMaxDegLe G d` on `V(G)`
  when `|V(G)| ≥ 3`), and the flat star `par r = none`, `par v = some r` (`v ≠ r`), `h r = 0`,
  `h v = 1` satisfies all invariants.
- Otherwise `G` has a cut vertex `c`. Split `G − c` into the connected component `A` containing
  `r` (or an arbitrary vertex `a₀ ≠ c` when `c = r`) and `B = V(G) \ (A ∪ {c}) ≠ ∅`. Both
  `G₁ = G[A ∪ {c}]` (rooted at `r`) and `G₂ = G[B ∪ {c}]` (rooted at `c`) are connected, strictly
  smaller, and inherit `BlockMaxDegLe · d`. Gluing `(par₁, h₁)` on `A ∪ {c}` with `(par₂, h₁(c) + h₂)`
  on `B` preserves all invariants: in particular, every neighbor of `c` in `B` has `par u = some c`,
  so none of `c`'s neighbors in `B` contribute to `c`'s non-child degree.

Applying Theorem 47.1 gives `GraphBound G (d + 1)`. For exact sharpness: `K_1` attains `1` for
`d ≤ 1`, and for `d ≥ 2` the graph `TwoDeg.G d false` (Theorem 37) satisfies `K = d + 1` and its
only `2`-connected induced subgraphs lie inside `{core 0, 1, 2}` or inside `{root, center, spine i}`
of a single blocker gadget (`twoDeg_block_structure`), each having order `≤ d + 1` and max degree
`≤ d` (`twoDeg_blockMaxDegLe`). □

### 45.3 Exact Cactus Graph Theorem, Block-Order Theorem, and Circumference Phase Transition

Define `IsCactus G` by: any two simple cycles sharing an edge have identical edge sets (every edge
lies in at most one simple cycle). Define `BlockMaxOrderLe G b` by: every `2`-connected induced
subgraph `G[S]` has `|S| ≤ b` (and `G` is edgeless when `b ≤ 1`). Define `CircumferenceLe G ℓ` by:
every simple cycle in `G` has length `≤ ℓ`.

**Theorem 47.3 (`BlockBound.lean`: `isCactus_iff_blockMaxDegLe_two`, `graphBound_three_of_isCactus`,
`graphThreshold_le_three_of_isCactus`, `exists_cactus_graphThreshold_eq_three`).**
`IsCactus G ↔ BlockMaxDegLe G 2`. Consequently, every finite cactus graph satisfies `K(G) ≤ 3`, and
equality `K(G) = 3` is attained by the connected `33`-vertex triangle cactus `TwoDeg.G 2 false`.

*Proof.* (`BlockMaxDegLe G 2 → IsCactus G`): if cycles `p, q` share an edge `s(a, b)`, then
`G[V(p) ∪ V(q)]` is `2`-connected (since deleting any single vertex leaves at least one of `a, b`
joining the two connected remainders), so `Δ(G[V(p) ∪ V(q)]) ≤ 2`; each vertex of `p` already uses
both degree slots along `p`, forcing every edge of `q` to belong to `p` and vice versa.
(`IsCactus G → BlockMaxDegLe G 2`): in any `2`-connected `G[S]`, minimum degree is `≥ 2`, so `G[S]`
contains a simple cycle `p`. If `G[S]` had any edge `s(x, y) ∉ p.edges` with `x ∈ V(p)`, either
`y ∈ V(p)` (a chord closing a second cycle along `p.dropUntil y`) or `y ∉ V(p)` (`2`-connectivity
in `G[S] − x` yields a detour path `Q : y → z ∈ V(p) \ {x}` meeting `V(p)` only at `z`, closing a
second cycle `cons hxy (Q.append (p.dropUntil z))` sharing an edge of `p` and containing
`s(x, y) ∉ p.edges`), contradicting `IsCactus G`. Hence all edges of `G[S]` lie in `p.edges`, so
`Δ(G[S]) ≤ 2`. The upper bound `K(G) ≤ 3` follows from Theorem 47.2 (`d = 2`), and
`TwoDeg.G 2 false` (`33` vertices) attains `K = 3` (`twoDeg_isCactus_two`). □

**Theorem 47.4 (`BlockBound.lean`: `blockMaxDegLe_of_blockMaxOrderLe`,
`graphThreshold_le_of_blockMaxOrderLe`, `exists_blockMaxOrderLe_graphThreshold_eq`).**
For every `b : ℕ`, `BlockMaxOrderLe G b → K(G) ≤ if b ≤ 2 then 1 else b`, and equality is attained
for every `b : ℕ` (`K_1` for `b ≤ 2`, `TwoDeg.G (b − 1) false` for `b ≥ 3`).

*Proof.* `BlockMaxOrderLe G b` implies `BlockMaxDegLe G (b − 1)`, so Theorem 47.2 gives the upper
bound, and `TwoDeg.G (b − 1) false` satisfies `BlockMaxOrderLe · b` (`twoDeg_blockMaxOrderLe`) and
`K = b`. □

**Theorem 47.5 (`BlockBound.lean`: `graphThreshold_eq_one_of_circumferenceLe_two`,
`blockMaxOrderLe_three_of_circumferenceLe_three`, `graphThreshold_le_three_of_circumferenceLe_three`,
`exists_circumferenceLe_three_graphThreshold_eq_three`,
`exists_circumferenceLe_four_graphThreshold_eq`,
`exists_circumferenceLe_four_attains_degreeThreshold`).**
1. `CircumferenceLe G 2 → K(G) = 1`.
2. `CircumferenceLe G 3 → BlockMaxOrderLe G 3` and `K(G) ≤ 3`, with exact maximum `3` attained by
   `TwoDeg.G 2 false` (`33` vertices).
3. For every `k ≥ 1`, there exists a connected graph with `CircumferenceLe G 4`, `Δ(G) ≤ 2k`, and
   `K(G) = k + 1` (`K_3` for `k = 1`, `TwoDeg.G k false` for `k ≥ 2`). For every `Δ : ℕ`, there
   exists a connected graph with `CircumferenceLe G 4`, `Δ(G) ≤ Δ`, and `K(G) = degreeThreshold Δ`.

*Proof.* For (2), if `G[S]` is `2`-connected with `|S| ≥ 4` and `CircumferenceLe G 3`, pick a
`3`-cycle `p` in `G[S]` and an external edge `s(x, y)` (`x ∈ V(p), y ∉ V(p)`). The detour path
`Q : y → z ∈ V(p) \ {x}` combines with the two `p`-arcs from `z` to `x` (whose lengths sum to `3`,
so the longer arc has length `2`) to produce a simple cycle of length `1 + |Q| + 2 ≥ 4`,
contradiction. For (3), every simple cycle inside `{root, center, spine i}` of `TwoDeg.G k false`
has every edge incident to `{root, center}`, and each of `root, center` lies on at most `2` edges
of the cycle, so `p.length ≤ 2 + 2 = 4` (`twoDeg_circumferenceLe`). □

Lean: `RoommatesGraph/BlockBound.lean` (`Roommates.graphBound_of_blockParent`,
`Roommates.graphThreshold_le_of_blockParent`, `Roommates.graphBound_of_blockMaxDegLe`,
`Roommates.isAcyclic_of_blockMaxDegLe_one`, `Roommates.graphThreshold_eq_one_of_blockMaxDegLe_one`,
`Roommates.graphThreshold_le_of_blockMaxDegLe`, `Roommates.isCactus_iff_blockMaxDegLe_two`,
`Roommates.graphBound_three_of_isCactus`, `Roommates.graphThreshold_le_three_of_isCactus`,
`Roommates.blockMaxDegLe_of_blockMaxOrderLe`, `Roommates.graphThreshold_le_of_blockMaxOrderLe`,
`Roommates.graphThreshold_eq_one_of_circumferenceLe_two`,
`Roommates.blockMaxOrderLe_three_of_circumferenceLe_three`,
`Roommates.graphThreshold_le_three_of_circumferenceLe_three`, `Roommates.twoDeg_blockMaxOrderLe`,
`Roommates.twoDeg_blockMaxDegLe`, `Roommates.twoDeg_isCactus_two`,
`Roommates.twoDeg_circumferenceLe`, `Roommates.exists_blockMaxDegLe_graphThreshold_eq`,
`Roommates.exists_cactus_graphThreshold_eq_three`,
`Roommates.exists_blockMaxOrderLe_graphThreshold_eq`,
`Roommates.exists_circumferenceLe_three_graphThreshold_eq_three`,
`Roommates.exists_circumferenceLe_four_graphThreshold_eq`,
`Roommates.exists_circumferenceLe_four_attains_degreeThreshold`).

## 46. Strong-`3`-coloring / bounded-treewidth + `K_{2,c+1}`-free stability bounds, chordal `K_{2,c+1}`-free bounds, and outerplanar thresholds (Theorem 48) [LEAN + HAND]

Theorem 37 showed that `K(G)` is unbounded on connected `2`-degenerate graphs of treewidth `≤ 2`
(in fact chordal graphs of treewidth `≤ 2`), and Theorem 45 showed that `K(G)` is unbounded on
connected `C_4`-free (even arbitrary-girth) graphs. This section proves that combining bounded
strong `3`-coloring number (in particular bounded treewidth, or chordality) with bounded maximum
codegree (`K_{2,c+1}`-freeness) yields a universal constant upper bound on `K(G)` with **no cap on
`Δ(G)` or `|V(G)|`**, implies `K(G) ≤ 7` for every finite outerplanar graph (`K(G) ≤ 5` when
`C_4`-free), settles the exact maximum `3` for `C_4`-free chordal graphs, and constructs an
explicit `417`-vertex connected outerplanar graph `OuterK5.G` attaining `K(OuterK5.G) = 5`.

### Definitions

For a finite simple graph `G` on `V`:
- `CodegreeLe G c`: every two distinct vertices `u ≠ v` have at most `c` common neighbors
  (`|{w : G.Adj u w ∧ G.Adj v w}| ≤ c`; `c = 1` is `C_4`-free, `c = 2` is `K_{2,3}`-free).
- `StrongReach2 G e v x` (resp. `StrongReach3 G e v x`): relative to `e : V ≃ Fin |V|`, `e x < e v`
  and there is a walk of length `1` or `2` (resp. `1`, `2`, or `3`) from `v` to `x` whose internal
  vertices all exceed `v` in `e`.
- `StrongColoring3Le G s` (Kierstead–Yang 2003, `scol_3(G) ≤ s + 1`): there exists
  `e : V ≃ Fin |V|` such that `|{x : StrongReach3 G e v x}| ≤ s` for all `v ∈ V`.
- `IsChordal G` (Dirac 1961 / Fulkerson–Gross 1965 reversed PEO): there exists `e : V ≃ Fin |V|`
  such that `e a < e b < e c`, `G.Adj a c`, `G.Adj b c` imply `G.Adj a b`.
- `TreewidthLe G w` (partial `w`-tree / chordal-completion characterization): there exist a chordal
  supergraph `H ≥ G` and a reversed PEO `e` of `H` in which every vertex has at most `w` earlier
  `H`-neighbors.
- `IsOuterplanar G` (Bernhart–Kainen 1979 1-page book embedding): there exists `e : V ≃ Fin |V|`
  with no crossing edges `e a < e b < e c < e d`, `G.Adj a c`, `G.Adj b d`.

### Statements and proofs

**Theorem 48.1 (Master Strong-`3`-Coloring + Codegree Bound; `TreewidthCodegree.lean`:
`graphBound_of_strongReach3_codegree`, `graphBound_one_of_codegreeLe_zero`,
`graphThreshold_eq_one_of_codegreeLe_zero`,
`graphThreshold_le_of_strongColoring3Le_codegreeLe`).**
1. If `e : V ≃ Fin |V|` satisfies `|{x : StrongReach2 G e v x}| ≤ s₂`,
   `|{x : StrongReach3 G e v x}| ≤ s₃` for all `v`, and `CodegreeLe G c`, then
   `GraphBound G (s₂ + c * s₃ + 1)`.
2. `CodegreeLe G 0 → GraphBound G 1` and `K(G) = 1`.
3. `StrongColoring3Le G s → CodegreeLe G c → K(G) ≤ if c = 0 then 1 else s * (c + 1) + 1`.

*Proof.* Transport along `e` to `Fin n` with the identity ordering. Process vertices `v = 0, …, n − 1`
in order, maintaining a grabbed set `used ⊆ Fin n` and a partial map `grab : Fin n → Option (Fin n)`.
At step `v`: if `v ∈ used`, do nothing; otherwise define
`avail(v) = {y ∈ N_G(v) : v < y ∧ y ∉ used ∧ ∀ z ∈ used, ¬ G.Adj y z}`.
If `avail(v) ≠ ∅`, pick the `p`-best `y* ∈ avail(v)`, set `grab v = some y*`, and insert `y*` into
`used`. By induction on the step counter `m`: (i) `grab x = some y ⇒ x < m`, `x < y`, `G.Adj x y`,
`y ∈ used`; (ii) `y ∈ used ↔ ∃ x, grab x = some y`; (iii) `grab` is injective; (iv) `grab x = some y ⇒ x ∉ used`;
and (v) **`used` is an independent set**. Hence the pairs `{x, y}` (`grab x = some y`) form a valid
matching `μ` on `G`.

Fix any `v ∉ used` at termination (equivalently `v ∉ used_v` before step `v`). Let `S2` and `S3` be
the sets of earlier vertices strongly `2`- and `3`-reachable from `v` (`|S2| ≤ s₂`, `|S3| ≤ s₃`),
and define two covers from the step-`v` state `st_v`:
- `B1' = ⋃_{x ∈ S2} (if grab_v x = some z then {z} else {x})` (so `|B1'| ≤ |S2| ≤ s₂`);
- `B2 = ⋃_{x ∈ S3} F(x)`, where `F(x) = N_G(v) ∩ N_G(z)` if `grab_v x = some z` (`z ∈ used_v`, so
  `z ≠ v` and `|F(x)| ≤ c`), `F(x) = N_G(v) ∩ N_G(x)` if `grab_v x = none ∧ x ∈ used_v` (`x < v`, so
  `|F(x)| ≤ c`), and `F(x) = ∅` otherwise (so `|B2| ≤ c · |S3| ≤ c · s₃`).

Every unavailable neighbor `y ∈ N_G(v) \ avail(v)` lies in `B1' ∪ B2`:
- If `y < v`, then `y ∈ S2 ∩ S3`. If `grab_v y = none`, then `y ∈ B1'`; if `grab_v y = some z`, then
  `y` is a common neighbor of `v` and `z`, so `y ∈ F(y) ⊆ B2`.
- If `y > v` and `y ∈ used_v`, then `grab_v x = some y` for some `x < v`, so `v - y - x` gives
  `x ∈ S2` and hence `y ∈ B1'`.
- If `y > v`, `y ∉ used_v`, and `G.Adj y z` for some `z ∈ used_v`: if `z < v`, then `grab_v z = none`
  (by invariant (iv)) and `v - y - z` gives `z ∈ S3`, so `y ∈ N_G(v) ∩ N_G(z) = F(z) ⊆ B2`; if
  `z > v` (`z ≠ v` since `v ∉ used_v`), then `grab_v x = some z` for some `x < v`, so `v - y - z - x`
  gives `x ∈ S3` and `y ∈ N_G(v) ∩ N_G(z) = F(x) ⊆ B2`.

Thus `|N_G(v) \ avail(v)| ≤ s₂ + c · s₃`. Since `v` matches to the `p`-best vertex of `avail(v)`
(or stays unmatched if `avail(v) = ∅`), `rank_v(μ(v)) ≤ s₂ + c · s₃ + 1 = k`. Because `used` is an
independent set, every edge `{u, w}` has an endpoint `∉ used`, which cannot gain `k` ranks, so `μ` is
`k`-stable. For (2), `CodegreeLe G 0` implies every vertex has degree `≤ 1` (two distinct neighbors
would share the vertex as a common neighbor), so `GraphBound G 1` follows by the degree bound. (3)
combines (1) (`s₂ = s₃ = s`) and (2). □

**Theorem 48.2 (Bounded-Treewidth + `K_{2,c+1}`-Free; `TreewidthCodegree.lean`:
`strongColoring3Le_of_treewidthLe`, `graphBound_one_of_treewidthLe_one`,
`graphThreshold_eq_one_of_treewidthLe_one`, `graphBound_of_treewidthLe_codegreeLe`,
`graphThreshold_le_of_treewidthLe_codegreeLe`, `graphThreshold_le_five_of_treewidthLe_two_c4Free`).**
1. `TreewidthLe G w → StrongColoring3Le G w`.
2. `TreewidthLe G 1 → GraphBound G 1` and `K(G) = 1`.
3. `TreewidthLe G w → CodegreeLe G c → K(G) ≤ if w ≤ 1 ∨ c = 0 then 1 else w * (c + 1) + 1`.
   In particular, `TreewidthLe G 2 ∧ CodegreeLe G 1 → K(G) ≤ 5`.

*Proof.* For (1), let `(H, e)` witness `TreewidthLe G w`. For any length-`2` or length-`3` strong
path `v - y - x` or `v - y - z - x` in `G ⊆ H` with `e x < e v < e y, e z`: in the length-`2` case,
`e x < e v < e y` and `H.Adj x y, H.Adj v y` imply `H.Adj x v` by the reversed-PEO clique property;
in the length-`3` case, compare `e y` and `e z`: if `e z < e y`, then `e v, e z < e y` gives
`H.Adj v z`, reducing to the length-`2` case `v - z - x`; if `e y < e z`, then `e x, e y < e z`
gives `H.Adj x y`, reducing to `v - y - x`. Hence every strongly `3`-reachable earlier `G`-vertex
from `v` is an earlier `H`-neighbor of `v`, giving at most `w` such vertices. For (2), greedy
`2`-coloring along the reversed PEO `e` of `H` (each vertex has at most `1` earlier `H`-neighbor)
proves `G` is bipartite, so `GraphBound G 1` (`graphBound_one_of_bipartite`). (3) follows from (1),
(2), and Theorem 48.1. □

**Theorem 48.3 (Chordal + `K_{2,c+1}`-Free; `TreewidthCodegree.lean`:
`treewidthLe_of_isChordal_codegreeLe`, `graphThreshold_le_of_isChordal_codegreeLe`,
`blockMaxOrderLe_three_of_isChordal_c4Free`, `graphThreshold_le_three_of_isChordal_c4Free`,
`exists_chordal_c4Free_graphThreshold_eq_three`).**
1. `IsChordal G → CodegreeLe G c → TreewidthLe G (c + 1)` and
   `K(G) ≤ if c = 0 then 1 else (c + 1)^2 + 1`.
2. `IsChordal G → CodegreeLe G 1 → BlockMaxOrderLe G 3` and `K(G) ≤ 3`, with exact maximum `3`
   attained by the connected `33`-vertex witness `TwoDeg.G 2 false`.

*Proof.* For (1), let `e` be a reversed PEO of `G`. If some vertex `v` had `≥ c + 2` earlier
neighbors, pick two distinct earlier neighbors `u₁ ≠ u₂`; because earlier neighbors form a clique,
`v` and all remaining `≥ c` earlier neighbors are `≥ c + 1` common neighbors of `u₁` and `u₂`,
contradicting `CodegreeLe G c`. Taking `H = G` gives `TreewidthLe G (c + 1)`, and Theorem 48.2 gives
`K(G) ≤ (c + 1)^2 + 1` (`1` for `c = 0`).
For (2), suppose a `2`-connected induced subgraph `G[S]` has `|S| ≥ 4` and `IsChordal G`,
`CodegreeLe G 1`. By (1) at `c = 1`, `e` induces a reversed PEO on `G[S]` in which every vertex has
at most `2` earlier neighbors. Let `v ∈ S` maximize `e` in `S`. Because `G[S]` is `2`-connected and
`|S| ≥ 4`, `v` has degree `≥ 2` in `G[S]`, so `v` has exactly two distinct earlier neighbors `a, b ∈ S`
with `G.Adj a b` (a triangle `v-a-b`). Pick any fourth vertex `w ∈ S \ {v, a, b}`. Deleting `a`
(resp. `b`) leaves `G[S]` connected, yielding paths from `w` to `b` avoiding `a` and from `w` to `a`
avoiding `b`; combining them yields a simple path in `G[S] \ {v}` connecting `a` and `b` with at
least one internal vertex `u ∈ S \ {v, a, b}`. Choose a shortest simple path `P = (a = p_0, …, p_r = b)` in `G[S] \ {v}` of length `r ≥ 2`.
We claim `r = 2`. Otherwise `r ≥ 3`; let `m` be the vertex of `P` maximizing `e` over all vertices
of `P` (`e x < e m` for every other `x ∈ P`):
- if `m = a`, then `p_1 ≠ b` and `b` are distinct earlier neighbors of `a` (since `G.Adj a p_1` and
  `G.Adj a b`), so by the reversed-PEO clique property `G.Adj p_1 b`, yielding the shorter path
  `(a, p_1, b)` of length `2 < r` in `G[S] \ {v}`, contradicting minimality of `P`;
- if `m = b`, symmetrically `p_{r-1} ≠ a` and `a` are distinct earlier neighbors of `b`, so
  `G.Adj a p_{r-1}`, yielding `(a, p_{r-1}, b)` of length `2 < r`, contradiction;
- if `m = p_i` is internal (`0 < i < r`), then `p_{i-1}` and `p_{i+1}` are distinct earlier
  neighbors of `m`, so `G.Adj p_{i-1} p_{i+1}`, which shortcuts `m` out of `P` to give a simple
  path of length `r − 1 ≥ 2` in `G[S] \ {v}`, contradicting minimality of `P`.
Hence `r = 2`, so `v` and `p_1` are two distinct common neighbors of `a` and `b`, contradicting
`CodegreeLe G 1`. Thus `BlockMaxOrderLe G 3`, and Theorem 47.4 (`graphThreshold_le_of_blockMaxOrderLe`)
yields `K(G) ≤ 3`. Equality `K = 3` is witnessed by `TwoDeg.G 2 false` (Theorem 48.5 below). □

**Theorem 48.4 (Outerplanar Upper Bounds; `TreewidthCodegree.lean`:
`codegreeLe_two_of_isOuterplanar`, `treewidthLe_two_of_isOuterplanar`,
`graphBound_seven_of_isOuterplanar`, `graphThreshold_le_seven_of_isOuterplanar`,
`graphThreshold_le_five_of_isOuterplanar_c4Free`).**
Every finite outerplanar graph (`IsOuterplanar G`) satisfies:
1. `CodegreeLe G 2` (`K_{2,3}`-free);
2. `TreewidthLe G 2`;
3. `GraphBound G 7` and `K(G) ≤ 7` (with no cap on `Δ(G)` or `|V(G)|`);
4. if additionally `CodegreeLe G 1` (`C_4`-free), then `K(G) ≤ 5`.

*Proof.* Fix a non-crossing ordering `e : V ≃ Fin n`.
1. Suppose distinct `u, v` (`e u < e v`) had `≥ 3` common neighbors. By pigeonhole among the two
   open/outer arcs `I = (e u, e v)` and `O = [0, e u) ∪ (e v, n)`, either `I` or `O` contains two
   distinct common neighbors `w₁, w₂` (`e w₁ < e w₂`): if `w₁, w₂ ∈ I`, then `e u < e w₁ < e w₂ < e v`
   and edges `(u, w₂)` and `(w₁, v)` cross; if `w₁, w₂ ∈ O` on the same side of `[e u, e v]` (say
   `e w₁ < e w₂ < e u < e v`), then `(w₁, u)` and `(w₂, v)` cross; if `e w₁ < e u < e v < e w₂`, then
   `(w₁, v)` and `(u, w₂)` cross. Thus `CodegreeLe G 2`.
2. Transport to `Fin n` and prove by strong induction on `n` that every non-crossing graph on `Fin n`
   admits a chordal supergraph `H ≥ G` with reversed PEO of earlier-degree `≤ 2`. For `n ≤ 2` take
   `H = ⊤`. For `n ≥ 3`, replace `G` by an edge-maximal non-crossing supergraph `T ≥ G` on `Fin n`
   (maximizing `|E(T)|`). By maximality, every non-edge `(x, y)` (`x < y`) must cross some existing
   edge `(p, q)` of `T`; in particular `(0, n − 1)` has no possible crossing edge, so `T.Adj 0 (n − 1)`.
   Hence the set of chords `{(p, q) : p + 2 ≤ q ∧ T.Adj p q}` is nonempty; choose a chord `(a, b)`
   minimizing the span `b − a ≥ 2`. We claim `b − a = 2`: otherwise `a + 3 ≤ b`, so `c = a + 2 < b`
   is not adjacent to `a` in `T` (by minimality of `b − a`), hence `(a, c)` must cross some edge
   `(p, q)` of `T`. If `p < a < q < c`, then `p < a < q < b` crosses `(a, b)`; if `a < p < c < q`
   with `b < q`, then `a < p < b < q` crosses `(a, b)`; and if `a < p < c < q ≤ b`, then `p = a + 1`
   and `q ≥ a + 3` give a chord `(p, q)` of span `q − p < b − a`, contradicting minimality of `b − a`.
   Thus `b = a + 2`, and non-crossingness against `(a, b)` implies the unique vertex `x = a + 1`
   between `a` and `b` has all its `T`-neighbors in `{a, b}` (which are already adjacent in `T`).
   Eliminate `x` last in the reversed PEO, apply the induction hypothesis to the order-preserving
   induced subgraph `T − x` on `Fin (n − 1)` (still non-crossing), and reinsert `x` with its at most
   two adjacent earlier neighbors `{a, b}`.
3. Combine (1), (2), and Theorem 48.2: `2 * (2 + 1) + 1 = 7`; for `c = 1`, `2 * (1 + 1) + 1 = 5`. □

**Theorem 48.5 (Double-Necessity Dichotomy & Quantitative Sharpness; `TreewidthCodegree.lean`:
`twoDeg_isChordal`, `twoDeg_treewidthLe_two`, `twoDeg_codegreeLe`, `twoDeg_two_isOuterplanar`,
`exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq`,
`exists_chordal_treewidthLe_two_graphThreshold_eq`, `codegreeLe_one_of_five_le_egirth`,
`exists_c4Free_graphThreshold_eq`, `exists_outerplanar_c4Free_graphThreshold_eq_three`).**
1. For every `k : ℕ` and `withExtra : Bool`, `TwoDeg.G k withExtra` is chordal (`twoDeg_isChordal`)
   and has treewidth `≤ 2` (`twoDeg_treewidthLe_two`).
2. For every `c ≥ 1`, `TwoDeg.G (c + 1) false` has `CodegreeLe · c` (`twoDeg_codegreeLe`), giving a
   connected chordal graph of treewidth `≤ 2` and codegree `≤ c` with `K(G) = c + 2`.
3. Dropping `CodegreeLe`: for every `k ≥ 2`, `TwoDeg.G k false` is connected, chordal, `TreewidthLe · 2`,
   `StrongColoring3Le · 2`, and `K(G) = k + 1` (unbounded).
4. Dropping `TreewidthLe` / `StrongColoring3Le`: any graph with `5 ≤ G.egirth` is `C_4`-free
   (`codegreeLe_one_of_five_le_egirth`), so Theorem 45 yields for every `k ≥ 1` a connected
   `C_4`-free graph with `K(G) = k + 1` (unbounded).
5. `TwoDeg.G 2 false` (`33` vertices) is also outerplanar (`twoDeg_two_isOuterplanar`), establishing
   `3 ≤ max_{C_4-free outerplanar} K(G) ≤ 5`.

*Proof.* Reversing the `2`-degenerate elimination order of `TwoDeg.G k withExtra` puts `core 0, 1, 2`
first (a clique), then inside each gadget `root`, `center`, `spine i`, `rleaf j`, `sleaf i j` (and
optional extra leaf), where every vertex's earlier neighbors have cardinality `≤ 2` and form a clique
(`{root, center}` for `spine i`, singletons for leaves). For `twoDeg_codegreeLe`, the only pair of
vertices sharing more than one common neighbor in `TwoDeg.G (c + 1) false` is `{root, center}` inside
a single gadget, whose common neighbors are the `c` vertices `spine 0, …, spine (c − 1)`. For
`twoDeg_two_isOuterplanar`, place `core c` (`c ∈ {0, 1, 2}`) followed by its two `5`-vertex gadgets
in circular order `(root, rleaf 0, spine 0, sleaf 0 0, center)` (no crossings on `33` vertices). □

**Theorem 48.6 (Explicit Connected Outerplanar Graph with `K(G) = 5`; `TreewidthCodegree.lean`:
`OuterK5.card_V`, `OuterK5.isOuterplanar_G`, `OuterK5.connected_G`, `OuterK5.degree_le_eight`,
`OuterK5.not_graphBound_four_G`, `OuterK5.graphBound_five_G`, `OuterK5.graphThreshold_G`,
`exists_outerplanar_graphThreshold_eq_five`).**
There exists a `417`-vertex connected outerplanar graph `OuterK5.G` with `Δ(OuterK5.G) ≤ 8` and
`graphThreshold OuterK5.G = 5`. Consequently, `5 ≤ max_{G outerplanar} K(G) ≤ 7`.

*Proof.* `OuterK5.G` consists of a core `3`-cycle `core 0, core 1, core 2` with `6` disjoint copies
of a `23`-vertex outerplanar `4`-blocker gadget `Zigzag7_k4` attached at each `core c` via its root
`u = 0` (`3 · (1 + 6 · 23) = 417` vertices). Placing `core c` followed by its `6` gadgets in
circular order `0, 1, …, 22` (`posEquiv : V ≃ Fin 417`) gives a crossing-free 1-page book embedding
(`isOuterplanar_G`), every vertex reaches `core 0` (`connected_G`), and every vertex has degree `≤ 8`
(`degree_le_eight`), hence `GraphBound OuterK5.G 5` by the degree bound (`graphBound_five_G`).

For `¬ GraphBound OuterK5.G 4`, assign strict preferences (`OuterK5.profile`): each `core c` ranks
`core (c + 1)` at rank `1`, three attached gadget roots at ranks `2, 3, 4`, `core (c + 2)` at rank
`5`, and the remaining three gadget roots at ranks `6, 7, 8` (self-rank `9`); each gadget root `0`
ranks its `7` internal neighbors `[19, 9, 5, 1, 2, 3, 4]` at ranks `1..7` and `core c` at rank `8`
(self-rank `9`), with internal preference lists `gadPrefs` on `Fin 23`. Suppose `μ` is a `4`-stable
matching. If any gadget root `gad c g 0` were matched to `core c` (rank `8`), then `0` prefers `5`
(rank `3`), `19` (rank `1`), and `9` (rank `2`) by `≥ 4` ranks:
- `μ(5) ≠ 9` (else `{0, 5}` `4`-blocks, as `5` ranks `0` at `1` and `9` at `5`);
- `μ(19) ∉ {9, 18}` (else `{0, 19}` `4`-blocks, as `19` ranks `0` at `1`, `18` at `5`, `9` at `6`);
- Hence `μ(9)` cannot be `9` (unmatched, rank `6`), `0` (matched to `core c`), `19`, `5`, or `18`
  (rank `5`, `{0, 9}` `4`-blocks), forcing `μ(9) = 10` and `μ(10) = 9` (rank `6` at `10`);
- Then `μ(14) ≠ 18` (else `{10, 14}` `4`-blocks, as `10` ranks `14` at `1` and `14` ranks `10` at
  `1`, `18` at `5`);
- Finally `18` (whose only neighbors are `10, 9, 14, 19`) cannot be matched to `10` or `9` (matched
  to each other), `14`, `19`, or stay unmatched (rank `5`, `{10, 18}` `4`-blocks since `10` ranks
  `18` at `2` vs `9` at `6` and `18` ranks `10` at `1` vs self `5`), contradiction!

Hence no core vertex can match to any gadget root, so `μ` restricts to a matching on the `3`-cycle
`{core 0, core 1, core 2}`. Since `3` is odd, some `core c` stays unmatched (rank `9`), and
`core (c + 2)` is matched to either `core (c + 1)` (rank `5`) or itself (rank `9`); in either case
`{core c, core (c + 2)}` `4`-blocks (`core c` ranks `core (c + 2)` at `5 ≤ 9 − 4`, and `core (c + 2)`
ranks `core c` at `1 ≤ 5 − 4`), contradiction. Thus `K(OuterK5.G) = 5`. □

Lean: `RoommatesGraph/TreewidthCodegree.lean` (`Roommates.graphBound_of_strongReach3_codegree`,
`Roommates.graphBound_one_of_codegreeLe_zero`, `Roommates.graphThreshold_eq_one_of_codegreeLe_zero`,
`Roommates.graphThreshold_le_of_strongColoring3Le_codegreeLe`,
`Roommates.strongColoring3Le_of_treewidthLe`, `Roommates.graphBound_one_of_treewidthLe_one`,
`Roommates.graphThreshold_eq_one_of_treewidthLe_one`,
`Roommates.graphBound_of_treewidthLe_codegreeLe`,
`Roommates.graphThreshold_le_of_treewidthLe_codegreeLe`,
`Roommates.graphThreshold_le_five_of_treewidthLe_two_c4Free`,
`Roommates.treewidthLe_of_isChordal_codegreeLe`,
`Roommates.graphThreshold_le_of_isChordal_codegreeLe`,
`Roommates.blockMaxOrderLe_three_of_isChordal_c4Free`,
`Roommates.graphThreshold_le_three_of_isChordal_c4Free`,
`Roommates.codegreeLe_two_of_isOuterplanar`, `Roommates.treewidthLe_two_of_isOuterplanar`,
`Roommates.graphBound_seven_of_isOuterplanar`,
`Roommates.graphThreshold_le_seven_of_isOuterplanar`,
`Roommates.graphThreshold_le_five_of_isOuterplanar_c4Free`, `Roommates.twoDeg_isChordal`,
`Roommates.twoDeg_treewidthLe_two`, `Roommates.twoDeg_codegreeLe`,
`Roommates.exists_chordal_c4Free_graphThreshold_eq_three`,
`Roommates.exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq`,
`Roommates.exists_chordal_treewidthLe_two_graphThreshold_eq`,
`Roommates.codegreeLe_one_of_five_le_egirth`, `Roommates.exists_c4Free_graphThreshold_eq`,
`Roommates.twoDeg_two_isOuterplanar`, `Roommates.exists_outerplanar_c4Free_graphThreshold_eq_three`,
`Roommates.OuterK5.card_V`, `Roommates.OuterK5.isOuterplanar_G`, `Roommates.OuterK5.connected_G`,
`Roommates.OuterK5.degree_le_eight`, `Roommates.OuterK5.not_graphBound_four_G`,
`Roommates.OuterK5.graphBound_five_G`, `Roommates.OuterK5.graphThreshold_G`,
`Roommates.exists_outerplanar_graphThreshold_eq_five`).

## 47. Explicit `C_4`-free outerplanar graph with `K(G) = 4` (Theorem 49) **[LEAN + HAND]**

Theorem 48 bounded `max_{C_4-free outerplanar} K(G)` and `max_{tw ≤ 2, C_4-free} K(G)` inside
`[3, 5]` (using `TwoDeg.G 2 false` on `33` vertices for the lower bound `3`, while proving the exact
maximum `3` for `C_4`-free chordal graphs). Here we construct an explicit `207`-vertex connected
`C_4`-free outerplanar graph attaining `K(G) = 4`, narrowing both ranges to **`{4, 5}`** and
strictly separating `C_4`-free outerplanar graphs (`≥ 4`) from `C_4`-free chordal graphs (`= 3`).

**Theorem 49 (`OuterC4FreeK4.lean`: `OuterC4FreeK4.card_V`, `OuterC4FreeK4.isOuterplanar_G`,
`OuterC4FreeK4.codegreeLe_one_G`, `OuterC4FreeK4.connected_G`, `OuterC4FreeK4.degree_le_seven`,
`OuterC4FreeK4.not_graphBound_three_G`, `OuterC4FreeK4.graphBound_four_G`,
`OuterC4FreeK4.graphThreshold_G`, `exists_outerplanar_c4Free_graphThreshold_eq_four`,
`exists_treewidthLe_two_c4Free_graphThreshold_eq_four`).**
There exists a `207`-vertex connected `C_4`-free (`CodegreeLe · 1`) outerplanar graph
`OuterC4FreeK4.G` with `Δ(OuterC4FreeK4.G) ≤ 7` and `graphThreshold OuterC4FreeK4.G = 4`.
Consequently, `4 ≤ max_{C_4-free outerplanar} K(G) ≤ 5` and
`4 ≤ max_{tw ≤ 2, C_4-free} K(G) ≤ 5`.

*Proof.* Build the `17`-vertex `C_4`-free outerplanar `3`-blocker gadget `gad17_r0` on `Fin 17`
(`19` internal edges): a chordless `5`-cycle `{0, 6, 7, 10, 13}`, two triangles `{0, 3, 6}` and
`{0, 13, 14}` glued along the edges `{0, 6}` and `{0, 13}`, and two pendant leaves attached to each
of the five vertices `0` (`{1, 2}`), `3` (`{4, 5}`), `7` (`{8, 9}`), `10` (`{11, 12}`), and `14`
(`{15, 16}`). Attach `4` disjoint copies of `gad17_r0` via their root `0` to each vertex of a core
`3`-cycle `{core 0, core 1, core 2}`, giving `3 · (1 + 4 · 17) = 207` vertices (`243` edges).
1. **Outerplanarity, `C_4`-freeness, connectivity, and degree:** placing `core c` followed by its
   `4` gadgets in circular order `0, 1, …, 16` (`posEquiv : V ≃ Fin 207`) gives a crossing-free
   1-page book embedding (`isOuterplanar_G`). Every pair of distinct vertices shares at most `1`
   common neighbor (`codegreeLe_one_G`: verified across all pairs inside `gad17_r0`, and gadget
   vertices only meet the core at the cut-vertex `gad c g 0`). Every vertex reaches `core 0`
   (`connected_G`), and every vertex has degree `≤ 7` (`degree_le_seven`: `core c` has degree `6`,
   `gad c g 0` has degree `7`, all others `≤ 4`), hence `GraphBound G 4` by the degree bound
   (`graphBound_four_G`).
2. **Strict profile with no `3`-stable matching (`not_graphBound_three_G`):** each `core c` ranks
   `core (c + 1)` at rank `1`, two attached gadget roots at ranks `2, 3`, `core (c + 2)` at rank
   `4`, and the remaining two gadget roots at ranks `5, 6` (self-rank `7`). Inside each `gad17_r0`,
   the strict internal preference lists are:
   - `0`: `[6, 3, 13, 14, 1, 2]` followed by `core c` at rank `7` (self-rank `8`);
   - `3`: `[0, 4, 5, 6]`; `6`: `[0, 3, 7]`; `7`: `[10, 8, 9, 6]`; `10`: `[7, 11, 12, 13]`;
   - `13`: `[0, 10, 14]`; `14`: `[0, 15, 16, 13]`; every leaf ranks its unique parent at rank `1`.
   Suppose `μ` is a `3`-stable matching. If some gadget root `0` were matched to `core c` (rank `7`
   at `0`), then:
   - `μ(3) ≠ 6` (else `{0, 3}` `3`-blocks: `0` ranks `3` at `2 ≤ 7 − 3`, `3` ranks `0` at `1` vs
     `6` at `4`);
   - `μ(14) ≠ 13` (else `{0, 14}` `3`-blocks: `0` ranks `14` at `4 ≤ 7 − 3`, `14` ranks `0` at `1`
     vs `13` at `4`);
   - `6` (whose only neighbors are `0, 3, 7`) cannot stay unmatched (`{0, 6}` `3`-blocks: `0` ranks
     `6` at `1 ≤ 7 − 3`, `6` ranks `0` at `1` vs self `4`), match `0`, or match `3`, forcing
     `μ(6) = 7` (hence `μ(7) = 6`, rank `4` at `7`);
   - `13` (whose only neighbors are `0, 10, 14`) cannot stay unmatched (`{0, 13}` `3`-blocks: `0`
     ranks `13` at `3 ≤ 7 − 3`, `13` ranks `0` at `1` vs self `4`), match `0`, or match `14`,
     forcing `μ(13) = 10` (hence `μ(10) = 13`, rank `4` at `10`);
   - Then `{7, 10}` `3`-blocks `μ` (`7` ranks `10` at `1 ≤ 4 − 3` and `10` ranks `7` at
     `1 ≤ 4 − 3`), contradiction.
   Hence no core vertex can match to any gadget root. Restricting `μ` to the `3`-cycle
   `{core 0, core 1, core 2}` leaves some `core c` unmatched (rank `7`) while `core (c + 2)` has
   rank `≥ 4`, so `{core c, core (c + 2)}` `3`-blocks (`core c` ranks `core (c + 2)` at
   `4 ≤ 7 − 3` and `core (c + 2)` ranks `core c` at `1 ≤ 4 − 3`), contradiction. Thus
   `K(OuterC4FreeK4.G) = 4`. □

## 48. Universal `2`-core stability reduction, pseudoforests, and feedback edge number bounds (Theorem 50) **[LEAN + HAND]**

Define `twoCore G` to be the union of all vertex subsets `S ⊆ V(G)` of minimum induced degree
`≥ 2` (`IsTwoCoreSubset G S`), and `twoCoreDeg G v = |{u ∈ twoCore G : G.Adj v u}|`. A finite graph
`G` is a **pseudoforest** (`IsPseudoforest G`) when `∀ v ∈ twoCore G, twoCoreDeg G v ≤ 2`
(equivalently, every connected component contains at most one cycle), and has **feedback edge
number** (cyclomatic number) at most `e` (`FeedbackEdgeLe G e`) when deleting at most `e` edges
from `G` leaves an acyclic graph.

**Lemma 50.1 (Peeling & Universal `2`-Core Pendant-Forest Extension; `TwoCoreThreshold.lean`:
`exists_twoCore_peeling_list`, `bestOutRank_le_twoCoreDeg_add_one`, `exists_twoCore_extension`).**
1. There exists a duplicate-free list `L` enumerating `V \ twoCore G` in which every `L[i]` has at
   most `1` neighbor in `twoCore G ∪ {L[0], …, L[i − 1]}` (in particular, `twoCore G = ∅` implies
   `G` is `2`-colorable and `GraphBound G 1`).
2. For any profile `p` on `G` and any `u ∈ V`, let `bestOutRank G p u` be the minimum of
   `p.rank u c` over `c ∈ N_G(u) \ twoCore G` (or `p.rank u u` if none exists). Then
   `bestOutRank G p u ≤ twoCoreDeg G u + 1`.
3. For any acceptable matching `μS` supported inside `twoCore G`, there exists an acceptable
   matching `μ` on all of `G` such that:
   - every `u ∈ twoCore G` moved by `μS` keeps `μ(u) = μS(u)`;
   - every `u ∈ twoCore G` fixed by `μS` achieves `p.rank u (μ u) = bestOutRank G p u`;
   - every unmatched edge `{x, y}` with at least one endpoint outside `twoCore G` has
     `p.rank x (μ x) ≤ 2 ∨ p.rank y (μ y) ≤ 2` (so cannot `k`-block for any `k ≥ 2`).

*Proof.* (1) By strong induction on `|U|` (`U ⊆ V \ twoCore G`): if every `x ∈ U` had `≥ 2`
neighbors in `twoCore G ∪ U`, then `twoCore G ∪ U` would be a `2`-core subset, contradicting
maximality of `twoCore G`; pick `x ∈ U` with `≤ 1` neighbor in `twoCore G ∪ U`, peel `U \ {x}`
first, and append `x` last. (2) Every neighbor of `u` ranked strictly better than `bestOutRank G p u`
must belong to `twoCore G`, giving at most `twoCoreDeg G u` strictly better neighbors. (3) In Stage A,
each `u ∈ twoCore G` fixed by `μS` grabs its highest-ranked neighbor `c*(u) ∈ N_G(u) \ twoCore G`
(if any); these targets are pairwise distinct because every `w ∉ twoCore G` has `≤ 1` neighbor in
`twoCore G`. In Stage B, traverse `L` from `i = 0` to `|L| − 1`: if `x = L[i]` is still unmatched,
match `x` to its highest-ranked neighbor in `L.drop (i + 1)` (if any). Since `x` has `≤ 1` neighbor
in `twoCore G ∪ L.take i`, every unmatched `y ∈ L.drop (i + 1)` is free (its unique earlier
neighbor, if any, hasn't matched it), and `x` achieves rank `≤ 2`. For any unmatched edge `{x, y}`
touching `V \ twoCore G`, its later endpoint along `L` was not matched to its unique earlier
neighbor, hence reached Stage B free and obtained rank `≤ 2`. □

**Theorem 50.2 (Master `2`-Core Asymmetric Bipartite High-Degree Bound & Corollaries;
`TwoCoreThreshold.lean`: `graphBound_of_twoCore_highDeg_bipartite_asym`,
`graphThreshold_le_of_twoCore_highDeg_bipartite_asym`, `graphBound_of_twoCoreDeg_le`,
`graphThreshold_le_of_twoCoreDeg_le`, `graphThreshold_le_of_twoCore_maxDeg_bipartite`,
`graphBound_two_of_twoCoreDeg_le_three`, `graphThreshold_le_two_of_twoCoreDeg_le_three`,
`graphBound_two_of_isPseudoforest`, `graphThreshold_le_two_of_isPseudoforest`).**
Let `k ≥ 2`, and let `H_k = {v ∈ twoCore G : 2k ≤ twoCoreDeg G v}`. If `H_k` admits a `2`-coloring
`col : V → Bool` such that every `v ∈ H_k` with `col v = false` satisfies `twoCoreDeg G v ≤ 2k`
(with **no** bound on `twoCoreDeg` on `col = true` and **no** bound on `G.degree` anywhere), then
`GraphBound G k` (`K(G) ≤ k`). In particular:
1. **`Δ(twoCore G) ≤ d ⇒ K(G) ≤ d / 2 + 1`** for every `d ≥ 0` (generalizing Fanelli–Moscardelli's
   degree bound from `Δ(G)` to `Δ(twoCore G)`).
2. Every pseudoforest (`IsPseudoforest G`) and every graph with `Δ(twoCore G) ≤ 3` satisfies
   **`K(G) ≤ 2`**.

*Proof.* Partition `twoCore G` into `A = {v ∈ H_k : col v = true}`, `B = {v ∈ H_k : col v = false}`,
and `L = {v ∈ twoCore G : twoCoreDeg G v < 2k}`. Take a maximal mutual-top-`k` matching `μ₀` inside
`twoCore G` (ranks from `G`). On `U = twoCore G \ V(μ₀)`, form bipartite `B₁` keeping `A–B` edges
and `A–L` edges with `p.rank_L(A) ≤ k` that additionally satisfy `p.rank u v < bestOutRank G p u`
and `p.rank v u < bestOutRank G p v`; take a `1`-stable matching `ν₁` of `B₁` via Gale–Shapley.
Form bipartite `B₂` on `U \ V(ν₁)` keeping `B–L` edges with `p.rank_L(B) ≤ k` and both ranks
`< bestOutRank`; take a `1`-stable matching `ν₂` of `B₂`. Extend `μS = μ₀ ∪ ν₁ ∪ ν₂` to `μ` on `G`
via Lemma 50.1(3). By clause (3) and `k ≥ 2`, no edge touching `V \ twoCore G` can `k`-block `μ`.
Every `x ∈ twoCore G` with `μ₀(x) = x` satisfies `p.rank x (μ x) ≤ bestOutRank G p x`, so every
`k`-blocking edge `{u, v}` inside `twoCore G` satisfies `p.rank u v < bestOutRank G p u` and
`p.rank v u < bestOutRank G p v`; moreover, every `b ∈ B` matched in `ν₁` satisfies
`p.rank b (μ b) < bestOutRank G p b ≤ twoCoreDeg G b + 1 ≤ 2k + 1`, i.e., `p.rank b (μ b) ≤ 2k`,
and every `c ∈ L` fixed by `μS` satisfies `p.rank c (μ c) = bestOutRank G p c ≤ 2k`. Checking
`(A, B)`, `(A, L)`, `(B, L)`, and `(L, L)` contradicts either `1`-stability of `ν₁`/`ν₂` or
maximality of `μ₀`. Corollaries (1) and (2) follow immediately (using `twoCore G = ∅ ⇒ K(G) = 1`
when `d ≤ 1`). □

**Theorem 50.3 (Feedback Edge Number Bounds & Arbitrarily Large-`Δ` Sharpness;
`TwoCoreThreshold.lean`: `card_edgeFinset_add_one_le_of_isAcyclic`, `sum_twoCoreDeg_sub_two_le`,
`graphBound_one_of_feedbackEdgeLe_zero`, `graphThreshold_eq_one_of_feedbackEdgeLe_zero`,
`isPseudoforest_of_feedbackEdgeLe_one`, `graphBound_of_feedbackEdgeLe_odd`,
`graphThreshold_le_two_of_feedbackEdgeLe_three`, `graphThreshold_le_of_feedbackEdgeLe`,
`exists_pseudoforest_graphThreshold_eq_two`, `exists_connected_twoCoreDeg_le_graphThreshold_eq`,
`exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three`).**
1. Every finite acyclic graph on a nonempty vertex set `W` has `|E(T)| + 1 ≤ |W|` (proved directly
   from the peeling list of Lemma 50.1(1) by mapping each edge to its larger-index endpoint).
   Hence if `FeedbackEdgeLe G e` and `twoCore G ≠ ∅`, then
   `∑_{v ∈ twoCore G} (twoCoreDeg G v − 2) + 2 ≤ 2e`.
2. Consequently: `FeedbackEdgeLe G 0 ⇒ K(G) = 1`; `FeedbackEdgeLe G 1 ⇒ IsPseudoforest G`; and for
   every `k ≥ 2`, `FeedbackEdgeLe G (2k − 1) ⇒ K(G) ≤ k` (the high-degree set
   `H_k = {v ∈ twoCore G : 2k ≤ twoCoreDeg G v}` has size `≤ 2`, and if `|H_k| = 2`, both vertices
   have `twoCoreDeg = 2k`, so coloring one vertex `true` and the other `false` satisfies Theorem
   50.2). In particular, `FeedbackEdgeLe G 3 ⇒ K(G) ≤ 2` and
   `FeedbackEdgeLe G e ⇒ K(G) ≤ max(2, ⌊e / 2⌋ + 1)` for all `e : ℕ`.
3. **Sharpness at arbitrarily large `Δ(G)` (`attachLeaves`):** attaching `M` pendant leaves to a
   vertex `w₀` of any graph `H` preserves connectivity, satisfies `Δ ≥ M` and
   `twoCoreDeg ≤ Δ(H)`, and cannot decrease `K(H)` (rank the leaves after all `H`-neighbors at
   `w₀`). Applying `attachLeaves` to `K_3`, `TwoDeg.G (d / 2) false`, and `K_5` yields, for every
   `M : ℕ`, connected graphs with `∃ v, M ≤ G.degree v` witnessing:
   - `IsPseudoforest G ∧ FeedbackEdgeLe G 1 ∧ K(G) = 2` (exact `max = 2` for pseudoforests,
     `Δ(twoCore G) ≤ 3`, and `fen(G) ∈ {1, 2, 3}`);
   - `Δ(twoCore G) ≤ d ∧ K(G) = d / 2 + 1` for every `d ≥ 2` (exact sharpness of Theorem 50.2(1));
   - `FeedbackEdgeLe G 6 ∧ K(G) = 3`. □

## 49. Exact power-law exponent separation: edge count `Θ(m^{1/2})` vs. feedback edge number `Θ(e^{2/3})` (Theorem 51) **[LEAN + HAND]**

Theorem 50 established the linear feedback-edge bound `K(G) ≤ max(2, ⌊e / 2⌋ + 1)` and exact
thresholds for `e ≤ 3`. Because complete graphs `K_n` have `|E(K_n)| = n(n − 1)/2`,
`fen(K_n) = (n − 1)(n − 2)/2`, and `K(K_n) = ⌊(n − 1)/2⌋ = Θ(n)`, one might expect both edge
count `|E(G)| ≤ m` and feedback edge number `fen(G) ≤ e` to scale as `Θ(m^{1/2})` and
`Θ(e^{1/2})`. We prove that edge count indeed satisfies an exact `Θ(m^{1/2})` law, whereas
feedback edge number obeys a strictly larger exact power-law exponent **`Θ(e^{2/3})`** — refuting
every `O(e^{1/2})` bound for `fen(G)`. Structurally, pendant leaves cost `0` in `fen(G)` (while
costing `+1` each in `|E(G)|`) and can absorb `k` rank positions on every vertex of the shared core
cliques without creating any cycle.

**Theorem 51.1 (Master Degree-Exceedance Bound & Exact `Θ(m^{1/2})` Edge-Count Scaling;
`FeedbackEdgeThreshold.lean`: `graphBound_of_card_deg_gt`, `graphThreshold_le_of_card_deg_gt`,
`graphBound_of_card_edgeFinset_sq`, `two_mul_graphThreshold_sq_add_le_six_mul_edges`,
`graphThreshold_sq_lt_three_mul_edges`, `graphThreshold_eq_one_of_card_edgeFinset_le_two`,
`graphBound_two_of_card_edgeFinset_le_nine`, `graphThreshold_le_two_of_card_edgeFinset_le_nine`,
`exists_connected_card_edgeFinset_le_graphThreshold_ge`).**
1. *(Master Degree-Exceedance Bound.)* For any finite graph `G` and `k ≥ 1`, let
   `S = {v ∈ V(G) : k < G.degree v}`. If `3 · |S| ≤ 2k + 2`, then `GraphBound G k` (`K(G) ≤ k`).
2. *(Exact `Θ(m^{1/2})` scaling by edge count.)* If `k ≥ 1` and `6 · |E(G)| < (2k + 3)(k + 1)`,
   then `GraphBound G k`. Hence every finite graph `G` with `2 ≤ K(G)` satisfies
   `2 · K(G)^2 + K(G) ≤ 6 · |E(G)|` and `K(G)^2 < 3 · |E(G)|`. Conversely, for every `m ≥ 3`,
   there exists a connected finite graph `G` (`K_{2r+1}` for maximal `r ≥ 1` with `r(2r + 1) ≤ m`)
   with `|E(G)| ≤ m` and `m < 4 · K(G)^2`.
3. *(Exact low-edge jump points.)* `|E(G)| ≤ 2 ⇒ K(G) = 1` (sharp at `K_3`, `3` edges), and
   `|E(G)| ≤ 9 ⇒ K(G) ≤ 2` (sharp at `K_5`, `10` edges).

*Proof.*
(1) Given a profile `p` on `G`, let `μ₀` be a maximal matching among mutual-top-`k` edges inside
`S`, partitioning `S` into matched vertices `S₀` and unmatched vertices `S₁` (no mutual-top-`k`
edge inside `S₁`), with `2|S₀| + 3|S₁| ≤ 3|S| ≤ 2k + 2`. By induction on `|S₁|`, we construct an
injective assignment `f : S₁ → V \ S` with `G.Adj u (f u)` and `p.rank u (f u) ≤ k`: because `S₁`
contains no mutual-top-`k` edge, double-counting top-`k` arcs inside `S₁` shows some `u₀ ∈ S₁`
has at most `(|S₁| − 1)/2` top-`k` neighbors in `S₁`, and at most `|S₀|` in `S₀`; inductively match
`S₁ \ {u₀}` to `|S₁| − 1` distinct targets in `V \ S`, leaving at least
`k − ⌊(|S₁| − 1)/2⌋ − |S₀| − (|S₁| − 1) ≥ 1` unused top-`k` neighbor in `V \ S` for `u₀` (since
`2|S₀| + 3|S₁| ≤ 2k + 2`). Next take a maximal matching `μ₂` on `R = V \ (S ∪ im(f))`, and combine
`μ = μ₀ ∪ {(u, f(u)) : u ∈ S₁} ∪ μ₂`. Every `u ∈ S` has `p.rank u (μ u) ≤ k`; every matched
`w ∉ S` has `p.rank w (μ w) ≤ d_G(w) ≤ k`; and no two unmatched vertices `x, y ∈ R` are adjacent by
maximality of `μ₂`. Hence `μ` is `k`-stable.

(2) By `2|E(G)| = ∑_v d_G(v) ≥ (k + 1)|S|`, the bound `6|E(G)| < (2k + 3)(k + 1)` forces
`3|S| ≤ 2k + 2`, so (1) yields `GraphBound G k`. Taking `k = K(G) − 1 ≥ 1` gives
`2 K(G)^2 + K(G) ≤ 6|E(G)|` and `K(G)^2 < 3|E(G)|`. For `m ≥ 3`, take the maximal `r ≥ 1` with
`r(2r + 1) ≤ m`; then `K_{2r+1}` is connected, has `r(2r + 1) ≤ m` edges, satisfies
`m < (r + 1)(2r + 3)`, and has `K(K_{2r+1}) = r + 1` (`r ∈ {1, 2}`) or `r` (`r ≥ 3`,
`graphThreshold_top_eq`), yielding `m < 4 K(K_{2r+1})^2`.

(3) If `|E(G)| ≤ 2`, `G` is acyclic (`K(G) = 1` by Theorem 50). If `|E(G)| ≤ 9`, let
`C = twoCore G` and `H = {v ∈ C : 4 ≤ twoCoreDeg G v}`; then `∑_{v ∈ C} twoCoreDeg G v ≤ 2|E(G)| ≤ 18`
and every `v ∈ C` has `twoCoreDeg G v ≥ 2`. If `|H| ≤ 1`, or `|H| = 2` with non-adjacent vertices
or at least one vertex of `twoCoreDeg = 4`, Theorem 50.2 directly yields `GraphBound G 2`. If
`|H| = 2` with both vertices adjacent and of `twoCoreDeg ≥ 5`, then `|C| ≥ 6` and
`10 + 2(|C| − 2) ≤ 18` forces `|C| = 6`, all edges inside `C`, both vertices of `H` adjacent to all
of `C`, and every `v ∈ C \ H` having `twoCoreDeg = 2`; hence `H` is a vertex cover of size `2 ≤ 3`
and Theorem 5 (`VertexCover.lean`) gives `GraphBound G 2`. Finally, if `|H| ≥ 3`, then `|C| ≥ 5`
and `4|H| + 2(|C| − |H|) ≤ 18` (i.e., `|C| + |H| ≤ 9`) forces `|C| ∈ {5, 6}`. If `|C| = 6`, then
`|H| = 3` and `4 · 3 + 2 · 3 = 18 = 2|E(G)|`, so all edges lie inside `C`, every `v ∈ H` has
`twoCoreDeg G v = 4` (hence at least `4 − 2 = 2` neighbors in `C \ H`), and every `x ∈ C \ H` has
`twoCoreDeg G x = 2`; thus `H` sends at least `6 = ∑_{x ∈ C \ H} twoCoreDeg G x` edges to `C \ H`,
forcing `C \ H` to be independent. If `|C| = 5`, then every `v ∈ H` has `twoCoreDeg G v ≥ 4 = |C| − 1`
and is therefore adjacent to every other vertex of `C`; consequently every `x ∈ C \ H` has
`twoCoreDeg G x ≥ |H| ≥ 3`, upgrading the degree sum to `4|H| + 3(5 − |H|) = 15 + |H| ≤ 18`. This
forces `|H| = 3`, `∑_{v ∈ C} twoCoreDeg G v = 18 = 2|E(G)|` (all edges inside `C`), and
`twoCoreDeg G x = 3` for every `x ∈ C \ H` (all `3` neighbors in `H`), so again `C \ H` is
independent. In both cases `H` is a vertex cover of `G` of size `3`, and Theorem 5 gives
`GraphBound G 2`. □

**Theorem 51.2 (Polynomial `O(e^{2/3})` Feedback-Edge Upper Bound;
`FeedbackEdgeThreshold.lean`: `graphBound_of_feedbackEdgeLe_poly`,
`graphThreshold_le_of_feedbackEdgeLe_poly`, `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`).**
1. Let `k ≥ 3` and `FeedbackEdgeLe G e`. If `(4e + k − 3)^2 ≤ (4k + 1)(k − 1)^2`, then
   `GraphBound G k` (`K(G) ≤ k`).
2. For every `e ≥ 1` and every finite graph `G` with `FeedbackEdgeLe G e`,
   **`(K(G))^3 ≤ 8 · e^2`** (sharp with exact equality `2^3 = 8 = 8 · 1^2` at `K_3`).

*Proof.*
(1) Let `C = twoCore G`, `p` a profile on `G`, `B = {u ∈ C : k + 1 ≤ bestOutRank G p u}`, and
`E' = ∑_{w ∈ C \ B} (twoCoreDeg G w − 2)`. If `C = ∅`, `K(G) = 1 ≤ k` by Theorem 50. Otherwise
Theorem 50.3(1) gives `∑_{v ∈ C} (twoCoreDeg G v − 2) + 2 ≤ 2e`. Since every `u ∈ B` satisfies
`k ≤ twoCoreDeg G u` (via Lemma 50.1(2)) and has all `k` top-`k` neighbors inside `C`, setting
`x = |B| − 1` (assuming `|B| ≥ 2`; if `|B| ≤ 1`, choose `s = 1`) yields
`(x + 1)(k − 2) + E' + 2 ≤ 2e`. Under `(4e + k − 3)^2 ≤ (4k + 1)(k − 1)^2`, quadratic arithmetic
gives `3x + 1 ≤ k` and `4x E' ≤ (k − 1 − 3x)^2`, so `s := ⌊√(x E')⌋ + 1 ≥ 1` satisfies
`s + x(3 + ⌊E' / s⌋) ≤ k`.

Now by induction on `A ⊆ B` (`exists_indep_transversal_twoCore`), greedily construct an injective
assignment `f : B → C \ B` such that for every `u ∈ B`: `G.Adj u (f u)`, `p.rank u (f u) ≤ k`,
`twoCoreDeg G (f u) ≤ 2 + ⌊E' / s⌋`, and `im(f)` is an **independent set** in `G`. Indeed, at each
step `u₀ ∈ B`, its `k` top-`k` neighbors in `C` lose at most `|B| − 1` vertices in `B \ {u₀}`, at
most `s − 1` vertices in `C \ B` with `twoCoreDeg > 2 + ⌊E' / s⌋` (by Markov on `E'`), and for
each of the `≤ |B| − 1` previously chosen `f'(u)` at most `2 + ⌊E' / s⌋` vertices in
`{f'(u)} ∪ (N_C(f'(u)) \ B)` (since `u ∈ B` is already excluded from `N_C(f'(u)) \ B`); total
forbidden count `≤ (s − 1) + (|B| − 1)(3 + ⌊E' / s⌋) < k`, leaving a valid `w ∈ C \ B`.

Let `μS` match each `u ∈ B` with `f(u)` inside `C`, and extend `μS` to `μ` on all of `G` via the
universal `2`-core extension Lemma 50.1(3) (`exists_twoCore_extension`). No edge touching `V \ C`
can `k`-block `μ` since `k ≥ 3 ≥ 2`. Inside `C`: every `u ∈ B` gets rank `≤ k`; every
`v ∈ C \ (B ∪ im(f))` is fixed by `μS` and gets `bestOutRank G p v ≤ k`; and no edge lies inside
`im(f)` because `im(f)` is an independent set. Hence `μ` is `k`-stable.

(2) For `K(G) ≤ 2`, `(K(G))^3 ≤ 8 ≤ 8e^2`. For `K(G) = 3`, Theorem 50.3 (`FeedbackEdgeLe G 3 ⇒ K(G) ≤ 2`)
forces `e ≥ 4`, giving `27 ≤ 8 · 16`. For `K(G) ≥ 4`, set `k = K(G) − 1 ≥ 3`; `¬ GraphBound G k`
and Theorem 50.3 (`graphBound_of_feedbackEdgeLe_odd`) force `2k ≤ e`. When `k ≤ 12`,
`(k + 1)^3 ≤ 32 k^2 ≤ 8 e^2`; when `k ≥ 13`, part (1) forces `(4k + 1)(k − 1)^2 < (4e + k − 3)^2`,
which yields `(k + 1)^3 ≤ 8 e^2`. □

**Theorem 51.3 (Matching `Ω(e^{2/3})` Connected Family & Strict Exponent Separation from `|E(G)|`;
`FeedbackEdgeThreshold.lean`: `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`,
`exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq`,
`exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq`,
`exists_connected_feedbackEdgeLe_graphThreshold_cube_ge`,
`exists_connected_feedbackEdgeLe_super_sqrt`).**
1. *(Two-parameter connected family.)* For every `t ≥ 2` and `m ≥ 1`, let `G = FenSuper.G t m`
   consist of `t` vertex-disjoint triangles `T_i` (`i ∈ Fin t`), `t − 1` vertex-disjoint cliques
   `Q_q ≅ K_{2m}` (`q ∈ Fin (t − 1)`), all cross-edges between `⋃_i T_i` and `L = ⋃_q Q_q`, and
   `k = (t − 1)m + 1` private pendant leaves attached to every vertex `v ∈ L`. Then `G` is
   connected, satisfies
   `FeedbackEdgeLe G ((3t − 1)(2(t − 1)m) + (t − 1)m(2m − 1) + 1)`
   (deleting all `3t` triangle edges, all `(t − 1)m(2m − 1)` clique edges, and all
   `(3t − 1)(2(t − 1)m − 1)` cross-edges not incident to a fixed pair `(u₀, w₀) ∈ T_0 × Q_0`
   deletes at most `3t + (t − 1)m(2m − 1) + (3t − 1)(2(t − 1)m − 1) = (3t − 1)(2(t − 1)m) + (t − 1)m(2m − 1) + 1`
   edges and leaves a double-star spanning tree on the core plus all pendant leaves, certified
   acyclic by `isAcyclic_of_parent_depth`), and satisfies `K(G) ≥ (t − 1)m + 2`. Whenever
   `2m + 3t ≤ 2(t − 1)m + 3`, every vertex of `twoCore G` has `twoCoreDeg ≤ 2k`, so Theorem 50.2
   gives exact equality `K(G) = (t − 1)m + 2`.
2. *(Balanced cubic family.)* Setting `(t, m) = (s + 1, 3s)` (`s ≥ 2`) yields a connected graph `G`
   with `FeedbackEdgeLe G (36 s^3 + 9 s^2 + 1)` and exact threshold `K(G) = 3 s^2 + 2`
   (asymptotically `e^2 / K(G)^3 → 48`).
3. *(Universal `Ω(e^{2/3})` lower bound & refutation of `O(e^{1/2})`.)* For every `e ≥ 1`, there
   exists a connected finite graph `G` with `FeedbackEdgeLe G e` and **`e^2 ≤ 845 · (K(G))^3`**
   (using `K_3` for `1 ≤ e ≤ 45`, and `(t, m) = (s + 1, 3s)` for maximal `s ≥ 1` with
   `36 s^3 + 9 s^2 + 1 ≤ e` when `e ≥ 46`). In particular, for every constant `C : ℕ`, there exist
   `e ≥ 1` and a connected graph `G` with `FeedbackEdgeLe G e` and `C · e < (K(G))^2`.

*Proof of `K(FenSuper.G t m) ≥ k + 1`.* Construct the strict profile `FenSuper.profile`:
- Every triangle vertex `(i, c)` (degree `2k`, single at `2k + 1`) ranks `(i, c + 1)` at `1`, the
  first `k − 1` vertices of `L` at `2, …, k`, `(i, c + 2)` at `k + 1`, and the last `k − 1`
  vertices of `L` at `k + 2, …, 2k`.
- Every clique vertex `(q, r) ∈ Q_q` (degree `2m − 1 + k + 3t`) ranks the other `2m − 1` vertices
  of `Q_q` at `1, …, 2m − 1`, its `k` pendant leaves at `2m, …, 2m + k − 1`, and all `3t`
  triangle vertices at `2m + k, …, 2m + k + 3t − 1`.
- Every pendant leaf ranks its unique neighbor `(q, r)` at `1` and self at `2`.

Suppose `μ` is a `k`-stable matching on `G`. Within each clique `Q_q`, at most one vertex can be
matched to a triangle vertex: if two distinct vertices `(q, r₁), (q, r₂) ∈ Q_q` were both matched
to triangle vertices, both would sit at ranks `≥ 2m + k` while ranking each other `≤ 2m − 1`, so
`{(q, r₁), (q, r₂)}` would `k`-block `μ` (their `k` pendant leaves create the rank gap `≥ k`!).
Because there are only `t − 1` cliques `Q_q` and `t` triangles `T_i`, by pigeonhole some triangle
`T_{i₀}` has zero vertices matched into `L`. Thus `μ` restricts to an involution on the `3`-element
set `T_{i₀}`, which must fix some vertex `u = (i₀, c₀)` (rank `2k + 1`). Then `v = (i₀, c₀ + 2)` is
matched to either itself or `(i₀, c₀ + 1)` (in either case rank `≥ k + 1`), while `rank_u(v) = k + 1`
and `rank_v(u) = 1`; hence `{u, v}` `k`-blocks `μ`, contradiction. □

## 50. `2`-core two-high-degree bound, `fen(G) ≤ 3k − 3`, and exact small-`fen` thresholds for `0 ≤ e ≤ 6` (Theorem 52) **[LEAN + HAND]**

Theorem 50 proved `FeedbackEdgeLe G (2k − 1) ⇒ K(G) ≤ k` (`k ≥ 2`) and settled `max { K(G) : fen(G) ≤ e }`
for `e ∈ {0, 1, 2, 3}`, leaving `e ∈ {4, 5, 6}` open (with `K_5` giving `K(K_5) = 3` at `e = 6`).
Here we lift the two-high-degree bound (Theorem 8) to `twoCore G`, improve the linear feedback-edge
bound by a factor of `3 / 2` to `fen(G) ≤ 3k − 3 ⇒ K(G) ≤ k` (settling `e = 6`), and prove
`fen(G) ≤ 5 ⇒ K(G) ≤ 2` via an oriented ear decomposition of `D_2 = {w ∈ twoCore G : twoCoreDeg G w = 2}`
and an exact `5`-state finite automaton on arbitrary-length ears. Together with `K_5`
(`fen = 6, K = 3`), this settles the exact extremal function `max { K(G) : fen(G) ≤ e }` for all
`e ∈ {0, 1, 2, 3, 4, 5, 6}`: `1, 2, 2, 2, 2, 2, 3`.

**Theorem 52.1 (`2`-Core Two-High-Degree Bound; `SmallFeedbackEdge.lean`:
`graphBound_of_twoCore_two_high_degree`, `graphThreshold_le_of_twoCore_two_high_degree`).**
For every `k ≥ 2` and every finite simple graph `G`, if there exists `S ⊆ twoCore G` with
`|S| ≤ 2` such that every `v ∈ twoCore G \ S` satisfies `twoCoreDeg G v ≤ 2k − 1`, then
`GraphBound G k` (`K(G) ≤ k`), with **no restriction on `Δ(G)`** or on `twoCoreDeg G s` for
`s ∈ S`.

*Proof.* Given any strict profile `p` on `G`, define the abstract `2`-core cap
`cap(v) := bestOutRank G p v` (satisfying `cap(v) ≤ twoCoreDeg G v + 1 ≤ 2k` for every
`v ∈ twoCore G \ S` by Lemma 50.1(2)). We prove an abstract subset matching engine
(`exists_twoHighDeg_matching_on_subset`): for any `B ⊆ V`, `S ⊆ B` with `|S| ≤ 2`, `k ≥ 1`, and
any cap function `cap : V → ℕ` with `cap(v) ≤ 2k` on `W := B \ S`, there exists a matching `μS`
supported on `B` such that every matched `x ∈ B` satisfies `rank_x(μS(x)) < cap(x)` and no edge
inside `B` `k`-blocks `μS` with respect to `effRank(v) := if μS(v) = v then cap(v) else rank_v(μS(v))`:
1. First, `exists_max_good_in_cap` selects a maximal matching `μ₀` supported on `W = B \ S` whose
   every edge `{u, v}` satisfies `rank_u(v) ≤ k`, `rank_v(u) ≤ k`, `rank_u(v) < cap(u)`, and
   `rank_v(u) < cap(v)`. Set `U := {u ∈ W : μ₀(u) = u}`. For any extension `μ` of `μ₀` supported on
   `B` that agrees with `μ₀` on every `μ₀`-matched vertex and keeps `rank_z(μ(z)) < cap(z)` for
   every matched `z ∈ B`, no edge touching a `μ₀`-matched vertex `x` can `k`-block (since
   `effRank(x) = rank_x(μ₀(x)) ≤ k < rank_x(y) + k`), and no edge `{i, j}` with `i, j ∈ U` can
   `k`-block (since `effRank(i) ≤ cap(i) ≤ 2k` and `effRank(j) ≤ cap(j) ≤ 2k` would force
   `rank_i(j) ≤ k`, `rank_j(i) ≤ k`, `rank_i(j) < cap(i)`, and `rank_j(i) < cap(j)`, contradicting
   maximality of `μ₀`).
2. Now split on `|S| ∈ {0, 1, 2}`:
   - If `|S| = 0`, `μ₀` itself has no `k`-blocking edge inside `B`.
   - If `S = {a}`, `extend_one_cap` considers the eligible set
     `N := {u ∈ U : G.Adj a u ∧ rank_a(u) < cap(a) ∧ rank_u(a) < cap(u)}`: if `N = ∅` it keeps
     `μ₀`, and otherwise it adds `{a, w}` where `w ∈ N` minimizes `rank_a(w)`. In both cases
     `effRank(a) ≤ rank_a(u)` for every `u ∈ U` adjacent to `a` with `rank_u(a) < cap(u)`. Any
     `k`-blocking edge `{a, u}` (`u ∈ U`) satisfies `rank_u(a) + k ≤ effRank(u) ≤ cap(u)`, forcing
     `rank_u(a) < cap(u)` and hence `effRank(a) ≤ rank_a(u) < rank_a(u) + k`, a contradiction.
   - If `S = {a, b}`, `extend_two_bipartite_cap` first extends `μ₀` to `μ₁` by matching `{a, b}`
     into `U` via eligible edges (`rank_s(u) < cap(s)` and `rank_u(s) < cap(u)`) so that for every
     `s ∈ {a, b}` and `u ∈ U` with `G.Adj s u` and `rank_u(s) < cap(u)`, either
     `effRank_{μ₁}(s) ≤ rank_s(u)` or `effRank_{μ₁}(u) < rank_u(s)`. If `{a, b}` does not
     `k`-block `μ₁`, then `μ₁` works. Otherwise `rank_a(b) + k ≤ effRank_{μ₁}(a) ≤ cap(a)` and
     `rank_b(a) + k ≤ effRank_{μ₁}(b) ≤ cap(b)`, so `ν := μ₀ ∪ {{a, b}}` respects `cap`. If `ν` has
     no `k`-blocking edge in `{a, b} × U`, then `ν` works. Otherwise some `{x, w}` (`{x, y} = {a, b}`,
     `w ∈ U`) `k`-blocks `ν`, so `rank_x(w) + k ≤ rank_x(y)` and `rank_w(x) + k ≤ cap(w) ≤ 2k`,
     forcing `rank_w(x) ≤ k < cap(w)` and `rank_x(w) < rank_x(y) < effRank_{μ₁}(x)`. By the
     `1`-stability property of `μ₁`, `effRank_{μ₁}(w) < rank_w(x)`, which forces `μ₁(w) = y`
     (since `μ₁(x) = w` would contradict `rank_x(y) + k ≤ effRank_{μ₁}(x)`). Form `σ` by adding
     `{x, w}` to `μ₀` and applying `extend_one_cap` to `y` on `U \ {w}`: then `{x, y}` cannot
     `k`-block (since `rank_x(w) < rank_x(y)`), `{y, w}` cannot `k`-block (since `rank_w(x) ≤ k`),
     no `{y, u}` (`u ∈ U \ {w}`) can `k`-block by `extend_one_cap`, and any `{x, u}` (`u ∈ U \ {w}`)
     with `rank_x(u) + k ≤ rank_x(w)` and `rank_u(x) < cap(u)` would force
     `effRank_{μ₁}(u) < rank_u(x)` in `μ₁`, impossible because `μ₁(w) = y` already occupies `y` and
     `μ₁(x) = u` would contradict `rank_x(u) < rank_x(y) < effRank_{μ₁}(x)`.

Extending `μS` on `B = twoCore G` to a matching `μ` on all of `G` via Lemma 50.1(3)
(`exists_twoCore_extension`) preserves every edge of `μS`, assigns every `μS`-fixed core vertex
`v ∈ twoCore G` effective rank `bestOutRank G p v = cap(v)`, and ensures every edge touching
`V \ twoCore G` has an endpoint at rank `≤ 2` (so it cannot `k`-block since `k ≥ 2`). Hence `μ`
is `k`-stable. □

**Theorem 52.2 (Improved Linear Feedback-Edge Bound & Exact `fen(G) ≤ 6`;
`SmallFeedbackEdge.lean`: `graphBound_of_feedbackEdgeLe_three_mul`,
`graphThreshold_le_of_feedbackEdgeLe_div_three`,
`graphThreshold_le_three_of_feedbackEdgeLe_six`).**
1. For every `k ≥ 2`, `FeedbackEdgeLe G (3k − 3) ⇒ GraphBound G k`.
2. For every `e : ℕ`, `FeedbackEdgeLe G e ⇒ K(G) ≤ max(2, ⌈e / 3⌉ + 1)` (in Lean:
   `max 2 ((e + 2) / 3 + 1)`).
3. At `e = 6`: `FeedbackEdgeLe G 6 ⇒ K(G) ≤ 3`, which together with `K_5`
   (`exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three`, Theorem 50.3) settles exact
   `max { K(G) : fen(G) ≤ 6 } = 3`.

*Proof.* If `twoCore G = ∅`, then `K(G) = 1 ≤ k` by Theorem 50. Otherwise, Theorem 50.3(1)
(`sum_twoCoreDeg_sub_two_le`) yields `∑_{v ∈ twoCore G} (twoCoreDeg G v − 2) ≤ 2(3k − 3) − 2 =
6k − 8 < 3(2k − 2)`. Thus `High := {v ∈ twoCore G : twoCoreDeg G v ≥ 2k}` satisfies
`|High| · (2k − 2) < 3(2k − 2)`, forcing `|High| ≤ 2` since `k ≥ 2`. Applying Theorem 52.1 with
`S = High` proves `GraphBound G k`. Parts (2) and (3) follow immediately from `k = max(2, ⌈e / 3⌉ + 1)`
and `k = 3`. □

**Theorem 52.3 (Sharp `fen(G) ≤ 5 ⇒ K(G) ≤ 2` & Complete Exact `0 ≤ e ≤ 6` Table;
`SmallFeedbackEdge.lean`: `graphBound_two_of_feedbackEdgeLe_five`,
`graphThreshold_le_two_of_feedbackEdgeLe_five`).**
Every finite simple graph `G` with `FeedbackEdgeLe G 5` satisfies `GraphBound G 2` (`K(G) ≤ 2`).
Combined with Theorem 50.3 and Theorem 52.2(3), this settles the exact extremal function for all
`0 ≤ e ≤ 6`:

| `e` | `0` | `1` | `2` | `3` | `4` | `5` | `6` |
|---|---|---|---|---|---|---|---|
| `max { K(G) : fen(G) ≤ e }` | `1` | `2` | `2` | `2` | `2` | `2` | `3` |

*Proof.* Partition `twoCore G` into the branching set `B := {v ∈ twoCore G : twoCoreDeg G v ≥ 3}`
and the degree-`2` core set `D_2 := {w ∈ twoCore G : twoCoreDeg G w = 2}`. Decompose the
`B`-attached components of `D_2` into vertex-disjoint maximal paths (`Ear G`,
`exists_ear_decomposition`) whose endpoints `u, z` lie in `B` and whose internal vertices
`w_1, …, w_m` lie in `D_2`; any remaining `D_2`-vertices form isolated cycles of `twoCore G`
(`unearDegTwo`, solved independently by `exists_unearDegTwo_matching`).

1. **Arbitrary-length ear automaton (`ear_usable_or_rev_or_both`).** For any ear
   `e = (u, w_1, …, w_m, z)` with `u, z ∈ B` and `w_i ∈ D_2`, each internal vertex `w_i` has only
   two `twoCore`-neighbors (`w_{i-1}` and `w_{i+1}`), so the tuple of local rank relations among
   `(rank_{w_i}(w_{i-1}), rank_{w_i}(w_{i+1}), bestOutRank G p w_i)` falls into five local types
   (`earVTypeOf`). A `5`-state deterministic transition system (`earDP_fwd_or_rev_or_bad2`) tracks
   existence of internally `2`-stable ear matchings (`EarIntStable`) along the path. Exhaustive
   transition verification proves that every ear `e` satisfies at least one of three properties:
   - `EarUsableAtZ p e`: there exist internally `2`-stable matchings `μ₀` (supported on `e.verts`,
     leaving both `u, z` fixed and shielding `w_1` against `u`) and `μ₁` (matching `z` to `w_m`,
     leaving `u` fixed, and shielding `w_1` against `u`);
   - `EarUsableAtZ p e.reverse`: the symmetric property with `u` and `z` swapped; or
   - `EarBothUsable p e`: `m ≥ 2` and all four internally `2`-stable boundary configurations exist
     (`μ00` shielding both `w_1` against `u` and `w_m` against `z`; `μ01` matching `z` to `w_m`;
     `μ10` matching `u` to `w_1`; and when `u ≠ z`, `μ11` matching both `u` to `w_1` and `z` to
     `w_m`).

   Reversing any ear with `EarUsableAtZ p e.reverse` produces an oriented ear decomposition
   `D : OrientedEarDecomp G p` (`exists_oriented_ear_decomp`) where every `e ∈ D.oears` satisfies
   `EarUsableAtZ p e ∨ EarBothUsable p e`.

2. **Private-rank excess accounting & `fen(G) ≤ 5` dichotomy (`feedbackEdgeLe_five_dichotomy`).**
   For each `v ∈ B`, let `privEnds(v)` be the set of ear-ends attached to `v` that can absorb `v`
   without disturbing the opposite endpoint (`w_m` for every `e ∈ D.oears` with `e.z = v`, plus
   `w_1` for every dual-owned ear `e ∈ D.oears` with `e.u = v`, where
   `earDualOwned p e := ¬EarUsableAtZ p e ∧ e.u ≠ e.z`, i.e., non-loop `EarBothUsable` ears not
   already satisfying `EarUsableAtZ`), and set
   `privRank(v) := min(bestOutRank G p v, min_{s ∈ privEnds(v)} rank_v(s))`. Because all elements
   of `privEnds(v)` are distinct `twoCore`-neighbors of `v`, we have
   `privRank(v) + |privEnds(v)| ≤ twoCoreDeg G v + 1` (`privRank_add_privEnds_le`), and every ear
   contributes at least `1` to `∑_{v ∈ B} |privEnds(v)|` (`ears_le_sum_privEnds`).
   Set `H := {v ∈ B : 5 ≤ privRank(v)}` and `Q := B \ H`. By Theorem 50.3(1),
   `∑_{v ∈ B} (twoCoreDeg G v − 2) ≤ 2 · 5 − 2 = 8`. Every `h ∈ H` satisfies
   `twoCoreDeg G h ≥ 4 + |privEnds(h)|`, so `∑_{h ∈ H} (twoCoreDeg G h − 2) ≥ 2|H| + ∑_{h ∈ H} |privEnds(h)|`.
   - If `|H| ≤ 2`, `exists_kStable_of_two_high_privRank` applies
     `exists_twoHighDeg_matching_on_subset` on `B`, `S = H`, `cap = privRank`, `k = 2`,
     yielding a branch matching `μB` whose fixed vertices `z ∈ B` can each be greedily matched to
     their best ear in `privEnds(z)` (or left to `bestOutRank`). Stitching `μB` with the ear
     matchings (`EarUsableAtZ` / `EarBothUsable`) and `D_2`-cycles (`stitch_branch_matching_to_kStable`)
     and extending via `exists_twoCore_extension` yields a `2`-stable matching of `G`.
   - Otherwise `|H| ≥ 3`. Degree-excess accounting against `∑_{v ∈ B} (twoCoreDeg G v − 2) ≤ 8`
     plus double-counting `twoCore`-edges and ear half-edges forces the unique tight configuration
     `Subcase42Data p D`: `|H| = 3`, `|Q| = 2`, `H` is a triangle (`K_3`), `Q` is an independent
     set, every `h ∈ H` has `twoCoreDeg G h = 4`, `privEnds(h) = ∅`, and `bestOutRank G p h = 5`,
     every `q ∈ Q` has `twoCoreDeg G q = 3` and `bestOutRank G p q ≤ 4` (hence `privRank(q) ≤ 4`),
     and every ear `e ∈ D.oears` satisfies `e.u ∈ H ∧ e.z ∈ Q ∧ EarUsableAtZ p e`.

3. **Resolution of `Subcase42Data` (`Subcase42Data.exists_kStable`).** Write `H = {a, b, c}` and
   `Q = {x, y}`:
   - *Good `H`-pair lemma (`good_H_pair_wins`):* if any distinct `u, v ∈ H` satisfy
     `rank_u(v) ≤ 2 ∧ rank_v(u) ≤ 2`, matching `{u, v}` (together with `{w, q}` when the third
     vertex `w ∈ H \ {u, v}` `2`-blocks with some `q ∈ Q`) stitches directly to a `2`-stable
     matching.
   - *Branch 1 (`privRank x ≤ 2` and `privRank y ≤ 2`, `branch1_solve`):* both `x` and `y` are
     shielded at rank `≤ 2` when fixed in `B`, so every `2`-blocker of a single `H`-edge `{u, v}`
     must lie inside `H` (no edge to `Q` can `2`-block when `effRank(q) ≤ 2`). Testing the three
     single `H`-edges via `stitch_single_H` either succeeds directly or forces a directed `3`-cycle
     `u_0 → u_1 → u_2 → u_0` on `H` with `rank_{u_i}(u_{i+1}) ≤ 2` and `rank_{u_i}(u_{i-1}) ≥ 3`.
     Now let `w_min` minimize `rank_x` over all `twoCore`-neighbors of `x`:
     - If `w_min ∈ H` (say `w_min = u_2`), matching `{(u_0, u_1), (u_2, x)}` via
       `stitch_double_branch` is `2`-stable (`effRank(u_0) ≤ 2`, `effRank(y) ≤ 2`,
       `effRank(u_2) ≤ 4`, `rank_{u_2}(u_1) ≥ 3`, and `x` attains its minimum `twoCore`-rank).
     - Otherwise `w_min` is the tail of an ear `e_0 ∈ D.oears` from `e_0.u ∈ H` to `e_0.z = x`.
       Applying `exists_ear_match_u` to `e_0` yields an internally `2`-stable ear matching `μ_0`
       matching `e_0.u` to `e_0.head` (with a boolean `useZ` indicating whether `x` is also matched
       to `e_0.tail` or shielded). If `useZ = true`, or `bestOutRank G p x ≤ 2`, or another ear
       `e_1 ≠ e_0` ending at `x` satisfies `rank_x(e_1.tail) ≤ 2`, then `stitch_one_ear_override`
       overrides `e_0` with `μ_0` and matches `H \ {e_0.u}` along the directed cycle. Otherwise
       `bestOutRank G p x ≥ 3` and every ear `e_1 ≠ e_0` at `x` has tail rank `≥ 3`, so `x`'s
       rank-`1` `twoCore`-neighbor is `w_min` and its rank-`2` `twoCore`-neighbor `z_2` lies in
       `H`; matching `{(u, v), (z_2, x)}` along the directed cycle via `stitch_double_branch` is
       `2`-stable (since `rank_x(z_2) = 2 < rank_x(z) + 2` for every neighbor `z`).
   - *Branch 2 (`privRank q ≥ 3` and `privRank q' ≤ 2`, up to swapping `x, y`, `branch2_solve`):*
     uses zero ear overrides. Since `3 ≤ privRank q ≤ bestOutRank G p q`, `q` has a rank-`1`
     `twoCore`-neighbor `w_1`, which cannot be an ear tail of `q` (as any ear tail lies in
     `privEnds(q)` and would force `privRank q ≤ 1`); hence `w_1 ∈ H`. Writing `H = {u, v, w_1}`,
     if `{u, w_1}` or `{v, w_1}` is a good `H`-pair (both ranks `≤ 2`), then `good_H_pair_wins`
     finishes immediately; otherwise `{(u, v), (w_1, q)}` via `stitch_double_branch` has no
     `2`-blocking edge (`effRank(q) = 1`, `effRank(q') ≤ 2`, `effRank(u), effRank(v), effRank(w_1) ≤ 4`,
     and neither `{u, w_1}` nor `{v, w_1}` has both ranks `≤ 2`).
   - *Branch 3 (`privRank x ≥ 3` and `privRank y ≥ 3`, `branch3_solve`):* neither `x` nor `y` can
     have a `privEnds` neighbor at rank `≤ 2`, so both `x` and `y` have two distinct direct
     neighbors in `H` at ranks `1` and `2`. Hence there exist distinct `u, v ∈ H` with
     `rank_x(u) ≤ 2` and `rank_y(v) ≤ 2`. Trying `{(u, x), (v, y)}` leaves only edges inside `H`
     as potential `2`-blockers; any non-good blocker `{u, w}` (or `{v, w}`) satisfies
     `rank_u(w) ≤ 2, rank_w(u) = 3` and is resolved by `branch3_uw_vy` via `{(u, w), (v, y)}` and
     at most three `4`-vertex double-swap fallbacks (`{(w, x), (v, y)}`, `{(u, v), (w, x)}`,
     `{(u, w), (v, x)}`, or an all-`≤ 2` double swap via `stitch_four_le2`), using zero ear
     overrides.

Every branch yields a `2`-stable matching of `G`, completing the proof. □

## 51. Linear stability-threshold bounds via feedback vertex set and exact `fvs ≤ 1` threshold (Theorem 53) **[LEAN + HAND]**

Theorem 37 showed that `K(G)` is unbounded on `2`-degenerate, treewidth-`≤ 2` (series-parallel,
planar), `3`-colorable graphs and already attains the full degree threshold
`degreeThreshold Δ = ⌈(Δ + 1)/2⌉` inside that class. Strengthening the sparsity parameter one
notch from treewidth to **feedback vertex set number** `fvs(G)` — the minimum cardinality of a
vertex set `S ⊆ V(G)` such that `G − S` is acyclic (a forest) — restores a linear upper bound
with **no maximum-degree cap on `G`**, establishes the exact maximum threshold `3` for
`fvs(G) ≤ 1` (refuting Conjecture B that `fvs(G) ≤ 1` implies `K(G) ≤ 2`), and matches the
linear growth up to a constant factor via complete split graphs.

**Theorem 53 (feedback vertex set upper bound, exact `fvs ≤ 1` threshold, and linear lower bound) [LEAN + HAND].**
1. *(Forests / `fvs = 0`)* Every finite acyclic graph `G` is `2`-colorable and satisfies
   `K(G) = 1`.
2. *(Linear `fvs` upper bound, no degree cap)* For every finite simple graph `G` with a nonempty
   feedback vertex set `S` (`(G.induce {v | v ∉ S}).IsAcyclic`, `t = |S| ≥ 1`), every preference
   profile on `G` admits a `k`-stable matching for every `k ≥ max (2t + 1, 3t − 2)`; hence
   `K(G) ≤ max (2t + 1, 3t − 2)` with no maximum-degree hypothesis on `G` (giving `K(G) ≤ 3`
   for `t = 1`, `K(G) ≤ 5` for `t = 2`, `K(G) ≤ 7` for `t = 3`, and `K(G) ≤ 3t − 2` for `t ≥ 3`).
3. *(Exact `fvs ≤ 1` maximum threshold = `3`)* Every finite simple graph `G` with `fvs(G) ≤ 1`
   satisfies `K(G) ≤ 3`, and there exists a connected `21`-vertex graph `G_{21}` with a singleton
   feedback vertex set `S = {0}` (`G_{21} − {0}` is a forest of `3` trees) satisfying
   `K(G_{21}) = 3`. Consequently,
   `F(1) = max { K(G) : fvs(G) ≤ 1 } = 3`.
4. *(Linear `fvs` lower bound)* For every `t ≥ 3`, the complete split graph `S_{t + 1, t − 2}`
   has a feedback vertex set of exact size `t` (deleting `t` clique vertices leaves a star) and
   satisfies `K(S_{t + 1, t − 2}) ≥ ⌊(3t − 1) / 4⌋`.

*Proof.*
**(1)** Every nonempty finite subset `U` of an acyclic graph `G` induces a finite forest, so any
nontrivial connected component of `G[U]` is a finite tree and has a leaf (`exists_deg_le_one_of_isAcyclic`).
Inductively peeling a vertex of degree `≤ 1` yields a proper `2`-coloring of `G`
(`exists_two_coloring_of_isAcyclic`), and bipartite sufficiency (`Bipartite.lean`, `graphThreshold_eq_one_of_bipartite`) gives
`K(G) = 1`.

**(2)** Fix `S ⊆ V(G)` with `t = |S| ≥ 1`, `G[V \ S]` acyclic, `k ≥ max(2t + 1, 3t − 2)`, and a
strict profile `p` on `G`. To guarantee `k`-stability of an acceptable matching `μ`, it suffices
that every edge `{u, v}` of `G` satisfies `rank_u(μ(u)) ≤ k` or `rank_v(μ(v)) ≤ k` (since
`rank_u(v) ≥ 1`, `rank_u(v) + k ≥ k + 1 > rank_u(μ(u))`).

*Step 1 (Forest Independent Transversal Lemma and matching `S` into an independent set `W ⊆ V \ S`).*
First, in any finite acyclic graph `H`, if a finite family of `r` vertex lists `L_i ⊆ V(H)` each
satisfy `|L_i| ≥ 2r − 1`, then there exists an injective transversal `f` choosing `f(i) ∈ L_i`
whose image is an independent set in `H` (`exists_indep_transversal_of_isAcyclic`): by induction
on `r`, take a vertex `v` of degree `≤ 1` in `H[⋃_i L_i]`, pick an index `i_0` with `v ∈ L_{i_0}`,
assign `f(i_0) = v`, and delete `B = {v} ∪ (N_H(v) ∩ ⋃_i L_i)` (size `≤ 2`) from all remaining
lists `L_j`, leaving `|L_j \ B| ≥ 2(r − 1) − 1`.

Let `S_high = {s ∈ S : d_G(s) ≥ k}` and, for each `s ∈ S_high`, let `L(s) ⊆ V \ S` be the set of
neighbors of `s` outside `S` of rank `≤ k`. Because `s` has `k` neighbors of rank `≤ k` and at
most `t − 1` of them lie in `S \ {s}`, we have `|L(s)| ≥ k − (t − 1) ≥ (3t − 2) − t + 1 = 2t − 1 ≥ 2|S_high| − 1`.
Applying the lemma to `H = G[V \ S]` yields an independent set `W ⊆ V \ S` of size `|W| = |S_high| ≤ t`
and an acceptable matching `μ_S` matching each `s ∈ S_high` into `W` at rank `≤ k` and leaving
all vertices of `S \ S_high` unmatched (rank `d_G(s) + 1 ≤ k`). Every `s ∈ S` thus satisfies
`rank_s(μ_S(s)) ≤ k`, and no edge lies inside `W` (`exists_fvs_top_matching`).

*Step 2 (Rooted-tree matching recursion on each connected component of `F' = G[V \ (S ∪ W)]`).*
Because `F' = G[V \ (S ∪ W)]` embeds into the acyclic graph `H = G[V \ S]`, every connected
component `C` of `F'` is a finite tree. Moreover, each `w ∈ W` has at most one neighbor in `C`:
two distinct neighbors `x_1, x_2 ∈ C` of `w` would yield both a path in `F'` (avoiding `w`) and
the `2`-edge path `x_1 − w − x_2` in `H`, contradicting uniqueness of paths in `H`.

Let `R = {x ∈ C : ∃ w ∈ W, G.Adj x w}`. Root the tree `C` at a vertex `r_0 ∈ R` if `R ≠ ∅`,
and at an arbitrary vertex `r_0 ∈ C` otherwise. Using the unique path from `r_0` to each `x ∈ C`,
define depth, parent/child edges, and subtrees (`subtree(u)`). For every `u ∈ C`, let
`A_u = {w ∈ W : G.Adj u w}` and `B_u = {c ∈ children(u) : c ∈ R}`, and let `F_u` be the set of
forbidden neighbors of `u`: `S ∪ A_u ∪ parent(u) ∪ B_u`. Because each `w ∈ W` has at most one
neighbor in `C`, choosing one `W`-neighbor `w(c)` for each `c ∈ B_u` gives an injection
`A_u ⊔ B_u → W` whose image avoids `w_0` (a `W`-neighbor of `r_0`) whenever `u ≠ r_0` and
`R ≠ ∅`. Therefore:
- if `u = r_0`: `|parent(u)| = 0` and `|A_u| + |B_u| ≤ |W| ≤ t`, so `|F_u| ≤ 2t`;
- if `u ≠ r_0` and `R ≠ ∅`: `|parent(u)| ≤ 1` and `|A_u| + |B_u| ≤ |W| − 1 ≤ t − 1`, so
  `|F_u| ≤ t + (t − 1) + 1 = 2t`;
- if `u ≠ r_0` and `R = ∅`: `A_u = B_u = ∅` and `|parent(u)| ≤ 1 ≤ t`, so `|F_u| ≤ t + 1 ≤ 2t`.

By strong induction on `|subtree(u)|`, construct an acceptable matching `μ_u` supported on
`subtree(u)` such that `rank_u(μ_u(u)) ≤ k`, every `x ∈ subtree(u) ∩ R` has `rank_x(μ_u(x)) ≤ k`,
and every edge inside `subtree(u)` has an endpoint of rank `≤ k`:
- If `d_G(u) ≤ 2t`, leave `u` unmatched (`rank_u(u) = d_G(u) + 1 ≤ 2t + 1 ≤ k`) and take the
  disjoint union of the recursive matchings on `subtree(c)` for all `c ∈ children(u)`.
- If `d_G(u) ≥ 2t + 1`, among the `2t + 1` neighbors of `u` of rank `≤ 2t + 1`, at least one
  neighbor `c^*` lies outside `F_u` (since `|F_u| ≤ 2t`). Because `c^* ∉ S ∪ W`, `c^* ∈ C`;
  because `c^* ∉ parent(u)`, `c^* ∈ children(u)`; and because `c^* ∉ B_u`, `c^* ∉ R`. Match
  `(u, c^*)` (giving `rank_u(c^*) ≤ 2t + 1 ≤ k`) and combine with the recursive matchings on
  `subtree(c)` for all `c ∈ children(u) \ {c^*}` and `subtree(d)` for all `d ∈ children(c^*)`.
  Every edge incident to `u` is covered by `u`; every edge `{c^*, d}` (`d ∈ children(c^*)`) is
  covered by the root `d` of `subtree(d)`; `c^*` has no neighbor in `W` (`c^* ∉ R`); and all
  other edges and `R`-vertices lie inside the disjoint recursive subtrees.

Combining `μ_S` with the disjoint union of the component matchings `μ_C` over all connected
components `C` of `F'` covers every edge of `G`: edges touching `S` are covered by `S`, no edges
lie inside `W`, edges between `W` and `C` are covered by `R ⊆ C`, and edges inside `C` are covered
by `μ_C` (`graphBound_of_feedbackVertexSet`, `graphThreshold_le_of_feedbackVertexSet`).

**(3)** For `|S| = 0`, part (1) gives `K(G) = 1 ≤ 3`; for `|S| = 1`, part (2) gives
`K(G) ≤ max(3, 1) = 3` (`graphThreshold_le_three_of_feedbackVertexSet_le_one`).

For sharpness, let `G_{21}` (`fvs1Graph` on `Fin 21`) consist of a triangle `{0, 1, 2}` plus six
`3`-vertex gadgets `(a, b, c) ∈ {(3,4,5), (6,7,8), (9,10,11), (12,13,14), (15,16,17), (18,19,20)}`
with edges `{a, b}, {a, c}, {b, 0}` and `{a, x}` where `x = 0` for the first two, `x = 1` for the
middle two, and `x = 2` for the last two. Deleting `0` leaves a forest of `3` trees (every vertex
in `{1, …, 20}` has at most one smaller-indexed neighbor in `{1, …, 20}`, so `isAcyclic_of_oneDegenerate`
gives acyclicity of `G_{21} − {0}`), and `G_{21}` is connected (`fvs1Graph_connected`), so
`K(G_{21}) ≤ 3`.

Define the strict preference profile `fvs1Profile` by:
- `0`: `1, 3, 2, 6, 4, 7, 10, 13, 16, 19`;
- `1`: `2, 9, 0, 12`;
- `2`: `0, 15, 1, 18`;
- each gadget `(a, b, c)` attached to `x`: `a : b, c, x`, `b : a, 0`, `c : a`.

Suppose for contradiction that `μ` is a `2`-stable matching. In any gadget `(a, b, c)` attached
to `x`, matching `μ(x) = a` (giving `rank_a(x) = 3`) forces `μ(b) ≠ a`; if `b` were unmatched
(`rank_b(b) = 3`), then `(a, b)` would `2`-block (`1 + 2 ≤ 3` for both `a` and `b`), so `μ(b) = 0`,
i.e., `μ(0) = b`. Thus `μ(0) = 3 ⇒ μ(0) = 4` and `μ(0) = 6 ⇒ μ(0) = 7` (both impossible),
`μ(1) = 9 ⇒ μ(0) = 10`, `μ(1) = 12 ⇒ μ(0) = 13`, `μ(2) = 15 ⇒ μ(0) = 16`, and
`μ(2) = 18 ⇒ μ(0) = 19`.
- If `μ(0) = 1`, then `μ(1) = 0` (`rank_1(0) = 3`), ruling out `μ(2) ∈ {0, 1, 15, 18}`, so
  `μ(2) = 2` (`rank_2(2) = 5`) and `(1, 2)` `2`-blocks (`1 + 2 ≤ 3` and `3 + 2 ≤ 5`).
- If `μ(0) = 2`, then `μ(2) = 0` (`rank_0(2) = 3`), ruling out `μ(1) ∈ {0, 2, 9, 12}`, so
  `μ(1) = 1` (`rank_1(1) = 5`) and `(0, 1)` `2`-blocks (`1 + 2 ≤ 3` and `3 + 2 ≤ 5`).
- Otherwise `μ(0) ∉ {1, 2, 3, 6}`, so `rank_0(μ(0)) ≥ 5`. Since `rank_0(2) = 3`, non-blocking of
  `(0, 2)` forces `rank_2(μ(2)) ≤ 2`, hence `μ(2) = 15` and `μ(0) = 16` (`rank_0(16) = 9`). This
  rules out `μ(1) ∈ {0, 2, 9, 12}`, leaving `μ(1) = 1` (`rank_1(1) = 5`), whence `(0, 1)`
  `2`-blocks (`1 + 2 ≤ 9` and `3 + 2 ≤ 5`).

Thus `K(G_{21}) = 3` (`exists_feedbackVertexSet_one_graphThreshold_eq_three`).

**(4)** For `t ≥ 3`, take `G = completeSplit (t + 1) (t − 2)` and let `S` be the `t` clique
vertices other than `inl 0`. Deleting `S` leaves the star centered at `inl 0` with leaves
`inr j` (`j ∈ Fin (t − 2)`), which is acyclic by `isAcyclic_of_oneDegenerate`. Applying
Theorem 36(4) (`graphThreshold_completeSplit_ge_of_clique`) with clique size `t + 1 ≥ 4` and
independent-set size `t − 2 = (t + 1) − 3` yields `K(G) ≥ ⌊(3(t + 1) − 4) / 4⌋ = ⌊(3t − 1) / 4⌋`
(`exists_feedbackVertexSet_graphThreshold_ge`). □

Lean: `RoommatesGraph/FeedbackVertexSet.lean`
(`Roommates.graphThreshold_eq_one_of_isAcyclic`,
`Roommates.graphBound_of_feedbackVertexSet`,
`Roommates.graphThreshold_le_of_feedbackVertexSet`,
`Roommates.graphThreshold_le_three_of_feedbackVertexSet_le_one`,
`Roommates.exists_feedbackVertexSet_one_graphThreshold_eq_three`,
`Roommates.exists_feedbackVertexSet_graphThreshold_ge`).

## 52. Tighter feedback vertex set bounds, `F(2) ∈ {4, 5}`, and strict separation `V(t) < F(t)` (Theorem 54) **[LEAN + HAND]**

Theorem 53 placed the feedback vertex set extremal function `F(t) = max { K(G) : fvs(G) ≤ t }` in
`[⌊(3t − 1) / 4⌋, max(2t + 1, 3t − 2)]`, leaving an asymptotic slope interval `[3 / 4, 3]` and not
separating `F(t)` from the vertex-cover extremal function `V(t) = max { K(G) : τ(G) ≤ t } ∈ [⌊(3t − 1) / 4⌋, t − 2]`
beyond `t = 1`. Theorem 54 strengthens **both** sides simultaneously:
- on the upper side, an asymmetric forest independent transversal theorem combined with internal
  mutual-top-`k` matching and oriented out-degree sorting cuts the upper bound to
  `max(2t + 1, ⌊(5t − 3) / 2⌋)` (slope `3 → 5 / 2`, and `K(G) ≤ 2t + 1` for all `1 ≤ t ≤ 6`);
- on the lower side, an explicit connected gadget-triangle family `FvsLower.G t` proves
  `F(t) ≥ t + 2` for every `t ≥ 1` (slope `3 / 4 → 1`), narrowing `F(2)` to `{4, 5}` and
  strictly separating `F(t)` from `V(t)` at every `t ≥ 1` (`V(t) + 2 ≤ F(t)`, and
  `V(t) + 4 ≤ F(t)` for every `t ≥ 5`).

**Theorem 54 (asymmetric forest transversal, tighter `fvs` upper bound, connected `t + 2` lower bound, `F(2) ∈ {4, 5}`, and `V(t) < F(t)` separation) [LEAN + HAND].**
1. *(Asymmetric forest independent transversal)* Let `G` be a finite acyclic simple graph and let
   `L : Fin n → Finset V(G)` satisfy `|L_i| ≥ n + i` for every `i ∈ {0, …, n − 1}`. Then there
   exists an injective independent transversal `f : Fin n → V(G)` (`f(i) ∈ L_i`, `f` injective,
   and `¬ G.Adj (f i) (f j)` for all `i, j`).
2. *(Improved linear `fvs` upper bound, no degree cap)* For every finite simple graph `G` with a
   nonempty feedback vertex set `S` (`(G.induce {v | v ∉ S}).IsAcyclic`, `t = |S| ≥ 1`), every
   strict profile on `G` admits a `k`-stable matching for every
   `k ≥ max (2t + 1, ⌊(5t − 3) / 2⌋)`; hence
   `K(G) ≤ max (2t + 1, ⌊(5t − 3) / 2⌋)` with no maximum-degree cap on `G`. In particular, for
   every `1 ≤ t ≤ 6`, `fvs(G) ≤ t ⇒ K(G) ≤ 2t + 1`.
3. *(Connected linear `fvs` lower bound `F(t) ≥ t + 2`)* For every `t ≥ 1`, the explicit connected
   `3t(2t^2 + 4t + 1)`-vertex graph `FvsLower.G t` has a `t`-vertex feedback vertex set
   `FvsLower.S t` (in fact `fvs(G t) = t`, as `G t` contains `t` vertex-disjoint triangles) and
   satisfies `¬ GraphBound (FvsLower.G t) (t + 1)`, hence `K(FvsLower.G t) ≥ t + 2` (recovering
   exact `K(FvsLower.G 1) = 3` on `21` vertices).
4. *(Narrowed `F(2) ∈ {4, 5}`)* At `t = 2`, `FvsLower.G 2` is a connected `102`-vertex graph with
   `fvs = 2` and `4 ≤ K(FvsLower.G 2) ≤ 5`, proving `F(2) ∈ {4, 5}`.
5. *(Universal strict separation `V(t) < F(t)`)* For every `t ≥ 1` and every finite simple graph
   `G` with a vertex cover `C` of size `|C| ≤ t`, `K(G) + 2 ≤ K(FvsLower.G t)`; moreover, for
   every `t ≥ 5`, `K(G) + 4 ≤ K(FvsLower.G t)`.

*Proof.*
**(1)** By induction on `n` (`exists_indep_transversal_of_isAcyclic_asym`). The case `n = 0` is
vacuous. For `n + 1`, set `U = ⋃_{i=0}^{n} L_i`. Since `|L_0| ≥ n + 1 ≥ 1`, `U` is nonempty and
`G[U]` is acyclic, so there exists `v ∈ U` with `|N_G(v) ∩ U| ≤ 1` (`exists_deg_le_one_of_isAcyclic`).
Let `B = {v} ∪ (N_G(v) ∩ U)`, so `|B| ≤ 2`. Let `i_0` be the **minimum** index `i ∈ {0, …, n}`
such that `v ∈ L_i`. Define `n` reduced lists `L'_j` (`j ∈ {0, …, n − 1}`) by deleting `i_0` and
removing `B`:
- for `j < i_0`, `L'_j = L_j \ B`: by minimality of `i_0`, `v ∉ L_j`, so
  `L_j ∩ B ⊆ N_G(v) ∩ U` has size `≤ 1`, giving `|L'_j| ≥ (n + 1 + j) − 1 = n + j`;
- for `j ≥ i_0`, `L'_j = L_{j + 1} \ B`: since `|B| ≤ 2`,
  `|L'_j| ≥ (n + 1 + (j + 1)) − 2 = n + j`.
By the induction hypothesis, `L'` has an injective independent transversal `f'` inside `U \ B`.
Since `f'(j) ∉ B = {v} ∪ (N_G(v) ∩ U)`, every `f'(j)` is distinct from and non-adjacent to `v`.
Setting `f(i_0) = v` and `f(k) = f'(j)` on the remaining indices yields an injective independent
transversal of `L`.

**(2)** Fix a nonempty feedback vertex set `S` (`t = |S| ≥ 1`), `k ≥ max(2t + 1, ⌊(5t − 3) / 2⌋)`,
and a strict profile `p` on `G`. Take a maximal matching `μ_int` of the mutual-top-`k` subgraph
inside `S` (edges `{u, v} ⊆ S` with `G.Adj u v`, `rank_u(v) ≤ k`, and `rank_v(u) ≤ k`). Let
`M_S ⊆ S` be its `2m` matched vertices (`0 ≤ 2m ≤ t`) and `R = S \ M_S` the remaining `r = t − 2m`
vertices of `S`. By maximality of `μ_int`, no edge inside `R` is mutual-top-`k`, so the directed
relation `A(u, v) :⇔ G.Adj u v ∧ rank_u(v) ≤ k` on `R` is irreflexive and asymmetric. Let
`R_high = {u ∈ R : d_G(u) ≥ k}` have size `n ≤ r`. By maximality of `μ_int`, no `u ∈ R_high` has a
top-`k` arc to any `v ∈ R \ R_high` (since `d_G(v) < k` forces `rank_v(u) ≤ d_G(v) ≤ k − 1 < k`,
which would make `{u, v}` a mutual-top-`k` edge in `R`). Thus for every `u ∈ R_high`, the set of
top-`k` out-neighbors of `u` inside `R` coincides with its top-`k` out-neighbors inside `R_high`,
of cardinality `d(u) = |{v ∈ R_high : A(u, v)}|`.

Applying `exists_sorted_oriented_outdeg_bound` directly to `R_high` sorts `R_high` in
non-increasing order of `d(u)` as `e_0, …, e_{n − 1}` (`d(e_0) ≥ … ≥ d(e_{n − 1})`). For any
`i < n`, let `P = {e_0, …, e_i}` (`|P| = i + 1`). Because `A` is asymmetric and irreflexive:
- every unordered pair inside `P` contributes at most `1` arc inside `P`, giving at most
  `i(i + 1) / 2` arcs within `P`;
- every `u ∈ P` has at most `|R_high \ P| = n − (i + 1)` arcs into `R_high \ P`, giving at most
  `(i + 1)(n − i − 1)` arcs leaving `P`.
Since `d(e_i) ≤ d(u)` for all `u ∈ P`,
`(i + 1) d(e_i) ≤ ∑_{u ∈ P} d(u) ≤ i(i + 1) / 2 + (i + 1)(n − i − 1)`.
Doubling and dividing by `i + 1` gives `2 d(e_i) + i + 2 ≤ 2n ≤ 2r`
(`exists_sorted_oriented_outdeg_bound`).

For each `i < n`, let `L(i) ⊆ V \ S` be the neighbors of `e_i` outside `S` of rank `≤ k`. Because
`e_i ∈ R_high` has `k` neighbors of rank `≤ k`, at most `2m` lie in `M_S`, none lie in
`R \ R_high`, and exactly `d(e_i)` lie in `R_high`, we have `|L(i)| ≥ k − 2m − d(e_i)`. Using
`n ≤ r`, `i ≤ n − 1 ≤ r − 1`, `2 d(e_i) ≤ 2n − i − 2 ≤ 2r − i − 2`, and `r + 2m = t`,
`2(n + i) + 4m + 2 d(e_i) ≤ 2r + 2i + 4m + (2r − i − 2) = 4r + 4m + i − 2 ≤ 5r + 4m − 3 = 5t − 6m − 3 ≤ 5t − 3`.
Because the left-hand side is even, it is at most `2 ⌊(5t − 3) / 2⌋ ≤ 2k`, so
`n + i ≤ k − 2m − d(e_i) ≤ |L(i)|` for every `i < n`.

Applying part (1) to the acyclic graph `G[V \ S]` and `L : Fin n → Finset (V \ S)` produces an
independent set `W ⊆ V \ S` of size `|W| = n ≤ r ≤ t` and an acceptable matching `μ_R` matching
every `u ∈ R_high` into `W` at rank `≤ k`. Combining `μ_int` (on `M_S`) with `μ_R` (between
`R_high` and `W`) leaves every `s ∈ S` with `rank_s(μ_S(s)) ≤ k` (vertices in `R \ R_high` have
`d_G(s) + 1 ≤ k`), with `W` independent in `G[V \ S]` and `|W| ≤ |S|`. Extending `μ_S` to each
connected component of `G[V \ (S ∪ W)]` by the exact Step 2 rooted-tree recursion of Theorem 53
(which requires only `|W| ≤ |S|`, `1 ≤ |S|`, `W` independent in `G[V \ S]`, and `2|S| + 1 ≤ k`)
yields a `k`-stable matching of `G` (`graphBound_of_feedbackVertexSet_tight`,
`graphThreshold_le_of_feedbackVertexSet_tight`). For `1 ≤ t ≤ 6`, `⌊(5t − 3) / 2⌋ ≤ 2t + 1`, so
`K(G) ≤ 2t + 1` (`graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`).

**(3)** For `t ≥ 1`, define `FvsLower.G t` on vertex set `V t` consisting of:
- `t` disjoint triangles `core r c` (`r ∈ Fin t, c ∈ Fin 3`), with `S t = {core r 0 : r ∈ Fin t}`
  (`|S t| = t`);
- for each `(r, c) ∈ Fin t × Fin 3` and each `j ∈ Fin (2t)`, a `(t + 2)`-vertex gadget consisting
  of `gadA r c j` (adjacent to `core r c`), `gadB r c j` (adjacent to `gadA r c j` and to all
  `t` vertices `core s 0 ∈ S t`), and `t` pendant leaves `gadL r c j l` (`l ∈ Fin t`, adjacent
  only to `gadA r c j`).

Then `|V t| = 3t + 3t · 2t · (t + 2) = 3t(2t^2 + 4t + 1)` (`FvsLower.card_V`: `21` for `t = 1`,
`102` for `t = 2`). Every vertex reaches `core 0 0` via a `gadB` vertex (`FvsLower.connected_G`),
and ordering `V t \ S t` as `core r 1 < core r 2 < gadA < gadB < gadL` gives each vertex at most
one smaller neighbor in `V t \ S t`, so `G t − S t` is acyclic (`FvsLower.isAcyclic_induce_compl_S`).

Define the strict preference profile `FvsLower.profile ht` as follows (with `next3 : 0 → 1 → 2 → 0`
and `prev3 : 0 → 2 → 1 → 0`):
- each `core r c` ranks `core r (next3 c)` at `1`; `gadA r c 0, …, gadA r c (t − 1)` at `2, …, t + 1`;
  `core r (prev3 c)` at `t + 2`; `gadA r c t, …, gadA r c (2t − 1)` at `t + 3, …, 2t + 2`; and
  (when `c = 0`) all `6t^2` vertices `gadB r' c' j'` strictly after rank `2t + 2`
  (`2t + 3, …, 6t^2 + 2t + 2`);
- each `gadA r c j` ranks `gadB r c j` at `1`, `gadL r c j 0, …, gadL r c j (t − 1)` at
  `2, …, t + 1`, and `core r c` at `t + 2`;
- each `gadB r c j` ranks `gadA r c j` at `1` and `core 0 0, …, core (t − 1) 0` at `2, …, t + 1`
  (being single has rank `t + 2`);
- each `gadL r c j l` ranks its unique neighbor `gadA r c j` at `1`.

Suppose for contradiction that `μ` is a `(t + 1)`-stable matching of `FvsLower.G t`. Set
`Q = {r' ∈ Fin t : ∃ r c j, μ(core r' 0) = gadB r c j}` and
`Acore = {(r, c, j) : μ(gadA r c j) = core r c}`.
- *Step 1 (`|Acore| ≤ |Q|`).* Whenever `(r, c, j) ∈ Acore`, we have `rank_{gadA}(core r c) = t + 2`
  and `μ(gadB r c j) ≠ gadA r c j`. Since `rank_{gadA}(gadB) = rank_{gadB}(gadA) = 1` and
  `1 + (t + 1) = t + 2`, non-`(t + 1)`-blocking of `(gadA r c j, gadB r c j)` forces
  `rank_{gadB}(μ(gadB r c j)) < t + 2`. Thus `gadB r c j` cannot be unmatched (rank `t + 2`), so
  `μ(gadB r c j) = core r' 0` for a unique `r' ∈ Q`. Because `μ` is an involution, `(r, c, j) ↦ r'`
  is injective from `Acore` into `Q`, giving `|Acore| ≤ |Q|`.
- *Step 2 (`2 |Q| ≤ |Acore|`).* Take any `r' ∈ Q`, so `μ(core r' 0) = gadB ...` has rank
  `≥ 2t + 3` for `core r' 0`. Since `rank_{core r' 0}(core r' 2) = t + 2` and
  `(t + 2) + (t + 1) = 2t + 3`, non-`(t + 1)`-blocking of `(core r' 0, core r' 2)` forces
  `rank_{core r' 2}(μ(core r' 2)) < t + 2`. Because `core r' 0` is already matched to a `gadB`
  vertex and `rank_{core r' 2}(core r' 1) = t + 2`, `core r' 2` cannot match `core r' 0`,
  `core r' 1`, or itself (rank `2t + 3`), so `μ(core r' 2) = gadA r' 2 j_2` for some `j_2`.
  Then `core r' 1` cannot match `core r' 0` or `core r' 2`, and cannot remain unmatched (rank
  `2t + 3`, since `(core r' 0, core r' 1)` would `(t + 1)`-block via `1 + (t + 1) ≤ 2t + 3` and
  `(t + 2) + (t + 1) = 2t + 3`), so `μ(core r' 1) = gadA r' 1 j_1` for some `j_1`. Thus every
  `r' ∈ Q` contributes two distinct triples `(r', 1, j_1), (r', 2, j_2) ∈ Acore`, giving
  `2 |Q| ≤ |Acore|`.
- *Step 3 (Pure-triangle contradiction).* From `2 |Q| ≤ |Acore| ≤ |Q|` we get `Q = ∅` and
  `Acore = ∅`. Hence `μ` matches no vertex of triangle `r_0 = 0` to any `gadA` or `gadB`, so `μ`
  restricts to a matching on `{core 0 0, core 0 1, core 0 2}`. Any matching on `3` vertices leaves
  some `core 0 c` unmatched (rank `≥ 2t + 3`). Then `core 0 (prev3 c)` ranks `core 0 c` at `1`
  and its partner (itself or `core 0 (next3 c)`) at `≥ t + 2`, while `core 0 c` ranks
  `core 0 (prev3 c)` at `t + 2`. Thus `(core 0 c, core 0 (prev3 c))` `(t + 1)`-blocks `μ`,
  contradiction (`FvsLower.not_graphBound`, `FvsLower.graphThreshold_ge`,
  `exists_connected_feedbackVertexSet_graphThreshold_ge_add_two`). At `t = 1`, Theorem 53(3) gives
  `K(FvsLower.G 1) ≤ 3`, hence `K(FvsLower.G 1) = 3` (`FvsLower.graphThreshold_one`).

**(4)** Transporting `FvsLower.G 2` to `Fin 102` via `Fintype.equivFin` gives a connected
`102`-vertex graph with a `2`-vertex feedback vertex set `S'` (`fvs = 2` since `K ≥ 4 > 3 = F(1)`),
`4 ≤ K(G')` by part (3), and `K(G') ≤ 5` by part (2)
(`exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five`).

**(5)** For any graph `G` with a vertex cover `C` of size `|C| ≤ t`: for `t ≥ 1`, Theorem 34
(`graphThreshold_le_of_vertexCover_le`) gives `K(G) ≤ t`, while part (3) gives
`t + 2 ≤ K(FvsLower.G t)`, so `K(G) + 2 ≤ K(FvsLower.G t)`
(`graphThreshold_vertexCover_add_two_le_fvsLower`). For `t ≥ 5`, Theorem 44
(`graphThreshold_le_vertexCover_sub_two` for `|C| ≥ 5`, and `graphThreshold_le_three_of_vertexCover_le_five`
for `|C| ≤ 5`) gives `K(G) ≤ t − 2`, hence `K(G) + 4 ≤ K(FvsLower.G t)`
(`graphThreshold_vertexCover_add_four_le_fvsLower`). □

Lean: `RoommatesGraph/FeedbackVertexTight.lean`
(`Roommates.exists_indep_transversal_of_isAcyclic_asym`,
`Roommates.graphBound_of_feedbackVertexSet_tight`,
`Roommates.graphThreshold_le_of_feedbackVertexSet_tight`,
`Roommates.graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`,
`Roommates.FvsLower.isAcyclic_induce_compl_S`,
`Roommates.FvsLower.connected_G`,
`Roommates.FvsLower.not_graphBound`,
`Roommates.FvsLower.graphThreshold_ge`,
`Roommates.FvsLower.graphThreshold_one`,
`Roommates.exists_connected_feedbackVertexSet_graphThreshold_ge_add_two`,
`Roommates.exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five`,
`Roommates.graphThreshold_vertexCover_add_two_le_fvsLower`,
`Roommates.graphThreshold_vertexCover_add_four_le_fvsLower`).

## 53. Exact threshold-1 characterization, edge-bipartization, odd-cycle transversal, unique-odd-cycle, and block-threshold dichotomy (Theorem 55) [LEAN + HAND]

Theorems 53–54 show that bounding the **feedback vertex set number** `fvs(G)` (minimum vertices
whose removal destroys *all* cycles) bounds `K(G)` linearly with no cap on `Δ(G)` or `|V(G)|`.
Theorem 47 shows that bounding the maximum degree or order of every `2`-connected block also caps
`K(G)`. Two natural questions arise immediately:

1. Does bounding the **odd-cycle transversal number** `oct(G)` (minimum vertices whose removal
   destroys only *odd* cycles, leaving a bipartite graph) or even the stronger **edge-bipartization
   number** (Harary frustration index) `eb(G)` (minimum edges whose removal leaves a bipartite
   graph) bound `K(G)`?
2. Does bounding the stability threshold `K(B)` of every `2`-connected block `B` of `G`
   (`BlockThresholdLe G b`, meaning `K(G[S]) ≤ b` for every `2`-connected induced subgraph `G[S]`)
   bound `K(G)`?

Theorem 55 settles both questions with an exact, sharp phase transition between `0` and `1` (for
`eb` and `oct`) and between `1` and `2` (for `BlockThresholdLe`), while also formalizing both
directions of the classical `K(G) = 1 ↔ G is bipartite` characterization (Gale–Shapley 1962;
Abeledo–Isaak 1991).

### 53.1. Definitions and base-case equivalences

For a finite simple graph `G = (V, E)`:
- `EdgeBipartizationLe G r` (`eb(G) ≤ r`): there exists a set `E' ⊆ E` of at most `r` edges and a
  map `col : V → Bool` such that every edge `uv ∈ E \ E'` satisfies `col u ≠ col v`.
- `OddCycleTransversalLe G r` (`oct(G) ≤ r`): there exists a set `S ⊆ V` of at most `r` vertices
  and a map `col : V → Bool` such that every edge `uv ∈ E` with `u, v ∉ S` satisfies `col u ≠ col v`.
- `BlockThresholdLe G b`: every `2`-connected induced subgraph `G[S]` (in the sense of
  `IsTwoConnected (G.induce S)`, i.e. `|S| ≥ 3` and deleting any single vertex leaves a connected
  graph) satisfies `K(G[S]) ≤ b`.

**Theorem 55 (Part 1: induced-subgraph monotonicity and exact `K(G) = 1` equivalences).**
1. *(Induced-subgraph monotonicity.)* For every vertex subset `S ⊆ V`, `K(G[S]) ≤ K(G)`
   (`GraphBound.induce`, `graphThreshold_induce_le`).
2. *(Classical `K(G) = 1` characterization, both directions.)* The following are equivalent:
   `K(G) = 1` `↔` `G` is bipartite (`∃ col : V → Bool`, proper `2`-coloring) `↔` `G.Colorable 2`
   `↔` every simple cycle of `G` has even length (`exists_bipartite_of_no_odd_cycle`,
   `odd_cycle_induce_isTwoConnected_and_ge_two`, `graphThreshold_eq_one_iff_bipartite`,
   `graphThreshold_eq_one_iff_colorable_two`, `graphThreshold_eq_one_iff_no_odd_cycle`).
3. *(Zero-parameter equivalences.)* Always `oct(G) ≤ eb(G)` (`oddCycleTransversalLe_of_edgeBipartizationLe`),
   and
   `eb(G) = 0  ↔  oct(G) = 0  ↔  BlockThresholdLe G 1  ↔  K(G) = 1`
   (`edgeBipartizationLe_zero_iff_graphThreshold_eq_one`,
   `oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`,
   `blockThresholdLe_one_iff_graphThreshold_eq_one`).

*Proof.*
1. Any strict profile `p_S` on `G[S]` extends to a strict profile `p` on `G` by ranking all
   neighbors in `S` in their `p_S`-order strictly before neighbors outside `S` (and ranking
   `S`-neighbors arbitrarily at the top of vertices outside `S`). Restricting a `k`-stable matching
   `μ` of `(G, p)` to `S` (unmatching any `u ∈ S` whose `μ`-partner lies outside `S`) yields a
   `k`-stable matching on `G[S]`, since every `u ∈ S` matched outside `S` has `rank_p(u, μ u) > d_{G[S]}(u) = rank_{p_S}(u, u) − 1`, so unmatching `u` does not worsen its rank relative to `p_S` (`GraphBound.induce`, `graphThreshold_induce_le`).
2. `G` bipartite `⇒ K(G) = 1` is `Bipartite.lean` (`graphThreshold_eq_one_of_bipartite`). Conversely,
   if `G` has a simple odd cycle `p` of length `2s + 1 ≥ 3`, then its vertex set `S = V(p)` induces a
   `2`-connected subgraph `G[S]` (`odd_cycle_induce_isTwoConnected_and_ge_two`) containing a spanning
   odd cycle; placing the cyclic-preference profile on the cycle edges at ranks `1, 2` and all chords
   after rank `2` yields a profile on `G[S]` with no `1`-stable matching, so `K(G[S]) ≥ 2` and hence
   `K(G) ≥ 2` by Part 1. Finally, if `G` has no simple odd cycle, then every closed walk has even
   length (by strong induction on walk length: a shortest odd closed walk must be a simple cycle),
   so fixing a root in each connected component and coloring each vertex by the parity of walk
   lengths from its root yields a proper `2`-coloring (`exists_bipartite_of_no_odd_cycle`).
3. Picking one endpoint per deleted edge converts `EdgeBipartizationLe G r` into
   `OddCycleTransversalLe G r`. At `r = 0`, both coincide with `2`-colorability and hence `K(G) = 1`.
   If `K(G) = 1`, then `K(G[S]) ≤ 1` for every `S` by Part 1, giving `BlockThresholdLe G 1`.
   Conversely, if `G` had a simple odd cycle `p`, then `S = V(p)` would be a `2`-connected induced
   subgraph with `K(G[S]) ≥ 2`, contradicting `BlockThresholdLe G 1`. □

### 53.2. Sharp phase transition at `eb = 1`, `oct = 1`, unique odd cycle `C_{2s+1}`, and `BlockThresholdLe G 2`

**Theorem 55 (Part 2: explicit connected odd- and even-order extremal families).**
1. *(Odd-order family `EdgeBip.G k s`.)* For every `k ≥ 1` and `s ≥ 1`, there exists a finite
   connected graph `G = EdgeBip.G k s` on `(2s + 1)(6k^2 − 8k + 3)` vertices satisfying:
   - `Δ(G) ≤ 2k` (`EdgeBip.G_degree_le`),
   - `EdgeBipartizationLe G 1` and `OddCycleTransversalLe G 1` (`EdgeBip.G_edgeBipartizationLe_one`,
     `EdgeBip.G_oddCycleTransversalLe_one`),
   - `BlockThresholdLe G 2` (`EdgeBip.G_blockThresholdLe_two`),
   - a **unique simple odd cycle** of length `2s + 1` (every simple odd cycle of `G` has the exact
     same `(2s + 1)`-element vertex set and length `2s + 1`, `EdgeBip.G_unique_odd_cycle`), and
   - exact stability threshold **`K(G) = k + 1`** (`EdgeBip.G_not_graphBound`, `EdgeBip.G_threshold_eq`,
     `exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq`).
2. *(Full degree-threshold attainment.)* For every `Δ : ℕ` and every `s ≥ 1`, there exists a finite
   connected graph `G` with `Δ(G) ≤ Δ`, `EdgeBipartizationLe G 1`, `OddCycleTransversalLe G 1`,
   `BlockThresholdLe G 2`, and `K(G) = degreeThreshold Δ = ⌊(Δ + 2) / 2⌋`
   (`exists_edgeBipartization_one_attains_degreeThreshold`).
3. *(Even-order family `EdgeBipEven.G k s`.)* For every `k ≥ 2` and `s ≥ 1`, there exists a finite
   connected **even-order** graph `G = EdgeBipEven.G k s` on `(2s + 1)(6k^2 − 8k + 3) + 1` vertices
   satisfying `Δ(G) ≤ 2k`, `EdgeBipartizationLe G 1`, `OddCycleTransversalLe G 1`,
   `BlockThresholdLe G 2`, a unique simple odd cycle of length `2s + 1`, and **`K(G) = k + 1`**
   (`EdgeBipEven.*`, `exists_connected_even_edgeBipartization_one_blockThreshold_two_eq`). The
   hypothesis `k ≥ 2` is sharp because every connected even-order graph with `Δ ≤ 2` is a path or
   even cycle and hence bipartite with `K(G) = 1`.

*Proof.*
**Construction (`EdgeBip.G k s`).** Start with a core odd cycle `C_{2s+1}` on vertices
`core(c)` (`c ∈ ℤ/(2s + 1)ℤ`). To each core vertex `core(c)`, attach `2k − 2` disjoint bipartite
gadgets indexed by `j ∈ {0, …, 2k − 3}`. Each gadget `(c, j)` has `3k − 1` vertices:
- one `root(c, j)`, joined to `core(c)` by a single bridge edge;
- `k` vertices `left(c, j, i)` (`0 ≤ i < k`) and `k − 1` vertices `right(c, j, r)` (`0 ≤ r < k − 1`),
  such that `{root(c, j)} ∪ {right(c, j, r)}` (`k` vertices) and `{left(c, j, i)}` (`k` vertices)
  induce a complete bipartite graph `K_{k, k}`;
- `k − 1` pendant leaves `leaf(c, j, l)` (`0 ≤ l < k − 1`) adjacent only to `root(c, j)`.

Total vertices: `(2s + 1) · (1 + (2k − 2)(3k − 1)) = (2s + 1)(6k^2 − 8k + 3)`, which is odd.
Clearly `G` is connected (`EdgeBip.G_connected`). Degrees are `d(core) = 2 + (2k − 2) = 2k`,
`d(root) = k + (k − 1) + 1 = 2k`, `d(left) = 1 + (k − 1) = k`, `d(right) = k`, `d(leaf) = 1`,
so `Δ(G) ≤ 2k` (`EdgeBip.G_degree_le`), giving `K(G) ≤ k + 1` by Theorem 1.

**Bipartization, unique odd cycle, and block threshold.** Color `core(c)` by parity `c.val % 2 = 1`,
and color every gadget `(c, j)` properly with `root(c, j)` and `right(c, j, r)` opposite to
`core(c)`, and `left(c, j, i)` and `leaf(c, j, l)` matching `core(c)`. Every edge of `G` except the
single core edge `e* = {core(0), core(2s)}` joins opposite colors. Deleting `e*` leaves a bipartite
graph, so `EdgeBipartizationLe G 1` and `OddCycleTransversalLe G 1`.

Moreover, every edge between `core(c)` and `root(c, j)` is a bridge separating gadget `(c, j)` from
the rest of `G`. Therefore:
- No simple cycle can use a bridge edge, so every simple cycle lies either entirely inside the core
  `C_{2s+1}` or entirely inside a single bipartite gadget `(c, j)` (which contains no odd cycle).
  Hence every simple odd cycle of `G` has vertex set `{core(c) : c ∈ ℤ/(2s + 1)ℤ}` and length
  `2s + 1` (`EdgeBip.G_unique_odd_cycle`).
- Likewise, no `2`-connected induced subgraph `G[S]` can contain vertices on both sides of any
  bridge. Thus either `S ⊆ {core(c)}` (so `G[S]` is a subgraph of `C_{2s+1}`, hence `K(G[S]) ≤ 2`
  since `Δ(G[S]) ≤ 2`) or `S` lies inside a single bipartite gadget (hence `G[S]` is bipartite and
  `K(G[S]) = 1 ≤ 2`). Therefore `BlockThresholdLe G 2` (`EdgeBip.G_blockThresholdLe_two`).

**Lower bound `K(G) ≥ k + 1` (`EdgeBip.G_not_graphBound`).** Define the strict preference profile
`EdgeBip.profile k s`:
- `core(c)`: `core(c + 1)` at rank `1`; `root(c, 0), …, root(c, k − 2)` at ranks `2, …, k`;
  `core(c − 1)` at rank `k + 1`; `root(c, k − 1), …, root(c, 2k − 3)` at ranks `k + 2, …, 2k`;
  self at `2k + 1`.
- `root(c, j)`: `left(c, j, 0), …, left(c, j, k − 1)` at ranks `1, …, k`;
  `leaf(c, j, 0), …, leaf(c, j, k − 2)` at ranks `k + 1, …, 2k − 1`; `core(c)` at rank `2k`;
  self at `2k + 1`.
- `left(c, j, i)`: `root(c, j)` at rank `1`; `right(c, j, 0), …, right(c, j, k − 2)` at ranks
  `2, …, k`; self at `k + 1`.
- `right(c, j, r)`: `left(c, j, 0), …, left(c, j, k − 1)` at ranks `1, …, k`; self at `k + 1`.
- `leaf(c, j, l)`: `root(c, j)` at rank `1`; self at `2`.

Suppose for contradiction that `μ` is a `k`-stable matching on `(G, p)`:
1. *No bridge edge is matched.* Suppose `μ(root(c, j)) = core(c)`. Then none of the `k` vertices
   `left(c, j, i)` is matched to `root(c, j)`, so every matched `left(c, j, i)` must be paired with
   one of the `k − 1` vertices `right(c, j, r)`. By the pigeonhole principle, some `left(c, j, i_0)`
   is unmatched (`rank = k + 1`). Then `{root(c, j), left(c, j, i_0)}` `k`-blocks `μ`:
   `rank_{root}(left i_0) + k ≤ k + k = 2k = rank_{root}(core c)` and
   `rank_{left i_0}(root) + k = 1 + k = rank_{left i_0}(left i_0)`. Contradiction.
2. *Core odd-cycle contradiction.* By Step 1, `μ` maps the `(2s + 1)`-element core set `{core(c)}`
   into itself as an involution. Because `2s + 1` is odd, some `core(c_0)` is fixed (unmatched,
   `rank = 2k + 1`). Then `{core(c_0), core(c_0 − 1)}` `k`-blocks `μ`:
   - For `core(c_0)`: `rank(core(c_0 − 1)) + k = (k + 1) + k = 2k + 1 = rank(self)`.
   - For `core(c_0 − 1)`: `rank(core(c_0)) = 1`, while `μ(core(c_0 − 1)) = core(c')` for some
     `c' ≠ c_0` (as `core(c_0)` is unmatched), so either `c' = c_0 − 2` (rank `k + 1`) or
     `c' = c_0 − 1` (rank `2k + 1`); in both cases `1 + k ≤ rank(μ(core(c_0 − 1)))`.
   Contradiction. Thus `¬ GraphBound G k`, and combined with `K(G) ≤ k + 1` we get `K(G) = k + 1`.

**Degree-threshold attainment & even-order variant.** For `Δ ≤ 1`, the single-vertex graph `K_1`
has `K = 1 = degreeThreshold Δ`; for `Δ ≥ 2`, taking `k = ⌊Δ / 2⌋ ≥ 1` gives `EdgeBip.G k s` with
`Δ(G) ≤ 2k ≤ Δ` and `K(G) = k + 1 = ⌊(Δ + 2) / 2⌋ = degreeThreshold Δ`. For `k ≥ 2`, attaching one
pendant leaf `none` to `anchor = right(0, 0, 0)` (which had degree `k`, so now has degree
`k + 1 ≤ 2k`) yields the connected even-order graph `EdgeBipEven.G k s`. Since `anchor — none` is a
bridge leaf edge, `eb = 1`, `oct = 1`, `BlockThresholdLe G 2`, and the unique odd cycle are all
preserved, while `K(EdgeBipEven.G k s) ≥ K(EdgeBip.G k s) = k + 1` follows immediately from
induced-subgraph monotonicity (`graphThreshold_induce_le`)! □

Lean: `RoommatesGraph/EdgeBipartization.lean`
(`Roommates.GraphBound.induce`, `Roommates.graphThreshold_induce_le`,
`Roommates.exists_bipartite_of_no_odd_cycle`, `Roommates.odd_cycle_induce_isTwoConnected_and_ge_two`,
`Roommates.graphThreshold_eq_one_iff_bipartite`, `Roommates.graphThreshold_eq_one_iff_colorable_two`,
`Roommates.graphThreshold_eq_one_iff_no_odd_cycle`,
`Roommates.oddCycleTransversalLe_of_edgeBipartizationLe`,
`Roommates.edgeBipartizationLe_zero_iff_graphThreshold_eq_one`,
`Roommates.oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`,
`Roommates.blockThresholdLe_one_iff_graphThreshold_eq_one`,
`Roommates.EdgeBip.G_connected`, `Roommates.EdgeBip.G_degree_le`,
`Roommates.EdgeBip.G_edgeBipartizationLe_one`, `Roommates.EdgeBip.G_oddCycleTransversalLe_one`,
`Roommates.EdgeBip.G_unique_odd_cycle`, `Roommates.EdgeBip.G_blockThresholdLe_two`,
`Roommates.EdgeBip.G_not_graphBound`, `Roommates.EdgeBip.G_threshold_eq`,
`Roommates.EdgeBipEven.G_card_even`, `Roommates.EdgeBipEven.G_connected`,
`Roommates.EdgeBipEven.G_degree_le`, `Roommates.EdgeBipEven.G_edgeBipartizationLe_one`,
`Roommates.EdgeBipEven.G_oddCycleTransversalLe_one`, `Roommates.EdgeBipEven.G_unique_odd_cycle`,
`Roommates.EdgeBipEven.G_blockThresholdLe_two`, `Roommates.EdgeBipEven.G_threshold_eq`,
`Roommates.exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq`,
`Roommates.exists_edgeBipartization_one_attains_degreeThreshold`,
`Roommates.exists_connected_even_edgeBipartization_one_blockThreshold_two_eq`).

## 54. Sharp two-tier degree-exceedance bounds, exact `K(G)^2 ≤ |E(G)|` edge-count law, and connected shared-blocker extremals (Theorem 56) [LEAN + HAND]

Theorem 51 (`FeedbackEdgeThreshold.lean`) established the first degree-exceedance and edge-count
stability bounds without any maximum-degree cap:
`3 · |{v : k < d_G(v)}| ≤ 2k + 2 ⇒ K(G) ≤ k`, `K(G)^2 < 3 |E(G)|`, and `|E(G)| ≤ m` admitting
connected graphs with `m < 4 K(G)^2`, placing the asymptotic constant
`lim sup_{m → ∞} max { K(G) : |E(G)| ≤ m } / √m` in `[1 / 2, √3]`.

Two natural questions arise immediately:

1. **Degree-exceedance threshold `D(k) := min { |{v : k < d_G(v)}| : K(G) > k }`.** Can the
   upper slope `2 / 3` from Theorem 51a be raised (and separated across the two critical degree
   tiers `d > k` vs. `d ≥ 2k`), and can an explicit connected family beat the trivial complete
   graph `K_{2k+3}` (which has `2k + 3` vertices of degree `2k + 2`)?
2. **Exact edge-count constant.** Can the upper bound `K(G)^2 < 3 |E(G)|` be improved to
   `K(G)^2 ≤ |E(G)|` (a `3×` reduction in the required edge count, corresponding to `|E(G)| ≤ 15 ⇒ K(G) ≤ 3`),
   and how tightly can we bracket `max { K(G) : |E(G)| ≤ m } / √m`?

Theorem 56 resolves both questions sharply, with **no cap on `Δ(G)` or `|V(G)|`**.

**Theorem 56 (Part 1: Master Local & Global Two-Tier Degree-Exceedance Bounds and `D(2) ≥ 4`).**
Let `G` be a finite simple graph on `V`, let `k ≥ 1`, and define the two degree tiers
`S := {v ∈ V : k < d_G(v)}` and `H := {v ∈ V : 2k ≤ d_G(v)} ⊆ S`.

1. **Master Local Bound (`graphBound_of_highDeg_degInGt_add_card`,
   `graphThreshold_le_of_highDeg_degInGt_add_card`):** If every `u ∈ H` satisfies
   `|N_G(u) ∩ S| + |H| ≤ 2k`, then `GraphBound G k` (hence `K(G) ≤ k`), with no restriction on
   `|S|` outside the neighbourhoods of `H`.
2. **Global Two-Tier Bound (`graphBound_of_card_deg_gt_add_highDeg`,
   `graphThreshold_le_of_card_deg_gt_add_highDeg`):** If `|S| + |H| ≤ 2k + 1`, then
   `GraphBound G k` (hence `K(G) ≤ k`).
3. **Pure `|S|` Bound (`graphBound_of_card_deg_gt_le`, `graphThreshold_le_of_card_deg_gt_le`):**
   If `|S| ≤ k`, then `GraphBound G k` (hence `K(G) ≤ k`), raising Theorem 51a's asymptotic
   constant by `1.5×` (from `2/3` to `1`, strictly improving Theorem 51a for every `k ≥ 3`, while
   the separate `k = 2` theorem below raises `2` to `3`) and proving `D(k) ≥ k + 1` for all `k ≥ 1`.
4. **Small-`k` Exact/Sharp Values (`graphThreshold_eq_one_of_card_deg_gt_one_le_two`,
   `graphBound_two_of_card_deg_gt_two_le_three`, `graphThreshold_le_two_of_card_deg_gt_two_le_three`):**
   - If `|{v : 1 < d_G(v)}| ≤ 2`, then `K(G) = 1` (sharp at `K_3`, so `D(1) = 3`).
   - If `|{v : 2 < d_G(v)}| ≤ 3`, then `GraphBound G 2` (`K(G) ≤ 2`), narrowing `D(2)` from
     `[3, 5]` to **`{4, 5}`** (upper bound `5` attained by `K_5` and `DegExc.G 2`).

*Proof of Part 1.*

- *Local Bound (1).* Fix any strict preference profile `p` on `G`. Build a matching in three
  stages:
  1. Take a maximal mutual-top-`k` matching `ν_1` inside `G[S]` (every matched pair `{a, b} ⊆ S`
     satisfies `rank_a(b) ≤ k` and `rank_b(a) ≤ k`). Let `H_1 := {u ∈ H : ν_1(u) = u}`.
  2. Restrict `p` to the bipartite subgraph between `H_1` and `O := V \ S` (disjoint because
     `H_1 ⊆ H ⊆ S`), and take an `H_1`-proposing `1`-stable Gale–Shapley matching `μ_B` between
     `H_1` and `O`. For every `u ∈ H_1` and every `x ∈ N_G(u) ∩ O` strictly preferred by `u` over
     `μ_B(u)` (in `G`), stability of `μ_B` ensures `x` is matched by `μ_B` to some
     `μ_B(x) ∈ H_1 \ {u}` that `x` prefers to `u`. Since `μ_B` is injective, at most `|H_1| − 1`
     neighbours of `u` in `O` can rank above `μ_B(u)`. Counting `u`'s strictly preferred
     neighbours inside `S` (at most `|N_G(u) ∩ S|`) and inside `O` (at most `|H_1| − 1`) yields
     `rank_u(μ_B(u)) ≤ |N_G(u) ∩ S| + (|H_1| − 1) + 1 = |N_G(u) ∩ S| + |H_1| ≤ |N_G(u) ∩ S| + |H| ≤ 2k`.
  3. Let `R := {v ∈ V : ν_1(v) = v ∧ μ_B(v) = v ∧ d_G(v) < 2k}` be the remaining vertices of
     degree `< 2k` (note `H_1` is disjoint from `R`, while vertices in `S \ H` fixed by `ν_1`
     and vertices in `O` fixed by `μ_B` belong to `R`). Take a maximal mutual-top-`k` matching
     `ν_2` inside `G[R]`, and form the disjoint union `μ := ν_1 ∪ μ_B ∪ ν_2`.

  We verify that `μ` is `k`-stable. Suppose `{a, b} ∈ E(G)` `k`-blocks `μ`. Every vertex moved
  by `ν_1` or `ν_2` has partner rank `≤ k`, and every vertex in `O` moved by `μ_B` has degree
  `≤ k`, so in all those cases its partner rank is `≤ k` and it cannot improve by `k` (since
  every neighbour has rank `≥ 1`). Thus both `a` and `b` are fixed by `ν_1` and `ν_2`, and
  neither is a moved vertex of `O`.
  - If `a ∈ H_1`: since `rank_a(μ(a)) = rank_a(μ_B(a)) ≤ 2k`, improving by `k` forces
    `rank_a(b) ≤ k`. If `b ∈ S`, then `b` is fixed by `ν_1` and either `b ∈ H_1` (giving
    `rank_b(a) ≤ k` similarly) or `b ∈ S \ H` (so `d_G(b) ≤ 2k − 1`, hence `rank_b(μ(b)) ≤ 2k`
    and `rank_b(a) ≤ k`); either way `{a, b}` is a mutual-top-`k` edge inside `S` fixed by
    `ν_1`, contradicting maximality of `ν_1`. If `b ∈ O`, then `b` is fixed by `μ_B` while
    `rank_a(b) < rank_a(μ_B(a))`, contradicting `1`-stability of `μ_B`.
  - By symmetry `b ∉ H_1`. Hence both `a` and `b` lie in `R` and are fixed by `ν_2`, with
    degrees `≤ 2k − 1`, so `rank_a(μ(a)), rank_b(μ(b)) ≤ 2k` forces `rank_a(b) ≤ k` and
    `rank_b(a) ≤ k`, contradicting maximality of `ν_2`. Thus `μ` is `k`-stable.

- *Global Two-Tier (2) and Pure `|S|` (3).* Since `G` is loopless, every `u ∈ H ⊆ S` has
  `|N_G(u) ∩ S| ≤ |S| − 1`, so `|S| + |H| ≤ 2k + 1` implies `|N_G(u) ∩ S| + |H| ≤ 2k`. Since
  `H ⊆ S`, `|S| ≤ k` implies `|S| + |H| ≤ 2|S| ≤ 2k < 2k + 1`.

- *`D(1) = 3` and `D(2) ≥ 4` (4).* For `k = 1`, `|{v : 1 < d_G(v)}| ≤ 2` says `|{v : 2 ≤ d_G(v)}| ≤ 2`,
  so Theorem 8 (`graphBound_of_two_high_degree`) gives `K(G) = 1`.
  For `k = 2` with `|S| ≤ 3` (`S = {v : d_G(v) ≥ 3}`, `H = {v : d_G(v) ≥ 4} ⊆ S`): if `|H| ≤ 2`,
  Theorem 8 immediately gives `GraphBound G 2`. Otherwise `|H| = |S| = 3`, so `H = S` and every
  `x ∉ S` has `d_G(x) ≤ 2`. Run Stages 1–2 (`ν_1` on `S`, Gale–Shapley `μ_B` between `H_1` and
  `O = V \ S`). If every `u ∈ H_1` already satisfies `rank_u(μ_B(u)) ≤ 4`, Stage 3 (`ν_2` on
  `R`) produces a `2`-stable matching directly. Otherwise some `u ∈ H_1` has
  `rank_u(μ_B(u)) ≥ 5`. By the Stage-2 bound `rank_u(μ_B(u)) ≤ |N_G(u) ∩ S| + |H_1| ≤ 2 + 3 = 5`,
  equality holds everywhere: `H_1 = S = {u, v, w}`, `ν_1 = id` (no mutual-top-`2` edge inside
  `S`), `rank_u(μ_B(u)) = 5`, and `u` has exactly `4` strictly preferred neighbours: both `v, w`
  in `S` and both `μ_B(v), μ_B(w)` in `O`. Because `μ_B(v) ∈ O` has degree `≤ 2` and is already
  adjacent to the two distinct vertices `u` and `v`, `μ_B(v)` cannot be adjacent to `w`;
  symmetrically, `μ_B(w)` cannot be adjacent to `v`. Therefore, in the Stage-2 rank count for `v`
  (resp. `w`), at most one vertex of `O` (`μ_B(u)`) can rank above `μ_B(v)` (resp. `μ_B(w)`),
  forcing `rank_v(μ_B(v)) ≤ 2 + 1 + 1 = 4` and `rank_w(μ_B(w)) ≤ 4`!
  Now split into two cases:
  - *Swap case:* some `y ∈ {v, w}` satisfies `G.Adj u y`, `rank_u(y) = 3`, and `rank_y(u) ≤ 2`.
    Let `z` be the remaining vertex of `{v, w} \ {y}`. Match `u` with `y`, run `1`-stable
    Gale–Shapley `μ_B'` between `{z}` and `O` (giving `z` its best neighbour in `O`, so
    `rank_z(μ_B'(z)) ≤ |N_G(z) ∩ S| + 1 ≤ 3`), and extend on the residual `O`-vertices by a
    maximal mutual-top-`2` matching `ν_2'`. Why can `{u, q}` with `q ∈ O` fixed by `μ_B'` and
    `ν_2'` not `2`-block? Because `rank_u(y) = 3` forces `rank_u(q) = 1 < 5 = rank_u(μ_B(u))`,
    so `q` was matched by `μ_B` to some `s ∈ S \ {u}` preferring `s` over `u` (`rank_q(s) < rank_q(u)`),
    which with `d_G(q) ≤ 2` forces `rank_q(u) = 2`, so `q` cannot gain `2` even when single
    (`rank_q(q) = d_G(q) + 1 ≤ 3 < 2 + 2`). Neither can `{u, z}` `2`-block (since
    `rank_u(z) + 2 ≤ 3` and `rank_z(u) + 2 ≤ 3` would give a mutual-top-`2` edge in `S`,
    impossible). Every other edge is blocked by `rank_y(u) ≤ 2`, `μ_B'`-stability, `d_G(O) ≤ 2`,
    or maximality of `ν_2'`.
  - *No-swap case:* neither `y ∈ {v, w}` has `(rank_u(y), rank_y(u)) = (3, ≤ 2)`. Then the
    original matching `μ = μ_B ∪ ν_2` (with `ν_2` maximal mutual-top-`2` on `O \ dom(μ_B)`) is
    *already* `2`-stable: the only vertex with partner rank `> 4` is `u` (`rank_u(μ_B(u)) = 5`),
    so a blocking edge `{u, y}` with `y ∈ {v, w}` would need `rank_u(y) ≤ 3` and
    `rank_y(u) ≤ rank_y(μ_B(y)) − 2 ≤ 2`, forcing either a forbidden mutual-top-`2` edge
    (`rank_u(y) ≤ 2`) or the excluded `(3, ≤ 2)` configuration!

**Theorem 56 (Part 2: Exact `K(G)^2 ≤ |E(G)|` Edge-Count Law and `[1/√2, 1]` Asymptotic Constant).**
Let `G` be a finite simple graph on `V`.

1. **Quadratic Edge-Count Bound (`graphBound_of_card_edgeFinset_lt_sq`,
   `graphThreshold_le_of_card_edgeFinset_lt_sq`):** For every `k ≥ 2`, if `|E(G)| < (k + 1)^2`,
   then `GraphBound G k` (`K(G) ≤ k`). In particular, `|E(G)| ≤ 15 ⇒ K(G) ≤ 3`, so the minimum
   edge count `e(4)` of a graph with `K(G) ≥ 4` satisfies **`16 ≤ e(4) ≤ 27`** (with upper bound
   witnessed by `K_{3,3,3}`, which has `27` edges by `card_edgeFinset_completeTripartite_three`
   and `K(K_{3,3,3}) = 4` by Theorem 30).
2. **Exact Square Laws (`graphThreshold_sq_le_card_edgeFinset`,
   `graphThreshold_sq_le_card_edgeFinset_add_one`, `graphThreshold_mul_pred_le_card_edgeFinset`):**
   - If `K(G) ≥ 3`, then **`K(G)^2 ≤ |E(G)|`** (`3×` sharper than Theorem 51b's `K(G)^2 < 3|E(G)|`).
   - Unconditionally for every finite simple graph `G`: **`K(G)^2 ≤ |E(G)| + 1`** (exact equality
     at `K_1` and `K_3`) and **`K(G)(K(G) − 1) ≤ |E(G)|`**.
3. **Matching Connected Lower Bound (`exists_connected_card_edgeFinset_le_two_mul_sq`):** For
   every `m ≥ 3`, there exists a connected graph `G` with `|E(G)| ≤ m` and
   `m < 2 K(G)^2 + 5 K(G) + 3` (`K_3` for `3 ≤ m ≤ 9`, `K_5` for `10 ≤ m ≤ 26`, `K_{3,3,3}` for
   `27 ≤ m ≤ 54`, and `K_{2r+1}` with `r ≥ 5` for `m ≥ 55`). Combined with Part 2(2), the
   asymptotic edge-count constant `max { K(G) : |E(G)| ≤ m } / √m` lies in **`[1 / √2, 1]`**
   (shrinking Theorem 51b's `[1 / 2, √3]`).

*Proof of Part 2.* Assume for contradiction that `k ≥ 2`, `|E(G)| < (k + 1)^2`, and
`¬ GraphBound G k`. Let `S = {v : k < d_G(v)}`, `H = {v : 2k ≤ d_G(v)} ⊆ S`, `O = V \ S`,
`s = |S|`, and `h = |H| ≤ s`. By Theorem 8 (`graphBound_of_two_high_degree`), `h ≥ 3`; by
Part 1(2) (`graphBound_of_card_deg_gt_add_highDeg`), `s + h ≥ 2k + 2`. Split the handshake sum
`2 |E(G)| = ∑_{v ∈ H} d_G(v) + ∑_{v ∈ S \ H} d_G(v) + ∑_{v ∈ O} d_G(v)`.
- If `s ≥ 2k + 1`, then already
  `2 |E(G)| ≥ 2k · h + (k + 1)(s − h) = (k + 1) s + (k − 1) h ≥ (k + 1)(2k + 1) + 3(k − 1) = 2k^2 + 6k − 2 ≥ 2(k + 1)^2`
  since `k ≥ 2`, contradicting `|E(G)| < (k + 1)^2`.
- If `s ≤ 2k`, set `d := 2k + 1 − s ≥ 1`. Every `u ∈ H` has at most `s − 1` neighbours inside
  `S`, so `u` sends at least `2k − (s − 1) = d` edges into `O`. Double-counting `H`–`O` edges
  gives `∑_{v ∈ O} d_G(v) ≥ h · d`. Thus
  `2 |E(G)| ≥ 2k · h + (k + 1)(s − h) + h · d = (k + 1) s + (3k − s) h`.
  - If `s = 2k`, then `h ≥ 3` gives `2 |E(G)| ≥ (k + 1)(2k) + 3k = 2k^2 + 5k ≥ 2(k + 1)^2` for `k ≥ 2`.
  - If `s ≤ 2k − 1`, then `d ≥ 2` and `h ≥ 2k + 2 − s = d + 1`, so
    `2 |E(G)| ≥ (k + 1)(2k + 1 − d) + (k − 1 + d)(d + 1) = 2(k + 1)^2 + (d − 2)(d + 1) ≥ 2(k + 1)^2`
    for all `k ≥ 2, d ≥ 2`, again contradicting `|E(G)| < (k + 1)^2`.

Applying Part 2(1) to `k = K(G) − 1 ≥ 2` yields `K(G)^2 ≤ |E(G)|` for `K(G) ≥ 3`; combining with
`K(G) = 1` (`|E| ≥ 0`) and `K(G) = 2` (`|E| ≥ 3` by Theorem 51b's `|E| ≤ 2 ⇒ K = 1`) gives
`K(G)^2 ≤ |E(G)| + 1` and `K(G)(K(G) − 1) ≤ |E(G)|` unconditionally. For Part 2(3), for `m ≥ 55`
pick the largest `r ≥ 5` with `r(2r + 1) ≤ m < (r + 1)(2r + 3) = 2r^2 + 5r + 3`, and take
`G = K_{2r+1}` (`|E(K_{2r+1})| = r(2r + 1)` and `K(K_{2r+1}) = r` by `graphThreshold_top_eq`);
for `3 ≤ m ≤ 54`, check `K_3` (`3` edges, `K = 2`, `2·4 + 10 + 3 = 21 > 9`), `K_5` (`10` edges,
`K = 3`, `2·9 + 15 + 3 = 36 > 26`), and `K_{3,3,3}` (`27` edges, `K = 4`, `2·16 + 20 + 3 = 55 > 54`).

**Theorem 56 (Part 3: Explicit Connected Shared-Blocker Extremals `DegExc.G k` and `D(k) ∈ [k + 1, 2k + 1]`).**
For every `k ≥ 2`, let `DegExc.G k` be the graph on `3 + (2k − 2)(3k − 1)` vertices consisting of:
- a core triangle `core(0), core(1), core(2)`,
- `2k − 2` shared hubs `hub(m)` (`m ∈ Fin (2k − 2)`), each adjacent to all three core vertices,
- for each `m`, a private `K_{k, k−1}` gadget on `bi(m, i)` (`i ∈ Fin k`, adjacent to `hub(m)`)
  and `di(m, j)` (`j ∈ Fin (k − 1)`), plus `k − 1` pendant leaves `leaf(m, r)` attached to `hub(m)`.

Then `DegExc.G k` is connected (`DegExc.connected_G`), every `core(c)` has degree `2k`, every
`hub(m)` has degree `2k + 2`, every `bi(m, i)` has degree `k`, every `di(m, j)` has degree `k`,
and every `leaf(m, r)` has degree `1`; hence
`|{v : k < d_G(v)}| = |{v : 2k ≤ d_G(v)}| = 2k + 1` (`DegExc.card_deg_gt`,
`DegExc.card_deg_ge_two_mul`), and **`K(DegExc.G k) = k + 1`** (`DegExc.not_graphBound_G`,
`DegExc.graphThreshold_G_eq`). Together with `K_3` at `k = 1`, for every `k ≥ 1` there is a
connected graph with `|S| = |H| = 2k + 1` and `K(G) = k + 1`
(`exists_connected_card_deg_gt_two_mul_add_one`), pinning `D(k) ∈ [k + 1, 2k + 1]` for all `k ≥ 1`.

*Proof of Part 3.*
- *Lower bound `K(DegExc.G k) ≥ k + 1`.* Define the strict preference profile `p`:
  - `core(c)` ranks `core(c + 1)` at `1`, `hub(0), …, hub(k − 2)` at `2, …, k`, `core(c + 2)` at
    `k + 1`, and `hub(k − 1), …, hub(2k − 3)` at `k + 2, …, 2k`;
  - `hub(m)` ranks `bi(m, 0), …, bi(m, k − 1)` at `1, …, k`, `leaf(m, 0), …, leaf(m, k − 2)` at
    `k + 1, …, 2k − 1`, and `core(0), core(1), core(2)` at `2k, 2k + 1, 2k + 2`;
  - each `bi(m, i)` ranks `hub(m)` at `1` and `di(m, 0), …, di(m, k − 2)` at `2, …, k`;
  - each `di(m, j)` ranks `bi(m, 0), …, bi(m, k − 1)` at `1, …, k`; each `leaf(m, r)` ranks
    `hub(m)` at `1`.

  Suppose `μ` is a `k`-stable matching. No `core(c)` can match any `hub(m)`: otherwise `hub(m)`
  has partner rank `≥ 2k`, and all `k` vertices `bi(m, i)` can match only among the `k − 1`
  vertices `di(m, j)`, leaving some `bi(m, i_0)` unmatched (rank `k + 1`), so
  `{hub(m), bi(m, i_0)}` `k`-blocks `μ` (`rank_{hub}(bi) + k ≤ 2k ≤ rank_{hub}(core)` and
  `rank_{bi}(hub) + k = k + 1 = rank_{bi}(self)`). Therefore `μ` maps the `3`-element core into
  itself, leaving some `core(c_0)` unmatched (rank `2k + 1`), and checking `μ(core(c_0 + 1))`
  immediately yields a `k`-blocking pair inside the core triangle (`{core(c_0), core(c_0 + 1)}`
  if fixed, or `{core(c_0 + 2), core(c_0)}` if paired with `core(c_0 + 2)`).
- *Upper bound `K(DegExc.G k) ≤ k + 1`.* At threshold `k' = k + 1`, the vertices of degree
  `≥ 2k' = 2k + 2` are solely the `2k − 2` hubs (`|H'| = 2k − 2`), and every `hub(m)` has only
  the `3` core vertices as neighbours of degree `> k + 1` (`|N(hub(m)) ∩ S'| = 3`). Since
  `3 + (2k − 2) = 2k + 1 < 2(k + 1) = 2k'`, our Master Local Bound (Part 1(1)) immediately gives
  `K(DegExc.G k) ≤ k + 1`! □

Lean: `RoommatesGraph/DegreeExceedance.lean`
(`Roommates.graphBound_of_highDeg_degInGt_add_card`,
`Roommates.graphThreshold_le_of_highDeg_degInGt_add_card`,
`Roommates.graphBound_of_card_deg_gt_add_highDeg`,
`Roommates.graphThreshold_le_of_card_deg_gt_add_highDeg`,
`Roommates.graphBound_of_card_deg_gt_le`,
`Roommates.graphThreshold_le_of_card_deg_gt_le`,
`Roommates.graphThreshold_eq_one_of_card_deg_gt_one_le_two`,
`Roommates.graphBound_two_of_card_deg_gt_two_le_three`,
`Roommates.graphThreshold_le_two_of_card_deg_gt_two_le_three`,
`Roommates.graphBound_of_card_edgeFinset_lt_sq`,
`Roommates.graphThreshold_le_of_card_edgeFinset_lt_sq`,
`Roommates.graphThreshold_sq_le_card_edgeFinset`,
`Roommates.graphThreshold_sq_le_card_edgeFinset_add_one`,
`Roommates.graphThreshold_mul_pred_le_card_edgeFinset`,
`Roommates.card_edgeFinset_completeTripartite_three`,
`Roommates.exists_connected_card_edgeFinset_le_two_mul_sq`,
`Roommates.DegExc.connected_G`, `Roommates.DegExc.card_deg_gt`,
`Roommates.DegExc.card_deg_ge_two_mul`, `Roommates.DegExc.not_graphBound_G`,
`Roommates.DegExc.graphThreshold_G_eq`,
`Roommates.exists_connected_card_deg_gt_two_mul_add_one`).

## 55. Exact treedepth boundedness phase transition: `td(G) ≤ 6 ⇒ K(G) ≤ 9` vs. `td(G) = 7` unbounded (Theorem 57) [LEAN + HAND]

Theorem 37 (`TwoDegenerateUnbounded.lean`) showed that treewidth `2` already allows arbitrarily
large stability threshold `K(G)` (attaining `degreeThreshold Δ` for every `Δ`), whereas
treewidth `1` (forests) has `K(G) = 1`. By contrast, stronger structural parameters such as
vertex cover `τ(G)` (Theorems 34, 38, 44), matching number `ν(G)` (Theorem 46), and feedback
vertex set `fvs(G)` (Theorems 53–54) keep `K(G)` bounded by a function of the parameter alone
with no cap on `Δ(G)`. **Treedepth** `td(G)` sits strictly between vertex cover (`td(G) ≤ τ(G) + 1`)
and treewidth (`tw(G) + 1 ≤ td(G)`): does bounded treedepth keep `K(G)` uniformly bounded, or
does `K(G)` become unbounded at some finite treedepth?

Theorem 57 settles this question completely and identifies the **exact phase-transition threshold**:
every graph with `td(G) ≤ 6` satisfies `K(G) ≤ 9` with no maximum-degree cap, whereas `td(G) = 7`
already admits connected graphs attaining `K(G) = degreeThreshold Δ = ⌈(Δ + 1)/2⌉` for every `Δ ≥ 0`.

### 55.1 Elimination-forest treedepth definition

A graph `G = (V, E)` satisfies `TreedepthLe G d` (equivalently `td(G) ≤ d`) if there exists an
elimination forest `f : ElimForest G d`, consisting of:

- a level function `level : V → Fin d` (0-indexed levels `0, 1, …, d − 1`),
- a parent map `parent : V → Option V` such that `parent v = none ↔ level v = 0`, and whenever
  `parent v = some p`, `(level p).val + 1 = (level v).val` (parent one level above),
- the ancestor–descendant edge property: whenever `G.Adj u v`, one of `u, v` is an iterated
  parent (`parentIter parent m`) of the other.

Basic structural consequences proved in `TreedepthThreshold.lean`:

- **Unique ancestors at lower levels (`ancAt_unique`, `adj_ancAt`):** every `v` has at most one
  ancestor at any level `ℓ ≤ level v`, and every edge `G.Adj u v` with `level u < level v` forces
  `u` to be the unique ancestor of `v` at level `level u`. In particular, each vertex `v` has at
  most `level v` neighbors at levels strictly below `level v`, and every leaf at level `d − 1` has
  total degree at most `d − 1`.
- **Monotonicity & complete graphs (`TreedepthLe.mono`, `TreedepthLe.of_le`, `treedepthLe_zero_iff`,
  `treedepthLe_one_iff`, `treedepthLe_completeGraph`):** `TreedepthLe G d` is monotone in `d` and
  closed under subgraphs (`G ≤ H`), `td(G) = 0 ↔ V = ∅`, `td(G) ≤ 1 ↔ E = ∅`, and `td(K_d) ≤ d`.

### 55.2 Small treedepth bounds: `td(G) ≤ 2, 3, 4, 5`

**Theorem 57a (Small treedepth bounds, `TreedepthThreshold.lean`).** Let `G` be a finite simple
graph with no restriction on `Δ(G)` or `|V(G)|`.

1. **(`td ≤ 2`, exact):** `TreedepthLe G 2 ⇒ GraphBound G 1` and `K(G) = 1`
   (`graphBound_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_two`,
   `graphThreshold_eq_one_of_treedepthLe_one`).
2. **(`td ≤ 3`, exact max `2`):** `TreedepthLe G 3 ⇒ GraphBound G 2` and `K(G) ≤ 2`
   (`graphBound_two_of_treedepthLe_three`, `graphThreshold_le_two_of_treedepthLe_three`), attained
   by `K_3` (`exists_treedepthLe_three_graphThreshold_eq_two`).
3. **(`td ≤ 4`):** `TreedepthLe G 4 ⇒ GraphBound G 3` and `K(G) ≤ 3`
   (`graphBound_three_of_treedepthLe_four`, `graphThreshold_le_three_of_treedepthLe_four`).
4. **(`td ≤ 5`):** `TreedepthLe G 5 ⇒ GraphBound G 5` and `K(G) ≤ 5`
   (`graphBound_five_of_treedepthLe_five`, `graphThreshold_le_five_of_treedepthLe_five`).

*Proof sketch (full formal proofs in `TreedepthThreshold.lean`).*

- **`td ≤ 2`:** Every edge connects level `0` to level `1`, so `level` gives a proper `2`-coloring
  and `graphBound_one_of_bipartite` yields `K(G) = 1`.
- **`td ≤ 3`:** Every level-`2` vertex has degree `≤ 2`, so any matched level-`2` vertex has rank
  `≤ 2` (`2`-immune). In Stage 1, each level-`0` root `r` forms candidate set `cand0 r` consisting
  of all level-`2` neighbors of `r` together with all level-`1` neighbors `x` satisfying
  `rank_x(r) ≤ 2`, and picks its favorite `w ∈ cand0 r` (`μ₁`). In Stage 2, every remaining
  unmatched level-`1` vertex `u` picks its favorite still-unmatched level-`2` neighbor (`μ₂`).
  No pair across `(0, 1)`, `(0, 2)`, or `(1, 2)` can `2`-block: every level-`2` neighbor of `r`
  lies in `cand0 r` (so `r` got a partner at least as good as any unmatched level-`2` neighbor),
  every unmatched level-`1` vertex `u` loses at most `2` neighbors `{r, μ₁(r)}` from its Stage-2
  pool (so `rank_u(μ₂ u) ≤ 3`, blocking `r` only if `rank_u(r) ≤ 1`, which would have placed `u`
  in `cand0 r`!), and every matched level-`2` vertex is `2`-immune.
- **`td ≤ 4`:** Levels are `{0, 1, 2, 3}`. Every level-`3` leaf has degree `≤ 3`, so any matched
  level-`3` vertex has rank `≤ 3` (`3`-immune). Stage 1 lets each level-`2` vertex `v` pick its
  favorite level-`3` neighbor `z*(v)` (`μ₁`); every unmatched level-`2` vertex has no level-`3`
  neighbors (degree `≤ 2`, rank `≤ 3` even unmatched), and every matched level-`2` vertex has at
  most `2` ancestors `{r, u}` ahead of `z*(v)` (rank `≤ 3`, so every level-`2` vertex is `3`-immune
  in all cases). For each level-`1` vertex `u`, let `v*(u)` be its favorite remaining `μ₁`-unmatched
  level-`3` neighbor (`td4Vstar`). In Stage 2, each level-`0` root `r` forms `td4CandR(r)`
  containing: (i) level-`1` neighbors `u` with `rank_u(r) < rank_u(v*(u))`, and (ii) `μ₁`-unmatched
  level-`3` neighbors `z` whose level-`1` ancestor `u` has `v*(u) ≠ some z`. Root `r` picks its
  favorite `w ∈ td4CandR(r)`, except that if `w` has level `1` and `r` is adjacent to `v*(w)` with
  `rank_r(v*(w)) < rank_r(w)`, `r` matches directly to `v*(w)` instead (`td4Pick0`, `μ₂`). In
  Stage 3, each `μ₂`-unmatched level-`1` vertex `u` picks its favorite remaining unmatched level-`3`
  neighbor (`μ₃`). Since every level-`2` vertex and every matched level-`3` vertex is `3`-immune,
  only pairs `(0, 1)`, `(0, 3)`, and `(1, 3)` with an unmatched level-`3` vertex need checking
  (`td4Mu3_no_block`): for `(0, 1)` (`r, u`), if `u ∈ td4CandR(r)` then `r` gets at least `u`
  (`td4Mu3_rank_r_le_cand`, even when `r` swaps to `v*(w)`), whereas if `u ∉ td4CandR(r)` then
  `rank_u(v*(u)) ≤ rank_u(r)` and `r` picks neither `u` nor `v*(u)`, so `v*(u) ∈ td4S1Fin(u)` and
  `u` gets at least `v*(u)`; for `(0, 3)` (`r, x` unmatched in `μ₃`), if `x ∉ td4CandR(r)` then
  `x = v*(u)` for `x`'s level-`1` ancestor `u`, forcing `μ₂(u) = r` with the swap not triggered so
  `rank_r(u) ≤ rank_r(x)`; for `(1, 3)` (`u, x` unmatched in `μ₃`), either `u` is unmatched in
  `μ₂` so `x ∈ td4S1Fin(u)` and `u` gets at least `x`, or `μ₂(u) = r` so `u ∈ td4CandR(r)` and
  `rank_u(r) < rank_u(v*(u)) ≤ rank_u(x)`.
- **`td ≤ 5`:** Levels are `{0, 1, 2, 3, 4}`. Every level-`4` leaf has degree `≤ 4`, so `rank ≤ 5`
  even when unmatched (`5`-immune). First, each level-`1` vertex `u` computes its favorite neighbor
  `v*(u)` in levels `{3, 4}` (excluding level `2`) and its second-best neighbor `v2(u)` outside
  `{v*(u)}`. Each level-`0` root `r` forms `td5CandR(r)` containing: (i) level-`1` neighbors `u`
  with `rank_u(r) < rank_u(v*(u))`, and (ii) `{3, 4}` neighbors `z` such that if `z = v*(u)` (for
  its level-`1` ancestor `u`) then `rank_z(r) < rank_z(u)`. Let `w` be `r`'s favorite in
  `td5CandR(r)`: if `w` has level `1`, `r` takes `w` and records the single forbidden vertex
  `td5Forbid(r) := v*(w)`; if `w` has level `≥ 3` and equals `v*(u)` with `G.Adj r u`,
  `rank_r(u) < rank_r(w)`, and `rank_u(r) < rank_u(v2(u))`, `r` falls back to matching `u`
  (`td5Fallback`) and records the single forbidden vertex `td5Forbid(r) := some w`; otherwise `r`
  takes `w` with `td5Forbid(r) := none` (`μ₁`). Next, each `μ₁`-unmatched level-`1` vertex `u`
  picks its favorite remaining `{3, 4}` neighbor (`μ₂`). Then each level-`2` vertex `v` picks its
  favorite still-unmatched `{3, 4}` neighbor outside `td5Forbid(r)` (`μ₃`): since at most `2`
  individual `{3, 4}` vertices are excluded (`{td5Forbid(r), μ₂(u)}` when `td5Forbid(r)` is `some`,
  in which case `r` matched some level-`1` child `u'`, so `μ₁(r) = u' ∉ {3, 4}` and only
  `td5Forbid(r)` and possibly `μ₂(u)` can lie in `{3, 4}`, or `{μ₂(r), μ₂(u)}` when
  `td5Forbid(r) = none`), together with at most `2` ancestors `{r, u}`, `rank_v(μ₃ v) ≤ 5`
  (`5`-immune). Finally, each `μ₃`-unmatched level-`3` vertex `z` picks its favorite remaining
  level-`4` neighbor (`μ₄`). In particular, every forbidden level-`3` vertex `z` has its root `r`
  matched to `u`, so neither `r` nor `u` takes any level-`4` child of `z`; thus `z` loses at most
  `3` ancestors `{r, u, v}` plus at most `1` child matched to `v`, guaranteeing `rank_z(μ₄ z) ≤ 5`
  (`td5Mu4_rank_forbid_level3_le_five`). The remaining non-immune pairs `(0, 1)`, `(0, 3)`, and
  `(1, 3)` are ruled out directly by `td5CandR`, `td5Fallback`, and `td5Forbid`.

### 55.3 Critical uniform bound at `td(G) ≤ 6`: `K(G) ≤ 9`

**Theorem 57b (Uniform stability bound for treedepth `≤ 6`, `TreedepthSix.lean`).** Every finite
simple graph `G` with `TreedepthLe G 6` satisfies `GraphBound G 9`, and hence `K(G) ≤ 9`, with
**no restriction on `Δ(G)` or `|V(G)|`** (`graphBound_nine_of_treedepthLe_six`,
`graphThreshold_le_nine_of_treedepthLe_six`).

*Proof overview (full formal proof in `RoommatesGraph/TreedepthSix.lean`, `2,973` lines).*
Fix an elimination forest `f : ElimForest G 6` (levels `{0, 1, 2, 3, 4, 5}`) and a strict
preference profile `p`. We construct `μ₅` in five sequential `extendLevel` passes (`μ₁`..`μ₅`),
guided by a pre-processing step (`Step 0`) and a unified 8-branch per-root action `td6Action f p r`:

1. **Step 0 (`Top_5(v)` and `Z*(v)` reservation):** For each level-`2` vertex `v`, let `T(v)` be
   its neighbors in `T_f(v)` at levels `{3, 4, 5}`, and let `Top_5(v)` be its up to `5` favorite
   vertices in `T(v)`. Let `Subtrees_5(v) = {anc_3(x) : x ∈ Top_5(v)}` be the set of level-`3`
   subtrees hit by `Top_5(v)`. If `|Subtrees_5(v)| ≤ 2`, set `Z*(v) := Subtrees_5(v)`; otherwise
   set `Z*(v) := ∅`. Define `avail_12` to be all vertices at levels `{3, 4, 5}` except the
   level-`3` roots belonging to `Z*(v)` (`forbid_L3`). Notice that every level-`2` vertex `v` now
   either has the level-`3` roots of `Z*(v)` protected from level-`0`/`1` picks (when `Z*(v) ≠ ∅`,
   while level-`4`/`5` picks by `r, u` add at most `2` vertices to `bad_verts ∩ L_{4,5}`, leaving at
   least `5 − (2 + 2) = 1` vertex of `Top_5(v)` surviving) or has `Top_5(v)` spread across at least
   `3` distinct level-`3` subtrees (so even blocking `2` whole level-`3` subtrees still leaves a
   `Top_5(v)` neighbor available!).
2. **Steps 1–2 (Coordinated level-`0` and level-`1` rematching: `μ₁`, `μ₂`):**
   - For each level-`1` vertex `u`, let `S1Init(u)` be its `avail_12` neighbors in its subtree,
     `v*(u) = minRank_u(S1Init(u))`, and `v2_orig(u) = minRank_u(S1Init(u) \ {v*(u)})`.
   - For each level-`0` root `r`, define `Cand(r)` to contain:
     (a) level-`1` neighbors `u` with `rank_u(r) < rank_u(v*(u))`, and
     (b) `avail_12` neighbors `z` (with level-`1` ancestor `u`) such that if `v*(u) = some vs`:
         - if `z = vs`, then `rank_z(r) < rank_z(u)`;
         - if `level vs ≥ 4` and `z = anc_3(vs)`, then `z` is excluded;
         - if `level vs = 3` and `anc_3(z) = vs`, then if `v2_orig(u) = some z` we require
           `rank_z(r) < rank_z(u)`.
   - Let `w = minRank_r(Cand(r))`. `td6Action f p r` dispatches across `none` plus 8 active branches
     (`none`, `branch1`, `branch2a3`, `branch2b3`, `branch2a45`, `branch2b45`, `branch3a`,
     `branch3b`, `branch4`):
     - When `w = vs` has level `3`, `u`'s custom rematch set is `S_u := {x ∈ S1Init(u) \ {w} : anc_3(x) ≠ w ∨ ¬ G.Adj x w ∨ rank_x(u) < rank_x(w)}`
       (preventing a `(3, 4)` block between `w` and a child picked by `u`). If `r` prefers `u` to
       `w` and `u` prefers `r` to `minRank_u(S_u)`, `r` falls back to matching `u` (`branch2a3`),
       otherwise `r` takes `w` and `u` picks from `S_u` (`branch2b3`).
     - When `w = vs` has level `≥ 4`, `u`'s custom rematch set drops `{w, anc_3(w)}` (`branch2a45`
       vs. `branch2b45`).
     - When `w ≠ vs` has `level vs = 3` and `anc_3(w) = vs`, `u`'s custom rematch set drops
       `{vs, w}` (`branch3a` vs. `branch3b`).
     - Simultaneously, `td6ForbidL3Extra(r)` and `td6ForbidL4Step4(r)` record at most `2` extra
       vertices/subtrees (such as a displaced `vs`, `anc_3(vs)`, or `v2_orig(u)`) that Steps 3–4
       must leave unmatched so no displaced vertex can later form a `(0, 3)`, `(0, 4)`, `(1, 3)`,
       or `(1, 4)` blocking pair with `r` or `u`.
3. **Step 3 (Level-`2` picks: `μ₃`):** Each level-`2` vertex `v` (with ancestors `r, u`) picks its
   favorite still-unmatched neighbor in `T(v)` outside `bad_verts(r, u, v)` (which includes
   `Z*(v)`, `forbid_L3_extra(r)`, and the matched endpoints/ancestors of `μ₂(r), μ₂(u)`) and whose
   level-`3` subtree avoids `bad_subtrees_eff` (when `Z*(v) ≠ ∅`, keeping `Z*(v)` subtrees open
   for level-`4`/`5` vertices of `Top_5(v)`) or `bad_subtrees_all` (when `Z*(v) = ∅`).
4. **Steps 4–5 (Bottom-up completion: `μ₄`, `μ₅`):** Each Step-3-unmatched level-`3` vertex `z`
   picks its favorite still-unmatched neighbor in `T_f(z) ∩ (L_4 ∪ L_5) \ forbid_L4_step4(r)`
   (`μ₄`), and each Step-4-unmatched level-`4` vertex `y` picks its favorite still-unmatched
   level-`5` neighbor (`μ₅`).

**Four `9`-immunity lemmas (`td6Mu5_rank_*_le_nine`):**

- *Level `5`:* every level-`5` leaf has degree `≤ 5`, so `rank_l(μ₅ l) ≤ 6 ≤ 9`.
- *Level `4` with `μ₄ y = y`:* every level-`5` neighbor of `y` in `T_f(y)` that is already matched
  in `μ₄` must have been matched to one of the `4` ancestors `{r, u, v, z}` of `y` (at most `4`
  such neighbors!). Together with the at most `4` ancestors `{r, u, v, z}` themselves, at most `8`
  neighbors of `y` can beat `μ₅(y)`, so `rank_y(μ₅ y) ≤ 9`.
- *Level `3` with `μ₃ z = z`:* `z` has at most `3` ancestors `{r, u, v}`, at most `3` descendants
  matched in `μ₃` (to `{r, u, v}`), and at most `2` descendants in `forbid_L4_step4(r)` (by
  inspection of all 8 branches of `td6ForbidL4Step4`). Thus at most `3 + 3 + 2 = 8` neighbors of
  `z` are excluded from `z`'s Step-4 pool, giving `rank_z(μ₅ z) ≤ 9`.
- *Level `2`:* `v` has at most `2` ancestors `{r, u}`. If `|T(v)| < 5`, then `deg(v) ≤ 2 + 4 = 6`,
  giving `rank_v(μ₅ v) ≤ 7 ≤ 9` immediately. Otherwise `|Top_5(v)| = 5`, and a vertex
  `x ∈ Top_5(v)` **always** survives into `v`'s Step-3 candidate pool `td6S2 f p v` (yielding
  `rank_v(μ₅ v) ≤ rank_v(x) ≤ 7 ≤ 9` in **both** cases):
  - If `Z*(v) = ∅` (`|Subtrees_5(v)| ≥ 3`): `bad_subtrees_all(r, u)` contains at most `2` distinct
    level-`3` subtrees (crucial structural lemma `td6BadSubtreesAll_card_le_two`, verified across
    all 8 active branches of `td6Action`), and `bad_verts` only blocks vertices whose level-`3`
    ancestor already lies in `bad_subtrees_all`. Hence at least one `x ∈ Top_5(v)` survives.
  - If `Z*(v) ≠ ∅` (`Z*(v) = Subtrees_5(v)` with `|Z*(v)| ≤ 2`): every `x ∈ Top_5(v)` satisfies
    `anc_3(x) ∈ Z*(v)`, which is disjoint from `bad_subtrees_eff(r, u, v)` (because `μ₂(r), μ₂(u)`
    belong to `avail_12`, excluding level-`3` roots in `Z*(v)`, and `bad_subtrees_eff` explicitly
    subtracts `Z*(v)` from the extra forbidden subtrees). Moreover,
    `Top_5(v) ∩ bad_verts(r, u, v) ⊆ Z*(v) ∪ {x ∈ bad_verts(r, u, v) : level x ≥ 4}`, whose
    cardinality is at most `|Z*(v)| + 2 ≤ 2 + 2 = 4 < 5` (via `td6ZStar_card_le_two` and
    `td6BadVerts_ge4_card_le_two`). Hence at least one `x ∈ Top_5(v)` survives into `td6S2 f p v`,
    giving `rank_v(μ₅ v) ≤ rank_v(x) ≤ 7 ≤ 9`.

**Eliminating the six non-immune pairs:** Any `9`-blocking pair `{a, b}` with `level a < level b`
cannot involve level `5`, level `2`, Step-3-unmatched level `3`, or Step-4-unmatched level `4`.
This leaves only `(0, 1)`, `(3, 4)`, `(0, 3)`, `(0, 4)`, `(1, 3)`, and `(1, 4)` (with level-`3`
endpoints matched in `μ₃` and level-`4` endpoints matched in `μ₄`):

- **`(0, 1)` (`td6Mu5_no_block_01`):** If `u ∈ Cand(r)`, `r`'s pick beats `u`; otherwise
  `rank_u(v*(u)) ≤ rank_u(r)`, and either `u` stays matched to `v*(u)` or `u` is in a custom
  rematch branch (`branch2b3 / 2b45 / 3b`) whose negated fallback condition directly contradicts
  `{r, u}` blocking.
- **`(3, 4)` (`td6Mu5_no_block_34`):** Since `z` is matched in `μ₃`, Step 4 cannot match `y` to `z`,
  so `y` was already matched in `μ₃`. Because Step 3's `bad_verts` / `bad_subtrees` prevent `v`
  from picking `z` when `y` is matched in `μ₂` and vice versa, BOTH `z` and `y` must have been
  matched in `μ₂` — one to `r` and one to `u`. Checking `td6Action` shows that `r` taking `y`
  always drops `z` from `u`'s pool (`branch2b45`, `branch3b`, or contradicting `branch4`), while
  `r` taking `z` forces `y ∈ S_u` (`rank_y(u) < rank_y(z)`) in `branch2b3` or contradicts `Cand(r)`
  in `branch4`.
- **`(0, 3)` and `(0, 4)` (`td6Mu5_no_block_0_34`):** Since `w ∉ Cand(r)`, either `¬ avail_12(w)`
  (forcing `w ∈ Z*(v)` and `μ₃ w = w`), or `w = v*(u)` with `rank_w(u) ≤ rank_w(r)` (so either
  `μ₅ w = u` or `w` is shielded into `μ₃ w = w` / `μ₄ w = w` by `forbid_L3_extra` / `forbid_L4_step4`),
  or `w = anc_3(v*(u))` with `level(v*(u)) ≥ 4` (shielded into `μ₃ w = w`), or `w = v2_orig(u)`
  under level-`3` `v*(u)` with `rank_w(u) ≤ rank_w(r)` (either `u` rematches to `w`, or `v*(u)`
  stays matched / shielded so `μ₄ w = w`).
- **`(1, 3)` and `(1, 4)` (`td6Mu5_no_block_1_34`):** If `¬ avail_12(w)` then `μ₃ w = w`.
  Otherwise `w ∈ S1Init(u)`: when `μ₁ u = u`, either `w` enters `S1Fin(u)` (so `u` gets a partner
  at least as good as `w`), or `w` was taken by `r` (satisfying `rank_w(r) < rank_w(u)` or beaten
  by `v*(u)` / `v2_orig(u)`), or `w` was dropped by `branch2b3 / 2b45 / 3b` (forcing `μ₃ w = w` or
  `μ₄ w = w`); when `μ₁ u = r`, the fallback condition of `branch1 / 2a3 / 2a45 / 3a` forces `w`
  to be one of the explicitly excluded vertices, either shielded to `μ₃ w = w` / `μ₄ w = w`, or in
  `branch2a3` matched to `w' = v*(u)` in Step 4 with `rank_w(w') ≤ rank_w(u)`.

Thus `μ₅` has no `9`-blocking pair, proving `GraphBound G 9` and `K(G) ≤ 9`.

### 55.4 Sharp phase transition at `td(G) = 7`

**Theorem 57c (Unbounded `K(G)` and full `degreeThreshold Δ` attainment at `td(G) = 7`,
`TreedepthThreshold.lean`).**

1. **(`twoDeg_treedepthLe_seven`):** For every `k ≥ 2` and `withExtra : Bool`, the connected
   `2`-degenerate, treewidth-`≤ 2` graph `TwoDeg.G k withExtra` of Theorem 37 satisfies
   `TreedepthLe (TwoDeg.G k withExtra) 7`.
2. **(`exists_treedepthLe_seven_graphThreshold_eq`,
   `exists_even_treedepthLe_seven_graphThreshold_eq`,
   `exists_treedepthLe_seven_attains_degreeThreshold`):**
   - For every `k ≥ 1`, there exists a connected graph `G` with `TreedepthLe G 7`, `Δ(G) ≤ 2k`,
     and `K(G) = k + 1` (`K_3` for `k = 1`, `TwoDeg.G k false` for `k ≥ 2`).
   - For every `k ≥ 2`, there exists a connected **even-order** graph `G` with `TreedepthLe G 7`,
     `Δ(G) ≤ 2k`, and `K(G) = k + 1` (`TwoDeg.G k true`).
   - For every `Δ ≥ 0`, there exists a finite connected graph `G` with `TreedepthLe G 7`,
     `Δ(G) ≤ Δ`, and `K(G) = degreeThreshold Δ = ⌈(Δ + 1)/2⌉` (`K_1` for `Δ ≤ 1`, `K_3` for
     `Δ ∈ {2, 3}`, and `TwoDeg.G (Δ / 2) false` for `Δ ≥ 4`).

*Proof.* In `TwoDeg.G k withExtra`, every edge outside the core triangle
`{core 0, core 1, core 2}` lies inside one of the independent gadget blocks attached to a single
core vertex `core c` (`c ∈ {0, 1, 2}`), plus the optional parity leaf `Sum.inr ()` (when
`withExtra = true`) attached to `gad 0 0 (rleaf 0)`. Define `twoDegLevel : TwoDeg.V k withExtra → Fin 7`
and `twoDegParent` (`twoDegElimForest`) as follows:

- `core c` (`c ∈ {0, 1, 2}`) sits at level `c` (`0, 1, 2`), with `parent (core 0) = none` and
  `parent (core c) = some (core (c − 1))` for `c > 0`;
- inside each gadget `g` attached to `core c`: `root` sits at level `c + 1` (parent `core c`),
  `center` and `rleaf j` sit at level `c + 2` (parent `root`), `spine i` sits at level `c + 3`
  (parent `center`), and `sleaf i j` sits at level `c + 4` (parent `spine i`) — since `c ≤ 2`,
  the deepest level is `c + 4 ≤ 6`;
- when `withExtra = true`, the extra vertex sits at level `3` with parent `gad 0 0 (rleaf 0)`
  (level `2`).

Every vertex has level in `{0, 1, 2, 3, 4, 5, 6}`, every non-root has a parent one level above
(`(level p).val + 1 = (level v).val`), and every edge joins an ancestor–descendant pair (`root–center`, `root–rleaf`, `root–spine`,
`center–spine`, `spine–sleaf`, `core–root`, `core–core`, and `rleaf 0–extra`). Combining this
height-`7` elimination forest with Theorem 37's `K(TwoDeg.G k _) = k + 1` and `Δ ≤ 2k` proves all
three corollaries.

Lean: `RoommatesGraph/TreedepthThreshold.lean` (`2,572` lines) and `RoommatesGraph/TreedepthSix.lean`
(`2,973` lines) (`Roommates.TreedepthLe.mono`, `Roommates.TreedepthLe.of_le`,
`Roommates.treedepthLe_zero_iff`, `Roommates.treedepthLe_one_iff`,
`Roommates.treedepthLe_completeGraph`, `Roommates.graphBound_one_of_treedepthLe_two`,
`Roommates.graphThreshold_eq_one_of_treedepthLe_two`,
`Roommates.graphThreshold_eq_one_of_treedepthLe_one`,
`Roommates.graphBound_two_of_treedepthLe_three`,
`Roommates.graphThreshold_le_two_of_treedepthLe_three`,
`Roommates.exists_treedepthLe_three_graphThreshold_eq_two`,
`Roommates.graphBound_three_of_treedepthLe_four`,
`Roommates.graphThreshold_le_three_of_treedepthLe_four`,
`Roommates.graphBound_five_of_treedepthLe_five`,
`Roommates.graphThreshold_le_five_of_treedepthLe_five`,
`Roommates.graphBound_nine_of_treedepthLe_six`,
`Roommates.graphThreshold_le_nine_of_treedepthLe_six`, `Roommates.twoDeg_treedepthLe_seven`,
`Roommates.exists_treedepthLe_seven_graphThreshold_eq`,
`Roommates.exists_even_treedepthLe_seven_graphThreshold_eq`,
`Roommates.exists_treedepthLe_seven_attains_degreeThreshold`).

## 56. Pathwidth stability thresholds and separation from treewidth (Theorem 58) [LEAN + HAND]

Theorem 37 shows that bounded **treewidth** already fails to bound `K(G)` at `tw(G) = 2` (the
connected `2`-degenerate, treewidth-`≤ 2` family `TwoDeg.G k` attains `K(G) = k + 1` and the full
degree threshold `degreeThreshold Δ`), whereas Theorem 57 proves that **treedepth** exhibits an
exact boundedness phase transition at `td(G) ≤ 6 ⇒ K(G) ≤ 9` vs. `td(G) = 7` unbounded. Between
treewidth and treedepth sits **pathwidth** (`tw(G) ≤ pw(G) ≤ td(G) − 1`): does bounded pathwidth
still allow unbounded `K(G)` at `pw = 2`, or does it separate from treewidth by staying uniformly
bounded?

Theorem 58 resolves this separation completely and pins the pathwidth boundedness phase transition
to **`p* ∈ {3, 4}`**: `K(G)` is uniformly bounded (with **no cap on `Δ(G)` or `|V(G)|`**) for all
`pw(G) ≤ 3`, and becomes unbounded—attaining the full degree threshold `degreeThreshold Δ`—by
`pw(G) ≤ 5`.

### 56.1 Pathwidth definition and interval-containment hierarchy

A **path decomposition** `D : PathDecomp G p` of width at most `p` consists of a finite sequence of
bags `bag 0, …, bag (numBags − 1) ⊆ V(G)` such that:
1. every bag has cardinality `|bag t| ≤ p + 1` (`bag_card`),
2. every vertex `v ∈ V(G)` belongs to at least one bag (`cover_vertex`),
3. every edge `uv ∈ E(G)` has both endpoints together in at least one bag (`cover_edge`), and
4. for every vertex `v`, its occurrences form a contiguous interval of bag indices:
   `t₁ ≤ t₂ ≤ t₃ ∧ v ∈ bag t₁ ∧ v ∈ bag t₃ ⇒ v ∈ bag t₂` (`contiguous`).

We write `PathwidthLe G p` for `Nonempty (PathDecomp G p)`. Basic structural facts proved in
`PathwidthThreshold.lean`:
- Width and subgraph monotonicity: `PathwidthLe.mono` (`p ≤ p' ⇒ pw ≤ p'`), `PathwidthLe.of_le`
  (`G ≤ H ⇒ PathwidthLe G p`).
- Explicit interval builder: `PathDecomp.ofIntervals` constructs a `PathDecomp G p` from an
  interval assignment `v ↦ [L(v), R(v)] ⊆ [0, N)` whenever adjacent vertices have overlapping
  intervals (`max (L u) (L v) ≤ min (R u) (R v)`) and every bag contains at most `p + 1` vertices.
- Exact `pw = 0` and cliques: `pathwidthLe_zero_iff` (`PathwidthLe G 0 ↔ G = ⊥`) and
  `pathwidthLe_completeGraph` (`PathwidthLe (⊤ : SimpleGraph (Fin n)) (n − 1)` for `n ≥ 1`).

Fix a path decomposition `D : PathDecomp G p` and a bijection `id : V ≃ Fin |V|`. Every vertex `v`
has a nonempty contiguous bag interval `[leftEnd v, rightEnd v]` (`mem_bag_iff`) and a **boundary
set** `bnd v = (bag (leftEnd v) ∪ bag (rightEnd v)) \ {v}`. Define the strict containment relation
`prec u v` (`u ≺ v`) when `[leftEnd u, rightEnd u] ⊆ [leftEnd v, rightEnd v]` and either the
containment is strict or the intervals are equal with `id u < id v`. Then `prec` is a strict
partial order (`prec_irrefl`, `prec_trans`, `prec_asymm`), and the **ancestor set**
`anc v = {a : v ≺ a}` satisfies:
- `anc v ∪ {v} ⊆ bag t` for every `t ∈ [leftEnd v, rightEnd v]` (`anc_subset_bag_of_mem`), so
  `|anc v| ≤ p` (`anc_card_le`), partitioning `V(G)` into `p + 1` levels `D_d = {v : |anc v| = d}`
  (`0 ≤ d ≤ p`);
- `u ≺ v ⇒ |anc v| < |anc u|` (`anc_card_lt_of_prec`);
- any neighbor `y` of `v` with `y ∉ bnd v` satisfies `leftEnd v < leftEnd y ≤ rightEnd y < rightEnd v`
  (`strict_inside_of_adj_not_mem_bnd`), hence `y ≺ v` (`prec_of_strict_inside`) and
  `|anc v| < |anc y|`;
- boundary size bound `|bnd v| ≤ 2p − |anc v|` (`bnd_card_le`);
- top-level degree cap: if `|anc v| = p` then `N_G(v) ⊆ anc v` and `deg_G(v) ≤ p`
  (`degree_le_of_anc_card_eq`, `strict_inside_top_level`);
- same-level monotonicity: within any fixed level `D_d`, intervals are pairwise incomparable, so
  `leftEnd` is injective on `D_d` (`same_level_leftEnd_inj`) and `leftEnd u < leftEnd v ⇒
  rightEnd u < rightEnd v` (`same_level_rightEnd_lt_of_leftEnd_lt`);
- endpoint conflict: if `p ≥ 1`, `A` is a `(p − 1)`-element vertex set (`u, y ∉ A`, `y ≠ u`) that
  stays alive throughout `y`'s interval (`∀ t, y ∈ bag t → A ⊆ bag t`), and `y` is adjacent to `u`
  with `deg_G(y) > p`, then `[leftEnd y, rightEnd y]` cannot be contained in
  `[leftEnd u, rightEnd u]`, so either `leftEnd u ∈ [leftEnd y, rightEnd y]` (with
  `y ∈ bag (leftEnd u) \ (A ∪ {u})`) or `rightEnd u ∈ [leftEnd y, rightEnd y]` (with
  `y ∈ bag (rightEnd u) \ (A ∪ {u})`) (`conflict_endpoint_of_high_degree`).

### 56.2 Acyclic regime (`pw(G) ≤ 1`) and uniform bounds at `pw(G) ≤ 2, 3`

**Theorem 58a (`pw(G) ≤ 1 ⇒ K(G) = 1`, `PathwidthThreshold.lean`).** Every finite graph `G` with
`PathwidthLe G 1` is acyclic (`isAcyclic_of_pathwidthLe_one`) and therefore has exact stability
threshold `graphThreshold G = 1` (`graphThreshold_eq_one_of_pathwidthLe_one`,
`graphThreshold_eq_one_of_pathwidthLe_zero`).

*Proof.* Order the vertices by `ord v = (leftEnd v).val · (|V| + 1) + (id v).val`. Every neighbor
`u` of `v` with `ord u < ord v` satisfies `leftEnd u ≤ leftEnd v` and therefore lies in
`bag (leftEnd v) \ {v}` (`mem_bag_leftEnd_of_adj`), which has cardinality at most `(1 + 1) − 1 = 1`.
Hence `G` is `1`-degenerate, so `isAcyclic_of_oneDegenerate` yields `G.IsAcyclic`, and Theorem 53
(`graphThreshold_eq_one_of_isAcyclic`) gives `graphThreshold G = 1`.

**Theorem 58b (`pw(G) ≤ 2 ⇒ K(G) ≤ 7`, separating pathwidth from treewidth,
`PathwidthThreshold.lean`).** Every finite simple graph `G` with `PathwidthLe G 2` satisfies
`GraphBound G 7` and `graphThreshold G ≤ 7`, with no cap on `Δ(G)` or `|V(G)|`
(`graphBound_seven_of_pathwidthLe_two`, `graphThreshold_le_seven_of_pathwidthLe_two`). Lower bound
`K ≥ 2` is attained by `K_3` (`exists_pathwidthLe_two_graphThreshold_eq_two`).

*Proof.* Partition `V(G)` into levels `D_0, D_1, D_2` by `|anc v| ∈ {0, 1, 2}`:
1. **Step 1 (left-to-right greedy pass on `D_0`, `pw2Step1`).** Sweep timestamps `t = 0, …, numBags − 1`.
   By `same_level_leftEnd_inj`, at most one `v ∈ D_0` with `deg_G(v) ≥ 7` has `leftEnd v = t`. For
   that `v`, define the forbidden set
   `pw2Forb(v) = bnd(v) ∪ ⋃_{v' ∈ bag(leftEnd v) \ {v}} pw2Conflict(v, v')`,
   where for a previously processed `v'` with `pk1(v') = some u`, `pw2Conflict(v, v')` adds `{u}` if
   `u ∉ bnd(v)`, and otherwise (if `deg_G(u) > 2` and `leftEnd v ≤ rightEnd u ≤ rightEnd v`) adds
   `bag(rightEnd u) \ {v, u}`, which has size at most `3 − 2 = 1` (`bag_sdiff_card_le_one`). Thus
   `|pw2Forb(v)| ≤ 4 + 2 · 1 = 6` (`pw2Forb_card_le_six`), so `v` selects its best-ranked neighbor
   `u ∈ N_G(v) \ pw2Forb(v)` with `rank(v, u) ≤ 7`. By induction on `t`, all Step-1 targets `u` are
   pairwise distinct, satisfy `u ∉ bnd(v)` (hence `|anc u| ≥ 1`), and any two Step-1 targets `u₁, u₂`
   with `deg_G(u₁) > 2` and `deg_G(u₂) > 2` are **non-adjacent** (if `u₁` was picked by an earlier
   `v₁ ∈ D_0` and `u₂` by `v₂ ∈ D_0`, then `u₁ ~ u₂` forces `v₁ ∈ bag(leftEnd v₂) \ {v₂}` and
   either `u₁ = u₂` or `u₂ ∈ bag(rightEnd u₁) \ {v₂, u₁}`, both forbidden by `pw2Conflict`).
2. **Step 2 (unconstrained greedy pass on free `D_1`, `pk2`).** Every `w ∈ D_1` with `deg_G(w) ≥ 5`
   not already picked as a Step-1 target forbids `B_2(w) = bnd(w) ∪ {pk1(a) : a ∈ anc(w)}`. Since
   `|bnd(w)| ≤ 3` and `|anc(w)| = 1`, `|B_2(w)| ≤ 4`, so `w` picks its best-ranked neighbor
   `z ∈ N_G(w) \ B_2(w)` with `rank(w, z) ≤ 5`. Because `z ∉ bnd(w)` and `|anc w| = 1`, we have
   `|anc z| = 2`, `N_G(z) ⊆ {w} ∪ anc(w)`, and `deg_G(z) ≤ 2` (`strict_inside_top_level`), which
   makes `z` disjoint from all Step-1 edges and all other Step-2 edges.
3. **Stability (`matchingOfPick`).** Assemble the matching `μ` from the pairwise disjoint edges of
   `pk1 ∪ pk2`. Any vertex with `deg_G(v) ≤ 6` (including all of `D_2`) satisfies `rank_self(v) ≤ 7`
   and cannot participate in any `7`-blocking pair (`rank_le_of_degree_lt`). Every vertex with
   `deg_G(v) ≥ 7` in `D_0` is matched with rank `≤ 7`, and every vertex with `deg_G(v) ≥ 7` in `D_1`
   is either matched in Step 2 with rank `≤ 5 ≤ 7` or is a Step-1 target `u` (having `deg_G(u) ≥ 7 > 2`).
   Since Step-1 targets of degree `> 2` are pairwise non-adjacent, no edge joins two vertices whose
   match rank exceeds `7`. Hence `μ` is `7`-stable.

**Theorem 58c (`pw(G) ≤ 3 ⇒ K(G) ≤ 16`, `PathwidthThreshold.lean`).** Every finite simple graph `G`
with `PathwidthLe G 3` satisfies `GraphBound G 16` and `graphThreshold G ≤ 16`, with no cap on
`Δ(G)` or `|V(G)|` (`graphBound_sixteen_of_pathwidthLe_three`,
`graphThreshold_le_sixteen_of_pathwidthLe_three`). Lower bound `K ≥ 3` is attained by the connected
`21`-vertex witness `fvs1Graph` of Theorem 53 (`fvs1Graph_pathwidthLe_three`,
`exists_pathwidthLe_three_graphThreshold_eq_three`).

*Proof.* Partition `V(G)` into levels `D_0, D_1, D_2, D_3` by `|anc v| ∈ {0, 1, 2, 3}`:
1. **Step 1 (left-to-right greedy pass on `D_0`, `pw3Step1`).** Each `v ∈ D_0` with `deg_G(v) ≥ 16`
   forbids `pw3Forb1(v) = bnd(v) ∪ ⋃_{v' ∈ bag(leftEnd v) \ {v}} pw3Conflict1(v, v')`, where each
   previously picked `u = pk1(v')` contributes at most `3` vertices: `{u}` (if `u ∉ bnd(v)`),
   `bag(leftEnd u) \ {v', v, u}` (size `≤ 4 − 3 = 1`), and `bag(rightEnd u) \ {v', v, u}`
   (size `≤ 1`). Thus `|pw3Forb1(v)| ≤ 6 + 3 · 3 = 15` (`pw3Forb1_card_le_fifteen`), giving
   `rank(v, u) ≤ 16`, pairwise distinct targets `u` with `|anc u| ≥ 1`, and pairwise non-adjacency
   among all Step-1 targets of degree `> 3`.
2. **Step 2 (left-to-right greedy pass on free `D_1`, `pw3Step2`).** Each `x ∈ D_1` with
   `deg_G(x) ≥ 13` not picked in Step 1 has a unique ancestor `p_0 ∈ anc(x)`. It forbids
   `pw3Forb2(x)` consisting of `bnd(x)` (`≤ 5`), `pw3Conflict2Anc(x, p_0)` (`≤ 3`, from `pk1(p_0)`),
   at most `1` vertex per left-boundary source `s ∈ bag(leftEnd x) \ {p_0, x}` (`≤ 2 · 1 = 2`,
   covering both `pk1` and earlier `pk2` picks), and at most `1` vertex per right-boundary source
   `s ∈ bag(rightEnd x) \ {p_0, x}` (`≤ 2 · 1 = 2`, covering `pk1` picks). Thus
   `|pw3Forb2(x)| ≤ 5 + 3 + 2 + 2 = 12` (`pw3Forb2_card_le_twelve`), giving `rank(x, y) ≤ 13`,
   targets `y` with `|anc y| ≥ 2` disjoint from all Step-1 and earlier Step-2 targets, and ensuring
   that **every two high-degree (`deg_G > 3`) targets across Step 1 and Step 2 together are
   non-adjacent**.
3. **Step 3 (unconstrained greedy pass on free `D_2`, `pk3`).** Every `w ∈ D_2` with `deg_G(w) ≥ 7`
   not picked in Step 1 or Step 2 forbids `B_3(w) = bnd(w) ∪ {pk12(a) : a ∈ anc(w)}` of size at most
   `4 + 2 = 6`, picking a private target `z ∈ D_3` (`deg_G(z) ≤ 3`, `N_G(z) ⊆ {w} ∪ anc(w)`) with
   `rank(w, z) ≤ 7`, disjoint from all Step 1–2 edges and other Step-3 edges.
4. **Stability.** Every vertex of degree `≤ 15` (including all of `D_3`) has `rank_self ≤ 16`.
   Every vertex of degree `≥ 16` is either a picker in Steps 1–3 (match rank `≤ 16, 13, 7`) or a
   Step 1/2 target of degree `≥ 16 > 3`; since those targets form an independent set, no `16`-blocking
   pair exists.

For the lower bound at `pw ≤ 3`, `fvs1Left` and `fvs1Right` assign explicit intervals inside
`Fin 21` to the `21` vertices of `fvs1Graph` with max bag size `4` (`fvs1Graph_pathwidthLe_three`,
checked by `decide`), while Theorem 53 already establishes `fvs1Graph_connected` and
`graphThreshold fvs1Graph = 3`.

### 56.3 Unbounded `K(G)` and full `degreeThreshold Δ` attainment at `pw(G) ≤ 5`

**Theorem 58d (Unbounded stability threshold and full `degreeThreshold Δ` attainment at `pw(G) ≤ 5`,
`PathwidthThreshold.lean`).**
1. For every `k : ℕ` and `withExtra : Bool`, `PathwidthLe (TwoDeg.G k withExtra) 5`
   (`twoDeg_pathwidthLe_five`).
2. Consequently, for every `k ≥ 1`, there exists a connected graph `G` with `PathwidthLe G 5`,
   `Δ(G) ≤ 2k`, and `graphThreshold G = k + 1` (`exists_pathwidthLe_five_graphThreshold_eq`), and
   for every `k ≥ 2` also an even-order connected witness
   (`exists_even_pathwidthLe_five_graphThreshold_eq`).
3. For every `Δ : ℕ`, there exists a connected graph `G` with `PathwidthLe G 5`, `Δ(G) ≤ Δ`, and
   `graphThreshold G = degreeThreshold Δ = ⌈(Δ + 1) / 2⌉`
   (`exists_pathwidthLe_five_attains_degreeThreshold`).

*Proof.* Set `M = (k − 1) + 1`, `B = M^2 + M`, `Gcnt = 2(k − 1) + 1`, `C = Gcnt · B`, and
`numBags = 3C + 1` (`TwoDegPW`). Assign intervals `[Lnat v, Rnat v] ⊆ [0, 3C]` as follows:
- the three core triangle vertices occupy `core 0 ↦ [0, C]`, `core 1 ↦ [C, 2C]`, and
  `core 2 ↦ [C, 3C]`, meeting simultaneously at the single bag `t = C` (which contains only the
  `3` core vertices and no gadget vertices);
- the `2(k − 1)` gadgets attached to `core 0`, `core 1`, `core 2` occupy disjoint `B`-bag blocks
  inside `[0, C − 1]`, `[C + 1, 2C]`, and `[2C + 1, 3C]` respectively; inside each block
  `[b, b + B − 1]`, `root` and `center` span `[b, b + B − 1]`, each `rleaf j` sits at the single
  bag `b + j`, each `spine i` spans `[b + M + i · M, b + M + i · M + (k − 1)]`, and each
  `sleaf i j` sits at the single bag `b + M + i · M + j`;
- when `withExtra = true`, the extra parity leaf attached to `gad 0 0 (rleaf 0)` sits at the single
  bag `0` (where `core 0`, `root`, `center`, `rleaf 0`, and `extra` form a `5`-vertex bag).

Every edge of `TwoDeg.G k withExtra` has overlapping endpoint intervals (`TwoDegPW.edge_overlap`),
and every bag `t ∈ Fin (3C + 1)` contains at most `6` vertices (`TwoDegPW.bag_card_le_six`: at most
`5` in `[0, C − 1]` and `[2C + 1, 3C]`, `3` at `t = C`, and at most `2` core vertices
`{core 1, core 2}` plus `4` active gadget vertices `{root, center, spine i, sleaf i j}` in
`[C + 1, 2C]`). Thus `PathDecomp.ofIntervals` gives `PathwidthLe (TwoDeg.G k withExtra) 5`.
Combining this with Theorem 37's `TwoDeg.graphThreshold_G` (and `K_3` for `k = 1`, `K_1` for
`Δ ≤ 1`) proves all three corollaries.

*Open problem:* Theorems 58c–58d pin the pathwidth boundedness phase transition to `p* ∈ {3, 4}`.
Determining whether `pw(G) ≤ 4` admits a uniform constant upper bound on `K(G)` or already allows
unbounded `K(G)` remains open.

Lean: `RoommatesGraph/PathwidthThreshold.lean` (`3,074` lines) (`Roommates.PathwidthLe.mono`,
`Roommates.PathwidthLe.of_le`, `Roommates.pathwidthLe_zero_iff`,
`Roommates.pathwidthLe_completeGraph`, `Roommates.isAcyclic_of_pathwidthLe_one`,
`Roommates.graphThreshold_eq_one_of_pathwidthLe_one`,
`Roommates.graphThreshold_eq_one_of_pathwidthLe_zero`,
`Roommates.graphBound_seven_of_pathwidthLe_two`,
`Roommates.graphThreshold_le_seven_of_pathwidthLe_two`,
`Roommates.exists_pathwidthLe_two_graphThreshold_eq_two`,
`Roommates.graphBound_sixteen_of_pathwidthLe_three`,
`Roommates.graphThreshold_le_sixteen_of_pathwidthLe_three`,
`Roommates.fvs1Graph_pathwidthLe_three`,
`Roommates.exists_pathwidthLe_three_graphThreshold_eq_three`,
`Roommates.twoDeg_pathwidthLe_five`,
`Roommates.exists_pathwidthLe_five_graphThreshold_eq`,
`Roommates.exists_even_pathwidthLe_five_graphThreshold_eq`,
`Roommates.exists_pathwidthLe_five_attains_degreeThreshold`).

## 57. Local `3`-factor-critical unmatched-set bounds, Ore/Dirac PM, and `n = 13, Δ ≤ 8` pruning (Theorem 59) **[LEAN + HAND]**

Theorem 17 (`OddDenseBound.lean`) proved an unmatched-set bijection and linear cardinality bound
`|U|(2k − 1) ≤ k|V|` for odd unmatched sets `|U| ≥ 9` under the global minimum-degree assumption
`|V| − 3 ≤ d_G(v) ≤ 2k`. That global assumption fails for `|V| = 2k + 5` (for example `8`-regular
`13`-vertex graphs at `k = 4`, where `d_G(v) = 8 = |V| − 5`). Here we remove the global
minimum-degree hypothesis completely, isolating the exact local graph property used by the core
bijection — **local `3`-factor-criticality** of `U` — and deriving an induced-degree cap
`deg_{G[U]}(v) ≤ k + 1`, an outside-degree lower bound `k − 1 ≤ |N_G(v) \ U|`, a general 1-swap
cardinality bound `|U|(2k − 1) ≤ k|V|`, Ore/Dirac perfect-matching criteria, nonemptiness of
`M_k(p)` under Dirac degree, and a pure graph-only certification pruning theorem directly targeting
the odd-order Front A frontier (`n = 13, Δ ≤ 8`).

### 57.1 Definitions and Ore/Dirac perfect-matching criteria

For `S : Finset α`, write `HasPMOn G S` for `∃ ν : Matching α, IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x ↔ x ∈ S`.
Call `U : Finset α` **locally `3`-factor-critical** (`IsLocallyThreeFactorCritical G U`) if:
1. `|U|` is odd (`¬(2 ∣ U.card)`),
2. for every `u ∈ U`, `HasPMOn G (U.erase u)`, and
3. for every pairwise distinct `u, v, w ∈ U` forming a `2`-path (`G.Adj u v` and `G.Adj v w`),
   `HasPMOn G (((U.erase u).erase v).erase w)`.

**Theorem 59a (Ore's induced-subgraph PM theorem and Dirac local `3`-factor-criticality;
`FactorCriticalBound.lean`: `exists_pm_of_ore_subset`, `locally3FC_of_minDeg_subset`).**
1. *(Ore's PM condition.)* Let `S : Finset α` have even cardinality (`2 ∣ S.card`). If every pair
   of distinct non-adjacent vertices `u, v ∈ S` satisfies
   `S.card ≤ (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card`, then `HasPMOn G S`.
2. *(Dirac local `3`-factor-criticality.)* Let `U : Finset α` have odd cardinality (`¬(2 ∣ U.card)`).
   If every `v ∈ U` satisfies `U.card + 3 ≤ 2 * (U.filter (G.Adj v)).card`, then
   `IsLocallyThreeFactorCritical G U`.

*Proof.*
(1) Choose a matching `ν` acceptable in `G` and supported inside `S` (`∀ x, ν.val x ≠ x → x ∈ S`)
maximizing the cardinality of its support `M := {x : ν.val x ≠ x} ⊆ S`. If `R := S \ M = ∅`, then
`ν` is a perfect matching on `S`. Otherwise `M.card` is even (`even_card_support_matching`, proved
by strong induction on `|s|` for any `ν`-invariant set `s` of moved points) and `S.card` is even,
so `R.card ≥ 2`; pick distinct `u, v ∈ R`. No edge of `G` joins two vertices of `R` (otherwise
`addEdgeMatching` strictly enlarges `M`), so `¬G.Adj u v` and both `Nu := S.filter (G.Adj u)` and
`Nv := S.filter (G.Adj v)` are subsets of `M`. Moreover, `ν.val` injects `Nu` into `M \ Nv`: if
some `x ∈ Nu` satisfied `y := ν.val x ∈ Nv`, then `u - x - y - v` would be a length-`3`
augmenting path (`augmentPath3`), strictly enlarging `M`. Hence
`|Nu| + |Nv| ≤ |M \ Nv| + |Nv| = |M| ≤ |S| − 2 < |S|`, contradicting Ore's condition on `{u, v}`.

(2) Deleting any `u ∈ U` leaves an even set `U.erase u` of size `|U| − 1` in which every vertex
retains at least `deg_{G[U]}(a) − 1` neighbours, giving
`2 deg_{U \ {u}}(a) ≥ |U| + 1 > |U| − 1`; deleting any `2`-path `{u, v, w}` leaves an even set of
size `|U| − 3` in which every vertex retains at least `deg_{G[U]}(a) − 3` neighbours, giving
`2 deg_{U \ {u, v, w}}(a) ≥ |U| − 3`. Applying part (1) in both cases gives
`IsLocallyThreeFactorCritical G U`. □

### 57.2 Local `3`-factor-critical bijection, induced-degree cap, and 1-swap cardinality bound

**Theorem 59b (Local `3`-factor-critical bijection and induced-degree cap;
`FactorCriticalBound.lean`: `locally3FC_unmatched_bijection`, `locally3FC_unmatched_deg_le`).**
Let `G` be a finite simple graph with `Δ(G) ≤ 2k`, `p` a profile on `G` with no `k`-stable
matching, and `μ₀` a maximal `M_k`-matching (`IsMaxGoodMatching G p k μ₀`) whose unmatched set
`U = {x : μ₀ x = x}` satisfies `IsLocallyThreeFactorCritical G U`. Then:
1. There exists a bijection `f : α ≃ α` fixing `V \ U` pointwise such that every `v ∈ U` satisfies
   `f v ∈ U`, `G.degree v = 2k`, `G.Adj v (f v)`, `p.rank v (f v) = k + 1`, `G.Adj v (f.symm v)`,
   `p.rank v (f.symm v) = 1`, and `k + 1 ≤ p.rank v w` for every `w ∈ U \ {f.symm v}` adjacent to
   `v`.
2. Consequently, every `v ∈ U` satisfies **`G.degree v = 2k`**,
   **`deg_{G[U]}(v) = (U.filter (G.Adj v)).card ≤ k + 1`**, and
   **`k − 1 ≤ ((Finset.univ \ U).filter (G.Adj v)).card`** (at least `k − 1` neighbours outside
   `U`, so `k − 1 ≤ |V| − |U|`).

*Proof.*
(1) For each `u ∈ U`, `HasPMOn G (U.erase u)` and `no_stable_nearPerfect_blocker` (Theorem 16)
yield `G.degree u = 2k` and a neighbour `v = g(u) ∈ U \ {u}` with `p.rank u v = k + 1` and
`p.rank v u ≤ k`. For every `w ∈ U \ {u, v}` adjacent to `v`, `u - v - w` is a `2`-path in `G[U]`,
so `HasPMOn G (((U.erase u).erase v).erase w)` holds by local `3`-factor-criticality and forces
`p.rank v u + k ≤ p.rank v w` (otherwise `no_stable_nearPerfect_blocker`'s `hno_w` yields a
`k`-stable matching). Extending `g` by the identity outside `U`, `g` is injective on `α` (if
`g(u₁) = g(u₂) = v` for distinct `u₁, u₂ ∈ U`, then `p.rank v u₁ + k ≤ p.rank v u₂ ≤ k`,
contradicting `1 ≤ p.rank v u₁`), hence a bijection `f : α ≃ α` by finiteness. At each `v ∈ U`,
applying the bound to `w = f v` (which has `p.rank v (f v) = k + 1`) gives
`p.rank v (f.symm v) = 1`, and then `k + 1 ≤ p.rank v w` for every other `w ∈ N_U(v)`.

(2) For any `v ∈ U`, the map `w ↦ p.rank v w − (k + 1)` injects `(U.filter (G.Adj v)).erase (f.symm v)`
into `Finset.range k` (since `k + 1 ≤ p.rank v w ≤ G.degree v = 2k`), giving
`(U.filter (G.Adj v)).card ≤ k + 1`. Splitting `G.neighborFinset v` across `U` and `V \ U` with
`G.degree v = 2k` immediately yields `k − 1 ≤ ((Finset.univ \ U).filter (G.Adj v)).card`. □

**Theorem 59c (General 1-swap no-cross-`M_k` and cardinality bound;
`FactorCriticalBound.lean`: `locally3FC_swap_unmatched_card_bound`).**
Under `Δ(G) ≤ 2k` and `∀ μ, ¬IsKStable G p.rank k μ`, let `μ₀` be a **maximum-cardinality**
`M_k`-matching (`IsMaximumGoodMatching G p k μ₀`) with unmatched set `U = {x : μ₀ x = x}`. If
`IsLocallyThreeFactorCritical G U` and for every `u ∈ U`, `x ∉ U` with `G.Adj u x`, the 1-swap
unmatched set `insert (μ₀ x) (U.erase u)` is also locally `3`-factor-critical, then:
1. no cross-`M_k` edge joins `U` to `P = V \ U`, and
2. unconditionally (for arbitrary `Q`), **`U.card * (2k − 1) ≤ k * |V|`**.

*Proof.*
(1) If `u ∈ U` and `x ∈ P` formed an `M_k`-edge (`p.rank u x ≤ k` and `p.rank x u ≤ k`), then
replacing `{x, μ₀ x}` by `{u, x}` (`swapOneEdgeFC`) would yield a maximum-cardinality
`M_k`-matching `μ'` with unmatched set `U' = insert (μ₀ x) (U.erase u)`, which is locally
`3`-factor-critical by hypothesis. Applying Theorem 59b(1) to `μ₀` (bijection `f`) and `μ'`
(bijection `f'`) at `v := f u ∈ U \ {u} ⊆ U'` forces `p.rank v u = 1 = p.rank v (f'.symm v)`,
so `f'.symm v = u` by strictness (`p.rank_inj`), contradicting `u ∉ U'`.

(2) Count `A := {(v, x) ∈ U × P : G.Adj v x ∧ p.rank v x ≤ k}`. By Theorem 59b(1), each `v ∈ U`
has `G.degree v = 2k` and thus `k` top-`k` neighbours, of which only `f.symm v` lies in `U`; hence
`|A| = |U|(k − 1)`. By (1), every `(v, x) ∈ A` satisfies `k + 1 ≤ p.rank x v`, so `Prod.swap`
injects `A` into `{(x, v) ∈ P × V : G.Adj x v ∧ k + 1 ≤ p.rank x v}`, which has size at most
`|P| · k` (since `Δ(G) ≤ 2k`). Combining `|U|(k − 1) ≤ |P| · k` with `|P| + |U| = |V|` yields
`|U|(2k − 1) ≤ k|V|`. □

### 57.3 Nonemptiness of `M_k(p)` under Dirac degree and pure graph-only pruning

**Theorem 59d (Nonemptiness of `M_k(p)` under Dirac degree;
`FactorCriticalBound.lean`: `exists_goodEdge_of_dirac`).**
Let `G` be a finite simple graph with `Δ(G) ≤ 2k` and `p` a profile on `G` with no `k`-stable
matching. If either:
- `|V|` is even and `∀ v, |V| ≤ 2 * G.degree v`, or
- `|V|` is odd, `2 ≤ k`, and `∀ v, |V| + 3 ≤ 2 * G.degree v`,
then `M_k(p)` is nonempty (`∃ u v, G.Adj u v ∧ p.rank u v ≤ k ∧ p.rank v u ≤ k`).

*Proof.* If `M_k(p) = ∅`, then `emptyMatching α` is a maximal `M_k`-matching with unmatched set
`U = Finset.univ`. In the even case, Theorem 59a(1) gives a perfect matching on `Finset.univ`,
contradicting `hno` via Theorem 9 (`isKStable_union_of_covers_highDeg`). In the odd case,
Theorem 59a(2) shows `Finset.univ` is locally `3`-factor-critical; picking any `v ∈ V` (`|V| > 0`
as `|V|` is odd), Theorem 59b(2) gives `G.degree v = 2k` and `G.degree v ≤ k + 1`, contradicting
`2 ≤ k`. (Note that `2 ≤ k` is in fact implied by the odd-order Dirac hypothesis: since
`G.degree v < |V|` in a simple graph, `|V| + 3 ≤ 2 G.degree v ≤ 2(|V| − 1)` forces `|V| ≥ 5` and
hence `2k ≥ G.degree v ≥ 4`; however, `K_3` at `k = 1` shows that `2 ≤ k` cannot be dropped if
the Dirac hypothesis is replaced by bare local `3`-factor-criticality
`IsLocallyThreeFactorCritical G Finset.univ`, since its cyclic-3-party profile has `M_1(p) = ∅`
with `deg = 2 = k + 1`.) □

**Theorem 59e (Pure graph-only local `3`-factor-critical pruning theorem;
`FactorCriticalBound.lean`: `graphBound_of_locally3FC_prune`,
`graphThreshold_le_of_locally3FC_prune`).**
Let `k ≥ 1` and let `G` be a finite simple graph with `Δ(G) ≤ 2k`. Suppose every subset
`U : Finset α` whose complement `V \ U` admits a perfect matching (`HasPMOn G (Finset.univ \ U)`)
satisfies at least one of:
1. `G[U]` admits a matching `ν` leaving no degree-`2k` vertex with a `U`-neighbour unmatched
   (`MaxDegBound`),
2. `U` admits a bipartite cover `A ⊆ U` (`U \ A` independent in `G`, every `a ∈ A` with
   `G.degree a = 2k` and an `A`-neighbour having at least `|A|` neighbours in `U \ A`,
   `EvenDense5`),
3. `IsLocallyThreeFactorCritical G U` and some `v ∈ U` has `G.degree v < 2k` or
   `k + 2 ≤ (U.filter (G.Adj v)).card` (Theorem 59b(2)), or
4. `IsLocallyThreeFactorCritical G U`, every graph-possible 1-swap `insert y (U.erase u)`
   (`u ∈ U`, `y ∉ U`, `∃ x ∉ U, x ≠ y ∧ G.Adj u x ∧ G.Adj x y`) is locally `3`-factor-critical,
   and `k * |V| < U.card * (2k − 1)` (Theorem 59c).
Then `GraphBound G k` (`graphThreshold G ≤ k`).

*Proof.* Given any counterexample profile `p`, choose a maximum-cardinality `M_k`-matching `μ₀`
(`exists_maximum_good_matching`) with unmatched set `U = {x : μ₀ x = x}`. Then `μ₀` witnesses
`HasPMOn G (Finset.univ \ U)`. Cases (1)–(4) are each refuted by `isKStable_union_of_covers_highDeg`,
`isKStable_union_of_bipartite_cover_edges`, `locally3FC_unmatched_deg_le`, and
`locally3FC_swap_unmatched_card_bound` (since any `x ∉ U` with `G.Adj u x` has `y = μ₀ x ∉ U`,
`x ≠ y`, and `G.Adj x y`), respectively. □

Lean: `RoommatesGraph/FactorCriticalBound.lean` (`1,018` lines) (`Roommates.exists_pm_of_ore_subset`,
`Roommates.locally3FC_of_minDeg_subset`, `Roommates.locally3FC_unmatched_bijection`,
`Roommates.locally3FC_unmatched_deg_le`, `Roommates.locally3FC_swap_unmatched_card_bound`,
`Roommates.exists_goodEdge_of_dirac`, `Roommates.graphBound_of_locally3FC_prune`,
`Roommates.graphThreshold_le_of_locally3FC_prune`).
## 58. Interlocking multi-trap obstructions, explicit `2k`-regular `6k − 11` family for `k = 4` and `k ≥ 6`, and exact settlement `f(4) = 13` (Theorem 60) **[LEAN + HAND + COMPUTED]**

Theorem 24 (`TrapObstructionMin.lean`, Section 22) proved that any graph with `Δ(G) ≤ 2k` (`k ≥ 4`) admitting a Theorem 22 multi-trap obstruction has at least `6k − 9` vertices. Crucially, Theorem 24 relied on two features of Theorem 22: (a) trap-mate disjointness (`∀ r s, ∀ a ∈ T_r, mate(a) ∉ T_s`), which forces `∑_r |T_r| ≤ m` (`|M| = 2m`), and (b) strict trap closure (`mate(y) ∈ T_r`), which prevents `mate(w) ∈ T_r` from sending outgoing top-`k` arcs into its own trap `T_r`. **Theorem 60** removes both restrictions simultaneously, enabling straddling mate pairs whose two endpoints lie in distinct traps `T_r, T_s` and internal trap arcs sourced at `mate(w)` when `|R_r| = 1`, which breaks the `6k − 9` barrier by `2` vertices for `k = 4` and all `k ≥ 6` and settles `f(4) = 13`.

### 58.1 Interlocking multi-trap obstruction lemma

**Theorem 60a (Interlocking multi-trap obstruction lemma; `TrapObstruction.lean`: `not_isKStable_of_interlocking_traps`, `not_graphBound_of_interlocking_traps`).** Keep all hypotheses of Theorem 22 (`not_isKStable_of_traps`, Section 20) for a cyclic `3`-party `B = {b_0, b_1, b_2}`, mated pads `(P, mate)`, traps `T_0, T_1, T_2 ⊆ P`, and `R`-sets `R_0, R_1, R_2 ⊆ P`, **except**:
1. **Drop** the mate-disjointness hypothesis `∀ r s, ∀ a ∈ T_r, mate(a) ∉ T_s` (keep only pairwise disjointness `T_r ∩ T_s = ∅` for `r ≠ s`).
2. **Relax** trap closure to: for every `r ∈ Fin 3`, every `w ∈ R_r`, every `a ∈ T_r`, and every `y ∈ P` with `y ≠ mate(a)`, `G.Adj y a`, and `rank_y(a) ≤ k`,
   `mate(y) ∈ T_r ∨ y = mate(w)`.

Then `p` admits **no** `k`-stable matching (`not_isKStable_of_interlocking_traps`), so `¬ GraphBound G k` (`not_graphBound_of_interlocking_traps`).

*Proof.* Follow the golden-equation framework of Theorem 22 (`SD.card + D0.card + E0.card + Both.card = Active.card`, where `Active = {r : μ(b_r) ∈ R_r}`, `NonR = {r : pad(μ(b_r)) ∧ μ(b_r) ∉ R_r}`, `D = {x ∈ P : μ(x) ≠ mate(x)}`, `Good = {x ∈ D : rank_x(μ(x)) ≤ k}`, `Both = {x ∈ D : x ∈ Good ∧ mate(x) ∈ Good}`):
1. **Per-trap pigeonhole bound under relaxed closure:** Fix `r ∈ Active` and set `w = μ(b_r) ∈ R_r` (so `w ∈ Good` and `mate(w) ∈ T_r`).
   - *Fast path:* If `mate(w) ∈ Good`, then `mate(w) ∈ D ∩ T_r ∩ Both` directly, immediately giving `1 ≤ |D ∩ T_r ∩ Both| + |D ∩ T_r ∩ E_0| + |D ∩ T_r ∩ D_0|`.
   - *Main path:* Otherwise `mate(w) ∉ Good`. Let `A_r = D ∩ T_r` and `W_r = {y ∈ D : mate(y) ∈ T_r}`. Then `w ∈ W_r ∩ Good`, and the mate involution gives the exact pair identity `|A_r ∩ Good| + |W_r ∩ Good| = |A_r| + |A_r ∩ Both|`. No `a ∈ A_r` lies in `SD` (else `{b_r, a}` `k`-blocks `μ` by trap blocking). For every `a ∈ A_r ∩ (E_1 \ Good)`, its partner `y = μ(a)` satisfies `y ∈ D ∩ Good`, `y ≠ w`, `y ≠ mate(a)`, `G.Adj y a`, and `rank_y(a) ≤ k`. By relaxed trap closure, either `mate(y) ∈ T_r` or `y = mate(w)`; the latter is impossible since `y ∈ Good` while `mate(w) ∉ Good`. Hence `μ` injects `A_r ∩ (E_1 \ Good)` into `(W_r ∩ Good) \ {w}`, giving `|A_r ∩ (E_1 \ Good)| ≤ |W_r ∩ Good| − 1`. Covering `A_r ⊆ (A_r ∩ Good) ∪ (A_r ∩ (E_1 \ Good)) ∪ (A_r ∩ E_0) ∪ (A_r ∩ D_0)` and cancelling via the pair identity yields `1 ≤ |A_r ∩ Both| + |A_r ∩ E_0| + |A_r ∩ D_0|`.
2. **Global cancellation without mate-disjointness:** Because `T_0, T_1, T_2` are pairwise disjoint, the sets `A_r ∩ Both`, `A_r ∩ E_0`, and `A_r ∩ D_0` are each pairwise disjoint across `r ∈ Active`. Summing over `r ∈ Active` gives
   `|Active| ≤ ∑_{r ∈ Active} |A_r ∩ Both| + ∑_{r ∈ Active} |A_r ∩ E_0| + |D0_hit| ≤ |Both| + |E_0| + |D_0|`,
   where `D0_hit = ⋃_{r ∈ Active} (A_r ∩ D_0) ⊆ D_0`. Notice that only `∑ |A_r ∩ Both| ≤ |Both|` (not the factor-`2` bound `2 ∑ |A_r ∩ Both| ≤ |Both|` that used mate-disjointness in Theorem 22) is needed! Combining with the golden equation `|SD| + |D_0| + |E_0| + |Both| = |Active|` immediately forces `|SD| = 0` and `D0_hit = D_0`.
3. **Parity and party contradiction:** Since `|D|`, `|E_0|`, `|E_1|` are even and `|SD| = 0`, `|Active| + |NonR| = |DR| + |D_0|` is even and at most `3`, hence `0` or `2`. If `0`, `B` is `μ`-closed with a fixed point `b_r` blocked by `{b_{r+2}, b_r}`. If `2`, the unique `t ∉ Active ∪ NonR` has `μ(b_t) = b_t`; inspecting `b_{t+2} ∈ Active ∪ NonR` gives a `k`-blocking edge `{b_{t+2}, b_t}` either by `hR_low` (if `t + 2 ∈ Active`) or via `μ(b_{t+2}) ∈ D_0 = D0_hit` forcing `μ(b_{t+2}) ∈ T_{t+1}` and `hT_no_hijack` at `r = t + 1` (if `t + 2 ∈ NonR`). □

Theorem 22 (`not_isKStable_of_traps`) is retained with its identical signature as a `3`-line corollary.

### 58.2 Explicit `2k`-regular `6k − 11` family for `k = 4` and `k ≥ 6`

**Theorem 60b (`6k − 11` tight `2k`-regular family and `f(4) = 13`; `InterlockingTight.lean`: `InterlockingTight.card_V`, `InterlockingTight.degree_eq`, `InterlockingTight.not_graphBound`, `InterlockingTight.graphThreshold_eq`, `exists_regular_card_six_mul_sub_eleven`, `exists_eight_regular_thirteen_threshold_five`).**
For `k = 4` and every `k ≥ 6`, define `InterlockingTight.G k` on `V k = Fin 3 ⊕ Pad k` as follows (writing `m = k − 4`):

- **Vertices (`6k − 11` total):**
  - Party `B = {b_0, b_1, b_2}` (`3` vertices).
  - `10` core pads arranged in `5` mate pairs: `(r0a, t0a)`, `(r0b, t0b)`, `(r1, t1)`, `(r2, t2)`, `(s1, s2)`.
  - `3m = 3(k − 4)` extension mate pairs `(extA r j, extW r j)` (`r ∈ Fin 3`, `j ∈ Fin m`).
  Total vertex count: `3 + 10 + 6(k − 4) = 6k − 11` (`InterlockingTight.card_V`, for all `k ≥ 4`).
- **Traps and `R`-sets (`|R_0| = 2, |R_1| = 1, |R_2| = 1`):**
  - `T_0 = {t0a, t0b} ∪ {extA 0 j : j ∈ Fin m}` (`|T_0| = m + 2 = k − 2`), `R_0 = {r0a, r0b}`;
  - `T_1 = {t1, r0a, s1} ∪ {extA 1 j : j ∈ Fin m}` (`|T_1| = m + 3 = k − 1`), `R_1 = {r1}`;
  - `T_2 = {t2, r0b, s2} ∪ {extA 2 j : j ∈ Fin m}` (`|T_2| = m + 3 = k − 1`), `R_2 = {r2}`.
  Notice the **three straddling mate pairs** forbidden by Theorem 22/24: `(r0a, t0a) ∈ T_1 × T_0`, `(r0b, t0b) ∈ T_2 × T_0`, and `(s1, s2) ∈ T_1 × T_2`. The traps `T_0, T_1, T_2` are pairwise disjoint, and the remaining pads outside `T_0 ∪ T_1 ∪ T_2` form the free-target set `F = {r1, r2} ∪ {extW r j : r ∈ Fin 3, j ∈ Fin m}` of size `3m + 2`.
- **Party-pad edges (`partyPad`):**
  - `b_0` is adjacent to `T_0 ∪ {t1, t2} ∪ {extW 0 j : j ∈ Fin m} ∪ R_0` (`(k − 2) + 2 + (k − 4) + 2 = 2k − 2` pads, so `deg(b_0) = 2k`);
  - `b_1` is adjacent to `T_1 ∪ T_0 ∪ R_1` (`(k − 1) + (k − 2) + 1 = 2k − 2` pads, so `deg(b_1) = 2k`);
  - `b_2` is adjacent to `T_2 ∪ T_0 ∪ R_2` (`(k − 1) + (k − 2) + 1 = 2k − 2` pads, so `deg(b_2) = 2k`).
- **Directed pad-to-pad orientation `padOut k = trapArc ∪ extraArc k`:**
  - *Layer 2 (`trapArc`, arcs into `T_0 ∪ T_1 ∪ T_2`):*
    - into `T_0`: `p → q` whenever `q ∈ T_0`, `mate(p) ∈ T_0`, and `p ≠ mate(q)` (complete directed bipartite minus mate pairs from `mate(T_0)` to `T_0`);
    - into `T_1`: `p → q` whenever `q ∈ T_1` and either `(mate(p) ∈ T_1 ∧ p ≠ mate(q))` or `(q ≠ t1 ∧ p = t1)` (using the `y = mate(w)` relaxation of Theorem 60a at `w = r1`, `mate(w) = t1`!);
    - into `T_2`: `p → q` whenever `q ∈ T_2` and either `(mate(p) ∈ T_2 ∧ p ≠ mate(q))` or `(q ≠ t2 ∧ p = t2)` (using the `y = mate(w)` relaxation at `w = r2`, `mate(w) = t2`!).
    Note that because `(r0a, t0a)`, `(r0b, t0b)`, `(s1, s2)` straddle distinct traps, `trapArc` is strictly asymmetric (every `p → q` sends `mate(p) ∈ T_r` to `q ∈ T_r`, or `t1` to `T_1 \ {t1}`, or `t2` to `T_2 \ {t2}`; no reverse pair occurs).
  - *Layer 3 (`extraArc k`, arcs into `F = {r1, r2} ∪ extW`, automatically preserving trap closure):*
    - For `k = 4` (`m = 0`) and every `k ≥ 7` (`m ≥ 3`), `extraArcGen` adds:
      - Core-to-core: `{t0a, r0b, t2, s2} → r1` and `{t0b, r0a, t1, s1} → r2`;
      - `extA → extW`: `extA r j → extW (r + 1) i` (all `i ∈ Fin m`) and `extA r j → extW (r + 2) i` iff `i ∈ {j, j + 1, j + 2} mod m` (`shift3 j i`, which has exact row and column degree `3` because `m ≥ 3`);
      - `extW → core`: `extW 1 j → r2` and `extW 2 j → r1` (all `j ∈ Fin m`);
      - `extW → extW`: `extW 0 j → extW 1 j` and `extW 0 j → extW 2 j` (all `j ∈ Fin m`).
    - For `k = 6` (`m = 2`, where `shift3` on `Fin 2` degenerates because `m < 3`), `extraArc6` provides an explicit asymmetric `m = 2` Layer 3 into `{r1, r2} ∪ extW` with exact out-degree `k − 1 − |{r : p ∈ R_r}|` and in-degree + non-`R` party degree `k` at every pad:
      - Core-to-core: `{t0a, r0b} → r1`, `{t0b, r0a} → r2`;
      - Core-to-`extW`: `t2 → extW 1 0`, `s2 → extW 1 1`, `t1 → extW 2 0`, `s1 → extW 2 1`;
      - `extA → core`: `extA 0 0 → r1`, `extA 0 1 → r2`, `extA 1 j → r2` (`j ∈ Fin 2`), `extA 2 j → r1` (`j ∈ Fin 2`);
      - `extA → extW`: `extA r j → extW s i` for all `r ≠ s` (`j, i ∈ Fin 2`);
      - `extW → core`: `extW 1 0 → r2`, `extW 2 1 → r1`;
      - `extW → extW`: `extW 0 j → extW 1 j`, `extW 0 j → extW 2 j` (`j ∈ Fin 2`), `extW 1 1 → extW 0 0`, `extW 2 0 → extW 0 1`.
    (Why `k = 5` (`m = 1`) is excluded by this exact `trapArc` + `F` template: `extA 1 0 ∈ T_1` has `mate(extA 1 0) = extW 1 0 ∉ T_0 ∪ T_1 ∪ T_2` and `extA 1 0 ∉ R_0 ∪ R_1 ∪ R_2`, so it has `0` outgoing `trapArc` or `R`-party edges and needs `k − 1 = 4` outgoing arcs into `F`; yet `|F| = 3m + 2 = 5`, and both `extW 1 0 = mate(extA 1 0)` and `r1` (since `r1 → extA 1 0` is already in `trapArc`) are unavailable, leaving only `5 − 2 = 3 < 4` targets in `F`. Thus `k = 5` remains at `f(5) ≤ 21` via `SmallTight.G 5`.)
- **Preference bands (`bands k`, ordered by `toIdx` within each band):**
  - `b_0`: `[{b_1}, T_0, {t1}, {b_2}, {t2} ∪ {extW 0 j}, R_0]` (so `rank_{b_0}(b_1) = 1`, `T_0 ⊆ [2, k − 1]`, `rank_{b_0}(t1) = k`, `rank_{b_0}(b_2) = k + 1`, `{t2} ∪ extW_0 ⊆ [k + 2, 2k − 2]`, `R_0 ⊆ [2k − 1, 2k]`);
  - `b_1`: `[{b_2}, T_1, {b_0}, T_0, R_1]` (so `rank_{b_1}(b_2) = 1`, `T_1 ⊆ [2, k]`, `rank_{b_1}(b_0) = k + 1`, `T_0 ⊆ [k + 2, 2k − 1]`, `rank_{b_1}(r1) = 2k`);
  - `b_2`: `[{b_0}, T_2, {b_1}, T_0, R_2]` (so `rank_{b_2}(b_0) = 1`, `T_2 ⊆ [2, k]`, `rank_{b_2}(b_1) = k + 1`, `T_0 ⊆ [k + 2, 2k − 1]`, `rank_{b_2}(r2) = 2k`);
  - Every pad `p`: `[{mate(p)}, {padOut-out ∪ R-party}, {owner-T party}, {padOut-in ∪ other party}]`.
  Since `|{padOut-out ∪ R-party}| = k − 1` and `|{owner-T party}| + |{padOut-in ∪ other party}| = k` for every pad `p`, every vertex has exact degree `2k` (`degree_eq`), every `p ∈ T_r` ranks its owner `b_r` at exact rank `k + 1` (`pad_inT_rank_owner`), every `w ∈ R_r` ranks `b_r` in `[2, k]`, and every hypothesis of Theorem 60a holds:
  - *Trap blocking (`hT_block`):* at `b_0`, every `a ∈ T_0` has `rank ≤ k − 1` while `w ∈ R_0` has `rank ≥ 2k − 1`; at `b_1, b_2`, every `a ∈ T_r` has `rank ≤ k` while `w ∈ R_r` has `rank = 2k`; and every `a ∈ T_r` has `rank_a(b_r) = k + 1`, `rank_a(a) = 2k + 1`.
  - *No hijack (`hT_no_hijack`, requiring `rank_{b_{r+1}}(b_{r+2}) + k ≤ rank_{b_{r+1}}(a)` for every `a ∈ T_r` adjacent to `b_{r+1}`):* at `r = 0`, `b_1` ranks `b_2` at `1` and every `a ∈ T_0` in `[k + 2, 2k − 1]` (`1 + k ≤ k + 2`); at `r = 1`, `b_2` has no neighbors in `T_1`; at `r = 2`, `b_0` ranks `b_1` at `1` and its only neighbors in `T_2` are `t2` (in `[k + 2, 2k − 2]`) and `r0b ∈ R_0` (in `[2k − 1, 2k]`), both `≥ 1 + k`.
  - *Relaxed trap closure (`hT_closed`):* `extraArc k` never targets `T_0 ∪ T_1 ∪ T_2`, so every incoming pad arc `y → a` (`a ∈ T_r`) comes from `trapArc`: for `r = 0`, `mate(y) ∈ T_0`; for `r = 1`, `mate(y) ∈ T_1 ∨ y = t1 = mate(r1)`; for `r = 2`, `mate(y) ∈ T_2 ∨ y = t2 = mate(r2)`.

Hence `InterlockingTight.G k` is `2k`-regular on `6k − 11` vertices with `K(InterlockingTight.G k) = k + 1` for `k = 4` and every `k ≥ 6` (`InterlockingTight.not_graphBound`, `InterlockingTight.graphThreshold_eq`, `exists_regular_card_six_mul_sub_eleven`).

### 58.3 Exact settlement of `f(4) = 13`

Specializing Theorem 60b to `k = 4` (`m = 0`) yields an explicit `8`-regular `13`-vertex graph `InterlockingTight.G 4` (whose complement `K_{13} − G` is a `4`-regular graph on `13` vertices with `26` edges) with `K(InterlockingTight.G 4) = 5` (`exists_eight_regular_thirteen_threshold_five`, **LEAN**). Indexing `V 4` as `0 = b_0, 1 = b_1, 2 = b_2, 3 = r0a, 4 = t0a, 5 = r0b, 6 = t0b, 7 = r1, 8 = t1, 9 = r2, 10 = t2, 11 = s1, 12 = s2`, its exact `InterlockingTight.profile 4` preference lists are:

```
0: 1 4 6 8 2 10 3 5      7: 8 1 3 11 4 5 10 12
1: 2 3 8 11 0 4 6 7      8: 7 3 9 11 1 0 4 12
2: 0 5 10 12 1 4 6 9     9: 10 2 5 12 3 6 8 11
3: 4 0 6 9 1 7 8 12     10: 9 5 7 12 2 0 6 11
4: 3 7 8 11 0 1 2 5     11: 12 5 9 10 1 4 7 8
5: 6 0 4 7 2 9 10 11    12: 11 3 7 8 2 6 9 10
6: 5 9 10 12 0 1 2 3
```

- **[COMPUTED] Independent corroboration (`tools/interlocking.py`, wired as step `[11/11]` in `tools/certify_all.py`):** Matches Lean `#eval` of `InterlockingTight.profile k` byte-for-byte for `k = 4, 6, 7`, verifies all `not_isKStable_of_interlocking_traps` hypotheses for `k = 4` and `k = 6..30`, confirms via `tools/check_witness.c` that `InterlockingTight.profile 4` is a valid strict profile on this `8`-regular `13`-vertex graph with all **`88,973`** matchings having a `4`-blocking edge (`0` `4`-stable matchings), and generates + checks CaDiCaL LRAT UNSAT proofs via `tools/lrat_check.c` and `cake_lpr` (`s VERIFIED UNSAT`) for `k = 4` (`494` adds) and `k = 6` (`69,285` adds).
- **Combining with Section 9 / Summary item 57:** `f(4) ≤ 13` (**LEAN**) + `f(4) ≥ 13` (**COMPUTED** + Lean reductions across all `16,393` edge-maximal `(n = 12, Δ ≤ 8)` graphs, with all `94/94` `8`-regular graphs now proved purely in **LEAN** by Section 61) settles **`f(4) = 13`**.

Lean: `RoommatesGraph/TrapObstruction.lean` (`931` lines: `Roommates.not_isKStable_of_interlocking_traps`, `Roommates.not_graphBound_of_interlocking_traps`) and `RoommatesGraph/InterlockingTight.lean` (`1,933` lines: `Roommates.InterlockingTight.card_V`, `Roommates.InterlockingTight.degree_eq`, `Roommates.InterlockingTight.not_graphBound`, `Roommates.InterlockingTight.graphThreshold_eq`, `Roommates.exists_regular_card_six_mul_sub_eleven`, `Roommates.exists_eight_regular_thirteen_threshold_five`).
## 59. Exact minimality of `InterlockingTight.G k` (`6k − 11`, `k ≥ 4`) and exact `k = 5` obstruction (`21` vertices) for interlocking multi-trap profiles (Theorem 61) **[LEAN + HAND]**

Theorem 60 (`InterlockingTight.lean`, Section 58) breaks Theorem 24's `6k − 9` disjoint-mate trap barrier by `2` vertices, achieving `6k − 11` vertices for `k = 4` and every `k ≥ 6`, while leaving `k = 5` at `SmallTight.G 5` (`21` vertices). **Theorem 61** (`RoommatesGraph/InterlockingTrapMin.lean`) proves that **both** features are sharp and forced by the interlocking multi-trap obstruction axioms (`not_isKStable_of_interlocking_traps`): no interlocking multi-trap obstruction with `Δ(G) ≤ 2k` can have fewer than `6k − 11` vertices for any `k ≥ 4`, and at `k = 5` none can have fewer than `21` vertices.

**Theorem 61 (Exact minimality of `InterlockingTight.G k` and exact `k = 5` obstruction) [LEAN + HAND].**
Let `G = (V, E)` be a finite simple graph with `Δ(G) ≤ 2k` (`k ≥ 4`) admitting a strict preference profile `p` satisfying the hypotheses of `not_isKStable_of_interlocking_traps` (Theorem 60a; `hpn` is not even needed): a cyclic `3`-party `B = {b_0, b_1, b_2}`, mated pads `(M, mate)` (`|M| = 2m`, disjoint from `B`), pairwise disjoint traps `T_0, T_1, T_2 ⊆ M` (with **no** `mate(a) ∉ T_s` restriction), and `R`-sets `R_0, R_1, R_2 ⊆ M` with relaxed trap closure `mate(y) ∈ T_r ∨ y = mate(w)` (`w ∈ R_r`). Then:

1. **`|V(G)| ≥ 6k − 11`** for every `k ≥ 4` (`Roommates.card_ge_of_interlocking_trap_obstruction`).
2. **`|V(G)| ≥ 21`** when `k = 5` (`Roommates.card_ge_of_interlocking_trap_obstruction_five`).

In particular, `InterlockingTight.G k` (`6k − 11` vertices, `k = 4` and `k ≥ 6`) and `SmallTight.G 5` (`21` vertices, `k = 5`) attain the exact minimum possible vertex count among all graphs of maximum degree at most `2k` admitting an interlocking multi-trap obstruction for every `k ≥ 4`.

**Proof sketch (exact Lean proof in `RoommatesGraph/InterlockingTrapMin.lean`).**
Set `M = {x : pad x}` (`|M| = 2m`, `B ∩ M = ∅`, so `|V| ≥ 3 + 2m`), `Rall = R_0 ∪ R_1 ∪ R_2` (pairwise disjoint by `hT_disj` and `hR_sub`, since `w ∈ R_r ∩ R_s ⇒ mate(w) ∈ T_r ∩ T_s`), `T'_r = T_r` if `R_r ≠ ∅` else `∅`, and `Tall = T'_0 ∪ T'_1 ∪ T'_2 ⊆ M`. For each pad `x ∈ M`, let `deg_B(x) = |N(x) ∩ B|`, `outM(x) = {y ∈ N(x) ∩ M : y ≠ mate(x) ∧ rank_x(y) ≤ k}`, `inM(x) = {y ∈ N(x) ∩ M : x ≠ mate(y) ∧ rank_y(x) ≤ k}`, and `s(x) = 2k − (1 + deg_B(x) + |outM(x)| + |inM(x)|) ≥ 0` (disjointness of `{mate(x)}`, `N(x) ∩ B`, `outM(x)`, `inM(x)` follows from `hpb` and `hlow`, which also gives antisymmetry `y ∈ inM(x) ⇒ x ∉ inM(y)`). Define `u_r = ∑_{a ∈ T'_r} s(a)`, `db_r = ∑_{a ∈ T'_r} deg_B(a)`, and the overlap count `q_r = |T'_r ∩ Rall|`.

1. *Global pad-slack and per-trap balance.* Every party vertex `b_r` has `deg(b_r) = 2k` (`2k − 2` pad neighbors), `|outM(x)| = k − 2` if `x ∈ Rall` else `k − 1`, and `∑_{x ∈ M} |inM(x)| = ∑_{x ∈ M} |outM(x)|`. Summing `s(x)` over `M` yields the global slack bound
   `6k − 6 + (u_0 + u_1 + u_2) ≤ 2m + 2(|R_0| + |R_1| + |R_2|)` (`hslack`).
   Summing `s(a) + deg_B(a) + |inM(a)| = k + [a ∈ Rall]` over `a ∈ T'_r` yields the exact trap balance
   `u_r + db_r + ∑_{a ∈ T'_r} |inM(a)| = |T'_r| k + q_r` (`htrap_eq`).
2. *Strict closure for `|R_r| ≥ 2` and relaxed closure for `|R_r| = 1`.* If `|R_r| ≥ 2`, picking two distinct `w_1 ≠ w_2 ∈ R_r` gives `mate(w_1) ≠ mate(w_2)`, so applying `hT_closed` with both `w_1` and `w_2` eliminates the `y = mate(w)` escape and forces strict closure `inM(a) ⊆ mate(T'_r \ {a})`, hence `∑_{a ∈ T'_r} |inM(a)| ≤ |T'_r|(|T'_r| − 1)` and
   `|T'_r|(k + 1) + q_r ≤ db_r + |T'_r|^2 + u_r` (`htrap_d`).
   If `|R_r| = 1` with `R_r = {w}`, then `y = mate(w)` can enter `inM(a)` only for `a ≠ mate(w)` (by looplessness at `a = mate(w)`), giving `∑_{a ∈ T'_r} |inM(a)| ≤ |T'_r|^2 − 1` and
   `|T'_r| k + 1 + q_r ≤ db_r + |T'_r|^2 + u_r` (`htrap_d1`).
3. *No-hijack slot bound with overlap cancellation (`hdb_b`) and `|V| ≥ 6k − 11`.* At `b_{r+1}`, both `A = N(b_{r+1}) ∩ T'_r` (by `hT_no_hijack`) and `C = R_{r+1}` (by `hR_low`) occupy ranks in `[k + 2, 2k]`, so `|A ∪ C| ≤ k − 1`. Since `A ∩ C ⊆ T'_r ∩ Rall`, inclusion-exclusion gives `|A| + |R_{r+1}| ≤ (k − 1) + q_r`, and therefore
   `db_r + |R_{r+1}| ≤ 2|T'_r| + (k − 1) + q_r` (`hdb_b`).
   Between `htrap_d` and `hdb_b`, the overlap term `q_r` cancels completely! For every `r` with `|R_r| ≥ 2`, `|R_r| ≤ |T'_r| ≤ k − |R_r|` and `db_r ≤ 3|T'_r|` give `2|R_r| ≤ u_r + 4` unconditionally (`interlocking_cap_four`), and when `|R_{r+1}| ≥ 2` as well, combining `htrap_d` with `hdb_b` at `|T'_r| = k − 2` sharpens this to `2|R_r| ≤ u_r + 3` (`interlocking_cap_three`). Checking the eight cases for `(|R_r| ≥ 2)_{r ∈ Fin 3}` yields `2(|R_0| + |R_1| + |R_2|) ≤ u_0 + u_1 + u_2 + 9` (`interlocking_arith_min`), which with `hslack` forces `6k − 15 ≤ 2m`, hence `m ≥ 3k − 7` by parity and **`|V| ≥ 3 + 2m ≥ 6k − 11`**.
4. *Elimination of `m = 8` at `k = 5` (`|V| ≥ 21`).* Summing `deg_B` over the disjoint subset `Tall ∪ (Rall \ Tall) ⊆ M` (with `deg_B(x) ≥ 1` on `Rall \ Tall` and `|Tall ∩ Rall| = q_0 + q_1 + q_2`) gives the total party-pad edge cap
   `db_0 + db_1 + db_2 + |Rall| ≤ 6k − 6 + (q_0 + q_1 + q_2)` (`hdb_tot`).
   At `k = 5, m = 8` (`|M| = 16`, `|B ∪ M| = 19`), finite arithmetic (`k5_m8_unique_params`) using `hslack`, `hdb_tot`, `htrap_d`, `hdb_b`, `htrap_d1`, and `db_r ≤ 3|T'_r|` rules out every parameter tuple except cyclic rotations `(i_0, j, l)` of `(r, t) = ((2, 1, 1), (3, 4, 4))` with `u_0 = u_1 = u_2 = 0`, `db_{i_0} = 9`, `q_{i_0} = 0`, and `db_j + db_l ≤ 11 + q_j + q_l`. By `htrap_d1`, both `s ∈ {j, l}` satisfy `5 + q_s ≤ db_s`, so (swapping `j, l` if needed) `db_j = 5 + q_j` and `db_l ≤ 6 + q_l`. By `htrap_eq`, `∑_{x ∈ T'_{i_0}} |inM(x)| = 6`, `∑_{a ∈ T'_j} |inM(a)| = 15`, and `14 ≤ ∑_{a ∈ T'_l} |inM(a)|`. In `k5_kill_211`:
   - `T'_j` (`|T'_j| = 4`) hits its exact incoming-arc maximum `15`, so `inM(a) = PossJ(a)` for every `a ∈ T'_j`: in particular `mate(b) ∈ inM(a)` for all distinct `a, b ∈ T'_j`, and `mate(a) ∉ T'_j` (by looplessness).
   - `T'_{i_0}` (`|T'_{i_0}| = 3`) hits its exact strict incoming-arc maximum `6`, so `mate(y) ∈ inM(x)` for all distinct `x, y ∈ T'_{i_0}`.
   - `T'_l` (`|T'_l| = 4`) misses at most `1` arc from `∑ |PossL(a)| ≤ 15`.
   - Partition `T'_j` into `U_j = {a ∈ T'_j : mate(a) ∉ Tall}`, `E_0 = {a ∈ T'_j : mate(a) ∈ T'_{i_0}}`, and `E_l = {a ∈ T'_j : mate(a) ∈ T'_l}`:
     - `|U_j| ≤ 1`: if `a ≠ b ∈ U_j` with `a ≠ mate(w_j)`, then `a ∉ Rall` (since `mate(a) ∉ Tall`) so `|outM(a)| = 4`; trap closure on `T'_{i_0}, T'_j, T'_l` forces `outM(a) ⊆ (M \ Tall) \ {mate(a)}`, which has size `5 − 1 = 4`, hence `outM(a) = (M \ Tall) \ {mate(a)} ∋ mate(b)`, giving `a ∈ inM(mate(b))` alongside `mate(b) ∈ inM(a)`, contradicting antisymmetry (`hinM_antisym`).
     - `|E_0| ≤ 1`: if `a ≠ b ∈ E_0`, then `mate(b) ∈ inM(a)` (saturation of `T'_j`) and `a = mate(mate(a)) ∈ inM(mate(b))` (saturation of `T'_{i_0}`), contradicting antisymmetry.
     - `|E_l| ≤ 1`: if `a ≠ b ∈ E_l`, antisymmetry against `mate(b) ∈ inM(a)` and `mate(a) ∈ inM(b)` forces both `a ∈ PossL(mate(b)) \ inM(mate(b))` and `b ∈ PossL(mate(a)) \ inM(mate(a))`, producing `≥ 2` missing arcs in `T'_l`, contradicting `≤ 1`.
   - Hence `4 = |T'_j| ≤ |U_j| + |E_0| + |E_l| ≤ 3`, contradiction. Therefore `m ≥ 9` and **`|V| ≥ 3 + 2m ≥ 21`**. ∎

Lean: `RoommatesGraph/InterlockingTrapMin.lean` (`1,536` lines: `Roommates.card_ge_of_interlocking_trap_obstruction`, `Roommates.card_ge_of_interlocking_trap_obstruction_five`).

## 60. Combined relaxed-donation and interlocking multi-trap obstruction, and complete `K_{3, b, c}` / `a ≤ 4` tripartite classification (Theorem 62)

**Theorem 62 (Unified relaxed-donation + interlocking multi-trap obstruction and complete `K_{3, b, c}` / `a ≤ 4` tripartite classification) [LEAN + HAND].**

1. **Unified obstruction lemma (`not_isKStable_of_relaxed_interlocking_traps`, `not_graphBound_of_relaxed_interlocking_traps`):**
   Let `G` be a finite simple graph, `rank` a strict preference profile on `G`, and `k : ℕ`. Suppose there exist an injective cyclic `3`-party `b : Fin 3 → V`, a pad predicate `pad : V → Prop` disjoint from `b` (`hpb`), a pad-preserving fixed-point-free adjacency involution `mate` with `rank_x(mate(x)) = 1` (`hm`), and for each `r ∈ Fin 3` finite pad subsets `T_r`, `R_r`, `Don_r` satisfying:
   - *(Cyclic party & neighborhood closure):* `b_r ~ b_{r+1}`, `rank_{b_r}(b_{r+1}) + k ≤ rank_{b_r}(b_{r+2})`, `rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(b_r)` (`hbb`, `hb1`, `hb2`), and every neighbor of `b_r` or of a pad is in `B ∪ M` (`hbn`, `hpn`); every pad satisfies `k < rank_x(x)` (`hself`).
   - *(Trap, `R`, and donation sets):* `T_r ⊆ M` (`hT_pad`), `w ∈ R_r ⇒ w ∈ M ∧ mate(w) ∈ T_r` (`hR_sub`), cross-trap mate separation `r ≠ s ⇒ ∀ w ∈ R_r, mate(w) ∉ T_s` (`hR_mate_disj` — strictly weaker than pairwise disjointness `T_r ∩ T_s = ∅`), `w ∈ R_r ⇒ w ~ b_r ∧ rank_w(b_r) ≤ k` (`hR_good`), `rank_{b_r}(b_{r+1}) + k ≤ rank_{b_r}(w)` (`hR_low`); `Don_r ⊆ M` (`hDon_pad`) with `rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(w)` (`hDon_low`).
   - *(Top-`k` non-mate closure):* whenever `x ∈ M`, `x ~ y`, `y ≠ mate(x)`, and `rank_x(y) ≤ k`, either `y ∈ M ∧ k < rank_y(x)` or `y = b_r` with `x ∈ R_r ∪ Don_r` (`hlow`).
   - *(Trap blocking, relaxed trap closure, and no-hijack):* for every `r`, `w ∈ R_r`, and `a ∈ T_r`, `b_r ~ a`, `rank_{b_r}(a) + k ≤ rank_{b_r}(w)`, and `rank_a(b_r) + k ≤ rank_a(a)` (`hT_block`); for every `y ∈ M \ {mate(a)}` with `y ~ a` and `rank_y(a) ≤ k`, `mate(y) ∈ T_r ∨ y = mate(w)` (`hT_closed`); and for every `a ∈ T_r` adjacent to `b_{r+1}`, `rank_{b_{r+1}}(b_{r+2}) + k ≤ rank_{b_{r+1}}(a)` (`hT_no_hijack`).

   Then `G` admits **no `k`-stable matching** under `rank` (and hence `¬ GraphBound G k`).

   This single theorem strictly generalizes `not_isKStable_of_interlocking_traps` (Theorem 60a, taking `Don_r = ∅` and weakening `Disjoint (T_r) (T_s)` to `hR_mate_disj`), and generalizes `not_isKStable_of_party_relaxed` (Theorem 43.1, taking `T_r = R_r = ∅`) on instances satisfying `hpn` (`N(M) ⊆ B ∪ M`; note that `hpn` is omitted in Theorem 43.1 and is genuinely required here whenever `T_r ≠ ∅`).

2. **Exact settlement of `K_{3, 5, 5}` and `K_{3, 5, 6}` (`not_graphBound_completeTripartite_three_five_five_four`, `graphThreshold_completeTripartite_three_five_five`, `graphThreshold_completeTripartite_three_five_six`):**
   `¬ GraphBound K_{3, 5, 5} 4`, and consequently **`K(K_{3, 5, 5}) = 5`** and **`K(K_{3, 5, 6}) = 5`**.

3. **Complete zero-exception classification of `K_{3, b, c}` and all `a ≤ 4` complete tripartite graphs:**
   - For every `b, c ≥ 3`, **`K(K_{3, b, c}) = ⌊(min(b, c) + 5) / 2⌋`** (`graphThreshold_completeTripartite_three_eq`).
   - For **every** `b, c ≥ 1`, **`K(K_{3, b, c}) = ⌊(3 + b + c − max(3, b, c) + 2) / 2⌋`** (`graphThreshold_completeTripartite_three_eq_all`).
   - Every complete tripartite graph `K_{a, b, c}` (`1 ≤ a ≤ b ≤ c`) outside the seven one-parameter diagonal lines — **all of which now satisfy `a ≥ 5`** (`K_{a, a, a}`, `K_{a, a, a+1}`, `K_{a, a+2, a+2}`, `K_{a, a+2, a+3}` for odd `a ≥ 5`; `K_{a, a, a+1}`, `K_{a, a, a+2}`, `K_{a, a+1, a+1}` for even `a ≥ 6`) — satisfies `K(K_{a, b, c}) = (a + b) / 2` if `2 ∣ a ∧ 2 ∣ b ∧ b = c`, and `⌊(a + b + 2) / 2⌋` otherwise (`graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`).
   - In particular, **every** complete tripartite graph `K_{a, b, c}` with `1 ≤ a ≤ b ≤ c` and **`a ≤ 4`** satisfies this exact closed form with **zero exceptions** (`graphThreshold_completeTripartite_le_four_eq`).

**Proof of Part 1 (exact Lean proof in `RoommatesGraph/RelaxedTrapObstruction.lean`).**
Suppose for contradiction that `μ` is a `k`-stable matching. Let `D = {x ∈ M : μ(x) ≠ mate(x)}` be the set of displaced pads, `Good = {x ∈ D : rank_x(μ(x)) ≤ k}`, `Both = {x ∈ D : x ∈ Good ∧ mate(x) ∈ Good}`, and partition `D` into five pairwise disjoint subsets:
- `SD = {x ∈ D : μ(x) = x}` (unmatched displaced pads),
- `DR = {x ∈ Good : ∃ r, μ(x) = b_r}` (happy party-matched pads),
- `D_0 = {x ∈ D \ Good : ∃ r, μ(x) = b_r}` (unhappy party-matched pads),
- `E_0 = {x ∈ D \ Good : μ(x) ≠ x ∧ μ(x) ∈ D \ Good}` (unhappy–unhappy displaced pad pairs),
- `E_1 = {x ∈ D : μ(x) ∈ D ∧ (x ∈ Good ∨ μ(x) ∈ Good)}` (displaced pad pairs with at least one happy endpoint).

On `Fin 3`, define the party-index sets:
- `ActDonG = {r : μ(b_r) ∈ Don_r ∧ μ(b_r) ∈ Good}`,
- `ActDonNG = {r : μ(b_r) ∈ Don_r ∧ μ(b_r) ∉ Good}`,
- `ActTrap = {r : μ(b_r) ∈ R_r ∧ μ(b_r) ∉ Don_r}`,
- `NonR = {r : pad(μ(b_r)) ∧ μ(b_r) ∉ Don_r ∧ μ(b_r) ∉ R_r}`,
- `Vuln = {r : μ(b_r) = b_r ∨ μ(b_r) ∈ Don_r}`.

1. *Golden balance equation (`hgolden`).* By stability on `{x, mate(x)}` (`hm`), every `x ∈ D` has `x ∈ Good ∨ mate(x) ∈ Good`, so `2 |Good| = |D| + |Both|`. By `hlow`, if `x ∈ Good` and `μ(x) ∉ B`, then `μ(x) ∈ D \ Good`, so `μ` bijects `Good \ DR` with `E_1 \ Good` and hence `|E_1| = 2(|Good| − |DR|)`. Combining `|D| = |SD| + |DR| + |D_0| + |E_0| + |E_1|` with `2|Good| = |D| + |Both|` gives the exact balance
   `|SD| + |D_0| + |E_0| + |Both| = |DR|`.
   Moreover, `r ↦ μ(b_r)` gives exact bijections `ActDonG ⊔ ActTrap ≃ DR` (by `hR_good` and `hlow`) and `NonR ⊔ ActDonNG ≃ D_0`, so `|DR| = |ActDonG| + |ActTrap|` and `|D_0| = |NonR| + |ActDonNG|`. Finally, `mate` is a fixed-point-free involution on `D` and on `Both`, and `μ` is a fixed-point-free involution on `E_0` and swaps `E_1 ∩ Good` with `E_1 \ Good`, so `|D|`, `|E_0|`, `|E_1|`, and `|Both|` are all even.

2. *Union-trap pigeonhole bound without pairwise `T_r` disjointness (`hActTrap_bound`).* Split `ActTrap` into `ActTrapG = {r ∈ ActTrap : mate(μ(b_r)) ∈ Good}` and `ActTrapNG = {r ∈ ActTrap : mate(μ(b_r)) ∉ Good}`, and form the single union trap `U_NG = ⋃_{r ∈ ActTrapNG} T_r`, with `A_NG = D ∩ U_NG` and `W_NG = {y ∈ D : mate(y) ∈ U_NG}`:
   - `B_act = {mate(μ(b_r)) : r ∈ ActTrapG}` satisfies `|B_act| = |ActTrapG|`, `B_act ⊆ Both` (since `μ(b_r) ∈ Good` by `hR_good`), and **`B_act ∩ U_NG = ∅`** by `hR_mate_disj` (if `mate(μ(b_r)) ∈ T_s` for `r ∈ ActTrapG` and `s ∈ ActTrapNG`, then `r ≠ s`, contradicting `hR_mate_disj`).
   - On `A_NG` and `W_NG`, every `a ∈ A_NG` satisfies `a ∈ Good ∨ mate(a) ∈ Good`, giving the exact pair identity `|A_NG ∩ Good| + |W_NG ∩ Good| = |A_NG| + |A_NG ∩ Both|`.
   - No `a ∈ A_NG` lies in `SD`: if `a ∈ T_r` (`r ∈ ActTrapNG`) were single, `{b_r, a}` would `k`-block `μ` by `hT_block`.
   - `W_act_NG = {μ(b_r) : r ∈ ActTrapNG}` is a subset of `W_NG ∩ Good` of size `|ActTrapNG|` (by `hR_sub` and `hR_good`).
   - For every `a ∈ A_NG ∩ (E_1 \ Good)`, picking `r ∈ ActTrapNG` with `a ∈ T_r`, its partner `y = μ(a)` lies in `D ∩ Good` and is not in `W_act_NG` (since `μ(y) = a ∈ M` is not a party vertex). By `hT_closed`, either `mate(y) ∈ T_r ⊆ U_NG` or `y = mate(μ(b_r))`; the second branch is impossible because `y ∈ Good` whereas `r ∈ ActTrapNG` means `mate(μ(b_r)) ∉ Good`! Thus `μ` injects `A_NG ∩ (E_1 \ Good)` into `(W_NG ∩ Good) \ W_act_NG`, giving `|A_NG ∩ (E_1 \ Good)| + |ActTrapNG| ≤ |W_NG ∩ Good|`.
   - Covering `A_NG ⊆ (A_NG ∩ Good) ∪ (A_NG ∩ (E_1 \ Good)) ∪ (A_NG ∩ E_0) ∪ (A_NG ∩ D_0)` (since `A_NG ∩ SD = ∅`) and canceling `|A_NG ∩ Good| + |W_NG ∩ Good| = |A_NG| + |A_NG ∩ Both|` yields
     `|ActTrapNG| ≤ |A_NG ∩ Both| + |A_NG ∩ E_0| + |A_NG ∩ D_0|`.
   - Since `B_act ⊆ Both` is disjoint from `A_NG ∩ Both ⊆ U_NG`, adding `|ActTrapG| = |B_act|` gives `|ActTrap| ≤ |Both| + |E_0| + |A_NG ∩ D_0|`.

3. *Vulnerability key lemma (`hVuln_pred`) and `|Vuln| ≤ 1`.* If `r ∈ Vuln`, then `rank_{b_r}(b_{r+2}) + k ≤ rank_{b_r}(μ(b_r))` (by `hb2` if `μ(b_r) = b_r`, or `hDon_low` if `μ(b_r) ∈ Don_r`). Stability on `{b_{r+2}, b_r}` therefore forces `rank_{b_{r+2}}(μ(b_{r+2})) < rank_{b_{r+2}}(b_r) + k` (as `μ(b_{r+2}) ≠ b_r`). By `hb1`, `hb2`, `hDon_low`, and `hR_low` at `b_{r+2}`, its partner `μ(b_{r+2})` must be a pad outside `Don_{r+2} ∪ R_{r+2}`, so **`r + 2 ∈ NonR`**. Furthermore, if `μ(b_{r+2}) ∈ T_{r+1}`, then `hT_no_hijack` at `r + 1` gives `rank_{b_{r+2}}(b_r) + k ≤ rank_{b_{r+2}}(μ(b_{r+2}))`, contradicting the strict bound; hence **`μ(b_{r+2}) ∉ T_{r+1}`**. Since `Vuln ∩ NonR = ∅` and `r ↦ r + 2` injects `Vuln` into `NonR`, `2|Vuln| ≤ |Vuln| + |NonR| ≤ 3`, so **`|Vuln| ≤ 1`**.

4. *Case split on `|Vuln| ∈ {0, 1}`.*
   - **Case 1 (`Vuln = ∅`):** No party vertex is single or in `ActDon`, so `|ActDonG| = |ActDonNG| = 0`, `|DR| = |ActTrap|`, and `|D_0| = |NonR|`. Since `|A_NG ∩ D_0| ≤ |D_0|`, combining `hgolden` with `hActTrap_bound` gives `|SD| = 0`. Thus `|ActTrap| + |NonR| = |DR| + |D_0| = |D| − |E_0| − |E_1|` is **even**. On the other hand, `InB = Fin 3 \ (ActTrap ∪ NonR)` consists of party vertices matched to each other by `μ`, so `|InB|` is also **even** — contradicting `|InB| + |ActTrap| + |NonR| = 3`.
   - **Case 2 (`Vuln = {t}`):** By `hVuln_pred`, `t + 2 ∈ NonR` and `μ(b_{t+2}) ∉ T_{t+1}`. Vertex `b_{t+1}` is neither in `Vuln` nor matched to `b_t` (which is single or in `Don_t`) nor to `b_{t+2}` (which is matched to a pad), so `μ(b_{t+1})` is a pad outside `Don_{t+1}`, hence `t + 1 ∈ ActTrap ∪ NonR`. Also `ActDonG, ActDonNG ⊆ {t}` and `t, t + 2 ∉ ActTrap`.
     - *Subcase 2a (`t + 1 ∈ NonR`):* Then `ActTrap = ∅`, so `|DR| = |ActDonG| ≤ 1`, whereas `|D_0| ≥ |NonR| ≥ 2` (`t + 1, t + 2 ∈ NonR`), contradicting `hgolden` (`|D_0| ≤ |DR|`).
     - *Subcase 2b (`t + 1 ∈ ActTrap`):* Then `ActTrap = {t + 1}` and `NonR = {t + 2}`. If `t ∈ ActDonNG`, then `t ∉ ActDonG`, giving `|D_0| = 2 > 1 = |DR|`, contradicting `hgolden`; thus `ActDonNG = ∅`, `|D_0| = 1`, and `|DR| = |ActDonG| + 1 ≤ 2`. By `hgolden`, `|E_0| + |Both| ≤ 1`. Since `|E_0|` and `|Both|` are both even, `|E_0| = |Both| = 0`. Hence `ActTrapG = ∅` (`B_act ⊆ Both = ∅`), `ActTrapNG = {t + 1}`, and `U_NG = T_{t+1}`. Then `hActTrapNG_bound` forces `1 = |ActTrapNG| ≤ |A_NG ∩ D_0|`, so the unique element `μ(b_{t+2})` of `D_0` must belong to `U_NG = T_{t+1}` — contradicting `μ(b_{t+2}) ∉ T_{t+1}`! ∎

**Proof of Parts 2–3 (`K_{3, 5, 5}`, `K_{3, 5, 6}`, and complete `K_{3, b, c}` / `a ≤ 4` classification).**
Realize `K_{3, 5, 5}` on `Fin 13` with parts `P_0 = {0, 3, 4}` (`|P_0| = 3`), `P_1 = {1, 5, 6, 7, 8}` (`|P_1| = 5`), and `P_2 = {2, 9, 10, 11, 12}` (`|P_2| = 5`), party `b = (0, 1, 2)`, pads `M = {3, …, 12}` paired by `mate = {(3, 5), (4, 9), (6, 10), (7, 11), (8, 12)}`, single trap `T_0 = {6, 7, 8} ⊆ P_1`, `R_0 = {10}`, `Don_0 = {5, 9}`, and `T_1 = T_2 = R_1 = R_2 = Don_1 = Don_2 = ∅`. Set `k = 4` with the explicit neighbor preference lists (`k355List`):
- `0` (`deg = 10`): `[1, 6, 7, 8, 2, 11, 12, 10, 5, 9]` (`T_0 = {6, 7, 8}` at ranks `2..4`, `b_2 = 2` at `5`, `R_0 = {10}` at `8`, `Don_0 = {5, 9}` at `9, 10`)
- `1` (`deg = 8`): `[2, 3, 4, 9, 0, 10, 11, 12]` (`b_2 = 2` at `1`, `b_0 = 0` at `5`; non-adjacent to `T_0 ⊆ P_1`, so `hT_no_hijack` is vacuous!)
- `2` (`deg = 8`): `[0, 3, 4, 5, 1, 6, 7, 8]` (`b_0 = 0` at `1`, `b_1 = 1` at `5`)
- `3` (`deg = 10`): `[5, 10, 11, 12, 1, 2, 6, 7, 8, 9]`
- `4` (`deg = 10`): `[9, 5, 10, 11, 1, 2, 6, 7, 8, 12]`
- `5` (`deg = 8`): `[3, 0, 10, 12, 2, 4, 9, 11]`
- `6` (`deg = 8`): `[10, 3, 4, 9, 0, 2, 11, 12]`
- `7` (`deg = 8`): `[11, 3, 4, 9, 0, 2, 10, 12]`
- `8` (`deg = 8`): `[12, 3, 4, 9, 0, 2, 10, 11]`
- `9` (`deg = 8`): `[4, 0, 3, 5, 1, 6, 7, 8]`
- `10` (`deg = 8`): `[6, 0, 7, 8, 1, 3, 4, 5]`
- `11` (`deg = 8`): `[7, 5, 6, 8, 0, 1, 3, 4]`
- `12` (`deg = 8`): `[8, 4, 6, 7, 0, 1, 3, 5]`

Notice why neither pure relaxed donations nor pure multi-traps could settle `K_{3, 5, 5}` alone: the degree-`8` party vertices `1, 2` cannot donate any pads (`rank_1(0) = 5`, `5 + 4 = 9 > 8`), while the degree-`10` party vertex `0` has `2` donation slots (`5, 9` at ranks `9, 10`) plus `1` trapped slot (`10` at rank `8`, blocked by `T_0 = {6, 7, 8}` at ranks `2..4`). Together, those `3` slots reduce the `10`-pad top-`4` non-mate out-degree demand from `30` to `27`, which fits inside the `27` non-mate pad–pad edges of `K_{2, 4, 4}`! Every hypothesis of Part 1 is verified by kernel reduction (`decide`) on `Fin 13`, proving `¬ GraphBound K_{3, 5, 5} 4` (`not_graphBound_completeTripartite_three_five_five_four`). Combining with `K(K_{3, 5, 5}) ≤ ⌊(3 + 5 + 2) / 2⌋ = 5` and `K(K_{3, 5, 6}) ≤ 5` (Theorem 40) plus subgraph monotonicity `K_{3, 5, 5} ↪ K_{3, 5, 6}` gives **`K(K_{3, 5, 5}) = 5`** and **`K(K_{3, 5, 6}) = 5`**. Plugging these last two `a = 3` cases into Theorem 43j (`graphThreshold_completeTripartite_three_eq_of_ne`), Theorem 39 (`a = 1`), Theorem 41 (`a = 2`), and Theorem 43g (`graphThreshold_completeTripartite_eq_except_seven_lines`) immediately yields `graphThreshold_completeTripartite_three_eq`, `graphThreshold_completeTripartite_three_eq_all`, `graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`, and `graphThreshold_completeTripartite_le_four_eq`. ∎

Lean: `RoommatesGraph/RelaxedTrapObstruction.lean` (`1,412` lines: `Roommates.not_isKStable_of_relaxed_interlocking_traps`, `Roommates.not_graphBound_of_relaxed_interlocking_traps`, `Roommates.not_graphBound_completeTripartite_three_five_five_four`, `Roommates.graphThreshold_completeTripartite_three_five_five`, `Roommates.graphThreshold_completeTripartite_three_five_six`, `Roommates.graphThreshold_completeTripartite_three_eq`, `Roommates.graphThreshold_completeTripartite_three_eq_all`, `Roommates.graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`, `Roommates.graphThreshold_completeTripartite_le_four_eq`).

## 61. Cubic complements and `2k`-regular `(2k + 4)`-vertex graphs for `2 ≤ k ≤ 7` (Theorem 63)

**Theorem 63 (Pure Lean settlement of all `2k`-regular `(2k + 4)`-vertex graphs for `2 ≤ k ≤ 7`) [LEAN + HAND].**
Let `G` be a finite simple graph on `α` with `k ∈ ℕ`:

1. *(Elimination of `K_3 ⊔ K_3` for `2 ≤ k ≤ 9`, `k3k3_forces_ge_ten`, with corollaries `k3k3_forces_ge_nine`, `k3k3_forces_ge_six`.)* Suppose `2 ≤ k`, `|V(G)| = 2k + 4`, `G` is `2k`-regular (`∀ v, d_G(v) = 2k`), `p` is a strict preference profile on `G` admitting no `k`-stable matching, and `μ_0` is a maximum-cardinality `M_k`-matching (`IsMaxCardGoodMatching G p k μ_0`) whose unmatched set `U = {w : μ_0(w) = w}` induces `K_3 ⊔ K_3` (`U = {a, b, c} ⊔ {x, y, z}` with triangles `{a, b, c}` and `{x, y, z}` and no cross-edges). Then necessarily **`10 ≤ k`**.
2. *(Cubic complements for `2 ≤ k ≤ 7`, `graphBound_of_twoK_regular_order_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_order_add_four_le_seven`, with `_le_six` and `_le_five` corollaries.)* For every **`2 ≤ k ≤ 7`**, every `2k`-regular finite simple graph `G` on `|V(G)| = 2k + 4` vertices (equivalently, the complement `H^c` of any `3`-regular graph `H` on `2k + 4` vertices) satisfies `GraphBound G k` and **`K(G) ≤ k`**. Sharp at `k = 1`, where `K_3 ⊔ K_3 = K_{3,3}^c` is `2`-regular on `6 = 2·1 + 4` vertices and satisfies `K(K_3 ⊔ K_3) = 2 > 1` (Theorem 15, `two_le_graphThreshold_twoTrianglesGraph`).
3. *(Corollary: even-order `2k`-regular graphs with `|V| ≤ 2k + 4` for `2 ≤ k ≤ 7`, `graphBound_of_twoK_regular_even_card_le_add_four_le_seven`, `graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven`, with `_le_six` and `_le_five` corollaries.)* For every **`2 ≤ k ≤ 7`**, every even-order `2k`-regular finite simple graph `G` with `|V(G)| ≤ 2k + 4` satisfies `GraphBound G k` and **`K(G) ≤ k`**.

In particular, Theorem 63 settles purely in Lean (standard axioms only, zero SAT/LRAT, zero `native_decide`) all `6` cubic complements at `k = 2` (`n = 8`), all `21` at `k = 3` (`n = 10`), all **`94`** `8`-regular `12`-vertex graphs at `k = 4` (upgrading the former `88`-graph / `305`-orbit / `97.9M`-add LRAT proof of item 57 to a pure Lean theorem), all **`540`** `10`-regular `14`-vertex graphs (complements of the `509` connected + `31` disconnected `3`-regular `14`-vertex graphs, OEIS A002851 / A005638) at `k = 5` (directly eliminating the entire `10`-regular `14`-vertex class on the open `f(5)` frontier), all **`4,207`** `12`-regular `16`-vertex graphs (complements of the `4,060` connected + `147` disconnected `3`-regular `16`-vertex graphs, OEIS A002851 / A005638) at `k = 6`, and all **`42,110`** `14`-regular `18`-vertex graphs (complements of the `41,301` connected + `809` disconnected `3`-regular `18`-vertex graphs, OEIS A002851 / A005638) at `k = 7` — **`46,978`** cubic complements in total.

*Proof.* Let `G` be `2k`-regular on `|V(G)| = 2k + 4` vertices (`k ≥ 2`), and suppose for contradiction that a strict profile `p` admits no `k`-stable matching. Pick a maximum-cardinality `M_k`-matching `μ_0` (`IsMaxCardGoodMatching G p k μ_0`; every `M_k`-edge `{u, v}` satisfies `rank_u(v) ≤ k` and `rank_v(u) ≤ k`), which is in particular maximal (`IsMaxGoodMatching`), so by Theorem 20 (`even_minDeg_sub_four_unmatched_dichotomy`), its unmatched set `U = {w : μ_0(w) = w}` induces either `K_3 ⊔ K_3` (`|U| = 6`) or `K_3 ⊔ K_1` (`|U| = 4`). Two general tools are used throughout:
- *Perfect-matching blocker criterion (`perfect_matching_blocker_is_mk`):* in any `2k`-regular graph, if `μ` is a **perfect** matching (`∀ v, μ(v) ≠ v`), then every `k`-blocking pair `{u, v}` has `rank_u(v) + k ≤ rank_u(μ(u)) ≤ 2k`, hence `rank_u(v) ≤ k` and `rank_v(u) ≤ k`, i.e., `{u, v} ∈ M_k(p)`.
- *Single-edge / double-edge `M_k`-swaps (`swapOne_maxCard_good`, `swapTwo_maxGood`):* replacing a matched `M_k`-edge `{v, μ_0(v)}` by a cross-`M_k`-edge `{w, v}` (`w ∈ U`) yields another maximum-cardinality `M_k`-matching `μ_0'` with unmatched set `(U \ {w}) ∪ {μ_0(v)}`; replacing two matched `M_k`-edges `{x, y}, {z, w}` by two cross-`M_k`-edges `{x, w}, {y, z}` yields another maximal `M_k`-matching `μ_0'` with the **identical** unmatched set `U`.

**Part 1: Proof of (1) (`K_3 ⊔ K_3` forces `10 ≤ k`).**
Write `U = {a, b, c} ⊔ {x, y, z}` and `M = V \ U`, so `|M| = 2k - 2 ≥ 2`.
1. *Complete join between `U` and `M`:* every `w ∈ U` has degree `2` inside `U` and total degree `2k`, hence `|N(w) ∩ M| = 2k - 2 = |M|`, so every `w ∈ U` is adjacent to every `u ∈ M`.
2. *Zero cross-`M_k` edges between `U` and `M`:* if an `M_k`-edge `{w, v}` joined `w ∈ U` to `v ∈ M`, then `swapOne_maxCard_good` produces a maximum-cardinality `M_k`-matching `μ_0'` with unmatched set `U' = (U \ {w}) ∪ {μ_0(v)}` of size `6`. By Theorem 20, `G[U']` must also be `K_3 ⊔ K_3`, impossible since `μ_0(v) ∈ M` is adjacent to all `5` vertices of `U \ {w}` (degree `5 ≠ 2` in `G[U']`).
3. *Orientation of both triangles (`k3k3_not_both_unblocked`, `triangle_cyclic_or_unblocked`):* in any triangle `{p_1, p_2, p_3}`, either it is a cyclic `3`-party (ranks `1` forward and `k + 1` backward around the cycle) or some vertex `p_1` fails to `k`-block the opposite edge `{p_2, p_3}`. If *both* triangles have such unblocked vertices `p_1` (for `{p_2, p_3}`) and `q_1` (for `{q_2, q_3}`), then extending `μ_0` on `M` by `{p_2, p_3}` and `{q_2, q_3}` leaves only the two non-adjacent singles `p_1, q_1`: every `u ∈ M` keeps partner rank `≤ k`, there are no edges between the two triangles, and neither single `k`-blocks its own paired edge — yielding a `k`-stable matching, contradiction. Thus, swapping triangles and relabeling if needed, `{a, b, c}` is a cyclic `3`-party (`a → b → c → a`, ranks `1` forward and `k + 1` backward), and `{x, y, z}` satisfies `hxyz_safe`: either `{x, y, z}` is also a cyclic `3`-party (`y → z → x → y`) or `x` fails to `k`-block `{y, z}`.
4. *No `u ∈ M` ranks any `w ∈ U` in its top `k` (`k3k3_no_top_core`), giving `6 ≤ k`:* suppose `u ∈ M` satisfies `rank_u(p_1) ≤ k` or `rank_u(q_1) ≤ k` for some `p_1 ∈ {a, b, c}` and `q_1 ∈ {x, y, z}`, and let `v = μ_0(u) ∈ M`. Put `(r_1, r_2) = (u, v)` if `rank_u(p_1) ≤ k` and `(v, u)` otherwise. Form the **perfect matching** `μ` from `μ_0` by replacing `{r_1, r_2}` and `U` with the `4` edges `{p_1, r_1}, {p_2, p_3}, {q_1, r_2}, {q_2, q_3}`. Any `k`-blocking pair `{s_1, s_2}` of `μ` is an `M_k`-edge whose endpoints both have partner rank `> k`, forcing both endpoints into `{p_1, q_1, q_2, q_3, v}` — impossible, since there are no edges between `p_1` and `{q_1, q_2, q_3}`, no `M_k`-edges inside `U`, and no cross-`M_k` edges between `U` and `M`. Thus no `u ∈ M` ranks any `w ∈ U` in its top `k`. Already this forces `k ≤ |N(u) \ U| = 2k - 6`, i.e., `6 ≤ k`.
5. *Mate-edge gap (`k3k3_mate_gap`), `Q`-edge mate law (`k3k3_Q_mate`), and one-way rank-gap laws (`k3k3_oneWay_kill`, `k3k3_oneWay_kill_qswap`):*
   - For any matched pair `{u, v}` (`v = μ_0(u) ∈ M`), form the perfect matching `μ` replacing `{u, v}` and `U` by `{a, b}, {c, u}, {v, x}, {y, z}`. By `hxyz_safe`, no `M_k`-edge incident to `{a, b, c, y, z}` can `k`-block `μ`, nor can any cross-edge between `U` and `M`, leaving `{u, v}` as the unique possible `k`-blocking `M_k`-edge. Its blocking inequalities yield **`rank_u(v) + k ≤ rank_u(c)`** and **`rank_v(u) + k ≤ rank_v(x)`**.
   - For any non-mate `M_k`-edge `{u, q}` in `M` with mates `u' = μ_0(u)` and `q' = μ_0(q)`, form the perfect matching `μ` replacing `{u, u'}, {q, q'}` and `U` by the `5` edges `{u, q}, {a, b}, {c, u'}, {q', x}, {y, z}` (`swap5`). Again `u, q` have partner rank `≤ k` and `{a, b, c, x, y, z}` contribute no `k`-blocking `M_k`-edge, forcing `{u', q'}` to be the unique `k`-blocking `M_k`-edge; hence `{u', q'}` is also a non-mate `M_k`-edge with **`rank_{u'}(q') + k ≤ rank_{u'}(c)`** and **`rank_{q'}(u') + k ≤ rank_{q'}(x)`**.
   - For any one-way top-`k` arc `y' → v` in `M` (`rank_{y'}(v) ≤ k < rank_v(y')`, `y' ≠ μ_0(v)`) with mates `w' = μ_0(v)` and `x' = μ_0(y')`, form the perfect matching `μ` replacing `{v, w'}, {y', x'}` and `U` by `{a, b}, {c, x'}, {y', v}, {w', x}, {y, z}` (`k3k3_oneWay_kill`). Since `y'` has partner rank `≤ k` and no `M_k`-edge involves `U`, any `k`-blocking `M_k`-edge lies inside `{v, w', x'}`, and `{w', x'}` cannot be a `k`-blocking `M_k`-edge (otherwise `k3k3_Q_mate` would make `{v, y'}` an `M_k`-edge, contradicting `rank_v(y') > k`). Hence the blocking edge is either `{v, w'}` (giving `rank_v(w') + k ≤ rank_v(y')`) or `{v, x'}` (giving `IsQ(v, x') ∧ rank_v(x') + k ≤ rank_v(y')`). Splitting on `q = x'` (returning `IsQ(v, x')` immediately) and otherwise applying `swapTwo_maxGood` on `{v, w'}` and `{q, μ_0(q)}` (with `q ≠ y'` from `rank_v(q) ≤ k < rank_v(y')`) lifts this to any `q ∈ Qnbrs(v)`, yielding `rank_v(q) + k ≤ rank_v(y') ∨ IsQ(v, x')` (`k3k3_oneWay_kill_qswap`).
6. *`4`-vertex rank gap, mutual-bottom lower bound, and global double-counting (`k3k3_oriented_forces_ge_ten`):* rotating `{a, b, c}` cyclically (and applying `k3k3_Q_mate` twice) shows that for every `u ∈ M` and every `q ∈ T_u := {μ_0(u)} ∪ Qnbrs(u)`, **`rank_u(q) + k ≤ rank_u(t)` for all `4` distinct neighbors `t ∈ {a, b, c, x}` of `u`**. Since `d_G(u) = 2k`, `rank_add_card_le_of_le_all` forces `rank_u(q) ≤ k - 3` for all `|Qnbrs(u)| + 1` vertices in `T_u`, hence **`|Qnbrs(u)| ≤ k - 4`** for every `u ∈ M`.
   Furthermore, let `q_max ∈ T_u` maximize `rank_u` on `T_u`, with `r = rank_u(q_max) ≥ |Qnbrs(u)| + 1`. Then `r + k ≤ rank_u(t)` for all `t ∈ {a, b, c, x}`, so every neighbor `y'` of `u` in the `r - 1 ≥ |Qnbrs(u)|` rank positions `(k, r + k - 1]` either lies in `{y, z}` (at most `2` vertices), lies in `BotNbrs(u)`, or satisfies `y' → u` with `rank_u(y') < rank_u(q_max) + k`, in which case `k3k3_oneWay_kill*` forces `μ_0(y') ∈ Qnbrs(u)` (giving `μ_0(y') ∈ IP(u) := {q ∈ Qnbrs(u) : μ_0(q) → u}`). Thus **`|Qnbrs(u)| ≤ 2 + |BotNbrs(u)| + |IP(u)|`** for every `u ∈ M`.
   By `k3k3_Q_mate`, the involution `f(u, q) = (μ_0(q), μ_0(u))` maps `E_fwd = {(u, q) : q ∈ IP(u)}` injectively into the disjoint set `E_bwd = {(u, q) : q ∈ Qnbrs(u), u → μ_0(q)}`, giving **`2 ∑_{u ∈ M} |IP(u)| ≤ ∑_{u ∈ M} |Qnbrs(u)|`**. Meanwhile, each `u ∈ M` has `2k - 7` non-mate neighbors in `M` and `k - 1` non-mate top-`k` neighbors in `M` (Step 4). Summing the exact identity `1_{rank_u(v) ≤ k} + 1_{rank_v(u) ≤ k} + 1_{IsBot(u, v)} = 1 + 1_{IsQ(u, v)}` over all ordered adjacent non-mate pairs `(u, v)` in `M` gives
   **`(2k - 2) · 5 + ∑_{u ∈ M} |BotNbrs(u)| = ∑_{u ∈ M} |Qnbrs(u)|`**.
   Combining `∑ |Qnbrs| ≤ 2(2k - 2) + ∑ |BotNbrs| + ∑ |IP|` (doubled) with `2 ∑ |IP| ≤ ∑ |Qnbrs|` yields `∑ |Qnbrs| ≤ 4(2k - 2) + 2 ∑ |BotNbrs|`; substituting `∑ |BotNbrs| = ∑ |Qnbrs| - 5(2k - 2)` gives
   `(2k - 2) · 6 ≤ ∑_{u ∈ M} |Qnbrs(u)| ≤ (2k - 2)(k - 4)`.
   Cancelling `2k - 2 > 0` leaves `6 ≤ k - 4`, i.e., **`10 ≤ k`**.

**Part 2: Six structural laws for `K_3 ⊔ K_1` (valid for all `k ≥ 2`, `K3K1Ctx`).**
Now assume `|U| = 4` with `U = B ⊔ {d}`, where `B = {a, b, c}` is a triangle and `d` has no edges to `B`, and `M = V \ U` (`|M| = 2k`). By Theorem 25 (`no_isKStable_card_unmatched_k3_k1` in `EvenDense4Struct.lean`), after orienting the triangle so `a → b → c → a`, we have `rank_a(b) = rank_b(c) = rank_c(a) = 1`, `rank_a(c) = rank_b(a) = rank_c(b) = k + 1`, and **no `M_k`-edge joins `B` to `M`**. Moreover, `d` has `0` neighbors in `U` and degree `2k = |M|`, so **`d` is adjacent to every `v ∈ M`**.
For each `v ∈ M`, write `e_B(v) = |N(v) ∩ B| ∈ {0, 1, 2, 3}`, `e_U(v) = |N(v) ∩ U| = e_B(v) + 1 ∈ {1, 2, 3, 4}`, `adjB(v) :⇔ e_B(v) > 0`, and `Z = {v ∈ M : ¬adjB(v)}` (`e_U(v) = 1`; note `adj_of_mem_Z`: every `z ∈ Z` has `2k - 1` neighbors in `M`, so `z` is adjacent to every `w ∈ M \ {z}`). Define `R_d = {v ∈ M : rank_v(d) ≤ k}`, the non-mate `M_k`-relation `IsQ(y, z) :⇔ y, z ∈ M ∧ y ≠ μ_0(z) ∧ G.Adj y z ∧ rank_y(z) ≤ k ∧ rank_z(y) ≤ k` with `Qnbrs(v) = {w ∈ M : IsQ(v, w)}` and `deg_Q(v) = |Qnbrs(v)|`, and the mutual-bottom relation `IsBot(v, w) :⇔ v, w ∈ M ∧ v ≠ μ_0(w) ∧ G.Adj v w ∧ k < rank_v(w) ∧ k < rank_w(v)` with `BotNbrs(v) = {w ∈ M : IsBot(v, w)}` and `deg_Bot(v) = |BotNbrs(v)|`. Write `y → v` for a one-way top-`k` arc (`G.Adj y v ∧ rank_y(v) ≤ k < rank_v(y)`).
The following six matching-swap and counting laws hold for all `k ≥ 2` (proved for `a` and lifted to `B = {a, b, c}` by cyclic symmetry):

- **Law 1 (`no_top_B`):** For every `y ∈ M` and `u ∈ B` adjacent to `y`, **`rank_y(u) > k`**. Consequently, every `v ∈ M \ R_d` has all `e_U(v)` neighbors in `U` ranked strictly above `k`, so `e_U(v) ≤ k` (`eU_le_k_of_not_Rd`), while every `v ∈ M` satisfies `e_U(v) ≤ 2k - 1` (`eU_le_twoK_sub_one`).
  *Proof:* If `rank_y(a) ≤ k` with `x = μ_0(y)`, form the perfect matching `μ` replacing `{x, y}` and `U` by `{y, a}, {b, c}, {x, d}`. Any `k`-blocking pair of `μ` is an `M_k`-edge whose endpoints both have partner rank `> k`, forcing both endpoints into `{a, x, d}` (`y` has rank `≤ k`, `b` has rank `1`, `c` cannot block with `a` since `rank_a(c) = k + 1 > k`). There is no edge `{a, d}`, no `M_k`-edge `{a, x}`, and `{x, d}` is matched in `μ`. Contradiction.
- **Law 2 (`Rd_mate`, `not_Rd_of_adjB_pair`):** If `y ∈ R_d` and `adjB(x)` where `x = μ_0(y)`, then **`x ∈ R_d`** and **`rank_d(x) + k ≤ rank_d(y)`**. Consequently, if **both** `y` and `μ_0(y)` satisfy `adjB`, then **neither** lies in `R_d` (applying Law 2 in both directions gives `rank_d(x) + k ≤ rank_d(y)` and `rank_d(y) + k ≤ rank_d(x)`).
  *Proof:* Suppose `rank_y(d) ≤ k` and `x` is adjacent to `a`. Form the perfect matching `μ` replacing `{x, y}` and `U` by `{x, a}, {b, c}, {y, d}`. Any `k`-blocking pair is an `M_k`-edge inside `{a, x, d}`, leaving only `{x, d}`; since `μ(d) = y`, blocking gives `rank_x(d) ≤ k` (`x ∈ R_d`) and `rank_d(x) + k ≤ rank_d(y)`.
- **Law 3 (`Q_mate`):** If `IsQ(y, z)` with `x = μ_0(y)`, `w = μ_0(z)`, `adjB(x)`, and `x ∉ R_d`, then **`IsQ(x, w)`**, **`rank_x(w) + k ≤ rank_x(u)` for every `u ∈ B ∩ N(x)`**, and **`rank_w(x) + k ≤ rank_w(d)`**.
  *Proof:* Suppose `x` is adjacent to `a`, and form the perfect matching `μ` replacing `{x, y}, {z, w}` and `U` by `{y, z}, {x, a}, {b, c}, {w, d}`. Here `y, z` have partner rank `≤ k`, `b` has rank `1`, and `c` cannot block with `a`, forcing any `k`-blocking `M_k`-edge into `{a, x, w, d}`. Edges `{a, d}`, `{a, x}`, `{a, w}` fail, `{w, d}` is matched, and `{x, d}` fails since `rank_x(d) > k`. Thus the unique possible blocking edge is `{x, w}`, whose blocking conditions at `x` (matched to `a`) and `w` (matched to `d`) yield `IsQ(x, w)`, `rank_x(w) + k ≤ rank_x(a)`, and `rank_w(x) + k ≤ rank_w(d)`. Repeating for every `u ∈ B ∩ N(x)` gives all three inequalities.
- **Law 4 (`Rd_Q_killer`):** If `y ∈ R_d`, `IsQ(μ_0(y), z)`, and `adjB(w)` where `w = μ_0(z)`, then **`w ∈ R_d`** and **`rank_d(w) + k ≤ rank_d(y)`**.
  *Proof:* Put `x = μ_0(y)` and suppose `w` is adjacent to `a`. Form the perfect matching `μ` replacing `{x, y}, {z, w}` and `U` by `{x, z}, {y, d}, {w, a}, {b, c}`. Since `x, z, y` have partner rank `≤ k`, any `k`-blocking `M_k`-edge lies inside `{a, w, d}`, leaving only `{w, d}`, which gives `w ∈ R_d` and `rank_d(w) + k ≤ rank_d(y)`.
- **Law 5 (Exact mutual-bottom double-count and degree caps):**
  - *Exact `U`-counts and `|Z| ≤ 2` (`sum_eB_and_Z`):* each `u ∈ B` has degree `2` in `U` and `2k` in `G`, hence `2k - 2` neighbors in `M`. Summing over `B` gives `∑_{v ∈ M} e_B(v) = 6k - 6`, `∑_{v ∈ M} e_U(v) = 8k - 6`, and `∑_{v ∈ M} (4 - e_U(v)) = 6`. Every `z ∈ Z` has `4 - e_U(z) = 3`, so **`|Z| ≤ 2`** (and if `|Z| = 2`, every `v ∈ M \ Z` has `e_U(v) = 4`).
  - *Exact global double-count (`double_count_bot`, corollary `double_count`):* each `v ∈ M` has `k - 1 - 1_{v ∈ R_d}` non-mate top-`k` neighbors in `M` (Law 1), giving `2k(k - 1) - |R_d|` directed non-mate top-`k` arcs in `M`. Meanwhile, the number of ordered adjacent non-mate pairs in `M` is `∑_{v ∈ M} (|N(v) ∩ M| - 1) = (4k^2 - 2k) - (8k - 6) = 4k^2 - 10k + 6`. Every ordered adjacent non-mate pair `(v, w)` in `M` satisfies the exact identity `1_{rank_v(w) ≤ k} + 1_{rank_w(v) ≤ k} + 1_{IsBot(v, w)} = 1 + 1_{IsQ(v, w)}`. Summing over all `(v, w)` yields the **exact identity**
    **`6k - 6 + ∑_{v ∈ M} deg_Bot(v) = ∑_{v ∈ M} deg_Q(v) + 2|R_d|`**
    (and in particular `6k - 6 ≤ ∑_{v ∈ M} deg_Q(v) + 2|R_d|`).
  - *Pure-Good degree cap (`pureGood_props`, `pureGood_U_gap`):* call `v ∈ M` *Pure-Good* if both `v` and `v' = μ_0(v)` satisfy `adjB`. By Law 2, `v, v' ∉ R_d`. Applying Law 3 twice across `{v, v'}` and `{q, μ_0(q)}` shows that for every `q ∈ Qnbrs(v)`, `q, μ_0(q) ∉ R_d`, `rank_v(q) + e_B(v) ≤ k + 1`, and if `adjB(q)` then `rank_v(q) + k ≤ rank_v(u)` for all `u ∈ U ∩ N(v)` (hence `rank_v(q) + e_U(v) ≤ k + 1`). Moreover, if `Qnbrs(v) ≠ ∅`, picking `q ∈ Qnbrs(v)` and applying `swapTwo_maxGood` to `{v', v}` and `{q, μ_0(q)}` turns `{v, v'}` into a `Q`-edge of `μ_0'` while keeping `U` unchanged, and Law 3 in `μ_0'` yields `rank_v(v') + k ≤ rank_v(u)` for all `u ∈ U ∩ N(v)` (`pureGood_U_gap`, giving `rank_v(v') + e_U(v) ≤ k + 1`). Thus the `deg_Q(v) + 1` distinct vertices `{v'} ∪ Qnbrs(v)` have distinct `v`-ranks in `{1, ..., k + 2 - e_U(v)}` (and in `{1, ..., k + 1 - e_U(v)}` when every `q ∈ Qnbrs(v)` satisfies `adjB(q)`), proving:
    - **`deg_Q(v) = 0 ∨ deg_Q(v) + e_U(v) ≤ k + 1`**, and
    - **if `∀ q ∈ Qnbrs(v), adjB(q)`, then `deg_Q(v) = 0 ∨ deg_Q(v) + e_U(v) ≤ k`**.
  - *`Z`-vertex degree cap (`Z_mateGood_degQ_bound`) and swap-to-Pure-Good cap (`degQ_add_eU_le_of_Qnbr_pg`):* if `z ∈ M` has mate `x = μ_0(z)` with `adjB(x)` and `x ∉ R_d`, then Law 3 maps `Qnbrs(z)` injectively (via `μ_0`) into `Qnbrs(x)` with `rank_x(μ_0(q)) + e_B(x) ≤ k + 1`, and if `Qnbrs(z) ≠ ∅`, `swapTwo_maxGood` plus Law 3 also gives `rank_x(z) + e_B(x) ≤ k + 1`, forcing **`deg_Q(z) = 0 ∨ deg_Q(z) + e_U(x) ≤ k + 1`**. Moreover, if `x ∈ M` has `adjB(x)` and at least one `Q`-neighbor `q_0' ∈ Qnbrs(x)` whose mate pair `{q_0', μ_0(q_0')}` is Pure-Good, then a single `Q`-swap of `{μ_0(x), x}` with `{q_0', μ_0(q_0')}` makes `x` Pure-Good without reducing `deg_Q(x)` or changing `e_U(x)`, forcing **`deg_Q(x) + e_U(x) ≤ k + 1`** (`degQ_add_eU_le_of_Qnbr_pg`).
- **Law 6 (Sharpened one-way rank-gap laws, `deg_Bot` lower bounds at Pure-Good and `Z` vertices, involution bound, and top-`k` partition):**
  - *One-way rank-gap (`oneWay_kill_wB`, `oneWay_kill_wB_qswap`, alongside `oneWay_kill*` / `oneWay_Rd_kill*`):* let `{v, w}` and `{y, x}` be distinct mate pairs in `M` with a one-way arc `y → v` (`rank_y(v) ≤ k < rank_v(y)`), `v, w ∉ R_d`, `adjB(w)`, and either `adjB(v)` or `(adjB(y) ∧ y ∉ R_d)`.
    - Say `w` is adjacent to `a`, and form the perfect matching replacing `{v, w}, {y, x}` and `U` by `{y, v}, {w, a}, {b, c}, {x, d}` (`oneWay_kill_wB_a`, lifted to `B` in `oneWay_kill_wB`). Here `y, b` have partner rank `≤ k`, `c` cannot block with `a`, `{a, d}` and `{v, d}` fail (since `v ∉ R_d`), and `{w, x}` cannot be an `M_k`-edge (otherwise Law 3 from either `adjB(v), v ∉ R_d` or `adjB(y), y ∉ R_d` would force `IsQ(v, y)`, contradicting `rank_v(y) > k`). Thus any `k`-blocking `M_k`-edge is either `{v, w}` (giving `rank_v(w) + k ≤ rank_v(y)`) or `{v, x}` (giving `IsQ(v, x) ∧ rank_v(x) + k ≤ rank_v(y)`).
    - For any `q ∈ Qnbrs(v)` with `adjB(q)`, `q ∉ R_d`, and `q ≠ x`, applying `swapTwo_maxGood` to `{w, v}` and `{q, μ_0(q)}` lifts this to **`rank_v(q) + k ≤ rank_v(y) ∨ (IsQ(v, x) ∧ rank_v(x) + k ≤ rank_v(y))`** (`oneWay_kill_wB_qswap`).
  - *Sharpened `deg_Bot` lower bound at Pure-Good vertices (`degBot_of_Sgood`, exact `W2_out` cancellation):* let `v ∈ M` be Pure-Good and let `S ⊆ Qnbrs(v)` satisfy `∀ q ∈ S, adjB(q)`. If `S ≠ ∅`, set `T = {μ_0(v)} ∪ S` (`|T| = |S| + 1`) and `r = max_{q ∈ T} rank_v(q)`. By `pureGood_U_gap`, `r + k ≤ rank_v(u)` for every `u ∈ U ∩ N(v)`, so all `r - 1` neighbors `y` of `v` with `k < rank_v(y) ≤ r + k - 1` lie in `M \ {μ_0(v)}`. Every such `y` satisfies `rank_v(y) < rank_v(q_max) + k`, so if `y` is not a `Bot`-neighbor of `v` (i.e., `y → v`), then `oneWay_kill_wB*` forces `x = μ_0(y) ∈ Qnbrs(v)` with `rank_v(x) + k ≤ rank_v(y) < r + k`, hence `rank_v(x) < r`! Any such `x` lying outside `S` (`W2_out`) is disjoint from `T` and has rank `< r`, so enlarging `T` to `T' = T ∪ W2_out` forces `r ≥ |T'| = |S| + 1 + |W2_out|`, **cancelling `|W2_out|` identically** and eliminating the `Z \ R_d` error term altogether:
    **`|S| ≤ deg_Bot(v) + #{x ∈ S : μ_0(x) → v}`**.
  - *`deg_Bot` lower bound at `Z`-vertices (`degBot_at_Z`):* let `z ∈ Z` have mate `x = μ_0(z)` with `adjB(x)` and `x ∉ R_d` (so `z ∉ R_d` by Law 2), and let `S ⊆ Qnbrs(z)` satisfy `∀ q ∈ S, adjB(q) ∧ q ∉ R_d`. Using `mate_d_gap` and Law 3, `r = max_{q ∈ {x} ∪ S} rank_z(q)` satisfies `r + k ≤ rank_z(d)`. Applying `oneWay_kill_wB*` to every `y → z` with `k < rank_z(y) < r + k` and `adjB(y) ∧ y ∉ R_d` (with the same `T' = T ∪ W2_out` cancellation) yields:
    **`|S| ≤ deg_Bot(z) + #{w ∈ S : adjB(μ_0(w)) ∧ μ_0(w) ∉ R_d ∧ μ_0(w) → z} + #{y ∈ M \ {z, x} : y → z ∧ (y ∈ Z ∪ R_d)}`**.
  - *Involution bound (`two_mul_sum_IP_le`):* for any `μ_0`-invariant subset `P ⊆ M` of Pure-Good vertices, Law 3 shows the involution `φ(v, x) = (μ_0(x), μ_0(v))` preserves `E = {(v, x) ∈ P × P : IsQ(v, x)}`. Since `μ_0(x) → v` and its image `v → μ_0(x)` cannot both hold,
    **`2 ∑_{v ∈ P} #{x ∈ Qnbrs(v) ∩ P : μ_0(x) → v} ≤ ∑_{v ∈ P} |Qnbrs(v) ∩ P|`**.
  - *Top-`k` partition (`top_partition_card`):* for any `u ∈ M` and any disjoint partition `M = P_1 ⊔ P_2` with `μ_0(u) ∈ P_2`, Law 1 partitions the `k` top-`k` neighbors of `u` into `{μ_0(u)}`, `{d}` (if `u ∈ R_d`), `Qnbrs(u) ∩ P_1`, one-way arcs `ow(u → P_1) = {w ∈ P_1 : u → w}`, and `out(u, P_2 \ {μ_0(u)})`, giving
    **`1 + 1_{u ∈ R_d} + |Qnbrs(u) ∩ P_1| + |ow(u → P_1)| + |out(u, P_2 \ {μ_0(u)})| = k`**.

**Part 3: Elimination of `K_3 ⊔ K_1` for `2 ≤ k ≤ 7` by `|Z| ∈ {0, 1, 2}` (`elim_le_seven`).**
- **Case `|Z| = 0` (`elim_Z0`):** every `v ∈ M` is Pure-Good with `e_U(v) ≥ 2` and `R_d = ∅`, so `pureGood_props` gives `deg_Q(v) = 0 ∨ deg_Q(v) + e_U(v) ≤ k`. For `k = 2`, `deg_Q ≡ 0`, contradicting `6k - 6 = 6 ≤ 0`; for `k = 3`, `deg_Q(v) ≤ 4 - e_U(v)` sums to `≤ 6 < 12`; for `k = 4, 5`, `deg_Q(v) + e_U(v) ≤ k` sums over `|M| = 2k` to `∑ deg_Q ≤ 2k^2 - (8k - 6)` (`= 6 < 18` at `k = 4`, `= 16 < 24` at `k = 5`). For **`k ∈ {6, 7}`**, the same sum yields `∑_M deg_Q ≤ 30` (`k = 6`) or `48` (`k = 7`), while `degBot_of_Sgood` (with `S = Qnbrs(v)`) summed over `M` and `two_mul_sum_IP_le` (with `P = M`) give `∑_M deg_Q ≤ 2 ∑_M deg_Bot`; substituting `double_count_bot` (`6k - 6 + ∑_M deg_Bot = ∑_M deg_Q`) forces `12k - 12 ≤ ∑_M deg_Q`: **`60 ≤ 30`** (`k = 6`) and **`72 ≤ 48`** (`k = 7`), contradiction.
- **Case `|Z| = 1` (`elim_Z1`):** write `Z = {z_0}`, `x_0 = μ_0(z_0) ∉ Z`, and `M' = M \ {z_0, x_0}` (all Pure-Good, so `R_d ⊆ {z_0, x_0}`).
  - *Subcase `R_d ≠ ∅` (`x_0 ∈ R_d` by Law 2):* for every `v ∈ M'`, `v ∉ R_d` and `Qnbrs(v) ∩ {z_0, x_0} = ∅` (by Law 4 from `x_0 ∈ R_d` and `pureGood_props` forbidding `Q`-neighbors in `R_d`), so `deg_Q(z_0) = deg_Q(x_0) = 0` and every `v ∈ M'` satisfies `deg_Q(v) = 0 ∨ deg_Q(v) + e_U(v) ≤ k`. Since `|R_d| ≤ 2`, `6k - 6 ≤ ∑_{M'} deg_Q + 4` fails for `k ∈ {2, 3, 4, 5}` (`k = 2`: `6 ≤ 4`; `k = 3`: `12 ≤ 3 + 4`; `k = 4`: `18 ≤ 3 + 4`; `k = 5`: `24 ≤ 11 + 4`). For **`k ∈ {6, 7}`**, `∑_{M'} deg_Q ≤ 23` (`k = 6`) or `39` (`k = 7`). Summing the sharpened `degBot_of_Sgood` (with no `Z \ R_d` error term!) on `M'` with `S = Qnbrs(v) ⊆ M'` and applying `two_mul_sum_IP_le` on `M'` gives `∑_{M'} deg_Q ≤ 2 ∑_{M'} deg_Bot ≤ 2 ∑_M deg_Bot`; substituting `double_count_bot` (`6k - 6 + ∑_M deg_Bot = ∑_{M'} deg_Q + 2|R_d| ≤ ∑_{M'} deg_Q + 4`) forces `12k - 12 - 8 ≤ ∑_{M'} deg_Q`: **`52 ≤ 23`** (`k = 6`) and **`64 ≤ 39`** (`k = 7`), contradiction.
  - *Subcase `R_d = ∅` (`x_0 ∉ R_d`, so `z_0 ∉ R_d` by Law 2):* by Law 3 and `Z_mateGood_degQ_bound`, `μ_0` bijects `Qnbrs(z_0)` with `Qnbrs(x_0)` (`deg_Q(x_0) = deg_Q(z_0)` and `deg_Q(z_0) + e_U(x_0) ≤ k + 1`), while every `v ∈ M'` satisfies `deg_Q(v) = 0 ∨ deg_Q(v) + e_U(v) ≤ k + 1_{v ∈ Qnbrs(z_0)}`. Summing over `M = {z_0, x_0} ∪ M'` kills `k ∈ {2, 3, 4, 5}` (`k = 2`: `∑_M deg_Q ≤ 3 < 6`; `k = 3`: `≤ 5 < 12`; `k = 4`: `≤ 10 < 18`; `k = 5`: `≤ 21 < 24`). For **`k ∈ {6, 7}`**, `∑_{M'} deg_Q ≤ 26` (`k = 6`) or `43` (`k = 7`), and `top_partition_card` on `M = M' ⊔ {z_0, x_0}` gives `deg_Q(z_0) + |ow(z_0 → M')| ≤ k - 1` and `deg_Q(z_0) + |ow(x_0 → M')| ≤ k - 1`. Summing `degBot_of_Sgood` with `S_v = Qnbrs(v) \ {z_0}` over `M'`, using `∑_{M'} |Qnbrs(v) ∩ M'| = ∑_{M'} deg_Q - 2 deg_Q(z_0)` and `two_mul_sum_IP_le` on `M'`, yields `∑_{M'} deg_Q ≤ 2 ∑_{M'} deg_Bot + 2|ow(z_0 → M')| + 2|ow(x_0 → M')|`; substituting `double_count_bot` (`6k - 6 + ∑_M deg_Bot = 2 deg_Q(z_0) + ∑_{M'} deg_Q`) gives `12k - 12 ≤ ∑_{M'} deg_Q + 4 deg_Q(z_0) + 2|ow(z_0 → M')| + 2|ow(x_0 → M')| ≤ ∑_{M'} deg_Q + 4(k - 1)`: **`60 ≤ 26 + 20 = 46`** (`k = 6`) and **`72 ≤ 43 + 24 = 67`** (`k = 7`), contradiction.
- **Case `|Z| = 2`, non-mates (`elim_Z2_nonmates`):** write `Z = {z_1, z_2}` with distinct mates `x_1 = μ_0(z_1)`, `x_2 = μ_0(z_2)`, `S_4 = {z_1, x_1, z_2, x_2}`, and `M'' = M \ S_4` (all Pure-Good, `|M''| = 2k - 4`). By `eU_eq_four_of_Z2`, every `v ∈ M \ Z` has `e_U(v) = 4`, killing `k = 2` (`4 ≤ 2k - 1 = 3`) and `k = 3` (`4 ≤ k = 3`) immediately. For `4 ≤ k ≤ 7`, `R_d ⊆ S_4`. Write `A_i = Qnbrs(z_i) ∩ M''`, `B_i = Qnbrs(x_i) ∩ M''`, `t_i = |A_i|`, `c_i = |A_i ∩ B_i|`, `qow_i = |B_i ∩ ow(z_i → M'')|`, and `q_S(u) = |Qnbrs(u) ∩ S_4|`.
  Summing the sharpened `degBot_of_Sgood` with `S_v = Qnbrs(v) \ {z_1, z_2}` over `M''` and applying `two_mul_sum_IP_le` on `M''` yields `z2_M''_two_bot`:
  **`∑_{M''} deg_Q + |B_1| + |B_2| ≤ 2 ∑_{M''} deg_Bot + t_1 + t_2 + 2(qow_1 + qow_2)`**
  (with NO `ow(x_i → M'')` terms, because `W2_out` cancellation removed the `Z \ R_d` bucket!). Moreover, whenever `x_i ∉ R_d`, `degBot_at_Z` at `z_i` (using `B_i = μ_0(A_i)` and disjointness of `A_i ∩ B_i`, `B_i ∩ ow(z_i → M'')`, and `{y ∈ B_i : y → z_i}`) yields `z2_bot_bound`:
  **`|S| + c_i + qow_i ≤ |B_i| + deg_Bot(z_i) + 1_{z_j → z_i} + 1_{x_j ∈ R_d ∧ x_j → z_i}`**
  for any `S ⊆ Qnbrs(z_i) ∩ (M'' ∪ {x_j})` with `∀ q ∈ S, adjB(q) ∧ q ∉ R_d`. Meanwhile, `∑_{M''} deg_Q ≤ (2k - 4)(k - 4) + t_1 + t_2` (`= 0, 6, 16, 30` plus `t_1 + t_2` for `k = 4, 5, 6, 7`). Split on `g = |{x_1, x_2} \ R_d| ∈ {0, 1, 2}`:
  - *`g = 0` (`x_1, x_2 ∈ R_d`, `|R_d| ≤ 4`, `z2_g0_arith`):* `t_1 = t_2 = |B_1| = |B_2| = qow_1 = qow_2 = 0` and `∑_{S_4} q_S ≤ 8`, so `double_count_bot` + `z2_M''_two_bot` gives `12k - 12 ≤ ∑_{M''} deg_Q + 2 ∑_{S_4} q_S + 4|R_d|`, failing for `4 ≤ k ≤ 7` (`k = 6`: `60 ≤ 48`; `k = 7`: `72 ≤ 62`).
  - *`g = 1` (wlog `x_1 ∈ R_d`, `x_2 ∉ R_d` by `wlog`, `|R_d| ≤ 2`, `z2_g1_arith`):* `t_1 = |B_1| = qow_1 = 0`, `|B_2| = t_2`, `t_2 + q_{21} = deg_Q(z_2) ≤ k - 3` (where `q_{21} = 1_{IsQ(z_2, x_1)}`), and `z2_bot_bound` at `z_2` (with `S = A_2`, `|S| = t_2`) cancels `2 qow_2` against `2 deg_Bot(z_2)` (with `q_{21} + 1_{x_1 → z_2} ≤ 1`, `1_{z_1 → z_2} ≤ 1`, `q_{xx}, q_{12} ≤ 1`), closing all `4 ≤ k ≤ 7` (`k = 6`: `60 ≤ 51`; `k = 7`: `72 ≤ 70`).
  - *`g = 2` (`x_1, x_2 ∉ R_d`, `R_d = ∅`):* `|B_i| = t_i`, `IsQ(z_1, x_2) ↔ IsQ(z_2, x_1)` (`q_{12}`), `q_{zz} = 1_{IsQ(z_1, z_2)} ≤ q_{xx} = 1_{IsQ(x_1, x_2)}` (by Law 3), `t_i + q_{zz} + q_{12} = deg_Q(z_i) ≤ k - 3`, and `degQ_add_eU_le_of_Qnbr_pg` at `x_i` (whenever `t_i > 0`, and directly when `t_i = 0`) forces **`t_i + q_{12} + q_{xx} ≤ k - 3`**. For `k ∈ {4, 5}`, `double_count_bot` alone fails (`z2_g2_low_arith`). For `k ∈ {6, 7}`, apply `z2_bot_bound` at both `z_1, z_2` with `S_i = A_i ∪ {x_j | IsQ(z_i, x_j)}` (`|S_i| = t_i + q_{12}`), cancelling `2(qow_1 + qow_2)` against `2(deg_Bot(z_1) + deg_Bot(z_2))` and noting `1_{z_2 → z_1} + 1_{z_1 → z_2} + q_{zz} ≤ 1` (`z2_g2_arith`):
    - if `q_{xx} + q_{12} ≥ 1`, this immediately contradicts `k ∈ {6, 7}` (**`60 ≤ 44`** at `k = 6`, **`72 ≤ 68`** at `k = 7`);
    - if `q_{xx} = q_{12} = q_{zz} = 0`, `z2_disj_AB` proves **`A_1 ∪ B_1` and `A_2 ∪ B_2` are disjoint inside `M''`** (otherwise a single `Q`-swap creates `IsQ(z_1, x_2)` or `IsQ(x_1, x_2)`), so `|A_1 ∪ B_1| + |A_2 ∪ B_2| ≤ |M''| = 2k - 4`, i.e., `2 t_1 + 2 t_2 ≤ 2k - 4 + c_1 + c_2` (`two_mul_add_two_mul_le`), cancelling `c_1 + c_2` in `z2_bot_bound` to give **`60 ≤ 40`** (`k = 6`) and **`72 ≤ 60`** (`k = 7`), contradiction!
- **Case `|Z| = 2`, mates (`elim_Z2_mates`):** write `Z = {z_1, z_2}` with `μ_0(z_1) = z_2`, and `M' = M \ {z_1, z_2}` (`|M'| = 2k - 2`, all Pure-Good with `e_U(v) = 4`). Again `k ≤ 3` is immediate (`4 = e_U(v) ≤ k`), and `R_d ⊆ {z_1, z_2}`.
  - If `deg_Q(z_1) = deg_Q(z_2) = 0`, every `v ∈ M'` has `deg_Q(v) ≤ k - 4`, so `∑_{M'} deg_Q ≤ (2k - 2)(k - 4)`. Applying `degBot_of_Sgood` + `two_mul_sum_IP_le` on `M'` gives `∑_{M'} deg_Q ≤ 2 ∑_{M'} deg_Bot ≤ 2 ∑_M deg_Bot`, and substituting `double_count_bot` forces `12k - 12 ≤ (2k - 2)(k - 4) + 4|R_d| ≤ (2k - 2)(k - 4) + 8`, failing for all `4 ≤ k ≤ 7` (`k = 6`: `60 ≤ 28`; `k = 7`: `72 ≤ 44`), contradiction.
  - If `R_d ≠ ∅`, say `z_1 ∈ R_d`: Law 4 forbids any `Q`-edge from `z_2 = μ_0(z_1)` to `M'`, so `deg_Q(z_2) = 0`; and Law 3 applied to any `q ∈ Qnbrs(z_1) ⊆ M'` would produce a `Q`-edge from `μ_0(q)` to `z_2`, so `deg_Q(z_1) = 0`, reducing to the previous bullet.
  - If `R_d = ∅` and (wlog) `Qnbrs(z_1) ≠ ∅`, pick `q ∈ Qnbrs(z_1)` (`q ∈ M'`, mate `q' = μ_0(q) ∈ M'`). Applying Law 3 to `IsQ(q, z_1)` (with `adjB(q')`, `q' ∉ R_d`) gives `IsQ(q', z_2)`. Now apply `swapTwo_maxGood` to the two mate pairs `{z_1, z_2}` and `{q, q'}` via the two `Q`-edges `{z_1, q}` and `{z_2, q'}`: this yields a new maximal `M_k`-matching `μ_0'` with the **identical** unmatched set `U` (hence identical `Z = {z_1, z_2}`), in which `μ_0'(z_1) = q ≠ z_2` — reducing directly to `elim_Z2_nonmates`!

**Part 4: Proof of (2) and (3).**
For `2 ≤ k ≤ 7` and `|V(G)| = 2k + 4`, combining Theorem 20 (`even_minDeg_sub_four_unmatched_dichotomy`), Part 1 (`k3k3_forces_ge_ten`, impossible for `k ≤ 9`), and Part 3 (`elim_le_seven`) establishes `GraphBound G k` (`graphBound_of_twoK_regular_order_add_four_le_seven`). Finally, for any even-order `2k`-regular graph with `|V(G)| ≤ 2k + 4` and `2 ≤ k ≤ 7`: if `|V(G)| = 0`, the empty matching is trivially `k`-stable; otherwise `V(G)` is nonempty, so `2k`-regularity and simplicity give `2k + 1 ≤ |V(G)|`, and parity forces `|V(G)| ∈ {2k + 2, 2k + 4}`. If `|V(G)| = 2k + 2`, every vertex has degree `2k = |V(G)| - 2`, so `G^c` is `1`-regular (hence claw-free), and Theorem 20 (`graphBound_of_even_minDeg_sub_four_clawFree`) gives `GraphBound G k`; if `|V(G)| = 2k + 4`, Part (2) applies (`graphBound_of_twoK_regular_even_card_le_add_four_le_seven`). `□`

Lean: `RoommatesGraph/CubicComplementBound.lean` (`7,716` lines: `Roommates.k3k3_forces_ge_ten`, `Roommates.k3k3_forces_ge_nine`, `Roommates.k3k3_forces_ge_six`, `Roommates.graphBound_of_twoK_regular_order_add_four_le_seven`, `Roommates.graphThreshold_le_of_twoK_regular_order_add_four_le_seven`, `Roommates.graphBound_of_twoK_regular_even_card_le_add_four_le_seven`, `Roommates.graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven`, plus `_le_six` and `_le_five` corollaries).
