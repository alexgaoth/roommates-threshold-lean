# Roommates stability thresholds in Lean 4

[![build](https://github.com/alexgaoth/roommates-threshold-lean/actions/workflows/build.yml/badge.svg)](https://github.com/alexgaoth/roommates-threshold-lean/actions/workflows/build.yml)

Two results on the approximate stability of Fanelli and Moscardelli (ECAI 2025), with Lean 4
proofs. No SAT solver, no case enumeration and no `native_decide` in the proofs. Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

**Part 1. Complete graphs: exact `K(N)` for every `N ≥ 1`** (upper bound for `N ≥ 7` in
`RoommatesEven/`, hand proof [PROOF.md](PROOF.md); lower bounds for `N ≥ 7` and exact `N ≤ 6` in
`RoommatesGraph/CompleteLower.lean`).

```lean
theorem Roommates.stabilityThreshold_le_half {N : ℕ} (hN : 7 ≤ N) :
    Roommates.stabilityThreshold N ≤ (N - 1) / 2

theorem Roommates.stabilityThreshold_eq {N : ℕ} (hN : 1 ≤ N) :
    Roommates.stabilityThreshold N = if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2
```

**Part 2. Graphs of bounded degree: every `Δ`** (library `RoommatesGraph/`, hand proof
[GRAPHS.md](GRAPHS.md); added on 2026-11-28).

```lean
theorem Roommates.degreeThreshold_eq (Δ : ℕ) : Roommates.degreeThreshold Δ = (Δ + 2) / 2

theorem Roommates.stabilityThreshold_lt_degreeThreshold {Δ : ℕ} (hΔ : 6 ≤ Δ) :
    Roommates.stabilityThreshold (Δ + 1) < Roommates.degreeThreshold Δ
```

The bound `⌈(Δ + 1)/2⌉` of Fanelli and Moscardelli is attained by some graph of maximum degree
`Δ`, for every `Δ`. The complete graph `K_{Δ+1}` attains it only for `Δ ≤ 5`. See
[Part 2](#part-2-graphs-of-bounded-degree) below.

## Part 1: complete graphs

One proof for every `N ≥ 7`, odd and even.

With the lower bound that other authors proved (see below; formalized here in
`RoommatesGraph/CompleteLower.lean`), this gives the exact value of the threshold for every `N`.
The two sizes that were still open, `N = 10` and `N = 12`, are closed here: `K(10) = 4` and
`K(12) = 5`. Combined with Y. Chen's lower bound (formalized here as `half_le_stabilityThreshold`),
the theorem above proves the conjecture "Sharp Threshold for `N ≥ 7`" of Chen's preprint (2026):
`K(N) = ⌊(N − 1)/2⌋` for every `N ≥ 7` (`stabilityThreshold_eq_half`). The sizes other than 10 and
12 were known from the work in the table below.

## The problem

`N` agents each rank all the others (the stable roommates problem, complete strict lists). A
matching pairs some agents; an agent with no partner is single, and single is the worst rank.
A pair of agents `k`-blocks a matching when each of the two would improve by at least `k` rank
positions if they left their partners for each other. A matching is `k`-stable when no pair
`k`-blocks it.

`K(N)` is the least `k ≥ 1` such that every preference profile on `N` agents has a `k`-stable
matching.

A. Fanelli and L. Moscardelli (*Approximately Stable Matching*, ECAI 2025,
[doi:10.3233/FAIA251234](https://doi.org/10.3233/FAIA251234)) proved `K(N) ≤ ⌈N/2⌉` and
conjectured `K(N) = ⌈N/2⌉` for all large `N`. The conjecture is
`FanelliMoscardelli.stability_threshold_tight` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(issue #7848). This repository uses the same definitions (`RoommatesEven/Upstream.lean`).

## The result

**Theorem (this repository).** Let `m ≥ 3`. Every preference profile on `2m + 2` agents has an
`m`-stable perfect matching. Thus `K(N) ≤ ⌊(N − 1)/2⌋` for every `N ≥ 7`.

So the conjectured value `⌈N/2⌉` is too large at every `N ≥ 7`, not only for large odd `N`
(`stabilityThreshold_lt_ceil_half`).

**The complete answer (this theorem and the work of other authors).**

| `N` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | … |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `K(N)` | 1 | 1 | 2 | 2 | 3 | 3 | 3 | 3 | 4 | **4** | 5 | **5** | 6 | 6 | … |

`K(N) = ⌈N/2⌉` for `N ≤ 6`, and `K(N) = ⌈N/2⌉ − 1 = ⌊(N − 1)/2⌋` for every `N ≥ 7`.

## What is new here and what is not

| Part | Who | In this repository |
|---|---|---|
| Upper bound, odd `N ≥ 7` | [samuelburbulla](https://github.com/samuelburbulla/fanelli-moscardelli-disproof) (2026-11-24), [s66lem](https://github.com/s66lem/conjectures) (2026-11-25), [Heman10x-NGU](https://github.com/Heman10x-NGU/solved-conjectures-H) (2026-11-27) | proved again (`odd_case`), from the even case |
| Upper bound, `N = 8` | s66lem reports a DRAT-checked SAT computation; no certificate file was found in that repository | proved without a computer search (`stabilityThreshold_eight_le`) |
| Upper bound, `N = 10` and `N = 12` | no earlier public result found (see the search below). Later, for `N = 10`: yingchen066, pull request 1 of that repository (2026-11-28, 21:37 UTC) | **new** when this repository was published (2026-11-28, 18:10 UTC) (`stabilityThreshold_ten_le`, `stabilityThreshold_twelve_le`) |
| Upper bound, even `N ≥ 14` | [Doooo4love](https://github.com/Doooo4love/fanelli-moscardelli-threshold) (2026-11-28) | proved independently, by a different method (`even_case`) |
| Lower bound `⌊(N − 1)/2⌋ ≤ K(N)`, `N ≥ 7` | [yingchen066](https://github.com/yingchen066/stable-roommates-threshold-lean) (2026-11-27); also Doooo4love | proved again via Chen's `2k + 3` construction (`CompleteLower.lean`: `half_le_stabilityThreshold`, `stabilityThreshold_eq_half`) |
| `K(N)` for `N ≤ 6` | Fanelli and Moscardelli (as the later preprints report); in Lean: yingchen066 (all `N ≤ 6`), samuelburbulla (`N = 5, 6`) | proved again (`CompleteLower.lean`: `stabilityThreshold_one`..`six`, `stabilityThreshold_eq_of_le_six`) |
| The conjecture is false | follows from the odd case (the first three groups above) | proved again (`not_stability_threshold_tight`) |

What this repository adds:

- the upper bound for `N = 10` and `N = 12`, the last two sizes for which `K(N)` was not known;
- one theorem and one argument for every `N ≥ 7`. The other proofs cover odd `N`, or even
  `N ≥ 14`, or one size by computer search.

What it does not add:

- The disproof of the conjecture is not new.
- The method is not independent of earlier work. Sections 3 to 7 of [PROOF.md](PROOF.md) adapt,
  step by step, the proof of s66lem for an odd number of agents. New in the proof: Lemma E1 (an
  agent matched to its last choice does the work of the single agent of the odd case), Lemma E2
  with structure F+, the exchange step, Corollary V, the second matching in Lemma B, and the
  last step of Section 7.
- The complete-graph lower bound (`N ≥ 7`, Y. Chen 2026) and the `N ≤ 6` values
  (Fanelli–Moscardelli 2025) are not new; they are formalized here in
  `RoommatesGraph/CompleteLower.lean` so that the exact characterization
  `stabilityThreshold_eq` (`graphThreshold_top_eq`) for every `N ≥ 1` is self-contained inside
  this repository (`stabilityThreshold_eq_of_lower` is also kept unchanged).

**Search for earlier work.** The search covered GitHub repositories and code, the open pull
requests of `formal-conjectures` (#8470, #8547), the Palomar registry, the `open-math-agents`
registry and the web. The last run was on 2026-11-28 at 18:09 UTC. It found no public
result for `N = 10` or `N = 12`. One item is near: the metadata of the Doooo4love repository
says that the cases `N = 3..12` were "verified separately via SAT/DRAT", with no values, files
or certificate, and the preprint of Y. Chen reports heuristic searches for `8 ≤ N ≤ 15`. The statements about the repositories in the table come from
their documentation; those repositories were not built here. If you know earlier work on
`N = 10` or `N = 12`, please open an issue.

Update (2026-11-28, 23:13 UTC): after the publication of this repository, Y. Chen published
`K(8) = 3` and `K(9) = K(10) = 4` in Lean (pull request 1 of
[yingchen066/stable-roommates-threshold-lean](https://github.com/yingchen066/stable-roommates-threshold-lean),
opened at 21:37 UTC). `N = 12` is covered only here, as far as the search shows.

## Part 2: graphs of bounded degree

In the model of Fanelli and Moscardelli the agents are the vertices of an acceptability graph
`G`. Agent `i` ranks only its `d_i` neighbours, and being single has rank `d_i + 1`. `K(G)` is the
least `k ≥ 1` such that every profile on `G` has a `k`-stable matching. Their Theorem 1 gives
`K(G) ≤ ⌈(Δ + 1)/2⌉` for maximum degree `Δ`. Their Section 5 lists the value of `k` "in general
graph topologies" as an open problem.

**Theorem (this repository).** For every `k ≥ 1` there is a `2k`-regular graph with `6k − 3`
vertices and a profile with no `k`-stable matching (`Tight.G`, `Tight.no_stable`). Thus, for
every `Δ`,

`max { K(G) : G has maximum degree at most Δ } = ⌈(Δ + 1)/2⌉` (`degreeThreshold_eq`).

By Part 1 and `CompleteLower.lean`, the complete graph `K_{Δ+1}` has `K(K_{Δ+1}) = ⌊Δ/2⌋` for
`Δ ≥ 6` (`stabilityThreshold_eq_half`), so it does not attain this maximum
(`stabilityThreshold_lt_degreeThreshold`). The conjecture of Fanelli and Moscardelli is false on
complete graphs, but its value `⌈(Δ + 1)/2⌉` is correct for the class of all graphs of maximum
degree `Δ`.

Also proved in Lean:

- **Monotonicity and disjoint unions.** Any subgraph (allowing both edge and vertex deletion via
  an injective adjacency-preserving map) has a smaller or equal threshold
  (`GraphBound.of_injective`, `graphThreshold_le_of_injective`, and spanning-subgraph
  `graphThreshold_mono`), and a disjoint union satisfies `K(G ⊔ H) = max(K(G), K(H))`
  (`GraphBound.disjointUnion`, `graphThreshold_disjointUnion`).
- **A bound from the number of agents.** Every graph with `n ≥ 7` vertices has
  `K(G) ≤ ⌊(n − 1)/2⌋` (`graphThreshold_le_of_card`, from Part 1 and monotonicity). A profile
  with no `k`-stable matching, `k ≥ 3`, has at least `2k + 3` agents (`card_ge_of_no_stable`).
- **Minimum order for Lemma O (`R = ∅`), multi-trap & interlocking-trap obstructions, `6k − 9` & `6k − 11` families, and exact `f(4) = 13`.**
  Any graph of maximum degree at most `2k` admitting a Lemma O party-and-pads obstruction
  (`R = ∅`, no pad ranking a party agent in its top `k`) has at least `6k − 3` vertices
  (`card_ge_of_party_obstruction`), so `Tight.G k` is minimum-order for Lemma O (`R` empty).
  Allowing nonempty pad-to-party sets `R_r` paired with closed traps `T_r` breaks this barrier:
  `TrapObstruction.lean` proves the disjoint-mate multi-trap obstruction lemma (`not_isKStable_of_traps`,
  `graphThreshold_eq_of_traps`), and `SmallTight.lean` constructs an explicit `2k`-regular graph
  `SmallTight.G k` on **`6k − 9` vertices** with `K(SmallTight.G k) = k + 1` for every `k ≥ 4`
  (`exists_regular_card_six_mul_sub_nine`, `exists_eight_regular_fifteen_threshold_five`),
  which `TrapObstructionMin.lean` (`card_ge_of_trap_obstruction`) proves is minimum-order among
  disjoint-mate traps. Dropping mate-disjointness and relaxing trap closure to `mate(y) ∈ T_r ∨ y = mate(w)`
  in `TrapObstruction.lean` (`not_isKStable_of_interlocking_traps`, `not_graphBound_of_interlocking_traps`)
  breaks the `6k − 9` barrier by `2` vertices: `InterlockingTight.lean` constructs an explicit
  `2k`-regular graph `InterlockingTight.G k` on **`6k − 11` vertices** with `K = k + 1` for `k = 4`
  and every `k ≥ 6` (`exists_regular_card_six_mul_sub_eleven`), including an `8`-regular `13`-vertex
  graph with `K = 5` (`exists_eight_regular_thirteen_threshold_five`, **LEAN**; independently corroborated
  by [`tools/interlocking.py`](tools/interlocking.py) in `tools/certify_all.py`: all `88,973` matchings
  checked by `tools/check_witness.c`, plus CaDiCaL LRAT + `cake_lpr` proofs at `k = 4, 6`). Combined with the `12`-vertex `Δ ≤ 8` lower
  bound `f(4) ≥ 13` below (**COMPUTED** + Lean reductions), this settles **`f(4) = 13`** (while
  `SmallTight.G 5` remains the sharpest bound `f(5) ≤ 21` at `k = 5`). `InterlockingTrapMin.lean`
  proves that both are exact minimum-order among all interlocking multi-trap obstructions with
  `Δ(G) ≤ 2k`: `6k − 11 ≤ |V(G)|` for every `k ≥ 4` (`card_ge_of_interlocking_trap_obstruction`)
  and `21 ≤ |V(G)|` at `k = 5` (`card_ge_of_interlocking_trap_obstruction_five`).
- **Vertex-cover bound.** Any finite graph with a vertex cover of size at most `3` satisfies
  `K(G) ≤ 2` (`graphThreshold_le_two_of_vertexCover_le_three`; sharp at `K_5`, **LEAN** via
  `stabilityThreshold_five` and **COMPUTED**).
- **Complete multipartite graphs.** Every complete `r`-partite graph (`r ≥ 3`, nonempty parts)
  with vertex cover at most `3` has `K = 2` (`graphThreshold_completeMultipartite_eq_two`), and
  every balanced complete tripartite graph `K_{t,t,t}` (`t ≥ 3`) satisfies
  `t ≤ K(K_{t,t,t}) ≤ t + 1` (`graphThreshold_completeTripartite_le`,
  `graphThreshold_completeTripartite_ge`).
- **Bipartite graphs.** Every bipartite graph satisfies `K(G) = 1` via Gale–Shapley deferred
  acceptance (`graphBound_one_of_bipartite`, `graphThreshold_eq_one_of_bipartite`).
- **At most two high-degree vertices.** For every `k ≥ 1`, if at most two vertices of `G` have
  degree `≥ 2k`, then `K(G) ≤ k` (`graphBound_of_two_high_degree`,
  `graphThreshold_le_of_two_high_degree`), generalizing Fanelli–Moscardelli Theorem 1 from `0` to
  `2` exceptional vertices (sharp at 3 high-degree vertices for `k = 1` via `K_3` and `k = 2` via
  a 9-vertex witness in `tools/data/sharp_twohighdeg_k2.wit`).
- **Factor-critical extension, cocktail party family, and independent high-degree sets.**
  In `RoommatesGraph/MaxDegBound.lean`: formal soundness of the maximal-`M_k` + factor-critical
  cube-and-conquer split (`isKStable_union_of_covers_highDeg`,
  `no_isKStable_imp_exists_uncovered_max_good`) and exact `|U| = 3` cyclic-3-party structure
  (`no_isKStable_card_unmatched_eq_three`); every even-order graph with `|V| − 2 ≤ d_G(v) ≤ 2k`
  satisfies `K(G) ≤ k`, in particular the cocktail party family `K(K_{2k+2} − M) ≤ k` for all
  `k ≥ 1` (`graphBound_of_even_minDegree_sub_two`, `graphThreshold_cocktailParty_le`); and if
  `{v : d_G(v) ≥ 2k}` is an independent set (with no upper bound on degrees inside it), then
  `K(G) ≤ k` (`graphBound_of_highDeg_indep`, `graphThreshold_le_of_highDeg_indep`).
- **Even-order `|V| − 3` dense bound and near-perfect shielding.** In
  `RoommatesGraph/DenseBound.lean`: every even-order graph with `|V| − 3 ≤ d_G(v) ≤ 2k`
  satisfies `K(G) ≤ k` (`graphBound_of_even_minDeg_sub_three`,
  `graphThreshold_le_of_even_minDeg_sub_three`), strictly extending the cocktail party bound to
  all `2`-factor complements on `2k + 2` vertices (`graphThreshold_le_of_order_twoK_add_two`) and
  sharp in both hypotheses (`K_3 ⊔ K_3` formalized as `not_graphBound_twoTrianglesGraph_one` /
  `two_le_graphThreshold_twoTrianglesGraph`), together with the general near-perfect shielding
  and forced-blocker theorems (`isKStable_union_nearPerfect`, `no_stable_nearPerfect_blocker`).
- **`|U| = 3` `Q`-propagation and odd-order dense unmatched-set bounds.** In
  `RoommatesGraph/OddDenseBound.lean`: `|U| = 3` `Q`-edge pad-to-party propagation, same-party
  forcing, and unique `Q`-propagated target (`tri3_qEdge_pad_to_party`, `tri3_qEdge_same_party`,
  `tri3_qEdge_unique_party`); the `α(G) ≤ 2` perfect-matching lemma
  (`exists_pm_of_minDeg_sub_three_alpha_le_two`); and for dense graphs (`|V| − 3 ≤ d_G(v) ≤ 2k`)
  with a maximum-cardinality good matching leaving odd `|U| ≥ 9` (or `|U| ≥ 7` with `α(G) ≤ 2`),
  an exact cyclic bijection on `U` with zero cross-`M_k` edges, the unconditional linear bound
  `|U|(2k − 1) ≤ k|V|` (eliminating `|U| ≥ 9` for `k ≤ 6, |V| ≤ 2k + 3` and `|U| ≥ 7` for
  `k ≤ 4, |V| ≤ 2k + 3, α(G) ≤ 2`), and the quadratic bound `|U|(|U| − 4) ≤ |V| + |Q|`.
- **Even-order complete multipartite graphs and exact `K(K_{2m,2m,2m}) = 2m`.** In
  `RoommatesGraph/EvenMultipartite.lean`: every even-order complete multipartite graph with
  `Δ(G) ≤ 2k` satisfies `K(G) ≤ k` (`K(G) ≤ ⌈Δ/2⌉`, and `K(G) ≤ Δ/2` for even `Δ`;
  `graphBound_completeMultipartite_of_even`, `graphThreshold_completeMultipartite_le_even`),
  resolving the even half of Theorem 7 with exact `K(K_{t,t,t}) = t` for every even `t ≥ 2` and
  `K(K_{4,4,4}) = 4` (`graphThreshold_completeTripartite_eq_even`,
  `graphThreshold_completeTripartite_four`).
- **Even-order `|V| − 4` dense dichotomy, `K_3 ⊔ K_1` structure, and maximum-degree obstruction bound.** In
  `RoommatesGraph/EvenDense4.lean`: Dirac's perfect matching theorem for induced subgraphs
  (`exists_pm_of_minDeg_half`), the `|V| − 4` perfect matching lemma for even `|S| ≥ 8`
  (`exists_pm_of_minDeg_sub_four`), the exact `4`- and `6`-vertex trichotomies, the unmatched-set
  dichotomy (`G[U] ≅ K_3 ⊔ K_1` or `K_3 ⊔ K_3`; `even_minDeg_sub_four_unmatched_dichotomy`), and
  `K(G) ≤ k` for every even-order graph with `|V| − 4 ≤ d_G(v) ≤ 2k` and claw-free complement
  `G^c`, including every `2k`-regular graph on `2k + 4` vertices with claw-free cubic complement
  (`graphThreshold_le_of_even_minDeg_sub_four_clawFree`,
  `graphThreshold_le_of_order_twoK_add_four_clawFree`; sharp at `K_3 ⊔ K_3`). In
  `RoommatesGraph/EvenDense4Struct.lean`: cyclic-3-party and no-cross-`M_k` structure on
  `K_3 ⊔ K_1` unmatched sets (`no_isKStable_card_unmatched_k3_k1`,
  `even_minDeg_sub_four_no_isKStable_reduction`). In `RoommatesGraph/EvenDense4MaxDeg.lean`:
  strict generalization of Theorem 20 proving `K(G) ≤ k` whenever no `K_3 ⊔ K_1` has all three
  triangle vertices of degree `2k` and either `|V| < 2k + 4` or `G` has no `K_3 ⊔ K_3`
  (`graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction`), and in particular `K(G) ≤ k`
  for every graph on `|V| = 2k + 2` vertices with `2k − 2 ≤ d_G(v) ≤ 2k` whose complement has no
  isolated `K_{1,3}` component (`graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw`).
- **`|U| = 3` `Q`-reachability zones and `Q`-degree bounds.** In
  `RoommatesGraph/Tri3QBound.lean`: for `D_u := R_u ∪ S_u` (pad vertices ranking `u ∈ U` in top
  `k` together with all `Q`-neighbours of `μ_0(R_u)`), the three zones `D_a, D_b, D_c` are pairwise
  disjoint (`tri3_qReach_disjoint_party`), disjoint from `μ_0(R_u)` (`tri3_qReach_disjoint_mates`,
  so `μ_0(R_u)` is an independent set in the `Q`-graph, `tri3_mates_R_qIndep`), satisfy
  `|R_u ∪ S_u| ≤ k − 1` (`tri3_card_qReach_le`) and
  `∑_{u ∈ U} |R_u ∪ S_u| ≤ min(3(k − 1), |V| − 3)` (`tri3_sum_card_qReach_le`), and every
  `x ∈ μ_0(R_u)` has at most `k − 2` `Q`-neighbours in `P` (`tri3_qDeg_le_of_mate_in_R`).
- **Bipartite high-degree subgraphs, bipartite maximum-degree subgraphs, and asymmetric complete
  multipartite bounds.** In `RoommatesGraph/HighDegBipartite.lean` (Theorem 27): if the
  high-degree subgraph `G[{v : d_G(v) ≥ 2k}]` is bipartite (`H = A ⊔ B`) with `d_G(b) ≤ 2k` on
  `B` and unrestricted degrees on `A`, then `K(G) ≤ k`
  (`graphBound_of_highDeg_bipartite_asym`, `graphThreshold_le_of_highDeg_bipartite_asym`, strictly
  generalizing Theorem 11). In particular, if `Δ(G) ≤ 2k` and `{v : d_G(v) = 2k}` induces a
  bipartite subgraph, then `K(G) ≤ k` (`graphThreshold_le_of_maxDeg_bipartite`; equivalently,
  every graph with `Δ(G) ≤ 2k` and `K(G) = k + 1` contains an odd cycle of degree-`2k` vertices).
  For complete multipartite graphs `K_{a_0,…,a_{r-1}}`, if at most two parts `i_0, i_1` have
  degree `≥ 2k` and part `i_1` has degree `≤ 2k`, then `K ≤ k`
  (`graphThreshold_completeMultipartite_le_of_two_large_parts`); in particular, every complete
  tripartite graph `K_{a,b,c}` with `a + c ≤ 2k` and `a + b < 2k` satisfies `K(K_{a,b,c}) ≤ k`
  (`graphThreshold_completeTripartite_le_of_sum_le`, proving `K(K_{2,3,4}) ≤ 3` and
  `K(K_{1,3,5}) ≤ 3` in pure Lean, sharp against `K(K_{3,3,3}) = 4`).
- **Bipartite extension, large-independent-set vertex covers, and even-order `|V| − 5` stability.**
  In `RoommatesGraph/EvenDense5.lean` (Theorem 28): general bipartite-unmatched and bipartite-cover
  extension lemmas (`isKStable_union_of_bipartite_unmatched`,
  `isKStable_union_of_bipartite_cover_edges`); `K(G) ≤ k` for any graph with vertex cover `A`
  having `d_G(a) ≤ 2k` on `A` and `|N_G(a) \ A| ≥ |A|` whenever `d_G(a) = 2k` and `a` has a
  neighbor in `A` (`graphThreshold_le_of_vertexCover_large_indep`, unrestricted outside `A`); and
  `K(G) ≤ k` for every even-order graph with `|V| − 5 ≤ d_G(v) ≤ 2k` containing no `K_3 ⊔ K_1`
  whose triangle consists of three degree-`2k` vertices
  (`graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw`, plus claw-free complement and
  `|V| = 2k + 4, 2k − 1 ≤ d_G(v) ≤ 2k` corollaries) — strictly generalizing Theorems 20 and 26 by
  lowering the minimum-degree threshold from `|V| − 4` to `|V| − 5` and dropping the `K_3 ⊔ K_3`
  hypothesis completely.
- **Exact sharpness of Theorems 8 and 27 for every `k ≥ 1` (and even order for `k ≥ 2`).** In
  `RoommatesGraph/HighDegSharp.lean` (Theorem 29): using a `2k`-vertex blocker gadget `H_k` of
  maximum degree `2k − 1`, for every `k ≥ 1` and `m ≥ 1` there exists a connected graph `G` with
  `Δ(G) ≤ 2k`, induced maximum-degree subgraph `G[{v : d_G(v) = 2k}] ≅ C_{2m+1}`, and
  `K(G) = k + 1` (`exists_connected_oddCycle_maxDeg_graphThreshold_eq`, and of even order for
  all `k ≥ 2`, `exists_connected_even_oddCycle_maxDeg_graphThreshold_eq`). In particular, three
  degree-`2k` vertices already suffice for `K(G) = k + 1` for every `k ≥ 1` (and even-order for
  `k ≥ 2`, `exists_connected_three_maxDeg_graphThreshold_eq`,
  `exists_connected_even_three_maxDeg_graphThreshold_eq`), and bipartiteness of `G[{d = 2k}]`
  cannot be weakened to triangle-freeness
  (`exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq`).
- **Exact stability threshold `K(K_{3,3,3}) = 4` and complete tripartite sharpness.** In
  `RoommatesGraph/OddTripartiteThree.lean` (Theorem 30): an explicit `3`-fold cyclically
  symmetric profile on `K_{3,3,3}` and a short three-case domino refutation prove
  `K(K_{3,3,3}) = 4` in pure Lean (`graphThreshold_completeTripartite_three`,
  `graphThreshold_completeMultipartite_three`), resolving the odd-parity sharpness contrast to
  Theorem 19 (`K(K_{2m,2m,2m}) = 2m`) and Theorem 27 (`K(K_{2,3,4}) ≤ 3`, `K(K_{1,3,5}) ≤ 3`).
  Combined with subgraph monotonicity and Theorem 27, every `K_{a,b,c}` with `a, b, c ≥ 3`
  satisfies `K(K_{a,b,c}) ≥ 4` (`four_le_graphThreshold_completeTripartite_of_ge_three`), and
  whenever `a + c ≤ 8` and `a + b < 8` (covering `K_{3,3,4}`, `K_{3,3,5}`, `K_{3,4,4}`,
  `K_{3,4,5}`), `K(K_{a,b,c}) = 4` (`graphThreshold_completeTripartite_eq_four`).
- **Even-order joins of arbitrary bipartite graphs.** In
  `RoommatesGraph/EvenBipartiteJoin.lean` (Theorem 31): every even-order finite simple graph `G`
  with `Δ(G) ≤ 2k` (`k ≥ 1`) that is a complete join of arbitrary bipartite graphs (`c : α → β`
  with `c u ≠ c v → G.Adj u v` and each `G[c⁻¹(b)]` bipartite) satisfies `K(G) ≤ k`
  (`graphBound_of_even_bipartite_join`, `graphThreshold_le_of_even_bipartite_join`), strictly
  generalizing Theorem 19 (`EvenMultipartite.lean`) and covering infinite `2k`-regular
  non-multipartite families of order up to `4k` (such as `C_{2m} ∨ C_{2m}`, `|V| = 4k − 4`, and
  even-order `4`-colorable graphs whose color pairs `{0,1}` and `{2,3}` are complete to each
  other: `graphThreshold_le_of_even_two_bipartite_join`,
  `graphThreshold_joinGraph_le_of_even_bipartite`,
  `graphThreshold_le_of_even_four_coloring_cross_complete`).
- **Independence number `α(G) ≤ 2` and co-bipartite bounds (no minimum-degree hypothesis).** In
  `RoommatesGraph/EvenAlphaTwo.lean` (Theorem 32): a self-contained augmenting-path proof (without
  Tutte's theorem) proves that every even-order induced subgraph with `α(G[S]) ≤ 2` either has a
  perfect matching or decomposes into two disjoint odd cliques `K_{2a+1} ⊔ K_{2b+1}`
  (`even_alpha_le_two_dichotomy`), yielding Sumner's theorem for `α ≤ 2`
  (`exists_pm_of_connected_even_alpha_le_two`). Consequently, every even-order graph `G` with
  `Δ(G) ≤ 2k` (`k ≥ 1`), `α(G) ≤ 2`, and no `4`-vertex induced `K_3 ⊔ K_1` whose triangle vertices
  all have degree `2k` satisfies `K(G) ≤ k` (`graphBound_of_even_alpha_le_two_no_maxDeg_claw`,
  `graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw`), including all even-order co-bipartite
  graphs without max-degree `K_3 ⊔ K_1` (`graphThreshold_le_of_even_coBipartite_no_maxDeg_claw`).
  Moreover, for every `k ≥ 3`, every disconnected graph (even or odd order) with `α(G) ≤ 2` and
  `Δ(G) ≤ 2k` satisfies `K(G) ≤ k` (`graphThreshold_le_of_disconnected_alpha_le_two`), sharp at
  `k = 1` (`K_3 ⊔ K_3`) and `k = 2` (`K_5 ⊔ K_5`).
- `RoommatesGraph/CoreClique.lean` (Theorem 33): degree-`≥ k` core bounds and split-graph
  thresholds for arbitrary order (even or odd) with `Δ(G) ≤ 2k`. Using `< k`-immunity of vertices
  with degree `< k` and a lexicographic maximal mutual-top-`k` matching maximizing
  `(|matched|, |matched ∩ H|)` for `H = {v : d_G(v) ≥ k}`, proves `K(G) ≤ k` whenever `|H| ≤ 2k`
  and every `u ∈ H` has at most one non-neighbor in `H` (`graphBound_of_core_nonAdj_le_one`,
  `graphThreshold_le_of_core_nonAdj_le_one`, `graphThreshold_le_of_core_clique`), unconditionally
  when `k ≥ 3` and `H` is a clique of any size (`graphThreshold_le_of_core_clique_of_three_le`,
  sharp at `K_3, K_5`), for split graphs `V = C ⊔ I` with `|C| ≤ 2k` and `d_G(y) < k` on `I`
  (`graphThreshold_le_of_split_small_indep_deg`), and for split graphs `V = C ⊔ I` with `k ≥ 2`
  and `|C| ≤ k + 1` with no degree bound on `I` (`graphThreshold_le_of_split_clique_le_add_one`,
  sharp on `k ≥ 2` at `K_3` and on `|C| ≤ k + 1` at `K_5`).
- `RoommatesGraph/VertexCoverGeneral.lean` (Theorem 34): general vertex-cover threshold bound
  `K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` and `K(G) ≤ τ(G)` with **no maximum-degree cap on `G`**.
  Combining a maximal mutual-top-`k` matching inside a vertex cover `S` with Gale–Shapley
  `1`-stability on `G[S', V \ S]` proves `K(G) ≤ k` whenever `d_{G[S]}(u) + |S| ≤ 2k` for all
  `u ∈ S` (`graphBound_of_vertexCover_internal_deg`,
  `graphThreshold_le_of_vertexCover_internal_deg`, sharp at `2k + 1` via `K_3`), giving
  `τ(G) ≤ k ⇒ K(G) ≤ k` (`graphThreshold_le_of_vertexCover_le`), `|S| ≤ k + 1` with
  `Δ(G[S]) ≤ k − 1` (`graphThreshold_le_of_vertexCover_add_one_maxDeg`), near-bipartite vertex
  covers `|S| ≤ 2k − 1, Δ(G[S]) ≤ 1` (`graphThreshold_le_of_vertexCover_matching`), complete
  multipartite graphs with one completely unrestricted part
  (`graphThreshold_completeMultipartite_le_of_cover_parts`), and complete tripartite graphs
  `K_{a, b, c}` with `c` unrestricted and `a + 2b ≤ 2k, 2a + b ≤ 2k`
  (`graphThreshold_completeTripartite_le_of_two_parts`, e.g., `K(K_{2m, 2m, c}) ≤ 3m` for all `c`).
- `RoommatesGraph/HighDegCapSharp.lean` (Theorem 35): exact sharpness of the one-sided degree cap
  in Theorem 27 (`HighDegBipartite.lean`) for every `k ≥ 1`. At `k = 1`, no degree cap is needed
  (`graphThreshold_eq_one_of_highDeg_bipartite`: bipartite `G[{v : d(v) ≥ 2}]` implies `G` is
  bipartite and `K(G) = 1`). For every `k ≥ 2`, dropping the one-sided cap fails on explicit
  connected graphs — both odd-order (`5 + 2k(11k − 11)` vertices) and even-order
  (`6 + 2k(11k − 11)` vertices) — built from a `5`-vertex house core plus `11k − 11` copies of
  the Theorem 29 blocker gadget `H_k`, with `Δ(G) = 3k`, `|{v : d(v) ≥ 2k}| = 4`,
  `G[{v : d(v) ≥ 2k}] ≅ C_4` bipartite, and exact threshold `K(G) = k + 1`
  (`HighDegCapSharp.graphThreshold_capGraph`,
  `exists_connected_bipartite_highDeg_graphThreshold_eq`,
  `exists_connected_even_bipartite_highDeg_graphThreshold_eq`).
- `RoommatesGraph/ApexTripartite.lean` (Theorem 36): exact apex complete tripartite thresholds
  and `3 / 4` complete-split / vertex-cover lower bound. Proves
  `K(K_{a, b, c}) ≥ k + 1` whenever `a ≥ 1, b ≥ 2k − 1, c ≥ 2k − 1`
  (`graphThreshold_completeTripartite_ge_of_apex`), matching Theorem 8 (`TwoHighDeg.lean`) to
  give the exact closed form `K(K_{1, b, b}) = ⌊(b + 3) / 2⌋` for every `b ≥ 1`
  (`graphThreshold_completeTripartite_one_balanced_eq`) and
  `K(K_{2, 2k − 1, 2k − 1}) = k + 1` for every `k ≥ 1`
  (`graphThreshold_completeTripartite_two_odd_balanced_eq`). Moreover, an explicit Lemma O
  obstruction on complete split graphs `S_{r + 3, r}` with `r = ⌊(4k + 1) / 3⌋` proves
  `K(S_{r + 3, r}) ≥ k + 1` (`graphThreshold_completeSplit_ge`), yielding
  `K(S_{t, m}) ≥ ⌊(3t − 4) / 4⌋` for all `t ≥ 4, m ≥ t − 3`
  (`graphThreshold_completeSplit_ge_of_clique`) and hence `V(τ) ≥ ⌊(3τ − 4) / 4⌋` for the
  maximum threshold of graphs with vertex cover `τ ≥ 4` (no degree cap, complementing
  Theorem 34's `V(τ) ≤ τ`, `exists_vertexCover_graphThreshold_ge`).
- `RoommatesGraph/TwoDegenerateUnbounded.lean` (Theorem 37): unbounded stability threshold on
  `2`-degenerate, treewidth-`≤ 2` (series-parallel, `K_4`-minor-free, planar), `3`-colorable
  graphs. Using a `2`-degenerate `k`-blocker gadget `B_k` (`k² + 1` vertices) attached `2(k − 1)`
  times to each vertex of a triangle, constructs connected `2`-degenerate, `3`-colorable graphs
  of treewidth `≤ 2` (witnessed by an explicit bag-size-`≤ 3` tree decomposition) and
  `Δ(G) ≤ 2k` with exact threshold `K(G) = k + 1` for every `k ≥ 1`
  (`exists_twoDegenerate_treewidth_two_graphThreshold_eq`), and of even order for every `k ≥ 2`
  (`exists_even_twoDegenerate_treewidth_two_graphThreshold_eq`, sharp since even-order connected
  `Δ ≤ 2` graphs are bipartite). Consequently, for every `Δ ≥ 0`, the full degree threshold
  `degreeThreshold Δ = ⌈(Δ + 1) / 2⌉` is already attained inside the class of connected,
  `2`-degenerate, treewidth-`≤ 2`, `3`-colorable graphs
  (`exists_twoDegenerate_treewidth_two_attains_degreeThreshold`).
- `RoommatesGraph/VertexCoverTight.lean` (Theorem 38): tight vertex-cover threshold bounds with
  no maximum-degree cap on `G`, exact `V(4) = 3`, and exact `K(S_{6,3}) = 4`. For `k ≥ 1` and
  any vertex cover `S` with `|S| ≤ 2k − 1` and `d_{G[S]}(u) + |S| ≤ 2k + 2` for every `u ∈ S`,
  `K(G) ≤ k` (`graphBound_of_vertexCover_tight`, `graphThreshold_le_of_vertexCover_tight`).
  Consequences: `K(G) ≤ τ(G) − 1` for every `τ(G) ≥ 3` (`graphThreshold_le_vertexCover_sub_one`,
  strictly improving Theorem 34's `K(G) ≤ τ(G)` by `1`); `K(G) ≤ ⌊(|S| + d − 1)/2⌋` when
  `d_{G[S]}(u) ≤ d` with `d ≥ 3` (`graphThreshold_le_of_vertexCover_internal_deg_tight`); exact
  `V(4) = max { K(G) : τ(G) ≤ 4 } = 3` (`graphThreshold_le_three_of_vertexCover_le_four`,
  `exists_vertexCover_four_graphThreshold_eq_three`, attained by `K_5`); tightened
  unrestricted-part complete multipartite bound
  (`graphThreshold_completeMultipartite_le_of_cover_parts_tight`); and a pure-Lean (`3`-fold
  symmetric, `9`-leaf refutation tree (`3` leaves per case), zero `native_decide`) proof of exact `K(S_{6, 3}) = 4`
  (`graphThreshold_completeSplit_six_three`), sharpening Theorem 36's lower bound
  `⌊(3·6 − 4)/4⌋ = 3` at `t = 6` and yielding `V(6) ≥ 4`
  (`exists_vertexCover_six_graphThreshold_eq_four`).
- `RoommatesGraph/ThreeColorableBound.lean` (Theorem 39): asymmetric `3`-colorable stability
  threshold bounds with **no degree cap on `G`** and **no size cap on `C`**, plus exact
  `K(K_{1,b,c})` for the entire two-parameter family. Via a two-stage Gale–Shapley cascade,
  every proper `3`-coloring `(A, B, C)` with `2|A| + |B| ≤ 2k` (`k ≥ 1`) satisfies `K(G) ≤ k`
  (`graphBound_of_threeColorable`, `graphThreshold_le_of_threeColorable`,
  `graphThreshold_le_of_threeColorable_parts`, plus local degree form
  `graphBound_of_threeColorable_local`), exactly sharp at `2|A| + |B| = 2k + 1` for every
  `k ≥ 1` (`exists_threeColorable_sharp`). Corollaries: `2a + b ≤ 2k ⇒ K(K_{a,b,c}) ≤ k` with
  `c` unrestricted (`graphThreshold_completeTripartite_le_asymmetric`), exact
  `K(K_{1, b, c}) = ⌊(min(b, c) + 3) / 2⌋` for all `b, c ≥ 1`
  (`graphThreshold_completeTripartite_one_eq`, generalizing Theorem 36's `b = c`), and within-`1`
  sandwich `⌊(min(b, c) + 3) / 2⌋ ≤ K(K_{2, b, c}) ≤ ⌊(min(b, c) + 5) / 2⌋` for all `b, c ≥ 1`
  (`graphThreshold_completeTripartite_two_sandwich`).
- `RoommatesGraph/ThreeColorableSharp.lean` (Theorem 40): **sharp symmetric `3`-colorable
  stability threshold bound** and **exact `K(K_{a, b, c})` for all `c ≥ 2⌊(a + b)/2⌋ − 1`**
  (with **no degree cap on `G`** and **no size cap on `C`**). By preceding Theorem 39's two-stage
  Gale–Shapley cascade with a maximal mutual-top-`k` matching `ν` on `G` and raising Stage 1's
  `A₁`-`B₁` rank cutoff from `k` to `2k`, every proper `3`-coloring `(A, B, C)` with
  `d_A(y) + |A| + |B| ≤ 3k` on `B` and `d_G(z) ≤ 2k − 1` on `C` (`k ≥ 1`) satisfies `K(G) ≤ k`
  (`graphBound_of_threeColorable_sharp_local`, `graphThreshold_le_of_threeColorable_sharp_local`).
  Consequently, **`|A| + |B| ≤ 2k − 1 ⇒ K(G) ≤ k`** (`graphBound_of_threeColorable_sum`,
  `graphThreshold_le_of_threeColorable_sum`, `graphThreshold_le_of_threeColorable_sum_parts`),
  strictly stronger than Theorem 39's `2|A| + |B| ≤ 2k` whenever `|A| ≥ 3`, or `|A| = 2` and `|B|` is odd (matching Theorem 39 when `|A| = 2` and `|B|` is even), yielding the universal
  `3`-colorable order bound `K(G) ≤ ⌊|V(G)| / 3⌋ + 1` (`graphThreshold_le_card_div_three_add_one`)
  and `K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋` (`graphThreshold_completeTripartite_le_sum`). Conversely,
  a unified 1-exception tripartite obstruction proves `K(K_{a, b, c}) ≥ k + 1` whenever `k ≥ 1`,
  `a, b ≥ 1`, `a + b ≥ 2k`, and `c ≥ 2k − 1` (`graphThreshold_completeTripartite_ge_of_sum`),
  establishing exact pointwise sharpness of `|A| + |B| ≤ 2k − 1` for **every `k ≥ 1` and every split
  `a + b = 2k` (`a, b ≥ 1`)** via `K_{a, b, 2k − 1}` (`exists_threeColorable_sum_sharp`), the
  exact threshold `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋` for all `a, b ≥ 1` and
  `c ≥ 2⌊(a + b) / 2⌋ − 1` (`graphThreshold_completeTripartite_eq_of_large_third`), exact
  `K(K_{t, t, c}) = t + 1` for all `t ≥ 1, c ≥ 2t − 1`
  (`graphThreshold_completeTripartite_sym_third_eq`), and exact
  `K(K_{2, b, c}) = ⌊(b + 4) / 2⌋` for all `1 ≤ b ≤ c` with `b` odd or `b < c`
  (`graphThreshold_completeTripartite_two_eq`, resolving Theorem 39's `K_{2, b, c}` sandwich
  everywhere except the even diagonal `b = c = 2m`).
- `RoommatesGraph/EvenTripartite.lean` (Theorem 41): **even-order complete tripartite bound via a
  Discrete Intermediate Value Theorem for bipartite Gale–Shapley matchings** and **complete exact
  classification of `K(K_{2, b, c})` for all `b, c ≥ 1`**. For every even-order complete tripartite
  graph `G = K_{|A|, |B|, |C|}` (`2 ∣ |V(G)|`) and every `k ≥ 1` with `|A| + |B| ≤ 2k` and
  `|A| + |C| ≤ 2k` (**no degree cap on part `A`**, whose vertices can have degree up to `4k − 4`
  when `|A| ≥ 2`), `K(G) ≤ k` (`graphBound_of_even_completeTripartite`,
  `graphThreshold_le_of_even_completeTripartite`, `graphThreshold_completeTripartite_le_even`). The
  proof establishes a bipartite one-edge deletion sensitivity lemma (deleting one edge changes the
  matchedness of at most `2` vertices between any two `1`-stable matchings) and interpolates one
  non-hot `U_A`–`U_B` edge at a time between the full residual bipartite graph `H_full` and `G_BC`,
  where every positive imbalance `δ(μ₁) = |U_C \ V(μ₁)| − |U_B \ V(μ₁)|` is even (`≥ 2`).
  Corollaries: `K(K_{2r, 2m, 2m}) ≤ r + m` for all `1 ≤ r + m`
  (`graphThreshold_completeTripartite_even_diag_le`, strictly improving Theorem 40's `r + m + 1`
  across the entire two-parameter even diagonal `1 ≤ r ≤ m` and recovering Theorem 19's
  `K(K_{2m, 2m, 2m}) = 2m` at `r = m`); exact `K(K_{2, 2m, 2m}) = m + 1` for every `m ≥ 1`
  (`graphThreshold_completeTripartite_two_even_eq`), closing the unique gap of Theorem 40; complete
  exact formula `K(K_{2, b, c}) = if b = c ∧ 2 ∣ b then b / 2 + 1 else ⌊(min(b, c) + 4) / 2⌋` for
  **every** `b, c ≥ 1` (`graphThreshold_completeTripartite_two_eq_all`,
  `graphThreshold_completeTripartite_two_eq_all_sym`); and explicit parity-jump plateau
  `K(K_{2, 2m − 1, 2m − 1}) = K(K_{2, 2m, 2m}) = m + 1 < m + 2 = K(K_{2, 2m, 2m + 1})`
  (`graphThreshold_completeTripartite_two_even_jump`).
- `RoommatesGraph/BalancedOrientation.lean` (Theorem 42): **balanced-orientation universal
  minimum-degree lower bounds**, **exact two-parameter even-diagonal `K(K_{2r, 2m, 2m}) = r + m`**,
  **exact `K(K_{2m, 2m, 2m, 2m}) = 3m`**, and **universal within-1 complete multipartite sandwiches**.
  Combining a classical balanced graph orientation (`exists_balanced_orientation`: every finite simple
  graph admits an asymmetric orientation with `d^+(v) ≥ ⌊deg_H(v) / 2⌋`, derived internally from
  `|d^+(v) − d^-(v)| ≤ 1`) with Lemma O
  (`not_graphBound_of_triangle_pad_matching`, `graphThreshold_ge_of_triangle_pad_matching`), any
  graph with a triangle of degree `≥ 2k` whose complement admits a perfect matching of induced
  minimum degree `≥ 2k − 1` satisfies `K(G) ≥ k + 1`. Consequences:
  - **Universal dense minimum-degree lower bounds:** `K(G) ≥ ⌊d / 2⌋` for every odd-order graph with
    `|V| + 3 ≤ 2d` and `δ(G) ≥ d` (`graphThreshold_ge_of_odd_minDeg`), `K(G) ≥ ⌊(d − 1) / 2⌋` for
    every nonempty even-order graph with `|V| + 4 ≤ 2d` and `δ(G) ≥ d`
    (`graphThreshold_ge_of_even_minDeg`), and a dense `d`-regular sandwich of width at most `1`
    (or `2` when both `|V|` and `d` are even; `graphThreshold_regular_dense_sandwich`).
  - **Complete tripartite graphs:** exact `K(K_{a, b, c}) = ⌊(a + b + 2) / 2⌋` for every
    `1 ≤ a ≤ b ≤ c` with `a + b` odd and `2 ∣ c ∨ b < c`
    (`graphThreshold_completeTripartite_eq_of_odd_sum`); exact `K(K_{2r, 2m, 2m}) = r + m` for every
    `1 ≤ r ≤ m` (`graphThreshold_completeTripartite_even_diag_eq`, resolving the entire two-parameter
    even diagonal left open by Theorem 41) with explicit parity-jump plateau
    `K(K_{2r − 1, 2m, 2m}) = r + m = K(K_{2r, 2m, 2m}) < r + m + 1 = K(K_{2r + 1, 2m, 2m})` for
    `1 ≤ r < m` (`graphThreshold_completeTripartite_even_diag_jump`); and the universal within-1
    sandwich `max(2, ⌊(a + b) / 2⌋) ≤ K(K_{a, b, c}) ≤ ⌊(a + b + 2) / 2⌋` for **every**
    `1 ≤ a ≤ b ≤ c` (`graphThreshold_completeTripartite_sandwich_all`).
  - **Complete `r`-partite graphs (`r ≥ 4`):** exact `K(K_{2m, 2m, 2m, 2m}) = 3m` for every `m ≥ 1`
    (`graphThreshold_completeQuadripartite_even_eq`), universal within-1 sandwich
    `(r − 1)m − 1 ≤ K(K_{(2m)^r}) ≤ (r − 1)m` for all `r ≥ 3, m ≥ 1`
    (`graphThreshold_completeMultipartite_balanced_even_sandwich`), and universal within-1 sandwich
    `⌊(r − 1)t / 2⌋ ≤ K(K_{t^r}) ≤ ⌊(r − 1)t / 2⌋ + 1` for all `r ≥ 4` and odd `t ≥ 1`
    (`graphThreshold_completeMultipartite_balanced_odd_sandwich`).
- `RoommatesGraph/RelaxedOrientation.lean` (Theorem 43): **relaxed-orientation (Hakimi-cut)
  universal minimum-degree lower bounds**, **width-1 dense even regular graphs**, **exact
  `K_{(2m)^r}` for `(r − 4)m ≤ 3` and cocktail party `K_{2^r}` (`3 ≤ r ≤ 7`)**, and **exact
  complete tripartite `K(K_{a, b, c})` outside seven one-parameter diagonal lines**. Generalizing
  Hakimi's (1965) orientation criterion to allow bounded external donations
  (`exists_relaxed_orientation_of_cut`) and upgrading Lemma O to **Relaxed Lemma O**
  (`not_isKStable_of_party_relaxed`: pads may rank a party vertex `b_r` at `≤ k` provided `b_r`
  ranks them at `≥ rank(b_r, b_{r + 2}) + k`) gives a triangle + pad-matching cut criterion
  (`not_graphBound_of_triangle_pad_matching_cut`, `graphThreshold_ge_of_triangle_pad_matching_cut`).
  Consequences:
  - **Universal dense minimum-degree lower bounds & width-1 even regular graphs:** `K(G) ≥ m` for
    odd `|V|` with `3m − 5 ≤ |V| ≤ 4m − 5`, `δ(G) ≥ 2m − 1`
    (`graphThreshold_ge_of_odd_minDeg_relaxed`) and for nonempty even `|V|` with `8m − 6 ≤ 3|V|`,
    `|V| + 4 ≤ 4m`, `δ(G) ≥ 2m` (`graphThreshold_ge_of_even_minDeg_relaxed`), tightening dense
    even-order `d`-regular graphs (`2 ∣ d`, `d ≥ 4`, `|V| + 4 ≤ 2d`, `4d − 6 ≤ 3|V|`) to **width
    `1`**: `d / 2 ≤ K(G) ≤ d / 2 + 1` (`graphThreshold_regular_even_width_one`).
  - **Balanced even complete `r`-partite & cocktail party graphs:** `K(K_{(2m)^r}) = (r − 1)m` for
    all `r ≥ 3, m ≥ 1` with `(r − 4)m ≤ 3` (`graphThreshold_completeMultipartite_even_eq`, settling
    `K_{2^5}, K_{4^5}, K_{6^5}, K_{2^6}, K_{2^7}` beyond `r = 3, 4`) and exact cocktail party
    `K(K_{2^r}) = r − 1` for `3 ≤ r ≤ 7` (`graphThreshold_cocktailParty_eq`).
  - **Complete tripartite graphs:** a general odd-order surplus lower bound
    (`graphThreshold_completeTripartite_ge_of_surplus`) determines the exact threshold
    `K(K_{a, b, c}) = if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else ⌊(a + b + 2) / 2⌋` for
    **every** `1 ≤ a ≤ b ≤ c` outside seven one-parameter diagonal lines (`K_{a, a, a}`,
    `K_{a, a, a + 1}` for odd `a ≥ 5`; `K_{a, a, a + 1}`, `K_{a, a, a + 2}`, `K_{a, a + 1, a + 1}`
    for even `a ≥ 6`; `K_{a, a + 2, a + 2}`, `K_{a, a + 2, a + 3}` for odd `a ≥ 3`;
    `graphThreshold_completeTripartite_eq_except_seven_lines`). Corollaries settle **all**
    `1 ≤ a ≤ b ≤ c` with `c ≥ a + 4` (`graphThreshold_completeTripartite_eq_of_spread_ge_four`),
    all `K_{4, b, c}` with `b, c ≥ 3` (`graphThreshold_completeTripartite_four_eq`, which together
    with Theorems 39 and 41 for `min(b, c) ≤ 2` settles all `b, c ≥ 1` with zero exceptions), all
    `K_{3, b, c}` with `3 ≤ b ≤ c` except `(5, 5), (5, 6)`
    (`graphThreshold_completeTripartite_three_eq_of_ne`, with `min(b, c) ≤ 2` likewise settled by
    Theorems 39 and 41), the odd-sum diagonal
    `K(K_{2r, 2m + 1, 2m + 1}) = r + m + 1` (`r < m ∨ r ≤ 2`,
    `graphThreshold_completeTripartite_odd_sum_diag_eq`), and the even-sum odd diagonal
    `K(K_{2r + 1, 2m + 1, 2m + 1}) = r + m + 2` (`r + 2 ≤ m`,
    `graphThreshold_completeTripartite_even_sum_odd_diag_eq`).
- `RoommatesGraph/VertexCoverSubTwo.lean` (Theorem 44): **tighter vertex-cover bound
  `K(G) ≤ τ(G) − 2` (no degree cap)**, **sharp `3 / 4` complete-split lower bounds via Relaxed
  Lemma O**, **exact `V(5) = 3, V(6) = 4, V(7) = 5`**, and **exact complete split thresholds**.
  For every `k ≥ 3` and every finite simple graph `G` with a vertex cover `S` of size
  `|S| ≤ k + 2` (no maximum-degree cap on `G`), `K(G) ≤ k` (`graphBound_of_vertexCover_le_add_two`),
  improving Theorem 38's `τ(G) − 1` to `K(G) ≤ τ(G) − 2` for every `τ(G) ≥ 5`
  (`graphThreshold_le_vertexCover_sub_two`), giving `τ ≤ 5 ⇒ K ≤ 3`, `τ ≤ 6 ⇒ K ≤ 4`,
  `τ ≤ 7 ⇒ K ≤ 5` (`graphThreshold_le_three_of_vertexCover_le_five`,
  `graphThreshold_le_four_of_vertexCover_le_six`,
  `graphThreshold_le_five_of_vertexCover_le_seven`), and
  `K(K_{a_0, …, a_{r-1}}) ≤ (∑_{l ≠ i_0} a_l) − 2` for complete multipartite graphs with one
  unrestricted part (`graphThreshold_completeMultipartite_le_of_cover_sub_two`). On the lower-bound
  side, Relaxed Lemma O (Theorem 43.2) sharpens Theorem 36's complete-split lower bound to
  `K(S_{p + 3, p}) ≥ ⌊(3p + 4) / 4⌋ + 1` (`graphThreshold_completeSplit_ge_relaxed`), giving
  `K(S_{t, m}) ≥ ⌊(3t − 1) / 4⌋` for all `t ≥ 4, m ≥ t − 3`
  (`graphThreshold_completeSplit_ge_of_clique_relaxed`) and `V(t) ≥ ⌊(3t − 1) / 4⌋`
  (`exists_vertexCover_graphThreshold_ge_relaxed`). Together these pin **three consecutive
  vertex-cover extrema** with zero gap (`V(0..7) = 1, 1, 2, 2, 3, 3, 4, 5`, via
  `exists_vertexCover_five_graphThreshold_eq_three`, Theorem 38's `S_{6, 3}` witness, and
  `exists_vertexCover_seven_graphThreshold_eq_five`), determine the exact formula
  `K(S_{t, a}) = ⌊(t + a − 1) / 2⌋` for all `1 ≤ a ≤ 4`, `a + 3 ≤ t`, `t + a ≥ 7`
  (`graphThreshold_completeSplit_eq_of_indep_le_four`), and give complete exact formulas for all
  `m ≥ 0` on `S_{5, m}` (`= 3`, `graphThreshold_completeSplit_five_eq`), `S_{6, m}`
  (`= 3` if `m ≤ 2`, else `4`, `graphThreshold_completeSplit_six_eq`), and `S_{7, m}` (`= 3` if
  `m ≤ 1`, `4` if `2 ≤ m ≤ 3`, else `5`, `graphThreshold_completeSplit_seven_eq`).
- `RoommatesGraph/HighGirthThreshold.lean` (Theorem 45): **odd-cycle (`C_{2s+1}`) relaxed
  obstructions, explicit triangle-free `10k − 5` regular extremals, arbitrary-girth `3`-colorable
  `2k`-regular degree-threshold attainment, and non-existence of finite forbidden-subgraph
  characterizations**. Generalizes Relaxed Lemma O and the Hakimi-cut lower-bound framework from
  triangles to arbitrary odd cycles `C_{2s+1}` (`not_isKStable_of_oddCycle_relaxed`,
  `not_graphBound_of_oddCycle_pad_matching_cut`, `graphThreshold_ge_of_oddCycle_pad_matching_cut`).
  Gives an explicit connected, triangle-free, `2k`-regular family on `10k − 5` vertices with
  `K(G) = k + 1` for every `k ≥ 1` (`exists_connected_triangleFree_regular_threshold_eq`) and full
  triangle-free attainment of `degreeThreshold Δ` for every `Δ : ℕ`
  (`exists_connected_triangleFree_attains_degreeThreshold`). Via an iterated `ℤ_2^E` edge-flip
  girth-doubling lift (`exists_connected_regular_bipartite_matching_of_girth_ge`), constructs for
  every `k ≥ 1` and `g ≥ 3` a connected, `3`-colorable, `2k`-regular graph with `egirth ≥ g`,
  `girth ≥ g`, and `K(G) = k + 1` (`exists_connected_regular_highGirth_threeColorable_threshold_eq`,
  plus full `degreeThreshold Δ` attainment for every `Δ ≥ 2, g ≥ 3`,
  `exists_connected_highGirth_threeColorable_attains_degreeThreshold`; the `k = 1` case `C_{2g+1}`
  recovers Chen's odd-cycle result). Consequently, for every `k ≥ 1` and `g ≥ 3`, there exists a
  connected, `3`-colorable, edge-minimal and vertex-minimal forbidden subgraph `H` for
  `GraphBound · k` with `egirth ≥ g`, `girth ≥ g`, `Δ(H) ≤ 2k`, and `K(H) = k + 1`
  (`exists_minimal_forbidden_subgraph_girth_ge`), proving that `{G : K(G) ≤ k}` admits neither a
  finite forbidden-subgraph characterization (`no_finite_forbidden_subgraph_characterization`) nor a
  finite forbidden-induced-subgraph characterization
  (`no_finite_forbidden_induced_subgraph_characterization`).
- `RoommatesGraph/MatchingNumber.lean` (Theorem 46): **complete exact matching-number extremal
  theorem (`max { K(G) : ν(G) ≤ m } = if m ≤ 2 then m + 1 else m` for every `m ≥ 0`)**, **Master
  High-Degree + Residual-Matching Bound**, and **exact small-matching-number clique dichotomies**
  with **no maximum-degree cap** and **no vertex-order cap**. Combining a two-stage maximal
  mutual-top-`k` + Gale–Shapley argument (`graphBound_of_highDeg_residualMatching_le_add_one`,
  `graphThreshold_le_of_highDeg_residualMatching`,
  `graphThreshold_le_of_highDegVerts_residualMatching`: if `X` contains all vertices of degree
  `≥ 2k` and `|X| + ν(G − X) ≤ k + 1`, then `K(G) ≤ k`) with the classical Tutte–Berge formula
  derived from Mathlib's `SimpleGraph.tutte` (`matchingNumber_le_barrier`,
  `exists_tutteBerge_barrier`) and connected-component decomposition
  (`graphBound_of_connectedComponents`) proves `K(G) ≤ if ν(G) ≤ 2 then ν(G) + 1 else ν(G)` for
  every finite simple graph `G` (`graphBound_of_matchingNumber_le`,
  `graphThreshold_le_matchingNumber`, `graphThreshold_eq_one_of_matchingNumber_eq_zero`,
  `graphThreshold_le_of_matchingNumber`), attained universally for every `m ≥ 0` by `K_{2m+1}`
  (`exists_matchingNumber_graphThreshold_eq`). Further gives complete dichotomies for small
  matching numbers: `ν(G) ≤ 1 ⇒ (K(G) = 2 ↔ ¬ G.CliqueFree 3)`
  (`graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree`,
  `graphThreshold_eq_two_iff_of_matchingNumber_le_one`) and `K(G) = 1` for connected `|V| ≥ 4`
  (`graphThreshold_eq_one_of_connected_matchingNumber_le_one`); `ν(G) ≤ 2 ⇒ (K(G) = 3 ↔ ¬ G.CliqueFree 5)`
  (`graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree`,
  `graphThreshold_eq_three_iff_of_matchingNumber_le_two`) and `K(G) ≤ 2` for connected `|V| ≥ 6`
  (`graphThreshold_le_two_of_connected_matchingNumber_le_two`).
- `RoommatesGraph/BlockBound.lean` (Theorem 47): **complete exact block-degree, cactus,
  block-order, and circumference stability threshold theory** with **no maximum-degree cap** and
  **no vertex-order cap**. Via a direct top-down alternating matching on any well-founded
  adhesion-`1` parent structure (`graphBound_of_blockParent`, `graphThreshold_le_of_blockParent`)
  and an inductive cut-vertex decomposition (`graphBound_of_blockMaxDegLe`,
  `isAcyclic_of_blockMaxDegLe_one`, `graphThreshold_eq_one_of_blockMaxDegLe_one`,
  `graphThreshold_le_of_blockMaxDegLe`), proves the exact block-degree extremal theorem
  `max { K(G) : Δ_block(G) ≤ d } = if d ≤ 1 then 1 else d + 1` for every `d ≥ 0`
  (`exists_blockMaxDegLe_graphThreshold_eq`: `K_1` for `d ≤ 1`, `TwoDeg.G d false` for `d ≥ 2`).
  Characterizes cactus graphs by `IsCactus G ↔ BlockMaxDegLe G 2`
  (`isCactus_iff_blockMaxDegLe_two`), establishing `K(G) ≤ 3` for every finite cactus graph
  (`graphBound_three_of_isCactus`, `graphThreshold_le_three_of_isCactus`) with exact maximum `3`
  attained on the connected `33`-vertex triangle cactus `TwoDeg.G 2 false`
  (`exists_cactus_graphThreshold_eq_three`). Also establishes the exact block-order extremal
  theorem `max { K(G) : order_block(G) ≤ b } = if b ≤ 2 then 1 else b` for every `b ≥ 0`
  (`blockMaxDegLe_of_blockMaxOrderLe`, `graphThreshold_le_of_blockMaxOrderLe`,
  `exists_blockMaxOrderLe_graphThreshold_eq`), and the sharp circumference phase transition:
  `c(G) ≤ 2 ⇒ K(G) = 1` (`graphThreshold_eq_one_of_circumferenceLe_two`),
  `c(G) ≤ 3 ⇒ K(G) ≤ 3` with exact maximum `3` (`blockMaxOrderLe_three_of_circumferenceLe_three`,
  `graphThreshold_le_three_of_circumferenceLe_three`,
  `exists_circumferenceLe_three_graphThreshold_eq_three`), whereas `c(G) ≤ 4` has unbounded
  threshold `K(G) = k + 1` and attains `degreeThreshold Δ` for every `Δ ≥ 0`
  (`exists_circumferenceLe_four_graphThreshold_eq`,
  `exists_circumferenceLe_four_attains_degreeThreshold`).
- `RoommatesGraph/TreewidthCodegree.lean` (Theorem 48): **strong-`3`-coloring / bounded-treewidth
  + `K_{2,c+1}`-free stability bounds, chordal `K_{2,c+1}`-free bounds, and outerplanar stability
  thresholds** with **no maximum-degree cap** and **no vertex-order cap**. Via a top-down
  independent-grabbed matching along a strong-`3`-coloring ordering
  (`graphBound_of_strongReach3_codegree`, `graphBound_one_of_codegreeLe_zero`,
  `graphThreshold_eq_one_of_codegreeLe_zero`,
  `graphThreshold_le_of_strongColoring3Le_codegreeLe`), proves `K(G) ≤ s₂ + c · s₃ + 1` (and
  `K(G) ≤ if c = 0 then 1 else s(c + 1) + 1`), yielding for every finite graph of treewidth `≤ w`
  and codegree `≤ c` (`K_{2,c+1}`-free) the universal bound
  `K(G) ≤ if w ≤ 1 ∨ c = 0 then 1 else w(c + 1) + 1` (`strongColoring3Le_of_treewidthLe`,
  `graphBound_one_of_treewidthLe_one`, `graphThreshold_eq_one_of_treewidthLe_one`,
  `graphBound_of_treewidthLe_codegreeLe`, `graphThreshold_le_of_treewidthLe_codegreeLe`,
  `graphThreshold_le_five_of_treewidthLe_two_c4Free`), and for chordal `K_{2,c+1}`-free graphs
  `TreewidthLe G (c + 1)` and `K(G) ≤ if c = 0 then 1 else (c + 1)^2 + 1`
  (`treewidthLe_of_isChordal_codegreeLe`, `graphThreshold_le_of_isChordal_codegreeLe`), with the
  **exact `C_4`-free chordal maximum `3`** (`blockMaxOrderLe_three_of_isChordal_c4Free`,
  `graphThreshold_le_three_of_isChordal_c4Free`, `exists_chordal_c4Free_graphThreshold_eq_three`).
  For **outerplanar graphs** (`IsOuterplanar G`), proves `CodegreeLe G 2`
  (`codegreeLe_two_of_isOuterplanar`) and `TreewidthLe G 2` (`treewidthLe_two_of_isOuterplanar`),
  yielding **`K(G) ≤ 7`** (`graphBound_seven_of_isOuterplanar`,
  `graphThreshold_le_seven_of_isOuterplanar`) and **`K(G) ≤ 5`** when `C_4`-free
  (`graphThreshold_le_five_of_isOuterplanar_c4Free`), paired with an explicit `417`-vertex
  connected outerplanar graph `OuterK5.G` (`Δ(G) ≤ 8`) attaining **`K(OuterK5.G) = 5`**
  (`OuterK5.card_V`, `OuterK5.isOuterplanar_G`, `OuterK5.connected_G`, `OuterK5.degree_le_eight`,
  `OuterK5.not_graphBound_four_G`, `OuterK5.graphBound_five_G`, `OuterK5.graphThreshold_G`,
  `exists_outerplanar_graphThreshold_eq_five`, so `5 ≤ max_{outerplanar} K(G) ≤ 7`) and
  `3 ≤ max_{C_4-free outerplanar} K(G) ≤ 5` (`twoDeg_two_isOuterplanar`,
  `exists_outerplanar_c4Free_graphThreshold_eq_three`). Also establishes the full double-necessity
  dichotomy and quantitative sharpness (`twoDeg_isChordal`, `twoDeg_treewidthLe_two`,
  `twoDeg_codegreeLe`, `exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq`,
  `exists_chordal_treewidthLe_two_graphThreshold_eq`, `codegreeLe_one_of_five_le_egirth`,
  `exists_c4Free_graphThreshold_eq`).
- `RoommatesGraph/OuterC4FreeK4.lean` (Theorem 49): **explicit `207`-vertex connected `C_4`-free
  outerplanar graph `OuterC4FreeK4.G` (`Δ(G) ≤ 7`) attaining `K(G) = 4`** (`OuterC4FreeK4.card_V`,
  `OuterC4FreeK4.isOuterplanar_G`, `OuterC4FreeK4.codegreeLe_one_G`, `OuterC4FreeK4.connected_G`,
  `OuterC4FreeK4.degree_le_seven`, `OuterC4FreeK4.not_graphBound_three_G`,
  `OuterC4FreeK4.graphBound_four_G`, `OuterC4FreeK4.graphThreshold_G`,
  `exists_outerplanar_c4Free_graphThreshold_eq_four`,
  `exists_treewidthLe_two_c4Free_graphThreshold_eq_four`), narrowing both
  `max_{C_4-free outerplanar} K(G)` and `max_{tw ≤ 2, C_4-free} K(G)` from `[3, 5]` (Theorem 48)
  to **`{4, 5}`** and strictly separating `C_4`-free outerplanar (`≥ 4`) from `C_4`-free chordal
  (`= 3`).
- `RoommatesGraph/TwoCoreThreshold.lean` (Theorem 50): **universal `2`-core stability reduction,
  exact `2`-core maximum-degree and pseudoforest thresholds, and feedback edge number bounds** with
  **no maximum-degree cap** and **no vertex-order cap**. Via a universal `2`-core pendant-forest
  extension (`exists_twoCore_peeling_list`, `bestOutRank_le_twoCoreDeg_add_one`,
  `exists_twoCore_extension`), proves the Master `2`-Core Asymmetric Bipartite High-Degree Bound
  (`graphBound_of_twoCore_highDeg_bipartite_asym`,
  `graphThreshold_le_of_twoCore_highDeg_bipartite_asym`,
  `graphThreshold_le_of_twoCore_maxDeg_bipartite`), the exact `2`-core degree threshold
  `Δ(twoCore G) ≤ d ⇒ K(G) ≤ d / 2 + 1` (`graphBound_of_twoCoreDeg_le`,
  `graphThreshold_le_of_twoCoreDeg_le`, sharp for every `d ≥ 2` at arbitrarily large `Δ(G)` via
  `exists_connected_twoCoreDeg_le_graphThreshold_eq`), exact pseudoforest and subcubic-`2`-core
  maximum `2` (`graphBound_two_of_isPseudoforest`, `graphThreshold_le_two_of_isPseudoforest`,
  `graphBound_two_of_twoCoreDeg_le_three`, `graphThreshold_le_two_of_twoCoreDeg_le_three`,
  `exists_pseudoforest_graphThreshold_eq_two`), and feedback edge number bounds (`fen = 0 ⇒ K = 1`,
  `fen ≤ 1 ⇒ IsPseudoforest`, `fen ≤ 2k − 1 ⇒ K ≤ k` for `k ≥ 2`, exact `max = 2` for
  `fen ∈ {1, 2, 3}`, general `K ≤ max(2, ⌊e / 2⌋ + 1)`, and `fen ≤ 6, K = 3` at arbitrarily large
  `Δ(G)`: `card_edgeFinset_add_one_le_of_isAcyclic`, `sum_twoCoreDeg_sub_two_le`,
  `graphBound_one_of_feedbackEdgeLe_zero`, `graphThreshold_eq_one_of_feedbackEdgeLe_zero`,
  `isPseudoforest_of_feedbackEdgeLe_one`, `graphBound_of_feedbackEdgeLe_odd`,
  `graphThreshold_le_two_of_feedbackEdgeLe_three`, `graphThreshold_le_of_feedbackEdgeLe`,
  `exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three`).
- `RoommatesGraph/FeedbackEdgeThreshold.lean` (Theorem 51): **exact power-law exponent separation
  between edge count `Θ(m^{1/2})` and feedback edge number `Θ(e^{2/3})`** with **no cap on `Δ(G)`
  or `|V(G)|`**, refuting the naive `O(e^{1/2})` conjecture for `fen(G)`. Proves the Master
  Degree-Exceedance Bound (`3 · |{v : k < G.degree v}| ≤ 2k + 2 ⇒ K(G) ≤ k`,
  `graphBound_of_card_deg_gt`, `graphThreshold_le_of_card_deg_gt`), exact `Θ(m^{1/2})` edge-count
  scaling (`6 |E(G)| < (2k + 3)(k + 1) ⇒ K(G) ≤ k`, `2 K(G)^2 + K(G) ≤ 6 |E(G)|`,
  `K(G)^2 < 3 |E(G)|`, matched by `K_{2r+1}` with `m < 4 K(G)^2` for all `m ≥ 3`, plus exact
  low-edge jump points `|E| ≤ 2 ⇒ K = 1` and `|E| ≤ 9 ⇒ K ≤ 2`:
  `graphBound_of_card_edgeFinset_sq`, `two_mul_graphThreshold_sq_add_le_six_mul_edges`,
  `graphThreshold_sq_lt_three_mul_edges`, `graphThreshold_eq_one_of_card_edgeFinset_le_two`,
  `graphBound_two_of_card_edgeFinset_le_nine`, `graphThreshold_le_two_of_card_edgeFinset_le_nine`,
  `exists_connected_card_edgeFinset_le_graphThreshold_ge`), the polynomial `O(e^{2/3})`
  feedback-edge upper bound (`(4e + k − 3)^2 ≤ (4k + 1)(k − 1)^2 ⇒ K(G) ≤ k` for `k ≥ 3`, hence
  `(K(G))^3 ≤ 8 e^2` for all `e ≥ 1`, sharp at `K_3`: `graphBound_of_feedbackEdgeLe_poly`,
  `graphThreshold_le_of_feedbackEdgeLe_poly`, `graphThreshold_cube_le_eight_mul_feedbackEdge_sq`),
  and the matching `Ω(e^{2/3})` connected family (`t` triangles joined to `t − 1` cliques `K_{2m}`
  with `(t − 1)m + 1` pendant leaves per clique vertex, balanced at `e = 36 s^3 + 9 s^2 + 1`,
  `K(G) = 3 s^2 + 2`, proving `e^2 ≤ 845 K(G)^3` for every `e ≥ 1` and refuting every `O(e^{1/2})`
  bound: `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge`,
  `exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq`,
  `exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq`,
  `exists_connected_feedbackEdgeLe_graphThreshold_cube_ge`,
  `exists_connected_feedbackEdgeLe_super_sqrt`).
- `RoommatesGraph/SmallFeedbackEdge.lean` (Theorem 52): **`2`-core two-high-degree bound,
  improved linear feedback-edge bound `fen ≤ 3k − 3`, and exact small-`fen` thresholds for
  `0 ≤ e ≤ 6`** with **no cap on `Δ(G)` or `|V(G)|`**. Proves that at most `2` vertices of
  `twoCore G` with `twoCoreDeg G v ≥ 2k` (`k ≥ 2`) guarantee `K(G) ≤ k`
  (`graphBound_of_twoCore_two_high_degree`, `graphThreshold_le_of_twoCore_two_high_degree`),
  yielding `FeedbackEdgeLe G (3k − 3) ⇒ K(G) ≤ k` (`graphBound_of_feedbackEdgeLe_three_mul`),
  `K(G) ≤ max(2, ⌈e / 3⌉ + 1)` (`graphThreshold_le_of_feedbackEdgeLe_div_three`), and exact
  `max { K(G) : fen(G) ≤ 6 } = 3` (`graphThreshold_le_three_of_feedbackEdgeLe_six`, sharp at
  `K_5`); and proves `FeedbackEdgeLe G 5 ⇒ K(G) ≤ 2` (`graphBound_two_of_feedbackEdgeLe_five`,
  `graphThreshold_le_two_of_feedbackEdgeLe_five`) via an oriented ear decomposition of `D_2`, a
  `5`-state finite automaton on arbitrary-length ears, and private-rank excess accounting, settling
  the exact values `max { K(G) : fen(G) ≤ e } = 1, 2, 2, 2, 2, 2, 3` for `e = 0, 1, 2, 3, 4, 5, 6`.
- `RoommatesGraph/FeedbackVertexSet.lean` (Theorem 53): **linear stability-threshold bounds via
  feedback vertex set `fvs(G)` and exact `fvs ≤ 1` threshold** with **no cap on `Δ(G)` or
  `|V(G)|`**, contrasting Theorem 37 (treewidth `≤ 2` unboundedness). Proves `fvs(G) = 0 ⇒ K(G) = 1`
  (`graphThreshold_eq_one_of_isAcyclic`), `K(G) ≤ max(2|S| + 1, 3|S| − 2)` via the Forest
  Independent Transversal Lemma and rooted-tree matching recursion
  (`graphBound_of_feedbackVertexSet`, `graphThreshold_le_of_feedbackVertexSet`), exact
  `F(1) = max { K(G) : fvs(G) ≤ 1 } = 3` (`graphThreshold_le_three_of_feedbackVertexSet_le_one`,
  `exists_feedbackVertexSet_one_graphThreshold_eq_three` via a connected `21`-vertex witness,
  refuting Conjecture B), and `F(t) ≥ ⌊(3t − 1) / 4⌋` for `t ≥ 3`
  (`exists_feedbackVertexSet_graphThreshold_ge`).
- `RoommatesGraph/FeedbackVertexTight.lean` (Theorem 54): **tighter feedback vertex set bounds,
  `F(2) ∈ {4, 5}`, and strict separation `V(t) < F(t)`** with **no cap on `Δ(G)` or `|V(G)|`**,
  shrinking the asymptotic slope interval `F(t) / t` from `[3 / 4, 3]` to **`[1, 5 / 2]`**. Proves
  the asymmetric forest independent transversal theorem (`|L_i| ≥ n + i`,
  `exists_indep_transversal_of_isAcyclic_asym`), cuts the upper bound via internal mutual-top-`k`
  matching and sorted oriented out-degrees to `K(G) ≤ max(2|S| + 1, ⌊(5|S| − 3) / 2⌋)`
  (`graphBound_of_feedbackVertexSet_tight`, `graphThreshold_le_of_feedbackVertexSet_tight`) and
  `K(G) ≤ 2|S| + 1` for all `1 ≤ |S| ≤ 6`
  (`graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`), and constructs the explicit
  connected `3t(2t^2 + 4t + 1)`-vertex gadget-triangle family `FvsLower.G t` proving `F(t) ≥ t + 2`
  for every `t ≥ 1` (`FvsLower.not_graphBound`, `FvsLower.graphThreshold_ge`,
  `FvsLower.graphThreshold_one`, `exists_connected_feedbackVertexSet_graphThreshold_ge_add_two`),
  narrowing `F(2)` to **`{4, 5}`** via a `102`-vertex witness
  (`exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five`), and universally separating
  `F(t)` from the vertex-cover extremal function `V(t)` (`V(t) + 2 ≤ F(t)` for all `t ≥ 1` and
  `V(t) + 4 ≤ F(t)` for all `t ≥ 5`: `graphThreshold_vertexCover_add_two_le_fvsLower`,
  `graphThreshold_vertexCover_add_four_le_fvsLower`).
- `RoommatesGraph/EdgeBipartization.lean` (Theorem 55): **exact `K(G) = 1` equivalences and sharp
  `0 → 1` phase transition for edge-bipartization `eb(G)`, odd-cycle transversal `oct(G)`, unique
  odd cycle, and block-threshold `BlockThresholdLe G b`**. Proves induced-subgraph monotonicity
  (`GraphBound.induce`, `graphThreshold_induce_le`), formalizes both directions of the classical
  `K(G) = 1 ↔ G bipartite ↔ G.Colorable 2 ↔ no odd cycle` characterization
  (`exists_bipartite_of_no_odd_cycle`, `odd_cycle_induce_isTwoConnected_and_ge_two`,
  `graphThreshold_eq_one_iff_bipartite`, `graphThreshold_eq_one_iff_colorable_two`,
  `graphThreshold_eq_one_iff_no_odd_cycle`), proves `oct(G) ≤ eb(G)` and
  `eb(G) = 0 ↔ oct(G) = 0 ↔ BlockThresholdLe G 1 ↔ K(G) = 1`
  (`oddCycleTransversalLe_of_edgeBipartizationLe`,
  `edgeBipartizationLe_zero_iff_graphThreshold_eq_one`,
  `oddCycleTransversalLe_zero_iff_graphThreshold_eq_one`,
  `blockThresholdLe_one_iff_graphThreshold_eq_one`), and constructs explicit connected odd-order
  (`EdgeBip.G k s`, `(2s + 1)(6k^2 − 8k + 3)` vertices, `k ≥ 1, s ≥ 1`) and even-order
  (`EdgeBipEven.G k s`, `(2s + 1)(6k^2 − 8k + 3) + 1` vertices, `k ≥ 2, s ≥ 1`) families with
  `Δ ≤ 2k`, `eb(G) = 1`, `oct(G) = 1`, `BlockThresholdLe G 2`, a unique simple odd cycle of
  arbitrary odd length `2s + 1`, and exact `K(G) = k + 1` — attaining `degreeThreshold Δ` for every
  `Δ ≥ 2` (with `K_1`, `eb = oct = 0 ≤ 1`, handling `Δ ≤ 1`; `exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq`,
  `exists_edgeBipartization_one_attains_degreeThreshold`,
  `exists_connected_even_edgeBipartization_one_blockThreshold_two_eq`).
- `RoommatesGraph/DegreeExceedance.lean` (Theorem 56): **sharp two-tier degree-exceedance bounds,
  exact `K(G)^2 ≤ |E(G)|` edge-count law, `[1/√2, 1]` asymptotic constant, and connected
  shared-blocker extremals**, with **no cap on `Δ(G)` or `|V(G)|`**, substantially sharpening
  Theorem 51. Proves the Master Local Two-Tier Bound (`∀ u ∈ H, |N(u) ∩ S| + |H| ≤ 2k ⇒ K(G) ≤ k`,
  `graphBound_of_highDeg_degInGt_add_card`, `graphThreshold_le_of_highDeg_degInGt_add_card`), global
  two-tier bound `|S| + |H| ≤ 2k + 1 ⇒ K(G) ≤ k` (`graphBound_of_card_deg_gt_add_highDeg`,
  `graphThreshold_le_of_card_deg_gt_add_highDeg`), pure `|S| ≤ k ⇒ K(G) ≤ k` (`1.5×` asymptotic constant
  gain over Theorem 51a, strictly sharper for all `k ≥ 3`, `graphBound_of_card_deg_gt_le`, `graphThreshold_le_of_card_deg_gt_le`), exact
  `D(1) = 3` (`graphThreshold_eq_one_of_card_deg_gt_one_le_two`), and `|{v : 2 < d(v)}| ≤ 3 ⇒ K(G) ≤ 2`
  narrowing `D(2)` to `{4, 5}` (`graphBound_two_of_card_deg_gt_two_le_three`,
  `graphThreshold_le_two_of_card_deg_gt_two_le_three`). Proves the exact quadratic edge-count law:
  `|E(G)| < (k + 1)^2 ⇒ K(G) ≤ k` for `k ≥ 2` (`|E(G)| ≤ 15 ⇒ K(G) ≤ 3`, bounding `16 ≤ e(4) ≤ 27`
  with `|E(K_{3,3,3})| = 27`, `card_edgeFinset_completeTripartite_three`), **`K(G)^2 ≤ |E(G)|`** for
  `K(G) ≥ 3` (`3×` sharper than Theorem 51b), unconditional **`K(G)^2 ≤ |E(G)| + 1`** (sharp at
  `K_1, K_3`) and **`K(G)(K(G) − 1) ≤ |E(G)|`** (`graphBound_of_card_edgeFinset_lt_sq`,
  `graphThreshold_le_of_card_edgeFinset_lt_sq`, `graphThreshold_sq_le_card_edgeFinset`,
  `graphThreshold_sq_le_card_edgeFinset_add_one`, `graphThreshold_mul_pred_le_card_edgeFinset`), and
  a matching connected lower bound `m < 2 K(G)^2 + 5 K(G) + 3` for all `m ≥ 3`, shrinking
  `max { K(G) : |E(G)| ≤ m } / √m` from `[1/2, √3]` to **`[1/√2, 1]`**
  (`exists_connected_card_edgeFinset_le_two_mul_sq`). Constructs the explicit connected
  `(3 + (2k − 2)(3k − 1))`-vertex shared-blocker family `DegExc.G k` (`k ≥ 2`) with
  `|S| = |H| = 2k + 1` and exact `K(DegExc.G k) = k + 1` (upper bound proved directly from
  Theorem 56a, strictly beating `K_{2k+3}`'s `2k + 3`), pinning `D(k) ∈ [k + 1, 2k + 1]` for all
  `k ≥ 1` (`DegExc.connected_G`, `DegExc.card_deg_gt`, `DegExc.card_deg_ge_two_mul`,
  `DegExc.not_graphBound_G`, `DegExc.graphThreshold_G_eq`,
  `exists_connected_card_deg_gt_two_mul_add_one`).
- `RoommatesGraph/TreedepthThreshold.lean` + `RoommatesGraph/TreedepthSix.lean` (Theorem 57):
  **exact treedepth boundedness phase transition (`td(G) ≤ 6 ⇒ K(G) ≤ 9` uniformly vs. `td(G) = 7`
  unbounded and attaining `degreeThreshold Δ` for every `Δ ≥ 0`)**, with **no cap on `Δ(G)` or
  `|V(G)|`**. Formalizes elimination-forest treedepth (`ElimForest`, `TreedepthLe`,
  `TreedepthLe.mono`, `TreedepthLe.of_le`, `treedepthLe_zero_iff`, `treedepthLe_one_iff`,
  `treedepthLe_completeGraph`), proves small-treedepth bounds `td ≤ 2 ⇒ K = 1` (exact:
  `graphBound_one_of_treedepthLe_two`, `graphThreshold_eq_one_of_treedepthLe_two`,
  `graphThreshold_eq_one_of_treedepthLe_one`), `td ≤ 3 ⇒ K ≤ 2` (exact max `2` attained by `K_3`:
  `graphBound_two_of_treedepthLe_three`, `graphThreshold_le_two_of_treedepthLe_three`,
  `exists_treedepthLe_three_graphThreshold_eq_two`), `td ≤ 4 ⇒ K ≤ 3`
  (`graphBound_three_of_treedepthLe_four`, `graphThreshold_le_three_of_treedepthLe_four`), and
  `td ≤ 5 ⇒ K ≤ 5` (`graphBound_five_of_treedepthLe_five`,
  `graphThreshold_le_five_of_treedepthLe_five`), proves the critical uniform bound **`td(G) ≤ 6 ⇒ K(G) ≤ 9`**
  (`graphBound_nine_of_treedepthLe_six`, `graphThreshold_le_nine_of_treedepthLe_six`) via a
  5-stage elimination-forest pipeline with `Top_5(v)` / `Z*(v)` level-`3` subtree reservation and
  8-branch coordinated level-`0`/`1` rematching, and proves that `TwoDeg.G k` (Theorem 37) has
  **`td(TwoDeg.G k _) ≤ 7`** (`twoDeg_treedepthLe_seven`), yielding connected odd- and even-order
  graphs with `td(G) ≤ 7`, `Δ(G) ≤ 2k`, and `K(G) = k + 1` attaining `degreeThreshold Δ` for every
  `Δ ≥ 0` (`exists_treedepthLe_seven_graphThreshold_eq`,
  `exists_even_treedepthLe_seven_graphThreshold_eq`,
  `exists_treedepthLe_seven_attains_degreeThreshold`).
- `RoommatesGraph/PathwidthThreshold.lean` (Theorem 58):
  **pathwidth stability thresholds and separation from treewidth (`pw(G) ≤ 1 ⇒ K(G) = 1`, uniform
  `pw(G) ≤ 2 ⇒ K(G) ≤ 7` and `pw(G) ≤ 3 ⇒ K(G) ≤ 16`, vs. `pw(G) ≤ 5` unbounded and attaining
  `degreeThreshold Δ` for every `Δ ≥ 0`)**, with **no cap on `Δ(G)` or `|V(G)|`**. Formalizes
  Robertson–Seymour pathwidth (`PathDecomp`, `PathwidthLe`, `PathwidthLe.mono`, `PathwidthLe.of_le`,
  `PathDecomp.ofIntervals`, `pathwidthLe_zero_iff`, `pathwidthLe_completeGraph`), proves that
  `pw(G) ≤ 1` implies acyclicity and exact `K(G) = 1` (`isAcyclic_of_pathwidthLe_one`,
  `graphThreshold_eq_one_of_pathwidthLe_one`, `graphThreshold_eq_one_of_pathwidthLe_zero`), proves
  the uniform constant bounds **`pw(G) ≤ 2 ⇒ K(G) ≤ 7`** (lower bound `K ≥ 2` at `K_3`, cleanly
  separating pathwidth from treewidth where `tw(G) = 2` is already unbounded by Theorem 37:
  `graphBound_seven_of_pathwidthLe_two`, `graphThreshold_le_seven_of_pathwidthLe_two`,
  `exists_pathwidthLe_two_graphThreshold_eq_two`) and **`pw(G) ≤ 3 ⇒ K(G) ≤ 16`** (lower bound
  `K ≥ 3` witnessed by `fvs1Graph` on `21` vertices: `graphBound_sixteen_of_pathwidthLe_three`,
  `graphThreshold_le_sixteen_of_pathwidthLe_three`, `fvs1Graph_pathwidthLe_three`,
  `exists_pathwidthLe_three_graphThreshold_eq_three`), and proves that `TwoDeg.G k` (Theorem 37) has
  **`pw(TwoDeg.G k _) ≤ 5`** (`twoDeg_pathwidthLe_five`), yielding connected odd- and even-order
  graphs with `pw(G) ≤ 5`, `Δ(G) ≤ 2k`, and `K(G) = k + 1` attaining `degreeThreshold Δ` for every
  `Δ ≥ 0` (`exists_pathwidthLe_five_graphThreshold_eq`,
  `exists_even_pathwidthLe_five_graphThreshold_eq`,
  `exists_pathwidthLe_five_attains_degreeThreshold`), pinning the pathwidth boundedness phase
  transition to `p* ∈ {3, 4}`.
- `RoommatesGraph/FactorCriticalBound.lean` (Theorem 59):
  **local `3`-factor-critical unmatched-set bounds, Ore/Dirac perfect-matching criteria,
  nonemptiness of `M_k(p)`, and odd-order `Δ ≤ 2k` pruning**. Proves Ore's induced-subgraph
  perfect-matching theorem (`exists_pm_of_ore_subset`) and Dirac local `3`-factor-criticality
  (`locally3FC_of_minDeg_subset`), generalizes Theorem 17's odd unmatched-set bijection from global
  `|V| − 3 ≤ d_G(v)` to arbitrary graphs with `Δ(G) ≤ 2k` and locally `3`-factor-critical
  unmatched set `U` (`locally3FC_unmatched_bijection`), proving `G.degree v = 2k`,
  `deg_{G[U]}(v) ≤ k + 1`, and `k − 1 ≤ |N_G(v) \ U|` for every `v ∈ U`
  (`locally3FC_unmatched_deg_le`), proves the general 1-swap no-cross-`M_k` and unconditional
  `|U|(2k − 1) ≤ k|V|` bound (`locally3FC_swap_unmatched_card_bound`), proves `M_k(p) ≠ ∅` for
  Dirac-degree even and odd counterexample graphs (`exists_goodEdge_of_dirac`), and packages
  `MaxDegBound`, `EvenDense5`, and the new local `3`-factor-critical bounds into a pure graph-only
  pruning theorem (`graphBound_of_locally3FC_prune`, `graphThreshold_le_of_locally3FC_prune`).
- `RoommatesGraph/TrapObstruction.lean` & `RoommatesGraph/InterlockingTight.lean` (Theorem 60):
  **interlocking multi-trap obstruction lemma, explicit `2k`-regular `6k − 11` family for `k = 4`
  and `k ≥ 6`, and exact settlement `f(4) = 13`**. Generalizes Theorem 22 by dropping
  `mate(a) ∉ T_s` and relaxing trap closure to `mate(y) ∈ T_r ∨ y = mate(w)`
  (`not_isKStable_of_interlocking_traps`, `not_graphBound_of_interlocking_traps`), then constructs
  the explicit `2k`-regular `(6k − 11)`-vertex family `InterlockingTight.G k` with three
  straddling mate pairs across `T_0, T_1, T_2` and proves `K(InterlockingTight.G k) = k + 1` for
  `k = 4` and all `k ≥ 6` (`InterlockingTight.card_V`, `InterlockingTight.degree_eq`,
  `InterlockingTight.not_graphBound`, `InterlockingTight.graphThreshold_eq`,
  `exists_regular_card_six_mul_sub_eleven`), breaking Theorem 24's `6k − 9` disjoint-mate barrier
  by `2` vertices. At `k = 4`, `exists_eight_regular_thirteen_threshold_five` proves `f(4) ≤ 13`
  in Lean (independently corroborated via [`tools/interlocking.py`](tools/interlocking.py) in
  `tools/certify_all.py` across all `88,973` matchings by `tools/check_witness.c`, plus `k = 4, 6`
  LRAT + `cake_lpr`), settling **`f(4) = 13`** together with the `12`-vertex `Δ ≤ 8` computation (`f(4) ≥ 13`).
- `RoommatesGraph/InterlockingTrapMin.lean` (Theorem 61): **exact minimality of
  `InterlockingTight.G k` (`6k − 11`, `k ≥ 4`) and exact `k = 5` obstruction (`21` vertices)
  among interlocking multi-trap obstructions**. Proves that every finite simple graph with
  `Δ(G) ≤ 2k` (`k ≥ 4`) admitting a `not_isKStable_of_interlocking_traps` profile has at least
  `6k − 11` vertices (`card_ge_of_interlocking_trap_obstruction`), and at `k = 5` has at least
  `21` vertices (`card_ge_of_interlocking_trap_obstruction_five`), proving that the omission of
  `k = 5` from `InterlockingTight.G k` is forced by the interlocking trap axioms and that
  `InterlockingTight.G k` (`k = 4, k ≥ 6`) and `SmallTight.G 5` (`k = 5`) attain the exact
  minimum possible order for every `k ≥ 4`.
- `RoommatesGraph/RelaxedTrapObstruction.lean` (Theorem 62): **unified relaxed-donation +
  interlocking multi-trap obstruction lemma, exact `K(K_{3, 5, 5}) = K(K_{3, 5, 6}) = 5`, and
  complete zero-exception classification of `K_{3, b, c}` and all `a ≤ 4` complete tripartite
  graphs**. Strictly generalizes `not_isKStable_of_interlocking_traps` (Theorem 60a, `Don = ∅`,
  weakening pairwise disjointness `Disjoint (T r) (T s)` to cross-trap mate separation
  `r ≠ s ⇒ ∀ w ∈ R r, mate w ∉ T s`), and generalizes `not_isKStable_of_party_relaxed`
  (Theorem 43.1, `T = R = ∅`) on instances satisfying `hpn` (`N(M) ⊆ B ∪ M`, genuinely required
  when `T ≠ ∅`) (`not_isKStable_of_relaxed_interlocking_traps`,
  `not_graphBound_of_relaxed_interlocking_traps`). Applies this with an explicit `13`-vertex
  profile on `K_{3, 5, 5}` (`T_0 = {6, 7, 8}`, `R_0 = {10}`, `Don_0 = {5, 9}`) to prove
  `¬ GraphBound K_{3, 5, 5} 4` (`not_graphBound_completeTripartite_three_five_five_four`) and
  hence `K(K_{3, 5, 5}) = K(K_{3, 5, 6}) = 5` (`graphThreshold_completeTripartite_three_five_five`,
  `graphThreshold_completeTripartite_three_five_six`), closing the last two `a = 3` open cases of
  Theorem 43j, settling `K(K_{3, b, c})` for all `b, c ≥ 1`
  (`graphThreshold_completeTripartite_three_eq`, `graphThreshold_completeTripartite_three_eq_all`),
  sharpening all seven remaining open complete tripartite diagonal lines to `a ≥ 5`
  (`graphThreshold_completeTripartite_eq_except_seven_lines_ge_five`), and completing the
  zero-exception classification of `K(K_{a, b, c})` for all `1 ≤ a ≤ b ≤ c` with `a ≤ 4`
  (`graphThreshold_completeTripartite_le_four_eq`).
- `RoommatesGraph/CubicComplementBound.lean` (Theorem 63): **pure Lean settlement of all
  `2k`-regular `(2k + 4)`-vertex graphs (cubic complements) for all `k ≥ 2`**. Proves purely in
  Lean (standard axioms only, zero SAT/LRAT, zero `native_decide`) via **two-`Q` one-way
  elimination** that in any `2k`-regular `(2k + 4)`-vertex graph (`k ≥ 2`): (i) an unmatched
  `K_3 ⊔ K_3` under a maximum-cardinality `M_k`-matching is impossible for **all `k ≥ 2`**
  (`not_k3k3_of_twoK_regular_order_add_four`: at most three `swapTwo_maxGood` moves +
  `k3k3_oneWay_two_q` yield `|Qnbrs(u)| ≤ 3 + |BotNbrs(u)|` with zero `IP` overhead, contradicting
  `5(2k - 2) + ∑ |BotNbrs| = ∑ |Qnbrs|` immediately for all `k ≥ 2`), and (ii) `K_3 ⊔ K_1` is
  eliminated for **all `k ≥ 2`** via matching-swap laws, exact mutual-bottom double-counting
  `6k - 6 + ∑_{v ∈ M} deg_Bot(v) = ∑_{v ∈ M} deg_Q(v) + 2|R_d|`, the zero-`IP` two-`Q` one-way
  rank-gap law `oneWay_two_q_wB`, exact `W2_out` cancellation in `degBot_of_Sgood_sharp`
  (`|S| ≤ 1 + deg_Bot(v)` for Pure-Good vertices), `degBot_at_Z_sharp`
  (`|S| ≤ 1 + deg_Bot(z) + |W_bad|` for `z ∈ Z`), and the swap-to-Pure-Good cap
  `degQ_add_eU_le_of_Qnbr_pg` (with `z2_g2_allk_arith` giving `6k - 6 ≤ 6k - 12` for `k ≥ 5`),
  establishing `K(G) ≤ k` for every
  `2k`-regular `(2k + 4)`-vertex graph and every even-order `2k`-regular graph on `|V| ≤ 2k + 4`
  vertices for **all `k ≥ 2`** (`graphBound_of_twoK_regular_order_add_four`,
  `graphThreshold_le_of_twoK_regular_order_add_four`,
  `graphBound_of_twoK_regular_even_card_le_add_four`,
  `graphThreshold_le_of_twoK_regular_even_card_le_add_four`, keeping all `k3k3_forces_ge_*` and
  `_le_seven` / `_le_six` / `_le_five` corollaries; sharp at `k = 1`, `K_3 ⊔ K_3`). Settles purely
  in Lean the entire infinite family of cubic complements for all `k ≥ 2`, including all `6`
  (`k = 2`), `21` (`k = 3`), **`94` (`k = 4`, upgrading the former `88`-graph / `305`-orbit /
  `97.9M`-add LRAT proof in `tools/certify_n12_reg8.py` to pure Lean)**, **`540` (`k = 5`, on the
  open `f(5)` frontier)**, **`4,207` (`k = 6`)**, **`42,110` (`k = 7`)**, and all higher `k ≥ 8`.
- On complete graphs the definition used here is the threshold of the problem statement
  (`graphThreshold_top`).

The construction: three *party* agents prefer each other cyclically, with `k − 1` *pads* between
two party agents in each list. The pads are in pairs of mates that rank each other first. The
pads are in three groups in a cycle (as in rock–paper–scissors): each pad ranks the pads of the
next group high, and the pads of the previous group low. A count of the pads that are not with
their mates gives a contradiction ([GRAPHS.md](GRAPHS.md), Lemma O and Section 4).

| Part | Who | In this repository |
|---|---|---|
| `K(G) ≤ ⌈(Δ + 1)/2⌉` | Fanelli and Moscardelli (Theorem 1); static form: Y. Chen (preprint, and `formal-conjectures` pull request 8616) | proved again (`exists_isKStable_of_rank_self_le`) |
| `K(G) = 1` iff `G` is bipartite | Gale and Shapley (1962); Abeledo and Isaak (1991) | formalized (both directions: `Bipartite.lean`, `EdgeBipartization.lean`) |
| The bound is attained for `Δ ≤ 5` | complete graphs (Fanelli and Moscardelli, Section 5; in Lean: yingchen066); odd cycles for `Δ = 2` (Chen) | follows from `Tight.no_stable` |
| The bound is attained for every `Δ ≥ 6`; `6k − 3` minimality for Lemma O (`R = ∅`); multi-trap & interlocking-trap obstructions, explicit `2k`-regular `6k − 9` (`k ≥ 4`) & `6k − 11` (`k = 4` and `k ≥ 6`, `f(4) ≤ 13`) families (`SmallTight.lean`, `InterlockingTight.lean`), & exact minimality for Theorem 22 (`6k − 9`, `TrapObstructionMin.lean`) and Theorem 60a (`6k − 11` for `k ≥ 4` and `21` at `k = 5`, `InterlockingTrapMin.lean`) | no earlier public result found | **new** |
| Monotonicity for subgraphs | for complete graphs only: yingchen066, samuelburbulla, pull request 8616 | **new** for general graphs |
| `τ(G) ≤ 3 ⇒ K(G) ≤ 2`, general vertex-cover bound `K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` (`K(G) ≤ τ(G)`, near-bipartite covers, and complete multipartite / tripartite with an unrestricted part, no `Δ(G)` cap, `VertexCoverGeneral.lean`), and `3 / 4` complete-split / vertex-cover lower bound `V(τ) ≥ ⌊(3τ − 4) / 4⌋` plus exact `K(K_{1,b,b}) = ⌊(b + 3) / 2⌋` & `K(K_{2,2k−1,2k−1}) = k + 1` (`ApexTripartite.lean`); unbounded threshold `K(G) = k + 1` and full degree-threshold attainment `K(G) = degreeThreshold Δ` on connected, `2`-degenerate, treewidth-`≤ 2`, `3`-colorable graphs (both odd and even order, `TwoDegenerateUnbounded.lean`); tightened vertex-cover bounds (`K(G) ≤ τ(G) − 1` for `τ ≥ 3`, exact `V(4) = 3`, pure-Lean `K(S_{6,3}) = 4`, `VertexCoverTight.lean`); asymmetric (`2|A| + |B| ≤ 2k`, exact `K(K_{1,b,c})`, `ThreeColorableBound.lean`) and sharp symmetric (`|A| + |B| ≤ 2k − 1`, universal `K(G) ≤ ⌊|V|/3⌋ + 1`, exact `K(K_{a,b,c})` for `c ≥ 2⌊(a+b)/2⌋ − 1`, `ThreeColorableSharp.lean`) `3`-colorable bounds, & even-order complete tripartite Discrete-IVT bound (`K(K_{2r,2m,2m}) ≤ r + m`, complete exact `K(K_{2,b,c})` for all `b, c ≥ 1`, `EvenTripartite.lean`); balanced-orientation universal dense minimum-degree lower bounds (`K(G) ≥ ⌊d/2⌋` odd `n + 3 ≤ 2d`, `K(G) ≥ ⌊(d−1)/2⌋` even `n + 4 ≤ 2d`), exact `K(K_{a,b,c})` for odd `a + b` (`2 ∣ c ∨ b < c`), exact 2-parameter even diagonal `K(K_{2r,2m,2m}) = r + m`, exact `K(K_{2m,2m,2m,2m}) = 3m`, & universal within-1 sandwiches for every `K_{a,b,c}` and every balanced `K_{t^r}` (`r ≥ 4`) (`BalancedOrientation.lean`); relaxed-orientation (Hakimi-cut) universal dense minimum-degree lower bounds, width-1 dense even regular graphs (`d/2 ≤ K(G) ≤ d/2 + 1`), exact `K(K_{(2m)^r}) = (r − 1)m` for `(r − 4)m ≤ 3` (incl. cocktail party `K(K_{2^r}) = r − 1` for `3 ≤ r ≤ 7`), & exact complete tripartite `K(K_{a, b, c})` for every `1 ≤ a ≤ b ≤ c` outside 7 one-parameter diagonal lines (incl. all `c ≥ a + 4`, all `K_{4, b, c}`, all `K_{3, b, c}` except `(5, 5), (5, 6)`, and odd-sum / even-sum odd diagonals) (`RelaxedOrientation.lean`); unified relaxed-donation + interlocking multi-trap obstruction (weakening `Disjoint (T r) (T s)` to cross-trap mate separation), exact `K(K_{3, 5, 5}) = K(K_{3, 5, 6}) = 5`, complete zero-exception `K(K_{3, b, c})` for all `b, c ≥ 1` and `K(K_{a, b, c})` for all `1 ≤ a ≤ b ≤ c` with `a ≤ 4`, and all seven remaining open complete tripartite lines sharpened to `a ≥ 5` (`RelaxedTrapObstruction.lean`); tighter vertex-cover bound `K(G) ≤ τ(G) − 2` (no degree cap, `τ ≥ 5`), sharp `3 / 4` complete-split lower bounds (`K(S_{t, m}) ≥ ⌊(3t − 1) / 4⌋`, `V(t) ≥ ⌊(3t − 1) / 4⌋`), exact `V(5) = 3, V(6) = 4, V(7) = 5`, and exact complete split thresholds (`K(S_{t, a}) = ⌊(t + a − 1) / 2⌋` for `1 ≤ a ≤ 4`, plus all `m ≥ 0` on `S_{5, m}, S_{6, m}, S_{7, m}`) (`VertexCoverSubTwo.lean`); odd-cycle (`C_{2s+1}`) relaxed obstructions & Hakimi-cut lower bounds, explicit triangle-free `2k`-regular `10k − 5` family attaining `degreeThreshold Δ`, universal `ℤ_2^E` girth-doubling lift, arbitrary-girth `3`-colorable `2k`-regular degree-threshold extremals (`egirth ≥ g, girth ≥ g, K = k + 1`), infinitely many connected `3`-colorable edge- and vertex-minimal forbidden subgraphs of arbitrary girth for `{G : K(G) ≤ k}`, and non-existence of finite forbidden-(induced-)subgraph characterizations for every `k ≥ 1` (`HighGirthThreshold.lean`; `k = 1` odd cycles credit Chen); complete exact matching-number extremal theorem `max { K(G) : ν(G) ≤ m } = if m ≤ 2 then m + 1 else m` for all `m ≥ 0` (universal `K_{2m+1}` witness), Master High-Degree + Residual-Matching Bound `|X| + ν(G − X) ≤ k + 1 ⇒ K(G) ≤ k`, connected-component decomposition, and exact small-matching-number clique dichotomies (`ν ≤ 1`: `K = 2 ↔ K_3 ⊆ G`; `ν ≤ 2`: `K = 3 ↔ K_5 ⊆ G`) & connected sharpenings (`MatchingNumber.lean`, using classical Tutte–Berge via Mathlib `SimpleGraph.tutte`); Master Block-Parent Bound, complete exact block-degree (`max { K(G) : Δ_block(G) ≤ d } = if d ≤ 1 then 1 else d + 1`) and block-order (`max { K(G) : order_block(G) ≤ b } = if b ≤ 2 then 1 else b`) extremal theorems for all `d, b ≥ 0`, exact cactus graph characterization (`IsCactus G ↔ BlockMaxDegLe G 2`) and `max { K(G) : G cactus } = 3` (`33`-vertex triangle cactus `TwoDeg.G 2`), and sharp circumference phase transition (`c ≤ 3 ⇒ K ≤ 3` exact max `3`, vs `c ≤ 4` unbounded & attains `degreeThreshold Δ`, no `Δ(G)` or `|V(G)|` cap, `BlockBound.lean`); Master Strong-`3`-Coloring + Codegree Bound (`K ≤ s₂ + c s₃ + 1`), bounded-treewidth + `K_{2,c+1}`-free bound (`K ≤ w(c + 1) + 1`, no `Δ` or `|V|` cap), chordal `K_{2,c+1}`-free bound & exact `C_4`-free chordal maximum `3`, outerplanar stability bounds (`5 ≤ max_{outerplanar} K(G) ≤ 7` via explicit `417`-vertex `OuterK5.G`, `3 ≤ max_{C_4-free outerplanar} K(G) ≤ 5`), and double-necessity dichotomy (`TreewidthCodegree.lean`); explicit `207`-vertex connected `C_4`-free outerplanar graph `OuterC4FreeK4.G` attaining `K(G) = 4` (narrowing `max_{C_4-free outerplanar} K` and `max_{tw ≤ 2, C_4-free} K` to `{4, 5}` and separating `C_4`-free outerplanar `≥ 4` from `C_4`-free chordal `= 3`, `OuterC4FreeK4.lean`); universal `2`-core stability reduction, exact `2`-core maximum-degree threshold `max { K(G) : Δ(twoCore G) ≤ d } = d / 2 + 1` (no `Δ(G)` cap), exact pseudoforest & subcubic-`2`-core maximum `2` (generalizing Chen's `K(C_{2m+1}) = 2` on odd cycles), and feedback edge number bounds (`fen = 0 ⇒ K = 1`, `fen ≤ 3 ⇒ K ≤ 2` exact max `2`, `fen ≤ e ⇒ K ≤ max(2, ⌊e / 2⌋ + 1)`, plus connected arbitrarily large-`Δ` witnesses, `TwoCoreThreshold.lean`); exact power-law exponent separation between edge count `Θ(m^{1/2})` (`3 |{deg > k}| ≤ 2k + 2 ⇒ K ≤ k`, `K^2 < 3|E|`, `|E| ≤ 2 ⇒ K = 1`, `|E| ≤ 9 ⇒ K ≤ 2`, matched by `K_{2r+1}` with `m < 4 K^2`) and feedback edge number `Θ(e^{2/3})` (`K^3 ≤ 8 e^2` sharp at `K_3`, matched by an explicit connected two-parameter family balanced at `e = 36 s^3 + 9 s^2 + 1, K = 3 s^2 + 2`, giving `e^2 ≤ 845 K^3` for all `e ≥ 1` and refuting every `O(e^{1/2})` bound, `FeedbackEdgeThreshold.lean`); `2`-core two-high-degree bound (`|{v ∈ twoCore G : twoCoreDeg v ≥ 2k}| ≤ 2 ⇒ K(G) ≤ k` for `k ≥ 2`), improved linear feedback-edge bound `fen(G) ≤ 3k − 3 ⇒ K(G) ≤ k` (`K(G) ≤ max(2, ⌈e / 3⌉ + 1)`, exact `max { K(G) : fen(G) ≤ 6 } = 3`), and sharp `fen(G) ≤ 5 ⇒ K(G) ≤ 2` via oriented ear decomposition & `5`-state finite automaton (settling exact `max { K(G) : fen(G) ≤ e } = 1, 2, 2, 2, 2, 2, 3` for `0 ≤ e ≤ 6`, `SmallFeedbackEdge.lean`); linear feedback-vertex-set bounds (`fvs = 0 ⇒ K = 1`, `K(G) ≤ max(2|S| + 1, 3|S| − 2)`, exact `F(1) = max { K(G) : fvs(G) ≤ 1 } = 3` on `21` vertices refuting Conjecture B, `F(t) ≥ ⌊(3t − 1)/4⌋`, `FeedbackVertexSet.lean`) and tightened feedback-vertex-set bounds via asymmetric forest independent transversals (`|L_i| ≥ n + i`), internal mutual-top-`k` matching + oriented out-degree sorting (`K(G) ≤ max(2|S| + 1, ⌊(5|S| − 3)/2⌋)`, `K(G) ≤ 2|S| + 1` for `1 ≤ |S| ≤ 6`), and connected `3t(2t^2 + 4t + 1)`-vertex gadget-triangle lower-bound family (`F(t) ≥ t + 2` for all `t ≥ 1`, shrinking `F(t)/t` to `[1, 5/2]`, `F(2) ∈ {4, 5}` on `102` vertices, and strict separation `V(t) + 2 ≤ F(t)` for `t ≥ 1` and `V(t) + 4 ≤ F(t)` for `t ≥ 5`, `FeedbackVertexTight.lean`); induced-subgraph monotonicity (`K(G[S]) ≤ K(G)`), zero-parameter equivalences (`eb(G) = 0 ↔ oct(G) = 0 ↔ BlockThresholdLe G 1 ↔ K(G) = 1`), and sharp phase transition at `eb(G) = 1`, `oct(G) = 1`, unique odd cycle of arbitrary odd length `2s + 1`, and `BlockThresholdLe G 2` attaining `K(G) = k + 1` and `degreeThreshold Δ` for every `Δ` on connected odd- and even-order graphs (`EdgeBipartization.lean`); sharp two-tier degree-exceedance bounds (`∀ u ∈ H, |N(u) ∩ S| + |H| ≤ 2k ⇒ K ≤ k`, `|S| + |H| ≤ 2k + 1 ⇒ K ≤ k`, `|S| ≤ k ⇒ K ≤ k`, `D(1) = 3`, `|{deg > 2}| ≤ 3 ⇒ K ≤ 2` narrowing `D(2) ∈ {4, 5}`), exact quadratic edge-count law (`|E| < (k + 1)^2 ⇒ K ≤ k` for `k ≥ 2`, `K^2 ≤ |E|` for `K ≥ 3`, unconditional `K^2 ≤ |E| + 1` and `K(K − 1) ≤ |E|`, `16 ≤ e(4) ≤ 27`, connected lower bound `m < 2 K^2 + 5 K + 3` shrinking `max K / √m` to `[1/√2, 1]`), and explicit connected shared-blocker extremals `DegExc.G k` (`|S| = |H| = 2k + 1`, `K = k + 1`, pinning `D(k) ∈ [k + 1, 2k + 1]`, `DegreeExceedance.lean`); exact treedepth boundedness phase transition (`td ≤ 2 ⇒ K = 1`, `td ≤ 3 ⇒ K ≤ 2` exact max `2`, `td ≤ 4 ⇒ K ≤ 3`, `td ≤ 5 ⇒ K ≤ 5`, critical uniform bound `td(G) ≤ 6 ⇒ K(G) ≤ 9` with no `Δ` or `|V|` cap, vs. `td(G) = 7` unbounded and attaining `degreeThreshold Δ` for every `Δ ≥ 0` via `TwoDeg.G k`, `TreedepthThreshold.lean`, `TreedepthSix.lean`); pathwidth stability thresholds and separation from treewidth (`pw ≤ 1 ⇒ K = 1` acyclic, uniform `pw ≤ 2 ⇒ K ≤ 7` with lower bound `K ≥ 2` at `K_3` separating pathwidth from `tw = 2`, uniform `pw ≤ 3 ⇒ K ≤ 16` with lower bound `K ≥ 3` at `21`-vertex `fvs1Graph`, vs. `pw ≤ 5` unbounded and attaining `degreeThreshold Δ` for every `Δ ≥ 0` via `TwoDeg.G k`, pinning `p* ∈ {3, 4}`, `PathwidthThreshold.lean`); multipartite bounds, even-order complete multipartite (`Δ ≤ 2k ⇒ K(G) ≤ k`, exact `K(K_{2m,2m,2m}) = 2m`), even-order joins of arbitrary bipartite graphs (`EvenBipartiteJoin.lean`, incl. `joinGraph` & `4`-colorable cross-complete graphs), & exact odd tripartite `K(K_{3,3,3}) = 4` + `K(K_{a,b,c}) = 4` family (`OddTripartiteThree.lean`); `α(G) ≤ 2` elementary Sumner dichotomy, even-order `α(G) ≤ 2` & co-bipartite bounds without max-degree `K_3 ⊔ K_1` (no minimum-degree hypothesis), & disconnected `α(G) ≤ 2` bound for `k ≥ 3` (`EvenAlphaTwo.lean`); degree-`≥ k` core bounds (`|H| ≤ 2k` with `≤ 1` non-neighbor per vertex in `H`, unconditional `k ≥ 3` core clique) & split-graph bounds (`|C| ≤ 2k, d(I) < k` and `k ≥ 2, |C| ≤ k + 1`) (`CoreClique.lean`); `|{v : d(v) ≥ 2k}| ≤ 2 ⇒ K(G) ≤ k`; cocktail party `K(K_{2k+2} − M) ≤ k`; even-order `|V| − 3 ≤ d(v) ≤ 2k ⇒ K(G) ≤ k` (incl. `2`-factor complements, sharp at `K_3 ⊔ K_3`); even-order `|V| − 4 ≤ d(v) ≤ 2k` `K_3 ⊔ K_1 / K_3 ⊔ K_3` dichotomy, claw-free complement bound (incl. `2k`-regular `2k + 4`-vertex claw-free cubic complements), `K_3 ⊔ K_1` cyclic-3-party & no-cross-`M_k` structure (`EvenDense4Struct.lean`), & max-degree obstruction / isolated-claw bounds (`EvenDense4MaxDeg.lean`); bipartite-extension lemmas, large-independent-set vertex cover bound, & even-order `|V| − 5 ≤ d(v) ≤ 2k` bound without max-degree `K_3 ⊔ K_1` (`EvenDense5.lean`); independent high-degree set `{v : d(v) ≥ 2k}` & asymmetric bipartite high-degree / bipartite max-degree / asymmetric complete multipartite bounds (`HighDegBipartite.lean`) ⇒ `K(G) ≤ k`, with exact sharpness via `2k`-vertex blocker gadgets (`HighDegSharp.lean`: `G[{d = 2k}] ≅ C_{2m+1}`, `|{d = 2k}| = 3`, triangle-free `G[{d = 2k}]`, even-order for `k ≥ 2`, all `K = k + 1`) and exact sharpness of Theorem 27's one-sided degree cap (`HighDegCapSharp.lean`: capless `k = 1`, and for all `k ≥ 2` connected odd/even graphs with `Δ ≤ 3k`, `|{d ≥ 2k}| = 4`, `G[{d ≥ 2k}] ≅ C_4`, `K = k + 1`); factor-critical cube-and-conquer soundness; near-perfect shielding & forced blocker; `|U| = 3` pad-to-party constraint, `Q`-propagation, `Q`-reachability zones (`|R_u ∪ S_u| ≤ k − 1`, `Q`-degree `≤ k − 2`), & master order bound `6k − 3 ≤ |V| + 2|R| + |Q|`; even-order `|U| ≥ 4`; odd dense unmatched-set bijection & bounds; general local `3`-factor-critical unmatched-set bijection, induced-degree cap `deg_{G[U]}(v) ≤ k + 1`, 1-swap `|U|(2k − 1) ≤ k|V|`, Ore/Dirac PM, `M_k(p) ≠ ∅`, and pure graph-only pruning (`FactorCriticalBound.lean`); pure Lean `K(G) ≤ k` for all `2k`-regular `(2k + 4)`-vertex graphs (cubic complements) and even-order `2k`-regular graphs on `|V| ≤ 2k + 4` vertices for **all `k ≥ 2`** (sharp at `k = 1`, `K_3 ⊔ K_3`), settling the entire infinite family including all `6 / 21 / 94 / 540 / 4,207 / 42,110 / ...` cubic complements and upgrading all `94/94` `8`-regular `12`-vertex graphs from LRAT to pure Lean (`CubicComplementBound.lean`); `(n = 11, Δ ≤ 8)` settlement (`certify_n11.py`) and independent `94/94` `8`-regular `12`-vertex corroboration (`certify_n12_reg8.py`) | no earlier public result found | **new** |
| `16,275` connected non-regular edge-maximal `(n = 12, Δ ≤ 8)` graphs at `k = 4`, giving `f(4) ≥ 13` (combined with Lean `InterlockingTight.G 4`, settling `f(4) = 13`) (`certify_n12_nonreg.py`, `results_n12_nonreg.jsonl.gz`) | no earlier result found | **COMPUTED** |

What Part 2 does not add:

- The method is not independent of earlier work. The obstruction (an odd cyclic party with pads
  between its agents) is from Fanelli and Moscardelli (Theorem 3). The party of three agents, the
  pads in pairs of mates and the counting argument are from the proof of Y. Chen for the lower
  bound on complete graphs. New: the statement of what that argument uses
  (`not_isKStable_of_party`), the construction with bounded degree and its minimality for Lemma O,
  and the structural upper bounds.
- It gives the worst case for each maximum degree. It does not give `K(G)` for each graph.

**Certified computed data (not in Lean; labeled COMPUTED in [GRAPHS.md](GRAPHS.md)).** Exact
`K(G)` for all `12,111` connected graphs on `3 ≤ n ≤ 8` vertices (`138` on `n = 7` and `3,586` on
`n = 8` have `K = 3`), independently verified end-to-end by one command
(`python3 tools/certify_all.py`, compiling and running standalone C checkers
[`tools/check_witness.c`](tools/check_witness.c) on all `11,875` witnesses (`11,859` `K ≥ 2`
census witnesses, `14` extra witnesses in `tools/data/`, `1` `SmallTight` `k = 4` witness, and `1`
`InterlockingTight` `k = 4` witness),
and [`tools/lrat_check.c`](tools/lrat_check.c) on all `877` CaDiCaL LRAT proofs: all `550`
`n ≤ 7` graphs not already covered by `Upper.lean`, `VertexCover.lean`, or `Card.lean` (the `444`
omitted `n ≤ 7` graphs are `300` `K = 2` [`40` `Upper.lean` only, `227` `VertexCover.lean` only,
`33` both] plus `144` `K = 3` [`6` `Upper.lean` on `n ≤ 6`, `138` `Card.lean` on `n = 7`]; the
`550` LRAT-checked graphs split into `70` bipartite `K = 1` graphs also covered by
`Bipartite.lean`, `216` `K = 2` graphs also covered by `TwoHighDeg.lean`, and `264` LRAT-only
`K = 2` graphs), all `308` non-LEAN edge-maximal `K ≤ 2` graphs on `n = 8`, all `14` Section
9/11 proofs via [`tools/certify_sec9_11.py`](tools/certify_sec9_11.py), the `3`
`SmallTight` `k = 4, 5, 6` proofs via [`tools/smalltight.py`](tools/smalltight.py), and the `2`
`InterlockingTight` `k = 4, 6` proofs via [`tools/interlocking.py`](tools/interlocking.py), plus the
`8/8` `n = 9, k = 3` positive control via `tools/certify_n11.py`), Lean's `Bipartite.lean` / `Upper.lean` /
`Card.lean` / `VertexCover.lean` / `TwoHighDeg.lean`, and a second independent Python verifier
[`tools/mono_indep.py`](tools/mono_indep.py). Each of the four 6-regular graphs with 9 vertices
(for example `K_{3,3,3}`) has a verified profile with no 3-stable matching
(`tools/data/r9_witnesses.txt`), so `2k + 3` is sharp for `k = 3`. By contrast, at `k = 4`,
**every graph on `≤ 11` vertices with `Δ(G) ≤ 8` satisfies `K(G) ≤ 4`**: `|V| ≤ 10` and the `2`
disconnected edge-maximal `(n = 11, Δ ≤ 8)` graphs are **LEAN**, and all `251/251` connected
edge-maximal graphs (verified by two independent enumerators in `tools/enum_n11_max.py` and
`tools/certify_n11.py --verify-enum`) are certified `LRAT_UNSAT` using Lean's factor-critical
cube-and-conquer soundness (`MaxDegBound.lean`) and `lrat_check` across `18,359` cubes
(`9,052 U + 2,049 TRI3 + 7,258 M4`; `1,185,296,837` verified LRAT clause additions, `5,971.7 s`
wall time in one command `python3 tools/certify_n11.py --verify-enum --jobs 4`; exact per-graph
12-key log shipped in `tools/data/results_n11.jsonl.gz`).
Thus `n = 2k + 3 = 11` is **not** sharp for `Δ ≤ 2k` at `k = 4`, and combined with
`SmallTight.lean` (`f(4) ≤ 15`), those `n ≤ 11` results gave `12 ≤ f(4) ≤ 15`; the `12`-vertex
computation below raises the lower bound to `f(4) ≥ 13` (**COMPUTED**), and `InterlockingTight.lean`
(`f(4) ≤ 13`, **LEAN**) now settles **`f(4) = 13`**. In a supervisor run of 2026-11-30 with the
public tools at `fac02bf`, 18,906 LRAT proofs covered the 18,359 cubes; `lrat_check` and
`cake_lpr` (commit `033aad5`) accepted each proof (`0` rejected; cube counts are fixed, and the
updated general certifier uses a deterministic conflict limit `cadical -c` so proof counts and
split-cube counts are also fixed across runs). Furthermore, `tools/smalltight.py` independently
verifies `SmallTight.G k` (`k = 4..30` structure, `k = 4` `check_witness`, and `k = 4, 5, 6`
LRAT proofs under both `lrat_check` and `cake_lpr`), `tools/interlocking.py` independently
verifies `InterlockingTight.G k` (`k = 4, 6..30` interlocking trap hypotheses, `k = 4`
`check_witness` [`88,973` matchings], and `k = 4, 6` LRAT proofs under both `lrat_check` and
`cake_lpr`), and `tools/certify_n12_reg8.py` (with
`tools/data/results_n12_reg8.jsonl.gz`) independently enumerates and corroborates all `94`
`8`-regular `12`-vertex graphs at `k = 4` (now proved purely in **LEAN** by Theorem 63,
`RoommatesGraph/CubicComplementBound.lean`; previously certified as `6` **LEAN** Theorem 20 + `88` `LRAT_UNSAT` across
`305` orbits = `303` `K_3 ⊔ K_1` + `2` `K_3 ⊔ K_3`, `97,934,219` LRAT clause additions, all
`305/305` accepted by both `lrat_check` and `cake_lpr`, plus an `n = 12, k = 4` positive
control).

**12-vertex `Δ(G) ≤ 8` lower bound at `k = 4` (`f(4) ≥ 13`; combined with `InterlockingTight.lean`, `f(4) = 13`) [COMPUTED + LEAN reductions].**
Conditional on the audited Python CNF encoder and two independently written, cross-checked C graph enumerators, `f(4) ≥ 13` is COMPUTED on top of Lean-proved structural reductions, with all 310,243 LRAT proofs live-checked by `lrat_check` and HOL4-verified `cake_lpr` (commit `033aad5`), SHA-256-logged, and deleted (deterministically reproducible with CaDiCaL `2.1.2`, not archived on disk). Every finite simple graph on `12` vertices with maximum degree at most `8` admits a `4`-stable matching for every strict preference profile (`f(4) ≥ 13`); combined with the matching **LEAN** upper bound `f(4) ≤ 13` (`Roommates.exists_eight_regular_thirteen_threshold_five` in `RoommatesGraph/InterlockingTight.lean`, improving `f(4) ≤ 15` of `SmallTight.lean`; no earlier result found), this settles **`f(4) = 13`**.
The structural reductions are proved in Lean 4 (standard axioms `[propext, Classical.choice, Quot.sound]` only): isomorphism invariance (`Roommates.GraphBound.of_equiv` in `RoommatesGraph/Transport.lean`), subgraph monotonicity (`Roommates.GraphBound.mono` in `RoommatesGraph/Mono.lean`, `Roommates.graphThreshold_mono` in `RoommatesGraph/Main.lean`), disjoint-union decomposition and small-order/degree bounds (`Roommates.graphThreshold_disjointUnion`, `Roommates.graphThreshold_le_of_card`, `Roommates.graphThreshold_le_of_degree` in `RoommatesGraph/Main.lean`), direct graph bounds (`Roommates.graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw` in `RoommatesGraph/EvenDense5.lean`, `Roommates.graphThreshold_le_of_even_bipartite_join` in `RoommatesGraph/EvenBipartiteJoin.lean`), and cube-pruning/structural rules (`Roommates.exists_max_good_matching`, `Roommates.isKStable_union_of_covers_highDeg`, `Roommates.no_isKStable_imp_exists_uncovered_max_good` in `RoommatesGraph/MaxDegBound.lean`; `Roommates.no_isKStable_even_card_unmatched_ge_four` in `RoommatesGraph/Tri3Bound.lean`; `Roommates.isKStable_union_of_bipartite_unmatched`, `Roommates.isKStable_union_of_bipartite_cover_edges` in `RoommatesGraph/EvenDense5.lean`; `Roommates.no_isKStable_card_unmatched_k3_k1` in `RoommatesGraph/EvenDense4Struct.lean`; single-profile `Aut(G)` orbit and triangle-orientation transport follows the construction inside `Roommates.GraphBound.of_equiv` in `RoommatesGraph/Transport.lean`, lines `35–73`).
The two C enumerators produce the identical canonical set of `16,393` edge-maximal `(n = 12, Δ ≤ 8)` graphs: `94` `8`-regular (all `94/94` now proved purely in **LEAN** by Theorem 63, `RoommatesGraph/CubicComplementBound.lean`; historically `6` Lean Theorem 20/28 + `88` independently corroborated in `tools/data/results_n12_reg8.jsonl.gz`), `8` disconnected non-regular (`2` Lean `[2,10]`/`[3,9]` + `6` `[1,11]` matching `tools/data/results_n11.jsonl.gz`), `15` connected non-regular by Lean Theorem 28 (`RoommatesGraph/EvenDense5.lean`), `1` connected non-regular by Lean Theorem 31 only (`RoommatesGraph/EvenBipartiteJoin.lean`), and `16,275` open connected non-regular graphs (`tools/data/results_n12_nonreg.jsonl.gz`).
Among the `16,275` open graphs, `3` (`n12_nr_00470`, `n12_nr_01426`, `n12_nr_01479`) have zero surviving cubes after the Lean-proved pruning rules (`0` LRAT proofs, `cake_lpr_checked: false`; independently checked `LRAT_UNSAT` by plain `tools/certify_n11.py` across `274` dual-checked proofs and `6,918,820` clause additions), and all `16,272` remaining graphs returned `LRAT_UNSAT` across `306,976` cubes (`208,224` `K_3 ⊔ K_1` + `98,752` `U`, `82` splits) and `310,243` LRAT refutations totaling `22,596,396,645` clause additions with `0` rejections and `0` `UNKNOWN` results (`41.8` hours wall time on `4` cores of an Apple M5 Pro (15 cores, 48 GiB RAM); `580,491.801 s` = `161.25` CPU-hours: `297,585.609 s` CaDiCaL, `116,250.316 s` `lrat_check`, `162,266.856 s` `cake_lpr`).
Because the raw `.cnf`/`.lrat` files would total roughly `12.1 TB` raw or `2.8 TB` gzipped (extrapolated from `535.91` B/add raw and `123.25` B/add gzipped measured on `3` cubes / `938,708` additions of `n12_nr_00100`), only each proof's SHA-256 hash is kept in `tools/data/results_n12_nonreg.jsonl.gz`; deterministic conflict limits (`-c 500000` / `-c 1000000`) make every proof and hash reproducible. The unverified program components to inspect are the Python CNF encoder (`tools/kg.py`, `tools/certify_n11.py`, `tools/certify_n12_nonreg.py`), the two cross-checked C enumerators (`tools/enum_n12_methodA.c`, `tools/enum_n12_methodB.c`), and the batch runner (`tools/run_n12_nonreg_batch.py`).

All claims in [GRAPHS.md](GRAPHS.md) carry explicit verification labels (**LEAN**,
**HAND**, **COMPUTED**, **EXTERNAL (not built here)**, or **SEARCH (no conclusion)**).

**Search for earlier work on non-complete graphs.** Same sources as above (plus arXiv, Zenodo,
Palomar, aiXiv, the five competing GitHub repositories, `google-deepmind/formal-conjectures` PRs
`#7853`, `#8470`, `#8547`, `#8616`, `#8635`, and targeted searches for degree bounds with
exceptional vertices, `"stable roommates"` with `"vertex cover"`, `"cocktail party"`,
`"factor-critical"`, `"independent set"`, `"2k+3"`, `"2-factor"`, `"near-perfect"`, `"unmatched"`,
`"complete tripartite"`, `"complete multipartite"`, `"claw-free"`, `"isolated claw"`,
`"6k - 3"`, `"6k - 9"`, `"6k - 11"`, `8`-regular `12`-, `13`-, and `15`-vertex results (`f(4) = 13`), multi-trap and interlocking-trap obstructions,
`"treewidth"`, `"2-degenerate"`, `"series-parallel"`, `"feedback vertex"`, `"complete split"`,
`"3-colorable"`, `"high girth"`, `"triangle-free"`, `"forbidden subgraph"`, `"matching number"`, `"block degree"`, `"cactus"`, `"circumference"`, `"outerplanar"`, `"chordal"`, `"strong coloring"`, `"K_{2,t}-free"`, `"2-core"`, `"pseudoforest"`, `"feedback edge"`, `"edge count"`, `"cyclomatic"`, `"ear decomposition"`, `"edge bipartization"`, `"odd cycle transversal"`, `"frustration index"`, `"unique odd cycle"`, `"block threshold"`, `"degree exceedance"`, `"shared blocker"`, `"K(G)^2"`, `"treedepth"`, `"elimination forest"`, `"pathwidth"`, `"path decomposition"`, `"K_{3,5,5}"`, relaxed-donation + interlocking traps, `"cubic complement"`, `"2k+4"`, `"10-regular"`, `"12-regular"`, `"14-regular"`, and `"almost stable"` on graph classes); last run on 2026-12-10 at 18:45 UTC
(covering Theorems 4–63, `TrapObstructionMin.lean`, `EvenDense4Struct.lean`,
`EvenDense4MaxDeg.lean`, `HighDegBipartite.lean`, `EvenDense5.lean`, `HighDegSharp.lean`,
`OddTripartiteThree.lean`, `EvenBipartiteJoin.lean`, `EvenAlphaTwo.lean`, `CoreClique.lean`,
`VertexCoverGeneral.lean`, `HighDegCapSharp.lean`, `ApexTripartite.lean`,
`TwoDegenerateUnbounded.lean`, `VertexCoverTight.lean`, `ThreeColorableBound.lean`,
`ThreeColorableSharp.lean`, `EvenTripartite.lean`, `BalancedOrientation.lean`, `RelaxedOrientation.lean`, `VertexCoverSubTwo.lean`, `HighGirthThreshold.lean`, `MatchingNumber.lean`, `BlockBound.lean`, `TreewidthCodegree.lean`, `OuterC4FreeK4.lean`, `TwoCoreThreshold.lean`, `FeedbackEdgeThreshold.lean`, `SmallFeedbackEdge.lean`, `FeedbackVertexSet.lean`, `FeedbackVertexTight.lean`, `EdgeBipartization.lean`, `DegreeExceedance.lean`, `TreedepthThreshold.lean`, `TreedepthSix.lean`, `PathwidthThreshold.lean`, `FactorCriticalBound.lean`, `InterlockingTight.lean`, `InterlockingTrapMin.lean`, `RelaxedTrapObstruction.lean`, `CubicComplementBound.lean`, the `94/94` `8`-regular `12`-vertex settlement, and the `12`-vertex `Δ ≤ 8` (`f(4) ≥ 13`) computation). Found: forests and
even cycles (`K = 1`), odd cycles (`K = 2`, Chen), the bipartite characterisation (Gale–Shapley,
Abeledo–Isaak), and monotonicity for complete graphs; unrelated `"almost stable"`, coalition-size
`"k-stable"` (ACM TEAC 2025), and vertex-cover roommates papers study different stability notions
rather than Fanelli–Moscardelli's rank-gap threshold `K(G)`. All five competing repositories and
all `formal-conjectures` PRs address only complete graphs `K_N`. Nothing was found on `Δ ≥ 6`, on
monotonicity for general graphs, on Theorems 4–63 (beyond `K(G) = 1 ↔ G bipartite` by Gale–Shapley and Abeledo–Isaak, and `K(C_{2m+1}) = 2` for `k = 1` by Chen) (`ObstructionMin.lean`, `VertexCover.lean`,
`Multipartite.lean`, `TwoHighDeg.lean`, `MaxDegBound.lean`, `Tri3Bound.lean`, `DenseBound.lean`,
`OddDenseBound.lean`, `EvenMultipartite.lean`, `EvenDense4.lean`, `Tri3QBound.lean`,
`TrapObstruction.lean`, `SmallTight.lean`, `TrapObstructionMin.lean`, `EvenDense4Struct.lean`,
`EvenDense4MaxDeg.lean`, `HighDegBipartite.lean`, `EvenDense5.lean`, `HighDegSharp.lean`,
`OddTripartiteThree.lean`, `EvenBipartiteJoin.lean`, `EvenAlphaTwo.lean`, `CoreClique.lean`,
`VertexCoverGeneral.lean`, `HighDegCapSharp.lean`, `ApexTripartite.lean`,
`TwoDegenerateUnbounded.lean`, `VertexCoverTight.lean`, `ThreeColorableBound.lean`,
`ThreeColorableSharp.lean`, `EvenTripartite.lean`, `BalancedOrientation.lean`, `RelaxedOrientation.lean`, `VertexCoverSubTwo.lean`, `HighGirthThreshold.lean`, `MatchingNumber.lean`, `BlockBound.lean`, `TreewidthCodegree.lean`, `OuterC4FreeK4.lean`, `TwoCoreThreshold.lean`, `FeedbackEdgeThreshold.lean`, `SmallFeedbackEdge.lean`, `FeedbackVertexSet.lean`, `FeedbackVertexTight.lean`, `EdgeBipartization.lean`, `DegreeExceedance.lean`, `TreedepthThreshold.lean`, `TreedepthSix.lean`, `PathwidthThreshold.lean`, `FactorCriticalBound.lean`, `InterlockingTight.lean`, `InterlockingTrapMin.lean`, `RelaxedTrapObstruction.lean`, `CubicComplementBound.lean`), on the `(n = 11, Δ ≤ 8)` settlement, on
the `8`-regular `12`-vertex settlement, or on the `12`-vertex `Δ ≤ 8` (`f(4) ≥ 13`) computation. If you know earlier work, please open an issue.

## Part 3: complexity (added on 2026-12-01)

For each fixed `k ≥ 2`, to decide if a strict profile has a `k`-stable matching is NP-complete:
with complete lists, with incomplete lists, and with incomplete lists of maximum degree at most
`2k` (added on 2026-12-02; with maximum degree at most `2k - 1` a `k`-stable matching always
exists, by Part 2). For complete lists the reduction also holds when `k` grows with `N`:
`k = ⌊cN⌋` for each rational `c < 1/2`, while `k = (N - 1) / 2` is always sufficient. Lean has
the reductions from 3-SAT (library `Complexity/`, 102 audited statements). At maximum degree `2k`
the reduction also holds on triangle-free graphs with a proper 3-colouring, while each
bipartite graph has a `k`-stable matching (added on 2026-12-03). For a vertex cover of size `τ`,
a core of at most `2τ² + 2τ` vertices decides the instance (added on 2026-12-04; not a kernel
in the formal sense). For complete lists on `N = 2k + 1 + b` agents with a fixed `b ≥ 2` and
a large `k`, an instance has a `k`-stable matching when a maximal matching of the mutual
top-`k` graph leaves many agents single (added on 2026-12-04; the complexity for a fixed `b`
stays open). On `2k + 3` agents a second family of profiles with no `k`-stable matching is
in Lean (the mutual top-`k` graph of its core is `K_{k,k}`; added on 2026-12-04). For each
profile on `2k + 3` agents with no `k`-stable matching, the mutual top-`k` graph has at most
`k²` edges (`k ≥ 3`), and three agents that a matching of that graph leaves single form a
directed 3-cycle (added on 2026-12-04; the complexity on `2k + 3` agents stays open).
Three standard facts are not formalized: 3-SAT is NP-complete, the reduction runs in polynomial
time, and the problem is in NP. For `k = 1` the problem is the stable roommates problem, which
is polynomial (Irving 1985). No earlier result found; no person of the field has read it. The
statements, the limits and the commands are in [Complexity/README.md](Complexity/README.md).

```lean
theorem Roommates.Complexity.exists_isKStable_completeProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Fin (Fintype.card (V φ k))),
        IsKStable ⊤ (completeProfileOfFormula φ (by omega)).partnerRank k μ) ↔
      φ.Satisfiable
```

## Part 4: preference lists with ties (added on 2026-12-01)

The source paper names ties as a direction for further study and fixes no rank for a tied
partner. Library `Ties/` studies four rank conventions; this model is ours. In Lean (191
audited statements): the degree threshold `(Δ + 2) / 2` holds for each convention; the `dense`
convention never changes a threshold; on complete graphs the other three conventions give
`(N + 1) / 2`, one more than strict lists for `N ≥ 7`; the `maxRank` convention can raise the
threshold of a graph by any amount, and so can `comp` and `midRank`; of `comp`, `midRank`
and `maxRank`, each one is above each other one on some graph, so the conventions have no
fixed order; exact thresholds for the
strong version; a reduction from weak stability to `k`-stability for each `k ≥ 2`. The answers
depend on the convention. No
earlier result found; no person of the field has read it. The statements and the limits are in
[Ties/README.md](Ties/README.md).

```lean
theorem Roommates.Ties.tiesCompleteThreshold_comp {N : ℕ} (hN : 1 ≤ N) :
    Roommates.Ties.tiesCompleteThreshold .comp N = (N + 1) / 2
```

## Part 5: convergence of `k`-blocking moves (added on 2026-12-03)

The source paper studies the dynamics in which a `k`-blocking pair leaves its partners and
matches; an instance is `k`-convergent when no sequence of such moves visits one matching two
times. Library `Convergence/` (2,733 audited statements) has, in Lean: each strict profile on a
graph `G` converges for `k` exactly when the vertices of degree at least `2k` span a forest
(the paper's Theorems 1 and 4 are special cases; also with one threshold for each agent); on a
forest each dynamics has at most `|A| · |B| ≤ ⌊n²/4⌋` moves, and paths attain `⌊n²/4⌋` (the
paper's bound is `|N|³/8`); on a bipartite graph a sequence of `k`-blocking moves reaches a
`k`-stable matching from each matching, for each `k ≥ 1` (`k = 1`: Roth and Vande Vate 1990),
and a sequence of at most `n²/2` moves does (added on 2026-12-09; for `k = 1` a known
theorem of Ackermann et al. 2011, and the proof here is that proof with `k` added);
for `k = 1` and a start that is a part of a stable matching, an exact condition for
reaching a GIVEN stable matching, and then at most `n²/4 + n` moves (added on
2026-12-10; partly known: the digraph of the condition is the jealousy graph of
Hoffman, Moeller and Paturi 2013; the question for each start stays open);
this weak convergence is not monotone in `k` (explicit profiles on `K_6` and `K_8`); for
`N ≥ 7` and `k = (N - 1) / 2` each profile on `K_N` has a `k`-stable matching, and some profile
has no path of `k`-blocking moves from the empty matching to one; one instance (a graph, a
profile and a threshold for each agent) converges exactly when a jump relation on its
active edges has no directed cycle (for `k = 1` the "if" direction is known); on the graphs of
the first statement each dynamics has at most `n²` moves (close to the paper's own proofs),
while one convergent instance can need exponentially many moves (known for `k = 1`); for weak
convergence of each profile on a graph, one sufficient condition and one obstruction that
are not a characterization (added on 2026-12-04; `k = 1` is known); on graphs with each
degree below `3k` the obstruction is the exact condition, and a sufficient condition holds for
the start from the empty matching (added on 2026-12-04); a matching can be reached from the
empty matching exactly when each of its edges is active, and a wider obstruction for that
start that is not an exact condition (added on 2026-12-04); a reduction from 3-SAT shows that to
decide weak convergence of each profile on a graph is coNP-hard for each fixed `k ≥ 2` on
graphs of maximum degree `2k`, from each start and from the empty matching, while each
degree below `2k` always gives convergence (added on 2026-12-04; the standard facts of
complexity theory that this needs are not formalized); for ONE profile, a reduction from
3-SAT on graphs of maximum degree `2k` with no triangle and a proper 3-colouring: a
sequence of `k`-blocking moves from the empty matching reaches a `k`-stable matching
exactly when the formula is satisfiable, for each `k ≥ 2`, while each degree below `2k` and
each bipartite graph always give yes (added on 2026-12-05); for ONE profile and EACH
start, a reduction from 3-SAT with incomplete lists and with complete lists: from each
matching a sequence of `k`-blocking moves reaches a `k`-stable matching exactly when the
formula is satisfiable, for each `k ≥ 2` (added on 2026-12-05; no upper bound and no
degree bound); a second reduction with incomplete lists, where a `k`-stable matching
always exists and the profile converges weakly from each start exactly when the
formula is NOT satisfiable; and the disjoint sum of the two, one profile for a pair of
formulas that converges weakly from each start exactly when the first is satisfiable
and the second is not (added on 2026-12-05); and the reduction for EACH start with
the answer "satisfiable" on graphs of maximum degree `4k + 3` (11 for `k = 2`; added on
2026-12-05); and, with incomplete lists, a reduction from 3-CNF formulas with two
groups of variables: one profile converges weakly from each start exactly when for
EACH value of the first group SOME value of the second makes the formula true, for
each `k ≥ 2` (added on 2026-12-05; that problem is complete for the class `Π₂ᵖ`, a fact
that is not formalized; no upper bound); and at a bounded degree the other two
reductions: the answer "NOT satisfiable" on graphs of maximum degree `3k + 2` (8 for
`k = 2`), where a `k`-stable matching always exists, and the pair "the first is
satisfiable and the second is not" at maximum degree `4k + 3` (added on 2026-12-05);
and a lemma that keeps weak convergence when incomplete lists are made complete by
one fixed order (under two conditions), with the answer "NOT satisfiable" for
COMPLETE lists as its use, and with it the reduction "for EACH value of the first
group SOME value of the second" for COMPLETE lists (added on 2026-12-05); and, for
each `k ≥ 2`, complete lists on `14m + 4k + 5` agents with a start from which a
`k`-stable matching is reached while each sequence of `k`-blocking moves that reaches
one has at least `4 · 2^m` moves (added on 2026-12-05; for `k = 1` a short path always
exists when a stable matching exists); and the reduction "for EACH value of the first
group SOME value of the second" on graphs of maximum degree `4k + 3` (added on
2026-12-05); and, on graphs of maximum degree `2k` (4 for `k = 2`), a profile that
converges weakly from each start exactly when the formula is NOT satisfiable, for
each `k ≥ 2`, while each profile on a graph of maximum degree below `2k` converges
weakly from each start (added on 2026-12-05); and, for a GIVEN start, a reduction
from quantified Boolean formulas: with incomplete lists and each `k ≥ 2`, a
`k`-stable matching is reached from the start exactly when the formula is true
(added on 2026-12-05; the truth of such formulas is complete for PSPACE, a fact
that is not formalized; for `k = 1` the question is polynomial), and the same
statement for COMPLETE lists and for graphs of maximum degree `4k + 2` (added on
2026-12-06), of maximum degree `3k` (6 for `k = 2`; added on 2026-12-09) and of
maximum degree `2k + 1` (5 for `k = 2`; added on 2026-12-10; at maximum degree `2k` each
reached matching is reached by at most `n³` moves); and,
for EACH start, the answer "satisfiable" and the pair statement
on graphs of maximum degree `3k` (6 for `k = 2`; added on 2026-12-06), and at the
same maximum degree the answer "for each value of a first group of variables some
value of a second group" (added on 2026-12-09); and an UPPER bound: on graphs of
maximum degree at most `2k`, each matching that `k`-blocking moves reach from an
acceptable start is reached by at most `n³` moves, for each `k ≥ 1` (added on
2026-12-09); and, on graphs of maximum degree `4k`, a start from which each
sequence of moves to a `k`-stable matching is exponentially long, for each
`k ≥ 2` (added on 2026-12-09), and, on graphs of maximum degree `2k + 1`, a start
and one matching that is reached from it with only exponentially long
sequences between the two (added on 2026-12-09), and, at the same maximum
degree `2k + 1`, a start from which each sequence of moves to a `k`-stable
matching is exponentially long (added on 2026-12-09), and, on a BIPARTITE graph
of maximum degree `2k + 1`, a start and one `k`-stable matching that is reached
from it with only exponentially long sequences between the two, while another
`k`-stable matching is near (added on 2026-12-09), and, on a bipartite graph of
maximum degree `2k + 1`, a start and a `k`-stable target that is reached exactly
when a quantified Boolean formula is true (added on 2026-12-10; for `k = 1` the same
question is known to be NP-hard), and, on a bipartite graph of maximum degree `2k`,
a start and a `k`-stable target that is reached exactly when a 3-SAT formula is
satisfiable (added on 2026-12-10; its gadgets follow a known reduction for `k = 1`),
and, at maximum degree below `2k`, an exact condition for the matchings that are
reached from a start (added on 2026-12-10; that each agent moves at most once there is
Theorem 1 of the source paper), and, for ordinary blocking pairs (`k = 1`), a KNOWN
theorem with a count: on each graph with a stable matching, some stable matching is
reached by at most `n` moves (added on 2026-12-10; the theorem is of Diamantoudi,
Miyagawa and Xue 2004, and its proof gives `3n` by counting), and the statement
with quantified Boolean formulas also for COMPLETE lists: on a complete bipartite
graph with two sides of the same size, a start and a `k`-stable target that is
reached exactly when the formula is true (added on 2026-12-10; a step on top of the
statement at maximum degree `2k + 1`; no statement that `k ≥ 2` is harder than
`k = 1`), and, on a bipartite graph in which no two vertices of degree at least
`2k` are neighbours (each sequence of moves ends there), a start and a `k`-stable
target that is reached exactly when a 3-SAT formula is satisfiable (added on
2026-12-10; an adaptation of a known reduction for `k = 1`; the degree of the high
vertices is not bounded), and the same with EACH degree at most `2k`: maximum
degree `2k` and no two vertices of degree `2k` neighbours (added on
2026-12-10; a stronger statement than the two before it; the variable gadget
follows the known reduction, a chain of splitters is added). For ordinary
blocking pairs (`k = 1`) and COMPLETE lists: a lemma (lists made complete at their
end reach the same acceptable matchings) and, with the KNOWN reduction of Hoefer
and Wagner proved again in Lean, "is this given stable matching reached" as a
reduction from 3-SAT (added on 2026-12-10; the reduction is not a result of this
library); and, for `k = 1` on bipartite graphs in which each agent of one side has
degree at most 2, a given stable matching is reached exactly when no "locked set"
exists, and then by a quadratic number of moves, with a normal form for sequences
of moves on each graph (added on 2026-12-10; the locked sets follow the fragments of
a paper of Rudov); and, for `k = 1` on bipartite graphs in which each agent has
degree at most 3, "is this given stable matching reached" as a reduction from
3-SAT (added on 2026-12-10; the agents of a variable are those of the known instance
of Hoefer and Wagner; the clause gadget and the chain of splitters are other
ones); and, for complete lists with as many firms as workers, "a non-trivial
fragment exists" (a notion of a paper of Rudov) is equivalent to a computed
Boolean that uses Gale-Shapley runs and no list of all stable matchings (added on
2026-12-10; the structure statements are known ones; the running time is not in
Lean), and a known theorem of that paper, proved again by another route: each
matching that is not stable reaches each stable matching by blocking pairs
exactly when that Boolean is false (added on 2026-12-10); and, for two sides of any
sizes with lists complete or not, a written-out fragment condition such that
each matching that is not stable reaches each stable matching exactly when
the condition does not hold, with a bound on the number of moves, an example
with 4 firms and 3 workers, and a computed test that is sound and complete
for that condition (added on 2026-12-10; the paper says that its results can be
extended to such markets and does not write the definition out); and, for ONE
set of agents on each graph (the stable roommates problem), a condition such
that each matching that is not stable reaches each stable matching exactly
when the condition does not hold, with a bound and examples (added on 2026-12-10;
that some stable matching is reached, and that not each one need be, are
known); and, for two sides of any sizes, the same condition for the dynamics
with best blocking pairs only (added on 2026-12-10; known for complete lists and
equal sides); and linear bounds on the number of moves to a given stable
matching (at most `2 n` from a part of a stable matching; at most `3 n + 5` in
the theorems on "each reaches each"), in place of quadratic ones (added on
2026-12-10); and short forms of the condition for one set of agents: no matching
with exactly one blocking pair that leads to a stable matching, and no proper
part of a stable matching whose blocking pairs are all between single agents
(added on 2026-12-10; other forms of the theorem above); and a family of
instances in which the least number of moves to a given stable matching is
`(3/2) n − 5`, so that the largest least number of moves is between
`(3/2) n − 5` and `2 n` (added on 2026-12-10); and a test for the condition for one
set of agents: given one stable matching and the set of the agents whose partner is
not the same in all stable matchings, the condition is a computed Boolean (a
pruning of lists in the manner of the first phase of Irving's algorithm; no
running time in Lean; added on 2026-12-10); and a second family of instances, with
`(3/2) n − 4` moves to a given stable matching for each even `n ≥ 12` (one move more
than the first family; added on 2026-12-10); and two examples (two sides with 4 + 4
agents and complete lists; one set of 8 agents) in which ONE stable matching is
reached from ONE matching by blocking pairs and not by best blocking pairs (added
on 2026-12-10); and an upper bound for the same question as the two families: from
a part of a stable matching, a stable matching that is reached is reached by at
most `(3/2) n − 4` moves, on each graph, so that for each even `n ≥ 12` the largest
least number of moves is `(3/2) n − 4` (added on 2026-12-12; the two parts as one Lean
statement, and the value 2 for 4 agents: `TargetExact.lean`, the same day); and the
value for EACH number of agents `n ≥ 4`: `3 ⌊n/2⌋ − 4`, and one less for 6 to 11 agents
(`TargetExactAll.lean` with two parts, added on 2026-12-23; a large part of the two
parts is a copy of lines of `TargetUpper.lean`, which is said there).
No earlier result found for
these statements, except where the text names one; no person of the field has read them. The
statements, the earlier work and the limits are in
[Convergence/README.md](Convergence/README.md).

```lean
theorem Roommates.Convergence.StrongChar.strongConvBound_iff_highDeg_acyclic
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic
```

## Check it

You need [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.24.0) and Mathlib
(`v4.24.0`) are pinned.

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of each end statement and of the main lemmas of both parts. The CI of this
repository runs the same three commands and fails if an axiom other than the three standard
ones appears.

## End statements

File [`RoommatesEven/Main.lean`](RoommatesEven/Main.lean), namespace `Roommates`.

```lean
theorem stabilityThreshold_le_half {N : ℕ} (hN : 7 ≤ N) : stabilityThreshold N ≤ (N - 1) / 2

theorem stabilityThreshold_lt_ceil_half {N : ℕ} (hN : 7 ≤ N) : stabilityThreshold N < (N + 1) / 2

theorem stabilityThreshold_eight_le : stabilityThreshold 8 ≤ 3
theorem stabilityThreshold_ten_le : stabilityThreshold 10 ≤ 4
theorem stabilityThreshold_twelve_le : stabilityThreshold 12 ≤ 5

theorem even_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 2)) :
    ∃ μ : Matching (Fin (2 * m + 2)), IsKStable ⊤ p.partnerRank m μ

theorem odd_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 1)) :
    ∃ μ : Matching (Fin (2 * m + 1)), IsKStable ⊤ p.partnerRank m μ

theorem stabilityThreshold_eq_of_lower {N : ℕ} (hN : 7 ≤ N)
    (hlow : (N - 1) / 2 ≤ stabilityThreshold N) : stabilityThreshold N = (N - 1) / 2
```

The condition `m ≥ 3` is necessary: `K(6) = 3`.

Part 2: file [`RoommatesGraph/Main.lean`](RoommatesGraph/Main.lean), namespace `Roommates`. The
definitions (`GraphProfile`, `graphThreshold`, `degreeThreshold`) are in
[`RoommatesGraph/Defs.lean`](RoommatesGraph/Defs.lean).

```lean
theorem degreeThreshold_eq (Δ : ℕ) : degreeThreshold Δ = (Δ + 2) / 2

theorem stabilityThreshold_lt_degreeThreshold {Δ : ℕ} (hΔ : 6 ≤ Δ) :
    stabilityThreshold (Δ + 1) < degreeThreshold Δ

theorem not_degreeBound {k : ℕ} (hk : 1 ≤ k) : ¬ DegreeBound (2 * k) k

theorem graphThreshold_tight {k : ℕ} (hk : 1 ≤ k) : graphThreshold (Tight.G k) = k + 1

theorem graphThreshold_mono {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) : graphThreshold G ≤ graphThreshold H

theorem graphThreshold_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α → β) (hf : Function.Injective f) (hmap : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    graphThreshold G ≤ graphThreshold H

theorem graphThreshold_disjointUnion {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphThreshold (disjointUnion G H) = max (graphThreshold G) (graphThreshold H)

theorem graphThreshold_le_of_card (G : SimpleGraph α) [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card α) : graphThreshold G ≤ (Fintype.card α - 1) / 2

theorem graphThreshold_top (n : ℕ) :
    graphThreshold (⊤ : SimpleGraph (Fin n)) = stabilityThreshold n

theorem half_le_stabilityThreshold {N : ℕ} (hN : 7 ≤ N) :
    (N - 1) / 2 ≤ stabilityThreshold N

theorem stabilityThreshold_eq_half {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N = (N - 1) / 2

theorem stabilityThreshold_eq_of_le_six {N : ℕ} (h1 : 1 ≤ N) (h6 : N ≤ 6) :
    stabilityThreshold N = (N + 1) / 2

theorem stabilityThreshold_eq {N : ℕ} (hN : 1 ≤ N) :
    stabilityThreshold N = if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2

theorem graphThreshold_top_eq {N : ℕ} (hN : 1 ≤ N) :
    graphThreshold (⊤ : SimpleGraph (Fin N)) = if N ≤ 6 then (N + 1) / 2 else (N - 1) / 2

theorem card_ge_of_party_obstruction ... : 6 * k - 3 ≤ Fintype.card α

theorem graphThreshold_le_two_of_vertexCover_le_three {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) (hS_cover : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) (hS_card : S.card ≤ 3) :
    graphThreshold G ≤ 2

theorem graphThreshold_completeMultipartite_eq_two {r : ℕ} (a : Fin r → ℕ)
    (hr : 3 ≤ r) (hpos : ∀ i, 1 ≤ a i) (i₀ : Fin r)
    (hcover : ∑ i ∈ Finset.univ.erase i₀, a i ≤ 3) :
    graphThreshold (completeMultipartite a) = 2

theorem graphThreshold_completeTripartite_le (t : ℕ) :
    graphThreshold (completeTripartite t) ≤ t + 1

theorem graphThreshold_completeTripartite_ge {t : ℕ} (ht : 3 ≤ t) :
    t ≤ graphThreshold (completeTripartite t)

theorem graphThreshold_eq_one_of_bipartite {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    graphThreshold G = 1

theorem graphThreshold_le_of_two_high_degree {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hS_card : S.card ≤ 2) (hlow : ∀ v ∉ S, G.degree v ≤ 2 * k - 1) :
    graphThreshold G ≤ k

theorem no_isKStable_imp_exists_uncovered_max_good ...
theorem no_isKStable_card_unmatched_eq_three ...

theorem graphThreshold_le_of_even_minDegree_sub_two {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (heven : 2 ∣ Fintype.card α)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k) (hmindeg : ∀ v, Fintype.card α - 2 ≤ G.degree v) :
    graphThreshold G ≤ k

theorem graphThreshold_cocktailParty_le {k : ℕ} (hk : 1 ≤ k) :
    graphThreshold (cocktailParty (k + 1)) ≤ k

theorem graphThreshold_le_of_highDeg_indep {α : Type*} [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hindep : ∀ u v, G.Adj u v → ¬(2 * k ≤ G.degree u ∧ 2 * k ≤ G.degree v)) :
    graphThreshold G ≤ k

-- RoommatesGraph/Tri3Bound.lean (|U| = 3 pad-to-party constraint, master order bound, even |U| ≥ 4):
theorem no_isKStable_card_unmatched_eq_three_pad_to_party ...
theorem no_isKStable_card_unmatched_eq_three_pad_unique_party ...
theorem no_isKStable_card_unmatched_eq_three_master_bound ...
  -- 6 * k - 3 ≤ Fintype.card α + 2 * R.card + Q.card
theorem card_ge_six_mul_sub_three_of_card_unmatched_eq_three ...
  -- R = ∅ ∧ Q = ∅ → 6 * k - 3 ≤ Fintype.card α
theorem exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three ...
  -- 4 ≤ k ∧ |V| = 2 * k + 3 ∧ Q = ∅ → ∃ mate pair {v, μ₀ v} both ranking distinct u₁ ≠ u₂ ∈ U in top k
theorem no_isKStable_even_card_unmatched_ge_four ...
  -- 2 ∣ Fintype.card α → 4 ≤ |U| ∧ 2 ∣ |U|

-- RoommatesGraph/DenseBound.lean (even-order |V| − 3 dense bound, sharpness, near-perfect shielding):
theorem exists_pm_of_minDeg_sub_three ...
theorem graphBound_of_even_minDeg_sub_three ...
theorem graphThreshold_le_of_even_minDeg_sub_three ...
theorem graphThreshold_le_of_order_twoK_add_two ...
theorem not_graphBound_twoTrianglesGraph_one ...
theorem two_le_graphThreshold_twoTrianglesGraph : 2 ≤ graphThreshold twoTrianglesGraph
theorem isKStable_union_nearPerfect ...
theorem no_stable_nearPerfect_blocker ...

-- RoommatesGraph/OddDenseBound.lean (|U| = 3 Q-propagation; odd dense |U| ≥ 9 & α ≤ 2 |U| ≥ 7 bounds):
theorem tri3_qEdge_pad_to_party ...
theorem tri3_qEdge_same_party ...
theorem tri3_qEdge_unique_party ...
theorem exists_pm_of_minDeg_sub_three_alpha_le_two ...
theorem dense_odd_unmatched_bijection ...
theorem dense_alpha2_unmatched_bijection ...
theorem dense_odd_unmatched_card_le ...
  -- |U| * (2 * k - 1) ≤ k * |V| (arbitrary Q)
theorem dense_odd_unmatched_quad_bound ...
  -- |U| * (|U| - 4) ≤ |V| + |Q|
theorem dense_odd_unmatched_le_seven ...
  -- k ≤ 6 ∧ |V| ≤ 2 * k + 3 → |U| ≤ 7 (arbitrary Q)
theorem dense_alpha2_unmatched_card_le ...
theorem dense_alpha2_unmatched_quad_bound ...
theorem dense_alpha2_unmatched_le_five ...
  -- k ≤ 4 ∧ |V| ≤ 2 * k + 3 ∧ α(G) ≤ 2 → |U| ≤ 5 (arbitrary Q)

-- RoommatesGraph/EvenMultipartite.lean (even-order complete multipartite & exact K(K_{2m,2m,2m}) = 2m):
theorem graphBound_of_even_multipartite ...
theorem graphBound_completeMultipartite_of_even ...
theorem graphThreshold_completeMultipartite_le_even ...
theorem graphBound_completeTripartite_of_even ...
theorem graphThreshold_completeTripartite_eq_even {t : ℕ} (ht : 2 ≤ t) (heven : 2 ∣ t) :
    graphThreshold (completeTripartite t) = t
theorem graphThreshold_completeTripartite_four :
    graphThreshold (completeTripartite 4) = 4

-- RoommatesGraph/EvenDense4.lean (even-order |V| − 4 dichotomy & claw-free cubic complements):
theorem exists_pm_of_minDeg_half ...
theorem exists_pm_of_minDeg_sub_four ...
theorem even_four_trichotomy ...
theorem even_six_minDeg_two_trichotomy ...
theorem even_minDeg_sub_four_unmatched_dichotomy ...
theorem graphBound_of_even_minDeg_sub_four_clawFree ...
theorem graphThreshold_le_of_even_minDeg_sub_four_clawFree ...
theorem graphThreshold_le_of_order_twoK_add_four_clawFree ...

-- RoommatesGraph/Tri3QBound.lean (|U| = 3 Q-reachability zone partition & Q-degree bounds):
theorem tri3_qReach_disjoint_party ...
theorem tri3_qReach_disjoint_mates ...
theorem tri3_mates_R_qIndep ...
theorem tri3_card_qReach_le ...
theorem tri3_sum_card_qReach_le ...
theorem tri3_qDeg_le_of_mate_in_R ...

-- RoommatesGraph/TrapObstruction.lean (multi-trap obstruction lemma, nonempty R_r):
theorem not_isKStable_of_traps ...
theorem not_graphBound_of_traps ...
theorem graphThreshold_eq_of_traps ...

-- RoommatesGraph/SmallTight.lean (explicit 2k-regular 6k − 9 family for k ≥ 4, f(4) ≤ 15):
theorem SmallTight.card_V (k : ℕ) (hk : 4 ≤ k) : Fintype.card (SmallTight.V k) = 6 * k - 9
theorem SmallTight.degree_eq (k : ℕ) (hk : 4 ≤ k) (v : SmallTight.V k) : (SmallTight.G k).degree v = 2 * k
theorem SmallTight.not_graphBound (k : ℕ) (hk : 4 ≤ k) : ¬ GraphBound (SmallTight.G k) k
theorem SmallTight.graphThreshold_eq (k : ℕ) (hk : 4 ≤ k) : graphThreshold (SmallTight.G k) = k + 1
theorem exists_regular_card_six_mul_sub_nine {k : ℕ} (hk : 4 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 6 * k - 9 ∧ (∀ v, G.degree v = 2 * k) ∧ graphThreshold G = k + 1
theorem exists_eight_regular_fifteen_threshold_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 15 ∧ (∀ v, G.degree v = 8) ∧ graphThreshold G = 5

-- RoommatesGraph/TrapObstructionMin.lean (exact 6k − 9 minimality for Theorem 22, k ≥ 4):
theorem card_ge_of_trap_obstruction ...

-- RoommatesGraph/EvenDense4Struct.lean (K_3 ⊔ K_1 cyclic-3-party & no-cross-M_k structure):
theorem no_isKStable_card_unmatched_k3_k1 ...
theorem even_minDeg_sub_four_no_isKStable_reduction ...

-- RoommatesGraph/EvenDense4MaxDeg.lean (even |V| - 4 without max-degree obstructions; |V| = 2k + 2 without isolated K_{1,3}):
theorem even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction ...
theorem graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction ...
theorem even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw ...
theorem graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw ...

-- RoommatesGraph/HighDegBipartite.lean (bipartite high-deg / max-deg / asymmetric complete multipartite):
theorem graphBound_of_highDeg_bipartite_asym ...
theorem graphThreshold_le_of_highDeg_bipartite_asym ...
theorem graphBound_of_maxDeg_bipartite ...
theorem graphThreshold_le_of_maxDeg_bipartite ...
theorem completeMultipartite_degree ...
theorem graphBound_completeMultipartite_of_two_large_parts ...
theorem graphThreshold_completeMultipartite_le_of_two_large_parts ...
theorem graphThreshold_completeTripartite_le_of_sum_le ...

-- RoommatesGraph/EvenDense5.lean (bipartite extensions / large-indep vertex cover / even |V| - 5):
theorem isKStable_union_of_bipartite_unmatched ...
theorem isKStable_union_of_bipartite_cover_edges ...
theorem graphBound_of_vertexCover_large_indep ...
theorem graphThreshold_le_of_vertexCover_large_indep ...
theorem graphBound_of_even_minDeg_sub_five_no_maxDeg_claw ...
theorem graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw ...
theorem graphBound_of_even_minDeg_sub_five_clawFree ...
theorem graphThreshold_le_of_even_minDeg_sub_five_clawFree ...
theorem graphThreshold_le_of_order_twoK_add_four_minDeg_sub_five_no_maxDeg_claw ...

-- RoommatesGraph/HighDegSharp.lean (Theorem 29: sharpness of Theorems 8 and 27 for all k ≥ 1):
theorem HighDegSharp.graphThreshold_sharpGraph ...
theorem exists_connected_oddCycle_maxDeg_graphThreshold_eq ...
theorem exists_connected_even_oddCycle_maxDeg_graphThreshold_eq ...
theorem exists_connected_three_maxDeg_graphThreshold_eq ...
theorem exists_connected_even_three_maxDeg_graphThreshold_eq ...
theorem exists_connected_triangleFree_maxDegSubgraph_graphThreshold_eq ...

-- RoommatesGraph/OddTripartiteThree.lean (Theorem 30: exact K(K_{3,3,3}) = 4 & complete tripartite sharpness):
theorem graphThreshold_completeTripartite_three ...
theorem graphThreshold_completeMultipartite_three ...
theorem four_le_graphThreshold_completeTripartite_of_ge_three ...
theorem graphThreshold_completeTripartite_eq_four ...

-- RoommatesGraph/EvenBipartiteJoin.lean (Theorem 31: even-order joins of arbitrary bipartite graphs):
theorem graphBound_of_even_bipartite_join ...
theorem graphThreshold_le_of_even_bipartite_join ...
theorem graphThreshold_le_of_even_two_bipartite_join ...
theorem graphThreshold_joinGraph_le_of_even_bipartite ...
theorem graphThreshold_le_of_even_four_coloring_cross_complete ...

-- RoommatesGraph/EvenAlphaTwo.lean (Theorem 32: α(G) ≤ 2 Sumner dichotomy & co-bipartite / disconnected bounds):
theorem even_alpha_le_two_dichotomy ...
theorem exists_pm_of_connected_even_alpha_le_two ...
theorem graphBound_of_even_alpha_le_two_no_maxDeg_claw ...
theorem graphThreshold_le_of_even_alpha_le_two_no_maxDeg_claw ...
theorem graphThreshold_le_of_even_coBipartite_no_maxDeg_claw ...
theorem graphThreshold_le_of_disconnected_alpha_le_two ...

-- RoommatesGraph/CoreClique.lean (Theorem 33: degree-≥ k core bounds & split-graph thresholds):
theorem graphBound_of_core_nonAdj_le_one ...
theorem graphThreshold_le_of_core_nonAdj_le_one ...
theorem graphThreshold_le_of_core_clique ...
theorem graphThreshold_le_of_core_clique_of_three_le ...
theorem graphThreshold_le_of_split_small_indep_deg ...
theorem graphThreshold_le_of_split_clique_le_add_one ...

-- RoommatesGraph/VertexCoverGeneral.lean (Theorem 34: general vertex-cover bound K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)):
theorem graphBound_of_vertexCover_internal_deg ...
theorem graphThreshold_le_of_vertexCover_internal_deg ...
theorem graphThreshold_le_of_vertexCover_le ...
theorem graphThreshold_le_of_vertexCover_add_one_maxDeg ...
theorem graphThreshold_le_of_vertexCover_matching ...
theorem graphThreshold_completeMultipartite_le_of_cover_parts ...
theorem graphThreshold_completeTripartite_le_of_two_parts ...

-- RoommatesGraph/HighDegCapSharp.lean (Theorem 35: sharpness of Theorem 27 one-sided degree cap):
theorem graphThreshold_eq_one_of_highDeg_bipartite ...
theorem HighDegCapSharp.graphThreshold_capGraph ...
theorem exists_connected_bipartite_highDeg_graphThreshold_eq ...
theorem exists_connected_even_bipartite_highDeg_graphThreshold_eq ...

-- RoommatesGraph/ApexTripartite.lean (Theorem 36: exact K(K_{1,b,b}), K(K_{2,2k-1,2k-1}), & 3/4 split/vertex-cover lower bound):
theorem graphThreshold_completeTripartite_ge_of_apex ...
theorem graphThreshold_completeTripartite_one_balanced_eq ...
theorem graphThreshold_completeTripartite_two_odd_balanced_eq ...
theorem graphThreshold_completeSplit_ge ...
theorem graphThreshold_completeSplit_ge_of_clique ...
theorem exists_vertexCover_graphThreshold_ge ...

-- RoommatesGraph/TwoDegenerateUnbounded.lean (Theorem 37: unbounded K on 2-degenerate, treewidth-<=2, 3-colorable graphs):
theorem exists_twoDegenerate_treewidth_two_graphThreshold_eq ...
theorem exists_even_twoDegenerate_treewidth_two_graphThreshold_eq ...
theorem exists_twoDegenerate_treewidth_two_attains_degreeThreshold ...

-- RoommatesGraph/VertexCoverTight.lean (Theorem 38: tight vertex-cover bounds, exact V(4) = 3, exact K(S_{6,3}) = 4):
theorem graphBound_of_vertexCover_tight ...
theorem graphThreshold_le_of_vertexCover_tight ...
theorem graphThreshold_le_vertexCover_sub_one ...
theorem graphThreshold_le_of_vertexCover_internal_deg_tight ...
theorem graphThreshold_le_three_of_vertexCover_le_four ...
theorem exists_vertexCover_four_graphThreshold_eq_three ...
theorem graphThreshold_completeMultipartite_le_of_cover_parts_tight ...
theorem graphThreshold_completeSplit_six_three ...
theorem exists_vertexCover_six_graphThreshold_eq_four ...

-- RoommatesGraph/ThreeColorableBound.lean (Theorem 39: asymmetric 3-colorable bounds & exact K(K_{1,b,c})):
theorem graphBound_of_threeColorable_local ...
theorem graphThreshold_le_of_threeColorable_local ...
theorem graphBound_of_threeColorable ...
theorem graphThreshold_le_of_threeColorable ...
theorem graphThreshold_le_of_threeColorable_parts ...
theorem graphThreshold_completeTripartite_le_asymmetric ...
theorem graphThreshold_completeTripartite_one_eq ...
theorem graphThreshold_completeTripartite_two_sandwich ...
theorem exists_threeColorable_sharp ...

-- RoommatesGraph/ThreeColorableSharp.lean (Theorem 40: sharp symmetric 3-colorable bound & exact K(K_{a,b,c})):
theorem graphBound_of_threeColorable_sharp_local ...
theorem graphThreshold_le_of_threeColorable_sharp_local ...
theorem graphBound_of_threeColorable_sum ...
theorem graphThreshold_le_of_threeColorable_sum ...
theorem graphThreshold_le_of_threeColorable_sum_parts ...
theorem graphThreshold_le_card_div_three_add_one ...
theorem graphThreshold_completeTripartite_le_sum ...
theorem graphThreshold_completeTripartite_ge_of_sum ...
theorem graphThreshold_completeTripartite_eq_of_large_third ...
theorem graphThreshold_completeTripartite_two_eq ...
theorem graphThreshold_completeTripartite_sym_third_eq ...
theorem exists_threeColorable_sum_sharp ...

-- RoommatesGraph/EvenTripartite.lean (Theorem 41: even-order complete tripartite IVT bound & complete K(K_{2,b,c})):
theorem graphBound_of_even_completeTripartite ...
theorem graphThreshold_le_of_even_completeTripartite ...
theorem graphThreshold_completeTripartite_le_even ...
theorem graphThreshold_completeTripartite_even_diag_le ...
theorem graphThreshold_completeTripartite_two_even_eq ...
theorem graphThreshold_completeTripartite_two_eq_all ...
theorem graphThreshold_completeTripartite_two_eq_all_sym ...
theorem graphThreshold_completeTripartite_two_even_jump ...
-- RoommatesGraph/BalancedOrientation.lean (Theorem 42: balanced-orientation lower bounds, dense min-degree, complete multipartite):
theorem exists_balanced_orientation ...
theorem not_graphBound_of_triangle_pad_matching ...
theorem graphThreshold_ge_of_triangle_pad_matching ...
theorem graphThreshold_ge_of_odd_minDeg ...
theorem graphThreshold_ge_of_even_minDeg ...
theorem graphThreshold_regular_dense_sandwich ...
theorem graphThreshold_completeMultipartite_ge_odd ...
theorem graphThreshold_completeTripartite_eq_of_odd_sum ...
theorem graphThreshold_completeTripartite_even_diag_eq ...
theorem graphThreshold_completeTripartite_even_diag_jump ...
theorem graphThreshold_completeTripartite_sandwich_all ...
theorem graphThreshold_completeQuadripartite_even_eq ...
theorem graphThreshold_completeMultipartite_balanced_even_sandwich ...
theorem graphThreshold_completeMultipartite_balanced_odd_sandwich ...
-- RoommatesGraph/RelaxedOrientation.lean (Theorem 43: relaxed-orientation / Hakimi-cut lower bounds, width-1 regular, complete multipartite & tripartite):
theorem exists_relaxed_orientation_of_cut ...
theorem not_isKStable_of_party_relaxed ...
theorem not_graphBound_of_triangle_pad_matching_cut ...
theorem graphThreshold_ge_of_triangle_pad_matching_cut ...
theorem graphThreshold_ge_of_odd_minDeg_relaxed ...
theorem graphThreshold_ge_of_even_minDeg_relaxed ...
theorem graphThreshold_regular_even_width_one ...
theorem graphThreshold_completeMultipartite_even_eq ...
theorem graphThreshold_cocktailParty_eq ...
theorem graphThreshold_completeTripartite_ge_of_surplus ...
theorem graphThreshold_completeTripartite_eq_except_seven_lines ...
theorem graphThreshold_completeTripartite_eq_of_spread_ge_four ...
theorem graphThreshold_completeTripartite_four_eq ...
theorem graphThreshold_completeTripartite_three_eq_of_ne ...
theorem graphThreshold_completeTripartite_odd_sum_diag_eq ...
theorem graphThreshold_completeTripartite_even_sum_odd_diag_eq ...
-- RoommatesGraph/VertexCoverSubTwo.lean (Theorem 44: K(G) <= tau(G) - 2, sharp 3/4 split lower bounds, exact V(5..7), exact complete split thresholds):
theorem graphBound_of_vertexCover_le_add_two ...
theorem graphThreshold_le_vertexCover_sub_two ...
theorem graphThreshold_le_three_of_vertexCover_le_five ...
theorem graphThreshold_le_four_of_vertexCover_le_six ...
theorem graphThreshold_le_five_of_vertexCover_le_seven ...
theorem graphThreshold_completeMultipartite_le_of_cover_sub_two ...
theorem graphThreshold_completeSplit_ge_relaxed ...
theorem graphThreshold_completeSplit_ge_of_clique_relaxed ...
theorem exists_vertexCover_graphThreshold_ge_relaxed ...
theorem exists_vertexCover_five_graphThreshold_eq_three ...
theorem exists_vertexCover_seven_graphThreshold_eq_five ...
theorem graphThreshold_completeSplit_eq_of_indep_le_four ...
theorem graphThreshold_completeSplit_five_eq ...
theorem graphThreshold_completeSplit_six_eq ...
theorem graphThreshold_completeSplit_seven_eq ...
-- RoommatesGraph/HighGirthThreshold.lean (odd-cycle obstructions, triangle-free 10k-5 family, arbitrary-girth 3-colorable 2k-regular extremals, minimal forbidden subgraphs):
theorem not_isKStable_of_oddCycle_relaxed ...
theorem not_graphBound_of_oddCycle_pad_matching_cut ...
theorem graphThreshold_ge_of_oddCycle_pad_matching_cut ...
theorem exists_connected_triangleFree_regular_threshold_eq ...
theorem exists_connected_triangleFree_attains_degreeThreshold ...
theorem exists_connected_regular_bipartite_matching_of_girth_ge ...
theorem exists_connected_regular_highGirth_threeColorable_threshold_eq ...
theorem exists_connected_highGirth_threeColorable_attains_degreeThreshold ...
theorem exists_minimal_forbidden_subgraph_girth_ge ...
theorem no_finite_forbidden_subgraph_characterization ...
theorem no_finite_forbidden_induced_subgraph_characterization ...
-- RoommatesGraph/MatchingNumber.lean (Master High-Degree + Residual-Matching Bound, connected-component decomposition, complete exact matching-number extremal theorem, small-ν clique dichotomies & connected sharpenings; plus audited classical Tutte–Berge helpers):
theorem graphBound_of_highDeg_residualMatching_le_add_one ...
theorem graphThreshold_le_of_highDeg_residualMatching ...
theorem graphThreshold_le_of_highDegVerts_residualMatching ...
theorem graphBound_of_connectedComponents ...
theorem graphBound_of_matchingNumber_le ...
theorem graphThreshold_le_matchingNumber ...
theorem graphThreshold_eq_one_of_matchingNumber_eq_zero ...
theorem graphThreshold_le_of_matchingNumber ...
theorem graphThreshold_eq_one_of_matchingNumber_le_one_of_cliqueFree ...
theorem graphThreshold_eq_two_iff_of_matchingNumber_le_one ...
theorem graphThreshold_le_two_of_matchingNumber_le_two_of_cliqueFree ...
theorem graphThreshold_eq_three_iff_of_matchingNumber_le_two ...
theorem graphThreshold_eq_one_of_connected_matchingNumber_le_one ...
theorem graphThreshold_le_two_of_connected_matchingNumber_le_two ...
theorem exists_matchingNumber_graphThreshold_eq ...
-- RoommatesGraph/BlockBound.lean (Master Block-Parent Bound, exact block-degree & block-order extremal theorems, cactus characterization & exact max K = 3, sharp circumference c ≤ 3 vs c ≤ 4 phase transition):
theorem graphBound_of_blockParent ...
theorem graphThreshold_le_of_blockParent ...
theorem graphBound_of_blockMaxDegLe ...
theorem isAcyclic_of_blockMaxDegLe_one ...
theorem graphThreshold_eq_one_of_blockMaxDegLe_one ...
theorem graphThreshold_le_of_blockMaxDegLe ...
theorem isCactus_iff_blockMaxDegLe_two ...
theorem graphBound_three_of_isCactus ...
theorem graphThreshold_le_three_of_isCactus ...
theorem blockMaxDegLe_of_blockMaxOrderLe ...
theorem graphThreshold_le_of_blockMaxOrderLe ...
theorem graphThreshold_eq_one_of_circumferenceLe_two ...
theorem blockMaxOrderLe_three_of_circumferenceLe_three ...
theorem graphThreshold_le_three_of_circumferenceLe_three ...
theorem twoDeg_blockMaxOrderLe ...
theorem twoDeg_blockMaxDegLe ...
theorem twoDeg_isCactus_two ...
theorem twoDeg_circumferenceLe ...
theorem exists_blockMaxDegLe_graphThreshold_eq ...
theorem exists_cactus_graphThreshold_eq_three ...
theorem exists_blockMaxOrderLe_graphThreshold_eq ...
theorem exists_circumferenceLe_three_graphThreshold_eq_three ...
theorem exists_circumferenceLe_four_graphThreshold_eq ...
theorem exists_circumferenceLe_four_attains_degreeThreshold ...
-- RoommatesGraph/TreewidthCodegree.lean (Master Strong-3-Coloring + Codegree Bound, bounded-treewidth + K_{2,c+1}-free, chordal K_{2,c+1}-free & exact C_4-free max 3, outerplanar 5 ≤ max K ≤ 7 via 417-vertex OuterK5.G, double-necessity dichotomy):
theorem graphBound_of_strongReach3_codegree ...
theorem graphBound_one_of_codegreeLe_zero ...
theorem graphThreshold_eq_one_of_codegreeLe_zero ...
theorem graphThreshold_le_of_strongColoring3Le_codegreeLe ...
theorem strongColoring3Le_of_treewidthLe ...
theorem graphBound_one_of_treewidthLe_one ...
theorem graphThreshold_eq_one_of_treewidthLe_one ...
theorem graphBound_of_treewidthLe_codegreeLe ...
theorem graphThreshold_le_of_treewidthLe_codegreeLe ...
theorem graphThreshold_le_five_of_treewidthLe_two_c4Free ...
theorem treewidthLe_of_isChordal_codegreeLe ...
theorem graphThreshold_le_of_isChordal_codegreeLe ...
theorem blockMaxOrderLe_three_of_isChordal_c4Free ...
theorem graphThreshold_le_three_of_isChordal_c4Free ...
theorem codegreeLe_two_of_isOuterplanar ...
theorem treewidthLe_two_of_isOuterplanar ...
theorem graphBound_seven_of_isOuterplanar ...
theorem graphThreshold_le_seven_of_isOuterplanar ...
theorem graphThreshold_le_five_of_isOuterplanar_c4Free ...
theorem twoDeg_isChordal ...
theorem twoDeg_treewidthLe_two ...
theorem twoDeg_codegreeLe ...
theorem exists_chordal_c4Free_graphThreshold_eq_three ...
theorem exists_chordal_treewidthLe_two_codegreeLe_graphThreshold_eq ...
theorem exists_chordal_treewidthLe_two_graphThreshold_eq ...
theorem codegreeLe_one_of_five_le_egirth ...
theorem exists_c4Free_graphThreshold_eq ...
theorem twoDeg_two_isOuterplanar ...
theorem exists_outerplanar_c4Free_graphThreshold_eq_three ...
theorem OuterK5.card_V ...
theorem OuterK5.isOuterplanar_G ...
theorem OuterK5.connected_G ...
theorem OuterK5.degree_le_eight ...
theorem OuterK5.not_graphBound_four_G ...
theorem OuterK5.graphBound_five_G ...
theorem OuterK5.graphThreshold_G ...
theorem exists_outerplanar_graphThreshold_eq_five ...
-- RoommatesGraph/OuterC4FreeK4.lean (Explicit 207-vertex connected C_4-free outerplanar graph attaining K(G) = 4; narrows max_{C_4-free outerplanar} K and max_{tw ≤ 2, C_4-free} K to {4, 5}):
theorem OuterC4FreeK4.card_V ...
theorem OuterC4FreeK4.isOuterplanar_G ...
theorem OuterC4FreeK4.codegreeLe_one_G ...
theorem OuterC4FreeK4.connected_G ...
theorem OuterC4FreeK4.degree_le_seven ...
theorem OuterC4FreeK4.not_graphBound_three_G ...
theorem OuterC4FreeK4.graphBound_four_G ...
theorem OuterC4FreeK4.graphThreshold_G ...
theorem exists_outerplanar_c4Free_graphThreshold_eq_four ...
theorem exists_treewidthLe_two_c4Free_graphThreshold_eq_four ...
-- RoommatesGraph/TwoCoreThreshold.lean (Universal 2-core reduction, exact 2-core degree & pseudoforest thresholds, feedback edge number bounds, and arbitrarily large-Δ sharpness):
theorem exists_twoCore_peeling_list ...
theorem bestOutRank_le_twoCoreDeg_add_one ...
theorem exists_twoCore_extension ...
theorem graphBound_of_twoCore_highDeg_bipartite_asym ...
theorem graphThreshold_le_of_twoCore_highDeg_bipartite_asym ...
theorem graphBound_of_twoCoreDeg_le ...
theorem graphThreshold_le_of_twoCoreDeg_le ...
theorem graphThreshold_le_of_twoCore_maxDeg_bipartite ...
theorem graphBound_two_of_twoCoreDeg_le_three ...
theorem graphThreshold_le_two_of_twoCoreDeg_le_three ...
theorem graphBound_two_of_isPseudoforest ...
theorem graphThreshold_le_two_of_isPseudoforest ...
theorem card_edgeFinset_add_one_le_of_isAcyclic ...
theorem sum_twoCoreDeg_sub_two_le ...
theorem graphBound_one_of_feedbackEdgeLe_zero ...
theorem graphThreshold_eq_one_of_feedbackEdgeLe_zero ...
theorem isPseudoforest_of_feedbackEdgeLe_one ...
theorem graphBound_of_feedbackEdgeLe_odd ...
theorem graphThreshold_le_two_of_feedbackEdgeLe_three ...
theorem graphThreshold_le_of_feedbackEdgeLe ...
theorem exists_pseudoforest_graphThreshold_eq_two ...
theorem exists_connected_twoCoreDeg_le_graphThreshold_eq ...
theorem exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three ...
-- RoommatesGraph/FeedbackEdgeThreshold.lean (Exact power-law exponent separation: edge count Θ(m^{1/2}) vs. feedback edge number Θ(e^{2/3})):
theorem graphBound_of_card_deg_gt ...
theorem graphThreshold_le_of_card_deg_gt ...
theorem graphBound_of_card_edgeFinset_sq ...
theorem two_mul_graphThreshold_sq_add_le_six_mul_edges ...
theorem graphThreshold_sq_lt_three_mul_edges ...
theorem graphThreshold_eq_one_of_card_edgeFinset_le_two ...
theorem graphBound_two_of_card_edgeFinset_le_nine ...
theorem graphThreshold_le_two_of_card_edgeFinset_le_nine ...
theorem exists_connected_card_edgeFinset_le_graphThreshold_ge ...
theorem graphBound_of_feedbackEdgeLe_poly ...
theorem graphThreshold_le_of_feedbackEdgeLe_poly ...
theorem graphThreshold_cube_le_eight_mul_feedbackEdge_sq ...
theorem exists_connected_feedbackEdgeLe_twoParam_graphThreshold_ge ...
theorem exists_connected_feedbackEdgeLe_twoParam_graphThreshold_eq ...
theorem exists_connected_feedbackEdgeLe_cubic_graphThreshold_eq ...
theorem exists_connected_feedbackEdgeLe_graphThreshold_cube_ge ...
theorem exists_connected_feedbackEdgeLe_super_sqrt ...
-- RoommatesGraph/SmallFeedbackEdge.lean (2-core two-high-degree bound, fen ≤ 3k − 3, and exact small-fen thresholds 0 ≤ e ≤ 6):
theorem graphBound_of_twoCore_two_high_degree ...
theorem graphThreshold_le_of_twoCore_two_high_degree ...
theorem graphBound_of_feedbackEdgeLe_three_mul ...
theorem graphThreshold_le_of_feedbackEdgeLe_div_three ...
theorem graphThreshold_le_three_of_feedbackEdgeLe_six ...
theorem graphBound_two_of_feedbackEdgeLe_five ...
theorem graphThreshold_le_two_of_feedbackEdgeLe_five ...
-- RoommatesGraph/FeedbackVertexSet.lean (linear feedback-vertex-set bounds and exact F(1) = 3):
theorem graphThreshold_eq_one_of_isAcyclic ...
theorem graphBound_of_feedbackVertexSet ...
theorem graphThreshold_le_of_feedbackVertexSet ...
theorem graphThreshold_le_three_of_feedbackVertexSet_le_one ...
theorem exists_feedbackVertexSet_one_graphThreshold_eq_three ...
theorem exists_feedbackVertexSet_graphThreshold_ge ...
-- RoommatesGraph/FeedbackVertexTight.lean (asymmetric forest transversal, F(t) ∈ [t + 2, max(2t + 1, ⌊(5t − 3)/2⌋)], F(2) ∈ {4, 5}, V(t) < F(t)):
theorem exists_indep_transversal_of_isAcyclic_asym ...
theorem graphBound_of_feedbackVertexSet_tight ...
theorem graphThreshold_le_of_feedbackVertexSet_tight ...
theorem graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six ...
theorem FvsLower.not_graphBound ...
theorem FvsLower.graphThreshold_ge ...
theorem FvsLower.graphThreshold_one ...
theorem exists_connected_feedbackVertexSet_graphThreshold_ge_add_two ...
theorem exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five ...
theorem graphThreshold_vertexCover_add_two_le_fvsLower ...
theorem graphThreshold_vertexCover_add_four_le_fvsLower ...
-- RoommatesGraph/EdgeBipartization.lean (induced-subgraph monotonicity, K(G) = 1 ↔ bipartite, eb/oct/unique-odd-cycle/BlockThresholdLe sharp phase transition):
theorem GraphBound.induce ...
theorem graphThreshold_induce_le ...
theorem exists_bipartite_of_no_odd_cycle ...
theorem odd_cycle_induce_isTwoConnected_and_ge_two ...
theorem graphThreshold_eq_one_iff_bipartite ...
theorem graphThreshold_eq_one_iff_colorable_two ...
theorem graphThreshold_eq_one_iff_no_odd_cycle ...
theorem oddCycleTransversalLe_of_edgeBipartizationLe ...
theorem edgeBipartizationLe_zero_iff_graphThreshold_eq_one ...
theorem oddCycleTransversalLe_zero_iff_graphThreshold_eq_one ...
theorem blockThresholdLe_one_iff_graphThreshold_eq_one ...
theorem EdgeBip.G_connected ...
theorem EdgeBip.G_degree_le ...
theorem EdgeBip.G_edgeBipartizationLe_one ...
theorem EdgeBip.G_oddCycleTransversalLe_one ...
theorem EdgeBip.G_unique_odd_cycle ...
theorem EdgeBip.G_blockThresholdLe_two ...
theorem EdgeBip.G_not_graphBound ...
theorem EdgeBip.G_threshold_eq ...
theorem EdgeBipEven.G_card_even ...
theorem EdgeBipEven.G_connected ...
theorem EdgeBipEven.G_degree_le ...
theorem EdgeBipEven.G_edgeBipartizationLe_one ...
theorem EdgeBipEven.G_oddCycleTransversalLe_one ...
theorem EdgeBipEven.G_unique_odd_cycle ...
theorem EdgeBipEven.G_blockThresholdLe_two ...
theorem EdgeBipEven.G_threshold_eq ...
theorem exists_connected_edgeBipartization_one_uniqueOddCycle_blockThreshold_two_eq ...
theorem exists_edgeBipartization_one_attains_degreeThreshold ...
theorem exists_connected_even_edgeBipartization_one_blockThreshold_two_eq ...
-- RoommatesGraph/DegreeExceedance.lean (two-tier degree-exceedance bounds, K(G)^2 ≤ |E(G)|, [1/√2, 1] edge-count constant, connected shared-blocker extremals):
theorem graphBound_of_highDeg_degInGt_add_card ...
theorem graphThreshold_le_of_highDeg_degInGt_add_card ...
theorem graphBound_of_card_deg_gt_add_highDeg ...
theorem graphThreshold_le_of_card_deg_gt_add_highDeg ...
theorem graphBound_of_card_deg_gt_le ...
theorem graphThreshold_le_of_card_deg_gt_le ...
theorem graphThreshold_eq_one_of_card_deg_gt_one_le_two ...
theorem graphBound_two_of_card_deg_gt_two_le_three ...
theorem graphThreshold_le_two_of_card_deg_gt_two_le_three ...
theorem graphBound_of_card_edgeFinset_lt_sq ...
theorem graphThreshold_le_of_card_edgeFinset_lt_sq ...
theorem graphThreshold_sq_le_card_edgeFinset ...
theorem graphThreshold_sq_le_card_edgeFinset_add_one ...
theorem graphThreshold_mul_pred_le_card_edgeFinset ...
theorem card_edgeFinset_completeTripartite_three ...
theorem exists_connected_card_edgeFinset_le_two_mul_sq ...
theorem DegExc.connected_G ...
theorem DegExc.card_deg_gt ...
theorem DegExc.card_deg_ge_two_mul ...
theorem DegExc.not_graphBound_G ...
theorem DegExc.graphThreshold_G_eq ...
theorem exists_connected_card_deg_gt_two_mul_add_one ...
-- RoommatesGraph/TreedepthThreshold.lean & RoommatesGraph/TreedepthSix.lean (exact treedepth phase transition: td ≤ 6 ⇒ K ≤ 9 uniformly vs. td = 7 unbounded & degreeThreshold attainment):
theorem TreedepthLe.mono ...
theorem TreedepthLe.of_le ...
theorem treedepthLe_zero_iff ...
theorem treedepthLe_one_iff ...
theorem treedepthLe_completeGraph ...
theorem graphBound_one_of_treedepthLe_two ...
theorem graphThreshold_eq_one_of_treedepthLe_two ...
theorem graphThreshold_eq_one_of_treedepthLe_one ...
theorem graphBound_two_of_treedepthLe_three ...
theorem graphThreshold_le_two_of_treedepthLe_three ...
theorem exists_treedepthLe_three_graphThreshold_eq_two ...
theorem graphBound_three_of_treedepthLe_four ...
theorem graphThreshold_le_three_of_treedepthLe_four ...
theorem graphBound_five_of_treedepthLe_five ...
theorem graphThreshold_le_five_of_treedepthLe_five ...
theorem graphBound_nine_of_treedepthLe_six ...
theorem graphThreshold_le_nine_of_treedepthLe_six ...
theorem twoDeg_treedepthLe_seven ...
theorem exists_treedepthLe_seven_graphThreshold_eq ...
theorem exists_even_treedepthLe_seven_graphThreshold_eq ...
theorem exists_treedepthLe_seven_attains_degreeThreshold ...
-- RoommatesGraph/PathwidthThreshold.lean (pathwidth stability thresholds & treewidth separation: pw ≤ 3 ⇒ K ≤ 16 uniformly vs. pw ≤ 5 unbounded & degreeThreshold attainment):
theorem PathwidthLe.mono ...
theorem PathwidthLe.of_le ...
theorem pathwidthLe_zero_iff ...
theorem pathwidthLe_completeGraph ...
theorem isAcyclic_of_pathwidthLe_one ...
theorem graphThreshold_eq_one_of_pathwidthLe_one ...
theorem graphThreshold_eq_one_of_pathwidthLe_zero ...
theorem graphBound_seven_of_pathwidthLe_two ...
theorem graphThreshold_le_seven_of_pathwidthLe_two ...
theorem exists_pathwidthLe_two_graphThreshold_eq_two ...
theorem graphBound_sixteen_of_pathwidthLe_three ...
theorem graphThreshold_le_sixteen_of_pathwidthLe_three ...
theorem fvs1Graph_pathwidthLe_three ...
theorem exists_pathwidthLe_three_graphThreshold_eq_three ...
theorem twoDeg_pathwidthLe_five ...
theorem exists_pathwidthLe_five_graphThreshold_eq ...
theorem exists_even_pathwidthLe_five_graphThreshold_eq ...
theorem exists_pathwidthLe_five_attains_degreeThreshold ...
-- RoommatesGraph/FactorCriticalBound.lean (local 3-factor-critical unmatched-set bounds, Ore/Dirac PM, M_k(p) ≠ ∅, & pure graph-only pruning):
theorem exists_pm_of_ore_subset ...
theorem locally3FC_of_minDeg_subset ...
theorem locally3FC_unmatched_bijection ...
theorem locally3FC_unmatched_deg_le ...
theorem locally3FC_swap_unmatched_card_bound ...
theorem exists_goodEdge_of_dirac ...
theorem graphBound_of_locally3FC_prune ...
theorem graphThreshold_le_of_locally3FC_prune ...
-- RoommatesGraph/TrapObstruction.lean & RoommatesGraph/InterlockingTight.lean (interlocking traps, 2k-regular 6k − 11 family for k = 4 and k ≥ 6, f(4) ≤ 13):
theorem not_isKStable_of_interlocking_traps ...
theorem not_graphBound_of_interlocking_traps ...
theorem InterlockingTight.card_V {k : ℕ} (hk : 4 ≤ k) : Fintype.card (InterlockingTight.V k) = 6 * k - 11
theorem InterlockingTight.degree_eq {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) (x : InterlockingTight.V k) : (InterlockingTight.G k).degree x = 2 * k
theorem InterlockingTight.not_graphBound {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) : ¬ GraphBound (InterlockingTight.G k) k
theorem InterlockingTight.graphThreshold_eq {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) : graphThreshold (InterlockingTight.G k) = k + 1
theorem exists_regular_card_six_mul_sub_eleven {k : ℕ} (hk : k = 4 ∨ 6 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 6 * k - 11 ∧ (∀ v, G.degree v = 2 * k) ∧ graphThreshold G = k + 1
theorem exists_eight_regular_thirteen_threshold_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 13 ∧ (∀ v, G.degree v = 8) ∧ graphThreshold G = 5
-- RoommatesGraph/InterlockingTrapMin.lean (exact minimality of interlocking multi-trap obstructions: 6k − 11 for k ≥ 4 and 21 at k = 5):
theorem card_ge_of_interlocking_trap_obstruction ...
theorem card_ge_of_interlocking_trap_obstruction_five ...
-- RoommatesGraph/RelaxedTrapObstruction.lean (unified relaxed-donation + interlocking multi-trap obstruction & complete K_{3, b, c} / a ≤ 4 tripartite classification):
theorem not_isKStable_of_relaxed_interlocking_traps ...
theorem not_graphBound_of_relaxed_interlocking_traps ...
theorem not_graphBound_completeTripartite_three_five_five_four :
    ¬ GraphBound (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => 3 | 1 => 5 | _ => 5)) 4
theorem graphThreshold_completeTripartite_three_five_five :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => 3 | 1 => 5 | _ => 5)) = 5
theorem graphThreshold_completeTripartite_three_five_six :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => 3 | 1 => 5 | _ => 6)) = 5
theorem graphThreshold_completeTripartite_three_eq {b c : ℕ} (hb : 3 ≤ b) (hc : 3 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => 3 | 1 => b | _ => c)) = (min b c + 5) / 2
theorem graphThreshold_completeTripartite_three_eq_all {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => 3 | 1 => b | _ => c)) =
      (3 + b + c - max 3 (max b c) + 2) / 2
theorem graphThreshold_completeTripartite_eq_except_seven_lines_ge_five ...
theorem graphThreshold_completeTripartite_le_four_eq {a b c : ℕ}
    (ha : 1 ≤ a) (ha4 : a ≤ 4) (hab : a ≤ b) (hbc : b ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦ match i.val with | 0 => a | 1 => b | _ => c)) =
      if 2 ∣ a ∧ 2 ∣ b ∧ b = c then (a + b) / 2 else (a + b + 2) / 2
-- RoommatesGraph/CubicComplementBound.lean (pure Lean K(G) ≤ k for all 2k-regular (2k + 4)-vertex cubic complements and even-order 2k-regular graphs on |V| ≤ 2k + 4 vertices for ALL k ≥ 2; sharp at k = 1, K_3 ⊔ K_3):
theorem not_k3k3_of_twoK_regular_order_add_four ...
theorem graphBound_of_twoK_regular_order_add_four {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk2 : 2 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4) (hreg : ∀ v, G.degree v = 2 * k) :
    GraphBound G k
theorem graphThreshold_le_of_twoK_regular_order_add_four ...
theorem graphBound_of_twoK_regular_even_card_le_add_four ...
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four ...
theorem k3k3_forces_ge_ten ...
theorem k3k3_forces_ge_nine ...
theorem k3k3_forces_ge_six ...
theorem graphBound_of_twoK_regular_order_add_four_le_seven ...
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_seven ...
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_seven ...
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_seven ...
theorem graphBound_of_twoK_regular_order_add_four_le_six ...
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_six ...
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_six ...
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_six ...
theorem graphBound_of_twoK_regular_order_add_four_le_five ...
theorem graphThreshold_le_of_twoK_regular_order_add_four_le_five ...
theorem graphBound_of_twoK_regular_even_card_le_add_four_le_five ...
theorem graphThreshold_le_of_twoK_regular_even_card_le_add_four_le_five ...
```

## The proof of Part 1 in one page

The full hand proof is [PROOF.md](PROOF.md). There are `2m + 2` agents.

1. **The graph.** `G` has an edge `ij` when each of `i`, `j` has the other in its first `m`
   choices. An agent whose partner is in its first `m` choices is in no blocking pair. Agent
   `i` is *content for* `j` when the partner of `i` is fewer than `m` positions below `j` in the
   list of `i`.
2. **Lemma E1.** A perfect matching is `m`-stable if and only if (a) each edge `ij` of `G`
   outside the matching has an endpoint that is content for the other endpoint, and (b) for
   each agent `i` that is matched to its last choice, the agent at rank `m + 1` in the list of
   `i` is content for `i`.
3. **Lemma E2.** Take a maximal matching of `G` and pair the agents that it does not cover. Some
   pairing gives an `m`-stable matching, or the uncovered set has a rigid form (structure F+:
   one centre that all the others rank last, and a cyclic pattern on the others). The Lean proof
   uses an elementary lemma on pairings (`pairing_dichotomy`) and not Tutte's theorem.
4. **Exchange step.** If an uncovered agent has a neighbour in `G`, change one edge of the
   maximal matching. The new uncovered set cannot have structure F+. So in a counterexample the
   uncovered agents are exactly the isolated agents of `G` (the residual case).
5. **Sections 2 to 6.** In the residual case, a sequence of explicit matchings forces more and
   more structure. A count of pairs of agents in different components of `G` then leaves one
   shape: three isolated agents other than the centre, and all other agents in pairs of mutual
   first choices. The Lean proof bounds the size of a component by a short direct lemma
   (`Residual.near`) and not by Sumner's theorem on randomly matchable graphs.
6. **Section 7.** For `m ≥ 3` this last shape also has an `m`-stable matching. Contradiction.

Odd `N = 2m + 1`: add one agent that all others rank last, use the even case, delete the agent.

| Section of PROOF.md | Lean module | Main declarations |
|---|---|---|
| 0 | `Defs` | `mstable_of` (Lemma E1) |
| 1 | `Pairing`, `Matching`, `SmallCases`, `FullStar`, `E2` | `pairing_dichotomy`, `stable_of_pairing`, `lemma_E2` |
| 1 | `FPlusBasic`, `Reduction` | `FPlus.not_exchange`, `exists_residual` |
| 1 (matchings) | `ResidualBasic` | `Residual.stable_build` |
| 2, 3 | `Sec23` | `Residual.corV`, `lemmaRB`, `star` |
| 4 | `SecB`, `Sec4` | `Residual.lemmaB`, `lemmaGA`, `lemmaK2J`, `corS` |
| 5 | `Sec4` | `Residual.mutual_deg_one`, `mutual_x`, `mutual_not_K` |
| 6 | `Comp`, `Sec6` | `Residual.near`, `Residual.sec6` |
| 7 | `Sec7` | `Residual.false` |
| Corollaries | `Main` | `stabilityThreshold_le_half` |

17 files, about 4,540 lines. Part 2 (`RoommatesGraph/`) has 66 files and 95,633 lines;
the table of its modules is in [GRAPHS.md](GRAPHS.md), Section 8.

## Limits

- No person has refereed the proofs. The Lean kernel checks the formal statements above (including
  the complete exact formula `stabilityThreshold_eq` for all `N ≥ 1`); it does not check this
  README, and it does not check the computed data of Part 2.
- The definitions in `Upstream.lean` are restated from `formal-conjectures` (commit `f606af1`)
  for Lean 4.24. The Lean 4.33 keywords `module` and `public import` are removed; the
  declarations are otherwise the same text.
- The proof search and the formalization were done with AI agents (Claude Code and Factory Droid).

## License

Apache License 2.0. `RoommatesEven/Upstream.lean` restates definitions from
`google-deepmind/formal-conjectures`, Copyright 2026 The Formal Conjectures Authors, Apache
License 2.0.
