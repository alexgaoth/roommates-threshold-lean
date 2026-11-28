# Approximate stability on acceptability graphs: the degree bound is attained for every degree

Status (2026-11-28): hand proof complete. Lean proof complete: library `RoommatesGraph/` (10
modules, 1,348 lines, standard axioms only; see Section 8). No person has refereed this text.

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
- `K(G) = 1` if and only if `G` is bipartite (Abeledo and Isaak, Math. Social Sci. 22, 1991).
- `K = 2` for odd cycles (Chen).
- Complete graphs: `K(K_N) = ⌈N/2⌉` for `N ≤ 6` and `⌊(N − 1)/2⌋` for `N ≥ 7` (five groups,
  November 2026; see [README.md](README.md)). Thus `K_{Δ+1}` attains
  the degree bound only for `Δ ≤ 5`.
- Fanelli and Moscardelli list as open (Section 5): the value of `k` that guarantees existence
  "in general graph topologies".

New in this text:

1. **Theorem 2 (the degree bound is attained for every degree).** For each `k ≥ 1` there is a
   `2k`-regular graph `T_k` with `6k − 3` vertices and a profile with no `k`-stable matching.
   Thus, for each `Δ ≥ 0`,
   `max { K(G) : G has maximum degree at most Δ } = ⌈(Δ + 1)/2⌉`.
   For `Δ ≥ 6` the complete graph `K_{Δ+1}` does not attain this maximum.
2. **Theorem 3 (monotonicity).** If `H` is a subgraph of `G`, then `K(H) ≤ K(G)`.
3. **Corollary 4.** Each graph with `n ≥ 7` vertices has `K(G) ≤ ⌊(n − 1)/2⌋`. A profile with no
   `k`-stable matching, `k ≥ 3`, has at least `2k + 3` agents. For `k = 3` this is sharp
   (`K_{3,3,3}`, by computer).
4. **Data.** `K(G)` for each connected graph with at most 8 vertices (12,111 graphs).

Credits for the method: the obstruction (an odd cyclic party, with pads between its agents) is
from Fanelli and Moscardelli (Theorem 3). The party of three agents, the pads in pairs of mates
and the counting argument of Lemma O are from Y. Chen's proof for complete graphs (preprint,
"Circulant-Tournament Lower Bound"); Lemma O states what that argument uses. The construction
`T_k` for bounded degree is new.

## 1. Notation

`rank_i(j)` is the rank of the neighbour `j` for agent `i`; `rank_i(i) = d_i + 1`. A matching `μ`
is an involution with `μ(i) = i` (single) or `μ(i)` adjacent to `i`. The edge `{i, j}` k-blocks
`μ` when `μ(i) ≠ j`, `rank_i(j) + k ≤ rank_i(μ(i))` and `rank_j(i) + k ≤ rank_j(μ(j))`.

## 2. Theorem 1 (degree bound; known)

**Theorem 1.** If `d_i ≤ 2k − 1` for each agent, a `k`-stable matching exists.

*Proof.* Call a matching *good* when each matched agent has a partner of rank at most `k`. Take a
good matching `μ` with the largest number of matched agents. A matched agent gains at most
`k − 1` positions, so it is in no `k`-blocking edge. Let `{i, j}` be a `k`-blocking edge. Then
`i` and `j` are single, and `rank_i(j) + k ≤ d_i + 1 ≤ 2k` gives `rank_i(j) ≤ k`; also
`rank_j(i) ≤ k`. Then `μ` with the pair `{i, j}` added is good and larger. Contradiction. ∎

## 3. Lemma O (obstruction)

**Lemma O.** Let `k ≥ 1`. Let `b_0, b_1, b_2` be three agents (the *party*) and let all other
agents that we use be *pads*, with a map `mate` on the pads. Assume:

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
`K(K_{Δ+1}) = ⌊Δ/2⌋ < ⌈(Δ + 1)/2⌉ = D(Δ)`.

Checks by computer (`tools/tight2.py`, exhaustive search over all matchings): for
`k = 1, 2, 3, 4` the profile has no `k`-stable matching and has a `(k + 1)`-stable matching.

## 5. Theorem 3 (monotonicity)

**Theorem 3.** Let `H` be a subgraph of `G` (some edges and vertices deleted). Then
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

The Lean proof has two parts: the same vertex set (`GraphBound.mono`) and a bijection of the
vertex sets (`GraphBound.of_equiv`). These are sufficient for Corollary 4.

**Corollary 4.** (a) Each graph with `n ≥ 7` vertices has `K(G) ≤ ⌊(n − 1)/2⌋`. (b) If a
profile on a graph has no `k`-stable matching and `k ≥ 3`, the graph has at least `2k + 3`
vertices.

*Proof.* (a) `G` is a subgraph of `K_n`, and `K(K_n) ≤ ⌊(n − 1)/2⌋` for `n ≥ 7`
(`Roommates.even_case`, `Roommates.odd_case`). (b) Let `n ≤ 2k + 2`. If `n ≥ 7`, by (a) a
`⌊(n − 1)/2⌋`-stable matching exists and `⌊(n − 1)/2⌋ ≤ k`. If `n ≤ 6`, each degree is at most
5, and Theorem 1 gives a 3-stable matching. ∎

Thus the complete-graph theorem gives the smallest possible order of a graph of maximum degree
`2k` that attains the degree bound: at least `2k + 3` vertices for `k ≥ 3`.

- `k = 3`: sharp. Each of the four 6-regular graphs with 9 vertices has a profile with no
  3-stable matching (SAT, then exhaustive check). Example on `K_{3,3,3}` with parts `{0,1,2}`,
  `{3,4,5}`, `{6,7,8}`:
  `0: 3 7 6 8 4 5; 1: 7 3 4 5 6 8; 2: 4 7 5 8 3 6; 3: 0 8 6 7 2 1; 4: 8 0 7 2 6 1;`
  `5: 6 1 0 2 7 8; 6: 5 1 2 0 3 4; 7: 1 5 3 4 2 0; 8: 2 0 1 4 5 3`.
- `k = 1, 2`: the smallest examples are `K_3` and `K_5` (fewer than `2k + 3` vertices).
- `k ≥ 4`: open. `T_k` has `6k − 3` vertices.

## 6. Data: all connected graphs with at most 8 vertices

Programs (folder `tools/`): `gen.py` (graphs up to isomorphism), `kg.py` (SAT encoding with
CaDiCaL; each SAT answer is checked again by exhaustive search), `sweep.py`, `mono.py`.

| Vertices | Connected graphs | `K = 1` | `K = 2` | `K = 3` |
|---|---|---|---|---|
| 3 | 2 | 1 | 1 | 0 |
| 4 | 6 | 3 | 3 | 0 |
| 5 | 21 | 5 | 15 | 1 |
| 6 | 112 | 17 | 90 | 5 |
| 7 | 853 | 44 | 671 | 138 |
| 8 | 11,117 | 182 | 7,349 | 3,586 |

For 7 and 8 vertices the search used `K(G) ≤ 3` (Corollary 4 with `K(K_7) = K(K_8) = 3`).

Observations:

- `K = 1` exactly for the bipartite graphs (in agreement with Abeledo–Isaak).
- No violation of monotonicity (deletion of one edge or one vertex) for the graphs with at most
  8 vertices. (This is a check of Theorem 3, not a part of its proof.)
- The graphs with `K = 3` that are minimal under deletion of edges and vertices, up to 8
  vertices: `K_5`, 28 graphs with 7 vertices (13 or 14 edges) and 16 graphs with 8 vertices
  (12 of them have a vertex of degree 1). 17 graphs with 7 vertices and `K = 3` have no
  4-clique. A simple description of the graphs with `K ≤ 2` is not known.
- Of the two 4-regular graphs with 7 vertices, the complement of `C_7` has `K = 3` and the
  complement of `C_3 + C_4` has `K = 2`.

## 7. Open questions

1. Which graphs have `K(G) ≤ 2`? (Monotone property; the minimal excluded graphs up to 7
   vertices are in the data.)
2. For each `k ≥ 4`, is there a graph with `2k + 3` vertices, maximum degree `2k`, and
   `K = k + 1`?
3. `K` for the complete multipartite graphs. Known here: `K(K_{2,2,2}) = 2`, `K(K_{3,3,3}) = 4`.
4. Convergence (Fanelli–Moscardelli, Section 5): for which `k` does each sequence of
   `k`-blocking moves stop, as a function of the graph?

## 8. Lean

Library `RoommatesGraph/` (Lean 4.24.0, Mathlib `v4.24.0`), on top of `RoommatesEven/` ([PROOF.md](PROOF.md)).

| This text | Module | Declarations |
|---|---|---|
| Section 1 | `Defs` | `GraphProfile`, `GraphBound`, `graphThreshold`, `DegreeBound`, `degreeThreshold` |
| Theorem 1 | `Upper` | `exists_isKStable_of_rank_self_le` |
| Lemma O | `Obstruction` | `not_isKStable_of_party` |
| Section 4 | `Tight`, `TightStable` | `Tight.G`, `Tight.profile`, `Tight.degree_eq`, `Tight.no_stable` |
| Theorem 3 | `Mono`, `Transport` | `GraphBound.mono`, `GraphBound.of_equiv` |
| Complete graphs | `Complete` | `graphThreshold_top`, `graphBound_top` |
| Corollary 4 | `Card` | `graphBound_of_card`, `card_ge_of_no_stable` |
| End statements | `Main` | `degreeThreshold_eq`, `stabilityThreshold_lt_degreeThreshold`, `graphThreshold_mono`, `graphThreshold_le_of_card`, `graphThreshold_tight` |

```lean
theorem Roommates.degreeThreshold_eq (Δ : ℕ) : degreeThreshold Δ = (Δ + 2) / 2

theorem Roommates.stabilityThreshold_lt_degreeThreshold {Δ : ℕ} (hΔ : 6 ≤ Δ) :
    stabilityThreshold (Δ + 1) < degreeThreshold Δ
```
