# The Fanelli–Moscardelli threshold: the proof for an even number of agents

**Status.** The Theorem and Corollary 1 are proved in Lean 4 in this repository (Section 9). The
text below is the hand proof that the Lean proof follows. No person has refereed it. Where the
text and the Lean proof differ, the Lean proof is the authority.

**Credits.** Sections 3 to 7 adapt, step by step, the proof for an odd number of agents by
`s66lem` (`s66lem/conjectures`, `results/fanelli-moscardelli/PROOF.md`, 2026-11-25, Zenodo
`10.5281/zenodo.24519727`). New here: Lemma E1, Lemma E2, the exchange step for structure F+,
Corollary V, the second matching in Lemma B, and the remark `l_z = v` in Section 7. The README
lists the other work on this problem.

`K(N)` is the least `k ≥ 1` such that every complete strict preference profile on `N` agents has
a `k`-stable matching (A. Fanelli and L. Moscardelli, *Approximately Stable Matching*, ECAI 2025,
https://doi.org/10.3233/FAIA251234).

**Theorem.** Let `m ≥ 3`. Every complete strict preference profile on `N = 2m + 2` agents has an
`m`-stable perfect matching.

**Corollary 1.** `K(N) ≤ ⌊(N − 1)/2⌋` for every `N ≥ 7`. Thus the conjectured value
`K(N) = ⌈N/2⌉` is false for EVERY `N ≥ 7`, not only for odd `N`.
(Even `N = 2m + 2 ≥ 8`: the Theorem. Odd `N = 2m + 1 ≥ 7`: add one agent `d` that all others
rank last; the Theorem gives an `m`-stable perfect matching; delete `d`. The partner `s` of `d`
becomes single, and `rank_s(d) = 2m + 1` is the rank of "single" for `2m + 1` agents, so no
condition changes. The odd case was known before this work; see the README.)

**Corollary 2 (lower bound credited to Y. Chen; formalized here in `CompleteLower.lean`).** The
lower bound `⌊(N − 1)/2⌋ ≤ K(N)` for every `N ≥ 7` is a result of Ying Chen
(`yingchen066/stable-roommates-threshold-lean`, 2026-11-27, in Lean); it is also in
`Doooo4love/fanelli-moscardelli-threshold`. While `RoommatesEven/` proves only the upper bound
(`stabilityThreshold_le_half`, `stabilityThreshold_eq_of_lower`), Y. Chen's lower bound and the
exact values of Corollary 2 (`K(N) = ⌊(N − 1)/2⌋` for every `N ≥ 7`: `K(7) = K(8) = 3`,
`K(9) = K(10) = 4`, `K(11) = K(12) = 5`, and so on, as well as `K(N) = ⌈N/2⌉` for `1 ≤ N ≤ 6`) are
also formalized in Lean inside this repository in `RoommatesGraph/CompleteLower.lean`
(`half_le_stabilityThreshold`, `stabilityThreshold_eq_half`, `stabilityThreshold_eq`).

The condition `m ≥ 3` is necessary: `K(6) = 3`. It is used only at the end of Section 7.

## 0. Definitions and the criterion

`V` is the set of `N = 2m + 2` agents. Each agent `i` has a strict ranking of the other agents,
`rank_i : V − i → {1, …, 2m + 1}`. A perfect matching `M` gives each agent a partner `M(i)`;
`ρ_i := rank_i(M(i))`. A pair `{i, j}` with `M(i) ≠ j` **blocks** `M` when
`rank_i(j) + m ≤ ρ_i` and `rank_j(i) + m ≤ ρ_j`. `M` is `m`-stable when no pair blocks it.

For each agent `i`:
- `T_i` := the agents at ranks `1 … m`; `f(i)` := the agent at rank 1; `x_i` := the agent at rank
  `m + 1`; `l_i` := the agent at rank `2m + 1` (the last choice).
- `G` := the graph on `V` with an edge `ij` when `j ∈ T_i` and `i ∈ T_j`; `N(i)` := the
  neighbours of `i` in `G`.
- In a matching `M`, `i` is **content for `j`** when `ρ_i ≤ rank_i(j) + m − 1`. An agent with
  `ρ_i ≤ m` (for example an agent matched along an edge of `G`) is content for every agent.
- `i` is **last-matched** when `M(i) = l_i`.

**Lemma E1.** A perfect matching `M` is `m`-stable if and only if
- (a) every edge `ij` of `G` that is not in `M` has an endpoint that is content for the other
  endpoint, and
- (b) for every last-matched agent `i`, the agent `x_i` is content for `i`.

*Proof.* If `{i, j}` blocks, then `rank_i(j) ≤ ρ_i − m ≤ m + 1` and `rank_j(i) ≤ m + 1`. If both
ranks are `≤ m`, then `ij` is an edge of `G`, and it blocks exactly when no endpoint is content
for the other. If `rank_i(j) = m + 1`, then `ρ_i = 2m + 1`, so `i` is last-matched and `j = x_i`;
the pair blocks exactly when `x_i` is not content for `i`. ∎

So an agent matched to its last choice does the work of the single agent of the odd case.

## 1. Reduction to the residual case

A set `W ⊆ V` has **structure F+** when there is `v ∈ W` such that, with `W' := W − v`:
- (F1) every `u ∈ W'` has `l_u = v`;
- (F2) `u ↦ x_u` is a permutation of `W'` with no cycle of length 1 or 2 (so `|W'| ≥ 3`);
- (F3) `f(x_u) = u` for every `u ∈ W'`;
- (F4) every `w ∈ W'` ranks every `z ∈ W' − {w, f(w)}` at a rank `≥ m + 1`.

**Lemma E2.** Let `M0` be a maximal matching of `G` and `W` the set of agents that `M0` does not
cover. Then `M0 ∪ P` is `m`-stable for some perfect pairing `P` of `W`, or `W` has structure F+.

*Proof.* `|W|` is even and `W` is independent in `G`. For every pairing `P`, condition (a) holds:
an edge of `G` not in `M0 ∪ P` has an endpoint in `V(M0)`, and that endpoint has `ρ ≤ m`. An
agent of `V(M0)` is not last-matched. So `M0 ∪ P` fails only if some `i ∈ W` has `P(i) = l_i`
and `x_i ∈ W` is not content for `i`.

Let `Λ` be the graph on `W` with the edges `{i, l_i}` (`i ∈ W`, `l_i ∈ W`). Each agent "owns" at
most one edge, so every set `X ⊆ W` spans at most `|X|` edges of `Λ`. If some pairing `P` uses no
edge of `Λ`, no agent is last-matched and `M0 ∪ P` is `m`-stable. Suppose there is no such `P`:
the complement `H` of `Λ` on `W` has no perfect matching. By Tutte's theorem there is `S ⊆ W`
such that `H − S` has at least `|S| + 2` odd components. Let the components of `H − S` have sizes
`n_1, …, n_q` (`q ≥ |S| + 2 ≥ 2`). Two agents in different components are adjacent in `Λ`, so
`Σ_{i<j} n_i n_j ≤ Σ n_i`. This leaves two cases only:
- (S) `q = 2`, `S = ∅` and one component is a single agent `v`: `v` is adjacent in `Λ` to every
  other agent of `W`;
- (T) `q = 3`, all `n_i = 1`, `|S| = 1`: `|W| = 4` and `Λ` contains a triangle.
(`q = 2` with sizes `2, 2` has no odd component; `q = 3` with some `n_i ≥ 2` and `q ≥ 4` break
the inequality.)

*Case (T).* `W = {a, b, c, d}` and the triangle is on `a, b, c`. Each agent owns at most one
edge, and an edge owned by `d` contains `d`; so `a, b, c` own the three edges of the triangle,
one each: `l_a = b`, `l_b = c`, `l_c = a` (or the reverse). Take the pairing `P1 = {ab, cd}`. Its last-matched agents are `a`,
and `d` if `l_d = c`. For `a`: if `x_a = c`, then `c` is content for `a` because
`rank_c(a) = 2m + 1`. So `P1` fails through `a` only if `x_a = d` and
`rank_d(c) ≥ rank_d(a) + m`. In the same way `P2 = {bc, ad}` fails through `b` only if
`rank_d(a) ≥ rank_d(b) + m`, and `P3 = {ca, bd}` fails through `c` only if
`rank_d(b) ≥ rank_d(c) + m`. The agent `d` is last-matched in at most one of the three pairings.
If all three pairings fail, two of them fail through `a`, `b`, `c`; say `P1` and `P2`. Then
`rank_d(c) ≥ rank_d(b) + 2m`, so `l_d = c` and `rank_d(b) = 1`. Then `P3` cannot fail: not through
`c` (`1 ≥ rank_d(c) + m` is false) and not through `d` (`l_d ≠ b`). The other two choices are the
same after a cyclic change of names. So in case (T) some pairing is `m`-stable.

*Case (S).* Let `W' := W − v`. Each edge `vu` of `Λ` is owned by `u` (`l_u = v`) or by `v`
(`l_v = u`), and `v` owns at most one edge.
- If some `u0 ∈ W'` has `l_{u0} ≠ v`, then `l_v = u0` and all other `u ∈ W'` have `l_u = v`. Pair
  `v` with `u0` and pair `W' − u0` in any way. Only `v` is last-matched, and `x_v ≠ u0`; if
  `x_v ∈ W`, then `l_{x_v} = v`, so `x_v` is content for `v`. The matching is `m`-stable.
- Otherwise `l_u = v` for all `u ∈ W'`. In the pairing `{vu} ∪ P'` (`P'` a pairing of `W' − u`)
  the last-matched agents are `u`, and `v` if `l_v = u`. The agent `x_v` is content for `v` as
  above. So the pairing fails only if `x_u ∈ W' − u` and
  `rank_{x_u}(P'(x_u)) ≥ r_u + m`, where `r_u := rank_{x_u}(u)`. In particular, if `|W'| = 1`
  (say `W' = {u}`), then `W' − u` is empty (since `x_u ≠ v`, as `rank_u(x_u) = m + 1 < 2m + 1 = rank_u(v)`),
  so `{vu}` gives an `m`-stable matching. Hence if all pairings fail, `|W'| ≥ 3` is odd, and for
  every `u ∈ W'`: `x_u ∈ W' − u`, `W' − {u, x_u}` is nonempty (since `|W'| ≥ 3`), and every
  `z ∈ W' − {u, x_u}` has `rank_{x_u}(z) ≥ r_u + m` (every such `z` is the partner of `x_u` in
  some `P'`). There is no 2-cycle: if `x_u = w` and `x_w = u`, then `r_w = rank_u(w) = m + 1`, and a
  `z ∈ W' − {u, w}` has `rank_u(z) ≥ 2m + 1`, so `z = l_u = v ∉ W'`. So
  `x_{x_u} ∈ W' − {u, x_u}`, and `m + 1 = rank_{x_u}(x_{x_u}) ≥ r_u + m` gives `r_u = 1`:
  `f(x_u) = u`. Thus `x` is injective on `W'`, which gives (F2), (F3), (F4); (F1) holds. ∎

**Exchange step.** Let `W` (the set not covered by the maximal matching `M0`) have structure F+,
and let some `w ∈ W` have a neighbour `y` in `G`; then `y ∈ V(M0)`; let `z := M0(y)`. Put
`M1 := M0 − yz + yw` and extend `M1` to a maximal matching `M1'`. Because `W` is independent, at
most one edge `zu` (`u ∈ W − w`) is added. Let `W1` be the set not covered by `M1'`. **`W1` does
not have structure F+**, so by Lemma E2 an `m`-stable matching exists. (Structure F+ on `W1`
needs `|W1| ≥ 4`: a centre `v1` and at least 3 other agents, which all rank `v1` last.)
- `w ∈ W'`, no edge added: `W1 = (W − w) + z`. The set `W' − w` has at least 2 agents, all with
  last choice `v ∈ W1`; so the centre of an F+ structure on `W1` is `v`, and `x` permutes
  `(W' − w) + z`. But `u0 := x^{-1}(w)` is in `W' − w` and `x_{u0} = w ∉ W1`.
- `w ∈ W'`, edge `zv` added: every agent of `W1 = W' − w` has last choice `v ∉ W1`; no F+.
- `w ∈ W'`, edge `zu` added with `u ∈ W' − w`: `W1 = v + (W' − w − u)`. If `|W1| ≥ 4`, the
  centre is `v` as before, and `x` permutes `W' − w − u`. If `u0 := x^{-1}(w) ≠ u`, then `x_{u0} ∉ W1`. If `u0 = u`,
  then `u1 := x^{-1}(u)` is in `W' − {u, w}` (no cycle of length 1 or 2) and `x_{u1} = u ∉ W1`.
- `w = v`: `W1` is `W' + z` or `W' − u`; at least 2 of its agents have last choice `v ∉ W1`, and
  an F+ structure needs at least 3 agents with the same last choice inside the set. No F+.

**Residual case.** Suppose that NO `m`-stable perfect matching exists. Then, by Lemma E2 and the
exchange step, every maximal matching of `G` leaves uncovered exactly the set `I` of
`G`-isolated agents; `I = I' + v` has structure F+ (`|I'|` odd, `≥ 3`); with `J := V − I`, every
maximal matching of `G[J]` is perfect. We write `n := |J| = 2m + 1 − |I'|`.
- **(R1)** For `w ∈ I'`: `T_w ∩ I' = {f(w)}` and `v ∉ T_w`, so `|T_w ∩ J| = m − 1`; every
  `y ∈ T_w ∩ J` has `rank_y(w) ≥ m + 1`. Thus `m − 1 ≤ n ≤ 2m − 2`. (In fact `n ≥ m`: if
  `n = m − 1`, each `w ∈ I'` has all of `J` in `T_w`, so no `y ∈ J` has an agent of `I'` in
  `T_y`, and `T_y ⊆ (J − y) + v` has fewer than `m` agents. So `|I'| ≤ m + 1`. The proof does
  not need this.)
- **(R2)** `G[J]` is randomly matchable, and so is each of its components (a maximal matching
  of one component extends to a maximal matching of `G[J]`). By Sumner's theorem on connected
  randomly matchable graphs (J. Graph Theory 3 (1979), 183–186) each component is a `K_{2r}`
  (`r ≥ 1`) or a `K_{t,t}` (`t ≥ 2`). `J_2` := the union of the
  `K_2` components, `b := |J_2|`; `J_+ := J − J_2`, `a := |J_+|`. For an edge `uy`, `G[J − u − y]`
  has a perfect matching. For `y ∈ J_2`, `y'` is its neighbour.
- For `y ∈ J`: `C_y` := its component; `d_y := max_{u ∈ N(y)} rank_y(u) ≤ m`;
  `A_y := {z ≠ y : rank_y(z) ≤ d_y + m − 1}` (`|A_y| = d_y + m − 1`); `ε_y := |A_y ∩ I'|`;
  `β_y := min_{w ∈ I'} rank_y(w)`.
- **Pairings of `I' − w`.** No agent of `I'` is last-matched in a pairing inside `I'`. For
  `w ∈ I'` and a "target" `p ∈ I' − w` there is a pairing of `I' − w` in which `p` is content for
  every agent of `J`: pair `p` with `f(p)` if `f(p) ≠ w` (`ρ_p = 1`), else with `x_p`
  (`x_p ≠ w`, `ρ_p = m + 1`, and `rank_p(j) ≥ 2` for `j ∈ J` because `f(p) = w`). The other
  `|I'| − 3` agents (an even number) are paired in any way.

From here to the end of Section 7 we are in the residual case and derive a contradiction.

## 2. The agent `v` is low in every list of `J`

**Corollary V.** For every edge `uy` of `G` (so `u, y ∈ J`): `rank_u(v) ≥ rank_u(y) + m`. Hence
for every `y ∈ J`: `rank_y(v) ≥ d_y + m ≥ m + 1`, `v ∉ A_y`, and `A_y ⊆ (J − y) ∪ I'`.

*Proof.* Suppose `rank_u(v) ≤ rank_u(y) + m − 1`. For `w ∈ I' − l_y` take
`M := {uv, yw} ∪ Q ∪ P` with `Q` a perfect matching of `G[J − u − y]` and `P` a pairing of
`I' − w`. (a): only the edge `uy` has no endpoint matched in `G`, and `u` is content for `y`.
(b): `u` is not last-matched (`ρ_u ≤ 2m − 1`), `y` is not (`w ≠ l_y`), the agents of `I'` are
not. If `v` is last-matched (`l_v = u`), then `x_v` is content for `v` if `x_v` is matched in `G`
or `x_v ∈ I'` (`rank_{x_v}(v) = 2m + 1`); the only other case is `x_v = y`. So `M` fails only if
`l_v = u`, `x_v = y` and `rank_y(w) ≥ rank_y(v) + m`. This holds for the two or more agents
`w ∈ I' − l_y`, so `rank_y(v) + m + 1 ≤ 2m + 1`, that is `rank_y(v) ≤ m ≤ rank_y(u) + m − 1`.
The same argument for the edge `yu` gives `l_v = y`. But `l_v = u ≠ y`. ∎

## 3. Lemma RB and property (*)

**Lemma RB.** Let `uy` be an edge of `G` and `w ∈ I'` with
(C1) `rank_y(w) ≤ rank_y(u) + m − 1`. Then (in the residual case)
`l_u = v`, `x_u = w`, `rank_w(u) ≤ m` and `rank_w(y) ≥ rank_w(u) + m`.

*Proof.* `M := {uv, yw} ∪ Q ∪ P`, `Q` a perfect matching of `G[J − u − y]`, `P` a pairing of
`I' − w` with target `x_u` if `x_u ∈ I' − w`. (a): `y` is content for `u` by (C1). (b): `y` is
not last-matched (`ρ_y ≤ 2m − 1`), and `w` and the other agents of `I'` are not (their last
choice is `v`). If `v` is last-matched (`l_v = u`): `x_v` is content for `v` if it is matched in
`G` or is in `I'`; if `x_v = y`: `rank_y(w) ≤ d_y + m − 1 < rank_y(v)` by Corollary V, so `y` is
content for `v`. If `u` is last-matched (`l_u = v`): `x_u` is content for
`u` if it is matched in `G` or is the target; `x_u ≠ y` and `x_u ≠ v`; the only other case is
`x_u = w`, and
`w` is content for `u` unless `rank_w(y) ≥ rank_w(u) + m`. Since `M` is not `m`-stable, this last
case holds; `rank_w(y) ≤ 2m` gives `rank_w(u) ≤ m`. ∎

**Property (*).** If `y ∈ J` and `w ∈ I' ∩ A_y`, then `C_y = {u, y}` is a `K_2` component,
`f(u) = y`, `x_u = w`, `l_u = v`, `rank_w(u) ≤ m` and `rank_w(y) ≥ rank_w(u) + m`. In particular
`ε_y ≤ 1` for all `y ∈ J` and `ε_y = 0` for `y ∈ J_+`.

*Proof.* Let `u` be the worst neighbour of `y` (`rank_y(u) = d_y`). (C1) holds for `(u, y, w)`,
so Lemma RB gives `l_u = v`, `x_u = w`, `rank_w(u) ≤ m`, `rank_w(y) ≥ rank_w(u) + m ≥ m + 1`. If
`rank_u(w) ≤ rank_u(y) + m − 1`, Lemma RB for the edge `yu` (roles exchanged) gives
`rank_w(y) ≤ m`, which is false. So `m + 1 = rank_u(w) ≥ rank_u(y) + m`: `f(u) = y`. If `u` has a
second neighbour `y'`, then `rank_u(y') ≥ 2`, so `rank_u(w) ≤ rank_u(y') + m − 1`, and Lemma RB
for the edge `y'u` (`y'` in the role of `u`) gives `rank_w(u) ≥ rank_w(y') + m ≥ m + 1`, which is
false. So `u` has degree 1 and the component is `K_2`. `x_u` is unique, so `ε_y ≤ 1`. ∎

Let `K := {z ∈ J_2 : ε_z = 1}`, `κ := |K|`; for `z ∈ K`, `w_z` is the agent of `A_z ∩ I'`. By
(*): `x_{z'} = w_z`, `f(z') = z`, `l_{z'} = v`, `z' ∈ T_{w_z}`,
`rank_{w_z}(z) ≥ rank_{w_z}(z') + m`.

## 4. Lemma B and good arcs

**Lemma B.** Let `e, e' ∈ J` be in different components `C, C'` of `G[J]`, `s ∈ N(e)`,
`t ∈ N(e')`, with
- (i) `rank_e(e') ≤ rank_e(s) + m − 1`,
- (ii) `rank_{e'}(e) ≤ rank_{e'}(t) + m − 1`.

Then (in the residual case) `l_s = v`, every agent of `I'` is before `v` in the list of `t`, and
one of these holds:
- `x_s = e'`, `rank_{e'}(e) ≥ rank_{e'}(s) + m` (so `s ∈ T_{e'}`);
- `x_s = t`, `β_t ≥ rank_t(s) + m` (so `s ∈ T_t`).

*Proof.* Let `Q` be the union of perfect matchings of `G[C − s − e]`, `G[C' − e' − t]` and of the
other components. For `w ∈ I'` put
`M1(w) := {sv, ee', tw} ∪ Q ∪ P` and `M2(w) := {tv, sw, ee'} ∪ Q ∪ P` (`P` a pairing of
`I' − w`). In both, (a) holds: the only edges of `G` with no endpoint matched in `G` are `se`
(`e` is content by (i)) and `e't` (`e'` is content by (ii)). The agents `e, e'` have their
partner in `A_e`, `A_{e'}`, so they are not last-matched, and by Corollary V they are content for
`v`. The agents of `I'` are not last-matched.
- If `l_s ≠ v`: take `M1(w)` with `w ≠ l_t`. Then `s` and `t` are not last-matched. If `v` is
  last-matched, `x_v` is content for `v`: it is matched in `G`, or is in `I'`, or is `e` or `e'`
  (see above), or `x_v = t` and `rank_t(w) ≤ 2m ≤ rank_t(v) + m − 1`. So `M1(w)` is `m`-stable.
- If `l_s = v` and some `w ∈ I'` is after `v` in the list of `t`: take `M2(w)`. Then `s` is not
  last-matched (`w ≠ v`), `t` is not last-matched (`v` is not last for `t`), and if `v` is
  last-matched, `x_v` is content for `v`: it is matched in `G`, or is in `I'`, or is `e` or `e'`,
  or `x_v = s` and `rank_s(w) ≤ rank_s(v) + m − 1` because `rank_s(v) = 2m + 1`. So `M2(w)` is
  `m`-stable.
- If `l_s = v` and all agents of `I'` are before `v` in the list of `t`: in `M1(w)` the agent
  `t` is not last-matched and is content for `v`. So `M1(w)` fails only if `x_s` is not content
  for `s`. `x_s` is content if it is matched in `G`; `x_s ≠ e`, `x_s ≠ v`. If `x_s ∈ I'`, take
  `w ≠ x_s` and the pairing with target `x_s`: stable. So `x_s ∈ {e', t}`, with
  `rank_{e'}(e) ≥ rank_{e'}(s) + m`, or `rank_t(w) ≥ rank_t(s) + m` for every `w ∈ I'`. In the
  first case `rank_{e'}(e) ≤ 2m − 1`; in the second `β_t ≤ 2m` (the agents of `I'` are before
  `v`). So `s ∈ T_{x_s}`. ∎

A **good arc** `p → q` is a pair `p, q ∈ J` in different components with `q ∈ T_p` and
`p ∈ A_q` (then `p ∉ T_q`, so `rank_q(p) ≥ m + 1`). Put
`Y_q(p) := {y ∈ N(q) : rank_q(y) ≥ rank_q(p) − m + 1}`; it contains the worst neighbour of `q`.

**Lemma GA.** Let `p → q` be a good arc. Then `p` has exactly one neighbour `u`, and
- (G1) for all `y ∈ Y_q(p)`: `x_y = u`, `y ∈ T_u`, `β_u ≥ rank_u(y) + m`;
- (G2) `x_u = q`, `u ∈ T_q`, `rank_q(u) ≤ rank_q(p) − m`.

*Proof.* For `y ∈ Y_q(p)` and `u ∈ N(p)`, Lemma B applies to `(e, e', s, t) = (q, p, y, u)`:
(i) is the definition of `Y_q(p)`, (ii) holds because `rank_p(q) ≤ m`. The case `x_y = p` is
excluded (`rank_p(q) ≥ rank_p(y) + m` is false). So `x_y = u`, `y ∈ T_u`,
`β_u ≥ rank_u(y) + m`. Since `x_y` is one agent, `N(p) = {u}`; this is (G1). Lemma B also applies
to `(e, e', s, t) = (p, q, u, y)`. The case `x_u = y` is excluded because `y ∈ T_u`. So
`x_u = q` and `rank_q(p) ≥ rank_q(u) + m`: (G2). ∎

**Lemma K2J.** There is no good arc `p → q` with `q ∈ J_+`.

*Proof.* Let `p → q` be one. By Lemma GA, `p ∈ J_2` with neighbour `u`, and (G1), (G2) hold. 
Let `y ∈ Y_q(p)`; `y ∈ J_+`, so `d_y ≥ 2`. By (G1), `y ∈ T_u` and `rank_y(u) = m + 1 ≤
d_y + m − 1`, so `u → y` is a good arc (tail `u`, with the one neighbour `p`). By (G2) for
`u → y`: `x_p = y` and `rank_y(p) ≤ rank_y(u) − m = 1`, so `f(y) = p ∉ N(y)`. Hence
`Y_y(u) = N(y)`, and (G1) for `u → y` gives `x_{y2} = p` for every `y2 ∈ N(y)`. Because `x_p` is
one agent, `Y_q(p) = {y}`. Because `q ∈ N(y)`: `x_q = p`, so `rank_q(p) = m + 1` and
`Y_q(p) = N(q) − f(q)`. But (G2) for `p → q` gives `rank_q(u) ≤ 1`: `f(q) = u ∉ N(q)`. So
`Y_q(p) = N(q)` has at least 2 agents. Contradiction. ∎

**Corollary S.** Lemma B never applies with `s ∈ J_+` (that is: its hypotheses are false for
such `s`).

*Proof.* If it applies, then `x_s = o` is in a different component and `s ∈ T_o`. Because
`d_s ≥ 2`: `rank_s(o) = m + 1 ≤ d_s + m − 1`, so `o → s` is a good arc into `J_+`. ∎

## 5. Mutual pairs

A **mutual pair** is `{e, e'} ⊆ J` in different components with `e' ∈ A_e` and `e ∈ A_{e'}`.
Then `U := {s ∈ N(e) : rank_e(s) ≥ rank_e(e') − m + 1}` and
`Y := {t ∈ N(e') : rank_{e'}(t) ≥ rank_{e'}(e) − m + 1}` are not empty, and Lemma B applies to
`(e, e', s, t)` for `s ∈ U`, `t ∈ Y`.

- **Lemma MJ.** No mutual pair has an agent in `J_+`. (If `e ∈ J_+`, then `U ⊆ J_+`: Corollary S.)
- **Lemma D.** Let `{e, e'} ⊆ J_2` be a mutual pair, `s` the neighbour of `e`. By Lemma B,
  `x_s ∈ C_{e'}`. So all mutual partners of `e` are in the one `K_2` component `C_{x_s}`: `e` is
  in at most 2 mutual pairs. Also `e ∉ K`: if `e ∈ K`, then `x_s = w_e ∈ I'` by (*).

## 6. Counting

Let `L` be the number of mutual pairs; all are inside `J_2`. For `y ∈ J` let
`α_y := |A_y ∩ (J − C_y)|`. By Corollary V, `A_y ⊆ (J − y) ∪ I'`, so
`α_y = d_y + m − 1 − ε_y − |A_y ∩ C_y| ≥ d_y + m − |C_y| − ε_y`.
Let `P := ½ Σ_C |C| (n − |C|)` be the number of pairs of agents of `J` in different components.
Such a pair adds 2 to `Σ α_y` if it is mutual and at most 1 if not. So

`L ≥ Σ_y α_y − P ≥ Σ_C ( Σ_{y ∈ C} (d_y + m − |C| − ε_y) − |C| (n − |C|)/2 )`.

With `ε_y = 0` on `J_+` and `n ≤ 2m − 2`, a component `C` adds:
- `K_2`: `Σ_{y ∈ C} (d_y − ε_y) + (2m − 2 − n)`;
- `K_{2r}`, `r ≥ 2` (`d_y ≥ 2r − 1`): at least `r (2m − 2 − n) + 2r² ≥ |C|`;
- `K_{t,t}`, `t ≥ 2` (`d_y ≥ t`): at least `t (2m − n) ≥ |C|`.

So `L ≥ a + Σ_{z ∈ J_2} (d_z − 1) + (b − κ) + (b/2)(2m − 2 − n)`. By Lemma D each agent is in at
most 2 mutual pairs, and an agent in a mutual pair is in `J_2 − K`; if `E` is the set of these
agents, `2L ≤ 2|E|`, so `L ≤ |E| ≤ b − κ`. Together:

`a + Σ_{z ∈ J_2} (d_z − 1) + (b/2)(2m − 2 − n) ≤ 0`.

Each term is `≥ 0`. So `a = 0` (`J = J_2`, `b = n > 0`); `d_z = 1` for all `z ∈ J` (each
component is a pair of mutual first choices); `n = 2m − 2`, so `|I'| = 3`.

Now `A_z = T_z`. A mutual pair would be an edge of `G` between two components, so `L = 0`, and
then `κ = b`: every `z ∈ J` has exactly one agent `w_z` of `I'` in `T_z`. Put
`out(z) := T_z ∩ (J − {z, z'})`; `|out(z)| = α_z = m − 2`. `Σ α_z = (2m − 2)(m − 2) = P`, and no
pair adds 2, so every pair of non-partners adds exactly 1: for non-partners `z, y`, exactly one
of `y ∈ out(z)`, `z ∈ out(y)` holds.

## 7. The last case (`m ≥ 3`)

For `z ∈ J` put `c(z) := x_z`. Property (*) for `y = z'`, `w = w_{z'}` gives:
`c(z) = w_{z'} ∈ I'`, `l_z = v`, `z ∈ T_{c(z)}` and `rank_{c(z)}(z') > m`. So **every agent of
`J` ranks `v` last**, and partners have different colours (`c(z) = c(z') = q` gives
`z' ∈ T_q` and `rank_q(z') > m`).

Fix `z ∈ J` and `a ∈ out(z)`. Let `M` contain `z'v`, `za`, `a'c(a)`, the other `K_2` components,
and the pair of the two other agents of `I'`.
- (a): the edges of `G` not in `M` are `zz'` (`ρ_z ≤ m`) and `aa'`
  (`ρ_{a'} = rank_{a'}(w_{a'}) ≤ m`; `c(a) = w_{a'}`).
- (b): `z'` is last-matched. `a` is not (`l_a = v`); `z`, `a'` and the agents of `I'` are not.
  If `v` is last-matched, `x_v` is content for `v` because `v` is last in every other list.
  So `M` is `m`-stable if `c(z')` is content for `z'`. If `c(z') ≠ c(a)`, then `c(z')` is paired
  with the third agent of `I'`; `x` is a 3-cycle on `I'`, so this partner is `f(c(z'))`
  (`ρ = 1`) or `x(c(z'))` (`ρ = m + 1`, and `rank_{c(z')}(z') ≥ 2` because the first choice of
  `c(z')` is `c(a)`). In both cases `c(z')` is content for `z'`.

So `c(a) = c(z')` for every `z ∈ J` and every `a ∈ out(z)`. Because `m ≥ 3`, `out(z)` is not
empty; take `a ∈ out(z)` and look at the non-partners `z, a'`. If `a' ∈ out(z)`:
`c(a') = c(z') = c(a)`, but partners have different colours. If not, `z ∈ out(a')`:
`c(z) = c(a) = c(z')`, the same contradiction. This ends the proof of the Theorem. ∎

## 8. What the proof predicts for `m = 2`

For `m = 2` (`N = 6`) Sections 1 to 6 and the first paragraph of Section 7 apply without
change. So a 6-agent profile with no 2-stable perfect matching must have: an F+ structure on its
isolated set with `|I'| = 3`; an agent `v` that ALL others rank last; `J` = one pair of mutual
first choices; `x_z ∈ I' ∩ T_{z'}`, `rank_{x_z}(z) ≤ 2`, `rank_{x_z}(z') ≥ rank_{x_z}(z) + 2`.

## 9. The Lean proof

Library `RoommatesEven/` (17 files). Build: `lake build`. Axiom audit:
`lake env lean Audit.lean` (each theorem: `propext`, `Classical.choice`, `Quot.sound` only; no
`sorry`, no `native_decide`).

End statements (file `RoommatesEven/Main.lean`, namespace `Roommates`):
- `Even.exists_mstable`: for `m ≥ 3`, each profile on `2m + 2` agents has an `m`-stable perfect
  matching (the Theorem).
- `even_case`, `odd_case`: the same in the terms of the problem statement, for `2m + 2` and
  `2m + 1` agents.
- `stabilityThreshold_le_half`: `∀ N ≥ 7, stabilityThreshold N ≤ (N - 1) / 2` (Corollary 1).
- `stabilityThreshold_lt_ceil_half`: `∀ N ≥ 7, stabilityThreshold N < (N + 1) / 2`.
- `stabilityThreshold_eight_le`, `stabilityThreshold_ten_le`, `stabilityThreshold_twelve_le`:
  `K(8) ≤ 3`, `K(10) ≤ 4`, `K(12) ≤ 5`.
- `stabilityThreshold_eq_of_lower`: the exact value, with the lower bound as a hypothesis
  (Corollary 2).
- `not_stability_threshold_tight`: the conjecture of Fanelli and Moscardelli is false (known
  before this work).

The definitions of the problem statement (`RoommatesEven/Upstream.lean`) are restated from
`google-deepmind/formal-conjectures` (Apache 2.0).

The Lean proof follows this file, with two changes:
- **Lemma E2 without Tutte's theorem.** `pairing_dichotomy` (`Pairing.lean`): let each element
  `i` of an even set `W` forbid one partner `l(i)`. Then `W` has a pairing with no forbidden
  pair, or all `u ≠ v` have `l(u) = v` (full star), or `l(v) = u0`, `l(u0) ≠ v` and all other
  `u` have `l(u) = v` (near star), or `|W| = 4` with a directed triangle. Proof: take a pairing
  with the least number of elements matched to their forbidden partner; exchanges of two pairs
  show that this number is at most 1, and exchanges of two or three pairs give the cases.
- **Section 6 without Sumner's theorem.** `Residual.near` (`Comp.lean`): let `ν` be a maximal
  matching of `G`. If `z` is in the component of `y`, then `z = y`, or `z` is a neighbour of
  `y`, or `ν(z)` is a neighbour of `y`. So a component has at most `2 deg(y)` agents, and
  `d_y ≥ deg(y) ≥ |C_y| / 2`. This is sufficient for the counting; the bound for a component
  with more than 2 agents becomes `2m − n ≥ 2` for each agent.
The exchange step has a set form (`FPlus.not_exchange`) with one argument for all cases.

| Section | Lean module | Main declarations |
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
| Corollary 1 | `Main` | `stabilityThreshold_le_half` |
| Lower bound & Corollary 2 | `RoommatesGraph/CompleteLower` | `half_le_stabilityThreshold`, `stabilityThreshold_eq_half`, `stabilityThreshold_eq` |

Note: `RoommatesEven/` proves the upper bound (`stabilityThreshold_le_half`,
`stabilityThreshold_eq_of_lower`); Y. Chen's lower bound and the exact values of Corollary 2 (plus
`1 ≤ N ≤ 6`) are formalized in Lean in `RoommatesGraph/CompleteLower.lean` (no hand proof of the
lower bound is written in this file).
