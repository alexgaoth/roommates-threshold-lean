import Convergence.ReachTargetIndep2kCore
import Convergence.ReachTargetIndep2kSound
import Convergence.ReachTargetIndep2kComp
import Convergence.AcyclicHighDegLength

/-!
# Target Reachability to a Given `k`-Stable Matching at Maximum Degree `≤ 2k` with Independent High-Degree Vertices

## What is proved in Lean

For every integer `k ≥ 2` and every 3-CNF formula `φ : Roommates.Complexity.Formula`, this module
constructs one bipartite incomplete-list graph `indepGraph φ hk` on `IndepV φ k`
(`Fintype.card (IndepV φ k) = (4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length)`, equal to
`12 * φ.numVars + 72 * φ.clauses.length` at `k = 2`), one strict preference profile
`indepProfile φ hk`, one acceptable start matching `indepStart φ k`, and one acceptable target
matching `indepTarget φ k` that is `k`-stable for every `φ` and `k ≥ 2` (`indepTarget_isKStable`),
such that `indepTarget φ k` is reachable from `indepStart φ k` via `k`-blocking pairs if and only
if `φ` is satisfiable (`reach_target_indep2k_iff`, with `k = 2` specialization
`reach_target_indep2k_2_iff`).

Exact condition on the high-degree vertices:
- Maximum degree at most `2 * k` (`indepGraph_degree_le`):
  `∀ u : IndepV φ k, (indepGraph φ hk).degree u ≤ 2 * k`.
- No two vertices of degree at least `2 * k` are adjacent (`indepGraph_high_indep`):
  `∀ {u v : IndepV φ k}, (indepGraph φ hk).Adj u v → 2 * k ≤ (indepGraph φ hk).degree u → 2 * k ≤ (indepGraph φ hk).degree v → False`.
- Consequently the induced subgraph on `{v : IndepV φ k | 2 * k ≤ (indepGraph φ hk).degree v}` is
  acyclic (`indepGraph_high_isAcyclic`). For the constructed profile `indepProfile φ hk`, every
  `k`-blocking dynamics terminates in at most `|V| * |V|` moves (`indep2k_strongConvergesIn_sq`),
  and the profile is strongly `k`-convergent (`indep2k_strongConverges`).

Quantification over `k`:
- All general theorems hold for every `k : ℕ` with `hk : 2 ≤ k`.
- Explicit specializations for `k = 2` (maximum degree at most `4`, no two degree-`4` vertices
  adjacent) are provided by `card_IndepV_2_eq`, `indepGraph_2_degree_le`,
  `indepGraph_2_high_indep`, `reach_target_indep2k_2_iff`, and
  `exists_bipartite_indep4_reach_target_2Stable_iff_3sat`.

Construction overview:
- Each variable `v` has a 4-vertex bipartite cycle `(v, pol, s)` (`pol, s ∈ Bool`).
- Each literal occurrence `(c, j)` has a 6-vertex fanout-2 splitter (`SpRole = v0..v5`) chaining
  all occurrences of the same literal along `litOccs φ v pol` (`var _ _ false → sp o_0 v0`,
  `sp o_t v1 → sp o_{t+1} v0`) and routing `sp o_t v4 → clX c j`.
- Each clause `c` has a 6-vertex bipartite 6-cycle on `(clX c j, clY c j)` (`j : Fin 3`).
- Every core vertex receives private degree-2 or degree-1 bipartite pad pairs (`vPadA`, `vPadB`)
  padding the three high-degree roles (`var _ _ false` when `firstOcc ≠ none`, `sp _ _ v1` when
  `nextInChain ≠ none`, and `sp _ _ v4`) to degree `2 * k` and every neighbor of them to degree
  at most `k + 1 ≤ 2 * k - 1 < 2 * k`.

## Relation to the public library files
- `Convergence/StrongChar.lean` and `Convergence/AcyclicHighDegLength.lean`: a graph has strong
  `k`-convergence for every strict profile exactly when `{v | 2 * k ≤ degree v}` induces a forest,
  and then every `k`-dynamics has length at most `|V| * |V|`. Every graph built here satisfies
  that hypothesis (`indepGraph_high_isAcyclic`).
- `Convergence/ReachTargetBelow.lean`: when maximum degree is at most `2 * k - 1` (no high-degree
  vertices at all), target reachability under `NoActiveJump` is characterized by `ReachBelowCond`.
  Raising the degree bound by `1` to `2 * k`, even with an independent set of degree-`2 * k`
  vertices, already yields the 3-SAT reduction proved here.
- `Convergence/ReachTargetBip2k.lean`: proves a 3-SAT reduction on bipartite graphs of maximum
  degree at most `2 * k` (`k ≥ 2`) whose degree-`2 * k` vertices form 4-cycles in the clause
  gadgets (not acyclic). Here the degree bound remains `2 * k` and the graph remains bipartite,
  while no two vertices of degree `2 * k` are adjacent.
- `Convergence/ReachTargetForest.lean`: proves a 3-SAT reduction on bipartite graphs with an
  independent high-degree set `{v | 2 * k ≤ degree v}` (using the same 6-vertex clause cycle),
  but with unbounded literal-vertex degree `(occ + 1) * k + 1`. Here the splitter chains bound
  every vertex degree by `2 * k` while keeping the high-degree set independent.
- `Convergence/ReachTargetBip.lean`: proves a QBF reduction at maximum degree `2 * k + 1` on
  bipartite graphs (`k ≥ 2`).

## Earlier work
- For `k = 1` (ordinary blocking pairs), a 3-SAT reduction to target reachability to a given
  stable matching in two-sided markets with strict incomplete preferences was given by:
  M. Hoefer and L. Wagner, "Matching dynamics with constraints" (WINE 2014, arXiv:1409.4304,
  Theorem 3 of Section 2.2, case 5, and Appendix A.5) and M. Hoefer, D. Vaz, and L. Wagner,
  "Dynamics in matching and coalition formation games with structural constraints"
  (Theorem 3, case 6).
- The variable switch (four vertices crossed in the start and parallel in the target, where
  locking one polarity frees the opposite literal vertex to visit clauses) follows that `k = 1`
  reduction. Added here for `k`-blocking pairs (`k ≥ 2`, introduced by A. Fanelli and
  L. Moscardelli, "Approximately Stable Matching", ECAI 2025, doi:10.3233/FAIA251234) are
  frozen pad pairs enforcing the `k`-rank gain threshold, the 6-vertex fanout-2 splitter chain
  keeping maximum degree at most `2 * k` with no two degree-`2 * k` vertices adjacent, and the
  6-vertex low-degree clause cycle `C_6`.

## Facts not in Lean
1. Deciding satisfiability of a 3-CNF formula (`Formula.Satisfiable`) is NP-complete (Cook 1971;
   Karp 1972), not in Lean.
2. For each fixed (or unary) `k ≥ 2`, the graph `indepGraph φ hk`, preference profile
   `indepProfile φ hk`, start matching `indepStart φ k`, and target matching `indepTarget φ k`
   are constructed in polynomial time in `φ.numVars + φ.clauses.length` (linear vertex count
   `(4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length)`), yielding NP-hardness of target
   reachability on this class for each fixed `k ≥ 2`, not in Lean.
3. By the public `Convergence/AcyclicHighDegLength.lean` (each strict profile on a graph whose
   vertices of degree at least `2 * k` induce a forest: at most `|V| * |V|` moves), target
   reachability on graphs whose high-degree vertices form an independent set lies in NP (a
   sequence of moves is a polynomial-size certificate), not in Lean as a statement on this
   problem.
4. For `k = 1`, target reachability to a given stable matching on two-sided markets with strict
   incomplete preferences and unbounded degrees is NP-hard (stated as NP-complete by Hoefer and
   Wagner and by Hoefer, Vaz, and Wagner, as above), not in Lean. No claim is made that `k ≥ 2`
   is harder than `k = 1`.

## What this file does not give
- It covers target reachability to a given `k`-stable matching `μ` from a given acceptable start
  `μ₀` (`KReachable G p.rank k μ₀ μ`), not existential reachability to some `k`-stable matching.
- It requires `k ≥ 2`; it does not cover `k = 1` at bounded degree.
- It applies to each fixed (or unary) `k ≥ 2`; `k` encoded in binary is not covered.
- `indep2k_strongConvergesIn_sq` and `indep2k_strongConverges` are stated for the constructed
  profile `indepProfile φ hk` (universal strong convergence over all `q : GraphProfile` follows
  from `indepGraph_high_isAcyclic` via `StrongChar` and `AcyclicHighDegLength`).
- It uses incomplete preference lists (not complete bipartite lists).
-/

namespace Roommates.Convergence.ReachTargetIndep2k

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-- Exact vertex count specialized to `k = 2`: `12 * φ.numVars + 72 * φ.clauses.length`. -/
theorem card_IndepV_2_eq (φ : Formula) :
    Fintype.card (IndepV φ 2) = 12 * φ.numVars + 72 * φ.clauses.length := by
  have h := card_IndepV_eq φ (k := 2) (by omega)
  omega

/-- Specialization of `indepGraph_degree_le` to `k = 2`: maximum degree at most `4`. -/
theorem indepGraph_2_degree_le (φ : Formula) (u : IndepV φ 2) :
    (indepGraph φ (by omega : 2 ≤ 2)).degree u ≤ 4 :=
  indepGraph_degree_le φ (by omega) u

/-- Specialization of `indepGraph_high_indep` to `k = 2`: no two vertices of degree `≥ 4` are
adjacent. -/
theorem indepGraph_2_high_indep (φ : Formula) {u v : IndepV φ 2}
    (hadj : (indepGraph φ (by omega : 2 ≤ 2)).Adj u v)
    (hu : 4 ≤ (indepGraph φ (by omega : 2 ≤ 2)).degree u)
    (hv : 4 ≤ (indepGraph φ (by omega : 2 ≤ 2)).degree v) : False :=
  indepGraph_high_indep φ (by omega) hadj hu hv

/-- Every `k`-blocking dynamics on `indepProfile φ hk` terminates in at most `|V| * |V|` moves. -/
theorem indep2k_strongConvergesIn_sq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    StrongConvergesIn (indepGraph φ hk) (indepProfile φ hk).rank k
      (Fintype.card (IndepV φ k) * Fintype.card (IndepV φ k)) :=
  AcyclicHighDegLength.strongConvergesIn_of_highDeg_acyclic_sq (indepProfile φ hk) (by omega)
    (indepGraph_high_isAcyclic φ hk)

/-- `indepProfile φ hk` is strongly `k`-convergent (no infinite or cyclic `k`-blocking dynamics). -/
theorem indep2k_strongConverges (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    StrongConverges (indepGraph φ hk) (indepProfile φ hk).rank k :=
  (indep2k_strongConvergesIn_sq φ hk).toStrongConverges

/-- Main theorem (every `k ≥ 2`): on the explicit bipartite graph `indepGraph φ hk` of maximum
degree `≤ 2 * k` with no two adjacent vertices of degree `2 * k`, the `k`-stable target matching
`indepTarget φ k` is reachable from `indepStart φ k` via `k`-blocking pairs if and only if `φ`
is satisfiable. -/
theorem reach_target_indep2k_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (indepGraph φ hk) (indepProfile φ hk).rank k
      (indepStart φ k) (indepTarget φ k) ↔ φ.Satisfiable :=
  ⟨indep2k_sound φ hk, indep2k_complete φ hk⟩

/-- Specialization of `reach_target_indep2k_iff` to `k = 2` (bipartite, max degree `≤ 4`,
independent degree-4 set). -/
theorem reach_target_indep2k_2_iff (φ : Formula) :
    KReachable (indepGraph φ (by omega : 2 ≤ 2)) (indepProfile φ (by omega : 2 ≤ 2)).rank 2
      (indepStart φ 2) (indepTarget φ 2) ↔ φ.Satisfiable :=
  reach_target_indep2k_iff φ (by omega)

/-- Existential summary for every `k ≥ 2`: for every 3-CNF formula `φ`, there exist a finite
bipartite graph `G` with explicit 2-coloring `col`,
`(4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length)` vertices, maximum degree `≤ 2 * k`, and
an independent high-degree set `{v | 2 * k ≤ G.degree v}` (hence strongly `k`-convergent within
`|V| * |V|` moves), a strict preference profile `p` on `G`, an acceptable start matching `μ₀`, and
an acceptable `k`-stable target matching `μ` such that `μ` is reachable from `μ₀` via `k`-blocking
pairs if and only if `φ.Satisfiable`. -/
theorem exists_bipartite_indep2k_reach_target_kStable_iff_3sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = (4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length) ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 2 * k) ∧
      (∀ u v : V, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → False) ∧
      StrongConverges G p.rank k ∧
      StrongConvergesIn G p.rank k (Fintype.card V * Fintype.card V) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank k μ ∧
      (KReachable G p.rank k μ₀ μ ↔ φ.Satisfiable) :=
  ⟨IndepV φ k, inferInstance, inferInstance, indepGraph φ hk, inferInstance,
    indepColor φ k, indepProfile φ hk, indepStart φ k, indepTarget φ k,
    card_IndepV_eq φ hk, indepGraph_bipartite φ hk, indepGraph_degree_le φ hk,
    fun _ _ h hu hv => indepGraph_high_indep φ hk h hu hv,
    indep2k_strongConverges φ hk, indep2k_strongConvergesIn_sq φ hk,
    indepStart_isAcceptable φ hk, indepTarget_isAcceptable φ hk, indepTarget_isKStable φ hk,
    reach_target_indep2k_iff φ hk⟩

/-- Existential summary specialized to `k = 2` (bipartite, max degree `≤ 4`, independent degree-4
set, `12 * N + 72 * M` vertices). -/
theorem exists_bipartite_indep4_reach_target_2Stable_iff_3sat (φ : Formula) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = 12 * φ.numVars + 72 * φ.clauses.length ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 4) ∧
      (∀ u v : V, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False) ∧
      StrongConverges G p.rank 2 ∧
      StrongConvergesIn G p.rank 2 (Fintype.card V * Fintype.card V) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank 2 μ ∧
      (KReachable G p.rank 2 μ₀ μ ↔ φ.Satisfiable) :=
  ⟨IndepV φ 2, inferInstance, inferInstance, indepGraph φ (by omega), inferInstance,
    indepColor φ 2, indepProfile φ (by omega), indepStart φ 2, indepTarget φ 2,
    card_IndepV_2_eq φ, indepGraph_bipartite φ (by omega), indepGraph_2_degree_le φ,
    fun _ _ h hu hv => indepGraph_2_high_indep φ h hu hv,
    indep2k_strongConverges φ (by omega), indep2k_strongConvergesIn_sq φ (by omega),
    indepStart_isAcceptable φ (by omega), indepTarget_isAcceptable φ (by omega),
    indepTarget_isKStable φ (by omega), reach_target_indep2k_2_iff φ⟩

end Roommates.Convergence.ReachTargetIndep2k
