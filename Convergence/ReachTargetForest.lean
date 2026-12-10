import Complexity.NPComplete
import Convergence.ReachTargetForestDyn
import Convergence.StrongChar

/-!
# Target Reachability to a Given `k`-Stable Matching with Independent High-Degree Vertices
(3-SAT Reduction for Each Fixed `k ≥ 2`)

What is proved in Lean (this module and its imports):
For each integer `k ≥ 2` and each 3-CNF formula `φ : Roommates.Complexity.Formula`, this module
constructs a bipartite incomplete-list instance `(forestGraph φ hk, forestProfile φ hk)` on
`ForestV φ k` with:
- exact vertex count `(8 * k - 4) * φ.numVars + (18 * k - 18) * φ.clauses.length`
  (`12 * n + 18 * m` at `k = 2`, `card_ForestV_eq` and `card_ForestV_2_eq`),
- an explicit 2-coloring `forestColor φ : ForestV φ k → Bool` (`forestGraph_bipartite`),
- high-degree set `{v | 2 * k ≤ (forestGraph φ hk).degree v}`: only literal vertices
  `var (v, pol, false)` with at least one clause occurrence can have degree `≥ 2 * k`, and their
  degree `((litOccs φ v pol).length + 1) * k + 1` is not bounded as the formula grows; every
  color-`true` vertex has degree `≤ k + 1 < 2 * k` (`forestGraph_degree_lt_of_color_true`), so no
  two vertices of degree `≥ 2 * k` are neighbors (`forestGraph_high_indep`),
- an acyclic high-degree induced subgraph `(forestGraph φ hk).induce {v | 2 * k ≤ G.degree v}`
  (`forestGraph_high_isAcyclic`, with zero edges; note that `forestGraph φ hk` itself contains
  4-cycles and 6-cycles and is not a forest),
- an acceptable start matching `forestStart φ k` (`forestStart_isAcceptable`),
- an acceptable target matching `forestTarget φ k` (`forestTarget_isAcceptable`) that is `k`-stable
  for each formula `φ` and each `k ≥ 2` (`forestTarget_isKStable`),
- equivalence (`reach_target_forest_iff`, `reach_target_forest_2_iff`):
  `KReachable (forestGraph φ hk) (forestProfile φ hk).rank k (forestStart φ k) (forestTarget φ k)
    ↔ φ.Satisfiable`,
- strong `k`-convergence for every strict profile on `forestGraph φ hk`
  (`forestGraph_strongConverges`, proved from `forestGraph_high_isAcyclic` via
  `Convergence.StrongChar.strongConvBound_iff_highDeg_acyclic`).

Construction summary:
- Each variable `v` has four core vertices `(v, pol, false)` (color `false`) and `(v, pol, true)`
  (color `true`) for `pol ∈ {false, true}`, crossed in `forestStart` and parallel in `forestTarget`.
  Only `(v, pol, false)` carries clause-incidence edges; every `(v, pol, true)` has degree `k + 1`.
- Each clause `c` has six core vertices `clX c j` (color `true`) and `clY c j` (color `false`)
  for `j : Fin 3`, all of degree `k + 1 ≤ 2 * k - 1`. In `forestStart`, `clX c j` is matched to
  `clY c j`; in `forestTarget`, `clX c j` is matched to `clY c (next3 j)`.
- Every core vertex whose list needs spacing receives frozen 2-vertex pad pairs `(pA, pB)`
  attached only to that core vertex, with `pA` and `pB` mutually top-ranked and matched in both
  `forestStart` and `forestTarget`.

Relation to earlier work (`k = 1`) and what is added:
- The variable gadgets, single-sided clause-incidence edges ranked below the initial crossed edge,
  and lock-one-literal-then-visit-clauses dynamics follow the central construction of Hoefer and
  Wagner (WINE 2014, arXiv:1409.4304, Theorem 3 of Section 2.2, case 5, and Appendix A.5; also
  Hoefer, Vaz and Wagner, "Dynamics in matching and coalition formation games with structural
  constraints", Theorem 3, case 6), who state NP-completeness of given-target reachability for
  `k = 1` on bipartite graphs with strict incomplete lists (and, in the second text, for several
  correlated matching games with constraints in which each reachable state has a path of
  polynomial length: its Theorem 2 and Theorem 3, cases 1 to 4).
- What is added here: (1) adaptation to rank-gap `k`-blocking dynamics for each fixed `k ≥ 2`
  (model of Fanelli and Moscardelli, ECAI 2025, doi:10.3233/FAIA251234) using frozen 2-vertex pad
  pairs, and (2) replacement of Hoefer and Wagner's 4-cycle clause gadget for strict preferences
  by a 6-vertex 3-cycle clause gadget whose vertices all have degree `k + 1 < 2k`,
  making `{v | 2 * k ≤ G.degree v}` independent so every `k`-blocking sequence on the graph ends.

Complexity classification (NP-complete) uses facts not in Lean:
1. Deciding `Formula.Satisfiable` for 3-CNF formulas is NP-complete (Cook 1971; Karp 1972; not in
   Lean).
2. For each fixed (or unary) `k ≥ 2`, the instance `(forestGraph φ hk, forestProfile φ hk,
   forestStart φ k, forestTarget φ k)` is computable in polynomial time in `φ.numVars` and
   `φ.clauses.length` (size `(8 * k - 4) * n + (18 * k - 18) * m`; not in Lean).
3. Membership in NP (polynomial-time verification of a witness move sequence) is not in Lean as a
   statement on this problem; the public file `Convergence/AcyclicHighDegLength.lean` (not imported
   here) proves that whenever `{v | 2 * k ≤ G.degree v}` is acyclic, every `k`-blocking sequence
   has length at most `|V|^2`, bounding witness length polynomially on this graph class.

Scope, limits, and relation to public files:
- Covers reachability to one given `k`-stable matching `μ` from a given acceptable start `μ₀`
  (`KReachable G p.rank k μ₀ μ`), not reachability to some `k`-stable matching (which always holds
  here by `forestGraph_strongConverges`).
- Covers fixed (or unary) `k ≥ 2`; binary-encoded `k` and `k = 1` are not covered. No claim is
  made that `k ≥ 2` is harder than `k = 1` (for `k = 1`, bipartite given-target reachability is
  already NP-hard: Hoefer and Wagner, as above).
- Relation to public target-reachability files for `k ≥ 2`: `Convergence/ReachTargetBelow.lean`
  gives an explicit four-clause characterization when maximum degree is at most `2 * k - 1` (no
  high vertex); `Convergence/ReachTargetBip2k.lean` gives a 3-SAT reduction at bounded maximum
  degree `2 * k` (where high vertices form 4-cycles); `Convergence/ReachTargetBip.lean` gives a
  QBF reduction at maximum degree `2 * k + 1`. With this module, a polynomial test like the one of
  `Convergence/ReachTargetBelow.lean` exists for the class "no two high vertices are neighbors"
  (with unbounded high-vertex degree) only if P = NP (not in Lean). The same class with
  high-vertex degree bounded by `2 * k` is not treated here.
-/

namespace Roommates.Convergence.ReachTargetForest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.StrongChar
open Roommates.Complexity

/-- `forestGraph φ hk` lies inside the universally strongly `k`-convergent graph class of
`Convergence.StrongChar`. -/
theorem forestGraph_strongConverges (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∀ p : GraphProfile (forestGraph φ hk), StrongConverges (forestGraph φ hk) p.rank k :=
  (strongConvBound_iff_highDeg_acyclic (forestGraph φ hk) (by omega)).2
    (forestGraph_high_isAcyclic φ hk)

/-- Specialization of `card_ForestV_eq` to `k = 2`: exact vertex count `12 * n + 18 * m`. -/
theorem card_ForestV_2_eq (φ : Formula) :
    Fintype.card (ForestV φ 2) = 12 * φ.numVars + 18 * φ.clauses.length := by
  have h := card_ForestV_eq φ (k := 2) (by omega)
  omega

/-- Specialization of `reach_target_forest_iff` to `k = 2`. -/
theorem reach_target_forest_2_iff (φ : Formula) :
    KReachable (forestGraph φ (by omega : 2 ≤ 2)) (forestProfile φ (by omega : 2 ≤ 2)).rank 2
      (forestStart φ 2) (forestTarget φ 2) ↔ φ.Satisfiable :=
  reach_target_forest_iff φ (by omega)

/-- Existential summary for every fixed `k ≥ 2`: for every 3-CNF formula `φ`, there exist a finite
bipartite graph `G` with `(8 * k - 4) * φ.numVars + (18 * k - 18) * φ.clauses.length` vertices
whose high-degree vertices `{v | 2 * k ≤ G.degree v}` form an independent set (hence an acyclic
subgraph, so every profile on `G` strongly `k`-converges), a strict preference profile `p` on `G`,
an acceptable start matching `μ₀`, and an acceptable `k`-stable target matching `μ` such that `μ`
is reachable from `μ₀` via `k`-blocking pairs if and only if `φ.Satisfiable`. -/
theorem exists_bipartite_high_indep_reach_target_kStable_iff_3sat
    (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = (8 * k - 4) * φ.numVars + (18 * k - 18) * φ.clauses.length ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u v : V, G.Adj u v → 2 * k ≤ G.degree u → G.degree v < 2 * k) ∧
      (G.induce {v : V | 2 * k ≤ G.degree v}).IsAcyclic ∧
      (∀ q : GraphProfile G, StrongConverges G q.rank k) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank k μ ∧
      (KReachable G p.rank k μ₀ μ ↔ φ.Satisfiable) :=
  ⟨ForestV φ k, inferInstance, inferInstance, forestGraph φ hk, inferInstance,
    forestColor φ, forestProfile φ hk, forestStart φ k, forestTarget φ k,
    card_ForestV_eq φ hk, forestGraph_bipartite φ hk,
    fun u v hadj hu => Nat.lt_of_not_ge fun hv => forestGraph_high_indep φ hk u v hu hv hadj,
    forestGraph_high_isAcyclic φ hk, forestGraph_strongConverges φ hk,
    forestStart_isAcceptable φ hk, forestTarget_isAcceptable φ hk, forestTarget_isKStable φ hk,
    reach_target_forest_iff φ hk⟩

/-- Existential summary specialized to `k = 2` (bipartite, independent high-degree set `{deg ≥ 4}`,
`12 * n + 18 * m` vertices). -/
theorem exists_bipartite_high_indep_reach_target_2Stable_iff_3sat (φ : Formula) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = 12 * φ.numVars + 18 * φ.clauses.length ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u v : V, G.Adj u v → 4 ≤ G.degree u → G.degree v < 4) ∧
      (G.induce {v : V | 4 ≤ G.degree v}).IsAcyclic ∧
      (∀ q : GraphProfile G, StrongConverges G q.rank 2) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank 2 μ ∧
      (KReachable G p.rank 2 μ₀ μ ↔ φ.Satisfiable) := by
  have h := exists_bipartite_high_indep_reach_target_kStable_iff_3sat φ (k := 2) (by omega)
  rcases h with ⟨V, hF, hD, G, hR, col, p, μ₀, μ, hcard, hbip, hind, hacyc, hsc, ha0, hat, hst, hiff⟩
  exact ⟨V, hF, hD, G, hR, col, p, μ₀, μ, by omega, hbip, hind, hacyc, hsc, ha0, hat, hst, hiff⟩

end Roommates.Convergence.ReachTargetForest
