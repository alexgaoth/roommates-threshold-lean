import Convergence.K1TargetDeg3Sound
import Convergence.K1TargetDeg3Comp

/-!
# Target Reachability to a Given `1`-Stable Matching on Degree-at-Most-3 Bipartite Graphs

## Statement in words
For every 3-CNF Boolean formula `φ : Roommates.Complexity.Formula`, this module constructs a
finite bipartite graph `deg3Graph φ` on `Deg3V φ` of size `4 * φ.numVars + 12 * φ.clauses.length`
with explicit proper 2-coloring `deg3Color`, vertex degrees at most `3` on both sides
(`∀ v, (deg3Graph φ).degree v ≤ 3`, attaining `3` whenever `φ.clauses.length ≥ 1`), strict
incomplete preference profile `deg3Profile φ`, acceptable perfect start matching `deg3Start φ`,
and acceptable perfect `1`-stable target matching `deg3Target φ`, and proves that `deg3Target φ`
is reachable from `deg3Start φ` via ordinary (`k = 1`) blocking-pair moves if and only if
`φ.Satisfiable`.

## Context and earlier work
- Unbounded-degree bipartite `k = 1` target reachability NP-hardness with strict incomplete lists
  is known (stated there as NP-complete): Hoefer and Wagner ("Matching dynamics with
  constraints", `arXiv:1409.4304`, Theorem 3 of Section 2.2, case 5, and Appendix A.5) and
  Hoefer, Vaz, and Wagner ("Dynamics in matching and coalition formation games with structural
  constraints", Theorem 3, case 6). That reduction is proved again in
  `Convergence.K1CompleteTargetRed` (and extended to complete lists in
  `Convergence.K1CompleteTarget`). In that form of their instance a clause agent has degree `5`
  and the agent of a literal has degree `2` plus the number of clauses of the literal.
- This construction retains the variable 4-cycle (`dVar`) from Hoefer and Wagner (2014), replaces
  their degree-5 clause gadget with a 6-vertex cycle (`dCl`, degree `3` on L and `2` on R), and
  replaces direct literal-to-clause edges with a 2-vertex return-to-start splitter chain (`dSp`,
  degree `2` on L and at most `3` on R), keeping `G.degree v ≤ 3` for every vertex `v`.
- By `Convergence.K1ShortPath.kReachable_iff_no_locked_of_degL_le_two`, whenever one side of a
  bipartite graph has maximum degree at most `2` (the `(2, ∞)` regime), `k = 1` reachability to
  a given `1`-stable matching holds if and only if no locked subset exists, with a linear bound
  on shortest paths. So, if `P ≠ NP` and if that locked-set condition has a polynomial-time test
  (the test by a fixed point is in `Convergence.K1ShortPath`: `lockedCore`, with at most as many
  rounds as agents; its running time is not in Lean), a family of instances on which this
  question is NP-hard needs agents of degree at least `3` on both sides, as the instances of
  this file have.

## Proof summary
1. `Convergence.K1TargetDeg3Core`: defines `Deg3V φ`, `deg3Pref φ`, `deg3Graph φ`, `deg3Profile φ`,
   `deg3Start φ`, and `deg3Target φ`, and verifies bipartiteness (`deg3Graph_color_ne`), degree
   bound at most `3` (`deg3Graph_degree_le`), cardinality `4 * N + 12 * M` (`card_Deg3V_eq`),
   acceptability, and `1`-stability of `deg3Target φ` (`deg3Target_isKStable`).
2. `Convergence.K1TargetDeg3Sound`: proves `deg3_sound` (`KReachable → φ.Satisfiable`). Every
   variable 4-cycle can exit its start state only by permanently locking one polarity (`VarLockedOn`);
   once locked, that polarity's splitter chain stays frozen (`sp_frozen_of_varLocked`), and a clause
   whose three splitters stay frozen cannot leave its start state (`clause_frozen_of_all_sp_frozen`).
3. `Convergence.K1TargetDeg3Comp`: proves `deg3_complete` (`φ.Satisfiable → KReachable`) by
   processing variables one by one: initiate the false polarity, cascade down the true polarity's
   splitter chain, close the true polarity, and unwind the chain while unraveling each witnessed
   clause in three moves.

## Facts not in Lean
1. Deciding satisfiability of a 3-CNF formula (`φ.Satisfiable`) is NP-complete (Cook 1971,
   Karp 1972).
2. For every 3-CNF formula `φ`, the bipartite graph `deg3Graph φ`, preference profile
   `deg3Profile φ`, start matching `deg3Start φ`, and target matching `deg3Target φ` are
   computable in polynomial time in `φ.numVars + φ.clauses.length`.
3. For the comparison with `Convergence.K1ShortPath` above: `P ≠ NP`, and a polynomial running
   time of the test for "some locked set exists" when one side has maximum degree at most `2`
   (the test is in Lean: `lockedCore`; its running time is not).

## What this file does not give
- It does not prove membership in NP or PSPACE for `k = 1` target reachability at maximum
  degree `3`.
- It does not bound worst-case shortest-path lengths for arbitrary degree-at-most-3 bipartite
  instances, nor does Lean formalize a step-count bound for `deg3_complete` (by hand the
  constructed witness uses at most `2 * φ.numVars + 10 * φ.clauses.length` moves).
- It uses strict incomplete preference lists (`deg ≤ 3`); complete bipartite lists are handled
  separately in `Convergence.K1CompleteTarget`.
-/

namespace Roommates.Convergence.K1TargetDeg3

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-- Every vertex is matched in `deg3Start φ`. -/
theorem deg3Start_perfect (φ : Formula) (v : Deg3V φ) : (deg3Start φ).val v ≠ v := by
  rcases v with ⟨i, b, isR⟩ | ⟨⟨c, j⟩, isR⟩ | ⟨⟨c, j⟩, isR⟩ <;> cases isR <;>
    simp [deg3Start, deg3StartFun]

/-- Every vertex is matched in `deg3Target φ`. -/
theorem deg3Target_perfect (φ : Formula) (v : Deg3V φ) : (deg3Target φ).val v ≠ v := by
  rcases v with ⟨i, b, isR⟩ | ⟨⟨c, j⟩, isR⟩ | ⟨⟨c, j⟩, isR⟩ <;> cases isR <;>
    simp [deg3Target, deg3TargetFun]

/-- Main equivalence: `deg3Target φ` is `1`-reachable from `deg3Start φ` iff `φ` is satisfiable. -/
theorem deg3_reach_iff (φ : Formula) :
    KReachable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Start φ) (deg3Target φ) ↔
      φ.Satisfiable :=
  ⟨deg3_sound φ, deg3_complete φ⟩

/-- Packaged linear-size degree-at-most-3 bipartite `k = 1` target-reachability reduction
from 3-SAT, with explicit proper 2-coloring, perfect acceptable start, and perfect `1`-stable
target matching. -/
theorem exists_bipartite_deg3_k1_reach_target_iff_3sat (φ : Formula) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = 4 * φ.numVars + 12 * φ.clauses.length ∧
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ v, G.degree v ≤ 3) ∧
      IsAcceptable G μ₀ ∧
      (∀ v, μ₀.val v ≠ v) ∧
      IsAcceptable G μ ∧
      (∀ v, μ.val v ≠ v) ∧
      IsKStable G p.rank 1 μ ∧
      (KReachable G p.rank 1 μ₀ μ ↔ φ.Satisfiable) :=
  ⟨Deg3V φ, inferInstance, inferInstance, deg3Graph φ, inferInstance,
    deg3Color, deg3Profile φ, deg3Start φ, deg3Target φ,
    card_Deg3V_eq φ, fun _ _ h => deg3Graph_color_ne φ h, deg3Graph_degree_le φ,
    deg3Start_isAcceptable φ, deg3Start_perfect φ,
    deg3Target_isAcceptable φ, deg3Target_perfect φ,
    deg3Target_isKStable φ, deg3_reach_iff φ⟩

end Roommates.Convergence.K1TargetDeg3
