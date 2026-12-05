import Convergence.WeakProfileSum
import Convergence.WeakProfileDegNP
import Convergence.WeakProfileDegCoNP

/-!
# Bounded-Degree SAT-UNSAT Reduction for `WeakConverges` (`Δ ≤ 4k + 3`)

For every pair of 3-CNF formulas `φ ψ : Roommates.Complexity.Formula` and `hk1 : 1 ≤ k`,
this module takes the disjoint union `degDPGraph φ ψ hk1` and `degDPProfile φ ψ hk1`
(via `Convergence.WeakProfileSum.sumGraph` / `sumProfile`) of:
- the bounded-degree satisfiability profile `degNPProfile φ hk1` (`Δ ≤ 4k + 3`,
  `Convergence.WeakProfileDegNP`), and
- the bounded-degree unsatisfiability profile `degCoNPNormProfile ψ hk1` (`Δ ≤ 3k + 2`,
  `Convergence.WeakProfileDegCoNP`).

For every `φ ψ` and `hk1 : 1 ≤ k`:
- `Fintype.card (DegDPV φ ψ k) ≤ (4 * k - 1) * (20 * φ.numVars + 60 * φ.clauses.length + 70 * (ψ.clauses.length + 1) + 5)` (`card_DegDPV_le`).
- Every vertex `x : DegDPV φ ψ k` has degree at most `4 * k + 3` (`degDPGraph_degree_le`;
  at `k = 2`, at most `11` via `degDPGraph_k2_degree_le`).

For every `φ ψ` and `hk : 2 ≤ k` (writing `hk1 : 1 ≤ k := Nat.le_trans (by decide) hk`):
- `WeakConverges (degDPGraph φ ψ hk1) (degDPProfile φ ψ hk1).rank k ↔ φ.Satisfiable ∧ ¬ ψ.Satisfiable`
  (`weakConverges_degDP_iff`, and `weakConverges_degDP_k2_iff` at `k = 2` with `Δ ≤ 11`).
- `WeakConvergesFromEmpty (degDPGraph φ ψ hk1) (degDPProfile φ ψ hk1).rank k ↔ φ.Satisfiable`
  (`weakConvergesFromEmpty_degDP_iff`).
- `(∃ μ, IsKStable (degDPGraph φ ψ hk1) (degDPProfile φ ψ hk1).rank k μ) ↔ φ.Satisfiable`
  (`exists_isKStable_degDP_iff`).

**Complexity note (external facts outside Lean):** Lean has no built-in computational cost model.
DP-hardness of deciding `WeakConverges` on incomplete-list graphs of maximum degree `Δ ≤ 4k + 3`
for each fixed `k ≥ 2` (or unary `k`) follows by combining `weakConverges_degDP_iff` and
`degDPGraph_degree_le` with two standard facts outside Lean:
(1) SAT-UNSAT (`φ.Satisfiable ∧ ¬ ψ.Satisfiable`) is DP-complete (Papadimitriou-Yannakakis 1984),
(2) the explicit construction runs in polynomial time in `|φ| + |ψ|` for each fixed `k ≥ 2`
    (or unary `k`).

**Scope and caveats:**
- The reduction uses incomplete preference lists and gives no complexity upper bound for
  `WeakConverges`.
- It does not give a sharp degree threshold: `WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul`
  establishes `WeakConverges` unconditionally for all graphs with `Δ < 2k`, leaving
  `2k ≤ Δ ≤ 4k + 2` open for this DP-hardness direction (and `2k ≤ Δ ≤ 3k + 1` open for the
  coNP-hardness component alone).
-/
namespace Roommates.Convergence.WeakProfileDegDP

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileSum
open Roommates.Convergence.WeakProfileDegNP
open Roommates.Convergence.WeakProfileDegCoNP

/-! ## Section 1: Degree Bound for Disjoint Sum of Graphs -/

private theorem sumGraph_degree_le_of_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {B : ℕ}
    (h₁ : ∀ a : α, (G₁.neighborFinset a).card ≤ B)
    (h₂ : ∀ b : β, (G₂.neighborFinset b).card ≤ B)
    (x : α ⊕ β) :
    ((sumGraph G₁ G₂).neighborFinset x).card ≤ B := by
  classical
  cases x with
  | inl a =>
    have hsub : (sumGraph G₁ G₂).neighborFinset (Sum.inl a) ⊆
        (G₁.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl a' =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
        exact ⟨a', hy, rfl⟩
      | inr _ => exact False.elim hy
    calc ((sumGraph G₁ G₂).neighborFinset (Sum.inl a)).card
        ≤ ((G₁.neighborFinset a).map ⟨Sum.inl, Sum.inl_injective⟩).card := Finset.card_le_card hsub
      _ = (G₁.neighborFinset a).card := Finset.card_map _
      _ ≤ B := h₁ a
  | inr b =>
    have hsub : (sumGraph G₁ G₂).neighborFinset (Sum.inr b) ⊆
        (G₂.neighborFinset b).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | inl _ => exact False.elim hy
      | inr b' =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset]
        exact ⟨b', hy, rfl⟩
    calc ((sumGraph G₁ G₂).neighborFinset (Sum.inr b)).card
        ≤ ((G₂.neighborFinset b).map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hsub
      _ = (G₂.neighborFinset b).card := Finset.card_map _
      _ ≤ B := h₂ b

/-! ## Section 2: Bounded-Degree SAT-UNSAT Construction and Equivalences (`Δ ≤ 4k + 3`) -/

/-- Vertex set of the bounded-degree SAT-UNSAT disjoint-sum reduction:
`DegNPV φ k` (from `Convergence.WeakProfileDegNP`) disjoint union
`DegCoNPV (normDRFormula ψ) k` (from `Convergence.WeakProfileDegCoNP`). -/
abbrev DegDPV (φ ψ : Formula) (k : ℕ) : Type :=
  DegNPV φ k ⊕ DegCoNPV (normDRFormula ψ) k

/-- Acceptability graph of the bounded-degree SAT-UNSAT reduction (`k ≥ 1`). -/
abbrev degDPGraph (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (DegDPV φ ψ k) :=
  sumGraph (degNPGraph φ hk) (degCoNPNormGraph ψ hk)

/-- Strict preference profile of the bounded-degree SAT-UNSAT reduction (`k ≥ 1`). -/
abbrev degDPProfile (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (degDPGraph φ ψ hk) :=
  sumProfile (degNPProfile φ hk) (degCoNPNormProfile ψ hk)

/-- Explicit polynomial size upper bound on `DegDPV φ ψ k` for every `(φ, ψ)` and `k ≥ 1`. -/
theorem card_DegDPV_le (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegDPV φ ψ k) ≤
      (4 * k - 1) * (20 * φ.numVars + 60 * φ.clauses.length + 70 * (ψ.clauses.length + 1) + 5) := by
  rw [Fintype.card_sum, card_DegNPV_eq φ hk,
    card_DegCoNPV_eq (normDRFormula ψ) (normDRFormula_clauses_pos ψ) hk]
  have hvc : Fintype.card (VarV φ) + Fintype.card (ClauseV φ) =
      4 * φ.numVars + 12 * φ.clauses.length := by
    have hv := card_V_eq φ 1 le_rfl
    have hpad : Fintype.card (PadV 1) = 2 := by
      simp [PadV, Fintype.card_prod, Fintype.card_bool]
    simp only [V, Fintype.card_sum, hpad] at hv
    omega
  have hnorm : (normDRFormula ψ).clauses.length ≤ ψ.clauses.length + 1 :=
    normDRFormula_clauses_le ψ
  rw [hvc]
  have hinner :
      5 * (4 * φ.numVars + 12 * φ.clauses.length) +
        (70 * (normDRFormula ψ).clauses.length + 5) ≤
      20 * φ.numVars + 60 * φ.clauses.length + 70 * (ψ.clauses.length + 1) + 5 := by
    omega
  calc (4 * k - 1) * 5 * (4 * φ.numVars + 12 * φ.clauses.length) +
        (4 * k - 1) * (70 * (normDRFormula ψ).clauses.length + 5)
      = (4 * k - 1) * (5 * (4 * φ.numVars + 12 * φ.clauses.length) +
          (70 * (normDRFormula ψ).clauses.length + 5)) := by ring
    _ ≤ (4 * k - 1) * (20 * φ.numVars + 60 * φ.clauses.length + 70 * (ψ.clauses.length + 1) + 5) :=
        Nat.mul_le_mul_left _ hinner

/-- Uniform degree upper bound `Δ ≤ 4k + 3` for every vertex of `degDPGraph φ ψ hk`. -/
theorem degDPGraph_degree_le (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegDPV φ ψ k) :
    ((degDPGraph φ ψ hk).neighborFinset x).card ≤ 4 * k + 3 :=
  sumGraph_degree_le_of_le
    (fun a => degNPGraph_degree_le φ hk a)
    (fun b => le_trans (degCoNPNormGraph_degree_le ψ hk b) (by omega))
    x

/-- Concrete degree bound `Δ ≤ 11` at `k = 2` for `degDPGraph`. -/
theorem degDPGraph_k2_degree_le (φ ψ : Formula) (x : DegDPV φ ψ 2) :
    ((degDPGraph φ ψ (by decide : 1 ≤ 2)).neighborFinset x).card ≤ 11 :=
  degDPGraph_degree_le φ ψ (by decide : 1 ≤ 2) x

/-- Bounded-degree SAT-UNSAT equivalence for `WeakConverges` (all `k ≥ 2`, `Δ ≤ 4k + 3`):
the single strict incomplete-list profile `(degDPGraph φ ψ hk1, degDPProfile φ ψ hk1)` satisfies
`WeakConverges` if and only if `φ.Satisfiable ∧ ¬ ψ.Satisfiable`. Together with DP-completeness
of SAT-UNSAT and polynomial-time computability (outside Lean), this yields DP-hardness for each
fixed `k ≥ 2` on incomplete-list graphs with `Δ ≤ 4k + 3`. -/
theorem weakConverges_degDP_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degDPGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degDPProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [weakConverges_sum_iff, weakConverges_degNP_iff φ hk, weakConverges_degCoNP_iff ψ hk]

/-- Specialization of `weakConverges_degDP_iff` at `k = 2` (`Δ ≤ 11`). -/
theorem weakConverges_degDP_k2_iff (φ ψ : Formula) :
    WeakConverges (degDPGraph φ ψ (by decide : 1 ≤ 2))
      (degDPProfile φ ψ (by decide : 1 ≤ 2)).rank 2 ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable :=
  weakConverges_degDP_iff φ ψ (by decide : 2 ≤ 2)

/-- Empty-start weak `k`-convergence on `(degDPGraph φ ψ hk1, degDPProfile φ ψ hk1)` depends only
on `φ.Satisfiable`, whereas all-start `WeakConverges` tests `φ.Satisfiable ∧ ¬ ψ.Satisfiable`. -/
theorem weakConvergesFromEmpty_degDP_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (degDPGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degDPProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [weakConvergesFromEmpty_sum_iff, weakConvergesFromEmpty_degNP_iff φ hk,
    iff_true_intro (weakConvergesFromEmpty_degCoNP ψ hk1), and_true]

/-- Existence of a `k`-stable matching on `(degDPGraph φ ψ hk1, degDPProfile φ ψ hk1)` depends
only on `φ.Satisfiable`. -/
theorem exists_isKStable_degDP_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (DegDPV φ ψ k),
      IsKStable (degDPGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
        (degDPProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k μ) ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [exists_isKStable_sum_iff, exists_isKStable_degNP_iff φ hk,
    iff_true_intro (exists_isKStable_degCoNP ψ hk1), and_true]

/-- Summary existential theorem: for every `k ≥ 2` and pair of 3-CNF formulas `(φ, ψ)`, there is
a finite strict incomplete-list profile of maximum degree at most `4k + 3` and polynomial vertex
count that satisfies `WeakConverges` if and only if `φ.Satisfiable ∧ ¬ ψ.Satisfiable`. -/
theorem exists_bounded_degree_profile_weakConverges_iff_sat_and_not_sat
    (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤
        (4 * k - 1) * (20 * φ.numVars + 60 * φ.clauses.length + 70 * (ψ.clauses.length + 1) + 5) ∧
      (∀ v : V, (G.neighborFinset v).card ≤ 4 * k + 3) ∧
      (WeakConverges G p.rank k ↔ φ.Satisfiable ∧ ¬ ψ.Satisfiable) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact ⟨DegDPV φ ψ k, inferInstance, inferInstance,
    degDPGraph φ ψ hk1, inferInstance, degDPProfile φ ψ hk1,
    card_DegDPV_le φ ψ hk1, degDPGraph_degree_le φ ψ hk1,
    weakConverges_degDP_iff φ ψ hk⟩

end Roommates.Convergence.WeakProfileDegDP
