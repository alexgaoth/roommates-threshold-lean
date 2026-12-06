import Convergence.Defs
import Convergence.BipartiteWeak
import Convergence.WeakProfileDegNP
import Convergence.WeakProfileDegCoNP
import Convergence.WeakProfileEachDeg
import Convergence.WeakProfileSum
import Complexity.DegreeRestrictions

/-
# Degree-3k Reductions for WeakConverges from Every Acceptable Start (k >= 2)

For every 3-CNF formula `φ : Roommates.Complexity.Formula` and every `k ≥ 2` (with
`hk : 2 ≤ k` and `hk1 : 1 ≤ k := Nat.le_of_succ_le hk`), this module constructs a
strict-preference profile `deg3kNPNormProfile φ hk1` on an incomplete-list graph
`deg3kNPNormGraph φ hk1` of maximum degree at most `3 * k` (`≤ 6` at `k = 2`) such that:
- `deg3kNPNormGraph_degree_le`: every vertex has degree `≤ 3 * k` (`≤ 6` at `k = 2` via
  `deg3kNPNormGraph_k2_degree_le`),
- `card_Deg3kNPNormV_eq`: exact vertex count linear in `|(normDRFormula φ).clauses|`
  for each fixed `k`,
- `weakConverges_deg3kNPNorm_iff`: `WeakConverges ↔ φ.Satisfiable`,
- `weakConvergesFromEmpty_deg3kNPNorm_iff`: `WeakConvergesFromEmpty ↔ φ.Satisfiable`,
- `exists_isKStable_deg3kNPNorm_iff`: `(∃ μ, IsKStable … μ) ↔ φ.Satisfiable`.

By direct inspection of `deg3kPref`, only `NonPad3k.trig 0` has degree `3 * k`, every other
non-pad vertex has degree `≤ 2 * k + 1`, and every pad vertex has degree `≤ 2 * k` (these
finer per-vertex bounds are not separately formalized as Lean theorems).

Combining `deg3kNPNormProfile φ hk1` (`Δ ≤ 3 * k`) with `WeakProfileEachDeg.deg2kEachNormProfile ψ hk1`
(`Δ ≤ 2 * k ≤ 3 * k`) via `WeakProfileSum` yields a DP reduction at the same degree `3 * k`:
- `weakConverges_deg3kDP_iff`: `WeakConverges ↔ φ.Satisfiable ∧ ¬ ψ.Satisfiable`,
- `deg3kDPGraph_degree_le`: every vertex has degree `≤ 3 * k` (`≤ 6` at `k = 2`).

Scope and external facts (outside Lean):
- Incomplete strict preference lists only (not complete graphs `⊤`).
- No complexity upper bound better than PSPACE is proved for deciding `WeakConverges`.
- NP-hardness / DP-hardness for each fixed `k ≥ 2` (or unary `k`) follow externally from
  NP-completeness of 3-SAT, DP-completeness of SAT-UNSAT (Papadimitriou and Yannakakis 1984),
  and polynomial-time computability of the explicit preference lists.
- At `k = 1` on general incomplete-list graphs, deciding `WeakConverges` is in P (equivalent to
  existence of a stable matching by Diamantoudi, Miyagawa, and Xue 2004, Theorem 1, decidable
  in polynomial time by Irving 1985 / Gusfield and Irving 1989 §4.5.2); this file addresses `k ≥ 2`.
- Open: whether `WeakConverges ↔ φ.Satisfiable` or DP-hardness holds at maximum degree
  `2 * k .. 3 * k - 1` for `k ≥ 2`, and the exact complexity class of `WeakConverges` at
  maximum degree `3 * k` for `k ≥ 2` (between DP and PSPACE).
-/

namespace Roommates.Convergence.WeakProfileDeg3kNP

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDegNP
open Roommates.Convergence.WeakProfileDegCoNP
open Roommates.Convergence.WeakProfileEachDeg
open Roommates.Convergence.WeakProfileSum

/- ## Section 1: Vertex Types, Reset-Chain Indexing, and Exact Cardinality -/

private theorem finToOcc_occToFin_3k (ψ : DRFormula) (y : DROcc ψ) :
    finToOcc ψ (occToFin ψ y) = y := by
  apply Prod.ext
  · apply Fin.ext; dsimp [finToOcc, occToFin]; omega
  · apply Fin.ext; dsimp [finToOcc, occToFin]; omega

private theorem occToFin_finToOcc_3k (ψ : DRFormula) (i : Fin (3 * ψ.clauses.length)) :
    occToFin ψ (finToOcc ψ i) = i := by
  ext; simp [occToFin, finToOcc]; omega

private theorem finToCl_clToFin_3k (ψ : DRFormula) (c : DRClauseId ψ) :
    finToCl ψ (clToFin ψ c) = c := by
  rcases c with c | y
  · simp [finToCl, clToFin, c.isLt]
  · have hge : ¬ (ψ.clauses.length + (occToFin ψ y).val < ψ.clauses.length) := by omega
    simp only [finToCl, clToFin, dif_neg hge]
    have hsub : (⟨ψ.clauses.length + (occToFin ψ y).val - ψ.clauses.length,
        by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hsub, finToOcc_occToFin_3k]

private theorem clToFin_finToCl_3k (ψ : DRFormula) (i : Fin (numCl ψ)) :
    clToFin ψ (finToCl ψ i) = i := by
  unfold finToCl
  split_ifs with h
  · ext; simp [clToFin]
  · ext; simp [clToFin, occToFin_finToOcc_3k]; omega

/-- Number of reset targets along the degree-`(2k+1)` chain: `28 * m - 1`. -/
abbrev numTargets (ψ : DRFormula) : ℕ := 28 * ψ.clauses.length - 1

/-- Cleanable target vertices of the bipartite circuit, ordered with `tout last` at the end. -/
inductive Target3k (ψ : DRFormula) : Type where
  | b0 (y : DROcc ψ)
  | b1 (y : DROcc ψ)
  | b2 (y : DROcc ψ)
  | p1 (y : DROcc ψ)
  | p2 (y : DROcc ψ)
  | mA (cl : DRClauseId ψ)
  | mB (c : Fin ψ.clauses.length)
  | e (cl : DRClauseId ψ)
  | tout (t : Fin (numGates ψ))
  deriving DecidableEq

/-- Explicit index of a target vertex in `Fin (numTargets ψ)`, placing `tout last` at index `numTargets ψ - 1`. -/
def targetToFin (ψ : DRFormula) : Target3k ψ → Fin (numTargets ψ)
  | .b0 y => ⟨5 * (occToFin ψ y).val, by have := (occToFin ψ y).isLt; dsimp [numTargets]; omega⟩
  | .b1 y => ⟨5 * (occToFin ψ y).val + 1, by have := (occToFin ψ y).isLt; dsimp [numTargets]; omega⟩
  | .b2 y => ⟨5 * (occToFin ψ y).val + 2, by have := (occToFin ψ y).isLt; dsimp [numTargets]; omega⟩
  | .p1 y => ⟨5 * (occToFin ψ y).val + 3, by have := (occToFin ψ y).isLt; dsimp [numTargets]; omega⟩
  | .p2 y => ⟨5 * (occToFin ψ y).val + 4, by have := (occToFin ψ y).isLt; dsimp [numTargets]; omega⟩
  | .mA cl => ⟨15 * ψ.clauses.length + (clToFin ψ cl).val, by
      have := (clToFin ψ cl).isLt; dsimp [numTargets, numCl] at this ⊢; omega⟩
  | .mB c => ⟨19 * ψ.clauses.length + c.val, by dsimp [numTargets]; omega⟩
  | .e cl => ⟨20 * ψ.clauses.length + (clToFin ψ cl).val, by
      have := (clToFin ψ cl).isLt; dsimp [numTargets, numCl] at this ⊢; omega⟩
  | .tout t => ⟨24 * ψ.clauses.length + t.val, by
      have := t.isLt; dsimp [numTargets, numGates, numCl] at this ⊢; omega⟩

/-- Inverse of `targetToFin`. -/
def finToTarget (ψ : DRFormula) (i : Fin (numTargets ψ)) : Target3k ψ :=
  let m := ψ.clauses.length
  if h1 : i.val < 15 * m then
    let y := finToOcc ψ ⟨i.val / 5, by omega⟩
    match i.val % 5 with
    | 0 => .b0 y
    | 1 => .b1 y
    | 2 => .b2 y
    | 3 => .p1 y
    | _ => .p2 y
  else if h2 : i.val < 19 * m then
    .mA (finToCl ψ ⟨i.val - 15 * m, by dsimp [numCl]; omega⟩)
  else if h3 : i.val < 20 * m then
    .mB ⟨i.val - 19 * m, by omega⟩
  else if h4 : i.val < 24 * m then
    .e (finToCl ψ ⟨i.val - 20 * m, by dsimp [numCl]; omega⟩)
  else
    .tout ⟨i.val - 24 * m, by have := i.isLt; dsimp [numTargets, numGates, numCl] at this ⊢; omega⟩

theorem finToTarget_targetToFin (ψ : DRFormula) (u : Target3k ψ) :
    finToTarget ψ (targetToFin ψ u) = u := by
  cases u with
  | b0 y =>
    simp only [targetToFin, finToTarget, dif_pos (show 5 * (occToFin ψ y).val < 15 * ψ.clauses.length by have := (occToFin ψ y).isLt; omega)]
    have hm0 : (5 * (occToFin ψ y).val) % 5 = 0 := by omega
    simp only [hm0]; congr 1
    have hf : (⟨5 * (occToFin ψ y).val / 5, by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToOcc_occToFin_3k]
  | b1 y =>
    simp only [targetToFin, finToTarget, dif_pos (show 5 * (occToFin ψ y).val + 1 < 15 * ψ.clauses.length by have := (occToFin ψ y).isLt; omega)]
    have hm1 : (5 * (occToFin ψ y).val + 1) % 5 = 1 := by omega
    simp only [hm1]; congr 1
    have hf : (⟨(5 * (occToFin ψ y).val + 1) / 5, by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToOcc_occToFin_3k]
  | b2 y =>
    simp only [targetToFin, finToTarget, dif_pos (show 5 * (occToFin ψ y).val + 2 < 15 * ψ.clauses.length by have := (occToFin ψ y).isLt; omega)]
    have hm2 : (5 * (occToFin ψ y).val + 2) % 5 = 2 := by omega
    simp only [hm2]; congr 1
    have hf : (⟨(5 * (occToFin ψ y).val + 2) / 5, by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToOcc_occToFin_3k]
  | p1 y =>
    simp only [targetToFin, finToTarget, dif_pos (show 5 * (occToFin ψ y).val + 3 < 15 * ψ.clauses.length by have := (occToFin ψ y).isLt; omega)]
    have hm3 : (5 * (occToFin ψ y).val + 3) % 5 = 3 := by omega
    simp only [hm3]; congr 1
    have hf : (⟨(5 * (occToFin ψ y).val + 3) / 5, by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToOcc_occToFin_3k]
  | p2 y =>
    simp only [targetToFin, finToTarget, dif_pos (show 5 * (occToFin ψ y).val + 4 < 15 * ψ.clauses.length by have := (occToFin ψ y).isLt; omega)]
    have hm4 : (5 * (occToFin ψ y).val + 4) % 5 = 4 := by omega
    simp only [hm4]; congr 1
    have hf : (⟨(5 * (occToFin ψ y).val + 4) / 5, by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToOcc_occToFin_3k]
  | mA cl =>
    have hc := (clToFin ψ cl).isLt; dsimp [numCl] at hc
    simp only [finToTarget, targetToFin, dif_neg (show ¬ (15 * ψ.clauses.length + (clToFin ψ cl).val < 15 * ψ.clauses.length) by omega),
      dif_pos (show 15 * ψ.clauses.length + (clToFin ψ cl).val < 19 * ψ.clauses.length by omega)]
    congr 1
    have hf : (⟨15 * ψ.clauses.length + (clToFin ψ cl).val - 15 * ψ.clauses.length, by dsimp [numCl]; omega⟩ : Fin (numCl ψ)) = clToFin ψ cl := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToCl_clToFin_3k]
  | mB c =>
    have hc := c.isLt
    simp only [finToTarget, targetToFin,
      dif_neg (show ¬ (19 * ψ.clauses.length + c.val < 15 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (19 * ψ.clauses.length + c.val < 19 * ψ.clauses.length) by omega),
      dif_pos (show 19 * ψ.clauses.length + c.val < 20 * ψ.clauses.length by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  | e cl =>
    have hc := (clToFin ψ cl).isLt; dsimp [numCl] at hc
    simp only [finToTarget, targetToFin,
      dif_neg (show ¬ (20 * ψ.clauses.length + (clToFin ψ cl).val < 15 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (20 * ψ.clauses.length + (clToFin ψ cl).val < 19 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (20 * ψ.clauses.length + (clToFin ψ cl).val < 20 * ψ.clauses.length) by omega),
      dif_pos (show 20 * ψ.clauses.length + (clToFin ψ cl).val < 24 * ψ.clauses.length by omega)]
    congr 1
    have hf : (⟨20 * ψ.clauses.length + (clToFin ψ cl).val - 20 * ψ.clauses.length, by dsimp [numCl]; omega⟩ : Fin (numCl ψ)) = clToFin ψ cl := by
      apply Fin.ext; dsimp only; omega
    rw [hf, finToCl_clToFin_3k]
  | tout t =>
    simp only [finToTarget, targetToFin,
      dif_neg (show ¬ (24 * ψ.clauses.length + t.val < 15 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (24 * ψ.clauses.length + t.val < 19 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (24 * ψ.clauses.length + t.val < 20 * ψ.clauses.length) by omega),
      dif_neg (show ¬ (24 * ψ.clauses.length + t.val < 24 * ψ.clauses.length) by omega)]
    congr 1; apply Fin.ext; dsimp only; omega

theorem targetToFin_finToTarget (ψ : DRFormula) (i : Fin (numTargets ψ)) :
    targetToFin ψ (finToTarget ψ i) = i := by
  unfold finToTarget; dsimp only
  split_ifs with h1 h2 h3 h4
  · have hmod : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
    rcases hmod with hm | hm | hm | hm | hm <;>
      (simp only [hm]; apply Fin.ext; simp [targetToFin, occToFin_finToOcc_3k]; omega)
  · apply Fin.ext; simp [targetToFin, clToFin_finToCl_3k]; omega
  · apply Fin.ext; simp [targetToFin]; omega
  · apply Fin.ext; simp [targetToFin, clToFin_finToCl_3k]; omega
  · apply Fin.ext; simp [targetToFin]; omega

/-- Equivalence `Target3k ψ ≃ Fin (numTargets ψ)`. -/
def targetEquiv (ψ : DRFormula) : Target3k ψ ≃ Fin (numTargets ψ) where
  toFun := targetToFin ψ
  invFun := finToTarget ψ
  left_inv := finToTarget_targetToFin ψ
  right_inv := targetToFin_finToTarget ψ

/-- Non-pad vertices of the degree-`3k` construction on a nonempty `DRFormula`. -/
inductive NonPad3k (ψ : DRFormula) : Type where
  | a0 (y : DROcc ψ)
  | b0 (y : DROcc ψ)
  | a1 (y : DROcc ψ)
  | b1 (y : DROcc ψ)
  | a2 (y : DROcc ψ)
  | b2 (y : DROcc ψ)
  | c2 (y : DROcc ψ)
  | p1 (y : DROcc ψ)
  | q1 (y : DROcc ψ)
  | p2 (y : DROcc ψ)
  | q2 (y : DROcc ψ)
  | s0 (cl : DRClauseId ψ)
  | s1 (cl : DRClauseId ψ)
  | mA (cl : DRClauseId ψ)
  | gA (cl : DRClauseId ψ)
  | sA (c : Fin ψ.clauses.length)
  | s2 (c : Fin ψ.clauses.length)
  | mB (c : Fin ψ.clauses.length)
  | gB (c : Fin ψ.clauses.length)
  | e (cl : DRClauseId ψ)
  | tg (t : Fin (numGates ψ))
  | tout (t : Fin (numGates ψ))
  | inv
  | cyc (i : Fin 3)
  | trig (i : Fin 4)
  | cy (j : Fin (numTargets ψ))
  | cx (j : Fin (numTargets ψ))
  deriving DecidableEq

/-- Embed a `Target3k` into `NonPad3k`. -/
def targetToNonPad {ψ : DRFormula} : Target3k ψ → NonPad3k ψ
  | .b0 y => .b0 y
  | .b1 y => .b1 y
  | .b2 y => .b2 y
  | .p1 y => .p1 y
  | .p2 y => .p2 y
  | .mA cl => .mA cl
  | .mB c => .mB c
  | .e cl => .e cl
  | .tout t => .tout t

theorem targetToNonPad_injective {ψ : DRFormula} :
    Function.Injective (@targetToNonPad ψ) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Explicit equivalence witnessing `Fintype (NonPad3k ψ)` and its exact cardinality. -/
def nonPad3kEquiv (ψ : DRFormula) :
    NonPad3k ψ ≃
      ((DROcc ψ × Fin 11) ⊕ (DRClauseId ψ × Fin 5)) ⊕
      (((Fin ψ.clauses.length × Fin 4) ⊕ (Fin (numGates ψ) × Bool)) ⊕
       ((Fin 8) ⊕ (Fin (numTargets ψ) × Bool))) where
  toFun
    | .a0 y => .inl (.inl (y, 0))
    | .b0 y => .inl (.inl (y, 1))
    | .a1 y => .inl (.inl (y, 2))
    | .b1 y => .inl (.inl (y, 3))
    | .a2 y => .inl (.inl (y, 4))
    | .b2 y => .inl (.inl (y, 5))
    | .c2 y => .inl (.inl (y, 6))
    | .p1 y => .inl (.inl (y, 7))
    | .q1 y => .inl (.inl (y, 8))
    | .p2 y => .inl (.inl (y, 9))
    | .q2 y => .inl (.inl (y, 10))
    | .s0 cl => .inl (.inr (cl, 0))
    | .s1 cl => .inl (.inr (cl, 1))
    | .mA cl => .inl (.inr (cl, 2))
    | .gA cl => .inl (.inr (cl, 3))
    | .e cl => .inl (.inr (cl, 4))
    | .sA c => .inr (.inl (.inl (c, 0)))
    | .s2 c => .inr (.inl (.inl (c, 1)))
    | .mB c => .inr (.inl (.inl (c, 2)))
    | .gB c => .inr (.inl (.inl (c, 3)))
    | .tg t => .inr (.inl (.inr (t, false)))
    | .tout t => .inr (.inl (.inr (t, true)))
    | .inv => .inr (.inr (.inl 0))
    | .cyc i => .inr (.inr (.inl ⟨1 + i.val, by omega⟩))
    | .trig i => .inr (.inr (.inl ⟨4 + i.val, by omega⟩))
    | .cy j => .inr (.inr (.inr (j, false)))
    | .cx j => .inr (.inr (.inr (j, true)))
  invFun
    | .inl (.inl (y, ⟨0, _⟩)) => .a0 y
    | .inl (.inl (y, ⟨1, _⟩)) => .b0 y
    | .inl (.inl (y, ⟨2, _⟩)) => .a1 y
    | .inl (.inl (y, ⟨3, _⟩)) => .b1 y
    | .inl (.inl (y, ⟨4, _⟩)) => .a2 y
    | .inl (.inl (y, ⟨5, _⟩)) => .b2 y
    | .inl (.inl (y, ⟨6, _⟩)) => .c2 y
    | .inl (.inl (y, ⟨7, _⟩)) => .p1 y
    | .inl (.inl (y, ⟨8, _⟩)) => .q1 y
    | .inl (.inl (y, ⟨9, _⟩)) => .p2 y
    | .inl (.inl (y, ⟨10, _⟩)) => .q2 y
    | .inl (.inr (cl, ⟨0, _⟩)) => .s0 cl
    | .inl (.inr (cl, ⟨1, _⟩)) => .s1 cl
    | .inl (.inr (cl, ⟨2, _⟩)) => .mA cl
    | .inl (.inr (cl, ⟨3, _⟩)) => .gA cl
    | .inl (.inr (cl, ⟨4, _⟩)) => .e cl
    | .inr (.inl (.inl (c, ⟨0, _⟩))) => .sA c
    | .inr (.inl (.inl (c, ⟨1, _⟩))) => .s2 c
    | .inr (.inl (.inl (c, ⟨2, _⟩))) => .mB c
    | .inr (.inl (.inl (c, ⟨3, _⟩))) => .gB c
    | .inr (.inl (.inr (t, false))) => .tg t
    | .inr (.inl (.inr (t, true))) => .tout t
    | .inr (.inr (.inl ⟨0, _⟩)) => .inv
    | .inr (.inr (.inl ⟨1, _⟩)) => .cyc 0
    | .inr (.inr (.inl ⟨2, _⟩)) => .cyc 1
    | .inr (.inr (.inl ⟨3, _⟩)) => .cyc 2
    | .inr (.inr (.inl ⟨4, _⟩)) => .trig 0
    | .inr (.inr (.inl ⟨5, _⟩)) => .trig 1
    | .inr (.inr (.inl ⟨6, _⟩)) => .trig 2
    | .inr (.inr (.inl ⟨7, _⟩)) => .trig 3
    | .inr (.inr (.inr (j, false))) => .cy j
    | .inr (.inr (.inr (j, true))) => .cx j
  left_inv u := by
    cases u with
    | cyc i => fin_cases i <;> rfl
    | trig i => fin_cases i <;> rfl
    | _ => rfl
  right_inv u := by
    rcases u with ((⟨y, q⟩ | ⟨cl, q⟩) | ((⟨c, q⟩ | ⟨t, b⟩) | (q | ⟨j, b⟩)))
    · fin_cases q <;> rfl
    · fin_cases q <;> rfl
    · fin_cases q <;> rfl
    · cases b <;> rfl
    · fin_cases q <;> rfl
    · cases b <;> rfl

instance instFintypeNonPad3k (ψ : DRFormula) : Fintype (NonPad3k ψ) :=
  Fintype.ofEquiv _ (nonPad3kEquiv ψ).symm

theorem card_NonPad3k_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) :
    Fintype.card (NonPad3k ψ) = 121 * ψ.clauses.length + 4 := by
  rw [Fintype.card_congr (nonPad3kEquiv ψ)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    numGates, numCl, numTargets]
  omega

/-- Owners of private `K_{2k-1, 2k-1}` pad pools: one per `NonPad3k` plus one extra pool for `trig 0`. -/
abbrev PadOwner3k (ψ : DRFormula) : Type := Option (NonPad3k ψ)

/-- Host non-pad vertex of a pad pool owner (`none` is the extra spacer pool of `trig 0`). -/
def ownerHost {ψ : DRFormula} : PadOwner3k ψ → NonPad3k ψ
  | some u => u
  | none => .trig 0

/-- Full vertex set of the degree-`3k` construction. -/
abbrev Deg3kV (ψ : DRFormula) (k : ℕ) := NonPad3k ψ ⊕ (PadOwner3k ψ × LocalPad k)

theorem card_Deg3kV_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg3kV ψ k) = (4 * k - 1) * (121 * ψ.clauses.length + 4) + (4 * k - 2) := by
  simp only [Deg3kV, PadOwner3k, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_fin, Fintype.card_bool, card_NonPad3k_eq ψ hm]
  have h1 : 4 * k - 2 = (2 * k - 1) * 2 := by omega
  have h2 : 4 * k - 1 = 1 + (2 * k - 1) * 2 := by omega
  rw [h1, h2]; ring


/- ## Section 2: Preference Lists, Graph, Profile, and Degree Bound (`≤ 3 * k`) -/

abbrev mkN3 {ψ : DRFormula} {k : ℕ} (u : NonPad3k ψ) : Deg3kV ψ k := Sum.inl u
abbrev mkP3 {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) (p : LocalPad k) : Deg3kV ψ k :=
  Sum.inr (o, p)

def priv3 {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) (ls : List (LocalPad k)) :
    List (Deg3kV ψ k) :=
  ls.map (mkP3 o)

private theorem length_priv3 {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) (ls : List (LocalPad k)) :
    (priv3 o ls).length = ls.length := by simp [priv3]

private theorem mkP3_inj {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) :
    Function.Injective (@mkP3 ψ k o) := by
  intro p q h; exact (Prod.mk.inj (Sum.inr.inj h)).2

private theorem mem_priv3_iff {ψ : DRFormula} {k : ℕ} {o : PadOwner3k ψ}
    {ls : List (LocalPad k)} {x : Deg3kV ψ k} :
    x ∈ priv3 o ls ↔ ∃ p ∈ ls, mkP3 o p = x := by
  simp [priv3]

private theorem nodup_q1_q2_3k (k : ℕ) : (q1Idx k ++ q2Idx k).Nodup := by
  have h1 : q1Idx k ++ q2Idx k = (sideFalse k).take (k - 1 + (k - 1)) := by
    unfold q1Idx q2Idx
    have hsplit := List.take_append_drop (k - 1) ((sideFalse k).take (k - 1 + (k - 1)))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hsplit
    have hsub : k - 1 + (k - 1) - (k - 1) = k - 1 := by omega
    rwa [hsub] at hsplit
  rw [h1]; exact (nodup_sideFalse k).take

private theorem nodup_q1_3k (k : ℕ) : (q1Idx k).Nodup := (nodup_sideFalse k).take
private theorem nodup_q1s_3k (k : ℕ) : (q1sIdx k).Nodup := (nodup_sideFalse k).take
private theorem nodup_q2_3k (k : ℕ) : (q2Idx k).Nodup := (nodup_sideFalse k).drop.take

private theorem disj_q1_q2_3k (k : ℕ) : List.Disjoint (q1Idx k) (q2Idx k) := fun a ha hb =>
  (List.nodup_append.mp (nodup_q1_q2_3k k)).2.2 a ha a hb rfl

private theorem disj_q1s_q2_3k (k : ℕ) : List.Disjoint (q1sIdx k) (q2Idx k) := by
  intro a ha hb
  have hsub : q1sIdx k = (q1Idx k).take (k - 2) := by
    unfold q1sIdx q1Idx; rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hsub] at ha
  exact disj_q1_q2_3k k (List.mem_of_mem_take ha) hb

/-- Pad indices on side `false` attached to each pad pool owner. -/
def padBlocks3k {ψ : DRFormula} (k : ℕ) : PadOwner3k ψ → List (LocalPad k)
  | none => q1Idx k
  | some (.c2 _) => q1Idx k
  | some (.a1 _) => q1sIdx k ++ q2Idx k
  | some (.a2 _) => q1sIdx k ++ q2Idx k
  | some (.cyc ⟨0, _⟩) => q1sIdx k ++ q2Idx k
  | some _ => q1Idx k ++ q2Idx k

/-- Slot vertex `s0 / s1 / s2` corresponding to an active slot. -/
def slotVert3k {ψ : DRFormula} : ActiveSlot ψ → NonPad3k ψ
  | Sum.inl (c, ⟨0, _⟩) => .s0 (Sum.inl c)
  | Sum.inl (c, ⟨1, _⟩) => .s1 (Sum.inl c)
  | Sum.inl (c, ⟨2, _⟩) => .s2 c
  | Sum.inr (y, ⟨0, _⟩) => .s0 (Sum.inr y)
  | Sum.inr (y, ⟨1, _⟩) => .s1 (Sum.inr y)

/-- Port vertex (`a0`, `q1`, or `q2`) feeding slot `0` of clause `cl`. -/
def port3k0 (ψ : DRFormula) : DRClauseId ψ → NonPad3k ψ
  | Sum.inl c => .q1 (c, ⟨0, by decide⟩)
  | Sum.inr y => if Roommates.Complexity.DegreeRestrictions.signOf ψ y then .a0 y else .q2 y

/-- Port vertex (`a0`, `q1`, or `q2`) feeding slot `1` of clause `cl`. -/
def port3k1 (ψ : DRFormula) : DRClauseId ψ → NonPad3k ψ
  | Sum.inl c => .q1 (c, ⟨1, by decide⟩)
  | Sum.inr y =>
      let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      if Roommates.Complexity.DegreeRestrictions.signOf ψ ny then .q2 ny else .a0 ny

/-- Port vertex `q1` feeding slot `2` of 3-clause `c`. -/
def port3k2 (ψ : DRFormula) (c : Fin ψ.clauses.length) : NonPad3k ψ :=
  .q1 (c, ⟨2, by decide⟩)

def chainOut3k (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (t : Fin (numGates ψ)) : NonPad3k ψ :=
  if t.val = 0 then
    .e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)
  else
    .tout ⟨t.val - 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩

def parentE3k (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (cl : DRClauseId ψ) : NonPad3k ψ :=
  let i := (clToFin ψ cl).val
  if i = 0 then
    .tg ⟨0, by dsimp [numGates, numCl]; omega⟩
  else
    .tg ⟨i - 1, by have := (clToFin ψ cl).isLt; dsimp [numGates, numCl] at this ⊢; omega⟩

def gOut3k {ψ : DRFormula} : DRClauseId ψ → NonPad3k ψ
  | Sum.inl c => .gB c
  | Sum.inr y => .gA (Sum.inr y)

def toutLast3k (ψ : DRFormula) (hm : 0 < ψ.clauses.length) : NonPad3k ψ :=
  .tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩

def tgLast3k (ψ : DRFormula) (hm : 0 < ψ.clauses.length) : NonPad3k ψ :=
  .tg ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩

/-- Chain unit `cx j` assigned to reset target `t`. -/
def clnOf {ψ : DRFormula} (t : Target3k ψ) : NonPad3k ψ := .cx (targetToFin ψ t)

/-- Explicit strict preference list of every vertex in `Deg3kV ψ k`. -/
def deg3kPref (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (k : ℕ) (hk : 1 ≤ k) :
    Deg3kV ψ k → List (Deg3kV ψ k)
  | Sum.inr (o, p) =>
      (padNeigh k hk p).map (mkP3 o) ++
      if p ∈ padBlocks3k k o then [mkN3 (ownerHost o)] else []
  | Sum.inl u =>
      match u with
      | .a0 y =>
          [mkN3 (.b0 y)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (slotVert3k (negActSlot ψ y))] ++ priv3 (some u) (q2Idx k)
      | .b0 y =>
          [mkN3 (clnOf (.b0 y))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.a0 y), mkN3 (.a1 y)] ++ priv3 (some u) (q2Idx k)
      | .a1 y =>
          [mkN3 (.b1 y), mkN3 (.p1 y)] ++ priv3 (some u) (q1sIdx k) ++
          [mkN3 (.b0 y)] ++ priv3 (some u) (q2Idx k)
      | .b1 y =>
          [mkN3 (clnOf (.b1 y))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.a1 y), mkN3 (.a2 y)] ++ priv3 (some u) (q2Idx k)
      | .a2 y =>
          [mkN3 (.b2 y), mkN3 (.p2 y)] ++ priv3 (some u) (q1sIdx k) ++
          [mkN3 (.b1 y)] ++ priv3 (some u) (q2Idx k)
      | .b2 y =>
          [mkN3 (clnOf (.b2 y))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.a2 y), mkN3 (.c2 y)] ++ priv3 (some u) (q2Idx k)
      | .c2 y =>
          [mkN3 (.b2 y)] ++ priv3 (some u) (q1Idx k)
      | .p1 y =>
          [mkN3 (clnOf (.p1 y))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.a1 y), mkN3 (.q1 y)] ++ priv3 (some u) (q2Idx k)
      | .q1 y =>
          [mkN3 (.p1 y)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (slotVert3k (posActSlot0 ψ y))] ++ priv3 (some u) (q2Idx k)
      | .p2 y =>
          [mkN3 (clnOf (.p2 y))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.a2 y), mkN3 (.q2 y)] ++ priv3 (some u) (q2Idx k)
      | .q2 y =>
          [mkN3 (.p2 y)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (slotVert3k (posActSlot1 ψ y))] ++ priv3 (some u) (q2Idx k)
      | .s0 cl =>
          [mkN3 (port3k0 ψ cl), mkN3 (.mA cl)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.gA cl)] ++ priv3 (some u) (q2Idx k)
      | .s1 cl =>
          [mkN3 (port3k1 ψ cl), mkN3 (.mA cl)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.gA cl)] ++ priv3 (some u) (q2Idx k)
      | .mA cl =>
          [mkN3 (clnOf (.mA cl))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.s0 cl), mkN3 (.s1 cl)] ++ priv3 (some u) (q2Idx k)
      | .gA cl =>
          let out : NonPad3k ψ := match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)
          [mkN3 (.s0 cl), mkN3 (.s1 cl)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 out] ++ priv3 (some u) (q2Idx k)
      | .sA c =>
          [mkN3 (.gA (Sum.inl c)), mkN3 (.mB c)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.gB c)] ++ priv3 (some u) (q2Idx k)
      | .s2 c =>
          [mkN3 (port3k2 ψ c), mkN3 (.mB c)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.gB c)] ++ priv3 (some u) (q2Idx k)
      | .mB c =>
          [mkN3 (clnOf (.mB c))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.sA c), mkN3 (.s2 c)] ++ priv3 (some u) (q2Idx k)
      | .gB c =>
          [mkN3 (.sA c), mkN3 (.s2 c)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.e (Sum.inl c))] ++ priv3 (some u) (q2Idx k)
      | .e cl =>
          [mkN3 (clnOf (.e cl))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (parentE3k ψ hm cl), mkN3 (gOut3k cl)] ++ priv3 (some u) (q2Idx k)
      | .tg t =>
          [mkN3 (chainOut3k ψ hm t),
           mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))] ++
          priv3 (some u) (q1Idx k) ++ [mkN3 (.tout t)] ++ priv3 (some u) (q2Idx k)
      | .tout t =>
          let fst : NonPad3k ψ :=
            if h : t.val + 1 < numGates ψ then .tg ⟨t.val + 1, h⟩ else .tg t
          let snd : NonPad3k ψ :=
            if t.val + 1 < numGates ψ then .tg t else .inv
          [mkN3 (clnOf (.tout t))] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 fst, mkN3 snd] ++ priv3 (some u) (q2Idx k)
      | .inv =>
          [mkN3 (toutLast3k ψ hm)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .cyc ⟨0, _⟩ =>
          [mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩), mkN3 .inv] ++
          priv3 (some u) (q1sIdx k) ++ [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .cyc ⟨1, _⟩ =>
          [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.cyc ⟨0, by decide⟩), mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .cyc ⟨2, _⟩ =>
          [mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.cyc ⟨1, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .trig ⟨0, _⟩ =>
          [mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some u) (q2Idx k) ++
          [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 none (q1Idx k)
      | .trig ⟨1, _⟩ =>
          [mkN3 (.cyc ⟨1, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .trig ⟨2, _⟩ =>
          [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .trig ⟨3, _⟩ =>
          [mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.trig ⟨2, by decide⟩)] ++ priv3 (some u) (q2Idx k)
      | .cy j =>
          let prev : NonPad3k ψ :=
            if j.val = 0 then .trig ⟨0, by decide⟩
            else .cx ⟨j.val - 1, by have := j.isLt; omega⟩
          [mkN3 prev] ++ priv3 (some u) (q1Idx k) ++
          [mkN3 (.cx j)] ++ priv3 (some u) (q2Idx k)
      | .cx j =>
          let tail : List (Deg3kV ψ k) :=
            if h : j.val + 1 < numTargets ψ then
              [mkN3 (targetToNonPad (finToTarget ψ j)), mkN3 (.cy ⟨j.val + 1, h⟩)]
            else
              [mkN3 (targetToNonPad (finToTarget ψ j))]
          [mkN3 (.cy j)] ++ priv3 (some u) (q1Idx k) ++
          tail ++ priv3 (some u) (q2Idx k)

theorem deg3kPref_length_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (v : Deg3kV ψ k) :
    (deg3kPref ψ hm k (by omega) v).length ≤ 3 * k := by
  have hk1 : 1 ≤ k := by omega
  rcases v with u | ⟨o, p⟩
  · cases u with
    | cyc i =>
      fin_cases i <;>
        (simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
          length_priv3, length_q1Idx hk, length_q1sIdx hk, length_q2Idx hk]; omega)
    | trig i =>
      fin_cases i <;>
        (simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
          length_priv3, length_q1Idx hk, length_q2Idx hk]; omega)
    | cx j =>
      simp only [deg3kPref, List.length_append, length_priv3, length_q1Idx hk, length_q2Idx hk]
      split_ifs <;> simp <;> omega
    | _ =>
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q1sIdx hk, length_q2Idx hk]
      omega
  · simp only [deg3kPref, List.length_append, List.length_map, length_padNeigh hk1]
    split_ifs <;> simp <;> omega


private theorem nodup_priv3 {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (priv3 o ls).Nodup := h.map (mkP3_inj o)

private theorem nodup_two_blk {α : Type*} {a b : α} {p1 p2 : List α}
    (hab : a ≠ b) (hp1 : p1.Nodup) (hp2 : p2.Nodup) (hdisj : List.Disjoint p1 p2)
    (ha1 : a ∉ p1) (ha2 : a ∉ p2) (hb1 : b ∉ p1) (hb2 : b ∉ p2) :
    ([a] ++ p1 ++ [b] ++ p2).Nodup := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or]
  refine ⟨⟨ha1, hab, ha2⟩, List.nodup_append.mpr ⟨hp1, List.nodup_cons.mpr ⟨hb2, hp2⟩, ?_⟩⟩
  intro x hx y hy hEq; subst hEq
  rcases List.mem_cons.mp hy with rfl | hy2
  · exact hb1 hx
  · exact hdisj hx hy2

private theorem nodup_three_12 {α : Type*} {a b c : α} {p1 p2 : List α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp1 : p1.Nodup) (hp2 : p2.Nodup) (hdisj : List.Disjoint p1 p2)
    (ha1 : a ∉ p1) (ha2 : a ∉ p2) (hb1 : b ∉ p1) (hb2 : b ∉ p2) (hc1 : c ∉ p1) (hc2 : c ∉ p2) :
    ([a] ++ p1 ++ [b, c] ++ p2).Nodup := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or]
  refine ⟨⟨ha1, hab, hac, ha2⟩, List.nodup_append.mpr ⟨hp1, ?_, ?_⟩⟩
  · exact List.nodup_cons.mpr ⟨by simp [hbc, hb2], List.nodup_cons.mpr ⟨hc2, hp2⟩⟩
  · intro x hx y hy hEq; subst hEq
    rcases List.mem_cons.mp hy with rfl | hy1
    · exact hb1 hx
    · rcases List.mem_cons.mp hy1 with rfl | hy2
      · exact hc1 hx
      · exact hdisj hx hy2

private theorem nodup_three_21 {α : Type*} {a b c : α} {p1 p2 : List α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp1 : p1.Nodup) (hp2 : p2.Nodup) (hdisj : List.Disjoint p1 p2)
    (ha1 : a ∉ p1) (ha2 : a ∉ p2) (hb1 : b ∉ p1) (hb2 : b ∉ p2) (hc1 : c ∉ p1) (hc2 : c ∉ p2) :
    ([a, b] ++ p1 ++ [c] ++ p2).Nodup := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or]
  refine ⟨⟨hab, ha1, hac, ha2⟩, ⟨hb1, hbc, hb2⟩, List.nodup_append.mpr ⟨hp1, List.nodup_cons.mpr ⟨hc2, hp2⟩, ?_⟩⟩
  intro x hx y hy hEq; subst hEq
  rcases List.mem_cons.mp hy with rfl | hy2
  · exact hc1 hx
  · exact hdisj hx hy2

private theorem deg3kPref_nodup (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg3kV ψ k) :
    (deg3kPref ψ hm k hk v).Nodup := by
  have hnp : ∀ (o : PadOwner3k ψ) (x : NonPad3k ψ) (ls : List (LocalPad k)),
      mkN3 x ∉ priv3 o ls := by
    intro o x ls h; rcases mem_priv3_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  have hdisj : ∀ (o : PadOwner3k ψ) {l1 l2 : List (LocalPad k)},
      List.Disjoint l1 l2 → List.Disjoint (priv3 o l1) (priv3 o l2) := by
    intro o l1 l2 hd _ hx hy
    rcases mem_priv3_iff.mp hx with ⟨p, hp, rfl⟩
    rcases mem_priv3_iff.mp hy with ⟨q, hq, hEq⟩
    exact hd hp (mkP3_inj o hEq ▸ hq)
  rcases v with u | ⟨o, p⟩
  · cases u with
    | a0 y =>
      exact nodup_two_blk
        (by unfold slotVert3k negActSlot; split_ifs <;> simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | b0 y | b1 y | b2 y | p1 y | p2 y | mA _ | mB _ =>
      exact nodup_three_12 (by simp [clnOf]) (by simp [clnOf]) (by simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | a1 y | a2 y =>
      exact nodup_three_21 (by simp) (by simp) (by simp)
        (nodup_priv3 _ (nodup_q1s_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1s_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | c2 y =>
      simp only [deg3kPref, List.cons_append, List.nil_append, List.nodup_cons]
      exact ⟨hnp _ _ _, nodup_priv3 _ (nodup_q1_3k k)⟩
    | q1 y =>
      rcases y with ⟨cy, jy⟩
      exact nodup_two_blk
        (by fin_cases jy <;> simp [slotVert3k, posActSlot0])
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | q2 y =>
      exact nodup_two_blk
        (by unfold slotVert3k posActSlot1; split_ifs <;> simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | s0 cl =>
      exact nodup_three_21
        (by rcases cl with c | y <;> [simp [port3k0]; (simp only [port3k0]; split_ifs <;> simp)])
        (by rcases cl with c | y <;> [simp [port3k0]; (simp only [port3k0]; split_ifs <;> simp)])
        (by simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | s1 cl =>
      exact nodup_three_21
        (by rcases cl with c | y <;> [simp [port3k1]; (simp only [port3k1]; split_ifs <;> simp)])
        (by rcases cl with c | y <;> [simp [port3k1]; (simp only [port3k1]; split_ifs <;> simp)])
        (by simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | gA cl =>
      exact nodup_three_21 (by simp) (by cases cl <;> simp) (by cases cl <;> simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | sA _ | s2 _ | gB _ =>
      exact nodup_three_21 (by simp [port3k2]) (by simp [port3k2]) (by simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | e cl =>
      exact nodup_three_12
        (by unfold clnOf parentE3k; dsimp only; split_ifs <;> simp)
        (by unfold clnOf gOut3k; cases cl <;> simp)
        (by unfold parentE3k gOut3k; dsimp only; cases cl <;> split_ifs <;> simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | tg t =>
      exact nodup_three_21
        (by
          unfold chainOut3k; split_ifs with h0
          · intro hEq
            have hcl := NonPad3k.e.inj (Sum.inl.inj hEq)
            have hfin := congrArg (clToFin ψ) hcl
            rw [clToFin_finToCl_3k, clToFin_finToCl_3k] at hfin
            have := congrArg Fin.val hfin; dsimp at this; omega
          · simp)
        (by
          unfold chainOut3k; split_ifs with h0
          · simp
          · intro hEq; have := congrArg Fin.val (NonPad3k.tout.inj (Sum.inl.inj hEq)); dsimp at this; omega)
        (by simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | tout t =>
      exact nodup_three_12
        (by unfold clnOf; split_ifs <;> simp)
        (by unfold clnOf; split_ifs <;> simp)
        (by split_ifs with h
            · intro hEq; have := congrArg Fin.val (NonPad3k.tg.inj (Sum.inl.inj hEq)); dsimp at this; omega
            · simp)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | inv =>
      exact nodup_two_blk (by simp [toutLast3k])
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | cyc i =>
      fin_cases i
      · simp only [deg3kPref, List.append_assoc, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_append, List.mem_cons, not_or]
        refine ⟨⟨by simp, by simp, hnp _ _ _, by simp, hnp _ _ _⟩,
          ⟨by simp, hnp _ _ _, by simp, hnp _ _ _⟩,
          ⟨hnp _ _ _, by simp, hnp _ _ _⟩,
          List.nodup_append.mpr ⟨nodup_priv3 _ (nodup_q1s_3k k),
            List.nodup_cons.mpr ⟨hnp _ _ _, nodup_priv3 _ (nodup_q2_3k k)⟩, ?_⟩⟩
        intro x hx y hy hEq; subst hEq
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact hnp _ _ _ hx
        · exact hdisj _ (disj_q1s_q2_3k k) hx hy2
      · exact nodup_three_12 (by simp) (by simp) (by simp)
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_two_blk (by simp)
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | trig i =>
      fin_cases i
      · have hnone_ne : ∀ (l1 l2 : List (LocalPad k)),
            List.Disjoint (priv3 (some (.trig ⟨0, by decide⟩) : PadOwner3k ψ) l1)
              (priv3 (none : PadOwner3k ψ) l2) := by
          intro l1 l2 _ hx hy
          rcases mem_priv3_iff.mp hx with ⟨_, _, rfl⟩
          rcases mem_priv3_iff.mp hy with ⟨_, _, hEq⟩
          cases hEq
        simp only [deg3kPref]
        have hpart : ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
            [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k)).Nodup :=
          nodup_two_blk (by simp) (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k))
            (hdisj _ (disj_q1_q2_3k k)) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
        have htail : ([mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 (none : PadOwner3k ψ) (q1Idx k)).Nodup :=
          List.nodup_cons.mpr ⟨hnp _ _ _, nodup_priv3 _ (nodup_q1_3k k)⟩
        have hassoc : ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
            [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++
            [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 (none : PadOwner3k ψ) (q1Idx k)) =
            ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
            [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k)) ++
            ([mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 (none : PadOwner3k ψ) (q1Idx k)) := by
          simp only [List.append_assoc]
        rw [hassoc, List.nodup_append]
        refine ⟨hpart, htail, ?_⟩
        intro x hx y hy hEq; subst hEq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hy with rfl | hy2
        · rcases hx with ((h | h) | h) | h
          · cases h
          · exact hnp _ _ _ h
          · cases h
          · exact hnp _ _ _ h
        · rcases hx with ((rfl | h) | rfl) | h
          · exact hnp _ _ _ hy2
          · exact hnone_ne _ _ h hy2
          · exact hnp _ _ _ hy2
          · exact hnone_ne _ _ h hy2
      · exact nodup_two_blk (by simp)
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_two_blk (by simp)
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_two_blk (by simp)
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | cy j =>
      exact nodup_two_blk
        (by split_ifs with h0
            · simp
            · intro hEq; have := congrArg Fin.val (NonPad3k.cx.inj (Sum.inl.inj hEq)); dsimp at this; omega)
        (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | cx j =>
      simp only [deg3kPref]
      split_ifs with h
      · exact nodup_three_12
          (by cases finToTarget ψ j <;> simp [targetToNonPad])
          (by intro hEq; have := congrArg Fin.val (NonPad3k.cy.inj (Sum.inl.inj hEq)); dsimp at this; omega)
          (by cases finToTarget ψ j <;> simp [targetToNonPad])
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_two_blk
          (by cases finToTarget ψ j <;> simp [targetToNonPad])
          (nodup_priv3 _ (nodup_q1_3k k)) (nodup_priv3 _ (nodup_q2_3k k)) (hdisj _ (disj_q1_q2_3k k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
  · simp only [deg3kPref]
    split_ifs with hp
    · rw [List.nodup_append]
      refine ⟨(nodup_padNeigh hk p).map (mkP3_inj o), List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
      rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩
      rw [List.mem_singleton] at hy; subst hy; cases hEq
    · rw [List.append_nil]; exact (nodup_padNeigh hk p).map (mkP3_inj o)


private theorem deg3kPref_not_mem_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg3kV ψ k) :
    v ∉ deg3kPref ψ hm k hk v := by
  have hnp : ∀ (o : PadOwner3k ψ) (x : NonPad3k ψ) (ls : List (LocalPad k)),
      mkN3 x ∉ priv3 o ls := by
    intro o x ls h; rcases mem_priv3_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  rcases v with u | ⟨o, p⟩
  · cases u with
    | a0 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h)
      · cases h
      · unfold slotVert3k negActSlot at h; split_ifs at h <;> cases h
    | b0 _ | a1 _ | b1 _ | a2 _ | b2 _ | c2 _ | p1 _ | p2 _ | mA _ | sA _ | mB _ | gB _ =>
      simp [deg3kPref, clnOf, hnp]
    | q1 y =>
      rcases y with ⟨cy, jy⟩
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h)
      · cases h
      · fin_cases jy <;> simp [slotVert3k, posActSlot0] at h
    | q2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h)
      · cases h
      · unfold slotVert3k posActSlot1 at h; split_ifs at h <;> cases h
    | s0 cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro ((h | h) | h)
      · rcases cl with c | y
        · simp [port3k0] at h
        · simp only [port3k0] at h; split_ifs at h <;> cases h
      · cases h
      · cases h
    | s1 cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro ((h | h) | h)
      · rcases cl with c | y
        · simp [port3k1] at h
        · simp only [port3k1] at h; split_ifs at h <;> cases h
      · cases h
      · cases h
    | gA cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro ((h | h) | h)
      · cases h
      · cases h
      · cases cl <;> cases h
    | s2 _ => simp [deg3kPref, port3k2, hnp]
    | e cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h | h)
      · cases h
      · unfold parentE3k at h; dsimp only at h; split_ifs at h <;> cases h
      · unfold gOut3k at h; cases cl <;> cases h
    | tg t =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro ((h | h) | h)
      · unfold chainOut3k at h; split_ifs at h <;> cases h
      · cases h
      · cases h
    | tout t =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h | h)
      · cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
    | inv => simp [deg3kPref, toutLast3k, hnp]
    | cyc i =>
      fin_cases i <;>
        (simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]; simp)
    | trig i =>
      fin_cases i <;>
        (simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]; simp)
    | cy j =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h)
      · split_ifs at h <;> cases h
      · cases h
    | cx j =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp]
      rintro (h | h)
      · cases h
      · split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · cases ht : finToTarget ψ j <;> simp [targetToNonPad, ht] at h
          · cases h
        · simp only [List.mem_singleton] at h
          cases ht : finToTarget ψ j <;> simp [targetToNonPad, ht] at h
  · simp only [deg3kPref, List.mem_append, List.mem_map]
    rintro (⟨q, hq, hEq⟩ | h2)
    · exact not_mem_padNeigh_self hk p ((mkP3_inj o hEq) ▸ hq)
    · split_ifs at h2 <;> simp at h2

private theorem mem_deg3kPref_pad_of_nonpad (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPad3k ψ) (o : PadOwner3k ψ) (p : LocalPad k) :
    mkP3 o p ∈ deg3kPref ψ hm k hk (mkN3 u) ↔ ownerHost o = u ∧ p ∈ padBlocks3k k o := by
  have h1 : ∀ (o1 o2 : PadOwner3k ψ) (ls : List (LocalPad k)),
      mkP3 o1 p ∈ priv3 o2 ls ↔ o1 = o2 ∧ p ∈ ls := by
    intro o1 o2 ls
    simp only [mem_priv3_iff, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, hEq1, hEq2⟩; exact ⟨hEq1.symm, hEq2.symm ▸ hq⟩
    · rintro ⟨rfl, hp⟩; exact ⟨p, hp, rfl, rfl⟩
  cases o with
  | none =>
    cases u with
    | cyc i => fin_cases i <;> simp [deg3kPref, padBlocks3k, ownerHost, h1]
    | trig i => fin_cases i <;> simp [deg3kPref, padBlocks3k, ownerHost, h1]
    | cx j => simp only [deg3kPref, padBlocks3k, ownerHost]; split_ifs <;> simp [h1]
    | _ => simp [deg3kPref, padBlocks3k, ownerHost, h1]
  | some w =>
    by_cases hwu : w = u
    · subst hwu
      cases w with
      | cyc i => fin_cases i <;> simp [deg3kPref, padBlocks3k, ownerHost, h1]
      | trig i => fin_cases i <;> simp [deg3kPref, padBlocks3k, ownerHost, h1]
      | cx j => simp only [deg3kPref, padBlocks3k, ownerHost]; split_ifs <;> simp [h1]
      | _ => simp [deg3kPref, padBlocks3k, ownerHost, h1]
    · have hne2 : ownerHost (some w) ≠ u := hwu
      simp only [hne2, false_and, iff_false]
      cases u with
      | cyc i =>
        fin_cases i <;>
          (dsimp only at hwu; simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, h1, Option.some.injEq, mkP3, mkN3, reduceCtorEq, false_or, or_false];
           exact fun h => h.elim (fun h => hwu h.1) (fun h => hwu h.1))
      | trig i =>
        fin_cases i <;>
          (dsimp only at hwu; simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, h1, Option.some.injEq, mkP3, mkN3, reduceCtorEq, false_or, or_false, false_and];
           exact fun h => h.elim (fun h => hwu h.1) (fun h => hwu h.1))
      | cx j =>
        simp only [deg3kPref]; split_ifs <;>
          (simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, h1,
            Option.some.injEq]; simp [hwu])
      | _ =>
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, h1,
          Option.some.injEq]; simp [hwu]


private theorem deg3kPref_symm (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {v w : Deg3kV ψ k}
    (h : w ∈ deg3kPref ψ hm k hk v) : v ∈ deg3kPref ψ hm k hk w := by
  have hnp : ∀ (o : PadOwner3k ψ) (x : NonPad3k ψ) (ls : List (LocalPad k)),
      mkN3 x ∉ priv3 o ls := by
    intro o x ls hx; rcases mem_priv3_iff.mp hx with ⟨_, _, hEq⟩; cases hEq
  have hcln_mem : ∀ (t : Target3k ψ),
      mkN3 (targetToNonPad t) ∈ deg3kPref ψ hm k hk (mkN3 (clnOf t)) := by
    intro t
    simp only [clnOf, deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    split_ifs with hlt
    · simp [finToTarget_targetToFin]
    · simp [finToTarget_targetToFin]
  rcases v with u | ⟨o, p⟩ <;> rcases w with w | ⟨o', q⟩
  · cases u with
    | a0 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · cases h; simp [deg3kPref]
      · unfold slotVert3k negActSlot at h
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp only [hs, ↓reduceIte] at h
        · cases h; simp [deg3kPref, port3k1, Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]
        · cases h; simp [deg3kPref, port3k0, hs]
    | b0 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.b0 y)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | a1 y | a2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h <;> (cases h; simp [deg3kPref])
    | b1 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.b1 y)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | b2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.b2 y)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | c2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      cases h; simp [deg3kPref]
    | p1 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.p1 y)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | q1 y =>
      rcases y with ⟨cy, jy⟩
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · cases h; simp [deg3kPref]
      · fin_cases jy
        · simp only [slotVert3k, posActSlot0] at h; cases h; simp [deg3kPref, port3k0]
        · simp only [slotVert3k, posActSlot0] at h; cases h; simp [deg3kPref, port3k1]
        · simp only [slotVert3k, posActSlot0] at h; cases h; simp [deg3kPref, port3k2]
    | p2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.p2 y)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | q2 y =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · cases h; simp [deg3kPref]
      · unfold slotVert3k posActSlot1 at h
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp only [hs, ↓reduceIte] at h
        · cases h; simp [deg3kPref, port3k0, hs]
        · cases h; simp [deg3kPref, port3k1, Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]
    | s0 cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h
      · rcases cl with c | y
        · simp only [port3k0] at h; cases h; simp [deg3kPref, slotVert3k, posActSlot0]
        · simp only [port3k0] at h
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp only [hs, ↓reduceIte] at h
          · cases h; simp [deg3kPref, slotVert3k, posActSlot1, hs]
          · cases h; simp [deg3kPref, slotVert3k, negActSlot, hs]
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | s1 cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h
      · rcases cl with c | y
        · simp only [port3k1] at h; cases h; simp [deg3kPref, slotVert3k, posActSlot0]
        · simp only [port3k1] at h
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ
              (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;>
            simp only [hs, ↓reduceIte] at h
          · cases h; simp [deg3kPref, slotVert3k, negActSlot, hs,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
          · cases h; simp [deg3kPref, slotVert3k, posActSlot1, hs,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | mA cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.mA cl)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | gA cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
      · rcases cl with c | y <;> (cases h; simp [deg3kPref, gOut3k])
    | sA c | gB c =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h <;> (cases h; simp [deg3kPref, gOut3k])
    | s2 c =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h
      · cases h; simp [deg3kPref, port3k2, slotVert3k, posActSlot0]
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | mB c =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.mB c)
      · cases h; simp [deg3kPref]
      · cases h; simp [deg3kPref]
    | e cl =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.e cl)
      · unfold parentE3k at h; dsimp only at h
        split_ifs at h with h0
        · cases h
          have hcl0 : cl = finToCl ψ ⟨0, by dsimp [numCl]; omega⟩ := by
            have := finToCl_clToFin_3k ψ cl
            rw [← this]; congr 1; apply Fin.ext; exact h0
          rw [hcl0]; simp [deg3kPref, chainOut3k]
        · cases h
          have hcl1 : finToCl ψ ⟨(clToFin ψ cl).val - 1 + 1, by
              have := (clToFin ψ cl).isLt; dsimp [numCl] at this ⊢; omega⟩ = cl := by
            have hfin : (⟨(clToFin ψ cl).val - 1 + 1, by
                have := (clToFin ψ cl).isLt; dsimp [numCl] at this ⊢; omega⟩ : Fin (numCl ψ)) = clToFin ψ cl := by
              apply Fin.ext; dsimp only; omega
            rw [hfin, finToCl_clToFin_3k]
          simp only [deg3kPref, List.mem_append, List.mem_cons]
          left; left; left; right; left; exact congrArg (fun x => mkN3 (.e x)) hcl1.symm
      · rcases cl with c | y <;> (cases h; simp [deg3kPref, gOut3k])
    | tg t =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with (h | h) | h
      · unfold chainOut3k at h; split_ifs at h with h0
        · cases h
          have ht0 : t = ⟨0, by dsimp [numGates, numCl]; omega⟩ := by apply Fin.ext; exact h0
          rw [ht0]; simp [deg3kPref, parentE3k, clToFin_finToCl_3k]
        · cases h
          have hlt : t.val - 1 + 1 < numGates ψ := by have := t.isLt; omega
          have hteq : (⟨t.val - 1 + 1, hlt⟩ : Fin (numGates ψ)) = t := by apply Fin.ext; dsimp only; omega
          simp only [deg3kPref, dif_pos hlt, hteq, List.mem_append, List.mem_cons]
          simp
      · cases h
        have hidx : clToFin ψ (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩) =
            ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ := clToFin_finToCl_3k ψ _
        have hne : (clToFin ψ (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)).val ≠ 0 := by
          rw [hidx]; dsimp only; omega
        have hteq : (⟨(clToFin ψ (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)).val - 1,
            by rw [hidx]; have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ : Fin (numGates ψ)) = t := by
          apply Fin.ext; dsimp only; rw [hidx]; dsimp only; omega
        simp only [deg3kPref, parentE3k, if_neg hne, hteq]
        simp
      · cases h
        simp only [deg3kPref]; split_ifs <;> simp
    | tout t =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h | h
      · cases h; exact hcln_mem (.tout t)
      · split_ifs at h with hlt
        · cases h
          have hne : (⟨t.val + 1, hlt⟩ : Fin (numGates ψ)).val ≠ 0 := by dsimp only; omega
          have hteq : (⟨t.val + 1 - 1, by have := t.isLt; omega⟩ : Fin (numGates ψ)) = t := by
            apply Fin.ext; dsimp only; omega
          simp only [deg3kPref, chainOut3k, if_neg hne, hteq]; simp
        · cases h; simp [deg3kPref]
      · split_ifs at h with hlt
        · cases h; simp [deg3kPref]
        · cases h
          have hteq : t = ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ := by
            apply Fin.ext; have := t.isLt; dsimp only; omega
          rw [hteq]; simp [deg3kPref, toutLast3k]
    | inv =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · cases h
        have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
        simp [toutLast3k, deg3kPref, hnot]
      · cases h; simp [deg3kPref]
    | cyc i =>
      fin_cases i
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with (h | h | h) | h <;> (cases h; simp [deg3kPref])
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with h | h | h <;> (cases h; simp [deg3kPref])
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with h | h <;> (cases h; simp [deg3kPref])
    | trig i =>
      fin_cases i
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with (h | h) | h <;> (cases h; simp [deg3kPref])
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with h | h <;> (cases h; simp [deg3kPref])
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with h | h <;> (cases h; simp [deg3kPref])
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
        rcases h with h | h <;> (cases h; simp [deg3kPref])
    | cy j =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · split_ifs at h with h0
        · cases h
          have hj0 : j = ⟨0, by dsimp [numTargets]; omega⟩ := by apply Fin.ext; exact h0
          rw [hj0]; simp [deg3kPref]
        · cases h
          have hlt : j.val - 1 + 1 < numTargets ψ := by have := j.isLt; omega
          have hjeq : (⟨j.val - 1 + 1, hlt⟩ : Fin (numTargets ψ)) = j := by apply Fin.ext; dsimp only; omega
          simp only [deg3kPref, dif_pos hlt, hjeq]; simp
      · cases h; simp [deg3kPref]
    | cx j =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at h
      rcases h with h | h
      · cases h; simp [deg3kPref]
      · split_ifs at h with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · cases h
            have hidx : targetToFin ψ (finToTarget ψ j) = j := targetToFin_finToTarget ψ j
            cases ht : finToTarget ψ j <;>
              (rw [ht] at hidx; simp [targetToNonPad, deg3kPref, clnOf, hidx])
          · cases h
            have hne : (⟨j.val + 1, hlt⟩ : Fin (numTargets ψ)).val ≠ 0 := by dsimp only; omega
            have hjeq : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin (numTargets ψ)) = j := by
              apply Fin.ext; dsimp only; omega
            simp only [deg3kPref, if_neg hne, hjeq]; simp
        · simp only [List.mem_singleton] at h; cases h
          have hidx : targetToFin ψ (finToTarget ψ j) = j := targetToFin_finToTarget ψ j
          cases ht : finToTarget ψ j <;>
            (rw [ht] at hidx; simp [targetToNonPad, deg3kPref, clnOf, hidx])
  · rw [mem_deg3kPref_pad_of_nonpad] at h
    rcases h with ⟨rfl, hq⟩
    simp [deg3kPref, hq]
  · simp only [deg3kPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, _, hEq⟩ | h2
    · cases hEq
    · split_ifs at h2 with hp
      · simp only [List.mem_singleton, Sum.inl.injEq] at h2
        rw [mem_deg3kPref_pad_of_nonpad]; exact ⟨h2.symm, hp⟩
      · simp at h2
  · simp only [deg3kPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨q', hq', hEq⟩ | h2
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      simp only [deg3kPref, List.mem_append, List.mem_map]
      left; exact ⟨p, padNeigh_symm hk hq', rfl⟩
    · split_ifs at h2 <;> simp at h2

/-- Incomplete-list graph of the degree-`3k` reduction. -/
def deg3kGraph (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (Deg3kV ψ k) :=
  Roommates.Complexity.listGraph (deg3kPref ψ hm k hk)
    (deg3kPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg3kPref_symm ψ hm hk h)

instance instDecidableAdjDeg3k (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) : DecidableRel (deg3kGraph ψ hm hk).Adj :=
  Roommates.Complexity.listGraphDecidable (deg3kPref ψ hm k hk)
    (deg3kPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg3kPref_symm ψ hm hk h)

/-- Strict preference profile of the degree-`3k` reduction. -/
def deg3kProfile (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg3kGraph ψ hm hk) :=
  Roommates.Complexity.listProfile (deg3kPref ψ hm k hk)
    (deg3kPref_nodup ψ hm hk)
    (deg3kPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg3kPref_symm ψ hm hk h)

/-- Every vertex of `deg3kGraph` has degree at most `3 * k` (`≤ 6` at `k = 2`). -/
theorem deg3kGraph_degree_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (v : Deg3kV ψ k) :
    ((deg3kGraph ψ hm (by omega)).neighborFinset v).card ≤ 3 * k := by
  have hsub : (deg3kGraph ψ hm (by omega)).neighborFinset v ⊆
      (deg3kPref ψ hm k (by omega) v).toFinset := by
    intro w hw; exact List.mem_toFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  calc ((deg3kGraph ψ hm (by omega)).neighborFinset v).card
      ≤ (deg3kPref ψ hm k (by omega) v).toFinset.card := Finset.card_le_card hsub
    _ ≤ (deg3kPref ψ hm k (by omega) v).length := List.toFinset_card_le _
    _ ≤ 3 * k := deg3kPref_length_le ψ hm hk v


/- ## Section 3: Rank Helpers and Pad-Pool Locking -/

private theorem idxOf_append_cons_3k {α : Type*} [BEq α] [LawfulBEq α]
    {pre post : List α} {x : α} (hnd : (pre ++ x :: post).Nodup) :
    (pre ++ x :: post).idxOf x = pre.length := by
  induction pre with
  | nil => simp
  | cons a as ih =>
    have hnd' : (a :: (as ++ x :: post)).Nodup := by simpa using hnd
    rcases List.nodup_cons.mp hnd' with ⟨ha, hrest⟩
    have hax : (a == x) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; exact ha (by simp)
    simp only [List.cons_append, List.idxOf_cons, hax, cond_false, List.length_cons]
    exact congrArg (· + 1) (ih hrest)

private theorem deg3kProfile_rank_of_split (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u v : Deg3kV ψ k} {pre post : List (Deg3kV ψ k)}
    (hsp : deg3kPref ψ hm k hk u = pre ++ v :: post) :
    (deg3kProfile ψ hm hk).rank u v = pre.length + 1 := by
  have hmem : v ∈ deg3kPref ψ hm k hk u := by rw [hsp]; simp
  have hne : v ≠ u := fun h => deg3kPref_not_mem_self ψ hm hk u (h ▸ hmem)
  change Roommates.Complexity.listRank (deg3kPref ψ hm k hk) u v = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem]
  letI : BEq (Deg3kV ψ k) := instBEqOfDecidableEq
  have hnd : (pre ++ v :: post).Nodup := hsp ▸ deg3kPref_nodup ψ hm hk u
  simpa [hsp] using idxOf_append_cons_3k hnd

private theorem deg3kProfile_rank_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : Deg3kV ψ k) :
    (deg3kProfile ψ hm hk).rank u u = (deg3kPref ψ hm k hk u).length + 1 := by
  change Roommates.Complexity.listRank (deg3kPref ψ hm k hk) u u = _
  simp [Roommates.Complexity.listRank]

private theorem deg3kProfile_rank_pad_int (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3k ψ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (deg3kProfile ψ hm hk).rank (mkP3 o (i, b)) (mkP3 o (j, !b)) = padPos k hk i j + 1 := by
  have hmem : (j, !b) ∈ padNeigh k hk (i, b) := (mem_padNeigh_iff hk (i, b) (j, !b)).mpr rfl
  have hmem' : mkP3 o (j, !b) ∈ deg3kPref ψ hm k hk (mkP3 o (i, b)) := by
    simp only [deg3kPref, List.mem_append, List.mem_map]; exact Or.inl ⟨(j, !b), hmem, rfl⟩
  have hne : mkP3 o (j, !b) ≠ mkP3 o (i, b) := fun h => by
    have := congrArg Prod.snd (Prod.mk.inj (Sum.inr.inj h)).2; cases b <;> simp at this
  change Roommates.Complexity.listRank (deg3kPref ψ hm k hk) _ _ = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem']
  letI : BEq (Deg3kV ψ k) := instBEqOfDecidableEq
  have hidx_pre : List.idxOf (mkP3 o (j, !b))
      ((padNeigh k hk (i, b)).map (mkP3 o) ++
        if (i, b) ∈ padBlocks3k k o then [mkN3 (ownerHost o)] else []) =
      List.idxOf (mkP3 o (j, !b)) ((padNeigh k hk (i, b)).map (mkP3 o)) :=
    List.idxOf_append_of_mem (List.mem_map.mpr ⟨(j, !b), hmem, rfl⟩)
  have hmap : List.idxOf (mkP3 o (j, !b)) ((padNeigh k hk (i, b)).map (mkP3 o)) =
      List.idxOf (j, !b) (padNeigh k hk (i, b)) := by
    have hnd := nodup_padNeigh hk (i, b)
    rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
    rw [hl, List.map_append, List.map_cons]
    have h1 := idxOf_append_cons_3k
      (pre := l1.map (mkP3 o)) (post := l2.map (mkP3 o)) (x := mkP3 o (j, !b))
      (by rw [← List.map_cons, ← List.map_append, ← hl]; exact hnd.map (mkP3_inj o))
    have h2 := idxOf_append_cons_3k (pre := l1) (post := l2) (x := (j, !b))
      (by rw [← hl]; exact hnd)
    rw [h1, h2, List.length_map]
  have hp := idxOf_padNeigh hk (i := i) (j := j) (b := b)
  dsimp only [deg3kPref]
  exact congrArg (· + 1) (hidx_pre.trans (hmap.trans hp))

private theorem deg3kProfile_rank_pad_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3k ψ) (p : LocalPad k) :
    2 * k ≤ (deg3kProfile ψ hm hk).rank (mkP3 o p) (mkP3 o p) := by
  rw [deg3kProfile_rank_self]
  simp only [deg3kPref, List.length_append, List.length_map, length_padNeigh hk]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem deg3kProfile_rank_pad_ext (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (o : PadOwner3k ψ) (p : LocalPad k) (x : Deg3kV ψ k)
    (hadj : (deg3kGraph ψ hm hk).Adj (mkP3 o p) x)
    (hnp : ∀ q : LocalPad k, x ≠ mkP3 o q) :
    (deg3kProfile ψ hm hk).rank (mkP3 o p) x = 2 * k := by
  change x ∈ deg3kPref ψ hm k hk (mkP3 o p) at hadj
  simp only [deg3kPref, List.mem_append, List.mem_map] at hadj
  rcases hadj with ⟨q, _, rfl⟩ | h2
  · exact absurd rfl (hnp q)
  · split_ifs at h2 with hp
    · simp only [List.mem_singleton] at h2; subst h2
      have hsp : deg3kPref ψ hm k hk (mkP3 o p) =
          (padNeigh k hk p).map (mkP3 o) ++ mkN3 (ownerHost o) :: [] := by
        simp [deg3kPref, hp]
      rw [deg3kProfile_rank_of_split ψ hm hk hsp, List.length_map, length_padNeigh hk]; omega
    · simp at h2

private theorem deg3kGraph_adj_pad_pad (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (o1 o2 : PadOwner3k ψ) (p q : LocalPad k) :
    (deg3kGraph ψ hm hk).Adj (mkP3 o1 p) (mkP3 o2 q) ↔ o2 = o1 ∧ q.2 = !p.2 := by
  change mkP3 o2 q ∈ deg3kPref ψ hm k hk (mkP3 o1 p) ↔ _
  simp only [deg3kPref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨r, hr, hEq⟩ | h2)
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, (mem_padNeigh_iff hk p r).mp hr⟩
    · split_ifs at h2 <;> simp at h2
  · rintro ⟨rfl, hopp⟩
    exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mpr hopp, rfl⟩

/-- All local pad pools are internally matched and internally `k`-stable. -/
private def PadsLocked3k {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (μ : Matching (Deg3kV ψ k)) : Prop :=
  (∀ o : PadOwner3k ψ, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkP3 o p) = mkP3 o q) ∧
  (∀ o : PadOwner3k ψ, ∀ p q : LocalPad k,
    ¬ IsKBlockingPair (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ
        (mkP3 o p) (mkP3 o q))

private theorem padsLocked3k_of_isKStable {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ) :
    PadsLocked3k hm hk μ := by
  refine ⟨fun o p => ?_, fun o p q hbp => hst.2 (mkP3 o p) (mkP3 o q) hbp⟩
  exact padPool_internal_of_no_internal_bp hk (mkP3 o) (mkP3_inj o)
    (fun i j b => (deg3kGraph_adj_pad_pad ψ hm hk o o (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
    (fun i j b => deg3kProfile_rank_pad_int ψ hm hk o i j b)
    (fun p hnot => by
      rcases hst.1 (mkP3 o p) with hself | hadj
      · rw [hself]; exact deg3kProfile_rank_pad_self ψ hm hk o p
      · have hnp : ∀ q : LocalPad k, μ.val (mkP3 o p) ≠ mkP3 o q := by
          intro q hq
          have hopp : q.2 = !p.2 := ((deg3kGraph_adj_pad_pad ψ hm hk o o p q).mp (hq ▸ hadj)).2
          exact hnot q hopp hq
        rw [deg3kProfile_rank_pad_ext ψ hm hk o p _ hadj hnp])
    (fun p q hbp => hst.2 (mkP3 o p) (mkP3 o q) hbp) p

private theorem no_bp_touching_pad_of_padsLocked3k {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)} (hpad : PadsLocked3k hm hk μ)
    (o : PadOwner3k ψ) (p : LocalPad k) (x : Deg3kV ψ k) :
    ¬ IsKBlockingPair (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ (mkP3 o p) x := by
  intro hbp
  rcases x with v | ⟨o', q⟩
  · rcases hpad.1 o p with ⟨q, hq2, hmu⟩
    have hrext : (deg3kProfile ψ hm hk).rank (mkP3 o p) (mkN3 v) = 2 * k :=
      deg3kProfile_rank_pad_ext ψ hm hk o p (mkN3 v) hbp.1 (fun _ h => by cases h)
    have hrint : (deg3kProfile ψ hm hk).rank (mkP3 o p) (mkP3 o q) = padPos k hk p.1 q.1 + 1 := by
      have h1 := deg3kProfile_rank_pad_int ψ hm hk o p.1 q.1 p.2
      have hp : (p.1, p.2) = p := Prod.eta p
      have hq : (q.1, !p.2) = q := Prod.ext rfl hq2.symm
      rw [hp, hq] at h1; exact h1
    have hlt := padPos_lt hk p.1 q.1
    have hge := hbp.2.2.1
    rw [hrext, hmu, hrint] at hge; omega
  · have ho : o' = o := ((deg3kGraph_adj_pad_pad ψ hm hk o o' p q).mp hbp.1).1
    subst ho; exact hpad.2 o' p q hbp

private theorem partner_nonpad_of_padsLocked3k {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)} (hpad : PadsLocked3k hm hk μ)
    (u : NonPad3k ψ) : ∃ w : NonPad3k ψ, μ.val (mkN3 u) = mkN3 w := by
  cases hm_u : μ.val (mkN3 u) with
  | inl w => exact ⟨w, rfl⟩
  | inr op =>
    rcases op with ⟨o, p⟩
    rcases hpad.1 o p with ⟨q, _, hq⟩
    have hinv := congrArg μ.val hm_u
    rw [μ.property, hq] at hinv; cases hinv

private theorem kReachable_isAcceptable_3k {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (hr : KReachable G rank k μ μ') : IsAcceptable G μ' := by
  induction hr with
  | refl => exact hacc
  | tail _ hst ih =>
    rcases hst with ⟨ha, _, _, hbp, rfl⟩
    exact blockingMove_isAcceptable ha hbp.1 hbp.2.1

private theorem stage1_lock_all_pads_3k {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc : IsAcceptable (deg3kGraph ψ hm hk) μ₀) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ₀ μ₁ ∧
      PadsLocked3k hm hk μ₁ := by
  classical
  have hind : ∀ (S : Finset (PadOwner3k ψ)),
      ∃ μ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ₀ μ ∧
        (∀ o ∈ S, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkP3 o p) = mkP3 o q) ∧
        (∀ o ∈ S, ∀ p q : LocalPad k,
          ¬ IsKBlockingPair (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ
              (mkP3 o p) (mkP3 o q)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨μ₀, .refl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @insert w S hw ih =>
      obtain ⟨μ, hr, hmatch, hnobp⟩ := ih
      have hacc_μ := kReachable_isAcceptable_3k hacc hr
      obtain ⟨μ', hr', hm_w, hnb_w, hkeep, _⟩ :=
        padPool_stage1_lock hk (mkP3 w) (mkP3_inj w) hacc_μ
          (fun i j b => (deg3kGraph_adj_pad_pad ψ hm hk w w (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
          (fun i j b => deg3kProfile_rank_pad_int ψ hm hk w i j b)
          (fun p q h => ((deg3kGraph_adj_pad_pad ψ hm hk w w p q).mp h).2)
          (fun p => deg3kProfile_rank_pad_self ψ hm hk w p)
          (fun p x hadj hnp => by rw [deg3kProfile_rank_pad_ext ψ hm hk w p x hadj hnp])
      refine ⟨μ', hr.trans hr', ?_, ?_⟩
      · intro o ho p
        rcases Finset.mem_insert.mp ho with rfl | hoS
        · exact hm_w p
        · have how : o ≠ w := fun h => hw (h ▸ hoS)
          rcases hmatch o hoS p with ⟨q, hq2, hmu⟩
          have hk1 := hkeep (mkP3 o p) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hmu] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          exact ⟨q, hq2, hk1.trans hmu⟩
      · intro o ho p q hbp
        rcases Finset.mem_insert.mp ho with rfl | hoS
        · exact hnb_w p q hbp
        · have how : o ≠ w := fun h => hw (h ▸ hoS)
          rcases hmatch o hoS p with ⟨qp, _, hqp⟩
          rcases hmatch o hoS q with ⟨qq, _, hqq⟩
          have hkp := hkeep (mkP3 o p) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hqp] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          have hkq := hkeep (mkP3 o q) (fun _ h => how (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hqq] at h; exact how (Prod.mk.inj (Sum.inr.inj h)).1)
          exact hnobp o hoS p q ⟨hbp.1, by rw [← hkp]; exact hbp.2.1,
            by rw [← hkp]; exact hbp.2.2.1, by rw [← hkq]; exact hbp.2.2.2⟩
  obtain ⟨μ₁, hr, hm1, hnb1⟩ := hind Finset.univ
  exact ⟨μ₁, hr, ⟨fun o => hm1 o (Finset.mem_univ o), fun o => hnb1 o (Finset.mem_univ o)⟩⟩


/- ## Section 4: Soundness (`IsKStable → Exact21Satisfiable`) -/

private theorem nonpad_partner_mem {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hacc : IsAcceptable (deg3kGraph ψ hm hk) μ) (hpad : PadsLocked3k hm hk μ)
    (u : NonPad3k ψ) :
    μ.val (mkN3 u) = mkN3 u ∨
      ∃ w : NonPad3k ψ, μ.val (mkN3 u) = mkN3 w ∧ mkN3 w ∈ deg3kPref ψ hm k hk (mkN3 u) := by
  rcases partner_nonpad_of_padsLocked3k hm hk hpad u with ⟨w, hw⟩
  by_cases hwu : w = u
  · subst hwu; exact Or.inl hw
  · right; refine ⟨w, hw, ?_⟩
    have hne : μ.val (mkN3 u) ≠ mkN3 u := by rw [hw]; intro h; exact hwu (Sum.inl.inj h)
    have hadj := (hacc (mkN3 u)).resolve_left hne
    rw [hw] at hadj; exact hadj

private theorem hnp_priv3 {ψ : DRFormula} {k : ℕ} (o : PadOwner3k ψ) (x : NonPad3k ψ)
    (ls : List (LocalPad k)) : mkN3 x ∉ priv3 o ls := by
  intro h; rcases mem_priv3_iff.mp h with ⟨_, _, hEq⟩; cases hEq

/-- In any `k`-stable matching, `trig 0` is never matched to `cy 0`. -/
private theorem sound_r0_ne_y0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (by omega)) (deg3kProfile ψ hm (by omega)).rank k μ)
    (hpad : PadsLocked3k hm (by omega) μ) :
    μ.val (mkN3 (.trig ⟨0, by decide⟩)) ≠ mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) := by
  have hk1 : 1 ≤ k := by omega
  intro hEq
  have hr0_y0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩))
      (mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)) = 2 * k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
         [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k)) ++
        mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) :: priv3 none (q1Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3,
      length_q1Idx hk, length_q2Idx hk]; omega
  have hr0_r3 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩))
      (mkN3 (.trig ⟨3, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨3, by decide⟩) :: (priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++
         [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 none (q1Idx k)) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3,
      length_q1Idx hk]; omega
  have hr3_r0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩))
      (mkN3 (.trig ⟨0, by decide⟩)) = 1 :=
    deg3kProfile_rank_of_split ψ hm hk1 (pre := []) rfl
  have hr3_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩))
      (μ.val (mkN3 (.trig ⟨3, by decide⟩))) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨3, by decide⟩) with hself | ⟨w, hw, hmem⟩
    · rw [hself, deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3,
        length_q1Idx hk, length_q2Idx hk]; omega
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with hmem | hmem
      · cases hmem
        have := congrArg μ.val hw; rw [μ.property, hEq] at this; cases this
      · cases hmem; rw [hw]
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨3, by decide⟩)) =
            ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.trig ⟨3, by decide⟩)) (q1Idx k)) ++
            mkN3 (.trig ⟨2, by decide⟩) :: priv3 (some (.trig ⟨3, by decide⟩)) (q2Idx k) := by
          simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3,
          length_q1Idx hk]; omega
  have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) := by
    change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩))
    simp [deg3kPref]
  apply hst.2 (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩))
  exact ⟨hadj, (by rw [hEq]; intro h; cases h),
    (by rw [hEq, hr0_r3, hr0_y0]; omega), (by rw [hr3_r0]; omega)⟩

/-- By induction along the reset chain, every `cy j` is matched to `cx j` in any `k`-stable matching. -/
private theorem sound_chain_closed {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (by omega)) (deg3kProfile ψ hm (by omega)).rank k μ)
    (hpad : PadsLocked3k hm (by omega) μ) :
    ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j) := by
  have hk1 : 1 ≤ k := by omega
  have hind : ∀ (n : ℕ) (hn : n < numTargets ψ), μ.val (mkN3 (.cy ⟨n, hn⟩)) = mkN3 (.cx ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hne0 : μ.val (mkN3 (.cy ⟨0, hn⟩)) ≠ mkN3 (.trig ⟨0, by decide⟩) := by
        intro h
        have h1 := congrArg μ.val h; rw [μ.property] at h1
        exact sound_r0_ne_y0 hm hk hst hpad h1.symm
      rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cy ⟨0, hn⟩) with hself | ⟨w, hw, hmem⟩
      · exfalso
        have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 (.cy ⟨0, hn⟩)) (mkN3 (.cx ⟨0, hn⟩)) := by
          change mkN3 (.cx ⟨0, hn⟩) ∈ deg3kPref ψ hm k hk1 (mkN3 (.cy ⟨0, hn⟩)); simp [deg3kPref]
        have hy_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨0, hn⟩)) (mkN3 (.cx ⟨0, hn⟩)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy ⟨0, hn⟩)) =
              ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.cy ⟨0, hn⟩)) (q1Idx k)) ++
              mkN3 (.cx ⟨0, hn⟩) :: priv3 (some (.cy ⟨0, hn⟩)) (q2Idx k) := by
            simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hy_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨0, hn⟩)) (mkN3 (.cy ⟨0, hn⟩)) = 2 * k + 1 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3,
            length_q1Idx hk, length_q2Idx hk]; omega
        have hx_y : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx ⟨0, hn⟩)) (mkN3 (.cy ⟨0, hn⟩)) = 1 :=
          deg3kProfile_rank_of_split ψ hm hk1 (pre := []) rfl
        have hx_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cx ⟨0, hn⟩)) (μ.val (mkN3 (.cx ⟨0, hn⟩))) := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cx ⟨0, hn⟩) with hxs | ⟨u, hu, hum⟩
          · rw [hxs, deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, length_priv3,
              length_q1Idx hk, length_q2Idx hk]; split_ifs <;> simp <;> omega
          · rw [hu]
            simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum
            · cases hum
              have := congrArg μ.val hu; rw [μ.property, hself] at this; cases this
            · split_ifs at hum with hlt
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
                rcases hum with hum | hum <;> cases hum
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨0, hn⟩)) =
                      ([mkN3 (.cy ⟨0, hn⟩)] ++ priv3 (some (.cx ⟨0, hn⟩)) (q1Idx k)) ++
                      mkN3 (targetToNonPad (finToTarget ψ ⟨0, hn⟩)) ::
                      (mkN3 (.cy ⟨1, hlt⟩) :: priv3 (some (.cx ⟨0, hn⟩)) (q2Idx k)) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨0, hn⟩)) =
                      ([mkN3 (.cy ⟨0, hn⟩)] ++ priv3 (some (.cx ⟨0, hn⟩)) (q1Idx k) ++
                       [mkN3 (targetToNonPad (finToTarget ψ ⟨0, hn⟩))]) ++
                      mkN3 (.cy ⟨1, hlt⟩) :: priv3 (some (.cx ⟨0, hn⟩)) (q2Idx k) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
              · simp only [List.mem_singleton] at hum; cases hum
                have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨0, hn⟩)) =
                    ([mkN3 (.cy ⟨0, hn⟩)] ++ priv3 (some (.cx ⟨0, hn⟩)) (q1Idx k)) ++
                    mkN3 (targetToNonPad (finToTarget ψ ⟨0, hn⟩)) :: priv3 (some (.cx ⟨0, hn⟩)) (q2Idx k) := by
                  simp [deg3kPref, hlt, List.append_assoc]
                rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        apply hst.2 (mkN3 (.cy ⟨0, hn⟩)) (mkN3 (.cx ⟨0, hn⟩))
        exact ⟨hadj, (by rw [hself]; intro h; cases h),
          (by rw [hself, hy_x, hy_s]; omega), (by rw [hx_y]; omega)⟩
      · simp only [deg3kPref, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with hmem | hmem
        · cases hmem; exact False.elim (hne0 hw)
        · cases hmem; exact hw
    | succ m ih =>
      intro hn
      have hm_lt : m < numTargets ψ := by omega
      have hprev : μ.val (mkN3 (.cx ⟨m, hm_lt⟩)) = mkN3 (.cy ⟨m, hm_lt⟩) := by
        have := congrArg μ.val (ih hm_lt); rw [μ.property] at this; exact this.symm
      have hne_prev : μ.val (mkN3 (.cy ⟨m + 1, hn⟩)) ≠ mkN3 (.cx ⟨m, hm_lt⟩) := by
        intro h
        have h1 := congrArg μ.val h; rw [μ.property, hprev] at h1
        have := congrArg Fin.val (NonPad3k.cy.inj (Sum.inl.inj h1)); dsimp at this; omega
      rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cy ⟨m + 1, hn⟩) with hself | ⟨w, hw, hmem⟩
      · exfalso
        have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 (.cy ⟨m + 1, hn⟩)) (mkN3 (.cx ⟨m + 1, hn⟩)) := by
          change mkN3 (.cx ⟨m + 1, hn⟩) ∈ deg3kPref ψ hm k hk1 (mkN3 (.cy ⟨m + 1, hn⟩)); simp [deg3kPref]
        have hy_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨m + 1, hn⟩)) (mkN3 (.cx ⟨m + 1, hn⟩)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy ⟨m + 1, hn⟩)) =
              ([mkN3 (.cx ⟨m, hm_lt⟩)] ++ priv3 (some (.cy ⟨m + 1, hn⟩)) (q1Idx k)) ++
              mkN3 (.cx ⟨m + 1, hn⟩) :: priv3 (some (.cy ⟨m + 1, hn⟩)) (q2Idx k) := by
            simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hy_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨m + 1, hn⟩)) (mkN3 (.cy ⟨m + 1, hn⟩)) = 2 * k + 1 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3,
            length_q1Idx hk, length_q2Idx hk]; omega
        have hx_y : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx ⟨m + 1, hn⟩)) (mkN3 (.cy ⟨m + 1, hn⟩)) = 1 :=
          deg3kProfile_rank_of_split ψ hm hk1 (pre := []) rfl
        have hx_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cx ⟨m + 1, hn⟩))
            (μ.val (mkN3 (.cx ⟨m + 1, hn⟩))) := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cx ⟨m + 1, hn⟩) with hxs | ⟨u, hu, hum⟩
          · rw [hxs, deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, length_priv3,
              length_q1Idx hk, length_q2Idx hk]; split_ifs <;> simp <;> omega
          · rw [hu]
            simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum
            · cases hum
              have := congrArg μ.val hu; rw [μ.property, hself] at this; cases this
            · split_ifs at hum with hlt
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
                rcases hum with hum | hum <;> cases hum
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨m + 1, hn⟩)) =
                      ([mkN3 (.cy ⟨m + 1, hn⟩)] ++ priv3 (some (.cx ⟨m + 1, hn⟩)) (q1Idx k)) ++
                      mkN3 (targetToNonPad (finToTarget ψ ⟨m + 1, hn⟩)) ::
                      (mkN3 (.cy ⟨m + 2, hlt⟩) :: priv3 (some (.cx ⟨m + 1, hn⟩)) (q2Idx k)) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨m + 1, hn⟩)) =
                      ([mkN3 (.cy ⟨m + 1, hn⟩)] ++ priv3 (some (.cx ⟨m + 1, hn⟩)) (q1Idx k) ++
                       [mkN3 (targetToNonPad (finToTarget ψ ⟨m + 1, hn⟩))]) ++
                      mkN3 (.cy ⟨m + 2, hlt⟩) :: priv3 (some (.cx ⟨m + 1, hn⟩)) (q2Idx k) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
              · simp only [List.mem_singleton] at hum; cases hum
                have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx ⟨m + 1, hn⟩)) =
                    ([mkN3 (.cy ⟨m + 1, hn⟩)] ++ priv3 (some (.cx ⟨m + 1, hn⟩)) (q1Idx k)) ++
                    mkN3 (targetToNonPad (finToTarget ψ ⟨m + 1, hn⟩)) ::
                    priv3 (some (.cx ⟨m + 1, hn⟩)) (q2Idx k) := by
                  simp [deg3kPref, hlt, List.append_assoc]
                rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        apply hst.2 (mkN3 (.cy ⟨m + 1, hn⟩)) (mkN3 (.cx ⟨m + 1, hn⟩))
        exact ⟨hadj, (by rw [hself]; intro h; cases h),
          (by rw [hself, hy_x, hy_s]; omega), (by rw [hx_y]; omega)⟩
      · simp only [deg3kPref, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with hmem | hmem
        · cases hmem; exact False.elim (hne_prev hw)
        · cases hmem; exact hw
  intro j; exact hind j.val j.isLt

private theorem sound_cln_ne_target {ψ : DRFormula}
    {k : ℕ} {μ : Matching (Deg3kV ψ k)}
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j))
    (t : Target3k ψ) :
    μ.val (mkN3 (targetToNonPad t)) ≠ mkN3 (clnOf t) := by
  intro h
  have h1 := congrArg μ.val h
  rw [μ.property] at h1
  have h2 := congrArg μ.val (hch (targetToFin ψ t))
  rw [μ.property] at h2
  dsimp [clnOf] at h1
  rw [← h2] at h1
  cases t <;> simp [targetToNonPad] at h1


/-- Helper: `rank u v = 1` when `v` is the head of `deg3kPref u`. -/
private theorem rk_eq_1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u v : Deg3kV ψ k} {post : List (Deg3kV ψ k)}
    (h : deg3kPref ψ hm k hk u = v :: post) :
    (deg3kProfile ψ hm hk).rank u v = 1 :=
  deg3kProfile_rank_of_split ψ hm hk (pre := []) h

private theorem rk_eq_2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u a v : Deg3kV ψ k} {post : List (Deg3kV ψ k)}
    (h : deg3kPref ψ hm k hk u = a :: v :: post) :
    (deg3kProfile ψ hm hk).rank u v = 2 :=
  deg3kProfile_rank_of_split ψ hm hk (pre := [a]) h

/-- In any `k`-stable matching, `trig 3 = trig 2`, `trig 0 = trig 1`, and `cyc 0 = inv`. -/
private theorem sound_cyc0_inv {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (by omega)) (deg3kProfile ψ hm (by omega)).rank k μ)
    (hpad : PadsLocked3k hm (by omega) μ) :
    μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 .inv := by
  have hk1 : 1 ≤ k := by omega
  have hr0_ney0 := sound_r0_ne_y0 hm hk hst hpad
  -- Common rank facts on R and C_3
  have rk_r3_r0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_r3_r2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨3, by decide⟩)) =
        ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.trig ⟨3, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨2, by decide⟩) :: priv3 (some (.trig ⟨3, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_r3_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have rk_r2_r3 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_r2_c0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨2, by decide⟩)) =
        ([mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨2, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨0, by decide⟩) :: priv3 (some (.trig ⟨2, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_r2_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have rk_r1_c1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_r1_r0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨1, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨0, by decide⟩) :: priv3 (some (.trig ⟨1, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_r1_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have rk_r0_r1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_r0_r3 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨3, by decide⟩) :: (priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++
         [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 none (q1Idx k)) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_r0_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = 3 * k + 1 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have rk_c0_r2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_c0_c1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 2 :=
    rk_eq_2 hm hk1 rfl
  have rk_c0_c2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = k + 2 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩), mkN3 .inv] ++
          priv3 (some (.cyc ⟨0, by decide⟩)) (q1sIdx k)) ++
        mkN3 (.cyc ⟨2, by decide⟩) :: priv3 (some (.cyc ⟨0, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1sIdx hk]; omega
  have rk_c0_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = 2 * k + 2 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1sIdx hk, length_q2Idx hk]; omega
  have rk_c1_c2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_c1_c0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨0, by decide⟩) :: (mkN3 (.trig ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k)) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_c1_r1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = k + 2 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k) ++
         [mkN3 (.cyc ⟨0, by decide⟩)]) ++
        mkN3 (.trig ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_c1_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 2 * k + 2 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have rk_c2_c0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 rfl
  have rk_c2_c1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨2, by decide⟩)) =
        ([mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some (.cyc ⟨2, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨2, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rk_c2_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  -- Step 1: μ r3 = r2
  have hr3_r2 : μ.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨3, by decide⟩) with hself | ⟨w, hw, hmem⟩
    · exfalso
      have hr2_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨2, by decide⟩))
          (μ.val (mkN3 (.trig ⟨2, by decide⟩))) := by
        rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨2, by decide⟩) with h2s | ⟨u, hu, hum⟩
        · rw [h2s, rk_r2_s]; omega
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
          rcases hum with hum | hum <;> cases hum
          · have := congrArg μ.val hu; rw [μ.property, hself] at this; cases this
          · rw [hu, rk_r2_c0]
      apply hst.2 (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩))
      exact ⟨(by change mkN3 (.trig ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨3, by decide⟩)); simp [deg3kPref]),
        (by rw [hself]; intro h; cases h), (by rw [hself, rk_r3_r2, rk_r3_s]; omega), (by rw [rk_r2_r3]; omega)⟩
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with hmem | hmem
      · cases hmem; exfalso
        -- μ r3 = r0 ⇒ μ r0 = r3 ⇒ r0 wants r1 ⇒ μ r1 = c1 ⇒ μ c2 = c0 ⇒ r2 single ⇒ (c0, r2) blocks.
        have hr0 : μ.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
          have := congrArg μ.val hw; rw [μ.property] at this; exact this.symm
        have hr1 : μ.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨1, by decide⟩) with h1s | ⟨u, hu, hum⟩
          · exfalso; apply hst.2 (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩))
            exact ⟨(by change mkN3 (.trig ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
              (by rw [hr0]; intro h; cases h), (by rw [hr0, rk_r0_r1, rk_r0_r3]; omega), (by rw [h1s, rk_r1_r0, rk_r1_s]; omega)⟩
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum <;> cases hum
            · exact hu
            · have := congrArg μ.val hu; rw [μ.property, hr0] at this; cases this
        have hc1 : μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
          have := congrArg μ.val hr1; rw [μ.property] at this; exact this.symm
        have hc2 : μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cyc ⟨2, by decide⟩) with h2s | ⟨u, hu, hum⟩
          · exfalso; apply hst.2 (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩))
            exact ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
              (by rw [hc1]; intro h; cases h), (by rw [hc1, rk_c1_c2, rk_c1_r1]; omega), (by rw [h2s, rk_c2_c1, rk_c2_s]; omega)⟩
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum <;> cases hum
            · exact hu
            · have := congrArg μ.val hu; rw [μ.property, hc1] at this; cases this
        have hc0 : μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
          have := congrArg μ.val hc2; rw [μ.property] at this; exact this.symm
        have hr2s : μ.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨2, by decide⟩) with h2s | ⟨u, hu, hum⟩
          · exact h2s
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum <;> cases hum
            · have := congrArg μ.val hu; rw [μ.property, hw] at this; cases this
            · have := congrArg μ.val hu; rw [μ.property, hc0] at this; cases this
        apply hst.2 (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩))
        exact ⟨(by change mkN3 (.trig ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
          (by rw [hc0]; intro h; cases h), (by rw [hc0, rk_c0_r2, rk_c0_c2]; omega), (by rw [hr2s, rk_r2_c0, rk_r2_s]; omega)⟩
      · cases hmem; exact hw
  -- Step 2: μ r0 = r1 (since r3 wants r0 and μ r0 ≠ r3, y0)
  have hr2 : μ.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
    have := congrArg μ.val hr3_r2; rw [μ.property] at this; exact this.symm
  have hr0_r1 : μ.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.trig ⟨0, by decide⟩) with h0s | ⟨w, hw, hmem⟩
    · exfalso; apply hst.2 (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩))
      exact ⟨(by change mkN3 (.trig ⟨0, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [hr3_r2]; intro h; cases h), (by rw [hr3_r2, rk_r3_r0, rk_r3_r2]; omega), (by rw [h0s, rk_r0_r3, rk_r0_s]; omega)⟩
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with (hmem | hmem) | hmem <;> cases hmem
      · exact hw
      · have := congrArg μ.val hw; rw [μ.property, hr3_r2] at this; cases this
      · exact False.elim (hr0_ney0 hw)
  have hr1 : μ.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    have := congrArg μ.val hr0_r1; rw [μ.property] at this; exact this.symm
  -- Step 3: C_3 is closed off from r1 and r2, so μ c0 = inv.
  by_contra hc0_ne
  have hc0_cases : μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cyc ⟨0, by decide⟩) with h0s | ⟨w, hw, hmem⟩
    · exact Or.inl h0s
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with (hmem | hmem | hmem) | hmem <;> cases hmem
      · have := congrArg μ.val hw; rw [μ.property, hr2] at this; cases this
      · exact Or.inr (Or.inl hw)
      · exact False.elim (hc0_ne hw)
      · exact Or.inr (Or.inr hw)
  have hc1_cases : μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cyc ⟨1, by decide⟩) with h1s | ⟨w, hw, hmem⟩
    · exact Or.inl h1s
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with hmem | hmem | hmem <;> cases hmem
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
      · have := congrArg μ.val hw; rw [μ.property, hr1] at this; cases this
  have hc2_cases : μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) ∨
      μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.cyc ⟨2, by decide⟩) with h2s | ⟨w, hw, hmem⟩
    · exact Or.inl h2s
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with hmem | hmem <;> cases hmem
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
  rcases hc0_cases with h0s | h01 | h02
  · rcases hc1_cases with h1s | h12 | h10
    · apply hst.2 (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩))
      exact ⟨(by change mkN3 (.cyc ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [h0s]; intro h; cases h), (by rw [h0s, rk_c0_c1, rk_c0_s]; omega), (by rw [h1s, rk_c1_c0, rk_c1_s]; omega)⟩
    · have h21 : μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
        have := congrArg μ.val h12; rw [μ.property] at this; exact this.symm
      apply hst.2 (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩))
      exact ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [h0s]; intro h; cases h), (by rw [h0s, rk_c0_c2, rk_c0_s]; omega), (by rw [h21, rk_c2_c0, rk_c2_c1]; omega)⟩
    · have := congrArg μ.val h10; rw [μ.property, h0s] at this; cases this
  · have h10 : μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
      have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
    rcases hc2_cases with h2s | h20 | h21
    · apply hst.2 (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩))
      exact ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [h10]; intro h; cases h), (by rw [h10, rk_c1_c2, rk_c1_c0]; omega), (by rw [h2s, rk_c2_c1, rk_c2_s]; omega)⟩
    · have := congrArg μ.val h20; rw [μ.property, h01] at this; cases this
    · have := congrArg μ.val h21; rw [μ.property, h10] at this; cases this
  · have h20 : μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
      have := congrArg μ.val h02; rw [μ.property] at this; exact this.symm
    rcases hc1_cases with h1s | h12 | h10
    · apply hst.2 (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩))
      exact ⟨(by change mkN3 (.cyc ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [h02]; intro h; cases h), (by rw [h02, rk_c0_c1, rk_c0_c2]; omega), (by rw [h1s, rk_c1_c0, rk_c1_s]; omega)⟩
    · have := congrArg μ.val h12; rw [μ.property, h20] at this; cases this
    · have := congrArg μ.val h10; rw [μ.property, h02] at this; cases this

/-- `μ (toutLast) = tgLast` in any `k`-stable matching. -/
private theorem sound_toutLast {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (by omega)) (deg3kProfile ψ hm (by omega)).rank k μ)
    (hpad : PadsLocked3k hm (by omega) μ)
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j)) :
    μ.val (mkN3 (toutLast3k ψ hm)) = mkN3 (tgLast3k ψ hm) := by
  have hk1 : 1 ≤ k := by omega
  have hc0 := sound_cyc0_inv hm hk hst hpad
  have hinv : μ.val (mkN3 .inv) = mkN3 (.cyc ⟨0, by decide⟩) := by
    have := congrArg μ.val hc0; rw [μ.property] at this; exact this.symm
  have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  have hne_cln := sound_cln_ne_target hch (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩)
  rcases nonpad_partner_mem hm hk1 hst.1 hpad (toutLast3k ψ hm) with hself | ⟨w, hw, hmem⟩
  · exfalso
    have r_inv_tl : (deg3kProfile ψ hm hk1).rank (mkN3 .inv) (mkN3 (toutLast3k ψ hm)) = 1 :=
      rk_eq_1 hm hk1 rfl
    have r_inv_c0 : (deg3kProfile ψ hm hk1).rank (mkN3 .inv) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 .inv) =
          ([mkN3 (toutLast3k ψ hm)] ++ priv3 (some .inv) (q1Idx k)) ++
          mkN3 (.cyc ⟨0, by decide⟩) :: priv3 (some .inv) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have r_tl_inv : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 .inv) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (toutLast3k ψ hm)) =
          ([mkN3 (clnOf (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩))] ++
            priv3 (some (toutLast3k ψ hm)) (q1Idx k) ++ [mkN3 (tgLast3k ψ hm)]) ++
          mkN3 .inv :: priv3 (some (toutLast3k ψ hm)) (q2Idx k) := by
        simp [toutLast3k, tgLast3k, deg3kPref, hnot, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have r_tl_s : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 (toutLast3k ψ hm)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [toutLast3k, deg3kPref, hnot, ↓reduceDIte, ↓reduceIte, List.length_append,
        List.length_cons, List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    apply hst.2 (mkN3 .inv) (mkN3 (toutLast3k ψ hm))
    exact ⟨(by change mkN3 (toutLast3k ψ hm) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
      (by rw [hinv]; intro h; cases h), (by rw [hinv, r_inv_tl, r_inv_c0]; omega),
      (by rw [hself, r_tl_inv, r_tl_s]; omega)⟩
  · simp only [toutLast3k, deg3kPref, hnot, ↓reduceDIte, ↓reduceIte, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with hmem | hmem | hmem
    · cases hmem; exact False.elim (hne_cln hw)
    · cases hmem; exact hw
    · cases hmem; have := congrArg μ.val hw; rw [μ.property, hinv] at this; cases this


private theorem rk_tg3k_tout {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (t : Fin (numGates ψ)) :
    (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 (.tg t)) (mkN3 (.tout t)) = k + 2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg3kPref ψ hm k hk1 (mkN3 (.tg t)) =
      ([mkN3 (chainOut3k ψ hm t),
        mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))] ++
        priv3 (some (.tg t)) (q1Idx k)) ++
      mkN3 (.tout t) :: priv3 (some (.tg t)) (q2Idx k) := by
    simp [deg3kPref, List.append_assoc]
  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega

/-- AND-chain backward soundness in `Deg3kV`: `μ (toutLast) = tgLast` forces `μ (e cl) = gOut3k cl` for all `cl`. -/
private theorem andChain3k_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j))
    (hroot : μ.val (mkN3 (toutLast3k ψ hm)) = mkN3 (tgLast3k ψ hm)) :
    ∀ cl : DRClauseId ψ, μ.val (mkN3 (.e cl)) = mkN3 (gOut3k cl) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hstep : ∀ t : Fin (numGates ψ), μ.val (mkN3 (.tg t)) = mkN3 (.tout t) →
      μ.val (mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))) =
        mkN3 (gOut3k (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)) ∧
      (∀ h0 : t.val = 0,
        μ.val (mkN3 (.e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩))) =
          mkN3 (gOut3k (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩))) ∧
      (∀ hpos : 0 < t.val,
        μ.val (mkN3 (.tg ⟨t.val - 1, by have := t.isLt; omega⟩)) =
          mkN3 (.tout ⟨t.val - 1, by have := t.isLt; omega⟩)) := by
    intro t htg
    have he_force : ∀ (cl : DRClauseId ψ)
        (hpar : parentE3k ψ hm cl = .tg t)
        (hrktg : (deg3kProfile ψ hm hk1).rank (mkN3 (.tg t)) (mkN3 (.e cl)) ≤ 2),
        μ.val (mkN3 (.e cl)) = mkN3 (gOut3k cl) := by
      intro cl hpar hrktg
      by_contra hne
      have hne_cln := sound_cln_ne_target hch (.e cl)
      have hes : μ.val (mkN3 (.e cl)) = mkN3 (.e cl) := by
        rcases nonpad_partner_mem hm hk1 hst.1 hpad (.e cl) with hself | ⟨w, hw, hmem⟩
        · exact hself
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h | h
          · cases h; exact False.elim (hne_cln hw)
          · cases h; rw [hpar] at hw
            have := congrArg μ.val hw; rw [μ.property, htg] at this; cases this
          · cases h; exact False.elim (hne hw)
      have re_par : (deg3kProfile ψ hm hk1).rank (mkN3 (.e cl)) (mkN3 (.tg t)) = k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.e cl)) =
            ([mkN3 (clnOf (.e cl))] ++ priv3 (some (.e cl)) (q1Idx k)) ++
            mkN3 (.tg t) :: (mkN3 (gOut3k cl) :: priv3 (some (.e cl)) (q2Idx k)) := by
          simp [deg3kPref, hpar, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have re_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.e cl)) (mkN3 (.e cl)) = 2 * k + 2 := by
        rw [deg3kProfile_rank_self]
        simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
          length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
      have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 (.e cl)) (mkN3 (.tg t)) := by
        change mkN3 (.tg t) ∈ deg3kPref ψ hm k hk1 (mkN3 (.e cl)); simp [deg3kPref, ← hpar]
      apply hst.2 (mkN3 (.e cl)) (mkN3 (.tg t))
      exact ⟨hadj, (by rw [hes]; intro h; cases h),
        (by rw [hes, re_par, re_s]; omega), (by rw [htg, rk_tg3k_tout hm hk t]; omega)⟩
    refine ⟨?_, ?_, ?_⟩
    · apply he_force
      · unfold parentE3k; dsimp only
        have hnz : (clToFin ψ (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)).val ≠ 0 := by
          rw [clToFin_finToCl_3k]; dsimp; omega
        rw [if_neg hnz]; congr 1; apply Fin.ext; dsimp only; rw [clToFin_finToCl_3k]; exact Nat.add_sub_cancel _ 1
      · have h2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.tg t))
            (mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))) = 2 :=
          rk_eq_2 hm hk1 rfl
        omega
    · intro h0
      apply he_force
      · unfold parentE3k; dsimp only
        have hz : (clToFin ψ (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)).val = 0 := by rw [clToFin_finToCl_3k]
        rw [if_pos hz]; congr 1; apply Fin.ext; exact h0.symm
      · have h1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.tg t))
            (mkN3 (.e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩))) = 1 :=
          rk_eq_1 hm hk1 (post := mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)) ::
            (priv3 (some (.tg t)) (q1Idx k) ++ mkN3 (.tout t) :: priv3 (some (.tg t)) (q2Idx k)))
            (by simp [deg3kPref, chainOut3k, h0])
        omega
    · intro hpos
      let t' : Fin (numGates ψ) := ⟨t.val - 1, by have := t.isLt; omega⟩
      have hlt' : t'.val + 1 < numGates ψ := by dsimp [t']; have := t.isLt; omega
      have htEq : (⟨t'.val + 1, hlt'⟩ : Fin (numGates ψ)) = t := Fin.ext (by dsimp [t']; omega)
      have hne_cln := sound_cln_ne_target hch (.tout t')
      have htout : μ.val (mkN3 (.tout t')) = mkN3 (.tg t') := by
        by_contra hne
        have hts : μ.val (mkN3 (.tout t')) = mkN3 (.tout t') := by
          rcases nonpad_partner_mem hm hk1 hst.1 hpad (.tout t') with hself | ⟨w, hw, hmem⟩
          · exact hself
          · simp only [deg3kPref, hlt', ↓reduceDIte, ↓reduceIte, htEq,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
            rcases hmem with h | h | h
            · cases h; exact False.elim (hne_cln hw)
            · cases h; have := congrArg μ.val hw; rw [μ.property, htg] at this
              have h1 := congrArg Fin.val (NonPad3k.tout.inj (Sum.inl.inj this))
              dsimp [t'] at h1; omega
            · cases h; exact False.elim (hne hw)
        have rt_tg : (deg3kProfile ψ hm hk1).rank (mkN3 (.tout t')) (mkN3 (.tg t)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.tout t')) =
              ([mkN3 (clnOf (.tout t'))] ++ priv3 (some (.tout t')) (q1Idx k)) ++
              mkN3 (.tg t) :: (mkN3 (.tg t') :: priv3 (some (.tout t')) (q2Idx k)) := by
            simp [deg3kPref, hlt', htEq, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have rt_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.tout t')) (mkN3 (.tout t')) = 2 * k + 2 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, hlt', ↓reduceDIte, ↓reduceIte, List.length_append, List.length_cons,
            List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        have rtg_t' : (deg3kProfile ψ hm hk1).rank (mkN3 (.tg t)) (mkN3 (.tout t')) = 1 := by
          have hnz : t.val ≠ 0 := by omega
          exact rk_eq_1 hm hk1 (post := mkN3 (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)) ::
            (priv3 (some (.tg t)) (q1Idx k) ++ mkN3 (.tout t) :: priv3 (some (.tg t)) (q2Idx k)))
            (by simp [deg3kPref, chainOut3k, hnz, t'])
        have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 (.tout t')) (mkN3 (.tg t)) := by
          change mkN3 (.tg t) ∈ deg3kPref ψ hm k hk1 (mkN3 (.tout t')); simp [deg3kPref, hlt', htEq]
        apply hst.2 (mkN3 (.tout t')) (mkN3 (.tg t))
        exact ⟨hadj, (by rw [hts]; intro h; cases h),
          (by rw [hts, rt_tg, rt_s]; omega), (by rw [htg, rtg_t', rk_tg3k_tout hm hk t]; omega)⟩
      have := congrArg μ.val htout; rw [μ.property] at this; exact this.symm
  have hall_tg : ∀ (d : ℕ) (t : Fin (numGates ψ)), (numGates ψ - 1) - t.val = d →
      μ.val (mkN3 (.tg t)) = mkN3 (.tout t) := by
    intro d; induction d with
    | zero =>
      intro t hd
      have ht : t = ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ := by
        apply Fin.ext; dsimp only; have := t.isLt; omega
      rw [ht]; have := congrArg μ.val hroot; rw [μ.property] at this; exact this.symm
    | succ d ih =>
      intro t hd
      have hlt : t.val + 1 < numGates ψ := by have := t.isLt; omega
      let t1 : Fin (numGates ψ) := ⟨t.val + 1, hlt⟩
      have htg1 := ih t1 (by dsimp [t1]; omega)
      have hprev := (hstep t1 htg1).2.2 (by dsimp [t1]; omega)
      have htEq : (⟨t1.val - 1, by have := t1.isLt; omega⟩ : Fin (numGates ψ)) = t :=
        Fin.ext (by dsimp [t1])
      rwa [htEq] at hprev
  intro cl
  let i := clToFin ψ cl
  have hcl : finToCl ψ i = cl := finToCl_clToFin_3k ψ cl
  rw [← hcl]
  by_cases hi0 : i.val = 0
  · have hiEq : i = ⟨0, by dsimp [numCl]; omega⟩ := Fin.ext hi0
    rw [hiEq]
    exact (hstep ⟨0, by dsimp [numGates, numCl]; omega⟩ (hall_tg _ _ rfl)).2.1 rfl
  · let t : Fin (numGates ψ) := ⟨i.val - 1, by have := i.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩
    have hiEq : i = ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ :=
      Fin.ext (by dsimp [t]; omega)
    rw [hiEq]
    exact (hstep t (hall_tg _ t rfl)).1


/-- Generic soundness of a 2-input OR gadget `(sL, sR, m, g, out)` in `Deg3kV`. -/
private theorem twoOr3k_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    {sL sR pL pR m g out : NonPad3k ψ}
    (hneLR : sL ≠ sR)
    (hadjL : (deg3kGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkN3 sL) (mkN3 g))
    (hadjR : (deg3kGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkN3 sR) (mkN3 g))
    (hnbL : ∀ w : NonPad3k ψ, mkN3 w ∈ deg3kPref ψ hm k (Nat.le_of_succ_le hk) (mkN3 sL) →
      w = pL ∨ w = m ∨ w = g)
    (hnbR : ∀ w : NonPad3k ψ, mkN3 w ∈ deg3kPref ψ hm k (Nat.le_of_succ_le hk) (mkN3 sR) →
      w = pR ∨ w = m ∨ w = g)
    (hmuG : μ.val (mkN3 g) = mkN3 out) (hneOL : out ≠ sL) (hneOR : out ≠ sR)
    (hrkLG : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 sL) (mkN3 g) = k + 2)
    (hrkLS : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 sL) (mkN3 sL) = 2 * k + 2)
    (hrkRG : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 sR) (mkN3 g) = k + 2)
    (hrkRS : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 sR) (mkN3 sR) = 2 * k + 2)
    (hrkGL : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 g) (mkN3 sL) ≤ 2)
    (hrkGR : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 g) (mkN3 sR) ≤ 2)
    (hrkGO : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 g) (mkN3 out) = k + 2) :
    μ.val (mkN3 sL) = mkN3 pL ∨ μ.val (mkN3 sR) = mkN3 pR := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  by_contra hneither; push_neg at hneither; rcases hneither with ⟨hnL, hnR⟩
  have hLm : μ.val (mkN3 sL) = mkN3 sL ∨ μ.val (mkN3 sL) = mkN3 m := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad sL with hs | ⟨w, hw, hmem⟩
    · exact Or.inl hs
    · rcases hnbL w hmem with rfl | rfl | rfl
      · exact False.elim (hnL hw)
      · exact Or.inr hw
      · have := congrArg μ.val hw; rw [μ.property, hmuG] at this
        exact False.elim (hneOL (Sum.inl.inj this.symm))
  have hRm : μ.val (mkN3 sR) = mkN3 sR ∨ μ.val (mkN3 sR) = mkN3 m := by
    rcases nonpad_partner_mem hm hk1 hst.1 hpad sR with hs | ⟨w, hw, hmem⟩
    · exact Or.inl hs
    · rcases hnbR w hmem with rfl | rfl | rfl
      · exact False.elim (hnR hw)
      · exact Or.inr hw
      · have := congrArg μ.val hw; rw [μ.property, hmuG] at this
        exact False.elim (hneOR (Sum.inl.inj this.symm))
  rcases hLm with hLs | hLm
  · apply hst.2 (mkN3 sL) (mkN3 g)
    exact ⟨hadjL, (by rw [hLs]; exact (deg3kGraph ψ hm hk1).ne_of_adj hadjL),
      (by rw [hLs, hrkLG, hrkLS]; omega), (by rw [hmuG, hrkGO]; omega)⟩
  · rcases hRm with hRs | hRm
    · apply hst.2 (mkN3 sR) (mkN3 g)
      exact ⟨hadjR, (by rw [hRs]; exact (deg3kGraph ψ hm hk1).ne_of_adj hadjR),
        (by rw [hRs, hrkRG, hrkRS]; omega), (by rw [hmuG, hrkGO]; omega)⟩
    · have h1 := congrArg μ.val hLm; rw [μ.property] at h1
      have h2 := congrArg μ.val hRm; rw [μ.property, ← h1] at h2
      exact hneLR (Sum.inl.inj h2.symm)

/-- Clause OR-gadget soundness: `μ (e cl) = gOut3k cl` forces some slot of `cl` to match its port. -/
private theorem clause3k_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (cl : DRClauseId ψ) (he : μ.val (mkN3 (.e cl)) = mkN3 (gOut3k cl)) :
    μ.val (mkN3 (.s0 cl)) = mkN3 (port3k0 ψ cl) ∨
    μ.val (mkN3 (.s1 cl)) = mkN3 (port3k1 ψ cl) ∨
    ∃ c : Fin ψ.clauses.length, cl = Sum.inl c ∧ μ.val (mkN3 (.s2 c)) = mkN3 (port3k2 ψ c) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hrk_s0 : ∀ cl', (deg3kProfile ψ hm hk1).rank (mkN3 (.s0 cl')) (mkN3 (.gA cl')) = k + 2 := by
    intro cl'
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s0 cl')) =
        ([mkN3 (port3k0 ψ cl'), mkN3 (.mA cl')] ++ priv3 (some (.s0 cl')) (q1Idx k)) ++
        mkN3 (.gA cl') :: priv3 (some (.s0 cl')) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hrk_s1 : ∀ cl', (deg3kProfile ψ hm hk1).rank (mkN3 (.s1 cl')) (mkN3 (.gA cl')) = k + 2 := by
    intro cl'
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s1 cl')) =
        ([mkN3 (port3k1 ψ cl'), mkN3 (.mA cl')] ++ priv3 (some (.s1 cl')) (q1Idx k)) ++
        mkN3 (.gA cl') :: priv3 (some (.s1 cl')) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hrk_gA : ∀ cl', (deg3kProfile ψ hm hk1).rank (mkN3 (.gA cl'))
      (mkN3 (match cl' with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y))) = k + 2 := by
    intro cl'
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.gA cl')) =
        ([mkN3 (.s0 cl'), mkN3 (.s1 cl')] ++ priv3 (some (.gA cl')) (q1Idx k)) ++
        mkN3 (match cl' with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)) ::
          priv3 (some (.gA cl')) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hrk_slot_s : ∀ (u : NonPad3k ψ),
      (u = .s0 cl ∨ u = .s1 cl ∨ (∃ c, u = .sA c) ∨ (∃ c, u = .s2 c)) →
      (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 u) = 2 * k + 2 := by
    intro u hu
    rcases hu with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      (rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
        List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega)
  have hGA : ∀ (cl' : DRClauseId ψ), cl' = cl →
      μ.val (mkN3 (.gA cl')) = mkN3 (match cl' with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)) →
      μ.val (mkN3 (.s0 cl')) = mkN3 (port3k0 ψ cl') ∨ μ.val (mkN3 (.s1 cl')) = mkN3 (port3k1 ψ cl') := by
    intro cl' hEq hgA; subst hEq
    have hnb0 : ∀ w, mkN3 w ∈ deg3kPref ψ hm k hk1 (mkN3 (.s0 cl')) →
        w = port3k0 ψ cl' ∨ w = .mA cl' ∨ w = .gA cl' := by
      intro w hw; simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hw
      rcases hw with (h | h) | h <;> (cases h; simp)
    have hnb1 : ∀ w, mkN3 w ∈ deg3kPref ψ hm k hk1 (mkN3 (.s1 cl')) →
        w = port3k1 ψ cl' ∨ w = .mA cl' ∨ w = .gA cl' := by
      intro w hw; simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hw
      rcases hw with (h | h) | h <;> (cases h; simp)
    have hadj0 : (deg3kGraph ψ hm hk1).Adj (mkN3 (.s0 cl')) (mkN3 (.gA cl')) := by
      change mkN3 (.gA cl') ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]
    have hadj1 : (deg3kGraph ψ hm hk1).Adj (mkN3 (.s1 cl')) (mkN3 (.gA cl')) := by
      change mkN3 (.gA cl') ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]
    have h1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.gA cl')) (mkN3 (.s0 cl')) = 1 := rk_eq_1 hm hk1 rfl
    have h2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.gA cl')) (mkN3 (.s1 cl')) = 2 := rk_eq_2 hm hk1 rfl
    rcases cl' with c | y
    · exact twoOr3k_sound hm hk hst hpad (by intro h; cases h) hadj0 hadj1 hnb0 hnb1 hgA
        (by intro h; cases h) (by intro h; cases h) (hrk_s0 _) (hrk_slot_s _ (Or.inl rfl))
        (hrk_s1 _) (hrk_slot_s _ (Or.inr (Or.inl rfl))) (by omega) (by omega) (hrk_gA _)
    · exact twoOr3k_sound hm hk hst hpad (by intro h; cases h) hadj0 hadj1 hnb0 hnb1 hgA
        (by intro h; cases h) (by intro h; cases h) (hrk_s0 _) (hrk_slot_s _ (Or.inl rfl))
        (hrk_s1 _) (hrk_slot_s _ (Or.inr (Or.inl rfl))) (by omega) (by omega) (hrk_gA _)
  rcases cl with c | y
  · have hgB : μ.val (mkN3 (.gB c)) = mkN3 (.e (Sum.inl c)) := by
      have := congrArg μ.val he; rw [μ.property] at this; exact this.symm
    have hrk_sA : (deg3kProfile ψ hm hk1).rank (mkN3 (.sA c)) (mkN3 (.gB c)) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.sA c)) =
          ([mkN3 (.gA (Sum.inl c)), mkN3 (.mB c)] ++ priv3 (some (.sA c)) (q1Idx k)) ++
          mkN3 (.gB c) :: priv3 (some (.sA c)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hrk_s2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.s2 c)) (mkN3 (.gB c)) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s2 c)) =
          ([mkN3 (port3k2 ψ c), mkN3 (.mB c)] ++ priv3 (some (.s2 c)) (q1Idx k)) ++
          mkN3 (.gB c) :: priv3 (some (.s2 c)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hrk_gB : (deg3kProfile ψ hm hk1).rank (mkN3 (.gB c)) (mkN3 (.e (Sum.inl c))) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.gB c)) =
          ([mkN3 (.sA c), mkN3 (.s2 c)] ++ priv3 (some (.gB c)) (q1Idx k)) ++
          mkN3 (.e (Sum.inl c)) :: priv3 (some (.gB c)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have h1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.gB c)) (mkN3 (.sA c)) = 1 := rk_eq_1 hm hk1 rfl
    have h2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.gB c)) (mkN3 (.s2 c)) = 2 := rk_eq_2 hm hk1 rfl
    have hB_or := twoOr3k_sound (sL := .sA c) (sR := .s2 c) (m := .mB c) (g := .gB c)
      (out := .e (Sum.inl c)) (pL := .gA (Sum.inl c)) (pR := port3k2 ψ c) hm hk hst hpad
      (by intro h; cases h)
      (by change mkN3 (.gB c) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref])
      (by change mkN3 (.gB c) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref])
      (fun w hw => by simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hw; rcases hw with (h | h) | h <;> (cases h; simp))
      (fun w hw => by simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hw; rcases hw with (h | h) | h <;> (cases h; simp))
      hgB (by intro h; cases h) (by intro h; cases h)
      hrk_sA (hrk_slot_s _ (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))
      hrk_s2 (hrk_slot_s _ (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))))
      (by omega) (by omega) hrk_gB
    rcases hB_or with hsA | hs2
    · have hgA : μ.val (mkN3 (.gA (Sum.inl c))) = mkN3 (.sA c) := by
        have := congrArg μ.val hsA; rw [μ.property] at this; exact this.symm
      rcases hGA (Sum.inl c) rfl hgA with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨c, rfl, hs2⟩)
  · have hgA : μ.val (mkN3 (.gA (Sum.inr y))) = mkN3 (.e (Sum.inr y)) := by
      have := congrArg μ.val he; rw [μ.property] at this; exact this.symm
    rcases hGA (Sum.inr y) rfl hgA with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)


/-- Wire soundness for `(p1, q1)`: if `q1 y` matches its positive slot, `p1 y` must match `a1 y`. -/
private theorem wire3k_q1_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j))
    (y : DROcc ψ) (hq1 : μ.val (mkN3 (.q1 y)) = mkN3 (slotVert3k (posActSlot0 ψ y))) :
    μ.val (mkN3 (.p1 y)) = mkN3 (.a1 y) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hne_cln := sound_cln_ne_target hch (.p1 y)
  rcases nonpad_partner_mem hm hk1 hst.1 hpad (.p1 y) with hself | ⟨w, hw, hmem⟩
  · exfalso
    have rq_p : (deg3kProfile ψ hm hk1).rank (mkN3 (.q1 y)) (mkN3 (.p1 y)) = 1 := rk_eq_1 hm hk1 rfl
    have rq_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.q1 y)) (mkN3 (slotVert3k (posActSlot0 ψ y))) = k + 1 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.q1 y)) =
          ([mkN3 (.p1 y)] ++ priv3 (some (.q1 y)) (q1Idx k)) ++
          mkN3 (slotVert3k (posActSlot0 ψ y)) :: priv3 (some (.q1 y)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have rp_q : (deg3kProfile ψ hm hk1).rank (mkN3 (.p1 y)) (mkN3 (.q1 y)) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.p1 y)) =
          ([mkN3 (clnOf (.p1 y))] ++ priv3 (some (.p1 y)) (q1Idx k) ++ [mkN3 (.a1 y)]) ++
          mkN3 (.q1 y) :: priv3 (some (.p1 y)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have rp_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.p1 y)) (mkN3 (.p1 y)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    apply hst.2 (mkN3 (.q1 y)) (mkN3 (.p1 y))
    exact ⟨(by change mkN3 (.p1 y) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
      (by rw [hq1]; rcases y with ⟨cy, jy⟩; fin_cases jy <;> intro h <;> cases h),
      (by rw [hq1, rq_p, rq_s]; omega), (by rw [hself, rp_q, rp_s]; omega)⟩
  · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h | h
    · cases h; exact False.elim (hne_cln hw)
    · cases h; exact hw
    · cases h; have := congrArg μ.val hw; rw [μ.property, hq1] at this
      rcases y with ⟨cy, jy⟩; fin_cases jy <;> cases this

/-- Wire soundness for `(p2, q2)`: if `q2 y` matches its positive slot, `p2 y` must match `a2 y`. -/
private theorem wire3k_q2_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j))
    (y : DROcc ψ) (hq2 : μ.val (mkN3 (.q2 y)) = mkN3 (slotVert3k (posActSlot1 ψ y))) :
    μ.val (mkN3 (.p2 y)) = mkN3 (.a2 y) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hne_cln := sound_cln_ne_target hch (.p2 y)
  rcases nonpad_partner_mem hm hk1 hst.1 hpad (.p2 y) with hself | ⟨w, hw, hmem⟩
  · exfalso
    have rq_p : (deg3kProfile ψ hm hk1).rank (mkN3 (.q2 y)) (mkN3 (.p2 y)) = 1 := rk_eq_1 hm hk1 rfl
    have rq_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.q2 y)) (mkN3 (slotVert3k (posActSlot1 ψ y))) = k + 1 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.q2 y)) =
          ([mkN3 (.p2 y)] ++ priv3 (some (.q2 y)) (q1Idx k)) ++
          mkN3 (slotVert3k (posActSlot1 ψ y)) :: priv3 (some (.q2 y)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have rp_q : (deg3kProfile ψ hm hk1).rank (mkN3 (.p2 y)) (mkN3 (.q2 y)) = k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.p2 y)) =
          ([mkN3 (clnOf (.p2 y))] ++ priv3 (some (.p2 y)) (q1Idx k) ++ [mkN3 (.a2 y)]) ++
          mkN3 (.q2 y) :: priv3 (some (.p2 y)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have rp_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.p2 y)) (mkN3 (.p2 y)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    apply hst.2 (mkN3 (.q2 y)) (mkN3 (.p2 y))
    exact ⟨(by change mkN3 (.p2 y) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
      (by rw [hq2]; unfold slotVert3k posActSlot1; split_ifs <;> intro h <;> cases h),
      (by rw [hq2, rq_p, rq_s]; omega), (by rw [hself, rp_q, rp_s]; omega)⟩
  · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
    rcases hmem with h | h | h
    · cases h; exact False.elim (hne_cln hw)
    · cases h; exact hw
    · cases h; have := congrArg μ.val hw; rw [μ.property, hq2] at this
      unfold slotVert3k posActSlot1 at this; split_ifs at this <;> cases this

/-- 7-path consistency: if `a0 y` matches its negative slot, then `a1 y ≠ p1 y` and `a2 y ≠ p2 y`. -/
private theorem sevenPath3k_consistent {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg3kV ψ k)}
    (hst : IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (hch : ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j))
    (y : DROcc ψ) (ha0 : μ.val (mkN3 (.a0 y)) = mkN3 (slotVert3k (negActSlot ψ y))) :
    μ.val (mkN3 (.a1 y)) ≠ mkN3 (.p1 y) ∧ μ.val (mkN3 (.a2 y)) ≠ mkN3 (.p2 y) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ha0_neg : (deg3kProfile ψ hm hk1).rank (mkN3 (.a0 y)) (mkN3 (slotVert3k (negActSlot ψ y))) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.a0 y)) =
        ([mkN3 (.b0 y)] ++ priv3 (some (.a0 y)) (q1Idx k)) ++
        mkN3 (slotVert3k (negActSlot ψ y)) :: priv3 (some (.a0 y)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hb0_a1 : μ.val (mkN3 (.b0 y)) = mkN3 (.a1 y) := by
    have hne_cln := sound_cln_ne_target hch (.b0 y)
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.b0 y) with hself | ⟨w, hw, hmem⟩
    · exfalso
      have rb0_a0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.b0 y)) (mkN3 (.a0 y)) = k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.b0 y)) =
            ([mkN3 (clnOf (.b0 y))] ++ priv3 (some (.b0 y)) (q1Idx k)) ++
            mkN3 (.a0 y) :: (mkN3 (.a1 y) :: priv3 (some (.b0 y)) (q2Idx k)) := by
          simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have rb0_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.b0 y)) (mkN3 (.b0 y)) = 2 * k + 2 := by
        rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
          List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
      apply hst.2 (mkN3 (.a0 y)) (mkN3 (.b0 y))
      exact ⟨(by change mkN3 (.b0 y) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [ha0]; unfold slotVert3k negActSlot; split_ifs <;> intro h <;> cases h),
        (by rw [ha0, ha0_neg, rk_eq_1 hm hk1 rfl]; omega),
        (by rw [hself, rb0_a0, rb0_s]; omega)⟩
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h | h
      · cases h; exact False.elim (hne_cln hw)
      · cases h; have := congrArg μ.val hw; rw [μ.property, ha0] at this
        unfold slotVert3k negActSlot at this; split_ifs at this <;> cases this
      · cases h; exact hw
  have ha1_b0 : μ.val (mkN3 (.a1 y)) = mkN3 (.b0 y) := by
    have := congrArg μ.val hb0_a1; rw [μ.property] at this; exact this.symm
  have hb1_a2 : μ.val (mkN3 (.b1 y)) = mkN3 (.a2 y) := by
    have hne_cln := sound_cln_ne_target hch (.b1 y)
    rcases nonpad_partner_mem hm hk1 hst.1 hpad (.b1 y) with hself | ⟨w, hw, hmem⟩
    · exfalso
      have ra1_b0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.a1 y)) (mkN3 (.b0 y)) = k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.a1 y)) =
            ([mkN3 (.b1 y), mkN3 (.p1 y)] ++ priv3 (some (.a1 y)) (q1sIdx k)) ++
            mkN3 (.b0 y) :: priv3 (some (.a1 y)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1sIdx hk]; omega
      have rb1_a1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.b1 y)) (mkN3 (.a1 y)) = k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.b1 y)) =
            ([mkN3 (clnOf (.b1 y))] ++ priv3 (some (.b1 y)) (q1Idx k)) ++
            mkN3 (.a1 y) :: (mkN3 (.a2 y) :: priv3 (some (.b1 y)) (q2Idx k)) := by
          simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have rb1_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.b1 y)) (mkN3 (.b1 y)) = 2 * k + 2 := by
        rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
          List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
      apply hst.2 (mkN3 (.a1 y)) (mkN3 (.b1 y))
      exact ⟨(by change mkN3 (.b1 y) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
        (by rw [ha1_b0]; intro h; cases h),
        (by rw [ha1_b0, ra1_b0, rk_eq_1 hm hk1 rfl]; omega),
        (by rw [hself, rb1_a1, rb1_s]; omega)⟩
    · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h | h
      · cases h; exact False.elim (hne_cln hw)
      · cases h; have := congrArg μ.val hw; rw [μ.property, ha1_b0] at this; cases this
      · cases h; exact hw
  have ha2_b1 : μ.val (mkN3 (.a2 y)) = mkN3 (.b1 y) := by
    have := congrArg μ.val hb1_a2; rw [μ.property] at this; exact this.symm
  exact ⟨(by rw [ha1_b0]; intro h; cases h), (by rw [ha2_b1]; intro h; cases h)⟩

/-- Full soundness: existence of a `k`-stable matching implies `Exact21Satisfiable ψ`. -/
private theorem sound_exact21_of_isKStable {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k)
    (hex : ∃ μ : Matching (Deg3kV ψ k),
      IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ) :
    Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ := by
  classical
  rcases hex with ⟨μ, hst⟩
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hpad := padsLocked3k_of_isKStable hm hk1 hst
  have hch := sound_chain_closed hm hk hst hpad
  have hroot := sound_toutLast hm hk hst hpad hch
  have hall_e := andChain3k_sound hm hk hst hpad hch hroot
  let β : DROcc ψ → Bool := fun y => !(decide (μ.val (mkN3 (.a0 y)) = mkN3 (slotVert3k (negActSlot ψ y))))
  have hβ_q1 : ∀ y : DROcc ψ, μ.val (mkN3 (.q1 y)) = mkN3 (slotVert3k (posActSlot0 ψ y)) → β y = true := by
    intro y hq1; dsimp only [β]
    by_cases h0 : μ.val (mkN3 (.a0 y)) = mkN3 (slotVert3k (negActSlot ψ y))
    · have hp1 := wire3k_q1_sound hm hk hst hpad hch y hq1
      have ha1 : μ.val (mkN3 (.a1 y)) = mkN3 (.p1 y) := by
        have := congrArg μ.val hp1; rw [μ.property] at this; exact this.symm
      exact False.elim ((sevenPath3k_consistent hm hk hst hpad hch y h0).1 ha1)
    · simp [h0]
  have hβ_q2 : ∀ y : DROcc ψ, μ.val (mkN3 (.q2 y)) = mkN3 (slotVert3k (posActSlot1 ψ y)) → β y = true := by
    intro y hq2; dsimp only [β]
    by_cases h0 : μ.val (mkN3 (.a0 y)) = mkN3 (slotVert3k (negActSlot ψ y))
    · have hp2 := wire3k_q2_sound hm hk hst hpad hch y hq2
      have ha2 : μ.val (mkN3 (.a2 y)) = mkN3 (.p2 y) := by
        have := congrArg μ.val hp2; rw [μ.property] at this; exact this.symm
      exact False.elim ((sevenPath3k_consistent hm hk hst hpad hch y h0).2 ha2)
    · simp [h0]
  have hβ_a0 : ∀ y : DROcc ψ, μ.val (mkN3 (.a0 y)) = mkN3 (slotVert3k (negActSlot ψ y)) → β y = false := by
    intro y h0; simp [β, h0]
  refine ⟨β, fun cl => ?_⟩
  rcases clause3k_sound hm hk hst hpad cl (hall_e cl) with h0 | h1 | ⟨c, rfl, h2⟩
  · rcases cl with c | y
    · refine ⟨⟨0, by decide⟩, (c, ⟨0, by decide⟩), true, rfl, ?_⟩
      apply hβ_q1; have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
    · refine ⟨⟨0, by decide⟩, y, !Roommates.Complexity.DegreeRestrictions.signOf ψ y, rfl, ?_⟩
      have hsym : μ.val (mkN3 (port3k0 ψ (Sum.inr y))) = mkN3 (.s0 (Sum.inr y)) := by
        have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
      · simp only [Bool.not_false]; apply hβ_q2; simpa [port3k0, posActSlot1, slotVert3k, hs] using hsym
      · simp only [Bool.not_true]; apply hβ_a0; simpa [port3k0, negActSlot, slotVert3k, hs] using hsym
  · rcases cl with c | y
    · refine ⟨⟨1, by decide⟩, (c, ⟨1, by decide⟩), true, rfl, ?_⟩
      apply hβ_q1; have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
    · let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      refine ⟨⟨1, by decide⟩, ny, Roommates.Complexity.DegreeRestrictions.signOf ψ ny, rfl, ?_⟩
      have hsym : μ.val (mkN3 (port3k1 ψ (Sum.inr y))) = mkN3 (.s1 (Sum.inr y)) := by
        have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ ny
      · apply hβ_a0; simpa [port3k1, ny, negActSlot, slotVert3k, hs,
          Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc] using hsym
      · apply hβ_q2; simpa [port3k1, ny, posActSlot1, slotVert3k, hs,
          Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc] using hsym
  · refine ⟨⟨2, by decide⟩, (c, ⟨2, by decide⟩), true, rfl, ?_⟩
    apply hβ_q1; have := congrArg μ.val h2; rw [μ.property] at this; exact this.symm


/- ## Section 5: Completeness (`Exact21Satisfiable → WeakConverges`) -/

private theorem padsLocked3k_of_blockingMove_nonpad {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hpad : PadsLocked3k hm hk μ) (u v : NonPad3k ψ)
    (hbp : IsKBlockingPair (deg3kGraph ψ hm hk) (deg3kProfile ψ hm hk).rank k μ (mkN3 u) (mkN3 v)) :
    PadsLocked3k hm hk (blockingMove μ ((deg3kGraph ψ hm hk).ne_of_adj hbp.1) hbp.2.1) := by
  have hkeep : ∀ (o : PadOwner3k ψ) (p : LocalPad k),
      (blockingMove μ ((deg3kGraph ψ hm hk).ne_of_adj hbp.1) hbp.2.1).val (mkP3 o p) =
      μ.val (mkP3 o p) := by
    intro o p
    rcases partner_nonpad_of_padsLocked3k hm hk hpad u with ⟨wu, hwu⟩
    rcases partner_nonpad_of_padsLocked3k hm hk hpad v with ⟨wv, hwv⟩
    change blockingMoveFun μ (mkN3 u) (mkN3 v) (mkP3 o p) = μ.val (mkP3 o p)
    unfold blockingMoveFun
    have h1 : mkP3 o p ≠ mkN3 u := by intro h; cases h
    have h2 : mkP3 o p ≠ mkN3 v := by intro h; cases h
    have h3 : ¬ (mkP3 o p = μ.val (mkN3 u) ∨ mkP3 o p = μ.val (mkN3 v)) := by
      rw [hwu, hwv]; rintro (h | h) <;> cases h
    rw [if_neg h1, if_neg h2, if_neg h3]
  refine ⟨fun o p => ?_, fun o p q hb => ?_⟩
  · rw [hkeep o p]; exact hpad.1 o p
  · have hp := hkeep o p; have hq := hkeep o q
    exact hpad.2 o p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1,
      by rw [← hq]; exact hb.2.2.2⟩

private theorem bm_val_left {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) :
    (blockingMove μ huv hmu).val u = v := by
  change blockingMoveFun μ u v u = v; simp [blockingMoveFun]

private theorem bm_val_right {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) :
    (blockingMove μ huv hmu).val v = u := by
  change blockingMoveFun μ u v v = u; simp [blockingMoveFun, huv.symm]

private theorem bm_val_old_left {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) (hnu : μ.val u ≠ u) :
    (blockingMove μ huv hmu).val (μ.val u) = μ.val u := by
  change blockingMoveFun μ u v (μ.val u) = μ.val u
  simp [blockingMoveFun, hnu, hmu]

private theorem bm_val_old_right {α : Type*} [DecidableEq α] {μ : Matching α} {u v : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v) (hnv : μ.val v ≠ v) :
    (blockingMove μ huv hmu).val (μ.val v) = μ.val v := by
  have h1 : μ.val v ≠ u := fun h => hmu (by rw [← h, μ.property])
  change blockingMoveFun μ u v (μ.val v) = μ.val v
  simp [blockingMoveFun, h1, hnv]

private theorem bm_val_other {α : Type*} [DecidableEq α] {μ : Matching α} {u v w : α}
    (huv : u ≠ v) (hmu : μ.val u ≠ v)
    (hw1 : w ≠ u) (hw2 : w ≠ v) (hw3 : w ≠ μ.val u) (hw4 : w ≠ μ.val v) :
    (blockingMove μ huv hmu).val w = μ.val w := by
  change blockingMoveFun μ u v w = μ.val w
  simp [blockingMoveFun, hw1, hw2, hw3, hw4]

/-- Predicate: every chain unit `(cy j, cx j)` is matched. -/
private def ChainClosed3k {ψ : DRFormula} {k : ℕ} (μ : Matching (Deg3kV ψ k)) : Prop :=
  ∀ j : Fin (numTargets ψ), μ.val (mkN3 (.cy j)) = mkN3 (.cx j)

/-- Predicate: trigger + 3-cycle are in the active reset state `{(trig 0, trig 1), (trig 2, trig 3), (cyc 0, cyc 2)}`, `cyc 1` single. -/
private def PumpState3k {ψ : DRFormula} {k : ℕ} (μ : Matching (Deg3kV ψ k)) : Prop :=
  μ.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
  μ.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
  μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∧
  μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩)

/-- Predicate: trigger + 3-cycle + inverter are in the quiet state `{(trig 0, trig 1), (trig 2, trig 3), (cyc 0, inv), (cyc 1, cyc 2)}`. -/
private def QuietState3k {ψ : DRFormula} {k : ℕ} (μ : Matching (Deg3kV ψ k)) : Prop :=
  μ.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
  μ.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
  μ.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 .inv ∧
  μ.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩)

/-- Stage 2a: close the entire reset chain `cy j = cx j` for all `j : Fin (numTargets ψ)`. -/
private theorem stage2a_close_chain {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  -- Step 0: ensure `μ r0 ≠ cy 0` by firing `(r0, r3)` if needed.
  have hstep0 : ∃ μa : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μa ∧
      PadsLocked3k hm hk1 μa ∧
      μa.val (mkN3 (.trig ⟨0, by decide⟩)) ≠ mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) := by
    by_cases hr0 : μ₀.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)
    · have hr0_y0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩))
          (mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)) = 2 * k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
            ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
             [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k)) ++
            mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) :: priv3 none (q1Idx k) := by
          simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3,
          length_q1Idx hk, length_q2Idx hk]; omega
      have hr0_r3 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = k + 1 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
            ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k)) ++
            mkN3 (.trig ⟨3, by decide⟩) :: (priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++
             [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 none (q1Idx k)) := by
          simp [deg3kPref, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have hr3_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨3, by decide⟩))
          (μ₀.val (mkN3 (.trig ⟨3, by decide⟩))) := by
        rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.trig ⟨3, by decide⟩) with hself | ⟨w, hw, hmem⟩
        · rw [hself, deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
            List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, hr0] at this; cases this
          · rw [hw]
            have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨3, by decide⟩)) =
                ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.trig ⟨3, by decide⟩)) (q1Idx k)) ++
                mkN3 (.trig ⟨2, by decide⟩) :: priv3 (some (.trig ⟨3, by decide⟩)) (q2Idx k) := by
              simp [deg3kPref, List.append_assoc]
            rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
            simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
          (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) :=
        ⟨(by change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         (by rw [hr0]; intro h; cases h),
         (by rw [hr0, hr0_r3, hr0_y0]; omega),
         (by rw [rk_eq_1 hm hk1 rfl]; omega)⟩
      let μa := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp, ?_⟩
      rw [bm_val_left]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hr0⟩
  rcases hstep0 with ⟨μa, hra, hpada, hr0_ne⟩
  -- Step 1..L: inductively close `(cy i, cx i)` for `i < n` without breaking earlier pairs.
  have hind : ∀ n : ℕ, n ≤ numTargets ψ →
      ∃ μ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa μ ∧
        PadsLocked3k hm hk1 μ ∧
        (∀ i : Fin (numTargets ψ), i.val < n → μ.val (mkN3 (.cy i)) = mkN3 (.cx i)) ∧
        (n = 0 → μ.val (mkN3 (.trig ⟨0, by decide⟩)) ≠ mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨μa, .refl, hpada, fun i hi => by omega, fun _ => hr0_ne⟩
    | succ m ih =>
      intro hle
      obtain ⟨μ, hr, hpad, hcl, hr0'⟩ := ih (by omega)
      have hacc := kReachable_isAcceptable_3k (kReachable_isAcceptable_3k hacc₀ hra) hr
      let j : Fin (numTargets ψ) := ⟨m, by omega⟩
      by_cases hjm : μ.val (mkN3 (.cy j)) = mkN3 (.cx j)
      · refine ⟨μ, hr, hpad, fun i hi => ?_, fun h => by omega⟩
        by_cases him : i.val < m
        · exact hcl i him
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          rw [hij]; exact hjm
      · -- `cy j` cannot be matched to `prev` (`r0` if m=0, `cx (m-1)` if m>0), so `cy j` is single.
        have hj_self : μ.val (mkN3 (.cy j)) = mkN3 (.cy j) := by
          rcases nonpad_partner_mem hm hk1 hacc hpad (.cy j) with hs | ⟨w, hw, hmem⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
            rcases hmem with h | h
            · cases h; split_ifs at hw with hm0
              · have := congrArg μ.val hw; rw [μ.property] at this
                have hj0 : j = ⟨0, by dsimp [numTargets]; omega⟩ := Fin.ext hm0
                rw [hj0] at this; exact False.elim (hr0' hm0 this.symm)
              · dsimp [j] at hm0
                have hprev := hcl ⟨m - 1, by omega⟩ (by dsimp; omega)
                have hcx : μ.val (mkN3 (.cx ⟨m - 1, by omega⟩)) = mkN3 (.cy ⟨m - 1, by omega⟩) := by
                  have := congrArg μ.val hprev; rw [μ.property] at this; exact this.symm
                have := congrArg μ.val hw; rw [μ.property, hcx] at this
                have := congrArg Fin.val (NonPad3k.cy.inj (Sum.inl.inj this)); dsimp [j] at this; omega
            · cases h; exact False.elim (hjm hw)
        -- `rank (cx j) (μ (cx j)) ≥ k + 1` because `μ (cx j) ≠ cy j`.
        have hx_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cx j)) (μ.val (mkN3 (.cx j))) := by
          rcases nonpad_partner_mem hm hk1 hacc hpad (.cx j) with hxs | ⟨u, hu, hum⟩
          · rw [hxs, deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, length_priv3,
              length_q1Idx hk, length_q2Idx hk]; split_ifs <;> simp <;> omega
          · rw [hu]
            simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hum
            rcases hum with hum | hum
            · cases hum
              have := congrArg μ.val hu; rw [μ.property, hj_self] at this; cases this
            · split_ifs at hum with hlt
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hum
                rcases hum with hum | hum <;> cases hum
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx j)) =
                      ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
                      mkN3 (targetToNonPad (finToTarget ψ j)) ::
                      (mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k)) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
                · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx j)) =
                      ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k) ++
                       [mkN3 (targetToNonPad (finToTarget ψ j))]) ++
                      mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k) := by
                    simp [deg3kPref, hlt, List.append_assoc]
                  rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                  simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
              · simp only [List.mem_singleton] at hum; cases hum
                have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx j)) =
                    ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
                    mkN3 (targetToNonPad (finToTarget ψ j)) :: priv3 (some (.cx j)) (q2Idx k) := by
                  simp [deg3kPref, hlt, List.append_assoc]
                rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
                simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hy_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy j)) (mkN3 (.cx j)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy j)) =
              ([mkN3 (if j.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨j.val - 1, by omega⟩)] ++
                priv3 (some (.cy j)) (q1Idx k)) ++
              mkN3 (.cx j) :: priv3 (some (.cy j)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hy_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy j)) (mkN3 (.cy j)) = 2 * k + 1 := by
          rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
            List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ
            (mkN3 (.cy j)) (mkN3 (.cx j)) :=
          ⟨(by change mkN3 (.cx j) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
           (by rw [hj_self]; intro h; cases h),
           (by rw [hj_self, hy_x, hy_s]; omega),
           (by rw [rk_eq_1 hm hk1 rfl]; omega)⟩
        let μ' := blockingMove μ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
        refine ⟨μ', hr.tail ⟨hacc, _, _, hbp, rfl⟩,
          padsLocked3k_of_blockingMove_nonpad hm hk1 hpad _ _ hbp, ?_, fun h => by omega⟩
        intro i hi
        by_cases him : i.val < m
        · have hne_j : i ≠ j := fun h => by subst h; dsimp [j] at him; omega
          have hci := hcl i him
          have hne_mx : mkN3 (.cy i) ≠ μ.val (mkN3 (.cx j)) := by
            intro h
            have h1 := congrArg μ.val h; rw [μ.property, hci] at h1
            exact hne_j (NonPad3k.cx.inj (Sum.inl.inj h1))
          rw [bm_val_other _ _ (fun h => hne_j (NonPad3k.cy.inj (Sum.inl.inj h)))
              (by intro h; cases h) (by rw [hj_self]; exact fun h => hne_j (NonPad3k.cy.inj (Sum.inl.inj h))) hne_mx]
          exact hci
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          rw [hij]; exact bm_val_left _ _
  obtain ⟨μ1, hr1, hpad1, hcl1, _⟩ := hind (numTargets ψ) le_rfl
  exact ⟨μ1, hra.trans hr1, hpad1, fun j => hcl1 j j.isLt⟩


/-- Predicate identifying the 7 vertices of `C_3 ∪ R`. -/
private def inC3R {ψ : DRFormula} : NonPad3k ψ → Prop
  | .cyc _ => True
  | .trig _ => True
  | _ => False

/-- Compact rank helper for `C_3 ∪ R ∪ {inv}`. -/
private theorem c3r_ranks {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    let rk := (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank
    rk (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = 1 ∧
    rk (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = 3 * k + 1 ∧
    rk (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 1 ∧
    rk (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.trig ⟨1, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = 2 * k + 1 ∧
    rk (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = 1 ∧
    rk (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = 2 * k + 1 ∧
    rk (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = 1 ∧
    rk (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.trig ⟨3, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) = 2 * k + 1 ∧
    rk (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) = 1 ∧
    rk (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 2 ∧
    rk (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 .inv) = 3 ∧
    rk (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = k + 2 ∧
    rk (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = 2 * k + 2 ∧
    rk (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = 1 ∧
    rk (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) = k + 2 ∧
    rk (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = 2 * k + 2 ∧
    rk (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) = 1 ∧
    rk (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) = k + 1 ∧
    rk (mkN3 (.cyc ⟨2, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) = 2 * k + 1 ∧
    rk (mkN3 .inv) (mkN3 (toutLast3k ψ hm)) = 1 ∧
    rk (mkN3 .inv) (mkN3 (.cyc ⟨0, by decide⟩)) = k + 1 ∧
    rk (mkN3 .inv) (mkN3 .inv) = 2 * k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  dsimp only
  refine ⟨rk_eq_1 hm hk1 rfl, ?_, ?_, rk_eq_1 hm hk1 rfl, ?_, ?_, rk_eq_1 hm hk1 rfl, ?_, ?_,
    rk_eq_1 hm hk1 rfl, ?_, ?_, rk_eq_1 hm hk1 rfl, rk_eq_2 hm hk1 rfl, ?_, ?_, ?_,
    rk_eq_1 hm hk1 rfl, ?_, ?_, ?_, rk_eq_1 hm hk1 rfl, ?_, ?_,
    rk_eq_1 hm hk1 rfl, ?_, ?_⟩
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨3, by decide⟩) :: (priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k) ++
         [mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)] ++ priv3 none (q1Idx k)) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨1, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨0, by decide⟩) :: priv3 (some (.trig ⟨1, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨2, by decide⟩)) =
        ([mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨2, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨0, by decide⟩) :: priv3 (some (.trig ⟨2, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨3, by decide⟩)) =
        ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.trig ⟨3, by decide⟩)) (q1Idx k)) ++
        mkN3 (.trig ⟨2, by decide⟩) :: priv3 (some (.trig ⟨3, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · exact deg3kProfile_rank_of_split ψ hm hk1
      (pre := [mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩)])
      (post := priv3 (some (.cyc ⟨0, by decide⟩)) (q1sIdx k) ++
        [mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨0, by decide⟩)) (q2Idx k))
      (by simp [deg3kPref, List.append_assoc])
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨2, by decide⟩), mkN3 (.cyc ⟨1, by decide⟩), mkN3 .inv] ++
          priv3 (some (.cyc ⟨0, by decide⟩)) (q1sIdx k)) ++
        mkN3 (.cyc ⟨2, by decide⟩) :: priv3 (some (.cyc ⟨0, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1sIdx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1sIdx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨0, by decide⟩) :: (mkN3 (.trig ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k)) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨1, by decide⟩)) =
        ([mkN3 (.cyc ⟨2, by decide⟩)] ++ priv3 (some (.cyc ⟨1, by decide⟩)) (q1Idx k) ++
         [mkN3 (.cyc ⟨0, by decide⟩)]) ++
        mkN3 (.trig ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨1, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cyc ⟨2, by decide⟩)) =
        ([mkN3 (.cyc ⟨0, by decide⟩)] ++ priv3 (some (.cyc ⟨2, by decide⟩)) (q1Idx k)) ++
        mkN3 (.cyc ⟨1, by decide⟩) :: priv3 (some (.cyc ⟨2, by decide⟩)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  · have hsp : deg3kPref ψ hm k hk1 (mkN3 .inv) =
        ([mkN3 (toutLast3k ψ hm)] ++ priv3 (some .inv) (q1Idx k)) ++
        mkN3 (.cyc ⟨0, by decide⟩) :: priv3 (some .inv) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  · rw [deg3kProfile_rank_self]; simp only [deg3kPref, List.length_append, List.length_cons,
      List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega

/-- Stage 2b, part 1: lock `(trig 0, trig 1)` and `(trig 2, trig 3)` using moves strictly inside `C_3 ∪ R`. -/
private theorem stage2b_lock_R {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      μ₁.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
      μ₁.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
      (∀ w : NonPad3k ψ, ¬ inC3R w → μ₁.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨rr01, rr03, rr0s, rr1c1, rr10, rr1s, rr23, rr2c0, rr2s, rr30, rr32, rr3s,
        rc0r2, rc0c1, _, rc0c2, rc0s, rc1c2, rc1c0, rc1r1, rc1s, rc2c0, rc2c1, rc2s, _, _, _⟩ :=
    c3r_ranks hm hk
  -- Helper: from `ChainClosed3k μ`, `r0` is never matched to `cy 0`.
  have hr0_ne_y0 : ∀ {μ : Matching (Deg3kV ψ k)}, ChainClosed3k μ →
      μ.val (mkN3 (.trig ⟨0, by decide⟩)) ≠ mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) := by
    intro μ hch h
    have := congrArg μ.val h; rw [μ.property, hch] at this; cases this
  -- Step 1: ensure `μ r1 ≠ c1`, touching only `C_3 ∪ R`.
  have hstep1 : ∃ μ1 : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ1 ∧
      PadsLocked3k hm hk1 μ1 ∧ ChainClosed3k μ1 ∧
      μ1.val (mkN3 (.trig ⟨1, by decide⟩)) ≠ mkN3 (.cyc ⟨1, by decide⟩) ∧
      (∀ w : NonPad3k ψ, ¬ inC3R w → μ1.val (mkN3 w) = μ₀.val (mkN3 w)) := by
    by_cases hr1c1 : μ₀.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩)
    · have hc1r1 : μ₀.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
        have := congrArg μ₀.val hr1c1; rw [μ₀.property] at this; exact this.symm
      -- Substep 1ab: ensure `μ c2 ≠ c0` (so `c2` is single).
      have hsub : ∃ μb : Matching (Deg3kV ψ k),
          KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μb ∧
          PadsLocked3k hm hk1 μb ∧ ChainClosed3k μb ∧
          μb.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
          μb.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∧
          (∀ w : NonPad3k ψ, ¬ inC3R w → μb.val (mkN3 w) = μ₀.val (mkN3 w)) := by
        by_cases hc2c0 : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩)
        · have hc0c2 : μ₀.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
            have := congrArg μ₀.val hc2c0; rw [μ₀.property] at this; exact this.symm
          -- Substep 1a: ensure `r2` is single by firing `(r0, r3)` if `μ₀ r2 = r3`.
          have hsub_r2 : ∃ μa : Matching (Deg3kV ψ k),
              KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μa ∧
              PadsLocked3k hm hk1 μa ∧ ChainClosed3k μa ∧
              μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
              μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∧
              μa.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) ∧
              (∀ w : NonPad3k ψ, ¬ inC3R w → μa.val (mkN3 w) = μ₀.val (mkN3 w)) := by
            by_cases hr2r3 : μ₀.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩)
            · have hr3r2 : μ₀.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
                have := congrArg μ₀.val hr2r3; rw [μ₀.property] at this; exact this.symm
              have hr0s : μ₀.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
                rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.trig ⟨0, by decide⟩) with hs | ⟨w, hw, hm0⟩
                · exact hs
                · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
                  rcases hm0 with (h | h) | h <;> cases h
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hr1c1] at this; cases this
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hr3r2] at this; cases this
                  · exact False.elim (hr0_ne_y0 hch₀ hw)
              have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
                  (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) :=
                ⟨(by change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
                 (by rw [hr0s]; intro h; cases h),
                 (by rw [hr0s, rr03, rr0s]; omega), (by rw [hr3r2, rr30, rr32]; omega)⟩
              let μa := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
              have hkeep : ∀ w : NonPad3k ψ, ¬ inC3R w → μa.val (mkN3 w) = μ₀.val (mkN3 w) := by
                intro w hw
                exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
                  (by rw [hr0s]; exact fun h => hw (by cases h; trivial))
                  (by rw [hr3r2]; exact fun h => hw (by cases h; trivial))
              refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
                padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp,
                fun j => (hkeep (.cy j) (by simp [inC3R])).trans (hch₀ j), ?_, ?_, ?_, hkeep⟩
              · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                    (by rw [hr0s]; intro h; cases h) (by rw [hr3r2]; intro h; cases h)]; exact hc1r1
              · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                    (by rw [hr0s]; intro h; cases h) (by rw [hr3r2]; intro h; cases h)]; exact hc0c2
              · rw [← hr3r2]; exact bm_val_old_right _ _ (by rw [hr3r2]; intro h; cases h)
            · have hr2s : μ₀.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
                rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.trig ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
                · exact hs
                · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
                  rcases hm2 with h | h <;> cases h
                  · exact False.elim (hr2r3 hw)
                  · have := congrArg μ₀.val hw; rw [μ₀.property, hc0c2] at this; cases this
              exact ⟨μ₀, .refl, hpad₀, hch₀, hc1r1, hc0c2, hr2s, fun _ _ => rfl⟩
          -- Substep 1b: fire `(c0, r2)` so `c2` becomes single.
          rcases hsub_r2 with ⟨μa, hra, hpada, hcha, hc1a, hc0a, hr2a, hkeepa⟩
          have hacca := kReachable_isAcceptable_3k hacc₀ hra
          have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
              (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.trig ⟨2, by decide⟩)) :=
            ⟨(by change mkN3 (.trig ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
             (by rw [hc0a]; intro h; cases h),
             (by rw [hc0a, rc0r2, rc0c2]; omega), (by rw [hr2a, rr2c0, rr2s]; omega)⟩
          let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
          have hkeepb : ∀ w : NonPad3k ψ, ¬ inC3R w → μb.val (mkN3 w) = μa.val (mkN3 w) := by
            intro w hw
            exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
              (by rw [hc0a]; exact fun h => hw (by cases h; trivial))
              (by rw [hr2a]; exact fun h => hw (by cases h; trivial))
          refine ⟨μb, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
            padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp,
            fun j => (hkeepb (.cy j) (by simp [inC3R])).trans (hcha j), ?_, ?_,
            fun w hw => (hkeepb w hw).trans (hkeepa w hw)⟩
          · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [hc0a]; intro h; cases h) (by rw [hr2a]; intro h; cases h)]; exact hc1a
          · rw [← hc0a]; exact bm_val_old_left _ _ (by rw [hc0a]; intro h; cases h)
        · have hc2s : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
            rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.cyc ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
            · exact hs
            · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
              rcases hm2 with h | h <;> cases h
              · exact False.elim (hc2c0 hw)
              · have := congrArg μ₀.val hw; rw [μ₀.property, hc1r1] at this; cases this
          exact ⟨μ₀, .refl, hpad₀, hch₀, hc1r1, hc2s, fun _ _ => rfl⟩
      -- Substep 1c: fire `(c1, c2)` so `r1` becomes single.
      rcases hsub with ⟨μb, hrb, hpadb, hchb, hc1b, hc2b, hkeepb⟩
      have haccb := kReachable_isAcceptable_3k hacc₀ hrb
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μb
          (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
        ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         (by rw [hc1b]; intro h; cases h),
         (by rw [hc1b, rc1c2, rc1r1]; omega), (by rw [hc2b, rc2c1, rc2s]; omega)⟩
      let μ1 := blockingMove μb ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep1 : ∀ w : NonPad3k ψ, ¬ inC3R w → μ1.val (mkN3 w) = μb.val (mkN3 w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
          (by rw [hc1b]; exact fun h => hw (by cases h; trivial))
          (by rw [hc2b]; exact fun h => hw (by cases h; trivial))
      refine ⟨μ1, hrb.tail ⟨haccb, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpadb _ _ hbp,
        fun j => (hkeep1 (.cy j) (by simp [inC3R])).trans (hchb j), ?_,
        fun w hw => (hkeep1 w hw).trans (hkeepb w hw)⟩
      · have hr1s : μ1.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
          rw [← hc1b]; exact bm_val_old_left _ _ (by rw [hc1b]; intro h; cases h)
        rw [hr1s]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hch₀, hr1c1, fun _ _ => rfl⟩
  -- Step 2: match `(r0, r1)` if not already matched.
  rcases hstep1 with ⟨μ1, hr1, hpad1, hch1, hr1_ne_c1, hkeep1⟩
  have hacc1 := kReachable_isAcceptable_3k hacc₀ hr1
  have hstep2 : ∃ μ2 : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ1 μ2 ∧
      PadsLocked3k hm hk1 μ2 ∧ ChainClosed3k μ2 ∧
      μ2.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
      (∀ w : NonPad3k ψ, ¬ inC3R w → μ2.val (mkN3 w) = μ1.val (mkN3 w)) := by
    by_cases hr01 : μ1.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩)
    · exact ⟨μ1, .refl, hpad1, hch1, hr01, fun _ _ => rfl⟩
    · have hr1s : μ1.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
        rcases nonpad_partner_mem hm hk1 hacc1 hpad1 (.trig ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
          rcases hm1 with h | h <;> cases h
          · exact False.elim (hr1_ne_c1 hw)
          · have := congrArg μ1.val hw; rw [μ1.property] at this; exact False.elim (hr01 this.symm)
      have hr0_cases : μ1.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) ∨
          μ1.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
        rcases nonpad_partner_mem hm hk1 hacc1 hpad1 (.trig ⟨0, by decide⟩) with hs | ⟨w, hw, hm0⟩
        · exact Or.inl hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
          rcases hm0 with (h | h) | h <;> cases h
          · exact False.elim (hr01 hw)
          · exact Or.inr hw
          · exact False.elim (hr0_ne_y0 hch1 hw)
      have hr0_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩))
          (μ1.val (mkN3 (.trig ⟨0, by decide⟩))) := by
        rcases hr0_cases with h | h <;> rw [h]
        · rw [rr0s]; omega
        · rw [rr03]
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ1
          (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) :=
        ⟨(by change mkN3 (.trig ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         hr01, (by rw [rr01]; omega), (by rw [hr1s, rr10, rr1s]; omega)⟩
      let μ2 := blockingMove μ1 ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep2 : ∀ w : NonPad3k ψ, ¬ inC3R w → μ2.val (mkN3 w) = μ1.val (mkN3 w) := by
        intro w hw
        refine bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial)) ?_
          (by rw [hr1s]; exact fun h => hw (by cases h; trivial))
        rcases hr0_cases with h | h <;> (rw [h]; exact fun h' => hw (by cases h'; trivial))
      exact ⟨μ2, Relation.ReflTransGen.single ⟨hacc1, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpad1 _ _ hbp,
        fun j => (hkeep2 (.cy j) (by simp [inC3R])).trans (hch1 j), bm_val_left _ _, hkeep2⟩
  -- Step 3: match `(r2, r3)` if not already matched.
  rcases hstep2 with ⟨μ2, hr2, hpad2, hch2, hr01_2, hkeep2⟩
  have hacc2 := kReachable_isAcceptable_3k hacc1 hr2
  by_cases hr23 : μ2.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩)
  · exact ⟨μ2, hr1.trans hr2, hpad2, hch2, hr01_2, hr23, fun w hw => (hkeep2 w hw).trans (hkeep1 w hw)⟩
  · have hr3s : μ2.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
      rcases nonpad_partner_mem hm hk1 hacc2 hpad2 (.trig ⟨3, by decide⟩) with hs | ⟨w, hw, hm3⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm3
        rcases hm3 with h | h <;> cases h
        · have := congrArg μ2.val hw; rw [μ2.property, hr01_2] at this; cases this
        · have := congrArg μ2.val hw; rw [μ2.property] at this; exact False.elim (hr23 this.symm)
    have hr2_cases : μ2.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) ∨
        μ2.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
      rcases nonpad_partner_mem hm hk1 hacc2 hpad2 (.trig ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
      · exact Or.inl hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
        rcases hm2 with h | h <;> cases h
        · exact False.elim (hr23 hw)
        · exact Or.inr hw
    have hr2_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨2, by decide⟩))
        (μ2.val (mkN3 (.trig ⟨2, by decide⟩))) := by
      rcases hr2_cases with h | h <;> rw [h]
      · rw [rr2s]; omega
      · rw [rr2c0]
    have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ2
        (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) :=
      ⟨(by change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
       hr23, (by rw [rr23]; omega), (by rw [hr3s, rr32, rr3s]; omega)⟩
    let μ3 := blockingMove μ2 ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep3 : ∀ w : NonPad3k ψ, ¬ inC3R w → μ3.val (mkN3 w) = μ2.val (mkN3 w) := by
      intro w hw
      refine bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial)) ?_
        (by rw [hr3s]; exact fun h => hw (by cases h; trivial))
      rcases hr2_cases with h | h <;> (rw [h]; exact fun h' => hw (by cases h'; trivial))
    refine ⟨μ3, (hr1.trans hr2).tail ⟨hacc2, _, _, hbp, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpad2 _ _ hbp,
      fun j => (hkeep3 (.cy j) (by simp [inC3R])).trans (hch2 j), ?_, bm_val_left _ _,
      fun w hw => (hkeep3 w hw).trans ((hkeep2 w hw).trans (hkeep1 w hw))⟩
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
          (by rcases hr2_cases with h | h <;> (rw [h]; intro h'; cases h'))
          (by rw [hr3s]; intro h; cases h)]
      exact hr01_2


/-- Stage 2b, part 2a (`inv` matched to `toutLast`): drive `C_3` to `PumpState3k`. -/
private theorem stage2b_finish_busy {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀)
    (hr01 : μ₀.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩))
    (hr23 : μ₀.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩))
    (hinv : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rc0c2, rc0s, rc1c2, rc1c0, _, _, rc2c0, rc2c1, rc2s, _, _, _⟩ :=
    c3r_ranks hm hk
  -- Initially, if `μ₀ c0 = c1`, fire `(c1, c2)` so `c0` becomes single and `c1 = c2`.
  have hnot01 : ∃ μa : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μa ∧
      PadsLocked3k hm hk1 μa ∧ ChainClosed3k μa ∧
      μa.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
      μa.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
      μa.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      μa.val (mkN3 (.cyc ⟨0, by decide⟩)) ≠ mkN3 (.cyc ⟨1, by decide⟩) := by
    by_cases h01 : μ₀.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩)
    · have h10 : μ₀.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
        have := congrArg μ₀.val h01; rw [μ₀.property] at this; exact this.symm
      have hc2s : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
        rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.cyc ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
          rcases hm2 with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, h01] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, h10] at this; cases this
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
          (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
        ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         (by rw [h10]; intro h; cases h),
         (by rw [h10, rc1c2, rc1c0]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
      let μa := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → μa.val (mkN3 w) = μ₀.val (mkN3 w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj h)) (fun h => hw _ (Sum.inl.inj h))
          (by rw [h10]; exact fun h => hw _ (Sum.inl.inj h))
          (by rw [hc2s]; exact fun h => hw _ (Sum.inl.inj h))
      refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp,
        fun j => (hkeep _ (by intro _ h; cases h)).trans (hch₀ j),
        (hkeep _ (by intro _ h; cases h)).trans hr01,
        (hkeep _ (by intro _ h; cases h)).trans hr23,
        (hkeep _ (by intro _ h; cases h)).trans hinv, ?_⟩
      have hc0s : μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
        rw [← h10]; exact bm_val_old_left _ _ (by rw [h10]; intro h; cases h)
      rw [hc0s]; intro h; cases h
    · exact ⟨μ₀, .refl, hpad₀, hch₀, hr01, hr23, hinv, h01⟩
  rcases hnot01 with ⟨μa, hra, hpada, hcha, hr01a, hr23a, hinva, hne01⟩
  have hacca := kReachable_isAcceptable_3k hacc₀ hra
  have hr10a : μa.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    have := congrArg μa.val hr01a; rw [μa.property] at this; exact this.symm
  have hr32a : μa.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    have := congrArg μa.val hr23a; rw [μa.property] at this; exact this.symm
  by_cases h02 : μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩)
  · have hc20 : μa.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
      have := congrArg μa.val h02; rw [μa.property] at this; exact this.symm
    have hc1s : μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
      rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
        rcases hm1 with h | h | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hc20] at this; cases this
        · have := congrArg μa.val hw; rw [μa.property, h02] at this; cases this
        · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
    exact ⟨μa, hra, hpada, hcha, ⟨hr01a, hr23a, h02, hc1s⟩, hinva⟩
  · -- `c0` is single and `c2` is either single or `c1`; fire `(c0, c2)`.
    have hc0s : μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
      rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨0, by decide⟩) with hs | ⟨w, hw, hm0⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
        rcases hm0 with (h | h | h) | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
        · exact False.elim (hne01 hw)
        · have := congrArg μa.val hw; rw [μa.property, hinva] at this; cases this
        · exact False.elim (h02 hw)
    have hc2_cases : μa.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∨
        μa.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
      rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
      · exact Or.inl hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
        rcases hm2 with h | h <;> cases h
        · have := congrArg μa.val hw; rw [μa.property, hc0s] at this; cases this
        · exact Or.inr hw
    have hc2_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨2, by decide⟩))
        (μa.val (mkN3 (.cyc ⟨2, by decide⟩))) := by
      rcases hc2_cases with h | h <;> rw [h]
      · rw [rc2s]; omega
      · rw [rc2c1]
    have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
        (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
      ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
       h02, (by rw [hc0s, rc0c2, rc0s]; omega), (by rw [rc2c0]; omega)⟩
    let μ1 := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep : ∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → μ1.val (mkN3 w) = μa.val (mkN3 w) := by
      intro w hw
      refine bm_val_other _ _ (fun h => hw _ (Sum.inl.inj h)) (fun h => hw _ (Sum.inl.inj h))
        (by rw [hc0s]; exact fun h => hw _ (Sum.inl.inj h)) ?_
      rcases hc2_cases with h | h <;> (rw [h]; exact fun h' => hw _ (Sum.inl.inj h'))
    have hc1s : μ1.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
      rcases hc2_cases with hc2s | hc21
      · have h1s : μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property, hc2s] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hc0s] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
        rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
            (by rw [hc0s]; intro h; cases h) (by rw [hc2s]; intro h; cases h)]; exact h1s
      · rw [← hc21]; exact bm_val_old_right _ _ (by rw [hc21]; intro h; cases h)
    exact ⟨μ1, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp,
      fun j => (hkeep _ (by intro _ h; cases h)).trans (hcha j),
      ⟨(hkeep _ (by intro _ h; cases h)).trans hr01a,
       (hkeep _ (by intro _ h; cases h)).trans hr23a, bm_val_left _ _, hc1s⟩,
      (hkeep _ (by intro _ h; cases h)).trans hinva⟩

/-- Stage 2b, part 2b (`inv` not matched to `toutLast`): drive `C_3 ∪ {inv}` to `QuietState3k`. -/
private theorem stage2b_finish_free {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀)
    (hr01 : μ₀.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩))
    (hr23 : μ₀.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩))
    (hinv_ne : μ₀.val (mkN3 .inv) ≠ mkN3 (toutLast3k ψ hm)) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      QuietState3k μ₁ ∧
      (∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → w ≠ .inv → μ₁.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _,
        _, rc0c1, rc0inv, rc0c2, rc0s, rc1c2, rc1c0, _, rc1s, _, rc2c1, rc2s, _, rinv_c0, rinv_s⟩ :=
    c3r_ranks hm hk
  have hr10 : μ₀.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    have := congrArg μ₀.val hr01; rw [μ₀.property] at this; exact this.symm
  by_cases hc0inv : μ₀.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 .inv
  · by_cases h12 : μ₀.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩)
    · exact ⟨μ₀, .refl, hpad₀, hch₀, ⟨hr01, hr23, hc0inv, h12⟩, fun _ _ _ => rfl⟩
    · have hc1s : μ₀.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
        rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.cyc ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
          rcases hm1 with h | h | h <;> cases h
          · exact False.elim (h12 hw)
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc0inv] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, hr10] at this; cases this
      have hc2s : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
        rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.cyc ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
        · exact hs
        · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
          rcases hm2 with h | h <;> cases h
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc0inv] at this; cases this
          · have := congrArg μ₀.val hw; rw [μ₀.property, hc1s] at this; cases this
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
          (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
        ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         h12, (by rw [hc1s, rc1c2, rc1s]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
      let μ1 := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3k ψ, w ≠ .cyc ⟨1, by decide⟩ → w ≠ .cyc ⟨2, by decide⟩ →
          μ1.val (mkN3 w) = μ₀.val (mkN3 w) := by
        intro w h1 h2
        exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
          (by rw [hc1s]; exact fun h => h1 (Sum.inl.inj h))
          (by rw [hc2s]; exact fun h => h2 (Sum.inl.inj h))
      exact ⟨μ1, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp,
        fun j => (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans (hch₀ j),
        ⟨(hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hr01,
         (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hr23,
         (hkeep _ (by intro h; cases h) (by intro h; cases h)).trans hc0inv, bm_val_left _ _⟩,
        fun w hw _ => hkeep w (hw _) (hw _)⟩
  · -- `inv` is single; drive `C_3` to `(c1, c2)` with `c0` single, then fire `(c0, inv)`.
    have hinvs : μ₀.val (mkN3 .inv) = mkN3 .inv := by
      rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ .inv with hs | ⟨w, hw, hmi⟩
      · exact hs
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmi
        rcases hmi with h | h <;> cases h
        · exact False.elim (hinv_ne hw)
        · have := congrArg μ₀.val hw; rw [μ₀.property] at this; exact False.elim (hc0inv this.symm)
    -- Step A: if `c0 = c2`, fire `(c0, c1)` (making `c2` single).
    have hnot02 : ∃ μa : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μa ∧
        PadsLocked3k hm hk1 μa ∧ ChainClosed3k μa ∧
        μa.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
        μa.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
        μa.val (mkN3 .inv) = mkN3 .inv ∧
        μa.val (mkN3 (.cyc ⟨0, by decide⟩)) ≠ mkN3 (.cyc ⟨2, by decide⟩) ∧
        (∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → w ≠ .inv → μa.val (mkN3 w) = μ₀.val (mkN3 w)) := by
      by_cases h02 : μ₀.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩)
      · have h20 : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
          have := congrArg μ₀.val h02; rw [μ₀.property] at this; exact this.symm
        have hc1s : μ₀.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hacc₀ hpad₀ (.cyc ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · have := congrArg μ₀.val hw; rw [μ₀.property, h20] at this; cases this
            · have := congrArg μ₀.val hw; rw [μ₀.property, h02] at this; cases this
            · have := congrArg μ₀.val hw; rw [μ₀.property, hr10] at this; cases this
        have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
            (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨1, by decide⟩)) :=
          ⟨(by change mkN3 (.cyc ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
           (by rw [h02]; intro h; cases h),
           (by rw [h02, rc0c1, rc0c2]; omega), (by rw [hc1s, rc1c0, rc1s]; omega)⟩
        let μa := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
        have hkeep : ∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → μa.val (mkN3 w) = μ₀.val (mkN3 w) := by
          intro w hw
          exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj h)) (fun h => hw _ (Sum.inl.inj h))
            (by rw [h02]; exact fun h => hw _ (Sum.inl.inj h))
            (by rw [hc1s]; exact fun h => hw _ (Sum.inl.inj h))
        refine ⟨μa, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
          padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp,
          fun j => (hkeep _ (by intro _ h; cases h)).trans (hch₀ j),
          (hkeep _ (by intro _ h; cases h)).trans hr01,
          (hkeep _ (by intro _ h; cases h)).trans hr23,
          (hkeep _ (by intro _ h; cases h)).trans hinvs, ?_, fun w hw _ => hkeep w hw⟩
        rw [bm_val_left]; intro h; cases h
      · exact ⟨μ₀, .refl, hpad₀, hch₀, hr01, hr23, hinvs, h02, fun _ _ _ => rfl⟩
    -- Step B: ensure `c1 = c2` (so `c0` is single).
    rcases hnot02 with ⟨μa, hra, hpada, hcha, hr01a, hr23a, hinvsa, hne02, hkeepa⟩
    have hacca := kReachable_isAcceptable_3k hacc₀ hra
    have hr10a : μa.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
      have := congrArg μa.val hr01a; rw [μa.property] at this; exact this.symm
    have h12_res : ∃ μb : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa μb ∧
        PadsLocked3k hm hk1 μb ∧ ChainClosed3k μb ∧
        μb.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) ∧
        μb.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) ∧
        μb.val (mkN3 .inv) = mkN3 .inv ∧
        μb.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) ∧
        μb.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) ∧
        (∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → w ≠ .inv → μb.val (mkN3 w) = μa.val (mkN3 w)) := by
      by_cases h12 : μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩)
      · have h21 : μa.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
          have := congrArg μa.val h12; rw [μa.property] at this; exact this.symm
        have hc0s : μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨0, by decide⟩) with hs | ⟨w, hw, hm0⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
            rcases hm0 with (h | h | h) | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, h12] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, hinvsa] at this; cases this
            · have := congrArg μa.val hw; rw [μa.property, h21] at this; cases this
        exact ⟨μa, .refl, hpada, hcha, hr01a, hr23a, hinvsa, h12, hc0s, fun _ _ _ => rfl⟩
      · have hc2s : μa.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨2, by decide⟩) with hs | ⟨w, hw, hm2⟩
          · exact hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm2
            rcases hm2 with h | h <;> cases h
            · have := congrArg μa.val hw; rw [μa.property] at this; exact False.elim (hne02 this.symm)
            · have := congrArg μa.val hw; rw [μa.property] at this; exact False.elim (h12 this.symm)
        have hc1_cases : μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) ∨
            μa.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
          rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨1, by decide⟩) with hs | ⟨w, hw, hm1⟩
          · exact Or.inl hs
          · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm1
            rcases hm1 with h | h | h <;> cases h
            · exact False.elim (h12 hw)
            · exact Or.inr hw
            · have := congrArg μa.val hw; rw [μa.property, hr10a] at this; cases this
        have hc1_ge : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cyc ⟨1, by decide⟩))
            (μa.val (mkN3 (.cyc ⟨1, by decide⟩))) := by
          rcases hc1_cases with h | h <;> rw [h]
          · rw [rc1s]; omega
          · rw [rc1c0]
        have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
            (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
          ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
           h12, (by rw [rc1c2]; omega), (by rw [hc2s, rc2c1, rc2s]; omega)⟩
        let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
        have hkeep : ∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → μb.val (mkN3 w) = μa.val (mkN3 w) := by
          intro w hw
          refine bm_val_other _ _ (fun h => hw _ (Sum.inl.inj h)) (fun h => hw _ (Sum.inl.inj h)) ?_
            (by rw [hc2s]; exact fun h => hw _ (Sum.inl.inj h))
          rcases hc1_cases with h | h <;> (rw [h]; exact fun h' => hw _ (Sum.inl.inj h'))
        have hc0s : μb.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
          rcases hc1_cases with h1s | h10
          · have h0s : μa.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
              rcases nonpad_partner_mem hm hk1 hacca hpada (.cyc ⟨0, by decide⟩) with hs | ⟨w, hw, hm0⟩
              · exact hs
              · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hm0
                rcases hm0 with (h | h | h) | h <;> cases h
                · have := congrArg μa.val hw; rw [μa.property, hr23a] at this; cases this
                · have := congrArg μa.val hw; rw [μa.property, h1s] at this; cases this
                · have := congrArg μa.val hw; rw [μa.property, hinvsa] at this; cases this
                · exact False.elim (hne02 hw)
            rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [h1s]; intro h; cases h) (by rw [hc2s]; intro h; cases h)]; exact h0s
          · rw [← h10]; exact bm_val_old_left _ _ (by rw [h10]; intro h; cases h)
        exact ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
          padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp,
          fun j => (hkeep _ (by intro _ h; cases h)).trans (hcha j),
          (hkeep _ (by intro _ h; cases h)).trans hr01a,
          (hkeep _ (by intro _ h; cases h)).trans hr23a,
          (hkeep _ (by intro _ h; cases h)).trans hinvsa, bm_val_left _ _, hc0s,
          fun w hw _ => hkeep w hw⟩
    -- Step C: fire `(c0, inv)`.
    rcases h12_res with ⟨μb, hrb, hpadb, hchb, hr01b, hr23b, hinvsb, h12b, hc0sb, hkeepb⟩
    have haccb := kReachable_isAcceptable_3k hacca hrb
    have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μb
        (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 .inv) :=
      ⟨(by change mkN3 .inv ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
       (by rw [hc0sb]; intro h; cases h),
       (by rw [hc0sb, rc0inv, rc0s]; omega), (by rw [hinvsb, rinv_c0, rinv_s]; omega)⟩
    let μ1 := blockingMove μb ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hkeep1 : ∀ w : NonPad3k ψ, w ≠ .cyc ⟨0, by decide⟩ → w ≠ .inv → μ1.val (mkN3 w) = μb.val (mkN3 w) := by
      intro w h0 hi
      exact bm_val_other _ _ (fun h => h0 (Sum.inl.inj h)) (fun h => hi (Sum.inl.inj h))
        (by rw [hc0sb]; exact fun h => h0 (Sum.inl.inj h))
        (by rw [hinvsb]; exact fun h => hi (Sum.inl.inj h))
    exact ⟨μ1, (hra.trans hrb).tail ⟨haccb, _, _, hbp, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpadb _ _ hbp,
      fun j => (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans (hchb j),
      ⟨(hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans hr01b,
       (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans hr23b,
       bm_val_left _ _,
       (hkeep1 _ (by intro h; cases h) (by intro h; cases h)).trans h12b⟩,
      fun w hw hwi => (hkeep1 w (hw _) hwi).trans ((hkeepb w hw hwi).trans (hkeepa w hw hwi))⟩


/-- Predicate identifying the bipartite circuit vertices `B` (everything except `inv, cyc, trig, cy, cx`). -/
private def isBVert3k {ψ : DRFormula} : NonPad3k ψ → Bool
  | .inv | .cyc _ | .trig _ | .cy _ | .cx _ => false
  | _ => true

/-- Proper 2-coloring of the bipartite circuit `B`. -/
private def bColor3k {ψ : DRFormula} : NonPad3k ψ → Bool
  | .b0 _ | .b1 _ | .b2 _ | .p1 _ | .p2 _ | .s0 _ | .s1 _ | .sA _ | .s2 _ | .e _ | .tout _ => true
  | _ => false

private theorem bColor3k_slotVert3k {ψ : DRFormula} (s : ActiveSlot ψ) :
    bColor3k (slotVert3k s) = true := by
  rcases s with ⟨c, j⟩ | ⟨y, j⟩ <;> fin_cases j <;> rfl

private theorem bColor3k_port3k0 {ψ : DRFormula} (cl : DRClauseId ψ) :
    bColor3k (port3k0 ψ cl) = false := by
  rcases cl with c | y
  · rfl
  · dsimp [port3k0]; split_ifs <;> rfl

private theorem bColor3k_port3k1 {ψ : DRFormula} (cl : DRClauseId ψ) :
    bColor3k (port3k1 ψ cl) = false := by
  rcases cl with c | y
  · rfl
  · dsimp [port3k1]; split_ifs <;> rfl

private theorem bColor3k_adj_ne {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u v : NonPad3k ψ}
    (hu : isBVert3k u = true) (hv : isBVert3k v = true)
    (hadj : (deg3kGraph ψ hm hk).Adj (mkN3 u) (mkN3 v)) :
    bColor3k u ≠ bColor3k v := by
  change mkN3 v ∈ deg3kPref ψ hm k hk (mkN3 u) at hadj
  cases u with
  | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3k] at hu
  | a0 y =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h <;> cases h
    · simp [bColor3k]
    · rw [bColor3k_slotVert3k]; simp [bColor3k]
  | b0 y | b1 y | b2 y | p1 y | p2 y | mA _ | mB _ =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h | h <;> cases h
    · simp [clnOf, isBVert3k] at hv
    · simp [bColor3k]
    · simp [bColor3k]
  | a1 y | a2 y =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h <;> simp [bColor3k]
  | c2 y =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    cases hadj; simp [bColor3k]
  | q1 y =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h <;> cases h
    · simp [bColor3k]
    · rw [bColor3k_slotVert3k]; simp [bColor3k]
  | q2 y =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h <;> cases h
    · simp [bColor3k]
    · rw [bColor3k_slotVert3k]; simp [bColor3k]
  | s0 cl =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h
    · rw [bColor3k_port3k0]; simp [bColor3k]
    · simp [bColor3k]
    · simp [bColor3k]
  | s1 cl =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h
    · rw [bColor3k_port3k1]; simp [bColor3k]
    · simp [bColor3k]
    · simp [bColor3k]
  | gA cl =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h
    · simp [bColor3k]
    · simp [bColor3k]
    · cases cl <;> simp [bColor3k]
  | sA _ | s2 _ | gB _ =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h <;> simp [bColor3k, port3k2]
  | e cl =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h | h <;> cases h
    · simp [clnOf, isBVert3k] at hv
    · unfold parentE3k; dsimp only; split_ifs <;> simp [bColor3k]
    · unfold gOut3k; cases cl <;> simp [bColor3k]
  | tg t =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with (h | h) | h <;> cases h
    · unfold chainOut3k; split_ifs <;> simp [bColor3k]
    · simp [bColor3k]
    · simp [bColor3k]
  | tout t =>
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hadj
    rcases hadj with h | h | h <;> cases h
    · simp [clnOf, isBVert3k] at hv
    · split_ifs <;> simp [bColor3k]
    · split_ifs at hv ⊢
      · simp [bColor3k]
      · simp [isBVert3k] at hv

/-- Stabilize a closed bipartite subgraph `P` via `BipartiteWeak.weakConverges_of_two_coloring`. -/
private theorem stabilize_closed_bipartite_3k {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (P : α → Prop) [DecidablePred P]
    {μ₀ : Matching α} (hacc₀ : IsAcceptable G μ₀)
    (hclosed₀ : ∀ x, P x → P (μ₀.val x))
    (col : Subtype P → Bool)
    (hcol : ∀ a b : Subtype P, G.Adj a.val b.val → col a ≠ col b) :
    ∃ ν : Matching α,
      KReachable G rank k μ₀ ν ∧
      (∀ x, ¬ P x → ν.val x = μ₀.val x) ∧
      (∀ a b, P a → P b → ¬ IsKBlockingPair G rank k ν a b) := by
  let GS : SimpleGraph (Subtype P) :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun _ _ h => h.symm
      loopless := fun a h => G.loopless a.val h }
  let rkS : Subtype P → Subtype P → ℕ := fun a b => rank a.val b.val
  let restr : ∀ (ν : Matching α), (∀ x, P x → P (ν.val x)) → Matching (Subtype P) :=
    fun ν hcl =>
      ⟨{ toFun := fun a => ⟨ν.val a.val, hcl a.val a.property⟩
         invFun := fun a => ⟨ν.val a.val, hcl a.val a.property⟩
         left_inv := fun a => Subtype.ext (ν.property a.val)
         right_inv := fun a => Subtype.ext (ν.property a.val) },
       fun a => Subtype.ext (ν.property a.val)⟩
  have haccS₀ : IsAcceptable GS (restr μ₀ hclosed₀) := fun a =>
    match hacc₀ a.val with | Or.inl hs => Or.inl (Subtype.ext hs) | Or.inr hadj => Or.inr hadj
  have hlift : ∀ {σ : Matching (Subtype P)},
      KReachable GS rkS k (restr μ₀ hclosed₀) σ →
      ∃ (ν : Matching α) (hcl : ∀ x, P x → P (ν.val x)),
        KReachable G rank k μ₀ ν ∧ (∀ x, ¬ P x → ν.val x = μ₀.val x) ∧ restr ν hcl = σ := by
    intro σ hr
    induction hr with
    | refl => exact ⟨μ₀, hclosed₀, .refl, fun _ _ => rfl, rfl⟩
    | @tail σm σ' _ hstep ih =>
      rcases ih with ⟨νm, hclm, hrm, hkeepm, hEqm⟩
      rcases hstep with ⟨_, a, b, hbp, rfl⟩
      have hacc_m := kReachable_isAcceptable_3k hacc₀ hrm
      have hbpG : IsKBlockingPair G rank k νm a.val b.val :=
        ⟨hbp.1, fun h => hbp.2.1 (by rw [← hEqm]; exact Subtype.ext h),
         by have h1 := hbp.2.2.1; rw [← hEqm] at h1; exact h1,
         by have h2 := hbp.2.2.2; rw [← hEqm] at h2; exact h2⟩
      let ν' := blockingMove νm (G.ne_of_adj hbpG.1) hbpG.2.1
      have hkeep_step : ∀ x, ¬ P x → ν'.val x = νm.val x := fun x hnx =>
        bm_val_other _ _ (fun h => hnx (h ▸ a.property)) (fun h => hnx (h ▸ b.property))
          (fun h => hnx (h ▸ hclm a.val a.property)) (fun h => hnx (h ▸ hclm b.val b.property))
      have hcl' : ∀ x, P x → P (ν'.val x) := by
        intro x hx; by_contra hnx
        have h1 : νm.val (ν'.val x) = x := by
          have := hkeep_step (ν'.val x) hnx; rw [ν'.property] at this; exact this.symm
        have h3 := hclm (νm.val (ν'.val x)) (h1.symm ▸ hx)
        rw [νm.property] at h3; exact hnx h3
      have hEq' : restr ν' hcl' = blockingMove (restr νm hclm) (GS.ne_of_adj hbp.1)
          (by rw [hEqm]; exact hbp.2.1) := by
        apply Subtype.ext; apply Equiv.ext; intro u; apply Subtype.ext
        change blockingMoveFun νm a.val b.val u.val = (blockingMoveFun (restr νm hclm) a b u).val
        unfold blockingMoveFun
        by_cases h1 : u = a
        · subst h1; simp
        · have h1' : u.val ≠ a.val := fun h => h1 (Subtype.ext h)
          by_cases h2 : u = b
          · subst h2; simp [h1, h1']
          · have h2' : u.val ≠ b.val := fun h => h2 (Subtype.ext h)
            by_cases h3 : u = (restr νm hclm).val a
            · have h3' : u.val = νm.val a.val := congrArg Subtype.val h3
              rw [if_neg h1', if_neg h2', if_pos (Or.inl h3'), if_neg h1, if_neg h2, if_pos (Or.inl h3)]
            · have h3' : u.val ≠ νm.val a.val := fun h => h3 (Subtype.ext h)
              by_cases h4 : u = (restr νm hclm).val b
              · have h4' : u.val = νm.val b.val := congrArg Subtype.val h4
                rw [if_neg h1', if_neg h2', if_pos (Or.inr h4'), if_neg h1, if_neg h2, if_pos (Or.inr h4)]
              · have h4' : u.val ≠ νm.val b.val := fun h => h4 (Subtype.ext h)
                rw [if_neg h1', if_neg h2', if_neg (not_or.mpr ⟨h3', h4'⟩),
                  if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h3, h4⟩)]; rfl
      refine ⟨ν', hcl', hrm.tail ⟨hacc_m, a.val, b.val, hbpG, rfl⟩,
        fun x hnx => (hkeep_step x hnx).trans (hkeepm x hnx), by simpa [hEqm] using hEq'⟩
  obtain ⟨σ, hrS, hstS⟩ :=
    Roommates.Convergence.BipartiteWeak.weakConverges_of_two_coloring GS rkS hk col hcol (restr μ₀ hclosed₀) haccS₀
  obtain ⟨ν, hclν, hrν, hkeepν, hEqν⟩ := hlift hrS
  refine ⟨ν, hrν, hkeepν, fun a b ha hb hbp => ?_⟩
  apply hstS.2 ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨hbp.1, fun h => hbp.2.1 (by rw [← hEqν] at h; exact congrArg Subtype.val h),
    by have h1 := hbp.2.2.1; rw [← hEqν]; exact h1,
    by have h2 := hbp.2.2.2; rw [← hEqν]; exact h2⟩

/-- When `PadsLocked3k`, `ChainClosed3k`, `QuietState3k`, `μ toutLast = tgLast`, and `B` has no
internal `k`-blocking pair, the entire matching `μ` is `k`-stable. -/
private theorem isKStable_of_quiet_and_B_stable {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hacc : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked3k hm (Nat.le_of_succ_le hk) μ)
    (hch : ChainClosed3k μ)
    (hq : QuietState3k μ)
    (htl : μ.val (mkN3 (toutLast3k ψ hm)) = mkN3 (tgLast3k ψ hm))
    (hB : ∀ u v : NonPad3k ψ, isBVert3k u = true → isBVert3k v = true →
      ¬ IsKBlockingPair (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
          (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkN3 u) (mkN3 v)) :
    IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hnot_last : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  have rtl_tg : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 (tgLast3k ψ hm)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (toutLast3k ψ hm)) =
        ([mkN3 (clnOf (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩))] ++
          priv3 (some (toutLast3k ψ hm)) (q1Idx k)) ++
        mkN3 (tgLast3k ψ hm) :: (mkN3 .inv :: priv3 (some (toutLast3k ψ hm)) (q2Idx k)) := by
      simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have rtl_inv : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 .inv) = k + 2 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (toutLast3k ψ hm)) =
        ([mkN3 (clnOf (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩))] ++
          priv3 (some (toutLast3k ψ hm)) (q1Idx k) ++ [mkN3 (tgLast3k ψ hm)]) ++
        mkN3 .inv :: priv3 (some (toutLast3k ψ hm)) (q2Idx k) := by
      simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hc3r := c3r_ranks hm hk
  have rr01 := hc3r.1
  have rr23 := hc3r.2.2.2.2.2.2.1
  have rc0inv := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc0c2 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc1c2 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hc3r
  rcases hq with ⟨hr01, hr23, hc0inv, hc1c2⟩
  have hr10 : μ.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    have := congrArg μ.val hr01; rw [μ.property] at this; exact this.symm
  have hr32 : μ.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    have := congrArg μ.val hr23; rw [μ.property] at this; exact this.symm
  have hinv_c0 : μ.val (mkN3 .inv) = mkN3 (.cyc ⟨0, by decide⟩) := by
    have := congrArg μ.val hc0inv; rw [μ.property] at this; exact this.symm
  have hc2c1 : μ.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
    have := congrArg μ.val hc1c2; rw [μ.property] at this; exact this.symm
  have hno_rk1 : ∀ {u v : Deg3kV ψ k},
      (deg3kProfile ψ hm hk1).rank u (μ.val u) = 1 →
      ¬ IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ u v := by
    intro u v hr1 hbp
    have hpos : 1 ≤ (deg3kProfile ψ hm hk1).rank u v := by
      have hmem : v ∈ deg3kPref ψ hm k hk1 u := hbp.1
      change 1 ≤ Roommates.Complexity.listRank (deg3kPref ψ hm k hk1) u v
      unfold Roommates.Complexity.listRank
      by_cases h1 : v = u
      · rw [if_pos h1]; omega
      · rw [if_neg h1, if_pos hmem]; omega
    have := hbp.2.2.1; rw [hr1] at this; omega
  have hbp_symm : ∀ {a b : Deg3kV ψ k},
      IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ a b →
      IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ b a := by
    intro a b h
    exact ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, μ.property]), h.2.2.2, h.2.2.1⟩
  have hno_nonB : ∀ (u v : NonPad3k ψ), isBVert3k u = false →
      ¬ IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ (mkN3 u) (mkN3 v) := by
    intro u v hnu hbp
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 u) := hbp.1
    cases u with
    | inv =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h <;> cases h
      · have := hbp.2.2.2; rw [htl, rtl_tg, rtl_inv] at this; omega
      · exact hbp.2.1 hinv_c0
    | cx j =>
      have hcx : μ.val (mkN3 (.cx j)) = mkN3 (.cy j) := by
        have := congrArg μ.val (hch j); rw [μ.property] at this; exact this.symm
      exact hno_rk1 (by rw [hcx]; exact rk_eq_1 hm hk1 rfl) hbp
    | cy j =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
      rcases hmem with h | h <;> cases h
      · split_ifs at hbp with hj0
        · exact hno_rk1 (by rw [hr01, rr01]) (hbp_symm hbp)
        · have hcx : μ.val (mkN3 (.cx ⟨j.val - 1, by have := j.isLt; omega⟩)) =
              mkN3 (.cy ⟨j.val - 1, by have := j.isLt; omega⟩) := by
            have := congrArg μ.val (hch ⟨j.val - 1, by have := j.isLt; omega⟩)
            rw [μ.property] at this; exact this.symm
          exact hno_rk1 (by rw [hcx]; exact rk_eq_1 hm hk1 rfl) (hbp_symm hbp)
      · exact hbp.2.1 (hch j)
    | cyc i =>
      fin_cases i
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with (h | h | h) | h <;> cases h
        · exact hno_rk1 (by rw [hr23, rr23]) (hbp_symm hbp)
        · exact hno_rk1 (by rw [hc1c2, rc1c2]) (hbp_symm hbp)
        · exact hbp.2.1 hc0inv
        · have := hbp.2.2.1; rw [hc0inv, rc0inv, rc0c2] at this; omega
      · exact hno_rk1 (by rw [hc1c2, rc1c2]) hbp
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h <;> cases h
        · have := hbp.2.2.2; rw [hc0inv, rc0inv, rc0c2] at this; omega
        · exact hbp.2.1 hc2c1
    | trig i =>
      fin_cases i
      · exact hno_rk1 (by rw [hr01, rr01]) hbp
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h <;> cases h
        · exact hno_rk1 (by rw [hc1c2, rc1c2]) (hbp_symm hbp)
        · exact hbp.2.1 hr10
      · exact hno_rk1 (by rw [hr23, rr23]) hbp
      · simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
        rcases hmem with h | h <;> cases h
        · exact hno_rk1 (by rw [hr01, rr01]) (hbp_symm hbp)
        · exact hbp.2.1 hr32
    | _ => simp [isBVert3k] at hnu
  refine ⟨hacc, fun a b hbp => ?_⟩
  rcases a with u | ⟨o, p⟩
  · rcases b with v | ⟨o, p⟩
    · cases hbu : isBVert3k u
      · exact hno_nonB u v hbu hbp
      · cases hbv : isBVert3k v
        · exact hno_nonB v u hbv (hbp_symm hbp)
        · exact hB u v hbu hbv hbp
    · exact no_bp_touching_pad_of_padsLocked3k hm hk1 hpad o p (mkN3 u) (hbp_symm hbp)
  · exact no_bp_touching_pad_of_padsLocked3k hm hk1 hpad o p b hbp

/-- Stage 2b combined: either reach a `k`-stable matching directly, or reach `PumpState3k` with
`μ inv = toutLast`, `ChainClosed3k`, and `PadsLocked3k`. -/
private theorem stage2b_to_pump_or_stable {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) :
    (∃ ν : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ ν ∧
      IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k ν) ∨
    (∃ ν : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ ν ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) ν ∧
      ChainClosed3k ν ∧
      PumpState3k ν ∧
      ν.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)) := by
  classical
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  obtain ⟨μ1, hr1, hpad1, hch1, hr01, hr23, _⟩ := stage2b_lock_R hm hk hacc₀ hpad₀ hch₀
  have hacc1 := kReachable_isAcceptable_3k hacc₀ hr1
  by_cases hinv : μ1.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)
  · obtain ⟨μ2, hr2, hpad2, hch2, hpump2, hinv2⟩ :=
      stage2b_finish_busy hm hk hacc1 hpad1 hch1 hr01 hr23 hinv
    exact Or.inr ⟨μ2, hr1.trans hr2, hpad2, hch2, hpump2, hinv2⟩
  · obtain ⟨μ2, hr2, hpad2, hch2, hq2, _⟩ :=
      stage2b_finish_free hm hk hacc1 hpad1 hch1 hr01 hr23 hinv
    have hacc2 := kReachable_isAcceptable_3k hacc1 hr2
    let P : Deg3kV ψ k → Prop := fun x => match x with | Sum.inl u => isBVert3k u = true | Sum.inr _ => False
    have hclosed2 : ∀ x, P x → P (μ2.val x) := by
      intro x hx
      rcases x with u | ⟨o, p⟩
      · dsimp [P] at hx
        rcases nonpad_partner_mem hm hk1 hacc2 hpad2 u with hs | ⟨w, hw, hmem⟩
        · rw [hs]; exact hx
        · rw [hw]; dsimp [P]
          by_contra hnw
          have hwf : isBVert3k w = false := by cases h : isBVert3k w <;> simp_all
          cases w with
          | inv =>
            have hinv_c0 : μ2.val (mkN3 .inv) = mkN3 (.cyc ⟨0, by decide⟩) := by
              have := congrArg μ2.val hq2.2.2.1; rw [μ2.property] at this; exact this.symm
            have := congrArg μ2.val hw; rw [μ2.property, hinv_c0] at this
            rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
          | cx j =>
            have hcx : μ2.val (mkN3 (.cx j)) = mkN3 (.cy j) := by
              have := congrArg μ2.val (hch2 j); rw [μ2.property] at this; exact this.symm
            have := congrArg μ2.val hw; rw [μ2.property, hcx] at this
            rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
          | cy j =>
            have := congrArg μ2.val hw; rw [μ2.property, hch2 j] at this
            rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
          | cyc i =>
            fin_cases i
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.2.1] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.2.2] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
            · have hc2 : μ2.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
                have := congrArg μ2.val hq2.2.2.2; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hc2] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
          | trig i =>
            fin_cases i
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.1] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
            · have hr10 : μ2.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
                have := congrArg μ2.val hq2.1; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hr10] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
            · have := congrArg μ2.val hw; rw [μ2.property, hq2.2.1] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
            · have hr32 : μ2.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
                have := congrArg μ2.val hq2.2.1; rw [μ2.property] at this; exact this.symm
              have := congrArg μ2.val hw; rw [μ2.property, hr32] at this
              rw [Sum.inl.inj this] at hx; simp [isBVert3k] at hx
          | _ => simp [isBVert3k] at hwf
      · cases hx
    let col : Subtype P → Bool := fun x => match x.val with | Sum.inl u => bColor3k u | Sum.inr _ => false
    have hcol : ∀ a b : Subtype P, (deg3kGraph ψ hm hk1).Adj a.val b.val → col a ≠ col b := by
      intro a b hab
      rcases a with ⟨u | _, ha⟩; swap; cases ha
      rcases b with ⟨v | _, hb⟩; swap; cases hb
      exact bColor3k_adj_ne hm hk1 ha hb hab
    obtain ⟨μ3, hr3, hkeep3, hB3⟩ := stabilize_closed_bipartite_3k hk1 P hacc2 hclosed2 col hcol
    have hacc3 := kReachable_isAcceptable_3k hacc2 hr3
    have hpad3 : PadsLocked3k hm hk1 μ3 := by
      refine ⟨fun o p => ?_, fun o p q hbp => ?_⟩
      · rw [hkeep3 (mkP3 o p) (by simp [P])]; exact hpad2.1 o p
      · have hp := hkeep3 (mkP3 o p) (by simp [P])
        have hq := hkeep3 (mkP3 o q) (by simp [P])
        exact hpad2.2 o p q ⟨hbp.1, by rw [← hp]; exact hbp.2.1, by rw [← hp]; exact hbp.2.2.1,
          by rw [← hq]; exact hbp.2.2.2⟩
    have hch3 : ChainClosed3k μ3 := fun j => (hkeep3 (mkN3 (.cy j)) (by simp [P, isBVert3k])).trans (hch2 j)
    have hq3 : QuietState3k μ3 :=
      ⟨(hkeep3 _ (by simp [P, isBVert3k])).trans hq2.1,
       (hkeep3 _ (by simp [P, isBVert3k])).trans hq2.2.1,
       (hkeep3 _ (by simp [P, isBVert3k])).trans hq2.2.2.1,
       (hkeep3 _ (by simp [P, isBVert3k])).trans hq2.2.2.2⟩
    by_cases htl : μ3.val (mkN3 (toutLast3k ψ hm)) = mkN3 (tgLast3k ψ hm)
    · exact Or.inl ⟨μ3, (hr1.trans hr2).trans hr3,
        isKStable_of_quiet_and_B_stable hm hk hacc3 hpad3 hch3 hq3 htl (fun u v hu hv => hB3 _ _ hu hv)⟩
    · have hnot_last : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
      have hinv3 : μ3.val (mkN3 .inv) = mkN3 (.cyc ⟨0, by decide⟩) := by
        have := congrArg μ3.val hq3.2.2.1; rw [μ3.property] at this; exact this.symm
      have htls : μ3.val (mkN3 (toutLast3k ψ hm)) = mkN3 (toutLast3k ψ hm) := by
        rcases nonpad_partner_mem hm hk1 hacc3 hpad3 (toutLast3k ψ hm) with hs | ⟨w, hw, hmem⟩
        · exact hs
        · simp only [toutLast3k, deg3kPref, hnot_last, ↓reduceDIte, ↓reduceIte,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_priv3] at hmem
          rcases hmem with h | h | h
          · cases h; exact False.elim (sound_cln_ne_target hch3 (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩) hw)
          · cases h; exact False.elim (htl hw)
          · cases h; have := congrArg μ3.val hw; rw [μ3.property, hinv3] at this; cases this
      have rtl_inv : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 .inv) = k + 2 := by
        have hsp : deg3kPref ψ hm k hk1 (mkN3 (toutLast3k ψ hm)) =
            ([mkN3 (clnOf (.tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩))] ++
              priv3 (some (toutLast3k ψ hm)) (q1Idx k) ++ [mkN3 (tgLast3k ψ hm)]) ++
            mkN3 .inv :: priv3 (some (toutLast3k ψ hm)) (q2Idx k) := by
          simp [toutLast3k, tgLast3k, deg3kPref, hnot_last, List.append_assoc]
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      have rtl_s : (deg3kProfile ψ hm hk1).rank (mkN3 (toutLast3k ψ hm)) (mkN3 (toutLast3k ψ hm)) = 2 * k + 2 := by
        rw [deg3kProfile_rank_self]; simp only [toutLast3k, deg3kPref, hnot_last, ↓reduceDIte, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
      have hc3r := c3r_ranks hm hk
      have rc0c2 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rc0s := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rc2c0 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rc2c1 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rinv_tl := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have rinv_c0 := hc3r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      clear hc3r
      have hbp1 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ3
          (mkN3 (toutLast3k ψ hm)) (mkN3 .inv) :=
        ⟨(by change mkN3 .inv ∈ deg3kPref ψ hm k hk1 _; simp [toutLast3k, deg3kPref, hnot_last]),
         (by rw [htls]; intro h; cases h),
         (by rw [htls, rtl_inv, rtl_s]; omega), (by rw [hinv3, rinv_tl, rinv_c0]; omega)⟩
      let μ4 := blockingMove μ3 ((deg3kGraph ψ hm hk1).ne_of_adj hbp1.1) hbp1.2.1
      have hacc4 := blockingMove_isAcceptable hacc3 hbp1.1 hbp1.2.1
      have hpad4 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad3 _ _ hbp1
      have hkeep4 : ∀ w : NonPad3k ψ, w ≠ toutLast3k ψ hm → w ≠ .inv → w ≠ .cyc ⟨0, by decide⟩ →
          μ4.val (mkN3 w) = μ3.val (mkN3 w) := by
        intro w h1 h2 h3
        exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
          (by rw [htls]; exact fun h => h1 (Sum.inl.inj h))
          (by rw [hinv3]; exact fun h => h3 (Sum.inl.inj h))
      have hc0s4 : μ4.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
        rw [← hinv3]; exact bm_val_old_right _ _ (by rw [hinv3]; intro h; cases h)
      have hc21_4 : μ4.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
        rw [hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        have := congrArg μ3.val hq3.2.2.2; rw [μ3.property] at this; exact this.symm
      have hbp2 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ4
          (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
        ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
         (by rw [hc0s4]; intro h; cases h),
         (by rw [hc0s4, rc0c2, rc0s]; omega), (by rw [hc21_4, rc2c0, rc2c1]; omega)⟩
      let μ5 := blockingMove μ4 ((deg3kGraph ψ hm hk1).ne_of_adj hbp2.1) hbp2.2.1
      have hkeep5 : ∀ w : NonPad3k ψ, (∀ i, w ≠ .cyc i) → μ5.val (mkN3 w) = μ4.val (mkN3 w) := by
        intro w hw
        exact bm_val_other _ _ (fun h => hw _ (Sum.inl.inj h)) (fun h => hw _ (Sum.inl.inj h))
          (by rw [hc0s4]; exact fun h => hw _ (Sum.inl.inj h))
          (by rw [hc21_4]; exact fun h => hw _ (Sum.inl.inj h))
      refine Or.inr ⟨μ5, (((hr1.trans hr2).trans hr3).tail ⟨hacc3, _, _, hbp1, rfl⟩).tail ⟨hacc4, _, _, hbp2, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpad4 _ _ hbp2,
        fun j => (hkeep5 _ (by intro _ h; cases h)).trans ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans (hch3 j)),
        ⟨(hkeep5 _ (by intro _ h; cases h)).trans ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hq3.1),
         (hkeep5 _ (by intro _ h; cases h)).trans ((hkeep4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hq3.2.1),
         bm_val_left _ _,
         by rw [← hc21_4]; exact bm_val_old_right _ _ (by rw [hc21_4]; intro h; cases h)⟩,
        (hkeep5 _ (by intro _ h; cases h)).trans (bm_val_right _ _)⟩


/-- 8-move trigger cycle: from `PumpState3k` + `ChainClosed3k`, frees `(cy 0, cx 0)` while restoring
`PumpState3k` and leaving every vertex outside `C_3 ∪ R ∪ {cy 0, cx 0}` unchanged. -/
private theorem pump_free_pair0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀) :
    ∃ μ₈ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₈ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₈ ∧
      PumpState3k μ₈ ∧
      μ₈.val (mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩)) = mkN3 (.cy ⟨0, by dsimp [numTargets]; omega⟩) ∧
      μ₈.val (mkN3 (.cx ⟨0, by dsimp [numTargets]; omega⟩)) = mkN3 (.cx ⟨0, by dsimp [numTargets]; omega⟩) ∧
      (∀ w : NonPad3k ψ, ¬ inC3R w →
        w ≠ .cy ⟨0, by dsimp [numTargets]; omega⟩ → w ≠ .cx ⟨0, by dsimp [numTargets]; omega⟩ →
        μ₈.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hz : 0 < numTargets ψ := by dsimp [numTargets]; omega
  have hr0_y0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.cy ⟨0, hz⟩)) = 2 * k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.trig ⟨0, by decide⟩)) =
        ([mkN3 (.trig ⟨1, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q1Idx k) ++
         [mkN3 (.trig ⟨3, by decide⟩)] ++ priv3 (some (.trig ⟨0, by decide⟩)) (q2Idx k)) ++
        mkN3 (.cy ⟨0, hz⟩) :: priv3 none (q1Idx k) := by simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hy0_r0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨0, hz⟩)) (mkN3 (.trig ⟨0, by decide⟩)) = 1 :=
    rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref]; rfl)
  have hy0_x0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy ⟨0, hz⟩)) (mkN3 (.cx ⟨0, hz⟩)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy ⟨0, hz⟩)) =
        ([mkN3 (.trig ⟨0, by decide⟩)] ++ priv3 (some (.cy ⟨0, hz⟩)) (q1Idx k)) ++
        mkN3 (.cx ⟨0, hz⟩) :: priv3 (some (.cy ⟨0, hz⟩)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hc := c3r_ranks hm hk
  have rr01 := hc.1
  have rr03 := hc.2.1
  have rr0s := hc.2.2.1
  have rr1c1 := hc.2.2.2.1
  have rr10 := hc.2.2.2.2.1
  have rr1s := hc.2.2.2.2.2.1
  have rr23 := hc.2.2.2.2.2.2.1
  have rr2c0 := hc.2.2.2.2.2.2.2.1
  have rr2s := hc.2.2.2.2.2.2.2.2.1
  have rr30 := hc.2.2.2.2.2.2.2.2.2.1
  have rr32 := hc.2.2.2.2.2.2.2.2.2.2.1
  have rr3s := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have rc0r2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc0c2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc0s := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc1c2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc1r1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc1s := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc2c0 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc2c1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rc2s := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hc
  rcases hp₀ with ⟨hr01, hr23, hc02, hc1s⟩
  have hr10 : μ₀.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    have := congrArg μ₀.val hr01; rw [μ₀.property] at this; exact this.symm
  have hr32 : μ₀.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    have := congrArg μ₀.val hr23; rw [μ₀.property] at this; exact this.symm
  have hc20 : μ₀.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
    have := congrArg μ₀.val hc02; rw [μ₀.property] at this; exact this.symm
  have hy0x0 : μ₀.val (mkN3 (.cy ⟨0, hz⟩)) = mkN3 (.cx ⟨0, hz⟩) := hch₀ ⟨0, hz⟩
  -- Move 1: `(c1, r1)`
  have hbp1 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
      (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) :=
    ⟨(by change mkN3 (.trig ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [hc1s]; intro h; cases h), (by rw [hc1s, rc1r1, rc1s]; omega), (by rw [hr10, rr1c1, rr10]; omega)⟩
  let μ1 := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp1.1) hbp1.2.1
  have hacc1 := blockingMove_isAcceptable hacc₀ hbp1.1 hbp1.2.1
  have hpad1 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp1
  have hk1_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ1.val (mkN3 w) = μ₀.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [hc1s]; exact fun h => hw (by cases h; trivial)) (by rw [hr10]; exact fun h => hw (by cases h; trivial))
  have m1_r0 : μ1.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨0, by decide⟩) := by
    rw [← hr10]; exact bm_val_old_right _ _ (by rw [hr10]; intro h; cases h)
  have m1_c1 : μ1.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := bm_val_left _ _
  have m1_r3 : μ1.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [hc1s]; intro h; cases h) (by rw [hr10]; intro h; cases h)]; exact hr32
  have m1_c0 : μ1.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [hc1s]; intro h; cases h) (by rw [hr10]; intro h; cases h)]; exact hc02
  have m1_y0 : μ1.val (mkN3 (.cy ⟨0, hz⟩)) = mkN3 (.cx ⟨0, hz⟩) := (hk1_out _ (by simp [inC3R])).trans hy0x0
  -- Move 2: `(r0, y0)`
  have hbp2 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ1
      (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.cy ⟨0, hz⟩)) :=
    ⟨(by change mkN3 (.cy ⟨0, hz⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m1_r0]; intro h; cases h), (by rw [m1_r0, hr0_y0, rr0s]; omega), (by rw [m1_y0, hy0_r0, hy0_x0]; omega)⟩
  let μ2 := blockingMove μ1 ((deg3kGraph ψ hm hk1).ne_of_adj hbp2.1) hbp2.2.1
  have hacc2 := blockingMove_isAcceptable hacc1 hbp2.1 hbp2.2.1
  have hpad2 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad1 _ _ hbp2
  have hk2_out : ∀ w : NonPad3k ψ, ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → w ≠ .cx ⟨0, hz⟩ →
      μ2.val (mkN3 w) = μ1.val (mkN3 w) := fun w hw hy hx =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hy (Sum.inl.inj h))
      (by rw [m1_r0]; exact fun h => hw (by cases h; trivial)) (by rw [m1_y0]; exact fun h => hx (Sum.inl.inj h))
  have m2_r0 : μ2.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.cy ⟨0, hz⟩) := bm_val_left _ _
  have m2_x0 : μ2.val (mkN3 (.cx ⟨0, hz⟩)) = mkN3 (.cx ⟨0, hz⟩) := by
    rw [← m1_y0]; exact bm_val_old_right _ _ (by rw [m1_y0]; intro h; cases h)
  have m2_r3 : μ2.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_r3
  have m2_c0 : μ2.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_c0
  have m2_c1 : μ2.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m1_r0]; intro h; cases h) (by rw [m1_y0]; intro h; cases h)]; exact m1_c1
  -- Move 3: `(r0, r3)`
  have hbp3 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ2
      (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) :=
    ⟨(by change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m2_r0]; intro h; cases h), (by rw [m2_r0, rr03, hr0_y0]; omega), (by rw [m2_r3, rr30, rr32]; omega)⟩
  let μ3 := blockingMove μ2 ((deg3kGraph ψ hm hk1).ne_of_adj hbp3.1) hbp3.2.1
  have hacc3 := blockingMove_isAcceptable hacc2 hbp3.1 hbp3.2.1
  have hpad3 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad2 _ _ hbp3
  have hk3_out : ∀ w : NonPad3k ψ, ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → μ3.val (mkN3 w) = μ2.val (mkN3 w) := fun w hw hy =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m2_r0]; exact fun h => hy (Sum.inl.inj h)) (by rw [m2_r3]; exact fun h => hw (by cases h; trivial))
  have m3_r0 : μ3.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := bm_val_left _ _
  have m3_y0 : μ3.val (mkN3 (.cy ⟨0, hz⟩)) = mkN3 (.cy ⟨0, hz⟩) := by
    rw [← m2_r0]; exact bm_val_old_left _ _ (by rw [m2_r0]; intro h; cases h)
  have m3_x0 : μ3.val (mkN3 (.cx ⟨0, hz⟩)) = mkN3 (.cx ⟨0, hz⟩) := (hk3_out _ (by simp [inC3R]) (by intro h; cases h)).trans m2_x0
  have m3_r2 : μ3.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨2, by decide⟩) := by
    rw [← m2_r3]; exact bm_val_old_right _ _ (by rw [m2_r3]; intro h; cases h)
  have m3_c0 : μ3.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m2_r0]; intro h; cases h) (by rw [m2_r3]; intro h; cases h)]; exact m2_c0
  have m3_c1 : μ3.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m2_r0]; intro h; cases h) (by rw [m2_r3]; intro h; cases h)]; exact m2_c1
  -- Move 4: `(r2, c0)`
  have hbp4 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ3
      (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.cyc ⟨0, by decide⟩)) :=
    ⟨(by change mkN3 (.cyc ⟨0, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m3_r2]; intro h; cases h), (by rw [m3_r2, rr2c0, rr2s]; omega), (by rw [m3_c0, rc0r2, rc0c2]; omega)⟩
  let μ4 := blockingMove μ3 ((deg3kGraph ψ hm hk1).ne_of_adj hbp4.1) hbp4.2.1
  have hacc4 := blockingMove_isAcceptable hacc3 hbp4.1 hbp4.2.1
  have hpad4 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad3 _ _ hbp4
  have hk4_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ4.val (mkN3 w) = μ3.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m3_r2]; exact fun h => hw (by cases h; trivial)) (by rw [m3_c0]; exact fun h => hw (by cases h; trivial))
  have m4_r2 : μ4.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := bm_val_left _ _
  have m4_c2 : μ4.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨2, by decide⟩) := by
    rw [← m3_c0]; exact bm_val_old_right _ _ (by rw [m3_c0]; intro h; cases h)
  have m4_c1 : μ4.val (mkN3 (.cyc ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m3_r2]; intro h; cases h) (by rw [m3_c0]; intro h; cases h)]; exact m3_c1
  have m4_r0 : μ4.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m3_r2]; intro h; cases h) (by rw [m3_c0]; intro h; cases h)]; exact m3_r0
  -- Move 5: `(c1, c2)`
  have hbp5 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ4
      (mkN3 (.cyc ⟨1, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
    ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m4_c1]; intro h; cases h), (by rw [m4_c1, rc1c2, rc1r1]; omega), (by rw [m4_c2, rc2c1, rc2s]; omega)⟩
  let μ5 := blockingMove μ4 ((deg3kGraph ψ hm hk1).ne_of_adj hbp5.1) hbp5.2.1
  have hacc5 := blockingMove_isAcceptable hacc4 hbp5.1 hbp5.2.1
  have hpad5 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad4 _ _ hbp5
  have hk5_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ5.val (mkN3 w) = μ4.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m4_c1]; exact fun h => hw (by cases h; trivial)) (by rw [m4_c2]; exact fun h => hw (by cases h; trivial))
  have m5_c2 : μ5.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := bm_val_right _ _
  have m5_r1 : μ5.val (mkN3 (.trig ⟨1, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rw [← m4_c1]; exact bm_val_old_left _ _ (by rw [m4_c1]; intro h; cases h)
  have m5_r0 : μ5.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m4_c1]; intro h; cases h) (by rw [m4_c2]; intro h; cases h)]; exact m4_r0
  have m5_r2 : μ5.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m4_c1]; intro h; cases h) (by rw [m4_c2]; intro h; cases h)]; exact m4_r2
  -- Move 6: `(r0, r1)`
  have hbp6 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ5
      (mkN3 (.trig ⟨0, by decide⟩)) (mkN3 (.trig ⟨1, by decide⟩)) :=
    ⟨(by change mkN3 (.trig ⟨1, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m5_r0]; intro h; cases h), (by rw [m5_r0, rr01, rr03]; omega), (by rw [m5_r1, rr10, rr1s]; omega)⟩
  let μ6 := blockingMove μ5 ((deg3kGraph ψ hm hk1).ne_of_adj hbp6.1) hbp6.2.1
  have hacc6 := blockingMove_isAcceptable hacc5 hbp6.1 hbp6.2.1
  have hpad6 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad5 _ _ hbp6
  have hk6_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ6.val (mkN3 w) = μ5.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m5_r0]; exact fun h => hw (by cases h; trivial)) (by rw [m5_r1]; exact fun h => hw (by cases h; trivial))
  have m6_r0 : μ6.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := bm_val_left _ _
  have m6_r3 : μ6.val (mkN3 (.trig ⟨3, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := by
    rw [← m5_r0]; exact bm_val_old_left _ _ (by rw [m5_r0]; intro h; cases h)
  have m6_r2 : μ6.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m5_r0]; intro h; cases h) (by rw [m5_r1]; intro h; cases h)]; exact m5_r2
  have m6_c2 : μ6.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m5_r0]; intro h; cases h) (by rw [m5_r1]; intro h; cases h)]; exact m5_c2
  -- Move 7: `(r2, r3)`
  have hbp7 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ6
      (mkN3 (.trig ⟨2, by decide⟩)) (mkN3 (.trig ⟨3, by decide⟩)) :=
    ⟨(by change mkN3 (.trig ⟨3, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m6_r2]; intro h; cases h), (by rw [m6_r2, rr23, rr2c0]; omega), (by rw [m6_r3, rr32, rr3s]; omega)⟩
  let μ7 := blockingMove μ6 ((deg3kGraph ψ hm hk1).ne_of_adj hbp7.1) hbp7.2.1
  have hacc7 := blockingMove_isAcceptable hacc6 hbp7.1 hbp7.2.1
  have hpad7 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad6 _ _ hbp7
  have hk7_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ7.val (mkN3 w) = μ6.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m6_r2]; exact fun h => hw (by cases h; trivial)) (by rw [m6_r3]; exact fun h => hw (by cases h; trivial))
  have m7_r2 : μ7.val (mkN3 (.trig ⟨2, by decide⟩)) = mkN3 (.trig ⟨3, by decide⟩) := bm_val_left _ _
  have m7_c0 : μ7.val (mkN3 (.cyc ⟨0, by decide⟩)) = mkN3 (.cyc ⟨0, by decide⟩) := by
    rw [← m6_r2]; exact bm_val_old_left _ _ (by rw [m6_r2]; intro h; cases h)
  have m7_r0 : μ7.val (mkN3 (.trig ⟨0, by decide⟩)) = mkN3 (.trig ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m6_r2]; intro h; cases h) (by rw [m6_r3]; intro h; cases h)]; exact m6_r0
  have m7_c2 : μ7.val (mkN3 (.cyc ⟨2, by decide⟩)) = mkN3 (.cyc ⟨1, by decide⟩) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m6_r2]; intro h; cases h) (by rw [m6_r3]; intro h; cases h)]; exact m6_c2
  -- Move 8: `(c0, c2)`
  have hbp8 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ7
      (mkN3 (.cyc ⟨0, by decide⟩)) (mkN3 (.cyc ⟨2, by decide⟩)) :=
    ⟨(by change mkN3 (.cyc ⟨2, by decide⟩) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m7_c0]; intro h; cases h), (by rw [m7_c0, rc0c2, rc0s]; omega), (by rw [m7_c2, rc2c0, rc2c1]; omega)⟩
  let μ8 := blockingMove μ7 ((deg3kGraph ψ hm hk1).ne_of_adj hbp8.1) hbp8.2.1
  have hk8_out : ∀ w : NonPad3k ψ, ¬ inC3R w → μ8.val (mkN3 w) = μ7.val (mkN3 w) := fun w hw =>
    bm_val_other _ _ (fun h => hw (by cases h; trivial)) (fun h => hw (by cases h; trivial))
      (by rw [m7_c0]; exact fun h => hw (by cases h; trivial)) (by rw [m7_c2]; exact fun h => hw (by cases h; trivial))
  have hkeep : ∀ w : NonPad3k ψ, ¬ inC3R w → w ≠ .cy ⟨0, hz⟩ → w ≠ .cx ⟨0, hz⟩ → μ8.val (mkN3 w) = μ₀.val (mkN3 w) := by
    intro w hw hy hx
    rw [hk8_out w hw, hk7_out w hw, hk6_out w hw, hk5_out w hw, hk4_out w hw, hk3_out w hw hy, hk2_out w hw hy hx, hk1_out w hw]
  have hr : KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ8 :=
    ((((((((Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp1, rfl⟩).tail ⟨hacc1, _, _, hbp2, rfl⟩).tail
      ⟨hacc2, _, _, hbp3, rfl⟩).tail ⟨hacc3, _, _, hbp4, rfl⟩).tail ⟨hacc4, _, _, hbp5, rfl⟩).tail
      ⟨hacc5, _, _, hbp6, rfl⟩).tail ⟨hacc6, _, _, hbp7, rfl⟩).tail ⟨hacc7, _, _, hbp8, rfl⟩)
  refine ⟨μ8, hr, padsLocked3k_of_blockingMove_nonpad hm hk1 hpad7 _ _ hbp8, ?_, ?_, ?_, hkeep⟩
  · refine ⟨?_, ?_, bm_val_left _ _, ?_⟩
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m7_c0]; intro h; cases h) (by rw [m7_c2]; intro h; cases h)]; exact m7_r0
    · rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h) (by rw [m7_c0]; intro h; cases h) (by rw [m7_c2]; intro h; cases h)]; exact m7_r2
    · rw [← m7_c2]; exact bm_val_old_right _ _ (by rw [m7_c2]; intro h; cases h)
  · rw [hk8_out _ (by simp [inC3R]), hk7_out _ (by simp [inC3R]), hk6_out _ (by simp [inC3R]),
        hk5_out _ (by simp [inC3R]), hk4_out _ (by simp [inC3R])]; exact m3_y0
  · rw [hk8_out _ (by simp [inC3R]), hk7_out _ (by simp [inC3R]), hk6_out _ (by simp [inC3R]),
        hk5_out _ (by simp [inC3R]), hk4_out _ (by simp [inC3R])]; exact m3_x0


/-- For every target `t`, its reset-chain mate `clnOf t` is at rank `1` in `targetToNonPad t`'s list, and
every other non-pad vertex adjacent to (or equal to) `targetToNonPad t` has rank `≥ k + 1`. -/
private theorem target_ranks {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (t : Target3k ψ) :
    let hk1 : 1 ≤ k := Nat.le_of_succ_le hk
    (deg3kProfile ψ hm hk1).rank (mkN3 (targetToNonPad t)) (mkN3 (clnOf t)) = 1 ∧
    (∀ w : NonPad3k ψ, w ≠ clnOf t →
      (w = targetToNonPad t ∨ (deg3kGraph ψ hm hk1).Adj (mkN3 (targetToNonPad t)) (mkN3 w)) →
      k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (targetToNonPad t)) (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have helper : ∀ (u c n1 n2 : NonPad3k ψ),
      deg3kPref ψ hm k hk1 (mkN3 u) =
        [mkN3 c] ++ priv3 (some u) (q1Idx k) ++ [mkN3 n1, mkN3 n2] ++ priv3 (some u) (q2Idx k) →
      (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 c) = 1 ∧
      (∀ w : NonPad3k ψ, w ≠ c →
        (w = u ∨ (deg3kGraph ψ hm hk1).Adj (mkN3 u) (mkN3 w)) →
        k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 w)) := by
    intro u c n1 n2 hpref
    refine ⟨rk_eq_1 hm hk1 (post := priv3 (some u) (q1Idx k) ++ [mkN3 n1, mkN3 n2] ++ priv3 (some u) (q2Idx k))
      (by simpa [List.append_assoc] using hpref), ?_⟩
    intro w hwc hw
    rcases hw with rfl | hadj
    · rw [deg3kProfile_rank_self, hpref]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    · have hmem : mkN3 w ∈ deg3kPref ψ hm k hk1 (mkN3 u) := hadj
      rw [hpref] at hmem
      have hnp : ∀ (l : List (LocalPad k)), mkN3 w ∉ priv3 (some u) l := fun l hm' => by
        simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h | h
      · exact absurd (Sum.inl.inj h) hwc
      · cases Sum.inl.inj h
        have hsp : deg3kPref ψ hm k hk1 (mkN3 u) =
            ([mkN3 c] ++ priv3 (some u) (q1Idx k)) ++ mkN3 n1 :: (mkN3 n2 :: priv3 (some u) (q2Idx k)) := by
          simpa [List.append_assoc] using hpref
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
      · cases Sum.inl.inj h
        have hsp : deg3kPref ψ hm k hk1 (mkN3 u) =
            ([mkN3 c] ++ priv3 (some u) (q1Idx k) ++ [mkN3 n1]) ++ mkN3 n2 :: priv3 (some u) (q2Idx k) := by
          simpa [List.append_assoc] using hpref
        rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  cases t with
  | b0 y => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | b1 y => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | b2 y => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | p1 y => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | p2 y => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | mA cl => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | mB c => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | e cl => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
  | tout g => exact helper _ _ _ _ (by simp [targetToNonPad, deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)

/-- 2-move chain-advance step: advances the free chain pair from index `i` to `i + 1`. -/
private theorem teleport_free_pair {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (i : Fin (numTargets ψ)) (hlt : i.val + 1 < numTargets ψ)
    (hyi : μ₀.val (mkN3 (.cy i)) = mkN3 (.cy i))
    (hxi : μ₀.val (mkN3 (.cx i)) = mkN3 (.cx i))
    (hnext : μ₀.val (mkN3 (.cy ⟨i.val + 1, hlt⟩)) = mkN3 (.cx ⟨i.val + 1, hlt⟩)) :
    ∃ μ₂ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₂ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₂ ∧
      μ₂.val (mkN3 (.cy i)) = mkN3 (.cx i) ∧
      μ₂.val (mkN3 (.cy ⟨i.val + 1, hlt⟩)) = mkN3 (.cy ⟨i.val + 1, hlt⟩) ∧
      μ₂.val (mkN3 (.cx ⟨i.val + 1, hlt⟩)) = mkN3 (.cx ⟨i.val + 1, hlt⟩) ∧
      (∀ w : NonPad3k ψ,
        w ≠ .cy i → w ≠ .cx i → w ≠ .cy ⟨i.val + 1, hlt⟩ → w ≠ .cx ⟨i.val + 1, hlt⟩ →
        μ₂.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  let i' : Fin (numTargets ψ) := ⟨i.val + 1, hlt⟩
  have hne_ii : i ≠ i' := fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega
  have hrx_y : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx i)) (mkN3 (.cy i)) = 1 :=
    rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)
  have hrx_yn : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx i)) (mkN3 (.cy i')) = k + 2 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx i)) =
        ([mkN3 (.cy i)] ++ priv3 (some (.cx i)) (q1Idx k) ++ [mkN3 (targetToNonPad (finToTarget ψ i))]) ++
        mkN3 (.cy i') :: priv3 (some (.cx i)) (q2Idx k) := by
      simp [deg3kPref, hlt, i', List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hrx_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx i)) (mkN3 (.cx i)) = 2 * k + 2 := by
    rw [deg3kProfile_rank_self]
    simp only [deg3kPref, hlt, dite_true, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hry_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy i)) (mkN3 (.cx i)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy i)) =
        ([mkN3 (if i.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨i.val - 1, by have := i.isLt; omega⟩)] ++
          priv3 (some (.cy i)) (q1Idx k)) ++
        mkN3 (.cx i) :: priv3 (some (.cy i)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hry_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy i)) (mkN3 (.cy i)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]
    simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hryn_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy i')) (mkN3 (.cx i)) = 1 := by
    have hnz : i'.val ≠ 0 := by dsimp [i']; omega
    have hsub : (⟨i'.val - 1, by have := i'.isLt; omega⟩ : Fin (numTargets ψ)) = i := by
      apply Fin.ext; dsimp [i']
    exact rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, hnz, hsub, List.append_assoc]; rfl)
  have hryn_xn : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy i')) (mkN3 (.cx i')) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy i')) =
        ([mkN3 (if i'.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨i'.val - 1, by have := i'.isLt; omega⟩)] ++
          priv3 (some (.cy i')) (q1Idx k)) ++
        mkN3 (.cx i') :: priv3 (some (.cy i')) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  -- Move 1: `(cx i, cy i')`
  have hbp1 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀
      (mkN3 (.cx i)) (mkN3 (.cy i')) :=
    ⟨(by change mkN3 (.cy i') ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref, hlt, i']),
     (by rw [hxi]; intro h; cases h), (by rw [hxi, hrx_yn, hrx_s]; omega),
     (by rw [hnext, hryn_x, hryn_xn]; omega)⟩
  let μ1 := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp1.1) hbp1.2.1
  have hacc1 := blockingMove_isAcceptable hacc₀ hbp1.1 hbp1.2.1
  have hpad1 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp1
  have m1_xi : μ1.val (mkN3 (.cx i)) = mkN3 (.cy i') := bm_val_left _ _
  have m1_yi : μ1.val (mkN3 (.cy i)) = mkN3 (.cy i) := by
    rw [bm_val_other _ _ (by intro h; cases h) (by intro h; exact hne_ii (NonPad3k.cy.inj (Sum.inl.inj h)))
      (by rw [hxi]; intro h; cases h) (by rw [hnext]; intro h; cases h)]; exact hyi
  have m1_xn : μ1.val (mkN3 (.cx i')) = mkN3 (.cx i') := by
    rw [← hnext]; exact bm_val_old_right _ _ (by rw [hnext]; intro h; cases h)
  -- Move 2: `(cx i, cy i)`
  have hbp2 : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ1
      (mkN3 (.cx i)) (mkN3 (.cy i)) :=
    ⟨(by change mkN3 (.cy i) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
     (by rw [m1_xi]; intro h; exact hne_ii (NonPad3k.cy.inj (Sum.inl.inj h)).symm),
     (by rw [m1_xi, hrx_y, hrx_yn]; omega), (by rw [m1_yi, hry_x, hry_s]; omega)⟩
  let μ2 := blockingMove μ1 ((deg3kGraph ψ hm hk1).ne_of_adj hbp2.1) hbp2.2.1
  refine ⟨μ2, (Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp1, rfl⟩).tail ⟨hacc1, _, _, hbp2, rfl⟩,
    padsLocked3k_of_blockingMove_nonpad hm hk1 hpad1 _ _ hbp2, bm_val_right _ _, ?_, ?_, ?_⟩
  · rw [← m1_xi]; exact bm_val_old_left _ _ (by rw [m1_xi]; intro h; cases h)
  · rw [bm_val_other _ _ (by intro h; exact hne_ii (NonPad3k.cx.inj (Sum.inl.inj h)).symm)
      (by intro h; cases h) (by rw [m1_xi]; intro h; cases h) (by rw [m1_yi]; intro h; cases h)]; exact m1_xn
  · intro w h1 h2 h3 h4
    rw [bm_val_other _ _ (fun h => h2 (Sum.inl.inj h)) (fun h => h1 (Sum.inl.inj h))
      (by rw [m1_xi]; exact fun h => h3 (Sum.inl.inj h)) (by rw [m1_yi]; exact fun h => h1 (Sum.inl.inj h)),
      bm_val_other _ _ (fun h => h2 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
      (by rw [hxi]; exact fun h => h2 (Sum.inl.inj h)) (by rw [hnext]; exact fun h => h4 (Sum.inl.inj h))]


/-- Trigger, advance the free chain pair to `j`, clear `targetToNonPad (finToTarget ψ j)` (and its partner, if any),
and close the chain back to `ChainClosed3k` + `PumpState3k`. Every other non-pad vertex is
untouched. -/
private theorem pump_and_clear {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (j : Fin (numTargets ψ)) :
    let u := targetToNonPad (finToTarget ψ j)
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 u) = mkN3 u ∧
      μ₁.val (μ₀.val (mkN3 u)) = μ₀.val (mkN3 u) ∧
      (∀ w : NonPad3k ψ, w ≠ u → mkN3 w ≠ μ₀.val (mkN3 u) →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hz : 0 < numTargets ψ := by dsimp [numTargets]; omega
  intro u
  have hu_nc3r : ¬ inC3R u := by
    dsimp [u]; cases finToTarget ψ j <;> simp [targetToNonPad, inC3R]
  have hu_nch : ∀ i : Fin (numTargets ψ), u ≠ .cy i ∧ u ≠ .cx i := by
    intro i; dsimp [u]; cases finToTarget ψ j <;> simp [targetToNonPad]
  -- Step 1: free `(cy 0, cx 0)` via the 8-move trigger cycle
  obtain ⟨μp, hrp, hpadp, hpp, hyp0, hxp0, hkeepp⟩ := pump_free_pair0 hm hk hacc₀ hpad₀ hch₀ hp₀
  have haccp := kReachable_isAcceptable_3k hacc₀ hrp
  -- Step 2: advance the free pair from `0` to `j` by induction on `n ≤ j.val`
  have htele : ∀ n (hn : n < numTargets ψ),
      ∃ μt : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μp μt ∧
        PadsLocked3k hm hk1 μt ∧
        PumpState3k μt ∧
        μt.val (mkN3 (.cy ⟨n, hn⟩)) = mkN3 (.cy ⟨n, hn⟩) ∧
        μt.val (mkN3 (.cx ⟨n, hn⟩)) = mkN3 (.cx ⟨n, hn⟩) ∧
        (∀ i : Fin (numTargets ψ), i.val ≠ n → μt.val (mkN3 (.cy i)) = mkN3 (.cx i)) ∧
        (∀ w : NonPad3k ψ, ¬ inC3R w → (∀ i : Fin (numTargets ψ), w ≠ .cy i ∧ w ≠ .cx i) →
          μt.val (mkN3 w) = μ₀.val (mkN3 w)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨μp, Relation.ReflTransGen.refl, hpadp, hpp, hyp0, hxp0, ?_, ?_⟩
      · intro i hi
        rw [hkeepp _ (by simp [inC3R]) (fun h => hi (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)]
        exact hch₀ i
      · intro w hnc hno
        exact hkeepp w hnc (hno ⟨0, hz⟩).1 (hno ⟨0, hz⟩).2
    | succ n ih =>
      intro hn
      have hn' : n < numTargets ψ := by omega
      obtain ⟨μt, hrt, hpadt, hpt, hyn, hxn, hrest, hkeep⟩ := ih hn'
      have hacct := kReachable_isAcceptable_3k haccp hrt
      have hnext : μt.val (mkN3 (.cy ⟨n + 1, hn⟩)) = mkN3 (.cx ⟨n + 1, hn⟩) := hrest ⟨n + 1, hn⟩ (by dsimp; omega)
      obtain ⟨μt', hrt', hpadt', hcln, hyn', hxn', hkt'⟩ :=
        teleport_free_pair hm hk hacct hpadt ⟨n, hn'⟩ hn hyn hxn hnext
      refine ⟨μt', hrt.trans hrt', hpadt', ?_, hyn', hxn', ?_, ?_⟩
      · rcases hpt with ⟨h1, h2, h3, h4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h1
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h2
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h3
        · rw [hkt' _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact h4
      · intro i hi
        by_cases hin : i.val = n
        · have heq : i = ⟨n, hn'⟩ := Fin.ext hin
          rw [heq]; exact hcln
        · rw [hkt' _ (fun h => hin (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)
            (fun h => hi (congrArg Fin.val (NonPad3k.cy.inj h))) (by intro h; cases h)]
          exact hrest i hin
      · intro w hnc hno
        rw [hkt' w (hno ⟨n, hn'⟩).1 (hno ⟨n, hn'⟩).2 (hno ⟨n + 1, hn⟩).1 (hno ⟨n + 1, hn⟩).2]
        exact hkeep w hnc hno
  obtain ⟨μt, hrt, hpadt, hpt, hyj, hxj, hrest, hkeep⟩ := htele j.val j.isLt
  have hj_eq : (⟨j.val, j.isLt⟩ : Fin (numTargets ψ)) = j := Fin.eta j _
  rw [hj_eq] at hyj hxj
  have hacct := kReachable_isAcceptable_3k haccp hrt
  have hkeep_u : μt.val (mkN3 u) = μ₀.val (mkN3 u) := hkeep u hu_nc3r hu_nch
  -- Ranks on `cx j` and `cy j`
  have hrx_y : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx j)) (mkN3 (.cy j)) = 1 :=
    rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)
  have hrx_u : (deg3kProfile ψ hm hk1).rank (mkN3 (.cx j)) (mkN3 u) = k + 1 := by
    by_cases hlt : j.val + 1 < numTargets ψ
    · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx j)) =
          ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
          mkN3 u :: (mkN3 (.cy ⟨j.val + 1, hlt⟩) :: priv3 (some (.cx j)) (q2Idx k)) := by
        simp [deg3kPref, hlt, u, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    · have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cx j)) =
          ([mkN3 (.cy j)] ++ priv3 (some (.cx j)) (q1Idx k)) ++
          mkN3 u :: priv3 (some (.cx j)) (q2Idx k) := by
        simp [deg3kPref, hlt, u, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hrx_s : 2 * k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 (.cx j)) (mkN3 (.cx j)) := by
    rw [deg3kProfile_rank_self]
    by_cases hlt : j.val + 1 < numTargets ψ
    · simp only [deg3kPref, hlt, dite_true, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    · simp only [deg3kPref, hlt, dite_false, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hry_x : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy j)) (mkN3 (.cx j)) = k + 1 := by
    have hsp : deg3kPref ψ hm k hk1 (mkN3 (.cy j)) =
        ([mkN3 (if j.val = 0 then .trig ⟨0, by decide⟩ else .cx ⟨j.val - 1, by have := j.isLt; omega⟩)] ++
          priv3 (some (.cy j)) (q1Idx k)) ++
        mkN3 (.cx j) :: priv3 (some (.cy j)) (q2Idx k) := by
      simp [deg3kPref, List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  have hry_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.cy j)) (mkN3 (.cy j)) = 2 * k + 1 := by
    rw [deg3kProfile_rank_self]
    simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
      length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
  have hadj_xy : (deg3kGraph ψ hm hk1).Adj (mkN3 (.cx j)) (mkN3 (.cy j)) := by
    change mkN3 (.cy j) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]
  have hadj_xu : (deg3kGraph ψ hm hk1).Adj (mkN3 (.cx j)) (mkN3 u) := by
    change mkN3 u ∈ deg3kPref ψ hm k hk1 _
    by_cases hlt : j.val + 1 < numTargets ψ <;> simp [deg3kPref, hlt, u]
  -- Case split: is `u` already single in `μ₀`?
  by_cases hsingle : μ₀.val (mkN3 u) = mkN3 u
  · -- Just close `(cx j, cy j)`
    have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μt
        (mkN3 (.cx j)) (mkN3 (.cy j)) :=
      ⟨hadj_xy, (by rw [hxj]; intro h; cases h), (by rw [hxj, hrx_y]; omega), (by rw [hyj, hry_x, hry_s]; omega)⟩
    let μ1 := blockingMove μt ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hkept_all : ∀ w : NonPad3k ψ, w ≠ .cx j → w ≠ .cy j → μ1.val (mkN3 w) = μt.val (mkN3 w) := fun w h1 h2 =>
      bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
        (by rw [hxj]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hyj]; exact fun h => h2 (Sum.inl.inj h))
    refine ⟨μ1, (hrp.trans hrt).tail ⟨hacct, _, _, hbp, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpadt _ _ hbp, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst hij; exact bm_val_right _ _
      · rw [hkept_all _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h))]
        exact hrest i (fun h => hij (Fin.ext h))
    · rcases hpt with ⟨h1, h2, h3, h4⟩
      exact ⟨(hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h1,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h2,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h3,
             (hkept_all _ (by intro h; cases h) (by intro h; cases h)).trans h4⟩
    · rw [hkept_all u (hu_nch j).2 (hu_nch j).1, hkeep_u, hsingle]
    · rw [hsingle, hkept_all u (hu_nch j).2 (hu_nch j).1, hkeep_u, hsingle]
    · intro w hw1 _
      by_cases hc : inC3R w
      · rcases hpt with ⟨p1, p2, p3, p4⟩; rcases hp₀ with ⟨q1, q2, q3, q4⟩
        have ht0 : μt.val (mkN3 w) = μ₀.val (mkN3 w) := by
          cases w with
          | trig r =>
            fin_cases r
            · rw [p1, q1]
            · have := congrArg μt.val p1; rw [μt.property] at this
              have h0 := congrArg μ₀.val q1; rw [μ₀.property] at h0; rw [← this, ← h0]
            · rw [p2, q2]
            · have := congrArg μt.val p2; rw [μt.property] at this
              have h0 := congrArg μ₀.val q2; rw [μ₀.property] at h0; rw [← this, ← h0]
          | cyc r =>
            fin_cases r
            · rw [p3, q3]
            · rw [p4, q4]
            · have := congrArg μt.val p3; rw [μt.property] at this
              have h0 := congrArg μ₀.val q3; rw [μ₀.property] at h0; rw [← this, ← h0]
          | _ => simp [inC3R] at hc
        rw [hkept_all w (by intro h; subst h; simp [inC3R] at hc) (by intro h; subst h; simp [inC3R] at hc), ht0]
      · by_cases hch_w : ∃ i : Fin (numTargets ψ), w = .cy i ∨ w = .cx i
        · rcases hch_w with ⟨i, rfl | rfl⟩
          · by_cases hij : i = j
            · rw [hij, bm_val_right _ _, hch₀ j]
            · rw [hkept_all _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h)),
                  hrest i (fun h => hij (Fin.ext h)), hch₀ i]
          · by_cases hij : i = j
            · rw [hij]
              have h0 := congrArg μ₀.val (hch₀ j); rw [μ₀.property] at h0
              rw [bm_val_left _ _, ← h0]
            · have h0 := congrArg μ₀.val (hch₀ i); rw [μ₀.property] at h0
              have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
              rw [hkept_all _ (fun h => hij (NonPad3k.cx.inj h)) (by intro h; cases h), ← ht, ← h0]
        · push_neg at hch_w
          rw [hkept_all w (hch_w j).2 (hch_w j).1, hkeep w hc hch_w]
  · -- `u` is matched to some non-pad `v ≠ u`; fire `(cx j, u)` then `(cx j, cy j)`
    obtain ⟨v, hv_eq⟩ := partner_nonpad_of_padsLocked3k hm hk1 hpadt u
    have hvu_ne : v ≠ u := fun h => hsingle (by rw [← hkeep_u, hv_eq, h])
    have hv_nc3r : ¬ inC3R v := by
      intro hvc
      have hback : μt.val (mkN3 v) = mkN3 u := by
        have := congrArg μt.val hv_eq; rw [μt.property] at this; exact this.symm
      rcases hpt with ⟨p1, p2, p3, p4⟩
      cases v with
      | trig r =>
        fin_cases r
        · rw [p1] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
        · have := congrArg μt.val p1; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
        · rw [p2] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
        · have := congrArg μt.val p2; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
      | cyc r =>
        fin_cases r
        · rw [p3] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
        · rw [p4] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
        · have := congrArg μt.val p3; rw [μt.property] at this
          rw [← this] at hback; exact hu_nc3r (by rw [← Sum.inl.inj hback]; trivial)
      | _ => simp [inC3R] at hvc
    have hv_nch : ∀ i : Fin (numTargets ψ), v ≠ .cy i ∧ v ≠ .cx i := by
      intro i
      have hback : μt.val (mkN3 v) = mkN3 u := by
        have := congrArg μt.val hv_eq; rw [μt.property] at this; exact this.symm
      constructor
      · intro h; subst h
        by_cases hij : i = j
        · rw [hij, hyj] at hback; exact (hu_nch j).1 (Sum.inl.inj hback).symm
        · rw [hrest i (fun h => hij (Fin.ext h))] at hback; exact (hu_nch i).2 (Sum.inl.inj hback).symm
      · intro h; subst h
        by_cases hij : i = j
        · rw [hij, hxj] at hback; exact (hu_nch j).2 (Sum.inl.inj hback).symm
        · have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
          rw [← ht] at hback; exact (hu_nch i).1 (Sum.inl.inj hback).symm
    have hcln_eq : clnOf (finToTarget ψ j) = .cx j := by
      unfold clnOf; rw [targetToFin_finToTarget]
    have htr := target_ranks hm hk (finToTarget ψ j)
    have hru_x : (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 (.cx j)) = 1 := by
      rw [← hcln_eq]; exact htr.1
    have hru_v : k + 1 ≤ (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 v) := by
      apply htr.2 v (by rw [hcln_eq]; exact (hv_nch j).2)
      rcases hacct (mkN3 u) with hs | hadj
      · rw [hv_eq] at hs; exact Or.inl (Sum.inl.inj hs)
      · rw [hv_eq] at hadj; exact Or.inr hadj
    -- Move A: `(cx j, u)`
    have hbpA : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μt
        (mkN3 (.cx j)) (mkN3 u) :=
      ⟨hadj_xu, (by rw [hxj]; exact fun h => (hu_nch j).2 (Sum.inl.inj h).symm),
       (by rw [hxj, hrx_u]; omega), (by rw [hv_eq, hru_x]; omega)⟩
    let μA := blockingMove μt ((deg3kGraph ψ hm hk1).ne_of_adj hbpA.1) hbpA.2.1
    have haccA := blockingMove_isAcceptable hacct hbpA.1 hbpA.2.1
    have hpadA := padsLocked3k_of_blockingMove_nonpad hm hk1 hpadt _ _ hbpA
    have mA_xj : μA.val (mkN3 (.cx j)) = mkN3 u := bm_val_left _ _
    have mA_yj : μA.val (mkN3 (.cy j)) = mkN3 (.cy j) := by
      rw [bm_val_other _ _ (by intro h; cases h) (fun h => (hu_nch j).1 (Sum.inl.inj h).symm)
        (by rw [hxj]; intro h; cases h) (by rw [hv_eq]; exact fun h => (hv_nch j).1 (Sum.inl.inj h).symm)]
      exact hyj
    have mA_v : μA.val (mkN3 v) = mkN3 v := by
      rw [← hv_eq]; exact bm_val_old_right _ _ (by rw [hv_eq]; exact fun h => hvu_ne (Sum.inl.inj h))
    -- Move B: `(cx j, cy j)`
    have hbpB : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μA
        (mkN3 (.cx j)) (mkN3 (.cy j)) :=
      ⟨hadj_xy, (by rw [mA_xj]; exact fun h => (hu_nch j).1 (Sum.inl.inj h)),
       (by rw [mA_xj, hrx_y, hrx_u]; omega), (by rw [mA_yj, hry_x, hry_s]; omega)⟩
    let μ1 := blockingMove μA ((deg3kGraph ψ hm hk1).ne_of_adj hbpB.1) hbpB.2.1
    have hkept_AB : ∀ w : NonPad3k ψ, w ≠ .cx j → w ≠ .cy j → w ≠ u → w ≠ v →
        μ1.val (mkN3 w) = μt.val (mkN3 w) := fun w h1 h2 h3 h4 => by
      rw [bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
          (by rw [mA_xj]; exact fun h => h3 (Sum.inl.inj h)) (by rw [mA_yj]; exact fun h => h2 (Sum.inl.inj h)),
        bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
          (by rw [hxj]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hv_eq]; exact fun h => h4 (Sum.inl.inj h))]
    refine ⟨μ1, ((hrp.trans hrt).tail ⟨hacct, _, _, hbpA, rfl⟩).tail ⟨haccA, _, _, hbpB, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpadA _ _ hbpB, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst hij; exact bm_val_right _ _
      · rw [hkept_AB _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h))
            (fun h => (hu_nch i).1 h.symm) (fun h => (hv_nch i).1 h.symm)]
        exact hrest i (fun h => hij (Fin.ext h))
    · rcases hpt with ⟨h1, h2, h3, h4⟩
      have hne_c3r : ∀ x : NonPad3k ψ, inC3R x → x ≠ .cx j ∧ x ≠ .cy j ∧ x ≠ u ∧ x ≠ v := fun x hx =>
        ⟨fun h => by subst h; simp [inC3R] at hx, fun h => by subst h; simp [inC3R] at hx,
         fun h => hu_nc3r (h ▸ hx), fun h => hv_nc3r (h ▸ hx)⟩
      exact ⟨by have ⟨a, b, c, d⟩ := hne_c3r (.trig ⟨0, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h1,
             by have ⟨a, b, c, d⟩ := hne_c3r (.trig ⟨2, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h2,
             by have ⟨a, b, c, d⟩ := hne_c3r (.cyc ⟨0, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h3,
             by have ⟨a, b, c, d⟩ := hne_c3r (.cyc ⟨1, by decide⟩) trivial; exact (hkept_AB _ a b c d).trans h4⟩
    · rw [← mA_xj]; exact bm_val_old_left _ _ (by rw [mA_xj]; exact fun h => (hu_nch j).2 (Sum.inl.inj h))
    · rw [← hkeep_u, hv_eq]
      rw [bm_val_other _ _ (fun h => (hv_nch j).2 (Sum.inl.inj h)) (fun h => (hv_nch j).1 (Sum.inl.inj h))
        (by rw [mA_xj]; exact fun h => hvu_ne (Sum.inl.inj h)) (by rw [mA_yj]; exact fun h => (hv_nch j).1 (Sum.inl.inj h))]
      exact mA_v
    · intro w hw1 hw2
      have hwu : w ≠ u := hw1
      have hwv : w ≠ v := fun h => hw2 (by rw [← hkeep_u, hv_eq, h])
      by_cases hc : inC3R w
      · rcases hpt with ⟨p1, p2, p3, p4⟩; rcases hp₀ with ⟨q1, q2, q3, q4⟩
        have ht0 : μt.val (mkN3 w) = μ₀.val (mkN3 w) := by
          cases w with
          | trig r =>
            fin_cases r
            · rw [p1, q1]
            · have := congrArg μt.val p1; rw [μt.property] at this
              have h0 := congrArg μ₀.val q1; rw [μ₀.property] at h0; rw [← this, ← h0]
            · rw [p2, q2]
            · have := congrArg μt.val p2; rw [μt.property] at this
              have h0 := congrArg μ₀.val q2; rw [μ₀.property] at h0; rw [← this, ← h0]
          | cyc r =>
            fin_cases r
            · rw [p3, q3]
            · rw [p4, q4]
            · have := congrArg μt.val p3; rw [μt.property] at this
              have h0 := congrArg μ₀.val q3; rw [μ₀.property] at h0; rw [← this, ← h0]
          | _ => simp [inC3R] at hc
        rw [hkept_AB w (by intro h; subst h; simp [inC3R] at hc) (by intro h; subst h; simp [inC3R] at hc) hwu hwv, ht0]
      · by_cases hch_w : ∃ i : Fin (numTargets ψ), w = .cy i ∨ w = .cx i
        · rcases hch_w with ⟨i, rfl | rfl⟩
          · by_cases hij : i = j
            · rw [hij, bm_val_right _ _, hch₀ j]
            · rw [hkept_AB _ (by intro h; cases h) (fun h => hij (NonPad3k.cy.inj h)) hwu hwv,
                  hrest i (fun h => hij (Fin.ext h)), hch₀ i]
          · by_cases hij : i = j
            · rw [hij]
              have h0 := congrArg μ₀.val (hch₀ j); rw [μ₀.property] at h0
              rw [bm_val_left _ _, ← h0]
            · have h0 := congrArg μ₀.val (hch₀ i); rw [μ₀.property] at h0
              have ht := congrArg μt.val (hrest i (fun h => hij (Fin.ext h))); rw [μt.property] at ht
              rw [hkept_AB _ (fun h => hij (NonPad3k.cx.inj h)) (by intro h; cases h) hwu hwv, ← ht, ← h0]
        · push_neg at hch_w
          rw [hkept_AB w (hch_w j).2 (hch_w j).1 hwu hwv, hkeep w hc hch_w]


/-- Predicate for targets in `S_B` (every target except the final `toutLast3k`). -/
private def isSBVert3k {ψ : DRFormula} (u : NonPad3k ψ) : Prop :=
  ∃ j : Fin (numTargets ψ), j.val + 1 < numTargets ψ ∧ targetToNonPad (finToTarget ψ j) = u

private theorem finToTarget_last {ψ : DRFormula} (hm : 0 < ψ.clauses.length) :
    targetToNonPad (finToTarget ψ ⟨numTargets ψ - 1, by dsimp [numTargets]; omega⟩) = toutLast3k ψ hm := by
  have h1 : ¬ (numTargets ψ - 1 < 15 * ψ.clauses.length) := by dsimp [numTargets]; omega
  have h2 : ¬ (numTargets ψ - 1 < 19 * ψ.clauses.length) := by dsimp [numTargets]; omega
  have h3 : ¬ (numTargets ψ - 1 < 20 * ψ.clauses.length) := by dsimp [numTargets]; omega
  have h4 : ¬ (numTargets ψ - 1 < 24 * ψ.clauses.length) := by dsimp [numTargets]; omega
  simp only [finToTarget, h1, h2, h3, h4, dite_false, targetToNonPad, toutLast3k]
  congr 1; apply Fin.ext; dsimp [numTargets, numGates, numCl]; omega

private theorem targetToNonPad_ne_toutLast {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    (j : Fin (numTargets ψ)) (hj : j.val + 1 < numTargets ψ) :
    targetToNonPad (finToTarget ψ j) ≠ toutLast3k ψ hm := by
  intro heq
  have ht : finToTarget ψ j = .tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ := by
    cases hft : finToTarget ψ j with
    | tout g =>
      rw [hft] at heq
      simp only [targetToNonPad, toutLast3k, NonPad3k.tout.injEq] at heq
      rw [heq]
    | _ => rw [hft] at heq; simp [targetToNonPad, toutLast3k] at heq
  have hval := congrArg (fun x => (targetToFin ψ x).val) ht
  dsimp only at hval
  rw [targetToFin_finToTarget] at hval
  simp only [targetToFin] at hval
  dsimp [numTargets, numGates, numCl] at hj hval; omega

private theorem targetToNonPad_ne_inv {ψ : DRFormula} (j : Fin (numTargets ψ)) :
    targetToNonPad (finToTarget ψ j) ≠ .inv := by
  cases finToTarget ψ j <;> simp [targetToNonPad]

/-- Wave step: clears every target `j < numTargets ψ - 1` (i.e. all of `S_B`), while preserving
`PadsLocked3k`, `ChainClosed3k`, `PumpState3k`, all already-single non-pad vertices, and `inv`'s
partner (whenever `μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)`). -/
private theorem wave_clear_SB {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      (∀ u : NonPad3k ψ, isSBVert3k u → μ₁.val (mkN3 u) = mkN3 u) ∧
      (∀ w : NonPad3k ψ, μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  suffices h : ∀ n (hn : n ≤ numTargets ψ - 1),
      ∃ μ₁ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ₁ ∧
        PadsLocked3k hm hk1 μ₁ ∧
        ChainClosed3k μ₁ ∧
        PumpState3k μ₁ ∧
        μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
        (∀ j : Fin (numTargets ψ), j.val < n →
          μ₁.val (mkN3 (targetToNonPad (finToTarget ψ j))) = mkN3 (targetToNonPad (finToTarget ψ j))) ∧
        (∀ w : NonPad3k ψ, μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hsb, hkeep⟩ := h (numTargets ψ - 1) (le_refl _)
    refine ⟨μ₁, hr, hpad, hch, hp, hinv, ?_, hkeep⟩
    intro u ⟨j, hj, hu⟩
    rw [← hu]
    exact hsb j (by omega)
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀, fun _ hj => by omega, fun _ => Or.inl rfl⟩
  | succ n ih =>
    intro hn
    have hlt : n < numTargets ψ := by dsimp [numTargets] at hn ⊢; omega
    obtain ⟨μn, hrn, hpadn, hchn, hpn, hinvn, hsbn, hkeepn⟩ := ih (by omega)
    have haccn := kReachable_isAcceptable_3k hacc₀ hrn
    let jn : Fin (numTargets ψ) := ⟨n, hlt⟩
    obtain ⟨μn', hrn', hpadn', hchn', hpn', hsingle_u, hsingle_v, hkeep_other⟩ :=
      pump_and_clear hm hk haccn hpadn hchn hpn jn
    have hun_ne_tl : targetToNonPad (finToTarget ψ jn) ≠ toutLast3k ψ hm :=
      targetToNonPad_ne_toutLast hm jn (by dsimp [jn]; omega)
    have hinv_ne_u : (.inv : NonPad3k ψ) ≠ targetToNonPad (finToTarget ψ jn) :=
      (targetToNonPad_ne_inv jn).symm
    have hinv_ne_mu : mkN3 (.inv : NonPad3k ψ) ≠ μn.val (mkN3 (targetToNonPad (finToTarget ψ jn))) := by
      intro heq
      have hback := congrArg μn.val heq
      rw [μn.property, hinvn] at hback
      exact hun_ne_tl (Sum.inl.inj hback).symm
    have hor_step : ∀ w : NonPad3k ψ, μn'.val (mkN3 w) = μn.val (mkN3 w) ∨ μn'.val (mkN3 w) = mkN3 w := by
      intro w
      by_cases h1 : w = targetToNonPad (finToTarget ψ jn)
      · right; rw [h1]; exact hsingle_u
      · by_cases h2 : mkN3 w = μn.val (mkN3 (targetToNonPad (finToTarget ψ jn)))
        · right; rw [h2]; exact hsingle_v
        · left; exact hkeep_other w h1 h2
    refine ⟨μn', hrn.trans hrn', hpadn', hchn', hpn', ?_, ?_, ?_⟩
    · rw [hkeep_other .inv hinv_ne_u hinv_ne_mu, hinvn]
    · intro j hj
      by_cases hjn : j.val = n
      · have heq : j = jn := Fin.ext hjn
        rw [heq]; exact hsingle_u
      · rcases hor_step (targetToNonPad (finToTarget ψ j)) with h | h
        · rw [h]; exact hsbn j (by omega)
        · exact h
    · intro w
      rcases hor_step w with h | h
      · rw [h]; exact hkeepn w
      · exact Or.inr h


/-- Helper: if `p` has rank-1 neighbor `b` and only one other non-pad neighbor `slot` (at rank `k + 1`),
and `b` is currently single with `rank b p ≤ k + 2` and `rank b b = 2 * k + 2`, then either `p` is
already single or firing `(p, b)` matches `(p, b)` and makes `slot` single while leaving all other
vertices unchanged. -/
private theorem push_port_step {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (p b slot : NonPad3k ψ)
    (hpref_p : deg3kPref ψ hm k (Nat.le_of_succ_le hk) (mkN3 p) =
      [mkN3 b] ++ priv3 (some p) (q1Idx k) ++ [mkN3 slot] ++ priv3 (some p) (q2Idx k))
    (hr_bp : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 b) (mkN3 p) ≤ k + 2)
    (hr_bs : (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 b) (mkN3 b) = 2 * k + 2)
    (hb_single : μ₀.val (mkN3 b) = mkN3 b) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      (μ₁.val (mkN3 p) = mkN3 p ∨ μ₁.val (mkN3 p) = mkN3 b) ∧
      (∀ w : NonPad3k ψ, w ≠ p → w ≠ b →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) ∧
      (∀ w : NonPad3k ψ, w ≠ p → w ≠ b → μ₀.val (mkN3 w) ≠ mkN3 p →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  by_cases hps : μ₀.val (mkN3 p) = mkN3 p
  · exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, Or.inl hps,
      fun _ _ _ => Or.inl rfl, fun _ _ _ _ => rfl⟩
  · obtain ⟨v, hv⟩ := partner_nonpad_of_padsLocked3k hm hk1 hpad₀ p
    have hadj_pv : (deg3kGraph ψ hm hk1).Adj (mkN3 p) (mkN3 v) := by
      rcases hacc₀ (mkN3 p) with hs | hadj
      · exact absurd hs hps
      · rwa [hv] at hadj
    have hv_eq_slot : v = slot := by
      have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 p) := hadj_pv
      rw [hpref_p] at hmem
      have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some p) l := fun l hm' => by
        simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h
      · exfalso
        have hvb : v = b := Sum.inl.inj h
        have hback := congrArg μ₀.val hv
        rw [μ₀.property, hvb, hb_single] at hback
        exact hps (by rw [hv, hvb, hback])
      · exact Sum.inl.inj h
    have hr_pb : (deg3kProfile ψ hm hk1).rank (mkN3 p) (mkN3 b) = 1 :=
      rk_eq_1 hm hk1 (post := priv3 (some p) (q1Idx k) ++ [mkN3 slot] ++ priv3 (some p) (q2Idx k))
        (by simpa [List.append_assoc] using hpref_p)
    have hr_pslot : (deg3kProfile ψ hm hk1).rank (mkN3 p) (mkN3 slot) = k + 1 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 p) =
          ([mkN3 b] ++ priv3 (some p) (q1Idx k)) ++ mkN3 slot :: priv3 (some p) (q2Idx k) := by
        simpa [List.append_assoc] using hpref_p
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hadj_pb : (deg3kGraph ψ hm hk1).Adj (mkN3 p) (mkN3 b) := by
      change mkN3 b ∈ deg3kPref ψ hm k hk1 (mkN3 p); rw [hpref_p]; simp
    have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ (mkN3 p) (mkN3 b) :=
      ⟨hadj_pb, (by rw [hv, hv_eq_slot]; intro h; have hsb := Sum.inl.inj h; subst hsb
                    have hback := congrArg μ₀.val hv; rw [μ₀.property, hv_eq_slot, hb_single] at hback
                    exact hps (by rw [hv, hv_eq_slot, hback.symm])),
       (by rw [hv, hv_eq_slot, hr_pb, hr_pslot]; omega),
       (by rw [hb_single]; omega)⟩
    let μ1 := blockingMove μ₀ ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    refine ⟨μ1, Relation.ReflTransGen.single ⟨hacc₀, _, _, hbp, rfl⟩,
      padsLocked3k_of_blockingMove_nonpad hm hk1 hpad₀ _ _ hbp, Or.inr (bm_val_left _ _), ?_, ?_⟩
    · intro w hwp hwb
      by_cases hws : mkN3 w = μ₀.val (mkN3 p)
      · right; rw [hws]; exact bm_val_old_left _ _ hps
      · left
        exact bm_val_other _ _ (fun h => hwp (Sum.inl.inj h)) (fun h => hwb (Sum.inl.inj h))
          hws (by rw [hb_single]; exact fun h => hwb (Sum.inl.inj h))
    · intro w hwp hwb hwnp
      have hws : mkN3 w ≠ μ₀.val (mkN3 p) := by
        intro heq
        have := congrArg μ₀.val heq
        rw [μ₀.property] at this
        exact hwnp this
      exact bm_val_other _ _ (fun h => hwp (Sum.inl.inj h)) (fun h => hwb (Sum.inl.inj h))
        hws (by rw [hb_single]; exact fun h => hwb (Sum.inl.inj h))

private theorem isSBVert3k_b0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (y : DROcc ψ) :
    isSBVert3k (.b0 y) :=
  ⟨targetToFin ψ (.b0 y), by have := (occToFin ψ y).isLt; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_p1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (y : DROcc ψ) :
    isSBVert3k (.p1 y) :=
  ⟨targetToFin ψ (.p1 y), by have := (occToFin ψ y).isLt; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_p2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (y : DROcc ψ) :
    isSBVert3k (.p2 y) :=
  ⟨targetToFin ψ (.p2 y), by have := (occToFin ψ y).isLt; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_mA {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (cl : DRClauseId ψ) :
    isSBVert3k (.mA cl) :=
  ⟨targetToFin ψ (.mA cl), by have := (clToFin ψ cl).isLt; simp [targetToFin, numTargets, numCl] at this ⊢; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_mB {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (c : Fin ψ.clauses.length) :
    isSBVert3k (.mB c) :=
  ⟨targetToFin ψ (.mB c), by simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

/-- Push Phase 1: for every occurrence `y`, pushes any matched `(a0 y, slot)`, `(q1 y, slot)`,
`(q2 y, slot)` edge onto `(a0 y, b0 y)`, `(q1 y, p1 y)`, `(q2 y, p2 y)`, leaving all slots free of
port partners and preserving every other `S_B` vertex, `ChainClosed3k`, `PumpState3k`, and `inv`. -/
private theorem push_phase1_ports {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm))
    (hsb₀ : ∀ u : NonPad3k ψ, isSBVert3k u → μ₀.val (mkN3 u) = mkN3 u) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      (∀ y : DROcc ψ,
        (μ₁.val (mkN3 (.a0 y)) = mkN3 (.a0 y) ∨ μ₁.val (mkN3 (.a0 y)) = mkN3 (.b0 y)) ∧
        (μ₁.val (mkN3 (.q1 y)) = mkN3 (.q1 y) ∨ μ₁.val (mkN3 (.q1 y)) = mkN3 (.p1 y)) ∧
        (μ₁.val (mkN3 (.q2 y)) = mkN3 (.q2 y) ∨ μ₁.val (mkN3 (.q2 y)) = mkN3 (.p2 y))) ∧
      (∀ cl : DRClauseId ψ, μ₁.val (mkN3 (.mA cl)) = mkN3 (.mA cl)) ∧
      (∀ c : Fin ψ.clauses.length, μ₁.val (mkN3 (.mB c)) = mkN3 (.mB c)) ∧
      (∀ w : NonPad3k ψ,
        (∀ y : DROcc ψ, w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  suffices h : ∀ n (hn : n ≤ 3 * ψ.clauses.length),
      ∃ μ₁ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ₁ ∧
        PadsLocked3k hm hk1 μ₁ ∧
        ChainClosed3k μ₁ ∧
        PumpState3k μ₁ ∧
        μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
        (∀ y : DROcc ψ, (occToFin ψ y).val < n →
          (μ₁.val (mkN3 (.a0 y)) = mkN3 (.a0 y) ∨ μ₁.val (mkN3 (.a0 y)) = mkN3 (.b0 y)) ∧
          (μ₁.val (mkN3 (.q1 y)) = mkN3 (.q1 y) ∨ μ₁.val (mkN3 (.q1 y)) = mkN3 (.p1 y)) ∧
          (μ₁.val (mkN3 (.q2 y)) = mkN3 (.q2 y) ∨ μ₁.val (mkN3 (.q2 y)) = mkN3 (.p2 y))) ∧
        (∀ y : DROcc ψ, n ≤ (occToFin ψ y).val →
          μ₁.val (mkN3 (.b0 y)) = mkN3 (.b0 y) ∧
          μ₁.val (mkN3 (.p1 y)) = mkN3 (.p1 y) ∧
          μ₁.val (mkN3 (.p2 y)) = mkN3 (.p2 y)) ∧
        (∀ cl : DRClauseId ψ, μ₁.val (mkN3 (.mA cl)) = mkN3 (.mA cl)) ∧
        (∀ c : Fin ψ.clauses.length, μ₁.val (mkN3 (.mB c)) = mkN3 (.mB c)) ∧
        (∀ w : NonPad3k ψ,
          (∀ y : DROcc ψ, w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
          μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hdone, _, hmA, hmB, hkeep⟩ := h (3 * ψ.clauses.length) (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun y => hdone y (occToFin ψ y).isLt, hmA, hmB, hkeep⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega,
      fun y _ => ⟨hsb₀ _ (isSBVert3k_b0 hm y), hsb₀ _ (isSBVert3k_p1 hm y), hsb₀ _ (isSBVert3k_p2 hm y)⟩,
      fun cl => hsb₀ _ (isSBVert3k_mA hm cl), fun c => hsb₀ _ (isSBVert3k_mB hm c),
      fun _ _ => Or.inl rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hdonea, hrema, hmAa, hmBa, hkeepa⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_3k hacc₀ hra
    let y0 : DROcc ψ := finToOcc ψ ⟨n, by omega⟩
    have hy0_idx : (occToFin ψ y0).val = n := by
      dsimp [y0]; rw [occToFin_finToOcc_3k]
    have hrem0 := hrema y0 (by omega)
    -- Step 1: `(a0 y0, b0 y0)`
    have hrb0_a0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.b0 y0)) (mkN3 (.a0 y0)) ≤ k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.b0 y0)) =
          ([mkN3 (clnOf (.b0 y0))] ++ priv3 (some (.b0 y0)) (q1Idx k)) ++
          mkN3 (.a0 y0) :: (mkN3 (.a1 y0) :: priv3 (some (.b0 y0)) (q2Idx k)) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hrb0_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.b0 y0)) (mkN3 (.b0 y0)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    obtain ⟨μb, hrb, hpadb, ha0b, hkb_or, hkb_eq⟩ := push_port_step hm hk hacca hpada
      (.a0 y0) (.b0 y0) (slotVert3k (negActSlot ψ y0))
      (by simp [deg3kPref, List.append_assoc]) hrb0_a0 hrb0_s hrem0.1
    have haccb := kReachable_isAcceptable_3k hacca hrb
    -- Step 2: `(q1 y0, p1 y0)`
    have hrp1_q1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.p1 y0)) (mkN3 (.q1 y0)) ≤ k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.p1 y0)) =
          ([mkN3 (clnOf (.p1 y0))] ++ priv3 (some (.p1 y0)) (q1Idx k) ++ [mkN3 (.a1 y0)]) ++
          mkN3 (.q1 y0) :: priv3 (some (.p1 y0)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hrp1_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.p1 y0)) (mkN3 (.p1 y0)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    have hp1_b : μb.val (mkN3 (.p1 y0)) = mkN3 (.p1 y0) := by
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hrem0.2.1]; intro h; cases h)]; exact hrem0.2.1
    obtain ⟨μc, hrc, hpadc, hq1c, hkc_or, hkc_eq⟩ := push_port_step hm hk haccb hpadb
      (.q1 y0) (.p1 y0) (slotVert3k (posActSlot0 ψ y0))
      (by simp [deg3kPref, List.append_assoc]) hrp1_q1 hrp1_s hp1_b
    have haccc := kReachable_isAcceptable_3k haccb hrc
    -- Step 3: `(q2 y0, p2 y0)`
    have hrp2_q2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.p2 y0)) (mkN3 (.q2 y0)) ≤ k + 2 := by
      have hsp : deg3kPref ψ hm k hk1 (mkN3 (.p2 y0)) =
          ([mkN3 (clnOf (.p2 y0))] ++ priv3 (some (.p2 y0)) (q1Idx k) ++ [mkN3 (.a2 y0)]) ++
          mkN3 (.q2 y0) :: priv3 (some (.p2 y0)) (q2Idx k) := by
        simp [deg3kPref, List.append_assoc]
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    have hrp2_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.p2 y0)) (mkN3 (.p2 y0)) = 2 * k + 2 := by
      rw [deg3kProfile_rank_self]
      simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
        length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
    have hp2_c : μc.val (mkN3 (.p2 y0)) = mkN3 (.p2 y0) := by
      have hp2_b : μb.val (mkN3 (.p2 y0)) = mkN3 (.p2 y0) := by
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hrem0.2.2]; intro h; cases h)]; exact hrem0.2.2
      rw [hkc_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [hp2_b]; intro h; cases h)]; exact hp2_b
    obtain ⟨μd, hrd, hpadd, hq2d, hkd_or, hkd_eq⟩ := push_port_step hm hk haccc hpadc
      (.q2 y0) (.p2 y0) (slotVert3k (posActSlot1 ψ y0))
      (by simp [deg3kPref, List.append_assoc]) hrp2_q2 hrp2_s hp2_c
    -- Helper: any vertex `w` outside `{a0 y0, b0 y0, q1 y0, p1 y0, q2 y0, p2 y0}` whose `μa`-partner is not in `{a0 y0, q1 y0, q2 y0}` keeps its `μa`-partner in `μd`.
    have hpres_eq : ∀ w : NonPad3k ψ,
        w ≠ .a0 y0 → w ≠ .b0 y0 → w ≠ .q1 y0 → w ≠ .p1 y0 → w ≠ .q2 y0 → w ≠ .p2 y0 →
        μa.val (mkN3 w) ≠ mkN3 (.a0 y0) → μa.val (mkN3 w) ≠ mkN3 (.q1 y0) → μa.val (mkN3 w) ≠ mkN3 (.q2 y0) →
        μd.val (mkN3 w) = μa.val (mkN3 w) := by
      intro w h1 h2 h3 h4 h5 h6 hp1 hp2 hp3
      have hb : μb.val (mkN3 w) = μa.val (mkN3 w) := hkb_eq w h1 h2 hp1
      have hc : μc.val (mkN3 w) = μb.val (mkN3 w) := hkc_eq w h3 h4 (by rw [hb]; exact hp2)
      have hd : μd.val (mkN3 w) = μc.val (mkN3 w) := hkd_eq w h5 h6 (by rw [hc, hb]; exact hp3)
      rw [hd, hc, hb]
    refine ⟨μd, (hra.trans hrb).trans (hrc.trans hrd), hpadd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hcha i]; intro h; cases h) (by rw [hcha i]; intro h; cases h) (by rw [hcha i]; intro h; cases h)]
      exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rw [p1]; intro h; cases h) (by rw [p1]; intro h; cases h) (by rw [p1]; intro h; cases h)]; exact p1
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rw [p2]; intro h; cases h) (by rw [p2]; intro h; cases h) (by rw [p2]; intro h; cases h)]; exact p2
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rw [p3]; intro h; cases h) (by rw [p3]; intro h; cases h) (by rw [p3]; intro h; cases h)]; exact p3
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rw [p4]; intro h; cases h) (by rw [p4]; intro h; cases h) (by rw [p4]; intro h; cases h)]; exact p4
    · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hinva]; simp [toutLast3k]) (by rw [hinva]; simp [toutLast3k]) (by rw [hinva]; simp [toutLast3k])]
      exact hinva
    · intro y hy
      by_cases hy_eq : y = y0
      · rw [hy_eq]
        refine ⟨?_, ?_, hq2d⟩
        · have h1 : μc.val (mkN3 (.a0 y0)) = μb.val (mkN3 (.a0 y0)) :=
            hkc_eq _ (by intro h; cases h) (by intro h; cases h) (by rcases ha0b with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))
          have h2 : μd.val (mkN3 (.a0 y0)) = μc.val (mkN3 (.a0 y0)) :=
            hkd_eq _ (by intro h; cases h) (by intro h; cases h) (by rw [h1]; rcases ha0b with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))
          rw [h2, h1]; exact ha0b
        · have h2 : μd.val (mkN3 (.q1 y0)) = μc.val (mkN3 (.q1 y0)) :=
            hkd_eq _ (by intro h; cases h) (by intro h; cases h) (by rcases hq1c with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))
          rw [h2]; exact hq1c
      · have hlt : (occToFin ψ y).val < n := by
          have : (occToFin ψ y).val ≠ n := fun h => hy_eq (by
            have hf : occToFin ψ y = ⟨n, by omega⟩ := Fin.ext h
            have := congrArg (finToOcc ψ) hf
            rwa [finToOcc_occToFin_3k] at this)
          omega
        have hd0 := hdonea y hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [hpres_eq _ (fun h => hy_eq (NonPad3k.a0.inj h)) (by intro h; cases h) (by intro h; cases h)
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.a0.inj (Sum.inl.inj heq)) | cases Sum.inl.inj heq))
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.1 with h | h <;> (rw [h]; intro heq; cases heq))]; exact hd0.1
        · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hy_eq (NonPad3k.q1.inj h))
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.q1.inj (Sum.inl.inj heq)) | cases Sum.inl.inj heq))
            (by rcases hd0.2.1 with h | h <;> (rw [h]; intro heq; cases heq))]; exact hd0.2.1
        · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
            (by intro h; cases h) (fun h => hy_eq (NonPad3k.q2.inj h)) (by intro h; cases h)
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; cases heq))
            (by rcases hd0.2.2 with h | h <;> (rw [h]; intro heq; first | exact hy_eq (NonPad3k.q2.inj (Sum.inl.inj heq)) | cases Sum.inl.inj heq))]; exact hd0.2.2
    · intro y hy
      have hy_ne : y ≠ y0 := fun h => by subst h; omega
      have hremy := hrema y (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hpres_eq _ (by intro h; cases h) (fun h => hy_ne (NonPad3k.b0.inj h)) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rw [hremy.1]; intro h; cases h) (by rw [hremy.1]; intro h; cases h) (by rw [hremy.1]; intro h; cases h)]; exact hremy.1
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (fun h => hy_ne (NonPad3k.p1.inj h)) (by intro h; cases h) (by intro h; cases h)
          (by rw [hremy.2.1]; intro h; cases h) (by rw [hremy.2.1]; intro h; cases h) (by rw [hremy.2.1]; intro h; cases h)]; exact hremy.2.1
      · rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h) (fun h => hy_ne (NonPad3k.p2.inj h))
          (by rw [hremy.2.2]; intro h; cases h) (by rw [hremy.2.2]; intro h; cases h) (by rw [hremy.2.2]; intro h; cases h)]; exact hremy.2.2
    · intro cl
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmAa cl]; intro h; cases h) (by rw [hmAa cl]; intro h; cases h) (by rw [hmAa cl]; intro h; cases h)]; exact hmAa cl
    · intro c
      rw [hpres_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmBa c]; intro h; cases h) (by rw [hmBa c]; intro h; cases h) (by rw [hmBa c]; intro h; cases h)]; exact hmBa c
    · intro w hw
      have hw0 := hw y0
      rcases hkd_or w hw0.2.2.2.2.1 hw0.2.2.2.2.2 with h1 | h1
      · rcases hkc_or w hw0.2.2.1 hw0.2.2.2.1 with h2 | h2
        · rcases hkb_or w hw0.1 hw0.2.1 with h3 | h3
          · rw [h1, h2, h3]; exact hkeepa w hw
          · right; rw [h1, h2, h3]
        · right; rw [h1, h2]
      · right; exact h1


/-- Push Phase 2: for every clause `cl`, makes `gA cl` single (pushing any `(s0/s1, gA)` or
`(gA, sA)` edge onto `(s0/s1, mA)`), while keeping all other `mA`/`mB`/`e` single and preserving
`ChainClosed3k`, `PumpState3k`, `inv`, and the port invariant. -/
private theorem push_phase2_gA {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm))
    (hports₀ : ∀ y : DROcc ψ,
      (μ₀.val (mkN3 (.a0 y)) = mkN3 (.a0 y) ∨ μ₀.val (mkN3 (.a0 y)) = mkN3 (.b0 y)) ∧
      (μ₀.val (mkN3 (.q1 y)) = mkN3 (.q1 y) ∨ μ₀.val (mkN3 (.q1 y)) = mkN3 (.p1 y)) ∧
      (μ₀.val (mkN3 (.q2 y)) = mkN3 (.q2 y) ∨ μ₀.val (mkN3 (.q2 y)) = mkN3 (.p2 y)))
    (hmA₀ : ∀ cl : DRClauseId ψ, μ₀.val (mkN3 (.mA cl)) = mkN3 (.mA cl))
    (hmB₀ : ∀ c : Fin ψ.clauses.length, μ₀.val (mkN3 (.mB c)) = mkN3 (.mB c))
    (he₀ : ∀ cl : DRClauseId ψ, μ₀.val (mkN3 (.e cl)) = mkN3 (.e cl)) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      (∀ cl : DRClauseId ψ, μ₁.val (mkN3 (.gA cl)) = mkN3 (.gA cl)) ∧
      (∀ c : Fin ψ.clauses.length, μ₁.val (mkN3 (.mB c)) = mkN3 (.mB c)) ∧
      (∀ w : NonPad3k ψ,
        (∀ cl : DRClauseId ψ, w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  suffices h : ∀ n (hn : n ≤ numCl ψ),
      ∃ μ₁ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ₁ ∧
        PadsLocked3k hm hk1 μ₁ ∧
        ChainClosed3k μ₁ ∧
        PumpState3k μ₁ ∧
        μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
        (∀ cl : DRClauseId ψ, (clToFin ψ cl).val < n → μ₁.val (mkN3 (.gA cl)) = mkN3 (.gA cl)) ∧
        (∀ cl : DRClauseId ψ, n ≤ (clToFin ψ cl).val → μ₁.val (mkN3 (.mA cl)) = mkN3 (.mA cl)) ∧
        (∀ c : Fin ψ.clauses.length, μ₁.val (mkN3 (.mB c)) = mkN3 (.mB c)) ∧
        (∀ cl : DRClauseId ψ, μ₁.val (mkN3 (.e cl)) = mkN3 (.e cl)) ∧
        (∀ y : DROcc ψ,
          (μ₁.val (mkN3 (.a0 y)) = mkN3 (.a0 y) ∨ μ₁.val (mkN3 (.a0 y)) = mkN3 (.b0 y)) ∧
          (μ₁.val (mkN3 (.q1 y)) = mkN3 (.q1 y) ∨ μ₁.val (mkN3 (.q1 y)) = mkN3 (.p1 y)) ∧
          (μ₁.val (mkN3 (.q2 y)) = mkN3 (.q2 y) ∨ μ₁.val (mkN3 (.q2 y)) = mkN3 (.p2 y))) ∧
        (∀ w : NonPad3k ψ,
          (∀ cl : DRClauseId ψ, w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
          μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hgA, _, hmB, _, _, hkeep⟩ := h (numCl ψ) (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun cl => hgA cl (clToFin ψ cl).isLt, hmB, hkeep⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega, fun cl _ => hmA₀ cl, hmB₀, he₀, hports₀, fun _ _ => Or.inl rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hgAa, hmAa, hmBa, hea, hportsa, hkeepa⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_3k hacc₀ hra
    let cl0 : DRClauseId ψ := finToCl ψ ⟨n, hn⟩
    have hcl0_idx : (clToFin ψ cl0).val = n := by dsimp [cl0]; rw [clToFin_finToCl_3k]
    have hmA0 : μa.val (mkN3 (.mA cl0)) = mkN3 (.mA cl0) := hmAa cl0 (by omega)
    -- Step lemma: clear `gA cl0` modifying only `{s0 cl0, s1 cl0, mA cl0, gA cl0}` (plus possibly making `sA c` single)
    have hstep : ∃ μb : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa μb ∧
        PadsLocked3k hm hk1 μb ∧
        μb.val (mkN3 (.gA cl0)) = mkN3 (.gA cl0) ∧
        (∀ w : NonPad3k ψ, w ≠ .s0 cl0 → w ≠ .s1 cl0 → w ≠ .mA cl0 → w ≠ .gA cl0 →
          μb.val (mkN3 w) = μa.val (mkN3 w) ∨ μb.val (mkN3 w) = mkN3 w) ∧
        (∀ w : NonPad3k ψ, w ≠ .s0 cl0 → w ≠ .s1 cl0 → w ≠ .mA cl0 → w ≠ .gA cl0 →
          μa.val (mkN3 w) ≠ mkN3 (.gA cl0) → μb.val (mkN3 w) = μa.val (mkN3 w)) := by
      by_cases hgs : μa.val (mkN3 (.gA cl0)) = mkN3 (.gA cl0)
      · exact ⟨μa, Relation.ReflTransGen.refl, hpada, hgs, fun _ _ _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => rfl⟩
      · obtain ⟨v, hv⟩ := partner_nonpad_of_padsLocked3k hm hk1 hpada (.gA cl0)
        have hadj_gv : (deg3kGraph ψ hm hk1).Adj (mkN3 (.gA cl0)) (mkN3 v) := by
          rcases hacca (mkN3 (.gA cl0)) with hs | hadj
          · exact absurd hs hgs
          · rwa [hv] at hadj
        have hv_mem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.gA cl0)) := hadj_gv
        have hnp_g : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.gA cl0)) l := fun l hm' => by
          simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
        -- Common ranks on `s0 cl0`, `s1 cl0`, `mA cl0`, `gA cl0`
        have hrs0_mA : (deg3kProfile ψ hm hk1).rank (mkN3 (.s0 cl0)) (mkN3 (.mA cl0)) = 2 :=
          rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs0_gA : (deg3kProfile ψ hm hk1).rank (mkN3 (.s0 cl0)) (mkN3 (.gA cl0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s0 cl0)) =
              ([mkN3 (port3k0 ψ cl0), mkN3 (.mA cl0)] ++ priv3 (some (.s0 cl0)) (q1Idx k)) ++
              mkN3 (.gA cl0) :: priv3 (some (.s0 cl0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrs0_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.s0 cl0)) (mkN3 (.s0 cl0)) = 2 * k + 2 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
            length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        have hrs1_mA : (deg3kProfile ψ hm hk1).rank (mkN3 (.s1 cl0)) (mkN3 (.mA cl0)) = 2 :=
          rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs1_gA : (deg3kProfile ψ hm hk1).rank (mkN3 (.s1 cl0)) (mkN3 (.gA cl0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s1 cl0)) =
              ([mkN3 (port3k1 ψ cl0), mkN3 (.mA cl0)] ++ priv3 (some (.s1 cl0)) (q1Idx k)) ++
              mkN3 (.gA cl0) :: priv3 (some (.s1 cl0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmA_s0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.mA cl0)) (mkN3 (.s0 cl0)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.mA cl0)) =
              ([mkN3 (clnOf (.mA cl0))] ++ priv3 (some (.mA cl0)) (q1Idx k)) ++
              mkN3 (.s0 cl0) :: (mkN3 (.s1 cl0) :: priv3 (some (.mA cl0)) (q2Idx k)) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmA_s1 : (deg3kProfile ψ hm hk1).rank (mkN3 (.mA cl0)) (mkN3 (.s1 cl0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.mA cl0)) =
              ([mkN3 (clnOf (.mA cl0))] ++ priv3 (some (.mA cl0)) (q1Idx k) ++ [mkN3 (.s0 cl0)]) ++
              mkN3 (.s1 cl0) :: priv3 (some (.mA cl0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmA_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.mA cl0)) (mkN3 (.mA cl0)) = 2 * k + 2 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
            length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_g] at hv_mem
        rcases hv_mem with (hv1 | hv2) | hv3
        · -- `v = s0 cl0`: fire `(s0 cl0, mA cl0)`
          have hv_eq : v = .s0 cl0 := Sum.inl.inj hv1
          have hs0_gA : μa.val (mkN3 (.s0 cl0)) = mkN3 (.gA cl0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
              (mkN3 (.s0 cl0)) (mkN3 (.mA cl0)) :=
            ⟨(by change mkN3 (.mA cl0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
             (by rw [hs0_gA]; intro h; cases h), (by rw [hs0_gA, hrs0_mA, hrs0_gA]; omega),
             (by rw [hmA0, hrmA_s0, hrmA_s]; omega)⟩
          let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp, ?_, ?_, ?_⟩
          · rw [← hs0_gA]; exact bm_val_old_left _ _ (by rw [hs0_gA]; intro h; cases h)
          · intro w h1 _ h3 h4
            left; exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hs0_gA]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj h))
          · intro w h1 _ h3 h4 _
            exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hs0_gA]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj h))
        · -- `v = s1 cl0`: fire `(s1 cl0, mA cl0)`
          have hv_eq : v = .s1 cl0 := Sum.inl.inj hv2
          have hs1_gA : μa.val (mkN3 (.s1 cl0)) = mkN3 (.gA cl0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
              (mkN3 (.s1 cl0)) (mkN3 (.mA cl0)) :=
            ⟨(by change mkN3 (.mA cl0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
             (by rw [hs1_gA]; intro h; cases h), (by rw [hs1_gA, hrs1_mA, hrs1_gA]; omega),
             (by rw [hmA0, hrmA_s1, hrmA_s]; omega)⟩
          let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp, ?_, ?_, ?_⟩
          · rw [← hs1_gA]; exact bm_val_old_left _ _ (by rw [hs1_gA]; intro h; cases h)
          · intro w _ h2 h3 h4
            left; exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hs1_gA]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj h))
          · intro w _ h2 h3 h4 _
            exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hs1_gA]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmA0]; exact fun h => h3 (Sum.inl.inj h))
        · -- `v = out`: impossible for `Sum.inr y` (since `e` is single); for `Sum.inl c`, `v = sA c`.
          cases hcl : cl0 with
          | inr y =>
            exfalso
            rw [hcl] at hv3 hv
            have hv_eq : v = .e (Sum.inr y) := Sum.inl.inj hv3
            have hback := congrArg μa.val hv
            rw [μa.property, hv_eq, hea (Sum.inr y)] at hback
            cases hback
          | inl c =>
            rw [hcl] at hv3 hv
            have hv_eq : v = .sA c := Sum.inl.inj hv3
            have hgA_sA : μa.val (mkN3 (.gA cl0)) = mkN3 (.sA c) := by rw [hcl, hv, hv_eq]
            -- Prove `s0 cl0` is single in `μa`.
            have hs0_single : μa.val (mkN3 (.s0 cl0)) = mkN3 (.s0 cl0) := by
              by_contra hne
              obtain ⟨z, hz⟩ := partner_nonpad_of_padsLocked3k hm hk1 hpada (.s0 cl0)
              have hadj_sz : (deg3kGraph ψ hm hk1).Adj (mkN3 (.s0 cl0)) (mkN3 z) := by
                rcases hacca (mkN3 (.s0 cl0)) with hs | hadj
                · exact absurd hs hne
                · rwa [hz] at hadj
              have hz_mem : mkN3 z ∈ deg3kPref ψ hm k hk1 (mkN3 (.s0 cl0)) := hadj_sz
              have hnp_s : ∀ (l : List (LocalPad k)), mkN3 z ∉ priv3 (some (.s0 cl0)) l := fun l hm' => by
                simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
              simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_s] at hz_mem
              have hback : μa.val (mkN3 z) = mkN3 (.s0 cl0) := by
                have := congrArg μa.val hz; rw [μa.property] at this; exact this.symm
              rcases hz_mem with (hz1 | hz2) | hz3
              · have hz_eq : z = port3k0 ψ cl0 := Sum.inl.inj hz1
                rw [hz_eq, hcl] at hback; dsimp [port3k0] at hback
                rcases (hportsa (c, 0)).2.1 with h | h <;> (rw [h] at hback; cases hback)
              · have hz_eq : z = .mA cl0 := Sum.inl.inj hz2
                rw [hz_eq, hmA0] at hback; cases hback
              · have hz_eq : z = .gA cl0 := Sum.inl.inj hz3
                rw [hz_eq, hgA_sA] at hback; cases hback
            have hrgA_s0 : (deg3kProfile ψ hm hk1).rank (mkN3 (.gA cl0)) (mkN3 (.s0 cl0)) = 1 :=
              rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)
            have hrgA_sA : (deg3kProfile ψ hm hk1).rank (mkN3 (.gA cl0)) (mkN3 (.sA c)) = k + 2 := by
              have hsp : deg3kPref ψ hm k hk1 (mkN3 (.gA cl0)) =
                  ([mkN3 (.s0 cl0), mkN3 (.s1 cl0)] ++ priv3 (some (.gA cl0)) (q1Idx k)) ++
                  mkN3 (.sA c) :: priv3 (some (.gA cl0)) (q2Idx k) := by
                rw [hcl]; simp [deg3kPref, List.append_assoc]
              rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
              simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
            -- Move A: `(s0 cl0, gA cl0)`
            have hbpA : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
                (mkN3 (.s0 cl0)) (mkN3 (.gA cl0)) :=
              ⟨(by change mkN3 (.gA cl0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
               (by rw [hs0_single]; intro h; cases h), (by rw [hs0_single, hrs0_gA, hrs0_s]; omega),
               (by rw [hgA_sA, hrgA_s0, hrgA_sA]; omega)⟩
            let μA := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbpA.1) hbpA.2.1
            have haccA := blockingMove_isAcceptable hacca hbpA.1 hbpA.2.1
            have hpadA := padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbpA
            have mA_s0 : μA.val (mkN3 (.s0 cl0)) = mkN3 (.gA cl0) := bm_val_left _ _
            have mA_mA : μA.val (mkN3 (.mA cl0)) = mkN3 (.mA cl0) := by
              rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                (by rw [hs0_single]; intro h; cases h) (by rw [hgA_sA]; intro h; cases h)]; exact hmA0
            -- Move B: `(s0 cl0, mA cl0)`
            have hbpB : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μA
                (mkN3 (.s0 cl0)) (mkN3 (.mA cl0)) :=
              ⟨(by change mkN3 (.mA cl0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
               (by rw [mA_s0]; intro h; cases h), (by rw [mA_s0, hrs0_mA, hrs0_gA]; omega),
               (by rw [mA_mA, hrmA_s0, hrmA_s]; omega)⟩
            let μb := blockingMove μA ((deg3kGraph ψ hm hk1).ne_of_adj hbpB.1) hbpB.2.1
            refine ⟨μb, (Relation.ReflTransGen.single ⟨hacca, _, _, hbpA, rfl⟩).tail ⟨haccA, _, _, hbpB, rfl⟩,
              padsLocked3k_of_blockingMove_nonpad hm hk1 hpadA _ _ hbpB, ?_, ?_, ?_⟩
            · rw [← hcl, ← mA_s0]; exact bm_val_old_left _ _ (by rw [mA_s0]; intro h; cases h)
            · intro w h1 _ h3 h4
              rw [← hcl] at h1 h3 h4
              by_cases hw_sA : w = .sA c
              · right; subst hw_sA
                rw [bm_val_other _ _ (by intro h; cases h) (by intro h; cases h)
                  (by rw [mA_s0]; intro h; cases h) (by rw [mA_mA]; intro h; cases h)]
                rw [← hgA_sA]; exact bm_val_old_right _ _ (by rw [hgA_sA]; intro h; cases h)
              · left
                rw [bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
                    (by rw [mA_s0]; exact fun h => h4 (Sum.inl.inj h)) (by rw [mA_mA]; exact fun h => h3 (Sum.inl.inj h)),
                  bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h4 (Sum.inl.inj h))
                    (by rw [hs0_single]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hgA_sA]; exact fun h => hw_sA (Sum.inl.inj h))]
            · intro w h1 _ h3 h4 hng
              rw [← hcl] at h1 h3 h4 hng
              have hw_nsA : w ≠ .sA c := fun h => hng (by
                subst h; have := congrArg μa.val hgA_sA; rw [μa.property] at this; exact this.symm)
              rw [bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
                  (by rw [mA_s0]; exact fun h => h4 (Sum.inl.inj h)) (by rw [mA_mA]; exact fun h => h3 (Sum.inl.inj h)),
                bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h4 (Sum.inl.inj h))
                  (by rw [hs0_single]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hgA_sA]; exact fun h => hw_nsA (Sum.inl.inj h))]
    obtain ⟨μb, hrb, hpadb, hgA0, hkb_or, hkb_eq⟩ := hstep
    refine ⟨μb, hra.trans hrb, hpadb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hcha i]; intro h; cases h)]; exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      exact ⟨(hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p1]; intro h; cases h)).trans p1,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p2]; intro h; cases h)).trans p2,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p3]; intro h; cases h)).trans p3,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by rw [p4]; intro h; cases h)).trans p4⟩
    · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hinva]; simp [toutLast3k])]; exact hinva
    · intro cl hcl
      by_cases heq : cl = cl0
      · rw [heq]; exact hgA0
      · have hlt : (clToFin ψ cl).val < n := by
          have : (clToFin ψ cl).val ≠ n := fun h => heq (by
            have hf : clToFin ψ cl = ⟨n, hn⟩ := Fin.ext h
            have := congrArg (finToCl ψ) hf; rwa [finToCl_clToFin_3k] at this)
          omega
        have hg := hgAa cl hlt
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (fun h => heq (NonPad3k.gA.inj h)) (by rw [hg]; exact fun h => heq (NonPad3k.gA.inj (Sum.inl.inj h)))]; exact hg
    · intro cl hcl
      have hne : cl ≠ cl0 := fun h => by subst h; omega
      have hmA := hmAa cl (by omega)
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hne (NonPad3k.mA.inj h))
        (by intro h; cases h) (by rw [hmA]; intro h; cases h)]; exact hmA
    · intro c
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hmBa c]; intro h; cases h)]; exact hmBa c
    · intro cl
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        (by rw [hea cl]; intro h; cases h)]; exact hea cl
    · intro y
      have hp := hportsa y
      refine ⟨?_, ?_, ?_⟩
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.1 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))]; exact hp.1
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.2.1 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))]; exact hp.2.1
      · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
          (by rcases hp.2.2 with h | h <;> (rw [h]; intro heq; cases Sum.inl.inj heq))]; exact hp.2.2
    · intro w hw
      have hw0 := hw cl0
      rcases hkb_or w hw0.1 hw0.2.1 hw0.2.2.1 hw0.2.2.2 with h1 | h1
      · rw [h1]; exact hkeepa w hw
      · exact Or.inr h1


/-- Push Phase 3: for every 3-clause `c`, makes `gB c` single (pushing any `(sA/s2, gB)` edge onto
`(sA/s2, mB)`), while preserving `ChainClosed3k`, `PumpState3k`, `inv`, `e`, and keeping every
vertex outside `{sA, s2, mB, gB}` at its old partner or single. -/
private theorem push_phase3_gB {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm))
    (hmB₀ : ∀ c : Fin ψ.clauses.length, μ₀.val (mkN3 (.mB c)) = mkN3 (.mB c))
    (he₀ : ∀ cl : DRClauseId ψ, μ₀.val (mkN3 (.e cl)) = mkN3 (.e cl)) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      (∀ c : Fin ψ.clauses.length, μ₁.val (mkN3 (.gB c)) = mkN3 (.gB c)) ∧
      (∀ w : NonPad3k ψ,
        (∀ c : Fin ψ.clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
        μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  suffices h : ∀ n (hn : n ≤ ψ.clauses.length),
      ∃ μ₁ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ₁ ∧
        PadsLocked3k hm hk1 μ₁ ∧
        ChainClosed3k μ₁ ∧
        PumpState3k μ₁ ∧
        μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
        (∀ c : Fin ψ.clauses.length, c.val < n → μ₁.val (mkN3 (.gB c)) = mkN3 (.gB c)) ∧
        (∀ c : Fin ψ.clauses.length, n ≤ c.val → μ₁.val (mkN3 (.mB c)) = mkN3 (.mB c)) ∧
        (∀ cl : DRClauseId ψ, μ₁.val (mkN3 (.e cl)) = mkN3 (.e cl)) ∧
        (∀ w : NonPad3k ψ,
          (∀ c : Fin ψ.clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
          μ₁.val (mkN3 w) = μ₀.val (mkN3 w) ∨ μ₁.val (mkN3 w) = mkN3 w) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, hgB, _, _, hkeep⟩ := h ψ.clauses.length (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, fun c => hgB c c.isLt, hkeep⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      fun _ hlt => by omega, fun c _ => hmB₀ c, he₀, fun _ _ => Or.inl rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, hgBa, hmBa, hea, hkeepa⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_3k hacc₀ hra
    let c0 : Fin ψ.clauses.length := ⟨n, hn⟩
    have hmB0 : μa.val (mkN3 (.mB c0)) = mkN3 (.mB c0) := hmBa c0 (by dsimp [c0]; omega)
    have hstep : ∃ μb : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa μb ∧
        PadsLocked3k hm hk1 μb ∧
        μb.val (mkN3 (.gB c0)) = mkN3 (.gB c0) ∧
        (∀ w : NonPad3k ψ, w ≠ .sA c0 → w ≠ .s2 c0 → w ≠ .mB c0 → w ≠ .gB c0 →
          μb.val (mkN3 w) = μa.val (mkN3 w)) := by
      by_cases hgs : μa.val (mkN3 (.gB c0)) = mkN3 (.gB c0)
      · exact ⟨μa, Relation.ReflTransGen.refl, hpada, hgs, fun _ _ _ _ _ => rfl⟩
      · obtain ⟨v, hv⟩ := partner_nonpad_of_padsLocked3k hm hk1 hpada (.gB c0)
        have hadj_gv : (deg3kGraph ψ hm hk1).Adj (mkN3 (.gB c0)) (mkN3 v) := by
          rcases hacca (mkN3 (.gB c0)) with hs | hadj
          · exact absurd hs hgs
          · rwa [hv] at hadj
        have hv_mem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.gB c0)) := hadj_gv
        have hnp_g : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.gB c0)) l := fun l hm' => by
          simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
        have hrsA_mB : (deg3kProfile ψ hm hk1).rank (mkN3 (.sA c0)) (mkN3 (.mB c0)) = 2 :=
          rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrsA_gB : (deg3kProfile ψ hm hk1).rank (mkN3 (.sA c0)) (mkN3 (.gB c0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.sA c0)) =
              ([mkN3 (.gA (Sum.inl c0)), mkN3 (.mB c0)] ++ priv3 (some (.sA c0)) (q1Idx k)) ++
              mkN3 (.gB c0) :: priv3 (some (.sA c0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrs2_mB : (deg3kProfile ψ hm hk1).rank (mkN3 (.s2 c0)) (mkN3 (.mB c0)) = 2 :=
          rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)
        have hrs2_gB : (deg3kProfile ψ hm hk1).rank (mkN3 (.s2 c0)) (mkN3 (.gB c0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.s2 c0)) =
              ([mkN3 (port3k2 ψ c0), mkN3 (.mB c0)] ++ priv3 (some (.s2 c0)) (q1Idx k)) ++
              mkN3 (.gB c0) :: priv3 (some (.s2 c0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmB_sA : (deg3kProfile ψ hm hk1).rank (mkN3 (.mB c0)) (mkN3 (.sA c0)) = k + 1 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.mB c0)) =
              ([mkN3 (clnOf (.mB c0))] ++ priv3 (some (.mB c0)) (q1Idx k)) ++
              mkN3 (.sA c0) :: (mkN3 (.s2 c0) :: priv3 (some (.mB c0)) (q2Idx k)) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmB_s2 : (deg3kProfile ψ hm hk1).rank (mkN3 (.mB c0)) (mkN3 (.s2 c0)) = k + 2 := by
          have hsp : deg3kPref ψ hm k hk1 (mkN3 (.mB c0)) =
              ([mkN3 (clnOf (.mB c0))] ++ priv3 (some (.mB c0)) (q1Idx k) ++ [mkN3 (.sA c0)]) ++
              mkN3 (.s2 c0) :: priv3 (some (.mB c0)) (q2Idx k) := by simp [deg3kPref, List.append_assoc]
          rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
          simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
        have hrmB_s : (deg3kProfile ψ hm hk1).rank (mkN3 (.mB c0)) (mkN3 (.mB c0)) = 2 * k + 2 := by
          rw [deg3kProfile_rank_self]
          simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil,
            length_priv3, length_q1Idx hk, length_q2Idx hk]; omega
        simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp_g] at hv_mem
        rcases hv_mem with (hv1 | hv2) | hv3
        · have hv_eq : v = .sA c0 := Sum.inl.inj hv1
          have hsA_gB : μa.val (mkN3 (.sA c0)) = mkN3 (.gB c0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
              (mkN3 (.sA c0)) (mkN3 (.mB c0)) :=
            ⟨(by change mkN3 (.mB c0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
             (by rw [hsA_gB]; intro h; cases h), (by rw [hsA_gB, hrsA_mB, hrsA_gB]; omega),
             (by rw [hmB0, hrmB_sA, hrmB_s]; omega)⟩
          let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp, ?_, ?_⟩
          · rw [← hsA_gB]; exact bm_val_old_left _ _ (by rw [hsA_gB]; intro h; cases h)
          · intro w h1 _ h3 h4
            exact bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hsA_gB]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmB0]; exact fun h => h3 (Sum.inl.inj h))
        · have hv_eq : v = .s2 c0 := Sum.inl.inj hv2
          have hs2_gB : μa.val (mkN3 (.s2 c0)) = mkN3 (.gB c0) := by
            have := congrArg μa.val hv; rw [μa.property, hv_eq] at this; exact this.symm
          have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa
              (mkN3 (.s2 c0)) (mkN3 (.mB c0)) :=
            ⟨(by change mkN3 (.mB c0) ∈ deg3kPref ψ hm k hk1 _; simp [deg3kPref]),
             (by rw [hs2_gB]; intro h; cases h), (by rw [hs2_gB, hrs2_mB, hrs2_gB]; omega),
             (by rw [hmB0, hrmB_s2, hrmB_s]; omega)⟩
          let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
          refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hbp, rfl⟩,
            padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp, ?_, ?_⟩
          · rw [← hs2_gB]; exact bm_val_old_left _ _ (by rw [hs2_gB]; intro h; cases h)
          · intro w _ h2 h3 h4
            exact bm_val_other _ _ (fun h => h2 (Sum.inl.inj h)) (fun h => h3 (Sum.inl.inj h))
              (by rw [hs2_gB]; exact fun h => h4 (Sum.inl.inj h)) (by rw [hmB0]; exact fun h => h3 (Sum.inl.inj h))
        · exfalso
          have hv_eq : v = .e (Sum.inl c0) := Sum.inl.inj hv3
          have hback := congrArg μa.val hv
          rw [μa.property, hv_eq, hea (Sum.inl c0)] at hback
          cases hback
    obtain ⟨μb, hrb, hpadb, hgB0, hkb_eq⟩ := hstep
    refine ⟨μb, hra.trans hrb, hpadb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hcha i
    · rcases hpa with ⟨p1, p2, p3, p4⟩
      exact ⟨(hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p1,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p2,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p3,
             (hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans p4⟩
    · rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hinva
    · intro c hc
      by_cases heq : c = c0
      · rw [heq]; exact hgB0
      · have hlt : c.val < n := by
          have : c.val ≠ n := fun h => heq (Fin.ext h); omega
        rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (fun h => heq (NonPad3k.gB.inj h))]
        exact hgBa c hlt
    · intro c hc
      have hne : c ≠ c0 := fun h => by subst h; dsimp [c0] at hc; omega
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (fun h => hne (NonPad3k.mB.inj h)) (by intro h; cases h)]
      exact hmBa c (by omega)
    · intro cl
      rw [hkb_eq _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hea cl
    · intro w hw
      have hw0 := hw c0
      rw [hkb_eq w hw0.1 hw0.2.1 hw0.2.2.1 hw0.2.2.2]; exact hkeepa w hw


private theorem isSBVert3k_b1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (y : DROcc ψ) :
    isSBVert3k (.b1 y) :=
  ⟨targetToFin ψ (.b1 y), by have := (occToFin ψ y).isLt; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_b2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (y : DROcc ψ) :
    isSBVert3k (.b2 y) :=
  ⟨targetToFin ψ (.b2 y), by have := (occToFin ψ y).isLt; simp [targetToFin, numTargets]; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_e {ψ : DRFormula} (hm : 0 < ψ.clauses.length) (cl : DRClauseId ψ) :
    isSBVert3k (.e cl) :=
  ⟨targetToFin ψ (.e cl), by have := (clToFin ψ cl).isLt; simp [targetToFin, numTargets, numCl] at this ⊢; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

private theorem isSBVert3k_tout {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    (t : Fin (numGates ψ)) (ht : t.val + 1 < numGates ψ) :
    isSBVert3k (.tout t) :=
  ⟨targetToFin ψ (.tout t), by simp [targetToFin, numTargets, numGates, numCl] at ht ⊢; omega,
   by rw [finToTarget_targetToFin]; rfl⟩

/-- Helper: if every non-pad neighbor of `u` is not matched to `u` in an acceptable pad-locked
matching, then `u` is single. -/
private theorem single_of_no_partner {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg3kV ψ k)}
    (hacc : IsAcceptable (deg3kGraph ψ hm hk) μ)
    (hpad : PadsLocked3k hm hk μ) (u : NonPad3k ψ)
    (h : ∀ v : NonPad3k ψ, (deg3kGraph ψ hm hk).Adj (mkN3 u) (mkN3 v) → μ.val (mkN3 v) ≠ mkN3 u) :
    μ.val (mkN3 u) = mkN3 u := by
  by_contra hne
  obtain ⟨v, hv⟩ := partner_nonpad_of_padsLocked3k hm hk hpad u
  have hadj : (deg3kGraph ψ hm hk).Adj (mkN3 u) (mkN3 v) := by
    rcases hacc (mkN3 u) with hs | ha
    · exact absurd hs hne
    · rwa [hv] at ha
  have hback : μ.val (mkN3 v) = mkN3 u := by
    have := congrArg μ.val hv; rw [μ.property] at this; exact this.symm
  exact h v hadj hback

/-- Stage 3 (`stage3_empty_B`): from `PadsLocked3k`, `ChainClosed3k`, `PumpState3k`, and
`μ₀ (mkN3 .inv) = mkN3 (toutLast3k ψ hm)`, empties every vertex of `B \ {toutLast3k}` while
preserving `PadsLocked3k`, `ChainClosed3k`, `PumpState3k`, and `(inv, toutLast3k)`. -/
private theorem stage3_empty_B {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm)) :
    ∃ μ₅ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₅ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₅ ∧
      ChainClosed3k μ₅ ∧
      PumpState3k μ₅ ∧
      μ₅.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      (∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm →
        μ₅.val (mkN3 u) = mkN3 u) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  -- Wave 1
  obtain ⟨μ1, hr1, hpad1, hch1, hp1, hinv1, hsb1, _⟩ :=
    wave_clear_SB hm hk hacc₀ hpad₀ hch₀ hp₀ hinv₀
  have hacc1 := kReachable_isAcceptable_3k hacc₀ hr1
  have htl1 : μ1.val (mkN3 (toutLast3k ψ hm)) = mkN3 .inv := by
    have := congrArg μ1.val hinv1; rw [μ1.property] at this; exact this.symm
  -- In `μ1`, `a1`, `a2`, `c2`, `tg` are already single because every non-pad neighbor is in `S_B` (or `toutLast`)
  have ha1_1 : ∀ y : DROcc ψ, μ1.val (mkN3 (.a1 y)) = mkN3 (.a1 y) := by
    intro y; apply single_of_no_partner hm hk1 hacc1 hpad1 (.a1 y)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.a1 y)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.a1 y)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_b1 hm y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_p1 hm y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_b0 hm y)]; intro heq; cases heq
  have ha2_1 : ∀ y : DROcc ψ, μ1.val (mkN3 (.a2 y)) = mkN3 (.a2 y) := by
    intro y; apply single_of_no_partner hm hk1 hacc1 hpad1 (.a2 y)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.a2 y)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.a2 y)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_b2 hm y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_p2 hm y)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_b1 hm y)]; intro heq; cases heq
  have hc2_1 : ∀ y : DROcc ψ, μ1.val (mkN3 (.c2 y)) = mkN3 (.c2 y) := by
    intro y; apply single_of_no_partner hm hk1 hacc1 hpad1 (.c2 y)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.c2 y)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.c2 y)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rw [Sum.inl.inj hmem, hsb1 _ (isSBVert3k_b2 hm y)]; intro heq; cases heq
  have htg_1 : ∀ t : Fin (numGates ψ), μ1.val (mkN3 (.tg t)) = mkN3 (.tg t) := by
    intro t; apply single_of_no_partner hm hk1 hacc1 hpad1 (.tg t)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.tg t)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.tg t)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h]; unfold chainOut3k; split_ifs with ht0
      · rw [hsb1 _ (isSBVert3k_e hm _)]; intro heq; cases heq
      · rw [hsb1 _ (isSBVert3k_tout hm _ (by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega))]
        intro heq; cases heq
    · rw [Sum.inl.inj h, hsb1 _ (isSBVert3k_e hm _)]; intro heq; cases heq
    · rw [Sum.inl.inj h]
      by_cases hlast : t.val + 1 < numGates ψ
      · rw [hsb1 _ (isSBVert3k_tout hm t hlast)]; intro heq; cases heq
      · have ht_eq : NonPad3k.tout t = toutLast3k ψ hm := by
          unfold toutLast3k; congr 1; apply Fin.ext; dsimp only; have := t.isLt; omega
        rw [ht_eq, htl1]; intro heq; cases heq
  -- Push Phase 1
  obtain ⟨μ2, hr2, hpad2, hch2, hp2, hinv2, hports2, hmA2, hmB2, hkeep2⟩ :=
    push_phase1_ports hm hk hacc1 hpad1 hch1 hp1 hinv1 hsb1
  have hacc2 := kReachable_isAcceptable_3k hacc1 hr2
  have hsingle2 : ∀ w : NonPad3k ψ,
      (∀ y : DROcc ψ, w ≠ .a0 y ∧ w ≠ .b0 y ∧ w ≠ .q1 y ∧ w ≠ .p1 y ∧ w ≠ .q2 y ∧ w ≠ .p2 y) →
      μ1.val (mkN3 w) = mkN3 w → μ2.val (mkN3 w) = mkN3 w := fun w hw hs => by
    rcases hkeep2 w hw with h | h <;> [exact h.trans hs; exact h]
  have he2 : ∀ cl : DRClauseId ψ, μ2.val (mkN3 (.e cl)) = mkN3 (.e cl) := fun cl =>
    hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hsb1 _ (isSBVert3k_e hm cl))
  -- Push Phase 2
  obtain ⟨μ3, hr3, hpad3, hch3, hp3, hinv3, hgA3, hmB3, hkeep3⟩ :=
    push_phase2_gA hm hk hacc2 hpad2 hch2 hp2 hinv2 hports2 hmA2 hmB2 he2
  have hacc3 := kReachable_isAcceptable_3k hacc2 hr3
  have hsingle3 : ∀ w : NonPad3k ψ,
      (∀ cl : DRClauseId ψ, w ≠ .s0 cl ∧ w ≠ .s1 cl ∧ w ≠ .mA cl ∧ w ≠ .gA cl) →
      μ2.val (mkN3 w) = mkN3 w → μ3.val (mkN3 w) = mkN3 w := fun w hw hs => by
    rcases hkeep3 w hw with h | h <;> [exact h.trans hs; exact h]
  have he3 : ∀ cl : DRClauseId ψ, μ3.val (mkN3 (.e cl)) = mkN3 (.e cl) := fun cl =>
    hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (he2 cl)
  -- Push Phase 3
  obtain ⟨μ4, hr4, hpad4, hch4, hp4, hinv4, hgB4, hkeep4⟩ :=
    push_phase3_gB hm hk hacc3 hpad3 hch3 hp3 hinv3 hmB3 he3
  have hacc4 := kReachable_isAcceptable_3k hacc3 hr4
  have hsingle4 : ∀ w : NonPad3k ψ,
      (∀ c : Fin ψ.clauses.length, w ≠ .sA c ∧ w ≠ .s2 c ∧ w ≠ .mB c ∧ w ≠ .gB c) →
      μ3.val (mkN3 w) = mkN3 w → μ4.val (mkN3 w) = mkN3 w := fun w hw hs => by
    rcases hkeep4 w hw with h | h <;> [exact h.trans hs; exact h]
  -- Wave 2
  obtain ⟨μ5, hr5, hpad5, hch5, hp5, hinv5, hsb5, hkeep5⟩ :=
    wave_clear_SB hm hk hacc4 hpad4 hch4 hp4 hinv4
  have hacc5 := kReachable_isAcceptable_3k hacc4 hr5
  have hsingle5 : ∀ w : NonPad3k ψ, μ4.val (mkN3 w) = mkN3 w → μ5.val (mkN3 w) = mkN3 w := fun w hs => by
    rcases hkeep5 w with h | h <;> [exact h.trans hs; exact h]
  -- Single facts preserved into `μ5`:
  have hgA5 : ∀ cl, μ5.val (mkN3 (.gA cl)) = mkN3 (.gA cl) := fun cl =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hgA3 cl))
  have hgB5 : ∀ c, μ5.val (mkN3 (.gB c)) = mkN3 (.gB c) := fun c => hsingle5 _ (hgB4 c)
  have ha1_5 : ∀ y, μ5.val (mkN3 (.a1 y)) = mkN3 (.a1 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (ha1_1 y))))
  have ha2_5 : ∀ y, μ5.val (mkN3 (.a2 y)) = mkN3 (.a2 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (ha2_1 y))))
  have hc2_5 : ∀ y, μ5.val (mkN3 (.c2 y)) = mkN3 (.c2 y) := fun y =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (hc2_1 y))))
  have htg_5 : ∀ t, μ5.val (mkN3 (.tg t)) = mkN3 (.tg t) := fun t =>
    hsingle5 _ (hsingle4 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hsingle3 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
        (hsingle2 _ (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
          (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩) (htg_1 t))))
  -- Ports `a0, q1, q2` were single or matched to `b0, p1, p2` in `μ2`, hence in `μ5`; since `b0, p1, p2` are single in `μ5`, `a0, q1, q2` are single in `μ5`.
  have hport_pres : ∀ (p b : NonPad3k ψ),
      (∀ cl, p ≠ .s0 cl ∧ p ≠ .s1 cl ∧ p ≠ .mA cl ∧ p ≠ .gA cl) →
      (∀ c, p ≠ .sA c ∧ p ≠ .s2 c ∧ p ≠ .mB c ∧ p ≠ .gB c) →
      (μ2.val (mkN3 p) = mkN3 p ∨ μ2.val (mkN3 p) = mkN3 b) →
      μ5.val (mkN3 b) = mkN3 b →
      p ≠ b →
      μ5.val (mkN3 p) = mkN3 p := by
    intro p b h3 h4 hp2 hb5 hne
    have hp5 : μ5.val (mkN3 p) = mkN3 p ∨ μ5.val (mkN3 p) = mkN3 b := by
      rcases hkeep5 p with h5 | h5
      · rcases hkeep4 p h4 with h4' | h4'
        · rcases hkeep3 p h3 with h3' | h3'
          · rw [h5, h4', h3']; exact hp2
          · exact Or.inl (by rw [h5, h4', h3'])
        · exact Or.inl (by rw [h5, h4'])
      · exact Or.inl h5
    rcases hp5 with h | h
    · exact h
    · exfalso
      have hback := congrArg μ5.val h
      rw [μ5.property, hb5] at hback
      exact hne (Sum.inl.inj hback)
  have ha0_5 : ∀ y, μ5.val (mkN3 (.a0 y)) = mkN3 (.a0 y) := fun y =>
    hport_pres (.a0 y) (.b0 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).1 (hsb5 _ (isSBVert3k_b0 hm y)) ((fun h => nomatch h))
  have hq1_5 : ∀ y, μ5.val (mkN3 (.q1 y)) = mkN3 (.q1 y) := fun y =>
    hport_pres (.q1 y) (.p1 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).2.1 (hsb5 _ (isSBVert3k_p1 hm y)) ((fun h => nomatch h))
  have hq2_5 : ∀ y, μ5.val (mkN3 (.q2 y)) = mkN3 (.q2 y) := fun y =>
    hport_pres (.q2 y) (.p2 y)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩)
      (hports2 y).2.2 (hsb5 _ (isSBVert3k_p2 hm y)) ((fun h => nomatch h))
  refine ⟨μ5, (((hr1.trans hr2).trans hr3).trans hr4).trans hr5, hpad5, hch5, hp5, hinv5, ?_⟩
  intro u hu hne_tl
  cases u with
  | a0 y => exact ha0_5 y
  | b0 y => exact hsb5 _ (isSBVert3k_b0 hm y)
  | a1 y => exact ha1_5 y
  | b1 y => exact hsb5 _ (isSBVert3k_b1 hm y)
  | a2 y => exact ha2_5 y
  | b2 y => exact hsb5 _ (isSBVert3k_b2 hm y)
  | c2 y => exact hc2_5 y
  | p1 y => exact hsb5 _ (isSBVert3k_p1 hm y)
  | q1 y => exact hq1_5 y
  | p2 y => exact hsb5 _ (isSBVert3k_p2 hm y)
  | q2 y => exact hq2_5 y
  | mA cl => exact hsb5 _ (isSBVert3k_mA hm cl)
  | gA cl => exact hgA5 cl
  | mB c => exact hsb5 _ (isSBVert3k_mB hm c)
  | gB c => exact hgB5 c
  | e cl => exact hsb5 _ (isSBVert3k_e hm cl)
  | tg t => exact htg_5 t
  | tout t =>
    by_cases hlt : t.val + 1 < numGates ψ
    · exact hsb5 _ (isSBVert3k_tout hm t hlt)
    · exfalso; apply hne_tl; unfold toutLast3k; congr 1; apply Fin.ext; dsimp only; have := t.isLt; omega
  | s0 cl =>
    apply single_of_no_partner hm hk1 hacc5 hpad5 (.s0 cl)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.s0 cl)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.s0 cl)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h]
      cases cl with
      | inl c => dsimp [port3k0]; rw [hq1_5 _]; intro heq; cases heq
      | inr y =>
        dsimp [port3k0]; split_ifs
        · rw [ha0_5 _]; intro heq; cases heq
        · rw [hq2_5 _]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb5 _ (isSBVert3k_mA hm cl)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hgA5 cl]; intro heq; cases heq
  | s1 cl =>
    apply single_of_no_partner hm hk1 hacc5 hpad5 (.s1 cl)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.s1 cl)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.s1 cl)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h]
      cases cl with
      | inl c => dsimp [port3k1]; rw [hq1_5 _]; intro heq; cases heq
      | inr y =>
        dsimp [port3k1]; split_ifs
        · rw [hq2_5 _]; intro heq; cases heq
        · rw [ha0_5 _]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb5 _ (isSBVert3k_mA hm cl)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hgA5 cl]; intro heq; cases heq
  | sA c =>
    apply single_of_no_partner hm hk1 hacc5 hpad5 (.sA c)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.sA c)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.sA c)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h, hgA5 _]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb5 _ (isSBVert3k_mB hm c)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hgB5 c]; intro heq; cases heq
  | s2 c =>
    apply single_of_no_partner hm hk1 hacc5 hpad5 (.s2 c)
    intro v hadj
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 (.s2 c)) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.s2 c)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rcases hmem with (h | h) | h
    · rw [Sum.inl.inj h]; dsimp [port3k2]; rw [hq1_5 _]; intro heq; cases heq
    · rw [Sum.inl.inj h, hsb5 _ (isSBVert3k_mB hm c)]; intro heq; cases heq
    · rw [Sum.inl.inj h, hgB5 c]; intro heq; cases heq
  | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3k] at hu


private def slotTrue0 (ψ : DRFormula) (β : DROcc ψ → Bool) : DRClauseId ψ → Bool
  | Sum.inl c => β (c, ⟨0, by decide⟩)
  | Sum.inr y => β y == !Roommates.Complexity.DegreeRestrictions.signOf ψ y

private def slotTrue1 (ψ : DRFormula) (β : DROcc ψ → Bool) : DRClauseId ψ → Bool
  | Sum.inl c => β (c, ⟨1, by decide⟩)
  | Sum.inr y =>
      let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      β ny == Roommates.Complexity.DegreeRestrictions.signOf ψ ny

private def slotTrue2 (ψ : DRFormula) (β : DROcc ψ → Bool) (c : Fin ψ.clauses.length) : Bool :=
  β (c, ⟨2, by decide⟩)

private theorem exact21_clause_sat {ψ : DRFormula} {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol) :
    (∀ c : Fin ψ.clauses.length,
      slotTrue0 ψ β (Sum.inl c) = true ∨ slotTrue1 ψ β (Sum.inl c) = true ∨ slotTrue2 ψ β c = true) ∧
    (∀ y : DROcc ψ,
      slotTrue0 ψ β (Sum.inr y) = true ∨ slotTrue1 ψ β (Sum.inr y) = true) := by
  constructor
  · intro c
    rcases hβ (Sum.inl c) with ⟨j, y, pol, hlit, hval⟩
    fin_cases j
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; exact Or.inl (by simpa [slotTrue0] using hval)
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; exact Or.inr (Or.inl (by simpa [slotTrue1] using hval))
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (by simpa [slotTrue2] using hval))
  · intro y
    rcases hβ (Sum.inr y) with ⟨j, z, pol, hlit, hval⟩
    fin_cases j
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩
      exact Or.inl (by simp [slotTrue0, hval])
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩
      exact Or.inr (by simp [slotTrue1, hval])
    · simp [Roommates.Complexity.DegreeRestrictions.clauseLit] at hlit

/-- Explicit satisfying matching involution on `B` induced by an Exact-(2,1) assignment `β`. -/
private def satPartner3k (ψ : DRFormula) (β : DROcc ψ → Bool) : NonPad3k ψ → NonPad3k ψ
  | .a0 y => if β y then .b0 y else slotVert3k (negActSlot ψ y)
  | .b0 y => if β y then .a0 y else .a1 y
  | .a1 y => if β y then .p1 y else .b0 y
  | .b1 y => if β y then .b1 y else .a2 y
  | .a2 y => if β y then .p2 y else .b1 y
  | .b2 y => .c2 y
  | .c2 y => .b2 y
  | .p1 y => if β y then .a1 y else .q1 y
  | .q1 y => if β y then slotVert3k (posActSlot0 ψ y) else .p1 y
  | .p2 y => if β y then .a2 y else .q2 y
  | .q2 y => if β y then slotVert3k (posActSlot1 ψ y) else .p2 y
  | .s0 cl => if slotTrue0 ψ β cl then port3k0 ψ cl else .mA cl
  | .s1 cl => if slotTrue1 ψ β cl then port3k1 ψ cl else if slotTrue0 ψ β cl then .mA cl else .gA cl
  | .mA cl => if !slotTrue0 ψ β cl then .s0 cl else if !slotTrue1 ψ β cl then .s1 cl else .mA cl
  | .gA cl =>
      if !slotTrue0 ψ β cl && !slotTrue1 ψ β cl then .s1 cl
      else match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)
  | .sA c => if slotTrue0 ψ β (Sum.inl c) || slotTrue1 ψ β (Sum.inl c) then .gA (Sum.inl c) else .mB c
  | .s2 c => if slotTrue2 ψ β c then port3k2 ψ c else .mB c
  | .mB c =>
      if !(slotTrue0 ψ β (Sum.inl c) || slotTrue1 ψ β (Sum.inl c)) then .sA c
      else if !slotTrue2 ψ β c then .s2 c else .mB c
  | .gB c => .e (Sum.inl c)
  | .e cl => gOut3k cl
  | .tg t => .tout t
  | .tout t => .tg t
  | u => u

private theorem satPartner3k_isB {ψ : DRFormula} {β : DROcc ψ → Bool} {u : NonPad3k ψ}
    (hu : isBVert3k u = true) : isBVert3k (satPartner3k ψ β u) = true := by
  cases u with
  | a0 y =>
    simp only [satPartner3k]; split_ifs
    · rfl
    · cases h : negActSlot ψ y with
      | inl p => rcases p with ⟨c, j⟩; fin_cases j <;> rfl
      | inr p => rcases p with ⟨z, j⟩; fin_cases j <;> rfl
  | q1 y =>
    simp only [satPartner3k]; split_ifs
    · cases h : posActSlot0 ψ y with
      | inl p => rcases p with ⟨c, j⟩; fin_cases j <;> rfl
      | inr p => rcases p with ⟨z, j⟩; fin_cases j <;> rfl
    · rfl
  | q2 y =>
    simp only [satPartner3k]; split_ifs
    · cases h : posActSlot1 ψ y with
      | inl p => rcases p with ⟨c, j⟩; fin_cases j <;> rfl
      | inr p => rcases p with ⟨z, j⟩; fin_cases j <;> rfl
    · rfl
  | s0 cl =>
    simp only [satPartner3k]; split_ifs
    · cases cl with | inl c => rfl | inr y => simp only [port3k0]; split_ifs <;> rfl
    · rfl
  | s1 cl =>
    simp only [satPartner3k]; split_ifs
    · cases cl with | inl c => rfl | inr y => simp only [port3k1]; split_ifs <;> rfl
    · rfl
    · rfl
  | gA cl =>
    simp only [satPartner3k]; split_ifs
    · rfl
    · cases cl <;> rfl
  | e cl => cases cl <;> rfl
  | b2 _ | c2 _ | gB _ | tg _ | tout _ => rfl
  | b0 _ | a1 _ | b1 _ | a2 _ | p1 _ | p2 _ | mA _ | sA _ | s2 _ | mB _ =>
    simp only [satPartner3k]; repeat split_ifs <;> rfl
  | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3k] at hu

private theorem satPartner3k_invol {ψ : DRFormula} {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol)
    (u : NonPad3k ψ) :
    satPartner3k ψ β (satPartner3k ψ β u) = u := by
  have ⟨h3, h2⟩ := exact21_clause_sat hβ
  cases u with
  | a0 y =>
    cases hb : β y
    · simp only [satPartner3k, hb, Bool.false_eq_true, ↓reduceIte]
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
      · simp [negActSlot, hs, slotVert3k, slotTrue1,
          Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hb, port3k1]
      · simp [negActSlot, hs, slotVert3k, slotTrue0, hb, port3k0]
    · simp [satPartner3k, hb]
  | b0 y | a1 y | b1 y | a2 y | p1 y | p2 y =>
    cases hb : β y <;> simp [satPartner3k, hb]
  | b2 y | c2 y | gB _ | tg _ | tout _ | inv | cyc _ | trig _ | cy _ | cx _ =>
    simp [satPartner3k, gOut3k]
  | q1 y =>
    cases hb : β y
    · simp [satPartner3k, hb]
    · rcases y with ⟨c, j⟩
      fin_cases j
      · have h0 : β (c, 0) = true := hb
        simp [satPartner3k, h0, posActSlot0, slotVert3k, slotTrue0, port3k0]
      · have h1 : β (c, 1) = true := hb
        simp [satPartner3k, h1, posActSlot0, slotVert3k, slotTrue1, port3k1]
      · have h2 : β (c, 2) = true := hb
        simp [satPartner3k, h2, posActSlot0, slotVert3k, slotTrue2, port3k2]
  | q2 y =>
    cases hb : β y
    · simp [satPartner3k, hb]
    · simp only [satPartner3k, hb, ↓reduceIte]
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
      · simp [posActSlot1, hs, slotVert3k, slotTrue0, hb, port3k0]
      · simp [posActSlot1, hs, slotVert3k, slotTrue1,
          Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hb, port3k1]
  | s0 cl =>
    cases cl with
    | inl c =>
      cases h0 : β (c, 0) <;> simp [satPartner3k, slotTrue0, port3k0, posActSlot0, slotVert3k, h0]
    | inr y =>
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> cases hb : β y <;>
        simp [satPartner3k, slotTrue0, port3k0, negActSlot, posActSlot1, slotVert3k, hs, hb]
  | s1 cl =>
    cases cl with
    | inl c =>
      cases h0 : β (c, 0) <;> cases h1 : β (c, 1) <;>
        simp [satPartner3k, slotTrue0, slotTrue1, port3k1, posActSlot0, slotVert3k, h0, h1]
    | inr y =>
      have hy := h2 y
      cases h0 : slotTrue0 ψ β (Sum.inr y) <;> cases h1 : slotTrue1 ψ β (Sum.inr y)
      · rw [h0, h1] at hy; simp at hy
      · simp only [satPartner3k, h1, ↓reduceIte, port3k1]
        have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) =
            Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) := by
          simpa [slotTrue1] using h1
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y)
        · rw [hs] at hny
          simp [hny, negActSlot, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
        · rw [hs] at hny
          simp [hny, posActSlot1, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
      · simp [satPartner3k, h0, h1]
      · simp only [satPartner3k, h1, ↓reduceIte, port3k1]
        have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) =
            Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) := by
          simpa [slotTrue1] using h1
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y)
        · rw [hs] at hny
          simp [hny, negActSlot, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
        · rw [hs] at hny
          simp [hny, posActSlot1, hs, Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc, slotVert3k]
  | mA cl =>
    cases h0 : slotTrue0 ψ β cl <;> cases h1 : slotTrue1 ψ β cl <;> simp [satPartner3k, h0, h1]
  | gA cl =>
    cases cl with
    | inl c =>
      cases h0 : slotTrue0 ψ β (Sum.inl c) <;> cases h1 : slotTrue1 ψ β (Sum.inl c) <;>
        simp [satPartner3k, h0, h1]
    | inr y =>
      have hy := h2 y
      cases h0 : slotTrue0 ψ β (Sum.inr y) <;> cases h1 : slotTrue1 ψ β (Sum.inr y)
      · rw [h0, h1] at hy; simp at hy
      · simp [satPartner3k, h0, h1, gOut3k]
      · simp [satPartner3k, h0, h1, gOut3k]
      · simp [satPartner3k, h0, h1, gOut3k]
  | sA c =>
    cases h0 : slotTrue0 ψ β (Sum.inl c) <;> cases h1 : slotTrue1 ψ β (Sum.inl c) <;>
      simp [satPartner3k, h0, h1]
  | s2 c =>
    have hc := h3 c
    cases h0 : slotTrue0 ψ β (Sum.inl c) <;> cases h1 : slotTrue1 ψ β (Sum.inl c) <;> cases h2c : slotTrue2 ψ β c
    · rw [h0, h1, h2c] at hc; simp at hc
    · simp [satPartner3k, slotTrue2, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, slotTrue2, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, slotTrue2, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, slotTrue2, port3k2, posActSlot0, slotVert3k] at h2c ⊢; simp [h2c]
  | mB c =>
    have hc := h3 c
    cases h0 : slotTrue0 ψ β (Sum.inl c) <;> cases h1 : slotTrue1 ψ β (Sum.inl c) <;> cases h2c : slotTrue2 ψ β c
    · rw [h0, h1, h2c] at hc; simp at hc
    · simp [satPartner3k, h0, h1]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, h0, h1, h2c]
    · simp [satPartner3k, h0, h1, h2c]
  | e cl =>
    cases cl with
    | inl c => simp [satPartner3k, gOut3k]
    | inr y =>
      have hy := h2 y
      cases h0 : slotTrue0 ψ β (Sum.inr y) <;> cases h1 : slotTrue1 ψ β (Sum.inr y)
      · rw [h0, h1] at hy; simp at hy
      · simp [satPartner3k, gOut3k, h0, h1]
      · simp [satPartner3k, gOut3k, h0, h1]
      · simp [satPartner3k, gOut3k, h0, h1]

private theorem satPartner3k_adj {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {β : DROcc ψ → Bool} {u : NonPad3k ψ}
    (hne : satPartner3k ψ β u ≠ u) :
    (deg3kGraph ψ hm hk).Adj (mkN3 u) (mkN3 (satPartner3k ψ β u)) := by
  change mkN3 (satPartner3k ψ β u) ∈ deg3kPref ψ hm k hk (mkN3 u)
  cases u with
  | b2 _ | c2 _ | gB _ | e _ | tg _ =>
    simp [satPartner3k, deg3kPref]
  | a0 y | b0 y | a1 y | b1 y | a2 y | p1 y | q1 y | p2 y | q2 y
  | s0 _ | s1 _ | mA _ | gA _ | sA _ | s2 _ | mB _ =>
    simp only [satPartner3k] at hne ⊢
    repeat split_ifs <;> simp_all [deg3kPref]
  | tout t =>
    simp only [satPartner3k, deg3kPref, List.mem_append, List.mem_cons]
    split_ifs <;> simp
  | inv | cyc _ | trig _ | cy _ | cx _ => exact absurd rfl hne

/-- Every non-pad edge incident to a vertex `u ∈ B` satisfies `rank u v + k ≤ rank u u` (so firing
it when both endpoints are single is always a valid `k`-blocking move). -/
private theorem rank_add_k_le_self_of_isB {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {u v : NonPad3k ψ} (hu : isBVert3k u = true)
    (hadj : (deg3kGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkN3 u) (mkN3 v)) :
    (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 u) (mkN3 v) + k ≤
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkN3 u) (mkN3 u) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hmem : mkN3 v ∈ deg3kPref ψ hm k hk1 (mkN3 u) := hadj
  have htail : ∀ (pre : List (Deg3kV ψ k)),
      deg3kPref ψ hm k hk1 (mkN3 u) = pre ++ priv3 (some u) (q2Idx k) →
      (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 v) + k ≤
        (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 u) := by
    intro pre hsp
    have hnot : mkN3 v ∉ priv3 (some u) (q2Idx k) := by
      simp only [priv3, List.mem_map]; rintro ⟨_, _, h⟩; cases h
    have hv_pre : mkN3 v ∈ pre := by
      rw [hsp, List.mem_append] at hmem
      exact hmem.resolve_right hnot
    obtain ⟨p1, p2, hp⟩ := List.append_of_mem hv_pre
    have hsp' : deg3kPref ψ hm k hk1 (mkN3 u) = p1 ++ mkN3 v :: (p2 ++ priv3 (some u) (q2Idx k)) := by
      rw [hsp, hp]; simp [List.append_assoc]
    rw [deg3kProfile_rank_of_split ψ hm hk1 hsp', deg3kProfile_rank_self, hsp']
    simp only [List.length_append, List.length_cons, length_priv3, length_q2Idx hk]; omega
  cases u with
  | c2 y =>
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some (.c2 y)) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
    rw [Sum.inl.inj hmem, rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref]; rfl), deg3kProfile_rank_self]
    simp only [deg3kPref, List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  | a0 _ | b0 _ | a1 _ | b1 _ | a2 _ | b2 _ | p1 _ | q1 _ | p2 _ | q2 _
  | s0 _ | s1 _ | mA _ | gA _ | sA _ | s2 _ | mB _ | gB _ | e _ | tg _ | tout _ =>
    exact htail _ rfl
  | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3k] at hu

/-- Build `satPartner3k ψ β` on all of `B \ {tgLast3k, toutLast3k}` starting from an empty
`B \ {toutLast3k}`, leaving `PadsLocked3k`, `ChainClosed3k`, `PumpState3k`, and `(inv, toutLast3k)`
untouched. -/
private theorem build_satPartner_on_B {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol)
    {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm))
    (hempty₀ : ∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm → μ₀.val (mkN3 u) = mkN3 u) :
    ∃ μ₁ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₁ ∧
      PadsLocked3k hm (Nat.le_of_succ_le hk) μ₁ ∧
      ChainClosed3k μ₁ ∧
      PumpState3k μ₁ ∧
      μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
      μ₁.val (mkN3 (tgLast3k ψ hm)) = mkN3 (tgLast3k ψ hm) ∧
      (∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm → u ≠ tgLast3k ψ hm →
        μ₁.val (mkN3 u) = mkN3 (satPartner3k ψ β u)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  let eNP := Fintype.equivFin (NonPad3k ψ)
  have hpartner_ne_last : ∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm → u ≠ tgLast3k ψ hm →
      satPartner3k ψ β u ≠ toutLast3k ψ hm ∧ satPartner3k ψ β u ≠ tgLast3k ψ hm := by
    intro u _ hnt hng
    constructor
    · intro h
      have := congrArg (satPartner3k ψ β) h
      rw [satPartner3k_invol hβ] at this
      exact hng (by simpa [toutLast3k, tgLast3k, satPartner3k] using this)
    · intro h
      have := congrArg (satPartner3k ψ β) h
      rw [satPartner3k_invol hβ] at this
      exact hnt (by simpa [toutLast3k, tgLast3k, satPartner3k] using this)
  suffices h : ∀ n (hn : n ≤ Fintype.card (NonPad3k ψ)),
      ∃ μ₁ : Matching (Deg3kV ψ k),
        KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ₀ μ₁ ∧
        PadsLocked3k hm hk1 μ₁ ∧
        ChainClosed3k μ₁ ∧
        PumpState3k μ₁ ∧
        μ₁.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm) ∧
        μ₁.val (mkN3 (tgLast3k ψ hm)) = mkN3 (tgLast3k ψ hm) ∧
        (∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm → u ≠ tgLast3k ψ hm →
          ((eNP u).val < n → μ₁.val (mkN3 u) = mkN3 (satPartner3k ψ β u)) ∧
          (μ₁.val (mkN3 u) = mkN3 u ∨ μ₁.val (mkN3 u) = mkN3 (satPartner3k ψ β u))) by
    obtain ⟨μ₁, hr, hpad, hch, hp, hinv, htg, hdone⟩ := h (Fintype.card (NonPad3k ψ)) (le_refl _)
    exact ⟨μ₁, hr, hpad, hch, hp, hinv, htg, fun u hu h1 h2 => (hdone u hu h1 h2).1 (eNP u).isLt⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨μ₀, Relation.ReflTransGen.refl, hpad₀, hch₀, hp₀, hinv₀,
      hempty₀ _ (by simp [tgLast3k, isBVert3k]) (by simp [tgLast3k, toutLast3k]),
      fun u hu h1 _ => ⟨fun hlt => by omega, Or.inl (hempty₀ u hu h1)⟩⟩
  | succ n ih =>
    intro hn
    obtain ⟨μa, hra, hpada, hcha, hpa, hinva, htga, hdonea⟩ := ih (by omega)
    have hacca := kReachable_isAcceptable_3k hacc₀ hra
    let u0 : NonPad3k ψ := eNP.symm ⟨n, hn⟩
    have hu0_idx : (eNP u0).val = n := by dsimp [u0]; rw [eNP.apply_symm_apply]
    by_cases hfire : isBVert3k u0 = true ∧ u0 ≠ toutLast3k ψ hm ∧ u0 ≠ tgLast3k ψ hm ∧
        satPartner3k ψ β u0 ≠ u0 ∧ μa.val (mkN3 u0) = mkN3 u0
    · rcases hfire with ⟨huB, hnt, hng, hne_sp, hus⟩
      let v0 : NonPad3k ψ := satPartner3k ψ β u0
      have hvB : isBVert3k v0 = true := satPartner3k_isB huB
      have ⟨hv_nt, hv_ng⟩ := hpartner_ne_last u0 huB hnt hng
      have hv_sp : satPartner3k ψ β v0 = u0 := satPartner3k_invol hβ u0
      have hvs : μa.val (mkN3 v0) = mkN3 v0 := by
        rcases (hdonea v0 hvB hv_nt hv_ng).2 with h | h
        · exact h
        · exfalso
          rw [hv_sp] at h
          have hback := congrArg μa.val h
          rw [μa.property, hus] at hback
          exact hne_sp (Sum.inl.inj hback)
      have hadj : (deg3kGraph ψ hm hk1).Adj (mkN3 u0) (mkN3 v0) := satPartner3k_adj hm hk1 hne_sp
      have hru := rank_add_k_le_self_of_isB hm hk huB hadj
      have hrv := rank_add_k_le_self_of_isB hm hk hvB ((deg3kGraph ψ hm hk1).symm hadj)
      have hbp : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μa (mkN3 u0) (mkN3 v0) :=
        ⟨hadj, (by rw [hus]; exact fun h => hne_sp (Sum.inl.inj h).symm),
         (by rw [hus]; exact hru), (by rw [hvs]; exact hrv)⟩
      let μb := blockingMove μa ((deg3kGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
      have hkeep : ∀ w : NonPad3k ψ, w ≠ u0 → w ≠ v0 → μb.val (mkN3 w) = μa.val (mkN3 w) := fun w h1 h2 =>
        bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
          (by rw [hus]; exact fun h => h1 (Sum.inl.inj h)) (by rw [hvs]; exact fun h => h2 (Sum.inl.inj h))
      have hne_nonB : ∀ w : NonPad3k ψ, isBVert3k w = false → w ≠ u0 ∧ w ≠ v0 := fun w hw =>
        ⟨(fun h => by rw [h, huB] at hw; cases hw), (fun h => by rw [h, hvB] at hw; cases hw)⟩
      refine ⟨μb, hra.tail ⟨hacca, _, _, hbp, rfl⟩,
        padsLocked3k_of_blockingMove_nonpad hm hk1 hpada _ _ hbp, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have ⟨a, b⟩ := hne_nonB (.cy i) rfl
        rw [hkeep _ a b]; exact hcha i
      · rcases hpa with ⟨p1, p2, p3, p4⟩
        exact ⟨(hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p1,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p2,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p3,
               (hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2).trans p4⟩
      · rw [hkeep _ (hne_nonB _ rfl).1 (hne_nonB _ rfl).2]; exact hinva
      · rw [hkeep _ hng.symm hv_ng.symm]; exact htga
      · intro u hu h1 h2
        by_cases hu_u0 : u = u0
        · rw [hu_u0]; exact ⟨fun _ => bm_val_left _ _, Or.inr (bm_val_left _ _)⟩
        · by_cases hu_v0 : u = v0
          · rw [hu_v0, hv_sp]; exact ⟨fun _ => bm_val_right _ _, Or.inr (bm_val_right _ _)⟩
          · rw [hkeep u hu_u0 hu_v0]
            have hne_n : (eNP u).val ≠ n := fun h => hu_u0 (by
              have hf : eNP u = ⟨n, hn⟩ := Fin.ext h
              have := congrArg eNP.symm hf; rwa [eNP.symm_apply_apply] at this)
            exact ⟨fun hlt => (hdonea u hu h1 h2).1 (by omega), (hdonea u hu h1 h2).2⟩
    · refine ⟨μa, hra, hpada, hcha, hpa, hinva, htga, ?_⟩
      intro u hu h1 h2
      refine ⟨fun hlt => ?_, (hdonea u hu h1 h2).2⟩
      by_cases hu_u0 : u = u0
      · rw [hu_u0]
        by_cases hsp : satPartner3k ψ β u0 = u0
        · rw [hsp]; rcases (hdonea u0 (hu_u0 ▸ hu) (hu_u0 ▸ h1) (hu_u0 ▸ h2)).2 with h | h <;> simpa [hsp] using h
        · rcases (hdonea u0 (hu_u0 ▸ hu) (hu_u0 ▸ h1) (hu_u0 ▸ h2)).2 with h | h
          · exfalso; exact hfire ⟨hu_u0 ▸ hu, hu_u0 ▸ h1, hu_u0 ▸ h2, hsp, h⟩
          · exact h
      · have hne_n : (eNP u).val ≠ n := fun h => hu_u0 (by
          have hf : eNP u = ⟨n, hn⟩ := Fin.ext h
          have := congrArg eNP.symm hf; rwa [eNP.symm_apply_apply] at this)
        exact (hdonea u hu h1 h2).1 (by omega)


/-- Vertices of `B` that are locally blocked from forming any `k`-blocking pair inside `B` under
`satPartner3k ψ β`: either their partner is at rank `≤ 2` (Group 1), or they are a matched target
vertex with partner at rank `≤ k + 2` while all `B`-neighbors lie at rank `≥ k + 1` (Group 2). -/
private def isSafeB3k (ψ : DRFormula) (β : DROcc ψ → Bool) : NonPad3k ψ → Bool
  | .a0 y => β y
  | .b0 _ => true
  | .a1 y => β y
  | .b1 y => !β y
  | .a2 y => β y
  | .b2 _ => true
  | .c2 _ => true
  | .p1 _ => true
  | .q1 y => !β y
  | .p2 _ => true
  | .q2 y => !β y
  | .s0 _ => true
  | .s1 cl => slotTrue1 ψ β cl || slotTrue0 ψ β cl
  | .mA cl => !(slotTrue0 ψ β cl && slotTrue1 ψ β cl)
  | .gA cl => !(slotTrue0 ψ β cl || slotTrue1 ψ β cl)
  | .sA _ => true
  | .s2 _ => true
  | .mB c => !(slotTrue2 ψ β c && (slotTrue0 ψ β (Sum.inl c) || slotTrue1 ψ β (Sum.inl c)))
  | .gB _ => false
  | .e _ => true
  | .tg _ => false
  | .tout _ => true
  | _ => false

private theorem deg3kProfile_rank_pos {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg3kV ψ k}
    (hadj : (deg3kGraph ψ hm hk).Adj x y) :
    1 ≤ (deg3kProfile ψ hm hk).rank x y := by
  have hmem : y ∈ deg3kPref ψ hm k hk x := hadj
  change 1 ≤ Roommates.Complexity.listRank (deg3kPref ψ hm k hk) x y
  unfold Roommates.Complexity.listRank
  by_cases h1 : y = x
  · rw [if_pos h1]; omega
  · rw [if_neg h1, if_pos hmem]; omega

private theorem no_bp_of_isSafeB3k {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol)
    {μ : Matching (Deg3kV ψ k)}
    (hμB : ∀ u : NonPad3k ψ, isBVert3k u = true → μ.val (mkN3 u) = mkN3 (satPartner3k ψ β u))
    {u v : NonPad3k ψ} (huB : isBVert3k u = true) (hvB : isBVert3k v = true)
    (hsafe : isSafeB3k ψ β u = true) :
    ¬ IsKBlockingPair (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkN3 u) (mkN3 v) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have ⟨h3, h2⟩ := exact21_clause_sat hβ
  intro hbp
  have hpos := deg3kProfile_rank_pos hm hk1 hbp.1
  have hge := hbp.2.2.1
  rw [hμB u huB] at hge
  -- Helper for Group 1: `rank u (satPartner u) ≤ 2` gives immediate contradiction since `k ≥ 2`.
  have grp1 : (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 (satPartner3k ψ β u)) ≤ 2 → False := fun hle => by omega
  -- Helper for Group 2: target `t` matched to `n1` or `n2` (rank ≤ `k + 2`), while `v ∈ B` has `rank ≥ k + 1`.
  have grp2 : ∀ (t : Target3k ψ), targetToNonPad t = u →
      (deg3kProfile ψ hm hk1).rank (mkN3 u) (mkN3 (satPartner3k ψ β u)) ≤ k + 2 → False := by
    intro t ht hle
    have hv_ne_cln : v ≠ clnOf t := by
      intro heq; rw [heq, clnOf] at hvB; simp [isBVert3k] at hvB
    have htr := (target_ranks hm hk t).2 v hv_ne_cln (Or.inr (ht ▸ hbp.1))
    rw [ht] at htr; omega
  have rk_t_n1 : ∀ (x c n1 n2 : NonPad3k ψ),
      deg3kPref ψ hm k hk1 (mkN3 x) =
        [mkN3 c] ++ priv3 (some x) (q1Idx k) ++ [mkN3 n1, mkN3 n2] ++ priv3 (some x) (q2Idx k) →
      (deg3kProfile ψ hm hk1).rank (mkN3 x) (mkN3 n1) ≤ k + 2 ∧
      (deg3kProfile ψ hm hk1).rank (mkN3 x) (mkN3 n2) ≤ k + 2 := by
    intro x c n1 n2 hp
    constructor
    · have hsp : deg3kPref ψ hm k hk1 (mkN3 x) =
          ([mkN3 c] ++ priv3 (some x) (q1Idx k)) ++ mkN3 n1 :: (mkN3 n2 :: priv3 (some x) (q2Idx k)) := by
        simpa [List.append_assoc] using hp
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
    · have hsp : deg3kPref ψ hm k hk1 (mkN3 x) =
          ([mkN3 c] ++ priv3 (some x) (q1Idx k) ++ [mkN3 n1]) ++ mkN3 n2 :: priv3 (some x) (q2Idx k) := by
        simpa [List.append_assoc] using hp
      rw [deg3kProfile_rank_of_split ψ hm hk1 hsp]
      simp only [List.length_append, List.length_cons, List.length_nil, length_priv3, length_q1Idx hk]; omega
  cases u with
  | a0 y =>
    simp only [isSafeB3k] at hsafe
    apply grp1; simp only [satPartner3k, hsafe, ↓reduceIte]
    rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | b0 y =>
    apply grp2 (.b0 y) rfl
    have hr := rk_t_n1 (.b0 y) (clnOf (.b0 y)) (.a0 y) (.a1 y) (by simp [deg3kPref, List.append_assoc])
    cases hb : β y <;> simp only [satPartner3k, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hr.2
    · exact hr.1
  | a1 y =>
    simp only [isSafeB3k] at hsafe
    apply grp1; simp only [satPartner3k, hsafe, ↓reduceIte]
    rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
  | b1 y =>
    simp only [isSafeB3k, Bool.not_eq_true'] at hsafe
    apply grp2 (.b1 y) rfl
    have hr := rk_t_n1 (.b1 y) (clnOf (.b1 y)) (.a1 y) (.a2 y) (by simp [deg3kPref, List.append_assoc])
    simp only [satPartner3k, hsafe, Bool.false_eq_true, ↓reduceIte]; exact hr.2
  | a2 y =>
    simp only [isSafeB3k] at hsafe
    apply grp1; simp only [satPartner3k, hsafe, ↓reduceIte]
    rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
  | b2 y =>
    apply grp2 (.b2 y) rfl
    have hr := rk_t_n1 (.b2 y) (clnOf (.b2 y)) (.a2 y) (.c2 y) (by simp [deg3kPref, List.append_assoc])
    exact hr.2
  | c2 y =>
    apply grp1; simp only [satPartner3k]
    rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref]; rfl)]; omega
  | p1 y =>
    apply grp2 (.p1 y) rfl
    have hr := rk_t_n1 (.p1 y) (clnOf (.p1 y)) (.a1 y) (.q1 y) (by simp [deg3kPref, List.append_assoc])
    cases hb : β y <;> simp only [satPartner3k, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hr.2
    · exact hr.1
  | q1 y =>
    simp only [isSafeB3k, Bool.not_eq_true'] at hsafe
    apply grp1; simp only [satPartner3k, hsafe, Bool.false_eq_true, ↓reduceIte]
    rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | p2 y =>
    apply grp2 (.p2 y) rfl
    have hr := rk_t_n1 (.p2 y) (clnOf (.p2 y)) (.a2 y) (.q2 y) (by simp [deg3kPref, List.append_assoc])
    cases hb : β y <;> simp only [satPartner3k, hb, Bool.false_eq_true, ↓reduceIte]
    · exact hr.2
    · exact hr.1
  | q2 y =>
    simp only [isSafeB3k, Bool.not_eq_true'] at hsafe
    apply grp1; simp only [satPartner3k, hsafe, Bool.false_eq_true, ↓reduceIte]
    rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | s0 cl =>
    apply grp1
    cases h0 : slotTrue0 ψ β cl <;> simp only [satPartner3k, h0, Bool.false_eq_true, ↓reduceIte]
    · rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    · rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | s1 cl =>
    apply grp1
    simp only [isSafeB3k, Bool.or_eq_true] at hsafe
    cases h1 : slotTrue1 ψ β cl
    · have h0 : slotTrue0 ψ β cl = true := by rcases hsafe with h | h; rw [h1] at h; cases h; exact h
      simp only [satPartner3k, h1, h0, Bool.false_eq_true, ↓reduceIte]
      rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    · simp only [satPartner3k, h1, ↓reduceIte]
      rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | mA cl =>
    apply grp2 (.mA cl) rfl
    have hr := rk_t_n1 (.mA cl) (clnOf (.mA cl)) (.s0 cl) (.s1 cl) (by simp [deg3kPref, List.append_assoc])
    cases h0 : slotTrue0 ψ β cl <;> cases h1 : slotTrue1 ψ β cl
    · simp only [satPartner3k, h0, Bool.not_false, ↓reduceIte]; exact hr.1
    · simp only [satPartner3k, h0, Bool.not_false, ↓reduceIte]; exact hr.1
    · simp only [satPartner3k, h0, h1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hr.2
    · simp [isSafeB3k, h0, h1] at hsafe
  | gA cl =>
    apply grp1
    simp only [isSafeB3k, Bool.not_eq_true', Bool.or_eq_false_iff] at hsafe
    simp only [satPartner3k, hsafe.1, hsafe.2, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
  | sA c =>
    apply grp1
    cases h01 : (slotTrue0 ψ β (Sum.inl c) || slotTrue1 ψ β (Sum.inl c)) <;>
      simp only [satPartner3k, h01, Bool.false_eq_true, ↓reduceIte]
    · rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    · rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | s2 c =>
    apply grp1
    cases h2c : slotTrue2 ψ β c <;> simp only [satPartner3k, h2c, Bool.false_eq_true, ↓reduceIte]
    · rw [rk_eq_2 hm hk1 (by simp [deg3kPref, List.append_assoc]; exact ⟨rfl, rfl⟩)]
    · rw [rk_eq_1 hm hk1 (post := _) (by simp [deg3kPref, List.append_assoc]; rfl)]; omega
  | mB c =>
    apply grp2 (.mB c) rfl
    have hr := rk_t_n1 (.mB c) (clnOf (.mB c)) (.sA c) (.s2 c) (by simp [deg3kPref, List.append_assoc])
    cases h01 : (slotTrue0 ψ β (Sum.inl c) || slotTrue1 ψ β (Sum.inl c)) <;> cases h2c : slotTrue2 ψ β c
    · simp only [satPartner3k, h01, Bool.not_false, ↓reduceIte]; exact hr.1
    · simp only [satPartner3k, h01, Bool.not_false, ↓reduceIte]; exact hr.1
    · simp only [satPartner3k, h01, h2c, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hr.2
    · simp [isSafeB3k, h01, h2c] at hsafe
  | e cl =>
    apply grp2 (.e cl) rfl
    have hr := rk_t_n1 (.e cl) (clnOf (.e cl)) (parentE3k ψ hm cl) (gOut3k cl) (by simp [deg3kPref, List.append_assoc])
    exact hr.2
  | tout t =>
    apply grp2 (.tout t) rfl
    by_cases hlt : t.val + 1 < numGates ψ
    · have hr := rk_t_n1 (.tout t) (clnOf (.tout t)) (.tg ⟨t.val + 1, hlt⟩) (.tg t)
        (by simp [deg3kPref, hlt, List.append_assoc])
      exact hr.2
    · have hr := rk_t_n1 (.tout t) (clnOf (.tout t)) (.tg t) .inv
        (by simp [deg3kPref, hlt, List.append_assoc])
      exact hr.1
  | gB _ | tg _ | inv | cyc _ | trig _ | cy _ | cx _ => simp [isSafeB3k] at hsafe

/-- Every edge inside `B` has at least one endpoint with `isSafeB3k = true`. -/
private theorem edge_B_has_safe {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {β : DROcc ψ → Bool}
    {u v : NonPad3k ψ} (huB : isBVert3k u = true) (hvB : isBVert3k v = true)
    (hadj : (deg3kGraph ψ hm hk).Adj (mkN3 u) (mkN3 v)) :
    isSafeB3k ψ β u = true ∨ isSafeB3k ψ β v = true := by
  by_cases hu : isSafeB3k ψ β u = true
  · exact Or.inl hu
  · right
    have huF : isSafeB3k ψ β u = false := Bool.eq_false_iff.mpr hu
    have hmem : mkN3 v ∈ deg3kPref ψ hm k hk (mkN3 u) := hadj
    have hnp : ∀ (l : List (LocalPad k)), mkN3 v ∉ priv3 (some u) l := fun l hm' => by
      simp only [priv3, List.mem_map] at hm'; rcases hm' with ⟨_, _, h⟩; cases h
    cases u with
    | a0 y =>
      simp only [isSafeB3k] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
        · simp [negActSlot, hs, slotVert3k, isSafeB3k, slotTrue1,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, huF]
        · simp [negActSlot, hs, slotVert3k, isSafeB3k]
    | a1 y =>
      simp only [isSafeB3k] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; simp [isSafeB3k, huF])
    | b1 y =>
      simp only [isSafeB3k, Bool.not_eq_false'] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h | h
      · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isBVert3k] at hvB
      · rw [Sum.inl.inj h]; simp [isSafeB3k, huF]
      · rw [Sum.inl.inj h]; simp [isSafeB3k, huF]
    | a2 y =>
      simp only [isSafeB3k] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; simp [isSafeB3k, huF])
    | q1 y =>
      simp only [isSafeB3k, Bool.not_eq_false'] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]
        rcases y with ⟨c, j⟩
        fin_cases j
        · simp [posActSlot0, slotVert3k, isSafeB3k]
        · simp [posActSlot0, slotVert3k, isSafeB3k, slotTrue1]; left; exact huF
        · simp [posActSlot0, slotVert3k, isSafeB3k]
    | q2 y =>
      simp only [isSafeB3k, Bool.not_eq_false'] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
        · simp [posActSlot1, hs, slotVert3k, isSafeB3k]
        · simp [posActSlot1, hs, slotVert3k, isSafeB3k, slotTrue1,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, huF]
    | s1 cl =>
      simp only [isSafeB3k, Bool.or_eq_false_iff] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h]
        cases cl with
        | inl c => simp [port3k1, isSafeB3k]; simpa [slotTrue1] using huF.1
        | inr y =>
          dsimp [port3k1]
          have hny : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) ≠
              Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) := by
            intro heq; have : slotTrue1 ψ β (Sum.inr y) = true := by simp [slotTrue1, heq]
            rw [huF.1] at this; cases this
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y)
          · rw [hs] at hny
            have hbt : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) = true := by
              cases hb : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;> simp_all
            simp [isSafeB3k, hbt]
          · rw [hs] at hny
            have hbf : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) = false := by
              cases hb : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;> simp_all
            simp [isSafeB3k, hbf]
      · rw [Sum.inl.inj h]; simp [isSafeB3k, huF.1, huF.2]
      · rw [Sum.inl.inj h]; simp [isSafeB3k, huF.1, huF.2]
    | mA cl =>
      simp only [isSafeB3k, Bool.not_eq_false', Bool.and_eq_true] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h | h
      · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isBVert3k] at hvB
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]; simp [isSafeB3k, huF.1, huF.2]
    | gA cl =>
      simp only [isSafeB3k, Bool.not_eq_false'] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]; simp only [isSafeB3k]; rcases Bool.or_eq_true _ _ |>.mp huF with h0 | h1
        · simp [h0]
        · simp [h1]
      · rw [Sum.inl.inj h]; cases cl <;> rfl
    | mB c =>
      simp only [isSafeB3k, Bool.not_eq_false', Bool.and_eq_true] at huF
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with h | h | h
      · exfalso; rw [Sum.inl.inj h, clnOf] at hvB; simp [isBVert3k] at hvB
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]; rfl
    | gB c =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h <;> (rw [Sum.inl.inj h]; rfl)
    | tg t =>
      simp only [deg3kPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hmem
      rcases hmem with (h | h) | h
      · rw [Sum.inl.inj h]; unfold chainOut3k; split_ifs <;> rfl
      · rw [Sum.inl.inj h]; rfl
      · rw [Sum.inl.inj h]; rfl
    | b0 _ | b2 _ | c2 _ | p1 _ | p2 _ | s0 _ | sA _ | s2 _ | e _ | tout _ =>
      simp [isSafeB3k] at huF
    | inv | cyc _ | trig _ | cy _ | cx _ => simp [isBVert3k] at huB

private theorem satPartner3k_no_bp_B {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol)
    {μ : Matching (Deg3kV ψ k)}
    (hμB : ∀ u : NonPad3k ψ, isBVert3k u = true → μ.val (mkN3 u) = mkN3 (satPartner3k ψ β u))
    (u v : NonPad3k ψ) (huB : isBVert3k u = true) (hvB : isBVert3k v = true) :
    ¬ IsKBlockingPair (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkN3 u) (mkN3 v) := by
  intro hbp
  rcases edge_B_has_safe hm (Nat.le_of_succ_le hk) (β := β) huB hvB hbp.1 with hu | hv
  · exact no_bp_of_isSafeB3k hm hk hβ hμB huB hvB hu hbp
  · exact no_bp_of_isSafeB3k hm hk hβ hμB hvB huB hv
      ⟨(deg3kGraph ψ hm (Nat.le_of_succ_le hk)).symm hbp.1,
       fun h => hbp.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
       hbp.2.2.2, hbp.2.2.1⟩


/-- Stage 4 closing: from the `satPartner3k`-populated state of `build_satPartner_on_B`, clear
`toutLast3k` via the last reset-chain target, pair `(tgLast3k, toutLast3k)`, close the 3-cycle
and inverter into `QuietState3k`, and verify full `k`-stability. -/
private theorem stage4_close_and_verify {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol)
    {μ₀ : Matching (Deg3kV ψ k)}
    (hacc₀ : IsAcceptable (deg3kGraph ψ hm (Nat.le_of_succ_le hk)) μ₀)
    (hpad₀ : PadsLocked3k hm (Nat.le_of_succ_le hk) μ₀)
    (hch₀ : ChainClosed3k μ₀) (hp₀ : PumpState3k μ₀)
    (hinv₀ : μ₀.val (mkN3 .inv) = mkN3 (toutLast3k ψ hm))
    (htg₀ : μ₀.val (mkN3 (tgLast3k ψ hm)) = mkN3 (tgLast3k ψ hm))
    (hB₀ : ∀ u : NonPad3k ψ, isBVert3k u = true → u ≠ toutLast3k ψ hm → u ≠ tgLast3k ψ hm →
      μ₀.val (mkN3 u) = mkN3 (satPartner3k ψ β u)) :
    ∃ μ₄ : Matching (Deg3kV ψ k),
      KReachable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₀ μ₄ ∧
      IsKStable (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
        (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ₄ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have htlast_inv : μ₀.val (mkN3 (toutLast3k ψ hm)) = mkN3 .inv := by
    have := congrArg μ₀.val hinv₀; rw [μ₀.property] at this; exact this.symm
  -- Step 1: clear `toutLast3k` (and simultaneously free `inv`) via the last target.
  let jlast : Fin (numTargets ψ) := ⟨numTargets ψ - 1, by dsimp [numTargets]; omega⟩
  obtain ⟨μ2, hr2, hpad2, hch2, hp2, htl2', hinv2', hkeep2'⟩ :=
    pump_and_clear hm hk hacc₀ hpad₀ hch₀ hp₀ jlast
  have hlast : targetToNonPad (finToTarget ψ jlast) = toutLast3k ψ hm := finToTarget_last hm
  rw [hlast] at htl2' hinv2' hkeep2'
  rw [htlast_inv] at hinv2' hkeep2'
  have hacc2 := kReachable_isAcceptable_3k hacc₀ hr2
  have htg2 : μ2.val (mkN3 (tgLast3k ψ hm)) = mkN3 (tgLast3k ψ hm) := by
    rw [hkeep2' (tgLast3k ψ hm) (by simp [tgLast3k, toutLast3k]) (by simp [tgLast3k]), htg₀]
  -- Step 2: pair `(tgLast3k, toutLast3k)`.
  have hsat_tg : satPartner3k ψ β (tgLast3k ψ hm) = toutLast3k ψ hm := rfl
  have hsat_tl : satPartner3k ψ β (toutLast3k ψ hm) = tgLast3k ψ hm := by
    simp [satPartner3k, toutLast3k, tgLast3k]
  have hadj_last : (deg3kGraph ψ hm hk1).Adj (mkN3 (tgLast3k ψ hm)) (mkN3 (toutLast3k ψ hm)) := by
    simpa [hsat_tg] using satPartner3k_adj hm hk1 (β := β) (u := tgLast3k ψ hm)
      (by simp [satPartner3k, tgLast3k])
  have hbp_last : IsKBlockingPair (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ2
      (mkN3 (tgLast3k ψ hm)) (mkN3 (toutLast3k ψ hm)) :=
    ⟨hadj_last, by rw [htg2]; simp [tgLast3k, toutLast3k],
     by rw [htg2]; exact rank_add_k_le_self_of_isB hm hk (u := tgLast3k ψ hm) (by simp [isBVert3k, tgLast3k]) hadj_last,
     by
       rw [htl2']
       exact rank_add_k_le_self_of_isB hm hk (u := toutLast3k ψ hm) (by simp [isBVert3k, toutLast3k])
         ((deg3kGraph ψ hm hk1).symm hadj_last)⟩
  let μ3 := blockingMove μ2 ((deg3kGraph ψ hm hk1).ne_of_adj hbp_last.1) hbp_last.2.1
  have hr3 : KReachable (deg3kGraph ψ hm hk1) (deg3kProfile ψ hm hk1).rank k μ2 μ3 :=
    Relation.ReflTransGen.single ⟨hacc2, _, _, hbp_last, rfl⟩
  have hacc3 := kReachable_isAcceptable_3k hacc2 hr3
  have hpad3 := padsLocked3k_of_blockingMove_nonpad hm hk1 hpad2 _ _ hbp_last
  have hkeep3 : ∀ w : NonPad3k ψ, w ≠ tgLast3k ψ hm → w ≠ toutLast3k ψ hm →
      μ3.val (mkN3 w) = μ2.val (mkN3 w) := fun w h1 h2 =>
    bm_val_other _ _ (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
      (by rw [htg2]; exact fun h => h1 (Sum.inl.inj h))
      (by rw [htl2']; exact fun h => h2 (Sum.inl.inj h))
  have hch3 : ChainClosed3k μ3 := fun j => by
    rw [hkeep3 (.cy j) (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hch2 j
  have hp3 : PumpState3k μ3 :=
    ⟨by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.2.1,
     by rw [hkeep3 _ (by simp [tgLast3k]) (by simp [toutLast3k])]; exact hp2.2.2.2⟩
  have hinv3_ne : μ3.val (mkN3 .inv) ≠ mkN3 (toutLast3k ψ hm) := by
    rw [hkeep3 .inv (by simp [tgLast3k]) (by simp [toutLast3k]), hinv2']; simp [toutLast3k]
  have hB3 : ∀ u : NonPad3k ψ, isBVert3k u = true → μ3.val (mkN3 u) = mkN3 (satPartner3k ψ β u) := by
    intro u huB
    by_cases h1 : u = tgLast3k ψ hm
    · subst h1; rw [hsat_tg]; exact bm_val_left _ _
    · by_cases h2 : u = toutLast3k ψ hm
      · subst h2; rw [hsat_tl]; exact bm_val_right _ _
      · have hne_inv : (mkN3 u : Deg3kV ψ k) ≠ mkN3 .inv := by
          intro heq; rw [Sum.inl.inj heq] at huB; simp [isBVert3k] at huB
        rw [hkeep3 u h1 h2, hkeep2' u h2 hne_inv, hB₀ u huB h2 h1]
  -- Step 3: close 3-cycle and inverter into `QuietState3k` without touching `B`.
  obtain ⟨μ4, hr4, hpad4, hch4, hq4, hkeep4⟩ :=
    stage2b_finish_free hm hk hacc3 hpad3 hch3 hp3.1 hp3.2.1 hinv3_ne
  have hacc4 := kReachable_isAcceptable_3k hacc3 hr4
  have hB4 : ∀ u : NonPad3k ψ, isBVert3k u = true → μ4.val (mkN3 u) = mkN3 (satPartner3k ψ β u) := by
    intro u huB
    have hnc : ∀ i, u ≠ .cyc i := fun i heq => by rw [heq] at huB; simp [isBVert3k] at huB
    have hni : u ≠ .inv := fun heq => by rw [heq] at huB; simp [isBVert3k] at huB
    rw [hkeep4 u hnc hni, hB3 u huB]
  have htl4 : μ4.val (mkN3 (toutLast3k ψ hm)) = mkN3 (tgLast3k ψ hm) := by
    rw [hB4 (toutLast3k ψ hm) (by simp [isBVert3k, toutLast3k]), hsat_tl]
  exact ⟨μ4, hr2.trans (hr3.trans hr4),
    isKStable_of_quiet_and_B_stable hm hk hacc4 hpad4 hch4 hq4 htl4
      (satPartner3k_no_bp_B hm hk hβ hB4)⟩

/-- Completeness for `deg3kProfile`: if `ψ` is `Exact21Satisfiable`, then every acceptable
matching on `deg3kGraph ψ hm hk1` reaches a `k`-stable matching. -/
private theorem weakConverges_deg3k_of_exact21Sat {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k)
    (hsat : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    WeakConverges (deg3kGraph ψ hm (Nat.le_of_succ_le hk))
      (deg3kProfile ψ hm (Nat.le_of_succ_le hk)).rank k := by
  rcases hsat with ⟨β, hβ⟩
  intro μ₀ hacc₀
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  obtain ⟨μ1, hr1, hpad1⟩ := stage1_lock_all_pads_3k hm hk1 hacc₀
  have hacc1 := kReachable_isAcceptable_3k hacc₀ hr1
  obtain ⟨μ2, hr2, hpad2, hch2⟩ := stage2a_close_chain hm hk hacc1 hpad1
  have hacc2 := kReachable_isAcceptable_3k hacc1 hr2
  rcases stage2b_to_pump_or_stable hm hk hacc2 hpad2 hch2 with
    ⟨ν, hr3, hst⟩ | ⟨μ3, hr3, hpad3, hch3, hp3, hinv3⟩
  · exact ⟨ν, hr1.trans (hr2.trans hr3), hst⟩
  · have hacc3 := kReachable_isAcceptable_3k hacc2 hr3
    obtain ⟨μ4, hr4, hpad4, hch4, hp4, hinv4, hempty4⟩ :=
      stage3_empty_B hm hk hacc3 hpad3 hch3 hp3 hinv3
    have hacc4 := kReachable_isAcceptable_3k hacc3 hr4
    obtain ⟨μ5, hr5, hpad5, hch5, hp5, hinv5, htg5, hB5⟩ :=
      build_satPartner_on_B hm hk hβ hacc4 hpad4 hch4 hp4 hinv4 hempty4
    have hacc5 := kReachable_isAcceptable_3k hacc4 hr5
    obtain ⟨μ6, hr6, hst6⟩ :=
      stage4_close_and_verify hm hk hβ hacc5 hpad5 hch5 hp5 hinv5 htg5 hB5
    exact ⟨μ6, hr1.trans (hr2.trans (hr3.trans (hr4.trans (hr5.trans hr6)))), hst6⟩

/- ## Section 6: Public Theorems and Degree-3k DP Corollary -/

section PublicTheorems

open Roommates.Convergence.WeakProfileDegCoNP
open Roommates.Convergence.WeakProfileEachDeg
open Roommates.Convergence.WeakProfileSum

/-- Normalized acceptability graph for any 3-CNF formula `φ` and `k ≥ 1` (degree `≤ 3 * k` and `WeakConverges` equivalence hold for `k ≥ 2`). -/
abbrev deg3kNPNormGraph (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (Deg3kV (normDRFormula φ) k) :=
  deg3kGraph (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Normalized strict preference profile for any 3-CNF formula `φ` and `k ≥ 1` (degree `≤ 3 * k` and `WeakConverges` equivalence hold for `k ≥ 2`). -/
abbrev deg3kNPNormProfile (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg3kNPNormGraph φ hk) :=
  deg3kProfile (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Exact vertex count of `Deg3kV (normDRFormula φ) k`:
`(4 * k - 1) * (121 * m + 4) + (4 * k - 2)` where `m = (normDRFormula φ).clauses.length`. -/
theorem card_Deg3kNPNormV_eq (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg3kV (normDRFormula φ) k) =
      (4 * k - 1) * (121 * (normDRFormula φ).clauses.length + 4) + (4 * k - 2) :=
  card_Deg3kV_eq (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Uniform maximum degree bound `Δ ≤ 3 * k` for `deg3kNPNormGraph φ (Nat.le_of_succ_le hk)` (`k ≥ 2`). -/
theorem deg3kNPNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg3kV (normDRFormula φ) k) :
    ((deg3kNPNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k :=
  deg3kGraph_degree_le (normDRFormula φ) (normDRFormula_clauses_pos φ) hk v

/-- Concrete degree bound `Δ ≤ 6` at `k = 2` for `deg3kNPNormGraph`. -/
theorem deg3kNPNormGraph_k2_degree_le (φ : Roommates.Complexity.Formula)
    (v : Deg3kV (normDRFormula φ) 2) :
    ((deg3kNPNormGraph φ (by decide : 1 ≤ 2)).neighborFinset v).card ≤ 6 :=
  deg3kNPNormGraph_degree_le φ (by decide : 2 ≤ 2) v

/-- Existence of a `k`-stable matching on `deg3kNPNormGraph` holds iff `φ` is satisfiable. -/
theorem exists_isKStable_deg3kNPNorm_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Deg3kV (normDRFormula φ) k),
      IsKStable (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
        (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k μ) ↔
      φ.Satisfiable := by
  constructor
  · intro hex
    exact (normDRFormula_exact21_iff φ).mp
      (sound_exact21_of_isKStable (normDRFormula_clauses_pos φ) hk hex)
  · intro hsat
    have hwc := weakConverges_deg3k_of_exact21Sat (normDRFormula_clauses_pos φ) hk
      ((normDRFormula_exact21_iff φ).mpr hsat)
    obtain ⟨μ, _, hst⟩ := hwc (emptyMatching _) (fun _ => Or.inl rfl)
    exact ⟨μ, hst⟩

/-- Empty-start weak `k`-convergence on `deg3kNPNormGraph` holds iff `φ` is satisfiable. -/
theorem weakConvergesFromEmpty_deg3kNPNorm_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable := by
  constructor
  · intro ⟨μ, _, hst⟩
    exact (exists_isKStable_deg3kNPNorm_iff φ hk).mp ⟨μ, hst⟩
  · intro hsat
    have hwc := weakConverges_deg3k_of_exact21Sat (normDRFormula_clauses_pos φ) hk
      ((normDRFormula_exact21_iff φ).mpr hsat)
    exact hwc (emptyMatching _) (fun _ => Or.inl rfl)

/-- Bounded-degree `WeakConverges` equivalence (all `k ≥ 2`):
for every `k ≥ 2` and every 3-CNF formula `φ`, `deg3kNPNormProfile φ (Nat.le_of_succ_le hk)`
satisfies `WeakConverges` if and only if `φ` is satisfiable (degree `≤ 3 * k` is proved in
`deg3kNPNormGraph_degree_le`). -/
theorem weakConverges_deg3kNPNorm_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable := by
  constructor
  · intro hwc
    exact (weakConvergesFromEmpty_deg3kNPNorm_iff φ hk).mp
      (hwc (emptyMatching _) (fun _ => Or.inl rfl))
  · intro hsat
    exact weakConverges_deg3k_of_exact21Sat (normDRFormula_clauses_pos φ) hk
      ((normDRFormula_exact21_iff φ).mpr hsat)

/-- Specialization at `k = 2` (`Δ ≤ 6`): `WeakConverges` holds iff `φ` is satisfiable. -/
theorem weakConverges_deg3kNPNorm_k2_iff (φ : Roommates.Complexity.Formula) :
    WeakConverges (deg3kNPNormGraph φ (by decide : 1 ≤ 2))
      (deg3kNPNormProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
      φ.Satisfiable :=
  weakConverges_deg3kNPNorm_iff φ (by decide : 2 ≤ 2)

/-- Packed single-instance SAT statement at maximum degree `3 * k` (`k ≥ 2`). -/
theorem weakConverges_deg3kNPNorm_packed (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∀ v, ((deg3kNPNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k) ∧
    Fintype.card (Deg3kV (normDRFormula φ) k) =
      (4 * k - 1) * (121 * (normDRFormula φ).clauses.length + 4) + (4 * k - 2) ∧
    (WeakConverges (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔ φ.Satisfiable) ∧
    (WeakConvergesFromEmpty (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔ φ.Satisfiable) ∧
    ((∃ μ, IsKStable (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k μ) ↔ φ.Satisfiable) :=
  ⟨deg3kNPNormGraph_degree_le φ hk,
   card_Deg3kNPNormV_eq φ (Nat.le_of_succ_le hk),
   weakConverges_deg3kNPNorm_iff φ hk,
   weakConvergesFromEmpty_deg3kNPNorm_iff φ hk,
   exists_isKStable_deg3kNPNorm_iff φ hk⟩

/-- Vertex type of the degree-`3k` DP disjoint-sum instance for `(φ, ψ)`. -/
abbrev Deg3kDPV (φ ψ : Roommates.Complexity.Formula) (k : ℕ) :=
  Deg3kV (normDRFormula φ) k ⊕ Deg2kEachV (normDRFormula ψ) k

/-- Acceptability graph of the degree-`3k` DP disjoint-sum instance for `(φ, ψ)`. -/
abbrev deg3kDPGraph (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (Deg3kDPV φ ψ k) :=
  sumGraph (deg3kNPNormGraph φ hk) (deg2kEachNormGraph ψ hk)

/-- Strict preference profile of the degree-`3k` DP disjoint-sum instance for `(φ, ψ)`. -/
abbrev deg3kDPProfile (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg3kDPGraph φ ψ hk) :=
  sumProfile (deg3kNPNormProfile φ hk) (deg2kEachNormProfile ψ hk)

/-- Exact vertex count of the degree-`3k` DP instance. -/
theorem card_Deg3kDPV_eq (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg3kDPV φ ψ k) =
      (4 * k - 1) * (121 * (normDRFormula φ).clauses.length + 4) + (4 * k - 2) +
      (4 * k - 1) * (53 * (normDRFormula ψ).clauses.length + 1) := by
  rw [Fintype.card_sum, card_Deg3kNPNormV_eq φ hk, card_Deg2kEachNormV_eq ψ hk]

/-- Uniform maximum degree bound `Δ ≤ 3 * k` for `deg3kDPGraph φ ψ (Nat.le_of_succ_le hk)` (`k ≥ 2`). -/
theorem deg3kDPGraph_degree_le (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg3kDPV φ ψ k) :
    ((deg3kDPGraph φ ψ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl a =>
    rw [sumGraph_degree_inl, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact deg3kNPNormGraph_degree_le φ hk a
  | inr b =>
    rw [sumGraph_degree_inr, ← SimpleGraph.card_neighborFinset_eq_degree]
    have h2k := deg2kEachNormGraph_degree_le ψ hk b
    omega

/-- Concrete degree bound `Δ ≤ 6` at `k = 2` for `deg3kDPGraph`. -/
theorem deg3kDPGraph_k2_degree_le (φ ψ : Roommates.Complexity.Formula)
    (v : Deg3kDPV φ ψ 2) :
    ((deg3kDPGraph φ ψ (by decide : 1 ≤ 2)).neighborFinset v).card ≤ 6 :=
  deg3kDPGraph_degree_le φ ψ (by decide : 2 ≤ 2) v

/-- Degree-`3k` DP equivalence (all `k ≥ 2`, `Δ ≤ 3 * k`): `WeakConverges` on `deg3kDPProfile`
holds if and only if `φ` is satisfiable and `ψ` is unsatisfiable. -/
theorem weakConverges_deg3kDP_iff (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable := by
  rw [weakConverges_sum_iff, weakConverges_deg3kNPNorm_iff φ hk, weakConverges_deg2kEach_iff ψ hk]

/-- Specialization at `k = 2` (`Δ ≤ 6`): `WeakConverges` holds iff `φ.Satisfiable ∧ ¬ ψ.Satisfiable`. -/
theorem weakConverges_deg3kDP_k2_iff (φ ψ : Roommates.Complexity.Formula) :
    WeakConverges (deg3kDPGraph φ ψ (by decide : 1 ≤ 2))
      (deg3kDPProfile φ ψ (by decide : 1 ≤ 2)).rank 2 ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable :=
  weakConverges_deg3kDP_iff φ ψ (by decide : 2 ≤ 2)

/-- Empty-start weak `k`-convergence on `deg3kDPProfile` holds iff `φ` is satisfiable. -/
theorem weakConvergesFromEmpty_deg3kDP_iff (φ ψ : Roommates.Complexity.Formula)
    {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable := by
  rw [weakConvergesFromEmpty_sum_iff, weakConvergesFromEmpty_deg3kNPNorm_iff φ hk]
  exact ⟨fun h => h.1, fun h => ⟨h, weakConvergesFromEmpty_deg2kEach ψ hk⟩⟩

/-- Existence of a `k`-stable matching on `deg3kDPProfile` holds iff `φ` is satisfiable. -/
theorem exists_isKStable_deg3kDP_iff (φ ψ : Roommates.Complexity.Formula)
    {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Deg3kDPV φ ψ k),
      IsKStable (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
        (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k μ) ↔
      φ.Satisfiable := by
  rw [exists_isKStable_sum_iff, exists_isKStable_deg3kNPNorm_iff φ hk]
  exact ⟨fun h => h.1, fun h => ⟨h, exists_isKStable_deg2kEach ψ hk⟩⟩

/-- Packed single-instance DP statement at maximum degree `3 * k` (`k ≥ 2`). -/
theorem weakConverges_deg3kDP_packed (φ ψ : Roommates.Complexity.Formula)
    {k : ℕ} (hk : 2 ≤ k) :
    (∀ v, ((deg3kDPGraph φ ψ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k) ∧
    Fintype.card (Deg3kDPV φ ψ k) =
      (4 * k - 1) * (121 * (normDRFormula φ).clauses.length + 4) + (4 * k - 2) +
      (4 * k - 1) * (53 * (normDRFormula ψ).clauses.length + 1) ∧
    (WeakConverges (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable) ∧
    (WeakConvergesFromEmpty (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k ↔ φ.Satisfiable) ∧
    ((∃ μ, IsKStable (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k μ) ↔ φ.Satisfiable) :=
  ⟨deg3kDPGraph_degree_le φ ψ hk,
   card_Deg3kDPV_eq φ ψ (Nat.le_of_succ_le hk),
   weakConverges_deg3kDP_iff φ ψ hk,
   weakConvergesFromEmpty_deg3kDP_iff φ ψ hk,
   exists_isKStable_deg3kDP_iff φ ψ hk⟩

end PublicTheorems

end Roommates.Convergence.WeakProfileDeg3kNP
