import Convergence.Defs
import Convergence.BipartiteWeak
import Convergence.WeakProfileDegNP
import Complexity.DegreeRestrictions

/-!
# Bounded-Degree Reduction for `WeakConverges` to Unsatisfiability (`Δ ≤ 3k + 2`)

For every 3-CNF formula `φ : Roommates.Complexity.Formula` and `hk1 : 1 ≤ k`, this module
constructs a strict-preference profile `degCoNPNormProfile φ hk1` on an incomplete-list graph
`degCoNPNormGraph φ hk1` on `DegCoNPV (normDRFormula φ) k` of vertex count
`((4 * k - 1) * (70 * m₀ + 5))` where `m₀ = (normDRFormula φ).clauses.length` (`card_DegCoNPV_eq`)
and maximum degree at most `3 * k + 2` (`degCoNPNormGraph_degree_le`; `≤ 8` at `k = 2` via
`degCoNPNormGraph_k2_degree_le`).

For every `φ` and every `hk1 : 1 ≤ k`:
- `WeakConvergesFromEmpty (degCoNPNormGraph φ hk1) (degCoNPNormProfile φ hk1).rank k` always holds
  (`weakConvergesFromEmpty_degCoNP`), so a `k`-stable matching always exists
  (`exists_isKStable_degCoNP`).

For every `φ` and every `hk : 2 ≤ k` (writing `hk1 : 1 ≤ k := Nat.le_trans (by decide) hk`):
- `WeakConverges (degCoNPNormGraph φ hk1) (degCoNPNormProfile φ hk1).rank k ↔ ¬ φ.Satisfiable`
  (`weakConverges_degCoNP_iff`, and `weakConverges_degCoNP_k2_iff` at `k = 2` with `Δ ≤ 8`).

The construction converts `φ` via `normDRFormula` and
`Complexity.DegreeRestrictions.exact21Satisfiable_iff` into an exact `(2, 1)`-occurrence CNF
formula, attaches a private `K_{2k-1, 2k-1}` pad pool to each non-pad vertex (reusing
`WeakProfileDegNP.padPool_stage1_lock`), links clause outputs through a 2-vertex-per-gate
bipartite linear AND-chain into a 3-cycle gadget `{c₀, c₁, c₂}`, and connects a chain of private
chorded-`C₄` reset gadgets.

**Complexity note (external facts outside Lean):** Lean has no built-in computational cost model.
coNP-hardness of deciding `WeakConverges` on incomplete-list graphs of maximum degree
`Δ ≤ 3k + 2` for each fixed `k ≥ 2` (or unary `k`) follows by combining `weakConverges_degCoNP_iff`
and `degCoNPNormGraph_degree_le` with two standard facts outside Lean:
(1) UNSAT (`¬ Formula.Satisfiable`) is coNP-complete, and
(2) the explicit construction runs in polynomial time in `|φ|` for each fixed `k ≥ 2` (or unary `k`).

**Scope and caveats:**
- The reduction uses incomplete preference lists and gives no complexity upper bound for
  `WeakConverges`.
- It does not give a sharp degree threshold: `WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul`
  establishes `WeakConverges` unconditionally for all graphs with `Δ < 2k`, leaving
  `2k ≤ Δ ≤ 3k + 1` open for this coNP-hardness direction.
- Unlike the NP-hardness reduction in `Convergence.WeakProfileDegNP`, every constructed instance
  here carries the promise that `WeakConvergesFromEmpty` and `∃ μ, IsKStable` hold unconditionally
  (even for `k ≥ 1`).
-/
namespace Roommates.Convergence.WeakProfileDegCoNP

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDegNP

abbrev DRFormula := Roommates.Complexity.DegreeRestrictions.Formula
abbrev DROcc (ψ : DRFormula) := Roommates.Complexity.DegreeRestrictions.Occ ψ
abbrev DRClauseId (ψ : DRFormula) := Roommates.Complexity.DegreeRestrictions.ClauseId ψ

/-! ## Section 1: Formula Normalization, Exact `(2, 1)` Slot Bijections, and Vertex Type -/

/-- Convert any `Complexity.Formula` to a nonempty `DegreeRestrictions.Formula` preserving
satisfiability (an empty clause list is trivially satisfiable and maps to a single satisfiable
1-variable clause `(x₀ ∨ x₀ ∨ x₀)`). -/
def normDRFormula (φ : Roommates.Complexity.Formula) : DRFormula :=
  if φ.clauses.isEmpty then
    { numVars := 1, clauses := [fun _ => (⟨0, by decide⟩, true)] }
  else
    { numVars := φ.numVars, clauses := φ.clauses }

theorem normDRFormula_clauses_pos (φ : Roommates.Complexity.Formula) :
    0 < (normDRFormula φ).clauses.length := by
  unfold normDRFormula
  cases h : φ.clauses with
  | nil => simp
  | cons c cs => simp

theorem normDRFormula_clauses_le (φ : Roommates.Complexity.Formula) :
    (normDRFormula φ).clauses.length ≤ φ.clauses.length + 1 := by
  unfold normDRFormula
  cases h : φ.clauses with
  | nil => simp
  | cons c cs => simp

theorem normDRFormula_satisfiable_iff (φ : Roommates.Complexity.Formula) :
    (normDRFormula φ).Satisfiable ↔ φ.Satisfiable := by
  cases φ with
  | mk nv cls =>
    cases cls with
    | nil =>
      simp only [normDRFormula, List.isEmpty_nil, ↓reduceIte]
      constructor
      · intro _; exact ⟨fun _ => false, fun c => Fin.elim0 c⟩
      · intro _
        refine ⟨fun _ => true, fun c => ⟨⟨0, by decide⟩, ?_⟩⟩
        have hc : c.val = 0 := by have := c.isLt; dsimp at this; omega
        have hce : c = ⟨0, by decide⟩ := Fin.ext hc
        subst hce; rfl
    | cons hd tl =>
      simp only [normDRFormula, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem normDRFormula_exact21_iff (φ : Roommates.Complexity.Formula) :
    Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable (normDRFormula φ) ↔
      φ.Satisfiable :=
  (Roommates.Complexity.DegreeRestrictions.exact21Satisfiable_iff (normDRFormula φ)).trans
    (normDRFormula_satisfiable_iff φ)

/-- Active clause slots of `ψ`: 3 slots for each original clause `.inl c`, and 2 slots for each
implication 2-clause `.inr y`. -/
abbrev ActiveSlot (ψ : DRFormula) := (Fin ψ.clauses.length × Fin 3) ⊕ (DROcc ψ × Fin 2)

/-- Map an active slot to its `(ClauseId ψ, Fin 3)` pair in `DegreeRestrictions`. -/
def slotToDR {ψ : DRFormula} : ActiveSlot ψ → DRClauseId ψ × Fin 3
  | Sum.inl (c, j) => (Sum.inl c, j)
  | Sum.inr (y, j) => (Sum.inr y, ⟨j.val, by omega⟩)

private theorem slotToDR_inj {ψ : DRFormula} : Function.Injective (@slotToDR ψ) := by
  intro a b h
  rcases a with ⟨c1, j1⟩ | ⟨y1, j1⟩ <;> rcases b with ⟨c2, j2⟩ | ⟨y2, j2⟩ <;>
    simp [slotToDR] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, hj⟩; exact congrArg (Sum.inr ∘ Prod.mk y1) (Fin.ext hj)

/-- Parent clause of an active slot. -/
def slotClause {ψ : DRFormula} (s : ActiveSlot ψ) : DRClauseId ψ := (slotToDR s).1

/-- Slot index in `Fin 3` of an active slot. -/
def slotPos {ψ : DRFormula} (s : ActiveSlot ψ) : Fin 3 := (slotToDR s).2

/-- The `(y, pol)` literal placed at active slot `s`. -/
def slotLit (ψ : DRFormula) : ActiveSlot ψ → DROcc ψ × Bool
  | Sum.inl (c, j) => ((c, j), true)
  | Sum.inr (y, ⟨0, _⟩) => (y, !Roommates.Complexity.DegreeRestrictions.signOf ψ y)
  | Sum.inr (y, ⟨1, _⟩) =>
      (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y,
       Roommates.Complexity.DegreeRestrictions.signOf ψ
         (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y))

private theorem clauseLit_slotToDR (ψ : DRFormula) (s : ActiveSlot ψ) :
    Roommates.Complexity.DegreeRestrictions.clauseLit ψ (slotClause s) (slotPos s) =
      some (slotLit ψ s) := by
  rcases s with ⟨c, j⟩ | ⟨y, j⟩
  · rfl
  · fin_cases j <;> rfl

/-- Unique negative active slot of `y : DROcc ψ` (corresponding to `DR.negSlot ψ y`). -/
def negActSlot (ψ : DRFormula) (y : DROcc ψ) : ActiveSlot ψ :=
  if Roommates.Complexity.DegreeRestrictions.signOf ψ y then
    Sum.inr (y, ⟨0, by decide⟩)
  else
    Sum.inr (Roommates.Complexity.DegreeRestrictions.prevOcc ψ y, ⟨1, by decide⟩)

/-- Positive active slot 0 of `y : DROcc ψ` (in an original 3-clause `.inl`). -/
def posActSlot0 (ψ : DRFormula) (y : DROcc ψ) : ActiveSlot ψ :=
  Sum.inl y

/-- Second positive active slot of `y : DROcc ψ` (in an implication 2-clause `.inr`). -/
def posActSlot1 (ψ : DRFormula) (y : DROcc ψ) : ActiveSlot ψ :=
  if Roommates.Complexity.DegreeRestrictions.signOf ψ y then
    Sum.inr (Roommates.Complexity.DegreeRestrictions.prevOcc ψ y, ⟨1, by decide⟩)
  else
    Sum.inr (y, ⟨0, by decide⟩)

private theorem slotToDR_negActSlot (ψ : DRFormula) (y : DROcc ψ) :
    slotToDR (negActSlot ψ y) = Roommates.Complexity.DegreeRestrictions.negSlot ψ y := by
  unfold negActSlot Roommates.Complexity.DegreeRestrictions.negSlot
  cases h : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp [slotToDR]

private theorem slotToDR_posActSlot0 (ψ : DRFormula) (y : DROcc ψ) :
    slotToDR (posActSlot0 ψ y) = Roommates.Complexity.DegreeRestrictions.posSlot ψ y ⟨0, by decide⟩ := by
  simp [posActSlot0, slotToDR, Roommates.Complexity.DegreeRestrictions.posSlot]

private theorem slotToDR_posActSlot1 (ψ : DRFormula) (y : DROcc ψ) :
    slotToDR (posActSlot1 ψ y) = Roommates.Complexity.DegreeRestrictions.posSlot ψ y ⟨1, by decide⟩ := by
  unfold posActSlot1 Roommates.Complexity.DegreeRestrictions.posSlot
  cases h : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp [slotToDR]

private theorem posActSlot0_ne_posActSlot1 (ψ : DRFormula) (y : DROcc ψ) :
    posActSlot0 ψ y ≠ posActSlot1 ψ y := by
  unfold posActSlot0 posActSlot1
  split_ifs <;> simp

private theorem slotLit_negActSlot (ψ : DRFormula) (y : DROcc ψ) :
    slotLit ψ (negActSlot ψ y) = (y, false) := by
  unfold negActSlot
  cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y with
  | true => simp [slotLit, hs]
  | false =>
    simp [slotLit, Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]

private theorem slotLit_posActSlot0 (ψ : DRFormula) (y : DROcc ψ) :
    slotLit ψ (posActSlot0 ψ y) = (y, true) := rfl

private theorem slotLit_posActSlot1 (ψ : DRFormula) (y : DROcc ψ) :
    slotLit ψ (posActSlot1 ψ y) = (y, true) := by
  unfold posActSlot1
  cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y with
  | true =>
    simp [slotLit, Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]
  | false => simp [slotLit, hs]

private theorem slotLit_eq_false_iff (ψ : DRFormula) (s : ActiveSlot ψ) (y : DROcc ψ) :
    slotLit ψ s = (y, false) ↔ s = negActSlot ψ y := by
  constructor
  · intro h
    apply slotToDR_inj
    rw [slotToDR_negActSlot]
    apply (Roommates.Complexity.DegreeRestrictions.portOfSlot_eq_some_zero_iff ψ _ _ y).mp
    rcases s with ⟨c, j⟩ | ⟨z, j⟩
    · simp [slotLit] at h
    · fin_cases j
      · simp only [slotLit, Prod.mk.injEq] at h
        rcases h with ⟨rfl, hs⟩
        have hst : Roommates.Complexity.DegreeRestrictions.signOf ψ z = true := by
          cases h0 : Roommates.Complexity.DegreeRestrictions.signOf ψ z <;> simp [h0] at hs ⊢
        simp [Roommates.Complexity.DegreeRestrictions.portOfSlot, hst]
      · simp only [slotLit, Prod.mk.injEq] at h
        rcases h with ⟨rfl, hs⟩
        simp [Roommates.Complexity.DegreeRestrictions.portOfSlot, hs]
  · rintro rfl; exact slotLit_negActSlot ψ y

private theorem slotLit_eq_true_iff (ψ : DRFormula) (s : ActiveSlot ψ) (y : DROcc ψ) :
    slotLit ψ s = (y, true) ↔ s = posActSlot0 ψ y ∨ s = posActSlot1 ψ y := by
  constructor
  · intro h
    rcases s with ⟨c, j⟩ | ⟨z, j⟩
    · left
      simp only [slotLit, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; rfl
    · right
      apply slotToDR_inj
      rw [slotToDR_posActSlot1]
      apply (Roommates.Complexity.DegreeRestrictions.portOfSlot_eq_some_two_iff ψ _ _ y).mp
      fin_cases j
      · simp only [slotLit, Prod.mk.injEq] at h
        rcases h with ⟨rfl, hs⟩
        have hsf : Roommates.Complexity.DegreeRestrictions.signOf ψ z = false := by
          cases h0 : Roommates.Complexity.DegreeRestrictions.signOf ψ z <;> simp [h0] at hs ⊢
        simp [Roommates.Complexity.DegreeRestrictions.portOfSlot, hsf]
      · simp only [slotLit, Prod.mk.injEq] at h
        rcases h with ⟨rfl, hs⟩
        simp [Roommates.Complexity.DegreeRestrictions.portOfSlot, hs]
  · rintro (rfl | rfl)
    · exact slotLit_posActSlot0 ψ y
    · exact slotLit_posActSlot1 ψ y

/-- Linear index of `y : DROcc ψ` in `Fin (3 * ψ.clauses.length)`. -/
def occToFin (ψ : DRFormula) (y : DROcc ψ) : Fin (3 * ψ.clauses.length) :=
  ⟨3 * y.1.val + y.2.val, by omega⟩

/-- Inverse of `occToFin`. -/
def finToOcc (ψ : DRFormula) (i : Fin (3 * ψ.clauses.length)) : DROcc ψ :=
  (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)

private theorem finToOcc_occToFin (ψ : DRFormula) (y : DROcc ψ) :
    finToOcc ψ (occToFin ψ y) = y := by
  apply Prod.ext
  · apply Fin.ext; dsimp [finToOcc, occToFin]; omega
  · apply Fin.ext; dsimp [finToOcc, occToFin]; omega

private theorem occToFin_finToOcc (ψ : DRFormula) (i : Fin (3 * ψ.clauses.length)) :
    occToFin ψ (finToOcc ψ i) = i := by
  ext; simp [occToFin, finToOcc]; omega

/-- Number of reset gadgets: `1` cycle-monitoring reset gadget plus `6 * m₀` literal reset gadgets. -/
abbrev nCln (ψ : DRFormula) : ℕ := 1 + 6 * ψ.clauses.length

/-- Reset gadget index `1 + litIdx ∈ Fin (nCln ψ)` assigned to literal `(y, pol)`. -/
def clnOfLit (ψ : DRFormula) (y : DROcc ψ) (pol : Bool) : Fin (nCln ψ) :=
  ⟨1 + 2 * (occToFin ψ y).val + if pol then 1 else 0, by
    have := (occToFin ψ y).isLt; dsimp [nCln]; cases pol <;> simp <;> omega⟩

/-- Literal `(y, pol)` assigned to reset gadget index `j` with `1 ≤ j.val`. -/
def litOfCln (ψ : DRFormula) (j : Fin (nCln ψ)) (hj : 1 ≤ j.val) : DROcc ψ × Bool :=
  let idx := j.val - 1
  (finToOcc ψ ⟨idx / 2, by have := j.isLt; dsimp [nCln] at this; omega⟩, (idx % 2 == 1))

private theorem clnOfLit_pos (ψ : DRFormula) (y : DROcc ψ) (pol : Bool) :
    1 ≤ (clnOfLit ψ y pol).val := by
  dsimp [clnOfLit]; omega

private theorem litOfCln_clnOfLit (ψ : DRFormula) (y : DROcc ψ) (pol : Bool) :
    litOfCln ψ (clnOfLit ψ y pol) (clnOfLit_pos ψ y pol) = (y, pol) := by
  apply Prod.ext
  · dsimp only [litOfCln, clnOfLit]
    have hfin : (⟨(1 + 2 * (occToFin ψ y).val + (if pol then 1 else 0) - 1) / 2, by
        have := (occToFin ψ y).isLt
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega⟩ : Fin (3 * ψ.clauses.length)) =
        occToFin ψ y := by
      apply Fin.ext; dsimp only
      cases pol
      · simp
      · simp; omega
    exact (congrArg (finToOcc ψ) hfin).trans (finToOcc_occToFin ψ y)
  · dsimp only [litOfCln, clnOfLit]
    cases pol <;> simp

private theorem clnOfLit_litOfCln (ψ : DRFormula) (j : Fin (nCln ψ)) (hj : 1 ≤ j.val) :
    clnOfLit ψ (litOfCln ψ j hj).1 (litOfCln ψ j hj).2 = j := by
  ext
  simp only [clnOfLit, litOfCln, occToFin_finToOcc]
  by_cases hmod : (j.val - 1) % 2 = 1
  · simp [hmod]; omega
  · have hmod0 : (j.val - 1) % 2 = 0 := by omega
    simp [hmod0]; omega

/-- Number of exact `(2, 1)` clauses: `4 * ψ.clauses.length`. -/
abbrev numCl (ψ : DRFormula) : ℕ := 4 * ψ.clauses.length

/-- Linear enumeration of `DRClauseId ψ` in `Fin (4 * ψ.clauses.length)`. -/
def clToFin (ψ : DRFormula) : DRClauseId ψ → Fin (numCl ψ)
  | Sum.inl c => ⟨c.val, by dsimp [numCl]; omega⟩
  | Sum.inr y => ⟨ψ.clauses.length + (occToFin ψ y).val, by
      have := (occToFin ψ y).isLt; dsimp [numCl]; omega⟩

/-- Inverse of `clToFin`. -/
def finToCl (ψ : DRFormula) (i : Fin (numCl ψ)) : DRClauseId ψ :=
  if h : i.val < ψ.clauses.length then
    Sum.inl ⟨i.val, h⟩
  else
    Sum.inr (finToOcc ψ ⟨i.val - ψ.clauses.length, by have := i.isLt; dsimp [numCl] at this; omega⟩)

private theorem finToCl_clToFin (ψ : DRFormula) (c : DRClauseId ψ) :
    finToCl ψ (clToFin ψ c) = c := by
  rcases c with c | y
  · simp [finToCl, clToFin, c.isLt]
  · have hge : ¬ (ψ.clauses.length + (occToFin ψ y).val < ψ.clauses.length) := by omega
    simp only [finToCl, clToFin, dif_neg hge]
    have hsub : (⟨ψ.clauses.length + (occToFin ψ y).val - ψ.clauses.length,
        by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hsub, finToOcc_occToFin]

private theorem clToFin_finToCl (ψ : DRFormula) (i : Fin (numCl ψ)) :
    clToFin ψ (finToCl ψ i) = i := by
  unfold finToCl
  split_ifs with h
  · ext; simp [clToFin]
  · ext; simp [clToFin, occToFin_finToOcc]; omega

/-- Number of 2-input AND-chain gates: `4 * ψ.clauses.length - 1`. -/
abbrev numGates (ψ : DRFormula) : ℕ := numCl ψ - 1

/-- Non-pad vertices of the bounded-degree coNP-hardness instance on `ψ`. -/
inductive NonPadCo (ψ : DRFormula) : Type where
  | r (j : Fin (nCln ψ)) (i : Fin 4)
  | c (i : Fin 3)
  | x (y : DROcc ψ)
  | lit (y : DROcc ψ) (pol : Bool)
  | e (cl : DRClauseId ψ)
  | d (cl : DRClauseId ψ)
  | d1 (cl : DRClauseId ψ)
  | d2 (cl : DRClauseId ψ)
  | d3 (cl : DRClauseId ψ)
  | L (s : ActiveSlot ψ)
  | tg (t : Fin (numGates ψ))
  | tout (t : Fin (numGates ψ))
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (NonPadCo ψ)`. -/
def nonPadCoEquiv (ψ : DRFormula) :
    NonPadCo ψ ≃
      (((Fin (nCln ψ) × Fin 4) ⊕ Fin 3) ⊕ (DROcc ψ ⊕ (DROcc ψ × Bool))) ⊕
      (((DRClauseId ψ × Fin 5) ⊕ ActiveSlot ψ) ⊕ (Fin (numGates ψ) × Bool)) where
  toFun
    | .r j i => .inl (.inl (.inl (j, i)))
    | .c i => .inl (.inl (.inr i))
    | .x y => .inl (.inr (.inl y))
    | .lit y pol => .inl (.inr (.inr (y, pol)))
    | .e cl => .inr (.inl (.inl (cl, 0)))
    | .d cl => .inr (.inl (.inl (cl, 1)))
    | .d1 cl => .inr (.inl (.inl (cl, 2)))
    | .d2 cl => .inr (.inl (.inl (cl, 3)))
    | .d3 cl => .inr (.inl (.inl (cl, 4)))
    | .L s => .inr (.inl (.inr s))
    | .tg t => .inr (.inr (t, false))
    | .tout t => .inr (.inr (t, true))
  invFun
    | .inl (.inl (.inl (j, i))) => .r j i
    | .inl (.inl (.inr i)) => .c i
    | .inl (.inr (.inl y)) => .x y
    | .inl (.inr (.inr (y, pol))) => .lit y pol
    | .inr (.inl (.inl (cl, ⟨0, _⟩))) => .e cl
    | .inr (.inl (.inl (cl, ⟨1, _⟩))) => .d cl
    | .inr (.inl (.inl (cl, ⟨2, _⟩))) => .d1 cl
    | .inr (.inl (.inl (cl, ⟨3, _⟩))) => .d2 cl
    | .inr (.inl (.inl (cl, ⟨4, _⟩))) => .d3 cl
    | .inr (.inl (.inr s)) => .L s
    | .inr (.inr (t, false)) => .tg t
    | .inr (.inr (t, true)) => .tout t
  left_inv u := by cases u <;> rfl
  right_inv u := by
    rcases u with (((⟨j, i⟩ | i) | (y | ⟨y, pol⟩)) | ((⟨cl, q⟩ | s) | ⟨t, b⟩))
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases q <;> rfl
    · rfl
    · cases b <;> rfl

instance instFintypeNonPadCo (ψ : DRFormula) : Fintype (NonPadCo ψ) :=
  Fintype.ofEquiv _ (nonPadCoEquiv ψ).symm

theorem card_NonPadCo_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) :
    Fintype.card (NonPadCo ψ) = 70 * ψ.clauses.length + 5 := by
  rw [Fintype.card_congr (nonPadCoEquiv ψ)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nCln, numCl, numGates]
  omega

/-- Full vertex set of the bounded-degree coNP-hardness construction: each non-pad vertex owns a
private `K_{2k-1, 2k-1}` local pad pool (`LocalPad k`). -/
abbrev DegCoNPV (ψ : DRFormula) (k : ℕ) := NonPadCo ψ ⊕ (NonPadCo ψ × LocalPad k)

theorem card_DegCoNPV_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegCoNPV ψ k) = (4 * k - 1) * (70 * ψ.clauses.length + 5) := by
  simp only [DegCoNPV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_NonPadCo_eq ψ hm]
  have h1 : 4 * k - 1 = 1 + (2 * k - 1) * 2 := by omega
  rw [h1]; ring


/-! ## Section 2: Bounded-Degree Preference Lists, Graph, Profile, and Rank Lemmas -/

/-- Embed a non-pad vertex into `DegCoNPV ψ k`. -/
abbrev mkN {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) : DegCoNPV ψ k := Sum.inl u

/-- Embed a local pad vertex owned by `u` into `DegCoNPV ψ k`. -/
abbrev mkP {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) (p : LocalPad k) : DegCoNPV ψ k :=
  Sum.inr (u, p)

/-- Map a block of local pad indices into `u`'s private pad pool. -/
def privCo {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) (ls : List (LocalPad k)) :
    List (DegCoNPV ψ k) :=
  ls.map (mkP u)

private theorem mem_privCo_iff {ψ : DRFormula} {k : ℕ} {u : NonPadCo ψ} {ls : List (LocalPad k)}
    {z : DegCoNPV ψ k} :
    z ∈ privCo u ls ↔ ∃ p ∈ ls, z = mkP u p := by
  simp [privCo, eq_comm]

private theorem length_privCo {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) (ls : List (LocalPad k)) :
    (privCo u ls).length = ls.length := by
  simp [privCo]

/-- Pad indices attached to each non-pad vertex `u` (always a sublist of `p0 ++ p1 ++ p2`). -/
def coPadBlocks {ψ : DRFormula} (k : ℕ) : NonPadCo ψ → List (LocalPad k)
  | .r _ ⟨3, _⟩ => p0Idx k ++ p2Idx k
  | .r _ _ => p0Idx k ++ p1Idx k ++ p2Idx k
  | .c _ => p0Idx k ++ p1Idx k ++ p2Idx k
  | .x _ => p2Idx k
  | .lit _ _ => p0Idx k ++ p2Idx k
  | .e _ => p2Idx k
  | .d _ => p0Idx k ++ p2Idx k
  | .d1 _ => p0Idx k ++ p2Idx k
  | .d2 _ => p0Idx k ++ p2Idx k
  | .d3 _ => p0Idx k ++ p2Idx k
  | .L _ => p0Idx k ++ p2Idx k
  | .tg _ => p0Idx k ++ p2Idx k
  | .tout _ => p2Idx k

private theorem nodup_p0_p1_p2 (k : ℕ) : (p0Idx k ++ p1Idx k ++ p2Idx k).Nodup := by
  have h := nodup_pb_p0_p1_p2 k
  rw [List.append_assoc, List.append_assoc] at h
  have h2 := h.of_append_right
  simpa [List.append_assoc] using h2

private theorem nodup_p0_p2 (k : ℕ) : (p0Idx k ++ p2Idx k).Nodup := by
  have h := nodup_p0_p1_p2 k
  rw [List.append_assoc] at h
  rw [List.nodup_append] at h ⊢
  refine ⟨h.1, (List.nodup_append.mp h.2.1).2.1, fun a ha b hb => ?_⟩
  exact h.2.2 a ha b (List.mem_append_right _ hb)

private theorem nodup_p0 (k : ℕ) : (p0Idx k).Nodup :=
  (List.nodup_append.mp (nodup_p0_p2 k)).1

private theorem nodup_p1 (k : ℕ) : (p1Idx k).Nodup := by
  have h := nodup_p0_p1_p2 k
  rw [List.append_assoc] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).1

private theorem nodup_p2 (k : ℕ) : (p2Idx k).Nodup :=
  (List.nodup_append.mp (nodup_p0_p2 k)).2.1

private theorem disj_p0_p1 (k : ℕ) : List.Disjoint (p0Idx k) (p1Idx k) := by
  have h := nodup_p0_p1_p2 k
  rw [List.nodup_append] at h
  intro a ha hb
  exact (List.nodup_append.mp h.1).2.2 a ha a hb rfl

private theorem disj_p0_p2 (k : ℕ) : List.Disjoint (p0Idx k) (p2Idx k) := fun a ha hb =>
  (List.nodup_append.mp (nodup_p0_p2 k)).2.2 a ha a hb rfl

private theorem disj_p1_p2 (k : ℕ) : List.Disjoint (p1Idx k) (p2Idx k) := by
  have h := nodup_p0_p1_p2 k
  rw [List.append_assoc] at h
  intro a ha hb
  exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.2 a ha a hb rfl

/-- Linear AND-chain output at position `idx ∈ Fin (numCl ψ)`. -/
def chainOut (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (idx : Fin (numCl ψ)) : NonPadCo ψ :=
  if h : idx.val = 0 then
    .e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)
  else
    .tout ⟨idx.val - 1, by dsimp [numGates, numCl]; have := idx.isLt; dsimp [numCl] at this; omega⟩

/-- Root output of the linear AND-chain (`tout` of the last gate). -/
def eRoot (ψ : DRFormula) (hm : 0 < ψ.clauses.length) : NonPadCo ψ :=
  .tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩

/-- Parent gate of clause output `e cl` in the linear AND-chain. -/
def parentE (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (cl : DRClauseId ψ) : NonPadCo ψ :=
  let i := (clToFin ψ cl).val
  if i = 0 then
    .tg ⟨0, by dsimp [numGates, numCl]; omega⟩
  else
    .tg ⟨i - 1, by dsimp [numGates, numCl]; have := (clToFin ψ cl).isLt; dsimp [numCl] at this; omega⟩

/-- Parent vertex of gate output `tout t` (`tg (t+1)` or `c 0` at the root). -/
def parentTout (ψ : DRFormula) (t : Fin (numGates ψ)) : NonPadCo ψ :=
  if h : t.val + 1 < numGates ψ then
    .tg ⟨t.val + 1, h⟩
  else
    .c 0

/-- Clause parent (`d1` for slot 2 of `.inl`, `d3` for slots 0 and 1) of an active slot. -/
def slotPar {ψ : DRFormula} : ActiveSlot ψ → NonPadCo ψ
  | Sum.inl (c, ⟨2, _⟩) => .d1 (Sum.inl c)
  | Sum.inl (c, _) => .d3 (Sum.inl c)
  | Sum.inr (y, _) => .d3 (Sum.inr y)

/-- Non-pad target list of reset gadget head `r j 0`. -/
def r0Targets (ψ : DRFormula) (k : ℕ) (j : Fin (nCln ψ)) : List (DegCoNPV ψ k) :=
  (if hj : 1 ≤ j.val then
    let lp := litOfCln ψ j hj
    [mkN (.lit lp.1 lp.2)]
  else []) ++
  (if hnext : j.val + 1 < nCln ψ then
    [mkN (.r ⟨j.val + 1, hnext⟩ 1)]
  else [])

/-- Non-pad watch list of reset gadget vertex `r j 1`. -/
def r1Watch (ψ : DRFormula) (k : ℕ) (j : Fin (nCln ψ)) : List (DegCoNPV ψ k) :=
  if j.val = 0 then
    [mkN (.c 0), mkN (.c 1), mkN (.c 2)]
  else
    [mkN (.r ⟨j.val - 1, by have := j.isLt; omega⟩ 0)]

/-- Clause-slot neighbors of literal vertex `lit y pol`. -/
def litOccs (ψ : DRFormula) (k : ℕ) (y : DROcc ψ) (pol : Bool) : List (DegCoNPV ψ k) :=
  if pol then
    [mkN (.L (posActSlot0 ψ y)), mkN (.L (posActSlot1 ψ y))]
  else
    [mkN (.L (negActSlot ψ y))]

/-- Top non-pad neighbors of `d1 cl`. -/
def d1Top (ψ : DRFormula) (k : ℕ) : DRClauseId ψ → List (DegCoNPV ψ k)
  | Sum.inl c => [mkN (.L (Sum.inl (c, ⟨2, by decide⟩))), mkN (.d2 (Sum.inl c))]
  | Sum.inr y => [mkN (.d2 (Sum.inr y))]

/-- Top non-pad neighbors of `d3 cl`. -/
def d3Top (ψ : DRFormula) (k : ℕ) : DRClauseId ψ → List (DegCoNPV ψ k)
  | Sum.inl c => [mkN (.L (Sum.inl (c, ⟨0, by decide⟩))), mkN (.L (Sum.inl (c, ⟨1, by decide⟩)))]
  | Sum.inr y => [mkN (.L (Sum.inr (y, ⟨0, by decide⟩))), mkN (.L (Sum.inr (y, ⟨1, by decide⟩)))]

/-- Explicit strict preference list of every vertex in `DegCoNPV ψ k`. -/
def degCoNPPref (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (k : ℕ) (hk : 1 ≤ k) :
    DegCoNPV ψ k → List (DegCoNPV ψ k)
  | Sum.inr (u, p) =>
      (padNeigh k hk p).map (mkP u) ++
      if p ∈ coPadBlocks k u then [mkN u] else []
  | Sum.inl u =>
      match u with
      | .r j ⟨0, _⟩ =>
          [mkN (.r j 1), mkN (.r j 2)] ++ privCo u (p0Idx k) ++
          [mkN (.r j 3)] ++ privCo u (p1Idx k) ++ r0Targets ψ k j ++ privCo u (p2Idx k)
      | .r j ⟨1, _⟩ =>
          [mkN (.r j 2)] ++ privCo u (p0Idx k) ++ r1Watch ψ k j ++
          privCo u (p1Idx k) ++ [mkN (.r j 0)] ++ privCo u (p2Idx k)
      | .r j ⟨2, _⟩ =>
          [mkN (.r j 3)] ++ privCo u (p0Idx k) ++ [mkN (.r j 0)] ++
          privCo u (p1Idx k) ++ [mkN (.r j 1)] ++ privCo u (p2Idx k)
      | .r j ⟨3, _⟩ =>
          [mkN (.r j 0)] ++ privCo u (p0Idx k) ++ [mkN (.r j 2)] ++ privCo u (p2Idx k)
      | .c ⟨0, _⟩ =>
          [mkN (.c 1), mkN (eRoot ψ hm)] ++ privCo u (p0Idx k) ++ [mkN (.c 2)] ++
          privCo u (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++ privCo u (p2Idx k)
      | .c ⟨1, _⟩ =>
          [mkN (.c 2)] ++ privCo u (p0Idx k) ++ [mkN (.c 0)] ++
          privCo u (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++ privCo u (p2Idx k)
      | .c ⟨2, _⟩ =>
          [mkN (.c 0)] ++ privCo u (p0Idx k) ++ [mkN (.c 1)] ++
          privCo u (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++ privCo u (p2Idx k)
      | .x y =>
          [mkN (.lit y true), mkN (.lit y false)] ++ privCo u (p2Idx k)
      | .lit y pol =>
          [mkN (.r (clnOfLit ψ y pol) 0), mkN (.x y)] ++ privCo u (p0Idx k) ++
          litOccs ψ k y pol ++ privCo u (p2Idx k)
      | .e cl =>
          [mkN (parentE ψ hm cl), mkN (.d cl)] ++ privCo u (p2Idx k)
      | .d cl =>
          [mkN (.d1 cl)] ++ privCo u (p0Idx k) ++ [mkN (.e cl)] ++ privCo u (p2Idx k)
      | .d1 cl =>
          d1Top ψ k cl ++ privCo u (p0Idx k) ++ [mkN (.d cl)] ++ privCo u (p2Idx k)
      | .d2 cl =>
          [mkN (.d3 cl)] ++ privCo u (p0Idx k) ++ [mkN (.d1 cl)] ++ privCo u (p2Idx k)
      | .d3 cl =>
          d3Top ψ k cl ++ privCo u (p0Idx k) ++ [mkN (.d2 cl)] ++ privCo u (p2Idx k)
      | .L s =>
          let lp := slotLit ψ s
          [mkN (.lit lp.1 lp.2)] ++ privCo u (p0Idx k) ++ [mkN (slotPar s)] ++ privCo u (p2Idx k)
      | .tg t =>
          [mkN (chainOut ψ hm ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩),
           mkN (.e (finToCl ψ ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩))] ++
          privCo u (p0Idx k) ++ [mkN (.tout t)] ++ privCo u (p2Idx k)
      | .tout t =>
          [mkN (parentTout ψ t), mkN (.tg t)] ++ privCo u (p2Idx k)

theorem degCoNPPref_length_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV ψ k) :
    (degCoNPPref ψ hm k hk v).length ≤ 3 * k + 2 := by
  rcases v with u | ⟨u, p⟩
  · cases u with
    | r j i =>
      fin_cases i
      · simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk, r0Targets]
        split_ifs <;> simp <;> omega
      · simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk, r1Watch]
        split_ifs <;> simp <;> omega
      · simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]
        omega
      · simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p2Idx hk]
        omega
    | c i =>
      fin_cases i <;>
        (simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]; omega)
    | x y =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p2Idx hk]; omega
    | lit y pol =>
      cases pol <;>
        (simp only [degCoNPPref, litOccs, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p2Idx hk, Bool.false_eq_true, ↓reduceIte]; omega)
    | e cl =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p2Idx hk]; omega
    | d cl =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p0Idx hk, length_p2Idx hk]; omega
    | d1 cl =>
      cases cl <;>
        (simp only [degCoNPPref, d1Top, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p2Idx hk]; omega)
    | d2 cl =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p0Idx hk, length_p2Idx hk]; omega
    | d3 cl =>
      cases cl <;>
        (simp only [degCoNPPref, d3Top, List.length_append, List.length_cons, List.length_nil,
          length_privCo, length_p0Idx hk, length_p2Idx hk]; omega)
    | L s =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p0Idx hk, length_p2Idx hk]; omega
    | tg t =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p0Idx hk, length_p2Idx hk]; omega
    | tout t =>
      simp only [degCoNPPref, List.length_append, List.length_cons, List.length_nil,
        length_privCo, length_p2Idx hk]; omega
  · simp only [degCoNPPref, List.length_append, List.length_map, length_padNeigh hk]
    split_ifs <;> simp <;> omega

theorem degCoNPPref_pad_length_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ}
    (hk : 1 ≤ k) (u : NonPadCo ψ) (p : LocalPad k) :
    (degCoNPPref ψ hm k hk (mkP u p)).length ≤ 2 * k := by
  simp only [degCoNPPref, List.length_append, List.length_map, length_padNeigh hk]
  split_ifs
  · simp; omega
  · simp


private theorem mkP_inj {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) :
    Function.Injective (@mkP ψ k u) := by
  intro a b h; exact (Prod.mk.inj (Sum.inr.inj h)).2

private theorem nodup_privCo {ψ : DRFormula} {k : ℕ} (u : NonPadCo ψ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (privCo u ls).Nodup :=
  h.map (mkP_inj u)

private theorem nodup_block1 {ψ : DRFormula} {k : ℕ} {u : NonPadCo ψ}
    {a : List (DegCoNPV ψ k)} (ha : ∀ z ∈ a, ∃ w, z = mkN w) (hna : a.Nodup) :
    (a ++ privCo u (p2Idx k)).Nodup := by
  rw [List.nodup_append]
  refine ⟨hna, nodup_privCo u (nodup_p2 k), fun x hx y hy hxy => ?_⟩
  rcases ha x hx with ⟨w, rfl⟩
  rcases mem_privCo_iff.mp hy with ⟨p, _, rfl⟩
  cases hxy

private theorem nodup_block2 {ψ : DRFormula} {k : ℕ} {u : NonPadCo ψ}
    {a b : List (DegCoNPV ψ k)}
    (ha : ∀ z ∈ a, ∃ w, z = mkN w) (hb : ∀ z ∈ b, ∃ w, z = mkN w)
    (hnab : (a ++ b).Nodup) :
    (a ++ privCo u (p0Idx k) ++ b ++ privCo u (p2Idx k)).Nodup := by
  have hperm : List.Perm (a ++ privCo u (p0Idx k) ++ b ++ privCo u (p2Idx k))
      ((a ++ b) ++ privCo u (p0Idx k ++ p2Idx k)) := by
    simp only [privCo, List.map_append, List.append_assoc]
    apply List.Perm.append_left
    exact List.perm_append_comm_assoc _ _ _
  rw [hperm.nodup_iff, List.nodup_append]
  refine ⟨hnab, nodup_privCo u (nodup_p0_p2 k), fun x hx y hy hxy => ?_⟩
  rcases List.mem_append.mp hx with hxa | hxb
  · rcases ha x hxa with ⟨w, rfl⟩; rcases mem_privCo_iff.mp hy with ⟨p, _, rfl⟩; cases hxy
  · rcases hb x hxb with ⟨w, rfl⟩; rcases mem_privCo_iff.mp hy with ⟨p, _, rfl⟩; cases hxy

private theorem nodup_block3 {ψ : DRFormula} {k : ℕ} {u : NonPadCo ψ}
    {a b c : List (DegCoNPV ψ k)}
    (ha : ∀ z ∈ a, ∃ w, z = mkN w) (hb : ∀ z ∈ b, ∃ w, z = mkN w) (hc : ∀ z ∈ c, ∃ w, z = mkN w)
    (hnabc : (a ++ b ++ c).Nodup) :
    (a ++ privCo u (p0Idx k) ++ b ++ privCo u (p1Idx k) ++ c ++ privCo u (p2Idx k)).Nodup := by
  have hperm : List.Perm
      (a ++ privCo u (p0Idx k) ++ b ++ privCo u (p1Idx k) ++ c ++ privCo u (p2Idx k))
      ((a ++ b ++ c) ++ privCo u (p0Idx k ++ p1Idx k ++ p2Idx k)) := by
    simp only [privCo, List.map_append, List.append_assoc]
    apply List.Perm.append_left
    have h1 : List.Perm ((p0Idx k).map (mkP u) ++ (b ++ ((p1Idx k).map (mkP u) ++ (c ++ (p2Idx k).map (mkP u)))))
        (b ++ ((p0Idx k).map (mkP u) ++ ((p1Idx k).map (mkP u) ++ (c ++ (p2Idx k).map (mkP u))))) :=
      List.perm_append_comm_assoc _ _ _
    refine h1.trans (List.Perm.append_left b ?_)
    have h2 : List.Perm ((p0Idx k).map (mkP u) ++ ((p1Idx k).map (mkP u) ++ (c ++ (p2Idx k).map (mkP u))))
        ((p0Idx k).map (mkP u) ++ (c ++ ((p1Idx k).map (mkP u) ++ (p2Idx k).map (mkP u)))) :=
      List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
    exact h2.trans (List.perm_append_comm_assoc _ _ _)
  rw [hperm.nodup_iff, List.nodup_append]
  refine ⟨hnabc, nodup_privCo u (nodup_p0_p1_p2 k), fun x hx y hy hxy => ?_⟩
  rcases mem_privCo_iff.mp hy with ⟨p, _, rfl⟩
  rcases List.mem_append.mp hx with hxab | hxc
  · rcases List.mem_append.mp hxab with hxa | hxb
    · rcases ha x hxa with ⟨w, rfl⟩; cases hxy
    · rcases hb x hxb with ⟨w, rfl⟩; cases hxy
  · rcases hc x hxc with ⟨w, rfl⟩; cases hxy

theorem degCoNPPref_nodup (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV ψ k) :
    (degCoNPPref ψ hm k hk v).Nodup := by
  rcases v with u | ⟨u, p⟩
  · cases u with
    | r j i =>
      fin_cases i
      · apply nodup_block3
        · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp only [r0Targets, List.mem_append] at hz
          rcases hz with h1 | h2
          · split_ifs at h1 <;> simp at h1; subst h1; exact ⟨_, rfl⟩
          · split_ifs at h2 <;> simp at h2; subst h2; exact ⟨_, rfl⟩
        · simp only [r0Targets, List.cons_append, List.nil_append]
          split_ifs <;> simp [Fin.ext_iff]
      · apply nodup_block3
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp only [r1Watch] at hz
          split_ifs at hz <;> simp at hz
          · rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
          · subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · simp only [r1Watch, List.cons_append, List.nil_append]
          split_ifs with h0
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]; omega
      · apply nodup_block3
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · simp [Fin.ext_iff]
      · apply nodup_block2
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
        · simp [Fin.ext_iff]
    | c i =>
      fin_cases i <;>
        (apply nodup_block3
         · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
         · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
         · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
         · simp [eRoot, Fin.ext_iff])
    | x y =>
      apply nodup_block1
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · simp
    | lit y pol =>
      apply nodup_block2
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · intro z hz; simp only [litOccs] at hz
        cases pol <;> simp at hz
        · subst hz; exact ⟨_, rfl⟩
        · rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · cases pol <;> simp [litOccs, posActSlot0_ne_posActSlot1]
    | e cl =>
      apply nodup_block1
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · unfold parentE; dsimp only; split_ifs <;> simp
    | d cl =>
      apply nodup_block2
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · simp
    | d1 cl =>
      apply nodup_block2
      · intro z hz; cases cl <;> simp [d1Top] at hz
        · rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
        · subst hz; exact ⟨_, rfl⟩
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · cases cl <;> simp [d1Top]
    | d2 cl =>
      apply nodup_block2
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · simp
    | d3 cl =>
      apply nodup_block2
      · intro z hz; cases cl <;> simp [d3Top] at hz <;> (rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩)
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · cases cl <;> simp [d3Top]
    | L s =>
      apply nodup_block2
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · rcases s with ⟨c, a⟩ | ⟨y, a⟩
        · fin_cases a <;> simp [slotPar]
        · simp [slotPar]
    | tg t =>
      apply nodup_block2
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · intro z hz; simp at hz; subst hz; exact ⟨_, rfl⟩
      · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true]
        refine ⟨?_, by simp⟩
        rintro (h | h)
        · unfold chainOut at h
          split_ifs at h with h0
          · have hcl := NonPadCo.e.inj (Sum.inl.inj h)
            have hfi := congrArg (clToFin ψ) hcl
            rw [clToFin_finToCl, clToFin_finToCl] at hfi
            have := congrArg Fin.val hfi; dsimp at this; omega
          · cases h
        · unfold chainOut at h
          split_ifs at h with h0
          · cases h
          · have ht := NonPadCo.tout.inj (Sum.inl.inj h)
            have hv : (⟨(⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩ : Fin (numCl ψ)).val - 1, _⟩ : Fin (numGates ψ)).val = t.val :=
              congrArg Fin.val ht
            change t.val - 1 = t.val at hv
            have ht0 : t.val ≠ 0 := h0
            omega
    | tout t =>
      apply nodup_block1
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩
      · unfold parentTout; split_ifs <;> simp [Fin.ext_iff]
  · simp only [degCoNPPref]
    rw [List.nodup_append]
    refine ⟨(nodup_padNeigh hk p).map (mkP_inj u), by split_ifs <;> simp, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
    split_ifs at hy <;> simp at hy
    subst hy; cases hxy

private theorem mem_degCoNPPref_pad_iff (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadCo ψ) (w : NonPadCo ψ) (p : LocalPad k) :
    mkP w p ∈ degCoNPPref ψ hm k hk (mkN u) ↔ w = u ∧ p ∈ coPadBlocks k u := by
  cases u with
  | r j i =>
    fin_cases i
    · simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff, r0Targets]
      constructor
      · intro h
        rcases h with (((((h | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩) | (h | h)) | ⟨q, hq, hEq⟩
        · cases h
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inl hq)⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inr hq)⟩
        · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
      · rintro ⟨rfl, (hp0 | hp1) | hp2⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp1, rfl⟩))
        · exact Or.inr ⟨p, hp2, rfl⟩
    · simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff, r1Watch]
      constructor
      · intro h
        rcases h with ((((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inl hq)⟩
        · split_ifs at h <;> simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inr hq)⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
      · rintro ⟨rfl, (hp0 | hp1) | hp2⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp1, rfl⟩))
        · exact Or.inr ⟨p, hp2, rfl⟩
    · simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      constructor
      · intro h
        rcases h with ((((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inl hq)⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inr hq)⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
      · rintro ⟨rfl, (hp0 | hp1) | hp2⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp1, rfl⟩))
        · exact Or.inr ⟨p, hp2, rfl⟩
    · simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      constructor
      · intro h
        rcases h with ((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · cases h
        · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
      · rintro ⟨rfl, hp0 | hp2⟩
        · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
        · exact Or.inr ⟨p, hp2, rfl⟩
  | c i =>
    fin_cases i <;>
      (simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
       constructor
       · intro h
         rcases h with ((((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩
         · rcases h with h | h <;> cases h
         · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inl hq)⟩
         · cases h
         · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl (Or.inr hq)⟩
         · cases h
         · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
       · rintro ⟨rfl, (hp0 | hp1) | hp2⟩
         · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))))
         · exact Or.inl (Or.inl (Or.inr ⟨p, hp1, rfl⟩))
         · exact Or.inr ⟨p, hp2, rfl⟩)
  | x y =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro ((h | h) | ⟨q, hq, hEq⟩)
      · cases h
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, hq⟩
    · rintro ⟨rfl, hp2⟩; exact Or.inr ⟨p, hp2, rfl⟩
  | lit y pol =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff, litOccs]
    constructor
    · rintro ((((h | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases h
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases pol <;> simp at h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | e cl =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro ((h | h) | ⟨q, hq, hEq⟩)
      · cases h
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, hq⟩
    · rintro ⟨rfl, hp2⟩; exact Or.inr ⟨p, hp2, rfl⟩
  | d cl =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro (((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | d1 cl =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro (((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases cl <;> simp [d1Top] at h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | d2 cl =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro (((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | d3 cl =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro (((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases cl <;> simp [d3Top] at h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | L s =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro (((h | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | tg t =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro ((((h | h) | ⟨q, hq, hEq⟩) | h) | ⟨q, hq, hEq⟩)
      · cases h
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr hq⟩
    · rintro ⟨rfl, hp0 | hp2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨p, hp0, rfl⟩))
      · exact Or.inr ⟨p, hp2, rfl⟩
  | tout t =>
    simp only [degCoNPPref, coPadBlocks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, mem_privCo_iff]
    constructor
    · rintro ((h | h) | ⟨q, hq, hEq⟩)
      · cases h
      · cases h
      · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩; exact ⟨rfl, hq⟩
    · rintro ⟨rfl, hp2⟩; exact Or.inr ⟨p, hp2, rfl⟩


theorem degCoNPPref_irrefl (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV ψ k) :
    v ∉ degCoNPPref ψ hm k hk v := by
  rcases v with u | ⟨u, p⟩
  · cases u with
    | r j i =>
      fin_cases i
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, r0Targets]
        rintro ((((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp at h
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, r1Watch]
        rintro (((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
        · cases h
        · cases h
        · split_ifs at h <;> simp at h
        · cases h
        · cases h
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff]
        rintro (((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff]
        rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
    | c i =>
      fin_cases i <;>
        (simp only [degCoNPPref, eRoot, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, mem_privCo_iff]
         rintro (((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
         · rcases h with h | h <;> cases h
         · cases h
         · cases h
         · cases h
         · cases h
         · cases h)
    | x y =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro ((h | h) | ⟨_, _, h⟩) <;> cases h
    | lit y pol =>
      simp only [degCoNPPref, litOccs, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      rintro ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · cases h
      · cases h
      · cases h
      · cases pol <;> simp at h
      · cases h
    | e cl =>
      simp only [degCoNPPref, parentE, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      rintro ((h | h) | ⟨_, _, h⟩)
      · split_ifs at h <;> cases h
      · cases h
      · cases h
    | d cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
    | d1 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · cases cl <;> simp [d1Top] at h
      · cases h
      · cases h
      · cases h
    | d2 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> cases h
    | d3 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · cases cl <;> simp [d3Top] at h
      · cases h
      · cases h
      · cases h
    | L s =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privCo_iff]
      rintro (((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · cases h
      · cases h
      · rcases s with ⟨c, a⟩ | ⟨y, a⟩
        · fin_cases a <;> simp [slotPar] at h
        · simp [slotPar] at h
      · cases h
    | tg t =>
      simp only [degCoNPPref, chainOut, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      rintro ((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · split_ifs at h <;> cases h
      · cases h
      · cases h
      · cases h
      · cases h
    | tout t =>
      simp only [degCoNPPref, parentTout, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff]
      rintro ((h | h) | ⟨_, _, h⟩)
      · split_ifs at h <;> cases h
      · cases h
      · cases h
  · simp only [degCoNPPref, List.mem_append, List.mem_map]
    rintro (⟨q, hq, hEq⟩ | h)
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨_, rfl⟩
      exact not_mem_padNeigh_self hk q hq
    · split_ifs at h <;> simp at h

theorem degCoNPPref_symm (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u v : DegCoNPV ψ k} (h : v ∈ degCoNPPref ψ hm k hk u) :
    u ∈ degCoNPPref ψ hm k hk v := by
  rcases u with u | ⟨u, p⟩ <;> rcases v with v | ⟨v, q⟩
  · -- Non-pad to non-pad
    cases u with
    | r j i =>
      fin_cases i
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, r0Targets, Sum.inl.injEq] at h
        rcases h with ((((((rfl | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩) | (h | h)) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
        · split_ifs at h with hj
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
            subst h
            simp only [degCoNPPref, clnOfLit_litOfCln ψ j hj, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · simp at h
        · split_ifs at h with hnext
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
            subst h
            have hne0 : (⟨j.val + 1, hnext⟩ : Fin (nCln ψ)).val ≠ 0 := by dsimp; omega
            have hsub : (⟨(⟨j.val + 1, hnext⟩ : Fin (nCln ψ)).val - 1,
                by dsimp; omega⟩ : Fin (nCln ψ)) = j := Fin.ext (by simp)
            simp only [degCoNPPref, r1Watch, if_neg hne0, hsub, List.mem_append, List.mem_cons]
            exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
          · simp at h
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, r1Watch, Sum.inl.injEq] at h
        rcases h with (((((rfl | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · cases h
        · split_ifs at h with hj0
          · have hj : j = ⟨0, by dsimp [nCln]; omega⟩ := Fin.ext hj0
            rw [hj]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
            rcases h with rfl | rfl | rfl <;> simp [degCoNPPref]
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
            subst h
            have hnext : j.val - 1 + 1 < nCln ψ := by have := j.isLt; omega
            have hfin : (⟨j.val - 1 + 1, hnext⟩ : Fin (nCln ψ)) = j := Fin.ext (by dsimp; omega)
            simp only [degCoNPPref, r0Targets, List.mem_append]
            exact Or.inl (Or.inr (Or.inr (by simp [hnext, hfin])))
        · cases h
        · simp [degCoNPPref]
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, Sum.inl.injEq] at h
        rcases h with (((((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, Sum.inl.injEq] at h
        rcases h with (((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
    | c i =>
      fin_cases i
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, Sum.inl.injEq] at h
        rcases h with ((((((rfl | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · simp only [eRoot, degCoNPPref, parentTout, List.mem_append, List.mem_cons]
          have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
          simp [hnot]
        · cases h
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref, r1Watch]
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, Sum.inl.injEq] at h
        rcases h with (((((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref, r1Watch]
        · cases h
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff, Sum.inl.injEq] at h
        rcases h with (((((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref]
        · cases h
        · simp [degCoNPPref, r1Watch]
        · cases h
    | x y =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with ((rfl | rfl) | ⟨_, _, h⟩)
      · simp [degCoNPPref]
      · simp [degCoNPPref]
      · cases h
    | lit y pol =>
      simp only [degCoNPPref, litOccs, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with ((((rfl | rfl) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
      · simp only [degCoNPPref, r0Targets, List.mem_append]
        exact Or.inl (Or.inr (Or.inl (by simp [clnOfLit_pos ψ y pol, litOfCln_clnOfLit])))
      · cases pol <;> simp [degCoNPPref]
      · cases h
      · cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Sum.inl.injEq] at h
          subst h; simp [degCoNPPref, slotLit_negActSlot]
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
          rcases h with rfl | rfl
          · simp [degCoNPPref, slotLit_posActSlot0]
          · simp [degCoNPPref, slotLit_posActSlot1]
      · cases h
    | e cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with ((rfl | rfl) | ⟨_, _, h⟩)
      · simp only [parentE]
        split_ifs with h0
        · simp only [degCoNPPref, chainOut, ↓reduceDIte, List.mem_append, List.mem_cons]
          have hcl : finToCl ψ ⟨0, by dsimp [numCl]; omega⟩ = cl := by
            rw [← finToCl_clToFin ψ cl]; congr 1; exact Fin.ext h0.symm
          exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [hcl]))))
        · simp only [degCoNPPref, List.mem_append, List.mem_cons]
          have hcl : finToCl ψ ⟨(clToFin ψ cl).val - 1 + 1,
              by dsimp [numCl]; have := (clToFin ψ cl).isLt; dsimp [numCl] at this; omega⟩ = cl := by
            have hf : (⟨(clToFin ψ cl).val - 1 + 1,
                by dsimp [numCl]; have := (clToFin ψ cl).isLt; dsimp [numCl] at this; omega⟩ : Fin (numCl ψ)) =
                clToFin ψ cl := Fin.ext (by dsimp; omega)
            rw [hf, finToCl_clToFin]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by rw [hcl])))))
      · simp [degCoNPPref]
      · cases h
    | d cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with (((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · simp [degCoNPPref]
      · cases h
      · simp [degCoNPPref]
      · cases h
    | d1 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with (((h | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · cases cl
        · simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
          rcases h with rfl | rfl <;> simp [degCoNPPref, slotPar]
        · simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
          subst h; simp [degCoNPPref]
      · cases h
      · simp [degCoNPPref]
      · cases h
    | d2 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with (((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · simp [degCoNPPref]
      · cases h
      · cases cl <;> simp [degCoNPPref, d1Top]
      · cases h
    | d3 cl =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with (((h | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · cases cl with
        | inl c =>
          simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
          rcases h with rfl | rfl <;> simp [degCoNPPref, slotPar]
        | inr y =>
          simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
          rcases h with rfl | rfl <;> simp [degCoNPPref, slotPar]
      · cases h
      · simp [degCoNPPref]
      · cases h
    | L s =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with (((rfl | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · cases hpol : (slotLit ψ s).2
        · have hs : s = negActSlot ψ (slotLit ψ s).1 :=
            (slotLit_eq_false_iff ψ s (slotLit ψ s).1).mp (Prod.ext rfl hpol)
          simp only [degCoNPPref, litOccs, Bool.false_eq_true, ↓reduceIte,
            List.mem_append, List.mem_cons]
          exact Or.inl (Or.inr (Or.inl (congrArg (mkN ∘ NonPadCo.L) hs)))
        · have hs := (slotLit_eq_true_iff ψ s (slotLit ψ s).1).mp (Prod.ext rfl hpol)
          simp only [degCoNPPref, litOccs, ↓reduceIte, List.mem_append, List.mem_cons]
          rcases hs with hs0 | hs1
          · exact Or.inl (Or.inr (Or.inl (congrArg (mkN ∘ NonPadCo.L) hs0)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl (congrArg (mkN ∘ NonPadCo.L) hs1))))
      · cases h
      · rcases s with ⟨c, a⟩ | ⟨y, a⟩
        · fin_cases a <;> simp [slotPar, degCoNPPref, d1Top, d3Top]
        · fin_cases a <;> simp [slotPar, degCoNPPref, d3Top]
      · cases h
    | tg t =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with ((((rfl | rfl) | ⟨_, _, h⟩) | rfl) | ⟨_, _, h⟩)
      · unfold chainOut
        split_ifs with h0
        · simp only [degCoNPPref, parentE, clToFin_finToCl, ↓reduceIte,
            List.mem_append, List.mem_cons]
          have ht : t = ⟨0, by dsimp [numGates, numCl]; omega⟩ := Fin.ext (by dsimp at h0; omega)
          exact Or.inl (Or.inl (congrArg (mkN ∘ NonPadCo.tg) ht))
        · simp only [degCoNPPref, parentTout, List.mem_append, List.mem_cons]
          have h0' : t.val ≠ 0 := h0
          have hlt : t.val - 1 + 1 < numGates ψ := by have := t.isLt; omega
          have ht : (⟨t.val - 1 + 1, hlt⟩ : Fin (numGates ψ)) = t := Fin.ext (by simp; omega)
          exact Or.inl (Or.inl (by rw [dif_pos hlt]; exact congrArg (mkN ∘ NonPadCo.tg) ht.symm))
      · simp only [degCoNPPref, parentE, clToFin_finToCl, List.mem_append, List.mem_cons]
        have hne : t.val + 1 ≠ 0 := by omega
        have ht : (⟨t.val + 1 - 1, by have := t.isLt; omega⟩ : Fin (numGates ψ)) = t :=
          Fin.ext (by simp)
        exact Or.inl (Or.inl (by rw [if_neg hne]; exact congrArg (mkN ∘ NonPadCo.tg) ht.symm))
      · cases h
      · simp [degCoNPPref]
      · cases h
    | tout t =>
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privCo_iff, Sum.inl.injEq] at h
      rcases h with ((rfl | rfl) | ⟨_, _, h⟩)
      · unfold parentTout
        split_ifs with hlt
        · simp only [degCoNPPref, chainOut, List.mem_append, List.mem_cons]
          have hne : t.val + 1 ≠ 0 := by omega
          have ht : (⟨t.val + 1 - 1, by have := t.isLt; omega⟩ : Fin (numGates ψ)) = t :=
            Fin.ext (by simp)
          exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [dif_neg hne]; exact congrArg (mkN ∘ NonPadCo.tout) ht.symm))))
        · simp only [degCoNPPref, eRoot, List.mem_append, List.mem_cons]
          have ht : (⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ : Fin (numGates ψ)) = t :=
            Fin.ext (by dsimp; have := t.isLt; omega)
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (congrArg (mkN ∘ NonPadCo.tout) ht.symm)))))))
      · simp [degCoNPPref]
      · cases h
  · -- Non-pad u to pad (v, q)
    rcases (mem_degCoNPPref_pad_iff ψ hm hk u v q).mp h with ⟨rfl, hq⟩
    simp [degCoNPPref, hq]
  · -- Pad (u, p) to non-pad v
    simp only [degCoNPPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, _, hEq⟩ | h
    · cases hEq
    · split_ifs at h with hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases Sum.inl.inj h with rfl
        exact (mem_degCoNPPref_pad_iff ψ hm hk v v p).mpr ⟨rfl, hp⟩
      · simp at h
  · -- Pad (u, p) to pad (v, q)
    simp only [degCoNPPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, hEq⟩ | h
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      simp only [degCoNPPref, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, padNeigh_symm hk hr, rfl⟩
    · split_ifs at h <;> simp at h

/-- Bounded-degree acceptability graph for the coNP-hardness construction on `ψ`. -/
def degCoNPGraph (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (DegCoNPV ψ k) :=
  Roommates.Complexity.listGraph (degCoNPPref ψ hm k hk)
    (degCoNPPref_irrefl ψ hm hk)
    (fun _ _ => degCoNPPref_symm ψ hm hk)

instance degCoNPGraphDecidable (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (degCoNPGraph ψ hm hk).Adj :=
  Roommates.Complexity.listGraphDecidable (degCoNPPref ψ hm k hk)
    (degCoNPPref_irrefl ψ hm hk)
    (fun _ _ => degCoNPPref_symm ψ hm hk)

/-- Strict preference profile induced by `degCoNPPref`. -/
def degCoNPProfile (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (degCoNPGraph ψ hm hk) :=
  Roommates.Complexity.listProfile (degCoNPPref ψ hm k hk)
    (degCoNPPref_nodup ψ hm hk)
    (degCoNPPref_irrefl ψ hm hk)
    (fun _ _ => degCoNPPref_symm ψ hm hk)

private theorem idxOf_append_cons_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {pre post : List α} {x : α} (hn : (pre ++ x :: post).Nodup) :
    (pre ++ x :: post).idxOf x = pre.length := by
  have hnot : x ∉ pre := by
    intro hmem
    have := (List.nodup_append.mp hn).2.2 x hmem x (by simp) rfl
    exact this
  induction pre with
  | nil => simp
  | cons a as ih =>
    have hax : a ≠ x := fun h => hnot (by simp [h])
    have hbeq : (a == x) = false := beq_false_of_ne hax
    simp only [List.cons_append, List.idxOf_cons, hbeq, cond_false, List.length_cons]
    have hn' : (as ++ x :: post).Nodup := (List.nodup_cons.mp hn).2
    have hnot' : x ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
    rw [ih hn' hnot']

private theorem degCoNPProfile_rank_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (u : DegCoNPV ψ k) :
    (degCoNPProfile ψ hm hk).rank u u = (degCoNPPref ψ hm k hk u).length + 1 := by
  change Roommates.Complexity.listRank (degCoNPPref ψ hm k hk) u u = _
  simp [Roommates.Complexity.listRank]

private theorem degCoNPProfile_rank_of_split (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u v : DegCoNPV ψ k} {pre post : List (DegCoNPV ψ k)}
    (hsplit : degCoNPPref ψ hm k hk u = pre ++ v :: post) :
    (degCoNPProfile ψ hm hk).rank u v = pre.length + 1 := by
  have hmem : v ∈ degCoNPPref ψ hm k hk u := by rw [hsplit]; simp
  have hne : v ≠ u := fun h => degCoNPPref_irrefl ψ hm hk u (h ▸ hmem)
  change Roommates.Complexity.listRank (degCoNPPref ψ hm k hk) u v = pre.length + 1
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem]
  have hn : (pre ++ v :: post).Nodup := by rw [← hsplit]; exact degCoNPPref_nodup ψ hm hk u
  letI : BEq (DegCoNPV ψ k) := instBEqOfDecidableEq
  have hidx := idxOf_append_cons_of_nodup hn
  simp only [hsplit, hidx]

private theorem degCoNPProfile_rank_pos (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u v : DegCoNPV ψ k} (h : v = u ∨ (degCoNPGraph ψ hm hk).Adj u v) :
    1 ≤ (degCoNPProfile ψ hm hk).rank u v := by
  change 1 ≤ Roommates.Complexity.listRank (degCoNPPref ψ hm k hk) u v
  unfold Roommates.Complexity.listRank
  rcases h with rfl | hadj
  · simp
  · have hmem : v ∈ degCoNPPref ψ hm k hk u := hadj
    split_ifs <;> omega

private theorem degCoNPProfile_rank_le_len (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    {u v : DegCoNPV ψ k} (hadj : (degCoNPGraph ψ hm hk).Adj u v) :
    (degCoNPProfile ψ hm hk).rank u v ≤ (degCoNPPref ψ hm k hk u).length := by
  have hmem : v ∈ degCoNPPref ψ hm k hk u := hadj
  have hne : v ≠ u := fun h => degCoNPPref_irrefl ψ hm hk u (h ▸ hmem)
  change Roommates.Complexity.listRank (degCoNPPref ψ hm k hk) u v ≤ _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem]
  letI : BEq (DegCoNPV ψ k) := instBEqOfDecidableEq
  have hlt : List.idxOf v (degCoNPPref ψ hm k hk u) < (degCoNPPref ψ hm k hk u).length :=
    List.idxOf_lt_length_iff.mpr hmem
  omega

/-- If `v` appears in `pre` where `degCoNPPref u = pre ++ privCo u (p2Idx k)`, then
`rank u v + k ≤ rank u u` (so single `u` always gains at least `k` by matching with `v`). -/
private theorem degCoNPProfile_rank_add_k_le_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u : NonPadCo ψ} {v : DegCoNPV ψ k}
    {pre : List (DegCoNPV ψ k)}
    (hsplit : degCoNPPref ψ hm k hk (mkN u) = pre ++ privCo u (p2Idx k))
    (hv : v ∈ pre) :
    (degCoNPProfile ψ hm hk).rank (mkN u) v + k ≤
      (degCoNPProfile ψ hm hk).rank (mkN u) (mkN u) := by
  rcases List.append_of_mem hv with ⟨l1, l2, rfl⟩
  have hsp : degCoNPPref ψ hm k hk (mkN u) = l1 ++ v :: (l2 ++ privCo u (p2Idx k)) := by
    simpa [List.append_assoc] using hsplit
  rw [degCoNPProfile_rank_of_split ψ hm hk hsp, degCoNPProfile_rank_self, hsplit]
  simp only [List.length_append, List.length_cons, length_privCo, length_p2Idx hk]
  omega

/-- Internal pad rank equals `padPos k hk i j + 1`. -/
private theorem degCoNPProfile_rank_pad_int (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadCo ψ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkP u (i, b)) (mkP u (j, !b)) = padPos k hk i j + 1 := by
  have hmem : (j, !b) ∈ padNeigh k hk (i, b) := (mem_padNeigh_iff hk (i, b) (j, !b)).mpr rfl
  have hmem' : mkP u (j, !b) ∈ degCoNPPref ψ hm k hk (mkP u (i, b)) := by
    simp only [degCoNPPref, List.mem_append, List.mem_map]
    exact Or.inl ⟨(j, !b), hmem, rfl⟩
  have hne : mkP u (j, !b) ≠ mkP u (i, b) := fun h => by
    have := congrArg Prod.snd (Prod.mk.inj (Sum.inr.inj h)).2
    cases b <;> simp at this
  change Roommates.Complexity.listRank (degCoNPPref ψ hm k hk) (mkP u (i, b)) (mkP u (j, !b)) = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem']
  letI : BEq (DegCoNPV ψ k) := instBEqOfDecidableEq
  have hidx_pre : List.idxOf (mkP u (j, !b))
      ((padNeigh k hk (i, b)).map (mkP u) ++
        if (i, b) ∈ coPadBlocks k u then [mkN u] else []) =
      List.idxOf (mkP u (j, !b)) ((padNeigh k hk (i, b)).map (mkP u)) :=
    List.idxOf_append_of_mem (List.mem_map.mpr ⟨(j, !b), hmem, rfl⟩)
  have hmap : List.idxOf (mkP u (j, !b)) ((padNeigh k hk (i, b)).map (mkP u)) =
      List.idxOf (j, !b) (padNeigh k hk (i, b)) := by
    have hnd := nodup_padNeigh hk (i, b)
    rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
    rw [hl, List.map_append, List.map_cons]
    have h1 := idxOf_append_cons_of_nodup
      (pre := l1.map (mkP u)) (post := l2.map (mkP u)) (x := mkP u (j, !b))
      (by rw [← List.map_cons, ← List.map_append, ← hl]; exact hnd.map (mkP_inj u))
    have h2 := idxOf_append_cons_of_nodup (pre := l1) (post := l2) (x := (j, !b))
      (by rw [← hl]; exact hnd)
    rw [h1, h2, List.length_map]
  have hp := idxOf_padNeigh hk (i := i) (j := j) (b := b)
  dsimp only [degCoNPPref]
  exact congrArg (· + 1) (hidx_pre.trans (hmap.trans hp))

/-- Self-rank of every local pad vertex is at least `2 * k`. -/
private theorem degCoNPProfile_rank_pad_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadCo ψ) (p : LocalPad k) :
    2 * k ≤ (degCoNPProfile ψ hm hk).rank (mkP u p) (mkP u p) := by
  rw [degCoNPProfile_rank_self]
  simp only [degCoNPPref, List.length_append, List.length_map, length_padNeigh hk]
  split_ifs <;> simp <;> omega

/-- Every non-pad neighbor `x` of a local pad `(u, p)` has rank `2 * k` on `(u, p)`. -/
private theorem degCoNPProfile_rank_pad_ext (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadCo ψ) (p : LocalPad k) (x : DegCoNPV ψ k)
    (hadj : (degCoNPGraph ψ hm hk).Adj (mkP u p) x)
    (hnp : ∀ q : LocalPad k, x ≠ mkP u q) :
    (degCoNPProfile ψ hm hk).rank (mkP u p) x = 2 * k := by
  change x ∈ degCoNPPref ψ hm k hk (mkP u p) at hadj
  simp only [degCoNPPref, List.mem_append, List.mem_map] at hadj
  rcases hadj with ⟨q, _, rfl⟩ | h2
  · exact absurd rfl (hnp q)
  · split_ifs at h2 with hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      subst h2
      have hsp : degCoNPPref ψ hm k hk (mkP u p) =
          (padNeigh k hk p).map (mkP u) ++ mkN u :: [] := by
        simp [degCoNPPref, hp]
      rw [degCoNPProfile_rank_of_split ψ hm hk hsp, List.length_map, length_padNeigh hk]
      omega
    · simp at h2

/-- A pad `(u, p)` is adjacent to another pad `(v, q)` iff `v = u ∧ q.2 = !p.2`. -/
private theorem degCoNPGraph_adj_pad_pad (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u v : NonPadCo ψ) (p q : LocalPad k) :
    (degCoNPGraph ψ hm hk).Adj (mkP u p) (mkP v q) ↔ v = u ∧ q.2 = !p.2 := by
  change mkP v q ∈ degCoNPPref ψ hm k hk (mkP u p) ↔ _
  simp only [degCoNPPref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨r, hr, hEq⟩ | h2)
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, (mem_padNeigh_iff hk p r).mp hr⟩
    · split_ifs at h2 <;> simp at h2
  · rintro ⟨rfl, hopp⟩
    exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mpr hopp, rfl⟩

/-- Every local pad pool locks internally from any acceptable matching via `padPool_stage1_lock`. -/
private theorem degCoNP_lock_one_pad_pool (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadCo ψ) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      (∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ'.val (mkP u p) = mkP u q) ∧
      (∀ p q : LocalPad k,
        ¬ IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ'
            (mkP u p) (mkP u q)) ∧
      (∀ x, (∀ p : LocalPad k, x ≠ mkP u p) → (∀ p : LocalPad k, μ.val x ≠ mkP u p) →
        μ'.val x = μ.val x) ∧
      (∀ x, (∀ p : LocalPad k, x ≠ mkP u p) → ∀ p : LocalPad k, μ'.val x ≠ mkP u p) := by
  exact padPool_stage1_lock hk (mkP u) (mkP_inj u) hacc
    (fun i j b => (degCoNPGraph_adj_pad_pad ψ hm hk u u (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
    (fun i j b => degCoNPProfile_rank_pad_int ψ hm hk u i j b)
    (fun p q h => ((degCoNPGraph_adj_pad_pad ψ hm hk u u p q).mp h).2)
    (fun p => degCoNPProfile_rank_pad_self ψ hm hk u p)
    (fun p x hadj hnp => by rw [degCoNPProfile_rank_pad_ext ψ hm hk u p x hadj hnp])

theorem degCoNPGraph_degree_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV ψ k) :
    ((degCoNPGraph ψ hm hk).neighborFinset v).card ≤ 3 * k + 2 := by
  have hsub : (degCoNPGraph ψ hm hk).neighborFinset v ⊆ (degCoNPPref ψ hm k hk v).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (degCoNPPref_length_le ψ hm hk v))

theorem degCoNPGraph_pad_degree_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ}
    (hk : 1 ≤ k) (u : NonPadCo ψ) (p : LocalPad k) :
    ((degCoNPGraph ψ hm hk).neighborFinset (mkP u p)).card ≤ 2 * k := by
  have hsub : (degCoNPGraph ψ hm hk).neighborFinset (mkP u p) ⊆
      (degCoNPPref ψ hm k hk (mkP u p)).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (degCoNPPref_pad_length_le ψ hm hk u p))


/-! ### Exact Rank Lemmas for Non-Pad Vertices -/

section RankLemmas

variable (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)

/-- Abbreviation for the rank function of `degCoNPProfile ψ hm hk`. -/
private theorem rank_head {u v : DegCoNPV ψ k}
    (h : ∃ post, degCoNPPref ψ hm k hk u = v :: post) : (degCoNPProfile ψ hm hk).rank u v = 1 :=
  let ⟨post, hp⟩ := h; degCoNPProfile_rank_of_split ψ hm hk (pre := []) (post := post) hp

private theorem rank_second {u v : DegCoNPV ψ k}
    (h : ∃ a post, degCoNPPref ψ hm k hk u = a :: v :: post) : (degCoNPProfile ψ hm hk).rank u v = 2 :=
  let ⟨a, post, hp⟩ := h; degCoNPProfile_rank_of_split ψ hm hk (pre := [a]) (post := post) hp

private theorem rk_pad_mate (u : NonPadCo ψ) (i : Fin (2 * k - 1)) (b : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkP u (i, b)) (mkP u (i, !b)) = 1 := by
  rw [degCoNPProfile_rank_pad_int, padPos_self]

private theorem rk_r0_r1 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (mkN (.r j 1)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_r0_r2 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (mkN (.r j 2)) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

private theorem rk_r0_r3 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (mkN (.r j 3)) = k + 2 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 0)) (v := mkN (.r j 3))
    (pre := [mkN (.r j 1), mkN (.r j 2)] ++ privCo (.r j 0) (p0Idx k))
    (post := privCo (.r j 0) (p1Idx k) ++ r0Targets ψ k j ++ privCo (.r j 0) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_r0_lit (y : DROcc ψ) (pol : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r (clnOfLit ψ y pol) 0)) (mkN (.lit y pol)) = 2 * k + 2 := by
  have hj := clnOfLit_pos ψ y pol
  have hlit := litOfCln_clnOfLit ψ y pol
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r (clnOfLit ψ y pol) 0)) (v := mkN (.lit y pol))
    (pre := [mkN (.r (clnOfLit ψ y pol) 1), mkN (.r (clnOfLit ψ y pol) 2)] ++
            privCo (.r (clnOfLit ψ y pol) 0) (p0Idx k) ++
            [mkN (.r (clnOfLit ψ y pol) 3)] ++
            privCo (.r (clnOfLit ψ y pol) 0) (p1Idx k))
    (post := (if hnext : (clnOfLit ψ y pol).val + 1 < nCln ψ then
                [mkN (.r ⟨(clnOfLit ψ y pol).val + 1, hnext⟩ 1)] else []) ++
              privCo (.r (clnOfLit ψ y pol) 0) (p2Idx k))
    (by simp [degCoNPPref, r0Targets, hj, hlit, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_r0_relay_ge (j : Fin (nCln ψ)) (hnext : j.val + 1 < nCln ψ) :
    2 * k + 2 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (mkN (.r ⟨j.val + 1, hnext⟩ 1)) := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 0)) (v := mkN (.r ⟨j.val + 1, hnext⟩ 1))
    (pre := [mkN (.r j 1), mkN (.r j 2)] ++ privCo (.r j 0) (p0Idx k) ++
            [mkN (.r j 3)] ++ privCo (.r j 0) (p1Idx k) ++
            (if hj : 1 ≤ j.val then [mkN (.lit (litOfCln ψ j hj).1 (litOfCln ψ j hj).2)] else []))
    (post := privCo (.r j 0) (p2Idx k))
    (by simp [degCoNPPref, r0Targets, hnext, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]
  split_ifs <;> simp <;> omega

private theorem rk_r1_r2 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 1)) (mkN (.r j 2)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_r1_r0_zero (j : Fin (nCln ψ)) (hj : j.val = 0) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 1)) (mkN (.r j 0)) = 2 * k + 3 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 1)) (v := mkN (.r j 0))
    (pre := [mkN (.r j 2)] ++ privCo (.r j 1) (p0Idx k) ++ r1Watch ψ k j ++
            privCo (.r j 1) (p1Idx k))
    (post := privCo (.r j 1) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [r1Watch, hj, length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_r1_r0_pos (j : Fin (nCln ψ)) (hj : j.val ≠ 0) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 1)) (mkN (.r j 0)) = 2 * k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 1)) (v := mkN (.r j 0))
    (pre := [mkN (.r j 2)] ++ privCo (.r j 1) (p0Idx k) ++ r1Watch ψ k j ++
            privCo (.r j 1) (p1Idx k))
    (post := privCo (.r j 1) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [r1Watch, hj, length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_r1_c_le (i : Fin 3) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) (mkN (.c i)) ≤ k + 3 := by
  fin_cases i
  · have h := degCoNPProfile_rank_of_split ψ hm hk
      (u := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) (v := mkN (.c 0))
      (pre := [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 2)] ++
              privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p0Idx k))
      (post := [mkN (.c 1), mkN (.c 2)] ++ privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p1Idx k) ++
               [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 0)] ++
               privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p2Idx k))
      (by simp [degCoNPPref, r1Watch, List.append_assoc])
    change (degCoNPProfile ψ hm hk).rank _ (mkN (.c 0)) ≤ _
    rw [h]; simp [length_privCo, length_p0Idx hk]; omega
  · have h := degCoNPProfile_rank_of_split ψ hm hk
      (u := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) (v := mkN (.c 1))
      (pre := [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 2)] ++
              privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p0Idx k) ++ [mkN (.c 0)])
      (post := [mkN (.c 2)] ++ privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p1Idx k) ++
               [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 0)] ++
               privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p2Idx k))
      (by simp [degCoNPPref, r1Watch, List.append_assoc])
    change (degCoNPProfile ψ hm hk).rank _ (mkN (.c 1)) ≤ _
    rw [h]; simp [length_privCo, length_p0Idx hk]
  · have h := degCoNPProfile_rank_of_split ψ hm hk
      (u := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) (v := mkN (.c 2))
      (pre := [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 2)] ++
              privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p0Idx k) ++ [mkN (.c 0), mkN (.c 1)])
      (post := privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p1Idx k) ++
               [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 0)] ++
               privCo (.r ⟨0, by dsimp [nCln]; omega⟩ 1) (p2Idx k))
      (by simp [degCoNPPref, r1Watch, List.append_assoc])
    change (degCoNPProfile ψ hm hk).rank _ (mkN (.c 2)) ≤ _
    rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_r1_prev (j : Fin (nCln ψ)) (hj : j.val ≠ 0) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 1)) (mkN (.r ⟨j.val - 1, by have := j.isLt; omega⟩ 0)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 1)) (v := mkN (.r ⟨j.val - 1, by have := j.isLt; omega⟩ 0))
    (pre := [mkN (.r j 2)] ++ privCo (.r j 1) (p0Idx k))
    (post := privCo (.r j 1) (p1Idx k) ++ [mkN (.r j 0)] ++ privCo (.r j 1) (p2Idx k))
    (by simp [degCoNPPref, r1Watch, hj, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_r2_r3 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 2)) (mkN (.r j 3)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_r2_r0 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 2)) (mkN (.r j 0)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 2)) (v := mkN (.r j 0))
    (pre := [mkN (.r j 3)] ++ privCo (.r j 2) (p0Idx k))
    (post := privCo (.r j 2) (p1Idx k) ++ [mkN (.r j 1)] ++ privCo (.r j 2) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_r2_r1 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 2)) (mkN (.r j 1)) = 2 * k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 2)) (v := mkN (.r j 1))
    (pre := [mkN (.r j 3)] ++ privCo (.r j 2) (p0Idx k) ++ [mkN (.r j 0)] ++
            privCo (.r j 2) (p1Idx k))
    (post := privCo (.r j 2) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_r3_r0 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (mkN (.r j 0)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_r3_r2 (j : Fin (nCln ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (mkN (.r j 2)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.r j 3)) (v := mkN (.r j 2))
    (pre := [mkN (.r j 0)] ++ privCo (.r j 3) (p0Idx k))
    (post := privCo (.r j 3) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_c0_c1 : (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (.c 1)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_c0_eRoot : (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (eRoot ψ hm)) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

private theorem rk_c0_c2 : (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (.c 2)) = k + 2 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 0)) (v := mkN (.c 2))
    (pre := [mkN (.c 1), mkN (eRoot ψ hm)] ++ privCo (.c 0) (p0Idx k))
    (post := privCo (.c 0) (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++
             privCo (.c 0) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_c0_r1 :
    (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) = 2 * k + 2 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 0)) (v := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1))
    (pre := [mkN (.c 1), mkN (eRoot ψ hm)] ++ privCo (.c 0) (p0Idx k) ++ [mkN (.c 2)] ++
            privCo (.c 0) (p1Idx k))
    (post := privCo (.c 0) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_c1_c2 : (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (mkN (.c 2)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_c1_c0 : (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (mkN (.c 0)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 1)) (v := mkN (.c 0))
    (pre := [mkN (.c 2)] ++ privCo (.c 1) (p0Idx k))
    (post := privCo (.c 1) (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++
             privCo (.c 1) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_c1_r1 :
    (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) = 2 * k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 1)) (v := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1))
    (pre := [mkN (.c 2)] ++ privCo (.c 1) (p0Idx k) ++ [mkN (.c 0)] ++ privCo (.c 1) (p1Idx k))
    (post := privCo (.c 1) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_c2_c0 : (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.c 0)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_c2_c1 : (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.c 1)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 2)) (v := mkN (.c 1))
    (pre := [mkN (.c 0)] ++ privCo (.c 2) (p0Idx k))
    (post := privCo (.c 2) (p1Idx k) ++ [mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)] ++
             privCo (.c 2) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_c2_r1 :
    (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1)) = 2 * k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.c 2)) (v := mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1))
    (pre := [mkN (.c 0)] ++ privCo (.c 2) (p0Idx k) ++ [mkN (.c 1)] ++ privCo (.c 2) (p1Idx k))
    (post := privCo (.c 2) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk, length_p1Idx hk]; omega

private theorem rk_x_lit_le (y : DROcc ψ) (pol : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkN (.x y)) (mkN (.lit y pol)) ≤ 2 := by
  cases pol
  · rw [rank_second ψ hm hk ⟨_, _, rfl⟩]
  · rw [rank_head ψ hm hk ⟨_, rfl⟩]; omega

private theorem rk_lit_r0 (y : DROcc ψ) (pol : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkN (.lit y pol)) (mkN (.r (clnOfLit ψ y pol) 0)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_lit_x (y : DROcc ψ) (pol : Bool) :
    (degCoNPProfile ψ hm hk).rank (mkN (.lit y pol)) (mkN (.x y)) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

private theorem rk_lit_L_ge (y : DROcc ψ) (pol : Bool) (s : ActiveSlot ψ)
    (hs : mkN (.L s) ∈ litOccs ψ k y pol) :
    k + 2 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.lit y pol)) (mkN (.L s)) := by
  rcases List.append_of_mem hs with ⟨l1, l2, hl⟩
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.lit y pol)) (v := mkN (.L s))
    (pre := [mkN (.r (clnOfLit ψ y pol) 0), mkN (.x y)] ++ privCo (.lit y pol) (p0Idx k) ++ l1)
    (post := l2 ++ privCo (.lit y pol) (p2Idx k))
    (by simp [degCoNPPref, hl, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_e_par (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.e cl)) (mkN (parentE ψ hm cl)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_e_d (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.e cl)) (mkN (.d cl)) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

private theorem rk_d_d1 (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d cl)) (mkN (.d1 cl)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_d_e (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d cl)) (mkN (.e cl)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.d cl)) (v := mkN (.e cl))
    (pre := [mkN (.d1 cl)] ++ privCo (.d cl) (p0Idx k))
    (post := privCo (.d cl) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_d1_top_le (cl : DRClauseId ψ) (w : DegCoNPV ψ k) (hw : w ∈ d1Top ψ k cl) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d1 cl)) w ≤ 2 := by
  cases cl with
  | inl c =>
    simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [rank_head ψ hm hk ⟨_, rfl⟩]; omega
    · rw [rank_second ψ hm hk ⟨_, _, rfl⟩]
  | inr y =>
    simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    rw [rank_head ψ hm hk ⟨_, rfl⟩]; omega

private theorem rk_d1_d_ge (cl : DRClauseId ψ) :
    k + 1 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.d1 cl)) (mkN (.d cl)) := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.d1 cl)) (v := mkN (.d cl))
    (pre := d1Top ψ k cl ++ privCo (.d1 cl) (p0Idx k))
    (post := privCo (.d1 cl) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; cases cl <;> simp [d1Top, length_privCo, length_p0Idx hk] <;> omega

private theorem rk_d2_d3 (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d2 cl)) (mkN (.d3 cl)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_d2_d1 (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d2 cl)) (mkN (.d1 cl)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.d2 cl)) (v := mkN (.d1 cl))
    (pre := [mkN (.d3 cl)] ++ privCo (.d2 cl) (p0Idx k))
    (post := privCo (.d2 cl) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_d3_top_le (cl : DRClauseId ψ) (w : DegCoNPV ψ k) (hw : w ∈ d3Top ψ k cl) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d3 cl)) w ≤ 2 := by
  cases cl with
  | inl c =>
    simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [rank_head ψ hm hk ⟨_, rfl⟩]; omega
    · rw [rank_second ψ hm hk ⟨_, _, rfl⟩]
  | inr y =>
    simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [rank_head ψ hm hk ⟨_, rfl⟩]; omega
    · rw [rank_second ψ hm hk ⟨_, _, rfl⟩]

private theorem rk_d3_d2 (cl : DRClauseId ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.d3 cl)) (mkN (.d2 cl)) = k + 2 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.d3 cl)) (v := mkN (.d2 cl))
    (pre := d3Top ψ k cl ++ privCo (.d3 cl) (p0Idx k))
    (post := privCo (.d3 cl) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; cases cl <;> simp [d3Top, length_privCo, length_p0Idx hk] <;> omega

private theorem rk_L_lit (s : ActiveSlot ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.L s)) (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_L_par (s : ActiveSlot ψ) :
    (degCoNPProfile ψ hm hk).rank (mkN (.L s)) (mkN (slotPar s)) = k + 1 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.L s)) (v := mkN (slotPar s))
    (pre := [mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)] ++ privCo (.L s) (p0Idx k))
    (post := privCo (.L s) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_tg_lo (t : Fin (numGates ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.tg t))
      (mkN (chainOut ψ hm ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_tg_ro (t : Fin (numGates ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.tg t))
      (mkN (.e (finToCl ψ ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩))) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

private theorem rk_tg_tout (t : Fin (numGates ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.tg t)) (mkN (.tout t)) = k + 2 := by
  have h := degCoNPProfile_rank_of_split ψ hm hk
    (u := mkN (.tg t)) (v := mkN (.tout t))
    (pre := [mkN (chainOut ψ hm ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩),
             mkN (.e (finToCl ψ ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩))] ++
            privCo (.tg t) (p0Idx k))
    (post := privCo (.tg t) (p2Idx k))
    (by simp [degCoNPPref, List.append_assoc])
  rw [h]; simp [length_privCo, length_p0Idx hk]; omega

private theorem rk_tout_par (t : Fin (numGates ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.tout t)) (mkN (parentTout ψ t)) = 1 :=
  rank_head ψ hm hk ⟨_, rfl⟩

private theorem rk_tout_tg (t : Fin (numGates ψ)) :
    (degCoNPProfile ψ hm hk).rank (mkN (.tout t)) (mkN (.tg t)) = 2 :=
  rank_second ψ hm hk ⟨_, _, rfl⟩

end RankLemmas


/-! ## Section 3: Satisfiable-Formula Invariant and Non-Convergence (`k ≥ 2`) -/

section SatTrap

variable {ψ : DRFormula} {hm : 0 < ψ.clauses.length} {k : ℕ}

/-- Witnessing active slot for each clause under an `Exact21Satisfiable` assignment `β`. -/
def IsSlotWitness (ψ : DRFormula) (β : DROcc ψ → Bool) (wit : DRClauseId ψ → ActiveSlot ψ) : Prop :=
  ∀ cl : DRClauseId ψ,
    slotClause (wit cl) = cl ∧ β (slotLit ψ (wit cl)).1 = (slotLit ψ (wit cl)).2

private theorem exists_slotWitness_of_exact21 (h : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    ∃ (β : DROcc ψ → Bool) (wit : DRClauseId ψ → ActiveSlot ψ), IsSlotWitness ψ β wit := by
  classical
  rcases h with ⟨β, hβ⟩
  have hex : ∀ cl : DRClauseId ψ,
      ∃ s : ActiveSlot ψ, slotClause s = cl ∧ β (slotLit ψ s).1 = (slotLit ψ s).2 := by
    intro cl
    rcases hβ cl with ⟨j, y, pol, hcl, hval⟩
    cases cl with
    | inl c =>
      refine ⟨Sum.inl (c, j), rfl, ?_⟩
      simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hcl
      rcases hcl with ⟨rfl, rfl⟩; exact hval
    | inr z =>
      fin_cases j
      · refine ⟨Sum.inr (z, ⟨0, by decide⟩), rfl, ?_⟩
        simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
          Prod.mk.injEq] at hcl
        rcases hcl with ⟨rfl, rfl⟩; exact hval
      · refine ⟨Sum.inr (z, ⟨1, by decide⟩), rfl, ?_⟩
        simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
          Prod.mk.injEq] at hcl
        rcases hcl with ⟨rfl, rfl⟩; exact hval
      · simp [Roommates.Complexity.DegreeRestrictions.clauseLit] at hcl
  exact ⟨β, fun cl => Classical.choose (hex cl), fun cl => Classical.choose_spec (hex cl)⟩

/-- Invariant matching structure maintained from a satisfying assignment `(β, wit)`:
every pad pool is mate-paired, every variable picks its `β`-literal, every clause locks `e ↔ d`
plus its witnessing path through `d1`/`d2`/`d3`/`L`, and every AND-chain gate locks `tg ↔ tout`. -/
def TrapInv (ψ : DRFormula) (k : ℕ) (β : DROcc ψ → Bool) (wit : DRClauseId ψ → ActiveSlot ψ)
    (μ : Matching (DegCoNPV ψ k)) : Prop :=
  (∀ (u : NonPadCo ψ) (i : Fin (2 * k - 1)) (b : Bool), μ.val (mkP u (i, b)) = mkP u (i, !b)) ∧
  (∀ y : DROcc ψ, μ.val (mkN (.x y)) = mkN (.lit y (β y))) ∧
  (∀ cl : DRClauseId ψ, μ.val (mkN (.e cl)) = mkN (.d cl)) ∧
  (∀ cl : DRClauseId ψ,
    (slotPos (wit cl) = 2 → μ.val (mkN (.d1 cl)) = mkN (.L (wit cl))) ∧
    (slotPos (wit cl) ≠ 2 →
      μ.val (mkN (.d1 cl)) = mkN (.d2 cl) ∧ μ.val (mkN (.d3 cl)) = mkN (.L (wit cl)))) ∧
  (∀ t : Fin (numGates ψ), μ.val (mkN (.tg t)) = mkN (.tout t))

private theorem slotPar_of_wit {β : DROcc ψ → Bool} {wit : DRClauseId ψ → ActiveSlot ψ}
    (hwit : IsSlotWitness ψ β wit) (cl : DRClauseId ψ) :
    (slotPos (wit cl) = 2 → slotPar (wit cl) = .d1 cl) ∧
    (slotPos (wit cl) ≠ 2 → slotPar (wit cl) = .d3 cl) := by
  have hcl := (hwit cl).1
  cases hs : wit cl with
  | inl p =>
    rcases p with ⟨c, a⟩
    have hc : cl = Sum.inl c := by simpa [hs, slotClause, slotToDR] using hcl.symm
    subst hc
    fin_cases a <;> simp [slotPos, slotToDR, slotPar]
  | inr p =>
    rcases p with ⟨z, a⟩
    have hz : cl = Sum.inr z := by simpa [hs, slotClause, slotToDR] using hcl.symm
    subst hz
    fin_cases a <;> simp [slotPos, slotToDR, slotPar]

/-- Constructive acceptable start matching satisfying `TrapInv`. -/
def trapStartFun (ψ : DRFormula) (k : ℕ) (β : DROcc ψ → Bool) (wit : DRClauseId ψ → ActiveSlot ψ) :
    DegCoNPV ψ k → DegCoNPV ψ k
  | Sum.inr (u, (i, b)) => mkP u (i, !b)
  | Sum.inl (.x y) => mkN (.lit y (β y))
  | Sum.inl (.lit y pol) => if β y = pol then mkN (.x y) else mkN (.lit y pol)
  | Sum.inl (.e cl) => mkN (.d cl)
  | Sum.inl (.d cl) => mkN (.e cl)
  | Sum.inl (.d1 cl) =>
      if slotPos (wit cl) = 2 then mkN (.L (wit cl)) else mkN (.d2 cl)
  | Sum.inl (.d2 cl) =>
      if slotPos (wit cl) = 2 then mkN (.d2 cl) else mkN (.d1 cl)
  | Sum.inl (.d3 cl) =>
      if slotPos (wit cl) = 2 then mkN (.d3 cl) else mkN (.L (wit cl))
  | Sum.inl (.L s) =>
      let cl := slotClause s
      if s = wit cl then mkN (slotPar s) else mkN (.L s)
  | Sum.inl (.tg t) => mkN (.tout t)
  | Sum.inl (.tout t) => mkN (.tg t)
  | Sum.inl u => mkN u

private theorem trapStartFun_invol (ψ : DRFormula) (k : ℕ) {β : DROcc ψ → Bool}
    {wit : DRClauseId ψ → ActiveSlot ψ} (hwit : IsSlotWitness ψ β wit) :
    Function.Involutive (trapStartFun ψ k β wit) := by
  intro v
  rcases v with u | ⟨u, i, b⟩
  · cases u with
    | r j i => rfl
    | c i => rfl
    | x y => simp [trapStartFun]
    | lit y pol =>
      simp only [trapStartFun]
      split_ifs with h
      · subst h; rfl
      · simp [h]
    | e cl => rfl
    | d cl => rfl
    | d1 cl =>
      simp only [trapStartFun]
      split_ifs with h2
      · simp only [(hwit cl).1, ↓reduceIte, (slotPar_of_wit hwit cl).1 h2]
      · simp [h2]
    | d2 cl =>
      simp only [trapStartFun]
      split_ifs with h2
      · simp [h2]
      · simp [h2]
    | d3 cl =>
      simp only [trapStartFun]
      split_ifs with h2
      · simp [h2]
      · simp only [(hwit cl).1, ↓reduceIte, (slotPar_of_wit hwit cl).2 h2]
    | L s =>
      simp only [trapStartFun]
      split_ifs with hs
      · have hpar := slotPar_of_wit hwit (slotClause s)
        by_cases h2 : slotPos (wit (slotClause s)) = 2
        · rw [hs, hpar.1 h2]; simp [h2]
        · rw [hs, hpar.2 h2]; simp [h2]
      · simp [hs]
    | tg t => rfl
    | tout t => rfl
  · simp [trapStartFun]

private theorem exists_trap_start (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) {β : DROcc ψ → Bool}
    {wit : DRClauseId ψ → ActiveSlot ψ} (hwit : IsSlotWitness ψ β wit) :
    ∃ μ : Matching (DegCoNPV ψ k),
      IsAcceptable (degCoNPGraph ψ hm hk) μ ∧ TrapInv ψ k β wit μ := by
  let μ : Matching (DegCoNPV ψ k) :=
    ⟨(trapStartFun_invol ψ k hwit).toPerm (trapStartFun ψ k β wit),
      fun v => trapStartFun_invol ψ k hwit v⟩
  have hval : ∀ v, μ.val v = trapStartFun ψ k β wit v := fun _ => rfl
  refine ⟨μ, ?_, ?_⟩
  · intro v
    rw [hval]
    rcases v with u | ⟨u, i, b⟩
    · cases u with
      | r j i => exact Or.inl rfl
      | c i => exact Or.inl rfl
      | x y =>
        right; change mkN (.lit y (β y)) ∈ degCoNPPref ψ hm k hk (mkN (.x y))
        cases β y <;> simp [degCoNPPref]
      | lit y pol =>
        dsimp only [trapStartFun]
        split_ifs with h
        · right; change mkN (.x y) ∈ degCoNPPref ψ hm k hk (mkN (.lit y pol))
          simp [degCoNPPref]
        · exact Or.inl rfl
      | e cl =>
        right; change mkN (.d cl) ∈ degCoNPPref ψ hm k hk (mkN (.e cl))
        simp [degCoNPPref]
      | d cl =>
        right; change mkN (.e cl) ∈ degCoNPPref ψ hm k hk (mkN (.d cl))
        simp [degCoNPPref]
      | d1 cl =>
        dsimp only [trapStartFun]
        split_ifs with h2
        · right
          have hpar := (slotPar_of_wit hwit cl).1 h2
          exact (degCoNPGraph ψ hm hk).symm (by
            change mkN (.d1 cl) ∈ degCoNPPref ψ hm k hk (mkN (.L (wit cl)))
            rw [← hpar]; simp [degCoNPPref])
        · right; change mkN (.d2 cl) ∈ degCoNPPref ψ hm k hk (mkN (.d1 cl))
          cases cl <;> simp [degCoNPPref, d1Top]
      | d2 cl =>
        dsimp only [trapStartFun]
        split_ifs with h2
        · exact Or.inl rfl
        · right; change mkN (.d1 cl) ∈ degCoNPPref ψ hm k hk (mkN (.d2 cl))
          simp [degCoNPPref]
      | d3 cl =>
        dsimp only [trapStartFun]
        split_ifs with h2
        · exact Or.inl rfl
        · right
          have hpar := (slotPar_of_wit hwit cl).2 h2
          exact (degCoNPGraph ψ hm hk).symm (by
            change mkN (.d3 cl) ∈ degCoNPPref ψ hm k hk (mkN (.L (wit cl)))
            rw [← hpar]; simp [degCoNPPref])
      | L s =>
        dsimp only [trapStartFun]
        split_ifs with hs
        · right; change mkN (slotPar s) ∈ degCoNPPref ψ hm k hk (mkN (.L s))
          simp [degCoNPPref]
        · exact Or.inl rfl
      | tg t =>
        right; change mkN (.tout t) ∈ degCoNPPref ψ hm k hk (mkN (.tg t))
        simp [degCoNPPref]
      | tout t =>
        right; change mkN (.tg t) ∈ degCoNPPref ψ hm k hk (mkN (.tout t))
        simp [degCoNPPref]
    · right
      exact (degCoNPGraph_adj_pad_pad ψ hm hk u u (i, b) (i, !b)).mpr ⟨rfl, rfl⟩
  · refine ⟨fun u i b => rfl, fun y => rfl, fun cl => rfl, fun cl => ⟨?_, ?_⟩, fun t => rfl⟩
    · intro h2; rw [hval]; simp [trapStartFun, h2]
    · intro h2; rw [hval, hval]; simp [trapStartFun, h2]

/-- No `k`-stable matching can satisfy `TrapInv`: the 3-cycle `{c 0, c 1, c 2}` always contains
a `k`-blocking pair once `eRoot` and all pads are locked. -/
private theorem not_isKStable_of_trapInv (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {β : DROcc ψ → Bool} {wit : DRClauseId ψ → ActiveSlot ψ}
    {μ : Matching (DegCoNPV ψ k)} (htrap : TrapInv ψ k β wit μ) :
    ¬ IsKStable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ := by
  intro hst
  have hacc := hst.1
  have hpad_ne : ∀ (u : NonPadCo ψ) (w : NonPadCo ψ) (p : LocalPad k), μ.val (mkN u) ≠ mkP w p := by
    intro u w ⟨i, b⟩ h
    have := congrArg μ.val h
    rw [μ.property, htrap.1 w i b] at this
    cases this
  have heRoot_ne_c0 : μ.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) := by
    intro h
    have := congrArg μ.val h
    rw [μ.property] at this
    have htg : μ.val (mkN (eRoot ψ hm)) = mkN (.tg ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩) := by
      have h1 := htrap.2.2.2.2 ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩
      have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
    rw [htg] at this; cases this
  have hc_cases : ∀ i : Fin 3,
      μ.val (mkN (.c i)) = mkN (.c i) ∨
      μ.val (mkN (.c i)) = mkN (.r ⟨0, by dsimp [nCln]; omega⟩ 1) ∨
      ∃ j : Fin 3, j ≠ i ∧ μ.val (mkN (.c i)) = mkN (.c j) := by
    intro i
    rcases hacc (mkN (.c i)) with hs | ha
    · exact Or.inl hs
    · change μ.val (mkN (.c i)) ∈ degCoNPPref ψ hm k hk (mkN (.c i)) at ha
      fin_cases i
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff] at ha
        rcases ha with ((((((h | h) | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩)
        · exact Or.inr (Or.inr ⟨1, by decide, h⟩)
        · exact absurd h heRoot_ne_c0
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inr ⟨2, by decide, h⟩)
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inl h)
        · exact absurd hp (hpad_ne _ _ p)
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff] at ha
        rcases ha with (((((h | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩)
        · exact Or.inr (Or.inr ⟨2, by decide, h⟩)
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inr ⟨0, by decide, h⟩)
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inl h)
        · exact absurd hp (hpad_ne _ _ p)
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privCo_iff] at ha
        rcases ha with (((((h | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩) | h) | ⟨p, _, hp⟩)
        · exact Or.inr (Or.inr ⟨0, by decide, h⟩)
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inr ⟨1, by decide, h⟩)
        · exact absurd hp (hpad_ne _ _ p)
        · exact Or.inr (Or.inl h)
        · exact absurd hp (hpad_ne _ _ p)
  have hc0_self : 2 * k + 2 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (.c 0)) := by
    rw [degCoNPProfile_rank_self]
    simp [degCoNPPref, length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]; omega
  have hc1_self : 2 * k + 1 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (mkN (.c 1)) := by
    rw [degCoNPProfile_rank_self]
    simp [degCoNPPref, length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]; omega
  have hc2_self : 2 * k + 1 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.c 2)) := by
    rw [degCoNPProfile_rank_self]
    simp [degCoNPPref, length_privCo, length_p0Idx hk, length_p1Idx hk, length_p2Idx hk]; omega
  have h01_adj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 0)) (mkN (.c 1)) := by
    change mkN (.c 1) ∈ degCoNPPref ψ hm k hk (mkN (.c 0)); simp [degCoNPPref]
  have h12_adj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 1)) (mkN (.c 2)) := by
    change mkN (.c 2) ∈ degCoNPPref ψ hm k hk (mkN (.c 1)); simp [degCoNPPref]
  have h20_adj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 2)) (mkN (.c 0)) := by
    change mkN (.c 0) ∈ degCoNPPref ψ hm k hk (mkN (.c 2)); simp [degCoNPPref]
  have hbad_c0 : μ.val (mkN (.c 0)) ≠ mkN (.c 1) → μ.val (mkN (.c 0)) ≠ mkN (.c 2) →
      2 * k + 2 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (μ.val (mkN (.c 0))) := by
    intro hne1 hne2
    rcases hc_cases 0 with hs | hr | ⟨j, hj, hcj⟩
    · rw [hs]; exact hc0_self
    · rw [hr, rk_c0_r1]
    · fin_cases j
      · exact absurd rfl hj
      · exact absurd hcj hne1
      · exact absurd hcj hne2
  have hbad_c1 : μ.val (mkN (.c 1)) ≠ mkN (.c 2) → μ.val (mkN (.c 1)) ≠ mkN (.c 0) →
      2 * k + 1 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (μ.val (mkN (.c 1))) := by
    intro hne2 hne0
    rcases hc_cases 1 with hs | hr | ⟨j, hj, hcj⟩
    · rw [hs]; exact hc1_self
    · rw [hr, rk_c1_r1]
    · fin_cases j
      · exact absurd hcj hne0
      · exact absurd rfl hj
      · exact absurd hcj hne2
  have hbad_c2 : μ.val (mkN (.c 2)) ≠ mkN (.c 0) → μ.val (mkN (.c 2)) ≠ mkN (.c 1) →
      2 * k + 1 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (μ.val (mkN (.c 2))) := by
    intro hne0 hne1
    rcases hc_cases 2 with hs | hr | ⟨j, hj, hcj⟩
    · rw [hs]; exact hc2_self
    · rw [hr, rk_c2_r1]
    · fin_cases j
      · exact absurd hcj hne0
      · exact absurd hcj hne1
      · exact absurd rfl hj
  -- Case split on whether c0 ↔ c1, c1 ↔ c2, c2 ↔ c0, or none of the three edges is present.
  by_cases h01 : μ.val (mkN (.c 0)) = mkN (.c 1)
  · have h10 : μ.val (mkN (.c 1)) = mkN (.c 0) := by
      have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
    have h2ne0 : μ.val (mkN (.c 2)) ≠ mkN (.c 0) := fun h => by
      have := congrArg μ.val h; rw [μ.property, h01] at this; cases this
    have h2ne1 : μ.val (mkN (.c 2)) ≠ mkN (.c 1) := fun h => by
      have := congrArg μ.val h; rw [μ.property, h10] at this; cases this
    have h2r := hbad_c2 h2ne0 h2ne1
    exact hst.2 (mkN (.c 1)) (mkN (.c 2)) ⟨h12_adj, by rw [h10]; simp,
      by rw [h10, rk_c1_c2, rk_c1_c0]; omega, by rw [rk_c2_c1]; omega⟩
  · by_cases h12 : μ.val (mkN (.c 1)) = mkN (.c 2)
    · have h21 : μ.val (mkN (.c 2)) = mkN (.c 1) := by
        have := congrArg μ.val h12; rw [μ.property] at this; exact this.symm
      have h0ne2 : μ.val (mkN (.c 0)) ≠ mkN (.c 2) := fun h => by
        have := congrArg μ.val h; rw [μ.property, h21] at this; cases this
      have h0r := hbad_c0 h01 h0ne2
      exact hst.2 (mkN (.c 2)) (mkN (.c 0)) ⟨h20_adj, by rw [h21]; simp,
        by rw [h21, rk_c2_c0, rk_c2_c1]; omega, by rw [rk_c0_c2]; omega⟩
    · by_cases h20 : μ.val (mkN (.c 2)) = mkN (.c 0)
      · have h02 : μ.val (mkN (.c 0)) = mkN (.c 2) := by
          have := congrArg μ.val h20; rw [μ.property] at this; exact this.symm
        have h1ne0 : μ.val (mkN (.c 1)) ≠ mkN (.c 0) := fun h => by
          have := congrArg μ.val h; rw [μ.property, h02] at this; cases this
        have h1r := hbad_c1 h12 h1ne0
        exact hst.2 (mkN (.c 0)) (mkN (.c 1)) ⟨h01_adj, by rw [h02]; simp,
          by rw [h02, rk_c0_c1, rk_c0_c2]; omega, by rw [rk_c1_c0]; omega⟩
      · have h0ne2 : μ.val (mkN (.c 0)) ≠ mkN (.c 2) := fun h =>
          h20 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
        have h1ne0 : μ.val (mkN (.c 1)) ≠ mkN (.c 0) := fun h =>
          h01 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
        have h0r := hbad_c0 h01 h0ne2
        have h1r := hbad_c1 h12 h1ne0
        exact hst.2 (mkN (.c 0)) (mkN (.c 1)) ⟨h01_adj, h01,
          by rw [rk_c0_c1]; omega, by rw [rk_c1_c0]; omega⟩


private theorem degCoNPProfile_rank_inj (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {u a b : DegCoNPV ψ k}
    (ha : a ∈ degCoNPPref ψ hm k hk u) (hb : b ∈ degCoNPPref ψ hm k hk u)
    (hr : (degCoNPProfile ψ hm hk).rank u a = (degCoNPProfile ψ hm hk).rank u b) : a = b :=
  (degCoNPProfile ψ hm hk).rank_inj u a b ha hb hr

/-- Under `TrapInv` (`k ≥ 2`), no locked vertex can strictly improve by `k` to any neighbor
that can also strictly improve by `k`; hence every `KBlockingStep` preserves `TrapInv`. -/
private theorem trapInv_no_bp_of_locked (hm : 0 < ψ.clauses.length) (hk : 2 ≤ k)
    {β : DROcc ψ → Bool} {wit : DRClauseId ψ → ActiveSlot ψ} (hwit : IsSlotWitness ψ β wit)
    {μ : Matching (DegCoNPV ψ k)} (htrap : TrapInv ψ k β wit μ)
    {u v : DegCoNPV ψ k}
    (hb : IsKBlockingPair (degCoNPGraph ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk))
            (degCoNPProfile ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k μ u v) :
    (∀ w p, u ≠ mkP w p) ∧
    (∀ y, u ≠ mkN (.x y) ∧ u ≠ mkN (.lit y (β y))) ∧
    (∀ cl, u ≠ mkN (.e cl) ∧ u ≠ mkN (.d cl) ∧ u ≠ mkN (.d1 cl) ∧
           (slotPos (wit cl) ≠ 2 → u ≠ mkN (.d2 cl) ∧ u ≠ mkN (.d3 cl)) ∧
           u ≠ mkN (.L (wit cl))) ∧
    (∀ t, u ≠ mkN (.tg t) ∧ u ≠ mkN (.tout t)) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  have hrku := hb.2.2.1
  have hrkv := hb.2.2.2
  have hpos_u : 1 ≤ (degCoNPProfile ψ hm hk1).rank u v :=
    degCoNPProfile_rank_pos ψ hm hk1 (Or.inr hb.1)
  have hpos_v : 1 ≤ (degCoNPProfile ψ hm hk1).rank v u :=
    degCoNPProfile_rank_pos ψ hm hk1 (Or.inr ((degCoNPGraph ψ hm hk1).symm hb.1))
  -- Helper: if u's current rank is ≤ k, u can NEVER be in a k-blocking pair.
  have hno_le_k : (degCoNPProfile ψ hm hk1).rank u (μ.val u) ≤ k → False := by omega
  have hno_v_le_k : (degCoNPProfile ψ hm hk1).rank v (μ.val v) ≤ k → False := by omega
  have hno_pad : ∀ w p, u ≠ mkP w p := by
    rintro w ⟨i, b⟩ rfl
    apply hno_le_k
    rw [htrap.1 w i b, rk_pad_mate ψ hm hk1 w i b]; omega
  have hno_x : ∀ y, u ≠ mkN (.x y) := by
    rintro y rfl
    apply hno_le_k
    rw [htrap.2.1 y]
    exact le_trans (rk_x_lit_le ψ hm hk1 y (β y)) hk
  have hno_lit : ∀ y, u ≠ mkN (.lit y (β y)) := by
    rintro y rfl
    apply hno_le_k
    have hval : μ.val (mkN (.lit y (β y))) = mkN (.x y) := by
      have := congrArg μ.val (htrap.2.1 y); rw [μ.property] at this; exact this.symm
    rw [hval, rk_lit_x ψ hm hk1 y (β y)]; exact hk
  have hno_e : ∀ cl, u ≠ mkN (.e cl) := by
    rintro cl rfl
    apply hno_le_k
    rw [htrap.2.2.1 cl, rk_e_d ψ hm hk1 cl]; exact hk
  have hno_d1 : ∀ cl, u ≠ mkN (.d1 cl) := by
    rintro cl rfl
    apply hno_le_k
    by_cases h2 : slotPos (wit cl) = 2
    · rw [(htrap.2.2.2.1 cl).1 h2]
      have hmem : mkN (.L (wit cl)) ∈ d1Top ψ k cl := by
        have hcl := (hwit cl).1
        cases hs : wit cl with
        | inl p =>
          rcases p with ⟨c, a⟩
          have hc : cl = Sum.inl c := by simpa [hs, slotClause, slotToDR] using hcl.symm
          subst hc; fin_cases a <;> simp [hs, slotPos, slotToDR, d1Top] at h2 ⊢
        | inr p =>
          rcases p with ⟨z, a⟩
          fin_cases a <;> simp [hs, slotPos, slotToDR] at h2
      exact le_trans (rk_d1_top_le ψ hm hk1 cl _ hmem) hk
    · rw [((htrap.2.2.2.1 cl).2 h2).1]
      have hmem : mkN (.d2 cl) ∈ d1Top ψ k cl := by cases cl <;> simp [d1Top]
      exact le_trans (rk_d1_top_le ψ hm hk1 cl _ hmem) hk
  have hno_d3 : ∀ cl, slotPos (wit cl) ≠ 2 → u ≠ mkN (.d3 cl) := by
    rintro cl h2 rfl
    apply hno_le_k
    rw [((htrap.2.2.2.1 cl).2 h2).2]
    have hmem : mkN (.L (wit cl)) ∈ d3Top ψ k cl := by
      have hcl := (hwit cl).1
      cases hs : wit cl with
      | inl p =>
        rcases p with ⟨c, a⟩
        have hc : cl = Sum.inl c := by simpa [hs, slotClause, slotToDR] using hcl.symm
        subst hc; fin_cases a <;> simp [hs, slotPos, slotToDR, d3Top] at h2 ⊢
      | inr p =>
        rcases p with ⟨z, a⟩
        have hz : cl = Sum.inr z := by simpa [hs, slotClause, slotToDR] using hcl.symm
        subst hz; fin_cases a <;> simp [hs, slotPos, slotToDR, d3Top] at h2 ⊢
    exact le_trans (rk_d3_top_le ψ hm hk1 cl _ hmem) hk
  have hno_tout : ∀ t, u ≠ mkN (.tout t) := by
    rintro t rfl
    apply hno_le_k
    have hval : μ.val (mkN (.tout t)) = mkN (.tg t) := by
      have := congrArg μ.val (htrap.2.2.2.2 t); rw [μ.property] at this; exact this.symm
    rw [hval, rk_tout_tg ψ hm hk1 t]; exact hk
  -- Now handle vertices matched at rank k + 1 or k + 2 whose strictly better neighbors are locked at rank ≤ k:
  have hno_d : ∀ cl, u ≠ mkN (.d cl) := by
    rintro cl rfl
    have hval : μ.val (mkN (.d cl)) = mkN (.e cl) := by
      have := congrArg μ.val (htrap.2.2.1 cl); rw [μ.property] at this; exact this.symm
    rw [hval, rk_d_e ψ hm hk1 cl] at hrku
    have hv1 : (degCoNPProfile ψ hm hk1).rank (mkN (.d cl)) v = 1 := by omega
    -- The unique rank-1 neighbor of d cl is d1 cl.
    have hvd1 : v = mkN (.d1 cl) := by
      have hmem : v ∈ degCoNPPref ψ hm k hk1 (mkN (.d cl)) := hb.1
      have hhd : (degCoNPProfile ψ hm hk1).rank (mkN (.d cl)) (mkN (.d1 cl)) = 1 :=
        rk_d_d1 ψ hm hk1 cl
      exact degCoNPProfile_rank_inj hm hk1 hmem (by simp [degCoNPPref]) (hv1.trans hhd.symm)
    subst hvd1
    apply hno_v_le_k
    by_cases h2 : slotPos (wit cl) = 2
    · rw [(htrap.2.2.2.1 cl).1 h2]
      have hmem : mkN (.L (wit cl)) ∈ d1Top ψ k cl := by
        have hcl := (hwit cl).1
        cases hs : wit cl with
        | inl p =>
          rcases p with ⟨c, a⟩
          have hc : cl = Sum.inl c := by simpa [hs, slotClause, slotToDR] using hcl.symm
          subst hc; fin_cases a <;> simp [hs, slotPos, slotToDR, d1Top] at h2 ⊢
        | inr p =>
          rcases p with ⟨z, a⟩
          fin_cases a <;> simp [hs, slotPos, slotToDR] at h2
      exact le_trans (rk_d1_top_le ψ hm hk1 cl _ hmem) hk
    · rw [((htrap.2.2.2.1 cl).2 h2).1]
      have hmem : mkN (.d2 cl) ∈ d1Top ψ k cl := by cases cl <;> simp [d1Top]
      exact le_trans (rk_d1_top_le ψ hm hk1 cl _ hmem) hk
  have hno_d2 : ∀ cl, slotPos (wit cl) ≠ 2 → u ≠ mkN (.d2 cl) := by
    rintro cl h2 rfl
    have hval : μ.val (mkN (.d2 cl)) = mkN (.d1 cl) := by
      have := congrArg μ.val ((htrap.2.2.2.1 cl).2 h2).1; rw [μ.property] at this; exact this.symm
    rw [hval, rk_d2_d1 ψ hm hk1 cl] at hrku
    have hv1 : (degCoNPProfile ψ hm hk1).rank (mkN (.d2 cl)) v = 1 := by omega
    have hvd3 : v = mkN (.d3 cl) := by
      have hmem : v ∈ degCoNPPref ψ hm k hk1 (mkN (.d2 cl)) := hb.1
      have hhd := rk_d2_d3 ψ hm hk1 cl
      exact degCoNPProfile_rank_inj hm hk1 hmem (by simp [degCoNPPref]) (hv1.trans hhd.symm)
    subst hvd3
    apply hno_v_le_k
    rw [((htrap.2.2.2.1 cl).2 h2).2]
    have hmem : mkN (.L (wit cl)) ∈ d3Top ψ k cl := by
      have hcl := (hwit cl).1
      cases hs : wit cl with
      | inl p =>
        rcases p with ⟨c, a⟩
        have hc : cl = Sum.inl c := by simpa [hs, slotClause, slotToDR] using hcl.symm
        subst hc; fin_cases a <;> simp [hs, slotPos, slotToDR, d3Top] at h2 ⊢
      | inr p =>
        rcases p with ⟨z, a⟩
        have hz : cl = Sum.inr z := by simpa [hs, slotClause, slotToDR] using hcl.symm
        subst hz; fin_cases a <;> simp [hs, slotPos, slotToDR, d3Top] at h2 ⊢
    exact le_trans (rk_d3_top_le ψ hm hk1 cl _ hmem) hk
  have hno_L : ∀ cl, u ≠ mkN (.L (wit cl)) := by
    rintro cl rfl
    have hval : μ.val (mkN (.L (wit cl))) = mkN (slotPar (wit cl)) := by
      by_cases h2 : slotPos (wit cl) = 2
      · rw [(slotPar_of_wit hwit cl).1 h2]
        have := congrArg μ.val ((htrap.2.2.2.1 cl).1 h2); rw [μ.property] at this; exact this.symm
      · rw [(slotPar_of_wit hwit cl).2 h2]
        have := congrArg μ.val ((htrap.2.2.2.1 cl).2 h2).2; rw [μ.property] at this; exact this.symm
    rw [hval, rk_L_par ψ hm hk1 (wit cl)] at hrku
    have hv1 : (degCoNPProfile ψ hm hk1).rank (mkN (.L (wit cl))) v = 1 := by omega
    have hvlit : v = mkN (.lit (slotLit ψ (wit cl)).1 (slotLit ψ (wit cl)).2) := by
      have hmem : v ∈ degCoNPPref ψ hm k hk1 (mkN (.L (wit cl))) := hb.1
      have hhd := rk_L_lit ψ hm hk1 (wit cl)
      exact degCoNPProfile_rank_inj hm hk1 hmem (by simp [degCoNPPref]) (hv1.trans hhd.symm)
    subst hvlit
    apply hno_v_le_k
    have hsat : β (slotLit ψ (wit cl)).1 = (slotLit ψ (wit cl)).2 := (hwit cl).2
    have hmu : μ.val (mkN (.lit (slotLit ψ (wit cl)).1 (slotLit ψ (wit cl)).2)) =
        mkN (.x (slotLit ψ (wit cl)).1) := by
      rw [← hsat]
      have := congrArg μ.val (htrap.2.1 (slotLit ψ (wit cl)).1)
      rw [μ.property] at this; exact this.symm
    rw [hmu, rk_lit_x ψ hm hk1]; exact hk
  have hno_tg : ∀ t, u ≠ mkN (.tg t) := by
    rintro t rfl
    rw [htrap.2.2.2.2 t, rk_tg_tout ψ hm hk1 t] at hrku
    have hvle2 : (degCoNPProfile ψ hm hk1).rank (mkN (.tg t)) v ≤ 2 := by omega
    let lo : DegCoNPV ψ k := mkN (chainOut ψ hm ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩)
    let ro : DegCoNPV ψ k := mkN (.e (finToCl ψ ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩))
    have hv_or : v = lo ∨ v = ro := by
      have hmem : v ∈ degCoNPPref ψ hm k hk1 (mkN (.tg t)) := hb.1
      by_contra hneither
      push_neg at hneither
      rcases hneither with ⟨hne1, hne2⟩
      have hr1 := rk_tg_lo ψ hm hk1 t
      have hr2 := rk_tg_ro ψ hm hk1 t
      have hne_rk1 : (degCoNPProfile ψ hm hk1).rank (mkN (.tg t)) v ≠ 1 := fun h =>
        hne1 (degCoNPProfile_rank_inj hm hk1 hmem (by simp [lo, degCoNPPref]) (h.trans hr1.symm))
      have hne_rk2 : (degCoNPProfile ψ hm hk1).rank (mkN (.tg t)) v ≠ 2 := fun h =>
        hne2 (degCoNPProfile_rank_inj hm hk1 hmem (by simp [ro, degCoNPPref]) (h.trans hr2.symm))
      omega
    rcases hv_or with hEq | hEq
    · rw [hEq] at hno_v_le_k
      apply hno_v_le_k
      dsimp only [lo, chainOut]
      split_ifs with h0
      · rw [htrap.2.2.1 _, rk_e_d ψ hm hk1]; exact hk
      · have hval : μ.val (mkN (.tout ⟨t.val - 1, by dsimp [numGates, numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩)) =
            mkN (.tg ⟨t.val - 1, by dsimp [numGates, numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩) := by
          have := congrArg μ.val (htrap.2.2.2.2 ⟨t.val - 1, by dsimp [numGates, numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩)
          rw [μ.property] at this; exact this.symm
        rw [hval, rk_tout_tg ψ hm hk1]; exact hk
    · rw [hEq] at hno_v_le_k
      apply hno_v_le_k
      dsimp only [ro]
      rw [htrap.2.2.1 _, rk_e_d ψ hm hk1]; exact hk
  exact ⟨hno_pad, fun y => ⟨hno_x y, hno_lit y⟩,
    fun cl => ⟨hno_e cl, hno_d cl, hno_d1 cl, fun h2 => ⟨hno_d2 cl h2, hno_d3 cl h2⟩, hno_L cl⟩,
    fun t => ⟨hno_tg t, hno_tout t⟩⟩

private theorem trapInv_step (hm : 0 < ψ.clauses.length) (hk : 2 ≤ k)
    {β : DROcc ψ → Bool} {wit : DRClauseId ψ → ActiveSlot ψ} (hwit : IsSlotWitness ψ β wit)
    {μ μ' : Matching (DegCoNPV ψ k)} (htrap : TrapInv ψ k β wit μ)
    (hstep : KBlockingStep (degCoNPGraph ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degCoNPProfile ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k μ μ') :
    TrapInv ψ k β wit μ' := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have hu := trapInv_no_bp_of_locked hm hk hwit htrap hb
  have hb_sym : IsKBlockingPair (degCoNPGraph ψ hm hk1) (degCoNPProfile ψ hm hk1).rank k μ v u :=
    ⟨(degCoNPGraph ψ hm hk1).symm hb.1,
     fun h => hb.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
     hb.2.2.2, hb.2.2.1⟩
  have hv := trapInv_no_bp_of_locked hm hk hwit htrap hb_sym
  have hkeep : ∀ a b, μ.val a = b → u ≠ a → v ≠ a → u ≠ b → v ≠ b →
      (blockingMove μ ((degCoNPGraph ψ hm hk1).ne_of_adj hb.1) hb.2.1).val a = b := by
    intro a b hab hua hva hub hvb
    have hne_mu : a ≠ μ.val u := fun h => hub (by rw [← hab, h, μ.property])
    have hne_mv : a ≠ μ.val v := fun h => hvb (by rw [← hab, h, μ.property])
    rw [blockingMove_apply_other μ _ _ hua.symm hva.symm hne_mu hne_mv, hab]
  refine ⟨fun w i b => ?_, fun y => ?_, fun cl => ?_, fun cl => ⟨?_, ?_⟩, fun t => ?_⟩
  · exact hkeep _ _ (htrap.1 w i b) (hu.1 w (i, b)) (hv.1 w (i, b)) (hu.1 w (i, !b)) (hv.1 w (i, !b))
  · exact hkeep _ _ (htrap.2.1 y) (hu.2.1 y).1 (hv.2.1 y).1 (hu.2.1 y).2 (hv.2.1 y).2
  · exact hkeep _ _ (htrap.2.2.1 cl) (hu.2.2.1 cl).1 (hv.2.2.1 cl).1 (hu.2.2.1 cl).2.1 (hv.2.2.1 cl).2.1
  · intro h2
    exact hkeep _ _ ((htrap.2.2.2.1 cl).1 h2) (hu.2.2.1 cl).2.2.1 (hv.2.2.1 cl).2.2.1
      (hu.2.2.1 cl).2.2.2.2 (hv.2.2.1 cl).2.2.2.2
  · intro h2
    refine ⟨hkeep _ _ ((htrap.2.2.2.1 cl).2 h2).1 (hu.2.2.1 cl).2.2.1 (hv.2.2.1 cl).2.2.1
        ((hu.2.2.1 cl).2.2.2.1 h2).1 ((hv.2.2.1 cl).2.2.2.1 h2).1,
      hkeep _ _ ((htrap.2.2.2.1 cl).2 h2).2 ((hu.2.2.1 cl).2.2.2.1 h2).2
        ((hv.2.2.1 cl).2.2.2.1 h2).2 (hu.2.2.1 cl).2.2.2.2 (hv.2.2.1 cl).2.2.2.2⟩
  · exact hkeep _ _ (htrap.2.2.2.2 t) (hu.2.2.2 t).1 (hv.2.2.2 t).1 (hu.2.2.2 t).2 (hv.2.2.2 t).2

private theorem trapInv_reachable (hm : 0 < ψ.clauses.length) (hk : 2 ≤ k)
    {β : DROcc ψ → Bool} {wit : DRClauseId ψ → ActiveSlot ψ} (hwit : IsSlotWitness ψ β wit)
    {μ μ' : Matching (DegCoNPV ψ k)} (htrap : TrapInv ψ k β wit μ)
    (hreach : KReachable (degCoNPGraph ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degCoNPProfile ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k μ μ') :
    TrapInv ψ k β wit μ' := by
  induction hreach with
  | refl => exact htrap
  | tail _ hstep ih => exact trapInv_step hm hk hwit ih hstep

/-- If `ψ` is `Exact21Satisfiable` and `k ≥ 2`, then `WeakConverges` fails for `degCoNPProfile`. -/
theorem not_weakConverges_of_exact21Sat (hm : 0 < ψ.clauses.length) (hk : 2 ≤ k)
    (hsat : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    ¬ WeakConverges (degCoNPGraph ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk))
        (degCoNPProfile ψ hm (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  obtain ⟨β, wit, hwit⟩ := exists_slotWitness_of_exact21 hsat
  obtain ⟨μ₀, hacc₀, htrap₀⟩ := exists_trap_start hm hk1 hwit
  intro hwc
  obtain ⟨ν, hreach, hst⟩ := hwc μ₀ hacc₀
  exact not_isKStable_of_trapInv hm hk1 (trapInv_reachable hm hk hwit htrap₀ hreach) hst

end SatTrap


/-! ## Section 4: Four-Stage Convergence for UNSAT and Empty-Start Convergence -/

section UnsatConvergence

variable {ψ : DRFormula} {k : ℕ}

/-- Every non-pad vertex `u` ends its preference list with `privCo u (p2Idx k)` of length `k - 1` (plus `1` for self-rank),
so every non-pad neighbor `v` satisfies `rank (mkN u) (mkN v) + k ≤ rank (mkN u) (mkN u)`. -/
private theorem rk_nonpad_add_k_le_self (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {u v : NonPadCo ψ} (hadj : (degCoNPGraph ψ hm hk).Adj (mkN u) (mkN v)) :
    (degCoNPProfile ψ hm hk).rank (mkN u) (mkN v) + k ≤
      (degCoNPProfile ψ hm hk).rank (mkN u) (mkN u) := by
  have hmem : mkN v ∈ degCoNPPref ψ hm k hk (mkN u) := hadj
  have hnot_p2 : mkN v ∉ privCo u (p2Idx k) := by
    intro h; rcases mem_privCo_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  have hgo : ∀ pre : List (DegCoNPV ψ k),
      degCoNPPref ψ hm k hk (mkN u) = pre ++ privCo u (p2Idx k) →
      (degCoNPProfile ψ hm hk).rank (mkN u) (mkN v) + k ≤
        (degCoNPProfile ψ hm hk).rank (mkN u) (mkN u) := by
    intro pre hsp
    have hpre : mkN v ∈ pre := by
      rw [hsp, List.mem_append] at hmem; exact hmem.resolve_right hnot_p2
    exact degCoNPProfile_rank_add_k_le_self ψ hm hk hsp hpre
  cases u with
  | r j i =>
    fin_cases i
    · exact hgo _ rfl
    · exact hgo _ rfl
    · exact hgo _ rfl
    · exact hgo _ rfl
  | c i =>
    fin_cases i
    · exact hgo _ rfl
    · exact hgo _ rfl
    · exact hgo _ rfl
  | x y => exact hgo _ rfl
  | lit y pol => exact hgo _ rfl
  | e cl => exact hgo _ rfl
  | d cl => exact hgo _ rfl
  | d1 cl => exact hgo _ rfl
  | d2 cl => exact hgo _ rfl
  | d3 cl => exact hgo _ rfl
  | L s => exact hgo _ rfl
  | tg t => exact hgo _ rfl
  | tout t => exact hgo _ rfl

/-- Stage-1 invariant: every local pad pool is internally matched on opposite sides with no
internal `k`-blocking pair. -/
private def AllPadsLocked (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) (μ : Matching (DegCoNPV ψ k)) : Prop :=
  (∀ (u : NonPadCo ψ) (p : LocalPad k),
    ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkP u p) = mkP u q) ∧
  (∀ (u : NonPadCo ψ) (p q : LocalPad k),
    ¬ IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ (mkP u p) (mkP u q))

private theorem allPadsLocked_no_nonpad_partner (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)} (hpad : AllPadsLocked hm hk μ)
    (u w : NonPadCo ψ) (p : LocalPad k) :
    μ.val (mkN u) ≠ mkP w p := by
  intro h
  rcases hpad.1 w p with ⟨q, _, hq⟩
  have := congrArg μ.val h
  rw [μ.property, hq] at this
  cases this

private theorem allPadsLocked_no_pad_bp (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)} (hpad : AllPadsLocked hm hk μ)
    (u : NonPadCo ψ) (p : LocalPad k) (v : DegCoNPV ψ k) :
    ¬ IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ (mkP u p) v := by
  intro hb
  have hmem : v ∈ degCoNPPref ψ hm k hk (mkP u p) := hb.1
  have hmem' : (∃ q ∈ padNeigh k hk p, v = mkP u q) ∨ (v = mkN u ∧ p ∈ coPadBlocks k u) := by
    simp only [degCoNPPref, mkP, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨q, hq, rfl⟩ | h2
    · exact Or.inl ⟨q, hq, rfl⟩
    · split_ifs at h2 with hpblk
      · simp only [List.mem_singleton] at h2; exact Or.inr ⟨h2, hpblk⟩
      · simp at h2
  rcases hmem' with ⟨q, _, rfl⟩ | ⟨rfl, hpblk⟩
  · exact hpad.2 u p q hb
  · rcases hpad.1 u p with ⟨q, hq2, hmu⟩
    have hq_mem : q ∈ padNeigh k hk p := (mem_padNeigh_iff hk p q).mpr hq2
    have hq_lt : (degCoNPProfile ψ hm hk).rank (mkP u p) (mkP u q) <
        (degCoNPProfile ψ hm hk).rank (mkP u p) (mkN u) := by
      have hsp_u : degCoNPPref ψ hm k hk (mkP u p) =
          (padNeigh k hk p).map (mkP u) ++ mkN u :: [] := by
        simp [degCoNPPref, hpblk]
      have hru : (degCoNPProfile ψ hm hk).rank (mkP u p) (mkN u) =
          ((padNeigh k hk p).map (mkP u)).length + 1 :=
        degCoNPProfile_rank_of_split ψ hm hk hsp_u
      have hmem_map : mkP u q ∈ (padNeigh k hk p).map (mkP u) := List.mem_map.mpr ⟨q, hq_mem, rfl⟩
      rcases List.append_of_mem hmem_map with ⟨l1, l2, hl⟩
      have hsp_q : degCoNPPref ψ hm k hk (mkP u p) =
          l1 ++ mkP u q :: (l2 ++ [mkN u]) := by
        rw [hsp_u, hl]; simp [List.append_assoc]
      have hrq : (degCoNPProfile ψ hm hk).rank (mkP u p) (mkP u q) = l1.length + 1 :=
        degCoNPProfile_rank_of_split ψ hm hk hsp_q
      rw [hrq, hru, hl]; simp
    have h1 := hb.2.2.1
    rw [hmu] at h1
    omega

private theorem allPadsLocked_step (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ μ' : Matching (DegCoNPV ψ k)} (hpad : AllPadsLocked hm hk μ)
    (hstep : KBlockingStep (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ') :
    AllPadsLocked hm hk μ' := by
  rcases hstep with ⟨_, a, b, hb, rfl⟩
  have ha_np : ∀ w p, a ≠ mkP w p := fun w p h => by
    subst h; exact allPadsLocked_no_pad_bp hm hk hpad w p b hb
  have hb_np : ∀ w p, b ≠ mkP w p := fun w p h => by
    subst h
    exact allPadsLocked_no_pad_bp hm hk hpad w p a
      ⟨(degCoNPGraph ψ hm hk).symm hb.1,
       fun heq => hb.2.1 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm),
       hb.2.2.2, hb.2.2.1⟩
  have hkeep_pad : ∀ w p, (blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hb.1) hb.2.1).val (mkP w p) =
      μ.val (mkP w p) := by
    intro w p
    rcases hpad.1 w p with ⟨q, _, hq⟩
    have h1 : mkP w p ≠ a := (ha_np w p).symm
    have h2 : mkP w p ≠ b := (hb_np w p).symm
    have h3 : mkP w p ≠ μ.val a := fun h =>
      ha_np w q (by have := congrArg μ.val h; rw [μ.property, hq] at this; exact this.symm)
    have h4 : mkP w p ≠ μ.val b := fun h =>
      hb_np w q (by have := congrArg μ.val h; rw [μ.property, hq] at this; exact this.symm)
    exact blockingMove_apply_other μ _ _ h1 h2 h3 h4
  refine ⟨fun w p => ?_, fun w p q hbp => ?_⟩
  · rw [hkeep_pad w p]; exact hpad.1 w p
  · apply hpad.2 w p q
    refine ⟨hbp.1, ?_, ?_, ?_⟩
    · rw [← hkeep_pad w p]; exact hbp.2.1
    · rw [← hkeep_pad w p]; exact hbp.2.2.1
    · rw [← hkeep_pad w q]; exact hbp.2.2.2

private theorem allPadsLocked_reachable (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ μ' : Matching (DegCoNPV ψ k)} (hpad : AllPadsLocked hm hk μ)
    (hreach : KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ') :
    AllPadsLocked hm hk μ' := by
  induction hreach with
  | refl => exact hpad
  | tail _ hstep ih => exact allPadsLocked_step hm hk ih hstep

/-- Stage 1: from any acceptable matching, lock every local pad pool in turn. -/
private theorem stage1_lock_all_pads (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ₀ : Matching (DegCoNPV ψ k)} (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ₀) :
    ∃ μ₁ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₀ μ₁ ∧
      AllPadsLocked hm hk μ₁ := by
  classical
  have hind : ∀ (S : Finset (NonPadCo ψ)),
      ∃ μ : Matching (DegCoNPV ψ k),
        KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₀ μ ∧
        (∀ u ∈ S, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkP u p) = mkP u q) ∧
        (∀ u ∈ S, ∀ p q : LocalPad k,
          ¬ IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ (mkP u p) (mkP u q)) := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨μ₀, Relation.ReflTransGen.refl, by simp, by simp⟩
    | @insert w S hw ih =>
      rcases ih with ⟨μ, hreach, hmatch, hnobp⟩
      have hacc_μ : IsAcceptable (degCoNPGraph ψ hm hk) μ := by
        induction hreach with
        | refl => exact hacc
        | tail _ hst ih =>
          rcases hst with ⟨ha, a, b, hb, rfl⟩
          exact blockingMove_isAcceptable ha hb.1 hb.2.1
      obtain ⟨μ', hstep_r, hm_w, hnb_w, hkeep, _⟩ := degCoNP_lock_one_pad_pool ψ hm hk w hacc_μ
      refine ⟨μ', hreach.trans hstep_r, ?_, ?_⟩
      · intro u hu p
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hm_w p
        · have huw : u ≠ w := fun h => hw (h ▸ huS)
          rcases hmatch u huS p with ⟨q, hq2, hmu⟩
          have h1 : ∀ p' : LocalPad k, mkP u p ≠ mkP w p' := fun p' h => huw (Prod.mk.inj (Sum.inr.inj h)).1
          have h2 : ∀ p' : LocalPad k, μ.val (mkP u p) ≠ mkP w p' := fun p' h => by
            rw [hmu] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1
          rw [hkeep (mkP u p) h1 h2]
          exact ⟨q, hq2, hmu⟩
      · intro u hu p q hbp
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hnb_w p q hbp
        · have huw : u ≠ w := fun h => hw (h ▸ huS)
          rcases hmatch u huS p with ⟨qp, _, hqp⟩
          rcases hmatch u huS q with ⟨qq, _, hqq⟩
          have hkp : μ'.val (mkP u p) = μ.val (mkP u p) :=
            hkeep (mkP u p) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqp] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
          have hkq : μ'.val (mkP u q) = μ.val (mkP u q) :=
            hkeep (mkP u q) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqq] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
          apply hnobp u huS p q
          refine ⟨hbp.1, ?_, ?_, ?_⟩
          · rw [← hkp]; exact hbp.2.1
          · rw [← hkp]; exact hbp.2.2.1
          · rw [← hkq]; exact hbp.2.2.2
  rcases hind Finset.univ with ⟨μ₁, hreach, hm1, hnb1⟩
  exact ⟨μ₁, hreach, fun u p => hm1 u (Finset.mem_univ u) p, fun u p q => hnb1 u (Finset.mem_univ u) p q⟩

private theorem partner_cases_nonpad (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)} (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ)
    (hpad : AllPadsLocked hm hk μ) (u : NonPadCo ψ) :
    μ.val (mkN u) = mkN u ∨
      ∃ v : NonPadCo ψ, μ.val (mkN u) = mkN v ∧ mkN v ∈ degCoNPPref ψ hm k hk (mkN u) := by
  rcases hacc (mkN u) with hself | hadj
  · exact Or.inl hself
  · cases hval : μ.val (mkN u) with
    | inl v =>
      right; refine ⟨v, rfl, ?_⟩
      rw [hval] at hadj; exact hadj
    | inr wp =>
      exact absurd hval (allPadsLocked_no_nonpad_partner hm hk hpad u wp.1 wp.2)

/-- Reachability using only `k`-blocking moves whose endpoints satisfy `P`. -/
private def KReachableWithin (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (P : DegCoNPV ψ k → Prop) : Matching (DegCoNPV ψ k) → Matching (DegCoNPV ψ k) → Prop :=
  Relation.ReflTransGen (fun μ μ' =>
    ∃ (_ : IsAcceptable (degCoNPGraph ψ hm hk) μ) (a b : DegCoNPV ψ k)
      (hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ a b),
      P a ∧ P b ∧ μ' = blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hb.1) hb.2.1)

private theorem kReachableWithin_isAcceptable (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {P : DegCoNPV ψ k → Prop} {μ μ' : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ)
    (h : KReachableWithin hm hk P μ μ') :
    IsAcceptable (degCoNPGraph ψ hm hk) μ' := by
  induction h with
  | refl => exact hacc
  | tail _ hstep _ =>
    rcases hstep with ⟨ha, _, _, hb, _, _, rfl⟩
    exact blockingMove_isAcceptable ha hb.1 hb.2.1

private theorem kReachableWithin_to_kReachable (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {P : DegCoNPV ψ k → Prop} {μ μ' : Matching (DegCoNPV ψ k)}
    (h : KReachableWithin hm hk P μ μ') :
    KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨hacc', a, b, hb, _, _, rfl⟩
    exact ih.tail ⟨hacc', a, b, hb, rfl⟩

private theorem kReachableWithin_mono (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {P Q : DegCoNPV ψ k → Prop} (hPQ : ∀ x, P x → Q x)
    {μ μ' : Matching (DegCoNPV ψ k)} (h : KReachableWithin hm hk P μ μ') :
    KReachableWithin hm hk Q μ μ' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨hacc', a, b, hb, hpa, hpb, rfl⟩
    exact ih.tail ⟨hacc', a, b, hb, hPQ a hpa, hPQ b hpb, rfl⟩

private theorem kReachableWithin_preserves_pair (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {P : DegCoNPV ψ k → Prop} {μ μ' : Matching (DegCoNPV ψ k)}
    (h : KReachableWithin hm hk P μ μ')
    {x y : DegCoNPV ψ k} (hx : ¬ P x) (hy : ¬ P y) (hxy : μ.val x = y) :
    μ'.val x = y := by
  induction h with
  | refl => exact hxy
  | @tail μ1 _ _ hstep ih =>
    rcases hstep with ⟨_, a, b, hb, hpa, hpb, rfl⟩
    have hxa : x ≠ a := fun h => hx (h ▸ hpa)
    have hxb : x ≠ b := fun h => hx (h ▸ hpb)
    have hxma : x ≠ μ1.val a := fun h => hy (by rw [← ih, h, μ1.property]; exact hpa)
    have hxmb : x ≠ μ1.val b := fun h => hy (by rw [← ih, h, μ1.property]; exact hpb)
    rw [blockingMove_apply_other μ1 _ _ hxa hxb hxma hxmb, ih]

private theorem kReachableWithin_preserves_ne (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {P : DegCoNPV ψ k → Prop} {μ μ' : Matching (DegCoNPV ψ k)}
    (h : KReachableWithin hm hk P μ μ')
    {x y : DegCoNPV ψ k} (hx : ¬ P x) (hxy : x ≠ y) (hne : μ.val x ≠ y) :
    μ'.val x ≠ y := by
  induction h with
  | refl => exact hne
  | @tail μ1 _ _ hstep ih =>
    rcases hstep with ⟨_, a, b, hb, hpa, hpb, rfl⟩
    have hxa : x ≠ a := fun h => hx (h ▸ hpa)
    have hxb : x ≠ b := fun h => hx (h ▸ hpb)
    by_cases hxm : x = μ1.val a ∨ x = μ1.val b
    · have hval : (blockingMove μ1 ((degCoNPGraph ψ hm hk).ne_of_adj hb.1) hb.2.1).val x = x := by
        change blockingMoveFun μ1 a b x = x
        rw [blockingMoveFun, if_neg hxa, if_neg hxb, if_pos hxm]
      rw [hval]; exact hxy
    · push_neg at hxm
      rw [blockingMove_apply_other μ1 _ _ hxa hxb hxm.1 hxm.2]
      exact ih


/-- Stage-2 reset-chain vertex predicate: `{c 0, c 1, c 2}` and reset gadgets `r l _` for `l ≤ j`. -/
private def RelaySet (j : ℕ) : DegCoNPV ψ k → Prop
  | Sum.inl (.c _) => True
  | Sum.inl (.r l _) => l.val ≤ j
  | _ => False

private theorem r0Targets_rk_ge (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) (j : Fin (nCln ψ))
    (v : DegCoNPV ψ k) (hv : v ∈ r0Targets ψ k j) :
    2 * k + 2 ≤ (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) v := by
  have hpref : degCoNPPref ψ hm k hk (mkN (.r j 0)) =
      ([mkN (.r j 1), mkN (.r j 2)] ++ privCo (.r j 0) (p0Idx k) ++
       [mkN (.r j 3)] ++ privCo (.r j 0) (p1Idx k)) ++
      r0Targets ψ k j ++ privCo (.r j 0) (p2Idx k) := by
    simp [degCoNPPref, List.append_assoc]
  rcases List.append_of_mem hv with ⟨l1, l2, hl⟩
  have hsp : degCoNPPref ψ hm k hk (mkN (.r j 0)) =
      (([mkN (.r j 1), mkN (.r j 2)] ++ privCo (.r j 0) (p0Idx k) ++
        [mkN (.r j 3)] ++ privCo (.r j 0) (p1Idx k)) ++ l1) ++
      v :: (l2 ++ privCo (.r j 0) (p2Idx k)) := by
    rw [hpref, hl]; simp [List.append_assoc]
  rw [degCoNPProfile_rank_of_split ψ hm hk hsp]
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_privCo, length_p0Idx hk, length_p1Idx hk]
  omega

/-- From any acceptable state with `AllPadsLocked` and `μ (r j 0) ≠ r j 1`, make `r j 0` single
using only edges inside `{r j 0, r j 1, r j 2, r j 3}`. -/
private theorem make_r0_single_of_ne_r1 (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (j : Fin (nCln ψ)) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hne1 : μ.val (mkN (.r j 0)) ≠ mkN (.r j 1)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachableWithin hm hk (fun v => ∃ a : Fin 4, v = mkN (.r j a)) μ μ' ∧
      μ'.val (mkN (.r j 0)) = mkN (.r j 0) := by
  let P : DegCoNPV ψ k → Prop := fun v => ∃ a : Fin 4, v = mkN (.r j a)
  have hstep23 : ∀ (μ₁ : Matching (DegCoNPV ψ k)),
      IsAcceptable (degCoNPGraph ψ hm hk) μ₁ → AllPadsLocked hm hk μ₁ →
      μ₁.val (mkN (.r j 0)) = mkN (.r j 2) →
      ∃ μ' : Matching (DegCoNPV ψ k), KReachableWithin hm hk P μ₁ μ' ∧
        μ'.val (mkN (.r j 0)) = mkN (.r j 0) := by
    intro μ₁ hacc₁ hpad₁ h02
    have h20 : μ₁.val (mkN (.r j 2)) = mkN (.r j 0) := by
      have := congrArg μ₁.val h02; rw [μ₁.property] at this; exact this.symm
    have h3sing : μ₁.val (mkN (.r j 3)) = mkN (.r j 3) := by
      rcases partner_cases_nonpad hm hk hacc₁ hpad₁ (.r j 3) with hself | ⟨v, hv, hmem⟩
      · exact hself
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((hEq | hpadm) | hEq) | hpadm)
        · cases hEq; exfalso
          have := congrArg μ₁.val hv; rw [μ₁.property, h02] at this; cases this
        · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; exfalso
          have := congrArg μ₁.val hv; rw [μ₁.property, h20] at this; cases this
        · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
    have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 2)) (mkN (.r j 3)) := by
      change mkN (.r j 3) ∈ degCoNPPref ψ hm k hk (mkN (.r j 2)); simp [degCoNPPref]
    have hne : μ₁.val (mkN (.r j 2)) ≠ mkN (.r j 3) := by rw [h20]; simp
    have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
        (mkN (.r j 2)) (mkN (.r j 3)) := by
      refine ⟨hadj, hne, ?_, ?_⟩
      · rw [rk_r2_r3, h20, rk_r2_r0]; omega
      · rw [h3sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
    refine ⟨blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne,
      Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, ⟨2, rfl⟩, ⟨3, rfl⟩, rfl⟩, ?_⟩
    change blockingMoveFun μ₁ (mkN (.r j 2)) (mkN (.r j 3)) (mkN (.r j 0)) = mkN (.r j 0)
    rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl h20.symm)]
  have hstep02 : ∀ (μ₁ : Matching (DegCoNPV ψ k)),
      IsAcceptable (degCoNPGraph ψ hm hk) μ₁ → AllPadsLocked hm hk μ₁ →
      μ₁.val (mkN (.r j 0)) = mkN (.r j 3) →
      ∃ μ' : Matching (DegCoNPV ψ k), KReachableWithin hm hk P μ₁ μ' ∧
        μ'.val (mkN (.r j 0)) = mkN (.r j 0) := by
    intro μ₁ hacc₁ hpad₁ h03
    have h30 : μ₁.val (mkN (.r j 3)) = mkN (.r j 0) := by
      have := congrArg μ₁.val h03; rw [μ₁.property] at this; exact this.symm
    have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 0)) (mkN (.r j 2)) := by
      change mkN (.r j 2) ∈ degCoNPPref ψ hm k hk (mkN (.r j 0)); simp [degCoNPPref]
    have hne : μ₁.val (mkN (.r j 0)) ≠ mkN (.r j 2) := by rw [h03]; simp
    have hr2 : (degCoNPProfile ψ hm hk).rank (mkN (.r j 2)) (mkN (.r j 0)) + k ≤
        (degCoNPProfile ψ hm hk).rank (mkN (.r j 2)) (μ₁.val (mkN (.r j 2))) := by
      rcases partner_cases_nonpad hm hk hacc₁ hpad₁ (.r j 2) with hself | ⟨v, hv, hmem⟩
      · rw [hself]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((hEq | hpadm) | hEq) | hpadm) | hEq) | hpadm)
        · cases hEq; exfalso
          have := congrArg μ₁.val hv; rw [μ₁.property, h30] at this; cases this
        · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; exfalso
          have := congrArg μ₁.val hv; rw [μ₁.property, h03] at this; cases this
        · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; rw [hv, rk_r2_r0, rk_r2_r1]; omega
        · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
    have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
        (mkN (.r j 0)) (mkN (.r j 2)) :=
      ⟨hadj, hne, by rw [rk_r0_r2, h03, rk_r0_r3]; omega, hr2⟩
    let μ₂ := blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
    have hst : KReachableWithin hm hk P μ₁ μ₂ :=
      Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, ⟨0, rfl⟩, ⟨2, rfl⟩, rfl⟩
    have hacc₂ : IsAcceptable (degCoNPGraph ψ hm hk) μ₂ := blockingMove_isAcceptable hacc₁ hadj hne
    have hpad₂ : AllPadsLocked hm hk μ₂ := allPadsLocked_step hm hk hpad₁ ⟨hacc₁, _, _, hb, rfl⟩
    have h2_02 : μ₂.val (mkN (.r j 0)) = mkN (.r j 2) := by
      change blockingMoveFun μ₁ _ _ _ = _; simp [blockingMoveFun]
    obtain ⟨μ', hr', hfin⟩ := hstep23 μ₂ hacc₂ hpad₂ h2_02
    exact ⟨μ', hst.trans hr', hfin⟩
  -- Dispatch on partner of `r j 0`:
  rcases partner_cases_nonpad hm hk hacc hpad (.r j 0) with hself | ⟨v, hv, hmem⟩
  · exact ⟨μ, Relation.ReflTransGen.refl, hself⟩
  · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((((((hEq | hEq) | hpadm) | hEq) | hpadm) | htarg) | hpadm)
    · cases hEq; exact absurd hv hne1
    · cases hEq; exact hstep23 μ hacc hpad hv
    · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
    · cases hEq; exact hstep02 μ hacc hpad hv
    · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
    · -- `v ∈ r0Targets j`, so `rk(r j 0, v) ≥ 2k + 2`; step `(r j 0, r j 3)`.
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 0)) (mkN (.r j 3)) := by
        change mkN (.r j 3) ∈ degCoNPPref ψ hm k hk (mkN (.r j 0)); simp [degCoNPPref]
      have hne3 : μ.val (mkN (.r j 0)) ≠ mkN (.r j 3) := by
        intro h3; rw [hv] at h3; cases h3
        -- `r j 3 ∉ r0Targets`
        unfold r0Targets at htarg
        split_ifs at htarg <;> simp at htarg
      have hr0 : (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (mkN (.r j 3)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.r j 0)) (μ.val (mkN (.r j 0))) := by
        rw [rk_r0_r3, hv]
        have := r0Targets_rk_ge hm hk j (mkN v) htarg
        omega
      have hr3 : (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (mkN (.r j 0)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (μ.val (mkN (.r j 3))) := by
        rcases partner_cases_nonpad hm hk hacc hpad (.r j 3) with hself3 | ⟨w, hw, hmem3⟩
        · rw [hself3]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem3
          rcases hmem3 with (((hEq | hpadm) | hEq) | hpadm)
          · cases hEq; exfalso
            exact hne3 (by have := congrArg μ.val hw; rw [μ.property] at this; exact this.symm)
          · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hw, rk_r3_r0, rk_r3_r2]; omega
          · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
          (mkN (.r j 0)) (mkN (.r j 3)) := ⟨hadj, hne3, hr0, hr3⟩
      let μ₁ := blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne3
      have hst : KReachableWithin hm hk P μ μ₁ :=
        Relation.ReflTransGen.single ⟨hacc, _, _, hb, ⟨0, rfl⟩, ⟨3, rfl⟩, rfl⟩
      have hacc₁ := blockingMove_isAcceptable hacc hadj hne3
      have hpad₁ := allPadsLocked_step hm hk hpad ⟨hacc, _, _, hb, rfl⟩
      have h03 : μ₁.val (mkN (.r j 0)) = mkN (.r j 3) := by
        change blockingMoveFun μ _ _ _ = _; simp [blockingMoveFun]
      obtain ⟨μ', hr', hfin⟩ := hstep02 μ₁ hacc₁ hpad₁ h03
      exact ⟨μ', hst.trans hr', hfin⟩
    · rcases mem_privCo_iff.mp hpadm with ⟨_, _, hEq⟩; cases hEq

/-- Stage-2 reset-chain propagation: from any acceptable matching with `AllPadsLocked` and `μ (c 0) ≠ eRoot`,
make `r j 0` single using only vertices in `RelaySet j.val`. -/
private theorem make_r0_single (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) :
    ∀ (t : ℕ) (ht : t < nCln ψ) {μ : Matching (DegCoNPV ψ k)},
      IsAcceptable (degCoNPGraph ψ hm hk) μ → AllPadsLocked hm hk μ →
      μ.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) →
      ∃ μ' : Matching (DegCoNPV ψ k),
        KReachableWithin hm hk (RelaySet t) μ μ' ∧
        μ'.val (mkN (.r ⟨t, ht⟩ 0)) = mkN (.r ⟨t, ht⟩ 0) := by
  intro t
  induction t with
  | zero =>
    intro ht μ hacc hpad hc0
    let j0 : Fin (nCln ψ) := ⟨0, ht⟩
    by_cases h01 : μ.val (mkN (.r j0 0)) = mkN (.r j0 1)
    · have h10 : μ.val (mkN (.r j0 1)) = mkN (.r j0 0) := by
        have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
      -- Every `c i` is matched inside `{c 0, c 1, c 2}`, so by parity some `c i` is single.
      have hc_in : ∀ i : Fin 3, ∃ l : Fin 3, μ.val (mkN (.c i)) = mkN (.c l) := by
        intro i
        rcases partner_cases_nonpad hm hk hacc hpad (.c i) with hself | ⟨v, hv, hmem⟩
        · exact ⟨i, hself⟩
        · fin_cases i
          · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with ((((((hEq | hEq) | hp) | hEq) | hp) | hEq) | hp)
            · cases hEq; exact ⟨1, hv⟩
            · cases hEq; exact absurd hv hc0
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exact ⟨2, hv⟩
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exfalso
              have := congrArg μ.val hv; rw [μ.property, h10] at this; cases this
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
            · cases hEq; exact ⟨2, hv⟩
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exact ⟨0, hv⟩
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exfalso
              have := congrArg μ.val hv; rw [μ.property, h10] at this; cases this
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
            · cases hEq; exact ⟨0, hv⟩
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exact ⟨1, hv⟩
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            · cases hEq; exfalso
              have := congrArg μ.val hv; rw [μ.property, h10] at this; cases this
            · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hex_sing : ∃ i : Fin 3, μ.val (mkN (.c i)) = mkN (.c i) := by
        rcases hc_in 0 with ⟨a, ha⟩
        rcases hc_in 1 with ⟨b, hb⟩
        rcases hc_in 2 with ⟨c, hc⟩
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases ha' with rfl | rfl | rfl
        · exact ⟨0, ha⟩
        · rcases hc' with rfl | rfl | rfl
          · exfalso; have := congrArg μ.val hc; rw [μ.property, ha] at this; cases this
          · exfalso
            have h10 : μ.val (mkN (.c 1)) = mkN (.c 0) := by
              have := congrArg μ.val ha; rw [μ.property] at this; exact this.symm
            have := congrArg μ.val hc; rw [μ.property, h10] at this; cases this
          · exact ⟨2, hc⟩
        · rcases hb' with rfl | rfl | rfl
          · exfalso; have := congrArg μ.val hb; rw [μ.property, ha] at this; cases this
          · exact ⟨1, hb⟩
          · exfalso
            have h20 : μ.val (mkN (.c 2)) = mkN (.c 0) := by
              have := congrArg μ.val ha; rw [μ.property] at this; exact this.symm
            have := congrArg μ.val hb; rw [μ.property, h20] at this; cases this
      rcases hex_sing with ⟨i, hci⟩
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j0 1)) (mkN (.c i)) := by
        change mkN (.c i) ∈ degCoNPPref ψ hm k hk (mkN (.r j0 1))
        fin_cases i <;> simp [degCoNPPref, r1Watch, j0]
      have hne : μ.val (mkN (.r j0 1)) ≠ mkN (.c i) := by rw [h10]; simp
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
          (mkN (.r j0 1)) (mkN (.c i)) := by
        refine ⟨hadj, hne, ?_, ?_⟩
        · rw [h10, rk_r1_r0_zero ψ hm hk j0 rfl]
          have := rk_r1_c_le ψ hm hk i
          exact Nat.le_trans (Nat.add_le_add_right this k) (by omega)
        · rw [hci]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      refine ⟨blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne,
        Relation.ReflTransGen.single ⟨hacc, _, _, hb, by simp [RelaySet, j0], by simp [RelaySet], rfl⟩, ?_⟩
      change blockingMoveFun μ (mkN (.r j0 1)) (mkN (.c i)) (mkN (.r j0 0)) = mkN (.r j0 0)
      rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl h10.symm)]
    · obtain ⟨μ', hr, hfin⟩ := make_r0_single_of_ne_r1 hm hk j0 hacc hpad h01
      exact ⟨μ', kReachableWithin_mono hm hk (by rintro _ ⟨a, rfl⟩; simp [RelaySet, j0]) hr, hfin⟩
  | succ t ih =>
    intro ht μ hacc hpad hc0
    let j : Fin (nCln ψ) := ⟨t + 1, ht⟩
    let jprev : Fin (nCln ψ) := ⟨t, by omega⟩
    by_cases h01 : μ.val (mkN (.r j 0)) = mkN (.r j 1)
    · obtain ⟨μ₁, hr₁, hprev_sing⟩ := ih (by omega) hacc hpad hc0
      have hnot0 : ¬ RelaySet t (@mkN ψ k (.r j 0)) := by simp [RelaySet, j]
      have hnot1 : ¬ RelaySet t (@mkN ψ k (.r j 1)) := by simp [RelaySet, j]
      have h1_01 : μ₁.val (mkN (.r j 0)) = mkN (.r j 1) :=
        kReachableWithin_preserves_pair hm hk hr₁ hnot0 hnot1 h01
      have h1_10 : μ₁.val (mkN (.r j 1)) = mkN (.r j 0) := by
        have := congrArg μ₁.val h1_01; rw [μ₁.property] at this; exact this.symm
      have hacc₁ := kReachableWithin_isAcceptable hm hk hacc hr₁
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 1)) (mkN (.r jprev 0)) := by
        change mkN (.r jprev 0) ∈ degCoNPPref ψ hm k hk (mkN (.r j 1))
        simp [degCoNPPref, r1Watch, j, jprev]
      have hne : μ₁.val (mkN (.r j 1)) ≠ mkN (.r jprev 0) := by rw [h1_10]; simp [j, jprev]
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
          (mkN (.r j 1)) (mkN (.r jprev 0)) := by
        refine ⟨hadj, hne, ?_, ?_⟩
        · have hjp : jprev = ⟨j.val - 1, by have := j.isLt; omega⟩ := by ext; simp [j, jprev]
          rw [h1_10, hjp, rk_r1_r0_pos ψ hm hk j (by simp [j]), rk_r1_prev ψ hm hk j (by simp [j])]; omega
        · rw [hprev_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      have hr₁' : KReachableWithin hm hk (RelaySet (t + 1)) μ μ₁ :=
        kReachableWithin_mono hm hk (fun v hv => by
          cases v with
          | inl u => cases u with
            | c _ => trivial
            | r l _ => exact Nat.le_succ_of_le hv
            | _ => exact hv
          | inr _ => exact hv) hr₁
      refine ⟨blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne,
        hr₁'.tail ⟨hacc₁, _, _, hb, by simp [RelaySet, j], by simp [RelaySet, jprev], rfl⟩, ?_⟩
      change blockingMoveFun μ₁ (mkN (.r j 1)) (mkN (.r jprev 0)) (mkN (.r j 0)) = mkN (.r j 0)
      rw [blockingMoveFun, if_neg (by simp), if_neg (by simp [j, jprev]), if_pos (Or.inl h1_10.symm)]
    · obtain ⟨μ', hr, hfin⟩ := make_r0_single_of_ne_r1 hm hk j hacc hpad h01
      exact ⟨μ', kReachableWithin_mono hm hk (by rintro _ ⟨a, rfl⟩; simp [RelaySet, j]) hr, hfin⟩

/-- Clean a literal vertex `lit y pol` to single when it is not matched to `x y`, using only
moves within `RelaySet (clnOfLit ψ y pol).val ∪ {lit y pol}`. -/
private theorem clean_lit_to_single (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (y : DROcc ψ) (pol : Bool) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hc0 : μ.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm))
    (hnex : μ.val (mkN (.lit y pol)) ≠ mkN (.x y)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachableWithin hm hk
        (fun v => RelaySet (clnOfLit ψ y pol).val v ∨ v = mkN (.lit y pol)) μ μ' ∧
      μ'.val (mkN (.lit y pol)) = mkN (.lit y pol) := by
  let j := clnOfLit ψ y pol
  let P : DegCoNPV ψ k → Prop := fun v => RelaySet j.val v ∨ v = mkN (.lit y pol)
  have hdrop : ∀ (μ₁ : Matching (DegCoNPV ψ k)),
      IsAcceptable (degCoNPGraph ψ hm hk) μ₁ → AllPadsLocked hm hk μ₁ →
      μ₁.val (mkN (.lit y pol)) = mkN (.r j 0) →
      ∃ μ' : Matching (DegCoNPV ψ k), KReachableWithin hm hk P μ₁ μ' ∧
        μ'.val (mkN (.lit y pol)) = mkN (.lit y pol) := by
    intro μ₁ hacc₁ hpad₁ hlr
    have hrl : μ₁.val (mkN (.r j 0)) = mkN (.lit y pol) := by
      have := congrArg μ₁.val hlr; rw [μ₁.property] at this; exact this.symm
    have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 0)) (mkN (.r j 3)) := by
      change mkN (.r j 3) ∈ degCoNPPref ψ hm k hk (mkN (.r j 0)); simp [degCoNPPref]
    have hne : μ₁.val (mkN (.r j 0)) ≠ mkN (.r j 3) := by rw [hrl]; simp
    have hr3 : (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (mkN (.r j 0)) + k ≤
        (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) (μ₁.val (mkN (.r j 3))) := by
      rcases partner_cases_nonpad hm hk hacc₁ hpad₁ (.r j 3) with hself | ⟨w, hw, hmem⟩
      · rw [hself]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((hEq | hp) | hEq) | hp)
        · cases hEq; exfalso
          have := congrArg μ₁.val hw; rw [μ₁.property, hrl] at this; cases this
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; rw [hw, rk_r3_r0, rk_r3_r2]; omega
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
    have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
        (mkN (.r j 0)) (mkN (.r j 3)) :=
      ⟨hadj, hne, by rw [rk_r0_r3, hrl, rk_r0_lit]; omega, hr3⟩
    refine ⟨blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne,
      Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, Or.inl (by simp [RelaySet]),
        Or.inl (by simp [RelaySet]), rfl⟩, ?_⟩
    change blockingMoveFun μ₁ (mkN (.r j 0)) (mkN (.r j 3)) (mkN (.lit y pol)) = mkN (.lit y pol)
    rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl hrl.symm)]
  rcases partner_cases_nonpad hm hk hacc hpad (.lit y pol) with hself | ⟨v, hv, hmem⟩
  · exact ⟨μ, Relation.ReflTransGen.refl, hself⟩
  · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((((hEq | hEq) | hp) | hocc) | hp)
    · cases hEq; exact hdrop μ hacc hpad hv
    · cases hEq; exact absurd hv hnex
    · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
    · -- `v` is some `L s ∈ litOccs y pol`
      have hv_L : ∃ s : ActiveSlot ψ, v = .L s := by
        cases pol <;> simp only [litOccs, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at hocc
        · exact ⟨_, hocc⟩
        · rcases hocc with h1 | h2
          · exact ⟨_, h1⟩
          · exact ⟨_, h2⟩
      rcases hv_L with ⟨s, rfl⟩
      obtain ⟨μ₁, hr₁, hr0_sing⟩ := make_r0_single hm hk j.val j.isLt hacc hpad hc0
      have hnot_lit : ¬ RelaySet j.val (@mkN ψ k (.lit y pol)) := by simp [RelaySet]
      have hnot_L : ¬ RelaySet j.val (@mkN ψ k (.L s)) := by simp [RelaySet]
      have h1_lit : μ₁.val (mkN (.lit y pol)) = mkN (.L s) :=
        kReachableWithin_preserves_pair hm hk hr₁ hnot_lit hnot_L hv
      have hacc₁ := kReachableWithin_isAcceptable hm hk hacc hr₁
      have hpad₁ := allPadsLocked_reachable hm hk hpad (kReachableWithin_to_kReachable hm hk hr₁)
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 0)) (mkN (.lit y pol)) :=
        (degCoNPGraph ψ hm hk).symm (by
          change mkN (.r j 0) ∈ degCoNPPref ψ hm k hk (mkN (.lit y pol)); simp [degCoNPPref, j])
      have hne : μ₁.val (mkN (.r j 0)) ≠ mkN (.lit y pol) := by rw [hr0_sing]; simp
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
          (mkN (.r j 0)) (mkN (.lit y pol)) := by
        refine ⟨hadj, hne, ?_, ?_⟩
        · rw [hr0_sing]; exact rk_nonpad_add_k_le_self hm hk hadj
        · rw [h1_lit, rk_lit_r0]; have := rk_lit_L_ge ψ hm hk y pol s hocc; omega
      let μ₂ := blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
      have hacc₂ := blockingMove_isAcceptable hacc₁ hadj hne
      have hpad₂ := allPadsLocked_step hm hk hpad₁ ⟨hacc₁, _, _, hb, rfl⟩
      have h2_lr : μ₂.val (mkN (.lit y pol)) = mkN (.r j 0) := by
        show blockingMoveFun μ₁ (mkN (.r j 0)) (mkN (.lit y pol)) (mkN (.lit y pol)) = mkN (.r j 0)
        simp [blockingMoveFun]
      obtain ⟨μ₃, hr₃, hfin⟩ := hdrop μ₂ hacc₂ hpad₂ h2_lr
      have hr₁' : KReachableWithin hm hk P μ μ₁ :=
        kReachableWithin_mono hm hk (fun _ h => Or.inl h) hr₁
      have hstep12 : KReachableWithin hm hk P μ₁ μ₂ :=
        Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, Or.inl (by simp [RelaySet]), Or.inr rfl, rfl⟩
      exact ⟨μ₃, (hr₁'.trans hstep12).trans hr₃, hfin⟩
    · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq


private theorem slotPar_eq_d1_or_d3 (s : ActiveSlot ψ) :
    (∃ cl, slotPar s = .d1 cl) ∨ (∃ cl, slotPar s = .d3 cl) := by
  cases s with
  | inl p =>
    rcases p with ⟨c, a⟩
    fin_cases a
    · exact Or.inr ⟨Sum.inl c, rfl⟩
    · exact Or.inr ⟨Sum.inl c, rfl⟩
    · exact Or.inl ⟨Sum.inl c, rfl⟩
  | inr p => exact Or.inr ⟨Sum.inr p.1, rfl⟩

/-- For any slot `s`, `L s` is adjacent to `lit (slotLit ψ s).1 (slotLit ψ s).2`. -/
private theorem adj_L_lit (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) (s : ActiveSlot ψ) :
    (degCoNPGraph ψ hm hk).Adj (mkN (.L s)) (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) := by
  change mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2) ∈ degCoNPPref ψ hm k hk (mkN (.L s))
  simp [degCoNPPref]

/-- Helper: freeing `slotPar s` from `L s` when `μ (lit ...) ≠ x ...`. -/
private theorem free_slotPar_from_L (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (s : ActiveSlot ψ) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hc0 : μ.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm))
    (hpar : μ.val (mkN (slotPar s)) = mkN (.L s))
    (hnex : μ.val (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ mkN (.x (slotLit ψ s).1)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      μ'.val (mkN (slotPar s)) = mkN (slotPar s) ∧
      μ'.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) ∧
      (∀ y pol, μ.val (mkN (.lit y pol)) ≠ mkN (.x y) → μ'.val (mkN (.lit y pol)) ≠ mkN (.x y)) := by
  let y := (slotLit ψ s).1
  let pol := (slotLit ψ s).2
  let P : DegCoNPV ψ k → Prop := fun v => RelaySet (clnOfLit ψ y pol).val v ∨ v = mkN (.lit y pol)
  obtain ⟨μ₁, hr₁, hlit_sing⟩ := clean_lit_to_single hm hk y pol hacc hpad hc0 hnex
  have hacc₁ := kReachableWithin_isAcceptable hm hk hacc hr₁
  have hnot_par : ¬ P (mkN (slotPar s)) := by
    rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [P, RelaySet, h]
  have hnot_L : ¬ P (mkN (.L s)) := by simp [P, RelaySet]
  have hnot_eRoot : ¬ P (mkN (eRoot ψ hm)) := by simp [P, RelaySet, eRoot]
  have hpar₁ : μ₁.val (mkN (slotPar s)) = mkN (.L s) :=
    kReachableWithin_preserves_pair hm hk hr₁ hnot_par hnot_L hpar
  have hL₁ : μ₁.val (mkN (.L s)) = mkN (slotPar s) := by
    have := congrArg μ₁.val hpar₁; rw [μ₁.property] at this; exact this.symm
  have hc0₁ : μ₁.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) := by
    intro h
    have h1 : μ₁.val (mkN (eRoot ψ hm)) = mkN (.c 0) := by
      have := congrArg μ₁.val h; rw [μ₁.property] at this; exact this.symm
    have h0 : μ.val (mkN (eRoot ψ hm)) ≠ mkN (.c 0) := fun heq =>
      hc0 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm)
    have hne_er : mkN (eRoot ψ hm) ≠ (@mkN ψ k (.c 0)) := by simp [eRoot]
    exact kReachableWithin_preserves_ne hm hk hr₁ hnot_eRoot hne_er h0 h1
  have hx_pres₁ : ∀ y' pol', μ.val (mkN (.lit y' pol')) ≠ mkN (.x y') →
      μ₁.val (mkN (.lit y' pol')) ≠ mkN (.x y') := by
    intro y' pol' hne heq
    have h0 : μ.val (mkN (.x y')) ≠ mkN (.lit y' pol') := fun h =>
      hne (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    have h1 : μ₁.val (mkN (.x y')) = mkN (.lit y' pol') := by
      have := congrArg μ₁.val heq; rw [μ₁.property] at this; exact this.symm
    have hnot_x : ¬ P (@mkN ψ k (.x y')) := by simp [P, RelaySet]
    exact kReachableWithin_preserves_ne hm hk hr₁ hnot_x (by simp) h0 h1
  have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.L s)) (mkN (.lit y pol)) := adj_L_lit hm hk s
  have hne : μ₁.val (mkN (.L s)) ≠ mkN (.lit y pol) := by
    rw [hL₁]; rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [h]
  have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
      (mkN (.L s)) (mkN (.lit y pol)) := by
    refine ⟨hadj, hne, ?_, ?_⟩
    · rw [rk_L_lit ψ hm hk s, hL₁, rk_L_par ψ hm hk s]; omega
    · rw [hlit_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
  let μ₂ := blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
  have hreach : KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ₂ :=
    (kReachableWithin_to_kReachable hm hk hr₁).tail ⟨hacc₁, _, _, hb, rfl⟩
  refine ⟨μ₂, hreach, ?_, ?_, ?_⟩
  · show blockingMoveFun μ₁ (mkN (.L s)) (mkN (.lit y pol)) (mkN (slotPar s)) = mkN (slotPar s)
    have h1 : mkN (slotPar s) ≠ (@mkN ψ k (.L s)) := by rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [h]
    have h2 : mkN (slotPar s) ≠ (@mkN ψ k (.lit y pol)) := by rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [h]
    rw [blockingMoveFun, if_neg h1, if_neg h2, if_pos (Or.inl hL₁.symm)]
  · intro heq
    have h1 : μ₂.val (mkN (eRoot ψ hm)) = mkN (.c 0) := by
      have := congrArg μ₂.val heq; rw [μ₂.property] at this; exact this.symm
    have hne1 : mkN (eRoot ψ hm) ≠ (@mkN ψ k (.L s)) := by simp [eRoot]
    have hne2 : mkN (eRoot ψ hm) ≠ (@mkN ψ k (.lit y pol)) := by simp [eRoot]
    have hne3 : mkN (eRoot ψ hm) ≠ μ₁.val (mkN (.L s)) := by
      rw [hL₁]; rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [eRoot, h]
    have hne4 : mkN (eRoot ψ hm) ≠ μ₁.val (mkN (.lit y pol)) := by
      rw [hlit_sing]; exact hne2
    rw [blockingMove_apply_other μ₁ _ _ hne1 hne2 hne3 hne4] at h1
    exact hc0₁ (by have := congrArg μ₁.val h1; rw [μ₁.property] at this; exact this.symm)
  · intro y' pol' hne' heq
    have h1 : μ₂.val (mkN (.x y')) = mkN (.lit y' pol') := by
      have := congrArg μ₂.val heq; rw [μ₂.property] at this; exact this.symm
    have hne1 : (@mkN ψ k (.x y')) ≠ mkN (.L s) := by simp
    have hne2 : (@mkN ψ k (.x y')) ≠ mkN (.lit y pol) := by simp
    have hne3 : (@mkN ψ k (.x y')) ≠ μ₁.val (mkN (.L s)) := by
      rw [hL₁]; rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [h]
    have hne4 : (@mkN ψ k (.x y')) ≠ μ₁.val (mkN (.lit y pol)) := by rw [hlit_sing]; simp
    rw [blockingMove_apply_other μ₁ _ _ hne1 hne2 hne3 hne4] at h1
    exact hx_pres₁ y' pol' hne' (by have := congrArg μ₁.val h1; rw [μ₁.property] at this; exact this.symm)

/-- Free a falsified clause `cl₀` so `μ' (e cl₀) ≠ d cl₀` (preserving `AllPadsLocked`). -/
private theorem free_clause_e (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (cl₀ : DRClauseId ψ) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hc0 : μ.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm))
    (hfals : ∀ s : ActiveSlot ψ, slotClause s = cl₀ →
      μ.val (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ mkN (.x (slotLit ψ s).1)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      μ'.val (mkN (.e cl₀)) ≠ mkN (.d cl₀) := by
  -- Step 1: free `d3 cl₀` from any `L s ∈ d3Top cl₀`.
  have hstep1 : ∃ μ₁ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ₁ ∧
      (μ₁.val (mkN (.d3 cl₀)) = mkN (.d3 cl₀) ∨ μ₁.val (mkN (.d3 cl₀)) = mkN (.d2 cl₀)) ∧
      μ₁.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) ∧
      (∀ s : ActiveSlot ψ, slotClause s = cl₀ →
        μ₁.val (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ mkN (.x (slotLit ψ s).1)) := by
    rcases partner_cases_nonpad hm hk hacc hpad (.d3 cl₀) with hself | ⟨v, hv, hmem⟩
    · exact ⟨μ, Relation.ReflTransGen.refl, Or.inl hself, hc0, hfals⟩
    · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((htop | hp) | hEq) | hp)
      · have hslot : ∃ s : ActiveSlot ψ, v = .L s ∧ slotClause s = cl₀ ∧ slotPar s = .d3 cl₀ := by
          cases cl₀ with
          | inl c =>
            simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop
            rcases htop with rfl | rfl
            · exact ⟨Sum.inl (c, ⟨0, by decide⟩), rfl, rfl, rfl⟩
            · exact ⟨Sum.inl (c, ⟨1, by decide⟩), rfl, rfl, rfl⟩
          | inr z =>
            simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop
            rcases htop with rfl | rfl
            · exact ⟨Sum.inr (z, ⟨0, by decide⟩), rfl, rfl, rfl⟩
            · exact ⟨Sum.inr (z, ⟨1, by decide⟩), rfl, rfl, rfl⟩
        rcases hslot with ⟨s, rfl, hscl, hspar⟩
        rw [← hspar] at hv
        obtain ⟨μ₁, hr₁, hsing, hc0₁, hx₁⟩ := free_slotPar_from_L hm hk s hacc hpad hc0 hv (hfals s hscl)
        rw [hspar] at hsing
        exact ⟨μ₁, hr₁, Or.inl hsing, hc0₁, fun s' hs' => hx₁ _ _ (hfals s' hs')⟩
      · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      · cases hEq; exact ⟨μ, Relation.ReflTransGen.refl, Or.inr hv, hc0, hfals⟩
      · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
  rcases hstep1 with ⟨μ₁, hr₁, hd3_1, hc0₁, hfals₁⟩
  have hacc₁ : IsAcceptable (degCoNPGraph ψ hm hk) μ₁ := by
    induction hr₁ with
    | refl => exact hacc
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  have hpad₁ := allPadsLocked_reachable hm hk hpad hr₁
  -- Step 2: if `μ₁ (d2 cl₀) = d1 cl₀`, pair `(d2 cl₀, d3 cl₀)` to free `d1 cl₀` from `d2 cl₀`.
  have hstep2 : ∃ μ₂ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁ μ₂ ∧
      μ₂.val (mkN (.d1 cl₀)) ≠ mkN (.d2 cl₀) ∧
      μ₂.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) ∧
      (∀ s : ActiveSlot ψ, slotClause s = cl₀ →
        μ₂.val (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ mkN (.x (slotLit ψ s).1)) := by
    by_cases h12 : μ₁.val (mkN (.d1 cl₀)) = mkN (.d2 cl₀)
    · have h21 : μ₁.val (mkN (.d2 cl₀)) = mkN (.d1 cl₀) := by
        have := congrArg μ₁.val h12; rw [μ₁.property] at this; exact this.symm
      have hd3_sing : μ₁.val (mkN (.d3 cl₀)) = mkN (.d3 cl₀) := by
        rcases hd3_1 with h | h
        · exact h
        · exfalso; have := congrArg μ₁.val h; rw [μ₁.property, h21] at this; cases this
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.d2 cl₀)) (mkN (.d3 cl₀)) := by
        change mkN (.d3 cl₀) ∈ degCoNPPref ψ hm k hk (mkN (.d2 cl₀)); simp [degCoNPPref]
      have hne : μ₁.val (mkN (.d2 cl₀)) ≠ mkN (.d3 cl₀) := by rw [h21]; simp
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
          (mkN (.d2 cl₀)) (mkN (.d3 cl₀)) := by
        refine ⟨hadj, hne, ?_, ?_⟩
        · rw [rk_d2_d3, h21, rk_d2_d1]; omega
        · rw [hd3_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      let μ₂ := blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
      refine ⟨μ₂, Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, rfl⟩, ?_, ?_, ?_⟩
      · have hsing1 : μ₂.val (mkN (.d1 cl₀)) = mkN (.d1 cl₀) := by
          show blockingMoveFun μ₁ (mkN (.d2 cl₀)) (mkN (.d3 cl₀)) (mkN (.d1 cl₀)) = mkN (.d1 cl₀)
          rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl h21.symm)]
        rw [hsing1]; simp
      · intro heq
        have hne3 : (@mkN ψ k (.c 0)) ≠ μ₁.val (mkN (.d2 cl₀)) := by rw [h21]; simp
        have hne4 : (@mkN ψ k (.c 0)) ≠ μ₁.val (mkN (.d3 cl₀)) := by rw [hd3_sing]; simp
        rw [blockingMove_apply_other μ₁ _ _ (by simp) (by simp) hne3 hne4] at heq
        exact hc0₁ heq
      · intro s hs heq
        have hne3 : (@mkN ψ k (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ μ₁.val (mkN (.d2 cl₀)) := by rw [h21]; simp
        have hne4 : (@mkN ψ k (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ μ₁.val (mkN (.d3 cl₀)) := by rw [hd3_sing]; simp
        rw [blockingMove_apply_other μ₁ _ _ (by simp) (by simp) hne3 hne4] at heq
        exact hfals₁ s hs heq
    · exact ⟨μ₁, Relation.ReflTransGen.refl, h12, hc0₁, hfals₁⟩
  rcases hstep2 with ⟨μ₂, hr₂, hd1_ne_d2, hc0₂, hfals₂⟩
  have hacc₂ : IsAcceptable (degCoNPGraph ψ hm hk) μ₂ := by
    induction hr₂ with
    | refl => exact hacc₁
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  have hpad₂ := allPadsLocked_reachable hm hk hpad₁ hr₂
  -- Step 3: free `d1 cl₀` from any `L s ∈ d1Top cl₀` (so `d1 cl₀ ∈ {d cl₀, self}`).
  have hstep3 : ∃ μ₃ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₂ μ₃ ∧
      (μ₃.val (mkN (.d1 cl₀)) = mkN (.d1 cl₀) ∨ μ₃.val (mkN (.d1 cl₀)) = mkN (.d cl₀)) := by
    rcases partner_cases_nonpad hm hk hacc₂ hpad₂ (.d1 cl₀) with hself | ⟨v, hv, hmem⟩
    · exact ⟨μ₂, Relation.ReflTransGen.refl, Or.inl hself⟩
    · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((htop | hp) | hEq) | hp)
      · cases cl₀ with
        | inl c =>
          simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop
          rcases htop with rfl | rfl
          · let s : ActiveSlot ψ := Sum.inl (c, ⟨2, by decide⟩)
            have hspar : slotPar s = .d1 (Sum.inl c) := rfl
            have hscl : slotClause s = Sum.inl c := rfl
            rw [← hspar] at hv
            obtain ⟨μ₃, hr₃, hsing, _, _⟩ := free_slotPar_from_L hm hk s hacc₂ hpad₂ hc0₂ hv (hfals₂ s hscl)
            rw [hspar] at hsing
            exact ⟨μ₃, hr₃, Or.inl hsing⟩
          · exact absurd hv hd1_ne_d2
        | inr z =>
          simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop
          subst htop; exact absurd hv hd1_ne_d2
      · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      · cases hEq; exact ⟨μ₂, Relation.ReflTransGen.refl, Or.inr hv⟩
      · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
  rcases hstep3 with ⟨μ₃, hr₃, hd1_3⟩
  have hacc₃ : IsAcceptable (degCoNPGraph ψ hm hk) μ₃ := by
    induction hr₃ with
    | refl => exact hacc₂
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  -- Step 4: if `μ₃ (e cl₀) = d cl₀`, then `d1 cl₀` is single, so step `(d cl₀, d1 cl₀)` frees `e cl₀`.
  by_cases hed : μ₃.val (mkN (.e cl₀)) = mkN (.d cl₀)
  · have hde : μ₃.val (mkN (.d cl₀)) = mkN (.e cl₀) := by
      have := congrArg μ₃.val hed; rw [μ₃.property] at this; exact this.symm
    have hd1_sing : μ₃.val (mkN (.d1 cl₀)) = mkN (.d1 cl₀) := by
      rcases hd1_3 with h | h
      · exact h
      · exfalso; have := congrArg μ₃.val h; rw [μ₃.property, hde] at this; cases this
    have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.d cl₀)) (mkN (.d1 cl₀)) := by
      change mkN (.d1 cl₀) ∈ degCoNPPref ψ hm k hk (mkN (.d cl₀)); simp [degCoNPPref]
    have hne : μ₃.val (mkN (.d cl₀)) ≠ mkN (.d1 cl₀) := by rw [hde]; simp
    have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₃
        (mkN (.d cl₀)) (mkN (.d1 cl₀)) := by
      refine ⟨hadj, hne, ?_, ?_⟩
      · rw [rk_d_d1, hde, rk_d_e]; omega
      · rw [hd1_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
    let μ₄ := blockingMove μ₃ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
    refine ⟨μ₄, ((hr₁.trans hr₂).trans hr₃).tail ⟨hacc₃, _, _, hb, rfl⟩, ?_⟩
    have he_sing : μ₄.val (mkN (.e cl₀)) = mkN (.e cl₀) := by
      show blockingMoveFun μ₃ (mkN (.d cl₀)) (mkN (.d1 cl₀)) (mkN (.e cl₀)) = mkN (.e cl₀)
      rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl hde.symm)]
    rw [he_sing]; simp
  · exact ⟨μ₃, (hr₁.trans hr₂).trans hr₃, hed⟩


/-- Chain-unlock predicate at index `i : Fin (numCl ψ)`: the chain output vertex at position `i`
is NOT matched to its locked partner (`d` if `i = 0`, `tg` if `i > 0`). -/
private def ChainUnlocked (i : Fin (numCl ψ))
    (μ : Matching (DegCoNPV ψ k)) : Prop :=
  if h0 : i.val = 0 then
    μ.val (mkN (.e (finToCl ψ i))) ≠ mkN (.d (finToCl ψ i))
  else
    μ.val (mkN (.tout ⟨i.val - 1, by dsimp [numGates]; have := i.isLt; omega⟩)) ≠
      mkN (.tg ⟨i.val - 1, by dsimp [numGates]; have := i.isLt; omega⟩)

/-- From `μ (e (finToCl ψ i₀)) ≠ d (finToCl ψ i₀)`, unlock the chain at `i₀` in 0 or 1 step. -/
private theorem chainUnlocked_of_e_ne_d (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (i₀ : Fin (numCl ψ)) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (he : μ.val (mkN (.e (finToCl ψ i₀))) ≠ mkN (.d (finToCl ψ i₀))) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      ChainUnlocked i₀ μ' := by
  by_cases h0 : i₀.val = 0
  · exact ⟨μ, Relation.ReflTransGen.refl, by simp [ChainUnlocked, h0, he]⟩
  · let t : Fin (numGates ψ) := ⟨i₀.val - 1, by dsimp [numGates]; have := i₀.isLt; omega⟩
    have hi_eq : (⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩ : Fin (numCl ψ)) = i₀ := by
      ext; simp [t]; omega
    by_cases htg : μ.val (mkN (.tg t)) = mkN (.tout t)
    · -- `e (finToCl ψ i₀)` has non-pad neighbors `parentE` (= `tg t`.) and `d`; neither is its partner, so it is single.
      have hparE : parentE ψ hm (finToCl ψ i₀) = .tg t := by
        simp only [parentE, clToFin_finToCl, h0, ↓reduceIte]; rfl
      have he_sing : μ.val (mkN (.e (finToCl ψ i₀))) = mkN (.e (finToCl ψ i₀)) := by
        rcases partner_cases_nonpad hm hk hacc hpad (.e (finToCl ψ i₀)) with hself | ⟨v, hv, hmem⟩
        · exact hself
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((hEq | hEq) | hp)
          · cases hEq; rw [hparE] at hv
            exfalso; have := congrArg μ.val hv; rw [μ.property, htg] at this; cases this
          · cases hEq; exact absurd hv he
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.tg t)) (mkN (.e (finToCl ψ i₀))) := by
        change mkN (.e (finToCl ψ i₀)) ∈ degCoNPPref ψ hm k hk (mkN (.tg t))
        rw [← hi_eq]; simp [degCoNPPref]
      have hne : μ.val (mkN (.tg t)) ≠ mkN (.e (finToCl ψ i₀)) := by rw [htg]; simp
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
          (mkN (.tg t)) (mkN (.e (finToCl ψ i₀))) := by
        refine ⟨hadj, hne, ?_, ?_⟩
        · rw [htg, rk_tg_tout, ← hi_eq, rk_tg_ro]; omega
        · rw [he_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
      let μ' := blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
      refine ⟨μ', Relation.ReflTransGen.single ⟨hacc, _, _, hb, rfl⟩, ?_⟩
      simp only [ChainUnlocked, h0, ↓reduceDIte]
      have htout_sing : μ'.val (mkN (.tout t)) = mkN (.tout t) := by
        show blockingMoveFun μ (mkN (.tg t)) (mkN (.e (finToCl ψ i₀))) (mkN (.tout t)) = mkN (.tout t)
        rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl htg.symm)]
      rw [htout_sing]; simp
    · refine ⟨μ, Relation.ReflTransGen.refl, ?_⟩
      simp only [ChainUnlocked, h0, ↓reduceDIte]
      intro h; exact htg (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)

/-- Advance `ChainUnlocked` one gate forward along the linear AND-chain (`t → t + 1`). -/
private theorem chainUnlocked_step (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (t : Fin (numGates ψ)) {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hun : ChainUnlocked ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩ μ) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      ChainUnlocked ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩ μ' := by
  let lo : NonPadCo ψ := chainOut ψ hm ⟨t.val, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩
  by_cases htg : μ.val (mkN (.tg t)) = mkN (.tout t)
  · have hlo_sing : μ.val (mkN lo) = mkN lo := by
      dsimp only [lo, chainOut]
      by_cases h0 : t.val = 0
      · simp only [h0, ↓reduceDIte]
        simp only [ChainUnlocked, h0, ↓reduceDIte] at hun
        have hparE : parentE ψ hm (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩) = .tg t := by
          simp only [parentE, clToFin_finToCl, ↓reduceIte]
          congr 1; ext; exact h0.symm
        rcases partner_cases_nonpad hm hk hacc hpad (.e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)) with hself | ⟨v, hv, hmem⟩
        · exact hself
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((hEq | hEq) | hp)
          · cases hEq; rw [hparE] at hv
            exfalso; have := congrArg μ.val hv; rw [μ.property, htg] at this; cases this
          · cases hEq; exact absurd hv hun
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      · simp only [h0, ↓reduceDIte]
        simp only [ChainUnlocked, h0, ↓reduceDIte] at hun
        let tprev : Fin (numGates ψ) := ⟨t.val - 1, by dsimp [numGates]; have := t.isLt; dsimp [numGates] at this; omega⟩
        have hparT : parentTout ψ tprev = .tg t := by
          unfold parentTout
          have hlt : tprev.val + 1 < numGates ψ := by dsimp [tprev]; have := t.isLt; omega
          simp only [hlt, ↓reduceDIte]
          congr 1; ext; dsimp [tprev]; omega
        rcases partner_cases_nonpad hm hk hacc hpad (.tout tprev) with hself | ⟨v, hv, hmem⟩
        · exact hself
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((hEq | hEq) | hp)
          · cases hEq; rw [hparT] at hv
            exfalso; have := congrArg μ.val hv; rw [μ.property, htg] at this
            have hfin := NonPadCo.tout.inj (Sum.inl.inj this)
            have hv' := congrArg Fin.val hfin; dsimp [tprev] at hv'; omega
          · cases hEq; exact absurd hv hun
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
    have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.tg t)) (mkN lo) := by
      change mkN lo ∈ degCoNPPref ψ hm k hk (mkN (.tg t)); simp [degCoNPPref, lo]
    have hne : μ.val (mkN (.tg t)) ≠ mkN lo := by
      rw [htg]; dsimp only [lo, chainOut]; split_ifs with h0
      · simp
      · intro h; have hfin := NonPadCo.tout.inj (Sum.inl.inj h)
        have hv' := congrArg Fin.val hfin; dsimp at hv'; omega
    have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
        (mkN (.tg t)) (mkN lo) := by
      refine ⟨hadj, hne, ?_, ?_⟩
      · rw [htg, rk_tg_tout, rk_tg_lo]; omega
      · rw [hlo_sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
    let μ' := blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
    refine ⟨μ', Relation.ReflTransGen.single ⟨hacc, _, _, hb, rfl⟩, ?_⟩
    simp only [ChainUnlocked, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    have htout_sing : μ'.val (mkN (.tout t)) = mkN (.tout t) := by
      show blockingMoveFun μ (mkN (.tg t)) (mkN lo) (mkN (.tout t)) = mkN (.tout t)
      have hne_lo : (@mkN ψ k (.tout t)) ≠ mkN lo := by
        dsimp only [lo, chainOut]; split_ifs with h0
        · simp
        · intro h; have hfin := NonPadCo.tout.inj (Sum.inl.inj h)
          have hv' := congrArg Fin.val hfin; dsimp at hv'; omega
      rw [blockingMoveFun, if_neg (by simp), if_neg hne_lo, if_pos (Or.inl htg.symm)]
    rw [htout_sing]; simp
  · refine ⟨μ, Relation.ReflTransGen.refl, ?_⟩
    simp only [ChainUnlocked, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    intro h; exact htg (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)

/-- Walk `ChainUnlocked` from any `i₀` up to the last index `numCl ψ - 1`, unlocking `eRoot`. -/
private theorem walk_chain_to_eRoot (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (i : Fin (numCl ψ)), numCl ψ - 1 - i.val = d →
      ∀ {μ : Matching (DegCoNPV ψ k)},
        IsAcceptable (degCoNPGraph ψ hm hk) μ → AllPadsLocked hm hk μ →
        ChainUnlocked i μ →
        ∃ μ' : Matching (DegCoNPV ψ k),
          KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
          μ'.val (mkN (eRoot ψ hm)) ≠ mkN (.tg ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro i hi μ _ _ hun
    have hlast : i.val = numCl ψ - 1 := by have := i.isLt; omega
    have hpos : ¬ i.val = 0 := by rw [hlast]; dsimp [numCl]; omega
    simp only [ChainUnlocked, hpos, ↓reduceDIte] at hun
    refine ⟨μ, Relation.ReflTransGen.refl, ?_⟩
    have hidx : (⟨i.val - 1, by dsimp [numGates]; have := i.isLt; omega⟩ : Fin (numGates ψ)) =
        ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ := by
      ext; dsimp [numGates, numCl] at hlast ⊢; omega
    rw [hidx] at hun; exact hun
  | succ d ih =>
    intro i hi μ hacc hpad hun
    have hlt : i.val < numGates ψ := by dsimp [numGates]; have := i.isLt; omega
    let t : Fin (numGates ψ) := ⟨i.val, hlt⟩
    obtain ⟨μ₁, hr₁, hun₁⟩ := chainUnlocked_step hm hk t hacc hpad hun
    have hacc₁ : IsAcceptable (degCoNPGraph ψ hm hk) μ₁ := by
      induction hr₁ with
      | refl => exact hacc
      | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
    have hpad₁ := allPadsLocked_reachable hm hk hpad hr₁
    obtain ⟨μ₂, hr₂, hfin⟩ := ih ⟨t.val + 1, by dsimp [numCl]; have := t.isLt; dsimp [numGates, numCl] at this; omega⟩
      (by dsimp [t]; omega) hacc₁ hpad₁ hun₁
    exact ⟨μ₂, hr₁.trans hr₂, hfin⟩

/-- Once `eRoot` is free from its gate vertex, reach `μ' (c 0) = eRoot` in at most 2 steps. -/
private theorem escape_c0_from_eRoot (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (heRoot : μ.val (mkN (eRoot ψ hm)) ≠ mkN (.tg ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      μ'.val (mkN (.c 0)) = mkN (eRoot ψ hm) := by
  let tlast : Fin (numGates ψ) := ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩
  have hpar : parentTout ψ tlast = .c 0 := by
    unfold parentTout
    have hnot : ¬ tlast.val + 1 < numGates ψ := by dsimp [tlast, numGates, numCl]; omega
    simp [hnot]
  have her_cases : μ.val (mkN (eRoot ψ hm)) = mkN (.c 0) ∨ μ.val (mkN (eRoot ψ hm)) = mkN (eRoot ψ hm) := by
    rcases partner_cases_nonpad hm hk hacc hpad (eRoot ψ hm) with hself | ⟨v, hv, hmem⟩
    · exact Or.inr hself
    · dsimp only [eRoot] at hv hmem
      simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((hEq | hEq) | hp)
      · cases hEq; rw [hpar] at hv; exact Or.inl hv
      · cases hEq; exact absurd hv heRoot
      · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
  rcases her_cases with hdone | hsing
  · exact ⟨μ, Relation.ReflTransGen.refl, by have := congrArg μ.val hdone; rw [μ.property] at this; exact this.symm⟩
  · -- `eRoot` is single; helper when `μ₁ (c 0) ≠ c 1` and `μ₁ (eRoot) = eRoot`:
    have hpair : ∀ (μ₁ : Matching (DegCoNPV ψ k)),
        IsAcceptable (degCoNPGraph ψ hm hk) μ₁ → AllPadsLocked hm hk μ₁ →
        μ₁.val (mkN (eRoot ψ hm)) = mkN (eRoot ψ hm) →
        μ₁.val (mkN (.c 0)) ≠ mkN (.c 1) →
        ∃ μ' : Matching (DegCoNPV ψ k),
          KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁ μ' ∧
          μ'.val (mkN (.c 0)) = mkN (eRoot ψ hm) := by
      intro μ₁ hacc₁ hpad₁ hsing₁ hne1
      have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 0)) (mkN (eRoot ψ hm)) := by
        change mkN (eRoot ψ hm) ∈ degCoNPPref ψ hm k hk (mkN (.c 0)); simp [degCoNPPref]
      have hne : μ₁.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) := by
        intro h; have := congrArg μ₁.val h; rw [μ₁.property, hsing₁] at this; cases this
      have hr0 : (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (mkN (eRoot ψ hm)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) (μ₁.val (mkN (.c 0))) := by
        rcases partner_cases_nonpad hm hk hacc₁ hpad₁ (.c 0) with hself | ⟨v, hv, hmem⟩
        · rw [hself]; exact rk_nonpad_add_k_le_self hm hk hadj
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((((((hEq | hEq) | hp) | hEq) | hp) | hEq) | hp)
          · cases hEq; exact absurd hv hne1
          · cases hEq; exact absurd hv hne
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hv, rk_c0_eRoot, rk_c0_c2]; omega
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hv, rk_c0_eRoot, rk_c0_r1]; omega
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
          (mkN (.c 0)) (mkN (eRoot ψ hm)) :=
        ⟨hadj, hne, hr0, by rw [hsing₁]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)⟩
      refine ⟨blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne,
        Relation.ReflTransGen.single ⟨hacc₁, _, _, hb, rfl⟩, ?_⟩
      show blockingMoveFun μ₁ (mkN (.c 0)) (mkN (eRoot ψ hm)) (mkN (.c 0)) = mkN (eRoot ψ hm)
      simp [blockingMoveFun]
    by_cases h01 : μ.val (mkN (.c 0)) = mkN (.c 1)
    · have h10 : μ.val (mkN (.c 1)) = mkN (.c 0) := by
        have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
      have hadj12 : (degCoNPGraph ψ hm hk).Adj (mkN (.c 1)) (mkN (.c 2)) := by
        change mkN (.c 2) ∈ degCoNPPref ψ hm k hk (mkN (.c 1)); simp [degCoNPPref]
      have hne12 : μ.val (mkN (.c 1)) ≠ mkN (.c 2) := by rw [h10]; simp
      have hr2 : (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.c 1)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (μ.val (mkN (.c 2))) := by
        rcases partner_cases_nonpad hm hk hacc hpad (.c 2) with hself | ⟨v, hv, hmem⟩
        · rw [hself]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj12)
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
          · cases hEq; exfalso; have := congrArg μ.val hv; rw [μ.property, h01] at this; cases this
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; exfalso; have := congrArg μ.val hv; rw [μ.property, h10] at this; cases this
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hv, rk_c2_c1, rk_c2_r1]; omega
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hb12 : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
          (mkN (.c 1)) (mkN (.c 2)) :=
        ⟨hadj12, hne12, by rw [h10, rk_c1_c2, rk_c1_c0]; omega, hr2⟩
      let μ₁ := blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj12) hne12
      have hacc₁ := blockingMove_isAcceptable hacc hadj12 hne12
      have hpad₁ := allPadsLocked_step hm hk hpad ⟨hacc, _, _, hb12, rfl⟩
      have hsing₁ : μ₁.val (mkN (eRoot ψ hm)) = mkN (eRoot ψ hm) := by
        have hne_a : mkN (eRoot ψ hm) ≠ (@mkN ψ k (.c 1)) := by simp [eRoot]
        have hne_b : mkN (eRoot ψ hm) ≠ (@mkN ψ k (.c 2)) := by simp [eRoot]
        have hne_ma : mkN (eRoot ψ hm) ≠ μ.val (mkN (.c 1)) := by rw [h10]; simp [eRoot]
        have hne_mb : mkN (eRoot ψ hm) ≠ μ.val (mkN (.c 2)) := fun h => by
          have := congrArg μ.val h; rw [μ.property, hsing] at this; exact hne_b this
        rw [blockingMove_apply_other μ _ _ hne_a hne_b hne_ma hne_mb, hsing]
      have h0sing : μ₁.val (mkN (.c 0)) = mkN (.c 0) := by
        show blockingMoveFun μ (mkN (.c 1)) (mkN (.c 2)) (mkN (.c 0)) = mkN (.c 0)
        rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl h10.symm)]
      obtain ⟨μ₂, hr₂, hfin⟩ := hpair μ₁ hacc₁ hpad₁ hsing₁ (by rw [h0sing]; simp)
      exact ⟨μ₂, Relation.ReflTransGen.head ⟨hacc, _, _, hb12, rfl⟩ hr₂, hfin⟩
    · exact hpair μ hacc hpad hsing h01

/-- **Stage 3**: If `¬ Exact21Satisfiable ψ`, from any acceptable matching with `AllPadsLocked`,
reach a matching with `μ' (c 0) = eRoot ψ hm`. -/
private theorem stage3_unsat_escape_c0 (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (hunsat : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ)
    {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      μ'.val (mkN (.c 0)) = mkN (eRoot ψ hm) := by
  classical
  by_cases hc0 : μ.val (mkN (.c 0)) = mkN (eRoot ψ hm)
  · exact ⟨μ, Relation.ReflTransGen.refl, hc0⟩
  · -- Extract truth assignment `β` from matched `x y` edges; since `ψ` is UNSAT, some clause `cl₀` is falsified.
    let β : DROcc ψ → Bool := fun y => decide (μ.val (mkN (.x y)) = mkN (.lit y true))
    have hnot_sat : ¬ ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y pol,
        Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol :=
      fun h => hunsat ⟨β, h⟩
    push_neg at hnot_sat
    rcases hnot_sat with ⟨cl₀, hcl₀⟩
    have hfals : ∀ s : ActiveSlot ψ, slotClause s = cl₀ →
        μ.val (mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2)) ≠ mkN (.x (slotLit ψ s).1) := by
      intro s hs hEq
      have hx : μ.val (mkN (.x (slotLit ψ s).1)) = mkN (.lit (slotLit ψ s).1 (slotLit ψ s).2) := by
        have := congrArg μ.val hEq; rw [μ.property] at this; exact this.symm
      have hcl_lit : Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl₀ (slotPos s) =
          some ((slotLit ψ s).1, (slotLit ψ s).2) := by
        subst hs
        cases s with
        | inl p => rfl
        | inr p =>
          rcases p with ⟨z, a⟩
          fin_cases a <;> rfl
      have hne_β : β (slotLit ψ s).1 ≠ (slotLit ψ s).2 :=
        hcl₀ (slotPos s) (slotLit ψ s).1 (slotLit ψ s).2 hcl_lit
      cases hpol : (slotLit ψ s).2 with
      | true =>
        rw [hpol] at hx hne_β
        exact hne_β (by simp [β, hx])
      | false =>
        rw [hpol] at hx hne_β
        have hnt : μ.val (mkN (.x (slotLit ψ s).1)) ≠ mkN (.lit (slotLit ψ s).1 true) := by
          rw [hx]; simp
        exact hne_β (by simp [β, hnt])
    obtain ⟨μ₁, hr₁, he1⟩ := free_clause_e hm hk cl₀ hacc hpad hc0 hfals
    have hacc₁ : IsAcceptable (degCoNPGraph ψ hm hk) μ₁ := by
      induction hr₁ with
      | refl => exact hacc
      | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
    have hpad₁ := allPadsLocked_reachable hm hk hpad hr₁
    let i₀ := clToFin ψ cl₀
    have hfin_cl : finToCl ψ i₀ = cl₀ := finToCl_clToFin ψ cl₀
    rw [← hfin_cl] at he1
    obtain ⟨μ₂, hr₂, hun2⟩ := chainUnlocked_of_e_ne_d hm hk i₀ hacc₁ hpad₁ he1
    have hacc₂ : IsAcceptable (degCoNPGraph ψ hm hk) μ₂ := by
      induction hr₂ with
      | refl => exact hacc₁
      | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
    have hpad₂ := allPadsLocked_reachable hm hk hpad₁ hr₂
    obtain ⟨μ₃, hr₃, heRoot3⟩ := walk_chain_to_eRoot hm hk (numCl ψ - 1 - i₀.val) i₀ rfl hacc₂ hpad₂ hun2
    have hacc₃ : IsAcceptable (degCoNPGraph ψ hm hk) μ₃ := by
      induction hr₃ with
      | refl => exact hacc₂
      | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
    have hpad₃ := allPadsLocked_reachable hm hk hpad₂ hr₃
    obtain ⟨μ₄, hr₄, hc04⟩ := escape_c0_from_eRoot hm hk hacc₃ hpad₃ heRoot3
    exact ⟨μ₄, ((hr₁.trans hr₂).trans hr₃).trans hr₄, hc04⟩


/-- Stage-4 locked invariant: all pads locked, `c 0 ↔ eRoot`, `c 1 ↔ c 2`, and every reset
gadget `r j` locked in `(r j 0 ↔ r j 1, r j 2 ↔ r j 3)`. -/
private def LockedInv (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) (μ : Matching (DegCoNPV ψ k)) : Prop :=
  AllPadsLocked hm hk μ ∧
  μ.val (mkN (.c 0)) = mkN (eRoot ψ hm) ∧
  μ.val (mkN (.c 1)) = mkN (.c 2) ∧
  (∀ j : Fin (nCln ψ), μ.val (mkN (.r j 0)) = mkN (.r j 1) ∧ μ.val (mkN (.r j 2)) = mkN (.r j 3))

/-- From `AllPadsLocked` and `μ (c 0) = eRoot`, lock `(c 1, c 2)` and all reset gadgets `r j`
to establish `LockedInv`. -/
private theorem stage4_reach_locked (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)}
    (hacc : IsAcceptable (degCoNPGraph ψ hm hk) μ) (hpad : AllPadsLocked hm hk μ)
    (hc0 : μ.val (mkN (.c 0)) = mkN (eRoot ψ hm)) :
    ∃ μ' : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ' ∧
      LockedInv hm hk μ' := by
  -- Step 1: lock `(c 1, c 2)` in 0 or 1 step without disturbing `c 0 ↔ eRoot`.
  have hlock12 : ∃ μ₁ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ μ₁ ∧
      μ₁.val (mkN (.c 0)) = mkN (eRoot ψ hm) ∧
      μ₁.val (mkN (.c 1)) = mkN (.c 2) := by
    by_cases h12 : μ.val (mkN (.c 1)) = mkN (.c 2)
    · exact ⟨μ, Relation.ReflTransGen.refl, hc0, h12⟩
    · have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 1)) (mkN (.c 2)) := by
        change mkN (.c 2) ∈ degCoNPPref ψ hm k hk (mkN (.c 1)); simp [degCoNPPref]
      have hr1 : (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (mkN (.c 2)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.c 1)) (μ.val (mkN (.c 1))) := by
        rcases partner_cases_nonpad hm hk hacc hpad (.c 1) with hself | ⟨v, hv, hmem⟩
        · rw [hself]; exact rk_nonpad_add_k_le_self hm hk hadj
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
          · cases hEq; exact absurd hv h12
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; exfalso
            have := congrArg μ.val hv; rw [μ.property, hc0] at this; simp [eRoot] at this
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hv, rk_c1_c2, rk_c1_r1]; omega
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hr2 : (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (mkN (.c 1)) + k ≤
          (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) (μ.val (mkN (.c 2))) := by
        rcases partner_cases_nonpad hm hk hacc hpad (.c 2) with hself | ⟨v, hv, hmem⟩
        · rw [hself]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)
        · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
          · cases hEq; exfalso
            have := congrArg μ.val hv; rw [μ.property, hc0] at this; simp [eRoot] at this
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; exfalso
            exact h12 (by have := congrArg μ.val hv; rw [μ.property] at this; exact this.symm)
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          · cases hEq; rw [hv, rk_c2_c1, rk_c2_r1]; omega
          · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ
          (mkN (.c 1)) (mkN (.c 2)) := ⟨hadj, h12, hr1, hr2⟩
      let μ₁ := blockingMove μ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) h12
      refine ⟨μ₁, Relation.ReflTransGen.single ⟨hacc, _, _, hb, rfl⟩, ?_, ?_⟩
      · have hne3 : (@mkN ψ k (.c 0)) ≠ μ.val (mkN (.c 1)) := fun h => by
          have := congrArg μ.val h; rw [μ.property, hc0] at this; simp [eRoot] at this
        have hne4 : (@mkN ψ k (.c 0)) ≠ μ.val (mkN (.c 2)) := fun h => by
          have := congrArg μ.val h; rw [μ.property, hc0] at this; simp [eRoot] at this
        rw [blockingMove_apply_other μ _ _ (by simp) (by simp) hne3 hne4, hc0]
      · show blockingMoveFun μ (mkN (.c 1)) (mkN (.c 2)) (mkN (.c 1)) = mkN (.c 2)
        simp [blockingMoveFun]
  rcases hlock12 with ⟨μ₁, hr₁, hc0₁, hc12₁⟩
  -- Step 2: lock reset gadgets `r 0, r 1, ..., r (nCln ψ - 1)` in order.
  have hlock_r : ∀ (t : ℕ), t ≤ nCln ψ →
      ∃ μ₂ : Matching (DegCoNPV ψ k),
        KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁ μ₂ ∧
        μ₂.val (mkN (.c 0)) = mkN (eRoot ψ hm) ∧
        μ₂.val (mkN (.c 1)) = mkN (.c 2) ∧
        (∀ j : Fin (nCln ψ), j.val < t →
          μ₂.val (mkN (.r j 0)) = mkN (.r j 1) ∧ μ₂.val (mkN (.r j 2)) = mkN (.r j 3)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨μ₁, Relation.ReflTransGen.refl, hc0₁, hc12₁, fun j hj => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨μ₂, hr₂, hc0₂, hc12₂, hprev⟩ := ih (by omega)
      have hacc₂ : IsAcceptable (degCoNPGraph ψ hm hk) μ₂ := by
        have h12 := hr₁.trans hr₂
        induction h12 with
        | refl => exact hacc
        | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
      have hpad₂ := allPadsLocked_reachable hm hk hpad (hr₁.trans hr₂)
      let j : Fin (nCln ψ) := ⟨t, ht⟩
      let Pj : DegCoNPV ψ k → Prop := fun v => ∃ a : Fin 4, v = mkN (.r j a)
      -- Helper: lock `r j` using only edges inside `{r j 0..3}`.
      have hlock_one : ∃ μ₃ : Matching (DegCoNPV ψ k),
          KReachableWithin hm hk Pj μ₂ μ₃ ∧
          μ₃.val (mkN (.r j 0)) = mkN (.r j 1) ∧ μ₃.val (mkN (.r j 2)) = mkN (.r j 3) := by
        -- Sub-helper: from `μa (r j 0) = r j 1`, lock `(r j 2, r j 3)` in 0 or 1 step inside `Pj`.
        have hpair23_of_01 : ∀ (μa : Matching (DegCoNPV ψ k)),
            IsAcceptable (degCoNPGraph ψ hm hk) μa → AllPadsLocked hm hk μa →
            μa.val (mkN (.r j 0)) = mkN (.r j 1) →
            ∃ μb : Matching (DegCoNPV ψ k), KReachableWithin hm hk Pj μa μb ∧
              μb.val (mkN (.r j 0)) = mkN (.r j 1) ∧ μb.val (mkN (.r j 2)) = mkN (.r j 3) := by
          intro μa hacca hpada h01a
          by_cases h23 : μa.val (mkN (.r j 2)) = mkN (.r j 3)
          · exact ⟨μa, Relation.ReflTransGen.refl, h01a, h23⟩
          · have h10a : μa.val (mkN (.r j 1)) = mkN (.r j 0) := by
              have := congrArg μa.val h01a; rw [μa.property] at this; exact this.symm
            have h2sing : μa.val (mkN (.r j 2)) = mkN (.r j 2) := by
              rcases partner_cases_nonpad hm hk hacca hpada (.r j 2) with hself | ⟨v, hv, hmem⟩
              · exact hself
              · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (((((hEq | hp) | hEq) | hp) | hEq) | hp)
                · cases hEq; exact absurd hv h23
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
                · cases hEq; exfalso; have := congrArg μa.val hv; rw [μa.property, h01a] at this; cases this
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
                · cases hEq; exfalso; have := congrArg μa.val hv; rw [μa.property, h10a] at this; cases this
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            have h3sing : μa.val (mkN (.r j 3)) = mkN (.r j 3) := by
              rcases partner_cases_nonpad hm hk hacca hpada (.r j 3) with hself | ⟨v, hv, hmem⟩
              · exact hself
              · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (((hEq | hp) | hEq) | hp)
                · cases hEq; exfalso; have := congrArg μa.val hv; rw [μa.property, h01a] at this; cases this
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
                · cases hEq; exfalso
                  exact h23 (by have := congrArg μa.val hv; rw [μa.property] at this; exact this.symm)
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 2)) (mkN (.r j 3)) := by
              change mkN (.r j 3) ∈ degCoNPPref ψ hm k hk (mkN (.r j 2)); simp [degCoNPPref]
            have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μa
                (mkN (.r j 2)) (mkN (.r j 3)) :=
              ⟨hadj, h23, by rw [h2sing]; exact rk_nonpad_add_k_le_self hm hk hadj,
                by rw [h3sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)⟩
            let μb := blockingMove μa ((degCoNPGraph ψ hm hk).ne_of_adj hadj) h23
            refine ⟨μb, Relation.ReflTransGen.single ⟨hacca, _, _, hb, ⟨2, rfl⟩, ⟨3, rfl⟩, rfl⟩, ?_, ?_⟩
            · have hne3 : (@mkN ψ k (.r j 0)) ≠ μa.val (mkN (.r j 2)) := by rw [h2sing]; simp
              have hne4 : (@mkN ψ k (.r j 0)) ≠ μa.val (mkN (.r j 3)) := by rw [h3sing]; simp
              rw [blockingMove_apply_other μa _ _ (by simp) (by simp) hne3 hne4, h01a]
            · show blockingMoveFun μa (mkN (.r j 2)) (mkN (.r j 3)) (mkN (.r j 2)) = mkN (.r j 3)
              simp [blockingMoveFun]
        by_cases h01 : μ₂.val (mkN (.r j 0)) = mkN (.r j 1)
        · exact hpair23_of_01 μ₂ hacc₂ hpad₂ h01
        · -- Make `r j 0` single inside `Pj`.
          obtain ⟨μa, hra, h0sing⟩ := make_r0_single_of_ne_r1 hm hk j hacc₂ hpad₂ h01
          have hacca := kReachableWithin_isAcceptable hm hk hacc₂ hra
          have hpada := allPadsLocked_reachable hm hk hpad₂ (kReachableWithin_to_kReachable hm hk hra)
          -- Note `c 0..2` and all `r l` with `l < t` were NOT touched by `hra`.
          have h1_not_watch : ∀ w, w ∈ r1Watch ψ k j → μa.val (mkN (.r j 1)) ≠ w := by
            intro w hw hEq
            unfold r1Watch at hw; split_ifs at hw with h0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · have hc0a : μa.val (mkN (.c 0)) = mkN (eRoot ψ hm) :=
                  kReachableWithin_preserves_pair hm hk hra (by rintro ⟨a, h⟩; cases h) (by rintro ⟨a, h⟩; simp [eRoot] at h) hc0₂
                have := congrArg μa.val hEq; rw [μa.property, hc0a] at this; simp [eRoot] at this
              · have hc1a : μa.val (mkN (.c 1)) = mkN (.c 2) :=
                  kReachableWithin_preserves_pair hm hk hra (by rintro ⟨a, h⟩; cases h) (by rintro ⟨a, h⟩; cases h) hc12₂
                have := congrArg μa.val hEq; rw [μa.property, hc1a] at this; cases this
              · have hc2a : μa.val (mkN (.c 2)) = mkN (.c 1) := by
                  have hc2₂ : μ₂.val (mkN (.c 2)) = mkN (.c 1) := by
                    have := congrArg μ₂.val hc12₂; rw [μ₂.property] at this; exact this.symm
                  exact kReachableWithin_preserves_pair hm hk hra (by rintro ⟨a, h⟩; cases h) (by rintro ⟨a, h⟩; cases h) hc2₂
                have := congrArg μa.val hEq; rw [μa.property, hc2a] at this; cases this
            · simp only [List.mem_singleton] at hw; subst hw
              let jprev : Fin (nCln ψ) := ⟨j.val - 1, by have := j.isLt; omega⟩
              have hjp_lt : jprev.val < t := by
                have hjv : j.val = t := rfl
                have hpos : 0 < j.val := by omega
                dsimp [jprev]; omega
              have hjp_not0 : ¬ Pj (@mkN ψ k (.r jprev 0)) := by
                rintro ⟨a, h⟩
                have hfin := (NonPadCo.r.inj (Sum.inl.inj h)).1
                have hv := congrArg Fin.val hfin; dsimp [jprev, j] at hv; omega
              have hjp_not1 : ¬ Pj (@mkN ψ k (.r jprev 1)) := by
                rintro ⟨a, h⟩
                have hfin := (NonPadCo.r.inj (Sum.inl.inj h)).1
                have hv := congrArg Fin.val hfin; dsimp [jprev, j] at hv; omega
              have hjp_a : μa.val (mkN (.r jprev 0)) = mkN (.r jprev 1) :=
                kReachableWithin_preserves_pair hm hk hra hjp_not0 hjp_not1 (hprev jprev hjp_lt).1
              have hcon := congrArg μa.val hEq; rw [μa.property, hjp_a] at hcon
              have hfin := (NonPadCo.r.inj (Sum.inl.inj hcon)).1
              have hv := congrArg Fin.val hfin; dsimp [jprev, j] at hv; omega
          -- So `μa (r j 1)` is EITHER `r j 1` (single) OR `r j 2`.
          have h1_cases : μa.val (mkN (.r j 1)) = mkN (.r j 1) ∨ μa.val (mkN (.r j 1)) = mkN (.r j 2) := by
            rcases partner_cases_nonpad hm hk hacca hpada (.r j 1) with hself | ⟨v, hv, hmem⟩
            · exact Or.inl hself
            · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((((hEq | hp) | hw) | hp) | hEq) | hp)
              · cases hEq; exact Or.inr hv
              · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
              · exact absurd hv (h1_not_watch (mkN v) hw)
              · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
              · cases hEq; exfalso
                have := congrArg μa.val hv; rw [μa.property, h0sing] at this; cases this
              · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
          -- Helper: from `μb (r j 0) = r j 0` and `μb (r j 1) = r j 1`, pair `(r j 0, r j 1)` then `(r j 2, r j 3)`.
          have hpair01_of_sing : ∀ (μb : Matching (DegCoNPV ψ k)),
              IsAcceptable (degCoNPGraph ψ hm hk) μb → AllPadsLocked hm hk μb →
              μb.val (mkN (.r j 0)) = mkN (.r j 0) → μb.val (mkN (.r j 1)) = mkN (.r j 1) →
              ∃ μc : Matching (DegCoNPV ψ k), KReachableWithin hm hk Pj μb μc ∧
                μc.val (mkN (.r j 0)) = mkN (.r j 1) ∧ μc.val (mkN (.r j 2)) = mkN (.r j 3) := by
            intro μb haccb hpadb h0sb h1sb
            have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 0)) (mkN (.r j 1)) := by
              change mkN (.r j 1) ∈ degCoNPPref ψ hm k hk (mkN (.r j 0)); simp [degCoNPPref]
            have hne : μb.val (mkN (.r j 0)) ≠ mkN (.r j 1) := by rw [h0sb]; simp
            have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μb
                (mkN (.r j 0)) (mkN (.r j 1)) :=
              ⟨hadj, hne, by rw [h0sb]; exact rk_nonpad_add_k_le_self hm hk hadj,
                by rw [h1sb]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)⟩
            let μc := blockingMove μb ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
            have haccc := blockingMove_isAcceptable haccb hadj hne
            have hpadc := allPadsLocked_step hm hk hpadb ⟨haccb, _, _, hb, rfl⟩
            have h01c : μc.val (mkN (.r j 0)) = mkN (.r j 1) := by
              show blockingMoveFun μb (mkN (.r j 0)) (mkN (.r j 1)) (mkN (.r j 0)) = mkN (.r j 1)
              simp [blockingMoveFun]
            obtain ⟨μd, hrd, h01d, h23d⟩ := hpair23_of_01 μc haccc hpadc h01c
            exact ⟨μd, Relation.ReflTransGen.head ⟨haccb, _, _, hb, ⟨0, rfl⟩, ⟨1, rfl⟩, rfl⟩ hrd, h01d, h23d⟩
          rcases h1_cases with h1sing | h12a
          · obtain ⟨μc, hrc, h01c, h23c⟩ := hpair01_of_sing μa hacca hpada h0sing h1sing
            exact ⟨μc, hra.trans hrc, h01c, h23c⟩
          · -- `μa (r j 1) = r j 2` and `r j 0` single → `r j 3` must be single; step `(r j 2, r j 3)`.
            have h21a : μa.val (mkN (.r j 2)) = mkN (.r j 1) := by
              have := congrArg μa.val h12a; rw [μa.property] at this; exact this.symm
            have h3sing : μa.val (mkN (.r j 3)) = mkN (.r j 3) := by
              rcases partner_cases_nonpad hm hk hacca hpada (.r j 3) with hself | ⟨v, hv, hmem⟩
              · exact hself
              · simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (((hEq | hp) | hEq) | hp)
                · cases hEq; exfalso; have := congrArg μa.val hv; rw [μa.property, h0sing] at this; cases this
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
                · cases hEq; exfalso; have := congrArg μa.val hv; rw [μa.property, h21a] at this; cases this
                · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
            have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.r j 2)) (mkN (.r j 3)) := by
              change mkN (.r j 3) ∈ degCoNPPref ψ hm k hk (mkN (.r j 2)); simp [degCoNPPref]
            have hne : μa.val (mkN (.r j 2)) ≠ mkN (.r j 3) := by rw [h21a]; simp
            have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μa
                (mkN (.r j 2)) (mkN (.r j 3)) :=
              ⟨hadj, hne, by rw [rk_r2_r3, h21a, rk_r2_r1]; omega,
                by rw [h3sing]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)⟩
            let μb := blockingMove μa ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
            have haccb := blockingMove_isAcceptable hacca hadj hne
            have hpadb := allPadsLocked_step hm hk hpada ⟨hacca, _, _, hb, rfl⟩
            have h0sb : μb.val (mkN (.r j 0)) = mkN (.r j 0) := by
              have hne3 : (@mkN ψ k (.r j 0)) ≠ μa.val (mkN (.r j 2)) := by rw [h21a]; simp
              have hne4 : (@mkN ψ k (.r j 0)) ≠ μa.val (mkN (.r j 3)) := by rw [h3sing]; simp
              rw [blockingMove_apply_other μa _ _ (by simp) (by simp) hne3 hne4, h0sing]
            have h1sb : μb.val (mkN (.r j 1)) = mkN (.r j 1) := by
              show blockingMoveFun μa (mkN (.r j 2)) (mkN (.r j 3)) (mkN (.r j 1)) = mkN (.r j 1)
              rw [blockingMoveFun, if_neg (by simp), if_neg (by simp), if_pos (Or.inl h21a.symm)]
            obtain ⟨μc, hrc, h01c, h23c⟩ := hpair01_of_sing μb haccb hpadb h0sb h1sb
            exact ⟨μc, (hra.tail ⟨hacca, _, _, hb, ⟨2, rfl⟩, ⟨3, rfl⟩, rfl⟩).trans hrc, h01c, h23c⟩
      rcases hlock_one with ⟨μ₃, hr₃, hj01, hj23⟩
      refine ⟨μ₃, hr₂.trans (kReachableWithin_to_kReachable hm hk hr₃), ?_, ?_, ?_⟩
      · exact kReachableWithin_preserves_pair hm hk hr₃ (by rintro ⟨a, h⟩; cases h) (by rintro ⟨a, h⟩; simp [eRoot] at h) hc0₂
      · exact kReachableWithin_preserves_pair hm hk hr₃ (by rintro ⟨a, h⟩; cases h) (by rintro ⟨a, h⟩; cases h) hc12₂
      · intro l hl
        by_cases hlt : l.val < t
        · have hne_lj : l ≠ j := fun h => by subst h; dsimp [j] at hlt; omega
          have hnot_l : ∀ a : Fin 4, ¬ Pj (@mkN ψ k (.r l a)) := by
            intro a; rintro ⟨b, h⟩; cases h; exact hne_lj rfl
          exact ⟨kReachableWithin_preserves_pair hm hk hr₃ (hnot_l 0) (hnot_l 1) (hprev l hlt).1,
                 kReachableWithin_preserves_pair hm hk hr₃ (hnot_l 2) (hnot_l 3) (hprev l hlt).2⟩
        · have hlj : l = j := by ext; dsimp [j]; omega
          subst hlj; exact ⟨hj01, hj23⟩
  obtain ⟨μ₂, hr₂, hc0₂, hc12₂, hrall⟩ := hlock_r (nCln ψ) (le_refl _)
  exact ⟨μ₂, hr₁.trans hr₂,
    allPadsLocked_reachable hm hk hpad (hr₁.trans hr₂),
    hc0₂, hc12₂, fun j => hrall j j.isLt⟩


/-- Stage-4 locked vertex set: all local pad vertices, `{c 0, c 1, c 2}`, `eRoot`, and all `r j _`. -/
private def IsLockedV (hm : 0 < ψ.clauses.length) : DegCoNPV ψ k → Prop
  | Sum.inr _ => True
  | Sum.inl (.c _) => True
  | Sum.inl (.r _ _) => True
  | Sum.inl u => u = eRoot ψ hm

private instance instDecidableIsLockedV (hm : 0 < ψ.clauses.length) (v : DegCoNPV ψ k) :
    Decidable (IsLockedV hm v) := by
  cases v with
  | inr _ => exact isTrue trivial
  | inl u =>
    cases u with
    | c _ => exact isTrue trivial
    | r _ _ => exact isTrue trivial
    | _ => unfold IsLockedV; infer_instance

/-- Under `LockedInv`, no locked vertex can participate in any `k`-blocking pair (all `k ≥ 1`). -/
private theorem lockedInv_no_bp (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ : Matching (DegCoNPV ψ k)} (hlock : LockedInv hm hk μ)
    {u v : DegCoNPV ψ k} (hu : IsLockedV hm u)
    (hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ u v) :
    False := by
  rcases hlock with ⟨hpad, hc0, hc12, hr⟩
  have hpos_u : 1 ≤ (degCoNPProfile ψ hm hk).rank u v :=
    degCoNPProfile_rank_pos ψ hm hk (Or.inr hb.1)
  have hpos_v : 1 ≤ (degCoNPProfile ψ hm hk).rank v u :=
    degCoNPProfile_rank_pos ψ hm hk (Or.inr ((degCoNPGraph ψ hm hk).symm hb.1))
  have hrku := hb.2.2.1
  have hrkv := hb.2.2.2
  have hc21 : μ.val (mkN (.c 2)) = mkN (.c 1) := by
    have := congrArg μ.val hc12; rw [μ.property] at this; exact this.symm
  have herc0 : μ.val (mkN (eRoot ψ hm)) = mkN (.c 0) := by
    have := congrArg μ.val hc0; rw [μ.property] at this; exact this.symm
  cases u with
  | inr wp => exact allPadsLocked_no_pad_bp hm hk hpad wp.1 wp.2 v hb
  | inl u =>
    cases u with
    | c i =>
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · rw [hc0, rk_c0_eRoot] at hrku
        have hv1 : (degCoNPProfile ψ hm hk).rank (mkN (.c 0)) v = 1 := by dsimp only [mkN] at *; omega
        have hv_eq : v = mkN (.c 1) :=
          degCoNPProfile_rank_inj hm hk hb.1 (by simp [degCoNPPref]) (hv1.trans (rk_c0_c1 ψ hm hk).symm)
        subst hv_eq
        rw [hc12, rk_c1_c2] at hrkv; omega
      · -- `c 1` is matched to `c 2` at rank 1.
        rw [hc12, rk_c1_c2] at hrku; omega
      · rw [hc21, rk_c2_c1] at hrku
        have hv1 : (degCoNPProfile ψ hm hk).rank (mkN (.c 2)) v = 1 := by dsimp only [mkN] at *; omega
        have hv_eq : v = mkN (.c 0) :=
          degCoNPProfile_rank_inj hm hk hb.1 (by simp [degCoNPPref]) (hv1.trans (rk_c2_c0 ψ hm hk).symm)
        subst hv_eq
        rw [hc0, rk_c0_eRoot, rk_c0_c2] at hrkv; omega
    | r j a =>
      have hj01 := (hr j).1
      have hj10 : μ.val (mkN (.r j 1)) = mkN (.r j 0) := by
        have := congrArg μ.val hj01; rw [μ.property] at this; exact this.symm
      have hj23 := (hr j).2
      have hj32 : μ.val (mkN (.r j 3)) = mkN (.r j 2) := by
        have := congrArg μ.val hj23; rw [μ.property] at this; exact this.symm
      have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha with rfl | rfl | rfl | rfl
      · rw [hj01, rk_r0_r1] at hrku; omega
      · -- `r j 1` is matched to `r j 0`; check every neighbor `v` in its preference list.
        have hmem : v ∈ degCoNPPref ψ hm k hk (mkN (.r j 1)) := hb.1
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((rfl | hp) | hw) | hp) | rfl) | hp)
        · rw [hj23, rk_r2_r3] at hrkv; omega
        · rcases mem_privCo_iff.mp hp with ⟨p, _, rfl⟩
          exact allPadsLocked_no_pad_bp hm hk hpad (.r j 1) p (mkN (.r j 1))
            ⟨(degCoNPGraph ψ hm hk).symm hb.1,
             fun h => hb.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
             hb.2.2.2, hb.2.2.1⟩
        · unfold r1Watch at hw; split_ifs at hw with h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · rw [hc0, rk_c0_eRoot] at hrkv
              have hjz : j = ⟨0, by dsimp [nCln]; omega⟩ := by ext; exact h0
              rw [hjz, rk_c0_r1] at hrkv; omega
            · rw [hc12, rk_c1_c2] at hrkv; omega
            · rw [hc21, rk_c2_c1] at hrkv
              have hjz : j = ⟨0, by dsimp [nCln]; omega⟩ := by ext; exact h0
              rw [hjz, rk_c2_r1] at hrkv; omega
          · simp only [List.mem_singleton] at hw; subst hw
            rw [(hr ⟨j.val - 1, by have := j.isLt; omega⟩).1, rk_r0_r1] at hrkv; omega
        · rcases mem_privCo_iff.mp hp with ⟨p, _, rfl⟩
          exact allPadsLocked_no_pad_bp hm hk hpad (.r j 1) p (mkN (.r j 1))
            ⟨(degCoNPGraph ψ hm hk).symm hb.1,
             fun h => hb.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
             hb.2.2.2, hb.2.2.1⟩
        · exact hb.2.1 hj10
        · rcases mem_privCo_iff.mp hp with ⟨p, _, rfl⟩
          exact allPadsLocked_no_pad_bp hm hk hpad (.r j 1) p (mkN (.r j 1))
            ⟨(degCoNPGraph ψ hm hk).symm hb.1,
             fun h => hb.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
             hb.2.2.2, hb.2.2.1⟩
      · rw [hj23, rk_r2_r3] at hrku; omega
      · rw [hj32, rk_r3_r2] at hrku
        have hv1 : (degCoNPProfile ψ hm hk).rank (mkN (.r j 3)) v = 1 := by dsimp only [mkN] at *; omega
        have hv_eq : v = mkN (.r j 0) :=
          degCoNPProfile_rank_inj hm hk hb.1 (by simp [degCoNPPref]) (hv1.trans (rk_r3_r0 ψ hm hk j).symm)
        subst hv_eq
        rw [hj01, rk_r0_r1] at hrkv; omega
    | tout t =>
      have hu_eq : NonPadCo.tout t = eRoot ψ hm := hu
      rw [hu_eq] at hrku hpos_u
      rw [herc0] at hrku
      have hrk : (degCoNPProfile ψ hm hk).rank (mkN (eRoot ψ hm)) (mkN (.c 0)) = 1 := by
        let tlast : Fin (numGates ψ) := ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩
        have hpar : parentTout ψ tlast = .c 0 := by
          unfold parentTout
          have hnot : ¬ tlast.val + 1 < numGates ψ := by dsimp [tlast, numGates, numCl]; omega
          simp [hnot]
        have := rk_tout_par ψ hm hk tlast
        rwa [hpar] at this
      rw [hrk] at hrku; omega
    | x _ | lit _ _ | e _ | d _ | d1 _ | d2 _ | d3 _ | L _ | tg _ =>
      exfalso; simp [IsLockedV, eRoot] at hu

/-- 2-coloring of the unlocked non-pad vertices (`FreeV`). -/
private def freeColor : DegCoNPV ψ k → Bool
  | Sum.inl (.x _) => false
  | Sum.inl (.lit _ _) => true
  | Sum.inl (.L _) => false
  | Sum.inl (.d3 _) => true
  | Sum.inl (.d2 _) => false
  | Sum.inl (.d1 _) => true
  | Sum.inl (.d _) => false
  | Sum.inl (.e _) => true
  | Sum.inl (.tg _) => false
  | Sum.inl (.tout _) => true
  | _ => false

/-- Every edge between two unlocked vertices connects opposite `freeColor` sides. -/
private theorem freeColor_proper (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {u v : DegCoNPV ψ k} (hu : ¬ IsLockedV hm u) (hv : ¬ IsLockedV hm v)
    (hadj : (degCoNPGraph ψ hm hk).Adj u v) :
    freeColor u ≠ freeColor v := by
  cases u with
  | inr _ => exact absurd trivial hu
  | inl u =>
    cases v with
    | inr _ => exact absurd trivial hv
    | inl v =>
      have hmem : mkN v ∈ degCoNPPref ψ hm k hk (mkN u) := hadj
      cases u with
      | c _ => exact absurd trivial hu
      | r _ _ => exact absurd trivial hu
      | x y =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hEq | hEq) | hp
        · cases hEq; simp [freeColor]
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | lit y pol =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((hEq | hEq) | hp) | hocc) | hp)
        · cases hEq; exact absurd trivial hv
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases pol <;> simp only [litOccs, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at hocc
          · subst hocc; simp [freeColor]
          · rcases hocc with rfl | rfl <;> simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | e cl =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hEq | hEq) | hp
        · cases hEq; unfold parentE; dsimp only; split_ifs <;> simp [freeColor]
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | d cl =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((hEq | hp) | hEq) | hp)
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | d1 cl =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((htop | hp) | hEq) | hp)
        · cases cl <;> simp only [d1Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop
          · rcases htop with rfl | rfl <;> simp [freeColor]
          · subst htop; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | d2 cl =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((hEq | hp) | hEq) | hp)
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | d3 cl =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((htop | hp) | hEq) | hp)
        · cases cl <;> simp only [d3Top, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at htop <;>
            (rcases htop with rfl | rfl <;> simp [freeColor])
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | L s =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((hEq | hp) | hEq) | hp)
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; rcases slotPar_eq_d1_or_d3 s with ⟨cl, h⟩ | ⟨cl, h⟩ <;> simp [freeColor, h]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | tg t =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((((hEq | hEq) | hp) | hEq) | hp)
        · cases hEq; unfold chainOut; split_ifs <;> simp [freeColor]
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq
      | tout t =>
        simp only [degCoNPPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (hEq | hEq) | hp
        · cases hEq; unfold parentTout at hv ⊢; split_ifs at hv ⊢ with hlt
          · simp [freeColor]
          · exfalso; exact hv trivial
        · cases hEq; simp [freeColor]
        · rcases mem_privCo_iff.mp hp with ⟨_, _, hEq⟩; cases hEq

/-- Stage 4B: from any acceptable matching satisfying `LockedInv`, apply generalized
Roth–Vande Vate (`BipartiteWeak.weakConverges_of_two_coloring`) on the unlocked bipartite
subgraph to reach a `k`-stable matching of the full graph (all `k ≥ 1`). -/
private theorem stage4_bipartite_from_locked (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    {μ₀ : Matching (DegCoNPV ψ k)}
    (hacc₀ : IsAcceptable (degCoNPGraph ψ hm hk) μ₀)
    (hlock₀ : LockedInv hm hk μ₀) :
    ∃ ν : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₀ ν ∧
      IsKStable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k ν := by
  let FreeV := {v : DegCoNPV ψ k // ¬ IsLockedV hm v}
  let freeG : SimpleGraph FreeV :=
    { Adj := fun a b => (degCoNPGraph ψ hm hk).Adj a.1 b.1
      symm := fun _ _ h => (degCoNPGraph ψ hm hk).symm h
      loopless := fun a h => (degCoNPGraph ψ hm hk).loopless a.1 h }
  let freeRk : FreeV → FreeV → ℕ := fun a b => (degCoNPProfile ψ hm hk).rank a.1 b.1
  -- Locked vertices map to locked vertices under `μ₀`:
  have hlock_closed : ∀ v : DegCoNPV ψ k, IsLockedV hm v → IsLockedV hm (μ₀.val v) := by
    intro v hv
    rcases hlock₀ with ⟨hpad, hc0, hc12, hr⟩
    cases v with
    | inr wp => rcases hpad.1 wp.1 wp.2 with ⟨q, _, hq⟩; rw [hq]; trivial
    | inl u =>
      cases u with
      | c i =>
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · rw [hc0]; simp [IsLockedV, eRoot]
        · rw [hc12]; trivial
        · have hc21 : μ₀.val (mkN (.c 2)) = mkN (.c 1) := by
            have := congrArg μ₀.val hc12; rw [μ₀.property] at this; exact this.symm
          rw [hc21]; trivial
      | r j a =>
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases ha with rfl | rfl | rfl | rfl
        · rw [(hr j).1]; trivial
        · have : μ₀.val (mkN (.r j 1)) = mkN (.r j 0) := by
            have := congrArg μ₀.val (hr j).1; rw [μ₀.property] at this; exact this.symm
          rw [this]; trivial
        · rw [(hr j).2]; trivial
        · have : μ₀.val (mkN (.r j 3)) = mkN (.r j 2) := by
            have := congrArg μ₀.val (hr j).2; rw [μ₀.property] at this; exact this.symm
          rw [this]; trivial
      | tout t =>
        have hEq : NonPadCo.tout t = eRoot ψ hm := hv
        have herc0 : μ₀.val (mkN (eRoot ψ hm)) = mkN (.c 0) := by
          have := congrArg μ₀.val hc0; rw [μ₀.property] at this; exact this.symm
        rw [hEq, herc0]; trivial
      | _ => exfalso; simp [IsLockedV, eRoot] at hv
  have hfree_closed : ∀ v : DegCoNPV ψ k, ¬ IsLockedV hm v → ¬ IsLockedV hm (μ₀.val v) := by
    intro v hv hmv
    exact hv (by simpa [μ₀.property v] using hlock_closed (μ₀.val v) hmv)
  -- Restrict `μ₀` to `FreeV`:
  let resFun : FreeV → FreeV := fun a => ⟨μ₀.val a.1, hfree_closed a.1 a.2⟩
  have hres_inv : Function.Involutive resFun := fun a => Subtype.ext (μ₀.property a.1)
  let μFree₀ : Matching FreeV := ⟨hres_inv.toPerm _, hres_inv⟩
  have haccFree₀ : IsAcceptable freeG μFree₀ := by
    intro a
    rcases hacc₀ a.1 with hself | hadj
    · exact Or.inl (Subtype.ext hself)
    · exact Or.inr hadj
  -- Extend any `ν : Matching FreeV` back to `DegCoNPV ψ k` keeping locked vertices as in `μ₀`:
  let extFun (ν : Matching FreeV) (v : DegCoNPV ψ k) : DegCoNPV ψ k :=
    if hv : IsLockedV hm v then μ₀.val v else (ν.val ⟨v, hv⟩).1
  have hext_inv : ∀ ν : Matching FreeV, Function.Involutive (extFun ν) := by
    intro ν v
    dsimp only [extFun]
    by_cases hv : IsLockedV hm v
    · simp only [hv, ↓reduceDIte, hlock_closed v hv]
      exact μ₀.property v
    · simp only [hv, ↓reduceDIte, (ν.val ⟨v, hv⟩).2]
      exact congrArg Subtype.val (ν.property ⟨v, hv⟩)
  let extM (ν : Matching FreeV) : Matching (DegCoNPV ψ k) := ⟨(hext_inv ν).toPerm _, hext_inv ν⟩
  have hext_eq_μ₀ : extM μFree₀ = μ₀ := by
    apply Subtype.ext; ext v
    show extFun μFree₀ v = μ₀.val v
    dsimp only [extFun]; split_ifs <;> rfl
  have hext_lock : ∀ ν : Matching FreeV, LockedInv hm hk (extM ν) := by
    intro ν
    have hval_lock : ∀ v, IsLockedV hm v → (extM ν).val v = μ₀.val v := by
      intro v hv; show extFun ν v = μ₀.val v; simp [extFun, hv]
    refine ⟨⟨fun u p => ?_, fun u p q hb => ?_⟩, ?_, ?_, fun j => ⟨?_, ?_⟩⟩
    · rw [hval_lock (mkP u p) trivial]; exact hlock₀.1.1 u p
    · apply hlock₀.1.2 u p q
      refine ⟨hb.1, ?_, ?_, ?_⟩
      · rw [← hval_lock (mkP u p) trivial]; exact hb.2.1
      · rw [← hval_lock (mkP u p) trivial]; exact hb.2.2.1
      · rw [← hval_lock (mkP u q) trivial]; exact hb.2.2.2
    · rw [hval_lock (mkN (.c 0)) trivial]; exact hlock₀.2.1
    · rw [hval_lock (mkN (.c 1)) trivial]; exact hlock₀.2.2.1
    · rw [hval_lock (mkN (.r j 0)) trivial]; exact (hlock₀.2.2.2 j).1
    · rw [hval_lock (mkN (.r j 2)) trivial]; exact (hlock₀.2.2.2 j).2
  have hext_acc : ∀ ν : Matching FreeV, IsAcceptable freeG ν → IsAcceptable (degCoNPGraph ψ hm hk) (extM ν) := by
    intro ν haccν v
    show (extFun ν v = v) ∨ (degCoNPGraph ψ hm hk).Adj v (extFun ν v)
    dsimp only [extFun]
    split_ifs with hv
    · exact hacc₀ v
    · rcases haccν ⟨v, hv⟩ with hself | hadj
      · exact Or.inl (congrArg Subtype.val hself)
      · exact Or.inr hadj
  -- Lift `KReachable` on `FreeV` to `KReachable` on `DegCoNPV ψ k`:
  have hlift : ∀ {ν₁ ν₂ : Matching FreeV},
      KReachable freeG freeRk k ν₁ ν₂ →
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k (extM ν₁) (extM ν₂) := by
    intro ν₁ ν₂ hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail νa νb _ hstep ih =>
      rcases hstep with ⟨hacc_a, a, b, hb, rfl⟩
      have hne_ab : (extM νa).val a.1 ≠ b.1 := by
        show extFun νa a.1 ≠ b.1; simp only [extFun, a.2, ↓reduceDIte]
        intro h; exact hb.2.1 (Subtype.ext h)
      have hb_big : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k (extM νa) a.1 b.1 := by
        refine ⟨hb.1, hne_ab, ?_, ?_⟩
        · have h1 := hb.2.2.1; show _ ≤ (degCoNPProfile ψ hm hk).rank a.1 (extFun νa a.1)
          simp only [extFun, a.2, ↓reduceDIte]; exact h1
        · have h2 := hb.2.2.2; show _ ≤ (degCoNPProfile ψ hm hk).rank b.1 (extFun νa b.1)
          simp only [extFun, b.2, ↓reduceDIte]; exact h2
      have hEq_ext : extM (blockingMove νa (freeG.ne_of_adj hb.1) hb.2.1) =
          blockingMove (extM νa) ((degCoNPGraph ψ hm hk).ne_of_adj hb_big.1) hb_big.2.1 := by
        apply Subtype.ext; ext v
        show extFun (blockingMove νa (freeG.ne_of_adj hb.1) hb.2.1) v = blockingMoveFun (extM νa) a.1 b.1 v
        by_cases hv : IsLockedV hm v
        · have hva : v ≠ a.1 := fun h => a.2 (h ▸ hv)
          have hvb : v ≠ b.1 := fun h => b.2 (h ▸ hv)
          have hvma : v ≠ (extM νa).val a.1 := by
            show v ≠ extFun νa a.1; simp only [extFun, a.2, ↓reduceDIte]
            exact fun h => (νa.val a).2 (h ▸ hv)
          have hvmb : v ≠ (extM νa).val b.1 := by
            show v ≠ extFun νa b.1; simp only [extFun, b.2, ↓reduceDIte]
            exact fun h => (νa.val b).2 (h ▸ hv)
          have hmv : (extM νa).val v = μ₀.val v := by show extFun νa v = _; simp [extFun, hv]
          dsimp only [extFun]
          rw [dif_pos hv, blockingMoveFun, if_neg hva, if_neg hvb,
              if_neg (by rintro (h | h); exact hvma h; exact hvmb h), hmv]
        · dsimp only [extFun]
          rw [dif_neg hv]
          show (blockingMoveFun νa a b ⟨v, hv⟩).1 = blockingMoveFun (extM νa) a.1 b.1 v
          have hma : (extM νa).val a.1 = (νa.val a).1 := by show extFun νa a.1 = _; simp [extFun, a.2]
          have hmb : (extM νa).val b.1 = (νa.val b).1 := by show extFun νa b.1 = _; simp [extFun, b.2]
          have hmv : (extM νa).val v = (νa.val ⟨v, hv⟩).1 := by show extFun νa v = _; simp [extFun, hv]
          unfold blockingMoveFun
          rw [hma, hmb, hmv]
          by_cases h1 : (⟨v, hv⟩ : FreeV) = a
          · have h1' : v = a.1 := congrArg Subtype.val h1
            rw [if_pos h1, if_pos h1']
          · have h1' : v ≠ a.1 := fun h => h1 (Subtype.ext h)
            by_cases h2 : (⟨v, hv⟩ : FreeV) = b
            · have h2' : v = b.1 := congrArg Subtype.val h2
              rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
            · have h2' : v ≠ b.1 := fun h => h2 (Subtype.ext h)
              by_cases h3 : (⟨v, hv⟩ : FreeV) = νa.val a ∨ (⟨v, hv⟩ : FreeV) = νa.val b
              · have h3' : v = (νa.val a).1 ∨ v = (νa.val b).1 :=
                  h3.imp (congrArg Subtype.val) (congrArg Subtype.val)
                rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1', if_neg h2', if_pos h3']
              · have h3' : ¬ (v = (νa.val a).1 ∨ v = (νa.val b).1) := fun h =>
                  h3 (h.imp Subtype.ext Subtype.ext)
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1', if_neg h2', if_neg h3']
      rw [hEq_ext]
      exact ih.tail ⟨hext_acc νa hacc_a, a.1, b.1, hb_big, rfl⟩
  -- Invoke `BipartiteWeak.weakConverges_of_two_coloring` on `(freeG, freeRk)`.
  have hwc := Roommates.Convergence.BipartiteWeak.weakConverges_of_two_coloring
    freeG freeRk hk (fun a => freeColor a.1) (fun a b hadj => freeColor_proper hm hk a.2 b.2 hadj)
  obtain ⟨νFree, hrFree, hstFree⟩ := hwc μFree₀ haccFree₀
  refine ⟨extM νFree, by rw [← hext_eq_μ₀]; exact hlift hrFree, hext_acc νFree hstFree.1, ?_⟩
  intro u v hb
  by_cases hu : IsLockedV hm u
  · exact lockedInv_no_bp hm hk (hext_lock νFree) hu hb
  · by_cases hv : IsLockedV hm v
    · exact lockedInv_no_bp hm hk (hext_lock νFree) hv
        ⟨(degCoNPGraph ψ hm hk).symm hb.1,
         fun h => hb.2.1 (by have := congrArg (extM νFree).val h; rw [(extM νFree).property] at this; exact this.symm),
         hb.2.2.2, hb.2.2.1⟩
    · apply hstFree.2 ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨hb.1, ?_, ?_, ?_⟩
      · intro h; apply hb.2.1; show extFun νFree u = v
        simp only [extFun, hu, ↓reduceDIte]; exact congrArg Subtype.val h
      · have h1 := hb.2.2.1; show freeRk ⟨u, hu⟩ ⟨v, hv⟩ + k ≤ freeRk ⟨u, hu⟩ (νFree.val ⟨u, hu⟩)
        dsimp only [freeRk]; have hEq : (extM νFree).val u = (νFree.val ⟨u, hu⟩).1 := by
          show extFun νFree u = _; simp [extFun, hu]
        rwa [← hEq]
      · have h2 := hb.2.2.2; show freeRk ⟨v, hv⟩ ⟨u, hu⟩ + k ≤ freeRk ⟨v, hv⟩ (νFree.val ⟨v, hv⟩)
        dsimp only [freeRk]; have hEq : (extM νFree).val v = (νFree.val ⟨v, hv⟩).1 := by
          show extFun νFree v = _; simp [extFun, hv]
        rwa [← hEq]

/-- If `¬ Exact21Satisfiable ψ` and `k ≥ 1`, then `WeakConverges` holds for `degCoNPProfile`. -/
theorem weakConverges_of_not_exact21Sat (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k)
    (hunsat : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    WeakConverges (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k := by
  intro μ₀ hacc₀
  obtain ⟨μ₁, hr₁, hpad₁⟩ := stage1_lock_all_pads hm hk hacc₀
  have hacc₁ : IsAcceptable (degCoNPGraph ψ hm hk) μ₁ := by
    induction hr₁ with
    | refl => exact hacc₀
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  obtain ⟨μ₂, hr₂, hc0₂⟩ := stage3_unsat_escape_c0 hm hk hunsat hacc₁ hpad₁
  have hacc₂ : IsAcceptable (degCoNPGraph ψ hm hk) μ₂ := by
    induction hr₂ with
    | refl => exact hacc₁
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  have hpad₂ := allPadsLocked_reachable hm hk hpad₁ hr₂
  obtain ⟨μ₃, hr₃, hlock₃⟩ := stage4_reach_locked hm hk hacc₂ hpad₂ hc0₂
  have hacc₃ : IsAcceptable (degCoNPGraph ψ hm hk) μ₃ := by
    induction hr₃ with
    | refl => exact hacc₂
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  obtain ⟨ν, hr₄, hst⟩ := stage4_bipartite_from_locked hm hk hacc₃ hlock₃
  exact ⟨ν, ((hr₁.trans hr₂).trans hr₃).trans hr₄, hst⟩

/-- For EVERY `ψ` (satisfiable or unsatisfiable) and EVERY `k ≥ 1`, `WeakConvergesFromEmpty`
holds for `degCoNPProfile`. -/
theorem weakConvergesFromEmpty_raw (hm : 0 < ψ.clauses.length) (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k := by
  have hacc₀ : IsAcceptable (degCoNPGraph ψ hm hk) (emptyMatching (DegCoNPV ψ k)) := fun v => Or.inl rfl
  -- Stage 1 locks every pad pool while leaving every non-pad vertex single.
  classical
  have hstage1_sing : ∃ μ₁ : Matching (DegCoNPV ψ k),
      KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k (emptyMatching (DegCoNPV ψ k)) μ₁ ∧
      AllPadsLocked hm hk μ₁ ∧
      (∀ u : NonPadCo ψ, μ₁.val (mkN u) = mkN u) := by
    have hind : ∀ (S : Finset (NonPadCo ψ)),
        ∃ μ : Matching (DegCoNPV ψ k),
          KReachable (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k (emptyMatching (DegCoNPV ψ k)) μ ∧
          (∀ u ∈ S, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkP u p) = mkP u q) ∧
          (∀ u ∈ S, ∀ p q : LocalPad k,
            ¬ IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ (mkP u p) (mkP u q)) ∧
          (∀ u : NonPadCo ψ, μ.val (mkN u) = mkN u) := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨emptyMatching _, Relation.ReflTransGen.refl, by simp, by simp, fun _ => rfl⟩
      | @insert w S hw ih =>
        rcases ih with ⟨μ, hreach, hmatch, hnobp, hnsing⟩
        have hacc_μ : IsAcceptable (degCoNPGraph ψ hm hk) μ := by
          induction hreach with
          | refl => exact hacc₀
          | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
        obtain ⟨μ', hstep_r, hm_w, hnb_w, hkeep, _⟩ := degCoNP_lock_one_pad_pool ψ hm hk w hacc_μ
        refine ⟨μ', hreach.trans hstep_r, ?_, ?_, ?_⟩
        · intro u hu p
          rcases Finset.mem_insert.mp hu with rfl | huS
          · exact hm_w p
          · have huw : u ≠ w := fun h => hw (h ▸ huS)
            rcases hmatch u huS p with ⟨q, hq2, hmu⟩
            rw [hkeep (mkP u p) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hmu] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)]
            exact ⟨q, hq2, hmu⟩
        · intro u hu p q hbp
          rcases Finset.mem_insert.mp hu with rfl | huS
          · exact hnb_w p q hbp
          · have huw : u ≠ w := fun h => hw (h ▸ huS)
            rcases hmatch u huS p with ⟨qp, _, hqp⟩
            rcases hmatch u huS q with ⟨qq, _, hqq⟩
            have hkp := hkeep (mkP u p) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqp] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
            have hkq := hkeep (mkP u q) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqq] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
            apply hnobp u huS p q
            exact ⟨hbp.1, by rw [← hkp]; exact hbp.2.1,
              by rw [← hkp]; exact hbp.2.2.1, by rw [← hkq]; exact hbp.2.2.2⟩
        · intro u
          rw [hkeep (mkN u) (fun _ h => by cases h) (fun _ h => by rw [hnsing u] at h; cases h), hnsing u]
    rcases hind Finset.univ with ⟨μ₁, hr, hm1, hnb1, hns⟩
    exact ⟨μ₁, hr, ⟨fun u p => hm1 u (Finset.mem_univ u) p, fun u p q => hnb1 u (Finset.mem_univ u) p q⟩, hns⟩
  rcases hstage1_sing with ⟨μ₁, hr₁, hpad₁, hnsing₁⟩
  have hacc₁ : IsAcceptable (degCoNPGraph ψ hm hk) μ₁ := by
    induction hr₁ with
    | refl => exact hacc₀
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  -- Pair `(c 0, eRoot)` directly in 1 step (both single).
  have hadj : (degCoNPGraph ψ hm hk).Adj (mkN (.c 0)) (mkN (eRoot ψ hm)) := by
    change mkN (eRoot ψ hm) ∈ degCoNPPref ψ hm k hk (mkN (.c 0)); simp [degCoNPPref]
  have hne : μ₁.val (mkN (.c 0)) ≠ mkN (eRoot ψ hm) := by rw [hnsing₁]; simp [eRoot]
  have hb : IsKBlockingPair (degCoNPGraph ψ hm hk) (degCoNPProfile ψ hm hk).rank k μ₁
      (mkN (.c 0)) (mkN (eRoot ψ hm)) :=
    ⟨hadj, hne, by rw [hnsing₁]; exact rk_nonpad_add_k_le_self hm hk hadj,
      by rw [hnsing₁]; exact rk_nonpad_add_k_le_self hm hk ((degCoNPGraph ψ hm hk).symm hadj)⟩
  let μ₂ := blockingMove μ₁ ((degCoNPGraph ψ hm hk).ne_of_adj hadj) hne
  have hacc₂ := blockingMove_isAcceptable hacc₁ hadj hne
  have hpad₂ := allPadsLocked_step hm hk hpad₁ ⟨hacc₁, _, _, hb, rfl⟩
  have hc0₂ : μ₂.val (mkN (.c 0)) = mkN (eRoot ψ hm) := by
    show blockingMoveFun μ₁ (mkN (.c 0)) (mkN (eRoot ψ hm)) (mkN (.c 0)) = mkN (eRoot ψ hm)
    simp [blockingMoveFun]
  obtain ⟨μ₃, hr₃, hlock₃⟩ := stage4_reach_locked hm hk hacc₂ hpad₂ hc0₂
  have hacc₃ : IsAcceptable (degCoNPGraph ψ hm hk) μ₃ := by
    induction hr₃ with
    | refl => exact hacc₂
    | tail _ hst _ => rcases hst with ⟨ha, _, _, hb, rfl⟩; exact blockingMove_isAcceptable ha hb.1 hb.2.1
  obtain ⟨ν, hr₄, hst⟩ := stage4_bipartite_from_locked hm hk hacc₃ hlock₃
  exact ⟨ν, ((hr₁.tail ⟨hacc₁, _, _, hb, rfl⟩).trans hr₃).trans hr₄, hst⟩

end UnsatConvergence


/-! ## Section 5: Bounded-Degree Unsatisfiability Equivalences (`Δ ≤ 3k + 2`) -/

section PublicTheorems

/-- Normalized bounded-degree coNP graph for any 3-CNF formula `φ` and `k ≥ 1`. -/
abbrev degCoNPNormGraph (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (DegCoNPV (normDRFormula φ) k) :=
  degCoNPGraph (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Normalized bounded-degree coNP strict preference profile for any 3-CNF formula `φ` and `k ≥ 1`. -/
abbrev degCoNPNormProfile (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (degCoNPNormGraph φ hk) :=
  degCoNPProfile (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Uniform maximum degree bound `Δ ≤ 3k + 2` for `degCoNPNormGraph φ hk` (`k ≥ 1`). -/
theorem degCoNPNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV (normDRFormula φ) k) :
    ((degCoNPNormGraph φ hk).neighborFinset v).card ≤ 3 * k + 2 :=
  degCoNPGraph_degree_le (normDRFormula φ) (normDRFormula_clauses_pos φ) hk v

/-- Concrete degree bound `Δ ≤ 8` at `k = 2` for `degCoNPNormGraph`. -/
theorem degCoNPNormGraph_k2_degree_le (φ : Roommates.Complexity.Formula)
    (v : DegCoNPV (normDRFormula φ) 2) :
    ((degCoNPNormGraph φ (by decide : 1 ≤ 2)).neighborFinset v).card ≤ 8 :=
  degCoNPNormGraph_degree_le φ (by decide : 1 ≤ 2) v

/-- Unconditional empty-start weak `k`-convergence on `degCoNPNormGraph` for every formula `φ`
and every `k ≥ 1`. -/
theorem weakConvergesFromEmpty_degCoNP (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (degCoNPNormGraph φ hk) (degCoNPNormProfile φ hk).rank k :=
  weakConvergesFromEmpty_raw (normDRFormula_clauses_pos φ) hk

/-- Unconditional existence of a `k`-stable matching on `degCoNPNormGraph` for every formula `φ`
and every `k ≥ 1`. -/
theorem exists_isKStable_degCoNP (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ : Matching (DegCoNPV (normDRFormula φ) k),
      IsKStable (degCoNPNormGraph φ hk) (degCoNPNormProfile φ hk).rank k μ := by
  obtain ⟨μ, _, hst⟩ := weakConvergesFromEmpty_degCoNP φ hk
  exact ⟨μ, hst⟩

/-- Bounded-degree `WeakConverges` equivalence (all `k ≥ 2`, `Δ ≤ 3k + 2`):
for every `k ≥ 2` and every 3-CNF formula `φ`, `(degCoNPNormGraph φ hk1, degCoNPNormProfile φ hk1)`
has maximum degree at most `3k + 2`, always satisfies `WeakConvergesFromEmpty` and
`∃ μ, IsKStable`, and satisfies `WeakConverges` if and only if `φ` is unsatisfiable. Together
with UNSAT coNP-completeness and polynomial-time computability (outside Lean), this gives
coNP-hardness for each fixed `k ≥ 2` on incomplete-list graphs with `Δ ≤ 3k + 2`. -/
theorem weakConverges_degCoNP_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degCoNPNormGraph φ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degCoNPNormProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      ¬ φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  constructor
  · intro hwc hsat
    have hex : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable (normDRFormula φ) :=
      (normDRFormula_exact21_iff φ).mpr hsat
    exact not_weakConverges_of_exact21Sat (normDRFormula_clauses_pos φ) hk hex hwc
  · intro hunsat
    have hnot : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable (normDRFormula φ) :=
      fun h => hunsat ((normDRFormula_exact21_iff φ).mp h)
    exact weakConverges_of_not_exact21Sat (normDRFormula_clauses_pos φ) hk1 hnot

/-- Specialization at `k = 2` (`Δ ≤ 8`): `WeakConverges` holds iff `φ` is unsatisfiable. -/
theorem weakConverges_degCoNP_k2_iff (φ : Roommates.Complexity.Formula) :
    WeakConverges (degCoNPNormGraph φ (by decide : 1 ≤ 2))
      (degCoNPNormProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
      ¬ φ.Satisfiable :=
  weakConverges_degCoNP_iff φ (by decide : 2 ≤ 2)

end PublicTheorems

end Roommates.Convergence.WeakProfileDegCoNP
