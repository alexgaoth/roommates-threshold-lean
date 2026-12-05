import Convergence.Defs
import Convergence.BipartiteWeak
import Convergence.WeakProfileDegNP
import Convergence.WeakProfileDegCoNP
import Complexity.DegreeRestrictions

/-
# Degree-2k Reduction for WeakConverges from Every Acceptable Start (k >= 2)

For every 3-CNF formula `φ : Roommates.Complexity.Formula` and every `k ≥ 2` (with
`hk : 2 ≤ k` and `hk1 : 1 ≤ k := Nat.le_of_succ_le hk`), this module constructs a
strict-preference profile `deg2kEachNormProfile φ hk1` on an incomplete-list graph
`deg2kEachNormGraph φ hk1` on `Deg2kEachV (normDRFormula φ) k` with:
- vertex count `(4 * k - 1) * (53 * (normDRFormula φ).clauses.length + 1)`
  (`card_Deg2kEachNormV_eq`),
- maximum degree at most `2 * k` (`deg2kEachNormGraph_degree_le`; at most `4` at `k = 2` via
  `deg2kEachNormGraph_k2_degree_le`),
- unconditional convergence from the empty matching (`weakConvergesFromEmpty_deg2kEach`) and
  existence of a `k`-stable matching (`exists_isKStable_deg2kEach`),
- `WeakConverges (deg2kEachNormGraph φ hk1) (deg2kEachNormProfile φ hk1).rank k ↔ ¬ φ.Satisfiable`
  (`weakConverges_deg2kEach_iff`, and `weakConverges_deg2kEach_k2_iff` at `k = 2`).

External facts outside Lean (needed to conclude coNP-hardness for each fixed `k ≥ 2`, or unary `k`):
(1) UNSAT (`¬ Formula.Satisfiable`) is coNP-complete;
(2) for each fixed `k ≥ 2` (or unary `k`), the explicit construction runs in polynomial time in `|φ|`.

Scope and limits:
- One fixed strict profile on incomplete preference lists (not complete lists).
- No complexity upper bound better than PSPACE is proved for deciding `WeakConverges`.
- `WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul` proves `WeakConverges` unconditionally
  when every vertex has degree `< 2 * k`; this file addresses maximum degree `2 * k` for `k ≥ 2`.
- At `k = 1` on general incomplete-list graphs, deciding `WeakConverges` is in P (equivalent to
  existence of a stable matching by Diamantoudi, Miyagawa, and Xue 2004, Theorem 1, decidable in
  polynomial time by Irving 1985 / Gusfield and Irving 1989 §4.5.2); this file addresses `k ≥ 2`.
- The exact complexity class of `WeakConverges` at maximum degree `2 * k` for `k ≥ 2`
  (coNP vs higher classes up to PSPACE) remains open.
-/

namespace Roommates.Convergence.WeakProfileEachDeg

open Roommates
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDegNP
open Roommates.Convergence.WeakProfileDegCoNP

/- ## Section 1: Vertex Type, Cardinality, and Clause/Slot Helpers -/

/-- Non-pad vertices of the degree-`2k` construction on a nonempty `DRFormula`. -/
inductive NonPadE (ψ : DRFormula) : Type where
  | a0 (y : DROcc ψ)
  | b0 (y : DROcc ψ)
  | a1 (y : DROcc ψ)
  | b1 (y : DROcc ψ)
  | a2 (y : DROcc ψ)
  | b2 (y : DROcc ψ)
  | c2 (y : DROcc ψ)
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
  | cyc (i : Fin 3)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (NonPadE ψ)` and its exact cardinality. -/
def nonPadEEquiv (ψ : DRFormula) :
    NonPadE ψ ≃
      ((DROcc ψ × Fin 7) ⊕ (DRClauseId ψ × Fin 5)) ⊕
      (((Fin ψ.clauses.length × Fin 4) ⊕ (Fin (numGates ψ) × Bool)) ⊕ Fin 3) where
  toFun
    | .a0 y => .inl (.inl (y, 0))
    | .b0 y => .inl (.inl (y, 1))
    | .a1 y => .inl (.inl (y, 2))
    | .b1 y => .inl (.inl (y, 3))
    | .a2 y => .inl (.inl (y, 4))
    | .b2 y => .inl (.inl (y, 5))
    | .c2 y => .inl (.inl (y, 6))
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
    | .cyc i => .inr (.inr i)
  invFun
    | .inl (.inl (y, ⟨0, _⟩)) => .a0 y
    | .inl (.inl (y, ⟨1, _⟩)) => .b0 y
    | .inl (.inl (y, ⟨2, _⟩)) => .a1 y
    | .inl (.inl (y, ⟨3, _⟩)) => .b1 y
    | .inl (.inl (y, ⟨4, _⟩)) => .a2 y
    | .inl (.inl (y, ⟨5, _⟩)) => .b2 y
    | .inl (.inl (y, ⟨6, _⟩)) => .c2 y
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
    | .inr (.inr i) => .cyc i
  left_inv u := by cases u <;> rfl
  right_inv u := by
    rcases u with ((⟨y, q⟩ | ⟨cl, q⟩) | ((⟨c, q⟩ | ⟨t, b⟩) | i))
    · fin_cases q <;> rfl
    · fin_cases q <;> rfl
    · fin_cases q <;> rfl
    · cases b <;> rfl
    · rfl

instance instFintypeNonPadE (ψ : DRFormula) : Fintype (NonPadE ψ) :=
  Fintype.ofEquiv _ (nonPadEEquiv ψ).symm

theorem card_NonPadE_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) :
    Fintype.card (NonPadE ψ) = 53 * ψ.clauses.length + 1 := by
  rw [Fintype.card_congr (nonPadEEquiv ψ)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    numGates, numCl]
  omega

/-- Full vertex set: every non-pad vertex owns a private `K_{2k-1, 2k-1}` pad pool. -/
abbrev Deg2kEachV (ψ : DRFormula) (k : ℕ) := NonPadE ψ ⊕ (NonPadE ψ × LocalPad k)

theorem card_Deg2kEachV_eq (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg2kEachV ψ k) = (4 * k - 1) * (53 * ψ.clauses.length + 1) := by
  simp only [Deg2kEachV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    card_NonPadE_eq ψ hm]
  have h1 : 4 * k - 1 = 1 + (2 * k - 1) * 2 := by omega
  rw [h1]; ring

/- ## Section 2: Side-False Pad Slices, Preference Lists, Graph, Profile, and Degree Bound -/

/-- Embed a non-pad vertex into `Deg2kEachV ψ k`. -/
abbrev mkE {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) : Deg2kEachV ψ k := Sum.inl u

/-- Embed a local pad vertex owned by `u` into `Deg2kEachV ψ k`. -/
abbrev mkEP {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) (p : LocalPad k) : Deg2kEachV ψ k :=
  Sum.inr (u, p)

/-- Side-`false` pads of `LocalPad k` (`2k - 1` pads, all on one side of `K_{2k-1, 2k-1}`). -/
def sideFalse (k : ℕ) : List (LocalPad k) :=
  (List.finRange (2 * k - 1)).map fun i => (i, false)

theorem length_sideFalse (k : ℕ) : (sideFalse k).length = 2 * k - 1 := by
  simp [sideFalse]

theorem nodup_sideFalse (k : ℕ) : (sideFalse k).Nodup := by
  unfold sideFalse
  exact (List.nodup_finRange _).map fun _ _ h => (Prod.mk.inj h).1

/-- Disjoint side-`false` spacer blocks of lengths `k - 1` and `k - 2`. -/
def q1Idx (k : ℕ) : List (LocalPad k) := (sideFalse k).take (k - 1)
def q1sIdx (k : ℕ) : List (LocalPad k) := (sideFalse k).take (k - 2)
def q2Idx (k : ℕ) : List (LocalPad k) := ((sideFalse k).drop (k - 1)).take (k - 1)
def q2sIdx (k : ℕ) : List (LocalPad k) := ((sideFalse k).drop (k - 1)).take (k - 2)

theorem length_q1Idx {k : ℕ} (hk : 2 ≤ k) : (q1Idx k).length = k - 1 := by
  simp [q1Idx, length_sideFalse]; omega

theorem length_q1sIdx {k : ℕ} (hk : 2 ≤ k) : (q1sIdx k).length = k - 2 := by
  simp [q1sIdx, length_sideFalse]; omega

theorem length_q2Idx {k : ℕ} (hk : 2 ≤ k) : (q2Idx k).length = k - 1 := by
  simp [q2Idx, length_sideFalse]; omega

theorem length_q2sIdx {k : ℕ} (hk : 2 ≤ k) : (q2sIdx k).length = k - 2 := by
  simp [q2sIdx, length_sideFalse]; omega

private theorem nodup_q1_q2 (k : ℕ) : (q1Idx k ++ q2Idx k).Nodup := by
  have h1 : q1Idx k ++ q2Idx k = (sideFalse k).take (k - 1 + (k - 1)) := by
    unfold q1Idx q2Idx
    have hsplit := List.take_append_drop (k - 1) ((sideFalse k).take (k - 1 + (k - 1)))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at hsplit
    have hsub : k - 1 + (k - 1) - (k - 1) = k - 1 := by omega
    rwa [hsub] at hsplit
  rw [h1]; exact (nodup_sideFalse k).take

private theorem nodup_q1 (k : ℕ) : (q1Idx k).Nodup := (nodup_sideFalse k).take
private theorem nodup_q1s (k : ℕ) : (q1sIdx k).Nodup := (nodup_sideFalse k).take
private theorem nodup_q2 (k : ℕ) : (q2Idx k).Nodup := (nodup_sideFalse k).drop.take
private theorem nodup_q2s (k : ℕ) : (q2sIdx k).Nodup := (nodup_sideFalse k).drop.take

private theorem mem_q1s_imp_q1 {k : ℕ} {p : LocalPad k} (h : p ∈ q1sIdx k) : p ∈ q1Idx k := by
  have hsub : q1sIdx k = (q1Idx k).take (k - 2) := by
    unfold q1sIdx q1Idx; rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hsub] at h; exact List.mem_of_mem_take h

private theorem mem_q2s_imp_q2 {k : ℕ} {p : LocalPad k} (h : p ∈ q2sIdx k) : p ∈ q2Idx k := by
  have hsub : q2sIdx k = (q2Idx k).take (k - 2) := by
    unfold q2sIdx q2Idx; rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [hsub] at h; exact List.mem_of_mem_take h

private theorem disj_q1_q2 (k : ℕ) : List.Disjoint (q1Idx k) (q2Idx k) := fun a ha hb =>
  (List.nodup_append.mp (nodup_q1_q2 k)).2.2 a ha a hb rfl

private theorem disj_q1s_q2 (k : ℕ) : List.Disjoint (q1sIdx k) (q2Idx k) :=
  fun _ ha hb => disj_q1_q2 k (mem_q1s_imp_q1 ha) hb

private theorem disj_q1_q2s (k : ℕ) : List.Disjoint (q1Idx k) (q2sIdx k) :=
  fun _ ha hb => disj_q1_q2 k ha (mem_q2s_imp_q2 hb)

private theorem nodup_q1s_q2 (k : ℕ) : (q1sIdx k ++ q2Idx k).Nodup :=
  List.nodup_append.mpr ⟨nodup_q1s k, nodup_q2 k, fun _ ha _ hb h => disj_q1s_q2 k ha (h ▸ hb)⟩

private theorem nodup_q1_q2s (k : ℕ) : (q1Idx k ++ q2sIdx k).Nodup :=
  List.nodup_append.mpr ⟨nodup_q1 k, nodup_q2s k, fun _ ha _ hb h => disj_q1_q2s k ha (h ▸ hb)⟩

/-- Map a block of local pad indices into `u`'s private pad pool. -/
def privE {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) (ls : List (LocalPad k)) :
    List (Deg2kEachV ψ k) :=
  ls.map (mkEP u)

private theorem length_privE {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) (ls : List (LocalPad k)) :
    (privE u ls).length = ls.length := by simp [privE]

private theorem mkEP_inj {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) :
    Function.Injective (@mkEP ψ k u) := by
  intro p q h; exact (Prod.mk.inj (Sum.inr.inj h)).2

private theorem nodup_privE {ψ : DRFormula} {k : ℕ} (u : NonPadE ψ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (privE u ls).Nodup := h.map (mkEP_inj u)

/-- Pad indices attached to each non-pad vertex (all on side `false` of `LocalPad k`). -/
def eachPadBlocks {ψ : DRFormula} (k : ℕ) : NonPadE ψ → List (LocalPad k)
  | .a0 _ => q1Idx k ++ q2Idx k
  | .b0 _ => q1Idx k
  | .a1 _ => q1sIdx k ++ q2Idx k
  | .b1 _ => q1Idx k
  | .a2 _ => q1sIdx k ++ q2Idx k
  | .b2 _ => q1Idx k
  | .c2 _ => []
  | .s0 _ => q1sIdx k ++ q2Idx k
  | .s1 _ => q1sIdx k ++ q2Idx k
  | .mA _ => []
  | .gA _ => q1Idx k ++ q2sIdx k
  | .sA _ => q1sIdx k ++ q2Idx k
  | .s2 _ => q1sIdx k ++ q2Idx k
  | .mB _ => []
  | .gB _ => q1Idx k ++ q2sIdx k
  | .e _ => q1Idx k
  | .tg _ => q1Idx k ++ q2sIdx k
  | .tout _ => q1Idx k
  | .cyc ⟨0, _⟩ => q1sIdx k ++ q2Idx k
  | .cyc _ => q1Idx k ++ q2Idx k

/-- Slot vertex `s0 / s1 / s2` corresponding to an active slot `(cl, j)`. -/
def slotVert {ψ : DRFormula} : ActiveSlot ψ → NonPadE ψ
  | Sum.inl (c, ⟨0, _⟩) => .s0 (Sum.inl c)
  | Sum.inl (c, ⟨1, _⟩) => .s1 (Sum.inl c)
  | Sum.inl (c, ⟨2, _⟩) => .s2 c
  | Sum.inr (y, ⟨0, _⟩) => .s0 (Sum.inr y)
  | Sum.inr (y, ⟨1, _⟩) => .s1 (Sum.inr y)

/-- Variable port vertex (`a0`, `a1`, or `a2`) feeding slot `0` of clause `cl`. -/
def portOfCl0 (ψ : DRFormula) : DRClauseId ψ → NonPadE ψ
  | Sum.inl c => .a1 (c, ⟨0, by decide⟩)
  | Sum.inr y => if Roommates.Complexity.DegreeRestrictions.signOf ψ y then .a0 y else .a2 y

def portOfCl1 (ψ : DRFormula) : DRClauseId ψ → NonPadE ψ
  | Sum.inl c => .a1 (c, ⟨1, by decide⟩)
  | Sum.inr y =>
      let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      if Roommates.Complexity.DegreeRestrictions.signOf ψ ny then .a2 ny else .a0 ny

def portOfCl2 (ψ : DRFormula) (c : Fin ψ.clauses.length) : NonPadE ψ :=
  .a1 (c, ⟨2, by decide⟩)

/-- Linear AND-chain input 0 at gate `t`. -/
def chainOutE (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (t : Fin (numGates ψ)) : NonPadE ψ :=
  if t.val = 0 then
    .e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)
  else
    .tout ⟨t.val - 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩

/-- Parent AND-gate of clause output `e cl`. -/
def parentEE (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (cl : DRClauseId ψ) : NonPadE ψ :=
  let i := (clToFin ψ cl).val
  if i = 0 then
    .tg ⟨0, by dsimp [numGates, numCl]; omega⟩
  else
    .tg ⟨i - 1, by have := (clToFin ψ cl).isLt; dsimp [numGates, numCl] at this ⊢; omega⟩

/-- Root output vertex of the linear AND-chain (`tout (numGates ψ - 1)`). -/
def eRootE (ψ : DRFormula) (hm : 0 < ψ.clauses.length) : NonPadE ψ :=
  .tout ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩

/-- Last AND-gate (`tg (numGates ψ - 1)`). -/
def tgLastE (ψ : DRFormula) (hm : 0 < ψ.clauses.length) : NonPadE ψ :=
  .tg ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩

/-- Output gate (`gB` for 3-clauses, `gA` for 2-clauses) feeding `e cl`. -/
def gOutOf {ψ : DRFormula} : DRClauseId ψ → NonPadE ψ
  | Sum.inl c => .gB c
  | Sum.inr y => .gA (Sum.inr y)

/-- Explicit strict preference list of every vertex in `Deg2kEachV ψ k`. -/
def deg2kEachPref (ψ : DRFormula) (hm : 0 < ψ.clauses.length) (k : ℕ) (hk : 1 ≤ k) :
    Deg2kEachV ψ k → List (Deg2kEachV ψ k)
  | Sum.inr (u, p) =>
      (padNeigh k hk p).map (mkEP u) ++
      if p ∈ eachPadBlocks k u then [mkE u] else []
  | Sum.inl u =>
      match u with
      | .a0 y =>
          [mkE (.b0 y)] ++ privE u (q1Idx k) ++
          [mkE (slotVert (negActSlot ψ y))] ++ privE u (q2Idx k)
      | .b0 y => [mkE (.a0 y), mkE (.a1 y)] ++ privE u (q1Idx k)
      | .a1 y =>
          [mkE (.b1 y), mkE (slotVert (posActSlot0 ψ y))] ++ privE u (q1sIdx k) ++
          [mkE (.b0 y)] ++ privE u (q2Idx k)
      | .b1 y => [mkE (.a1 y), mkE (.a2 y)] ++ privE u (q1Idx k)
      | .a2 y =>
          [mkE (.b2 y), mkE (slotVert (posActSlot1 ψ y))] ++ privE u (q1sIdx k) ++
          [mkE (.b1 y)] ++ privE u (q2Idx k)
      | .b2 y => [mkE (.a2 y), mkE (.c2 y)] ++ privE u (q1Idx k)
      | .c2 y => [mkE (.b2 y)]
      | .s0 cl =>
          [mkE (portOfCl0 ψ cl), mkE (.mA cl)] ++ privE u (q1sIdx k) ++
          [mkE (.gA cl)] ++ privE u (q2Idx k)
      | .s1 cl =>
          [mkE (portOfCl1 ψ cl), mkE (.mA cl)] ++ privE u (q1sIdx k) ++
          [mkE (.gA cl)] ++ privE u (q2Idx k)
      | .mA cl => [mkE (.s0 cl), mkE (.s1 cl)]
      | .gA cl =>
          let out : NonPadE ψ := match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)
          [mkE (.s0 cl), mkE (.s1 cl)] ++ privE u (q1Idx k) ++
          [mkE out] ++ privE u (q2sIdx k)
      | .sA c =>
          [mkE (.gA (Sum.inl c)), mkE (.mB c)] ++ privE u (q1sIdx k) ++
          [mkE (.gB c)] ++ privE u (q2Idx k)
      | .s2 c =>
          [mkE (portOfCl2 ψ c), mkE (.mB c)] ++ privE u (q1sIdx k) ++
          [mkE (.gB c)] ++ privE u (q2Idx k)
      | .mB c => [mkE (.sA c), mkE (.s2 c)]
      | .gB c =>
          [mkE (.sA c), mkE (.s2 c)] ++ privE u (q1Idx k) ++
          [mkE (.e (Sum.inl c))] ++ privE u (q2sIdx k)
      | .e cl => [mkE (parentEE ψ hm cl), mkE (gOutOf cl)] ++ privE u (q1Idx k)
      | .tg t =>
          [mkE (chainOutE ψ hm t),
           mkE (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))] ++
          privE u (q1Idx k) ++ [mkE (.tout t)] ++ privE u (q2sIdx k)
      | .tout t =>
          let parent : NonPadE ψ :=
            if h : t.val + 1 < numGates ψ then .tg ⟨t.val + 1, h⟩ else .cyc ⟨0, by decide⟩
          let fst : NonPadE ψ := if t.val + 1 < numGates ψ then parent else .tg t
          let snd : NonPadE ψ := if t.val + 1 < numGates ψ then .tg t else parent
          [mkE fst, mkE snd] ++ privE u (q1Idx k)
      | .cyc ⟨0, _⟩ =>
          [mkE (.cyc ⟨1, by decide⟩), mkE (eRootE ψ hm)] ++ privE u (q1sIdx k) ++
          [mkE (.cyc ⟨2, by decide⟩)] ++ privE u (q2Idx k)
      | .cyc ⟨1, _⟩ =>
          [mkE (.cyc ⟨2, by decide⟩)] ++ privE u (q1Idx k) ++
          [mkE (.cyc ⟨0, by decide⟩)] ++ privE u (q2Idx k)
      | .cyc ⟨2, _⟩ =>
          [mkE (.cyc ⟨0, by decide⟩)] ++ privE u (q1Idx k) ++
          [mkE (.cyc ⟨1, by decide⟩)] ++ privE u (q2Idx k)

theorem deg2kEachPref_length_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (v : Deg2kEachV ψ k) :
    (deg2kEachPref ψ hm k (by omega) v).length ≤ 2 * k := by
  have hk1 : 1 ≤ k := by omega
  rcases v with u | ⟨u, p⟩
  · cases u with
    | cyc i =>
      fin_cases i <;>
        (simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
          length_privE, length_q1Idx hk, length_q1sIdx hk, length_q2Idx hk]; omega)
    | _ =>
      simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
        length_privE, length_q1Idx hk, length_q1sIdx hk, length_q2Idx hk, length_q2sIdx hk]
      omega
  · simp only [deg2kEachPref, List.length_append, List.length_map, length_padNeigh hk1]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem finToCl_clToFin_e (ψ : DRFormula) (cl : DRClauseId ψ) :
    finToCl ψ (clToFin ψ cl) = cl := by
  rcases cl with c | y
  · simp [finToCl, clToFin, c.isLt]
  · have hge : ¬ (ψ.clauses.length + (occToFin ψ y).val < ψ.clauses.length) := by omega
    simp only [finToCl, clToFin, dif_neg hge]
    have hsub : (⟨ψ.clauses.length + (occToFin ψ y).val - ψ.clauses.length,
        by have := (occToFin ψ y).isLt; omega⟩ : Fin (3 * ψ.clauses.length)) = occToFin ψ y := by
      apply Fin.ext; dsimp only; omega
    rw [hsub]
    rcases y with ⟨c, j⟩
    simp only [finToOcc, occToFin]
    refine congrArg Sum.inr (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only
    · have hj := j.isLt; omega
    · have hj := j.isLt; omega

private theorem clToFin_finToCl_e (ψ : DRFormula) (i : Fin (numCl ψ)) :
    clToFin ψ (finToCl ψ i) = i := by
  unfold finToCl
  split_ifs with h
  · ext; simp [clToFin]
  · ext
    simp only [clToFin, occToFin, finToOcc]
    have hi := i.isLt; dsimp [numCl] at hi
    omega

private theorem mem_privE_iff {ψ : DRFormula} {k : ℕ} {u : NonPadE ψ} {ls : List (LocalPad k)}
    {z : Deg2kEachV ψ k} : z ∈ privE u ls ↔ ∃ p ∈ ls, z = mkEP u p := by
  simp [privE, eq_comm]

private theorem nodup_nonpad_pads_two {α : Type*} {a b : α} {l1 l2 : List α}
    (hab : a ≠ b) (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : List.Disjoint l1 l2)
    (ha1 : a ∉ l1) (ha2 : a ∉ l2) (hb1 : b ∉ l1) (hb2 : b ∉ l2) :
    ([a] ++ l1 ++ [b] ++ l2).Nodup := by
  rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
    List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append, List.nodup_cons]
  refine ⟨by tauto, h1, ⟨hb2, h2⟩, fun x hx y hy hxy => ?_⟩
  subst hxy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hb1 hx
  · exact hd hx hy

private theorem nodup_nonpad_pads_three {α : Type*} {a b c : α} {l1 l2 : List α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : List.Disjoint l1 l2)
    (ha1 : a ∉ l1) (ha2 : a ∉ l2) (hb1 : b ∉ l1) (hb2 : b ∉ l2) (hc1 : c ∉ l1) (hc2 : c ∉ l2) :
    ([a, b] ++ l1 ++ [c] ++ l2).Nodup := by
  rw [List.append_assoc, List.append_assoc, List.cons_append, List.singleton_append,
    List.singleton_append, List.nodup_cons, List.mem_cons, List.mem_append, List.mem_cons,
    List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append, List.nodup_cons]
  refine ⟨by tauto, by tauto, h1, ⟨hc2, h2⟩, fun x hx y hy hxy => ?_⟩
  subst hxy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hc1 hx
  · exact hd hx hy

private theorem deg2kEachPref_nodup (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg2kEachV ψ k) :
    (deg2kEachPref ψ hm k hk v).Nodup := by
  have hnp : ∀ (u x : NonPadE ψ) (ls : List (LocalPad k)), mkE x ∉ privE u ls := by
    intro u x ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  have hdisj : ∀ (u : NonPadE ψ) {l1 l2 : List (LocalPad k)},
      List.Disjoint l1 l2 → List.Disjoint (privE u l1) (privE u l2) := by
    intro u l1 l2 hd z hz1 hz2
    rcases mem_privE_iff.mp hz1 with ⟨p, hp, rfl⟩
    rcases mem_privE_iff.mp hz2 with ⟨q, hq, hEq⟩
    exact hd hp (mkEP_inj u hEq ▸ hq)
  rcases v with u | ⟨u, p⟩
  · cases u with
    | a0 y =>
      exact nodup_nonpad_pads_two (by unfold slotVert negActSlot; split_ifs <;> simp)
        (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | b0 y =>
      simp only [deg2kEachPref, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
      exact ⟨by push_neg; exact ⟨by simp, hnp _ _ _⟩, hnp _ _ _, nodup_privE _ (nodup_q1 k)⟩
    | a1 y =>
      rcases y with ⟨cy, jy⟩
      exact nodup_nonpad_pads_three
        (by fin_cases jy <;> simp [slotVert, posActSlot0])
        (by simp)
        (by fin_cases jy <;> simp [slotVert, posActSlot0])
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | b1 y =>
      simp only [deg2kEachPref, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
      exact ⟨by push_neg; exact ⟨by simp, hnp _ _ _⟩, hnp _ _ _, nodup_privE _ (nodup_q1 k)⟩
    | a2 y =>
      exact nodup_nonpad_pads_three (by unfold slotVert posActSlot1; split_ifs <;> simp)
        (by simp) (by unfold slotVert posActSlot1; split_ifs <;> simp)
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | b2 y =>
      simp only [deg2kEachPref, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
      exact ⟨by push_neg; exact ⟨by simp, hnp _ _ _⟩, hnp _ _ _, nodup_privE _ (nodup_q1 k)⟩
    | c2 y => simp [deg2kEachPref]
    | s0 cl =>
      exact nodup_nonpad_pads_three (by cases cl <;> simp [portOfCl0]; split_ifs <;> simp)
        (by cases cl <;> simp [portOfCl0]; split_ifs <;> simp) (by simp)
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | s1 cl =>
      exact nodup_nonpad_pads_three (by cases cl <;> simp [portOfCl1]; split_ifs <;> simp)
        (by cases cl <;> simp [portOfCl1]; split_ifs <;> simp) (by simp)
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | mA cl => simp [deg2kEachPref]
    | gA cl =>
      exact nodup_nonpad_pads_three (by simp) (by cases cl <;> simp) (by cases cl <;> simp)
        (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2s k)) (hdisj _ (disj_q1_q2s k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | sA c =>
      exact nodup_nonpad_pads_three (by simp) (by simp) (by simp)
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | s2 c =>
      exact nodup_nonpad_pads_three (by simp [portOfCl2]) (by simp [portOfCl2]) (by simp)
        (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | mB c => simp [deg2kEachPref]
    | gB c =>
      exact nodup_nonpad_pads_three (by simp) (by simp) (by simp)
        (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2s k)) (hdisj _ (disj_q1_q2s k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | e cl =>
      simp only [deg2kEachPref, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨?_, hnp _ _ _⟩, hnp _ _ _, nodup_privE _ (nodup_q1 k)⟩
      unfold parentEE gOutOf; dsimp only; cases cl <;> split_ifs <;> simp
    | tg t =>
      exact nodup_nonpad_pads_three
        (by
          unfold chainOutE; split_ifs with h0
          · intro hEq
            have hcl := NonPadE.e.inj (Sum.inl.inj hEq)
            have hfin := congrArg (clToFin ψ) hcl
            rw [clToFin_finToCl_e, clToFin_finToCl_e] at hfin
            have := congrArg Fin.val hfin; dsimp at this; omega
          · simp)
        (by
          unfold chainOutE; split_ifs with h0
          · simp
          · intro hEq; have := congrArg Fin.val (NonPadE.tout.inj (Sum.inl.inj hEq)); dsimp at this; omega)
        (by simp)
        (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2s k)) (hdisj _ (disj_q1_q2s k))
        (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
    | tout t =>
      simp only [deg2kEachPref, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨?_, hnp _ _ _⟩, hnp _ _ _, nodup_privE _ (nodup_q1 k)⟩
      split_ifs with h
      · intro hEq; have := congrArg Fin.val (NonPadE.tg.inj (Sum.inl.inj hEq)); dsimp at this; omega
      · simp
    | cyc i =>
      fin_cases i
      · exact nodup_nonpad_pads_three (by simp [eRootE]) (by simp) (by simp [eRootE])
          (nodup_privE _ (nodup_q1s k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1s_q2 k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_nonpad_pads_two (by simp)
          (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1_q2 k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
      · exact nodup_nonpad_pads_two (by simp)
          (nodup_privE _ (nodup_q1 k)) (nodup_privE _ (nodup_q2 k)) (hdisj _ (disj_q1_q2 k))
          (hnp _ _ _) (hnp _ _ _) (hnp _ _ _) (hnp _ _ _)
  · simp only [deg2kEachPref]
    split_ifs with hp
    · rw [List.nodup_append]
      refine ⟨(nodup_padNeigh hk p).map (mkEP_inj u), List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
      rw [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩
      rw [List.mem_singleton] at hy; subst hy; cases hEq
    · rw [List.append_nil]; exact (nodup_padNeigh hk p).map (mkEP_inj u)
private theorem deg2kEachPref_not_mem_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (v : Deg2kEachV ψ k) :
    v ∉ deg2kEachPref ψ hm k hk v := by
  have hnp : ∀ (u x : NonPadE ψ) (ls : List (LocalPad k)), mkE x ∉ privE u ls := by
    intro u x ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  rcases v with u | ⟨u, p⟩
  · cases u with
    | a0 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (((h | h) | h) | h)
      · cases h
      · exact hnp _ _ _ h
      · unfold slotVert negActSlot at h; split_ifs at h <;> cases h
      · exact hnp _ _ _ h
    | a1 y =>
      rcases y with ⟨cy, jy⟩
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · cases h
      · fin_cases jy <;> simp [slotVert, posActSlot0] at h
      · exact hnp _ _ _ h
      · cases h
      · exact hnp _ _ _ h
    | a2 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · cases h
      · unfold slotVert posActSlot1 at h; split_ifs at h <;> cases h
      · exact hnp _ _ _ h
      · cases h
      · exact hnp _ _ _ h
    | b0 _ | b1 _ | b2 _ | c2 _ | mA _ | mB _ =>
      simp [deg2kEachPref, hnp]
    | s0 cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · rcases cl with c | y
        · simp [portOfCl0] at h
        · simp only [portOfCl0] at h; split_ifs at h <;> cases h
      · cases h
      · exact hnp _ _ _ h
      · cases h
      · exact hnp _ _ _ h
    | s1 cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · rcases cl with c | y
        · simp [portOfCl1] at h
        · simp only [portOfCl1] at h; split_ifs at h <;> cases h
      · cases h
      · exact hnp _ _ _ h
      · cases h
      · exact hnp _ _ _ h
    | gA cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · cases h
      · cases h
      · exact hnp _ _ _ h
      · cases cl <;> cases h
      · exact hnp _ _ _ h
    | sA _ | s2 _ | gB _ =>
      simp [deg2kEachPref, portOfCl2, hnp]
    | e cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · unfold parentEE at h; dsimp only at h; split_ifs at h <;> cases h
      · unfold gOutOf at h; cases cl <;> cases h
      · exact hnp _ _ _ h
    | tg t =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((((h | h) | h) | h) | h)
      · unfold chainOutE at h; split_ifs at h <;> cases h
      · cases h
      · exact hnp _ _ _ h
      · cases h
      · exact hnp _ _ _ h
    | tout t =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h)
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · exact hnp _ _ _ h
    | cyc i =>
      fin_cases i <;>
        (simp only [deg2kEachPref, eRootE, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, hnp]; simp)
  · simp only [deg2kEachPref, List.mem_append, List.mem_map]
    rintro (⟨q, hq, hEq⟩ | h2)
    · exact not_mem_padNeigh_self hk p ((mkEP_inj u hEq) ▸ hq)
    · split_ifs at h2 <;> simp at h2

private theorem mem_deg2kEachPref_pad_of_nonpad (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u u' : NonPadE ψ) (p : LocalPad k) :
    mkEP u' p ∈ deg2kEachPref ψ hm k hk (mkE u) ↔ u' = u ∧ p ∈ eachPadBlocks k u := by
  have h1 : ∀ (v : NonPadE ψ) (ls : List (LocalPad k)),
      mkEP u' p ∈ privE v ls ↔ u' = v ∧ p ∈ ls := by
    intro v ls
    simp only [mem_privE_iff, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, hEq1, hEq2⟩; exact ⟨hEq1, hEq2.symm ▸ hq⟩
    · rintro ⟨rfl, hp⟩; exact ⟨p, hp, rfl, rfl⟩
  cases u with
  | cyc i =>
    fin_cases i <;> simp [deg2kEachPref, eachPadBlocks, h1, and_or_left]
  | _ =>
    simp [deg2kEachPref, eachPadBlocks, h1, and_or_left]
private theorem deg2kEachPref_symm (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {v w : Deg2kEachV ψ k}
    (h : w ∈ deg2kEachPref ψ hm k hk v) : v ∈ deg2kEachPref ψ hm k hk w := by
  have hnp : ∀ (u x : NonPadE ψ) (ls : List (LocalPad k)), mkE x ∉ privE u ls := by
    intro u x ls hx; rcases mem_privE_iff.mp hx with ⟨_, _, hEq⟩; cases hEq
  rcases v with u | ⟨u, p⟩ <;> rcases w with w | ⟨u', q⟩
  · -- non-pad to non-pad
    cases u with
    | a0 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with h | h
      · cases h; simp [deg2kEachPref]
      · unfold slotVert negActSlot at h
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp only [hs, ↓reduceIte] at h
        · cases h; simp [deg2kEachPref, portOfCl1,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]
        · cases h; simp [deg2kEachPref, portOfCl0, hs]
    | b0 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with h | h <;> (cases h; simp [deg2kEachPref])
    | a1 y =>
      rcases y with ⟨cy, jy⟩
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · cases h; simp [deg2kEachPref]
      · fin_cases jy
        · simp only [slotVert, posActSlot0] at h; cases h; simp [deg2kEachPref, portOfCl0]
        · simp only [slotVert, posActSlot0] at h; cases h; simp [deg2kEachPref, portOfCl1]
        · simp only [slotVert, posActSlot0] at h; cases h; simp [deg2kEachPref, portOfCl2]
      · cases h; simp [deg2kEachPref]
    | b1 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with h | h <;> (cases h; simp [deg2kEachPref])
    | a2 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · cases h; simp [deg2kEachPref]
      · unfold slotVert posActSlot1 at h
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp only [hs, ↓reduceIte] at h
        · cases h; simp [deg2kEachPref, portOfCl0, hs]
        · cases h; simp [deg2kEachPref, portOfCl1,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc, hs]
      · cases h; simp [deg2kEachPref]
    | b2 y =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with h | h <;> (cases h; simp [deg2kEachPref])
    | c2 y =>
      simp only [deg2kEachPref, List.mem_singleton] at h; cases h; simp [deg2kEachPref]
    | s0 cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · rcases cl with c | y
        · simp only [portOfCl0] at h; cases h; simp [deg2kEachPref, slotVert, posActSlot0]
        · simp only [portOfCl0] at h
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;>
            simp only [hs, ↓reduceIte] at h
          · cases h; simp [deg2kEachPref, slotVert, posActSlot1, hs]
          · cases h; simp [deg2kEachPref, slotVert, negActSlot, hs]
      · cases h; simp [deg2kEachPref]
      · cases h; simp [deg2kEachPref]
    | s1 cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · rcases cl with c | y
        · simp only [portOfCl1] at h; cases h; simp [deg2kEachPref, slotVert, posActSlot0]
        · simp only [portOfCl1] at h
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ
              (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;>
            simp only [hs, ↓reduceIte] at h
          · cases h; simp [deg2kEachPref, slotVert, negActSlot, hs,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
          · cases h; simp [deg2kEachPref, slotVert, posActSlot1, hs,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
      · cases h; simp [deg2kEachPref]
      · cases h; simp [deg2kEachPref]
    | mA cl =>
      simp only [deg2kEachPref, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (cases h; simp [deg2kEachPref])
    | gA cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · cases h; simp [deg2kEachPref]
      · cases h; simp [deg2kEachPref]
      · rcases cl with c | y <;> (cases h; simp [deg2kEachPref, gOutOf])
    | sA c =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h <;> (cases h; simp [deg2kEachPref])
    | s2 c =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · simp only [portOfCl2] at h; cases h; simp [deg2kEachPref, slotVert, posActSlot0]
      · cases h; simp [deg2kEachPref]
      · cases h; simp [deg2kEachPref]
    | mB c =>
      simp only [deg2kEachPref, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> (cases h; simp [deg2kEachPref])
    | gB c =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h <;> (cases h; simp [deg2kEachPref, gOutOf])
    | e cl =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with h | h
      · unfold parentEE at h; dsimp only at h
        split_ifs at h with h0
        · cases h
          have hcl : finToCl ψ ⟨0, by dsimp [numCl]; omega⟩ = cl := by
            have : clToFin ψ cl = ⟨0, by dsimp [numCl]; omega⟩ := Fin.ext h0
            rw [← this, finToCl_clToFin_e]
          simp [deg2kEachPref, chainOutE, hcl]
        · cases h
          have hcl : finToCl ψ ⟨(clToFin ψ cl).val - 1 + 1, by
              have := (clToFin ψ cl).isLt; dsimp [numCl] at this ⊢; omega⟩ = cl := by
            have : (⟨(clToFin ψ cl).val - 1 + 1, by
                have := (clToFin ψ cl).isLt; dsimp [numCl] at this ⊢; omega⟩ : Fin (numCl ψ)) =
                clToFin ψ cl := Fin.ext (by dsimp; omega)
            rw [this, finToCl_clToFin_e]
          simp [deg2kEachPref, hcl]
      · rcases cl with c | y <;> (simp only [gOutOf] at h; cases h; simp [deg2kEachPref])
    | tg t =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      rcases h with (h | h) | h
      · unfold chainOutE at h
        split_ifs at h with h0
        · cases h
          have ht : (⟨0, by dsimp [numGates, numCl]; omega⟩ : Fin (numGates ψ)) = t :=
            Fin.ext h0.symm
          simp [deg2kEachPref, parentEE, clToFin_finToCl_e, ht]
        · cases h
          have hlt : t.val - 1 + 1 < numGates ψ := by have := t.isLt; omega
          have ht : (⟨t.val - 1 + 1, hlt⟩ : Fin (numGates ψ)) = t := Fin.ext (by dsimp; omega)
          simp [deg2kEachPref, hlt, ht]
      · cases h
        have hnz : (⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ :
            Fin (numCl ψ)).val ≠ 0 := by dsimp; omega
        simp [deg2kEachPref, parentEE, clToFin_finToCl_e]
      · cases h
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        split_ifs <;> simp
    | tout t =>
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        hnp] at h
      split_ifs at h with hlt
      · rcases h with h | h
        · cases h; simp [deg2kEachPref, chainOutE]
        · cases h; simp [deg2kEachPref]
      · rcases h with h | h
        · cases h; simp [deg2kEachPref]
        · cases h
          have ht : (⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ : Fin (numGates ψ)) = t :=
            Fin.ext (by dsimp only; have := t.isLt; omega)
          simp [deg2kEachPref, eRootE, ht]
    | cyc i =>
      fin_cases i
      · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnp] at h
        rcases h with (h | h) | h
        · cases h; simp [deg2kEachPref]
        · cases h
          have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
          simp [deg2kEachPref, eRootE, hnot]
        · cases h; simp [deg2kEachPref]
      · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnp] at h
        rcases h with h | h <;> (cases h; simp [deg2kEachPref])
      · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          hnp] at h
        rcases h with h | h <;> (cases h; simp [deg2kEachPref])
  · -- non-pad to pad
    rcases (mem_deg2kEachPref_pad_of_nonpad ψ hm hk u u' q).mp h with ⟨rfl, hq⟩
    simp [deg2kEachPref, hq]
  · -- pad to non-pad
    simp only [deg2kEachPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, _, hEq⟩ | h2
    · cases hEq
    · split_ifs at h2 with hp
      · simp only [List.mem_singleton] at h2; cases h2
        exact (mem_deg2kEachPref_pad_of_nonpad ψ hm hk u u p).mpr ⟨rfl, hp⟩
      · simp at h2
  · -- pad to pad
    simp only [deg2kEachPref, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, hEq⟩ | h2
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      simp only [deg2kEachPref, List.mem_append, List.mem_map]
      exact Or.inl ⟨p, padNeigh_symm hk hr, rfl⟩
    · split_ifs at h2 <;> simp at h2

/-- Graph of the degree-`2k` construction on `ψ`. -/
def deg2kEachGraph (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (Deg2kEachV ψ k) :=
  Roommates.Complexity.listGraph (deg2kEachPref ψ hm k hk)
    (deg2kEachPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg2kEachPref_symm ψ hm hk h)

instance instDecidableRelDeg2kEachGraph (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) : DecidableRel (deg2kEachGraph ψ hm hk).Adj :=
  Roommates.Complexity.listGraphDecidable (deg2kEachPref ψ hm k hk)
    (deg2kEachPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg2kEachPref_symm ψ hm hk h)

/-- Strict preference profile of the degree-`2k` construction on `ψ`. -/
def deg2kEachProfile (ψ : DRFormula) (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg2kEachGraph ψ hm hk) :=
  Roommates.Complexity.listProfile (deg2kEachPref ψ hm k hk)
    (deg2kEachPref_nodup ψ hm hk)
    (deg2kEachPref_not_mem_self ψ hm hk)
    (fun _ _ h => deg2kEachPref_symm ψ hm hk h)

/-- Every vertex of `deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)` has degree at most `2 * k` (`k ≥ 2`). -/
theorem deg2kEachGraph_degree_le (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (v : Deg2kEachV ψ k) :
    ((deg2kEachGraph ψ hm (by omega)).neighborFinset v).card ≤ 2 * k := by
  have hk1 : 1 ≤ k := by omega
  have hsub : (deg2kEachGraph ψ hm hk1).neighborFinset v ⊆
      (deg2kEachPref ψ hm k hk1 v).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (deg2kEachPref_length_le ψ hm hk v))

/- ## Section 2c: Rank Helpers and Pad-Pool Locking -/

private theorem idxOf_append_cons_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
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

private theorem deg2kEachProfile_rank_of_split (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u v : Deg2kEachV ψ k} {pre post : List (Deg2kEachV ψ k)}
    (hsp : deg2kEachPref ψ hm k hk u = pre ++ v :: post) :
    (deg2kEachProfile ψ hm hk).rank u v = pre.length + 1 := by
  have hmem : v ∈ deg2kEachPref ψ hm k hk u := by rw [hsp]; simp
  have hne : v ≠ u := fun h => deg2kEachPref_not_mem_self ψ hm hk u (h ▸ hmem)
  change Roommates.Complexity.listRank (deg2kEachPref ψ hm k hk) u v = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem]
  letI : BEq (Deg2kEachV ψ k) := instBEqOfDecidableEq
  have hnd : (pre ++ v :: post).Nodup := hsp ▸ deg2kEachPref_nodup ψ hm hk u
  simpa [hsp] using idxOf_append_cons_of_nodup hnd

private theorem deg2kEachProfile_rank_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : Deg2kEachV ψ k) :
    (deg2kEachProfile ψ hm hk).rank u u = (deg2kEachPref ψ hm k hk u).length + 1 := by
  change Roommates.Complexity.listRank (deg2kEachPref ψ hm k hk) u u = _
  simp [Roommates.Complexity.listRank]

private theorem deg2kEachProfile_rank_pad_int (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadE ψ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (deg2kEachProfile ψ hm hk).rank (mkEP u (i, b)) (mkEP u (j, !b)) = padPos k hk i j + 1 := by
  have hmem : (j, !b) ∈ padNeigh k hk (i, b) := (mem_padNeigh_iff hk (i, b) (j, !b)).mpr rfl
  have hmem' : mkEP u (j, !b) ∈ deg2kEachPref ψ hm k hk (mkEP u (i, b)) := by
    simp only [deg2kEachPref, List.mem_append, List.mem_map]; exact Or.inl ⟨(j, !b), hmem, rfl⟩
  have hne : mkEP u (j, !b) ≠ mkEP u (i, b) := fun h => by
    have := congrArg Prod.snd (Prod.mk.inj (Sum.inr.inj h)).2; cases b <;> simp at this
  change Roommates.Complexity.listRank (deg2kEachPref ψ hm k hk) _ _ = _
  unfold Roommates.Complexity.listRank
  rw [if_neg hne, if_pos hmem']
  letI : BEq (Deg2kEachV ψ k) := instBEqOfDecidableEq
  have hidx_pre : List.idxOf (mkEP u (j, !b))
      ((padNeigh k hk (i, b)).map (mkEP u) ++
        if (i, b) ∈ eachPadBlocks k u then [mkE u] else []) =
      List.idxOf (mkEP u (j, !b)) ((padNeigh k hk (i, b)).map (mkEP u)) :=
    List.idxOf_append_of_mem (List.mem_map.mpr ⟨(j, !b), hmem, rfl⟩)
  have hmap : List.idxOf (mkEP u (j, !b)) ((padNeigh k hk (i, b)).map (mkEP u)) =
      List.idxOf (j, !b) (padNeigh k hk (i, b)) := by
    have hnd := nodup_padNeigh hk (i, b)
    rcases List.append_of_mem hmem with ⟨l1, l2, hl⟩
    rw [hl, List.map_append, List.map_cons]
    have h1 := idxOf_append_cons_of_nodup
      (pre := l1.map (mkEP u)) (post := l2.map (mkEP u)) (x := mkEP u (j, !b))
      (by rw [← List.map_cons, ← List.map_append, ← hl]; exact hnd.map (mkEP_inj u))
    have h2 := idxOf_append_cons_of_nodup (pre := l1) (post := l2) (x := (j, !b))
      (by rw [← hl]; exact hnd)
    rw [h1, h2, List.length_map]
  have hp := idxOf_padNeigh hk (i := i) (j := j) (b := b)
  dsimp only [deg2kEachPref]
  exact congrArg (· + 1) (hidx_pre.trans (hmap.trans hp))

private theorem deg2kEachProfile_rank_pad_self (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadE ψ) (p : LocalPad k) :
    2 * k ≤ (deg2kEachProfile ψ hm hk).rank (mkEP u p) (mkEP u p) := by
  rw [deg2kEachProfile_rank_self]
  simp only [deg2kEachPref, List.length_append, List.length_map, length_padNeigh hk]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem deg2kEachProfile_rank_pad_ext (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadE ψ) (p : LocalPad k) (x : Deg2kEachV ψ k)
    (hadj : (deg2kEachGraph ψ hm hk).Adj (mkEP u p) x)
    (hnp : ∀ q : LocalPad k, x ≠ mkEP u q) :
    (deg2kEachProfile ψ hm hk).rank (mkEP u p) x = 2 * k := by
  change x ∈ deg2kEachPref ψ hm k hk (mkEP u p) at hadj
  simp only [deg2kEachPref, List.mem_append, List.mem_map] at hadj
  rcases hadj with ⟨q, _, rfl⟩ | h2
  · exact absurd rfl (hnp q)
  · split_ifs at h2 with hp
    · simp only [List.mem_singleton] at h2; subst h2
      have hsp : deg2kEachPref ψ hm k hk (mkEP u p) =
          (padNeigh k hk p).map (mkEP u) ++ mkE u :: [] := by
        simp [deg2kEachPref, hp]
      rw [deg2kEachProfile_rank_of_split ψ hm hk hsp, List.length_map, length_padNeigh hk]; omega
    · simp at h2

private theorem deg2kEachGraph_adj_pad_pad (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u v : NonPadE ψ) (p q : LocalPad k) :
    (deg2kEachGraph ψ hm hk).Adj (mkEP u p) (mkEP v q) ↔ v = u ∧ q.2 = !p.2 := by
  change mkEP v q ∈ deg2kEachPref ψ hm k hk (mkEP u p) ↔ _
  simp only [deg2kEachPref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨r, hr, hEq⟩ | h2)
    · rcases Prod.mk.inj (Sum.inr.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, (mem_padNeigh_iff hk p r).mp hr⟩
    · split_ifs at h2 <;> simp at h2
  · rintro ⟨rfl, hopp⟩
    exact Or.inl ⟨q, (mem_padNeigh_iff hk p q).mpr hopp, rfl⟩

private theorem deg2kEach_lock_one_pad_pool (ψ : DRFormula) (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) (u : NonPadE ψ) {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm hk) μ) :
    ∃ μ' : Matching (Deg2kEachV ψ k),
      KReachable (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ μ' ∧
      (∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ'.val (mkEP u p) = mkEP u q) ∧
      (∀ p q : LocalPad k,
        ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ'
            (mkEP u p) (mkEP u q)) ∧
      (∀ x, (∀ p : LocalPad k, x ≠ mkEP u p) → (∀ p : LocalPad k, μ.val x ≠ mkEP u p) →
        μ'.val x = μ.val x) ∧
      (∀ x, (∀ p : LocalPad k, x ≠ mkEP u p) → ∀ p : LocalPad k, μ'.val x ≠ mkEP u p) :=
  padPool_stage1_lock hk (mkEP u) (mkEP_inj u) hacc
    (fun i j b => (deg2kEachGraph_adj_pad_pad ψ hm hk u u (i, b) (j, !b)).mpr ⟨rfl, rfl⟩)
    (fun i j b => deg2kEachProfile_rank_pad_int ψ hm hk u i j b)
    (fun p q h => ((deg2kEachGraph_adj_pad_pad ψ hm hk u u p q).mp h).2)
    (fun p => deg2kEachProfile_rank_pad_self ψ hm hk u p)
    (fun p x hadj hnp => by rw [deg2kEachProfile_rank_pad_ext ψ hm hk u p x hadj hnp])

/-- All local pad pools are internally matched and internally `k`-stable. -/
private def PadsLocked {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k)
    (μ : Matching (Deg2kEachV ψ k)) : Prop :=
  (∀ u : NonPadE ψ, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkEP u p) = mkEP u q) ∧
  (∀ u : NonPadE ψ, ∀ p q : LocalPad k,
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ
        (mkEP u p) (mkEP u q))

private theorem kReachable_isAcceptable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {rank : α → α → ℕ} {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable G μ) (hr : KReachable G rank k μ μ') : IsAcceptable G μ' := by
  induction hr with
  | refl => exact hacc
  | tail _ hst ih =>
    rcases hst with ⟨ha, _, _, hbp, rfl⟩
    exact blockingMove_isAcceptable ha hbp.1 hbp.2.1

private theorem no_bp_touching_pad_of_padsLocked {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg2kEachV ψ k)} (hpad : PadsLocked hm hk μ)
    (u : NonPadE ψ) (p : LocalPad k) (x : Deg2kEachV ψ k) :
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ (mkEP u p) x := by
  intro hbp
  rcases x with v | ⟨v, q⟩
  · rcases hpad.1 u p with ⟨q, hq2, hmu⟩
    have hrext : (deg2kEachProfile ψ hm hk).rank (mkEP u p) (mkE v) = 2 * k :=
      deg2kEachProfile_rank_pad_ext ψ hm hk u p (mkE v) hbp.1 (fun _ h => by cases h)
    have hrint : (deg2kEachProfile ψ hm hk).rank (mkEP u p) (mkEP u q) = padPos k hk p.1 q.1 + 1 := by
      have h1 := deg2kEachProfile_rank_pad_int ψ hm hk u p.1 q.1 p.2
      have hp : (p.1, p.2) = p := Prod.eta p
      have hq : (q.1, !p.2) = q := Prod.ext rfl hq2.symm
      rw [hp, hq] at h1; exact h1
    have hlt := padPos_lt hk p.1 q.1
    have hge := hbp.2.2.1
    rw [hrext, hmu, hrint] at hge; omega
  · have hvu : v = u := ((deg2kEachGraph_adj_pad_pad ψ hm hk u v p q).mp hbp.1).1
    subst hvu; exact hpad.2 v p q hbp

private theorem partner_nonpad_of_padsLocked {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg2kEachV ψ k)} (hpad : PadsLocked hm hk μ)
    (u : NonPadE ψ) : ∃ w : NonPadE ψ, μ.val (mkE u) = mkE w := by
  cases hm_u : μ.val (mkE u) with
  | inl w => exact ⟨w, rfl⟩
  | inr up =>
    rcases up with ⟨v, p⟩
    rcases hpad.1 v p with ⟨q, _, hq⟩
    have hinv := congrArg μ.val hm_u
    rw [μ.property, hq] at hinv; cases hinv

private theorem stage1_lock_all_pads {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm hk) μ₀) :
    ∃ μ₁ : Matching (Deg2kEachV ψ k),
      KReachable (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ₀ μ₁ ∧
      PadsLocked hm hk μ₁ ∧
      (∀ u v : NonPadE ψ, μ₀.val (mkE u) = mkE v → μ₁.val (mkE u) = mkE v) := by
  classical
  have hind : ∀ (S : Finset (NonPadE ψ)),
      ∃ μ : Matching (Deg2kEachV ψ k),
        KReachable (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ₀ μ ∧
        (∀ u ∈ S, ∀ p : LocalPad k, ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkEP u p) = mkEP u q) ∧
        (∀ u ∈ S, ∀ p q : LocalPad k,
          ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ
              (mkEP u p) (mkEP u q)) ∧
        (∀ u v : NonPadE ψ, μ₀.val (mkE u) = mkE v → μ.val (mkE u) = mkE v) := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨μ₀, .refl, by simp, by simp, fun _ _ h => h⟩
    | @insert w S hw ih =>
      rcases ih with ⟨μ, hreach, hmatch, hnobp, hpres⟩
      have hacc_μ := kReachable_isAcceptable hacc hreach
      obtain ⟨μ', hstep_r, hm_w, hnb_w, hkeep, _⟩ := deg2kEach_lock_one_pad_pool ψ hm hk w hacc_μ
      refine ⟨μ', hreach.trans hstep_r, ?_, ?_, ?_⟩
      · intro u hu p
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hm_w p
        · have huw : u ≠ w := fun h => hw (h ▸ huS)
          rcases hmatch u huS p with ⟨q, hq2, hmu⟩
          rw [hkeep (mkEP u p) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
            (fun _ h => by rw [hmu] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)]
          exact ⟨q, hq2, hmu⟩
      · intro u hu p q hbp
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hnb_w p q hbp
        · have huw : u ≠ w := fun h => hw (h ▸ huS)
          rcases hmatch u huS p with ⟨qp, _, hqp⟩
          rcases hmatch u huS q with ⟨qq, _, hqq⟩
          have hkp : μ'.val (mkEP u p) = μ.val (mkEP u p) :=
            hkeep (mkEP u p) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqp] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
          have hkq : μ'.val (mkEP u q) = μ.val (mkEP u q) :=
            hkeep (mkEP u q) (fun _ h => huw (Prod.mk.inj (Sum.inr.inj h)).1)
              (fun _ h => by rw [hqq] at h; exact huw (Prod.mk.inj (Sum.inr.inj h)).1)
          exact hnobp u huS p q ⟨hbp.1, by rw [← hkp]; exact hbp.2.1, by rw [← hkp]; exact hbp.2.2.1, by rw [← hkq]; exact hbp.2.2.2⟩
      · intro u v huv
        have hmu := hpres u v huv
        rw [hkeep (mkE u) (fun _ h => by cases h) (fun _ h => by rw [hmu] at h; cases h)]
        exact hmu
  obtain ⟨μ₁, hr, hm1, hnb1, hpr1⟩ := hind Finset.univ
  exact ⟨μ₁, hr, ⟨fun u => hm1 u (Finset.mem_univ u), fun u => hnb1 u (Finset.mem_univ u)⟩, hpr1⟩

/-- Stabilize a matching on a closed bipartite induced subgraph `S = {x | P x}` via
`BipartiteWeak.weakConverges_of_two_coloring`, leaving all vertices outside `S` untouched. -/
private theorem stabilize_closed_bipartite_subgraph {α : Type*} [Fintype α] [DecidableEq α]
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
  have haccS₀ : IsAcceptable GS (restr μ₀ hclosed₀) := by
    intro a
    rcases hacc₀ a.val with hs | hadj
    · exact Or.inl (Subtype.ext hs)
    · exact Or.inr hadj
  have hlift : ∀ {σ : Matching (Subtype P)},
      KReachable GS rkS k (restr μ₀ hclosed₀) σ →
      ∃ (ν : Matching α) (hcl : ∀ x, P x → P (ν.val x)),
        KReachable G rank k μ₀ ν ∧
        (∀ x, ¬ P x → ν.val x = μ₀.val x) ∧
        restr ν hcl = σ := by
    intro σ hr
    induction hr with
    | refl => exact ⟨μ₀, hclosed₀, .refl, fun _ _ => rfl, rfl⟩
    | @tail σm σ' _ hstep ih =>
      rcases ih with ⟨νm, hclm, hrm, hkeepm, hEqm⟩
      rcases hstep with ⟨_, a, b, hbp, rfl⟩
      have hacc_m := kReachable_isAcceptable hacc₀ hrm
      have hbpG : IsKBlockingPair G rank k νm a.val b.val := by
        refine ⟨hbp.1, ?_, ?_, ?_⟩
        · intro heq; apply hbp.2.1; rw [← hEqm]; exact Subtype.ext heq
        · have h1 := hbp.2.2.1; rw [← hEqm] at h1; exact h1
        · have h2 := hbp.2.2.2; rw [← hEqm] at h2; exact h2
      let ν' := blockingMove νm (G.ne_of_adj hbpG.1) hbpG.2.1
      have hstepG : KBlockingStep G rank k νm ν' := ⟨hacc_m, a.val, b.val, hbpG, rfl⟩
      have hkeep_step : ∀ x, ¬ P x → ν'.val x = νm.val x := by
        intro x hnx
        change blockingMoveFun νm a.val b.val x = νm.val x
        unfold blockingMoveFun
        have hxa : x ≠ a.val := fun h => hnx (h ▸ a.property)
        have hxb : x ≠ b.val := fun h => hnx (h ▸ b.property)
        have hxma : x ≠ νm.val a.val := fun h => hnx (h ▸ hclm a.val a.property)
        have hxmb : x ≠ νm.val b.val := fun h => hnx (h ▸ hclm b.val b.property)
        rw [if_neg hxa, if_neg hxb, if_neg (not_or.mpr ⟨hxma, hxmb⟩)]
      have hcl' : ∀ x, P x → P (ν'.val x) := by
        intro x hx
        by_contra hnx
        have h1 : νm.val (ν'.val x) = x := by
          have := hkeep_step (ν'.val x) hnx
          rw [ν'.property] at this; exact this.symm
        have h2 : P (νm.val (ν'.val x)) := h1.symm ▸ hx
        have h3 := hclm (νm.val (ν'.val x)) h2
        rw [νm.property] at h3
        exact hnx h3
      have hEq' : restr ν' hcl' = blockingMove (restr νm hclm) (GS.ne_of_adj hbp.1)
          (by rw [hEqm]; exact hbp.2.1) := by
        apply Subtype.ext; apply Equiv.ext; intro u; apply Subtype.ext
        change blockingMoveFun νm a.val b.val u.val =
          (blockingMoveFun (restr νm hclm) a b u).val
        unfold blockingMoveFun
        by_cases h1 : u = a
        · subst h1; simp
        · have h1' : u.val ≠ a.val := fun h => h1 (Subtype.ext h)
          by_cases h2 : u = b
          · subst h2; simp [h1, h1']
          · have h2' : u.val ≠ b.val := fun h => h2 (Subtype.ext h)
            by_cases h3 : u = (restr νm hclm).val a
            · have h3' : u.val = νm.val a.val := congrArg Subtype.val h3
              rw [if_neg h1', if_neg h2', if_pos (Or.inl h3'), if_neg h1, if_neg h2,
                if_pos (Or.inl h3)]
            · have h3' : u.val ≠ νm.val a.val := fun h => h3 (Subtype.ext h)
              by_cases h4 : u = (restr νm hclm).val b
              · have h4' : u.val = νm.val b.val := congrArg Subtype.val h4
                rw [if_neg h1', if_neg h2', if_pos (Or.inr h4'), if_neg h1, if_neg h2,
                  if_pos (Or.inr h4)]
              · have h4' : u.val ≠ νm.val b.val := fun h => h4 (Subtype.ext h)
                rw [if_neg h1', if_neg h2', if_neg (not_or.mpr ⟨h3', h4'⟩),
                  if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h3, h4⟩)]
                rfl
      refine ⟨ν', hcl', hrm.tail hstepG, fun x hnx => (hkeep_step x hnx).trans (hkeepm x hnx), ?_⟩
      simpa [hEqm] using hEq'
  obtain ⟨σ, hrS, hstS⟩ :=
    Roommates.Convergence.BipartiteWeak.weakConverges_of_two_coloring GS rkS hk col hcol (restr μ₀ hclosed₀) haccS₀
  obtain ⟨ν, hclν, hrν, hkeepν, hEqν⟩ := hlift hrS
  refine ⟨ν, hrν, hkeepν, fun a b ha hb hbp => ?_⟩
  apply hstS.2 ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨hbp.1, ?_, ?_, ?_⟩
  · intro heq; apply hbp.2.1; rw [← hEqν] at heq; exact congrArg Subtype.val heq
  · have h1 := hbp.2.2.1; rw [← hEqν]; exact h1
  · have h2 := hbp.2.2.2; rw [← hEqν]; exact h2

/-- Predicate identifying the 3-cycle vertices `cyc 0, cyc 1, cyc 2`. -/
def isCyc {ψ : DRFormula} : NonPadE ψ → Bool
  | .cyc _ => true
  | _ => false

/-- Proper 2-coloring of all non-pad vertices outside the 3-cycle (`B_nonpad`). -/
def bColor {ψ : DRFormula} : NonPadE ψ → Bool
  | .a0 _ | .a1 _ | .a2 _ | .c2 _ | .mA _ | .gA _ | .mB _ | .gB _ | .tg _ => false
  | .b0 _ | .b1 _ | .b2 _ | .s0 _ | .s1 _ | .s2 _ | .sA _ | .e _ | .tout _ | .cyc _ => true

private theorem bColor_adj_ne {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u v : NonPadE ψ}
    (hu : isCyc u = false) (hv : isCyc v = false)
    (hadj : (deg2kEachGraph ψ hm hk).Adj (mkE u) (mkE v)) :
    bColor u ≠ bColor v := by
  have hnp : ∀ (x y : NonPadE ψ) (ls : List (LocalPad k)), mkE y ∉ privE x ls := by
    intro x y ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  change mkE v ∈ deg2kEachPref ψ hm k hk (mkE u) at hadj
  cases u with
  | cyc _ => simp [isCyc] at hu
  | a0 y =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with h | h
    · cases h; simp [bColor]
    · cases h; unfold slotVert negActSlot; split_ifs <;> simp [bColor]
  | a1 y =>
    rcases y with ⟨cy, jy⟩
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; simp [bColor]
    · cases h; fin_cases jy <;> simp [bColor, slotVert, posActSlot0]
    · cases h; simp [bColor]
  | a2 y =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; simp [bColor]
    · cases h; unfold slotVert posActSlot1; split_ifs <;> simp [bColor]
    · cases h; simp [bColor]
  | b0 _ | b1 _ | b2 _ | mA _ | mB _ =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with h | h <;> (cases h; simp [bColor])
  | c2 _ =>
    simp only [deg2kEachPref, List.mem_singleton] at hadj; cases hadj; simp [bColor]
  | s0 cl =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; rcases cl with c | y
      · simp [bColor, portOfCl0]
      · simp only [portOfCl0]; split_ifs <;> simp [bColor]
    · cases h; simp [bColor]
    · cases h; simp [bColor]
  | s1 cl =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; rcases cl with c | y
      · simp [bColor, portOfCl1]
      · simp only [portOfCl1]; split_ifs <;> simp [bColor]
    · cases h; simp [bColor]
    · cases h; simp [bColor]
  | gA cl =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; simp [bColor]
    · cases h; simp [bColor]
    · cases h; rcases cl with c | y <;> simp [bColor]
  | sA _ | s2 _ | gB _ =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h <;> (cases h; simp [bColor, portOfCl2])
  | e cl =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with h | h
    · cases h; unfold parentEE; dsimp only; split_ifs <;> simp [bColor]
    · cases h; rcases cl with c | y <;> simp [bColor, gOutOf]
  | tg t =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; unfold chainOutE; split_ifs <;> simp [bColor]
    · cases h; simp [bColor]
    · cases h; simp [bColor]
  | tout t =>
    simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    split_ifs at hadj with hlt
    · rcases hadj with h | h <;> (cases h; simp [bColor])
    · rcases hadj with h | h
      · cases h; simp [bColor]
      · cases h; simp [isCyc] at hv

private theorem adj_cyc_cases {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {i : Fin 3} {u : NonPadE ψ}
    (hadj : (deg2kEachGraph ψ hm hk).Adj (mkE (.cyc i)) (mkE u)) :
    isCyc u = true ∨ (i = ⟨0, by decide⟩ ∧ u = eRootE ψ hm) := by
  have hnp : ∀ (x y : NonPadE ψ) (ls : List (LocalPad k)), mkE y ∉ privE x ls := by
    intro x y ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  change mkE u ∈ deg2kEachPref ψ hm k hk (mkE (.cyc i)) at hadj
  fin_cases i
  · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with (h | h) | h
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr ⟨rfl, rfl⟩
    · cases h; exact Or.inl rfl
  · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with h | h <;> (cases h; exact Or.inl rfl)
  · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
    rcases hadj with h | h <;> (cases h; exact Or.inl rfl)

private theorem adj_eRoot_cases {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {u : NonPadE ψ}
    (hadj : (deg2kEachGraph ψ hm hk).Adj (mkE (eRootE ψ hm)) (mkE u)) :
    u = tgLastE ψ hm ∨ u = .cyc ⟨0, by decide⟩ := by
  have hnp : ∀ (x y : NonPadE ψ) (ls : List (LocalPad k)), mkE y ∉ privE x ls := by
    intro x y ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  change mkE u ∈ deg2kEachPref ψ hm k hk (mkE (eRootE ψ hm)) at hadj
  have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  simp only [eRootE, deg2kEachPref, hnot, ↓reduceDIte, ↓reduceIte, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, hnp] at hadj
  rcases hadj with h | h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr rfl
/-- Exact rank lemmas for `cyc 0, cyc 1, cyc 2`, and `eRootE`. -/
private theorem rk_cyc0_cyc1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) = 1 :=
  deg2kEachProfile_rank_of_split ψ hm hk (pre := []) rfl

private theorem rk_cyc0_eRoot {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) = 2 :=
  deg2kEachProfile_rank_of_split ψ hm hk (pre := [mkE (.cyc ⟨1, by decide⟩)]) rfl

private theorem rk_cyc0_cyc2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank
      (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨0, by decide⟩)) =
      ([mkE (.cyc ⟨1, by decide⟩), mkE (eRootE ψ hm)] ++ privE (.cyc ⟨0, by decide⟩) (q1sIdx k)) ++
      mkE (.cyc ⟨2, by decide⟩) :: privE (.cyc ⟨0, by decide⟩) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_cyc1_cyc2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) = 1 :=
  deg2kEachProfile_rank_of_split ψ hm hk (pre := []) rfl

private theorem rk_cyc1_cyc0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank
      (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨0, by decide⟩)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨1, by decide⟩)) =
      ([mkE (.cyc ⟨2, by decide⟩)] ++ privE (.cyc ⟨1, by decide⟩) (q1Idx k)) ++
      mkE (.cyc ⟨0, by decide⟩) :: privE (.cyc ⟨1, by decide⟩) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem rk_cyc2_cyc0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨0, by decide⟩)) = 1 :=
  deg2kEachProfile_rank_of_split ψ hm hk (pre := []) rfl

private theorem rk_cyc2_cyc1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank
      (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨2, by decide⟩)) =
      ([mkE (.cyc ⟨0, by decide⟩)] ++ privE (.cyc ⟨2, by decide⟩) (q1Idx k)) ++
      mkE (.cyc ⟨1, by decide⟩) :: privE (.cyc ⟨2, by decide⟩) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem rk_cyc_self {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.cyc i)) (mkE (.cyc i)) = 2 * k + 1 := by
  rw [deg2kEachProfile_rank_self]
  fin_cases i
  · dsimp only
    simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil, length_privE,
      length_q1sIdx hk, length_q2Idx hk]; omega
  · dsimp only
    simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil, length_privE,
      length_q1Idx hk, length_q2Idx hk]; omega
  · dsimp only
    simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil, length_privE,
      length_q1Idx hk, length_q2Idx hk]; omega

private theorem rk_eRoot_tgLast {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (eRootE ψ hm)) (mkE (tgLastE ψ hm)) = 1 := by
  have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  have hsp : deg2kEachPref ψ hm k hk (mkE (eRootE ψ hm)) =
      [] ++ mkE (tgLastE ψ hm) :: (mkE (.cyc ⟨0, by decide⟩) :: privE (eRootE ψ hm) (q1Idx k)) := by
    simp [eRootE, tgLastE, deg2kEachPref, hnot]
  exact deg2kEachProfile_rank_of_split ψ hm hk hsp

private theorem rk_eRoot_cyc0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 1 ≤ k) :
    (deg2kEachProfile ψ hm hk).rank (mkE (eRootE ψ hm)) (mkE (.cyc ⟨0, by decide⟩)) = 2 := by
  have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  have hsp : deg2kEachPref ψ hm k hk (mkE (eRootE ψ hm)) =
      [mkE (tgLastE ψ hm)] ++ mkE (.cyc ⟨0, by decide⟩) :: privE (eRootE ψ hm) (q1Idx k) := by
    simp [eRootE, tgLastE, deg2kEachPref, hnot]
  exact deg2kEachProfile_rank_of_split ψ hm hk hsp

private theorem rk_eRoot_self {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank
      (mkE (eRootE ψ hm)) (mkE (eRootE ψ hm)) = k + 2 := by
  have hnot : ¬ (numGates ψ - 1 + 1 < numGates ψ) := by dsimp [numGates, numCl]; omega
  rw [deg2kEachProfile_rank_self]
  simp only [eRootE, deg2kEachPref, hnot, ↓reduceDIte, ↓reduceIte, List.length_append,
    List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem bp_symm {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {x y : α} (h : IsKBlockingPair G rank k μ x y) :
    IsKBlockingPair G rank k μ y x :=
  ⟨h.1.symm, fun h' => h.2.1 (by have := congrArg μ.val h'; rw [μ.property] at this; exact this.symm),
    h.2.2.2, h.2.2.1⟩

/-- Stability certificate: once pads are locked, `cyc 0 ↔ eRoot`, `cyc 1 ↔ cyc 2`, and no pair
in `B_nonpad \ {eRoot}` blocks, the entire matching is `k`-stable (`k ≥ 2`). -/
private theorem isKStable_of_cyc0_eRoot {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hc0 : μ.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm))
    (hc1 : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩))
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → u ≠ eRootE ψ hm →
      isCyc v = false → v ≠ eRootE ψ hm →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v)) :
    IsKStable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
      (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have her : μ.val (mkE (eRootE ψ hm)) = mkE (.cyc ⟨0, by decide⟩) := by
    have := congrArg μ.val hc0; rw [μ.property] at this; exact this.symm
  have hc2 : μ.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) := by
    have := congrArg μ.val hc1; rw [μ.property] at this; exact this.symm
  refine ⟨hacc, fun x y hbp => ?_⟩
  rcases x with u | ⟨u, p⟩
  · rcases y with v | ⟨v, q⟩
    · have hno_c0 : ∀ w : NonPadE ψ,
          ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ
              (mkE (.cyc ⟨0, by decide⟩)) (mkE w) := by
        intro w hb
        rcases adj_cyc_cases hm hk1 hb.1 with hcw | ⟨_, rfl⟩
        · cases w with
          | cyc j =>
            fin_cases j
            · exact (deg2kEachGraph ψ hm hk1).loopless _ hb.1
            · have h1 := hb.2.2.1; rw [hc0, rk_cyc0_eRoot hm hk1, rk_cyc0_cyc1 hm hk1] at h1; omega
            · have h1 := hb.2.2.1; rw [hc0, rk_cyc0_eRoot hm hk1, rk_cyc0_cyc2 hm hk] at h1; omega
          | _ => simp [isCyc] at hcw
        · exact hb.2.1 hc0
      have hno_er : ∀ w : NonPadE ψ,
          ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ
              (mkE (eRootE ψ hm)) (mkE w) := by
        intro w hb
        rcases adj_eRoot_cases hm hk1 hb.1 with rfl | rfl
        · have h1 := hb.2.2.1; rw [her, rk_eRoot_cyc0 hm hk1, rk_eRoot_tgLast hm hk1] at h1; omega
        · exact hb.2.1 her
      by_cases hu0 : u = .cyc ⟨0, by decide⟩
      · subst hu0; exact hno_c0 v hbp
      · by_cases hv0 : v = .cyc ⟨0, by decide⟩
        · subst hv0; exact hno_c0 u (bp_symm hbp)
        · by_cases huer : u = eRootE ψ hm
          · subst huer; exact hno_er v hbp
          · by_cases hver : v = eRootE ψ hm
            · subst hver; exact hno_er u (bp_symm hbp)
            · cases hu : isCyc u
              · cases hv : isCyc v
                · exact hB u v hu huer hv hver hbp
                · cases v with
                  | cyc j =>
                    rcases adj_cyc_cases hm hk1 hbp.1.symm with hcu | ⟨hj0, _⟩
                    · rw [hu] at hcu; cases hcu
                    · subst hj0; exact hv0 rfl
                  | _ => simp [isCyc] at hv
              · cases u with
                | cyc i =>
                  rcases adj_cyc_cases hm hk1 hbp.1 with hcv | ⟨hi0, _⟩
                  · cases v with
                    | cyc j =>
                      fin_cases i <;> fin_cases j
                      · exact hu0 rfl
                      · exact hu0 rfl
                      · exact hu0 rfl
                      · exact hv0 rfl
                      · exact (deg2kEachGraph ψ hm hk1).loopless _ hbp.1
                      · exact hbp.2.1 hc1
                      · exact hv0 rfl
                      · exact hbp.2.1 hc2
                      · exact (deg2kEachGraph ψ hm hk1).loopless _ hbp.1
                    | _ => simp [isCyc] at hcv
                  · subst hi0; exact hu0 rfl
                | _ => simp [isCyc] at hu
    · exact no_bp_touching_pad_of_padsLocked hm hk1 hpad v q (mkE u) (bp_symm hbp)
  · exact no_bp_touching_pad_of_padsLocked hm hk1 hpad u p y hbp

/-- Case A: whenever pads are locked and `cyc 0` is matched to `eRootE`, a `k`-stable
matching is `KReachable`. -/
private theorem caseA_of_cyc0_eRoot {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hc0 : μ.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm)) :
    ∃ ν : Matching (Deg2kEachV ψ k),
      KReachable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ ν ∧
      IsKStable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k ν := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  let G := deg2kEachGraph ψ hm hk1
  let rk := (deg2kEachProfile ψ hm hk1).rank
  -- Step A1: ensure `cyc 1 ↔ cyc 2` while preserving pads and `cyc 0 ↔ eRoot`.
  have hstep1 : ∃ μ₁ : Matching (Deg2kEachV ψ k),
      KReachable G rk k μ μ₁ ∧ PadsLocked hm hk1 μ₁ ∧
      μ₁.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm) ∧
      μ₁.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) := by
    by_cases hc12 : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩)
    · exact ⟨μ, .refl, hpad, hc0, hc12⟩
    · have h1s : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) := by
        rcases partner_nonpad_of_padsLocked hm hk1 hpad (.cyc ⟨1, by decide⟩) with ⟨w, hw⟩
        by_cases hweq : w = .cyc ⟨1, by decide⟩
        · subst hweq; exact hw
        · have hadj : G.Adj (mkE (.cyc ⟨1, by decide⟩)) (mkE w) := by
            rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hweq (Sum.inl.inj h))
          rcases adj_cyc_cases hm hk1 hadj with hcw | ⟨h01, _⟩
          · cases w with
            | cyc j =>
              fin_cases j
              · have := congrArg μ.val hw; rw [μ.property, hc0] at this; cases this
              · exact False.elim (hweq rfl)
              · exact False.elim (hc12 hw)
            | _ => simp [isCyc] at hcw
          · cases h01
      have h2s : μ.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) := by
        rcases partner_nonpad_of_padsLocked hm hk1 hpad (.cyc ⟨2, by decide⟩) with ⟨w, hw⟩
        by_cases hweq : w = .cyc ⟨2, by decide⟩
        · subst hweq; exact hw
        · have hadj : G.Adj (mkE (.cyc ⟨2, by decide⟩)) (mkE w) := by
            rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hweq (Sum.inl.inj h))
          rcases adj_cyc_cases hm hk1 hadj with hcw | ⟨h02, _⟩
          · cases w with
            | cyc j =>
              fin_cases j
              · have := congrArg μ.val hw; rw [μ.property, hc0] at this; cases this
              · have := congrArg μ.val hw; rw [μ.property, h1s] at this; cases this
              · exact False.elim (hweq rfl)
            | _ => simp [isCyc] at hcw
          · cases h02
      have hadj12 : G.Adj (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) := by
        change mkE (.cyc ⟨2, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨1, by decide⟩))
        simp [deg2kEachPref]
      have hbp12 : IsKBlockingPair G rk k μ (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) := by
        refine ⟨hadj12, hc12, ?_, ?_⟩
        · change (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) + k ≤
            (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨1, by decide⟩)) (μ.val (mkE (.cyc ⟨1, by decide⟩)))
          rw [h1s, rk_cyc1_cyc2 hm hk1, rk_cyc_self hm hk]; omega
        · change (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) + k ≤
            (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨2, by decide⟩)) (μ.val (mkE (.cyc ⟨2, by decide⟩)))
          rw [h2s, rk_cyc2_cyc1 hm hk, rk_cyc_self hm hk]; omega
      let μ₁ := blockingMove μ (G.ne_of_adj hadj12) hc12
      have hkeep : ∀ x, x ≠ mkE (.cyc ⟨1, by decide⟩) → x ≠ mkE (.cyc ⟨2, by decide⟩) →
          μ₁.val x = μ.val x := by
        intro x hx1 hx2
        change blockingMoveFun μ (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) x = μ.val x
        unfold blockingMoveFun
        rw [if_neg hx1, if_neg hx2, if_neg (by rw [h1s, h2s]; exact not_or.mpr ⟨hx1, hx2⟩)]
      refine ⟨μ₁, Relation.ReflTransGen.single ⟨hacc, _, _, hbp12, rfl⟩, ?_, ?_, ?_⟩
      · refine ⟨fun u p => ?_, fun u p q hb => ?_⟩
        · rw [hkeep (mkEP u p) (by intro h; cases h) (by intro h; cases h)]; exact hpad.1 u p
        · have hp := hkeep (mkEP u p) (by intro h; cases h) (by intro h; cases h)
          have hq := hkeep (mkEP u q) (by intro h; cases h) (by intro h; cases h)
          exact hpad.2 u p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1, by rw [← hq]; exact hb.2.2.2⟩
      · rw [hkeep _ (by intro h; cases h) (by intro h; cases h)]; exact hc0
      · dsimp only [μ₁]; exact blockingMove_apply_left μ (G.ne_of_adj hadj12) hc12
  rcases hstep1 with ⟨μ₁, hr1, hpad1, hc0_1, hc1_1⟩
  have hacc1 := kReachable_isAcceptable hacc hr1
  have her1 : μ₁.val (mkE (eRootE ψ hm)) = mkE (.cyc ⟨0, by decide⟩) := by
    have := congrArg μ₁.val hc0_1; rw [μ₁.property] at this; exact this.symm
  have hc2_1 : μ₁.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) := by
    have := congrArg μ₁.val hc1_1; rw [μ₁.property] at this; exact this.symm
  -- Step A2: stabilize closed bipartite subgraph `B_nonpad \ {eRoot}`.
  let P : Deg2kEachV ψ k → Prop := fun x =>
    ∃ u : NonPadE ψ, x = mkE u ∧ isCyc u = false ∧ u ≠ eRootE ψ hm
  have hclosed : ∀ x, P x → P (μ₁.val x) := by
    rintro x ⟨u, rfl, hnc, hner⟩
    rcases partner_nonpad_of_padsLocked hm hk1 hpad1 u with ⟨w, hw⟩
    refine ⟨w, hw, ?_, ?_⟩
    · cases hw_c : isCyc w
      · rfl
      · cases w with
        | cyc j =>
          fin_cases j
          · have := congrArg μ₁.val hw; rw [μ₁.property, hc0_1] at this; cases this; exact False.elim (hner rfl)
          · have := congrArg μ₁.val hw; rw [μ₁.property, hc1_1] at this; cases this; simp [isCyc] at hnc
          · have := congrArg μ₁.val hw; rw [μ₁.property, hc2_1] at this; cases this; simp [isCyc] at hnc
        | _ => simp [isCyc] at hw_c
    · intro hwe; subst hwe
      have := congrArg μ₁.val hw; rw [μ₁.property, her1] at this; cases this; simp [isCyc] at hnc
  let col : Subtype P → Bool := fun x => match x.val with
    | Sum.inl u => bColor u
    | Sum.inr _ => false
  have hcol : ∀ a b : Subtype P, G.Adj a.val b.val → col a ≠ col b := by
    rintro ⟨_, u, rfl, huc, _⟩ ⟨_, v, rfl, hvc, _⟩ hadj
    exact bColor_adj_ne hm hk1 huc hvc hadj
  obtain ⟨ν, hr2, hkeep2, hnobp2⟩ :=
    stabilize_closed_bipartite_subgraph (G := G) (rank := rk) hk1 P hacc1 hclosed col hcol
  have haccν := kReachable_isAcceptable hacc1 hr2
  have hnotP_pad : ∀ u p, ¬ P (mkEP u p) := by rintro u p ⟨_, h, _, _⟩; cases h
  have hnotP_cyc : ∀ i, ¬ P (mkE (.cyc i)) := by rintro i ⟨u, h, hnc, _⟩; cases h; simp [isCyc] at hnc
  have hpadν : PadsLocked hm hk1 ν := by
    refine ⟨fun u p => ?_, fun u p q hb => ?_⟩
    · rw [hkeep2 _ (hnotP_pad u p)]; exact hpad1.1 u p
    · have hp := hkeep2 _ (hnotP_pad u p)
      have hq := hkeep2 _ (hnotP_pad u q)
      exact hpad1.2 u p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1, by rw [← hq]; exact hb.2.2.2⟩
  have hc0ν : ν.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm) := by
    rw [hkeep2 _ (hnotP_cyc _)]; exact hc0_1
  have hc1ν : ν.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) := by
    rw [hkeep2 _ (hnotP_cyc _)]; exact hc1_1
  exact ⟨ν, hr1.trans hr2, isKStable_of_cyc0_eRoot hm hk haccν hpadν hc0ν hc1ν
    (fun u v huc huer hvc hver => hnobp2 _ _ ⟨u, rfl, huc, huer⟩ ⟨v, rfl, hvc, hver⟩)⟩

/-- Unconditional weak convergence from the empty matching for every nonempty `DRFormula`. -/
private theorem weakConvergesFromEmpty_raw {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
      (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  let G := deg2kEachGraph ψ hm hk1
  let rk := (deg2kEachProfile ψ hm hk1).rank
  have hacc0 : IsAcceptable G (emptyMatching (Deg2kEachV ψ k)) := fun _ => Or.inl rfl
  obtain ⟨μ₁, hr1, hpad1, hpres1⟩ := stage1_lock_all_pads hm hk1 hacc0
  have hacc1 := kReachable_isAcceptable hacc0 hr1
  have hc0s : μ₁.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) := hpres1 _ _ rfl
  have hers : μ₁.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) := hpres1 _ _ rfl
  have hadj : G.Adj (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) := by
    change mkE (eRootE ψ hm) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨0, by decide⟩))
    simp [deg2kEachPref]
  have hne : μ₁.val (mkE (.cyc ⟨0, by decide⟩)) ≠ mkE (eRootE ψ hm) := by
    rw [hc0s]; intro h; cases h
  have hbp : IsKBlockingPair G rk k μ₁ (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) := by
    refine ⟨hadj, hne, ?_, ?_⟩
    · change (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) + k ≤
        (deg2kEachProfile ψ hm hk1).rank (mkE (.cyc ⟨0, by decide⟩)) (μ₁.val (mkE (.cyc ⟨0, by decide⟩)))
      rw [hc0s, rk_cyc0_eRoot hm hk1, rk_cyc_self hm hk]; omega
    · change (deg2kEachProfile ψ hm hk1).rank (mkE (eRootE ψ hm)) (mkE (.cyc ⟨0, by decide⟩)) + k ≤
        (deg2kEachProfile ψ hm hk1).rank (mkE (eRootE ψ hm)) (μ₁.val (mkE (eRootE ψ hm)))
      rw [hers, rk_eRoot_cyc0 hm hk1, rk_eRoot_self hm hk]; omega
  let μ₂ := blockingMove μ₁ (G.ne_of_adj hadj) hne
  have hkeep : ∀ x, x ≠ mkE (.cyc ⟨0, by decide⟩) → x ≠ mkE (eRootE ψ hm) →
      μ₂.val x = μ₁.val x := by
    intro x hx1 hx2
    change blockingMoveFun μ₁ _ _ x = μ₁.val x
    unfold blockingMoveFun
    rw [if_neg hx1, if_neg hx2, if_neg (by rw [hc0s, hers]; exact not_or.mpr ⟨hx1, hx2⟩)]
  have hr2 : KReachable G rk k μ₁ μ₂ := Relation.ReflTransGen.single ⟨hacc1, _, _, hbp, rfl⟩
  have hpad2 : PadsLocked hm hk1 μ₂ := by
    refine ⟨fun u p => ?_, fun u p q hb => ?_⟩
    · rw [hkeep (mkEP u p) (by intro h; cases h) (by intro h; cases h)]; exact hpad1.1 u p
    · have hp := hkeep (mkEP u p) (by intro h; cases h) (by intro h; cases h)
      have hq := hkeep (mkEP u q) (by intro h; cases h) (by intro h; cases h)
      exact hpad1.2 u p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1, by rw [← hq]; exact hb.2.2.2⟩
  have hc0_2 : μ₂.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm) := by
    dsimp only [μ₂]; exact blockingMove_apply_left μ₁ (G.ne_of_adj hadj) hne
  obtain ⟨ν, hr3, hst⟩ := caseA_of_cyc0_eRoot hm hk (kReachable_isAcceptable hacc1 hr2) hpad2 hc0_2
  exact ⟨ν, (hr1.trans hr2).trans hr3, hst⟩

/- ### Section 4: Satisfiable instance fails `WeakConverges` -/

/-- Literal truth value at slot `0` of clause `cl` under `β : DROcc ψ → Bool`. -/
private def satVal0 (ψ : DRFormula) (β : DROcc ψ → Bool) : DRClauseId ψ → Bool
  | Sum.inl c => β (c, ⟨0, by decide⟩)
  | Sum.inr y => if Roommates.Complexity.DegreeRestrictions.signOf ψ y then !β y else β y

/-- Literal truth value at slot `1` of clause `cl` under `β : DROcc ψ → Bool`. -/
private def satVal1 (ψ : DRFormula) (β : DROcc ψ → Bool) : DRClauseId ψ → Bool
  | Sum.inl c => β (c, ⟨1, by decide⟩)
  | Sum.inr y =>
      let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      if Roommates.Complexity.DegreeRestrictions.signOf ψ ny then β ny else !β ny

/-- Literal truth value at slot `2` of 3-clause `c` under `β : DROcc ψ → Bool`. -/
private def satVal2 (ψ : DRFormula) (β : DROcc ψ → Bool) (c : Fin ψ.clauses.length) : Bool :=
  β (c, ⟨2, by decide⟩)

private theorem satVal_of_exact21 {ψ : DRFormula} {β : DROcc ψ → Bool}
    (hβ : ∀ cl : DRClauseId ψ, ∃ j : Fin 3, ∃ y : DROcc ψ, ∃ pol : Bool,
      Roommates.Complexity.DegreeRestrictions.clauseLit ψ cl j = some (y, pol) ∧ β y = pol) :
    (∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true) ∧
    (∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true) := by
  constructor
  · intro y
    rcases hβ (Sum.inr y) with ⟨j, z, pol, hlit, hbz⟩
    fin_cases j
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩
      left; simp only [satVal0]
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;> simp [hs, hbz]
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩
      right; simp only [satVal1]
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;>
        simp [hs, hbz]
    · simp [Roommates.Complexity.DegreeRestrictions.clauseLit] at hlit
  · intro c
    rcases hβ (Sum.inl c) with ⟨j, z, pol, hlit, hbz⟩
    fin_cases j
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; left; exact hbz
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; right; left; exact hbz
    · simp only [Roommates.Complexity.DegreeRestrictions.clauseLit, Option.some.injEq,
        Prod.mk.injEq] at hlit
      rcases hlit with ⟨rfl, rfl⟩; right; right; exact hbz

/-- Explicit non-converging start matching constructed from an `Exact21Satisfiable` assignment `β`. -/
private def satStartFun (ψ : DRFormula) (β : DROcc ψ → Bool) {k : ℕ} :
    Deg2kEachV ψ k → Deg2kEachV ψ k
  | Sum.inr (u, (i, b)) => mkEP u (i, !b)
  | Sum.inl u =>
      mkE <| match u with
      | .a0 y => if β y then .b0 y else slotVert (negActSlot ψ y)
      | .b0 y => if β y then .a0 y else .a1 y
      | .a1 y => if β y then slotVert (posActSlot0 ψ y) else .b0 y
      | .b1 y => if β y then .b1 y else .a2 y
      | .a2 y => if β y then slotVert (posActSlot1 ψ y) else .b1 y
      | .b2 y => .c2 y
      | .c2 y => .b2 y
      | .s0 cl => if satVal0 ψ β cl then portOfCl0 ψ cl else .mA cl
      | .s1 cl =>
          if satVal1 ψ β cl then portOfCl1 ψ cl
          else if satVal0 ψ β cl then .mA cl else .gA cl
      | .mA cl =>
          if !satVal0 ψ β cl then .s0 cl
          else if !satVal1 ψ β cl then .s1 cl else .mA cl
      | .gA cl =>
          if !satVal0 ψ β cl && !satVal1 ψ β cl then .s1 cl
          else match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)
      | .sA c => if satVal0 ψ β (Sum.inl c) || satVal1 ψ β (Sum.inl c) then .gA (Sum.inl c) else .mB c
      | .s2 c => if satVal2 ψ β c then portOfCl2 ψ c else .mB c
      | .mB c =>
          if !(satVal0 ψ β (Sum.inl c) || satVal1 ψ β (Sum.inl c)) then .sA c
          else if !satVal2 ψ β c then .s2 c else .mB c
      | .gB c => .e (Sum.inl c)
      | .e cl => gOutOf cl
      | .tg t => .tout t
      | .tout t => .tg t
      | .cyc i => .cyc i

private theorem satStartFun_invol {ψ : DRFormula} {β : DROcc ψ → Bool} {k : ℕ}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true) :
    Function.Involutive (@satStartFun ψ β k) := by
  intro x
  rcases x with u | ⟨u, ⟨i, b⟩⟩
  · cases u with
    | a0 y =>
      cases hby : β y
      · simp only [satStartFun, hby, Bool.false_eq_true, ↓reduceIte, negActSlot]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;>
          simp [slotVert, satVal0, satVal1, portOfCl0, portOfCl1, hs, hby,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc]
      · simp [satStartFun, hby]
    | b0 y => cases hby : β y <;> simp [satStartFun, hby]
    | a1 y =>
      rcases y with ⟨c, j⟩
      cases hby : β (c, j)
      · simp [satStartFun, hby]
      · fin_cases j
        · have h0 : β (c, 0) = true := hby
          simp [satStartFun, h0, posActSlot0, slotVert, satVal0, portOfCl0]
        · have h1 : β (c, 1) = true := hby
          simp [satStartFun, h1, posActSlot0, slotVert, satVal1, portOfCl1]
        · have h2' : β (c, 2) = true := hby
          simp [satStartFun, h2', posActSlot0, slotVert, satVal2, portOfCl2]
    | b1 y => cases hby : β y <;> simp [satStartFun, hby]
    | a2 y =>
      cases hby : β y
      · simp [satStartFun, hby]
      · simp only [satStartFun, hby, ↓reduceIte, posActSlot1]
        cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;>
          simp [slotVert, satVal0, satVal1, portOfCl0, portOfCl1, hs, hby,
            Roommates.Complexity.DegreeRestrictions.nextOcc_prevOcc]
    | b2 y => rfl
    | c2 y => rfl
    | s0 cl =>
      rcases cl with c | y
      · cases hv : satVal0 ψ β (Sum.inl c)
        · simp [satStartFun, hv]
        · have h0 : β (c, 0) = true := hv
          simp [satStartFun, hv, portOfCl0, h0, posActSlot0, slotVert]
      · cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y <;>
          cases hby : β y <;>
          simp [satStartFun, satVal0, portOfCl0, negActSlot, posActSlot1, slotVert, hs, hby]
    | s1 cl =>
      rcases cl with c | y
      · cases hv1 : satVal1 ψ β (Sum.inl c) <;> cases hv0 : satVal0 ψ β (Sum.inl c)
        · simp [satStartFun, hv0, hv1]
        · simp [satStartFun, hv0, hv1]
        · have h1 : β (c, 1) = true := hv1
          simp [satStartFun, hv1, portOfCl1, h1, posActSlot0, slotVert]
        · have h1 : β (c, 1) = true := hv1
          simp [satStartFun, hv1, portOfCl1, h1, posActSlot0, slotVert]
      · cases hv1 : satVal1 ψ β (Sum.inr y)
        · cases hv0 : satVal0 ψ β (Sum.inr y) <;> simp [satStartFun, hv0, hv1]
        · simp only [satVal1] at hv1
          cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ
              (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;>
            cases hbn : β (Roommates.Complexity.DegreeRestrictions.nextOcc ψ y) <;>
            simp [hs, hbn] at hv1
          · simp [satStartFun, satVal1, portOfCl1, negActSlot, slotVert, hs, hbn,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
          · simp [satStartFun, satVal1, portOfCl1, posActSlot1, slotVert, hs, hbn,
              Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc]
    | mA cl =>
      cases hv0 : satVal0 ψ β cl <;> cases hv1 : satVal1 ψ β cl <;>
        simp [satStartFun, hv0, hv1]
    | gA cl =>
      rcases cl with c | y
      · cases hv0 : satVal0 ψ β (Sum.inl c) <;> cases hv1 : satVal1 ψ β (Sum.inl c) <;>
          simp [satStartFun, hv0, hv1]
      · rcases h2 y with hv0 | hv1
        · simp [satStartFun, hv0, gOutOf]
        · cases hv0 : satVal0 ψ β (Sum.inr y) <;> simp [satStartFun, hv0, hv1, gOutOf]
    | sA c =>
      cases hv0 : satVal0 ψ β (Sum.inl c) <;> cases hv1 : satVal1 ψ β (Sum.inl c) <;>
        simp [satStartFun, hv0, hv1]
    | s2 c =>
      cases hv2 : satVal2 ψ β c
      · rcases h3 c with hv0 | hv1 | hv2'
        · simp [satStartFun, hv2, hv0]
        · simp [satStartFun, hv2, hv1]
        · rw [hv2] at hv2'; cases hv2'
      · have h2' : β (c, 2) = true := hv2
        simp [satStartFun, hv2, portOfCl2, h2', posActSlot0, slotVert]
    | mB c =>
      cases hv0 : satVal0 ψ β (Sum.inl c) <;> cases hv1 : satVal1 ψ β (Sum.inl c) <;>
        cases hv2 : satVal2 ψ β c <;> simp [satStartFun, hv0, hv1, hv2]
    | gB c => rfl
    | e cl =>
      rcases cl with c | y
      · rfl
      · rcases h2 y with hv0 | hv1
        · simp [satStartFun, gOutOf, hv0]
        · cases hv0 : satVal0 ψ β (Sum.inr y) <;> simp [satStartFun, gOutOf, hv0, hv1]
    | tg t => rfl
    | tout t => rfl
    | cyc i => rfl
  · simp [satStartFun]

private def satStart (ψ : DRFormula) (β : DROcc ψ → Bool) {k : ℕ}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true) :
    Matching (Deg2kEachV ψ k) :=
  ⟨(satStartFun_invol h2 h3).toPerm, satStartFun_invol h2 h3⟩

private theorem satStart_isAcceptable {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {β : DROcc ψ → Bool}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true) :
    IsAcceptable (deg2kEachGraph ψ hm hk) (satStart ψ β h2 h3) := by
  intro x
  change satStartFun ψ β x = x ∨ satStartFun ψ β x ∈ deg2kEachPref ψ hm k hk x
  rcases x with u | ⟨u, ⟨i, b⟩⟩
  · cases u with
    | a0 y => cases hby : β y <;> (right; simp [satStartFun, deg2kEachPref, hby])
    | b0 y => cases hby : β y <;> (right; simp [satStartFun, deg2kEachPref, hby])
    | a1 y => cases hby : β y <;> (right; simp [satStartFun, deg2kEachPref, hby])
    | b1 y =>
      cases hby : β y
      · right; simp [satStartFun, deg2kEachPref, hby]
      · left; simp [satStartFun, hby]
    | a2 y => cases hby : β y <;> (right; simp [satStartFun, deg2kEachPref, hby])
    | b2 y => right; simp [satStartFun, deg2kEachPref]
    | c2 y => right; simp [satStartFun, deg2kEachPref]
    | s0 cl => cases hv : satVal0 ψ β cl <;> (right; simp [satStartFun, deg2kEachPref, hv])
    | s1 cl =>
      cases hv1 : satVal1 ψ β cl <;> cases hv0 : satVal0 ψ β cl <;>
        (right; simp [satStartFun, deg2kEachPref, hv0, hv1])
    | mA cl =>
      cases hv0 : satVal0 ψ β cl <;> cases hv1 : satVal1 ψ β cl
      · right; simp [satStartFun, deg2kEachPref, hv0]
      · right; simp [satStartFun, deg2kEachPref, hv0]
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1]
      · left; simp [satStartFun, hv0, hv1]
    | gA cl =>
      cases hv0 : satVal0 ψ β cl <;> cases hv1 : satVal1 ψ β cl <;>
        (right; simp [satStartFun, deg2kEachPref, hv0, hv1])
    | sA c =>
      cases hv0 : satVal0 ψ β (Sum.inl c) <;> cases hv1 : satVal1 ψ β (Sum.inl c) <;>
        (right; simp [satStartFun, deg2kEachPref, hv0, hv1])
    | s2 c => cases hv2 : satVal2 ψ β c <;> (right; simp [satStartFun, deg2kEachPref, hv2])
    | mB c =>
      cases hv0 : satVal0 ψ β (Sum.inl c) <;> cases hv1 : satVal1 ψ β (Sum.inl c) <;>
        cases hv2 : satVal2 ψ β c
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1]
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1]
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1, hv2]
      · left; simp [satStartFun, hv0, hv1, hv2]
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1, hv2]
      · left; simp [satStartFun, hv0, hv1, hv2]
      · right; simp [satStartFun, deg2kEachPref, hv0, hv1, hv2]
      · left; simp [satStartFun, hv0, hv1, hv2]
    | gB c => right; simp [satStartFun, deg2kEachPref]
    | e cl => right; simp [satStartFun, deg2kEachPref]
    | tg t => right; simp [satStartFun, deg2kEachPref]
    | tout t =>
      right; simp only [satStartFun, deg2kEachPref, List.mem_append, List.mem_cons]
      split_ifs <;> simp
    | cyc i => left; rfl
  · right
    simp only [satStartFun, deg2kEachPref, List.mem_append, List.mem_map]
    exact Or.inl ⟨(i, !b), (mem_padNeigh_iff hk (i, b) (i, !b)).mpr rfl, rfl⟩

private theorem deg2kEachProfile_rank_pos {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg2kEachV ψ k}
    (hadj : (deg2kEachGraph ψ hm hk).Adj x y) :
    1 ≤ (deg2kEachProfile ψ hm hk).rank x y := by
  have hmem : y ∈ deg2kEachPref ψ hm k hk x := hadj
  change 1 ≤ Roommates.Complexity.listRank (deg2kEachPref ψ hm k hk) x y
  unfold Roommates.Complexity.listRank
  by_cases h1 : y = x
  · rw [if_pos h1]; omega
  · rw [if_neg h1, if_pos hmem]; omega

private theorem no_bp_of_rank_le_two {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching (Deg2kEachV ψ k)} {x y : Deg2kEachV ψ k}
    (h : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank x (μ.val x) ≤ 2) :
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ x y := by
  intro hb
  have h1 := deg2kEachProfile_rank_pos hm (Nat.le_of_succ_le hk) hb.1
  have h2 := hb.2.2.1; omega

private theorem rk_eq_one_of_head {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg2kEachV ψ k}
    (h : ∃ rest, deg2kEachPref ψ hm k hk x = y :: rest) :
    (deg2kEachProfile ψ hm hk).rank x y = 1 := by
  rcases h with ⟨rest, h⟩
  exact deg2kEachProfile_rank_of_split ψ hm hk (pre := []) h

private theorem rk_eq_two_of_snd {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg2kEachV ψ k}
    (h : ∃ a rest, deg2kEachPref ψ hm k hk x = a :: y :: rest) :
    (deg2kEachProfile ψ hm hk).rank x y = 2 := by
  rcases h with ⟨a, rest, h⟩
  exact deg2kEachProfile_rank_of_split ψ hm hk (pre := [a]) h

private theorem rk_le_two_of_head {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg2kEachV ψ k}
    (h : ∃ rest, deg2kEachPref ψ hm k hk x = y :: rest) :
    (deg2kEachProfile ψ hm hk).rank x y ≤ 2 := by
  rw [rk_eq_one_of_head hm hk h]; omega

private theorem rk_le_two_of_snd {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {x y : Deg2kEachV ψ k}
    (h : ∃ a rest, deg2kEachPref ψ hm k hk x = a :: y :: rest) :
    (deg2kEachProfile ψ hm hk).rank x y ≤ 2 := by
  rw [rk_eq_two_of_snd hm hk h]

private theorem rk_a1_b0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (y : DROcc ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.a1 y)) (mkE (.b0 y)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.a1 y)) =
      ([mkE (.b1 y), mkE (slotVert (posActSlot0 ψ y))] ++ privE (.a1 y) (q1sIdx k)) ++
      mkE (.b0 y) :: privE (.a1 y) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_a2_b1 {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (y : DROcc ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.a2 y)) (mkE (.b1 y)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.a2 y)) =
      ([mkE (.b2 y), mkE (slotVert (posActSlot1 ψ y))] ++ privE (.a2 y) (q1sIdx k)) ++
      mkE (.b1 y) :: privE (.a2 y) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

/-- Invariant for Direction 1: every vertex outside the 3-cycle agrees with `satStart`. -/
private def SatInv {ψ : DRFormula} {β : DROcc ψ → Bool} {k : ℕ}
    (μ : Matching (Deg2kEachV ψ k)) : Prop :=
  ∀ x : Deg2kEachV ψ k, (∀ i : Fin 3, x ≠ mkE (.cyc i)) → μ.val x = satStartFun ψ β x

private theorem satInv_rk_pad {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (u : NonPadE ψ) (p : LocalPad k) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkEP u p) (μ.val (mkEP u p)) ≤ 2 := by
  rcases p with ⟨i, b⟩
  rw [hinv _ (fun _ h => by cases h)]
  change (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkEP u (i, b)) (mkEP u (i, !b)) ≤ 2
  rw [deg2kEachProfile_rank_pad_int ψ hm (Nat.le_of_succ_le hk) u i i b,
    padPos_self (Nat.le_of_succ_le hk) i]
  omega

private theorem satInv_rk_b0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (z : DROcc ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.b0 z)) (μ.val (mkE (.b0 z))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  cases hbz : β z
  · simp only [satStartFun, hbz, Bool.false_eq_true, ↓reduceIte]
    exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩
  · simp only [satStartFun, hbz, ↓reduceIte]
    exact rk_le_two_of_head hm (Nat.le_of_succ_le hk) ⟨_, rfl⟩

private theorem satInv_rk_b2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (z : DROcc ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.b2 z)) (μ.val (mkE (.b2 z))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩

private theorem satInv_rk_s0 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s0 cl)) (μ.val (mkE (.s0 cl))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  cases hv : satVal0 ψ β cl
  · simp only [satStartFun, hv, Bool.false_eq_true, ↓reduceIte]
    exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩
  · simp only [satStartFun, hv, ↓reduceIte]
    exact rk_le_two_of_head hm (Nat.le_of_succ_le hk) ⟨_, rfl⟩

private theorem satInv_rk_sA {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (c : Fin ψ.clauses.length) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.sA c)) (μ.val (mkE (.sA c))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  cases hv : (satVal0 ψ β (Sum.inl c) || satVal1 ψ β (Sum.inl c))
  · simp only [satStartFun, hv, Bool.false_eq_true, ↓reduceIte]
    exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩
  · simp only [satStartFun, hv, ↓reduceIte]
    exact rk_le_two_of_head hm (Nat.le_of_succ_le hk) ⟨_, rfl⟩

private theorem satInv_rk_s2 {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (c : Fin ψ.clauses.length) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s2 c)) (μ.val (mkE (.s2 c))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  cases hv : satVal2 ψ β c
  · simp only [satStartFun, hv, Bool.false_eq_true, ↓reduceIte]
    exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩
  · simp only [satStartFun, hv, ↓reduceIte]
    exact rk_le_two_of_head hm (Nat.le_of_succ_le hk) ⟨_, rfl⟩

private theorem satInv_rk_e {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.e cl)) (μ.val (mkE (.e cl))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩

private theorem satInv_rk_tout {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (t : Fin (numGates ψ)) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.tout t)) (μ.val (mkE (.tout t))) ≤ 2 := by
  rw [hinv _ (fun _ h => by cases h)]
  by_cases hlt : t.val + 1 < numGates ψ
  · exact rk_le_two_of_snd hm (Nat.le_of_succ_le hk) (by simp [deg2kEachPref, satStartFun, hlt])
  · exact rk_le_two_of_head hm (Nat.le_of_succ_le hk) (by simp [deg2kEachPref, satStartFun, hlt])

private theorem satInv_a1_no_s {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (z : DROcc ψ) (hbz : β z = false) :
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ
        (mkE (.a1 z)) (mkE (slotVert (posActSlot0 ψ z))) := by
  intro hb
  have hmu : μ.val (mkE (.a1 z)) = mkE (.b0 z) := by
    rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hbz]
  have h1 := hb.2.2.1
  rw [hmu, rk_a1_b0 hm hk z, rk_eq_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩] at h1
  omega

private theorem satInv_a2_no_s {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool} {μ : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ) (z : DROcc ψ) (hbz : β z = false) :
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ
        (mkE (.a2 z)) (mkE (slotVert (posActSlot1 ψ z))) := by
  intro hb
  have hmu : μ.val (mkE (.a2 z)) = mkE (.b1 z) := by
    rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hbz]
  have h1 := hb.2.2.1
  rw [hmu, rk_a2_b1 hm hk z, rk_eq_two_of_snd hm (Nat.le_of_succ_le hk) ⟨_, _, rfl⟩] at h1
  omega

private theorem no_bp_outside_cyc_of_satInv {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    {μ : Matching (Deg2kEachV ψ k)} (hinv : SatInv (β := β) μ)
    {x y : Deg2kEachV ψ k} (hx : ∀ i : Fin 3, x ≠ mkE (.cyc i)) :
    ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ x y := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  intro hbp
  rcases x with u | ⟨u, p⟩
  · rcases y with v | ⟨v, q⟩
    · have hnp : ∀ (w1 w2 : NonPadE ψ) (ls : List (LocalPad k)), mkE w2 ∉ privE w1 ls := by
        intro w1 w2 ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
      have hadj : mkE v ∈ deg2kEachPref ψ hm k hk1 (mkE u) := hbp.1
      cases u with
      | cyc i => exact hx i rfl
      | b0 z => exact no_bp_of_rank_le_two hm hk (satInv_rk_b0 hm hk hinv z) hbp
      | b2 z => exact no_bp_of_rank_le_two hm hk (satInv_rk_b2 hm hk hinv z) hbp
      | c2 z =>
        apply no_bp_of_rank_le_two hm hk _ hbp
        rw [hinv _ (fun _ h => by cases h)]
        exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
      | s0 cl => exact no_bp_of_rank_le_two hm hk (satInv_rk_s0 hm hk hinv cl) hbp
      | sA c => exact no_bp_of_rank_le_two hm hk (satInv_rk_sA hm hk hinv c) hbp
      | s2 c => exact no_bp_of_rank_le_two hm hk (satInv_rk_s2 hm hk hinv c) hbp
      | e cl => exact no_bp_of_rank_le_two hm hk (satInv_rk_e hm hk hinv cl) hbp
      | tout t => exact no_bp_of_rank_le_two hm hk (satInv_rk_tout hm hk hinv t) hbp
      | a0 z =>
        cases hbz : β z
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with h | h
          · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_b0 hm hk hinv z) (bp_symm hbp)
          · cases h; exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hbz])
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, ↓reduceIte]
          exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
      | a1 z =>
        cases hbz : β z
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with (h | h) | h
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, Bool.false_eq_true, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
          · cases h; exact satInv_a1_no_s hm hk hinv z hbz hbp
          · cases h; exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hbz])
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, ↓reduceIte]
          exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
      | b1 z =>
        cases hbz : β z
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, Bool.false_eq_true, ↓reduceIte]
          exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with h | h
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
      | a2 z =>
        cases hbz : β z
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with (h | h) | h
          · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_b2 hm hk hinv z) (bp_symm hbp)
          · cases h; exact satInv_a2_no_s hm hk hinv z hbz hbp
          · cases h; exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hbz])
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hbz, ↓reduceIte]
          exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
      | s1 cl =>
        cases hv1 : satVal1 ψ β cl
        · cases hv0 : satVal0 ψ β cl
          · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, hnp] at hadj
            rcases hadj with (h | h) | h
            · cases h
              rcases cl with c | z
              · exact satInv_a1_no_s hm hk hinv (c, ⟨1, by decide⟩) hv1 (bp_symm hbp)
              · rcases h2 z with h0 | h1
                · rw [hv0] at h0; cases h0
                · rw [hv1] at h1; cases h1
            · cases h
              apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
              rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv0, Bool.not_false, ↓reduceIte]
              exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
            · cases h
              exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hv0, hv1])
          · apply no_bp_of_rank_le_two hm hk _ hbp
            rw [hinv _ (fun _ h => by cases h)]
            simp only [satStartFun, hv1, hv0, Bool.false_eq_true, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv1, ↓reduceIte]
          exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
      | mA cl =>
        cases hv0 : satVal0 ψ β cl
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv0, Bool.not_false, ↓reduceIte]
          exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
        · cases hv1 : satVal1 ψ β cl
          · apply no_bp_of_rank_le_two hm hk _ hbp
            rw [hinv _ (fun _ h => by cases h)]
            simp only [satStartFun, hv0, hv1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
          · simp only [deg2kEachPref, List.mem_cons, List.not_mem_nil, or_false] at hadj
            rcases hadj with h | h
            · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s0 hm hk hinv cl) (bp_symm hbp)
            · cases h
              apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
              rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv1, ↓reduceIte]
              exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
      | gA cl =>
        cases hv0 : satVal0 ψ β cl <;> cases hv1 : satVal1 ψ β cl
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]
          simp only [satStartFun, hv0, hv1, Bool.not_false, Bool.and_self, ↓reduceIte]
          exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with (h | h) | h
          · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s0 hm hk hinv cl) (bp_symm hbp)
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv1, ↓reduceIte]
            exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
          · cases h
            exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hv0, hv1])
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with (h | h) | h
          · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s0 hm hk hinv cl) (bp_symm hbp)
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]
            simp only [satStartFun, hv0, hv1, Bool.false_eq_true, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
          · cases h
            exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hv0, hv1])
        · simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, hnp] at hadj
          rcases hadj with (h | h) | h
          · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s0 hm hk hinv cl) (bp_symm hbp)
          · cases h
            apply no_bp_of_rank_le_two hm hk _ (bp_symm hbp)
            rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv1, ↓reduceIte]
            exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
          · cases h
            exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; simp [satStartFun, hv0, hv1])
      | mB c =>
        cases hv01 : (satVal0 ψ β (Sum.inl c) || satVal1 ψ β (Sum.inl c))
        · apply no_bp_of_rank_le_two hm hk _ hbp
          rw [hinv _ (fun _ h => by cases h)]; simp only [satStartFun, hv01, Bool.not_false, ↓reduceIte]
          exact rk_le_two_of_head hm hk1 ⟨_, rfl⟩
        · cases hv2 : satVal2 ψ β c
          · apply no_bp_of_rank_le_two hm hk _ hbp
            rw [hinv _ (fun _ h => by cases h)]
            simp only [satStartFun, hv01, hv2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
          · simp only [deg2kEachPref, List.mem_cons, List.not_mem_nil, or_false] at hadj
            rcases hadj with h | h
            · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_sA hm hk hinv c) (bp_symm hbp)
            · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s2 hm hk hinv c) (bp_symm hbp)
      | gB c =>
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, hnp] at hadj
        rcases hadj with (h | h) | h
        · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_sA hm hk hinv c) (bp_symm hbp)
        · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_s2 hm hk hinv c) (bp_symm hbp)
        · cases h; exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; rfl)
      | tg t =>
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, hnp] at hadj
        rcases hadj with (h | h) | h
        · cases h
          unfold chainOutE at hbp
          split_ifs at hbp
          · exact no_bp_of_rank_le_two hm hk (satInv_rk_e hm hk hinv _) (bp_symm hbp)
          · exact no_bp_of_rank_le_two hm hk (satInv_rk_tout hm hk hinv _) (bp_symm hbp)
        · cases h; exact no_bp_of_rank_le_two hm hk (satInv_rk_e hm hk hinv _) (bp_symm hbp)
        · cases h; exact hbp.2.1 (by rw [hinv _ (fun _ h => by cases h)]; rfl)
    · exact no_bp_of_rank_le_two hm hk (satInv_rk_pad hm hk hinv v q) (bp_symm hbp)
  · exact no_bp_of_rank_le_two hm hk (satInv_rk_pad hm hk hinv u p) hbp
private theorem satInv_partner_cyc {ψ : DRFormula} {β : DROcc ψ → Bool} {k : ℕ}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true)
    {μ : Matching (Deg2kEachV ψ k)} (hinv : SatInv (β := β) μ) (i : Fin 3) :
    ∃ j : Fin 3, μ.val (mkE (.cyc i)) = mkE (.cyc j) := by
  by_contra hnc; push_neg at hnc
  have h1 := hinv (μ.val (mkE (.cyc i))) (fun l heq => hnc l heq)
  rw [μ.property] at h1
  have h2' := congrArg (satStartFun ψ β) h1
  rw [satStartFun_invol h2 h3] at h2'
  exact hnc i h2'.symm

private theorem satInv_preserved {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true)
    {μ ν : Matching (Deg2kEachV ψ k)}
    (hinv : SatInv (β := β) μ)
    (hr : KReachable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
      (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ ν) :
    SatInv (β := β) ν := by
  induction hr with
  | refl => exact hinv
  | @tail μm _ _ hst ih =>
    rcases hst with ⟨_, a, b, hbp, rfl⟩
    have ha : ∃ i : Fin 3, a = mkE (.cyc i) := by
      by_contra hna; push_neg at hna
      exact no_bp_outside_cyc_of_satInv hm hk h2 ih hna hbp
    have hb : ∃ j : Fin 3, b = mkE (.cyc j) := by
      by_contra hnb; push_neg at hnb
      exact no_bp_outside_cyc_of_satInv hm hk h2 ih hnb (bp_symm hbp)
    rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩
    rcases satInv_partner_cyc h2 h3 ih i with ⟨mi, hmi⟩
    rcases satInv_partner_cyc h2 h3 ih j with ⟨mj, hmj⟩
    intro x hx
    change blockingMoveFun μm (mkE (.cyc i)) (mkE (.cyc j)) x = satStartFun ψ β x
    unfold blockingMoveFun
    rw [if_neg (hx i), if_neg (hx j), if_neg (by rw [hmi, hmj]; exact not_or.mpr ⟨hx mi, hx mj⟩)]
    exact ih x hx

private theorem not_isKStable_of_satInv {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) {β : DROcc ψ → Bool}
    (h2 : ∀ y : DROcc ψ, satVal0 ψ β (Sum.inr y) = true ∨ satVal1 ψ β (Sum.inr y) = true)
    (h3 : ∀ c : Fin ψ.clauses.length,
      satVal0 ψ β (Sum.inl c) = true ∨ satVal1 ψ β (Sum.inl c) = true ∨ satVal2 ψ β c = true)
    {μ : Matching (Deg2kEachV ψ k)} (hinv : SatInv (β := β) μ) :
    ¬ IsKStable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  intro hst
  rcases satInv_partner_cyc h2 h3 hinv ⟨0, by decide⟩ with ⟨j0, hj0⟩
  rcases satInv_partner_cyc h2 h3 hinv ⟨1, by decide⟩ with ⟨j1, hj1⟩
  rcases satInv_partner_cyc h2 h3 hinv ⟨2, by decide⟩ with ⟨j2, hj2⟩
  have hbp01 : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) → False := by
    intro h1s
    have h0ne : μ.val (mkE (.cyc ⟨0, by decide⟩)) ≠ mkE (.cyc ⟨1, by decide⟩) := by
      intro h; have := congrArg μ.val h; rw [μ.property, h1s] at this; cases this
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) := by
      change mkE (.cyc ⟨1, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨0, by decide⟩))
      simp [deg2kEachPref]
    apply hst.2 (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩))
    refine ⟨hadj, h0ne, ?_, ?_⟩
    · rw [hj0, rk_cyc0_cyc1 hm hk1]
      fin_cases j0
      · dsimp only; rw [rk_cyc_self hm hk]; omega
      · exact False.elim (h0ne hj0)
      · dsimp only; rw [rk_cyc0_cyc2 hm hk]; omega
    · rw [h1s, rk_cyc1_cyc0 hm hk, rk_cyc_self hm hk]; omega
  have hbp12 : μ.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) → False := by
    intro h2s
    have h1ne : μ.val (mkE (.cyc ⟨1, by decide⟩)) ≠ mkE (.cyc ⟨2, by decide⟩) := by
      intro h; have := congrArg μ.val h; rw [μ.property, h2s] at this; cases this
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) := by
      change mkE (.cyc ⟨2, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨1, by decide⟩))
      simp [deg2kEachPref]
    apply hst.2 (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩))
    refine ⟨hadj, h1ne, ?_, ?_⟩
    · rw [hj1, rk_cyc1_cyc2 hm hk1]
      fin_cases j1
      · dsimp only; rw [rk_cyc1_cyc0 hm hk]; omega
      · dsimp only; rw [rk_cyc_self hm hk]; omega
      · exact False.elim (h1ne hj1)
    · rw [h2s, rk_cyc2_cyc1 hm hk, rk_cyc_self hm hk]; omega
  have hbp20 : μ.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) → False := by
    intro h0s
    have h2ne : μ.val (mkE (.cyc ⟨2, by decide⟩)) ≠ mkE (.cyc ⟨0, by decide⟩) := by
      intro h; have := congrArg μ.val h; rw [μ.property, h0s] at this; cases this
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨0, by decide⟩)) := by
      change mkE (.cyc ⟨0, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨2, by decide⟩))
      simp [deg2kEachPref]
    apply hst.2 (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨0, by decide⟩))
    refine ⟨hadj, h2ne, ?_, ?_⟩
    · rw [hj2, rk_cyc2_cyc0 hm hk1]
      fin_cases j2
      · exact False.elim (h2ne hj2)
      · dsimp only; rw [rk_cyc2_cyc1 hm hk]; omega
      · dsimp only; rw [rk_cyc_self hm hk]; omega
    · rw [h0s, rk_cyc0_cyc2 hm hk, rk_cyc_self hm hk]; omega
  fin_cases j0
  · exact hbp20 hj0
  · have h2s : μ.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) := by
      fin_cases j2
      · have := congrArg μ.val hj2; rw [μ.property, hj0] at this; cases this
      · have := congrArg μ.val hj0; rw [μ.property] at this
        have h' := congrArg μ.val hj2; rw [μ.property, ← this] at h'; cases h'
      · exact hj2
    exact hbp12 h2s
  · have h1s : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) := by
      fin_cases j1
      · have := congrArg μ.val hj1; rw [μ.property, hj0] at this; cases this
      · exact hj1
      · have := congrArg μ.val hj0; rw [μ.property] at this
        have h' := congrArg μ.val hj1; rw [μ.property, ← this] at h'; cases h'
    exact hbp01 h1s

/-- Direction 1: if `ψ` is `Exact21Satisfiable`, then `WeakConverges` fails for every `k ≥ 2`. -/
private theorem not_weakConverges_of_exact21Sat {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k) (hsat : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    ¬ WeakConverges (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
        (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k := by
  intro hwc
  rcases hsat with ⟨β, hβ⟩
  rcases satVal_of_exact21 hβ with ⟨h2, h3⟩
  let μ₀ := satStart ψ β (k := k) h2 h3
  have hacc₀ := satStart_isAcceptable hm (Nat.le_of_succ_le hk) h2 h3
  obtain ⟨ν, hr, hst⟩ := hwc μ₀ hacc₀
  have hinv₀ : SatInv (β := β) μ₀ := fun _ _ => rfl
  exact not_isKStable_of_satInv hm hk h2 h3 (satInv_preserved hm hk h2 h3 hinv₀ hr) hst

/- ### Section 5: Unsatisfiable instance satisfies `WeakConverges` -/

private theorem rk_tg_tout {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (t : Fin (numGates ψ)) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.tg t)) (mkE (.tout t)) = k + 2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.tg t)) =
      ([mkE (chainOutE ψ hm t),
        mkE (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))] ++
        privE (.tg t) (q1Idx k)) ++
      mkE (.tout t) :: privE (.tg t) (q2sIdx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem rk_e_self {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.e cl)) (mkE (.e cl)) = k + 2 := by
  rw [deg2kEachProfile_rank_self]
  simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
    length_privE, length_q1Idx hk]; omega

private theorem rk_tout_self {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (t : Fin (numGates ψ)) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.tout t)) (mkE (.tout t)) = k + 2 := by
  rw [deg2kEachProfile_rank_self]
  simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
    length_privE, length_q1Idx hk]; omega

/-- Generic soundness of a 2-input OR gadget `(sL, sR, m, g, out)`. -/
private theorem twoOr_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v))
    {sL sR pL pR m g out : NonPadE ψ}
    (hneLR : sL ≠ sR)
    (hncL : isCyc sL = false) (hncR : isCyc sR = false) (hncG : isCyc g = false)
    (hadjL : (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkE sL) (mkE g))
    (hadjR : (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkE sR) (mkE g))
    (hnbL : ∀ w : NonPadE ψ, (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkE sL) (mkE w) →
      w = pL ∨ w = m ∨ w = g)
    (hnbR : ∀ w : NonPadE ψ, (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)).Adj (mkE sR) (mkE w) →
      w = pR ∨ w = m ∨ w = g)
    (hmuG : μ.val (mkE g) = mkE out) (hneOL : out ≠ sL) (hneOR : out ≠ sR)
    (hrkLG : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE sL) (mkE g) = k + 1)
    (hrkLS : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE sL) (mkE sL) = 2 * k + 1)
    (hrkRG : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE sR) (mkE g) = k + 1)
    (hrkRS : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE sR) (mkE sR) = 2 * k + 1)
    (hrkGL : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE g) (mkE sL) ≤ 2)
    (hrkGR : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE g) (mkE sR) ≤ 2)
    (hrkGO : (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE g) (mkE out) = k + 2) :
    μ.val (mkE sL) = mkE pL ∨ μ.val (mkE sR) = mkE pR := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  by_contra hneither
  push_neg at hneither
  rcases hneither with ⟨hnL, hnR⟩
  have hLm : μ.val (mkE sL) = mkE sL ∨ μ.val (mkE sL) = mkE m := by
    rcases partner_nonpad_of_padsLocked hm hk1 hpad sL with ⟨w, hw⟩
    by_cases hws : w = sL
    · left; rw [hw, hws]
    · have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE sL) (mkE w) := by
        rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
      rcases hnbL w hadj with rfl | rfl | rfl
      · exact False.elim (hnL hw)
      · right; exact hw
      · have := congrArg μ.val hw; rw [μ.property, hmuG] at this; exact False.elim (hneOL (Sum.inl.inj this.symm))
  have hRm : μ.val (mkE sR) = mkE sR ∨ μ.val (mkE sR) = mkE m := by
    rcases partner_nonpad_of_padsLocked hm hk1 hpad sR with ⟨w, hw⟩
    by_cases hws : w = sR
    · left; rw [hw, hws]
    · have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE sR) (mkE w) := by
        rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
      rcases hnbR w hadj with rfl | rfl | rfl
      · exact False.elim (hnR hw)
      · right; exact hw
      · have := congrArg μ.val hw; rw [μ.property, hmuG] at this; exact False.elim (hneOR (Sum.inl.inj this.symm))
  rcases hLm with hLs | hLm
  · apply hB sL g hncL hncG
    refine ⟨hadjL, by rw [hLs]; exact (deg2kEachGraph ψ hm hk1).ne_of_adj hadjL,
      by rw [hLs, hrkLG, hrkLS]; omega, by rw [hmuG, hrkGO]; omega⟩
  · rcases hRm with hRs | hRm
    · apply hB sR g hncR hncG
      refine ⟨hadjR, by rw [hRs]; exact (deg2kEachGraph ψ hm hk1).ne_of_adj hadjR,
        by rw [hRs, hrkRG, hrkRS]; omega, by rw [hmuG, hrkGO]; omega⟩
    · have := congrArg μ.val hLm; rw [μ.property] at this
      have h2 := congrArg μ.val hRm; rw [μ.property, ← this] at h2
      exact hneLR (Sum.inl.inj h2.symm)

/-- AND-chain backward soundness: if `eRoot` is matched to `tgLast`, every `e cl` is matched to
its clause output `gOutOf cl`. -/
private theorem andChain_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v))
    (hroot : μ.val (mkE (eRootE ψ hm)) = mkE (tgLastE ψ hm)) :
    ∀ cl : DRClauseId ψ, μ.val (mkE (.e cl)) = mkE (gOutOf cl) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hnp : ∀ (w1 w2 : NonPadE ψ) (ls : List (LocalPad k)), mkE w2 ∉ privE w1 ls := by
    intro w1 w2 ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  -- Step lemma: `μ (tg t) = tout t` implies `μ (e (t+1)) = gOutOf _` and `μ (chainOutE t) = child`.
  have hstep : ∀ t : Fin (numGates ψ), μ.val (mkE (.tg t)) = mkE (.tout t) →
      μ.val (mkE (.e (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩))) =
        mkE (gOutOf (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)) ∧
      (∀ h0 : t.val = 0,
        μ.val (mkE (.e (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩))) =
          mkE (gOutOf (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩))) ∧
      (∀ hpos : 0 < t.val,
        μ.val (mkE (.tg ⟨t.val - 1, by have := t.isLt; omega⟩)) =
          mkE (.tout ⟨t.val - 1, by have := t.isLt; omega⟩)) := by
    intro t htg
    -- Helper: if `e cl` has `parentEE cl = tg t` and `μ (tg t) = tout t`, then `μ (e cl) = gOutOf cl`.
    have he_force : ∀ (cl : DRClauseId ψ)
        (hpar : parentEE ψ hm cl = .tg t)
        (hrktg : (deg2kEachProfile ψ hm hk1).rank (mkE (.tg t)) (mkE (.e cl)) ≤ 2),
        μ.val (mkE (.e cl)) = mkE (gOutOf cl) := by
      intro cl hpar hrktg
      by_contra hne
      have hes : μ.val (mkE (.e cl)) = mkE (.e cl) := by
        rcases partner_nonpad_of_padsLocked hm hk1 hpad (.e cl) with ⟨w, hw⟩
        by_cases hws : w = .e cl
        · rw [hw, hws]
        · have hadj : mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.e cl)) := by
            rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
          simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
          rcases hadj with h | h
          · cases h; rw [hpar] at hw
            have := congrArg μ.val hw; rw [μ.property, htg] at this; cases this
          · cases h; exact False.elim (hne hw)
      have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.e cl)) (mkE (.tg t)) := by
        change mkE (.tg t) ∈ deg2kEachPref ψ hm k hk1 (mkE (.e cl))
        simp [deg2kEachPref, ← hpar]
      apply hB (.e cl) (.tg t) rfl rfl
      refine ⟨hadj, (by rw [hes]; intro h; cases h), ?_, ?_⟩
      · rw [hes, rk_e_self hm hk cl, rk_eq_one_of_head hm hk1 (by simp [deg2kEachPref, hpar])]; omega
      · rw [htg, rk_tg_tout hm hk t]; omega
    refine ⟨?_, ?_, ?_⟩
    · apply he_force
      · unfold parentEE; dsimp only
        have hnz : (clToFin ψ (finToCl ψ ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩)).val ≠ 0 := by
          rw [clToFin_finToCl_e]; dsimp; omega
        rw [if_neg hnz]; congr 1; apply Fin.ext; dsimp only; rw [clToFin_finToCl_e]; exact Nat.add_sub_cancel _ 1
      · exact rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩
    · intro h0
      apply he_force
      · unfold parentEE; dsimp only
        have hz : (clToFin ψ (finToCl ψ ⟨0, by dsimp [numCl]; omega⟩)).val = 0 := by
          rw [clToFin_finToCl_e]
        rw [if_pos hz]; congr 1; apply Fin.ext; exact h0.symm
      · exact rk_le_two_of_head hm hk1 (by simp [deg2kEachPref, chainOutE, h0])
    · intro hpos
      let t' : Fin (numGates ψ) := ⟨t.val - 1, by have := t.isLt; omega⟩
      have hlt' : t'.val + 1 < numGates ψ := by dsimp [t']; have := t.isLt; omega
      have htEq : (⟨t'.val + 1, hlt'⟩ : Fin (numGates ψ)) = t := Fin.ext (by dsimp [t']; omega)
      have htout : μ.val (mkE (.tout t')) = mkE (.tg t') := by
        by_contra hne
        have hts : μ.val (mkE (.tout t')) = mkE (.tout t') := by
          rcases partner_nonpad_of_padsLocked hm hk1 hpad (.tout t') with ⟨w, hw⟩
          by_cases hws : w = .tout t'
          · rw [hw, hws]
          · have hadj : mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.tout t')) := by
              rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
            simp only [deg2kEachPref, hlt', ↓reduceDIte, ↓reduceIte, htEq,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
            rcases hadj with h | h
            · cases h; have := congrArg μ.val hw; rw [μ.property, htg] at this
              have h1 := congrArg Fin.val (NonPadE.tout.inj (Sum.inl.inj this))
              dsimp [t'] at h1; omega
            · cases h; exact False.elim (hne hw)
        have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.tout t')) (mkE (.tg t)) := by
          change mkE (.tg t) ∈ deg2kEachPref ψ hm k hk1 (mkE (.tout t'))
          simp [deg2kEachPref, hlt', htEq]
        apply hB (.tout t') (.tg t) rfl rfl
        refine ⟨hadj, (by rw [hts]; intro h; cases h), ?_, ?_⟩
        · rw [hts, rk_tout_self hm hk t',
            rk_eq_one_of_head hm hk1 (by simp [deg2kEachPref, hlt', htEq])]; omega
        · rw [htg, rk_tg_tout hm hk t]
          have h1 : (deg2kEachProfile ψ hm hk1).rank (mkE (.tg t)) (mkE (.tout t')) ≤ 2 :=
            rk_le_two_of_head hm hk1 (by
              have hnz : t.val ≠ 0 := by omega
              simp [deg2kEachPref, chainOutE, hnz, t'])
          omega
      have := congrArg μ.val htout; rw [μ.property] at this; exact this.symm
  -- Downward induction on `d = (numGates ψ - 1) - t.val`.
  have hall_tg : ∀ (d : ℕ) (t : Fin (numGates ψ)), (numGates ψ - 1) - t.val = d →
      μ.val (mkE (.tg t)) = mkE (.tout t) := by
    intro d
    induction d with
    | zero =>
      intro t hd
      have ht : t = ⟨numGates ψ - 1, by dsimp [numGates, numCl]; omega⟩ := by
        apply Fin.ext; dsimp only; have := t.isLt; omega
      rw [ht]
      have := congrArg μ.val hroot; rw [μ.property] at this; exact this.symm
    | succ d ih =>
      intro t hd
      have hlt : t.val + 1 < numGates ψ := by have := t.isLt; omega
      let t1 : Fin (numGates ψ) := ⟨t.val + 1, hlt⟩
      have htg1 := ih t1 (by dsimp [t1]; omega)
      have hpos : 0 < t1.val := by dsimp [t1]; omega
      have hprev := (hstep t1 htg1).2.2 hpos
      have htEq : (⟨t1.val - 1, by have := t1.isLt; omega⟩ : Fin (numGates ψ)) = t :=
        Fin.ext (by dsimp [t1])
      rwa [htEq] at hprev
  intro cl
  let i := clToFin ψ cl
  have hcl : finToCl ψ i = cl := finToCl_clToFin_e ψ cl
  rw [← hcl]
  by_cases hi0 : i.val = 0
  · have hiEq : i = ⟨0, by dsimp [numCl]; omega⟩ := Fin.ext hi0
    rw [hiEq]
    let t0 : Fin (numGates ψ) := ⟨0, by dsimp [numGates, numCl]; omega⟩
    exact (hstep t0 (hall_tg _ t0 rfl)).2.1 rfl
  · let t : Fin (numGates ψ) := ⟨i.val - 1, by have := i.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩
    have hiEq : i = ⟨t.val + 1, by have := t.isLt; dsimp [numGates, numCl] at this ⊢; omega⟩ :=
      Fin.ext (by dsimp [t]; omega)
    rw [hiEq]
    exact (hstep t (hall_tg _ t rfl)).1

private theorem rk_gA_out {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.gA cl))
      (mkE (match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y))) = k + 2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.gA cl)) =
      ([mkE (.s0 cl), mkE (.s1 cl)] ++ privE (.gA cl) (q1Idx k)) ++
      mkE (match cl with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)) ::
        privE (.gA cl) (q2sIdx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem rk_gB_e {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin ψ.clauses.length) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.gB c)) (mkE (.e (Sum.inl c))) = k + 2 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.gB c)) =
      ([mkE (.sA c), mkE (.s2 c)] ++ privE (.gB c) (q1Idx k)) ++
      mkE (.e (Sum.inl c)) :: privE (.gB c) (q2sIdx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega

private theorem rk_s0_gA {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s0 cl)) (mkE (.gA cl)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.s0 cl)) =
      ([mkE (portOfCl0 ψ cl), mkE (.mA cl)] ++ privE (.s0 cl) (q1sIdx k)) ++
      mkE (.gA cl) :: privE (.s0 cl) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_s1_gA {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (cl : DRClauseId ψ) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s1 cl)) (mkE (.gA cl)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.s1 cl)) =
      ([mkE (portOfCl1 ψ cl), mkE (.mA cl)] ++ privE (.s1 cl) (q1sIdx k)) ++
      mkE (.gA cl) :: privE (.s1 cl) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_sA_gB {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin ψ.clauses.length) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.sA c)) (mkE (.gB c)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.sA c)) =
      ([mkE (.gA (Sum.inl c)), mkE (.mB c)] ++ privE (.sA c) (q1sIdx k)) ++
      mkE (.gB c) :: privE (.sA c) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_s2_gB {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin ψ.clauses.length) :
    (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s2 c)) (mkE (.gB c)) = k + 1 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hsp : deg2kEachPref ψ hm k hk1 (mkE (.s2 c)) =
      ([mkE (portOfCl2 ψ c), mkE (.mB c)] ++ privE (.s2 c) (q1sIdx k)) ++
      mkE (.gB c) :: privE (.s2 c) (q2Idx k) := by
    simp [deg2kEachPref]
  rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1sIdx hk]; omega

private theorem rk_slot_self {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k) :
    (∀ cl, (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s0 cl)) (mkE (.s0 cl)) = 2 * k + 1) ∧
    (∀ cl, (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s1 cl)) (mkE (.s1 cl)) = 2 * k + 1) ∧
    (∀ c, (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.sA c)) (mkE (.sA c)) = 2 * k + 1) ∧
    (∀ c, (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank (mkE (.s2 c)) (mkE (.s2 c)) = 2 * k + 1) := by
  refine ⟨fun cl => ?_, fun cl => ?_, fun c => ?_, fun c => ?_⟩ <;>
    (rw [deg2kEachProfile_rank_self];
     simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
       length_privE, length_q1sIdx hk, length_q2Idx hk]; omega)

/-- Clause OR-gadget soundness: if `μ (e cl) = gOutOf cl`, some slot of `cl` is matched to its port. -/
private theorem clause_sound {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v))
    (cl : DRClauseId ψ) (he : μ.val (mkE (.e cl)) = mkE (gOutOf cl)) :
    μ.val (mkE (.s0 cl)) = mkE (portOfCl0 ψ cl) ∨
    μ.val (mkE (.s1 cl)) = mkE (portOfCl1 ψ cl) ∨
    ∃ c : Fin ψ.clauses.length, cl = Sum.inl c ∧ μ.val (mkE (.s2 c)) = mkE (portOfCl2 ψ c) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hnp : ∀ (w1 w2 : NonPadE ψ) (ls : List (LocalPad k)), mkE w2 ∉ privE w1 ls := by
    intro w1 w2 ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  have hGA : ∀ (cl' : DRClauseId ψ),
      μ.val (mkE (.gA cl')) = mkE (match cl' with | Sum.inl c => .sA c | Sum.inr y => .e (Sum.inr y)) →
      μ.val (mkE (.s0 cl')) = mkE (portOfCl0 ψ cl') ∨ μ.val (mkE (.s1 cl')) = mkE (portOfCl1 ψ cl') := by
    intro cl' hgA
    have hnb0 : ∀ w : NonPadE ψ, (deg2kEachGraph ψ hm hk1).Adj (mkE (.s0 cl')) (mkE w) →
        w = portOfCl0 ψ cl' ∨ w = .mA cl' ∨ w = .gA cl' := by
      intro w hw
      change mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.s0 cl')) at hw
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hw
      rcases hw with (h | h) | h <;> (cases h; simp)
    have hnb1 : ∀ w : NonPadE ψ, (deg2kEachGraph ψ hm hk1).Adj (mkE (.s1 cl')) (mkE w) →
        w = portOfCl1 ψ cl' ∨ w = .mA cl' ∨ w = .gA cl' := by
      intro w hw
      change mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.s1 cl')) at hw
      simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hw
      rcases hw with (h | h) | h <;> (cases h; simp)
    have hadj0 : (deg2kEachGraph ψ hm hk1).Adj (mkE (.s0 cl')) (mkE (.gA cl')) := by
      change mkE (.gA cl') ∈ deg2kEachPref ψ hm k hk1 (mkE (.s0 cl')); simp [deg2kEachPref]
    have hadj1 : (deg2kEachGraph ψ hm hk1).Adj (mkE (.s1 cl')) (mkE (.gA cl')) := by
      change mkE (.gA cl') ∈ deg2kEachPref ψ hm k hk1 (mkE (.s1 cl')); simp [deg2kEachPref]
    rcases cl' with c | y
    · exact twoOr_sound (sL := .s0 (Sum.inl c)) (sR := .s1 (Sum.inl c)) (m := .mA (Sum.inl c))
        (g := .gA (Sum.inl c)) (out := .sA c) (pL := portOfCl0 ψ (Sum.inl c)) (pR := portOfCl1 ψ (Sum.inl c))
        hm hk hacc hpad hB (by intro h; cases h) rfl rfl rfl hadj0 hadj1 hnb0 hnb1
        hgA (by intro h; cases h) (by intro h; cases h)
        (rk_s0_gA hm hk (Sum.inl c)) ((rk_slot_self hm hk).1 (Sum.inl c))
        (rk_s1_gA hm hk (Sum.inl c)) ((rk_slot_self hm hk).2.1 (Sum.inl c))
        (rk_le_two_of_head hm hk1 ⟨_, rfl⟩) (rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩)
        (rk_gA_out hm hk (Sum.inl c))
    · exact twoOr_sound (sL := .s0 (Sum.inr y)) (sR := .s1 (Sum.inr y)) (m := .mA (Sum.inr y))
        (g := .gA (Sum.inr y)) (out := .e (Sum.inr y)) (pL := portOfCl0 ψ (Sum.inr y)) (pR := portOfCl1 ψ (Sum.inr y))
        hm hk hacc hpad hB (by intro h; cases h) rfl rfl rfl hadj0 hadj1 hnb0 hnb1
        hgA (by intro h; cases h) (by intro h; cases h)
        (rk_s0_gA hm hk (Sum.inr y)) ((rk_slot_self hm hk).1 (Sum.inr y))
        (rk_s1_gA hm hk (Sum.inr y)) ((rk_slot_self hm hk).2.1 (Sum.inr y))
        (rk_le_two_of_head hm hk1 ⟨_, rfl⟩) (rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩)
        (rk_gA_out hm hk (Sum.inr y))
  rcases cl with c | y
  · have hgB : μ.val (mkE (.gB c)) = mkE (.e (Sum.inl c)) := by
      have := congrArg μ.val he; rw [μ.property] at this; exact this.symm
    have hB_or := twoOr_sound (sL := .sA c) (sR := .s2 c) (m := .mB c) (g := .gB c)
      (out := .e (Sum.inl c)) (pL := .gA (Sum.inl c)) (pR := portOfCl2 ψ c)
      hm hk hacc hpad hB (by intro h; cases h) rfl rfl rfl
      (by change mkE (.gB c) ∈ deg2kEachPref ψ hm k hk1 (mkE (.sA c)); simp [deg2kEachPref])
      (by change mkE (.gB c) ∈ deg2kEachPref ψ hm k hk1 (mkE (.s2 c)); simp [deg2kEachPref])
      (fun w hw => by
        change mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.sA c)) at hw
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hw
        rcases hw with (h | h) | h <;> (cases h; simp))
      (fun w hw => by
        change mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.s2 c)) at hw
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hw
        rcases hw with (h | h) | h <;> (cases h; simp))
      hgB (by intro h; cases h) (by intro h; cases h)
      (rk_sA_gB hm hk c) ((rk_slot_self hm hk).2.2.1 c)
      (rk_s2_gB hm hk c) ((rk_slot_self hm hk).2.2.2 c)
      (rk_le_two_of_head hm hk1 ⟨_, rfl⟩) (rk_le_two_of_snd hm hk1 ⟨_, _, rfl⟩)
      (rk_gB_e hm hk c)
    rcases hB_or with hsA | hs2
    · have hgA : μ.val (mkE (.gA (Sum.inl c))) = mkE (.sA c) := by
        have := congrArg μ.val hsA; rw [μ.property] at this; exact this.symm
      rcases hGA (Sum.inl c) hgA with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨c, rfl, hs2⟩)
  · have hgA : μ.val (mkE (.gA (Sum.inr y))) = mkE (.e (Sum.inr y)) := by
      have := congrArg μ.val he; rw [μ.property] at this; exact this.symm
    rcases hGA (Sum.inr y) hgA with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)

/-- 7-path consistency: if `a0 y` is matched to its negative slot, then neither `a1 y` nor `a2 y`
can be matched to a positive slot. -/
private theorem sevenPath_consistent {ψ : DRFormula} (hm : 0 < ψ.clauses.length) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v))
    (y : DROcc ψ)
    (ha0 : μ.val (mkE (.a0 y)) = mkE (slotVert (negActSlot ψ y))) :
    μ.val (mkE (.a1 y)) ≠ mkE (slotVert (posActSlot0 ψ y)) ∧
    μ.val (mkE (.a2 y)) ≠ mkE (slotVert (posActSlot1 ψ y)) := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hnp : ∀ (w1 w2 : NonPadE ψ) (ls : List (LocalPad k)), mkE w2 ∉ privE w1 ls := by
    intro w1 w2 ls h; rcases mem_privE_iff.mp h with ⟨_, _, hEq⟩; cases hEq
  have ha0_rk : (deg2kEachProfile ψ hm hk1).rank (mkE (.a0 y))
      (mkE (slotVert (negActSlot ψ y))) = k + 1 := by
    have hsp : deg2kEachPref ψ hm k hk1 (mkE (.a0 y)) =
        ([mkE (.b0 y)] ++ privE (.a0 y) (q1Idx k)) ++
        mkE (slotVert (negActSlot ψ y)) :: privE (.a0 y) (q2Idx k) := by
      simp [deg2kEachPref]
    rw [deg2kEachProfile_rank_of_split ψ hm hk1 hsp]
    simp only [List.length_append, List.length_cons, List.length_nil, length_privE, length_q1Idx hk]; omega
  have hb0_self : (deg2kEachProfile ψ hm hk1).rank (mkE (.b0 y)) (mkE (.b0 y)) = k + 2 := by
    rw [deg2kEachProfile_rank_self]
    simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
      length_privE, length_q1Idx hk]; omega
  have hb1_self : (deg2kEachProfile ψ hm hk1).rank (mkE (.b1 y)) (mkE (.b1 y)) = k + 2 := by
    rw [deg2kEachProfile_rank_self]
    simp only [deg2kEachPref, List.length_append, List.length_cons, List.length_nil,
      length_privE, length_q1Idx hk]; omega
  -- Step 1: `b0 y` must be matched to `a1 y`.
  have hb0_a1 : μ.val (mkE (.b0 y)) = mkE (.a1 y) := by
    by_contra hne
    have hb0s : μ.val (mkE (.b0 y)) = mkE (.b0 y) := by
      rcases partner_nonpad_of_padsLocked hm hk1 hpad (.b0 y) with ⟨w, hw⟩
      by_cases hws : w = .b0 y
      · rw [hw, hws]
      · have hadj : mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.b0 y)) := by
          rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
        rcases hadj with h | h
        · cases h; have := congrArg μ.val hw; rw [μ.property, ha0] at this
          unfold slotVert negActSlot at this; split_ifs at this <;> cases this
        · cases h; exact False.elim (hne hw)
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.a0 y)) (mkE (.b0 y)) := by
      change mkE (.b0 y) ∈ deg2kEachPref ψ hm k hk1 (mkE (.a0 y)); simp [deg2kEachPref]
    apply hB (.a0 y) (.b0 y) rfl rfl
    refine ⟨hadj, (by rw [ha0]; unfold slotVert negActSlot; split_ifs <;> intro h <;> cases h),
      by rw [ha0, ha0_rk, rk_eq_one_of_head hm hk1 ⟨_, rfl⟩]; omega,
      by rw [hb0s, hb0_self, rk_eq_one_of_head hm hk1 ⟨_, rfl⟩]; omega⟩
  have ha1_b0 : μ.val (mkE (.a1 y)) = mkE (.b0 y) := by
    have := congrArg μ.val hb0_a1; rw [μ.property] at this; exact this.symm
  -- Step 2: `b1 y` must be matched to `a2 y`.
  have hb1_a2 : μ.val (mkE (.b1 y)) = mkE (.a2 y) := by
    by_contra hne
    have hb1s : μ.val (mkE (.b1 y)) = mkE (.b1 y) := by
      rcases partner_nonpad_of_padsLocked hm hk1 hpad (.b1 y) with ⟨w, hw⟩
      by_cases hws : w = .b1 y
      · rw [hw, hws]
      · have hadj : mkE w ∈ deg2kEachPref ψ hm k hk1 (mkE (.b1 y)) := by
          rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hws (Sum.inl.inj h))
        simp only [deg2kEachPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp] at hadj
        rcases hadj with h | h
        · cases h; have := congrArg μ.val hw; rw [μ.property, ha1_b0] at this; cases this
        · cases h; exact False.elim (hne hw)
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.a1 y)) (mkE (.b1 y)) := by
      change mkE (.b1 y) ∈ deg2kEachPref ψ hm k hk1 (mkE (.a1 y)); simp [deg2kEachPref]
    apply hB (.a1 y) (.b1 y) rfl rfl
    refine ⟨hadj, (by rw [ha1_b0]; intro h; cases h),
      by rw [ha1_b0, rk_a1_b0 hm hk y, rk_eq_one_of_head hm hk1 ⟨_, rfl⟩]; omega,
      by rw [hb1s, hb1_self, rk_eq_one_of_head hm hk1 ⟨_, rfl⟩]; omega⟩
  have ha2_b1 : μ.val (mkE (.a2 y)) = mkE (.b1 y) := by
    have := congrArg μ.val hb1_a2; rw [μ.property] at this; exact this.symm
  refine ⟨?_, ?_⟩
  · rw [ha1_b0]; rcases y with ⟨cy, jy⟩; fin_cases jy <;> intro h <;> cases h
  · rw [ha2_b1]; unfold slotVert posActSlot1; split_ifs <;> intro h <;> cases h

/-- Full soundness of `B`: if `ψ` is not `Exact21Satisfiable`, then in any matching with locked pads
and no `k`-blocking pair inside `B_nonpad`, `eRootE` cannot be matched to `tgLastE`. -/
private theorem eRoot_ne_tgLast_of_not_exact21Sat {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ)
    {μ : Matching (Deg2kEachV ψ k)}
    (hacc : IsAcceptable (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk)) μ)
    (hpad : PadsLocked hm (Nat.le_of_succ_le hk) μ)
    (hB : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
          (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k μ (mkE u) (mkE v)) :
    μ.val (mkE (eRootE ψ hm)) ≠ mkE (tgLastE ψ hm) := by
  classical
  intro hroot
  apply hunsat
  have hall_e := andChain_sound hm hk hacc hpad hB hroot
  let β : DROcc ψ → Bool := fun y => !(decide (μ.val (mkE (.a0 y)) = mkE (slotVert (negActSlot ψ y))))
  have hβ_true_a1 : ∀ y : DROcc ψ, μ.val (mkE (.a1 y)) = mkE (slotVert (posActSlot0 ψ y)) →
      β y = true := by
    intro y h1
    dsimp only [β]
    by_cases h0 : μ.val (mkE (.a0 y)) = mkE (slotVert (negActSlot ψ y))
    · exact False.elim ((sevenPath_consistent hm hk hacc hpad hB y h0).1 h1)
    · simp [h0]
  have hβ_true_a2 : ∀ y : DROcc ψ, μ.val (mkE (.a2 y)) = mkE (slotVert (posActSlot1 ψ y)) →
      β y = true := by
    intro y h2
    dsimp only [β]
    by_cases h0 : μ.val (mkE (.a0 y)) = mkE (slotVert (negActSlot ψ y))
    · exact False.elim ((sevenPath_consistent hm hk hacc hpad hB y h0).2 h2)
    · simp [h0]
  have hβ_false_a0 : ∀ y : DROcc ψ, μ.val (mkE (.a0 y)) = mkE (slotVert (negActSlot ψ y)) →
      β y = false := by
    intro y h0; simp [β, h0]
  refine ⟨β, fun cl => ?_⟩
  rcases clause_sound hm hk hacc hpad hB cl (hall_e cl) with h0 | h1 | ⟨c, rfl, h2⟩
  · rcases cl with c | y
    · refine ⟨⟨0, by decide⟩, (c, ⟨0, by decide⟩), true, rfl, ?_⟩
      apply hβ_true_a1
      have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
    · refine ⟨⟨0, by decide⟩, y, !Roommates.Complexity.DegreeRestrictions.signOf ψ y, rfl, ?_⟩
      have hsym : μ.val (mkE (portOfCl0 ψ (Sum.inr y))) = mkE (.s0 (Sum.inr y)) := by
        have := congrArg μ.val h0; rw [μ.property] at this; exact this.symm
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ y
      · simp only [Bool.not_false]
        apply hβ_true_a2
        simpa [portOfCl0, posActSlot1, slotVert, hs] using hsym
      · simp only [Bool.not_true]
        apply hβ_false_a0
        simpa [portOfCl0, negActSlot, slotVert, hs] using hsym
  · rcases cl with c | y
    · refine ⟨⟨1, by decide⟩, (c, ⟨1, by decide⟩), true, rfl, ?_⟩
      apply hβ_true_a1
      have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
    · let ny := Roommates.Complexity.DegreeRestrictions.nextOcc ψ y
      refine ⟨⟨1, by decide⟩, ny, Roommates.Complexity.DegreeRestrictions.signOf ψ ny, rfl, ?_⟩
      have hsym : μ.val (mkE (portOfCl1 ψ (Sum.inr y))) = mkE (.s1 (Sum.inr y)) := by
        have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
      cases hs : Roommates.Complexity.DegreeRestrictions.signOf ψ ny
      · apply hβ_false_a0
        simpa [portOfCl1, ny, negActSlot, slotVert, hs,
          Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc] using hsym
      · apply hβ_true_a2
        simpa [portOfCl1, ny, posActSlot1, slotVert, hs,
          Roommates.Complexity.DegreeRestrictions.prevOcc_nextOcc] using hsym
  · refine ⟨⟨2, by decide⟩, (c, ⟨2, by decide⟩), true, rfl, ?_⟩
    apply hβ_true_a1
    have := congrArg μ.val h2; rw [μ.property] at this; exact this.symm

/-- Firing a `k`-blocking pair `(u, v)` between two non-pad vertices preserves `PadsLocked`. -/
private theorem padsLocked_of_kStep_nonpad {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (Deg2kEachV ψ k)}
    (hpad : PadsLocked hm hk μ) (u v : NonPadE ψ)
    (hbp : IsKBlockingPair (deg2kEachGraph ψ hm hk) (deg2kEachProfile ψ hm hk).rank k μ (mkE u) (mkE v)) :
    PadsLocked hm hk (blockingMove μ ((deg2kEachGraph ψ hm hk).ne_of_adj hbp.1) hbp.2.1) := by
  have hkeep : ∀ (w : NonPadE ψ) (p : LocalPad k),
      (blockingMove μ ((deg2kEachGraph ψ hm hk).ne_of_adj hbp.1) hbp.2.1).val (mkEP w p) =
      μ.val (mkEP w p) := by
    intro w p
    rcases partner_nonpad_of_padsLocked hm hk hpad u with ⟨wu, hwu⟩
    rcases partner_nonpad_of_padsLocked hm hk hpad v with ⟨wv, hwv⟩
    change blockingMoveFun μ (mkE u) (mkE v) (mkEP w p) = μ.val (mkEP w p)
    unfold blockingMoveFun
    have h1 : mkEP w p ≠ mkE u := by intro h; cases h
    have h2 : mkEP w p ≠ mkE v := by intro h; cases h
    have h3 : ¬ (mkEP w p = μ.val (mkE u) ∨ mkEP w p = μ.val (mkE v)) := by
      rw [hwu, hwv]; rintro (h | h) <;> cases h
    rw [if_neg h1, if_neg h2, if_neg h3]
  refine ⟨fun w p => ?_, fun w p q hb => ?_⟩
  · rw [hkeep w p]; exact hpad.1 w p
  · have hp := hkeep w p
    have hq := hkeep w q
    exact hpad.2 w p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1,
      by rw [← hq]; exact hb.2.2.2⟩

/-- Direction 2: if `ψ` is not `Exact21Satisfiable`, then `deg2kEachProfile` satisfies `WeakConverges`. -/
private theorem weakConverges_of_not_exact21Sat {ψ : DRFormula} (hm : 0 < ψ.clauses.length)
    {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable ψ) :
    WeakConverges (deg2kEachGraph ψ hm (Nat.le_of_succ_le hk))
      (deg2kEachProfile ψ hm (Nat.le_of_succ_le hk)).rank k := by
  classical
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  intro μ0 hacc0
  -- Stage 1: lock all pads.
  obtain ⟨μ1, hr1, hpad1, _⟩ := stage1_lock_all_pads hm hk1 hacc0
  have hacc1 := kReachable_isAcceptable hacc0 hr1
  -- If `(cyc 0, eRoot)` is already matched in `μ1`, finish via Case A immediately.
  by_cases hc0e : μ1.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm)
  · obtain ⟨ν, hrA, hst⟩ := caseA_of_cyc0_eRoot hm hk hacc1 hpad1 hc0e
    exact ⟨ν, hr1.trans hrA, hst⟩
  -- Otherwise `S = B_nonpad` is closed under `μ1`; stabilize `S` via the bipartite lemma.
  let S : Deg2kEachV ψ k → Prop := fun v =>
    match v with
    | Sum.inl u => isCyc u = false
    | Sum.inr _ => False
  have hS_closed : ∀ v, S v → S (μ1.val v) := by
    intro v hv
    rcases v with u | p
    · rcases partner_nonpad_of_padsLocked hm hk1 hpad1 u with ⟨w, hw⟩
      rw [hw]
      change isCyc w = false
      by_contra hwc
      have hwt : isCyc w = true := Bool.eq_true_of_not_eq_false hwc
      have hwu : w ≠ u := fun h => by subst h; exact hwc hv
      have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE w) (mkE u) := by
        have h1 : (deg2kEachGraph ψ hm hk1).Adj (mkE u) (mkE w) := by
          rw [← hw]; exact (hacc1 _).resolve_left (by rw [hw]; exact fun h => hwu (Sum.inl.inj h))
        exact h1.symm
      cases w with
      | cyc i =>
        rcases adj_cyc_cases hm hk1 hadj with hcu | ⟨rfl, rfl⟩
        · dsimp only [S] at hv; rw [hcu] at hv; exact Bool.noConfusion hv
        · have := congrArg μ1.val hw; rw [μ1.property] at this
          exact hc0e this.symm
      | _ => simp [isCyc] at hwt
    · exact False.elim hv
  let col : Subtype S → Bool := fun a =>
    match a.val with
    | Sum.inl u => bColor u
    | Sum.inr _ => false
  have hcol : ∀ a b : Subtype S, (deg2kEachGraph ψ hm hk1).Adj a.val b.val → col a ≠ col b := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    rcases u with u | p; swap; · exact False.elim hu
    rcases v with v | q; swap; · exact False.elim hv
    exact bColor_adj_ne hm hk1 hu hv hadj
  obtain ⟨μ2, hr2, hfix2, hB2⟩ :=
    stabilize_closed_bipartite_subgraph hk1 S hacc1 hS_closed col hcol
  have hacc2 := kReachable_isAcceptable hacc1 hr2
  have hpad2 : PadsLocked hm hk1 μ2 := by
    refine ⟨fun w p => ?_, fun w p q hb => ?_⟩
    · rw [hfix2 (mkEP w p) (by intro h; exact h)]; exact hpad1.1 w p
    · have hp := hfix2 (mkEP w p) (by intro h; exact h)
      have hq := hfix2 (mkEP w q) (by intro h; exact h)
      exact hpad1.2 w p q ⟨hb.1, by rw [← hp]; exact hb.2.1, by rw [← hp]; exact hb.2.2.1,
        by rw [← hq]; exact hb.2.2.2⟩
  have hB2_nonpad : ∀ u v : NonPadE ψ, isCyc u = false → isCyc v = false →
      ¬ IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ2 (mkE u) (mkE v) :=
    fun u v hu hv => hB2 (mkE u) (mkE v) hu hv
  -- By soundness of `B`, `eRoot` is not matched to `tgLast`; by `hfix2` on `cyc 0`, not to `cyc 0`.
  have heRoot_single : μ2.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) := by
    have hne_tg := eRoot_ne_tgLast_of_not_exact21Sat hm hk hunsat hacc2 hpad2 hB2_nonpad
    have hne_c0 : μ2.val (mkE (eRootE ψ hm)) ≠ mkE (.cyc ⟨0, by decide⟩) := by
      intro h
      have h1 : μ2.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm) := by
        have := congrArg μ2.val h; rw [μ2.property] at this; exact this.symm
      rw [hfix2 (mkE (.cyc ⟨0, by decide⟩)) (by change isCyc (.cyc ⟨0, by decide⟩) ≠ false; simp [isCyc])] at h1
      exact hc0e h1
    rcases partner_nonpad_of_padsLocked hm hk1 hpad2 (eRootE ψ hm) with ⟨w, hw⟩
    by_cases hwe : w = eRootE ψ hm
    · rw [hw, hwe]
    · have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (eRootE ψ hm)) (mkE w) := by
        rw [← hw]; exact (hacc2 _).resolve_left (by rw [hw]; exact fun h => hwe (Sum.inl.inj h))
      rcases adj_eRoot_cases hm hk1 hadj with rfl | rfl
      · exact False.elim (hne_tg hw)
      · exact False.elim (hne_c0 hw)
  -- Helper: from any matching `μ` with `PadsLocked`, `eRoot` single, and `cyc 0` single, reach stability.
  have hFromC0Single : ∀ μ : Matching (Deg2kEachV ψ k),
      IsAcceptable (deg2kEachGraph ψ hm hk1) μ →
      PadsLocked hm hk1 μ →
      μ.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) →
      μ.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) →
      ∃ ν, KReachable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ ν ∧
        IsKStable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k ν := by
    intro μ hacc hpad heS hc0S
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) := by
      change mkE (eRootE ψ hm) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨0, by decide⟩))
      simp [deg2kEachPref]
    have hbp : IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ
        (mkE (.cyc ⟨0, by decide⟩)) (mkE (eRootE ψ hm)) := by
      refine ⟨hadj, (by rw [hc0S]; intro h; cases h), ?_, ?_⟩
      · rw [hc0S, rk_cyc0_eRoot hm hk1, rk_cyc_self hm hk ⟨0, by decide⟩]; omega
      · rw [heS, rk_eRoot_cyc0 hm hk1, rk_eRoot_self hm hk]; omega
    let μ' := blockingMove μ ((deg2kEachGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hr' : KReachable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ μ' :=
      Relation.ReflTransGen.single ⟨hacc, _, _, hbp, rfl⟩
    have hpad' := padsLocked_of_kStep_nonpad hm hk1 hpad _ _ hbp
    have hc0' : μ'.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (eRootE ψ hm) :=
      blockingMove_apply_left μ ((deg2kEachGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    obtain ⟨ν, hrA, hst⟩ := caseA_of_cyc0_eRoot hm hk (kReachable_isAcceptable hacc hr') hpad' hc0'
    exact ⟨ν, hr'.trans hrA, hst⟩
  -- Helper: from `μ (cyc 0) = cyc 1` and `eRoot` single, fire `(cyc 1, cyc 2)` then apply `hFromC0Single`.
  have hFromC0C1 : ∀ μ : Matching (Deg2kEachV ψ k),
      IsAcceptable (deg2kEachGraph ψ hm hk1) μ →
      PadsLocked hm hk1 μ →
      μ.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) →
      μ.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) →
      ∃ ν, KReachable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ ν ∧
        IsKStable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k ν := by
    intro μ hacc hpad heS hc01
    have hc10 : μ.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) := by
      have := congrArg μ.val hc01; rw [μ.property] at this; exact this.symm
    have hc2S : μ.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨2, by decide⟩) := by
      rcases partner_nonpad_of_padsLocked hm hk1 hpad (.cyc ⟨2, by decide⟩) with ⟨w, hw⟩
      by_cases hw2 : w = .cyc ⟨2, by decide⟩
      · rw [hw, hw2]
      · have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨2, by decide⟩)) (mkE w) := by
          rw [← hw]; exact (hacc _).resolve_left (by rw [hw]; exact fun h => hw2 (Sum.inl.inj h))
        rcases adj_cyc_cases hm hk1 hadj with hcw | ⟨h20, _⟩
        · cases w with
          | cyc j =>
            fin_cases j
            · have := congrArg μ.val hw; rw [μ.property, hc01] at this; cases this
            · have := congrArg μ.val hw; rw [μ.property, hc10] at this; cases this
            · exact False.elim (hw2 rfl)
          | _ => simp [isCyc] at hcw
        · cases h20
    have hadj : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) := by
      change mkE (.cyc ⟨2, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨1, by decide⟩))
      simp [deg2kEachPref]
    have hbp : IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ
        (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) := by
      refine ⟨hadj, (by rw [hc10]; intro h; cases h), ?_, ?_⟩
      · rw [hc10, rk_cyc1_cyc2 hm hk1, rk_cyc1_cyc0 hm hk]; omega
      · rw [hc2S, rk_cyc2_cyc1 hm hk, rk_cyc_self hm hk ⟨2, by decide⟩]; omega
    let μ' := blockingMove μ ((deg2kEachGraph ψ hm hk1).ne_of_adj hbp.1) hbp.2.1
    have hr' : KReachable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ μ' :=
      Relation.ReflTransGen.single ⟨hacc, _, _, hbp, rfl⟩
    have hpad' := padsLocked_of_kStep_nonpad hm hk1 hpad _ _ hbp
    have heS' : μ'.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) := by
      change blockingMoveFun μ (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm)
      unfold blockingMoveFun
      have h1 : (mkE (eRootE ψ hm) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨1, by decide⟩) := fun h => by cases h
      have h2 : (mkE (eRootE ψ hm) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨2, by decide⟩) := fun h => by cases h
      have h3 : ¬ (mkE (eRootE ψ hm) = μ.val (mkE (.cyc ⟨1, by decide⟩)) ∨
          mkE (eRootE ψ hm) = μ.val (mkE (.cyc ⟨2, by decide⟩))) := by
        rw [hc10, hc2S]; rintro (h | h) <;> cases h
      rw [if_neg h1, if_neg h2, if_neg h3, heS]
    have hc0S' : μ'.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) := by
      change blockingMoveFun μ (mkE (.cyc ⟨1, by decide⟩)) (mkE (.cyc ⟨2, by decide⟩)) (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩)
      unfold blockingMoveFun
      have h1 : (mkE (.cyc ⟨0, by decide⟩) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨1, by decide⟩) := fun h => by cases h
      have h2 : (mkE (.cyc ⟨0, by decide⟩) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨2, by decide⟩) := fun h => by cases h
      have h3 : mkE (.cyc ⟨0, by decide⟩) = μ.val (mkE (.cyc ⟨1, by decide⟩)) ∨
          mkE (.cyc ⟨0, by decide⟩) = μ.val (mkE (.cyc ⟨2, by decide⟩)) := Or.inl hc10.symm
      rw [if_neg h1, if_neg h2, if_pos h3]
    obtain ⟨ν, hrRest, hst⟩ := hFromC0Single μ' (kReachable_isAcceptable hacc hr') hpad' heS' hc0S'
    exact ⟨ν, hr'.trans hrRest, hst⟩
  -- Dispatch on `μ2 (cyc 0)`.
  rcases partner_nonpad_of_padsLocked hm hk1 hpad2 (.cyc ⟨0, by decide⟩) with ⟨w, hw⟩
  by_cases hw0 : w = .cyc ⟨0, by decide⟩
  · rw [hw0] at hw
    obtain ⟨ν, hrRest, hst⟩ := hFromC0Single μ2 hacc2 hpad2 heRoot_single hw
    exact ⟨ν, (hr1.trans hr2).trans hrRest, hst⟩
  · have hadj0 : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨0, by decide⟩)) (mkE w) := by
      rw [← hw]; exact (hacc2 _).resolve_left (by rw [hw]; exact fun h => hw0 (Sum.inl.inj h))
    rcases adj_cyc_cases hm hk1 hadj0 with hcw | ⟨_, rfl⟩
    · cases w with
      | cyc j =>
        fin_cases j
        · exact False.elim (hw0 rfl)
        · obtain ⟨ν, hrRest, hst⟩ := hFromC0C1 μ2 hacc2 hpad2 heRoot_single hw
          exact ⟨ν, (hr1.trans hr2).trans hrRest, hst⟩
        · -- `μ2 (cyc 0) = cyc 2`, so `cyc 1` is single; fire `(cyc 0, cyc 1)` then apply `hFromC0C1`.
          have hc20 : μ2.val (mkE (.cyc ⟨2, by decide⟩)) = mkE (.cyc ⟨0, by decide⟩) := by
            have := congrArg μ2.val hw; rw [μ2.property] at this; exact this.symm
          have hc1S : μ2.val (mkE (.cyc ⟨1, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) := by
            rcases partner_nonpad_of_padsLocked hm hk1 hpad2 (.cyc ⟨1, by decide⟩) with ⟨w1, hw1⟩
            by_cases h1 : w1 = .cyc ⟨1, by decide⟩
            · rw [hw1, h1]
            · have hadj1 : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨1, by decide⟩)) (mkE w1) := by
                rw [← hw1]; exact (hacc2 _).resolve_left (by rw [hw1]; exact fun h => h1 (Sum.inl.inj h))
              rcases adj_cyc_cases hm hk1 hadj1 with hcw1 | ⟨h10, _⟩
              · cases w1 with
                | cyc j1 =>
                  fin_cases j1
                  · have := congrArg μ2.val hw1; rw [μ2.property, hw] at this; cases this
                  · exact False.elim (h1 rfl)
                  · have := congrArg μ2.val hw1; rw [μ2.property, hc20] at this; cases this
                | _ => simp [isCyc] at hcw1
              · cases h10
          have hadj01 : (deg2kEachGraph ψ hm hk1).Adj (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) := by
            change mkE (.cyc ⟨1, by decide⟩) ∈ deg2kEachPref ψ hm k hk1 (mkE (.cyc ⟨0, by decide⟩))
            simp [deg2kEachPref]
          have hbp01 : IsKBlockingPair (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ2
              (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) := by
            refine ⟨hadj01, (by rw [hw]; intro h; cases h), ?_, ?_⟩
            · rw [hw, rk_cyc0_cyc1 hm hk1, rk_cyc0_cyc2 hm hk]; omega
            · rw [hc1S, rk_cyc1_cyc0 hm hk, rk_cyc_self hm hk ⟨1, by decide⟩]; omega
          let μ3 := blockingMove μ2 ((deg2kEachGraph ψ hm hk1).ne_of_adj hbp01.1) hbp01.2.1
          have hr3 : KReachable (deg2kEachGraph ψ hm hk1) (deg2kEachProfile ψ hm hk1).rank k μ2 μ3 :=
            Relation.ReflTransGen.single ⟨hacc2, _, _, hbp01, rfl⟩
          have hpad3 := padsLocked_of_kStep_nonpad hm hk1 hpad2 _ _ hbp01
          have heS3 : μ3.val (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm) := by
            change blockingMoveFun μ2 (mkE (.cyc ⟨0, by decide⟩)) (mkE (.cyc ⟨1, by decide⟩)) (mkE (eRootE ψ hm)) = mkE (eRootE ψ hm)
            unfold blockingMoveFun
            have h1 : (mkE (eRootE ψ hm) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨0, by decide⟩) := fun h => by cases h
            have h2 : (mkE (eRootE ψ hm) : Deg2kEachV ψ k) ≠ mkE (.cyc ⟨1, by decide⟩) := fun h => by cases h
            have h3 : ¬ (mkE (eRootE ψ hm) = μ2.val (mkE (.cyc ⟨0, by decide⟩)) ∨
                mkE (eRootE ψ hm) = μ2.val (mkE (.cyc ⟨1, by decide⟩))) := by
              rw [hw, hc1S]; rintro (h | h) <;> cases h
            rw [if_neg h1, if_neg h2, if_neg h3, heRoot_single]
          have hc01_3 : μ3.val (mkE (.cyc ⟨0, by decide⟩)) = mkE (.cyc ⟨1, by decide⟩) :=
            blockingMove_apply_left μ2 ((deg2kEachGraph ψ hm hk1).ne_of_adj hbp01.1) hbp01.2.1
          obtain ⟨ν, hrRest, hst⟩ := hFromC0C1 μ3 (kReachable_isAcceptable hacc2 hr3) hpad3 heS3 hc01_3
          exact ⟨ν, ((hr1.trans hr2).trans hr3).trans hrRest, hst⟩
      | _ => simp [isCyc] at hcw
    · have := congrArg μ2.val hw; rw [μ2.property, heRoot_single] at this; cases this

section PublicTheorems

/-- Normalized bounded-degree EACH-start graph for any 3-CNF formula `φ` and `k ≥ 1`. -/
abbrev deg2kEachNormGraph (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (Deg2kEachV (normDRFormula φ) k) :=
  deg2kEachGraph (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Normalized bounded-degree EACH-start strict preference profile for any 3-CNF formula `φ` and `k ≥ 1`. -/
abbrev deg2kEachNormProfile (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (deg2kEachNormGraph φ hk) :=
  deg2kEachProfile (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Exact vertex count of `Deg2kEachV (normDRFormula φ) k`: `(4 * k - 1) * (53 * m + 1)`
where `m = (normDRFormula φ).clauses.length`. -/
theorem card_Deg2kEachNormV_eq (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg2kEachV (normDRFormula φ) k) =
      (4 * k - 1) * (53 * (normDRFormula φ).clauses.length + 1) :=
  card_Deg2kEachV_eq (normDRFormula φ) (normDRFormula_clauses_pos φ) hk

/-- Uniform maximum degree bound `Δ ≤ 2 * k` for `deg2kEachNormGraph φ (Nat.le_of_succ_le hk)` (`k ≥ 2`). -/
theorem deg2kEachNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg2kEachV (normDRFormula φ) k) :
    ((deg2kEachNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 2 * k :=
  deg2kEachGraph_degree_le (normDRFormula φ) (normDRFormula_clauses_pos φ) hk v

/-- Concrete degree bound `Δ ≤ 4` at `k = 2` for `deg2kEachNormGraph`. -/
theorem deg2kEachNormGraph_k2_degree_le (φ : Roommates.Complexity.Formula)
    (v : Deg2kEachV (normDRFormula φ) 2) :
    ((deg2kEachNormGraph φ (by decide : 1 ≤ 2)).neighborFinset v).card ≤ 4 :=
  deg2kEachNormGraph_degree_le φ (by decide : 2 ≤ 2) v

/-- Unconditional empty-start weak `k`-convergence on `deg2kEachNormGraph` for every formula `φ`
and every `k ≥ 2`. -/
theorem weakConvergesFromEmpty_deg2kEach (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k :=
  weakConvergesFromEmpty_raw (normDRFormula_clauses_pos φ) hk

/-- Unconditional existence of a `k`-stable matching on `deg2kEachNormGraph` for every formula `φ`
and every `k ≥ 2`. -/
theorem exists_isKStable_deg2kEach (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ μ : Matching (Deg2kEachV (normDRFormula φ) k),
      IsKStable (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
        (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k μ := by
  obtain ⟨μ, _, hst⟩ := weakConvergesFromEmpty_deg2kEach φ hk
  exact ⟨μ, hst⟩

/-- Bounded-degree `WeakConverges` equivalence (all `k ≥ 2`, `Δ ≤ 2 * k`):
for every `k ≥ 2` and every 3-CNF formula `φ`, `(deg2kEachNormGraph φ hk1, deg2kEachNormProfile φ hk1)`
satisfies `WeakConverges` if and only if `φ` is unsatisfiable (the degree bound,
`WeakConvergesFromEmpty`, and `∃ μ, IsKStable` are proved above and bundled in
`weakConverges_deg2kEach_packed`). -/
theorem weakConverges_deg2kEach_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔
      ¬ φ.Satisfiable := by
  constructor
  · intro hwc hsat
    have hex : Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable (normDRFormula φ) :=
      (normDRFormula_exact21_iff φ).mpr hsat
    exact not_weakConverges_of_exact21Sat (normDRFormula_clauses_pos φ) hk hex hwc
  · intro hunsat
    have hnot : ¬ Roommates.Complexity.DegreeRestrictions.Exact21Satisfiable (normDRFormula φ) :=
      fun h => hunsat ((normDRFormula_exact21_iff φ).mp h)
    exact weakConverges_of_not_exact21Sat (normDRFormula_clauses_pos φ) hk hnot

/-- Specialization at `k = 2` (`Δ ≤ 4`): `WeakConverges` holds iff `φ` is unsatisfiable. -/
theorem weakConverges_deg2kEach_k2_iff (φ : Roommates.Complexity.Formula) :
    WeakConverges (deg2kEachNormGraph φ (by decide : 1 ≤ 2))
      (deg2kEachNormProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
      ¬ φ.Satisfiable :=
  weakConverges_deg2kEach_iff φ (by decide : 2 ≤ 2)

/-- Packed single-instance statement at maximum degree `2 * k` (`k ≥ 2`): for every 3-CNF formula `φ`,
there exists a finite graph `G` with strict preference profile `p` on
`(4 * k - 1) * (53 * (normDRFormula φ).clauses.length + 1)` vertices with maximum degree at most
`2 * k` such that `WeakConvergesFromEmpty G p.rank k`, `∃ μ, IsKStable G p.rank k μ`, and
`WeakConverges G p.rank k ↔ ¬ φ.Satisfiable`. -/
theorem weakConverges_deg2kEach_packed (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∀ v, ((deg2kEachNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 2 * k) ∧
    Fintype.card (Deg2kEachV (normDRFormula φ) k) =
      (4 * k - 1) * (53 * (normDRFormula φ).clauses.length + 1) ∧
    WeakConvergesFromEmpty (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k ∧
    (∃ μ, IsKStable (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k μ) ∧
    (WeakConverges (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔ ¬ φ.Satisfiable) :=
  ⟨deg2kEachNormGraph_degree_le φ hk,
   card_Deg2kEachNormV_eq φ (Nat.le_of_succ_le hk),
   weakConvergesFromEmpty_deg2kEach φ hk,
   exists_isKStable_deg2kEach φ hk,
   weakConverges_deg2kEach_iff φ hk⟩

end PublicTheorems

end Roommates.Convergence.WeakProfileEachDeg
