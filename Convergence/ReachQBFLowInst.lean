import Convergence.ReachQBFLowSplit
import Convergence.ReachQBFIff

/-
QBF Instantiation of the Chain-Split Transformation

This file is part of the proof of `reach_qbfLow_iff` in `Convergence.ReachQBFLow`.
It instantiates `SplitSpec` (`qbfSplitSpec`) and `SplitInv` (`qbfSplitInv`, using the
public invariant `Inv` from `Convergence.ReachQBFSoundInv`) on `(qbfPref Φ k, qbfStart Φ k)`
from `Convergence.ReachQBFDefs`, splitting the 8 core vertex kinds whose degree exceeds `3 * k`:
- `seq2.p1`, `forallVar.p1`, `forallVar.p2`, `forallVar.p3` (`numWires = 1`, 2 pieces),
- `choice.inp`, `choice.out`, `bit.0` (`numWires = 1`, 2 pieces),
- `forallVar.be` (`numWires = 3`, 4 pieces).

`qbfSplitCorePref_length_le` bounds every split core preference list length by `3 * k`,
`card_QBFSplitCore_le` bounds `Fintype.card (SplitCore (qbfNumWires Φ))` by `728 * Φ.size`,
and `reach_qbfSplit_iff` combines `SplitSpec.reach_kStable_split_iff` with public
`reach_qbf_iff` (`Convergence.ReachQBFIff`) to prove equivalence with `Φ.eval = true`.
-/

namespace Roommates.Convergence.ReachQBFLow

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

section Definitions

/-- One block of `k - 1` pad vertices `(b, 0), …, (b, k - 2)` as a `List (ReachQBF.PadV k)`. -/
def padList (k : ℕ) (b : Fin 4) : List (ReachQBF.PadV k) :=
  (List.finRange (k - 1)).map fun j => (b, j)

theorem padList_nodup (k : ℕ) (b : Fin 4) : (padList k b).Nodup :=
  (List.nodup_finRange (k - 1)).map fun _ _ h => (Prod.mk.inj h).2

theorem padList_length (k : ℕ) (b : Fin 4) : (padList k b).length = k - 1 := by
  simp [padList]

theorem padList_map_inr (Φ : QBF) (k : ℕ) (b : Fin 4) :
    (padList k b).map (Sum.inr : ReachQBF.PadV k → QBFV Φ k) = padBlock Φ k b := by
  simp [padList, padBlock, List.map_map, Function.comp_def]

theorem mem_padList {k : ℕ} {b : Fin 4} {p : ReachQBF.PadV k} :
    p ∈ padList k b ↔ p.1 = b := by
  simp only [padList, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h; exact ⟨p.2, Prod.ext h.symm rfl⟩

theorem padList_disjoint {k : ℕ} {b1 b2 : Fin 4} (hne : b1 ≠ b2) {p : ReachQBF.PadV k}
    (h1 : p ∈ padList k b1) : p ∉ padList k b2 := by
  rw [mem_padList] at h1 ⊢; omega

/-- Number of internal wires for a `SeqV` vertex. -/
def seqNumWires : SeqV → ℕ
  | .p1 => 1
  | _ => 0

/-- Number of internal wires for a `ChoiceV` vertex. -/
def choiceNumWires : ChoiceV → ℕ
  | .inp => 1
  | .out => 1
  | _ => 0

/-- Number of internal wires for a `ForallV` vertex. -/
def forallNumWires : ForallV → ℕ
  | .be => 3
  | .p ⟨1, _⟩ => 1
  | .p ⟨2, _⟩ => 1
  | .p ⟨3, _⟩ => 1
  | _ => 0

/-- Number of internal wires for any module vertex in `ModV M`. -/
def modNumWires {n : ℕ} : (M : Prog n) → ModV M → ℕ
  | .noop, _ => 0
  | .fail, _ => 0
  | .port _ _ _, _ => 0
  | .seq2 _ _, .inl s => seqNumWires s
  | .seq2 m0 _, .inr (.inl z) => modNumWires m0 z
  | .seq2 _ m1, .inr (.inr z) => modNumWires m1 z
  | .choice _ _, .inl c => choiceNumWires c
  | .choice m0 _, .inr (.inl z) => modNumWires m0 z
  | .choice _ m1, .inr (.inr z) => modNumWires m1 z
  | .forallVar _ _ _ _, .inl f => forallNumWires f
  | .forallVar _ _ _ body, .inr (.inl z) => modNumWires body z
  | .forallVar _ _ _ _, .inr (.inr _) => 0

/-- Number of internal wires for any QBF core vertex. -/
def qbfNumWires (Φ : QBF) : CoreV Φ → ℕ
  | .root _ => 0
  | .mod u => modNumWires (compileProg Φ) u
  | .bit b => if b.2.val = 0 then 1 else 0

theorem modNumWires_le_three {n : ℕ} (M : Prog n) (u : ModV M) : modNumWires M u ≤ 3 := by
  induction M with
  | noop | fail | port _ _ _ => simp [modNumWires]
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s <;> simp [modNumWires, seqNumWires]
    · exact ih0 z
    · exact ih1 z
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c <;> simp [modNumWires, choiceNumWires]
    · exact ih0 z
    · exact ih1 z
  | forallVar _ _ _ body ih =>
    rcases u with f | (z | _)
    · cases f with
      | p j => rcases j with ⟨j, hj⟩; interval_cases j <;> simp [modNumWires, forallNumWires]
      | _ => simp [modNumWires, forallNumWires]
    · exact ih z
    · simp [modNumWires]

theorem qbfNumWires_le_three (Φ : QBF) (c : CoreV Φ) : qbfNumWires Φ c ≤ 3 := by
  cases c with
  | root _ => simp [qbfNumWires]
  | mod u => exact modNumWires_le_three (compileProg Φ) u
  | bit b => dsimp [qbfNumWires]; split_ifs <;> omega

/-- Indicator for `choice.out` (the unique split vertex whose piece 0 uses `padList k 1` as
`tailPad`; every other split piece with `i < r` uses `padList k 2`). -/
def modIsChoiceOut {n : ℕ} : (M : Prog n) → ModV M → Bool
  | .noop, _ => false
  | .fail, _ => false
  | .port _ _ _, _ => false
  | .seq2 _ _, .inl _ => false
  | .seq2 m0 _, .inr (.inl z) => modIsChoiceOut m0 z
  | .seq2 _ m1, .inr (.inr z) => modIsChoiceOut m1 z
  | .choice _ _, .inl .out => true
  | .choice _ _, .inl _ => false
  | .choice m0 _, .inr (.inl z) => modIsChoiceOut m0 z
  | .choice _ m1, .inr (.inr z) => modIsChoiceOut m1 z
  | .forallVar _ _ _ _, .inl _ => false
  | .forallVar _ _ _ body, .inr (.inl z) => modIsChoiceOut body z
  | .forallVar _ _ _ _, .inr (.inr _) => false

def qbfIsChoiceOut (Φ : QBF) : CoreV Φ → Bool
  | .mod u => modIsChoiceOut (compileProg Φ) u
  | _ => false

/-- Trailing pad block for piece `i` (`i < numWires c`) of split vertex `c`. -/
def qbfTailPad (Φ : QBF) (k : ℕ) (c : CoreV Φ) (_i : Fin (qbfNumWires Φ c + 1)) : List (ReachQBF.PadV k) :=
  if qbfIsChoiceOut Φ c then padList k 1 else padList k 2

/-- Piece body (before neighbor mapping) for module vertex `u` at piece index `i : ℕ`. -/
def modMidNat (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    QBFV Φ k → QBFV Φ k → (ModV M → QBFV Φ k) → ModV M → ℕ → List (QBFV Φ k)
  | .noop, _, _, _, _, _ => []
  | .fail, _, _, _, _, _ => []
  | .port _ _ _, _, _, _, _, _ => []
  | .seq2 m0 m1, _, _, lift, u, i =>
      let L (s : SeqV) := lift (.inl s)
      let o0 := lift (.inr (.inl (ModV.out m0)))
      let e1 := lift (.inr (.inr (ModV.ent m1)))
      match u with
      | .inl .p1 =>
          match i with
          | 0 => [o0] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1
          | 1 => [L .m1] ++ padBlock Φ k 1 ++ [e1] ++ padBlock Φ k 2
          | _ => []
      | .inl _ => []
      | .inr (.inl z) => modMidNat Φ k m0 (L .p0) (L .p1) (fun w => lift (.inr (.inl w))) z i
      | .inr (.inr z) => modMidNat Φ k m1 (L .p1) (L .p2) (fun w => lift (.inr (.inr w))) z i
  | .choice m0 m1, _, ret, lift, u, i =>
      let L (c : ChoiceV) := lift (.inl c)
      let e0 := lift (.inr (.inl (ModV.ent m0)))
      let o0 := lift (.inr (.inl (ModV.out m0)))
      let e1 := lift (.inr (.inr (ModV.ent m1)))
      let o1 := lift (.inr (.inr (ModV.out m1)))
      match u with
      | .inl .inp =>
          match i with
          | 0 => [L .ent] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1
          | 1 => [e0, e1] ++ padBlock Φ k 1
          | _ => []
      | .inl .out =>
          match i with
          | 0 => [o0, o1] ++ padBlock Φ k 0
          | 1 => [L .m] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2
          | _ => []
      | .inl _ => []
      | .inr (.inl z) => modMidNat Φ k m0 (L .inp) (L .out) (fun w => lift (.inr (.inl w))) z i
      | .inr (.inr z) => modMidNat Φ k m1 (L .inp) (L .out) (fun w => lift (.inr (.inr w))) z i
  | .forallVar _ _ _ body, _, _, lift, u, i =>
      let L (f : ForallV) := lift (.inl f)
      let P (j : Fin 4) (pv : PortV) := lift (.inr (.inr (j, pv)))
      let bo := lift (.inr (.inl (ModV.out body)))
      match u with
      | .inl .be =>
          match i with
          | 0 => [bo] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1
          | 1 => [L .mb0] ++ padBlock Φ k 1
          | 2 => [L .mb1] ++ padBlock Φ k 1
          | 3 => [P 0 .ent, P 1 .ent] ++ padBlock Φ k 1
          | _ => []
      | .inl (.p ⟨1, _⟩) =>
          match i with
          | 0 => [L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1
          | 1 => [L (.m 1)] ++ padBlock Φ k 1 ++ [P 2 .ent] ++ padBlock Φ k 2
          | _ => []
      | .inl (.p ⟨2, _⟩) =>
          match i with
          | 0 => [P 2 .out] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1
          | 1 => [L (.m 2)] ++ padBlock Φ k 1 ++ [L .de] ++ padBlock Φ k 2
          | _ => []
      | .inl (.p ⟨3, _⟩) =>
          match i with
          | 0 => [L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1
          | 1 => [L (.m 3)] ++ padBlock Φ k 1 ++ [P 3 .ent] ++ padBlock Φ k 2
          | _ => []
      | .inl _ => []
      | .inr (.inl z) => modMidNat Φ k body (L .di) (L .be) (fun w => lift (.inr (.inl w))) z i
      | .inr (.inr _) => []

/-- Piece body for bit vertex `b` at piece index `i : ℕ` (non-empty only when `b.2.val = 0`). -/
def bitMidNat (Φ : QBF) (k : ℕ) (b : BitV Φ) (i : ℕ) : List (QBFV Φ k) :=
  let v := b.1
  let L := bitLen Φ v
  have hL : 6 ≤ L := by simp [L, bitLen]
  let B (idx : ℕ) (hi : idx < L) : QBFV Φ k := .inl (.bit ⟨v, ⟨idx, hi⟩⟩)
  if b.2.val = 0 then
    match i with
    | 0 => portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++ [B (L - 1) (by omega)] ++ padBlock Φ k 1
    | 1 => [B 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 1
    | _ => []
  else []

/-- Piece body for any QBF core vertex `c` at piece index `i : ℕ`. -/
def qbfMidNat (Φ : QBF) (k : ℕ) : CoreV Φ → ℕ → List (QBFV Φ k)
  | .root _, _ => []
  | .mod u, i => modMidNat Φ k (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
      (fun w => .inl (.mod w)) u i
  | .bit b, i => bitMidNat Φ k b i

/-- Piece body typed over `Fin (qbfNumWires Φ c + 1)`. -/
def qbfMid (Φ : QBF) (k : ℕ) (c : CoreV Φ) (i : Fin (qbfNumWires Φ c + 1)) : List (QBFV Φ k) :=
  qbfMidNat Φ k c i.val

/-- Piece index of neighbor `d` inside `c`'s chain (finds the unique piece containing `.inl d`). -/
def qbfPieceOf (Φ : QBF) (k : ℕ) (c d : CoreV Φ) : ℕ :=
  match (List.finRange (qbfNumWires Φ c + 1)).find?
      (fun i => (qbfMid Φ k c i).any (fun x => decide (x = (Sum.inl d : QBFV Φ k)))) with
  | some i => i.val
  | none => 0

theorem qbfPieceOf_le (Φ : QBF) (k : ℕ) (c d : CoreV Φ) :
    qbfPieceOf Φ k c d ≤ qbfNumWires Φ c := by
  dsimp [qbfPieceOf]
  cases h : (List.finRange (qbfNumWires Φ c + 1)).find?
      (fun i => (qbfMid Φ k c i).any (fun x => decide (x = (Sum.inl d : QBFV Φ k)))) with
  | none => exact Nat.zero_le _
  | some i => exact Nat.lt_succ_iff.mp i.isLt

theorem qbfPieceOf_eq_of_mem {Φ : QBF} {k : ℕ} {c d : CoreV Φ}
    {i : Fin (qbfNumWires Φ c + 1)}
    (hmem : (Sum.inl d : QBFV Φ k) ∈ qbfMid Φ k c i)
    (huniq : ∀ j : Fin (qbfNumWires Φ c + 1), j ≠ i → (Sum.inl d : QBFV Φ k) ∉ qbfMid Φ k c j) :
    qbfPieceOf Φ k c d = i.val := by
  dsimp [qbfPieceOf]
  cases h : (List.finRange (qbfNumWires Φ c + 1)).find?
      (fun j => (qbfMid Φ k c j).any (fun x => decide (x = (Sum.inl d : QBFV Φ k)))) with
  | none =>
    have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
    exact False.elim (hnone (List.any_eq_true.mpr ⟨.inl d, hmem, by simp⟩))
  | some j =>
    have hj : (Sum.inl d : QBFV Φ k) ∈ qbfMid Φ k c j := by
      have hj_any := List.find?_some h
      rcases List.any_eq_true.mp hj_any with ⟨x, hx, hdec⟩
      rw [decide_eq_true_iff] at hdec; subst hdec; exact hx
    by_contra hne
    exact huniq j (fun heq => hne (congrArg Fin.val heq)) hj

/-- Full ordered list of all split core vertices for `SplitSpec.allCore`. -/
def qbfAllSplitCore (Φ : QBF) : List (SplitCore (qbfNumWires Φ)) :=
  (allCoreVerts Φ).flatMap fun c =>
    ((List.finRange (qbfNumWires Φ c + 1)).map fun i => ⟨c, .inl i⟩) ++
    ((List.finRange (qbfNumWires Φ c)).map fun i => ⟨c, .inr i⟩)

theorem qbfAllSplitCore_nodup (Φ : QBF) : (qbfAllSplitCore Φ).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨
      (List.nodup_finRange _).map (fun _ _ h => Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)),
      (List.nodup_finRange _).map (fun _ _ h => Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)),
      ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
    cases eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
  · refine (allCoreVerts_nodup Φ).imp ?_
    intro c1 c2 hne x hx1 hx2
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hx1 hx2
    rcases hx1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hx2 with ⟨j, h⟩ | ⟨j, h⟩ <;>
      exact hne (Sigma.mk.inj_iff.mp h).1.symm

theorem mem_qbfAllSplitCore (Φ : QBF) (u : SplitCore (qbfNumWires Φ)) :
    u ∈ qbfAllSplitCore Φ := by
  rcases u with ⟨c, i | i⟩
  · exact List.mem_flatMap.mpr ⟨c, mem_allCoreVerts Φ c,
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩
  · exact List.mem_flatMap.mpr ⟨c, mem_allCoreVerts Φ c,
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

/-- Cardinality bound on `SplitCore (qbfNumWires Φ)`: at most `7 * 104 * Φ.size`. -/
theorem card_QBFSplitCore_le (Φ : QBF) :
    Fintype.card (SplitCore (qbfNumWires Φ)) ≤ 728 * Φ.size := by
  have hcore : Fintype.card (CoreV Φ) ≤ 104 * Φ.size := by
    have h0 := card_QBFV_le Φ 0
    have hsum : Fintype.card (QBFV Φ 0) =
        Fintype.card (CoreV Φ) + Fintype.card (ReachQBF.PadV 0) := Fintype.card_sum
    have hpad0 : Fintype.card (ReachQBF.PadV 0) = 0 := by simp [ReachQBF.PadV]
    omega
  have hcard : Fintype.card (SplitCore (qbfNumWires Φ)) ≤ 7 * Fintype.card (CoreV Φ) := by
    dsimp only [SplitCore]
    rw [Fintype.card_sigma]
    calc ∑ c : CoreV Φ, Fintype.card (Fin (qbfNumWires Φ c + 1) ⊕ Fin (qbfNumWires Φ c))
        = ∑ c : CoreV Φ, (2 * qbfNumWires Φ c + 1) := by
            congr 1; ext c; simp [Fintype.card_sum]; omega
      _ ≤ ∑ _c : CoreV Φ, 7 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have := qbfNumWires_le_three Φ c; omega
      _ = 7 * Fintype.card (CoreV Φ) := by
            simp [Finset.sum_const, Nat.mul_comm]
  omega

end Definitions

section SplitShapes

private theorem rankOfList_ge_one {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    1 ≤ rankOfList l x := by
  dsimp [rankOfList]; split_ifs <;> omega

private theorem rankOfList_append_left {α : Type*} [DecidableEq α] {l1 l2 : List α} {x : α}
    (hx : x ∈ l1) : rankOfList (l1 ++ l2) x = rankOfList l1 x := by
  dsimp [rankOfList]
  rw [if_pos (List.mem_append_left _ hx), if_pos hx, List.idxOf_append_of_mem hx]

private theorem rankOfList_append_right {α : Type*} [DecidableEq α] {l1 l2 : List α} {x : α}
    (hx : x ∉ l1) : rankOfList (l1 ++ l2) x = l1.length + rankOfList l2 x := by
  dsimp [rankOfList]
  by_cases h2 : x ∈ l2
  · rw [if_pos (List.mem_append_right _ h2), if_pos h2, List.idxOf_append_of_notMem hx]; omega
  · have hnot : x ∉ l1 ++ l2 := fun h => by
      rcases List.mem_append.mp h with h1 | h2'
      · exact hx h1
      · exact h2 h2'
    rw [if_neg hnot, if_neg h2, List.length_append]; omega

private theorem rankOfList_le_length {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) : rankOfList l x ≤ l.length := by
  dsimp [rankOfList]
  rw [if_pos hx]
  have := List.idxOf_lt_length_of_mem hx
  omega

private theorem rankOfList_self_eq {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∉ l) : rankOfList l x = l.length + 1 := by
  dsimp [rankOfList]
  rw [if_neg hx]

private theorem mem_padBlock_eq_inr {Φ : QBF} {k : ℕ} {b : Fin 4} {p : ReachQBF.PadV k} :
    (Sum.inr p : QBFV Φ k) ∈ padBlock Φ k b ↔ p.1 = b := by
  rw [← padList_map_inr Φ k b, List.mem_map]
  constructor
  · rintro ⟨q, hq, h⟩; cases h; exact mem_padList.mp hq
  · intro h; exact ⟨p, mem_padList.mpr h, rfl⟩

/-- Per-vertex static correctness bundle for any split vertex `c` (`0 < qbfNumWires Φ c`). -/
structure SplitVertexOk (Φ : QBF) (k : ℕ) (c : CoreV Φ) : Prop where
  mid_nodup : ∀ i : Fin (qbfNumWires Φ c + 1), (qbfMid Φ k c i).Nodup
  mid_tail_pads : ∀ i : Fin (qbfNumWires Φ c + 1),
    ∃ (pre : List (QBFV Φ k)) (suf : List (ReachQBF.PadV k)),
      qbfMid Φ k c i = pre ++ suf.map Sum.inr ∧ k - 1 ≤ suf.length
  mid_disj_pad0 : ∀ (i : Fin (qbfNumWires Φ c + 1)) (p : ReachQBF.PadV k),
    0 < i.val → p ∈ padList k 0 → (Sum.inr p : QBFV Φ k) ∉ qbfMid Φ k c i
  mid_disj_tailPad : ∀ (i : Fin (qbfNumWires Φ c + 1)) (p : ReachQBF.PadV k),
    i.val < qbfNumWires Φ c → p ∈ qbfTailPad Φ k c i → (Sum.inr p : QBFV Φ k) ∉ qbfMid Φ k c i
  pad0_disj_tailPad : ∀ (i : Fin (qbfNumWires Φ c + 1)) (p : ReachQBF.PadV k),
    0 < i.val → i.val < qbfNumWires Φ c → p ∈ padList k 0 → p ∉ qbfTailPad Φ k c i
  mem_mid_inl_iff : ∀ (i : Fin (qbfNumWires Φ c + 1)) (d : CoreV Φ),
    (Sum.inl d : QBFV Φ k) ∈ qbfMid Φ k c i ↔
      (Sum.inl d : QBFV Φ k) ∈ qbfPref Φ k (.inl c) ∧ qbfPieceOf Φ k c d = i.val
  mid_same_piece_rank_iff : ∀ (i : Fin (qbfNumWires Φ c + 1)) (d1 d2 : CoreV Φ),
    (Sum.inl d1 : QBFV Φ k) ∈ qbfMid Φ k c i → (Sum.inl d2 : QBFV Φ k) ∈ qbfMid Φ k c i →
    (rankOfList (qbfMid Φ k c i) (.inl d1) + k ≤ rankOfList (qbfMid Φ k c i) (.inl d2) ↔
      rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2))
  pieceOf_mono : ∀ d1 d2 : CoreV Φ,
    (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) → (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
    qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
    rankOfList (qbfPref Φ k (.inl c)) (.inl d1) < rankOfList (qbfPref Φ k (.inl c)) (.inl d2)
  orig_self_gap : ∀ d : CoreV Φ, (Sum.inl d : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
    rankOfList (qbfPref Φ k (.inl c)) (.inl d) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl c)
  piece_len_le : ∀ i : Fin (qbfNumWires Φ c + 1),
    (if 0 < i.val then k else 0) + (qbfMid Φ k c i).length +
      (if i.val < qbfNumWires Φ c then k else 0) ≤ 3 * k

/-- Helper: extract `Fin 2` index equality. -/
private theorem fin_val_lt2 (i : Fin 2) : i.val = 0 ∨ i.val = 1 := by omega

/-- Shape 1: 4-tier 2+2 split (`seq2.p1`, `forallVar.p1`, `forallVar.p2`, `forallVar.p3`). -/
private theorem splitVertexOk_tier4_22 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {c a b x d : CoreV Φ}
    (hr : qbfNumWires Φ c = 1) (hco : qbfIsChoiceOut Φ c = false)
    (hpref : qbfPref Φ k (.inl c) =
      [.inl a] ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1 ++
      [.inl x] ++ padBlock Φ k 2 ++ [.inl d] ++ padBlock Φ k 3)
    (hm0 : qbfMidNat Φ k c 0 = [.inl a] ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1)
    (hm1 : qbfMidNat Φ k c 1 = [.inl x] ++ padBlock Φ k 1 ++ [.inl d] ++ padBlock Φ k 2) :
    SplitVertexOk Φ k c ∧
      (∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
        rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2)) := by
  have hnd := qbfPref_nodup Φ hk (.inl c)
  have hirr := qbfPref_irrefl Φ hk (.inl c)
  rw [hpref] at hnd hirr
  have h0lt : 0 < qbfNumWires Φ c + 1 := by omega
  have h1lt : 1 < qbfNumWires Φ c + 1 := by omega
  have hnd_m0 : (qbfMidNat Φ k c 0).Nodup := by
    have hsp : qbfPref Φ k (.inl c) =
        qbfMidNat Φ k c 0 ++ ([.inl x] ++ padBlock Φ k 2 ++ [.inl d] ++ padBlock Φ k 3) := by
      rw [hpref, hm0]; simp [List.append_assoc]
    have hnd' := qbfPref_nodup Φ hk (.inl c); rw [hsp] at hnd'
    exact (List.nodup_append.mp hnd').1
  -- Extract pairwise distinctness of a, b, x, d from hnd
  have hab : a ≠ b := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.1.1.1.1.2.2 (.inl a) (by simp) (.inl a) (by simp) rfl
  have hax : a ≠ x := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.1.1.2.2 (.inl a) (by simp) (.inl a) (by simp) rfl
  have had : a ≠ d := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.2.2 (.inl a) (by simp) (.inl a) (by simp) rfl
  have hbx : b ≠ x := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.1.1.2.2 (.inl b) (by simp) (.inl b) (by simp) rfl
  have hbd : b ≠ d := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.2.2 (.inl b) (by simp) (.inl b) (by simp) rfl
  have hxd : x ≠ d := by
    intro h; subst h; simp only [List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    exact hnd.1.2.2 (.inl x) (by simp) (.inl x) (by simp) rfl
  -- Exact membership characterization for mid 0 and mid 1
  have hmem_m0 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 ↔ y = a ∨ y = b := by
    intro y; rw [hm0]; simp [inl_not_mem_padBlock]
  have hmem_m1 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 ↔ y = x ∨ y = d := by
    intro y; rw [hm1]; simp [inl_not_mem_padBlock]
  have hmem_pref : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl c) ↔
      y = a ∨ y = b ∨ y = x ∨ y = d := by
    intro y; rw [hpref]; simp [inl_not_mem_padBlock]
  -- Exact pieceOf values for a, b, x, d
  have hpiece : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      (y = a ∨ y = b → qbfPieceOf Φ k c y = 0) ∧ (y = x ∨ y = d → qbfPieceOf Φ k c y = 1) := by
    intro y _
    constructor
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨0, h0lt⟩) ?_ ?_
      · exact (hmem_m0 y).mpr hy
      · intro j hj hmj
        have hj1 : j.val = 1 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
        have h1 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 := by
          dsimp [qbfMid] at hmj; rwa [hj1] at hmj
        rcases hy with rfl | rfl <;> rcases (hmem_m1 _).mp h1 with h | h <;> first | exact hax h | exact had h | exact hbx h | exact hbd h
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨1, h1lt⟩) ?_ ?_
      · exact (hmem_m1 y).mpr hy
      · intro j hj hmj
        have hj0 : j.val = 0 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
        have h0 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 := by
          dsimp [qbfMid] at hmj; rwa [hj0] at hmj
        rcases hy with rfl | rfl <;> rcases (hmem_m0 _).mp h0 with h | h <;> first | exact hax h.symm | exact had h.symm | exact hbx h.symm | exact hbd h.symm
  -- Exact ranks in qbfPref (.inl c)
  have hr_a : rankOfList (qbfPref Φ k (.inl c)) (.inl a) = 1 := by
    rw [hpref]; simp [rankOfList]
  have hr_b : rankOfList (qbfPref Φ k (.inl c)) (.inl b) = k + 1 := by
    rw [hpref, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc]
    have h1 := rankOfList_append_right (l1 := [.inl a] ++ padBlock Φ k 0)
      (l2 := [.inl b] ++ (padBlock Φ k 1 ++ ([.inl x] ++ (padBlock Φ k 2 ++ ([.inl d] ++ padBlock Φ k 3)))))
      (x := .inl b) (by simp [hab.symm, inl_not_mem_padBlock])
    rw [List.append_assoc] at h1
    rw [h1]; simp [rankOfList, padBlock_length]; omega
  have hr_x : rankOfList (qbfPref Φ k (.inl c)) (.inl x) = 2 * k + 1 := by
    have heq : qbfPref Φ k (.inl c) =
        ([.inl a] ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1) ++
        ([.inl x] ++ padBlock Φ k 2 ++ [.inl d] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [hax.symm, hbx.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hr_d : rankOfList (qbfPref Φ k (.inl c)) (.inl d) = 3 * k + 1 := by
    have heq : qbfPref Φ k (.inl c) =
        ([.inl a] ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1 ++ [.inl x] ++ padBlock Φ k 2) ++
        ([.inl d] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [had.symm, hbd.symm, hxd.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  -- Exact ranks in mid 0 and mid 1
  have hm0_a : rankOfList (qbfMidNat Φ k c 0) (.inl a) = 1 := by
    rw [hm0]; simp [rankOfList]
  have hm0_b : rankOfList (qbfMidNat Φ k c 0) (.inl b) = k + 1 := by
    have heq : qbfMidNat Φ k c 0 = ([.inl a] ++ padBlock Φ k 0) ++ ([.inl b] ++ padBlock Φ k 1) := by
      rw [hm0]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [hab.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hm1_x : rankOfList (qbfMidNat Φ k c 1) (.inl x) = 1 := by
    rw [hm1]; simp [rankOfList]
  have hm1_d : rankOfList (qbfMidNat Φ k c 1) (.inl d) = k + 1 := by
    have heq : qbfMidNat Φ k c 1 = ([.inl x] ++ padBlock Φ k 1) ++ ([.inl d] ++ padBlock Φ k 2) := by
      rw [hm1]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [hxd.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  -- Cross-gap lemma (also proves pieceOf_mono)
  have hcross : ∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2) := by
    intro d1 d2 h1 h2 hlt
    rcases (hmem_pref d1).mp h1 with rfl | rfl | rfl | rfl <;>
    rcases (hmem_pref d2).mp h2 with rfl | rfl | rfl | rfl <;>
    simp only [
      (hpiece _ h1).1, (hpiece _ h1).2, (hpiece _ h2).1, (hpiece _ h2).2,
      hr_a, hr_b, hr_x, hr_d, true_or, or_true] at hlt ⊢ <;> omega
  refine ⟨?_, hcross⟩
  refine {
    mid_nodup := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi with h0 | h1
      · change (qbfMidNat Φ k c i.val).Nodup; rw [h0]; exact hnd_m0
      · change (qbfMidNat Φ k c i.val).Nodup; rw [h1, hm1]
        have h12 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
        have hnd1 : ([.inl x] ++ padBlock Φ k 1 : List (QBFV Φ k)).Nodup :=
          List.nodup_append.mpr ⟨List.nodup_singleton _, padBlock_nodup Φ k 1,
            fun _ h1 _ h2 e => by simp at h1; subst h1; subst e; exact inl_not_mem_padBlock x h2⟩
        have hnd2 : ([.inl d] ++ padBlock Φ k 2 : List (QBFV Φ k)).Nodup :=
          List.nodup_append.mpr ⟨List.nodup_singleton _, padBlock_nodup Φ k 2,
            fun _ h1 _ h2 e => by simp at h1; subst h1; subst e; exact inl_not_mem_padBlock d h2⟩
        rw [List.append_assoc]
        refine List.nodup_append.mpr ⟨hnd1, hnd2, fun u hu v hv e => ?_⟩
        subst e; simp only [List.mem_append, List.mem_singleton] at hu hv
        rcases hu with rfl | hu <;> rcases hv with hv | hv
        · exact hxd (Sum.inl.inj hv)
        · exact inl_not_mem_padBlock x hv
        · subst hv; exact inl_not_mem_padBlock d hu
        · exact padBlock_disjoint h12 hu hv
    mid_tail_pads := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi with h0 | h1
      · exact ⟨[.inl a] ++ padBlock Φ k 0 ++ [.inl b], padList k 1,
          by change qbfMidNat Φ k c i.val = _; rw [h0, hm0, padList_map_inr], by rw [padList_length]⟩
      · exact ⟨[.inl x] ++ padBlock Φ k 1 ++ [.inl d], padList k 2,
          by change qbfMidNat Φ k c i.val = _; rw [h1, hm1, padList_map_inr], by rw [padList_length]⟩
    mid_disj_pad0 := fun i p hpos hp => by
      have hi1 : i.val = 1 := by have := i.isLt; omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi1, hm1]
      have hp0 : p.1 = 0 := mem_padList.mp hp
      simp [mem_padBlock_eq_inr, hp0]
    mid_disj_tailPad := fun i p hlt hp => by
      have hi0 : i.val = 0 := by omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi0, hm0]
      dsimp [qbfTailPad] at hp; rw [hco] at hp; dsimp at hp
      have hp2 : p.1 = 2 := mem_padList.mp hp
      simp [mem_padBlock_eq_inr, hp2]
    pad0_disj_tailPad := fun i _ hpos hlt _ => by omega
    mem_mid_inl_iff := fun i y => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c i.val ↔ _
      rcases hi with h0 | h1
      · rw [h0, hmem_m0]
        constructor
        · intro hy
          have hmy := (hmem_pref y).mpr (by rcases hy with rfl | rfl <;> simp)
          exact ⟨hmy, (hpiece y hmy).1 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · have := (hpiece y hmy).2 (Or.inl rfl); omega
          · have := (hpiece y hmy).2 (Or.inr rfl); omega
      · rw [h1, hmem_m1]
        constructor
        · intro hy
          have hmy := (hmem_pref y).mpr (by rcases hy with rfl | rfl <;> simp)
          exact ⟨hmy, (hpiece y hmy).2 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl
          · have := (hpiece y hmy).1 (Or.inl rfl); omega
          · have := (hpiece y hmy).1 (Or.inr rfl); omega
          · exact Or.inl rfl
          · exact Or.inr rfl
    mid_same_piece_rank_iff := fun i d1 d2 hd1 hd2 => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change rankOfList (qbfMidNat Φ k c i.val) (.inl d1) + k ≤
          rankOfList (qbfMidNat Φ k c i.val) (.inl d2) ↔ _
      change (Sum.inl d1 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd1
      change (Sum.inl d2 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd2
      rcases hi with h0 | h1
      · rw [h0] at hd1 hd2 ⊢
        rcases (hmem_m0 d1).mp hd1 with rfl | rfl <;>
        rcases (hmem_m0 d2).mp hd2 with rfl | rfl <;>
        simp only [hm0_a, hm0_b, hr_a, hr_b]
      · rw [h1] at hd1 hd2 ⊢
        rcases (hmem_m1 d1).mp hd1 with rfl | rfl <;>
        rcases (hmem_m1 d2).mp hd2 with rfl | rfl <;>
        simp only [hm1_x, hm1_d, hr_x, hr_d] <;> omega
    pieceOf_mono := fun d1 d2 h1 h2 hlt => by
      have := hcross d1 d2 h1 h2 hlt; omega
    orig_self_gap := fun y hy => by
      have hself : rankOfList (qbfPref Φ k (.inl c)) (.inl c) = 4 * k + 1 := by
        rw [rankOfList_self_eq (qbfPref_irrefl Φ hk (.inl c)), hpref]
        simp [padBlock_length]; omega
      rw [hself]
      rcases (hmem_pref y).mp hy with rfl | rfl | rfl | rfl <;>
        simp only [hr_a, hr_b, hr_x, hr_d] <;> omega
    piece_len_le := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (if 0 < i.val then k else 0) + (qbfMidNat Φ k c i.val).length +
          (if i.val < qbfNumWires Φ c then k else 0) ≤ 3 * k
      rcases hi with h0 | h1
      · rw [h0, hr, hm0]; simp [padBlock_length]; omega
      · rw [h1, hr, hm1]; simp [padBlock_length]; omega
  }

/-- Shape 2: 3-tier 2+1 split (`choice.inp`, `bit.0`). -/
private theorem splitVertexOk_tier3_21 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {c : CoreV Φ}
    {A C : List (QBFV Φ k)} {b : CoreV Φ}
    (hr : qbfNumWires Φ c = 1) (hco : qbfIsChoiceOut Φ c = false)
    (hA_len : A.length ≤ 1) (hC_len : C.length ≤ 2)
    (hA_inl : ∀ z ∈ A, ∃ w : CoreV Φ, z = .inl w)
    (hC_inl : ∀ z ∈ C, ∃ w : CoreV Φ, z = .inl w)
    (hpref : qbfPref Φ k (.inl c) =
      A ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1 ++ C ++ padBlock Φ k 2)
    (hm0 : qbfMidNat Φ k c 0 = A ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1)
    (hm1 : qbfMidNat Φ k c 1 = C ++ padBlock Φ k 1) :
    SplitVertexOk Φ k c ∧
      (∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
        rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2)) := by
  have hnd := qbfPref_nodup Φ hk (.inl c)
  rw [hpref] at hnd
  have hpref_split : qbfPref Φ k (.inl c) =
      qbfMidNat Φ k c 0 ++ (C ++ padBlock Φ k 2) := by
    rw [hpref, hm0]; simp [List.append_assoc]
  have hnd_split : (qbfMidNat Φ k c 0 ++ (C ++ padBlock Φ k 2)).Nodup := by
    rw [← hpref_split]; exact qbfPref_nodup Φ hk (.inl c)
  have hnd_m0 : (qbfMidNat Φ k c 0).Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_C : C.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_split).2.1).1
  have hdisj_m0_C : ∀ x ∈ qbfMidNat Φ k c 0, x ∉ C := fun x hx hC =>
    (List.nodup_append.mp hnd_split).2.2 x hx x (List.mem_append_left _ hC) rfl
  have hmem_m1_inl : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 ↔ .inl y ∈ C := by
    intro y; rw [hm1]; simp [inl_not_mem_padBlock]
  have hmem_pref_inl : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl c) ↔
      (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 ∨ .inl y ∈ C := by
    intro y; rw [hpref_split]; simp [inl_not_mem_padBlock]
  have h0lt : 0 < qbfNumWires Φ c + 1 := by omega
  have h1lt : 1 < qbfNumWires Φ c + 1 := by omega
  have hpiece : ∀ y : CoreV Φ,
      ((Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 → qbfPieceOf Φ k c y = 0) ∧
      ((Sum.inl y : QBFV Φ k) ∈ C → qbfPieceOf Φ k c y = 1) := by
    intro y
    constructor
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨0, h0lt⟩) hy ?_
      intro j hj hmj
      have hj1 : j.val = 1 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      have h1 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 := by dsimp [qbfMid] at hmj; rwa [hj1] at hmj
      exact hdisj_m0_C (.inl y) hy ((hmem_m1_inl y).mp h1)
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨1, h1lt⟩) ((hmem_m1_inl y).mpr hy) ?_
      intro j hj hmj
      have hj0 : j.val = 0 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      have h0 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 := by dsimp [qbfMid] at hmj; rwa [hj0] at hmj
      exact hdisj_m0_C (.inl y) h0 hy
  -- Rank bounds for mid 0 vs C inside qbfPref
  have hr_m0_le : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl y) ≤ A.length + k := by
    intro y hy
    rw [hpref_split, rankOfList_append_left hy]
    have hsub : (Sum.inl y : QBFV Φ k) ∈ A ++ padBlock Φ k 0 ++ [.inl b] := by
      rw [hm0] at hy
      exact (List.mem_append.mp hy).resolve_right (inl_not_mem_padBlock y)
    rw [hm0, rankOfList_append_left hsub]
    have := rankOfList_le_length hsub
    simp only [List.length_append, List.length_singleton, padBlock_length] at this
    omega
  have hr_C_ge : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ C →
      A.length + 2 * k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl y) ∧
      rankOfList (qbfPref Φ k (.inl c)) (.inl y) ≤ A.length + 2 * k + C.length - 1 := by
    intro y hy
    have hnot : (Sum.inl y : QBFV Φ k) ∉ qbfMidNat Φ k c 0 := fun h => hdisj_m0_C _ h hy
    rw [hpref_split, rankOfList_append_right hnot, rankOfList_append_left hy]
    have hge1 := rankOfList_ge_one C (.inl y)
    have hle := rankOfList_le_length hy
    have hm0_len : (qbfMidNat Φ k c 0).length = A.length + 2 * k - 1 := by
      rw [hm0]; simp [padBlock_length]; omega
    rw [hm0_len]; omega
  have hcross : ∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2) := by
    intro d1 d2 h1 h2 hlt
    rcases (hmem_pref_inl d1).mp h1 with h10 | h11 <;>
    rcases (hmem_pref_inl d2).mp h2 with h20 | h21
    · rw [(hpiece d1).1 h10, (hpiece d2).1 h20] at hlt; omega
    · have := hr_m0_le d1 h10; have := (hr_C_ge d2 h21).1; omega
    · rw [(hpiece d1).2 h11, (hpiece d2).1 h20] at hlt; omega
    · rw [(hpiece d1).2 h11, (hpiece d2).2 h21] at hlt; omega
  refine ⟨?_, hcross⟩
  refine {
    mid_nodup := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (qbfMidNat Φ k c i.val).Nodup
      rcases hi with h0 | h1
      · rw [h0]; exact hnd_m0
      · rw [h1, hm1]
        refine List.nodup_append.mpr ⟨hnd_C, padBlock_nodup Φ k 1, fun u hu v hv e => ?_⟩
        subst e; rcases hC_inl u hu with ⟨w, rfl⟩; exact inl_not_mem_padBlock w hv
    mid_tail_pads := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi with h0 | h1
      · exact ⟨A ++ padBlock Φ k 0 ++ [.inl b], padList k 1,
          by change qbfMidNat Φ k c i.val = _; rw [h0, hm0, padList_map_inr], by rw [padList_length]⟩
      · exact ⟨C, padList k 1,
          by change qbfMidNat Φ k c i.val = _; rw [h1, hm1, padList_map_inr], by rw [padList_length]⟩
    mid_disj_pad0 := fun i p hpos hp => by
      have hi1 : i.val = 1 := by have := i.isLt; omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi1, hm1]; intro hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hC | hP1
      · rcases hC_inl _ hC with ⟨_, h⟩; cases h
      · have hp0 : p.1 = 0 := mem_padList.mp hp
        have hp1 : p.1 = 1 := mem_padBlock_eq_inr.mp hP1
        omega
    mid_disj_tailPad := fun i p hlt hp => by
      have hi0 : i.val = 0 := by omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi0, hm0]
      dsimp [qbfTailPad] at hp; rw [hco] at hp; dsimp at hp
      have hp2 : p.1 = 2 := mem_padList.mp hp
      intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (((hA | hP0) | hb) | hP1)
      · rcases hA_inl _ hA with ⟨_, h⟩; cases h
      · have := mem_padBlock_eq_inr.mp hP0; omega
      · cases hb
      · have := mem_padBlock_eq_inr.mp hP1; omega
    pad0_disj_tailPad := fun i _ hpos hlt _ => by omega
    mem_mid_inl_iff := fun i y => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c i.val ↔ _
      rcases hi with h0 | h1
      · rw [h0]
        constructor
        · intro hy; exact ⟨(hmem_pref_inl y).mpr (Or.inl hy), (hpiece y).1 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref_inl y).mp hmy with hy | hy
          · exact hy
          · have := (hpiece y).2 hy; omega
      · rw [h1, hmem_m1_inl]
        constructor
        · intro hy; exact ⟨(hmem_pref_inl y).mpr (Or.inr hy), (hpiece y).2 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref_inl y).mp hmy with hy | hy
          · have := (hpiece y).1 hy; omega
          · exact hy
    mid_same_piece_rank_iff := fun i d1 d2 hd1 hd2 => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change rankOfList (qbfMidNat Φ k c i.val) (.inl d1) + k ≤
          rankOfList (qbfMidNat Φ k c i.val) (.inl d2) ↔ _
      change (Sum.inl d1 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd1
      change (Sum.inl d2 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd2
      rcases hi with h0 | h1
      · rw [h0] at hd1 hd2 ⊢
        rw [hpref_split, rankOfList_append_left hd1, rankOfList_append_left hd2]
      · rw [h1] at hd1 hd2 ⊢
        have hc1 := (hmem_m1_inl d1).mp hd1
        have hc2 := (hmem_m1_inl d2).mp hd2
        rw [hm1, rankOfList_append_left hc1, rankOfList_append_left hc2]
        have h1_ge := rankOfList_ge_one C (.inl d1)
        have h2_le := rankOfList_le_length hc2
        have hpref1 := (hr_C_ge d1 hc1).1
        have hpref2 := (hr_C_ge d2 hc2).2
        constructor <;> intro _ <;> omega
    pieceOf_mono := fun d1 d2 h1 h2 hlt => by
      have := hcross d1 d2 h1 h2 hlt; omega
    orig_self_gap := fun y hy => by
      have hself : rankOfList (qbfPref Φ k (.inl c)) (.inl c) =
          A.length + C.length + 3 * k - 1 := by
        rw [rankOfList_self_eq (qbfPref_irrefl Φ hk (.inl c)), hpref]
        simp [padBlock_length]; omega
      rw [hself]
      rcases (hmem_pref_inl y).mp hy with h0 | h1
      · have := hr_m0_le y h0; omega
      · have := (hr_C_ge y h1).2; omega
    piece_len_le := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (if 0 < i.val then k else 0) + (qbfMidNat Φ k c i.val).length +
          (if i.val < qbfNumWires Φ c then k else 0) ≤ 3 * k
      rcases hi with h0 | h1
      · rw [h0, hr, hm0]; simp [padBlock_length]; omega
      · rw [h1, hr, hm1]; simp [padBlock_length]; omega
  }

/-- Shape 3: 3-tier 1+2 split (`choice.out`). -/
private theorem splitVertexOk_tier3_12 {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {c a1 a2 b d : CoreV Φ}
    (hr : qbfNumWires Φ c = 1) (hco : qbfIsChoiceOut Φ c = true)
    (hpref : qbfPref Φ k (.inl c) =
      [.inl a1, .inl a2] ++ padBlock Φ k 0 ++ [.inl b] ++ padBlock Φ k 1 ++ [.inl d] ++ padBlock Φ k 2)
    (hm0 : qbfMidNat Φ k c 0 = [.inl a1, .inl a2] ++ padBlock Φ k 0)
    (hm1 : qbfMidNat Φ k c 1 = [.inl b] ++ padBlock Φ k 1 ++ [.inl d] ++ padBlock Φ k 2) :
    SplitVertexOk Φ k c ∧
      (∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
        rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2)) := by
  have hpref_split : qbfPref Φ k (.inl c) = qbfMidNat Φ k c 0 ++ qbfMidNat Φ k c 1 := by
    rw [hpref, hm0, hm1]; simp [List.append_assoc]
  have hnd_split : (qbfMidNat Φ k c 0 ++ qbfMidNat Φ k c 1).Nodup := by
    rw [← hpref_split]; exact qbfPref_nodup Φ hk (.inl c)
  have hnd_m0 : (qbfMidNat Φ k c 0).Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_m1 : (qbfMidNat Φ k c 1).Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ x ∈ qbfMidNat Φ k c 0, x ∉ qbfMidNat Φ k c 1 :=
    fun x hx hy => (List.nodup_append.mp hnd_split).2.2 x hx x hy rfl
  have hmem_m0 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 ↔ y = a1 ∨ y = a2 := by
    intro y; rw [hm0]; simp [inl_not_mem_padBlock]
  have hmem_m1 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 ↔ y = b ∨ y = d := by
    intro y; rw [hm1]; simp [inl_not_mem_padBlock]
  have hmem_pref : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl c) ↔
      (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 ∨ (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 := by
    intro y; rw [hpref_split, List.mem_append]
  have h0lt : 0 < qbfNumWires Φ c + 1 := by omega
  have h1lt : 1 < qbfNumWires Φ c + 1 := by omega
  have hpiece : ∀ y : CoreV Φ,
      ((Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 → qbfPieceOf Φ k c y = 0) ∧
      ((Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 → qbfPieceOf Φ k c y = 1) := by
    intro y
    constructor
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨0, h0lt⟩) hy ?_
      intro j hj hmj
      have hj1 : j.val = 1 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      have h1 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 := by dsimp [qbfMid] at hmj; rwa [hj1] at hmj
      exact hdisj _ hy h1
    · intro hy
      refine qbfPieceOf_eq_of_mem (i := ⟨1, h1lt⟩) hy ?_
      intro j hj hmj
      have hj0 : j.val = 0 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      have h0 : (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 := by dsimp [qbfMid] at hmj; rwa [hj0] at hmj
      exact hdisj _ h0 hy
  have hm0_len : (qbfMidNat Φ k c 0).length = k + 1 := by
    rw [hm0]; simp [padBlock_length]; omega
  have hr_m0_le : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl y) ≤ 2 := by
    intro y hy
    rw [hpref_split, rankOfList_append_left hy, hm0]
    have hsub : (Sum.inl y : QBFV Φ k) ∈ ([.inl a1, .inl a2] : List (QBFV Φ k)) := by
      rcases (hmem_m0 y).mp hy with rfl | rfl <;> simp
    rw [rankOfList_append_left hsub]
    have := rankOfList_le_length hsub; simpa using this
  have hr_m1_eq : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl y) = k + 1 + rankOfList (qbfMidNat Φ k c 1) (.inl y) := by
    intro y hy
    rw [hpref_split, rankOfList_append_right (fun h => hdisj _ h hy), hm0_len]
  have hcross : ∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
      qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
      rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2) := by
    intro d1 d2 h1 h2 hlt
    rcases (hmem_pref d1).mp h1 with h10 | h11 <;>
    rcases (hmem_pref d2).mp h2 with h20 | h21
    · rw [(hpiece d1).1 h10, (hpiece d2).1 h20] at hlt; omega
    · have := hr_m0_le d1 h10
      rw [hr_m1_eq d2 h21]
      have := rankOfList_ge_one (qbfMidNat Φ k c 1) (.inl d2)
      omega
    · rw [(hpiece d1).2 h11, (hpiece d2).1 h20] at hlt; omega
    · rw [(hpiece d1).2 h11, (hpiece d2).2 h21] at hlt; omega
  refine ⟨?_, hcross⟩
  refine {
    mid_nodup := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (qbfMidNat Φ k c i.val).Nodup
      rcases hi with h0 | h1
      · rw [h0]; exact hnd_m0
      · rw [h1]; exact hnd_m1
    mid_tail_pads := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi with h0 | h1
      · exact ⟨[.inl a1, .inl a2], padList k 0,
          by change qbfMidNat Φ k c i.val = _; rw [h0, hm0, padList_map_inr], by rw [padList_length]⟩
      · exact ⟨[.inl b] ++ padBlock Φ k 1 ++ [.inl d], padList k 2,
          by change qbfMidNat Φ k c i.val = _; rw [h1, hm1, padList_map_inr], by rw [padList_length]⟩
    mid_disj_pad0 := fun i p hpos hp => by
      have hi1 : i.val = 1 := by have := i.isLt; omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi1, hm1]
      have hp0 : p.1 = 0 := mem_padList.mp hp
      simp [mem_padBlock_eq_inr, hp0]
    mid_disj_tailPad := fun i p hlt hp => by
      have hi0 : i.val = 0 := by omega
      change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
      rw [hi0, hm0]
      dsimp [qbfTailPad] at hp; rw [hco] at hp; dsimp at hp
      have hp1 : p.1 = 1 := mem_padList.mp hp
      simp [mem_padBlock_eq_inr, hp1]
    pad0_disj_tailPad := fun i _ hpos hlt _ => by omega
    mem_mid_inl_iff := fun i y => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c i.val ↔ _
      rcases hi with h0 | h1
      · rw [h0]
        constructor
        · intro hy; exact ⟨(hmem_pref y).mpr (Or.inl hy), (hpiece y).1 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref y).mp hmy with hy | hy
          · exact hy
          · have := (hpiece y).2 hy; omega
      · rw [h1]
        constructor
        · intro hy; exact ⟨(hmem_pref y).mpr (Or.inr hy), (hpiece y).2 hy⟩
        · rintro ⟨hmy, hp⟩
          rcases (hmem_pref y).mp hmy with hy | hy
          · have := (hpiece y).1 hy; omega
          · exact hy
    mid_same_piece_rank_iff := fun i d1 d2 hd1 hd2 => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change rankOfList (qbfMidNat Φ k c i.val) (.inl d1) + k ≤
          rankOfList (qbfMidNat Φ k c i.val) (.inl d2) ↔ _
      change (Sum.inl d1 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd1
      change (Sum.inl d2 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd2
      rcases hi with h0 | h1
      · rw [h0] at hd1 hd2 ⊢
        rw [hpref_split, rankOfList_append_left hd1, rankOfList_append_left hd2]
      · rw [h1] at hd1 hd2 ⊢
        rw [hr_m1_eq d1 hd1, hr_m1_eq d2 hd2]; omega
    pieceOf_mono := fun d1 d2 h1 h2 hlt => by
      have := hcross d1 d2 h1 h2 hlt; omega
    orig_self_gap := fun y hy => by
      have hself : rankOfList (qbfPref Φ k (.inl c)) (.inl c) = 3 * k + 2 := by
        rw [rankOfList_self_eq (qbfPref_irrefl Φ hk (.inl c)), hpref]
        simp [padBlock_length]; omega
      rw [hself]
      rcases (hmem_pref y).mp hy with h0 | h1
      · have := hr_m0_le y h0; omega
      · rw [hr_m1_eq y h1]
        have hsub : (Sum.inl y : QBFV Φ k) ∈ ([.inl b] ++ padBlock Φ k 1 ++ [.inl d] : List (QBFV Φ k)) := by
          rw [hm1] at h1
          exact (List.mem_append.mp h1).resolve_right (inl_not_mem_padBlock y)
        rw [hm1, rankOfList_append_left hsub]
        have := rankOfList_le_length hsub
        simp only [List.length_append, List.length_singleton, padBlock_length] at this
        omega
    piece_len_le := fun i => by
      have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      change (if 0 < i.val then k else 0) + (qbfMidNat Φ k c i.val).length +
          (if i.val < qbfNumWires Φ c then k else 0) ≤ 3 * k
      rcases hi with h0 | h1
      · rw [h0, hr, hm0]; simp [padBlock_length]; omega
      · rw [h1, hr, hm1]; simp [padBlock_length]; omega
  }

/-- Shape 4: 4-piece split for `forallVar.be` (`numWires = 3`). -/
private theorem splitVertexOk_be {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    {c bo mbt mb0 mb1 p0 p1 : CoreV Φ}
    (hr : qbfNumWires Φ c = 3) (hco : qbfIsChoiceOut Φ c = false)
    (hpref : qbfPref Φ k (.inl c) =
      [.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++
      [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3)
    (hm0 : qbfMidNat Φ k c 0 = [.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1)
    (hm1 : qbfMidNat Φ k c 1 = [.inl mb0] ++ padBlock Φ k 1)
    (hm2 : qbfMidNat Φ k c 2 = [.inl mb1] ++ padBlock Φ k 1)
    (hm3 : qbfMidNat Φ k c 3 = [.inl p0, .inl p1] ++ padBlock Φ k 1) :
    SplitVertexOk Φ k c ∧
      (∀ d1 d2 : CoreV Φ, (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c) →
        qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2 →
        ¬ (d1 = mb0 ∧ d2 = mb1) →
        rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤ rankOfList (qbfPref Φ k (.inl c)) (.inl d2)) := by
  have hnd := qbfPref_nodup Φ hk (.inl c)
  rw [hpref] at hnd
  -- Extract pairwise distinctness of [bo, mbt, mb0, mb1, p0, p1] from hnd
  have h0lt : 0 < qbfNumWires Φ c + 1 := by omega
  have h1lt : 1 < qbfNumWires Φ c + 1 := by omega
  have h2lt : 2 < qbfNumWires Φ c + 1 := by omega
  have h3lt : 3 < qbfNumWires Φ c + 1 := by omega
  have hnd_m0 : (qbfMidNat Φ k c 0).Nodup := by
    have hsp : qbfPref Φ k (.inl c) =
        qbfMidNat Φ k c 0 ++ ([.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3) := by
      rw [hpref, hm0]; simp [List.append_assoc]
    have hnd' := qbfPref_nodup Φ hk (.inl c); rw [hsp] at hnd'
    exact (List.nodup_append.mp hnd').1
  -- Extract pairwise distinctness of [bo, mbt, mb0, mb1, p0, p1] from hnd
  have hpair : ∀ (x y : CoreV Φ) (l1 l2 l3 : List (QBFV Φ k)),
      (l1 ++ [(Sum.inl x : QBFV Φ k)] ++ l2 ++ [(Sum.inl y : QBFV Φ k)] ++ l3).Nodup → x ≠ y := by
    intro x y l1 l2 l3 h e
    have h' : ((l1 ++ [(Sum.inl x : QBFV Φ k)]) ++ (l2 ++ [(Sum.inl y : QBFV Φ k)] ++ l3)).Nodup := by
      simpa [List.append_assoc] using h
    exact (List.nodup_append.mp h').2.2 (.inl x) (by simp) (.inl y) (by simp) (congrArg Sum.inl e)
  have hdisj_all : ∀ u v : CoreV Φ,
      (∃ a b c : List (QBFV Φ k),
        [.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++
        [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3 =
        a ++ [(Sum.inl u : QBFV Φ k)] ++ b ++ [(Sum.inl v : QBFV Φ k)] ++ c) → u ≠ v := by
    rintro u v ⟨a, b, c, heq⟩; rw [heq] at hnd; exact hpair u v a b c hnd
  have h_bo_mbt : bo ≠ mbt := hdisj_all bo mbt ⟨[], padBlock Φ k 0, padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_bo_mb0 : bo ≠ mb0 := hdisj_all bo mb0 ⟨[], padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1, [.inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_bo_mb1 : bo ≠ mb1 := hdisj_all bo mb1 ⟨[], padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0], padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_bo_p0 : bo ≠ p0 := hdisj_all bo p0 ⟨[], padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2, [.inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_bo_p1 : bo ≠ p1 := hdisj_all bo p1 ⟨[], padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0], padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mbt_mb0 : mbt ≠ mb0 := hdisj_all mbt mb0 ⟨[.inl bo] ++ padBlock Φ k 0, padBlock Φ k 1, [.inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mbt_mb1 : mbt ≠ mb1 := hdisj_all mbt mb1 ⟨[.inl bo] ++ padBlock Φ k 0, padBlock Φ k 1 ++ [.inl mb0], padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mbt_p0 : mbt ≠ p0 := hdisj_all mbt p0 ⟨[.inl bo] ++ padBlock Φ k 0, padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2, [.inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mbt_p1 : mbt ≠ p1 := hdisj_all mbt p1 ⟨[.inl bo] ++ padBlock Φ k 0, padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0], padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mb0_mb1 : mb0 ≠ mb1 := hdisj_all mb0 mb1 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1, [], padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mb0_p0 : mb0 ≠ p0 := hdisj_all mb0 p0 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1, [.inl mb1] ++ padBlock Φ k 2, [.inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mb0_p1 : mb0 ≠ p1 := hdisj_all mb0 p1 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1, [.inl mb1] ++ padBlock Φ k 2 ++ [.inl p0], padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mb1_p0 : mb1 ≠ p0 := hdisj_all mb1 p0 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0], padBlock Φ k 2, [.inl p1] ++ padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_mb1_p1 : mb1 ≠ p1 := hdisj_all mb1 p1 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0], padBlock Φ k 2 ++ [.inl p0], padBlock Φ k 3, by simp [List.append_assoc]⟩
  have h_p0_p1 : p0 ≠ p1 := hdisj_all p0 p1 ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2, [], padBlock Φ k 3, by simp [List.append_assoc]⟩
  have hmem_m0 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 0 ↔ y = bo ∨ y = mbt := by
    intro y; rw [hm0]; simp [inl_not_mem_padBlock]
  have hmem_m1 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 1 ↔ y = mb0 := by
    intro y; rw [hm1]; simp [inl_not_mem_padBlock]
  have hmem_m2 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 2 ↔ y = mb1 := by
    intro y; rw [hm2]; simp [inl_not_mem_padBlock]
  have hmem_m3 : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c 3 ↔ y = p0 ∨ y = p1 := by
    intro y; rw [hm3]; simp [inl_not_mem_padBlock]
  have hmem_pref : ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl c) ↔
      y = bo ∨ y = mbt ∨ y = mb0 ∨ y = mb1 ∨ y = p0 ∨ y = p1 := by
    intro y; rw [hpref]; simp [inl_not_mem_padBlock]
  -- Exact pieceOf for each of the 6 neighbors
  have hp_bo : qbfPieceOf Φ k c bo = 0 :=
    qbfPieceOf_eq_of_mem (i := ⟨0, h0lt⟩) ((hmem_m0 bo).mpr (Or.inl rfl)) (fun j hj hmj => by
      have hjv : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h1 | h2 | h3
      · rw [h1] at hmj; exact h_bo_mb0 ((hmem_m1 bo).mp hmj)
      · rw [h2] at hmj; exact h_bo_mb1 ((hmem_m2 bo).mp hmj)
      · rw [h3] at hmj; rcases (hmem_m3 bo).mp hmj with h | h
        · exact h_bo_p0 h
        · exact h_bo_p1 h)
  have hp_mbt : qbfPieceOf Φ k c mbt = 0 :=
    qbfPieceOf_eq_of_mem (i := ⟨0, h0lt⟩) ((hmem_m0 mbt).mpr (Or.inr rfl)) (fun j hj hmj => by
      have hjv : j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h1 | h2 | h3
      · rw [h1] at hmj; exact h_mbt_mb0 ((hmem_m1 mbt).mp hmj)
      · rw [h2] at hmj; exact h_mbt_mb1 ((hmem_m2 mbt).mp hmj)
      · rw [h3] at hmj; rcases (hmem_m3 mbt).mp hmj with h | h
        · exact h_mbt_p0 h
        · exact h_mbt_p1 h)
  have hp_mb0 : qbfPieceOf Φ k c mb0 = 1 :=
    qbfPieceOf_eq_of_mem (i := ⟨1, h1lt⟩) ((hmem_m1 mb0).mpr rfl) (fun j hj hmj => by
      have hjv : j.val = 0 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h0 | h2 | h3
      · rw [h0] at hmj; rcases (hmem_m0 mb0).mp hmj with h | h
        · exact h_bo_mb0 h.symm
        · exact h_mbt_mb0 h.symm
      · rw [h2] at hmj; exact h_mb0_mb1 ((hmem_m2 mb0).mp hmj)
      · rw [h3] at hmj; rcases (hmem_m3 mb0).mp hmj with h | h
        · exact h_mb0_p0 h
        · exact h_mb0_p1 h)
  have hp_mb1 : qbfPieceOf Φ k c mb1 = 2 :=
    qbfPieceOf_eq_of_mem (i := ⟨2, h2lt⟩) ((hmem_m2 mb1).mpr rfl) (fun j hj hmj => by
      have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 3 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h0 | h1 | h3
      · rw [h0] at hmj; rcases (hmem_m0 mb1).mp hmj with h | h
        · exact h_bo_mb1 h.symm
        · exact h_mbt_mb1 h.symm
      · rw [h1] at hmj; exact h_mb0_mb1 ((hmem_m1 mb1).mp hmj).symm
      · rw [h3] at hmj; rcases (hmem_m3 mb1).mp hmj with h | h
        · exact h_mb1_p0 h
        · exact h_mb1_p1 h)
  have hp_p0 : qbfPieceOf Φ k c p0 = 3 :=
    qbfPieceOf_eq_of_mem (i := ⟨3, h3lt⟩) ((hmem_m3 p0).mpr (Or.inl rfl)) (fun j hj hmj => by
      have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h0 | h1 | h2
      · rw [h0] at hmj; rcases (hmem_m0 p0).mp hmj with h | h
        · exact h_bo_p0 h.symm
        · exact h_mbt_p0 h.symm
      · rw [h1] at hmj; exact h_mb0_p0 ((hmem_m1 p0).mp hmj).symm
      · rw [h2] at hmj; exact h_mb1_p0 ((hmem_m2 p0).mp hmj).symm)
  have hp_p1 : qbfPieceOf Φ k c p1 = 3 :=
    qbfPieceOf_eq_of_mem (i := ⟨3, h3lt⟩) ((hmem_m3 p1).mpr (Or.inr rfl)) (fun j hj hmj => by
      have hjv : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by have := j.isLt; have hne := Fin.val_ne_of_ne hj; dsimp at hne; omega
      dsimp [qbfMid] at hmj
      rcases hjv with h0 | h1 | h2
      · rw [h0] at hmj; rcases (hmem_m0 p1).mp hmj with h | h
        · exact h_bo_p1 h.symm
        · exact h_mbt_p1 h.symm
      · rw [h1] at hmj; exact h_mb0_p1 ((hmem_m1 p1).mp hmj).symm
      · rw [h2] at hmj; exact h_mb1_p1 ((hmem_m2 p1).mp hmj).symm)
  -- Exact ranks in qbfPref (.inl c)
  have hr_bo : rankOfList (qbfPref Φ k (.inl c)) (.inl bo) = 1 := by
    rw [hpref]; simp [rankOfList]
  have hr_mbt : rankOfList (qbfPref Φ k (.inl c)) (.inl mbt) = k + 1 := by
    have heq : qbfPref Φ k (.inl c) = ([.inl bo] ++ padBlock Φ k 0) ++
        ([.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++
         [.inl p0, .inl p1] ++ padBlock Φ k 3) := by rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_mbt.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hr_mb0 : rankOfList (qbfPref Φ k (.inl c)) (.inl mb0) = 2 * k + 1 := by
    have heq : qbfPref Φ k (.inl c) = ([.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1) ++
        ([.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_mb0.symm, h_mbt_mb0.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hr_mb1 : rankOfList (qbfPref Φ k (.inl c)) (.inl mb1) = 2 * k + 2 := by
    have heq : qbfPref Φ k (.inl c) = ([.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0]) ++
        ([.inl mb1] ++ padBlock Φ k 2 ++ [.inl p0, .inl p1] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_mb1.symm, h_mbt_mb1.symm, h_mb0_mb1.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hr_p0 : rankOfList (qbfPref Φ k (.inl c)) (.inl p0) = 3 * k + 2 := by
    have heq : qbfPref Φ k (.inl c) =
        ([.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2) ++
        ([.inl p0, .inl p1] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_p0.symm, h_mbt_p0.symm, h_mb0_p0.symm, h_mb1_p0.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hr_p1 : rankOfList (qbfPref Φ k (.inl c)) (.inl p1) = 3 * k + 3 := by
    have heq : qbfPref Φ k (.inl c) =
        ([.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt] ++ padBlock Φ k 1 ++ [.inl mb0, .inl mb1] ++ padBlock Φ k 2 ++ [.inl p0]) ++
        ([.inl p1] ++ padBlock Φ k 3) := by
      rw [hpref]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_p1.symm, h_mbt_p1.symm, h_mb0_p1.symm, h_mb1_p1.symm, h_p0_p1.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hm0_bo : rankOfList (qbfMidNat Φ k c 0) (.inl bo) = 1 := by
    rw [hm0]; simp [rankOfList]
  have hm0_mbt : rankOfList (qbfMidNat Φ k c 0) (.inl mbt) = k + 1 := by
    have heq : qbfMidNat Φ k c 0 = ([.inl bo] ++ padBlock Φ k 0) ++ ([.inl mbt] ++ padBlock Φ k 1) := by
      rw [hm0]; simp [List.append_assoc]
    rw [heq, rankOfList_append_right (by simp [h_bo_mbt.symm, inl_not_mem_padBlock])]
    simp [rankOfList, padBlock_length]; omega
  have hm3_p0 : rankOfList (qbfMidNat Φ k c 3) (.inl p0) = 1 := by
    rw [hm3]; simp [rankOfList]
  have hm3_p1 : rankOfList (qbfMidNat Φ k c 3) (.inl p1) = 2 := by
    rw [hm3]; simp [rankOfList, h_p0_p1]
  refine ⟨?_, ?_⟩
  · refine {
      mid_nodup := fun i => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        change (qbfMidNat Φ k c i.val).Nodup
        rcases hi with h0 | h1 | h2 | h3
        · rw [h0]; exact hnd_m0
        · rw [h1, hm1]
          exact List.nodup_append.mpr ⟨List.nodup_singleton _, padBlock_nodup Φ k 1,
            fun _ h1 _ h2 e => by simp at h1; subst h1; subst e; exact inl_not_mem_padBlock _ h2⟩
        · rw [h2, hm2]
          exact List.nodup_append.mpr ⟨List.nodup_singleton _, padBlock_nodup Φ k 1,
            fun _ h1 _ h2 e => by simp at h1; subst h1; subst e; exact inl_not_mem_padBlock _ h2⟩
        · rw [h3, hm3]
          refine List.nodup_append.mpr ⟨by simp [h_p0_p1], padBlock_nodup Φ k 1,
            fun _ h1 _ h2 e => by
              subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact inl_not_mem_padBlock _ h2⟩
      mid_tail_pads := fun i => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        rcases hi with h0 | h1 | h2 | h3
        · exact ⟨[.inl bo] ++ padBlock Φ k 0 ++ [.inl mbt], padList k 1,
            by change qbfMidNat Φ k c i.val = _; rw [h0, hm0, padList_map_inr], by rw [padList_length]⟩
        · exact ⟨[.inl mb0], padList k 1,
            by change qbfMidNat Φ k c i.val = _; rw [h1, hm1, padList_map_inr], by rw [padList_length]⟩
        · exact ⟨[.inl mb1], padList k 1,
            by change qbfMidNat Φ k c i.val = _; rw [h2, hm2, padList_map_inr], by rw [padList_length]⟩
        · exact ⟨[.inl p0, .inl p1], padList k 1,
            by change qbfMidNat Φ k c i.val = _; rw [h3, hm3, padList_map_inr], by rw [padList_length]⟩
      mid_disj_pad0 := fun i p hpos hp => by
        have hi : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        have hp0 : p.1 = 0 := mem_padList.mp hp
        change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
        rcases hi with h1 | h2 | h3
        · rw [h1, hm1]; simp [mem_padBlock_eq_inr, hp0]
        · rw [h2, hm2]; simp [mem_padBlock_eq_inr, hp0]
        · rw [h3, hm3]; simp [mem_padBlock_eq_inr, hp0]
      mid_disj_tailPad := fun i p hlt hp => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        dsimp [qbfTailPad] at hp; rw [hco] at hp; dsimp at hp
        have hp2 : p.1 = 2 := mem_padList.mp hp
        change (Sum.inr p : QBFV Φ k) ∉ qbfMidNat Φ k c i.val
        rcases hi with h0 | h1 | h2
        · rw [h0, hm0]; simp [mem_padBlock_eq_inr, hp2]
        · rw [h1, hm1]; simp [mem_padBlock_eq_inr, hp2]
        · rw [h2, hm2]; simp [mem_padBlock_eq_inr, hp2]
      pad0_disj_tailPad := fun i p _ _ hp0 hp2 => by
        dsimp [qbfTailPad] at hp2; rw [hco] at hp2; dsimp at hp2
        have h0 := mem_padList.mp hp0; have h2 := mem_padList.mp hp2; omega
      mem_mid_inl_iff := fun i y => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        change (Sum.inl y : QBFV Φ k) ∈ qbfMidNat Φ k c i.val ↔ _
        rcases hi with h0 | h1 | h2 | h3
        · rw [h0, hmem_m0]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨(hmem_pref y).mpr (Or.inl rfl), hp_bo⟩
            · exact ⟨(hmem_pref y).mpr (Or.inr (Or.inl rfl)), hp_mbt⟩
          · rintro ⟨hmy, hp⟩
            rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · omega
            · omega
            · omega
            · omega
        · rw [h1, hmem_m1]
          constructor
          · rintro rfl; exact ⟨(hmem_pref y).mpr (Or.inr (Or.inr (Or.inl rfl))), hp_mb0⟩
          · rintro ⟨hmy, hp⟩
            rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
        · rw [h2, hmem_m2]
          constructor
          · rintro rfl; exact ⟨(hmem_pref y).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hp_mb1⟩
          · rintro ⟨hmy, hp⟩
            rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
        · rw [h3, hmem_m3]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨(hmem_pref y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hp_p0⟩
            · exact ⟨(hmem_pref y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hp_p1⟩
          · rintro ⟨hmy, hp⟩
            rcases (hmem_pref y).mp hmy with rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · omega
            · exact Or.inl rfl
            · exact Or.inr rfl
      mid_same_piece_rank_iff := fun i d1 d2 hd1 hd2 => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        change rankOfList (qbfMidNat Φ k c i.val) (.inl d1) + k ≤
            rankOfList (qbfMidNat Φ k c i.val) (.inl d2) ↔ _
        change (Sum.inl d1 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd1
        change (Sum.inl d2 : QBFV Φ k) ∈ qbfMidNat Φ k c i.val at hd2
        rcases hi with h0 | h1 | h2 | h3
        · rw [h0] at hd1 hd2 ⊢
          rcases (hmem_m0 d1).mp hd1 with rfl | rfl <;>
          rcases (hmem_m0 d2).mp hd2 with rfl | rfl <;>
          simp only [hm0_bo, hm0_mbt, hr_bo, hr_mbt]
        · rw [h1] at hd1 hd2 ⊢
          have e1 := (hmem_m1 d1).mp hd1; have e2 := (hmem_m1 d2).mp hd2
          subst e1; subst e2; omega
        · rw [h2] at hd1 hd2 ⊢
          have e1 := (hmem_m2 d1).mp hd1; have e2 := (hmem_m2 d2).mp hd2
          subst e1; subst e2; omega
        · rw [h3] at hd1 hd2 ⊢
          rcases (hmem_m3 d1).mp hd1 with rfl | rfl <;>
          rcases (hmem_m3 d2).mp hd2 with rfl | rfl <;>
          simp only [hm3_p0, hm3_p1, hr_p0, hr_p1] <;> omega
      pieceOf_mono := fun d1 d2 h1 h2 hlt => by
        rcases (hmem_pref d1).mp h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases (hmem_pref d2).mp h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hp_bo, hp_mbt, hp_mb0, hp_mb1, hp_p0, hp_p1,
          hr_bo, hr_mbt, hr_mb0, hr_mb1, hr_p0, hr_p1] at hlt ⊢ <;> omega
      orig_self_gap := fun y hy => by
        have hself : rankOfList (qbfPref Φ k (.inl c)) (.inl c) = 4 * k + 3 := by
          rw [rankOfList_self_eq (qbfPref_irrefl Φ hk (.inl c)), hpref]
          simp [padBlock_length]; omega
        rw [hself]
        rcases (hmem_pref y).mp hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hr_bo, hr_mbt, hr_mb0, hr_mb1, hr_p0, hr_p1] <;> omega
      piece_len_le := fun i => by
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
        change (if 0 < i.val then k else 0) + (qbfMidNat Φ k c i.val).length +
            (if i.val < qbfNumWires Φ c then k else 0) ≤ 3 * k
        rcases hi with h0 | h1 | h2 | h3
        · rw [h0, hr, hm0]; simp [padBlock_length]; omega
        · rw [h1, hr, hm1]; simp [padBlock_length]; omega
        · rw [h2, hr, hm2]; simp [padBlock_length]; omega
        · rw [h3, hr, hm3]; simp [padBlock_length]; omega
    }
  · intro d1 d2 h1 h2 hlt hnot
    rcases (hmem_pref d1).mp h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (hmem_pref d2).mp h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hp_bo, hp_mbt, hp_mb0, hp_mb1, hp_p0, hp_p1,
      hr_bo, hr_mbt, hr_mb0, hr_mb1, hr_p0, hr_p1] at hlt ⊢
    all_goals first | omega | exact False.elim (hnot ⟨rfl, rfl⟩)

end SplitShapes

section ModSplitContext

/-- Embedding context for a sub-module `M` inside `compileProg Φ` tracking core vertex lifts
together with `qbfNumWires`, `qbfIsChoiceOut`, and `qbfMidNat`. -/
structure ModSplitCtx (Φ : QBF) (k : ℕ) (M : Prog Φ.qprefix.length)
    (caller_c ret_c : CoreV Φ) (liftCore : ModV M → CoreV Φ) : Prop where
  ctx : ModCtx Φ k M (.inl caller_c) (.inl ret_c) (fun w => .inl (liftCore w))
  ret_ne_bit : ∀ b : BitV Φ, ret_c ≠ .bit b
  num : ∀ w : ModV M, qbfNumWires Φ (liftCore w) = modNumWires M w
  isCo : ∀ w : ModV M, qbfIsChoiceOut Φ (liftCore w) = modIsChoiceOut M w
  mid : ∀ (w : ModV M) (i : ℕ),
    qbfMidNat Φ k (liftCore w) i =
      modMidNat Φ k M (.inl caller_c) (.inl ret_c) (fun z => .inl (liftCore z)) w i

private theorem modSplitCtx_top (Φ : QBF) (k : ℕ) :
    ModSplitCtx Φ k (compileProg Φ) (.root .src) (.root .rr) CoreV.mod where
  ctx := modCtx_top Φ k
  ret_ne_bit _ h := by cases h
  num _ := rfl
  isCo _ := rfl
  mid _ _ := rfl

private theorem modSplitCtx_seq0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller_c ret_c : CoreV Φ} {liftCore : ModV (.seq2 m0 m1) → CoreV Φ}
    (h : ModSplitCtx Φ k (.seq2 m0 m1) caller_c ret_c liftCore) :
    ModSplitCtx Φ k m0 (liftCore (.inl .p0)) (liftCore (.inl .p1)) (fun z => liftCore (.inr (.inl z))) where
  ctx := modCtx_seq0 h.ctx
  ret_ne_bit b hb := h.ctx.ne_bit (.inl .p1) b (congrArg Sum.inl hb)
  num z := h.num (.inr (.inl z))
  isCo z := h.isCo (.inr (.inl z))
  mid z i := h.mid (.inr (.inl z)) i

private theorem modSplitCtx_seq1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller_c ret_c : CoreV Φ} {liftCore : ModV (.seq2 m0 m1) → CoreV Φ}
    (h : ModSplitCtx Φ k (.seq2 m0 m1) caller_c ret_c liftCore) :
    ModSplitCtx Φ k m1 (liftCore (.inl .p1)) (liftCore (.inl .p2)) (fun z => liftCore (.inr (.inr z))) where
  ctx := modCtx_seq1 h.ctx
  ret_ne_bit b hb := h.ctx.ne_bit (.inl .p2) b (congrArg Sum.inl hb)
  num z := h.num (.inr (.inr z))
  isCo z := h.isCo (.inr (.inr z))
  mid z i := h.mid (.inr (.inr z)) i

private theorem modSplitCtx_choice0 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller_c ret_c : CoreV Φ} {liftCore : ModV (.choice m0 m1) → CoreV Φ}
    (h : ModSplitCtx Φ k (.choice m0 m1) caller_c ret_c liftCore) :
    ModSplitCtx Φ k m0 (liftCore (.inl .inp)) (liftCore (.inl .out)) (fun z => liftCore (.inr (.inl z))) where
  ctx := modCtx_choice0 h.ctx
  ret_ne_bit b hb := h.ctx.ne_bit (.inl .out) b (congrArg Sum.inl hb)
  num z := h.num (.inr (.inl z))
  isCo z := h.isCo (.inr (.inl z))
  mid z i := h.mid (.inr (.inl z)) i

private theorem modSplitCtx_choice1 {Φ : QBF} {k : ℕ} {m0 m1 : Prog Φ.qprefix.length}
    {caller_c ret_c : CoreV Φ} {liftCore : ModV (.choice m0 m1) → CoreV Φ}
    (h : ModSplitCtx Φ k (.choice m0 m1) caller_c ret_c liftCore) :
    ModSplitCtx Φ k m1 (liftCore (.inl .inp)) (liftCore (.inl .out)) (fun z => liftCore (.inr (.inr z))) where
  ctx := modCtx_choice1 h.ctx
  ret_ne_bit b hb := h.ctx.ne_bit (.inl .out) b (congrArg Sum.inl hb)
  num z := h.num (.inr (.inr z))
  isCo z := h.isCo (.inr (.inr z))
  mid z i := h.mid (.inr (.inr z)) i

private theorem modSplitCtx_forall_body {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {s0 s1 : ℕ} {body : Prog Φ.qprefix.length}
    {caller_c ret_c : CoreV Φ} {liftCore : ModV (.forallVar v s0 s1 body) → CoreV Φ}
    (h : ModSplitCtx Φ k (.forallVar v s0 s1 body) caller_c ret_c liftCore) :
    ModSplitCtx Φ k body (liftCore (.inl .di)) (liftCore (.inl .be)) (fun z => liftCore (.inr (.inl z))) where
  ctx := modCtx_forall_body h.ctx
  ret_ne_bit b hb := h.ctx.ne_bit (.inl .be) b (congrArg Sum.inl hb)
  num z := h.num (.inr (.inl z))
  isCo z := h.isCo (.inr (.inl z))
  mid z i := h.mid (.inr (.inl z)) i

private theorem portVertList_length_le' (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (slot : ℕ) (pv : PortV) :
    (portVertList Φ k v kind slot pv).length ≤ 1 := by
  unfold portVertList; cases findPort (compileProg Φ) v kind slot <;> simp

private theorem portVertList_all_inl (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (slot : ℕ) (pv : PortV) :
    ∀ z ∈ portVertList Φ k v kind slot pv, ∃ w : CoreV Φ, z = .inl w := by
  unfold portVertList; cases findPort (compileProg Φ) v kind slot <;> simp

private theorem sinkPref_length_le' (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k) (s : SinkV) :
    (sinkPref Φ k entry lift s).length ≤ 2 * k + 1 := by
  cases s <;> simp [sinkPref, padBlock_length] <;> omega

private theorem portPref_length_le' (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (caller ret tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k) (pv : PortV) :
    (portPref Φ k caller ret tv tu lift pv).length ≤ 3 * k := by
  cases pv with
  | tin t => dsimp [portPref]; exact le_trans (sinkPref_length_le' Φ hk _ _ t) (by omega)
  | tq t => dsimp [portPref]; exact le_trans (sinkPref_length_le' Φ hk _ _ t) (by omega)
  | s => simp [portPref, padBlock_length, padBlock0m1_length Φ hk]; omega
  | _ => simp [portPref, padBlock_length]; omega

/-- Every split vertex inside `M` satisfies `SplitVertexOk`. -/
private theorem mod_splitVertexOk {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) {caller_c ret_c : CoreV Φ} {liftCore : ModV M → CoreV Φ}
    (h : ModSplitCtx Φ k M caller_c ret_c liftCore) (u : ModV M)
    (hpos : 0 < modNumWires M u) :
    SplitVertexOk Φ k (liftCore u) := by
  induction M generalizing caller_c ret_c with
  | noop | fail | port _ _ _ => simp [modNumWires] at hpos
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s with
      | p1 =>
        exact (splitVertexOk_tier4_22 hk (h.num (.inl .p1)) (h.isCo (.inl .p1))
          (h.ctx.pref (.inl .p1)) (h.mid (.inl .p1) 0) (h.mid (.inl .p1) 1)).1
      | _ => simp [modNumWires, seqNumWires] at hpos
    · exact ih0 (modSplitCtx_seq0 h) z hpos
    · exact ih1 (modSplitCtx_seq1 h) z hpos
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c with
      | inp =>
        exact (splitVertexOk_tier3_21 hk (h.num (.inl .inp)) (h.isCo (.inl .inp))
          (by simp) (by simp) (by intro z hz; simp at hz; exact ⟨_, hz⟩)
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩)
          (h.ctx.pref (.inl .inp)) (h.mid (.inl .inp) 0) (h.mid (.inl .inp) 1)).1
      | out =>
        exact (splitVertexOk_tier3_12 hk (h.num (.inl .out)) (h.isCo (.inl .out))
          (h.ctx.pref (.inl .out)) (h.mid (.inl .out) 0) (h.mid (.inl .out) 1)).1
      | _ => simp [modNumWires, choiceNumWires] at hpos
    · exact ih0 (modSplitCtx_choice0 h) z hpos
    · exact ih1 (modSplitCtx_choice1 h) z hpos
  | forallVar v s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | be =>
        exact (splitVertexOk_be hk (h.num (.inl .be)) (h.isCo (.inl .be))
          (h.ctx.pref (.inl .be)) (h.mid (.inl .be) 0) (h.mid (.inl .be) 1)
          (h.mid (.inl .be) 2) (h.mid (.inl .be) 3)).1
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j
        · simp [modNumWires, forallNumWires] at hpos
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨1, hj⟩))) (h.isCo (.inl (.p ⟨1, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨1, hj⟩))) (h.mid (.inl (.p ⟨1, hj⟩)) 0) (h.mid (.inl (.p ⟨1, hj⟩)) 1)).1
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨2, hj⟩))) (h.isCo (.inl (.p ⟨2, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨2, hj⟩))) (h.mid (.inl (.p ⟨2, hj⟩)) 0) (h.mid (.inl (.p ⟨2, hj⟩)) 1)).1
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨3, hj⟩))) (h.isCo (.inl (.p ⟨3, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨3, hj⟩))) (h.mid (.inl (.p ⟨3, hj⟩)) 0) (h.mid (.inl (.p ⟨3, hj⟩)) 1)).1
        · simp [modNumWires, forallNumWires] at hpos
      | _ => simp [modNumWires, forallNumWires] at hpos
    · exact ih (modSplitCtx_forall_body h) z hpos
    · simp [modNumWires] at hpos

/-- Every split core vertex of `CoreV Φ` satisfies `SplitVertexOk`. -/
theorem qbfSplitVertexOk {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (c : CoreV Φ)
    (hpos : 0 < qbfNumWires Φ c) : SplitVertexOk Φ k c := by
  cases c with
  | root r => simp [qbfNumWires] at hpos
  | mod u => exact mod_splitVertexOk hk (compileProg Φ) (modSplitCtx_top Φ k) u hpos
  | bit b =>
    have hb0 : b.2.val = 0 := by
      dsimp [qbfNumWires] at hpos; split_ifs at hpos with h0; exact h0; omega
    have hL : 6 ≤ bitLen Φ b.1 := by simp [bitLen]
    have hpref : qbfPref Φ k (.inl (.bit b)) =
        portVertList Φ k b.1 .f01 0 .inp ++ padBlock Φ k 0 ++
        [.inl (.bit ⟨b.1, ⟨bitLen Φ b.1 - 1, by omega⟩⟩)] ++ padBlock Φ k 1 ++
        ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_) ++
        padBlock Φ k 2 := by
      change bitPref Φ k b = _
      unfold bitPref; dsimp only; rw [dif_pos hb0]; simp [List.append_assoc]
    have hm0 : qbfMidNat Φ k (.bit b) 0 =
        portVertList Φ k b.1 .f01 0 .inp ++ padBlock Φ k 0 ++
        [.inl (.bit ⟨b.1, ⟨bitLen Φ b.1 - 1, by omega⟩⟩)] ++ padBlock Φ k 1 := by
      change bitMidNat Φ k b 0 = _; unfold bitMidNat; dsimp only; rw [if_pos hb0]
    have hm1 : qbfMidNat Φ k (.bit b) 1 =
        ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_) ++
        padBlock Φ k 1 := by
      change bitMidNat Φ k b 1 = _; unfold bitMidNat; dsimp only; rw [if_pos hb0]
    have hC_len : ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_ : List (QBFV Φ k)).length ≤ 2 := by
      have := portVertList_length_le' Φ k b.1 .f10 0 .c_; simp; omega
    have hC_inl : ∀ z ∈ ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_ : List (QBFV Φ k)),
        ∃ w : CoreV Φ, z = .inl w := by
      intro z hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | hz
      · exact ⟨_, rfl⟩
      · exact portVertList_all_inl Φ k b.1 .f10 0 .c_ z hz
    exact (splitVertexOk_tier3_21 hk (by simp [qbfNumWires, hb0]) rfl
      (portVertList_length_le' Φ k b.1 .f01 0 .inp) hC_len
      (portVertList_all_inl Φ k b.1 .f01 0 .inp) hC_inl hpref hm0 hm1).1

/-- Every unsplit module vertex has preference list length at most `3 * k`. -/
private theorem mod_unsplit_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (u : ModV M) (h0 : modNumWires M u = 0) :
    (modPref Φ k M caller ret lift u).length ≤ 3 * k := by
  induction M generalizing caller ret with
  | noop => cases u <;> simp [modPref, padBlock_length] <;> omega
  | fail =>
    cases u with
    | sink t => dsimp [modPref]; exact le_trans (sinkPref_length_le' Φ hk _ _ t) (by omega)
    | _ => simp [modPref, padBlock_length]; omega
  | port v kind slot => exact portPref_length_le' Φ hk _ _ _ _ lift u
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s <;> simp only [modNumWires, seqNumWires] at h0
      all_goals (simp [modPref, padBlock_length]; omega)
    · exact ih0 _ _ _ z h0
    · exact ih1 _ _ _ z h0
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c <;> simp only [modNumWires, choiceNumWires] at h0
      all_goals (simp [modPref, padBlock_length]; omega)
    · exact ih0 _ _ _ z h0
    · exact ih1 _ _ _ z h0
  | forallVar v s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j <;> simp only [modNumWires, forallNumWires] at h0
        all_goals (dsimp [modPref]; simp [padBlock_length]; omega)
      | be => simp [modNumWires, forallNumWires] at h0
      | _ => dsimp [modPref]; simp [padBlock_length]; omega
    · exact ih _ _ _ z h0
    · rcases i with ⟨i, hi⟩
      interval_cases i <;> (dsimp [modPref]; exact portPref_length_le' Φ hk _ _ _ _ _ pv)

/-- Every unsplit core vertex has preference list length at most `3 * k`. -/
theorem unsplit_corePref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (c : CoreV Φ)
    (h0 : qbfNumWires Φ c = 0) : (qbfPref Φ k (.inl c)).length ≤ 3 * k := by
  cases c with
  | root r => cases r <;> simp [qbfPref, corePref, rootPref, padBlock_length] <;> omega
  | mod u => exact mod_unsplit_length_le Φ hk (compileProg Φ) _ _ _ u h0
  | bit b =>
    have hne0 : b.2.val ≠ 0 := by
      intro hb; simp [qbfNumWires, hb] at h0
    change (bitPref Φ k b).length ≤ 3 * k
    unfold bitPref; dsimp only
    rw [dif_neg hne0]
    have h3 := portVertList_length_le' Φ k b.1 .f01 0 .c_
    have h4 := portVertList_length_le' Φ k b.1 .f10 0 .inp
    have h5 := portVertList_length_le' Φ k b.1 .r0 ((b.2.val - 3) / 4) .c_
    have h6 := portVertList_length_le' Φ k b.1 .r1 ((b.2.val - 3) / 4) .c_
    have h7 := portVertList_length_le' Φ k b.1 .r0 ((b.2.val - 3) / 4) .inp
    have h8 := portVertList_length_le' Φ k b.1 .r1 ((b.2.val - 3) / 4) .inp
    split_ifs <;>
      simp only [List.length_append, List.length_cons, List.length_nil, padBlock_length] <;>
      omega

end ModSplitContext

section NonFinalAndTriangleFree

/-- If `b` is unsplit and `c` is the last `.inl` entry before a single trailing `padBlock`,
then `b` puts `c` in piece `0 = numWires b` and never `k`-prefers `c` over any core neighbor. -/
private theorem no_steal_of_last_inl {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {b c : CoreV Φ}
    {pre : List (QBFV Φ k)} {pb : Fin 4}
    (h0 : qbfNumWires Φ b = 0)
    (hpref : qbfPref Φ k (.inl b) = pre ++ [.inl c] ++ padBlock Φ k pb) :
    qbfPieceOf Φ k b c = qbfNumWires Φ b ∧
      ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl b) →
        ¬ (rankOfList (qbfPref Φ k (.inl b)) (.inl c) + k ≤
           rankOfList (qbfPref Φ k (.inl b)) (.inl y)) := by
  have hpc : qbfPieceOf Φ k b c = 0 := by have := qbfPieceOf_le Φ k b c; omega
  refine ⟨by omega, fun y hy => ?_⟩
  have hnd := qbfPref_nodup Φ hk (.inl b)
  rw [hpref] at hnd hy ⊢
  have hc_not_pre : (Sum.inl c : QBFV Φ k) ∉ pre := by
    have h1 := (List.nodup_append.mp hnd).1
    exact fun h => (List.nodup_append.mp h1).2.2 (.inl c) h (.inl c) (by simp) rfl
  have hrc : rankOfList (pre ++ [.inl c] ++ padBlock Φ k pb) (.inl c) = pre.length + 1 := by
    rw [rankOfList_append_left (List.mem_append_right _ (by simp)),
        rankOfList_append_right hc_not_pre]
    simp [rankOfList]
  have hy_pre : (Sum.inl y : QBFV Φ k) ∈ pre ++ [.inl c] :=
    (List.mem_append.mp hy).resolve_right (inl_not_mem_padBlock y)
  have hry : rankOfList (pre ++ [.inl c] ++ padBlock Φ k pb) (.inl y) ≤ pre.length + 1 := by
    rw [rankOfList_append_left hy_pre]
    have := rankOfList_le_length hy_pre
    simpa using this
  omega

/-- If `b` is unsplit and has only two core neighbors at the head of its list, `b` never
`k`-prefers `c` over any core neighbor (for `k ≥ 2`). -/
private theorem no_steal_of_pair {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {b c x1 x2 : CoreV Φ} {pb : Fin 4}
    (h0 : qbfNumWires Φ b = 0)
    (hpref : qbfPref Φ k (.inl b) = [.inl x1, .inl x2] ++ padBlock Φ k pb) :
    qbfPieceOf Φ k b c = qbfNumWires Φ b ∧
      ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl b) →
        ¬ (rankOfList (qbfPref Φ k (.inl b)) (.inl c) + k ≤
           rankOfList (qbfPref Φ k (.inl b)) (.inl y)) := by
  have hpc : qbfPieceOf Φ k b c = 0 := by have := qbfPieceOf_le Φ k b c; omega
  refine ⟨by omega, fun y hy => ?_⟩
  rw [hpref] at hy ⊢
  have hy2 : (Sum.inl y : QBFV Φ k) ∈ ([.inl x1, .inl x2] : List (QBFV Φ k)) :=
    (List.mem_append.mp hy).resolve_right (inl_not_mem_padBlock y)
  have hry : rankOfList ([.inl x1, .inl x2] ++ padBlock Φ k pb) (.inl y) ≤ 2 := by
    rw [rankOfList_append_left hy2]
    have := rankOfList_le_length hy2; simpa using this
  have hrc := rankOfList_ge_one ([.inl x1, .inl x2] ++ padBlock Φ k pb) (.inl c)
  omega

/-- Every module's exit vertex `ModV.out M` places `ret_c` in its final piece and never
`k`-prefers `ret_c` over any core neighbor. -/
private theorem no_steal_of_modOut {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) {caller_c ret_c : CoreV Φ} {liftCore : ModV M → CoreV Φ}
    (h : ModSplitCtx Φ k M caller_c ret_c liftCore) :
    qbfPieceOf Φ k (liftCore (ModV.out M)) ret_c = qbfNumWires Φ (liftCore (ModV.out M)) ∧
      ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore (ModV.out M))) →
        ¬ (rankOfList (qbfPref Φ k (.inl (liftCore (ModV.out M)))) (.inl ret_c) + k ≤
           rankOfList (qbfPref Φ k (.inl (liftCore (ModV.out M)))) (.inl y)) := by
  cases M with
  | noop =>
    dsimp only [ModV.out]
    exact no_steal_of_last_inl hk (h.num NoopV.out)
      (pre := [.inl (liftCore NoopV.ent)] ++ padBlock Φ k 0) (pb := 1)
      (by rw [h.ctx.pref NoopV.out]; simp [modPref, List.append_assoc])
  | fail =>
    dsimp only [ModV.out]
    exact no_steal_of_last_inl hk (h.num FailV.out)
      (pre := [.inl (liftCore FailV.om)] ++ padBlock Φ k 0) (pb := 1)
      (by rw [h.ctx.pref FailV.out]; simp [modPref, List.append_assoc])
  | port v kind slot =>
    dsimp only [ModV.out]
    exact no_steal_of_last_inl hk (h.num PortV.out)
      (pre := [.inl (liftCore PortV.d)] ++ padBlock Φ k 0) (pb := 1)
      (by rw [h.ctx.pref PortV.out]; simp [modPref, portPref, List.append_assoc])
  | seq2 m0 m1 =>
    dsimp only [ModV.out]
    exact no_steal_of_last_inl hk (h.num (.inl .p2))
      (pre := [.inl (liftCore (.inr (.inr (ModV.out m1))))] ++ padBlock Φ k 0 ++
        [.inl (liftCore (.inl .m1))] ++ padBlock Φ k 1) (pb := 2)
      (by rw [h.ctx.pref (.inl .p2)]; simp [modPref, List.append_assoc])
  | forallVar v s0 s1 body =>
    dsimp only [ModV.out]
    exact no_steal_of_last_inl hk (h.num (.inl (.p ⟨4, by omega⟩)))
      (pre := [.inl (liftCore (.inr (.inr (3, .out))))] ++ padBlock Φ k 0 ++
        [.inl (liftCore (.inl (.m 3)))] ++ padBlock Φ k 1) (pb := 2)
      (by rw [h.ctx.pref (.inl (.p ⟨4, by omega⟩))]; simp [modPref, List.append_assoc])
  | choice m0 m1 =>
    dsimp only [ModV.out]
    have hnum : qbfNumWires Φ (liftCore (.inl .out)) = 1 := h.num (.inl .out)
    have hok := qbfSplitVertexOk hk (liftCore (.inl .out)) (by omega)
    have hret_m1 : (Sum.inl ret_c : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .out)) ⟨1, by omega⟩ := by
      change (Sum.inl ret_c : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .out)) 1
      rw [h.mid (.inl .out) 1]; simp [modMidNat]
    have hpc : qbfPieceOf Φ k (liftCore (.inl .out)) ret_c = 1 :=
      ((hok.mem_mid_inl_iff ⟨1, by omega⟩ ret_c).mp hret_m1).2
    refine ⟨by omega, fun y hy => ?_⟩
    have hnd := qbfPref_nodup Φ hk (.inl (liftCore (.inl .out)))
    have hpref : qbfPref Φ k (.inl (liftCore (.inl .out))) =
        ([.inl (liftCore (.inr (.inl (ModV.out m0)))), .inl (liftCore (.inr (.inr (ModV.out m1))))] ++
          padBlock Φ k 0 ++ [.inl (liftCore (.inl .m))] ++ padBlock Φ k 1) ++
        [.inl ret_c] ++ padBlock Φ k 2 := by
      rw [h.ctx.pref (.inl .out)]; simp [modPref, List.append_assoc]
    rw [hpref] at hnd hy ⊢
    set pre := ([.inl (liftCore (.inr (.inl (ModV.out m0)))), .inl (liftCore (.inr (.inr (ModV.out m1))))] ++
        padBlock Φ k 0 ++ [.inl (liftCore (.inl .m))] ++ padBlock Φ k 1 : List (QBFV Φ k))
    have hc_not_pre : (Sum.inl ret_c : QBFV Φ k) ∉ pre := by
      have h1 := (List.nodup_append.mp hnd).1
      exact fun hc => (List.nodup_append.mp h1).2.2 (.inl ret_c) hc (.inl ret_c) (by simp) rfl
    have hrc : rankOfList (pre ++ [.inl ret_c] ++ padBlock Φ k 2) (.inl ret_c) = pre.length + 1 := by
      rw [rankOfList_append_left (List.mem_append_right _ (by simp)),
          rankOfList_append_right hc_not_pre]
      simp [rankOfList]
    have hy_pre : (Sum.inl y : QBFV Φ k) ∈ pre ++ [.inl ret_c] :=
      (List.mem_append.mp hy).resolve_right (inl_not_mem_padBlock y)
    have hry : rankOfList (pre ++ [.inl ret_c] ++ padBlock Φ k 2) (.inl y) ≤ pre.length + 1 := by
      rw [rankOfList_append_left hy_pre]
      have := rankOfList_le_length hy_pre; simpa using this
    omega

/-- Non-final neighbors of every split module vertex satisfy `nonFinal_nbr_no_steal`. -/
private theorem mod_nonFinal_nbr_no_steal {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) {caller_c ret_c : CoreV Φ} {liftCore : ModV M → CoreV Φ}
    (h : ModSplitCtx Φ k M caller_c ret_c liftCore) (u : ModV M) (b : CoreV Φ)
    (hpos : 0 < modNumWires M u)
    (hb_mem : (Sum.inl b : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore u)))
    (hb_lt : qbfPieceOf Φ k (liftCore u) b < qbfNumWires Φ (liftCore u)) :
    qbfPieceOf Φ k b (liftCore u) = qbfNumWires Φ b ∧
      ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl b) →
        ¬ (rankOfList (qbfPref Φ k (.inl b)) (.inl (liftCore u)) + k ≤
           rankOfList (qbfPref Φ k (.inl b)) (.inl y)) := by
  induction M generalizing caller_c ret_c with
  | noop | fail | port _ _ _ => simp [modNumWires] at hpos
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s with
      | p1 =>
        have hnum : qbfNumWires Φ (liftCore (.inl .p1)) = 1 := h.num (.inl .p1)
        have hok := qbfSplitVertexOk hk (liftCore (.inl .p1)) (by omega)
        have hbp0 : qbfPieceOf Φ k (liftCore (.inl .p1)) b = 0 := by omega
        have hbm0 : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .p1)) ⟨0, by omega⟩ :=
          (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
        change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .p1)) 0 at hbm0
        rw [h.mid (.inl .p1) 0] at hbm0
        simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
          inl_not_mem_padBlock, or_false] at hbm0
        rcases hbm0 with rfl | rfl
        · exact no_steal_of_modOut hk m0 (modSplitCtx_seq0 h)
        · exact no_steal_of_pair hk (h.num (.inl .m0)) (by rw [h.ctx.pref (.inl .m0)]; rfl)
      | _ => simp [modNumWires, seqNumWires] at hpos
    · exact ih0 (modSplitCtx_seq0 h) z hpos hb_mem hb_lt
    · exact ih1 (modSplitCtx_seq1 h) z hpos hb_mem hb_lt
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c with
      | inp =>
        have hnum : qbfNumWires Φ (liftCore (.inl .inp)) = 1 := h.num (.inl .inp)
        have hok := qbfSplitVertexOk hk (liftCore (.inl .inp)) (by omega)
        have hbp0 : qbfPieceOf Φ k (liftCore (.inl .inp)) b = 0 := by omega
        have hbm0 : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .inp)) ⟨0, by omega⟩ :=
          (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
        change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .inp)) 0 at hbm0
        rw [h.mid (.inl .inp) 0] at hbm0
        simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
          inl_not_mem_padBlock, or_false] at hbm0
        rcases hbm0 with rfl | rfl
        · exact no_steal_of_last_inl hk (h.num (.inl .ent))
            (pre := [.inl caller_c] ++ padBlock Φ k 0) (pb := 1)
            (by rw [h.ctx.pref (.inl .ent)]; simp [modPref, List.append_assoc])
        · exact no_steal_of_pair hk (h.num (.inl .m)) (by rw [h.ctx.pref (.inl .m)]; rfl)
      | out =>
        have hnum : qbfNumWires Φ (liftCore (.inl .out)) = 1 := h.num (.inl .out)
        have hok := qbfSplitVertexOk hk (liftCore (.inl .out)) (by omega)
        have hbp0 : qbfPieceOf Φ k (liftCore (.inl .out)) b = 0 := by omega
        have hbm0 : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .out)) ⟨0, by omega⟩ :=
          (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
        change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .out)) 0 at hbm0
        rw [h.mid (.inl .out) 0] at hbm0
        simp only [modMidNat, List.mem_append, List.mem_cons, List.not_mem_nil, Sum.inl.injEq,
          inl_not_mem_padBlock, or_false] at hbm0
        rcases hbm0 with rfl | rfl
        · exact no_steal_of_modOut hk m0 (modSplitCtx_choice0 h)
        · exact no_steal_of_modOut hk m1 (modSplitCtx_choice1 h)
      | _ => simp [modNumWires, choiceNumWires] at hpos
    · exact ih0 (modSplitCtx_choice0 h) z hpos hb_mem hb_lt
    · exact ih1 (modSplitCtx_choice1 h) z hpos hb_mem hb_lt
  | forallVar v s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | be =>
        have hnum : qbfNumWires Φ (liftCore (.inl .be)) = 3 := h.num (.inl .be)
        have hok := qbfSplitVertexOk hk (liftCore (.inl .be)) (by omega)
        have hbp : qbfPieceOf Φ k (liftCore (.inl .be)) b = 0 ∨
            qbfPieceOf Φ k (liftCore (.inl .be)) b = 1 ∨
            qbfPieceOf Φ k (liftCore (.inl .be)) b = 2 := by omega
        rcases hbp with hp0 | hp1 | hp2
        · have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .be)) ⟨0, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hp0⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .be)) 0 at hbm
          rw [h.mid (.inl .be) 0] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact no_steal_of_modOut hk body (modSplitCtx_forall_body h)
          · exact no_steal_of_pair hk (h.num (.inl .mbt)) (by rw [h.ctx.pref (.inl .mbt)]; rfl)
        · have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .be)) ⟨1, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨1, by omega⟩ b).mpr ⟨hb_mem, hp1⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .be)) 1 at hbm
          rw [h.mid (.inl .be) 1] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          subst hbm
          exact no_steal_of_pair hk (h.num (.inl .mb0)) (by rw [h.ctx.pref (.inl .mb0)]; rfl)
        · have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl .be)) ⟨2, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨2, by omega⟩ b).mpr ⟨hb_mem, hp2⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl .be)) 2 at hbm
          rw [h.mid (.inl .be) 2] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          subst hbm
          exact no_steal_of_pair hk (h.num (.inl .mb1)) (by rw [h.ctx.pref (.inl .mb1)]; rfl)
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j
        · simp [modNumWires, forallNumWires] at hpos
        · have hnum : qbfNumWires Φ (liftCore (.inl (.p ⟨1, hj⟩))) = 1 := h.num (.inl (.p ⟨1, hj⟩))
          have hok := qbfSplitVertexOk hk (liftCore (.inl (.p ⟨1, hj⟩))) (by omega)
          have hbp0 : qbfPieceOf Φ k (liftCore (.inl (.p ⟨1, hj⟩))) b = 0 := by omega
          have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl (.p ⟨1, hj⟩))) ⟨0, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl (.p ⟨1, hj⟩))) 0 at hbm
          rw [h.mid (.inl (.p ⟨1, hj⟩)) 0] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact no_steal_of_last_inl hk (h.num (.inl .o0))
              (pre := [.inl (liftCore (.inr (.inr (0, .out))))] ++ padBlock Φ k 0 ++
                [.inl (liftCore (.inl .mb0))] ++ padBlock Φ k 1) (pb := 2)
              (by rw [h.ctx.pref (.inl .o0)]; simp [modPref, List.append_assoc])
          · exact no_steal_of_pair hk (h.num (.inl (.m 0))) (by rw [h.ctx.pref (.inl (.m 0))]; rfl)
        · have hnum : qbfNumWires Φ (liftCore (.inl (.p ⟨2, hj⟩))) = 1 := h.num (.inl (.p ⟨2, hj⟩))
          have hok := qbfSplitVertexOk hk (liftCore (.inl (.p ⟨2, hj⟩))) (by omega)
          have hbp0 : qbfPieceOf Φ k (liftCore (.inl (.p ⟨2, hj⟩))) b = 0 := by omega
          have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl (.p ⟨2, hj⟩))) ⟨0, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl (.p ⟨2, hj⟩))) 0 at hbm
          rw [h.mid (.inl (.p ⟨2, hj⟩)) 0] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact no_steal_of_last_inl hk (h.num (.inr (.inr (2, .out))))
              (pre := [.inl (liftCore (.inr (.inr (2, .d))))] ++ padBlock Φ k 0) (pb := 1)
              (by rw [h.ctx.pref (.inr (.inr (2, .out)))]; simp [modPref, portPref, List.append_assoc])
          · exact no_steal_of_pair hk (h.num (.inl (.m 1))) (by rw [h.ctx.pref (.inl (.m 1))]; rfl)
        · have hnum : qbfNumWires Φ (liftCore (.inl (.p ⟨3, hj⟩))) = 1 := h.num (.inl (.p ⟨3, hj⟩))
          have hok := qbfSplitVertexOk hk (liftCore (.inl (.p ⟨3, hj⟩))) (by omega)
          have hbp0 : qbfPieceOf Φ k (liftCore (.inl (.p ⟨3, hj⟩))) b = 0 := by omega
          have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (liftCore (.inl (.p ⟨3, hj⟩))) ⟨0, by omega⟩ :=
            (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
          change (Sum.inl b : QBFV Φ k) ∈ qbfMidNat Φ k (liftCore (.inl (.p ⟨3, hj⟩))) 0 at hbm
          rw [h.mid (.inl (.p ⟨3, hj⟩)) 0] at hbm
          simp only [modMidNat, List.mem_append, List.mem_singleton, Sum.inl.injEq,
            inl_not_mem_padBlock, or_false] at hbm
          rcases hbm with rfl | rfl
          · exact no_steal_of_last_inl hk (h.num (.inl .o1))
              (pre := [.inl (liftCore (.inr (.inr (1, .out))))] ++ padBlock Φ k 0 ++
                [.inl (liftCore (.inl .mb1))] ++ padBlock Φ k 1) (pb := 2)
              (by rw [h.ctx.pref (.inl .o1)]; simp [modPref, List.append_assoc])
          · exact no_steal_of_pair hk (h.num (.inl (.m 2))) (by rw [h.ctx.pref (.inl (.m 2))]; rfl)
        · simp [modNumWires, forallNumWires] at hpos
      | _ => simp [modNumWires, forallNumWires] at hpos
    · exact ih (modSplitCtx_forall_body h) z hpos hb_mem hb_lt
    · simp [modNumWires] at hpos

/-- Every port vertex returned by `findPort` has `modNumWires = 0`. -/
private theorem modNumWires_of_findPort {n : ℕ} (M : Prog n) {v : Fin n} {kind : PortKind} {s : ℕ}
    {f : PortV → ModV M} (hf : findPort M v kind s = some f) (pv : PortV) :
    modNumWires M (f pv) = 0 := by
  induction M with
  | noop | fail => simp [findPort] at hf
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf
    cases hf; rfl
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind s with
    | some g => rw [h0] at hf; cases hf; exact ih0 h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind s with
      | some g => rw [h1] at hf; cases hf; exact ih1 h1
      | none => rw [h1] at hf; cases hf
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind s with
    | some g => rw [h0] at hf; cases hf; exact ih0 h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind s with
      | some g => rw [h1] at hf; cases hf; exact ih1 h1
      | none => rw [h1] at hf; cases hf
  | forallVar v' s0 s1 body ih =>
    simp only [findPort] at hf
    split_ifs at hf
    · cases hf; rfl
    · cases hf; rfl
    · cases hf; rfl
    · cases hf; rfl
    · cases hb : findPort body v kind s with
      | some g => rw [hb] at hf; cases hf; exact ih hb
      | none => rw [hb] at hf; cases hf

/-- `nonFinal_nbr_no_steal` for all core vertices of `CoreV Φ`. -/
theorem qbfNonFinal_nbr_no_steal {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (c b : CoreV Φ)
    (hpos : 0 < qbfNumWires Φ c)
    (hb_mem : (Sum.inl b : QBFV Φ k) ∈ qbfPref Φ k (.inl c))
    (hb_lt : qbfPieceOf Φ k c b < qbfNumWires Φ c) :
    qbfPieceOf Φ k b c = qbfNumWires Φ b ∧
      ∀ y : CoreV Φ, (Sum.inl y : QBFV Φ k) ∈ qbfPref Φ k (.inl b) →
        ¬ (rankOfList (qbfPref Φ k (.inl b)) (.inl c) + k ≤
           rankOfList (qbfPref Φ k (.inl b)) (.inl y)) := by
  cases c with
  | root r => simp [qbfNumWires] at hpos
  | mod u => exact mod_nonFinal_nbr_no_steal hk (compileProg Φ) (modSplitCtx_top Φ k) u b hpos hb_mem hb_lt
  | bit bv =>
    have hb0 : bv.2.val = 0 := by
      dsimp [qbfNumWires] at hpos; split_ifs at hpos with h0; exact h0; omega
    have hnum : qbfNumWires Φ (.bit bv) = 1 := by simp [qbfNumWires, hb0]
    have hok := qbfSplitVertexOk hk (.bit bv) hpos
    have hbp0 : qbfPieceOf Φ k (.bit bv) b = 0 := by omega
    have hbm : (Sum.inl b : QBFV Φ k) ∈ qbfMid Φ k (.bit bv) ⟨0, by omega⟩ :=
      (hok.mem_mid_inl_iff ⟨0, by omega⟩ b).mpr ⟨hb_mem, hbp0⟩
    change (Sum.inl b : QBFV Φ k) ∈ bitMidNat Φ k bv 0 at hbm
    unfold bitMidNat at hbm; dsimp only at hbm; rw [if_pos hb0] at hbm
    simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, or_false] at hbm
    rcases hbm with hport | hlast
    · unfold portVertList at hport
      cases hf : findPort (compileProg Φ) bv.1 .f01 0 with
      | none => rw [hf] at hport; simp at hport
      | some f =>
        rw [hf] at hport; simp only [List.mem_singleton, Sum.inl.injEq] at hport
        subst hport
        have hnw0 : qbfNumWires Φ (.mod (f .inp)) = 0 := modNumWires_of_findPort _ hf .inp
        have hpc : qbfPieceOf Φ k (.mod (f .inp)) (.bit bv) = 0 := by
          have := qbfPieceOf_le Φ k (.mod (f .inp)) (.bit bv); omega
        refine ⟨by omega, fun y hy => ?_⟩
        obtain ⟨caller, ret, hpf⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
        have hpref := hpf .inp
        dsimp only [portPref] at hpref
        have htv_eq : portTv Φ k bv.1 .f01 0 = .inl (.bit bv) := by
          unfold portTv portTvNat
          have hL : 6 ≤ bitLen Φ bv.1 := by simp [bitLen]
          congr 1; congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [hb0])))
        rw [htv_eq] at hpref
        have hnd := qbfPref_nodup Φ hk (.inl (.mod (f .inp)))
        rw [hpref] at hnd hy ⊢
        have hnot_pre : (Sum.inl (.bit bv) : QBFV Φ k) ∉ ([.inl (.mod (f .x))] ++ padBlock Φ k 0) := by
          have hsp : ([.inl (.mod (f .x))] ++ padBlock Φ k 0 ++ [.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1) =
              ([.inl (.mod (f .x))] ++ padBlock Φ k 0) ++ ([.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1) := by
            simp [List.append_assoc]
          rw [hsp] at hnd
          exact fun hm => (List.nodup_append.mp hnd).2.2 _ hm _ (by simp) rfl
        have hrc : rankOfList ([.inl (.mod (f .x))] ++ padBlock Φ k 0 ++ [.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1)
            (.inl (.bit bv)) = k + 1 := by
          have hsp : ([.inl (.mod (f .x))] ++ padBlock Φ k 0 ++ [.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1) =
              ([.inl (.mod (f .x))] ++ padBlock Φ k 0) ++ ([.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1) := by
            simp [List.append_assoc]
          rw [hsp, rankOfList_append_right hnot_pre]
          simp [rankOfList, padBlock_length]; omega
        have hy_pre : (Sum.inl y : QBFV Φ k) ∈ ([.inl (.mod (f .x))] ++ padBlock Φ k 0 ++ [.inl (.bit bv), .inl (.mod (f (.tin .d)))]) :=
          (List.mem_append.mp hy).resolve_right (inl_not_mem_padBlock y)
        have hry : rankOfList ([.inl (.mod (f .x))] ++ padBlock Φ k 0 ++ [.inl (.bit bv), .inl (.mod (f (.tin .d)))] ++ padBlock Φ k 1)
            (.inl y) ≤ k + 2 := by
          rw [rankOfList_append_left hy_pre]
          have := rankOfList_le_length hy_pre
          simp only [List.length_append, List.length_cons, List.length_nil, padBlock_length] at this
          omega
        omega
    · cases hlast
      have hL : 6 ≤ bitLen Φ bv.1 := by simp [bitLen]
      have hnw0 : qbfNumWires Φ (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩) = 0 := by
        dsimp [qbfNumWires]; rw [if_neg (by omega)]
      have hbv_eq : (⟨bv.1, ⟨0, by omega⟩⟩ : BitV Φ) = bv :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hb0.symm))
      have hpref : qbfPref Φ k (.inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩)) =
          (portVertList Φ k bv.1 .f10 0 .inp ++ padBlock Φ k 0 ++
            [.inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 2, by omega⟩⟩)]) ++
          [.inl (.bit bv)] ++ padBlock Φ k 1 := by
        change bitPref Φ k ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩ = _
        unfold bitPref; dsimp only
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl, hbv_eq]
        simp [List.append_assoc]
      exact no_steal_of_last_inl hk hnw0 hpref


/-- Helper: if `z`'s preference list contains `.inl x` where `x` is not in the explicit core
neighbors `S`, contradiction. -/
private theorem not_mem_of_ne_pair {Φ : QBF} {k : ℕ} {z x a1 a2 : CoreV Φ} {pb : Fin 4}
    (hpref : qbfPref Φ k (.inl z) = [.inl a1, .inl a2] ++ padBlock Φ k pb)
    (h1 : x ≠ a1) (h2 : x ≠ a2) :
    (Sum.inl x : QBFV Φ k) ∉ qbfPref Φ k (.inl z) := by
  rw [hpref]
  simp [inl_not_mem_padBlock, h1, h2]

/-- Helper for `portPref .inp` at index `k`: returns `some tv`. -/
private theorem portPref_inp_getElem_k {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (caller ret tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k) :
    (portPref Φ k caller ret tv tu lift .inp)[k]? = some tv := by
  dsimp only [portPref]
  have h1 : (([lift .x] ++ padBlock Φ k 0) : List (QBFV Φ k)).length = k := by
    simp [padBlock_length]; omega
  rw [show ([lift .x] ++ padBlock Φ k 0 ++ [tv, lift (.tin .d)] ++ padBlock Φ k 1) =
      ([lift .x] ++ padBlock Φ k 0) ++ ([tv, lift (.tin .d)] ++ padBlock Φ k 1) by
        simp [List.append_assoc]]
  rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
  rfl

/-- Helper for `portPref .h` at index `k`: returns `some (lift .e)`. -/
private theorem portPref_h_getElem_k {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (caller ret tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k) :
    (portPref Φ k caller ret tv tu lift .h)[k]? = some (lift .e) := by
  dsimp only [portPref]
  have h1 : (([lift .c_] ++ padBlock Φ k 0) : List (QBFV Φ k)).length = k := by
    simp [padBlock_length]; omega
  rw [show ([lift .c_] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1) =
      ([lift .c_] ++ padBlock Φ k 0) ++ ([lift .e] ++ padBlock Φ k 1) by
        simp [List.append_assoc]]
  rw [List.getElem?_append_right (by omega), h1, Nat.sub_self]
  rfl

/-- No two core neighbors of a split module vertex are adjacent to each other. -/
private theorem mod_split_triangle_free {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) {caller_c ret_c : CoreV Φ} {liftCore : ModV M → CoreV Φ}
    (h : ModSplitCtx Φ k M caller_c ret_c liftCore) (u : ModV M) (x z : CoreV Φ)
    (hpos : 0 < modNumWires M u)
    (hx : (Sum.inl x : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore u)))
    (hz : (Sum.inl z : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore u))) :
    (Sum.inl x : QBFV Φ k) ∉ qbfPref Φ k (.inl z) := by
  induction M generalizing caller_c ret_c with
  | noop | fail | port _ _ _ => simp [modNumWires] at hpos
  | seq2 m0 m1 ih0 ih1 =>
    have hinj : Function.Injective liftCore := fun a b hab => h.ctx.inj (congrArg Sum.inl hab)
    have hne_bit : ∀ w (b : BitV Φ), liftCore w ≠ .bit b :=
      fun w b hw => h.ctx.ne_bit w b (congrArg Sum.inl hw)
    rcases u with s | (w | w)
    · cases s with
      | p1 =>
        rw [h.ctx.pref (.inl .p1)] at hx hz
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
        have hm0_not : ∀ y, y = liftCore (.inr (.inl (ModV.out m0))) ∨ y = liftCore (.inl .m0) ∨
            y = liftCore (.inl .m1) ∨ y = liftCore (.inr (.inr (ModV.ent m1))) →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inl .m0))) := fun y hy =>
          not_mem_of_ne_pair (by rw [h.ctx.pref (.inl .m0)]; rfl)
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
        have hm1_not : ∀ y, y = liftCore (.inr (.inl (ModV.out m0))) ∨ y = liftCore (.inl .m0) ∨
            y = liftCore (.inl .m1) ∨ y = liftCore (.inr (.inr (ModV.ent m1))) →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inl .m1))) := fun y hy =>
          not_mem_of_ne_pair (by rw [h.ctx.pref (.inl .m1)]; rfl)
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
        have hcross : (Sum.inl (liftCore (.inr (.inr (ModV.ent m1)))) : QBFV Φ k) ∉
            qbfPref Φ k (.inl (liftCore (.inr (.inl (ModV.out m0))))) := by
          intro hmem
          have hctx0 := modCtx_seq0 h.ctx
          rw [hctx0.pref (ModV.out m0)] at hmem
          rcases mem_modPref_range m0 _ _ _ hmem ⟨_, rfl⟩ with e | e | ⟨b, e⟩ | ⟨_, e⟩
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
          · exact absurd (Sum.inl.inj e) (hne_bit _ b)
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
        rcases hz with rfl | rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl | rfl
          · exact qbfPref_irrefl Φ hk _
          · intro hmem; exact hm0_not _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm1_not _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · exact hcross
        · exact hm0_not x hx
        · exact hm1_not x hx
        · rcases hx with rfl | rfl | rfl | rfl
          · intro hmem; exact hcross (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm0_not _ (Or.inr (Or.inr (Or.inr rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm1_not _ (Or.inr (Or.inr (Or.inr rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · exact qbfPref_irrefl Φ hk _
      | _ => simp [modNumWires, seqNumWires] at hpos
    · exact ih0 (modSplitCtx_seq0 h) w hpos hx hz
    · exact ih1 (modSplitCtx_seq1 h) w hpos hx hz
  | choice m0 m1 ih0 ih1 =>
    have hinj : Function.Injective liftCore := fun a b hab => h.ctx.inj (congrArg Sum.inl hab)
    have hne_ret : ∀ w, liftCore w ≠ ret_c := fun w hw => h.ctx.ne_ret w (congrArg Sum.inl hw)
    have hne_cal : ∀ w, liftCore w ≠ caller_c := fun w hw => h.ctx.ne_caller w (congrArg Sum.inl hw)
    have hne_bit : ∀ w (b : BitV Φ), liftCore w ≠ .bit b :=
      fun w b hw => h.ctx.ne_bit w b (congrArg Sum.inl hw)
    rcases u with c | (w | w)
    · cases c with
      | inp =>
        rw [h.ctx.pref (.inl .inp)] at hx hz
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
        have hent_not : ∀ y, y = liftCore (.inl .ent) ∨ y = liftCore (.inl .m) ∨
            y = liftCore (.inr (.inl (ModV.ent m0))) ∨ y = liftCore (.inr (.inr (ModV.ent m1))) →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inl .ent))) := by
          intro y hy hmem
          rw [h.ctx.pref (.inl .ent)] at hmem
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            inl_not_mem_padBlock, Sum.inl.injEq, or_false] at hmem
          rcases hy with rfl | rfl | rfl | rfl <;> rcases hmem with h1 | h1
          · exact hne_cal _ h1
          · exact hinj.ne (by intro hh; cases hh) h1
          · exact hne_cal _ h1
          · exact hinj.ne (by intro hh; cases hh) h1
          · exact hne_cal _ h1
          · exact hinj.ne (by intro hh; cases hh) h1
          · exact hne_cal _ h1
          · exact hinj.ne (by intro hh; cases hh) h1
        have hm_not : ∀ y, y = liftCore (.inl .ent) ∨ y = liftCore (.inl .m) ∨
            y = liftCore (.inr (.inl (ModV.ent m0))) ∨ y = liftCore (.inr (.inr (ModV.ent m1))) →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inl .m))) := fun y hy =>
          not_mem_of_ne_pair (by rw [h.ctx.pref (.inl .m)]; rfl)
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
            (by rcases hy with rfl | rfl | rfl | rfl <;> exact hinj.ne (by intro hh; cases hh))
        have hcross : (Sum.inl (liftCore (.inr (.inr (ModV.ent m1)))) : QBFV Φ k) ∉
            qbfPref Φ k (.inl (liftCore (.inr (.inl (ModV.ent m0))))) := by
          intro hmem
          have hctx0 := modCtx_choice0 h.ctx
          rw [hctx0.pref (ModV.ent m0)] at hmem
          rcases mem_modPref_range m0 _ _ _ hmem ⟨_, rfl⟩ with e | e | ⟨b, e⟩ | ⟨_, e⟩
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
          · exact absurd (Sum.inl.inj e) (hne_bit _ b)
          · exact absurd (Sum.inl.inj e) (hinj.ne (by intro hh; cases hh))
        rcases hz with rfl | rfl | rfl | rfl
        · exact hent_not x hx
        · exact hm_not x hx
        · rcases hx with rfl | rfl | rfl | rfl
          · intro hmem; exact hent_not _ (Or.inr (Or.inr (Or.inl rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm_not _ (Or.inr (Or.inr (Or.inl rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · exact qbfPref_irrefl Φ hk _
          · exact hcross
        · rcases hx with rfl | rfl | rfl | rfl
          · intro hmem; exact hent_not _ (Or.inr (Or.inr (Or.inr rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm_not _ (Or.inr (Or.inr (Or.inr rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hcross (qbfPref_symm Φ hk _ _ hmem)
          · exact qbfPref_irrefl Φ hk _
      | out =>
        rw [h.ctx.pref (.inl .out)] at hx hz
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
        have hm_not : ∀ y, y = liftCore (.inr (.inl (ModV.out m0))) ∨
            y = liftCore (.inr (.inr (ModV.out m1))) ∨ y = liftCore (.inl .m) ∨ y = ret_c →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inl .m))) := fun y hy =>
          not_mem_of_ne_pair (by rw [h.ctx.pref (.inl .m)]; rfl)
            (by rcases hy with rfl | rfl | rfl | rfl
                · exact hinj.ne (by intro hh; cases hh)
                · exact hinj.ne (by intro hh; cases hh)
                · exact hinj.ne (by intro hh; cases hh)
                · exact (hne_ret _).symm)
            (by rcases hy with rfl | rfl | rfl | rfl
                · exact hinj.ne (by intro hh; cases hh)
                · exact hinj.ne (by intro hh; cases hh)
                · exact hinj.ne (by intro hh; cases hh)
                · exact (hne_ret _).symm)
        have hm0_not : ∀ y, y = liftCore (.inr (.inr (ModV.out m1))) ∨ y = ret_c →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore (.inr (.inl (ModV.out m0))))) := by
          intro y hy hmem
          have hctx0 := modCtx_choice0 h.ctx
          rw [hctx0.pref (ModV.out m0)] at hmem
          rcases mem_modPref_range m0 _ _ _ hmem ⟨_, rfl⟩ with e | e | ⟨b, e⟩ | ⟨_, e⟩
          · rcases hy with rfl | rfl
            · exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj e)
            · exact (hne_ret _).symm (Sum.inl.inj e)
          · rcases hy with rfl | rfl
            · exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj e)
            · exact (hne_ret _).symm (Sum.inl.inj e)
          · rcases hy with rfl | rfl
            · exact hne_bit _ b (Sum.inl.inj e)
            · exact h.ret_ne_bit b (Sum.inl.inj e)
          · rcases hy with rfl | rfl
            · exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj e)
            · exact (hne_ret _).symm (Sum.inl.inj e)
        have hm1_ret_not : (Sum.inl ret_c : QBFV Φ k) ∉
            qbfPref Φ k (.inl (liftCore (.inr (.inr (ModV.out m1))))) := by
          intro hmem
          have hctx1 := modCtx_choice1 h.ctx
          rw [hctx1.pref (ModV.out m1)] at hmem
          rcases mem_modPref_range m1 _ _ _ hmem ⟨_, rfl⟩ with e | e | ⟨b, e⟩ | ⟨_, e⟩
          · exact (hne_ret _).symm (Sum.inl.inj e)
          · exact (hne_ret _).symm (Sum.inl.inj e)
          · exact h.ret_ne_bit b (Sum.inl.inj e)
          · exact (hne_ret _).symm (Sum.inl.inj e)
        rcases hz with rfl | rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl | rfl
          · exact qbfPref_irrefl Φ hk _
          · exact hm0_not _ (Or.inl rfl)
          · intro hmem; exact hm_not _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · exact hm0_not _ (Or.inr rfl)
        · rcases hx with rfl | rfl | rfl | rfl
          · intro hmem; exact hm0_not _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · exact qbfPref_irrefl Φ hk _
          · intro hmem; exact hm_not _ (Or.inr (Or.inl rfl)) (qbfPref_symm Φ hk _ _ hmem)
          · exact hm1_ret_not
        · exact hm_not x hx
        · rcases hx with rfl | rfl | rfl | rfl
          · intro hmem; exact hm0_not _ (Or.inr rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm1_ret_not (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hm_not _ (Or.inr (Or.inr (Or.inr rfl))) (qbfPref_symm Φ hk _ _ hmem)
          · exact qbfPref_irrefl Φ hk _
      | _ => simp [modNumWires, choiceNumWires] at hpos
    · exact ih0 (modSplitCtx_choice0 h) w hpos hx hz
    · exact ih1 (modSplitCtx_choice1 h) w hpos hx hz
  | forallVar v s0 s1 body ih =>
    have hinj : Function.Injective liftCore := fun a b hab => h.ctx.inj (congrArg Sum.inl hab)
    rcases u with f | (w | ⟨i, pv⟩)
    · cases f with
      | be =>
        rw [h.ctx.pref (.inl .be)] at hx hz
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
        have hcheck : ∀ z_v : ModV (.forallVar v s0 s1 body),
            (z_v = .inl .mbt ∨ z_v = .inl .mb0 ∨ z_v = .inl .mb1 ∨
             z_v = .inr (.inr (0, .ent)) ∨ z_v = .inr (.inr (1, .ent))) →
            ∀ y, (y = liftCore (.inr (.inl (ModV.out body))) ∨ y = liftCore (.inl .mbt) ∨
                  y = liftCore (.inl .mb0) ∨ y = liftCore (.inl .mb1) ∨
                  y = liftCore (.inr (.inr (0, .ent))) ∨ y = liftCore (.inr (.inr (1, .ent)))) →
            (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (liftCore z_v)) := by
          intro z_v hzv y hy hmem
          rw [h.ctx.pref z_v] at hmem
          rcases hzv with rfl | rfl | rfl | rfl | rfl <;>
          · simp only [modPref, portPref, List.mem_append, List.mem_cons, List.not_mem_nil,
              inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hmem
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
            · repeat (rcases hmem with e | hmem; · exact hinj.ne (by intro hh; cases hh) e)
              exact hinj.ne (by intro hh; cases hh) hmem
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact qbfPref_irrefl Φ hk _
          · intro hmem; exact hcheck _ (Or.inl rfl) _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hcheck _ (Or.inr (Or.inl rfl)) _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hcheck _ (Or.inr (Or.inr (Or.inl rfl))) _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hcheck _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
          · intro hmem; exact hcheck _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _ (Or.inl rfl) (qbfPref_symm Φ hk _ _ hmem)
        · exact hcheck _ (Or.inl rfl) x hx
        · exact hcheck _ (Or.inr (Or.inl rfl)) x hx
        · exact hcheck _ (Or.inr (Or.inr (Or.inl rfl))) x hx
        · exact hcheck _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x hx
        · exact hcheck _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) x hx
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j
        · simp [modNumWires, forallNumWires] at hpos
        · rw [h.ctx.pref (.inl (.p ⟨1, hj⟩))] at hx hz
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
          intro hmem
          rcases hz with rfl | rfl | rfl | rfl <;>
          · rw [h.ctx.pref _] at hmem
            simp only [modPref, portPref, List.mem_append, List.mem_cons, List.not_mem_nil,
              inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hmem
            rcases hx with rfl | rfl | rfl | rfl <;>
            · repeat (rcases hmem with e | hmem; · exact hinj.ne (by intro hh; cases hh) e)
              exact hinj.ne (by intro hh; cases hh) hmem
        · rw [h.ctx.pref (.inl (.p ⟨2, hj⟩))] at hx hz
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
          intro hmem
          rcases hz with rfl | rfl | rfl | rfl <;>
          · rw [h.ctx.pref _] at hmem
            simp only [modPref, portPref, List.mem_append, List.mem_cons, List.not_mem_nil,
              inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hmem
            rcases hx with rfl | rfl | rfl | rfl <;>
            · repeat (rcases hmem with e | hmem; · exact hinj.ne (by intro hh; cases hh) e)
              exact hinj.ne (by intro hh; cases hh) hmem
        · rw [h.ctx.pref (.inl (.p ⟨3, hj⟩))] at hx hz
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hx hz
          intro hmem
          rcases hz with rfl | rfl | rfl | rfl <;>
          · rw [h.ctx.pref _] at hmem
            simp only [modPref, portPref, List.mem_append, List.mem_cons, List.not_mem_nil,
              inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hmem
            rcases hx with rfl | rfl | rfl | rfl <;>
            · repeat (rcases hmem with e | hmem; · exact hinj.ne (by intro hh; cases hh) e)
              exact hinj.ne (by intro hh; cases hh) hmem
        · simp [modNumWires, forallNumWires] at hpos
      | _ => simp [modNumWires, forallNumWires] at hpos
    · exact ih (modSplitCtx_forall_body h) w hpos hx hz
    · simp [modNumWires] at hpos

/-- `split_triangle_free` for all core vertices of `CoreV Φ`. -/
theorem qbfSplit_triangle_free {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) (c x z : CoreV Φ)
    (hpos : 0 < qbfNumWires Φ c)
    (hx : (Sum.inl x : QBFV Φ k) ∈ qbfPref Φ k (.inl c))
    (hz : (Sum.inl z : QBFV Φ k) ∈ qbfPref Φ k (.inl c)) :
    (Sum.inl x : QBFV Φ k) ∉ qbfPref Φ k (.inl z) := by
  cases c with
  | root r => simp [qbfNumWires] at hpos
  | mod u => exact mod_split_triangle_free hk (compileProg Φ) (modSplitCtx_top Φ k) u x z hpos hx hz
  | bit bv =>
    have hb0 : bv.2.val = 0 := by
      dsimp [qbfNumWires] at hpos; split_ifs at hpos with h0; exact h0; omega
    have hL : 6 ≤ bitLen Φ bv.1 := by simp [bitLen]
    change (Sum.inl x : QBFV Φ k) ∈ bitPref Φ k bv at hx
    change (Sum.inl z : QBFV Φ k) ∈ bitPref Φ k bv at hz
    unfold bitPref at hx hz; dsimp only at hx hz
    rw [dif_pos hb0] at hx hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      inl_not_mem_padBlock, or_false, or_assoc] at hx hz
    have hpv_mem : ∀ {kind : PortKind} {s : ℕ} {pv : PortV} {y : CoreV Φ},
        (Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 kind s pv →
        ∃ f, findPort (compileProg Φ) bv.1 kind s = some f ∧ y = .mod (f pv) := by
      intro kind s pv y hm
      unfold portVertList at hm
      cases hf : findPort (compileProg Φ) bv.1 kind s with
      | none => rw [hf] at hm; simp at hm
      | some f =>
        rw [hf] at hm; simp only [List.mem_singleton, Sum.inl.injEq] at hm
        exact ⟨f, rfl, hm⟩
    have h_f01_ne_f10_inp : ∀ {f g},
        findPort (compileProg Φ) bv.1 .f01 0 = some f →
        findPort (compileProg Φ) bv.1 .f10 0 = some g →
        f .inp ≠ g .inp := by
      intro f g hf hg heq
      obtain ⟨cf, rf, hpf⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
      obtain ⟨cg, rg, hpg⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hq : qbfPref Φ k (.inl (.mod (f .inp))) = qbfPref Φ k (.inl (.mod (g .inp))) := by
        rw [heq]
      rw [hpf .inp, hpg .inp] at hq
      have hk_eq := congrArg (fun l => l[k]?) hq
      dsimp only at hk_eq
      rw [portPref_inp_getElem_k hk, portPref_inp_getElem_k hk] at hk_eq
      have htv : portTv Φ k bv.1 .f01 0 = portTv Φ k bv.1 .f10 0 := Option.some.inj hk_eq
      unfold portTv portTvNat at htv
      have hval := congrArg (fun p : QBFV Φ k => match p with | .inl (.bit b) => b.2.val | _ => 99) htv
      dsimp only at hval
      simp only [Nat.zero_mod, bitLen,
        Nat.mod_eq_of_lt (by omega : 4 * numReads Φ bv.1 + 5 < 4 * numReads Φ bv.1 + 6)] at hval
      omega
    have h_inp_ne_c : ∀ {k1 k2 : PortKind} {f g},
        findPort (compileProg Φ) bv.1 k1 0 = some f →
        findPort (compileProg Φ) bv.1 k2 0 = some g →
        f .inp ≠ g .c_ := by
      intro k1 k2 f g hf hg heq
      obtain ⟨cf, rf, hpf⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
      obtain ⟨cg, rg, hpg⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hq : qbfPref Φ k (.inl (.mod (f .inp))) = qbfPref Φ k (.inl (.mod (g .c_))) := by
        rw [heq]
      rw [hpf .inp, hpg .c_] at hq
      have hhd := congrArg List.head? hq
      simp [portPref, portTu] at hhd
    have h_c01_ne_c10 : ∀ {f g},
        findPort (compileProg Φ) bv.1 .f01 0 = some f →
        findPort (compileProg Φ) bv.1 .f10 0 = some g →
        f .c_ ≠ g .c_ := by
      intro f g hf hg heq
      obtain ⟨cf, rf, hpf⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
      obtain ⟨cg, rg, hpg⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hq : qbfPref Φ k (.inl (.mod (f .c_))) = qbfPref Φ k (.inl (.mod (g .c_))) := by
        rw [heq]
      rw [hpf .c_, hpg .c_] at hq
      have hhd := congrArg List.head? hq
      simp only [portPref, List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      unfold portTu portTuNat at hhd
      have hval := congrArg (fun p : QBFV Φ k => match p with | .inl (.bit b) => b.2.val | _ => 99) hhd
      dsimp only at hval
      simp only [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < bitLen Φ bv.1)] at hval
      omega
    have h_inp_ne_h : ∀ {k1 k2 : PortKind} {f g},
        findPort (compileProg Φ) bv.1 k1 0 = some f →
        findPort (compileProg Φ) bv.1 k2 0 = some g →
        f .inp ≠ g .h := by
      intro k1 k2 f g hf hg heq
      obtain ⟨cf, rf, hpf⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hf
      obtain ⟨cg, rg, hpg⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      have hq : qbfPref Φ k (.inl (.mod (f .inp))) = qbfPref Φ k (.inl (.mod (g .h))) := by
        rw [heq]
      rw [hpf .inp, hpg .h] at hq
      have hk_eq := congrArg (fun l => l[k]?) hq
      dsimp only at hk_eq
      rw [portPref_inp_getElem_k hk, portPref_h_getElem_k hk] at hk_eq
      have htv : portTv Φ k bv.1 k1 0 = .inl (.mod (g .e)) := Option.some.inj hk_eq
      simp [portTv] at htv
    have hlast_not : ∀ y,
        ((Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f01 0 .inp ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f10 0 .c_) →
        (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩)) := by
      intro y hy hmem
      change (Sum.inl y : QBFV Φ k) ∈ bitPref Φ k ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩ at hmem
      unfold bitPref at hmem; dsimp only at hmem
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        inl_not_mem_padBlock, Sum.inl.injEq, or_false] at hmem
      rcases hy with hy1 | hy2 | hy3 | hy4
      · obtain ⟨f, hf, rfl⟩ := hpv_mem hy1
        rcases hmem with hm1 | hm2 | hm3
        · obtain ⟨g, hg, he⟩ := hpv_mem hm1
          exact h_f01_ne_f10_inp hf hg (CoreV.mod.inj he)
        · cases hm2
        · cases hm3
      · cases hy2
        rcases hmem with hm1 | hm2 | hm3
        · obtain ⟨g, _, he⟩ := hpv_mem hm1; cases he
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm2); simp at hv; omega
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm3); simp at hv; omega
      · cases hy3
        rcases hmem with hm1 | hm2 | hm3
        · obtain ⟨g, _, he⟩ := hpv_mem hm1; cases he
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm2); simp at hv; omega
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm3); simp at hv
      · obtain ⟨g, hg, rfl⟩ := hpv_mem hy4
        rcases hmem with hm1 | hm2 | hm3
        · obtain ⟨f, hf, he⟩ := hpv_mem hm1
          exact (h_inp_ne_c hf hg).symm (CoreV.mod.inj he)
        · cases hm2
        · cases hm3
    have hone_not : ∀ y,
        ((Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f01 0 .inp ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f10 0 .c_) →
        (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (.bit ⟨bv.1, ⟨1, by omega⟩⟩)) := by
      intro y hy hmem
      change (Sum.inl y : QBFV Φ k) ∈ bitPref Φ k ⟨bv.1, ⟨1, by omega⟩⟩ at hmem
      unfold bitPref at hmem; dsimp only at hmem
      rw [dif_neg (by omega), dif_pos rfl] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        inl_not_mem_padBlock, Sum.inl.injEq, or_false, or_assoc] at hmem
      rcases hy with hy1 | hy2 | hy3 | hy4
      · obtain ⟨f, hf, rfl⟩ := hpv_mem hy1
        rcases hmem with hm1 | hm2 | hm3
        · cases hm1
        · cases hm2
        · obtain ⟨g, hg, he⟩ := hpv_mem hm3
          exact h_inp_ne_c hf hg (CoreV.mod.inj he)
      · cases hy2
        rcases hmem with hm1 | hm2 | hm3
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm1); simp at hv; omega
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm2); simp at hv; omega
        · obtain ⟨g, _, he⟩ := hpv_mem hm3; cases he
      · cases hy3
        rcases hmem with hm1 | hm2 | hm3
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm1); simp at hv
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm2); simp at hv
        · obtain ⟨g, _, he⟩ := hpv_mem hm3; cases he
      · obtain ⟨g, hg, rfl⟩ := hpv_mem hy4
        rcases hmem with hm1 | hm2 | hm3
        · cases hm1
        · cases hm2
        · obtain ⟨f, hf, he⟩ := hpv_mem hm3
          exact (h_c01_ne_c10 hf hg).symm (CoreV.mod.inj he)
    have hc10_not : ∀ g, findPort (compileProg Φ) bv.1 .f10 0 = some g →
        ∀ y,
        ((Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f01 0 .inp ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨bitLen Φ bv.1 - 1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) = .inl (.bit ⟨bv.1, ⟨1, by omega⟩⟩) ∨
          (Sum.inl y : QBFV Φ k) ∈ portVertList Φ k bv.1 .f10 0 .c_) →
        (Sum.inl y : QBFV Φ k) ∉ qbfPref Φ k (.inl (.mod (g .c_))) := by
      intro g hg y hy hmem
      obtain ⟨cg, rg, hpg⟩ := findPort_pref (compileProg Φ) (modCtx_top Φ k) hg
      rw [hpg .c_] at hmem
      simp only [portPref, portTu, portTuNat, List.mem_append, List.mem_cons, List.not_mem_nil,
        inl_not_mem_padBlock, Sum.inl.injEq, or_false] at hmem
      rcases hy with hy1 | hy2 | hy3 | hy4
      · obtain ⟨f, hf, rfl⟩ := hpv_mem hy1
        rcases hmem with hm1 | hm2
        · cases hm1
        · exact h_inp_ne_h hf hg (CoreV.mod.inj hm2)
      · cases hy2
        rcases hmem with hm1 | hm2
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm1)
          simp at hv; omega
        · cases hm2
      · cases hy3
        rcases hmem with hm1 | hm2
        · have hv := congrArg (fun b : BitV Φ => b.2.val) (CoreV.bit.inj hm1)
          simp at hv
        · cases hm2
      · obtain ⟨g', hg', rfl⟩ := hpv_mem hy4
        rw [hg] at hg'; cases hg'
        exact qbfPref_irrefl Φ hk _ (by
          rw [hpg .c_]; simp only [portPref, portTu, portTuNat, List.mem_append, List.mem_cons,
            List.not_mem_nil, inl_not_mem_padBlock, Sum.inl.injEq, or_false]; exact hmem)
    rcases hz with hz1 | hz2 | hz3 | hz4
    · rcases hx with hx1 | hx2 | hx3 | hx4
      · obtain ⟨f1, hf1, rfl⟩ := hpv_mem hx1
        obtain ⟨f2, hf2, rfl⟩ := hpv_mem hz1
        rw [hf1] at hf2; cases hf2
        exact qbfPref_irrefl Φ hk _
      · cases hx2
        intro hmem; exact hlast_not _ (Or.inl hz1) (qbfPref_symm Φ hk _ _ hmem)
      · cases hx3
        intro hmem; exact hone_not _ (Or.inl hz1) (qbfPref_symm Φ hk _ _ hmem)
      · obtain ⟨g, hg, rfl⟩ := hpv_mem hx4
        intro hmem; exact hc10_not g hg _ (Or.inl hz1) (qbfPref_symm Φ hk _ _ hmem)
    · cases hz2
      exact hlast_not x hx
    · cases hz3
      exact hone_not x hx
    · obtain ⟨g, hg, rfl⟩ := hpv_mem hz4
      exact hc10_not g hg x hx

end NonFinalAndTriangleFree

section CrossGapAndAssembly

/-- Structural property on a module `M`: no `forallVar` sub-module ever has
`μ.val (be) = mb1 ∧ μ.val (mb0) = mb0`. -/
private def ModNoBeCross {Φ : QBF} {k : ℕ} :
    (M : Prog Φ.qprefix.length) → (ModV M → CoreV Φ) → Matching (QBFV Φ k) → Prop
  | .noop, _, _ => True
  | .fail, _, _ => True
  | .port _ _ _, _, _ => True
  | .seq2 m0 m1, liftCore, μ =>
      ModNoBeCross m0 (fun z => liftCore (.inr (.inl z))) μ ∧
      ModNoBeCross m1 (fun z => liftCore (.inr (.inr z))) μ
  | .choice m0 m1, liftCore, μ =>
      ModNoBeCross m0 (fun z => liftCore (.inr (.inl z))) μ ∧
      ModNoBeCross m1 (fun z => liftCore (.inr (.inr z))) μ
  | .forallVar _ _ _ body, liftCore, μ =>
      ¬ (μ.val (.inl (liftCore (.inl .be))) = .inl (liftCore (.inl .mb1)) ∧
         μ.val (.inl (liftCore (.inl .mb0))) = .inl (liftCore (.inl .mb0))) ∧
      ModNoBeCross body (fun z => liftCore (.inr (.inl z))) μ

private theorem modNoBeCross_of_quiet {Φ : QBF} {k : ℕ}
    (M : Prog Φ.qprefix.length) {liftCore : ModV M → CoreV Φ} {div : Option (PortId Φ)}
    {a : Fin Φ.qprefix.length → Bool} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hq : ModQuietDiv Φ k M (fun z => .inl (liftCore z)) div a τ μ)
    (hinj : Function.Injective liftCore) :
    ModNoBeCross M liftCore μ := by
  induction M with
  | noop | fail | port _ _ _ => trivial
  | seq2 m0 m1 ih0 ih1 =>
    refine ⟨ih0 hq.2.2.2.1 (fun _ _ h => ?_), ih1 hq.2.2.2.2 (fun _ _ h => ?_)⟩
    · have := hinj h; cases this; rfl
    · have := hinj h; cases this; rfl
  | choice m0 m1 ih0 ih1 =>
    refine ⟨ih0 hq.2.2.1 (fun _ _ h => ?_), ih1 hq.2.2.2 (fun _ _ h => ?_)⟩
    · have := hinj h; cases this; rfl
    · have := hinj h; cases this; rfl
  | forallVar v s0 s1 body ih =>
    rcases hq with ⟨_, _, _, _, _, _, _, _, hmb0, _, hbody, _⟩
    refine ⟨?_, ih hbody (fun _ _ h => by have := hinj h; cases this; rfl)⟩
    rintro ⟨_, hbad⟩
    rw [hmb0] at hbad
    exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbad)

private theorem modNoBeCross_of_returned {Φ : QBF} {k : ℕ}
    (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {liftCore : ModV M → CoreV Φ}
    {a_in a : Fin Φ.qprefix.length → Bool} {μ : Matching (QBFV Φ k)}
    (hr : ModReturned Φ k M caller ret (fun z => .inl (liftCore z)) a_in a μ)
    (hinj : Function.Injective liftCore) :
    ModNoBeCross M liftCore μ := by
  cases M with
  | noop | fail | port _ _ _ => trivial
  | seq2 m0 m1 =>
    refine ⟨modNoBeCross_of_quiet m0 hr.2.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl),
      modNoBeCross_of_quiet m1 hr.2.2.2.2.2.2 (fun _ _ h => by have := hinj h; cases this; rfl)⟩
  | choice m0 m1 =>
    refine ⟨modNoBeCross_of_quiet m0 hr.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl),
      modNoBeCross_of_quiet m1 hr.2.2.2.2.2 (fun _ _ h => by have := hinj h; cases this; rfl)⟩
  | forallVar v s0 s1 body =>
    rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, hmb0, _, hbody, _⟩
    refine ⟨?_, modNoBeCross_of_quiet body hbody (fun _ _ h => by have := hinj h; cases this; rfl)⟩
    rintro ⟨_, hbad⟩
    rw [hmb0] at hbad
    exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbad)

private theorem modNoBeCross_of_unwind {Φ : QBF} {k : ℕ}
    (M : Prog Φ.qprefix.length) {ret : QBFV Φ k} {liftCore : ModV M → CoreV Φ}
    {div : Option (PortId Φ)} {a_in a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (hu : ModUnwind Φ k M ret (fun z => .inl (liftCore z)) div a_in a br τ μ)
    (hinj : Function.Injective liftCore) :
    ModNoBeCross M liftCore μ := by
  cases M with
  | noop | fail | port _ _ _ => trivial
  | seq2 m0 m1 =>
    refine ⟨modNoBeCross_of_quiet m0 hu.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl),
      modNoBeCross_of_quiet m1 hu.2.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl)⟩
  | choice m0 m1 =>
    refine ⟨modNoBeCross_of_quiet m0 hu.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl),
      modNoBeCross_of_quiet m1 hu.2.2.2.2.2.1 (fun _ _ h => by have := hinj h; cases this; rfl)⟩
  | forallVar v s0 s1 body =>
    rcases hu with ⟨_, _, _, _, _, hdisp, hbody, _⟩
    refine ⟨?_, modNoBeCross_of_quiet body hbody (fun _ _ h => by have := hinj h; cases this; rfl)⟩
    rintro ⟨_, hbad⟩
    rw [hdisp.2.2.1] at hbad
    exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbad)

private theorem modNoBeCross_of_active {Φ : QBF} {k : ℕ}
    (M : Prog Φ.qprefix.length) {caller ret : QBFV Φ k} {liftCore : ModV M → CoreV Φ}
    {div : Option (PortId Φ)} {a_in a : Fin Φ.qprefix.length → Bool}
    {br : Option (BitReq Φ)} {τ : QBFV Φ k} {μ : Matching (QBFV Φ k)}
    (ha : ModActive Φ k M caller ret (fun z => .inl (liftCore z)) div a_in a br τ μ)
    (hinj : Function.Injective liftCore) :
    ModNoBeCross M liftCore μ := by
  induction M generalizing caller ret a_in with
  | noop | fail | port _ _ _ => trivial
  | seq2 m0 m1 ih0 ih1 =>
    have hinj0 : Function.Injective (fun z => liftCore (.inr (.inl z))) :=
      fun _ _ h => by have := hinj h; cases this; rfl
    have hinj1 : Function.Injective (fun z => liftCore (.inr (.inr z))) :=
      fun _ _ h => by have := hinj h; cases this; rfl
    rcases ha.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact ⟨modNoBeCross_of_quiet m0 h1.2.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h1.2.2.2.2.2.2.2.2 hinj1⟩
    · exact ⟨ih0 h2.2.2.2.1 hinj0, modNoBeCross_of_quiet m1 h2.2.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_returned m0 h3.2.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h3.2.2.2.2.2.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_unwind m0 h4.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h4.2.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h5.2.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h5.2.2.2.2.2.2.2.2 hinj1⟩
    · obtain ⟨_, _, ha1⟩ := h6.2.2.2.2
      exact ⟨modNoBeCross_of_quiet m0 h6.2.2.2.1 hinj0, ih1 ha1 hinj1⟩
    · rcases h7 with ⟨_, _, _, _, _, _, _, hq0, _, _, hr1⟩
      exact ⟨modNoBeCross_of_quiet m0 hq0 hinj0, modNoBeCross_of_returned m1 hr1 hinj1⟩
    · obtain ⟨_, _, hu1⟩ := h8.2.2.2.2
      exact ⟨modNoBeCross_of_quiet m0 h8.2.2.2.1 hinj0,
        modNoBeCross_of_unwind m1 hu1 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h9.2.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h9.2.2.2.2.2.2.2.2 hinj1⟩
  | choice m0 m1 ih0 ih1 =>
    have hinj0 : Function.Injective (fun z => liftCore (.inr (.inl z))) :=
      fun _ _ h => by have := hinj h; cases this; rfl
    have hinj1 : Function.Injective (fun z => liftCore (.inr (.inr z))) :=
      fun _ _ h => by have := hinj h; cases this; rfl
    rcases ha.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact ⟨modNoBeCross_of_quiet m0 h1.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h1.2.2.2.2.2.2.2 hinj1⟩
    · exact ⟨ih0 h2.2.2.1 hinj0, modNoBeCross_of_quiet m1 h2.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_returned m0 h3.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h3.2.2.2.2.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_unwind m0 h4.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h4.2.2.2 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h5.2.2.2 hinj0, ih1 h5.2.2.1 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h6.2.2.2.2.2.2.2 hinj0,
        modNoBeCross_of_returned m1 h6.2.2.2.2.2.2.1 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h7.2.2.2 hinj0,
        modNoBeCross_of_unwind m1 h7.2.2.1 hinj1⟩
    · exact ⟨modNoBeCross_of_quiet m0 h8.2.2.2.2.2.2.1 hinj0,
        modNoBeCross_of_quiet m1 h8.2.2.2.2.2.2.2 hinj1⟩
  | forallVar v s0 s1 body ih =>
    have hinjb : Function.Injective (fun z => liftCore (.inr (.inl z))) :=
      fun _ _ h => by have := hinj h; cases this; rfl
    have hne_mb0_o0 : (Sum.inl (liftCore (.inl .o0)) : QBFV Φ k) ≠ .inl (liftCore (.inl .mb0)) :=
      fun e => hinj.ne (by intro hh; cases hh) (Sum.inl.inj e)
    rcases ha.2.2 with h1 | h2 | h3 | h4 | h5
    · refine ⟨?_, modNoBeCross_of_quiet body h1.2.2.2.2.2.2.2.2.2.2.1 hinjb⟩
      rintro ⟨_, hbad⟩; rw [h1.2.2.2.2.2.1.2.2.1] at hbad; exact hne_mb0_o0 hbad
    · -- Stage 0: `ForallDispStage` with `mbm = .mb0, mbo = .mb1, oo = .o1`
      rcases h2.2.2.2.2.2.2 with ⟨_, _, hleft⟩ | ⟨_, _, _, _, _, hqAll, hright⟩
      · rcases hleft with s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10
        · refine ⟨?_, modNoBeCross_of_quiet body s1.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s1.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, ih s2.2.2.2.2.2.2 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_returned body s3.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s3.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_unwind body s4.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s4.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s5.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s5.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s6.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s6.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s7.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s7.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s8.2.2.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨hbe, _⟩; rw [s8.2.2.2.2.2.1] at hbe
          exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
        · refine ⟨?_, modNoBeCross_of_quiet body s9.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨hbe, _⟩; rw [s9.2.1] at hbe
          exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
        · refine ⟨?_, modNoBeCross_of_quiet body s10.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨hbe, _⟩; rw [s10.2.2.2.2.2.1] at hbe
          exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
      · refine ⟨?_, modNoBeCross_of_quiet body hqAll.1 hinjb⟩
        rintro ⟨hbe, _⟩
        rcases hright with r1 | r2 | r3 | r4
        · rw [r1.2.2.2.2] at hbe; exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
        · rw [r2.2.2.2.2] at hbe; exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
        · rw [r3.2.2.2.2] at hbe; exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
        · have hmbt : μ.val (.inl (liftCore (.inl .mbt))) = .inl (liftCore (.inl .be)) := r4.2.2.2.2
          have hbe' : μ.val (.inl (liftCore (.inl .be))) = .inl (liftCore (.inl .mbt)) := by
            rw [← hmbt, μ.2]
          rw [hbe'] at hbe; exact hinj.ne (by intro hh; cases hh) (Sum.inl.inj hbe)
    · rcases h3 with ⟨hdisp, _, _, _, _, _, _, h3r⟩
      refine ⟨fun ⟨_, hbad⟩ => by rw [hdisp.2.2.1] at hbad; exact hne_mb0_o0 hbad, ?_⟩
      rcases h3r with t1 | t2 | t3 | t4 | t5
      · exact modNoBeCross_of_quiet body t1.2.2.2.2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t3.2.2.2.2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t4.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t5.2.2.2.2.2.2.1 hinjb
    · -- Stage 2: `ForallDispStage` with `mbm = .mb1, mbo = .mb0, oo = .o0`
      rcases h4 with ⟨_, _, _, _, _, _, hstage⟩
      rcases hstage.2.2.2 with ⟨_, _, hleft⟩ | ⟨_, _, _, _, hmb0, hqAll, _⟩
      · rcases hleft with s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10
        · refine ⟨?_, modNoBeCross_of_quiet body s1.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s1.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, ih s2.2.2.2.2.2.2 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_returned body s3.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s3.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_unwind body s4.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s4.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s5.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s5.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s6.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s6.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s7.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s7.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s8.2.2.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s8.2.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s9.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s9.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
        · refine ⟨?_, modNoBeCross_of_quiet body s10.2.2.2.2.2.2.2.2.1 hinjb⟩
          rintro ⟨_, hbad⟩; rw [s10.2.2.2.2.2.2.1] at hbad; exact hne_mb0_o0 hbad
      · refine ⟨?_, modNoBeCross_of_quiet body hqAll.1 hinjb⟩
        rintro ⟨_, hbad⟩; rw [hmb0] at hbad; exact hne_mb0_o0 hbad
    · rcases h5 with ⟨hdisp, _, _, _, _, _, _, _, _, _, h5r⟩
      refine ⟨fun ⟨_, hbad⟩ => by rw [hdisp.2.2.1] at hbad; exact hne_mb0_o0 hbad, ?_⟩
      rcases h5r with t1 | t2 | t3 | t4 | t5
      · exact modNoBeCross_of_quiet body t1.2.2.2.2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t3.2.2.2.2.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t4.2.2.1 hinjb
      · exact modNoBeCross_of_quiet body t5.2.2.2.2.2.2.1 hinjb

private theorem inv_modNoBeCross {Φ : QBF} {k : ℕ} {μ : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) : ModNoBeCross (compileProg Φ) CoreV.mod μ := by
  have hinj : Function.Injective (@CoreV.mod Φ) := fun _ _ h => CoreV.mod.inj h
  rcases hinv with ⟨a, br, div, τ, _, hroot, _⟩
  rcases hroot with r1 | r2 | r3 | r4 | r5 | r6
  · exact modNoBeCross_of_quiet _ r1.2.2.2.2.2.2 hinj
  · exact modNoBeCross_of_quiet _ r2.2.2.2.2.2.2.1 hinj
  · exact modNoBeCross_of_quiet _ r3.2.2.2.2.2.2.1 hinj
  · obtain ⟨_, hr⟩ := r4.2.2.2.2.2.2.2
    exact modNoBeCross_of_returned _ hr hinj
  · obtain ⟨_, ha⟩ := r5.2.2.2
    exact modNoBeCross_of_active _ ha hinj
  · obtain ⟨_, hu⟩ := r6.2.2.2
    exact modNoBeCross_of_unwind _ hu hinj

private theorem mod_cross_gap {Φ : QBF} {k : ℕ} (hk : 2 ≤ k)
    (M : Prog Φ.qprefix.length) {caller_c ret_c : CoreV Φ} {liftCore : ModV M → CoreV Φ}
    (h : ModSplitCtx Φ k M caller_c ret_c liftCore) {μ : Matching (QBFV Φ k)}
    (hno : ModNoBeCross M liftCore μ) (u : ModV M) (d1 d2 : CoreV Φ)
    (hpos : 0 < modNumWires M u)
    (hd1 : (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore u)))
    (hd2 : (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl (liftCore u)))
    (hlt : qbfPieceOf Φ k (liftCore u) d1 < qbfPieceOf Φ k (liftCore u) d2)
    (hμc : μ.val (.inl (liftCore u)) = .inl d2)
    (hμd1 : μ.val (.inl d1) = .inl d1) :
    rankOfList (qbfPref Φ k (.inl (liftCore u))) (.inl d1) + k ≤
      rankOfList (qbfPref Φ k (.inl (liftCore u))) (.inl d2) := by
  induction M generalizing caller_c ret_c with
  | noop | fail | port _ _ _ => simp [modNumWires] at hpos
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s with
      | p1 =>
        exact (splitVertexOk_tier4_22 hk (h.num (.inl .p1)) (h.isCo (.inl .p1))
          (h.ctx.pref (.inl .p1)) (h.mid (.inl .p1) 0) (h.mid (.inl .p1) 1)).2 d1 d2 hd1 hd2 hlt
      | _ => simp [modNumWires, seqNumWires] at hpos
    · exact ih0 (modSplitCtx_seq0 h) hno.1 z hpos hd1 hd2 hlt hμc
    · exact ih1 (modSplitCtx_seq1 h) hno.2 z hpos hd1 hd2 hlt hμc
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c with
      | inp =>
        exact (splitVertexOk_tier3_21 hk (h.num (.inl .inp)) (h.isCo (.inl .inp))
          (by simp) (by simp) (by intro z hz; simp at hz; exact ⟨_, hz⟩)
          (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact ⟨_, rfl⟩)
          (h.ctx.pref (.inl .inp)) (h.mid (.inl .inp) 0) (h.mid (.inl .inp) 1)).2 d1 d2 hd1 hd2 hlt
      | out =>
        exact (splitVertexOk_tier3_12 hk (h.num (.inl .out)) (h.isCo (.inl .out))
          (h.ctx.pref (.inl .out)) (h.mid (.inl .out) 0) (h.mid (.inl .out) 1)).2 d1 d2 hd1 hd2 hlt
      | _ => simp [modNumWires, choiceNumWires] at hpos
    · exact ih0 (modSplitCtx_choice0 h) hno.1 z hpos hd1 hd2 hlt hμc
    · exact ih1 (modSplitCtx_choice1 h) hno.2 z hpos hd1 hd2 hlt hμc
  | forallVar v s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | be =>
        refine (splitVertexOk_be hk (h.num (.inl .be)) (h.isCo (.inl .be))
          (h.ctx.pref (.inl .be)) (h.mid (.inl .be) 0) (h.mid (.inl .be) 1)
          (h.mid (.inl .be) 2) (h.mid (.inl .be) 3)).2 d1 d2 hd1 hd2 hlt ?_
        rintro ⟨rfl, rfl⟩
        exact hno.1 ⟨hμc, hμd1⟩
      | p j =>
        rcases j with ⟨j, hj⟩
        interval_cases j
        · simp [modNumWires, forallNumWires] at hpos
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨1, hj⟩))) (h.isCo (.inl (.p ⟨1, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨1, hj⟩))) (h.mid (.inl (.p ⟨1, hj⟩)) 0)
            (h.mid (.inl (.p ⟨1, hj⟩)) 1)).2 d1 d2 hd1 hd2 hlt
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨2, hj⟩))) (h.isCo (.inl (.p ⟨2, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨2, hj⟩))) (h.mid (.inl (.p ⟨2, hj⟩)) 0)
            (h.mid (.inl (.p ⟨2, hj⟩)) 1)).2 d1 d2 hd1 hd2 hlt
        · exact (splitVertexOk_tier4_22 hk (h.num (.inl (.p ⟨3, hj⟩))) (h.isCo (.inl (.p ⟨3, hj⟩)))
            (h.ctx.pref (.inl (.p ⟨3, hj⟩))) (h.mid (.inl (.p ⟨3, hj⟩)) 0)
            (h.mid (.inl (.p ⟨3, hj⟩)) 1)).2 d1 d2 hd1 hd2 hlt
        · simp [modNumWires, forallNumWires] at hpos
      | _ => simp [modNumWires, forallNumWires] at hpos
    · exact ih (modSplitCtx_forall_body h) hno.2 z hpos hd1 hd2 hlt hμc
    · simp [modNumWires] at hpos

/-- `cross_gap` for all split core vertices of `CoreV Φ` under `Inv Φ k μ`. -/
theorem qbfCross_gap {Φ : QBF} {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) (c d1 d2 : CoreV Φ) (hpos : 0 < qbfNumWires Φ c)
    (hd1 : (Sum.inl d1 : QBFV Φ k) ∈ qbfPref Φ k (.inl c))
    (hd2 : (Sum.inl d2 : QBFV Φ k) ∈ qbfPref Φ k (.inl c))
    (hlt : qbfPieceOf Φ k c d1 < qbfPieceOf Φ k c d2)
    (hμc : μ.val (.inl c) = .inl d2)
    (hμd1 : μ.val (.inl d1) = .inl d1) :
    rankOfList (qbfPref Φ k (.inl c)) (.inl d1) + k ≤
      rankOfList (qbfPref Φ k (.inl c)) (.inl d2) := by
  cases c with
  | root r => simp [qbfNumWires] at hpos
  | mod u =>
    exact mod_cross_gap hk (compileProg Φ) (modSplitCtx_top Φ k)
      (inv_modNoBeCross hinv) u d1 d2 hpos hd1 hd2 hlt hμc hμd1
  | bit b =>
    have hb0 : b.2.val = 0 := by
      dsimp [qbfNumWires] at hpos; split_ifs at hpos with h0; exact h0; omega
    have hL : 6 ≤ bitLen Φ b.1 := by simp [bitLen]
    have hpref : qbfPref Φ k (.inl (.bit b)) =
        portVertList Φ k b.1 .f01 0 .inp ++ padBlock Φ k 0 ++
        [.inl (.bit ⟨b.1, ⟨bitLen Φ b.1 - 1, by omega⟩⟩)] ++ padBlock Φ k 1 ++
        ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_) ++
        padBlock Φ k 2 := by
      change bitPref Φ k b = _
      unfold bitPref; dsimp only; rw [dif_pos hb0]; simp [List.append_assoc]
    have hm0 : qbfMidNat Φ k (.bit b) 0 =
        portVertList Φ k b.1 .f01 0 .inp ++ padBlock Φ k 0 ++
        [.inl (.bit ⟨b.1, ⟨bitLen Φ b.1 - 1, by omega⟩⟩)] ++ padBlock Φ k 1 := by
      change bitMidNat Φ k b 0 = _; unfold bitMidNat; dsimp only; rw [if_pos hb0]
    have hm1 : qbfMidNat Φ k (.bit b) 1 =
        ([.inl (.bit ⟨b.1, ⟨1, by omega⟩⟩)] ++ portVertList Φ k b.1 .f10 0 .c_) ++
        padBlock Φ k 1 := by
      change bitMidNat Φ k b 1 = _; unfold bitMidNat; dsimp only; rw [if_pos hb0]
    exact (splitVertexOk_tier3_21 hk
      (by dsimp [qbfNumWires]; rw [if_pos hb0])
      (by rfl)
      (portVertList_length_le' Φ k b.1 .f01 0 .inp)
      (by simp; exact portVertList_length_le' Φ k b.1 .f10 0 .c_)
      (portVertList_all_inl Φ k b.1 .f01 0 .inp)
      (by intro z hz; simp at hz; rcases hz with rfl | hz
          · exact ⟨_, rfl⟩
          · exact portVertList_all_inl Φ k b.1 .f10 0 .c_ z hz)
      hpref hm0 hm1).2 d1 d2 hd1 hd2 hlt

/-- For unsplit vertices (`qbfNumWires Φ c = 0`), `qbfMid Φ k c i` is empty. -/
private theorem qbfMid_eq_nil_of_zero {Φ : QBF} {k : ℕ} {c : CoreV Φ}
    (h0 : qbfNumWires Φ c = 0) (i : Fin (qbfNumWires Φ c + 1)) :
    qbfMid Φ k c i = [] := by
  have hmod : ∀ (M : Prog Φ.qprefix.length) (cal ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
      (u : ModV M) (j : ℕ), modNumWires M u = 0 → modMidNat Φ k M cal ret lift u j = [] := by
    intro M cal ret lift u j
    induction M generalizing cal ret with
    | noop | fail | port _ _ _ => intro _; rfl
    | seq2 m0 m1 ih0 ih1 =>
      rcases u with s | (z | z)
      · cases s <;> intro h <;> simp [modNumWires, seqNumWires] at h <;> try rfl
      · exact ih0 _ _ _ z
      · exact ih1 _ _ _ z
    | choice m0 m1 ih0 ih1 =>
      rcases u with c' | (z | z)
      · cases c' <;> intro h <;> simp [modNumWires, choiceNumWires] at h <;> try rfl
      · exact ih0 _ _ _ z
      · exact ih1 _ _ _ z
    | forallVar v s0 s1 body ih =>
      rcases u with f | (z | ⟨idx, pv⟩)
      · cases f with
        | p t =>
          rcases t with ⟨t, ht⟩
          interval_cases t <;> intro h <;> first | rfl | (simp [modNumWires, forallNumWires] at h)
        | be => intro h; simp [modNumWires, forallNumWires] at h
        | _ => intro _; rfl
      · exact ih _ _ _ z
      · intro _; rfl
  cases c with
  | root r => rfl
  | mod u => exact hmod (compileProg Φ) _ _ _ u i.val h0
  | bit b =>
    have hb : b.2.val ≠ 0 := by
      dsimp [qbfNumWires] at h0; split_ifs at h0 with h; omega
    change bitMidNat Φ k b i.val = []
    unfold bitMidNat; dsimp only; rw [if_neg hb]

/-- The `SplitSpec` instantiation for the QBF reachability instance `(Φ, k)`. -/
def qbfSplitSpec (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    SplitSpec (CoreV Φ) (ReachQBF.PadV k) (qbfPref Φ k) padMate k where
  hk := hk
  hnodup := qbfPref_nodup Φ hk
  hirrefl := qbfPref_irrefl Φ hk
  hsymm := qbfPref_symm Φ hk
  hmate_inv := padMate_involutive
  hmate_ne := padMate_ne
  hpad_head := fun p => ⟨_, rfl⟩
  numWires := qbfNumWires Φ
  pieceOf := qbfPieceOf Φ k
  pieceOf_le := qbfPieceOf_le Φ k
  pad0 := padList k 0
  pad0_nodup := padList_nodup k 0
  pad0_len := padList_length k 0
  pad1 := padList k 1
  pad1_nodup := padList_nodup k 1
  pad1_len := padList_length k 1
  pad0_disj_pad1 := fun _ => padList_disjoint (k := k) (by decide : (0 : Fin 4) ≠ 1)
  tailPad := qbfTailPad Φ k
  tailPad_nodup := fun c i => by dsimp [qbfTailPad]; split_ifs <;> exact padList_nodup k _
  tailPad_len := fun c i => by dsimp [qbfTailPad]; split_ifs <;> exact padList_length k _
  mid := qbfMid Φ k
  mid_nodup := fun c i => by
    by_cases h0 : qbfNumWires Φ c = 0
    · rw [qbfMid_eq_nil_of_zero h0 i]; exact List.nodup_nil
    · exact (qbfSplitVertexOk hk c (Nat.pos_of_ne_zero h0)).mid_nodup i
  mid_tail_pads := fun c i hpos => (qbfSplitVertexOk hk c hpos).mid_tail_pads i
  mid_disj_pad0 := fun c i p hpos hp => by
    have hnw : 0 < qbfNumWires Φ c := by have := i.isLt; omega
    exact (qbfSplitVertexOk hk c hnw).mid_disj_pad0 i p hpos hp
  mid_disj_tailPad := fun c i p hlt hp =>
    (qbfSplitVertexOk hk c (by omega)).mid_disj_tailPad i p hlt hp
  pad0_disj_tailPad := fun c i p hpos hlt hp0 =>
    (qbfSplitVertexOk hk c (by omega)).pad0_disj_tailPad i p hpos hlt hp0
  mem_mid_inl_iff := fun c i d hpos => (qbfSplitVertexOk hk c hpos).mem_mid_inl_iff i d
  mid_same_piece_rank_iff := fun c i d1 d2 hpos =>
    (qbfSplitVertexOk hk c hpos).mid_same_piece_rank_iff i d1 d2
  pieceOf_mono := fun c d1 d2 hpos => (qbfSplitVertexOk hk c hpos).pieceOf_mono d1 d2
  orig_self_gap := fun c d hpos => (qbfSplitVertexOk hk c hpos).orig_self_gap d
  nonFinal_nbr_no_steal := qbfNonFinal_nbr_no_steal hk
  split_triangle_free := qbfSplit_triangle_free hk
  allCore := qbfAllSplitCore Φ
  allCore_nodup := qbfAllSplitCore_nodup Φ
  mem_allCore := mem_qbfAllSplitCore Φ

/-- Acceptable + soundness invariant on the original QBF graph. -/
def QBFReachInv (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (μ : Matching (QBFV Φ k)) : Prop :=
  IsAcceptable (qbfGraph Φ hk) μ ∧ Inv Φ k μ

/-- Proof that `QBFReachInv Φ hk` satisfies all `SplitInv` axioms for `qbfSplitSpec Φ hk`. -/
theorem qbfSplitInv (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (qbfSplitSpec Φ hk).SplitInv (qbfStart Φ k) (QBFReachInv Φ hk) where
  start_ok := ⟨qbfStart_isAcceptable Φ hk, inv_start Φ k⟩
  step_ok := fun hinv hstep => ⟨hstep.isAcceptable_right, inv_step Φ hk hinv.2 hstep⟩
  acc := fun hinv => hinv.1
  pad := fun hinv p => by rcases hinv.2 with ⟨_, _, _, _, hpads, _⟩; exact hpads p
  uniq := fun hinv => by
    rcases hinv.2 with ⟨a, br, div, τ, hinvAt⟩
    obtain ⟨hτ_fix, hτ_uniq⟩ := inv_unique_single Φ hinvAt
    rcases τ with c | p
    · exact ⟨c, hτ_fix, hτ_uniq⟩
    · exfalso
      have hp := hinvAt.1 p
      rw [hτ_fix] at hp
      exact padMate_ne p (Sum.inr.inj hp.symm)
  ndd := fun hinv u v hbp => by
    rcases hinv.2 with ⟨_, _, _, _, hpads, _⟩
    exact qbfGraph_no_double_divorce Φ hk hinv.1 hpads hbp
  cross_gap := fun hinv => qbfCross_gap hk hinv.2

/-- Every split core vertex (piece or wire) in `qbfSplitSpec Φ hk` has preference list length
at most `3 * k`. -/
theorem qbfSplitCorePref_length_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k)
    (u : SplitCore (qbfNumWires Φ)) :
    ((qbfSplitSpec Φ hk).splitCorePref u).length ≤ 3 * k := by
  rcases u with ⟨c, i | i⟩
  · dsimp only [SplitSpec.splitCorePref]
    split_ifs with h0
    · rw [List.length_map]
      exact unsplit_corePref_length_le Φ hk c h0
    · have hpos : 0 < qbfNumWires Φ c := Nat.pos_of_ne_zero h0
      have hlen := (qbfSplitVertexOk hk c hpos).piece_len_le i
      have hprev : ((qbfSplitSpec Φ hk).prevWireBlock c i).length = if 0 < i.val then k else 0 := by
        dsimp only [SplitSpec.prevWireBlock, qbfSplitSpec]
        split_ifs
        · simp [padList_length]; omega
        · rfl
      have hnext : ((qbfSplitSpec Φ hk).nextWireBlock c i).length =
          if i.val < qbfNumWires Φ c then k else 0 := by
        dsimp only [SplitSpec.nextWireBlock, qbfSplitSpec]
        split_ifs with hlt
        · simp [qbfTailPad]; split_ifs <;> simp [padList_length] <;> omega
        · rfl
      simp only [List.length_append, List.length_map, hprev, hnext]
      exact hlen
  · dsimp only [SplitSpec.splitCorePref, qbfSplitSpec]
    simp [padList_length]; omega

/-- Reachability of a `k`-stable matching in the chain-split QBF graph is equivalent to
`Φ.eval = true`. -/
theorem reach_qbfSplit_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ ν', KReachable (qbfSplitSpec Φ hk).splitGraph (qbfSplitSpec Φ hk).splitProfile.rank k
              ((qbfSplitSpec Φ hk).settledMatching (qbfStart Φ k) (fun _ => 0) (fun _ => Nat.zero_le _)) ν' ∧
            IsKStable (qbfSplitSpec Φ hk).splitGraph (qbfSplitSpec Φ hk).splitProfile.rank k ν') ↔
      Φ.eval = true := by
  rw [(qbfSplitSpec Φ hk).reach_kStable_split_iff (qbfSplitInv Φ hk)]
  exact reach_qbf_iff Φ hk

end CrossGapAndAssembly
end Roommates.Convergence.ReachQBFLow
