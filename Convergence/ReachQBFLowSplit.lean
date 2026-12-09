import Convergence.ReachQBFDeg

/-
Chain-Split Transformation for Shared-Padding Incomplete-List Instances

This file is part of the proof of `reach_qbfLow_iff` in `Convergence.ReachQBFLow`.
Given a shared-padding preference system `pref : C ⊕ P → List (C ⊕ P)` with padding mate
involution `mate : P → P` and threshold `k ≥ 2`, a `SplitSpec` replaces each core vertex
`c : C` by a chain of `numWires c + 1` piece vertices interleaved with `numWires c`
degree-`2k` wire vertices. Under a dynamic invariant bundle `SplitInv` (requiring a unique
single core vertex, paired padding vertices, no double-divorce blocking pairs, and a
cross-piece gap condition), `SplitSpec.reach_kStable_split_iff` proves that reachability to
a `k`-stable matching is preserved. Intermediate states in which an external neighbor has
matched an earlier piece of a chain while a single wire vertex propagates rightward to
divorce the chain's previous partner are called wave matchings (`waveMatching`).
-/

namespace Roommates.Convergence.ReachQBFLow

open Roommates
open Roommates.Complexity
open Roommates.Convergence

/-- Slot inside the split chain of a core vertex with `r` internal wires:
`r + 1` piece vertices (`inl i`) interleaved with `r` wire vertices (`inr i`). -/
abbrev Slot (r : ℕ) := Fin (r + 1) ⊕ Fin r

/-- Split core vertex type for a wire-count function `numWires : C → ℕ`. -/
abbrev SplitCore {C : Type*} (numWires : C → ℕ) := (c : C) × Slot (numWires c)

/-- Shared-padding vertex type after chain-splitting core vertices. -/
abbrev SplitV {C : Type*} (numWires : C → ℕ) (P : Type*) := SplitCore numWires ⊕ P

/-- Rank of `a` inside a preference list `l` (1-indexed; `l.length + 1` if absent). -/
def rankOfList {α : Type*} [DecidableEq α] (l : List α) (a : α) : ℕ :=
  if a ∈ l then l.idxOf a + 1 else l.length + 1

/-- Specification of a simultaneous chain-split on a shared-padding list system `(pref, mate)`
for threshold `k ≥ 2`. -/
structure SplitSpec (C P : Type*) [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
    (pref : C ⊕ P → List (C ⊕ P)) (mate : P → P) (k : ℕ) where
  hk : 2 ≤ k
  hnodup : ∀ x, (pref x).Nodup
  hirrefl : ∀ x, x ∉ pref x
  hsymm : ∀ x y, y ∈ pref x → x ∈ pref y
  hmate_inv : Function.Involutive mate
  hmate_ne : ∀ p, mate p ≠ p
  hpad_head : ∀ p, ∃ rest, pref (.inr p) = .inr (mate p) :: rest
  /-- Number of internal wires for each core vertex (`0` = unsplit). -/
  numWires : C → ℕ
  /-- Piece index of core vertex `c` that holds external neighbor `d`. -/
  pieceOf : C → C → ℕ
  pieceOf_le : ∀ c d, pieceOf c d ≤ numWires c
  /-- Pad block `P0` of length `k - 1` (used at wire head and piece prefix). -/
  pad0 : List P
  pad0_nodup : pad0.Nodup
  pad0_len : pad0.length = k - 1
  /-- Pad block `P1` of length `k - 1` (used at wire tail). -/
  pad1 : List P
  pad1_nodup : pad1.Nodup
  pad1_len : pad1.length = k - 1
  pad0_disj_pad1 : ∀ p, p ∈ pad0 → p ∉ pad1
  /-- Tail pad block after `wire i` in piece `i` (`i < numWires c`), length `k - 1`. -/
  tailPad : (c : C) → (i : Fin (numWires c + 1)) → List P
  tailPad_nodup : ∀ c i, (tailPad c i).Nodup
  tailPad_len : ∀ c i, (tailPad c i).length = k - 1
  /-- Core+pad body of piece `i` for split vertex `c` (`numWires c > 0`), before mapping neighbors. -/
  mid : (c : C) → (i : Fin (numWires c + 1)) → List (C ⊕ P)
  mid_nodup : ∀ c i, (mid c i).Nodup
  /-- Every `mid c i` ends with at least `k - 1` padding entries. -/
  mid_tail_pads : ∀ c i, 0 < numWires c →
    ∃ (pre : List (C ⊕ P)) (suf : List P), mid c i = pre ++ suf.map Sum.inr ∧ k - 1 ≤ suf.length
  /-- Pads in `mid c i` are disjoint from `pad0` (when `0 < i`) and `tailPad c i` (when `i < r`). -/
  mid_disj_pad0 : ∀ c i p, 0 < i.val → p ∈ pad0 → .inr p ∉ mid c i
  mid_disj_tailPad : ∀ c i p, i.val < numWires c → p ∈ tailPad c i → .inr p ∉ mid c i
  pad0_disj_tailPad : ∀ c i p, 0 < i.val → i.val < numWires c → p ∈ pad0 → p ∉ tailPad c i
  /-- Core membership in `mid c i` partitions the core neighbors of `c` via `pieceOf`. -/
  mem_mid_inl_iff : ∀ c i d, 0 < numWires c →
    (.inl d ∈ mid c i ↔ .inl d ∈ pref (.inl c) ∧ pieceOf c d = i.val)
  /-- Same-piece `k`-gaps in `mid c i` match the original `k`-gaps in `pref (.inl c)`. -/
  mid_same_piece_rank_iff : ∀ c i d1 d2, 0 < numWires c →
    .inl d1 ∈ mid c i → .inl d2 ∈ mid c i →
    (rankOfList (mid c i) (.inl d1) + k ≤ rankOfList (mid c i) (.inl d2) ↔
      rankOfList (pref (.inl c)) (.inl d1) + k ≤ rankOfList (pref (.inl c)) (.inl d2))
  /-- Piece indices respect preference order in `pref (.inl c)`. -/
  pieceOf_mono : ∀ c d1 d2, 0 < numWires c →
    .inl d1 ∈ pref (.inl c) → .inl d2 ∈ pref (.inl c) →
    pieceOf c d1 < pieceOf c d2 →
    rankOfList (pref (.inl c)) (.inl d1) < rankOfList (pref (.inl c)) (.inl d2)
  /-- Every external neighbor of a split vertex sits at least `k` ranks above self in `pref`. -/
  orig_self_gap : ∀ c d, 0 < numWires c → .inl d ∈ pref (.inl c) →
    rankOfList (pref (.inl c)) (.inl d) + k ≤ rankOfList (pref (.inl c)) (.inl c)
  /-- A neighbor `b` placed in a non-final piece of a split vertex `c` puts `c` in its own final
  piece and never `k`-prefers `c` over another core neighbor (so `b` only `k`-wants `c` when single). -/
  nonFinal_nbr_no_steal : ∀ c b, 0 < numWires c → .inl b ∈ pref (.inl c) →
    pieceOf c b < numWires c →
    pieceOf b c = numWires b ∧
      ∀ y : C, .inl y ∈ pref (.inl b) →
        ¬ (rankOfList (pref (.inl b)) (.inl c) + k ≤ rankOfList (pref (.inl b)) (.inl y))
  /-- No two external neighbors of a split vertex are adjacent to each other. -/
  split_triangle_free : ∀ c x z, 0 < numWires c →
    .inl x ∈ pref (.inl c) → .inl z ∈ pref (.inl c) → .inl x ∉ pref (.inl z)
  /-- Full list of core vertices in fixed order (used for shared pad preference lists). -/
  allCore : List (SplitCore numWires)
  allCore_nodup : allCore.Nodup
  mem_allCore : ∀ u, u ∈ allCore

namespace SplitSpec

variable {C P : Type*} [Fintype C] [DecidableEq C] [Fintype P] [DecidableEq P]
variable {pref : C ⊕ P → List (C ⊕ P)} {mate : P → P} {k : ℕ}

def pieceIdx (S : SplitSpec C P pref mate k) (c d : C) : Fin (S.numWires c + 1) :=
  ⟨S.pieceOf c d, Nat.lt_succ_of_le (S.pieceOf_le c d)⟩

def mapEntry (S : SplitSpec C P pref mate k) (c : C) : C ⊕ P → SplitV S.numWires P
  | .inl d => .inl ⟨d, .inl (S.pieceIdx d c)⟩
  | .inr p => .inr p

def prevWireBlock (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1)) :
    List (SplitV S.numWires P) :=
  if hpos : 0 < i.val then
    .inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩ :: S.pad0.map Sum.inr
  else []

def nextWireBlock (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1)) :
    List (SplitV S.numWires P) :=
  if hlt : i.val < S.numWires c then
    .inl ⟨c, .inr ⟨i.val, hlt⟩⟩ :: (S.tailPad c i).map Sum.inr
  else []

def splitCorePref (S : SplitSpec C P pref mate k) :
    SplitCore S.numWires → List (SplitV S.numWires P)
  | ⟨c, .inl i⟩ =>
    if _h0 : S.numWires c = 0 then
      (pref (.inl c)).map (S.mapEntry c)
    else
      S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i
  | ⟨c, .inr i⟩ =>
    (.inl ⟨c, .inl ⟨i.val, by omega⟩⟩ :: S.pad0.map Sum.inr) ++
    (.inl ⟨c, .inl ⟨i.val + 1, by omega⟩⟩ :: S.pad1.map Sum.inr)

def splitPref (S : SplitSpec C P pref mate k) : SplitV S.numWires P → List (SplitV S.numWires P)
  | .inl u => S.splitCorePref u
  | .inr p =>
    .inr (mate p) :: (S.allCore.filter (fun u => (S.splitCorePref u).any (fun x => decide (x = .inr p)))).map Sum.inl

theorem mapEntry_injective (S : SplitSpec C P pref mate k) (c : C) :
    Function.Injective (S.mapEntry c) := by
  intro x y h
  cases x <;> cases y <;> simp [mapEntry] at h
  · exact congrArg Sum.inl h.1
  · exact congrArg Sum.inr h

theorem prevWireBlock_nodup (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1)) :
    (S.prevWireBlock c i).Nodup := by
  dsimp [prevWireBlock]
  split_ifs
  · exact List.nodup_cons.mpr ⟨by simp, S.pad0_nodup.map Sum.inr_injective⟩
  · exact List.nodup_nil

theorem nextWireBlock_nodup (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1)) :
    (S.nextWireBlock c i).Nodup := by
  dsimp [nextWireBlock]
  split_ifs
  · exact List.nodup_cons.mpr ⟨by simp, (S.tailPad_nodup c i).map Sum.inr_injective⟩
  · exact List.nodup_nil

private theorem sigma_inl_ne_inr {C : Type*} {f : C → ℕ} {c1 c2 : C}
    {i1 : Fin (f c1 + 1)} {i2 : Fin (f c2)} :
    (⟨c1, Sum.inl i1⟩ : SplitCore f) ≠ ⟨c2, Sum.inr i2⟩ := by
  intro h
  rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hs⟩
  cases eq_of_heq hs

theorem splitCorePref_nodup (S : SplitSpec C P pref mate k) (u : SplitCore S.numWires) :
    (S.splitCorePref u).Nodup := by
  rcases u with ⟨c, i | i⟩
  · dsimp [splitCorePref]
    by_cases h0 : S.numWires c = 0
    · rw [if_pos h0]; exact (S.hnodup (.inl c)).map (S.mapEntry_injective c)
    · rw [if_neg h0]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨S.prevWireBlock_nodup c i,
        (S.mid_nodup c i).map (S.mapEntry_injective c), ?_⟩, S.nextWireBlock_nodup c i, ?_⟩
      · intro x hx1 y hy2
        dsimp [prevWireBlock] at hx1
        split_ifs at hx1 with hpos
        · simp only [List.mem_cons, List.mem_map] at hx1 hy2
          rcases hy2 with ⟨z, hz, rfl⟩
          intro heq; subst heq
          rcases hx1 with h | ⟨p, hp, h⟩
          · cases z with
            | inl d => exact sigma_inl_ne_inr (Sum.inl.inj h)
            | inr q => simp [mapEntry] at h
          · cases z with
            | inl d => simp [mapEntry] at h
            | inr q => simp [mapEntry] at h; subst h; exact S.mid_disj_pad0 c i p hpos hp hz
        · simp at hx1
      · intro x hx1 y hy2
        dsimp [nextWireBlock] at hy2
        split_ifs at hy2 with hlt
        · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx1 hy2
          intro heq; subst heq
          rcases hx1 with hx1 | ⟨z, hz, rfl⟩
          · dsimp [prevWireBlock] at hx1
            split_ifs at hx1 with hpos
            · simp only [List.mem_cons, List.mem_map] at hx1
              rcases hx1 with rfl | ⟨p, hp, rfl⟩
              · rcases hy2 with h | ⟨_, _, h⟩
                · simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Sum.inr.injEq,
                    Fin.mk.injEq] at h
                  omega
                · simp at h
              · rcases hy2 with h | ⟨q, hq, h⟩
                · simp at h
                · simp only [Sum.inr.injEq] at h; subst h
                  exact S.pad0_disj_tailPad c i q hpos hlt hp hq
            · simp at hx1
          · rcases hy2 with h | ⟨q, hq, h⟩
            · cases z with
              | inl d => exact sigma_inl_ne_inr (Sum.inl.inj h)
              | inr q => simp [mapEntry] at h
            · cases z with
              | inl d => simp [mapEntry] at h
              | inr p => simp [mapEntry] at h; subst h; exact S.mid_disj_tailPad c i q hlt hq hz
        · simp at hy2
  · dsimp [splitCorePref]
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨by simp, S.pad0_nodup.map Sum.inr_injective⟩,
      List.nodup_cons.mpr ⟨by simp, S.pad1_nodup.map Sum.inr_injective⟩, ?_⟩
    intro x hx1 y hy2 heq; subst heq
    simp only [List.mem_cons, List.mem_map] at hx1 hy2
    rcases hx1 with rfl | ⟨p, hp, rfl⟩
    · rcases hy2 with h | ⟨_, _, h⟩
      · simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Sum.inl.injEq,
          Fin.mk.injEq] at h
        omega
      · simp at h
    · rcases hy2 with h | ⟨q, hq, h⟩
      · simp at h
      · simp only [Sum.inr.injEq] at h; subst h
        exact S.pad0_disj_pad1 q hp hq

theorem splitPref_nodup (S : SplitSpec C P pref mate k) (v : SplitV S.numWires P) :
    (S.splitPref v).Nodup := by
  cases v with
  | inl u => exact S.splitCorePref_nodup u
  | inr p =>
    dsimp [splitPref]
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    exact (S.allCore_nodup.filter _).map Sum.inl_injective

theorem splitPref_irrefl (S : SplitSpec C P pref mate k) (v : SplitV S.numWires P) :
    v ∉ S.splitPref v := by
  cases v with
  | inl u =>
    rcases u with ⟨c, i | i⟩
    · dsimp [splitPref, splitCorePref]
      by_cases h0 : S.numWires c = 0
      · rw [if_pos h0]
        simp only [List.mem_map]
        rintro ⟨x, hx, h⟩
        cases x with
        | inl d =>
          rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h) with ⟨rfl, _⟩
          exact S.hirrefl (.inl d) hx
        | inr p => simp [mapEntry] at h
      · rw [if_neg h0]
        simp only [List.mem_append, prevWireBlock, nextWireBlock]
        rintro ((h | h) | h)
        · split_ifs at h with hpos
          · simp only [List.mem_cons, List.mem_map] at h
            rcases h with h | ⟨_, _, h⟩
            · exact sigma_inl_ne_inr (Sum.inl.inj h)
            · simp at h
          · simp at h
        · simp only [List.mem_map] at h
          rcases h with ⟨x, hx, heq⟩
          cases x with
          | inl d =>
            rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, _⟩
            exact S.hirrefl (.inl d) ((S.mem_mid_inl_iff d i d (Nat.pos_of_ne_zero h0)).mp hx).1
          | inr p => simp [mapEntry] at heq
        · split_ifs at h with hlt
          · simp only [List.mem_cons, List.mem_map] at h
            rcases h with h | ⟨_, _, h⟩
            · exact sigma_inl_ne_inr (Sum.inl.inj h)
            · simp at h
          · simp at h
    · dsimp [splitPref, splitCorePref]
      simp only [List.mem_append, List.mem_cons, List.mem_map]
      rintro (h | ⟨_, _, h⟩ | h | ⟨_, _, h⟩)
      · exact sigma_inl_ne_inr (Sum.inl.inj h).symm
      · simp at h
      · exact sigma_inl_ne_inr (Sum.inl.inj h).symm
      · simp at h
  | inr p =>
    simp [splitPref, (S.hmate_ne p).symm]

theorem splitPref_symm (S : SplitSpec C P pref mate k) (u v : SplitV S.numWires P) :
    v ∈ S.splitPref u → u ∈ S.splitPref v := by
  intro h
  cases u with
  | inl a =>
    cases v with
    | inr p =>
      dsimp [splitPref]
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨S.mem_allCore a, ?_⟩, rfl⟩)
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨.inr p, h, rfl⟩
    | inl b =>
      rcases a with ⟨ca, ia | ia⟩ <;> rcases b with ⟨cb, ib | ib⟩
      · -- piece -> piece
        dsimp [splitPref, splitCorePref] at h
        have hmem_orig : Sum.inl cb ∈ pref (.inl ca) ∧ S.pieceIdx cb ca = ib ∧ S.pieceIdx ca cb = ia := by
          by_cases h0 : S.numWires ca = 0
          · rw [if_pos h0] at h
            simp only [List.mem_map] at h
            rcases h with ⟨x, hx, heq⟩
            cases x with
            | inl d =>
              rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hslot⟩
              have hslot' : S.pieceIdx d ca = ib := Sum.inl.inj (eq_of_heq hslot)
              refine ⟨hx, hslot', ?_⟩
              ext; have h1 := S.pieceOf_le ca d; have h2 := ia.isLt; omega
            | inr p => simp [mapEntry] at heq
          · rw [if_neg h0] at h
            simp only [List.mem_append, prevWireBlock, nextWireBlock] at h
            rcases h with (h | h) | h
            · split_ifs at h with hpos
              · simp only [List.mem_cons, List.mem_map] at h
                rcases h with h | ⟨_, _, h⟩
                · exact (sigma_inl_ne_inr (Sum.inl.inj h)).elim
                · simp at h
              · simp at h
            · simp only [List.mem_map] at h
              rcases h with ⟨x, hx, heq⟩
              cases x with
              | inl d =>
                rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hslot⟩
                have hslot' : S.pieceIdx d ca = ib := Sum.inl.inj (eq_of_heq hslot)
                have hm := (S.mem_mid_inl_iff ca ia d (Nat.pos_of_ne_zero h0)).mp hx
                exact ⟨hm.1, hslot', Fin.ext hm.2⟩
              | inr p => simp [mapEntry] at heq
            · split_ifs at h with hlt
              · simp only [List.mem_cons, List.mem_map] at h
                rcases h with h | ⟨_, _, h⟩
                · exact (sigma_inl_ne_inr (Sum.inl.inj h)).elim
                · simp at h
              · simp at h
        rcases hmem_orig with ⟨hba, hib, hia⟩
        have hab : Sum.inl ca ∈ pref (.inl cb) := S.hsymm (.inl ca) (.inl cb) hba
        dsimp [splitPref, splitCorePref]
        by_cases h0b : S.numWires cb = 0
        · rw [if_pos h0b]
          exact List.mem_map.mpr ⟨.inl ca, hab, by simp [mapEntry, hia]⟩
        · rw [if_neg h0b]
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          refine List.mem_map.mpr ⟨.inl ca, ?_, by simp [mapEntry, hia]⟩
          exact (S.mem_mid_inl_iff cb ib ca (Nat.pos_of_ne_zero h0b)).mpr ⟨hab, by rw [← hib]; rfl⟩
      · -- piece -> wire
        dsimp [splitPref, splitCorePref] at h
        by_cases h0 : S.numWires ca = 0
        · rw [if_pos h0] at h
          simp only [List.mem_map] at h
          rcases h with ⟨x, _, heq⟩
          cases x with
          | inl d => exact (sigma_inl_ne_inr (Sum.inl.inj heq)).elim
          | inr p => simp [mapEntry] at heq
        · rw [if_neg h0] at h
          simp only [List.mem_append, prevWireBlock, nextWireBlock] at h
          rcases h with (h | h) | h
          · split_ifs at h with hpos
            · simp only [List.mem_cons, List.mem_map] at h
              rcases h with heq | ⟨_, _, heq⟩
              · rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hslot⟩
                have hib : ib.val = ia.val - 1 :=
                  congrArg Fin.val (Sum.inr.inj (eq_of_heq hslot))
                dsimp [splitPref, splitCorePref]
                have hm : (Sum.inl ⟨cb, Sum.inl ⟨ib.val + 1, by omega⟩⟩ : SplitV S.numWires P) ∈
                    (Sum.inl ⟨cb, Sum.inl ⟨ib.val, by omega⟩⟩ :: S.pad0.map Sum.inr) ++
                    (Sum.inl ⟨cb, Sum.inl ⟨ib.val + 1, by omega⟩⟩ :: S.pad1.map Sum.inr) :=
                  List.mem_append_right _ List.mem_cons_self
                have hfin : ia = ⟨ib.val + 1, by omega⟩ := by ext; dsimp; omega
                rw [hfin]; exact hm
              · simp at heq
            · simp at h
          · simp only [List.mem_map] at h
            rcases h with ⟨x, _, heq⟩
            cases x with
            | inl d => exact (sigma_inl_ne_inr (Sum.inl.inj heq)).elim
            | inr p => simp [mapEntry] at heq
          · split_ifs at h with hlt
            · simp only [List.mem_cons, List.mem_map] at h
              rcases h with heq | ⟨_, _, heq⟩
              · rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hslot⟩
                have hib : ib.val = ia.val :=
                  congrArg Fin.val (Sum.inr.inj (eq_of_heq hslot))
                dsimp [splitPref, splitCorePref]
                have hm : (Sum.inl ⟨cb, Sum.inl ⟨ib.val, by omega⟩⟩ : SplitV S.numWires P) ∈
                    (Sum.inl ⟨cb, Sum.inl ⟨ib.val, by omega⟩⟩ :: S.pad0.map Sum.inr) ++
                    (Sum.inl ⟨cb, Sum.inl ⟨ib.val + 1, by omega⟩⟩ :: S.pad1.map Sum.inr) :=
                  List.mem_append_left _ List.mem_cons_self
                have hfin : ia = ⟨ib.val, by omega⟩ := by ext; dsimp; omega
                rw [hfin]; exact hm
              · simp at heq
            · simp at h
      · -- wire -> piece
        dsimp [splitPref, splitCorePref] at h
        simp only [List.mem_append, List.mem_cons, List.mem_map] at h
        have hpos_r : 0 < S.numWires ca := Nat.lt_of_le_of_lt (Nat.zero_le _) ia.isLt
        rcases h with h1 | ⟨_, _, h2⟩ | h1 | ⟨_, _, h2⟩
        · rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h1) with ⟨rfl, hslot⟩
          have hib : ib.val = ia.val := congrArg Fin.val (Sum.inl.inj (eq_of_heq hslot))
          dsimp [splitPref, splitCorePref]
          rw [if_neg (by omega)]
          refine List.mem_append_right _ ?_
          dsimp [nextWireBlock]
          rw [dif_pos (by omega)]
          have hfin : (⟨ib.val, by omega⟩ : Fin (S.numWires cb)) = ia := by ext; omega
          rw [hfin]; exact List.mem_cons_self
        · simp at h2
        · rcases Sigma.mk.inj_iff.mp (Sum.inl.inj h1) with ⟨rfl, hslot⟩
          have hib : ib.val = ia.val + 1 := congrArg Fin.val (Sum.inl.inj (eq_of_heq hslot))
          dsimp [splitPref, splitCorePref]
          rw [if_neg (by omega)]
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          dsimp [prevWireBlock]
          rw [dif_pos (by omega)]
          have hfin : (⟨ib.val - 1, by omega⟩ : Fin (S.numWires cb)) = ia := by ext; dsimp; omega
          rw [hfin]; exact List.mem_cons_self
        · simp at h2
      · -- wire -> wire (impossible)
        dsimp [splitPref, splitCorePref] at h
        simp only [List.mem_append, List.mem_cons, List.mem_map] at h
        rcases h with h1 | ⟨_, _, h2⟩ | h1 | ⟨_, _, h2⟩
        · exact (sigma_inl_ne_inr (Sum.inl.inj h1).symm).elim
        · simp at h2
        · exact (sigma_inl_ne_inr (Sum.inl.inj h1).symm).elim
        · simp at h2
  | inr p =>
    dsimp [splitPref] at h
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨u, ⟨_, x, hx, hxp⟩, rfl⟩
    · dsimp [splitPref]; rw [S.hmate_inv p]; exact List.mem_cons_self
    · subst hxp; exact hx

theorem splitPref_pad_head (S : SplitSpec C P pref mate k) (p : P) :
    ∃ rest, S.splitPref (.inr p) = .inr (mate p) :: rest :=
  ⟨_, rfl⟩

/-- Acceptability graph for the chain-split shared-padding instance. -/
def splitGraph (S : SplitSpec C P pref mate k) : SimpleGraph (SplitV S.numWires P) :=
  listGraph S.splitPref S.splitPref_irrefl S.splitPref_symm

instance splitGraphDecidable (S : SplitSpec C P pref mate k) :
    DecidableRel S.splitGraph.Adj :=
  listGraphDecidable S.splitPref S.splitPref_irrefl S.splitPref_symm

/-- Strict preference profile for the chain-split shared-padding instance. -/
def splitProfile (S : SplitSpec C P pref mate k) : GraphProfile S.splitGraph :=
  listProfile S.splitPref S.splitPref_nodup S.splitPref_irrefl S.splitPref_symm

theorem listRank_eq_rankOfList {α : Type*} [DecidableEq α] (pref : α → List α)
    (hirrefl : ∀ x, x ∉ pref x) {u v : α} (hv : v ∈ pref u ∨ v = u) :
    listRank pref u v = rankOfList (pref u) v := by
  rcases hv with hmem | rfl
  · rw [listRank_of_mem pref hirrefl hmem]
    simp [rankOfList, hmem]
  · unfold listRank rankOfList
    simp [hirrefl v]

theorem rankOfList_append_cons {α : Type*} [DecidableEq α] {l1 l2 : List α} {a : α}
    (hnd : (l1 ++ a :: l2).Nodup) :
    rankOfList (l1 ++ a :: l2) a = l1.length + 1 := by
  have ha : a ∈ l1 ++ a :: l2 := List.mem_append_right _ List.mem_cons_self
  have h1 : a ∉ l1 := by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 a hm a List.mem_cons_self rfl
  simp only [rankOfList, if_pos ha]
  rw [List.idxOf_append_of_notMem h1, List.idxOf_cons_self]

theorem rankOfList_self {α : Type*} [DecidableEq α] {l : List α} {a : α} (h : a ∉ l) :
    rankOfList l a = l.length + 1 := by
  simp [rankOfList, h]

theorem rankOfList_ge_one {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    1 ≤ rankOfList l a := by
  dsimp [rankOfList]; split_ifs <;> omega

theorem rankOfList_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    rankOfList (l.map f) (f a) = rankOfList l a := by
  dsimp [rankOfList]
  have hmem : f a ∈ l.map f ↔ a ∈ l := List.mem_map_of_injective hf
  have hidx : ∀ (xs : List α), (xs.map f).idxOf (f a) = xs.idxOf a := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa; simp
      · have hfne : f x ≠ f a := fun heq => hxa (hf heq)
        have hb1 : (x == a) = false := beq_false_of_ne hxa
        have hb2 : (f x == f a) = false := beq_false_of_ne hfne
        simp [List.idxOf_cons, hb1, hb2, ih]
  by_cases ha : a ∈ l
  · rw [if_pos (hmem.mpr ha), if_pos ha, hidx]
  · rw [if_neg (mt hmem.mp ha), if_neg ha, List.length_map]

/-- Strict `k`-preference predicate for `splitProfile` on `splitGraph`. -/
def SplitSWants (S : SplitSpec C P pref mate k) (ν : Matching (SplitV S.numWires P))
    (u v : SplitV S.numWires P) : Prop :=
  v ∈ S.splitPref u ∧
  listRank S.splitPref u v + k ≤ listRank S.splitPref u (ν.val u)

/-- Strict `k`-preference predicate for the original shared-padding system `pref`. -/
def OrigSWants (_S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P)) (u v : C ⊕ P) : Prop :=
  v ∈ pref u ∧
  listRank pref u v + k ≤ listRank pref u (μ.val u)

theorem splitProfile_rank_eq (S : SplitSpec C P pref mate k) (u v : SplitV S.numWires P) :
    S.splitProfile.rank u v = listRank S.splitPref u v := rfl

theorem isKBlockingPair_split_iff (S : SplitSpec C P pref mate k)
    {ν : Matching (SplitV S.numWires P)} {u v : SplitV S.numWires P} :
    IsKBlockingPair S.splitGraph S.splitProfile.rank k ν u v ↔
      S.SplitSWants ν u v ∧ S.SplitSWants ν v u := by
  constructor
  · rintro ⟨hadj, _, h1, h2⟩
    exact ⟨⟨hadj, h1⟩, ⟨S.splitPref_symm u v hadj, h2⟩⟩
  · rintro ⟨⟨huv, h1⟩, ⟨_, h2⟩⟩
    have hne : ν.val u ≠ v := by
      intro heq; rw [heq] at h1; have := S.hk; omega
    exact ⟨huv, hne, h1, h2⟩

theorem splitSWants_not_pad (S : SplitSpec C P pref mate k) {ν : Matching (SplitV S.numWires P)}
    (hpad : ∀ p, ν.val (.inr p) = .inr (mate p)) (p : P) (v : SplitV S.numWires P) :
    ¬ S.SplitSWants ν (.inr p) v := by
  rintro ⟨hv, hgap⟩
  rw [hpad p] at hgap
  have h1 : listRank S.splitPref (.inr p) (.inr (mate p)) = 1 := by
    rcases S.splitPref_pad_head p with ⟨rest, hrest⟩
    have hm : Sum.inr (mate p) ∈ S.splitPref (.inr p) := by simp [hrest]
    rw [listRank_eq_rankOfList S.splitPref S.splitPref_irrefl (Or.inl hm)]
    have hnd := S.splitPref_nodup (.inr p)
    rw [hrest] at hnd ⊢
    exact rankOfList_append_cons (l1 := []) hnd
  rw [h1, listRank_eq_rankOfList S.splitPref S.splitPref_irrefl (Or.inl hv)] at hgap
  have := rankOfList_ge_one (S.splitPref (.inr p)) v
  have := S.hk; omega

theorem wire_rank_left (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c)) :
    rankOfList (S.splitPref (.inl ⟨c, .inr i⟩)) (.inl ⟨c, .inl ⟨i.val, by omega⟩⟩) = 1 := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inr i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  exact rankOfList_append_cons (l1 := []) hnd

theorem wire_rank_right (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c)) :
    rankOfList (S.splitPref (.inl ⟨c, .inr i⟩)) (.inl ⟨c, .inl ⟨i.val + 1, by omega⟩⟩) = k + 1 := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inr i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [← List.cons_append] at hnd ⊢
  have h := rankOfList_append_cons
    (l1 := (.inl ⟨c, .inl ⟨i.val, by omega⟩⟩ : SplitV S.numWires P) :: S.pad0.map Sum.inr)
    (a := (.inl ⟨c, .inl ⟨i.val + 1, by omega⟩⟩ : SplitV S.numWires P))
    (l2 := S.pad1.map Sum.inr) hnd
  rw [h]; simp [S.pad0_len]; have := S.hk; omega

theorem wire_rank_self (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c)) :
    rankOfList (S.splitPref (.inl ⟨c, .inr i⟩)) (.inl ⟨c, .inr i⟩) = 2 * k + 1 := by
  rw [rankOfList_self (S.splitPref_irrefl _)]
  dsimp [splitPref, splitCorePref]
  simp [S.pad0_len, S.pad1_len]; have := S.hk; omega

theorem piece_rank_prevWire (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1))
    (h0 : 0 < S.numWires c) (hpos : 0 < i.val) :
    rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩) = 1 := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  dsimp [prevWireBlock] at hnd ⊢
  rw [dif_pos hpos] at hnd ⊢
  simp only [List.cons_append] at hnd ⊢
  exact rankOfList_append_cons (l1 := []) hnd

theorem piece_rank_ge_of_mem_mid (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1))
    (h0 : 0 < S.numWires c) (hpos : 0 < i.val) {x : C ⊕ P} (hx : x ∈ S.mid c i) :
    k + 1 ≤ rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (S.mapEntry c x) := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  dsimp [prevWireBlock] at hnd ⊢
  rw [dif_pos hpos] at hnd ⊢
  rcases List.append_of_mem hx with ⟨m1, m2, hm⟩
  have hdecomp :
      (.inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩ :: S.pad0.map Sum.inr) ++
        (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i =
      ((.inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩ :: S.pad0.map Sum.inr) ++ m1.map (S.mapEntry c)) ++
        S.mapEntry c x :: (m2.map (S.mapEntry c) ++ S.nextWireBlock c i) := by
    rw [hm]; simp [List.append_assoc]
  rw [hdecomp] at hnd ⊢
  rw [rankOfList_append_cons hnd]
  simp [S.pad0_len]; have := S.hk; omega

theorem piece_rank_nextWire_sub_ext (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1))
    (h0 : 0 < S.numWires c) (hlt : i.val < S.numWires c) {d : C} (hd : .inl d ∈ S.mid c i) :
    rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (S.mapEntry c (.inl d)) + k ≤
      rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inr ⟨i.val, hlt⟩⟩) := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  rcases S.mid_tail_pads c i h0 with ⟨pre, suf, hmid, hsuf⟩
  have hd_pre : Sum.inl d ∈ pre := by
    rw [hmid] at hd
    rcases List.mem_append.mp hd with h | h
    · exact h
    · simp at h
  rcases List.append_of_mem hd_pre with ⟨p1, p2, hpre⟩
  have hnext : S.nextWireBlock c i = .inl ⟨c, .inr ⟨i.val, hlt⟩⟩ :: (S.tailPad c i).map Sum.inr := by
    dsimp [nextWireBlock]; rw [dif_pos hlt]
  have h1 : S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i =
      (S.prevWireBlock c i ++ p1.map (S.mapEntry c)) ++
        S.mapEntry c (.inl d) :: (p2.map (S.mapEntry c) ++ (suf.map Sum.inr).map (S.mapEntry c) ++ S.nextWireBlock c i) := by
    rw [hmid, hpre]; simp [List.append_assoc]
  have h2 : S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i =
      (S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c)) ++
        .inl ⟨c, .inr ⟨i.val, hlt⟩⟩ :: (S.tailPad c i).map Sum.inr := by
    rw [hnext]
  have hr1 : rankOfList (S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i)
      (S.mapEntry c (.inl d)) = (S.prevWireBlock c i ++ p1.map (S.mapEntry c)).length + 1 := by
    rw [h1] at hnd ⊢; exact rankOfList_append_cons hnd
  have hr2 : rankOfList (S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i)
      (.inl ⟨c, .inr ⟨i.val, hlt⟩⟩) = (S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c)).length + 1 := by
    rw [h2] at hnd ⊢; exact rankOfList_append_cons hnd
  rw [hr1, hr2, hmid, hpre]
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

theorem piece_rank_self_sub_ext (S : SplitSpec C P pref mate k) (c : C) (i : Fin (S.numWires c + 1))
    (h0 : 0 < S.numWires c) {d : C} (hd : .inl d ∈ S.mid c i) :
    rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (S.mapEntry c (.inl d)) + k ≤
      rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inl i⟩) := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  rw [rankOfList_self (S.splitPref_irrefl _)]
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  rcases S.mid_tail_pads c i h0 with ⟨pre, suf, hmid, hsuf⟩
  have hd_pre : Sum.inl d ∈ pre := by
    rw [hmid] at hd
    rcases List.mem_append.mp hd with h | h
    · exact h
    · simp at h
  rcases List.append_of_mem hd_pre with ⟨p1, p2, hpre⟩
  have h1 : S.prevWireBlock c i ++ (S.mid c i).map (S.mapEntry c) ++ S.nextWireBlock c i =
      (S.prevWireBlock c i ++ p1.map (S.mapEntry c)) ++
        S.mapEntry c (.inl d) :: (p2.map (S.mapEntry c) ++ (suf.map Sum.inr).map (S.mapEntry c) ++ S.nextWireBlock c i) := by
    rw [hmid, hpre]; simp [List.append_assoc]
  rw [h1] at hnd ⊢
  rw [rankOfList_append_cons hnd]
  simp only [List.length_append, List.length_cons, List.length_map]
  omega

theorem piece_rank_self_sub_nextWire (S : SplitSpec C P pref mate k) (c : C)
    (i : Fin (S.numWires c + 1)) (h0 : 0 < S.numWires c) (hlt : i.val < S.numWires c) :
    rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inr ⟨i.val, hlt⟩⟩) + k ≤
      rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inl i⟩) := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  rw [rankOfList_self (S.splitPref_irrefl _)]
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  have hnext : S.nextWireBlock c i = .inl ⟨c, .inr ⟨i.val, hlt⟩⟩ :: (S.tailPad c i).map Sum.inr := by
    dsimp [nextWireBlock]; rw [dif_pos hlt]
  rw [hnext] at hnd ⊢
  rw [rankOfList_append_cons hnd]
  simp [S.tailPad_len]; have := S.hk; omega

/-- Pivot piece index of core vertex `c` in `μ` (using `s c` when `c` is single). -/
def pivotOf (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P)) (s : C → ℕ) (c : C) : ℕ :=
  match μ.val (.inl c) with
  | .inl d => if d = c then s c else S.pieceOf c d
  | .inr _ => s c

theorem pivotOf_le (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P)) (s : C → ℕ)
    (hs : ∀ c, s c ≤ S.numWires c) (c : C) :
    S.pivotOf μ s c ≤ S.numWires c := by
  dsimp [pivotOf]
  cases μ.val (.inl c) with
  | inl d => dsimp; split_ifs <;> [exact hs c; exact S.pieceOf_le c d]
  | inr _ => exact hs c

/-- Underlying involution of a settled lifted matching representing `μ` with single-piece map `s`. -/
def settledFun (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P)) (s : C → ℕ)
    (hs : ∀ c, s c ≤ S.numWires c) : SplitV S.numWires P → SplitV S.numWires P
  | .inr p => .inr (mate p)
  | .inl ⟨c, .inl i⟩ =>
    let p := S.pivotOf μ s c
    if hlt : i.val < p then
      .inl ⟨c, .inr ⟨i.val, lt_of_lt_of_le hlt (S.pivotOf_le μ s hs c)⟩⟩
    else if _hgt : p < i.val then
      .inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩
    else
      match μ.val (.inl c) with
      | .inl d => if d = c then .inl ⟨c, .inl i⟩ else .inl ⟨d, .inl (S.pieceIdx d c)⟩
      | .inr _ => .inl ⟨c, .inl i⟩
  | .inl ⟨c, .inr j⟩ =>
    let p := S.pivotOf μ s c
    if j.val < p then
      .inl ⟨c, .inl ⟨j.val, by omega⟩⟩
    else
      .inl ⟨c, .inl ⟨j.val + 1, by omega⟩⟩

theorem settledFun_involutive (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P))
    (s : C → ℕ) (hs : ∀ c, s c ≤ S.numWires c) :
    Function.Involutive (S.settledFun μ s hs) := by
  intro u
  rcases u with ⟨c, i | j⟩ | p
  · dsimp only [settledFun]
    set p := S.pivotOf μ s c with hp_def
    by_cases hlt : i.val < p
    · rw [dif_pos hlt]; dsimp only [settledFun]; rw [if_pos hlt]
    · rw [dif_neg hlt]
      by_cases hgt : p < i.val
      · rw [dif_pos hgt]; dsimp only [settledFun]
        have hnotlt : ¬ (i.val - 1 < p) := by omega
        rw [if_neg hnotlt]
        have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (S.numWires c + 1)) = i := by ext; dsimp; omega
        rw [hfin]
      · rw [dif_neg hgt]
        have heq : i.val = p := by omega
        cases hμ : μ.val (.inl c) with
        | inr q =>
          dsimp only [settledFun]
          rw [dif_neg hlt, dif_neg hgt, hμ]
        | inl d =>
          dsimp only
          by_cases hdc : d = c
          · subst hdc
            rw [if_pos rfl]
            dsimp only [settledFun]
            rw [dif_neg hlt, dif_neg hgt, hμ]; dsimp only; rw [if_pos rfl]
          · rw [if_neg hdc]
            have hμd : μ.val (.inl d) = .inl c := by rw [← hμ, μ.property]
            have hcd : c ≠ d := Ne.symm hdc
            have hp_d : S.pivotOf μ s d = S.pieceOf d c := by
              simp [pivotOf, hμd, hcd]
            have hi_d : (S.pieceIdx d c).val = S.pivotOf μ s d := by
              rw [hp_d]; rfl
            dsimp only [settledFun]
            rw [dif_neg (by omega), dif_neg (by omega), hμd]
            dsimp only
            rw [if_neg hcd]
            have hp_c : p = S.pieceOf c d := by simp [hp_def, pivotOf, hμ, hdc]
            have hfin : S.pieceIdx c d = i := by ext; dsimp [pieceIdx]; omega
            rw [hfin]
  · dsimp only [settledFun]
    set p := S.pivotOf μ s c with hp_def
    by_cases hlt : j.val < p
    · rw [if_pos hlt]; dsimp only [settledFun]; rw [dif_pos hlt]
    · rw [if_neg hlt]; dsimp only [settledFun]
      rw [dif_neg (by omega), dif_pos (by omega)]
      rfl
  · simp [settledFun, S.hmate_inv p]

/-- Settled lifted matching on `SplitV` representing `μ` with single-piece map `s`. -/
def settledMatching (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P))
    (s : C → ℕ) (hs : ∀ c, s c ≤ S.numWires c) : Matching (SplitV S.numWires P) :=
  ⟨(S.settledFun_involutive μ s hs).toPerm _, S.settledFun_involutive μ s hs⟩

theorem settledMatching_apply (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P))
    (s : C → ℕ) (hs : ∀ c, s c ≤ S.numWires c) (u : SplitV S.numWires P) :
    (S.settledMatching μ s hs).val u = S.settledFun μ s hs u := rfl

theorem settledMatching_pad (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P))
    (s : C → ℕ) (hs : ∀ c, s c ≤ S.numWires c) (p : P) :
    (S.settledMatching μ s hs).val (.inr p) = .inr (mate p) := rfl

theorem settledMatching_isAcceptable (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    (hacc : IsAcceptable (listGraph pref S.hirrefl S.hsymm) μ)
    (s : C → ℕ) (hs : ∀ c, s c ≤ S.numWires c) :
    IsAcceptable S.splitGraph (S.settledMatching μ s hs) := by
  intro u
  rcases u with ⟨c, i | j⟩ | p
  · rw [settledMatching_apply]
    dsimp only [settledFun]
    set p := S.pivotOf μ s c
    by_cases hlt : i.val < p
    · rw [dif_pos hlt]; right
      have h0 : S.numWires c ≠ 0 := by have := S.pivotOf_le μ s hs c; omega
      change _ ∈ S.splitPref (.inl ⟨c, .inl i⟩)
      dsimp [splitPref, splitCorePref]; rw [if_neg h0]
      refine List.mem_append_right _ ?_
      dsimp [nextWireBlock]; rw [dif_pos (lt_of_lt_of_le hlt (S.pivotOf_le μ s hs c))]
      exact List.mem_cons_self
    · rw [dif_neg hlt]
      by_cases hgt : p < i.val
      · rw [dif_pos hgt]; right
        have h0 : S.numWires c ≠ 0 := by omega
        change _ ∈ S.splitPref (.inl ⟨c, .inl i⟩)
        dsimp [splitPref, splitCorePref]; rw [if_neg h0]
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        dsimp [prevWireBlock]; rw [dif_pos (by omega)]
        exact List.mem_cons_self
      · rw [dif_neg hgt]
        cases hμ : μ.val (.inl c) with
        | inr q => exact Or.inl rfl
        | inl d =>
          dsimp only
          by_cases hdc : d = c
          · rw [if_pos hdc]; exact Or.inl rfl
          · rw [if_neg hdc]; right
            have hmem : Sum.inl d ∈ pref (.inl c) := by
              rcases hacc (.inl c) with hself | hadj
              · rw [hμ] at hself; exact (hdc (Sum.inl.inj hself)).elim
              · rw [hμ] at hadj; exact hadj
            have hp_c : p = S.pieceOf c d := by simp [p, pivotOf, hμ, hdc]
            change _ ∈ S.splitPref (.inl ⟨c, .inl i⟩)
            dsimp [splitPref, splitCorePref]
            by_cases h0 : S.numWires c = 0
            · rw [if_pos h0]
              exact List.mem_map.mpr ⟨.inl d, hmem, rfl⟩
            · rw [if_neg h0]
              refine List.mem_append_left _ (List.mem_append_right _ ?_)
              refine List.mem_map.mpr ⟨.inl d, ?_, rfl⟩
              exact (S.mem_mid_inl_iff c i d (Nat.pos_of_ne_zero h0)).mpr ⟨hmem, by omega⟩
  · right; rw [settledMatching_apply]
    change S.settledFun μ s hs (.inl ⟨c, .inr j⟩) ∈ S.splitPref (.inl ⟨c, .inr j⟩)
    dsimp only [settledFun, splitPref, splitCorePref]
    split_ifs
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ List.mem_cons_self
  · right; rw [settledMatching_pad]
    change Sum.inr (mate p) ∈ S.splitPref (.inr p)
    rcases S.splitPref_pad_head p with ⟨rest, hrest⟩
    rw [hrest]; exact List.mem_cons_self

/-- Helper: single-slot map assigning `s` to `τ` and `0` elsewhere. -/
def singleSlot (S : SplitSpec C P pref mate k) (τ : C) (s : Fin (S.numWires τ + 1)) (c : C) : ℕ :=
  if c = τ then s.val else 0

theorem singleSlot_le (S : SplitSpec C P pref mate k) (τ : C) (s : Fin (S.numWires τ + 1)) (c : C) :
    S.singleSlot τ s c ≤ S.numWires c := by
  dsimp [singleSlot]
  split_ifs with h
  · subst h; omega
  · omega

/-- Underlying involution of an in-transit wave matching on chain `c`:
`x` has grabbed `piece c p` (`p = pieceOf c x`), `z = μ(c)` is still matched at `piece c i`
(`i = pieceOf c z`), and `wire c q` (`p ≤ q < i`) is the unique single vertex. -/
def waveFun (S : SplitSpec C P pref mate k) (μ : Matching (C ⊕ P)) (x c z : C)
    (q : Fin (S.numWires c)) (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z) :
    SplitV S.numWires P → SplitV S.numWires P
  | .inr r => .inr (mate r)
  | .inl ⟨a, slot⟩ =>
    if hax : a = x then
      let px := S.pieceOf x c
      match hax ▸ slot with
      | .inl j =>
        if hlt : j.val < px then
          .inl ⟨x, .inr ⟨j.val, lt_of_lt_of_le hlt (S.pieceOf_le x c)⟩⟩
        else if _hgt : px < j.val then
          .inl ⟨x, .inr ⟨j.val - 1, by omega⟩⟩
        else
          .inl ⟨c, .inl (S.pieceIdx c x)⟩
      | .inr j =>
        if j.val < px then
          .inl ⟨x, .inl ⟨j.val, by omega⟩⟩
        else
          .inl ⟨x, .inl ⟨j.val + 1, by omega⟩⟩
    else if hac : a = c then
      let p := S.pieceOf c x
      let i := S.pieceOf c z
      have hi : i ≤ S.numWires c := S.pieceOf_le c z
      match hac ▸ slot with
      | .inl j =>
        if h1 : j.val < p then
          .inl ⟨c, .inr ⟨j.val, by omega⟩⟩
        else if _h2 : j.val = p then
          .inl ⟨x, .inl (S.pieceIdx x c)⟩
        else if _h3 : j.val ≤ q.val then
          .inl ⟨c, .inr ⟨j.val - 1, by omega⟩⟩
        else if h4 : j.val < i then
          .inl ⟨c, .inr ⟨j.val, by omega⟩⟩
        else if _h5 : j.val = i then
          .inl ⟨z, .inl (S.pieceIdx z c)⟩
        else
          .inl ⟨c, .inr ⟨j.val - 1, by omega⟩⟩
      | .inr j =>
        if j.val < p then
          .inl ⟨c, .inl ⟨j.val, by omega⟩⟩
        else if j.val < q.val then
          .inl ⟨c, .inl ⟨j.val + 1, by omega⟩⟩
        else if j.val = q.val then
          .inl ⟨c, .inr j⟩
        else if j.val < i then
          .inl ⟨c, .inl ⟨j.val, by omega⟩⟩
        else
          .inl ⟨c, .inl ⟨j.val + 1, by omega⟩⟩
    else
      S.settledFun μ (fun _ => 0) (fun _ => Nat.zero_le _) (.inl ⟨a, slot⟩)

theorem waveFun_involutive (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z) :
    Function.Involutive (S.waveFun μ x c z q hpq hqi) := by
  have hμz : μ.val (.inl z) = .inl c := by rw [← hμc, μ.property]
  intro u
  rcases u with ⟨a, slot⟩ | r
  · by_cases hax : a = x
    · subst hax
      rcases slot with j | j
      · dsimp only [waveFun]; rw [dif_pos rfl]
        by_cases hlt : j.val < S.pieceOf a c
        · rw [dif_pos hlt]; dsimp only [waveFun]; rw [dif_pos rfl]; rw [if_pos hlt]
        · rw [dif_neg hlt]
          by_cases hgt : S.pieceOf a c < j.val
          · rw [dif_pos hgt]; dsimp only [waveFun]; rw [dif_pos rfl]
            rw [if_neg (by omega)]
            have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (S.numWires a + 1)) = j := by ext; dsimp; omega
            rw [hfin]
          · rw [dif_neg hgt]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
            dsimp only [pieceIdx]; rw [dif_neg (by omega), dif_pos rfl]
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext (by dsimp; omega)))))
      · dsimp only [waveFun]; rw [dif_pos rfl]
        by_cases hlt : j.val < S.pieceOf a c
        · rw [if_pos hlt]; dsimp only [waveFun]; rw [dif_pos rfl]; rw [dif_pos hlt]
        · rw [if_neg hlt]; dsimp only [waveFun]; rw [dif_pos rfl]
          rw [dif_neg (by omega), dif_pos (by omega)]; rfl
    · by_cases hac : a = c
      · subst hac
        rcases slot with j | j
        · dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
          by_cases h1 : j.val < S.pieceOf a x
          · rw [dif_pos h1]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
            rw [if_pos h1]
          · rw [dif_neg h1]
            by_cases h2 : j.val = S.pieceOf a x
            · rw [dif_pos h2]; dsimp only [waveFun]; rw [dif_pos rfl]; dsimp only [pieceIdx]
              rw [dif_neg (by omega), dif_neg (by omega)]
              exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext (by dsimp; omega)))))
            · rw [dif_neg h2]
              by_cases h3 : j.val ≤ q.val
              · rw [dif_pos h3]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                rw [if_neg (by omega), if_pos (by omega)]
                have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (S.numWires a + 1)) = j := by ext; dsimp; omega
                rw [hfin]
              · rw [dif_neg h3]
                by_cases h4 : j.val < S.pieceOf a z
                · rw [dif_pos h4]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h4]
                · rw [dif_neg h4]
                  by_cases h5 : j.val = S.pieceOf a z
                  · rw [dif_pos h5]; dsimp only [waveFun]
                    rw [dif_neg hxz.symm, dif_neg hcz.symm]
                    dsimp only [settledFun]
                    have hpz : S.pivotOf μ (fun _ => 0) z = S.pieceOf z a := by
                      simp [pivotOf, hμz, hcz]
                    rw [dif_neg (by rw [hpz]; dsimp [pieceIdx]; omega),
                        dif_neg (by rw [hpz]; dsimp [pieceIdx]; omega), hμz]
                    dsimp only; rw [if_neg hcz]
                    have hfin : S.pieceIdx a z = j := by ext; dsimp [pieceIdx]; omega
                    rw [hfin]
                  · rw [dif_neg h5]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                    have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (S.numWires a + 1)) = j := by ext; dsimp; omega
                    rw [hfin]
        · dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
          by_cases h1 : j.val < S.pieceOf a x
          · rw [if_pos h1]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]; rw [dif_pos h1]
          · rw [if_neg h1]
            by_cases h2 : j.val < q.val
            · rw [if_pos h2]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
              rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; rfl
            · rw [if_neg h2]
              by_cases h3 : j.val = q.val
              · rw [if_pos h3]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                rw [if_neg h1, if_neg h2, if_pos h3]
              · rw [if_neg h3]
                by_cases h4 : j.val < S.pieceOf a z
                · rw [if_pos h4]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos h4]
                · rw [if_neg h4]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl]
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
                      dif_neg (by omega), dif_neg (by omega)]; rfl
      · -- a ≠ x, a ≠ c
        dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
        have hstep : ∃ b slot', S.settledFun μ (fun _ => 0) (fun _ => Nat.zero_le _) (.inl ⟨a, slot⟩) = .inl ⟨b, slot'⟩ ∧
            (b = c → (⟨a, slot⟩ : SplitCore S.numWires) = ⟨z, .inl (S.pieceIdx z c)⟩ ∧ (⟨b, slot'⟩ : SplitCore S.numWires) = ⟨c, .inl (S.pieceIdx c z)⟩) ∧ b ≠ x := by
          rcases slot with j | j
          · dsimp only [settledFun]
            split_ifs with h1 h2
            · exact ⟨a, _, rfl, fun h => (hac h).elim, hax⟩
            · exact ⟨a, _, rfl, fun h => (hac h).elim, hax⟩
            · cases hμa : μ.val (.inl a) with
              | inr p => exact ⟨a, _, rfl, fun h => (hac h).elim, hax⟩
              | inl d =>
                dsimp only
                split_ifs with hda
                · exact ⟨a, _, rfl, fun h => (hac h).elim, hax⟩
                · refine ⟨d, _, rfl, ?_, ?_⟩
                  · intro hdc; subst hdc
                    have haz : a = z := by
                      have h1' : μ.val (.inl d) = .inl a := by rw [← hμa, μ.property]
                      rw [hμc] at h1'; exact Sum.inl.inj h1'.symm
                    subst haz
                    have hpa : S.pivotOf μ (fun _ => 0) a = S.pieceOf a d := by
                      simp [pivotOf, hμa, hda]
                    have hfin : j = S.pieceIdx a d := by ext; dsimp [pieceIdx]; omega
                    exact ⟨by rw [hfin], rfl⟩
                  · intro hdx; subst hdx
                    have h1' : μ.val (.inl d) = .inl a := by rw [← hμa, μ.property]
                    rw [hμx] at h1'; exact hda (Sum.inl.inj h1')
          · dsimp only [settledFun]; split_ifs <;> exact ⟨a, _, rfl, fun h => (hac h).elim, hax⟩
        rcases hstep with ⟨b, slot', heq, hbc, hbx⟩
        rw [heq]
        by_cases hbc' : b = c
        · rcases hbc hbc' with ⟨ha_eq, hb_eq⟩
          rw [ha_eq, hb_eq]
          dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]; dsimp only [pieceIdx]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_pos rfl]
        · dsimp only [waveFun]; rw [dif_neg hbx, dif_neg hbc', ← heq]
          exact S.settledFun_involutive μ (fun _ => 0) (fun _ => Nat.zero_le _) (.inl ⟨a, slot⟩)
  · simp [waveFun, S.hmate_inv r]

/-- In-transit wave matching on `SplitV`. -/
def waveMatching (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z) :
    Matching (SplitV S.numWires P) :=
  ⟨(S.waveFun_involutive hxc hxz hcz hμx hμc hpq hqi).toPerm _,
    S.waveFun_involutive hxc hxz hcz hμx hμc hpq hqi⟩

/-- Pointwise formula for `blockingMove` when `u` is currently single (`ν u = u`). -/
theorem blockingMove_single_apply {α : Type*} [DecidableEq α] (ν : Matching α)
    {u v : α} (hne : u ≠ v) (hneq : ν.val u ≠ v) (hu : ν.val u = u) (w : α) :
    (blockingMove ν hne hneq).val w =
      if w = u then v else if w = v then u else if w = ν.val v then ν.val v else ν.val w := by
  by_cases hwu : w = u
  · subst hwu; simp [blockingMove, blockingMoveFun]
  · by_cases hwv : w = v
    · subst hwv; simp [blockingMove, blockingMoveFun, hwu]
    · by_cases hwov : w = ν.val v
      · subst hwov; rw [if_neg hwu, if_neg hwv, if_pos rfl]; simp [blockingMove, blockingMoveFun, hwu, hwv, hu]
      · rw [if_neg hwu, if_neg hwv, if_neg hwov]; simp [blockingMove, blockingMoveFun, hwu, hwv, hwov, hu]

theorem waveMatching_apply (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z) (u : SplitV S.numWires P) :
    (S.waveMatching hxc hxz hcz hμx hμc hpq hqi).val u = S.waveFun μ x c z q hpq hqi u := rfl

/-- Step 1: advancing a single piece `piece τ s` along `wire τ s` advances `s` to `s + 1`. -/
theorem blockingMove_settled_wire (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {τ : C} (hτ : μ.val (.inl τ) = .inl τ)
    (s : Fin (S.numWires τ + 1)) (hs : s.val < S.numWires τ)
    (hne : (Sum.inl ⟨τ, .inl s⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inr ⟨s.val, hs⟩⟩)
    (hneq : (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)).val (.inl ⟨τ, .inl s⟩) ≠
            .inl ⟨τ, .inr ⟨s.val, hs⟩⟩) :
    blockingMove (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)) hne hneq =
      S.settledMatching μ (S.singleSlot τ ⟨s.val + 1, by omega⟩) (S.singleSlot_le τ ⟨s.val + 1, by omega⟩) := by
  have hpτ : S.pivotOf μ (S.singleSlot τ s) τ = s.val := by simp [pivotOf, hτ, singleSlot]
  have hpτ' : S.pivotOf μ (S.singleSlot τ ⟨s.val + 1, by omega⟩) τ = s.val + 1 := by
    simp [pivotOf, hτ, singleSlot]
  have hu : (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)).val (.inl ⟨τ, .inl s⟩) =
      .inl ⟨τ, .inl s⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]
    rw [dif_neg (by omega), dif_neg (by omega), hτ]; simp
  have hv : (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)).val (.inl ⟨τ, .inr ⟨s.val, hs⟩⟩) =
      .inl ⟨τ, .inl ⟨s.val + 1, by omega⟩⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]; rw [if_neg (by omega)]
  apply Subtype.ext; ext w
  rw [blockingMove_single_apply _ hne hneq hu, hv]
  rcases w with ⟨a, j | j⟩ | r
  · by_cases ha : a = τ
    · subst ha
      by_cases hjs : j = s
      · subst hjs
        rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
        rw [dif_pos (by rw [hpτ']; omega)]
      · have hne1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl s⟩ :=
          fun h => hjs (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
        have hne2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨s.val, hs⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h)
        rw [if_neg hne1, if_neg hne2]
        by_cases hjs1 : j = ⟨s.val + 1, by omega⟩
        · subst hjs1
          rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
          rw [dif_neg (by rw [hpτ']; omega), dif_neg (by rw [hpτ']; omega), hτ]; simp
        · have hne3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl ⟨s.val + 1, by omega⟩⟩ :=
            fun h => hjs1 (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
          rw [if_neg hne3, settledMatching_apply, settledMatching_apply]
          dsimp only [settledFun]
          have hval_ne : j.val ≠ s.val := fun h => hjs (Fin.ext h)
          have hval_ne1 : j.val ≠ s.val + 1 := fun h => hjs1 (Fin.ext h)
          by_cases hlt : j.val < s.val
          · rw [dif_pos (by rw [hpτ]; omega), dif_pos (by rw [hpτ']; omega)]
          · rw [dif_neg (by rw [hpτ]; omega), dif_pos (by rw [hpτ]; omega), dif_neg (by rw [hpτ']; omega), dif_pos (by rw [hpτ']; omega)]
    · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inl s⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inr ⟨s.val, hs⟩⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inl ⟨s.val + 1, by omega⟩⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
      have hpa : S.pivotOf μ (S.singleSlot τ s) a = S.pivotOf μ (S.singleSlot τ ⟨s.val + 1, by omega⟩) a := by
        simp [pivotOf, singleSlot, ha]
      dsimp only [settledFun]; simp [hpa]
  · by_cases ha : a = τ
    · subst ha
      have hne1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl s⟩ :=
        fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
      rw [if_neg hne1]
      by_cases hjs : j = ⟨s.val, hs⟩
      · subst hjs
        rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
        rw [if_pos (by rw [hpτ']; omega)]
      · have hne2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨s.val, hs⟩⟩ :=
          fun h => hjs (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
        have hne3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl ⟨s.val + 1, by omega⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
        rw [if_neg hne2, if_neg hne3, settledMatching_apply, settledMatching_apply]
        dsimp only [settledFun]
        have hval_ne : j.val ≠ s.val := fun h => hjs (Fin.ext h)
        by_cases hlt : j.val < s.val
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inl s⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inr ⟨s.val, hs⟩⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨τ, .inl ⟨s.val + 1, by omega⟩⟩ :=
        fun h => ha (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
      have hpa : S.pivotOf μ (S.singleSlot τ s) a = S.pivotOf μ (S.singleSlot τ ⟨s.val + 1, by omega⟩) a := by
        simp [pivotOf, singleSlot, ha]
      dsimp only [settledFun]; simp [hpa]
  · simp [settledMatching_apply, settledFun]

/-- Step 2: when `x` (single at `pieceIdx x c`) grabs `piece c p` (`p = pieceOf c x`) and
`μ(c) = z` is in the SAME piece `p` (`pieceOf c z = p`), the move directly yields
`settledMatching (blockingMove μ x c)` with `z` single at `pieceIdx z c`. -/
theorem blockingMove_settled_same_piece (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hp_eq : S.pieceOf c x = S.pieceOf c z)
    (hne0 : (Sum.inl x : C ⊕ P) ≠ .inl c) (hneq0 : μ.val (.inl x) ≠ .inl c)
    (hne : (Sum.inl ⟨x, .inl (S.pieceIdx x c)⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩)
    (hneq : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
              (.inl ⟨x, .inl (S.pieceIdx x c)⟩) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩) :
    blockingMove (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))) hne hneq =
      S.settledMatching (blockingMove μ hne0 hneq0) (S.singleSlot z (S.pieceIdx z c))
        (S.singleSlot_le z (S.pieceIdx z c)) := by
  set μ' := blockingMove μ hne0 hneq0 with hμ'_def
  have hμ'x : μ'.val (.inl x) = .inl c := by rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx]; simp
  have hμ'c : μ'.val (.inl c) = .inl x := by
    rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx]; simp [hne0.symm]
  have hμ'z : μ'.val (.inl z) = .inl z := by
    rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
    simp [show (Sum.inl z : C ⊕ P) ≠ .inl x from fun h => hxz (Sum.inl.inj h).symm,
          show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
  have hμz : μ.val (.inl z) = .inl c := by rw [← hμc, μ.property]
  have hpx_eq : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) x = S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) x := by
    simp [pivotOf, hμx, hμ'x, singleSlot, pieceIdx, hxc.symm]
  have hpc_eq : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) c = S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) c := by
    simp [pivotOf, hμc, hμ'c, hcz.symm, hxc, hp_eq]
  have hpz_eq : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) z = S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) z := by
    simp [pivotOf, hμz, hμ'z, singleSlot, pieceIdx, hcz]
  have hu : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
      (.inl ⟨x, .inl (S.pieceIdx x c)⟩) = .inl ⟨x, .inl (S.pieceIdx x c)⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]
    have hp : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) x = (S.pieceIdx x c).val := by
      simp [pivotOf, hμx, singleSlot]
    rw [dif_neg (by omega), dif_neg (by omega), hμx]; simp
  have hv : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
      (.inl ⟨c, .inl (S.pieceIdx c x)⟩) = .inl ⟨z, .inl (S.pieceIdx z c)⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]
    have hp : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) c = (S.pieceIdx c x).val := by
      simp [pivotOf, hμc, hcz.symm, pieceIdx, hp_eq]
    rw [dif_neg (by omega), dif_neg (by omega), hμc]; simp [hcz.symm]
  apply Subtype.ext; ext w
  rw [blockingMove_single_apply _ hne hneq hu, hv]
  rcases w with ⟨a, j | j⟩ | r
  · by_cases hax : a = x
    · subst hax
      by_cases hj : j = S.pieceIdx a c
      · subst hj; rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
        have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a = (S.pieceIdx a c).val := by
          simp [pivotOf, hμ'x, hxc.symm, pieceIdx]
        rw [dif_neg (by omega), dif_neg (by omega), hμ'x]; simp [hxc.symm]
      · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a c)⟩ :=
          fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
        have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c a)⟩ :=
          fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
          fun h => hxz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
        dsimp only [settledFun]
        have hp1 : S.pivotOf μ (S.singleSlot a (S.pieceIdx a c)) a = (S.pieceIdx a c).val := by
          simp [pivotOf, hμx, singleSlot]
        have hne_val : j.val ≠ (S.pieceIdx a c).val := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < (S.pieceIdx a c).val
        · rw [dif_pos (by omega), dif_pos (by omega)]
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    · by_cases hac : a = c
      · subst hac
        have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x a)⟩ :=
          fun h => hax (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        rw [if_neg h1]
        by_cases hj : j = S.pieceIdx a x
        · subst hj; rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
          have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z a)) a = (S.pieceIdx a x).val := by
            simp [pivotOf, hμ'c, hxc, pieceIdx]
          rw [dif_neg (by omega), dif_neg (by omega), hμ'c]; simp [hxc]
        · have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a x)⟩ :=
            fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
          have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z a)⟩ :=
            fun h => hcz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
          dsimp only [settledFun]
          have hp1 : S.pivotOf μ (S.singleSlot x (S.pieceIdx x a)) a = (S.pieceIdx a x).val := by
            simp [pivotOf, hμc, hcz.symm, pieceIdx, hp_eq]
          have hne_val : j.val ≠ (S.pieceIdx a x).val := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < (S.pieceIdx a x).val
          · rw [dif_pos (by omega), dif_pos (by omega)]
          · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
      · by_cases haz : a = z
        · subst haz
          have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x c)⟩ :=
            fun h => hax (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h1, if_neg h2]
          by_cases hj : j = S.pieceIdx a c
          · subst hj; rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
            have hp : S.pivotOf μ' (S.singleSlot a (S.pieceIdx a c)) a = (S.pieceIdx a c).val := by
              simp [pivotOf, hμ'z, singleSlot]
            rw [dif_neg (by omega), dif_neg (by omega), hμ'z]; simp
          · have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a c)⟩ :=
              fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
            rw [if_neg h3, settledMatching_apply, settledMatching_apply]
            dsimp only [settledFun]
            have hp1 : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) a = (S.pieceIdx a c).val := by
              simp [pivotOf, hμz, hcz, pieceIdx]
            have hne_val : j.val ≠ (S.pieceIdx a c).val := fun h => hj (Fin.ext h)
            by_cases hlt : j.val < (S.pieceIdx a c).val
            · rw [dif_pos (by omega), dif_pos (by omega)]
            · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x c)⟩ :=
            fun h => hax (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
            fun h => haz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
          have hμa : μ'.val (.inl a) = μ.val (.inl a) := by
            rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
            simp [show (Sum.inl a : C ⊕ P) ≠ .inl x from fun h => hax (Sum.inl.inj h),
                  show (Sum.inl a : C ⊕ P) ≠ .inl c from fun h => hac (Sum.inl.inj h),
                  show (Sum.inl a : C ⊕ P) ≠ .inl z from fun h => haz (Sum.inl.inj h)]
          have hpa : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) a =
              S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a := by
            simp [pivotOf, hμa, singleSlot, hax, haz]
          dsimp only [settledFun]; simp [hpa, hμa]
  · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x c)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, settledMatching_apply]
    have hpa : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) a =
        S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a := by
      by_cases hax : a = x
      · subst hax; exact hpx_eq
      · by_cases hac : a = c
        · subst hac; exact hpc_eq
        · by_cases haz : a = z
          · subst haz; exact hpz_eq
          · have hμa : μ'.val (.inl a) = μ.val (.inl a) := by
              rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
              simp [show (Sum.inl a : C ⊕ P) ≠ .inl x from fun h => hax (Sum.inl.inj h),
                    show (Sum.inl a : C ⊕ P) ≠ .inl c from fun h => hac (Sum.inl.inj h),
                    show (Sum.inl a : C ⊕ P) ≠ .inl z from fun h => haz (Sum.inl.inj h)]
            simp [pivotOf, hμa, singleSlot, hax, haz]
    dsimp only [settledFun]; simp [hpa]
  · simp [settledMatching_apply, settledFun]

/-- Step 3: when `x` (single at `pieceIdx x c`) grabs `piece c p` (`p = pieceOf c x`) and
`μ(c) = z` is in a LATER piece `i > p` (`pieceOf c x < pieceOf c z`), the move yields
`waveMatching μ x c z` with `q = p`. -/
theorem blockingMove_settled_start_wave (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpi : S.pieceOf c x < S.pieceOf c z)
    (hne : (Sum.inl ⟨x, .inl (S.pieceIdx x c)⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩)
    (hneq : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
              (.inl ⟨x, .inl (S.pieceIdx x c)⟩) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩) :
    blockingMove (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))) hne hneq =
      S.waveMatching (q := ⟨S.pieceOf c x, lt_of_lt_of_le hpi (S.pieceOf_le c z)⟩)
        hxc hxz hcz hμx hμc (le_refl _) hpi := by
  have hp_lt_r : S.pieceOf c x < S.numWires c := lt_of_lt_of_le hpi (S.pieceOf_le c z)
  have hu : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
      (.inl ⟨x, .inl (S.pieceIdx x c)⟩) = .inl ⟨x, .inl (S.pieceIdx x c)⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]
    have hp : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) x = (S.pieceIdx x c).val := by
      simp [pivotOf, hμx, singleSlot]
    rw [dif_neg (by omega), dif_neg (by omega), hμx]; simp
  have hv : (S.settledMatching μ (S.singleSlot x (S.pieceIdx x c)) (S.singleSlot_le x (S.pieceIdx x c))).val
      (.inl ⟨c, .inl (S.pieceIdx c x)⟩) = .inl ⟨c, .inr ⟨S.pieceOf c x, hp_lt_r⟩⟩ := by
    rw [settledMatching_apply]; dsimp only [settledFun]
    have hp : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) c = S.pieceOf c z := by
      simp [pivotOf, hμc, hcz.symm]
    rw [dif_pos (by rw [hp]; dsimp [pieceIdx]; omega)]
    rfl
  apply Subtype.ext; ext w
  rw [blockingMove_single_apply _ hne hneq hu, hv]
  rcases w with ⟨a, j | j⟩ | r
  · by_cases hax : a = x
    · subst hax
      by_cases hj : j = S.pieceIdx a c
      · subst hj; rw [if_pos rfl, waveMatching_apply]; dsimp only [waveFun]; rw [dif_pos rfl]
        dsimp only [pieceIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
      · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a c)⟩ :=
          fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
        have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c a)⟩ :=
          fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨S.pieceOf c a, hp_lt_r⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h)
        rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, waveMatching_apply]
        dsimp only [settledFun, waveFun]; rw [dif_pos rfl]
        have hp1 : S.pivotOf μ (S.singleSlot a (S.pieceIdx a c)) a = S.pieceOf a c := by
          simp [pivotOf, hμx, singleSlot, pieceIdx]
        have hne_val : j.val ≠ S.pieceOf a c := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < S.pieceOf a c
        · rw [dif_pos (by omega), dif_pos hlt]
        · rw [dif_neg (by omega), dif_pos (by omega), dif_neg hlt, dif_pos (by omega)]
    · by_cases hac : a = c
      · subst hac
        have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x a)⟩ :=
          fun h => hax (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        rw [if_neg h1]
        by_cases hj : j = S.pieceIdx a x
        · subst hj; rw [if_pos rfl, waveMatching_apply]; dsimp only [waveFun]
          rw [dif_neg hax, dif_pos rfl]; dsimp only [pieceIdx]
          rw [dif_neg (by omega), dif_pos rfl]
        · have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a x)⟩ :=
            fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
          have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨S.pieceOf a x, hp_lt_r⟩⟩ :=
            fun h => sigma_inl_ne_inr (Sum.inl.inj h)
          rw [if_neg h2, if_neg h3, settledMatching_apply, waveMatching_apply]
          dsimp only [settledFun, waveFun]; rw [dif_neg hax, dif_pos rfl]
          have hp1 : S.pivotOf μ (S.singleSlot x (S.pieceIdx x a)) a = S.pieceOf a z := by
            simp [pivotOf, hμc, hcz.symm]
          have hne_p : j.val ≠ S.pieceOf a x := fun h => hj (Fin.ext h)
          split_ifs <;> first | rfl | (rw [hp1] at *; omega) | simp [hμc, hcz.symm]
      · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x c)⟩ :=
          fun h => hax (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩ :=
          fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨S.pieceOf c x, hp_lt_r⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h)
        rw [if_neg h1, if_neg h2, if_neg h3, settledMatching_apply, waveMatching_apply]
        dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
        have hpa : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) a = S.pivotOf μ (fun _ => 0) a := by
          simp [pivotOf, singleSlot, hax]
        dsimp only [settledFun]; simp [hpa]
  · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨x, .inl (S.pieceIdx x c)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl (S.pieceIdx c x)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    rw [if_neg h1, if_neg h2]
    by_cases hax : a = x
    · subst hax
      have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨S.pieceOf c a, hp_lt_r⟩⟩ :=
        fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h3, settledMatching_apply, waveMatching_apply]
      dsimp only [settledFun, waveFun]; rw [dif_pos rfl]
      have hp1 : S.pivotOf μ (S.singleSlot a (S.pieceIdx a c)) a = S.pieceOf a c := by
        simp [pivotOf, hμx, singleSlot, pieceIdx]
      rw [hp1]
    · by_cases hac : a = c
      · subst hac
        by_cases hj : j.val = S.pieceOf a x
        · have hjeq : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) = .inl ⟨a, .inr ⟨S.pieceOf a x, hp_lt_r⟩⟩ :=
            congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext hj))))
          rw [if_pos hjeq, waveMatching_apply]; dsimp only [waveFun]
          rw [dif_neg hax, dif_pos rfl]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact hjeq.symm
        · have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨S.pieceOf a x, hp_lt_r⟩⟩ :=
            fun h => hj (congrArg Fin.val (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)))
          rw [if_neg h3, settledMatching_apply, waveMatching_apply]
          dsimp only [settledFun, waveFun]; rw [dif_neg hax, dif_pos rfl]
          have hp1 : S.pivotOf μ (S.singleSlot x (S.pieceIdx x a)) a = S.pieceOf a z := by
            simp [pivotOf, hμc, hcz.symm]
          rw [hp1]
          split_ifs <;> first | rfl | omega
      · have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨S.pieceOf c x, hp_lt_r⟩⟩ :=
          fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        rw [if_neg h3, settledMatching_apply, waveMatching_apply]
        dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
        have hpa : S.pivotOf μ (S.singleSlot x (S.pieceIdx x c)) a = S.pivotOf μ (fun _ => 0) a := by
          simp [pivotOf, singleSlot, hax]
        dsimp only [settledFun]; simp [hpa]
  · simp [settledMatching_apply, settledFun, waveMatching_apply, waveFun]

/-- Step 4a: advancing a wave matching by one wire step when `q + 1 < pieceOf c z`. -/
theorem blockingMove_wave_advance (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val + 1 < S.pieceOf c z)
    (hne : (Sum.inl ⟨c, .inr q⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩)
    (hneq : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inr q⟩) ≠
            .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) :
    blockingMove (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)) hne hneq =
      S.waveMatching (q := ⟨q.val + 1, lt_of_lt_of_le hqi (S.pieceOf_le c z)⟩)
        hxc hxz hcz hμx hμc (by dsimp; omega) hqi := by
  have hq1_r : q.val + 1 < S.numWires c := lt_of_lt_of_le hqi (S.pieceOf_le c z)
  have hu : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inr q⟩) = .inl ⟨c, .inr q⟩ := by
    rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hv : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) =
      .inl ⟨c, .inr ⟨q.val + 1, hq1_r⟩⟩ := by
    rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_pos (by omega)]
  apply Subtype.ext; ext w
  rw [blockingMove_single_apply _ hne hneq hu, hv]
  rcases w with ⟨a, j | j⟩ | r
  · by_cases hac : a = c
    · subst hac
      have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr q⟩ :=
        fun h => sigma_inl_ne_inr (Sum.inl.inj h)
      rw [if_neg h1]
      by_cases hj : j.val = q.val + 1
      · have hjeq : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) = .inl ⟨a, .inl ⟨q.val + 1, by omega⟩⟩ :=
          congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext hj))))
        rw [if_pos hjeq, waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext (by dsimp; omega)))))
      · have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl ⟨q.val + 1, by omega⟩⟩ :=
          fun h => hj (congrArg Fin.val (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)))
        have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨q.val + 1, hq1_r⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h)
        rw [if_neg h2, if_neg h3, waveMatching_apply, waveMatching_apply]
        dsimp only [waveFun]
        rw [dif_neg hxc.symm, dif_pos rfl, dif_neg hxc.symm, dif_pos rfl]
        by_cases h1' : j.val < S.pieceOf a x
        · rw [dif_pos h1', dif_pos h1']
        · rw [dif_neg h1', dif_neg h1']
          by_cases h2' : j.val = S.pieceOf a x
          · rw [dif_pos h2', dif_pos h2']
          · rw [dif_neg h2', dif_neg h2']
            by_cases h3' : j.val ≤ q.val
            · rw [dif_pos h3', dif_pos (by omega)]
            · have hq1 : ¬ j.val ≤ q.val + 1 := by omega
              rw [dif_neg h3', dif_neg hq1]
    · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨q.val + 1, hq1_r⟩⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, waveMatching_apply]
      dsimp only [waveFun]; by_cases hax : a = x <;> simp [hax, hac]
  · by_cases hac : a = c
    · subst hac
      by_cases hj : j = q
      · subst hj; rw [if_pos rfl, waveMatching_apply]; dsimp only [waveFun]
        rw [dif_neg hxc.symm, dif_pos rfl]
        rw [if_neg (by omega), if_pos (by omega)]
      · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr q⟩ :=
          fun h => hj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
        have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl ⟨q.val + 1, by omega⟩⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
        rw [if_neg h1, if_neg h2]
        by_cases hj1 : j.val = q.val + 1
        · have hjeq : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) = .inl ⟨a, .inr ⟨q.val + 1, hq1_r⟩⟩ :=
            congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext hj1))))
          rw [if_pos hjeq, waveMatching_apply]; dsimp only [waveFun]
          rw [dif_neg hxc.symm, dif_pos rfl]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact hjeq.symm
        · have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr ⟨q.val + 1, hq1_r⟩⟩ :=
            fun h => hj1 (congrArg Fin.val (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)))
          rw [if_neg h3, waveMatching_apply, waveMatching_apply]
          dsimp only [waveFun]
          rw [dif_neg hxc.symm, dif_pos rfl, dif_neg hxc.symm, dif_pos rfl]
          have hjne : j.val ≠ q.val := fun h => hj (Fin.ext h)
          by_cases h1' : j.val < S.pieceOf a x
          · rw [if_pos h1', if_pos h1']
          · rw [if_neg h1', if_neg h1']
            by_cases h2' : j.val < q.val
            · rw [if_pos h2', if_pos (by omega)]
            · have hq1_lt : ¬ j.val < q.val + 1 := by omega
              rw [if_neg h2', if_neg hjne, if_neg hq1_lt, if_neg hj1]
    · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr ⟨q.val + 1, hq1_r⟩⟩ :=
        fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, waveMatching_apply]
      dsimp only [waveFun]; by_cases hax : a = x <;> simp [hax, hac]
  · simp [waveMatching_apply, waveFun]

/-- Step 4b: finishing a wave matching when `q + 1 = pieceOf c z` yields
`settledMatching (blockingMove μ x c)` with `z` single at `pieceIdx z c`. -/
theorem blockingMove_wave_finish (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val + 1 = S.pieceOf c z)
    (hne0 : (Sum.inl x : C ⊕ P) ≠ .inl c) (hneq0 : μ.val (.inl x) ≠ .inl c)
    (hne : (Sum.inl ⟨c, .inr q⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩)
    (hneq : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inr q⟩) ≠
            .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) :
    blockingMove (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)) hne hneq =
      S.settledMatching (blockingMove μ hne0 hneq0) (S.singleSlot z (S.pieceIdx z c))
        (S.singleSlot_le z (S.pieceIdx z c)) := by
  set μ' := blockingMove μ hne0 hneq0 with hμ'_def
  have hμ'x : μ'.val (.inl x) = .inl c := by rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx]; simp
  have hμ'c : μ'.val (.inl c) = .inl x := by
    rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx]; simp [hne0.symm]
  have hμ'z : μ'.val (.inl z) = .inl z := by
    rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
    simp [show (Sum.inl z : C ⊕ P) ≠ .inl x from fun h => hxz (Sum.inl.inj h).symm,
          show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
  have hμz : μ.val (.inl z) = .inl c := by rw [← hμc, μ.property]
  have hu : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inr q⟩) = .inl ⟨c, .inr q⟩ := by
    rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hv : (S.waveMatching hxc hxz hcz hμx hμc hpq (by omega)).val (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) =
      .inl ⟨z, .inl (S.pieceIdx z c)⟩ := by
    rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hxc.symm, dif_pos rfl]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_pos (by omega)]
  apply Subtype.ext; ext w
  rw [blockingMove_single_apply _ hne hneq hu, hv]
  rcases w with ⟨a, j | j⟩ | r
  · by_cases hax : a = x
    · subst hax
      have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
        fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
        fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
        fun h => hxz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
      dsimp only [waveFun, settledFun]; rw [dif_pos rfl]
      have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a = S.pieceOf a c := by
        simp [pivotOf, hμ'x, hxc.symm]
      split_ifs <;> first | rfl | (rw [hp] at *; omega) | simp [hμ'x, hxc.symm]
    · by_cases hac : a = c
      · subst hac
        have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr q⟩ :=
          fun h => sigma_inl_ne_inr (Sum.inl.inj h)
        rw [if_neg h1]
        by_cases hj : j.val = q.val + 1
        · have hjeq : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) = .inl ⟨a, .inl ⟨q.val + 1, by omega⟩⟩ :=
            congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext hj))))
          rw [if_pos hjeq, settledMatching_apply]; dsimp only [settledFun]
          have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z a)) a = S.pieceOf a x := by
            simp [pivotOf, hμ'c, hxc]
          rw [dif_neg (by rw [hp]; omega), dif_pos (by rw [hp]; omega)]
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext (by dsimp; omega)))))
        · have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl ⟨q.val + 1, by omega⟩⟩ :=
            fun h => hj (congrArg Fin.val (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2)))
          have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z a)⟩ :=
            fun h => hcz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
          dsimp only [waveFun, settledFun]; rw [dif_neg hax, dif_pos rfl]
          have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z a)) a = S.pieceOf a x := by
            simp [pivotOf, hμ'c, hxc]
          split_ifs <;> first | rfl | (rw [hp] at *; omega) | simp [hμ'c, hxc]
      · by_cases haz : a = z
        · subst haz
          have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h1, if_neg h2]
          by_cases hj : j = S.pieceIdx a c
          · subst hj; rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
            have hp : S.pivotOf μ' (S.singleSlot a (S.pieceIdx a c)) a = (S.pieceIdx a c).val := by
              simp [pivotOf, hμ'z, singleSlot]
            rw [dif_neg (by omega), dif_neg (by omega), hμ'z]; simp
          · have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inl (S.pieceIdx a c)⟩ :=
              fun h => hj (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
            rw [if_neg h3, waveMatching_apply, settledMatching_apply]
            dsimp only [waveFun, settledFun]; rw [dif_neg hax, dif_neg hac]
            have hp1 : S.pivotOf μ (fun _ => 0) a = (S.pieceIdx a c).val := by
              simp [pivotOf, hμz, hcz, pieceIdx]
            have hp2 : S.pivotOf μ' (S.singleSlot a (S.pieceIdx a c)) a = (S.pieceIdx a c).val := by
              simp [pivotOf, hμ'z, singleSlot]
            have hne_val : j.val ≠ (S.pieceIdx a c).val := fun h => hj (Fin.ext h)
            by_cases hlt : j.val < (S.pieceIdx a c).val
            · rw [dif_pos (by omega), dif_pos (by omega)]
            · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        · have h1 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h2 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
            fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          have h3 : (Sum.inl ⟨a, .inl j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
            fun h => haz (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
          rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
          dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
          have hμa : μ'.val (.inl a) = μ.val (.inl a) := by
            rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
            simp [show (Sum.inl a : C ⊕ P) ≠ .inl x from fun h => hax (Sum.inl.inj h),
                  show (Sum.inl a : C ⊕ P) ≠ .inl c from fun h => hac (Sum.inl.inj h),
                  show (Sum.inl a : C ⊕ P) ≠ .inl z from fun h => haz (Sum.inl.inj h)]
          have hpa : S.pivotOf μ (fun _ => 0) a = S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a := by
            simp [pivotOf, hμa, singleSlot, haz]
          dsimp only [settledFun]; simp [hpa, hμa]
  · have h2 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    have h3 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨z, .inl (S.pieceIdx z c)⟩ :=
      fun h => sigma_inl_ne_inr (Sum.inl.inj h).symm
    by_cases hax : a = x
    · subst hax
      have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
        fun h => hxc (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
      dsimp only [waveFun, settledFun]; rw [dif_pos rfl]
      have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a = S.pieceOf a c := by
        simp [pivotOf, hμ'x, hxc.symm]
      rw [hp]
    · by_cases hac : a = c
      · subst hac
        by_cases hj : j = q
        · subst hj; rw [if_pos rfl, settledMatching_apply]; dsimp only [settledFun]
          have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z a)) a = S.pieceOf a x := by
            simp [pivotOf, hμ'c, hxc]
          rw [if_neg (by omega)]
        · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨a, .inr q⟩ :=
            fun h => hj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))
          rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
          dsimp only [waveFun, settledFun]; rw [dif_neg hax, dif_pos rfl]
          have hp : S.pivotOf μ' (S.singleSlot z (S.pieceIdx z a)) a = S.pieceOf a x := by
            simp [pivotOf, hμ'c, hxc]
          rw [hp]
          by_cases h1' : j.val < S.pieceOf a x
          · rw [if_pos h1', if_pos h1']
          · rw [if_neg h1', if_neg h1']
            have hjne : j.val ≠ q.val := fun h => hj (Fin.ext h)
            by_cases h2' : j.val < q.val
            · rw [if_pos h2']
            · rw [if_neg h2', if_neg hjne, if_neg (by omega)]
      · have h1 : (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) ≠ .inl ⟨c, .inr q⟩ :=
          fun h => hac (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
        rw [if_neg h1, if_neg h2, if_neg h3, waveMatching_apply, settledMatching_apply]
        dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
        have hpa : S.pivotOf μ (fun _ => 0) a = S.pivotOf μ' (S.singleSlot z (S.pieceIdx z c)) a := by
          by_cases haz : a = z
          · subst haz; simp [pivotOf, hμz, hμ'z, singleSlot, pieceIdx, hcz]
          · have hμa : μ'.val (.inl a) = μ.val (.inl a) := by
              rw [hμ'_def, blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
              simp [show (Sum.inl a : C ⊕ P) ≠ .inl x from fun h => hax (Sum.inl.inj h),
                    show (Sum.inl a : C ⊕ P) ≠ .inl c from fun h => hac (Sum.inl.inj h),
                    show (Sum.inl a : C ⊕ P) ≠ .inl z from fun h => haz (Sum.inl.inj h)]
            simp [pivotOf, hμa, singleSlot, haz]
        dsimp only [settledFun]; simp [hpa]
  · simp [waveMatching_apply, waveFun, settledMatching_apply, settledFun]

/-- Original shared-padding acceptability graph and strict profile. -/
def origGraph (S : SplitSpec C P pref mate k) : SimpleGraph (C ⊕ P) :=
  listGraph pref S.hirrefl S.hsymm

instance origGraphDecidable (S : SplitSpec C P pref mate k) :
    DecidableRel S.origGraph.Adj :=
  listGraphDecidable pref S.hirrefl S.hsymm

def origProfile (S : SplitSpec C P pref mate k) : GraphProfile S.origGraph :=
  listProfile pref S.hnodup S.hirrefl S.hsymm

theorem isKBlockingPair_orig_iff (S : SplitSpec C P pref mate k)
    {μ : Matching (C ⊕ P)} {u v : C ⊕ P} :
    IsKBlockingPair S.origGraph S.origProfile.rank k μ u v ↔
      S.OrigSWants μ u v ∧ S.OrigSWants μ v u := by
  constructor
  · rintro ⟨hadj, _, h1, h2⟩
    exact ⟨⟨hadj, h1⟩, ⟨S.hsymm u v hadj, h2⟩⟩
  · rintro ⟨⟨huv, h1⟩, ⟨_, h2⟩⟩
    have hneq : μ.val u ≠ v := by
      intro heq; rw [heq] at h1; have := S.hk; omega
    exact ⟨huv, hneq, h1, h2⟩

theorem mem_splitPref_wire_inl_iff (S : SplitSpec C P pref mate k)
    (a : C) (j : Fin (S.numWires a)) (u : SplitCore S.numWires) :
    .inl u ∈ S.splitPref (.inl ⟨a, .inr j⟩) ↔
      u = ⟨a, .inl ⟨j.val, by omega⟩⟩ ∨ u = ⟨a, .inl ⟨j.val + 1, by omega⟩⟩ := by
  simp [splitPref, splitCorePref]

theorem mem_splitPref_piece_piece_iff (S : SplitSpec C P pref mate k)
    (a b : C) (i : Fin (S.numWires a + 1)) (j : Fin (S.numWires b + 1)) :
    .inl ⟨b, .inl j⟩ ∈ S.splitPref (.inl ⟨a, .inl i⟩) ↔
      .inl b ∈ pref (.inl a) ∧ S.pieceOf a b = i.val ∧ j = S.pieceIdx b a := by
  dsimp [splitPref, splitCorePref]
  by_cases h0 : S.numWires a = 0
  · rw [if_pos h0]
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, hmap⟩
      cases x with
      | inr p => cases hmap
      | inl d =>
        dsimp [mapEntry] at hmap
        have hpair := Sigma.mk.inj_iff.mp (Sum.inl.inj hmap)
        rcases hpair with ⟨rfl, hslot⟩
        have hj := Sum.inl.inj (eq_of_heq hslot)
        have hpa : S.pieceOf a d ≤ 0 := h0 ▸ S.pieceOf_le a d
        have hi : i.val = 0 := by omega
        exact ⟨hx, by omega, hj.symm⟩
    · rintro ⟨hb, _, rfl⟩
      exact ⟨.inl b, hb, rfl⟩
  · rw [if_neg h0]
    have hnot_prev : (Sum.inl ⟨b, .inl j⟩ : SplitV S.numWires P) ∉ S.prevWireBlock a i := by
      dsimp [prevWireBlock]; split_ifs
      · simp only [List.mem_cons, List.mem_map, not_or]; constructor
        · intro h; exact sigma_inl_ne_inr (Sum.inl.inj h)
        · rintro ⟨_, _, h⟩; cases h
      · simp
    have hnot_next : (Sum.inl ⟨b, .inl j⟩ : SplitV S.numWires P) ∉ S.nextWireBlock a i := by
      dsimp [nextWireBlock]; split_ifs
      · simp only [List.mem_cons, List.mem_map, not_or]; constructor
        · intro h; exact sigma_inl_ne_inr (Sum.inl.inj h)
        · rintro ⟨_, _, h⟩; cases h
      · simp
    simp only [List.mem_append, hnot_prev, hnot_next, false_or, or_false, List.mem_map]
    constructor
    · rintro ⟨x, hx, hmap⟩
      cases x with
      | inr p => cases hmap
      | inl d =>
        dsimp [mapEntry] at hmap
        have hpair := Sigma.mk.inj_iff.mp (Sum.inl.inj hmap)
        rcases hpair with ⟨rfl, hslot⟩
        have hj := Sum.inl.inj (eq_of_heq hslot)
        rcases (S.mem_mid_inl_iff a i d (by omega)).mp hx with ⟨hmem, hp⟩
        exact ⟨hmem, hp, hj.symm⟩
    · rintro ⟨hb, hp, rfl⟩
      exact ⟨.inl b, (S.mem_mid_inl_iff a i b (by omega)).mpr ⟨hb, hp⟩, rfl⟩

theorem piece_rank_mid (S : SplitSpec C P pref mate k)
    (a : C) (i : Fin (S.numWires a + 1)) (h0 : 0 < S.numWires a) {x : C ⊕ P} (hx : x ∈ S.mid a i) :
    rankOfList (S.splitPref (.inl ⟨a, .inl i⟩)) (S.mapEntry a x) =
      (S.prevWireBlock a i).length + rankOfList (S.mid a i) x := by
  have hnd := S.splitPref_nodup (.inl ⟨a, .inl i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  rcases List.append_of_mem hx with ⟨m1, m2, hm⟩
  have h1 : S.prevWireBlock a i ++ (S.mid a i).map (S.mapEntry a) ++ S.nextWireBlock a i =
      (S.prevWireBlock a i ++ m1.map (S.mapEntry a)) ++
        S.mapEntry a x :: (m2.map (S.mapEntry a) ++ S.nextWireBlock a i) := by
    rw [hm]; simp [List.append_assoc]
  rw [h1] at hnd ⊢
  rw [rankOfList_append_cons hnd]
  have hnd_mid : (m1 ++ x :: m2).Nodup := hm ▸ S.mid_nodup a i
  rw [hm, rankOfList_append_cons hnd_mid]
  simp [List.length_append, List.length_map, Nat.add_assoc]

theorem piece_rank_same_ext_iff (S : SplitSpec C P pref mate k)
    (a : C) (i : Fin (S.numWires a + 1)) {d1 d2 : C}
    (hd1 : .inl d1 ∈ pref (.inl a)) (hd2 : .inl d2 ∈ pref (.inl a))
    (hp1 : S.pieceOf a d1 = i.val) (hp2 : S.pieceOf a d2 = i.val) :
    rankOfList (S.splitPref (.inl ⟨a, .inl i⟩)) (.inl ⟨d1, .inl (S.pieceIdx d1 a)⟩) + k ≤
      rankOfList (S.splitPref (.inl ⟨a, .inl i⟩)) (.inl ⟨d2, .inl (S.pieceIdx d2 a)⟩) ↔
    rankOfList (pref (.inl a)) (.inl d1) + k ≤ rankOfList (pref (.inl a)) (.inl d2) := by
  change rankOfList (S.splitPref (.inl ⟨a, .inl i⟩)) (S.mapEntry a (.inl d1)) + k ≤
      rankOfList (S.splitPref (.inl ⟨a, .inl i⟩)) (S.mapEntry a (.inl d2)) ↔ _
  by_cases h0 : S.numWires a = 0
  · dsimp [splitPref, splitCorePref]; rw [if_pos h0]
    rw [rankOfList_map_injective (S.mapEntry_injective a),
        rankOfList_map_injective (S.mapEntry_injective a)]
  · have hm1 := (S.mem_mid_inl_iff a i d1 (by omega)).mpr ⟨hd1, hp1⟩
    have hm2 := (S.mem_mid_inl_iff a i d2 (by omega)).mpr ⟨hd2, hp2⟩
    rw [S.piece_rank_mid a i (by omega) hm1, S.piece_rank_mid a i (by omega) hm2]
    have hiff := S.mid_same_piece_rank_iff a i d1 d2 (by omega) hm1 hm2
    omega

theorem not_splitSWants_of_nonFinal_nbr (S : SplitSpec C P pref mate k)
    {ν : Matching (SplitV S.numWires P)} {c b : C}
    (h0c : 0 < S.numWires c) (hbc : .inl b ∈ pref (.inl c)) (hlt : S.pieceOf c b < S.numWires c)
    (hν : (∃ (hpos : 0 < (S.pieceIdx b c).val),
            ν.val (.inl ⟨b, .inl (S.pieceIdx b c)⟩) = .inl ⟨b, .inr ⟨(S.pieceIdx b c).val - 1, by
              have := (S.pieceIdx b c).isLt; omega⟩⟩) ∨
          (∃ d : C, .inl d ∈ pref (.inl b) ∧ S.pieceOf b d = S.pieceOf b c ∧
            ν.val (.inl ⟨b, .inl (S.pieceIdx b c)⟩) = .inl ⟨d, .inl (S.pieceIdx d b)⟩)) :
    ¬ S.SplitSWants ν (.inl ⟨b, .inl (S.pieceIdx b c)⟩) (.inl ⟨c, .inl (S.pieceIdx c b)⟩) := by
  rintro ⟨hmem, hr⟩
  have hcb : .inl c ∈ pref (.inl b) := S.hsymm (.inl c) (.inl b) hbc
  rcases S.nonFinal_nbr_no_steal c b h0c hbc hlt with ⟨hlast, hnosteal⟩
  rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem)] at hr
  rcases hν with ⟨hpos, hmatch⟩ | ⟨d, hd, hpd, hmatch⟩
  · have h0b : 0 < S.numWires b := by dsimp [pieceIdx] at hpos; omega
    have hm_prev : (Sum.inl ⟨b, .inr ⟨(S.pieceIdx b c).val - 1, by
        have := (S.pieceIdx b c).isLt; omega⟩⟩ : SplitV S.numWires P) ∈
        S.splitPref (.inl ⟨b, .inl (S.pieceIdx b c)⟩) := by
      dsimp [splitPref, splitCorePref]; rw [if_neg (by omega)]
      dsimp [prevWireBlock]; rw [dif_pos hpos]; simp
    rw [hmatch, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_prev),
        S.piece_rank_prevWire b (S.pieceIdx b c) h0b hpos] at hr
    have := rankOfList_ge_one (S.splitPref (.inl ⟨b, .inl (S.pieceIdx b c)⟩))
      (.inl ⟨c, .inl (S.pieceIdx c b)⟩)
    have := S.hk; omega
  · have hm_d : (Sum.inl ⟨d, .inl (S.pieceIdx d b)⟩ : SplitV S.numWires P) ∈
        S.splitPref (.inl ⟨b, .inl (S.pieceIdx b c)⟩) :=
      (S.mem_splitPref_piece_piece_iff b d (S.pieceIdx b c) (S.pieceIdx d b)).mpr ⟨hd, hpd, rfl⟩
    rw [hmatch, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_d)] at hr
    have horig := (S.piece_rank_same_ext_iff b (S.pieceIdx b c) hcb hd rfl hpd).mp hr
    exact hnosteal d hd horig

/-- Every non-single core vertex in an acceptable pads-paired matching is matched to another
core neighbor in `pref`. -/
theorem orig_core_partner (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    {a : C} (hns : μ.val (.inl a) ≠ .inl a) :
    ∃ d : C, μ.val (.inl a) = .inl d ∧ d ≠ a ∧ .inl d ∈ pref (.inl a) := by
  cases hμ : μ.val (.inl a) with
  | inr p =>
    exfalso
    have h1 : μ.val (.inr p) = .inl a := by rw [← hμ, μ.property]
    rw [hpad p] at h1; cases h1
  | inl d =>
    have hda : d ≠ a := fun h => hns (by rw [hμ, h])
    have hadj : S.origGraph.Adj (.inl a) (.inl d) := hμ ▸ (hacc (.inl a)).resolve_left hns
    exact ⟨d, rfl, hda, hadj⟩

/-- Helper: in a settled matching, a piece strictly past its pivot is matched to `prevWire` (rank 1)
and cannot `k`-want any neighbor. -/
theorem settled_not_swants_of_gt_pivot (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {s : C → ℕ} (hs : ∀ c, s c ≤ S.numWires c) {a : C} {i : Fin (S.numWires a + 1)}
    (hgt : S.pivotOf μ s a < i.val) (w : SplitV S.numWires P) :
    ¬ S.SplitSWants (S.settledMatching μ s hs) (.inl ⟨a, .inl i⟩) w := by
  rintro ⟨hmem, hr⟩
  have h0a : 0 < S.numWires a := by omega
  have hpos : 0 < i.val := by omega
  have hν : (S.settledMatching μ s hs).val (.inl ⟨a, .inl i⟩) =
      .inl ⟨a, .inr ⟨i.val - 1, by omega⟩⟩ := by
    rw [settledMatching_apply]; dsimp [settledFun]; rw [dif_neg (by omega), dif_pos hgt]
  have hmem_prev : (Sum.inl ⟨a, .inr ⟨i.val - 1, by omega⟩⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨a, .inl i⟩) := by
    dsimp [splitPref, splitCorePref]; rw [if_neg (by omega)]
    dsimp [prevWireBlock]; rw [dif_pos hpos]; simp
  rw [hν, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem),
      listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_prev),
      S.piece_rank_prevWire a i h0a hpos] at hr
  have := rankOfList_ge_one (S.splitPref (.inl ⟨a, .inl i⟩)) w
  have := S.hk; omega

/-- In a settled matching with unique single vertex `τ` at slot `s`, the only possible
blocking pair involving a wire vertex is `(⟨τ, inl s⟩, ⟨τ, inr s⟩)`. -/
theorem settled_wire_bp (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)} {τ : C}
    {s : Fin (S.numWires τ + 1)}
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (hτ : μ.val (.inl τ) = .inl τ) (huniq : ∀ x : C ⊕ P, x ≠ .inl τ → μ.val x ≠ x)
    {a : C} {j : Fin (S.numWires a)} {w : SplitV S.numWires P}
    (hbp : IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)) (.inl ⟨a, .inr j⟩) w) :
    ∃ hlt : s.val < S.numWires τ,
      (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) = .inl ⟨τ, .inr ⟨s.val, hlt⟩⟩ ∧
      w = .inl ⟨τ, .inl s⟩ := by
  set ν := S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)
  rcases S.isKBlockingPair_split_iff.mp hbp with ⟨h1, h2⟩
  rcases w with u | p
  · have hu := (S.mem_splitPref_wire_inl_iff a j u).mp h1.1
    have h1r := h1.2
    rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl h1.1)] at h1r
    by_cases hlt_p : j.val < S.pivotOf μ (S.singleSlot τ s) a
    · exfalso
      have hνw : ν.val (.inl ⟨a, .inr j⟩) = .inl ⟨a, .inl ⟨j.val, by omega⟩⟩ := by
        dsimp [ν]; rw [settledMatching_apply]; dsimp [settledFun]; rw [if_pos hlt_p]
      have hmem_l : (Sum.inl ⟨a, .inl ⟨j.val, by omega⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨a, .inr j⟩) := (S.mem_splitPref_wire_inl_iff a j _).mpr (Or.inl rfl)
      rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_l),
          S.wire_rank_left a j] at h1r
      have := rankOfList_ge_one (S.splitPref (.inl ⟨a, .inr j⟩)) (.inl u)
      have := S.hk; omega
    · have hνw : ν.val (.inl ⟨a, .inr j⟩) = .inl ⟨a, .inl ⟨j.val + 1, by omega⟩⟩ := by
        dsimp [ν]; rw [settledMatching_apply]; dsimp [settledFun]; rw [if_neg hlt_p]
      have hmem_r : (Sum.inl ⟨a, .inl ⟨j.val + 1, by omega⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨a, .inr j⟩) := (S.mem_splitPref_wire_inl_iff a j _).mpr (Or.inr rfl)
      rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_r),
          S.wire_rank_right a j] at h1r
      have hu_left : u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := by
        rcases hu with rfl | rfl
        · rfl
        · rw [S.wire_rank_right a j] at h1r; have := S.hk; omega
      rw [hu_left] at h2 ⊢
      have h2r := h2.2
      rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl h2.1)] at h2r
      have h0a : 0 < S.numWires a := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      by_cases hgt_p : S.pivotOf μ (S.singleSlot τ s) a < j.val
      · exfalso
        exact S.settled_not_swants_of_gt_pivot (S.singleSlot_le τ s) (i := ⟨j.val, by omega⟩) hgt_p _ h2
      · have heq_p : j.val = S.pivotOf μ (S.singleSlot τ s) a := by omega
        by_cases haτ : a = τ
        · subst haτ
          have hpτ : S.pivotOf μ (S.singleSlot a s) a = s.val := by
            simp [pivotOf, hτ, singleSlot]
          have hjs : j.val = s.val := by omega
          have hlt_s : s.val < S.numWires a := hjs ▸ j.isLt
          refine ⟨hlt_s, ?_, ?_⟩
          · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext hjs))))
          · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext hjs))))
        · exfalso
          have hns : μ.val (.inl a) ≠ .inl a := huniq (.inl a) (fun h => haτ (Sum.inl.inj h))
          rcases S.orig_core_partner hacc hpad hns with ⟨d, hμa, hda, hd_mem⟩
          have hpa : S.pivotOf μ (S.singleSlot τ s) a = S.pieceOf a d := by
            simp [pivotOf, hμa, hda]
          have hνu : ν.val (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩) = .inl ⟨d, .inl (S.pieceIdx d a)⟩ := by
            dsimp [ν]; rw [settledMatching_apply]
            have hnot1 : ¬ j.val < S.pivotOf μ (S.singleSlot τ s) a := by omega
            have hnot2 : ¬ S.pivotOf μ (S.singleSlot τ s) a < j.val := by omega
            simp [settledFun, hnot1, hnot2, hμa, hda]
          have hmem_d : (Sum.inl ⟨d, .inl (S.pieceIdx d a)⟩ : SplitV S.numWires P) ∈
              S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩) :=
            (S.mem_splitPref_piece_piece_iff a d ⟨j.val, by omega⟩ (S.pieceIdx d a)).mpr
              ⟨hd_mem, by dsimp; omega, rfl⟩
          rw [hνu, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_d)] at h2r
          have hmid_d : .inl d ∈ S.mid a ⟨j.val, by omega⟩ :=
            (S.mem_mid_inl_iff a ⟨j.val, by omega⟩ d h0a).mpr ⟨hd_mem, by dsimp; omega⟩
          have hgap := S.piece_rank_nextWire_sub_ext a ⟨j.val, by omega⟩ h0a j.isLt hmid_d
          change rankOfList (S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩))
              (.inl ⟨d, .inl (S.pieceIdx d a)⟩) + k ≤
            rankOfList (S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩)) (.inl ⟨a, .inr j⟩) at hgap
          have := S.hk; omega
  · exfalso
    exact S.splitSWants_not_pad (S.settledMatching_pad μ (S.singleSlot τ s) (S.singleSlot_le τ s)) p _ h2

/-- Helper: in a settled matching, a non-single core vertex `b` placed in a non-final piece of
split vertex `c` cannot `k`-want `c`. -/
theorem settled_not_swants_nonFinal_nbr (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {s : C → ℕ} (hs : ∀ c, s c ≤ S.numWires c)
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    {c b : C} (h0c : 0 < S.numWires c) (hbc : .inl b ∈ pref (.inl c))
    (hlt : S.pieceOf c b < S.numWires c) (hns : μ.val (.inl b) ≠ .inl b) :
    ¬ S.SplitSWants (S.settledMatching μ s hs)
        (.inl ⟨b, .inl (S.pieceIdx b c)⟩) (.inl ⟨c, .inl (S.pieceIdx c b)⟩) := by
  rcases S.orig_core_partner hacc hpad hns with ⟨d, hμb, hdb, hd_mem⟩
  have hpb : S.pivotOf μ s b = S.pieceOf b d := by simp [pivotOf, hμb, hdb]
  have hlast : S.pieceOf b c = S.numWires b := (S.nonFinal_nbr_no_steal c b h0c hbc hlt).1
  have hle : S.pieceOf b d ≤ S.pieceOf b c := hlast ▸ S.pieceOf_le b d
  apply S.not_splitSWants_of_nonFinal_nbr h0c hbc hlt
  by_cases hgt : S.pieceOf b d < S.pieceOf b c
  · left
    refine ⟨by dsimp [pieceIdx]; omega, ?_⟩
    rw [settledMatching_apply]; dsimp [settledFun]
    rw [dif_neg (by rw [hpb]; dsimp [pieceIdx]; omega),
        dif_pos (by rw [hpb]; dsimp [pieceIdx]; omega)]
  · right
    refine ⟨d, hd_mem, by omega, ?_⟩
    rw [settledMatching_apply]; dsimp [settledFun]
    rw [dif_neg (by rw [hpb]; dsimp [pieceIdx]; omega),
        dif_neg (by rw [hpb]; dsimp [pieceIdx]; omega), hμb]
    simp [hdb]

/-- Full classification of blocking pairs in a settled matching `settledMatching μ (singleSlot τ s)`. -/
theorem settledMatching_isKBlockingPair_cases (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {τ : C} {s : Fin (S.numWires τ + 1)}
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (hτ : μ.val (.inl τ) = .inl τ) (huniq : ∀ x : C ⊕ P, x ≠ .inl τ → μ.val x ≠ x)
    (hndd : ∀ u v, IsKBlockingPair S.origGraph S.origProfile.rank k μ u v → μ.val u = u ∨ μ.val v = v)
    (hgap : ∀ c d1 d2 : C, 0 < S.numWires c → .inl d1 ∈ pref (.inl c) → .inl d2 ∈ pref (.inl c) →
      S.pieceOf c d1 < S.pieceOf c d2 → μ.val (.inl c) = .inl d2 → μ.val (.inl d1) = .inl d1 →
      rankOfList (pref (.inl c)) (.inl d1) + k ≤ rankOfList (pref (.inl c)) (.inl d2))
    {u v : SplitV S.numWires P}
    (hbp : IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)) u v) :
    (∃ hlt : s.val < S.numWires τ,
      (u = .inl ⟨τ, .inl s⟩ ∧ v = .inl ⟨τ, .inr ⟨s.val, hlt⟩⟩) ∨
      (v = .inl ⟨τ, .inl s⟩ ∧ u = .inl ⟨τ, .inr ⟨s.val, hlt⟩⟩)) ∨
    (∃ c z : C, τ ≠ c ∧ τ ≠ z ∧ c ≠ z ∧ μ.val (.inl c) = .inl z ∧
      S.pieceOf τ c = s.val ∧ S.pieceOf c τ ≤ S.pieceOf c z ∧
      IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) (.inl c) ∧
      ((u = .inl ⟨τ, .inl (S.pieceIdx τ c)⟩ ∧ v = .inl ⟨c, .inl (S.pieceIdx c τ)⟩) ∨
       (v = .inl ⟨τ, .inl (S.pieceIdx τ c)⟩ ∧ u = .inl ⟨c, .inl (S.pieceIdx c τ)⟩))) := by
  set ν := S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)
  rcases S.isKBlockingPair_split_iff.mp hbp with ⟨h1, h2⟩
  rcases u with ⟨a, ia | ja⟩ | p
  · rcases v with ⟨b, ib | jb⟩ | q
    · -- Both pieces: reduce via piece-piece analysis
      right
      rcases (S.mem_splitPref_piece_piece_iff a b ia ib).mp h1.1 with ⟨hab, hia, rfl⟩
      have hba : .inl a ∈ pref (.inl b) := S.hsymm (.inl a) (.inl b) hab
      have hab_ne : a ≠ b := fun h => S.hirrefl (.inl a) (h ▸ hab)
      have hia_eq : ia = S.pieceIdx a b := Fin.ext hia.symm
      subst hia_eq
      -- Helper: if x ≠ τ and y ∈ pref x and SplitSWants ν x y and SplitSWants ν y x with x matched at same piece, OrigSWants μ x y
      have hsame_orig : ∀ {x y dx : C}, .inl y ∈ pref (.inl x) → .inl dx ∈ pref (.inl x) →
          μ.val (.inl x) = .inl dx → dx ≠ x → S.pieceOf x y = S.pieceOf x dx →
          S.SplitSWants ν (.inl ⟨x, .inl (S.pieceIdx x y)⟩) (.inl ⟨y, .inl (S.pieceIdx y x)⟩) →
          S.OrigSWants μ (.inl x) (.inl y) := by
        intro x y dx hxy hdx hμx hdx_ne hpeq hsw
        have hpx : S.pivotOf μ (S.singleSlot τ s) x = S.pieceOf x dx := by simp [pivotOf, hμx, hdx_ne]
        have hνx : ν.val (.inl ⟨x, .inl (S.pieceIdx x y)⟩) = .inl ⟨dx, .inl (S.pieceIdx dx x)⟩ := by
          dsimp [ν]; rw [settledMatching_apply]; dsimp [settledFun]
          rw [dif_neg (by rw [hpx]; dsimp [pieceIdx]; omega),
              dif_neg (by rw [hpx]; dsimp [pieceIdx]; omega), hμx]; simp [hdx_ne]
        have hm_dx : (Sum.inl ⟨dx, .inl (S.pieceIdx dx x)⟩ : SplitV S.numWires P) ∈
            S.splitPref (.inl ⟨x, .inl (S.pieceIdx x y)⟩) :=
          (S.mem_splitPref_piece_piece_iff x dx (S.pieceIdx x y) (S.pieceIdx dx x)).mpr ⟨hdx, hpeq.symm, rfl⟩
        have hr := hsw.2
        rw [hνx, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hsw.1),
            listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_dx)] at hr
        have horig := (S.piece_rank_same_ext_iff x (S.pieceIdx x y) hxy hdx rfl hpeq.symm).mp hr
        refine ⟨hxy, ?_⟩
        rw [hμx, listRank_eq_rankOfList _ S.hirrefl (Or.inl hxy),
            listRank_eq_rankOfList _ S.hirrefl (Or.inl hdx)]
        exact horig
      -- Helper for when τ is one side and c is the other
      have htau_case : ∀ {c : C}, τ ≠ c → .inl c ∈ pref (.inl τ) →
          S.SplitSWants ν (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) →
          S.SplitSWants ν (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) →
          ∃ z : C, τ ≠ z ∧ c ≠ z ∧ μ.val (.inl c) = .inl z ∧
            S.pieceOf τ c = s.val ∧ S.pieceOf c τ ≤ S.pieceOf c z ∧
            IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) (.inl c) := by
        intro c hτc hτc_mem hsw1 hsw2
        have hcτ_mem : .inl τ ∈ pref (.inl c) := S.hsymm _ _ hτc_mem
        have hns_c : μ.val (.inl c) ≠ .inl c := huniq (.inl c) (fun h => hτc (Sum.inl.inj h).symm)
        rcases S.orig_core_partner hacc hpad hns_c with ⟨z, hμc, hzc, hz_mem⟩
        have hτz : τ ≠ z := by
          intro h; subst h; have h1' : μ.val (.inl τ) = .inl c := by rw [← hμc, μ.property]
          rw [hτ] at h1'; exact hτc (Sum.inl.inj h1')
        have hpτ : S.pivotOf μ (S.singleSlot τ s) τ = s.val := by simp [pivotOf, hτ, singleSlot]
        have hpc : S.pivotOf μ (S.singleSlot τ s) c = S.pieceOf c z := by simp [pivotOf, hμc, hzc]
        have hτ_le : S.pieceOf τ c ≤ s.val := by
          by_contra hlt; push_neg at hlt
          exact S.settled_not_swants_of_gt_pivot (S.singleSlot_le τ s) (by rw [hpτ]; dsimp [pieceIdx]; omega) _ hsw1
        have hτ_ge : s.val ≤ S.pieceOf τ c := by
          by_contra hlt; push_neg at hlt
          exact S.settled_not_swants_nonFinal_nbr (S.singleSlot_le τ s) hacc hpad
            (by omega) hτc_mem (by omega) hns_c hsw2
        have hτ_eq : S.pieceOf τ c = s.val := by omega
        have hc_le : S.pieceOf c τ ≤ S.pieceOf c z := by
          by_contra hlt; push_neg at hlt
          exact S.settled_not_swants_of_gt_pivot (S.singleSlot_le τ s) (by rw [hpc]; dsimp [pieceIdx]; omega) _ hsw2
        have ho1 : S.OrigSWants μ (.inl τ) (.inl c) := by
          refine ⟨hτc_mem, ?_⟩
          rw [hτ, listRank_eq_rankOfList _ S.hirrefl (Or.inl hτc_mem),
              listRank_eq_rankOfList _ S.hirrefl (Or.inr rfl)]
          by_cases h0τ : S.numWires τ = 0
          · have hντ : ν.val (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) = .inl ⟨τ, .inl (S.pieceIdx τ c)⟩ := by
              dsimp [ν]; rw [settledMatching_apply]; dsimp [settledFun]
              rw [dif_neg (by rw [hpτ]; dsimp [pieceIdx]; omega),
                  dif_neg (by rw [hpτ]; dsimp [pieceIdx]; omega), hτ]; simp
            have hr := hsw1.2
            rw [hντ, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hsw1.1),
                listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inr rfl),
                rankOfList_self (S.splitPref_irrefl _)] at hr
            rw [rankOfList_self (S.hirrefl _)]
            change rankOfList (S.splitPref (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩)) (S.mapEntry τ (.inl c)) + k ≤ _ at hr
            dsimp [splitPref, splitCorePref] at hr
            rw [if_pos h0τ, rankOfList_map_injective (S.mapEntry_injective τ), List.length_map] at hr
            exact hr
          · exact S.orig_self_gap τ c (by omega) hτc_mem
        have ho2 : S.OrigSWants μ (.inl c) (.inl τ) := by
          by_cases hceq : S.pieceOf c τ = S.pieceOf c z
          · exact hsame_orig hcτ_mem hz_mem hμc hzc hceq hsw2
          · have hclt : S.pieceOf c τ < S.pieceOf c z := by omega
            have h0c : 0 < S.numWires c := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hclt (S.pieceOf_le c z))
            refine ⟨hcτ_mem, ?_⟩
            rw [hμc, listRank_eq_rankOfList _ S.hirrefl (Or.inl hcτ_mem),
                listRank_eq_rankOfList _ S.hirrefl (Or.inl hz_mem)]
            exact hgap c τ z h0c hcτ_mem hz_mem hclt hμc hτ
        exact ⟨z, hτz, hzc.symm, hμc, hτ_eq, hc_le, S.isKBlockingPair_orig_iff.mpr ⟨ho1, ho2⟩⟩
      by_cases haτ : a = τ
      · subst haτ
        rcases htau_case hab_ne hab h1 h2 with ⟨z, hτz, hbz, hμb, hτeq, hble, hbp0⟩
        exact ⟨b, z, hab_ne, hτz, hbz, hμb, hτeq, hble, hbp0, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hbτ : b = τ
        · subst hbτ
          rcases htau_case hab_ne.symm hba h2 h1 with ⟨z, hτz, haz, hμa, hτeq, hale, hbp0⟩
          exact ⟨a, z, hab_ne.symm, hτz, haz, hμa, hτeq, hale, hbp0, Or.inr ⟨rfl, rfl⟩⟩
        · exfalso
          have hns_a : μ.val (.inl a) ≠ .inl a := huniq (.inl a) (fun h => haτ (Sum.inl.inj h))
          have hns_b : μ.val (.inl b) ≠ .inl b := huniq (.inl b) (fun h => hbτ (Sum.inl.inj h))
          rcases S.orig_core_partner hacc hpad hns_a with ⟨da, hμa, hda, hda_mem⟩
          rcases S.orig_core_partner hacc hpad hns_b with ⟨db, hμb, hdb, hdb_mem⟩
          have hpa : S.pivotOf μ (S.singleSlot τ s) a = S.pieceOf a da := by simp [pivotOf, hμa, hda]
          have hpb : S.pivotOf μ (S.singleSlot τ s) b = S.pieceOf b db := by simp [pivotOf, hμb, hdb]
          have hale : S.pieceOf a b ≤ S.pieceOf a da := by
            by_contra hlt; push_neg at hlt
            exact S.settled_not_swants_of_gt_pivot (S.singleSlot_le τ s) (by rw [hpa]; dsimp [pieceIdx]; omega) _ h1
          have hble : S.pieceOf b a ≤ S.pieceOf b db := by
            by_contra hlt; push_neg at hlt
            exact S.settled_not_swants_of_gt_pivot (S.singleSlot_le τ s) (by rw [hpb]; dsimp [pieceIdx]; omega) _ h2
          have haeq : S.pieceOf a b = S.pieceOf a da := by
            by_contra hne
            have hlt : S.pieceOf a b < S.numWires a := lt_of_lt_of_le (by omega) (S.pieceOf_le a da)
            exact S.settled_not_swants_nonFinal_nbr (S.singleSlot_le τ s) hacc hpad (by omega) hab hlt hns_b h2
          have hbeq : S.pieceOf b a = S.pieceOf b db := by
            by_contra hne
            have hlt : S.pieceOf b a < S.numWires b := lt_of_lt_of_le (by omega) (S.pieceOf_le b db)
            exact S.settled_not_swants_nonFinal_nbr (S.singleSlot_le τ s) hacc hpad (by omega) hba hlt hns_a h1
          have ho1 := hsame_orig hab hda_mem hμa hda haeq h1
          have ho2 := hsame_orig hba hdb_mem hμb hdb hbeq h2
          rcases hndd (.inl a) (.inl b) (S.isKBlockingPair_orig_iff.mpr ⟨ho1, ho2⟩) with ha | hb
          · exact hns_a ha
          · exact hns_b hb
    · -- piece + wire
      left
      have hbp' : IsKBlockingPair S.splitGraph S.splitProfile.rank k ν (.inl ⟨b, .inr jb⟩) (.inl ⟨a, .inl ia⟩) :=
        S.isKBlockingPair_split_iff.mpr ⟨h2, h1⟩
      rcases S.settled_wire_bp hacc hpad hτ huniq hbp' with ⟨hlt, hveq, hueq⟩
      exact ⟨hlt, Or.inl ⟨hueq, hveq⟩⟩
    · exfalso
      exact S.splitSWants_not_pad (S.settledMatching_pad μ (S.singleSlot τ s) (S.singleSlot_le τ s)) q _ h2
  · -- wire + anything
    left
    rcases S.settled_wire_bp hacc hpad hτ huniq hbp with ⟨hlt, hueq, hveq⟩
    exact ⟨hlt, Or.inr ⟨hveq, hueq⟩⟩
  · exfalso
    exact S.splitSWants_not_pad (S.settledMatching_pad μ (S.singleSlot τ s) (S.singleSlot_le τ s)) p _ h1

theorem waveMatching_pad (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z) (p : P) :
    (S.waveMatching hxc hxz hcz hμx hμc hpq hqi).val (.inr p) = .inr (mate p) := rfl

theorem piece_rank_nextWire_ge (S : SplitSpec C P pref mate k) (c : C)
    (i : Fin (S.numWires c + 1)) (h0 : 0 < S.numWires c) (hpos : 0 < i.val) (hlt : i.val < S.numWires c) :
    k + 1 ≤ rankOfList (S.splitPref (.inl ⟨c, .inl i⟩)) (.inl ⟨c, .inr ⟨i.val, hlt⟩⟩) := by
  have hnd := S.splitPref_nodup (.inl ⟨c, .inl i⟩)
  dsimp [splitPref, splitCorePref] at hnd ⊢
  rw [if_neg (by omega)] at hnd ⊢
  have hprev : S.prevWireBlock c i = .inl ⟨c, .inr ⟨i.val - 1, by omega⟩⟩ :: S.pad0.map Sum.inr := by
    dsimp [prevWireBlock]; rw [dif_pos hpos]
  have hnext : S.nextWireBlock c i = .inl ⟨c, .inr ⟨i.val, hlt⟩⟩ :: (S.tailPad c i).map Sum.inr := by
    dsimp [nextWireBlock]; rw [dif_pos hlt]
  rw [hnext] at hnd ⊢
  rw [rankOfList_append_cons hnd, hprev]
  simp [S.pad0_len]; have := S.hk; omega

/-- In a wave matching, `(wire q, piece (q + 1))` is always a `k`-blocking pair. -/
theorem waveMatching_step_isKBlockingPair (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z)
    (hcz_mem : .inl z ∈ pref (.inl c)) :
    IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.waveMatching hxc hxz hcz hμx hμc hpq hqi)
      (.inl ⟨c, .inr q⟩) (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) := by
  set ν := S.waveMatching hxc hxz hcz hμx hμc hpq hqi
  have h0c : 0 < S.numWires c := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hmem1 : (Sum.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨c, .inr q⟩) := (S.mem_splitPref_wire_inl_iff c q _).mpr (Or.inr rfl)
  have hmem2 : (Sum.inl ⟨c, .inr q⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) := S.splitPref_symm _ _ hmem1
  have hνw : ν.val (.inl ⟨c, .inr q⟩) = .inl ⟨c, .inr q⟩ := by
    dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
    rw [dif_neg hxc.symm, dif_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]
  apply S.isKBlockingPair_split_iff.mpr
  refine ⟨⟨hmem1, ?_⟩, ⟨hmem2, ?_⟩⟩
  · rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem1),
        listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inr rfl),
        S.wire_rank_right c q, S.wire_rank_self c q]
    omega
  · rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem2)]
    have hr1 : rankOfList (S.splitPref (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩)) (.inl ⟨c, .inr q⟩) = 1 := by
      have h := S.piece_rank_prevWire c ⟨q.val + 1, by omega⟩ h0c (by dsimp; omega)
      have hfin : (⟨(⟨q.val + 1, by omega⟩ : Fin (S.numWires c + 1)).val - 1, by omega⟩ : Fin (S.numWires c)) = q :=
        Fin.ext (by dsimp)
      rwa [hfin] at h
    rw [hr1]
    by_cases hlt : q.val + 1 < S.pieceOf c z
    · have hq1_r : q.val + 1 < S.numWires c := lt_of_lt_of_le hlt (S.pieceOf_le c z)
      have hνp : ν.val (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) = .inl ⟨c, .inr ⟨q.val + 1, hq1_r⟩⟩ := by
        dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
        rw [dif_neg hxc.symm, dif_pos rfl, dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_pos hlt]
      have hm_n : (Sum.inl ⟨c, .inr ⟨q.val + 1, hq1_r⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) := by
        dsimp [splitPref, splitCorePref]; rw [if_neg (by omega)]
        refine List.mem_append_right _ ?_
        dsimp [nextWireBlock]; rw [dif_pos hq1_r]; simp
      rw [hνp, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_n)]
      have hge := S.piece_rank_nextWire_ge c ⟨q.val + 1, by omega⟩ h0c (by dsimp; omega) hq1_r
      dsimp at hge; omega
    · have heq : q.val + 1 = S.pieceOf c z := by omega
      have hνp : ν.val (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) = .inl ⟨z, .inl (S.pieceIdx z c)⟩ := by
        dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
        rw [dif_neg hxc.symm, dif_pos rfl, dif_neg (by omega), dif_neg (by omega),
            dif_neg (by omega), dif_neg hlt, dif_pos heq]
      have hm_z : (Sum.inl ⟨z, .inl (S.pieceIdx z c)⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) :=
        (S.mem_splitPref_piece_piece_iff c z ⟨q.val + 1, by omega⟩ (S.pieceIdx z c)).mpr
          ⟨hcz_mem, heq.symm, rfl⟩
      rw [hνp, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_z)]
      have hmid_z : .inl z ∈ S.mid c ⟨q.val + 1, by omega⟩ :=
        (S.mem_mid_inl_iff c ⟨q.val + 1, by omega⟩ z h0c).mpr ⟨hcz_mem, heq.symm⟩
      have hge := S.piece_rank_ge_of_mem_mid c ⟨q.val + 1, by omega⟩ h0c (by dsimp; omega) hmid_z
      change k + 1 ≤ rankOfList (S.splitPref (.inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩))
        (.inl ⟨z, .inl (S.pieceIdx z c)⟩) at hge
      omega

/-- Helper: in any matching `ν`, a piece matched to `prevWire` (rank 1) cannot `k`-want anything,
and a piece matched to an external neighbor in `mid` cannot `k`-want its `nextWire`. -/
theorem not_splitSWants_prevWire_match (S : SplitSpec C P pref mate k)
    {ν : Matching (SplitV S.numWires P)} {a : C} {i : Fin (S.numWires a + 1)}
    (h0a : 0 < S.numWires a) (hpos : 0 < i.val)
    (hν : ν.val (.inl ⟨a, .inl i⟩) = .inl ⟨a, .inr ⟨i.val - 1, by omega⟩⟩) (w : SplitV S.numWires P) :
    ¬ S.SplitSWants ν (.inl ⟨a, .inl i⟩) w := by
  rintro ⟨hmem, hr⟩
  have hmem_prev : (Sum.inl ⟨a, .inr ⟨i.val - 1, by omega⟩⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨a, .inl i⟩) := by
    dsimp [splitPref, splitCorePref]; rw [if_neg (by omega)]
    dsimp [prevWireBlock]; rw [dif_pos hpos]; simp
  rw [hν, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem),
      listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_prev),
      S.piece_rank_prevWire a i h0a hpos] at hr
  have := rankOfList_ge_one (S.splitPref (.inl ⟨a, .inl i⟩)) w
  have := S.hk; omega

theorem not_splitSWants_nextWire_of_ext_match (S : SplitSpec C P pref mate k)
    {ν : Matching (SplitV S.numWires P)} {a d : C} {j : Fin (S.numWires a)}
    (hd : .inl d ∈ pref (.inl a)) (hp : S.pieceOf a d = j.val)
    (hν : ν.val (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩) = .inl ⟨d, .inl (S.pieceIdx d a)⟩) :
    ¬ S.SplitSWants ν (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩) (.inl ⟨a, .inr j⟩) := by
  rintro ⟨hmem, hr⟩
  have h0a : 0 < S.numWires a := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hmem_d : (Sum.inl ⟨d, .inl (S.pieceIdx d a)⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩) :=
    (S.mem_splitPref_piece_piece_iff a d ⟨j.val, by omega⟩ (S.pieceIdx d a)).mpr ⟨hd, hp, rfl⟩
  rw [hν, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem),
      listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_d)] at hr
  have hmid_d : .inl d ∈ S.mid a ⟨j.val, by omega⟩ :=
    (S.mem_mid_inl_iff a ⟨j.val, by omega⟩ d h0a).mpr ⟨hd, hp⟩
  have hgap := S.piece_rank_nextWire_sub_ext a ⟨j.val, by omega⟩ h0a j.isLt hmid_d
  change rankOfList (S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩)) (.inl ⟨d, .inl (S.pieceIdx d a)⟩) + k ≤
    rankOfList (S.splitPref (.inl ⟨a, .inl ⟨j.val, by omega⟩⟩)) (.inl ⟨a, .inr j⟩) at hgap
  have := S.hk; omega

/-- In a wave matching, the only blocking pair involving a wire vertex is
`(⟨c, inr q⟩, ⟨c, inl ⟨q + 1, _⟩⟩)`. -/
theorem wave_wire_bp (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z)
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (huniq : ∀ y : C ⊕ P, y ≠ .inl x → μ.val y ≠ y)
    (hxc_mem : .inl c ∈ pref (.inl x))
    {a : C} {j : Fin (S.numWires a)} {w : SplitV S.numWires P}
    (hbp : IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.waveMatching hxc hxz hcz hμx hμc hpq hqi) (.inl ⟨a, .inr j⟩) w) :
    (Sum.inl ⟨a, .inr j⟩ : SplitV S.numWires P) = .inl ⟨c, .inr q⟩ ∧
      w = .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩ := by
  set ν := S.waveMatching hxc hxz hcz hμx hμc hpq hqi
  have hcx_mem : .inl x ∈ pref (.inl c) := S.hsymm _ _ hxc_mem
  have hcz_mem : .inl z ∈ pref (.inl c) := hμc ▸ (hacc (.inl c)).resolve_left (by rw [hμc]; exact fun h => hcz (Sum.inl.inj h).symm)
  rcases S.isKBlockingPair_split_iff.mp hbp with ⟨h1, h2⟩
  rcases w with u | p
  · have hu := (S.mem_splitPref_wire_inl_iff a j u).mp h1.1
    have h1r := h1.2
    rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl h1.1)] at h1r
    have h0a : 0 < S.numWires a := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    -- Helper: if wire j is matched to piece j (rank 1), contradiction
    have hno_left : ν.val (.inl ⟨a, .inr j⟩) = .inl ⟨a, .inl ⟨j.val, by omega⟩⟩ → False := by
      intro hνw
      have hmem_l : (Sum.inl ⟨a, .inl ⟨j.val, by omega⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨a, .inr j⟩) := (S.mem_splitPref_wire_inl_iff a j _).mpr (Or.inl rfl)
      rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_l), S.wire_rank_left a j] at h1r
      have := rankOfList_ge_one (S.splitPref (.inl ⟨a, .inr j⟩)) (.inl u)
      have := S.hk; omega
    -- Helper: if wire j is matched to piece (j + 1) (rank k + 1), then u = piece j
    have hright_imp_u : ν.val (.inl ⟨a, .inr j⟩) = .inl ⟨a, .inl ⟨j.val + 1, by omega⟩⟩ →
        u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := by
      intro hνw
      have hmem_r : (Sum.inl ⟨a, .inl ⟨j.val + 1, by omega⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨a, .inr j⟩) := (S.mem_splitPref_wire_inl_iff a j _).mpr (Or.inr rfl)
      rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_r), S.wire_rank_right a j] at h1r
      rcases hu with rfl | rfl
      · rfl
      · rw [S.wire_rank_right a j] at h1r; have := S.hk; omega
    by_cases hax : a = x
    · subst hax
      by_cases hlt : j.val < S.pieceOf a c
      · exfalso; apply hno_left
        dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_pos rfl, if_pos hlt]
      · exfalso
        have hu_eq : u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := hright_imp_u (by
          dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_pos rfl, if_neg hlt])
        rw [hu_eq] at h2
        by_cases hgt : S.pieceOf a c < j.val
        · exact S.not_splitSWants_prevWire_match h0a (by dsimp; omega) (by
            dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_pos rfl, dif_neg hlt, dif_pos hgt]) _ h2
        · exact S.not_splitSWants_nextWire_of_ext_match hxc_mem (by omega) (by
            dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_pos rfl, dif_neg hlt, dif_neg hgt]) h2
    · by_cases hac : a = c
      · subst hac
        by_cases h1' : j.val < S.pieceOf a x
        · exfalso; apply hno_left
          dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hax, dif_pos rfl, if_pos h1']
        · by_cases h2' : j.val < q.val
          · exfalso
            have hu_eq : u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := hright_imp_u (by
              dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
              rw [dif_neg hax, dif_pos rfl, if_neg h1', if_pos h2'])
            rw [hu_eq] at h2
            by_cases heq : j.val = S.pieceOf a x
            · exact S.not_splitSWants_nextWire_of_ext_match hcx_mem heq.symm (by
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                rw [dif_neg hax, dif_pos rfl, dif_neg h1', dif_pos heq]) h2
            · exact S.not_splitSWants_prevWire_match h0a (by dsimp; omega) (by
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                rw [dif_neg hax, dif_pos rfl, dif_neg h1', dif_neg heq, dif_pos (by omega)]) _ h2
          · by_cases h3' : j.val = q.val
            · have hjq : j = q := Fin.ext h3'
              subst hjq
              refine ⟨rfl, ?_⟩
              rcases hu with rfl | rfl
              · exfalso
                by_cases heq : j.val = S.pieceOf a x
                · exact S.not_splitSWants_nextWire_of_ext_match hcx_mem heq.symm (by
                    dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                    rw [dif_neg hax, dif_pos rfl, dif_neg h1', dif_pos heq]) h2
                · exact S.not_splitSWants_prevWire_match h0a (by dsimp; omega) (by
                    dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                    rw [dif_neg hax, dif_pos rfl, dif_neg h1', dif_neg heq, dif_pos (by omega)]) _ h2
              · rfl
            · by_cases h4' : j.val < S.pieceOf a z
              · exfalso; apply hno_left
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                rw [dif_neg hax, dif_pos rfl, if_neg h1', if_neg h2', if_neg h3', if_pos h4']
              · exfalso
                have hu_eq : u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := hright_imp_u (by
                  dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                  rw [dif_neg hax, dif_pos rfl, if_neg h1', if_neg h2', if_neg h3', if_neg h4'])
                rw [hu_eq] at h2
                by_cases h5' : j.val = S.pieceOf a z
                · exact S.not_splitSWants_nextWire_of_ext_match hcz_mem h5'.symm (by
                    dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                    rw [dif_neg hax, dif_pos rfl, dif_neg (by omega), dif_neg (by omega),
                        dif_neg (by omega), dif_neg h4', dif_pos h5']) h2
                · exact S.not_splitSWants_prevWire_match h0a (by dsimp; omega) (by
                    dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                    rw [dif_neg hax, dif_pos rfl, dif_neg (by omega), dif_neg (by omega),
                        dif_neg (by omega), dif_neg h4', dif_neg h5']) _ h2
      · -- a ≠ x, a ≠ c: agrees with settledFun μ (fun _ => 0)
        exfalso
        have hns : μ.val (.inl a) ≠ .inl a := huniq (.inl a) (fun h => hax (Sum.inl.inj h))
        rcases S.orig_core_partner hacc hpad hns with ⟨d, hμa, hda, hd_mem⟩
        have hpa : S.pivotOf μ (fun _ => 0) a = S.pieceOf a d := by simp [pivotOf, hμa, hda]
        by_cases hlt : j.val < S.pieceOf a d
        · apply hno_left
          dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
          dsimp only [settledFun]; rw [if_pos (by rw [hpa]; exact hlt)]
        · have hu_eq : u = ⟨a, .inl ⟨j.val, by omega⟩⟩ := hright_imp_u (by
            dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
            dsimp only [settledFun]; rw [if_neg (by rw [hpa]; exact hlt)])
          rw [hu_eq] at h2
          by_cases hgt : S.pieceOf a d < j.val
          · exact S.not_splitSWants_prevWire_match h0a (by dsimp; omega) (by
              dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
              dsimp only [settledFun]; rw [dif_neg (by rw [hpa]; omega), dif_pos (by rw [hpa]; omega)]) _ h2
          · exact S.not_splitSWants_nextWire_of_ext_match hd_mem (by omega) (by
              dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hax, dif_neg hac]
              dsimp only [settledFun]
              rw [dif_neg (by rw [hpa]; omega), dif_neg (by rw [hpa]; omega), hμa]; simp [hda]) h2
  · exfalso
    exact S.splitSWants_not_pad (S.waveMatching_pad hxc hxz hcz hμx hμc hpq hqi) p _ h2

/-- In a wave matching, `(⟨c, inr q⟩, ⟨c, inl ⟨q + 1, _⟩⟩)` is the unique `k`-blocking pair
(up to symmetry). -/
theorem waveMatching_isKBlockingPair_unique (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} {q : Fin (S.numWires c)}
    (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z)
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (huniq : ∀ y : C ⊕ P, y ≠ .inl x → μ.val y ≠ y)
    (hndd : ∀ u v, IsKBlockingPair S.origGraph S.origProfile.rank k μ u v → μ.val u = u ∨ μ.val v = v)
    (hxc_mem : .inl c ∈ pref (.inl x))
    (hne0 : (Sum.inl x : C ⊕ P) ≠ .inl c) (hneq0 : μ.val (.inl x) ≠ .inl c)
    (hndd' : ∀ u v, IsKBlockingPair S.origGraph S.origProfile.rank k (blockingMove μ hne0 hneq0) u v →
      (blockingMove μ hne0 hneq0).val u = u ∨ (blockingMove μ hne0 hneq0).val v = v)
    {u v : SplitV S.numWires P}
    (hbp : IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.waveMatching hxc hxz hcz hμx hμc hpq hqi) u v) :
    (u = .inl ⟨c, .inr q⟩ ∧ v = .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) ∨
    (v = .inl ⟨c, .inr q⟩ ∧ u = .inl ⟨c, .inl ⟨q.val + 1, by omega⟩⟩) := by
  set ν := S.waveMatching hxc hxz hcz hμx hμc hpq hqi
  set μ' := blockingMove μ hne0 hneq0
  have hcx_mem : .inl x ∈ pref (.inl c) := S.hsymm _ _ hxc_mem
  have hcz_mem : .inl z ∈ pref (.inl c) :=
    hμc ▸ (hacc (.inl c)).resolve_left (by rw [hμc]; exact fun h => hcz (Sum.inl.inj h).symm)
  have h0c : 0 < S.numWires c := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  rcases S.isKBlockingPair_split_iff.mp hbp with ⟨h1, h2⟩
  rcases u with ⟨a, ia | ja⟩ | p
  · rcases v with ⟨b, ib | jb⟩ | p
    · -- Both pieces: impossible
      exfalso
      rcases (S.mem_splitPref_piece_piece_iff a b ia ib).mp h1.1 with ⟨hab, hia, rfl⟩
      have hba : .inl a ∈ pref (.inl b) := S.hsymm _ _ hab
      have hab_ne : a ≠ b := fun h => S.hirrefl (.inl a) (h ▸ hab)
      have hia_eq : ia = S.pieceIdx a b := Fin.ext hia.symm
      subst hia_eq
      -- Classify ν at any piece ⟨y, inl (pieceIdx y w)⟩
      have hclass : ∀ (y w : C), .inl w ∈ pref (.inl y) →
          (∃ hpos : 0 < (S.pieceIdx y w).val,
            ν.val (.inl ⟨y, .inl (S.pieceIdx y w)⟩) =
              .inl ⟨y, .inr ⟨(S.pieceIdx y w).val - 1, by have := (S.pieceIdx y w).isLt; omega⟩⟩) ∨
          (0 < S.numWires y ∧ S.pieceOf y w < S.numWires y) ∨
          (∃ d : C, .inl d ∈ pref (.inl y) ∧ S.pieceOf y d = S.pieceOf y w ∧
            ν.val (.inl ⟨y, .inl (S.pieceIdx y w)⟩) = .inl ⟨d, .inl (S.pieceIdx d y)⟩ ∧
            (y = x → d = c) ∧ (y = c → d = z) ∧ (y ≠ x → y ≠ c → μ.val (.inl y) = .inl d)) := by
        intro y w _
        by_cases hyx : y = x
        · subst hyx
          by_cases hlt : S.pieceOf y w < S.pieceOf y c
          · right; left; exact ⟨by have := S.pieceOf_le y c; omega, lt_of_lt_of_le hlt (S.pieceOf_le y c)⟩
          · by_cases hgt : S.pieceOf y c < S.pieceOf y w
            · left; refine ⟨by dsimp [pieceIdx]; omega, ?_⟩
              dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
              rw [dif_pos rfl, dif_neg (by dsimp [pieceIdx]; exact hlt), dif_pos (by dsimp [pieceIdx]; exact hgt)]
            · right; right; refine ⟨c, hxc_mem, by omega, ?_, fun _ => rfl, fun h => (hxc h).elim, fun h => (h rfl).elim⟩
              dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
              rw [dif_pos rfl, dif_neg (by dsimp [pieceIdx]; exact hlt), dif_neg (by dsimp [pieceIdx]; exact hgt)]
        · by_cases hyc : y = c
          · subst hyc
            by_cases hlt_r : S.pieceOf y w < S.numWires y
            · right; left; exact ⟨h0c, hlt_r⟩
            · have heq_r : S.pieceOf y w = S.numWires y := Nat.le_antisymm (S.pieceOf_le y w) (by omega)
              by_cases hgt_z : S.pieceOf y z < S.pieceOf y w
              · left; refine ⟨by dsimp [pieceIdx]; omega, ?_⟩
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                rw [dif_neg hyx, dif_pos rfl, dif_neg (by dsimp [pieceIdx]; omega),
                    dif_neg (by dsimp [pieceIdx]; omega), dif_neg (by dsimp [pieceIdx]; omega),
                    dif_neg (by dsimp [pieceIdx]; omega), dif_neg (by dsimp [pieceIdx]; omega)]
              · have hle_z := S.pieceOf_le y z
                have heq_z : S.pieceOf y w = S.pieceOf y z := Nat.le_antisymm (by omega) (by omega)
                right; right
                refine ⟨z, hcz_mem, heq_z.symm, ?_, fun h => (hyx h).elim, fun _ => rfl, fun _ h => (h rfl).elim⟩
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]
                rw [dif_neg hyx, dif_pos rfl, dif_neg (by dsimp [pieceIdx]; omega),
                    dif_neg (by dsimp [pieceIdx]; omega), dif_neg (by dsimp [pieceIdx]; omega),
                    dif_neg (by dsimp [pieceIdx]; omega), dif_pos (by dsimp [pieceIdx]; omega)]
          · have hns : μ.val (.inl y) ≠ .inl y := huniq (.inl y) (fun h => hyx (Sum.inl.inj h))
            rcases S.orig_core_partner hacc hpad hns with ⟨d, hμy, hdy, hd_mem⟩
            have hpy : S.pivotOf μ (fun _ => 0) y = S.pieceOf y d := by simp [pivotOf, hμy, hdy]
            by_cases hlt : S.pieceOf y w < S.pieceOf y d
            · right; left; exact ⟨by have := S.pieceOf_le y d; omega, lt_of_lt_of_le hlt (S.pieceOf_le y d)⟩
            · by_cases hgt : S.pieceOf y d < S.pieceOf y w
              · left; refine ⟨by dsimp [pieceIdx]; omega, ?_⟩
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hyx, dif_neg hyc]
                dsimp only [settledFun]
                rw [dif_neg (by rw [hpy]; dsimp [pieceIdx]; omega), dif_pos (by rw [hpy]; dsimp [pieceIdx]; omega)]
              · right; right
                refine ⟨d, hd_mem, by omega, ?_, fun h => (hyx h).elim, fun h => (hyc h).elim, fun _ _ => hμy⟩
                dsimp [ν]; rw [waveMatching_apply]; dsimp only [waveFun]; rw [dif_neg hyx, dif_neg hyc]
                dsimp only [settledFun]
                rw [dif_neg (by rw [hpy]; dsimp [pieceIdx]; omega),
                    dif_neg (by rw [hpy]; dsimp [pieceIdx]; omega), hμy]; simp [hdy]
      -- Neither side can be nonFinal (case 2) or prevWire (case 1)
      have hno_nonFinal : ∀ {y w : C}, .inl w ∈ pref (.inl y) →
          S.SplitSWants ν (.inl ⟨w, .inl (S.pieceIdx w y)⟩) (.inl ⟨y, .inl (S.pieceIdx y w)⟩) →
          ¬ (0 < S.numWires y ∧ S.pieceOf y w < S.numWires y) := by
        intro y w hyw hsw ⟨h0y, hlt_y⟩
        have hwy : .inl y ∈ pref (.inl w) := S.hsymm _ _ hyw
        have hlast := (S.nonFinal_nbr_no_steal y w h0y hyw hlt_y).1
        rcases hclass w y hwy with hprev | ⟨_, hlt_w⟩ | ⟨d, hd, hpd, hνw, _⟩
        · exact S.not_splitSWants_of_nonFinal_nbr h0y hyw hlt_y (Or.inl hprev) hsw
        · omega
        · exact S.not_splitSWants_of_nonFinal_nbr h0y hyw hlt_y (Or.inr ⟨d, hd, hpd, hνw⟩) hsw
      have hca : ∃ da : C, .inl da ∈ pref (.inl a) ∧ S.pieceOf a da = S.pieceOf a b ∧
          ν.val (.inl ⟨a, .inl (S.pieceIdx a b)⟩) = .inl ⟨da, .inl (S.pieceIdx da a)⟩ ∧
          (a = x → da = c) ∧ (a = c → da = z) ∧ (a ≠ x → a ≠ c → μ.val (.inl a) = .inl da) := by
        rcases hclass a b hab with ⟨hpos, hνa⟩ | hnf | hext
        · exact (S.not_splitSWants_prevWire_match (by dsimp [pieceIdx] at hpos; have := S.pieceOf_le a b; omega) hpos hνa _ h1).elim
        · exact (hno_nonFinal hab h2 hnf).elim
        · exact hext
      have hcb : ∃ db : C, .inl db ∈ pref (.inl b) ∧ S.pieceOf b db = S.pieceOf b a ∧
          ν.val (.inl ⟨b, .inl (S.pieceIdx b a)⟩) = .inl ⟨db, .inl (S.pieceIdx db b)⟩ ∧
          (b = x → db = c) ∧ (b = c → db = z) ∧ (b ≠ x → b ≠ c → μ.val (.inl b) = .inl db) := by
        rcases hclass b a hba with ⟨hpos, hνb⟩ | hnf | hext
        · exact (S.not_splitSWants_prevWire_match (by dsimp [pieceIdx] at hpos; have := S.pieceOf_le b a; omega) hpos hνb _ h2).elim
        · exact (hno_nonFinal hba h1 hnf).elim
        · exact hext
      rcases hca with ⟨da, hda_mem, hpa, hνa, hax_d, hac_d, ha_rest⟩
      rcases hcb with ⟨db, hdb_mem, hpb, hνb, hbx_d, hbc_d, hb_rest⟩
      -- Convert SplitSWants to rankOfList inequalities in pref
      have hra : rankOfList (pref (.inl a)) (.inl b) + k ≤ rankOfList (pref (.inl a)) (.inl da) := by
        have hm_da : (Sum.inl ⟨da, .inl (S.pieceIdx da a)⟩ : SplitV S.numWires P) ∈
            S.splitPref (.inl ⟨a, .inl (S.pieceIdx a b)⟩) :=
          (S.mem_splitPref_piece_piece_iff a da (S.pieceIdx a b) (S.pieceIdx da a)).mpr ⟨hda_mem, hpa, rfl⟩
        have hr := h1.2
        rw [hνa, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl h1.1),
            listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_da)] at hr
        exact (S.piece_rank_same_ext_iff a (S.pieceIdx a b) hab hda_mem rfl hpa).mp hr
      have hrb : rankOfList (pref (.inl b)) (.inl a) + k ≤ rankOfList (pref (.inl b)) (.inl db) := by
        have hm_db : (Sum.inl ⟨db, .inl (S.pieceIdx db b)⟩ : SplitV S.numWires P) ∈
            S.splitPref (.inl ⟨b, .inl (S.pieceIdx b a)⟩) :=
          (S.mem_splitPref_piece_piece_iff b db (S.pieceIdx b a) (S.pieceIdx db b)).mpr ⟨hdb_mem, hpb, rfl⟩
        have hr := h2.2
        rw [hνb, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl h2.1),
            listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_db)] at hr
        exact (S.piece_rank_same_ext_iff b (S.pieceIdx b a) hba hdb_mem rfl hpb).mp hr
      -- Helper for μ' contradiction when one side is x and the other is y ≠ x
      have hx_contra : ∀ {y dy : C}, y ≠ x → .inl y ∈ pref (.inl x) → .inl dy ∈ pref (.inl y) →
          (y = c → dy = z) → (y ≠ x → y ≠ c → μ.val (.inl y) = .inl dy) →
          rankOfList (pref (.inl x)) (.inl y) + k ≤ rankOfList (pref (.inl x)) (.inl c) →
          rankOfList (pref (.inl y)) (.inl x) + k ≤ rankOfList (pref (.inl y)) (.inl dy) → False := by
        intro y dy hyx hxy hdy hyc hy_rest hrx hry
        have hyc' : y ≠ c := by
          intro h; subst h; have := S.hk; omega
        have hyz : y ≠ z := by
          intro h; subst h; exact S.split_triangle_free c x y h0c hcx_mem hcz_mem (S.hsymm _ _ hxy)
        have hμy : μ.val (.inl y) = .inl dy := hy_rest hyx hyc'
        have hμ'x : μ'.val (.inl x) = .inl c := by
          dsimp [μ']; rw [blockingMove_single_apply μ hne0 hneq0 hμx]; simp
        have hμ'y : μ'.val (.inl y) = .inl dy := by
          dsimp [μ']; rw [blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
          simp [show (Sum.inl y : C ⊕ P) ≠ .inl x from fun h => hyx (Sum.inl.inj h),
                show (Sum.inl y : C ⊕ P) ≠ .inl c from fun h => hyc' (Sum.inl.inj h),
                show (Sum.inl y : C ⊕ P) ≠ .inl z from fun h => hyz (Sum.inl.inj h), hμy]
        have ho1 : S.OrigSWants μ' (.inl x) (.inl y) := by
          refine ⟨hxy, ?_⟩
          rw [hμ'x, listRank_eq_rankOfList _ S.hirrefl (Or.inl hxy),
              listRank_eq_rankOfList _ S.hirrefl (Or.inl hxc_mem)]
          exact hrx
        have ho2 : S.OrigSWants μ' (.inl y) (.inl x) := by
          refine ⟨S.hsymm _ _ hxy, ?_⟩
          rw [hμ'y, listRank_eq_rankOfList _ S.hirrefl (Or.inl (S.hsymm _ _ hxy)),
              listRank_eq_rankOfList _ S.hirrefl (Or.inl hdy)]
          exact hry
        rcases hndd' (.inl x) (.inl y) (S.isKBlockingPair_orig_iff.mpr ⟨ho1, ho2⟩) with hx' | hy'
        · rw [hμ'x] at hx'; exact hxc (Sum.inl.inj hx').symm
        · rw [hμ'y] at hy'; exact huniq (.inl y) (fun h => hyx (Sum.inl.inj h)) (by rw [hμy, hy'])
      by_cases hax : a = x
      · subst hax
        exact hx_contra hab_ne.symm hab hdb_mem hbc_d hb_rest (hax_d rfl ▸ hra) hrb
      · by_cases hbx : b = x
        · subst hbx
          exact hx_contra hab_ne hba hda_mem hac_d ha_rest (hbx_d rfl ▸ hrb) hra
        · have hμa : μ.val (.inl a) = .inl da := by
            by_cases hac : a = c
            · subst hac; rw [hμc, hac_d rfl]
            · exact ha_rest hax hac
          have hμb : μ.val (.inl b) = .inl db := by
            by_cases hbc : b = c
            · subst hbc; rw [hμc, hbc_d rfl]
            · exact hb_rest hbx hbc
          have ho1 : S.OrigSWants μ (.inl a) (.inl b) := by
            refine ⟨hab, ?_⟩
            rw [hμa, listRank_eq_rankOfList _ S.hirrefl (Or.inl hab),
                listRank_eq_rankOfList _ S.hirrefl (Or.inl hda_mem)]
            exact hra
          have ho2 : S.OrigSWants μ (.inl b) (.inl a) := by
            refine ⟨hba, ?_⟩
            rw [hμb, listRank_eq_rankOfList _ S.hirrefl (Or.inl hba),
                listRank_eq_rankOfList _ S.hirrefl (Or.inl hdb_mem)]
            exact hrb
          rcases hndd (.inl a) (.inl b) (S.isKBlockingPair_orig_iff.mpr ⟨ho1, ho2⟩) with ha | hb
          · exact huniq (.inl a) (fun h => hax (Sum.inl.inj h)) ha
          · exact huniq (.inl b) (fun h => hbx (Sum.inl.inj h)) hb
    · -- piece + wire
      have hbp' : IsKBlockingPair S.splitGraph S.splitProfile.rank k ν (.inl ⟨b, .inr jb⟩) (.inl ⟨a, .inl ia⟩) :=
        S.isKBlockingPair_split_iff.mpr ⟨h2, h1⟩
      exact Or.inr (S.wave_wire_bp hxc hxz hcz hμx hμc hpq hqi hacc hpad huniq hxc_mem hbp')
    · exfalso
      exact S.splitSWants_not_pad (S.waveMatching_pad hxc hxz hcz hμx hμc hpq hqi) p _ h2
  · -- wire + anything
    exact Or.inl (S.wave_wire_bp hxc hxz hcz hμx hμc hpq hqi hacc hpad huniq hxc_mem hbp)
  · exfalso
    exact S.splitSWants_not_pad (S.waveMatching_pad hxc hxz hcz hμx hμc hpq hqi) p _ h1

/-- In a settled matching where the single vertex `τ` sits at slot `s < numWires τ`,
`(⟨τ, inl s⟩, ⟨τ, inr s⟩)` is a `k`-blocking pair (advancing the single slot right). -/
theorem settled_wire_isKBlockingPair (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {τ : C} {s : Fin (S.numWires τ + 1)} (hτ : μ.val (.inl τ) = .inl τ)
    (hlt : s.val < S.numWires τ) :
    IsKBlockingPair S.splitGraph S.splitProfile.rank k
      (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s))
      (.inl ⟨τ, .inl s⟩) (.inl ⟨τ, .inr ⟨s.val, hlt⟩⟩) := by
  set ν := S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)
  have h0τ : 0 < S.numWires τ := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmem2 : (Sum.inl ⟨τ, .inl s⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨τ, .inr ⟨s.val, hlt⟩⟩) :=
    (S.mem_splitPref_wire_inl_iff τ ⟨s.val, hlt⟩ ⟨τ, .inl s⟩).mpr (Or.inl rfl)
  have hmem1 : (Sum.inl ⟨τ, .inr ⟨s.val, hlt⟩⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨τ, .inl s⟩) := S.splitPref_symm _ _ hmem2
  have hpτ : S.pivotOf μ (S.singleSlot τ s) τ = s.val := by simp [pivotOf, hτ, singleSlot]
  have hνp : ν.val (.inl ⟨τ, .inl s⟩) = .inl ⟨τ, .inl s⟩ := by
    dsimp [ν]; rw [settledMatching_apply]; dsimp only [settledFun]
    rw [dif_neg (by rw [hpτ]; omega), dif_neg (by rw [hpτ]; omega), hτ]; simp
  have hνw : ν.val (.inl ⟨τ, .inr ⟨s.val, hlt⟩⟩) = .inl ⟨τ, .inl ⟨s.val + 1, by omega⟩⟩ := by
    dsimp [ν]; rw [settledMatching_apply]; dsimp only [settledFun]
    rw [if_neg (by rw [hpτ]; omega)]
  have hmem_r : (Sum.inl ⟨τ, .inl ⟨s.val + 1, by omega⟩⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨τ, .inr ⟨s.val, hlt⟩⟩) :=
    (S.mem_splitPref_wire_inl_iff τ ⟨s.val, hlt⟩ _).mpr (Or.inr rfl)
  apply S.isKBlockingPair_split_iff.mpr
  refine ⟨⟨hmem1, ?_⟩, ⟨hmem2, ?_⟩⟩
  · rw [hνp, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem1),
        listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inr rfl)]
    exact S.piece_rank_self_sub_nextWire τ s h0τ hlt
  · rw [hνw, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem2),
        listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem_r)]
    have hwl := S.wire_rank_left τ ⟨s.val, hlt⟩
    have hwr := S.wire_rank_right τ ⟨s.val, hlt⟩
    have hfin : (⟨(⟨s.val, hlt⟩ : Fin (S.numWires τ)).val, by omega⟩ : Fin (S.numWires τ + 1)) = s :=
      Fin.ext rfl
    rw [hfin] at hwl
    rw [hwl, hwr]; omega

/-- Any original `k`-blocking pair `(τ, c)` with `τ` single lifts to a split `k`-blocking pair
between `⟨τ, inl (pieceIdx τ c)⟩` and `⟨c, inl (pieceIdx c τ)⟩`, with `pieceOf τ c = numWires τ`
and `pieceOf c τ ≤ pieceOf c z`. -/
theorem settled_ext_isKBlockingPair (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {τ c : C}
    (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (hτ : μ.val (.inl τ) = .inl τ) (huniq : ∀ x : C ⊕ P, x ≠ .inl τ → μ.val x ≠ x)
    (hbp0 : IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) (.inl c)) :
    ∃ z : C, τ ≠ c ∧ τ ≠ z ∧ c ≠ z ∧ μ.val (.inl c) = .inl z ∧
      S.pieceOf τ c = S.numWires τ ∧ S.pieceOf c τ ≤ S.pieceOf c z ∧
      IsKBlockingPair S.splitGraph S.splitProfile.rank k
        (S.settledMatching μ (S.singleSlot τ (S.pieceIdx τ c)) (S.singleSlot_le τ (S.pieceIdx τ c)))
        (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) := by
  rcases S.isKBlockingPair_orig_iff.mp hbp0 with ⟨⟨hτc_mem, hτc_r⟩, ⟨hcτ_mem, hcτ_r⟩⟩
  have hτc : τ ≠ c := fun h => S.hirrefl (.inl τ) (h ▸ hτc_mem)
  have hns_c : μ.val (.inl c) ≠ .inl c := huniq (.inl c) (fun h => hτc (Sum.inl.inj h).symm)
  rcases S.orig_core_partner hacc hpad hns_c with ⟨z, hμc, hzc, hz_mem⟩
  have hτz : τ ≠ z := by
    intro h; subst h; have h1 : μ.val (.inl τ) = .inl c := by rw [← hμc, μ.property]
    rw [hτ] at h1; exact hτc (Sum.inl.inj h1)
  rw [hμc, listRank_eq_rankOfList _ S.hirrefl (Or.inl hcτ_mem),
      listRank_eq_rankOfList _ S.hirrefl (Or.inl hz_mem)] at hcτ_r
  have hτ_last : S.pieceOf τ c = S.numWires τ := by
    by_contra hne
    have hlt : S.pieceOf τ c < S.numWires τ := lt_of_le_of_ne (S.pieceOf_le τ c) hne
    exact (S.nonFinal_nbr_no_steal τ c (by omega) hτc_mem hlt).2 z hz_mem hcτ_r
  have hc_le : S.pieceOf c τ ≤ S.pieceOf c z := by
    by_contra hlt; push_neg at hlt
    have h0c : 0 < S.numWires c := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hlt (S.pieceOf_le c τ))
    have := S.pieceOf_mono c z τ h0c hz_mem hcτ_mem hlt
    have := S.hk; omega
  set ν := S.settledMatching μ (S.singleSlot τ (S.pieceIdx τ c)) (S.singleSlot_le τ (S.pieceIdx τ c))
  have hmem1 : (Sum.inl ⟨c, .inl (S.pieceIdx c τ)⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) :=
    (S.mem_splitPref_piece_piece_iff τ c (S.pieceIdx τ c) (S.pieceIdx c τ)).mpr ⟨hτc_mem, rfl, rfl⟩
  have hmem2 : (Sum.inl ⟨τ, .inl (S.pieceIdx τ c)⟩ : SplitV S.numWires P) ∈
      S.splitPref (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) := S.splitPref_symm _ _ hmem1
  have hpτ : S.pivotOf μ (S.singleSlot τ (S.pieceIdx τ c)) τ = S.pieceOf τ c := by
    simp [pivotOf, hτ, singleSlot, pieceIdx]
  have hpc : S.pivotOf μ (S.singleSlot τ (S.pieceIdx τ c)) c = S.pieceOf c z := by
    simp [pivotOf, hμc, hzc]
  refine ⟨z, hτc, hτz, hzc.symm, hμc, hτ_last, hc_le, S.isKBlockingPair_split_iff.mpr ⟨⟨hmem1, ?_⟩, ⟨hmem2, ?_⟩⟩⟩
  · have hντ : ν.val (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩) = .inl ⟨τ, .inl (S.pieceIdx τ c)⟩ := by
      dsimp [ν]; rw [settledMatching_apply]; dsimp only [settledFun]
      rw [dif_neg (by rw [hpτ]; dsimp [pieceIdx]; omega),
          dif_neg (by rw [hpτ]; dsimp [pieceIdx]; omega), hτ]; simp
    rw [hντ, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem1),
        listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inr rfl)]
    by_cases h0τ : S.numWires τ = 0
    · rw [hτ, listRank_eq_rankOfList _ S.hirrefl (Or.inl hτc_mem),
          listRank_eq_rankOfList _ S.hirrefl (Or.inr rfl), rankOfList_self (S.hirrefl _)] at hτc_r
      rw [rankOfList_self (S.splitPref_irrefl _)]
      change rankOfList (S.splitPref (.inl ⟨τ, .inl (S.pieceIdx τ c)⟩)) (S.mapEntry τ (.inl c)) + k ≤ _
      dsimp [splitPref, splitCorePref]
      rw [if_pos h0τ, rankOfList_map_injective (S.mapEntry_injective τ), List.length_map]
      exact hτc_r
    · have hmid : .inl c ∈ S.mid τ (S.pieceIdx τ c) :=
        (S.mem_mid_inl_iff τ (S.pieceIdx τ c) c (by omega)).mpr ⟨hτc_mem, rfl⟩
      exact S.piece_rank_self_sub_ext τ (S.pieceIdx τ c) (by omega) hmid
  · rw [listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hmem2)]
    by_cases hceq : S.pieceOf c τ = S.pieceOf c z
    · have hνc : ν.val (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) = .inl ⟨z, .inl (S.pieceIdx z c)⟩ := by
        dsimp [ν]; rw [settledMatching_apply]; dsimp only [settledFun]
        rw [dif_neg (by rw [hpc]; dsimp [pieceIdx]; omega),
            dif_neg (by rw [hpc]; dsimp [pieceIdx]; omega), hμc]; simp [hzc]
      have hm_z : (Sum.inl ⟨z, .inl (S.pieceIdx z c)⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) :=
        (S.mem_splitPref_piece_piece_iff c z (S.pieceIdx c τ) (S.pieceIdx z c)).mpr ⟨hz_mem, hceq.symm, rfl⟩
      rw [hνc, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_z)]
      exact (S.piece_rank_same_ext_iff c (S.pieceIdx c τ) hcτ_mem hz_mem rfl hceq.symm).mpr hcτ_r
    · have hclt : S.pieceOf c τ < S.pieceOf c z := by omega
      have hlt_r : S.pieceOf c τ < S.numWires c := lt_of_lt_of_le hclt (S.pieceOf_le c z)
      have h0c : 0 < S.numWires c := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_r
      have hνc : ν.val (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) = .inl ⟨c, .inr ⟨S.pieceOf c τ, hlt_r⟩⟩ := by
        dsimp [ν]; rw [settledMatching_apply]; dsimp only [settledFun]
        rw [dif_pos (by rw [hpc]; dsimp [pieceIdx]; exact hclt)]; rfl
      have hm_n : (Sum.inl ⟨c, .inr ⟨S.pieceOf c τ, hlt_r⟩⟩ : SplitV S.numWires P) ∈
          S.splitPref (.inl ⟨c, .inl (S.pieceIdx c τ)⟩) := by
        dsimp [splitPref, splitCorePref]; rw [if_neg (by omega)]
        refine List.mem_append_right _ ?_
        dsimp [nextWireBlock, pieceIdx]; rw [dif_pos hlt_r]; simp
      rw [hνc, listRank_eq_rankOfList _ S.splitPref_irrefl (Or.inl hm_n)]
      have hmid : .inl τ ∈ S.mid c (S.pieceIdx c τ) :=
        (S.mem_mid_inl_iff c (S.pieceIdx c τ) τ h0c).mpr ⟨hcτ_mem, rfl⟩
      exact S.piece_rank_nextWire_sub_ext c (S.pieceIdx c τ) h0c hlt_r hmid

/-- Dynamic invariant bundle on an original matching predicate `Inv` sufficient for bisimulation
between `(S.origGraph, S.origProfile)` and `(S.splitGraph, S.splitProfile)`. -/
structure SplitInv (S : SplitSpec C P pref mate k) (start : Matching (C ⊕ P))
    (Inv : Matching (C ⊕ P) → Prop) : Prop where
  start_ok : Inv start
  step_ok : ∀ {μ μ'}, Inv μ → KBlockingStep S.origGraph S.origProfile.rank k μ μ' → Inv μ'
  acc : ∀ {μ}, Inv μ → IsAcceptable S.origGraph μ
  pad : ∀ {μ}, Inv μ → ∀ p, μ.val (.inr p) = .inr (mate p)
  uniq : ∀ {μ}, Inv μ → ∃ τ : C, μ.val (.inl τ) = .inl τ ∧ ∀ x : C ⊕ P, x ≠ .inl τ → μ.val x ≠ x
  ndd : ∀ {μ}, Inv μ → ∀ u v, IsKBlockingPair S.origGraph S.origProfile.rank k μ u v →
    μ.val u = u ∨ μ.val v = v
  cross_gap : ∀ {μ}, Inv μ → ∀ c d1 d2 : C, 0 < S.numWires c →
    .inl d1 ∈ pref (.inl c) → .inl d2 ∈ pref (.inl c) →
    S.pieceOf c d1 < S.pieceOf c d2 →
    μ.val (.inl c) = .inl d2 → μ.val (.inl d1) = .inl d1 →
    rankOfList (pref (.inl c)) (.inl d1) + k ≤ rankOfList (pref (.inl c)) (.inl d2)

/-- Reachable simulation state in the chain-split graph: either a settled matching at an original
reachable state `μ`, or an in-transit wave matching executing an original blocking step `(x, c)`. -/
inductive SimState (S : SplitSpec C P pref mate k) (start : Matching (C ⊕ P))
    (Inv : Matching (C ⊕ P) → Prop) : Matching (SplitV S.numWires P) → Prop
  | settled (μ : Matching (C ⊕ P)) (τ : C) (s : Fin (S.numWires τ + 1))
      (hreach : KReachable S.origGraph S.origProfile.rank k start μ)
      (hInv : Inv μ) (hτ : μ.val (.inl τ) = .inl τ) :
      SimState S start Inv (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s))
  | wave (μ : Matching (C ⊕ P)) (x c z : C) (q : Fin (S.numWires c))
      (hreach : KReachable S.origGraph S.origProfile.rank k start μ)
      (hInv : Inv μ) (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
      (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
      (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z)
      (hbp0 : IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl x) (.inl c)) :
      SimState S start Inv (S.waveMatching hxc hxz hcz hμx hμc hpq hqi)

/-- Every blocking step in `splitGraph` preserves `SimState`. -/
theorem simState_step (S : SplitSpec C P pref mate k) {start : Matching (C ⊕ P)}
    {Inv : Matching (C ⊕ P) → Prop} (H : S.SplitInv start Inv)
    {ν ν' : Matching (SplitV S.numWires P)}
    (hsim : S.SimState start Inv ν)
    (hstep : KBlockingStep S.splitGraph S.splitProfile.rank k ν ν') :
    S.SimState start Inv ν' := by
  rcases hstep with ⟨_, u, v, hbp, rfl⟩
  cases hsim with
  | settled μ τ s hreach hInv hτ =>
    rcases H.uniq hInv with ⟨τ', hτ', huniq'⟩
    have hτ_eq : τ' = τ := by
      by_contra hne
      exact huniq' (.inl τ) (fun h => hne (Sum.inl.inj h).symm) hτ
    rw [hτ_eq] at huniq'
    rcases S.settledMatching_isKBlockingPair_cases (H.acc hInv) (H.pad hInv) hτ huniq'
        (H.ndd hInv) (H.cross_gap hInv) hbp with
      ⟨hlt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨c, z, hτc, hτz, hcz, hμc, hτ_eq, hc_le, hbp0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [S.blockingMove_settled_wire hτ s hlt]
      exact SimState.settled μ τ ⟨s.val + 1, by omega⟩ hreach hInv hτ
    · rw [ReachQBF.blockingMove_symm _ _ _]
      rw [S.blockingMove_settled_wire hτ s hlt]
      exact SimState.settled μ τ ⟨s.val + 1, by omega⟩ hreach hInv hτ
    · have hs_eq : s = S.pieceIdx τ c := Fin.ext hτ_eq.symm
      subst hs_eq
      by_cases hceq : S.pieceOf c τ = S.pieceOf c z
      · have hne0 : (Sum.inl τ : C ⊕ P) ≠ .inl c := fun h => hτc (Sum.inl.inj h)
        have hneq0 : μ.val (.inl τ) ≠ .inl c := by rw [hτ]; exact hne0
        have hstep0 : KBlockingStep S.origGraph S.origProfile.rank k μ (blockingMove μ hne0 hneq0) :=
          ⟨H.acc hInv, .inl τ, .inl c, hbp0, rfl⟩
        have hreach' := Relation.ReflTransGen.tail hreach hstep0
        have hInv' := H.step_ok hInv hstep0
        have hμ'z : (blockingMove μ hne0 hneq0).val (.inl z) = .inl z := by
          rw [blockingMove_single_apply μ hne0 hneq0 hτ, hμc]
          simp [show (Sum.inl z : C ⊕ P) ≠ .inl τ from fun h => hτz (Sum.inl.inj h).symm,
                show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
        rw [S.blockingMove_settled_same_piece hτc hτz hcz hτ hμc hceq hne0 hneq0]
        exact SimState.settled _ z (S.pieceIdx z c) hreach' hInv' hμ'z
      · have hpi : S.pieceOf c τ < S.pieceOf c z := by omega
        rw [S.blockingMove_settled_start_wave hτc hτz hcz hτ hμc hpi]
        exact SimState.wave μ τ c z ⟨S.pieceOf c τ, lt_of_lt_of_le hpi (S.pieceOf_le c z)⟩
          hreach hInv hτc hτz hcz hτ hμc (Nat.le_refl _) hpi hbp0
    · have hs_eq : s = S.pieceIdx τ c := Fin.ext hτ_eq.symm
      subst hs_eq
      rw [ReachQBF.blockingMove_symm _ _ _]
      by_cases hceq : S.pieceOf c τ = S.pieceOf c z
      · have hne0 : (Sum.inl τ : C ⊕ P) ≠ .inl c := fun h => hτc (Sum.inl.inj h)
        have hneq0 : μ.val (.inl τ) ≠ .inl c := by rw [hτ]; exact hne0
        have hstep0 : KBlockingStep S.origGraph S.origProfile.rank k μ (blockingMove μ hne0 hneq0) :=
          ⟨H.acc hInv, .inl τ, .inl c, hbp0, rfl⟩
        have hreach' := Relation.ReflTransGen.tail hreach hstep0
        have hInv' := H.step_ok hInv hstep0
        have hμ'z : (blockingMove μ hne0 hneq0).val (.inl z) = .inl z := by
          rw [blockingMove_single_apply μ hne0 hneq0 hτ, hμc]
          simp [show (Sum.inl z : C ⊕ P) ≠ .inl τ from fun h => hτz (Sum.inl.inj h).symm,
                show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
        rw [S.blockingMove_settled_same_piece hτc hτz hcz hτ hμc hceq hne0 hneq0]
        exact SimState.settled _ z (S.pieceIdx z c) hreach' hInv' hμ'z
      · have hpi : S.pieceOf c τ < S.pieceOf c z := by omega
        rw [S.blockingMove_settled_start_wave hτc hτz hcz hτ hμc hpi]
        exact SimState.wave μ τ c z ⟨S.pieceOf c τ, lt_of_lt_of_le hpi (S.pieceOf_le c z)⟩
          hreach hInv hτc hτz hcz hτ hμc (Nat.le_refl _) hpi hbp0
  | wave μ x c z q hreach hInv hxc hxz hcz hμx hμc hpq hqi hbp0 =>
    rcases H.uniq hInv with ⟨τ', hτ', huniq'⟩
    have hx_eq : τ' = x := by
      by_contra hne
      exact huniq' (.inl x) (fun h => hne (Sum.inl.inj h).symm) hμx
    rw [hx_eq] at huniq'
    have hxc_mem : .inl c ∈ pref (.inl x) := (S.isKBlockingPair_orig_iff.mp hbp0).1.1
    have hne0 : (Sum.inl x : C ⊕ P) ≠ .inl c := fun h => hxc (Sum.inl.inj h)
    have hneq0 : μ.val (.inl x) ≠ .inl c := by rw [hμx]; exact hne0
    have hstep0 : KBlockingStep S.origGraph S.origProfile.rank k μ (blockingMove μ hne0 hneq0) :=
      ⟨H.acc hInv, .inl x, .inl c, hbp0, rfl⟩
    have hInv' := H.step_ok hInv hstep0
    rcases S.waveMatching_isKBlockingPair_unique hxc hxz hcz hμx hμc hpq hqi
        (H.acc hInv) (H.pad hInv) huniq' (H.ndd hInv) hxc_mem hne0 hneq0 (H.ndd hInv') hbp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hlt : q.val + 1 < S.pieceOf c z
      · rw [S.blockingMove_wave_advance hxc hxz hcz hμx hμc hpq hlt]
        exact SimState.wave μ x c z ⟨q.val + 1, lt_of_lt_of_le hlt (S.pieceOf_le c z)⟩
          hreach hInv hxc hxz hcz hμx hμc (by dsimp; omega) hlt hbp0
      · have heq : q.val + 1 = S.pieceOf c z := by omega
        have hreach' := Relation.ReflTransGen.tail hreach hstep0
        have hμ'z : (blockingMove μ hne0 hneq0).val (.inl z) = .inl z := by
          rw [blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
          simp [show (Sum.inl z : C ⊕ P) ≠ .inl x from fun h => hxz (Sum.inl.inj h).symm,
                show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
        rw [S.blockingMove_wave_finish hxc hxz hcz hμx hμc hpq heq hne0 hneq0]
        exact SimState.settled _ z (S.pieceIdx z c) hreach' hInv' hμ'z
    · rw [ReachQBF.blockingMove_symm _ _ _]
      by_cases hlt : q.val + 1 < S.pieceOf c z
      · rw [S.blockingMove_wave_advance hxc hxz hcz hμx hμc hpq hlt]
        exact SimState.wave μ x c z ⟨q.val + 1, lt_of_lt_of_le hlt (S.pieceOf_le c z)⟩
          hreach hInv hxc hxz hcz hμx hμc (by dsimp; omega) hlt hbp0
      · have heq : q.val + 1 = S.pieceOf c z := by omega
        have hreach' := Relation.ReflTransGen.tail hreach hstep0
        have hμ'z : (blockingMove μ hne0 hneq0).val (.inl z) = .inl z := by
          rw [blockingMove_single_apply μ hne0 hneq0 hμx, hμc]
          simp [show (Sum.inl z : C ⊕ P) ≠ .inl x from fun h => hxz (Sum.inl.inj h).symm,
                show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
        rw [S.blockingMove_wave_finish hxc hxz hcz hμx hμc hpq heq hne0 hneq0]
        exact SimState.settled _ z (S.pieceIdx z c) hreach' hInv' hμ'z

/-- If a `SimState` is `k`-stable in `splitGraph`, then its underlying original matching `μ`
is `k`-stable and reachable from `start` in `origGraph`. -/
theorem simState_stable (S : SplitSpec C P pref mate k) {start : Matching (C ⊕ P)}
    {Inv : Matching (C ⊕ P) → Prop} (H : S.SplitInv start Inv)
    {ν : Matching (SplitV S.numWires P)}
    (hsim : S.SimState start Inv ν) (hstab : IsKStable S.splitGraph S.splitProfile.rank k ν) :
    ∃ μ', KReachable S.origGraph S.origProfile.rank k start μ' ∧
      IsKStable S.origGraph S.origProfile.rank k μ' := by
  cases hsim with
  | settled μ τ s hreach hInv hτ =>
    refine ⟨μ, hreach, H.acc hInv, fun u v hbp0 => ?_⟩
    rcases H.uniq hInv with ⟨τ', hτ', huniq'⟩
    have hτ_eq : τ' = τ := by
      by_contra hne
      exact huniq' (.inl τ) (fun h => hne (Sum.inl.inj h).symm) hτ
    rw [hτ_eq] at huniq'
    have hs_last : s.val = S.numWires τ := by
      by_contra hne
      have hlt : s.val < S.numWires τ := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) hne
      exact hstab.2 _ _ (S.settled_wire_isKBlockingPair hτ hlt)
    have hcases : u = .inl τ ∨ v = .inl τ := by
      rcases H.ndd hInv u v hbp0 with hu | hv
      · exact Or.inl (by_contra fun hne => huniq' u hne hu)
      · exact Or.inr (by_contra fun hne => huniq' v hne hv)
    have hfrom_tau : ∀ w : C ⊕ P, IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) w → False := by
      intro w hbpw
      rcases w with c | p
      · rcases S.settled_ext_isKBlockingPair (H.acc hInv) (H.pad hInv) hτ huniq' hbpw with
          ⟨z, _, _, _, _, hτ_last, _, hbp_split⟩
        have hs_eq : s = S.pieceIdx τ c := Fin.ext (by dsimp [pieceIdx]; omega)
        subst hs_eq
        exact hstab.2 _ _ hbp_split
      · rcases S.isKBlockingPair_orig_iff.mp hbpw with ⟨_, ⟨hmem, hr⟩⟩
        rcases S.hpad_head p with ⟨rest, hpref_p⟩
        have hm_mate : (Sum.inr (mate p) : C ⊕ P) ∈ pref (.inr p) := by rw [hpref_p]; simp
        rw [H.pad hInv p, listRank_eq_rankOfList _ S.hirrefl (Or.inl hmem),
            listRank_eq_rankOfList _ S.hirrefl (Or.inl hm_mate)] at hr
        have hrm : rankOfList (pref (.inr p)) (.inr (mate p)) = 1 := by
          have hnd := S.hnodup (.inr p)
          rw [hpref_p] at hnd ⊢
          exact rankOfList_append_cons (l1 := []) hnd
        rw [hrm] at hr
        have := rankOfList_ge_one (pref (.inr p)) (.inl τ)
        have := S.hk; omega
    rcases hcases with rfl | rfl
    · exact hfrom_tau v hbp0
    · rcases S.isKBlockingPair_orig_iff.mp hbp0 with ⟨h1, h2⟩
      exact hfrom_tau u (S.isKBlockingPair_orig_iff.mpr ⟨h2, h1⟩)
  | wave μ x c z q hreach hInv hxc hxz hcz hμx hμc hpq hqi hbp0 =>
    exfalso
    have hcz_mem : .inl z ∈ pref (.inl c) :=
      hμc ▸ (H.acc hInv (.inl c)).resolve_left (by rw [hμc]; exact fun h => hcz (Sum.inl.inj h).symm)
    exact hstab.2 _ _ (S.waveMatching_step_isKBlockingPair hxc hxz hcz hμx hμc hpq hqi hcz_mem)

/-- Walk the single slot of `τ` right from `s1` to `s2` (`s1 ≤ s2`) by internal wire steps. -/
theorem kReachable_settled_walk_right (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {τ : C} (hacc : IsAcceptable S.origGraph μ) (hpad : ∀ p, μ.val (.inr p) = .inr (mate p))
    (hτ : μ.val (.inl τ) = .inl τ) :
    ∀ (d : ℕ) (s1 s2 : Fin (S.numWires τ + 1)), s1.val + d = s2.val →
      KReachable S.splitGraph S.splitProfile.rank k
        (S.settledMatching μ (S.singleSlot τ s1) (S.singleSlot_le τ s1))
        (S.settledMatching μ (S.singleSlot τ s2) (S.singleSlot_le τ s2))
  | 0, s1, s2, hd => by
    have heq : s1 = s2 := Fin.ext (by omega)
    subst heq; exact Relation.ReflTransGen.refl
  | d + 1, s1, s2, hd => by
    have hlt : s1.val < S.numWires τ := by have := s2.isLt; omega
    have hbp := S.settled_wire_isKBlockingPair hτ hlt
    have hacc1 := S.settledMatching_isAcceptable hacc (S.singleSlot τ s1) (S.singleSlot_le τ s1)
    have hstep : KBlockingStep S.splitGraph S.splitProfile.rank k
        (S.settledMatching μ (S.singleSlot τ s1) (S.singleSlot_le τ s1))
        (S.settledMatching μ (S.singleSlot τ ⟨s1.val + 1, by omega⟩) (S.singleSlot_le τ ⟨s1.val + 1, by omega⟩)) := by
      refine ⟨hacc1, _, _, hbp, ?_⟩
      exact (S.blockingMove_settled_wire hτ s1 hlt _ _).symm
    exact Relation.ReflTransGen.head hstep
      (S.kReachable_settled_walk_right hacc hpad hτ d ⟨s1.val + 1, by omega⟩ s2 (by dsimp; omega))

/-- Finish any in-transit wave matching `waveMatching μ x c z q` into the post-move settled matching. -/
theorem kReachable_wave_finish (S : SplitSpec C P pref mate k) {μ : Matching (C ⊕ P)}
    {x c z : C} (hxc : x ≠ c) (hxz : x ≠ z) (hcz : c ≠ z)
    (hμx : μ.val (.inl x) = .inl x) (hμc : μ.val (.inl c) = .inl z)
    (hcz_mem : .inl z ∈ pref (.inl c))
    (hne0 : (Sum.inl x : C ⊕ P) ≠ .inl c) (hneq0 : μ.val (.inl x) ≠ .inl c) :
    ∀ (d : ℕ) (q : Fin (S.numWires c)) (hpq : S.pieceOf c x ≤ q.val) (hqi : q.val < S.pieceOf c z),
      q.val + 1 + d = S.pieceOf c z →
      IsAcceptable S.splitGraph (S.waveMatching hxc hxz hcz hμx hμc hpq hqi) →
      KReachable S.splitGraph S.splitProfile.rank k
        (S.waveMatching hxc hxz hcz hμx hμc hpq hqi)
        (S.settledMatching (blockingMove μ hne0 hneq0) (S.singleSlot z (S.pieceIdx z c))
          (S.singleSlot_le z (S.pieceIdx z c)))
  | 0, q, hpq, hqi, hd, hacc_w => by
    have heq : q.val + 1 = S.pieceOf c z := by omega
    have hbp := S.waveMatching_step_isKBlockingPair hxc hxz hcz hμx hμc hpq hqi hcz_mem
    refine Relation.ReflTransGen.single ⟨hacc_w, _, _, hbp, ?_⟩
    exact (S.blockingMove_wave_finish hxc hxz hcz hμx hμc hpq heq hne0 hneq0 _ _).symm
  | d + 1, q, hpq, hqi, hd, hacc_w => by
    have hlt : q.val + 1 < S.pieceOf c z := by omega
    have hbp := S.waveMatching_step_isKBlockingPair hxc hxz hcz hμx hμc hpq hqi hcz_mem
    set q' : Fin (S.numWires c) := ⟨q.val + 1, lt_of_lt_of_le hlt (S.pieceOf_le c z)⟩
    have hstep : KBlockingStep S.splitGraph S.splitProfile.rank k
        (S.waveMatching hxc hxz hcz hμx hμc hpq hqi)
        (S.waveMatching (q := q') hxc hxz hcz hμx hμc (by dsimp [q']; omega) hlt) := by
      refine ⟨hacc_w, _, _, hbp, ?_⟩
      exact (S.blockingMove_wave_advance hxc hxz hcz hμx hμc hpq hlt _ _).symm
    exact Relation.ReflTransGen.head hstep
      (S.kReachable_wave_finish hxc hxz hcz hμx hμc hcz_mem hne0 hneq0 d q'
        (by dsimp [q']; omega) hlt (by dsimp [q']; omega) hstep.isAcceptable_right)

/-- Completeness simulation: every original reachable matching `μ` from `start` is reachable
as a settled matching in `splitGraph`. -/
theorem kReachable_split_from_orig (S : SplitSpec C P pref mate k) {start : Matching (C ⊕ P)}
    {Inv : Matching (C ⊕ P) → Prop} (H : S.SplitInv start Inv)
    {μ : Matching (C ⊕ P)} (hreach : KReachable S.origGraph S.origProfile.rank k start μ) :
    ∃ (τ : C) (s : Fin (S.numWires τ + 1)), Inv μ ∧ μ.val (.inl τ) = .inl τ ∧
      KReachable S.splitGraph S.splitProfile.rank k
        (S.settledMatching start (fun _ => 0) (fun _ => Nat.zero_le _))
        (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s)) := by
  induction hreach with
  | refl =>
    rcases H.uniq H.start_ok with ⟨τ, hτ, _⟩
    refine ⟨τ, ⟨0, Nat.zero_lt_succ _⟩, H.start_ok, hτ, ?_⟩
    have hmeq : S.settledMatching start (S.singleSlot τ ⟨0, Nat.zero_lt_succ _⟩)
        (S.singleSlot_le τ ⟨0, Nat.zero_lt_succ _⟩) =
        S.settledMatching start (fun _ => 0) (fun _ => Nat.zero_le _) := by
      apply Subtype.ext; ext w; simp [settledMatching_apply, settledFun, pivotOf, singleSlot]
    rw [hmeq]; exact Relation.ReflTransGen.refl
  | @tail μ μ' hreach1 hstep ih =>
    rcases ih with ⟨τ, s, hInv, hτ, hreach_s⟩
    have hInv' := H.step_ok hInv hstep
    rcases H.uniq hInv with ⟨τ', hτ', huniq'⟩
    have hτ_eq : τ' = τ := by
      by_contra hne
      exact huniq' (.inl τ) (fun h => hne (Sum.inl.inj h).symm) hτ
    rw [hτ_eq] at huniq'
    rcases hstep with ⟨hacc, u, v, hbp0, rfl⟩
    have hcases : u = .inl τ ∨ v = .inl τ := by
      rcases H.ndd hInv u v hbp0 with hu | hv
      · exact Or.inl (by_contra fun hne => huniq' u hne hu)
      · exact Or.inr (by_contra fun hne => huniq' v hne hv)
    -- Reduce to (τ, w) blocking pair with blockingMove μ τ w = blockingMove μ u v
    have hsim_one : ∀ (w : C ⊕ P) (hne0 : (Sum.inl τ : C ⊕ P) ≠ w) (hneq0 : μ.val (.inl τ) ≠ w),
        IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) w →
        ∃ (τ2 : C) (s2 : Fin (S.numWires τ2 + 1)),
          (blockingMove μ hne0 hneq0).val (.inl τ2) = .inl τ2 ∧
          KReachable S.splitGraph S.splitProfile.rank k
            (S.settledMatching μ (S.singleSlot τ s) (S.singleSlot_le τ s))
            (S.settledMatching (blockingMove μ hne0 hneq0) (S.singleSlot τ2 s2) (S.singleSlot_le τ2 s2)) := by
      intro w hne0 hneq0 hbpw
      rcases w with c | p
      · rcases S.settled_ext_isKBlockingPair hacc (H.pad hInv) hτ huniq' hbpw with
          ⟨z, hτc, hτz, hcz, hμc, hτ_last, hc_le, hbp_split⟩
        have hcz_mem : .inl z ∈ pref (.inl c) :=
          hμc ▸ (hacc (.inl c)).resolve_left (by rw [hμc]; exact fun h => hcz (Sum.inl.inj h).symm)
        have hμ'z : (blockingMove μ hne0 hneq0).val (.inl z) = .inl z := by
          rw [blockingMove_single_apply μ hne0 hneq0 hτ, hμc]
          simp [show (Sum.inl z : C ⊕ P) ≠ .inl τ from fun h => hτz (Sum.inl.inj h).symm,
                show (Sum.inl z : C ⊕ P) ≠ .inl c from fun h => hcz (Sum.inl.inj h).symm]
        have hs_le : s.val ≤ (S.pieceIdx τ c).val := by
          dsimp [pieceIdx]; rw [hτ_last]; exact Nat.lt_succ_iff.mp s.isLt
        have hwalk := S.kReachable_settled_walk_right hacc (H.pad hInv) hτ
          ((S.pieceIdx τ c).val - s.val) s (S.pieceIdx τ c) (by omega)
        have hacc_mid := S.settledMatching_isAcceptable hacc
          (S.singleSlot τ (S.pieceIdx τ c)) (S.singleSlot_le τ (S.pieceIdx τ c))
        refine ⟨z, S.pieceIdx z c, hμ'z, Relation.ReflTransGen.trans hwalk ?_⟩
        by_cases hceq : S.pieceOf c τ = S.pieceOf c z
        · refine Relation.ReflTransGen.single ⟨hacc_mid, _, _, hbp_split, ?_⟩
          exact (S.blockingMove_settled_same_piece hτc hτz hcz hτ hμc hceq hne0 hneq0 _ _).symm
        · have hpi : S.pieceOf c τ < S.pieceOf c z := by omega
          set q0 : Fin (S.numWires c) := ⟨S.pieceOf c τ, lt_of_lt_of_le hpi (S.pieceOf_le c z)⟩
          have hstep_w : KBlockingStep S.splitGraph S.splitProfile.rank k
              (S.settledMatching μ (S.singleSlot τ (S.pieceIdx τ c)) (S.singleSlot_le τ (S.pieceIdx τ c)))
              (S.waveMatching (q := q0) hτc hτz hcz hτ hμc (Nat.le_refl _) hpi) := by
            refine ⟨hacc_mid, _, _, hbp_split, ?_⟩
            exact (S.blockingMove_settled_start_wave hτc hτz hcz hτ hμc hpi _ _).symm
          exact Relation.ReflTransGen.head hstep_w
            (S.kReachable_wave_finish hτc hτz hcz hτ hμc hcz_mem hne0 hneq0
              (S.pieceOf c z - (q0.val + 1)) q0 (Nat.le_refl _) hpi (by dsimp [q0]; omega)
              hstep_w.isAcceptable_right)
      · exfalso
        rcases S.isKBlockingPair_orig_iff.mp hbpw with ⟨_, ⟨hmem, hr⟩⟩
        rcases S.hpad_head p with ⟨rest, hpref_p⟩
        have hm_mate : (Sum.inr (mate p) : C ⊕ P) ∈ pref (.inr p) := by rw [hpref_p]; simp
        rw [H.pad hInv p, listRank_eq_rankOfList _ S.hirrefl (Or.inl hmem),
            listRank_eq_rankOfList _ S.hirrefl (Or.inl hm_mate)] at hr
        have hrm : rankOfList (pref (.inr p)) (.inr (mate p)) = 1 := by
          have hnd := S.hnodup (.inr p)
          rw [hpref_p] at hnd ⊢
          exact rankOfList_append_cons (l1 := []) hnd
        rw [hrm] at hr
        have := rankOfList_ge_one (pref (.inr p)) (.inl τ)
        have := S.hk; omega
    rcases hcases with rfl | rfl
    · rcases hsim_one v _ _ hbp0 with ⟨τ2, s2, hτ2, hstep_r⟩
      exact ⟨τ2, s2, hInv', hτ2, Relation.ReflTransGen.trans hreach_s hstep_r⟩
    · rcases S.isKBlockingPair_orig_iff.mp hbp0 with ⟨h1, h2⟩
      have hbp0' : IsKBlockingPair S.origGraph S.origProfile.rank k μ (.inl τ) u :=
        S.isKBlockingPair_orig_iff.mpr ⟨h2, h1⟩
      have hne0' : (Sum.inl τ : C ⊕ P) ≠ u := S.origGraph.ne_of_adj hbp0'.1
      have hneq0' : μ.val (.inl τ) ≠ u := hbp0'.2.1
      rcases hsim_one u hne0' hneq0' hbp0' with ⟨τ2, s2, hτ2, hstep_r⟩
      have hbm : blockingMove μ ((S.origGraph.ne_of_adj hbp0.1)) hbp0.2.1 =
          blockingMove μ hne0' hneq0' := ReachQBF.blockingMove_symm μ _ _
      rw [hbm] at hInv' ⊢
      exact ⟨τ2, s2, hInv', hτ2, Relation.ReflTransGen.trans hreach_s hstep_r⟩

/-- Equivalence theorem for the chain-split transformation:
`k`-stable reachability from `settledMatching start (fun _ => 0)` in `splitGraph`
holds if and only if `k`-stable reachability from `start` holds in `origGraph`. -/
theorem reach_kStable_split_iff (S : SplitSpec C P pref mate k) {start : Matching (C ⊕ P)}
    {Inv : Matching (C ⊕ P) → Prop} (H : S.SplitInv start Inv) :
    (∃ ν', KReachable S.splitGraph S.splitProfile.rank k
              (S.settledMatching start (fun _ => 0) (fun _ => Nat.zero_le _)) ν' ∧
            IsKStable S.splitGraph S.splitProfile.rank k ν') ↔
    (∃ μ', KReachable S.origGraph S.origProfile.rank k start μ' ∧
            IsKStable S.origGraph S.origProfile.rank k μ') := by
  constructor
  · rintro ⟨ν', hreach, hstab⟩
    have hsim0 : S.SimState start Inv
        (S.settledMatching start (fun _ => 0) (fun _ => Nat.zero_le _)) := by
      rcases H.uniq H.start_ok with ⟨τ0, hτ0, _⟩
      have hmeq : S.settledMatching start (fun _ => 0) (fun _ => Nat.zero_le _) =
          S.settledMatching start (S.singleSlot τ0 ⟨0, Nat.zero_lt_succ _⟩)
            (S.singleSlot_le τ0 ⟨0, Nat.zero_lt_succ _⟩) := by
        apply Subtype.ext; ext w; simp [settledMatching_apply, settledFun, pivotOf, singleSlot]
      rw [hmeq]
      exact SimState.settled start τ0 ⟨0, Nat.zero_lt_succ _⟩ Relation.ReflTransGen.refl H.start_ok hτ0
    have hsim' : S.SimState start Inv ν' := by
      clear hstab
      induction hreach with
      | refl => exact hsim0
      | tail _ hstep ih => exact S.simState_step H ih hstep
    exact S.simState_stable H hsim' hstab
  · rintro ⟨μ', hreach, hstab⟩
    rcases S.kReachable_split_from_orig H hreach with ⟨τ, s, hInv', hτ, hreach_s⟩
    set sLast : Fin (S.numWires τ + 1) := ⟨S.numWires τ, Nat.lt_succ_self _⟩
    have hs_le : s.val ≤ sLast.val := Nat.lt_succ_iff.mp s.isLt
    have hwalk := S.kReachable_settled_walk_right (H.acc hInv') (H.pad hInv') hτ
      (sLast.val - s.val) s sLast (by omega)
    refine ⟨S.settledMatching μ' (S.singleSlot τ sLast) (S.singleSlot_le τ sLast),
      Relation.ReflTransGen.trans hreach_s hwalk,
      S.settledMatching_isAcceptable (H.acc hInv') _ _, ?_⟩
    intro u v hbp
    rcases H.uniq hInv' with ⟨τ', hτ', huniq'⟩
    have hτ_eq : τ' = τ := by
      by_contra hne
      exact huniq' (.inl τ) (fun h => hne (Sum.inl.inj h).symm) hτ
    rw [hτ_eq] at huniq'
    rcases S.settledMatching_isKBlockingPair_cases (H.acc hInv') (H.pad hInv') hτ huniq'
        (H.ndd hInv') (H.cross_gap hInv') hbp with
      ⟨hlt, _⟩ | ⟨c, _, _, _, _, _, _, _, hbp0, _⟩
    · dsimp [sLast] at hlt; omega
    · exact hstab.2 _ _ hbp0

end SplitSpec

end Roommates.Convergence.ReachQBFLow
