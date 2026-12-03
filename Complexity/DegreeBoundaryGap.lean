import Complexity.DegreeBoundary

/-!
# Zero-Loss `(Δ + 2)/4` Gap Corollary on the Public `DegreeBoundary` Instance

This file imports the public `Complexity.DegreeBoundary` module unchanged and proves that its
exact degree-`2k` construction `(deg2kGraph φ k, deg2kProfile φ hk)` already exhibits the zero-loss
`(2` vs `k` vs `k + 1)` inapproximability gap for every fixed integer `k ≥ 2`:
* **YES (`φ.Satisfiable`)**: `deg2kProfile φ hk` admits a **2-stable** matching (`K(I) ≤ 2`,
  `sat_imp_exists_is2Stable_deg2k`), using the same internal matching on `H_k` (`gadPartner2`,
  which is in fact 1-stable inside `H_k`) and `realPartner2` on the clause-triangle core.
* **NO (`¬ φ.Satisfiable`)**: `deg2kProfile φ hk` admits **no `k`-stable** matching
  (`isKStable_deg2k_imp_sat` from `Complexity.DegreeBoundary`), while a `(k + 1)`-stable matching
  always exists (`deg2k_boundary_always_k_add_one` via `degree_dichotomy_below`).

(Compare `Complexity/DegreeGap.lean`, which achieves the same zero-loss `(Δ + 2)/4` gap
simultaneously on triangle-free, 3-colorable graphs of maximum degree `Δ ≤ 2k`.)

External facts not formalized in Lean (needed to conclude NP-completeness / NP-hardness):
(i) 3-SAT is NP-complete (Cook 1971; Levin 1973; Karp 1972);
(ii) the reduction map `φ ↦ (deg2kGraph φ k, deg2kProfile φ hk)` is computable in polynomial time
     (by inspection of the explicit constructive preference lists and `card_VDeg2k_le`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time);
(iv) under `P ≠ NP` (plus (i)–(ii)), no polynomial-time algorithm approximates `K(I)` within a
     factor strictly below `(k + 1) / 2 = (Δ + 2) / 4` on graphs of maximum degree `Δ = 2k`.
-/

namespace Roommates.Complexity.DegreeBoundaryGap

open Roommates
open Roommates.HighDegSharp
open Roommates.Complexity.DegreeBoundary

private theorem fin3_tri (a b : Fin 3) : b = a ∨ b = fNext a ∨ b = fPrev a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem fNext_fNext2 (a : Fin 3) : fNext (fNext a) = fPrev a := by
  fin_cases a <;> decide

private theorem fPrev_fPrev2 (a : Fin 3) : fPrev (fPrev a) = fNext a := by
  fin_cases a <;> decide

/-- Internal 1-stable matching involution on `H_k` (`k ≥ 2`): `root ↔ x 0`, `y 0 ↔ yLast`,
consecutive pairs on `y 1, …, y (k - 2)` (with `y (k - 2) ↔ x 1` when `k - 2` is odd). -/
private def gadPartner2 {k : ℕ} (hk : 2 ≤ k) : GadgetV k → GadgetV k
  | .root => .x ⟨0, by omega⟩
  | .x i =>
      if _ : i.val = 0 then .root
      else if _ : i.val = 1 ∧ (k - 2) % 2 = 1 then .y ⟨k - 2, by omega⟩
      else .x i
  | .y j =>
      if _ : j.val = 0 then .yLast
      else if _ : j.val = k - 2 ∧ (k - 2) % 2 = 1 then .x ⟨1, by omega⟩
      else if _ : j.val % 2 = 1 then .y ⟨j.val + 1, by omega⟩
      else .y ⟨j.val - 1, by omega⟩
  | .yLast => .y ⟨0, by omega⟩

private theorem gadPartner2_invol {k : ℕ} (hk : 2 ≤ k) : Function.Involutive (gadPartner2 hk) := by
  intro u
  cases u with
  | root | yLast => simp [gadPartner2]
  | x i =>
    dsimp only [gadPartner2]
    split_ifs with h0 h1
    · dsimp only [gadPartner2]; congr 1; exact Fin.ext h0.symm
    · have hk3 : k - 2 ≠ 0 := by omega
      dsimp only [gadPartner2]; simp only [hk3, h1.2, and_self, ↓reduceDIte]
      congr 1; exact Fin.ext h1.1.symm
    · dsimp only [gadPartner2]; simp only [h0, h1, ↓reduceDIte]
  | y j =>
    dsimp only [gadPartner2]
    split_ifs with h0 h1 h2
    · dsimp only [gadPartner2]; congr 1; exact Fin.ext h0.symm
    · dsimp only [gadPartner2]; simp only [show (1 : ℕ) ≠ 0 by decide, h1.2, and_self, ↓reduceDIte]
      congr 1; exact Fin.ext h1.1.symm
    · have hne0 : j.val + 1 ≠ 0 := by omega
      have hnl : ¬ (j.val + 1 = k - 2 ∧ (k - 2) % 2 = 1) := by omega
      have hne : (j.val + 1) % 2 ≠ 1 := by omega
      dsimp only [gadPartner2]; simp only [hne0, hnl, hne, ↓reduceDIte]
      exact congrArg GadgetV.y (Fin.ext (Nat.add_sub_cancel j.val 1))
    · have hne0 : j.val - 1 ≠ 0 := by omega
      have hnl : ¬ (j.val - 1 = k - 2 ∧ (k - 2) % 2 = 1) := by omega
      have ho : (j.val - 1) % 2 = 1 := by omega
      dsimp only [gadPartner2]; simp only [hne0, hnl, ho, ↓reduceDIte]
      congr 1; exact Fin.ext (by show j.val - 1 + 1 = j.val; omega)

private theorem gadPartner2_adj_or_eq {k : ℕ} (hk : 2 ≤ k) (u : GadgetV k) :
    gadPartner2 hk u = u ∨ gadgetAdj u (gadPartner2 hk u) := by
  cases u with
  | root | yLast => exact Or.inr trivial
  | x i => dsimp only [gadPartner2]; split_ifs <;> simp [gadgetAdj]
  | y j =>
    dsimp only [gadPartner2]
    split_ifs with h0 h1 h2
    · exact Or.inr trivial
    · exact Or.inr trivial
    · right; simp only [gadgetAdj]; intro h; have hv : j.val = j.val + 1 := congrArg Fin.val h; omega
    · right; simp only [gadgetAdj]; intro h; have hv : j.val = j.val - 1 := congrArg Fin.val h; omega

/-- Witness matching on real vertices from a satisfying `(2, 1)`-CNF assignment. -/
private def realPartner2 {φ : Formula} (β : Occ φ → Bool) (jStar : ClauseId φ → Fin 3) :
    RealV φ → RealV φ
  | .cl c j =>
      if j = jStar c then
        match portVertex φ c (jStar c) with
        | some p => p
        | none => .cl c j
      else if j = fNext (jStar c) then .cl c (fPrev (jStar c))
      else .cl c (fNext (jStar c))
  | .varA y =>
      if β y then .varB y ⟨0, by decide⟩
      else if jStar (negSlot φ y).1 = (negSlot φ y).2 then
        .cl (negSlot φ y).1 (negSlot φ y).2
      else .varA y
  | .varB y t =>
      if !β y then .varP y t
      else if t.val = 0 then .varA y
      else if jStar (posSlot φ y ⟨1, by decide⟩).1 = (posSlot φ y ⟨1, by decide⟩).2 then
        .varB y t
      else .varP y t
  | .varP y t =>
      if !β y then .varB y t
      else if jStar (posSlot φ y t).1 = (posSlot φ y t).2 then
        .cl (posSlot φ y t).1 (posSlot φ y t).2
      else if t.val = 1 then .varB y t
      else .varP y t

private theorem portVertex_of_clauseLit2 {φ : Formula} {c : ClauseId φ} {j : Fin 3}
    {y : Occ φ} {pol : Bool} (hlit : clauseLit φ c j = some (y, pol)) :
    (pol = false ∧ portVertex φ c j = some (.varA y) ∧ (c, j) = negSlot φ y) ∨
    (pol = true ∧ ∃ t : Fin 2, portVertex φ c j = some (.varP y t) ∧ (c, j) = posSlot φ y t) := by
  rcases c with c | z <;> fin_cases j <;> simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
  · rcases hlit with ⟨rfl, rfl⟩; right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩; right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩; right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ z
    · right; exact ⟨by simp, ⟨1, by decide⟩, by simp [portVertex, portOfSlot, hs], by simp [posSlot, hs]⟩
    · left; exact ⟨by simp, by simp [portVertex, portOfSlot, hs], by simp [negSlot, hs]⟩
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ (nextOcc φ z)
    · left; exact ⟨rfl, by simp [portVertex, portOfSlot, hs], by simp [negSlot, hs, prevOcc_nextOcc]⟩
    · right; exact ⟨rfl, ⟨1, by decide⟩, by simp [portVertex, portOfSlot, hs], by simp [posSlot, hs, prevOcc_nextOcc]⟩
  · cases hlit

private theorem realPartner2_invol {φ : Formula} {β : Occ φ → Bool} {jStar : ClauseId φ → Fin 3}
    (hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol) :
    Function.Involutive (realPartner2 β jStar) := by
  intro v
  cases v with
  | cl c j =>
    dsimp only [realPartner2]
    by_cases h1 : j = jStar c
    · subst h1; simp only [↓reduceIte]
      rcases hJ c with ⟨y, pol, hlit, hβ⟩
      rcases portVertex_of_clauseLit2 hlit with ⟨rfl, hp, hslot⟩ | ⟨rfl, t, hp, hslot⟩
      · rw [hp]; dsimp only [realPartner2]; rw [hβ]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h1' : (negSlot φ y).1 = c := (Prod.mk.inj hslot.symm).1
        have h2' : (negSlot φ y).2 = jStar c := (Prod.mk.inj hslot.symm).2
        rw [if_pos (by rw [h1', h2'])]; exact congrArg₂ RealV.cl h1' h2'
      · rw [hp]; dsimp only [realPartner2]; rw [hβ]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have h1' : (posSlot φ y t).1 = c := (Prod.mk.inj hslot.symm).1
        have h2' : (posSlot φ y t).2 = jStar c := (Prod.mk.inj hslot.symm).2
        rw [if_pos (by rw [h1', h2'])]; exact congrArg₂ RealV.cl h1' h2'
    · rw [if_neg h1]
      by_cases h2 : j = fNext (jStar c)
      · subst h2; simp only [↓reduceIte, fPrev_ne, (fNext_ne_fPrev _).symm]
      · have h3 : j = fPrev (jStar c) := by
          rcases fin3_tri (jStar c) j with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        subst h3; rw [if_neg h2]; simp only [fNext_ne, ↓reduceIte]
  | varA y =>
    dsimp only [realPartner2]
    cases hβy : β y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (negSlot φ y).1 = (negSlot φ y).2
      · rw [if_pos hj]; dsimp only [realPartner2]; rw [if_pos hj.symm, hj]
        have hp : portVertex φ (negSlot φ y).1 (negSlot φ y).2 = some (.varA y) :=
          (portVertex_eq_varA_iff φ _ _ y).mpr rfl
        rw [hp]
      · rw [if_neg hj]; dsimp only [realPartner2]; simp [hβy, hj]
    · simp only [↓reduceIte, hβy, Bool.not_true, Bool.false_eq_true]
  | varB y t =>
    dsimp only [realPartner2]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      fin_cases t
      · simp [hβy]
      · dsimp only
        change realPartner2 β jStar (if jStar (posSlot φ y 1).1 = (posSlot φ y 1).2 then
          .varB y 1 else .varP y 1) = .varB y 1
        by_cases hj : jStar (posSlot φ y 1).1 = (posSlot φ y 1).2
        · rw [if_pos hj]; simp [realPartner2, hβy, hj]
        · rw [if_neg hj]; simp [realPartner2, hβy, hj]
  | varP y t =>
    dsimp only [realPartner2]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (posSlot φ y t).1 = (posSlot φ y t).2
      · rw [if_pos hj]; dsimp only [realPartner2]; rw [if_pos hj.symm, hj]
        have hp : portVertex φ (posSlot φ y t).1 (posSlot φ y t).2 = some (.varP y t) :=
          (portVertex_eq_varP_iff φ _ _ y t).mpr rfl
        rw [hp]
      · rw [if_neg hj]
        fin_cases t
        · have hj0 : jStar (posSlot φ y 0).1 ≠ (posSlot φ y 0).2 := hj
          change realPartner2 β jStar (.varP y 0) = .varP y 0
          dsimp only [realPartner2]; simp [hβy, hj0]
        · have hj1 : jStar (posSlot φ y 1).1 ≠ (posSlot φ y 1).2 := hj
          change realPartner2 β jStar (.varB y 1) = .varP y 1
          dsimp only [realPartner2]; simp [hβy, hj1]

private theorem realPartner2_adj_or_eq {φ : Formula} {β : Occ φ → Bool} {jStar : ClauseId φ → Fin 3}
    (hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol)
    (v : RealV φ) : realPartner2 β jStar v = v ∨ realAdj φ v (realPartner2 β jStar v) := by
  cases v with
  | cl c j =>
    dsimp only [realPartner2]
    by_cases h1 : j = jStar c
    · subst h1; simp only [↓reduceIte]
      rcases hJ c with ⟨y, pol, hlit, _⟩
      rcases portVertex_of_clauseLit2 hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩ <;> · rw [hp]; right; exact hp
    · rw [if_neg h1]
      by_cases h2 : j = fNext (jStar c)
      · subst h2; simp only [↓reduceIte]; right
        exact ⟨rfl, Or.inl (fNext_fNext2 (jStar c)).symm⟩
      · have h3 : j = fPrev (jStar c) := by
          rcases fin3_tri (jStar c) j with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        subst h3; rw [if_neg h2]; right
        exact ⟨rfl, Or.inr (fPrev_fPrev2 (jStar c)).symm⟩
  | varA y =>
    dsimp only [realPartner2]
    cases β y
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · right; rfl
      · left; rfl
    · right; rfl
  | varB y t =>
    dsimp only [realPartner2]
    cases β y
    · right; exact ⟨rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · right; rfl
      · left; rfl
      · right; exact ⟨rfl, rfl⟩
  | varP y t =>
    dsimp only [realPartner2]
    cases β y
    · right; exact ⟨rfl, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · right; rfl
      · right; exact ⟨rfl, rfl⟩
      · left; rfl

/-- Helper: inside `H_k`, `gadPartner2 hk` has NO 1-blocking pair (hence no 2-blocking pair). -/
private theorem gadPartner2_no_block {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (h₁ : RealV φ) (i₁ : Fin (numPads k h₁)) (u₁ u₂ : GadgetV k)
    (hgad : gadgetAdj u₁ u₂) (hne : gadPartner2 hk u₁ ≠ u₂)
    (hu : deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, u₂⟩) + 1 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₁⟩))
    (hv : deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, u₁⟩) + 1 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₂⟩)) : False := by
  have hpos : ∀ a b : GadgetV k, gadgetAdj a b →
      1 ≤ deg2kRank φ k (.inr ⟨h₁, i₁, a⟩) (.inr ⟨h₁, i₁, b⟩) := by
    intro a b hab
    cases a <;> cases b <;> simp only [gadgetAdj] at hab <;> simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]
    all_goals try omega
    · simp only [hab.symm, ↓reduceIte]; split_ifs <;> omega
  have hlow1 : ∀ a b : GadgetV k, gadgetAdj a b →
      deg2kRank φ k (.inr ⟨h₁, i₁, a⟩) (.inr ⟨h₁, i₁, gadPartner2 hk a⟩) = 1 →
      deg2kRank φ k (.inr ⟨h₁, i₁, a⟩) (.inr ⟨h₁, i₁, b⟩) + 1 ≤
      deg2kRank φ k (.inr ⟨h₁, i₁, a⟩) (.inr ⟨h₁, i₁, gadPartner2 hk a⟩) → False := by
    intro a b hab hr1 himp; have := hpos a b hab; omega
  have hr_root : deg2kRank φ k (.inr ⟨h₁, i₁, .root⟩) (.inr ⟨h₁, i₁, gadPartner2 hk .root⟩) = 1 := by
    simp [gadPartner2, deg2kRank]
  have hr_yLast : deg2kRank φ k (.inr ⟨h₁, i₁, .yLast⟩) (.inr ⟨h₁, i₁, gadPartner2 hk .yLast⟩) = 1 := by
    simp [gadPartner2, deg2kRank]
  have hr_x0 : ∀ i : Fin (k - 1), i.val = 0 →
      deg2kRank φ k (.inr ⟨h₁, i₁, .x i⟩) (.inr ⟨h₁, i₁, gadPartner2 hk (.x i)⟩) = 1 := by
    intro i hi; simp [gadPartner2, hi, deg2kRank]
  have hr_y0 : ∀ j : Fin (k - 1), j.val = 0 →
      deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, gadPartner2 hk (.y j)⟩) = 1 := by
    intro j hj; simp [gadPartner2, hj, deg2kRank]
  -- `y j` (j ≥ 1) never 1-improves to `x i` (i ≥ 1).
  have hy_not_x : ∀ (j i : Fin (k - 1)), j.val ≠ 0 → i.val ≠ 0 →
      ¬ (deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .x i⟩) + 1 ≤
         deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, gadPartner2 hk (.y j)⟩)) := by
    intro j i hj0 hi0 himp
    have hlhs : deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .x i⟩) = k + 1 + i.val := by
      simp [deg2kRank]
    rw [hlhs] at himp
    dsimp only [gadPartner2] at himp
    split_ifs at himp with h0 h1 h2
    · exact hj0 h0
    · simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at himp; omega
    · have hne' : (⟨j.val + 1, by omega⟩ : Fin (k - 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hne'] at himp
      have := j.isLt; split_ifs at himp <;> omega
    · have hne' : (⟨j.val - 1, by omega⟩ : Fin (k - 1)) ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hne'] at himp
      have := j.isLt; split_ifs at himp <;> omega
  -- If `0 < a < b < k - 1`, `y a` never 1-improves to `y b` (unless matched, excluded).
  have hy_not_gt : ∀ (a b : Fin (k - 1)), a.val ≠ 0 → a.val < b.val →
      gadPartner2 hk (.y a) ≠ .y b →
      ¬ (deg2kRank φ k (.inr ⟨h₁, i₁, .y a⟩) (.inr ⟨h₁, i₁, .y b⟩) + 1 ≤
         deg2kRank φ k (.inr ⟨h₁, i₁, .y a⟩) (.inr ⟨h₁, i₁, gadPartner2 hk (.y a)⟩)) := by
    intro a b ha0 hab hneab himp
    have hne_ba : b ≠ a := fun h => by subst h; omega
    have hnotlt : ¬ b.val < a.val := by omega
    have hlhs : deg2kRank φ k (.inr ⟨h₁, i₁, .y a⟩) (.inr ⟨h₁, i₁, .y b⟩) = b.val + 1 := by
      simp [deg2kRank, hne_ba, hnotlt]
    rw [hlhs] at himp
    dsimp only [gadPartner2] at himp hneab
    split_ifs at himp hneab with h0 h1 h2
    · exact ha0 h0
    · have := b.isLt; omega
    · have hlt : a.val + 1 < k - 1 := by have := a.isLt; omega
      have hne' : (⟨a.val + 1, hlt⟩ : Fin (k - 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne_b : a.val + 1 ≠ b.val := fun heq => hneab (congrArg GadgetV.y (Fin.ext heq))
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hne'] at himp
      split_ifs at himp <;> omega
    · have hlt : a.val - 1 < k - 1 := by have := a.isLt; omega
      have hne' : (⟨a.val - 1, hlt⟩ : Fin (k - 1)) ≠ a := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hne'] at himp
      split_ifs at himp <;> omega
  cases u₁ with
  | root => exact hlow1 .root u₂ hgad hr_root hu
  | yLast => exact hlow1 .yLast u₂ hgad hr_yLast hu
  | x i =>
    by_cases hi0 : i.val = 0
    · exact hlow1 (.x i) u₂ hgad (hr_x0 i hi0) hu
    · cases u₂ with
      | root => exact hlow1 .root (.x i) (gadgetAdj_symm hgad) hr_root hv
      | yLast => exact hlow1 .yLast (.x i) (gadgetAdj_symm hgad) hr_yLast hv
      | x _ => cases hgad
      | y j =>
        by_cases hj0 : j.val = 0
        · exact hlow1 (.y j) (.x i) (gadgetAdj_symm hgad) (hr_y0 j hj0) hv
        · exact hy_not_x j i hj0 hi0 hv
  | y j =>
    by_cases hj0 : j.val = 0
    · exact hlow1 (.y j) u₂ hgad (hr_y0 j hj0) hu
    · cases u₂ with
      | root => exact hlow1 .root (.y j) (gadgetAdj_symm hgad) hr_root hv
      | yLast => exact hlow1 .yLast (.y j) (gadgetAdj_symm hgad) hr_yLast hv
      | x i =>
        by_cases hi0 : i.val = 0
        · exact hlow1 (.x i) (.y j) (gadgetAdj_symm hgad) (hr_x0 i hi0) hv
        · exact hy_not_x j i hj0 hi0 hu
      | y j' =>
        by_cases hj'0 : j'.val = 0
        · exact hlow1 (.y j') (.y j) (gadgetAdj_symm hgad) (hr_y0 j' hj'0) hv
        · have hne_jj' : j.val ≠ j'.val := fun h => hgad (Fin.ext h)
          rcases lt_or_gt_of_ne hne_jj' with hlt | hgt
          · exact hy_not_gt j j' hj0 hlt hne hu
          · have hne_sym : gadPartner2 hk (.y j') ≠ .y j := fun h => by
              have := congrArg (gadPartner2 hk) h
              rw [gadPartner2_invol hk] at this
              exact hne this.symm
            exact hy_not_gt j' j hj'0 hgt hne_sym hv

/-- **Strong completeness on the public `DegreeBoundary` instance**:
Every satisfiable 3-SAT formula `φ` yields a **2-stable** matching on `deg2kProfile φ hk`,
for every `k ≥ 2`. -/
theorem sat_imp_exists_is2Stable_deg2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VDeg2k φ k),
      IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank 2 μ := by
  rw [← exact21Satisfiable_iff] at hsat
  rcases hsat with ⟨β, hβ⟩
  let jStar : ClauseId φ → Fin 3 := fun c => Classical.choose (hβ c)
  have hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol :=
    fun c => Classical.choose_spec (hβ c)
  let fn : VDeg2k φ k → VDeg2k φ k := fun
    | .inl v => .inl (realPartner2 β jStar v)
    | .inr ⟨h, i, u⟩ => .inr ⟨h, i, gadPartner2 hk u⟩
  have hfn_invol : Function.Involutive fn := by
    intro v
    rcases v with v | ⟨h, i, u⟩
    · exact congrArg Sum.inl (realPartner2_invol hJ v)
    · exact congrArg (fun x => (Sum.inr ⟨h, (i, x)⟩ : VDeg2k φ k)) (gadPartner2_invol hk u)
  let μ : Matching (VDeg2k φ k) := ⟨⟨fn, fn, hfn_invol, hfn_invol⟩, hfn_invol⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    intro v
    rcases v with v | ⟨h, i, u⟩
    · rcases realPartner2_adj_or_eq hJ v with hfix | hadj
      · left; exact congrArg Sum.inl hfix
      · right; exact hadj
    · rcases gadPartner2_adj_or_eq hk u with hfix | hadj
      · left; exact congrArg (fun x => (Sum.inr ⟨h, (i, x)⟩ : VDeg2k φ k)) hfix
      · right
        have hlift : ∀ u₁ u₂ : GadgetV k, gadgetAdj u₁ u₂ →
            deg2kAdj φ k (.inr ⟨h, i, u₁⟩) (.inr ⟨h, i, u₂⟩) := by
          intro u₁ u₂ h'; cases u₁ <;> cases u₂ <;> exact ⟨rfl, rfl, h'⟩
        exact hlift u (gadPartner2 hk u) hadj
  · -- No `2`-blocking pair
    intro u v ⟨hadj, hne, hu, hv⟩
    have hlow2 : ∀ x y : VDeg2k φ k, (deg2kGraph φ k).Adj x y →
        deg2kRank φ k x (μ.val x) ≤ 2 →
        ¬ (deg2kRank φ k x y + 2 ≤ deg2kRank φ k x (μ.val x)) := by
      intro x y hxy hle himp
      have hpos : 1 ≤ (deg2kProfile φ hk).rank x y := (deg2kProfile φ hk).rank_pos x y hxy
      change 1 ≤ deg2kRank φ k x y at hpos
      omega
    change deg2kRank φ k u v + 2 ≤ deg2kRank φ k u (μ.val u) at hu
    change deg2kRank φ k v u + 2 ≤ deg2kRank φ k v (μ.val v) at hv
    rcases u with a | ⟨h₁, i₁, u₁⟩ <;> rcases v with b | ⟨h₂, i₂, u₂⟩
    · -- Both real vertices
      have hcl_rank_js : ∀ c : ClauseId φ,
          deg2kRank φ k (.inl (.cl c (jStar c))) (μ.val (.inl (.cl c (jStar c)))) ≤ 2 := by
        intro c
        rcases hJ c with ⟨y, pol, hlit, _⟩
        change deg2kRank φ k (.inl (.cl c (jStar c))) (.inl (realPartner2 β jStar (.cl c (jStar c)))) ≤ 2
        dsimp only [realPartner2]; simp only [↓reduceIte]
        rcases portVertex_of_clauseLit2 hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩ <;> · rw [hp]; simp [deg2kRank, hp]
      have hcl_rank_next : ∀ c : ClauseId φ,
          deg2kRank φ k (.inl (.cl c (fNext (jStar c)))) (μ.val (.inl (.cl c (fNext (jStar c))))) ≤ 2 := by
        intro c
        change deg2kRank φ k (.inl (.cl c (fNext (jStar c))))
          (.inl (realPartner2 β jStar (.cl c (fNext (jStar c))))) ≤ 2
        dsimp only [realPartner2]; simp only [fNext_ne (jStar c), ↓reduceIte]
        have hfn : fNext (fNext (jStar c)) = fPrev (jStar c) := fNext_fNext2 (jStar c)
        simp [deg2kRank, (fNext_ne_fPrev (jStar c)).symm, hfn]
      have hvarA_not_imp_cl : ∀ (y : Occ φ) (c : ClauseId φ) (j : Fin 3),
          realAdj φ (.varA y) (.cl c j) →
          ¬ (deg2kRank φ k (.inl (.varA y)) (.inl (.cl c j)) + 2 ≤
             deg2kRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y)))) := by
        intro y c j hrel himp
        have hcj : c = (negSlot φ y).1 ∧ j = (negSlot φ y).2 := Prod.mk.inj hrel
        rcases hcj with ⟨rfl, rfl⟩
        have hle : deg2kRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) ≤ k + 3 := by
          change deg2kRank φ k (.inl (.varA y)) (.inl (realPartner2 β jStar (.varA y))) ≤ k + 3
          dsimp only [realPartner2]; split_ifs <;> simp [deg2kRank]
        have hlhs : deg2kRank φ k (.inl (.varA y)) (.inl (.cl (negSlot φ y).1 (negSlot φ y).2)) = k + 2 := by
          simp [deg2kRank]
        rw [hlhs] at himp; omega
      have hvarP_not_imp_cl : ∀ (y : Occ φ) (t : Fin 2) (c : ClauseId φ) (j : Fin 3),
          realAdj φ (.varP y t) (.cl c j) →
          ¬ (deg2kRank φ k (.inl (.varP y t)) (.inl (.cl c j)) + 2 ≤
             deg2kRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t)))) := by
        intro y t c j hrel himp
        have hcj : c = (posSlot φ y t).1 ∧ j = (posSlot φ y t).2 := Prod.mk.inj hrel
        rcases hcj with ⟨rfl, rfl⟩
        have hle : deg2kRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) ≤ 3 := by
          change deg2kRank φ k (.inl (.varP y t)) (.inl (realPartner2 β jStar (.varP y t))) ≤ 3
          dsimp only [realPartner2]; split_ifs <;> simp [deg2kRank]
        have hlhs : deg2kRank φ k (.inl (.varP y t)) (.inl (.cl (posSlot φ y t).1 (posSlot φ y t).2)) = 2 := by
          simp [deg2kRank]
        rw [hlhs] at himp; omega
      have hvarP_imp_varB : ∀ (y : Occ φ) (t : Fin 2),
          deg2kRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + 2 ≤
            deg2kRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) →
          β y = true ∧ t = ⟨0, by decide⟩ := by
        intro y t himp
        change deg2kRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + 2 ≤
          deg2kRank φ k (.inl (.varP y t)) (.inl (realPartner2 β jStar (.varP y t))) at himp
        cases hby : β y
        · simp [realPartner2, hby, deg2kRank] at himp
        · refine ⟨rfl, ?_⟩
          fin_cases t
          · rfl
          · exfalso
            dsimp only [realPartner2] at himp
            simp only [hby, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
            split_ifs at himp <;> simp [deg2kRank] at himp
      cases a with
      | cl c j =>
        cases b with
        | cl c' j' =>
          have hadj' : c = c' ∧ (j' = fNext j ∨ j' = fPrev j) := hadj
          rcases hadj' with ⟨rfl, hjj'⟩
          rcases fin3_tri (jStar c) j with rfl | rfl | rfl
          · exact hlow2 _ _ hadj (hcl_rank_js c) hu
          · exact hlow2 _ _ hadj (hcl_rank_next c) hu
          · rcases hjj' with rfl | rfl
            · rw [fNext_fPrev] at hadj hv
              exact hlow2 _ _ ((deg2kGraph φ k).symm hadj) (hcl_rank_js c) hv
            · rw [fPrev_fPrev2] at hadj hv
              exact hlow2 _ _ ((deg2kGraph φ k).symm hadj) (hcl_rank_next c) hv
        | varA y => exact hvarA_not_imp_cl y c j (realAdj_symm hadj) hv
        | varB y t => exact absurd hadj (portVertex_ne_varB φ c j y t)
        | varP y t => exact hvarP_not_imp_cl y t c j (realAdj_symm hadj) hv
      | varA y =>
        cases b with
        | cl c j => exact hvarA_not_imp_cl y c j hadj hu
        | varA _ => cases hadj
        | varB y' t =>
          have hy : y = y' := hadj; subst hy
          cases hby : β y
          · exact hlow2 _ _ ((deg2kGraph φ k).symm hadj)
              (by change deg2kRank φ k (.inl (.varB y t)) (.inl (realPartner2 β jStar (.varB y t))) ≤ 2
                  simp [realPartner2, hby, deg2kRank]) hv
          · exact hlow2 _ _ hadj
              (by change deg2kRank φ k (.inl (.varA y)) (.inl (realPartner2 β jStar (.varA y))) ≤ 2
                  simp [realPartner2, hby, deg2kRank]) hu
        | varP _ _ => cases hadj
      | varB y t =>
        cases b with
        | cl _ _ => cases hadj
        | varA y' =>
          have hy : y = y' := hadj; subst hy
          cases hby : β y
          · exact hlow2 _ _ hadj
              (by change deg2kRank φ k (.inl (.varB y t)) (.inl (realPartner2 β jStar (.varB y t))) ≤ 2
                  simp [realPartner2, hby, deg2kRank]) hu
          · exact hlow2 _ _ ((deg2kGraph φ k).symm hadj)
              (by change deg2kRank φ k (.inl (.varA y)) (.inl (realPartner2 β jStar (.varA y))) ≤ 2
                  simp [realPartner2, hby, deg2kRank]) hv
        | varB _ _ => cases hadj
        | varP y' t' =>
          have hadj' : y = y' ∧ t = t' := hadj
          rcases hadj' with ⟨rfl, rfl⟩
          rcases hvarP_imp_varB y t hv with ⟨hby, rfl⟩
          exact hlow2 _ _ hadj
            (by change deg2kRank φ k (.inl (.varB y ⟨0, by decide⟩))
                  (.inl (realPartner2 β jStar (.varB y ⟨0, by decide⟩))) ≤ 2
                simp [realPartner2, hby, deg2kRank]) hu
      | varP y t =>
        cases b with
        | cl c j => exact hvarP_not_imp_cl y t c j hadj hu
        | varA _ => cases hadj
        | varB y' t' =>
          have hadj' : y = y' ∧ t = t' := hadj
          rcases hadj' with ⟨rfl, rfl⟩
          rcases hvarP_imp_varB y t hu with ⟨hby, rfl⟩
          exact hlow2 _ _ ((deg2kGraph φ k).symm hadj)
            (by change deg2kRank φ k (.inl (.varB y ⟨0, by decide⟩))
                  (.inl (realPartner2 β jStar (.varB y ⟨0, by decide⟩))) ≤ 2
                simp [realPartner2, hby, deg2kRank]) hv
        | varP _ _ => cases hadj
    · -- Real vs gadget root: root is matched at rank 1
      cases u₂ with
      | root =>
        exact hlow2 _ _ ((deg2kGraph φ k).symm hadj) (by
          change deg2kRank φ k (.inr ⟨h₂, i₂, .root⟩) (.inr ⟨h₂, i₂, .x ⟨0, by omega⟩⟩) ≤ 2
          simp [deg2kRank]) hv
      | x _ | y _ | yLast => cases hadj
    · -- Gadget root vs real: root is matched at rank 1
      cases u₁ with
      | root =>
        exact hlow2 _ _ hadj (by
          change deg2kRank φ k (.inr ⟨h₁, i₁, .root⟩) (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩) ≤ 2
          simp [deg2kRank]) hu
      | x _ | y _ | yLast => cases hadj
    · -- Both inside the same `H_k` gadget (`gadPartner2` is even 1-stable!)
      have hadj' : ∃ (heq : h₁ = h₂), (heq ▸ i₁ : Fin (numPads k h₂)) = i₂ ∧ gadgetAdj u₁ u₂ := by
        cases u₁ <;> cases u₂ <;> exact hadj
      rcases hadj' with ⟨rfl, rfl, hgad⟩
      have hne_g : gadPartner2 hk u₁ ≠ u₂ := fun h => hne (by
        change (Sum.inr ⟨h₁, (i₁, gadPartner2 hk u₁)⟩ : VDeg2k φ k) = Sum.inr ⟨h₁, (i₁, u₂)⟩
        rw [h])
      have hu' : deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, u₂⟩) + 1 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₁⟩) := by
        change deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, u₂⟩) + 2 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₁⟩) at hu
        omega
      have hv' : deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, u₁⟩) + 1 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₂⟩) := by
        change deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, u₁⟩) + 2 ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, u₂⟩) (.inr ⟨h₁, i₁, gadPartner2 hk u₂⟩) at hv
        omega
      exact gadPartner2_no_block hk h₁ i₁ u₁ u₂ hgad hne_g hu' hv'

/-- **Extremal upper bound at `k + 1`**: every instance `deg2kProfile φ hk` ALWAYS admits a
`(k + 1)`-stable matching (since `Δ ≤ 2k ≤ 2(k + 1) - 1`). -/
theorem deg2k_boundary_always_k_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ μ : Matching (VDeg2k φ k),
      IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank (k + 1) μ :=
  degree_dichotomy_below (by omega) (deg2kGraph φ k) (deg2kProfile φ hk)
    (fun v => le_trans (deg2kGraph_degree_le φ hk v) (by omega))

/-- **Zero-loss `(2 vs k)` gap corollary on the public `DegreeBoundary` instance**:
* `φ` satisfiable ⇒ `2`-stable matching exists (`K(I) ≤ 2`);
* `k`-stable matching exists ⇒ `φ` satisfiable (so UNSAT ⇒ `K(I) ≥ k + 1`). -/
theorem deg2k_boundary_inapprox_gap (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (φ.Satisfiable →
      ∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank 2 μ) ∧
    ((∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) →
      φ.Satisfiable) :=
  ⟨sat_imp_exists_is2Stable_deg2k φ hk, isKStable_deg2k_imp_sat φ hk⟩

/-- **Exact extremal ceiling on UNSAT (`K(I) = k + 1 = (Δ + 2)/2`)** on the public
`DegreeBoundary` instance. -/
theorem deg2k_boundary_unsat_exact_ceiling (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    (¬ ∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) ∧
    (∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank (k + 1) μ) :=
  ⟨fun h => hunsat (isKStable_deg2k_imp_sat φ hk h), deg2k_boundary_always_k_add_one φ hk⟩

/-- **Simultaneous equivalence across the whole gap `2 ≤ r ≤ k`** on the public
`DegreeBoundary` instance. -/
theorem exists_isKStable_deg2k_range_iff (φ : Formula) {k r : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hrk : r ≤ k) :
    (∃ μ : Matching (VDeg2k φ k),
      IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank r μ) ↔ φ.Satisfiable :=
  ⟨fun ⟨μ, hμ⟩ => isKStable_deg2k_imp_sat φ hk ⟨μ, hμ.mono hrk⟩,
   fun hsat => let ⟨μ, hμ⟩ := sat_imp_exists_is2Stable_deg2k φ hk hsat; ⟨μ, hμ.mono hr2⟩⟩

end Roommates.Complexity.DegreeBoundaryGap

