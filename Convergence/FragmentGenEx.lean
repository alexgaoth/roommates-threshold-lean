import Convergence.FragmentGenSound

/-!
# Concrete `4×3` Market Example

Formalizes the `4×3` complete market (`0: 5 4 6`, `1: 6 4 5`, `2: 6 5 4`, `3: 6 5 4`,
`4: 1 0 2 3`, `5: 1 3 2 0`, `6: 0 1 3 2`):
* two `1`-stable matchings `mu1_43 = {0-4, 1-6, 3-5}` and `mu2_43 = {0-6, 1-4, 3-5}`
  (proved to be the only `1`-stable matchings);
* acceptable unstable start matching `start_43 = {0-4, 1-6, 2-5}`;
* `ex43_not_kReachable`: `¬ KReachable G43 p43.rank 1 start_43 mu2_43`, via the general
  floor-set obstruction theorem (`not_kReachable_of_guardedFragment`);
* `ex43_no_strict_nontrivial_fragment`: no STRICT non-trivial fragment exists.
-/

namespace Roommates.Convergence.FragmentGen

open Roommates Roommates.Convergence

section Ex43

/-- 2-coloring of `Fin 7`: firms `0, 1, 2, 3` (`true`), workers `4, 5, 6` (`false`). -/
def c43 (u : Fin 7) : Bool := u.val < 4

/-- Complete bipartite graph `K_{4,3}` on `Fin 7`. -/
def G43 : SimpleGraph (Fin 7) where
  Adj u v := c43 u ≠ c43 v
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance : DecidableRel G43.Adj := fun u v => inferInstanceAs (Decidable (c43 u ≠ c43 v))

theorem G43_bipartite : ∀ u v : Fin 7, G43.Adj u v → c43 u ≠ c43 v := fun _ _ h => h

/-- Rank table for the `4×3` market:
`0: 5 4 6`, `1: 6 4 5`, `2: 6 5 4`, `3: 6 5 4`, `4: 1 0 2 3`, `5: 1 3 2 0`, `6: 0 1 3 2`. -/
def rank43 (u v : Fin 7) : ℕ :=
  match u.val, v.val with
  | 0, 5 => 1 | 0, 4 => 2 | 0, 6 => 3 | 0, 0 => 4
  | 1, 6 => 1 | 1, 4 => 2 | 1, 5 => 3 | 1, 1 => 4
  | 2, 6 => 1 | 2, 5 => 2 | 2, 4 => 3 | 2, 2 => 4
  | 3, 6 => 1 | 3, 5 => 2 | 3, 4 => 3 | 3, 3 => 4
  | 4, 1 => 1 | 4, 0 => 2 | 4, 2 => 3 | 4, 3 => 4 | 4, 4 => 5
  | 5, 1 => 1 | 5, 3 => 2 | 5, 2 => 3 | 5, 0 => 4 | 5, 5 => 5
  | 6, 0 => 1 | 6, 1 => 2 | 6, 3 => 3 | 6, 2 => 4 | 6, 6 => 5
  | _, _ => 0

private def partnerAt43 (u : Fin 7) (r : Fin 6) : Fin 7 :=
  match u.val, r.val with
  | 0, 1 => 5 | 0, 2 => 4 | 0, 3 => 6
  | 1, 1 => 6 | 1, 2 => 4 | 1, 3 => 5
  | 2, 1 => 6 | 2, 2 => 5 | 2, 3 => 4
  | 3, 1 => 6 | 3, 2 => 5 | 3, 3 => 4
  | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => 2 | 4, 4 => 3
  | 5, 1 => 1 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 0
  | 6, 1 => 0 | 6, 2 => 1 | 6, 3 => 3 | 6, 4 => 2
  | _, _ => 0

private theorem partnerAt43_ok : ∀ (i : Fin 7) (r : Fin 6),
    1 ≤ r.val → r.val < rank43 i i →
    G43.Adj i (partnerAt43 i r) ∧ rank43 i (partnerAt43 i r) = r.val := by
  decide

def p43 : GraphProfile G43 :=
  GraphProfile.ofSurj rank43
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (fun i r h1 h2 =>
      have hlt : r < 6 := by
        have hle : ∀ j : Fin 7, rank43 j j ≤ 5 := by decide
        have := hle i; omega
      ⟨partnerAt43 i ⟨r, hlt⟩, partnerAt43_ok i ⟨r, hlt⟩ h1 h2⟩)

private def mkMatch7 (f : Fin 7 → Fin 7) (hinv : ∀ x, f (f x) = x) : Matching (Fin 7) :=
  ⟨Function.Involutive.toPerm f hinv, hinv⟩

/-- First stable matching `μ₁ = {0-4, 1-6, 3-5}` (`2` single). -/
def mu1_43 : Matching (Fin 7) :=
  mkMatch7 (fun x => match x.val with | 0 => 4 | 1 => 6 | 2 => 2 | 3 => 5 | 4 => 0 | 5 => 3 | _ => 1)
    (by decide)

/-- Second stable matching `μ₂ = {0-6, 1-4, 3-5}` (`2` single). -/
def mu2_43 : Matching (Fin 7) :=
  mkMatch7 (fun x => match x.val with | 0 => 6 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 1 | 5 => 3 | _ => 0)
    (by decide)

/-- Acceptable unstable start matching `λ₀ = {0-4, 1-6, 2-5}` (`3` single). -/
def start_43 : Matching (Fin 7) :=
  mkMatch7 (fun x => match x.val with | 0 => 4 | 1 => 6 | 2 => 5 | 3 => 3 | 4 => 0 | 5 => 2 | _ => 1)
    (by decide)

theorem ex43_mu1_stable : IsKStable G43 p43.rank 1 mu1_43 := by
  refine ⟨fun x => by revert x; decide, fun i j => by
    simp only [IsKBlockingPair]; revert i j; decide⟩

theorem ex43_mu2_stable : IsKStable G43 p43.rank 1 mu2_43 := by
  refine ⟨fun x => by revert x; decide, fun i j => by
    simp only [IsKBlockingPair]; revert i j; decide⟩

theorem ex43_start_acceptable : IsAcceptable G43 start_43 := fun x => by revert x; decide

theorem ex43_start_not_stable : ¬ IsKStable G43 p43.rank 1 start_43 := by
  intro hst
  exact hst.2 3 5 ⟨by decide, by decide, by decide, by decide⟩

/-- Guarded co-singleton fragment witness for `ex43`: `μ₁` with `(f* = 3, w* = 5, uF = 2, uW = 3)`. -/
theorem ex43_guarded : IsGuardedFragment G43 c43 p43 mu1_43 3 5 2 3 := by
  refine ⟨ex43_mu1_stable, by decide, by decide, rfl, ⟨0, by decide, by decide, by decide⟩,
    Or.inr ⟨by decide, rfl, by decide⟩, Or.inl rfl, ?_, ?_⟩
  · intro f; revert f; decide
  · intro w; revert w; decide

theorem ex43_start_eq_guarded : start_43 = guardedStartMatching ex43_guarded := by
  apply Subtype.ext; apply Equiv.ext; intro x; revert x; decide

/-- `mu2_43` is not `1`-reachable from `start_43`, proved via the floor-set obstruction theorem. -/
theorem ex43_not_kReachable : ¬ KReachable G43 p43.rank 1 start_43 mu2_43 := by
  rw [ex43_start_eq_guarded]
  exact not_kReachable_of_guardedFragment G43_bipartite ex43_guarded ex43_mu2_stable
    (f := 0) (by decide) (by decide) (by decide) (by decide)

/-- Every `1`-stable matching of `ex43` is either `mu1_43` or `mu2_43`. -/
theorem ex43_stable_eq_mu1_or_mu2 (μ : Matching (Fin 7)) (hμ : IsKStable G43 p43.rank 1 μ) :
    μ = mu1_43 ∨ μ = mu2_43 := by
  have hno : ∀ i j : Fin 7, G43.Adj i j → μ.val i ≠ j →
      ¬ (p43.rank i j < p43.rank i (μ.val i) ∧ p43.rank j i < p43.rank j (μ.val j)) := by
    intro i j hadj hne ⟨h1, h2⟩
    exact hμ.2 i j ⟨hadj, hne, by omega, by omega⟩
  have hrk : ∀ i : Fin 7, μ.val i = i ∨ G43.Adj i (μ.val i) := hμ.1
  -- Step 1: `μ 6 = 0` or `μ 6 = 1` (else `(1, 6)` blocks since `1` ranks `6` #1 and `6` ranks `1` #2).
  have h6 : μ.val 6 = 0 ∨ μ.val 6 = 1 := by
    by_contra h
    push_neg at h
    have h6_ne1 : μ.val 6 ≠ 1 := h.2
    have h1_ne6 : μ.val 1 ≠ 6 := fun heq => h6_ne1 (by rw [← heq, μ.2 1])
    have hr1 : p43.rank 1 6 < p43.rank 1 (μ.val 1) := by
      have : ∀ v : Fin 7, v ≠ 6 → (v = 1 ∨ G43.Adj 1 v) → p43.rank 1 6 < p43.rank 1 v := by decide
      exact this (μ.val 1) h1_ne6 (hrk 1)
    have hr6 : p43.rank 6 1 < p43.rank 6 (μ.val 6) := by
      have : ∀ v : Fin 7, v ≠ 0 → v ≠ 1 → (v = 6 ∨ G43.Adj 6 v) → p43.rank 6 1 < p43.rank 6 v := by decide
      exact this (μ.val 6) h.1 h.2 (hrk 6)
    exact hno 1 6 (by decide) h1_ne6 ⟨hr1, hr6⟩
  -- Helper: once `μ 6 ∈ {0, 1}` and `μ 4 ∈ {0, 1}` are fixed, `μ 5 = 3` (else `(3, 5)` blocks).
  have h5_eq3 : μ.val 3 ≠ 6 → μ.val 5 ≠ 1 → μ.val 5 = 3 := by
    intro h36 h51
    by_contra h53
    have h35 : μ.val 3 ≠ 5 := fun heq => h53 (by rw [← heq, μ.2 3])
    have hr3 : p43.rank 3 5 < p43.rank 3 (μ.val 3) := by
      have : ∀ v : Fin 7, v ≠ 6 → v ≠ 5 → (v = 3 ∨ G43.Adj 3 v) → p43.rank 3 5 < p43.rank 3 v := by decide
      exact this (μ.val 3) h36 h35 (hrk 3)
    have hr5 : p43.rank 5 3 < p43.rank 5 (μ.val 5) := by
      have : ∀ v : Fin 7, v ≠ 1 → v ≠ 3 → (v = 5 ∨ G43.Adj 5 v) → p43.rank 5 3 < p43.rank 5 v := by decide
      exact this (μ.val 5) h51 h53 (hrk 5)
    exact hno 3 5 (by decide) h35 ⟨hr3, hr5⟩
  rcases h6 with h60 | h61
  · -- Case `μ 6 = 0` (`μ 0 = 6`): then `μ 4 = 1`, `μ 5 = 3`, `μ 2 = 2`, so `μ = mu2_43`.
    right
    have h06 : μ.val 0 = 6 := by rw [← h60, μ.2 6]
    have h16 : μ.val 1 ≠ 6 := fun h => by have := μ.val.injective (h.trans h06.symm); exact (by decide : (1 : Fin 7) ≠ 0) this
    have h41 : μ.val 4 = 1 := by
      by_contra h41'
      have h14 : μ.val 1 ≠ 4 := fun h => h41' (by rw [← h, μ.2 1])
      have hr1 : p43.rank 1 4 < p43.rank 1 (μ.val 1) := by
        have : ∀ v : Fin 7, v ≠ 6 → v ≠ 4 → (v = 1 ∨ G43.Adj 1 v) → p43.rank 1 4 < p43.rank 1 v := by decide
        exact this (μ.val 1) h16 h14 (hrk 1)
      have hr4 : p43.rank 4 1 < p43.rank 4 (μ.val 4) := by
        have : ∀ v : Fin 7, v ≠ 1 → (v = 4 ∨ G43.Adj 4 v) → p43.rank 4 1 < p43.rank 4 v := by decide
        exact this (μ.val 4) h41' (hrk 4)
      exact hno 1 4 (by decide) h14 ⟨hr1, hr4⟩
    have h14 : μ.val 1 = 4 := by rw [← h41, μ.2 4]
    have h36 : μ.val 3 ≠ 6 := fun h => (by decide : (3 : Fin 7) ≠ 0) (μ.val.injective (h.trans h06.symm))
    have h51 : μ.val 5 ≠ 1 := fun h => (by decide : (5 : Fin 7) ≠ 4) (μ.val.injective (h.trans h41.symm))
    have h53 : μ.val 5 = 3 := h5_eq3 h36 h51
    have h35 : μ.val 3 = 5 := by rw [← h53, μ.2 5]
    have h22 : μ.val 2 = 2 := by
      rcases hrk 2 with h | hadj
      · exact h
      · have hne4 : μ.val 2 ≠ 4 := fun h => (by decide : (2 : Fin 7) ≠ 1) (μ.val.injective (h.trans h14.symm))
        have hne5 : μ.val 2 ≠ 5 := fun h => (by decide : (2 : Fin 7) ≠ 3) (μ.val.injective (h.trans h35.symm))
        have hne6 : μ.val 2 ≠ 6 := fun h => (by decide : (2 : Fin 7) ≠ 0) (μ.val.injective (h.trans h06.symm))
        have : ∀ v : Fin 7, G43.Adj 2 v → v ≠ 4 → v ≠ 5 → v ≠ 6 → False := by decide
        exact False.elim (this (μ.val 2) hadj hne4 hne5 hne6)
    apply Subtype.ext; apply Equiv.ext; intro x
    match x with
    | ⟨0, _⟩ => exact h06 | ⟨1, _⟩ => exact h14 | ⟨2, _⟩ => exact h22
    | ⟨3, _⟩ => exact h35 | ⟨4, _⟩ => exact h41 | ⟨5, _⟩ => exact h53 | ⟨6, _⟩ => exact h60
  · -- Case `μ 6 = 1` (`μ 1 = 6`): then `μ 5 = 3`, `μ 4 = 0`, `μ 2 = 2`, so `μ = mu1_43`.
    left
    have h16 : μ.val 1 = 6 := by rw [← h61, μ.2 6]
    have h36 : μ.val 3 ≠ 6 := fun h => (by decide : (3 : Fin 7) ≠ 1) (μ.val.injective (h.trans h16.symm))
    have h51 : μ.val 5 ≠ 1 := fun h => (by decide : (5 : Fin 7) ≠ 6) (μ.val.injective (h.trans h61.symm))
    have h53 : μ.val 5 = 3 := h5_eq3 h36 h51
    have h35 : μ.val 3 = 5 := by rw [← h53, μ.2 5]
    have h05 : μ.val 0 ≠ 5 := fun h => (by decide : (0 : Fin 7) ≠ 3) (μ.val.injective (h.trans h35.symm))
    have h41 : μ.val 4 ≠ 1 := fun h => (by decide : (4 : Fin 7) ≠ 6) (μ.val.injective (h.trans h61.symm))
    have h40 : μ.val 4 = 0 := by
      by_contra h40'
      have h04 : μ.val 0 ≠ 4 := fun h => h40' (by rw [← h, μ.2 0])
      have hr0 : p43.rank 0 4 < p43.rank 0 (μ.val 0) := by
        have : ∀ v : Fin 7, v ≠ 5 → v ≠ 4 → (v = 0 ∨ G43.Adj 0 v) → p43.rank 0 4 < p43.rank 0 v := by decide
        exact this (μ.val 0) h05 h04 (hrk 0)
      have hr4 : p43.rank 4 0 < p43.rank 4 (μ.val 4) := by
        have : ∀ v : Fin 7, v ≠ 1 → v ≠ 0 → (v = 4 ∨ G43.Adj 4 v) → p43.rank 4 0 < p43.rank 4 v := by decide
        exact this (μ.val 4) h41 h40' (hrk 4)
      exact hno 0 4 (by decide) h04 ⟨hr0, hr4⟩
    have h04 : μ.val 0 = 4 := by rw [← h40, μ.2 4]
    have h22 : μ.val 2 = 2 := by
      rcases hrk 2 with h | hadj
      · exact h
      · have hne4 : μ.val 2 ≠ 4 := fun h => (by decide : (2 : Fin 7) ≠ 0) (μ.val.injective (h.trans h04.symm))
        have hne5 : μ.val 2 ≠ 5 := fun h => (by decide : (2 : Fin 7) ≠ 3) (μ.val.injective (h.trans h35.symm))
        have hne6 : μ.val 2 ≠ 6 := fun h => (by decide : (2 : Fin 7) ≠ 1) (μ.val.injective (h.trans h16.symm))
        have : ∀ v : Fin 7, G43.Adj 2 v → v ≠ 4 → v ≠ 5 → v ≠ 6 → False := by decide
        exact False.elim (this (μ.val 2) hadj hne4 hne5 hne6)
    apply Subtype.ext; apply Equiv.ext; intro x
    match x with
    | ⟨0, _⟩ => exact h04 | ⟨1, _⟩ => exact h16 | ⟨2, _⟩ => exact h22
    | ⟨3, _⟩ => exact h35 | ⟨4, _⟩ => exact h40 | ⟨5, _⟩ => exact h53 | ⟨6, _⟩ => exact h61

/-- The `4×3` market has NO strict non-trivial fragment. -/
theorem ex43_no_strict_nontrivial_fragment : ¬ HasNontrivialStrictFragment G43 c43 p43 := by
  rintro ⟨F', W', ⟨μ, hS⟩, hnt⟩
  -- Since `μ₁` and `μ₂` are the only stable matchings and agree outside `{0, 1, 4, 6}`,
  -- non-triviality forces `0 ∈ F' ∨ 1 ∈ F'`.
  have h01 : (0 : Fin 7) ∈ F' ∨ (1 : Fin 7) ∈ F' := by
    by_contra h; push_neg at h
    apply hnt
    intro ν₁ ν₂ h1 h2
    have hdis : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 → x ≠ 4 → x ≠ 6 → ν₁.val x = ν₂.val x := by
      intro x hx0 hx1 hx4 hx6
      rcases ex43_stable_eq_mu1_or_mu2 ν₁ h1 with rfl | rfl <;>
        rcases ex43_stable_eq_mu1_or_mu2 ν₂ h2 with rfl | rfl
      · rfl
      · revert x hx0 hx1 hx4 hx6; decide
      · revert x hx0 hx1 hx4 hx6; decide
      · rfl
    have h4out : (4 : Fin 7) ∉ W' := by
      intro h4
      have hm := hS.maps_workers 4 h4
      rcases ex43_stable_eq_mu1_or_mu2 μ hS.stable with rfl | rfl
      · exact h.1 hm
      · exact h.2 hm
    have h6out : (6 : Fin 7) ∉ W' := by
      intro h6
      have hm := hS.maps_workers 6 h6
      rcases ex43_stable_eq_mu1_or_mu2 μ hS.stable with rfl | rfl
      · exact h.2 hm
      · exact h.1 hm
    constructor
    · intro f hf
      have hfF : f ∈ firms c43 := hS.sub_firms hf
      have hf4 : f ≠ 4 := fun heq => (by decide : (4 : Fin 7) ∉ firms c43) (heq ▸ hfF)
      have hf6 : f ≠ 6 := fun heq => (by decide : (6 : Fin 7) ∉ firms c43) (heq ▸ hfF)
      exact hdis f (fun heq => h.1 (heq ▸ hf)) (fun heq => h.2 (heq ▸ hf)) hf4 hf6
    · intro w hw
      have hwW : w ∈ workers c43 := hS.sub_workers hw
      have hw0 : w ≠ 0 := fun heq => (by decide : (0 : Fin 7) ∉ workers c43) (heq ▸ hwW)
      have hw1 : w ≠ 1 := fun heq => (by decide : (1 : Fin 7) ∉ workers c43) (heq ▸ hwW)
      exact hdis w hw0 hw1 (fun heq => h4out (heq ▸ hw)) (fun heq => h6out (heq ▸ hw))
  -- From `0 ∈ F' ∨ 1 ∈ F'`, jealousy closure forces `{0, 1, 3} ⊆ F'`, contradicting `proper_matched`.
  have hcontra : (0 : Fin 7) ∈ F' → (1 : Fin 7) ∈ F' → (3 : Fin 7) ∈ F' → False := by
    intro h0 h1 h3
    rcases hS.proper_matched with ⟨f, hf, hmf, hnot⟩
    rcases ex43_stable_eq_mu1_or_mu2 μ hS.stable with rfl | rfl
    · have : ∀ x : Fin 7, x ∈ firms c43 → mu1_43.val x ≠ x → x = 0 ∨ x = 1 ∨ x = 3 := by decide
      rcases this f hf hmf with rfl | rfl | rfl <;> exact hnot (by assumption)
    · have : ∀ x : Fin 7, x ∈ firms c43 → mu2_43.val x ≠ x → x = 0 ∨ x = 1 ∨ x = 3 := by decide
      rcases this f hf hmf with rfl | rfl | rfl <;> exact hnot (by assumption)
  rcases ex43_stable_eq_mu1_or_mu2 μ hS.stable with rfl | rfl
  · have h0_imp : (0 : Fin 7) ∈ F' → False := by
      intro h0
      have h5 : (5 : Fin 7) ∈ W' := by
        by_contra hnot
        have := hS.firm_dom 0 h0 5 (by decide) (by decide) hnot
        exact absurd this (by decide)
      have h3 : (3 : Fin 7) ∈ F' := hS.maps_workers 5 h5
      have h1 : (1 : Fin 7) ∈ F' := by
        by_contra hnot
        have := hS.worker_dom 5 h5 1 (by decide) (by decide) hnot
        exact absurd this (by decide)
      exact hcontra h0 h1 h3
    rcases h01 with h0 | h1
    · exact h0_imp h0
    · have h6 : (6 : Fin 7) ∈ W' := hS.maps_firms 1 h1
      have h0 : (0 : Fin 7) ∈ F' := by
        by_contra hnot
        have := hS.worker_dom 6 h6 0 (by decide) (by decide) hnot
        exact absurd this (by decide)
      exact h0_imp h0
  · have h0_imp : (0 : Fin 7) ∈ F' → False := by
      intro h0
      have h5 : (5 : Fin 7) ∈ W' := by
        by_contra hnot
        have := hS.firm_dom 0 h0 5 (by decide) (by decide) hnot
        exact absurd this (by decide)
      have h3 : (3 : Fin 7) ∈ F' := hS.maps_workers 5 h5
      have h1 : (1 : Fin 7) ∈ F' := by
        by_contra hnot
        have := hS.worker_dom 5 h5 1 (by decide) (by decide) hnot
        exact absurd this (by decide)
      exact hcontra h0 h1 h3
    rcases h01 with h0 | h1
    · exact h0_imp h0
    · have h6 : (6 : Fin 7) ∈ W' := by
        by_contra hnot
        have := hS.firm_dom 1 h1 6 (by decide) (by decide) hnot
        exact absurd this (by decide)
      have h0 : (0 : Fin 7) ∈ F' := hS.maps_workers 6 h6
      exact h0_imp h0

/-- The `4×3` market satisfies the generalized fragment condition `HasGeneralizedFragment`. -/
theorem ex43_hasGeneralizedFragment : HasGeneralizedFragment G43 c43 p43 :=
  Or.inr ⟨mu1_43, mu2_43, 3, 5, 2, 3, ex43_guarded, ex43_mu2_stable,
    0, by decide, by decide, by decide, by decide⟩

end Ex43

end Roommates.Convergence.FragmentGen
