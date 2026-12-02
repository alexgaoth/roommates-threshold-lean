import RoommatesGraph.Defs
import RoommatesGraph.Mono
import RoommatesGraph.Obstruction
import RoommatesGraph.TwoHighDeg
import RoommatesGraph.Multipartite
import Mathlib.Data.Finset.Card

/-!
# Exact thresholds of apex balanced tripartite graphs and complete split lower bounds (Theorem 36)
-/

namespace Roommates

section ApexTripartite

/-- Vertex type for the `K_{1, 2k-1, 2k-1}` lower-bound construction (`k ≥ 2`). -/
inductive ApexV (k : ℕ) where
  | aStar
  | bStar
  | cStar
  | x (i : Fin (2 * k - 2))
  | y (j : Fin (2 * k - 2))
  deriving DecidableEq

/-- Equivalence between `ApexV k` and `(Unit ⊕ Unit ⊕ Unit) ⊕ (Fin (2 * k - 2) ⊕ Fin (2 * k - 2))`. -/
private def apexVEquiv (k : ℕ) :
    ApexV k ≃ (Unit ⊕ Unit ⊕ Unit) ⊕ (Fin (2 * k - 2) ⊕ Fin (2 * k - 2)) where
  toFun
    | .aStar => .inl (.inl ())
    | .bStar => .inl (.inr (.inl ()))
    | .cStar => .inl (.inr (.inr ()))
    | .x i => .inr (.inl i)
    | .y j => .inr (.inr j)
  invFun
    | .inl (.inl ()) => .aStar
    | .inl (.inr (.inl ())) => .bStar
    | .inl (.inr (.inr ())) => .cStar
    | .inr (.inl i) => .x i
    | .inr (.inr j) => .y j
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((⟨⟩ | ⟨⟩ | ⟨⟩) | (_ | _)) <;> rfl

instance (k : ℕ) : Fintype (ApexV k) := Fintype.ofEquiv _ (apexVEquiv k).symm

/-- Part index in `Fin 3` of a vertex of `ApexV k`. -/
def ApexV.part {k : ℕ} : ApexV k → Fin 3
  | .aStar => 0
  | .bStar => 1
  | .x _ => 1
  | .cStar => 2
  | .y _ => 2

/-- The graph `K_{1, 2k-1, 2k-1}` on `ApexV k`. -/
def apexGraph (k : ℕ) : SimpleGraph (ApexV k) where
  Adj u v := u.part ≠ v.part
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance (k : ℕ) : DecidableRel (apexGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.part ≠ v.part))

private lemma card_part0 (k : ℕ) :
    (Finset.univ.filter fun v : ApexV k ↦ v.part = 0).card = 1 := by
  have h : (Finset.univ.filter fun v : ApexV k ↦ v.part = 0) = {ApexV.aStar} := by
    ext v; cases v <;> simp [ApexV.part]
  rw [h]; simp

private lemma card_part1 {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun v : ApexV k ↦ v.part = 1).card = 2 * k - 1 := by
  have h1 : (Finset.univ.filter fun v : ApexV k ↦ v.part = 1) =
      insert ApexV.bStar (Finset.univ.image ApexV.x) := by
    ext v; cases v <;> simp [ApexV.part]
  rw [h1, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  · simp; omega
  · simp

private lemma card_part2 {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter fun v : ApexV k ↦ v.part = 2).card = 2 * k - 1 := by
  have h1 : (Finset.univ.filter fun v : ApexV k ↦ v.part = 2) =
      insert ApexV.cStar (Finset.univ.image ApexV.y) := by
    ext v; cases v <;> simp [ApexV.part]
  rw [h1, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  · simp; omega
  · simp

private lemma apexGraph_degree {k : ℕ} (hk : 2 ≤ k) (u : ApexV k) :
    (apexGraph k).degree u = match u.part.val with | 0 => 4 * k - 2 | _ => 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (apexGraph k).neighborFinset u =
      Finset.univ.filter (fun v : ApexV k ↦ v.part ≠ u.part) := by
    ext v; simp [SimpleGraph.mem_neighborFinset, apexGraph, ne_comm]
  rw [hnb]
  have htot : Fintype.card (ApexV k) = 4 * k - 1 := by
    rw [Fintype.card_congr (apexVEquiv k)]
    simp; omega
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset (ApexV k))) (p := fun v ↦ v.part = u.part)
  simp only [Finset.card_univ, htot] at hsplit
  have hsub : ∀ p0 : Fin 3, (Finset.univ.filter fun v : ApexV k ↦ v.part = p0).card +
      (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ p0).card = 4 * k - 1 := fun p0 ↦ by
    simpa [htot] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (ApexV k))) (p := fun v ↦ v.part = p0)
  cases u with
  | aStar => have := hsub 0; rw [card_part0] at this; change _ = 4 * k - 2; change (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ 0).card = _; omega
  | bStar => have := hsub 1; rw [card_part1 hk] at this; change (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ 1).card = 2 * k; omega
  | cStar => have := hsub 2; rw [card_part2 hk] at this; change (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ 2).card = 2 * k; omega
  | x _ => have := hsub 1; rw [card_part1 hk] at this; change (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ 1).card = 2 * k; omega
  | y _ => have := hsub 2; rw [card_part2 hk] at this; change (Finset.univ.filter fun v : ApexV k ↦ v.part ≠ 2).card = 2 * k; omega

/-- Cyclic distance in `Fin m`: returns `0` iff `i = j`, else in `1 .. m - 1`. -/
private def cycDist {m : ℕ} (i j : Fin m) : ℕ :=
  (j.val + m - i.val) % m

private lemma cycDist_lt {m : ℕ} (hm : 0 < m) (i j : Fin m) : cycDist i j < m :=
  Nat.mod_lt _ hm

private lemma cycDist_eq_zero_iff {m : ℕ} (i j : Fin m) : cycDist i j = 0 ↔ i = j := by
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    by_cases hle : i.val ≤ j.val
    · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
    · have h1 : j.val + m - i.val < m := by omega
      rw [Nat.mod_eq_of_lt h1] at h
      omega
  · rintro rfl
    have h1 : i.val + m - i.val = m := by omega
    rw [h1, Nat.mod_self]

private lemma cycDist_inj {m : ℕ} (i j₁ j₂ : Fin m) (h : cycDist i j₁ = cycDist i j₂) :
    j₁ = j₂ := by
  unfold cycDist at h
  have hi := i.isLt; have h1 := j₁.isLt; have h2 := j₂.isLt
  have hval : ∀ j : Fin m, (j.val + m - i.val) % m =
      if i.val ≤ j.val then j.val - i.val else j.val + m - i.val := by
    intro j
    have hj := j.isLt
    split_ifs with hle
    · have : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hval j₁, hval j₂] at h
  split_ifs at h <;> exact Fin.ext (by omega)

private lemma cycDist_symm_add {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    cycDist i j + cycDist j i = m := by
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  by_cases hlt : i.val < j.val
  · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have h2 : i.val + m - j.val = (i.val - j.val) + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Explicit strict ranking on `apexGraph k` (`k ≥ 2`) with no `k`-stable matching. -/
def apexRank (k : ℕ) : ApexV k → ApexV k → ℕ
  | .aStar, .bStar => 1
  | .aStar, .y j => if j.val < k - 1 then 2 + j.val else 3 + j.val
  | .aStar, .cStar => k + 1
  | .aStar, .x i => 2 * k + 1 + i.val
  | .aStar, .aStar => 4 * k - 1
  | .bStar, .cStar => 1
  | .bStar, .y j => if j.val < k - 1 then 2 + j.val else 3 + j.val
  | .bStar, .aStar => k + 1
  | .bStar, _ => 2 * k + 1
  | .cStar, .aStar => 1
  | .cStar, .x i => if i.val < k - 1 then 2 + i.val else 3 + i.val
  | .cStar, .bStar => k + 1
  | .cStar, _ => 2 * k + 1
  | .x i, .y j => if i = j then 1 else 2 + cycDist i j
  | .x _, .aStar => 2
  | .x _, .cStar => 2 * k
  | .x _, _ => 2 * k + 1
  | .y j, .x i => 1 + cycDist j i
  | .y _, .aStar => 2 * k - 1
  | .y _, .bStar => 2 * k
  | .y _, _ => 2 * k + 1

/-- `apexRank k` defines a valid strict `GraphProfile (apexGraph k)` for every `k ≥ 2`. -/
def apexProfile {k : ℕ} (hk : 2 ≤ k) : GraphProfile (apexGraph k) where
  rank := apexRank k
  rank_pos i j hadj := by
    rcases i with _ | _ | _ | i | j' <;> rcases j with _ | _ | _ | i2 | j2 <;>
      simp only [apexGraph, ApexV.part, ne_eq, not_true_eq_false] at hadj <;>
      simp only [apexRank] <;> (try split_ifs) <;> omega
  rank_le i j hadj := by
    have hdeg := apexGraph_degree hk i
    rw [hdeg]
    have hm : 0 < 2 * k - 2 := by omega
    rcases i with _ | _ | _ | i | j' <;> rcases j with _ | _ | _ | i2 | j2 <;>
      simp only [apexGraph, ApexV.part, ne_eq, not_true_eq_false] at hadj ⊢ <;>
      simp only [apexRank] <;>
      (try have := i2.isLt) <;> (try have := j2.isLt) <;>
      (try have := cycDist_lt hm i j2) <;> (try have := cycDist_lt hm j' i2) <;>
      (try split_ifs) <;> omega
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    have hm : 0 < 2 * k - 2 := by omega
    rcases i with _ | _ | _ | i | j' <;>
      rcases j₁ with _ | _ | _ | a1 | b1 <;> rcases j₂ with _ | _ | _ | a2 | b2 <;>
      simp only [apexGraph, ApexV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
      simp only [apexRank] at heq <;>
      (try rfl) <;>
      (try have := a1.isLt) <;> (try have := a2.isLt) <;>
      (try have := b1.isLt) <;> (try have := b2.isLt) <;>
      (try have := cycDist_lt hm i b1) <;> (try have := cycDist_lt hm i b2) <;>
      (try have := cycDist_lt hm j' a1) <;> (try have := cycDist_lt hm j' a2) <;>
      (try split_ifs at heq) <;>
      (try omega)
    all_goals
      first
      | (subst_vars; rfl)
      | exact congrArg ApexV.x (Fin.ext (by omega))
      | exact congrArg ApexV.y (Fin.ext (by omega))
      | skip
    · exfalso; exact ‹¬ i = b2› ((cycDist_eq_zero_iff i b2).mp (by omega))
    · exfalso; exact ‹¬ i = b1› ((cycDist_eq_zero_iff i b1).mp (by omega))
    · exact congrArg ApexV.y (cycDist_inj i b1 b2 (by omega))
    · exact congrArg ApexV.x (cycDist_inj j' a1 a2 (by omega))
  rank_self i := by
    rw [apexGraph_degree hk i]
    rcases i with _ | _ | _ | i | j <;> simp [ApexV.part, apexRank]
    omega

/-- Helper predicate: pad vertices `{x i, y j}` of `ApexV k`. -/
private def isApexPad {k : ℕ} : ApexV k → Prop
  | .x _ => True
  | .y _ => True
  | _ => False

private instance {k : ℕ} : DecidablePred (@isApexPad k) := fun v ↦ by
  cases v <;> unfold isApexPad <;> infer_instance

/-- Mate involution on pads: `x i ↔ y i`, fixing party vertices. -/
private def apexMate {k : ℕ} : ApexV k → ApexV k
  | .x i => .y i
  | .y j => .x j
  | v => v

private lemma apexMate_invol {k : ℕ} (v : ApexV k) : apexMate (apexMate v) = v := by
  cases v <;> rfl

private lemma apexMate_pad {k : ℕ} {v : ApexV k} (hv : isApexPad v) : isApexPad (apexMate v) := by
  cases v <;> simp [isApexPad, apexMate] at hv ⊢

private lemma apexMate_adj {k : ℕ} {v : ApexV k} (hv : isApexPad v) :
    (apexGraph k).Adj v (apexMate v) := by
  cases v <;> simp [isApexPad, apexMate, apexGraph, ApexV.part] at hv ⊢

private lemma apexMate_rank {k : ℕ} {v : ApexV k} (hv : isApexPad v) :
    apexRank k v (apexMate v) = 1 := by
  cases v with
  | x i => simp [apexMate, apexRank]
  | y j => simp [apexMate, apexRank, cycDist_eq_zero_iff]
  | _ => exact False.elim hv

/-- Non-mate pad edges have rank sum `2 * k + 1`, so cannot both have rank `≤ k`. -/
private lemma apex_nonmate_sum {k : ℕ} (hk : 2 ≤ k) {u v : ApexV k}
    (hu : isApexPad u) (hv : isApexPad v) (hadj : (apexGraph k).Adj u v) (hne : v ≠ apexMate u) :
    apexRank k u v + apexRank k v u = 2 * k + 1 := by
  cases u <;> cases v <;> simp only [isApexPad, apexGraph, ApexV.part, ne_eq,
    not_true_eq_false] at hu hv hadj
  · rename_i i j
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    simp only [apexRank, if_neg hij]
    have := cycDist_symm_add hij
    omega
  · rename_i j i
    have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
    simp only [apexRank, if_neg hij]
    have := cycDist_symm_add hij
    omega

/-- Any `u ∈ P` with `apexRank k u v ≤ k` and `(apexGraph k).Adj u v` has `v ∈ P` or `v = aStar`. -/
private lemma apex_happy_partner {k : ℕ} (hk : 2 ≤ k) {u v : ApexV k}
    (hu : isApexPad u) (hadj : (apexGraph k).Adj u v) (hr : apexRank k u v ≤ k) :
    isApexPad v ∨ (∃ i, u = .x i ∧ v = .aStar) := by
  cases u <;> cases v <;> simp only [isApexPad, apexGraph, ApexV.part, ne_eq,
    not_true_eq_false] at hu hadj <;> simp only [apexRank] at hr
  · exact Or.inr ⟨_, rfl, rfl⟩
  · omega
  · exact Or.inl trivial
  · omega
  · omega
  · exact Or.inl trivial

/-- Even cardinality of any finset equipped with a fixed-point-free involution. -/
private lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : 2 ∣ s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases he : s = ∅
    · subst he; rw [← hn]; exact ⟨0, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hfa : f a ∈ s := hf_mem a ha
      have hne : f a ≠ a := hf_ne a ha
      let s' := (s.erase a).erase (f a)
      have hfa_er : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card = (s.erase a).card - 1 := Finset.card_erase_of_mem hfa_er
        have h2 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, ha⟩
        have hpos2 : 1 ≤ (s.erase a).card := Finset.card_pos.mpr ⟨f a, hfa_er⟩
        omega
      have hsub : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hf_mem x hx2.2⟩⟩
        · intro heq; exact hx2.1 (by rw [← hf_inv x hx2.2, heq, hf_inv a ha])
        · intro heq; exact hx1.1 (by rw [← hf_inv x hx2.2, heq])
      have hdiv := ih s'.card (by omega) s' hsub
        (fun x hx ↦ hf_inv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        (fun x hx ↦ hf_ne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
      rcases hdiv with ⟨q, hq⟩
      exact ⟨q + 1, by omega⟩

/-- **No `k`-stable matching exists for `apexProfile hk` on `apexGraph k` (`k ≥ 2`).** -/
theorem apex_no_stable {k : ℕ} (hk : 2 ≤ k) (μ : Matching (ApexV k)) :
    ¬ IsKStable (apexGraph k) (apexProfile hk).rank k μ := by
  intro ⟨hacc, hnb⟩
  change ∀ i j, ¬ IsKBlockingPair (apexGraph k) (apexRank k) k μ i j at hnb
  have hinv : ∀ v, μ.val (μ.val v) = v := μ.property
  let P : Finset (ApexV k) := Finset.univ.filter isApexPad
  let H : Finset (ApexV k) := P.filter fun v ↦ apexRank k v (μ.val v) ≤ k
  let L : Finset (ApexV k) := P.filter fun v ↦ ¬ apexRank k v (μ.val v) ≤ k
  have hP_even : 2 ∣ P.card := by
    refine even_card_of_fpf_invol P apexMate ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, apexMate_pad (Finset.mem_filter.mp hv).2⟩
    · intro v _; exact apexMate_invol v
    · intro v hv
      have hp := (Finset.mem_filter.mp hv).2
      cases v <;> simp [isApexPad, apexMate] at hp ⊢
  -- Every vertex of L has its mate in H
  have hmate_H : ∀ v ∈ L, apexMate v ∈ H := by
    intro v hv
    have hvP : isApexPad v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hvL : ¬ apexRank k v (μ.val v) ≤ k := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, apexMate_pad hvP⟩, ?_⟩
    by_contra hnot
    have hne : μ.val v ≠ apexMate v := by
      intro h; rw [h, apexMate_rank hvP] at hvL; omega
    have hmr2 := apexMate_rank (apexMate_pad hvP)
    rw [apexMate_invol] at hmr2
    exact hnb v (apexMate v) ⟨apexMate_adj hvP, hne,
      by rw [apexMate_rank hvP]; omega,
      by rw [hmr2]; omega⟩
  -- Partition H into H_mate, H_pad, H_party
  let H_mate : Finset (ApexV k) := H.filter fun v ↦ μ.val v ∈ H
  let H_pad : Finset (ApexV k) := H.filter fun v ↦ μ.val v ∈ L
  let H_party : Finset (ApexV k) := H.filter fun v ↦ μ.val v = .aStar
  have hH_acc : ∀ v ∈ H, (apexGraph k).Adj v (μ.val v) := by
    intro v hv
    have hvP : isApexPad v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hrv : apexRank k v (μ.val v) ≤ k := (Finset.mem_filter.mp hv).2
    rcases hacc v with hfix | hadj
    · rw [hfix] at hrv; cases v <;> simp [isApexPad, apexRank] at hvP hrv <;> omega
    · exact hadj
  have hH_mate_eq : ∀ v ∈ H_mate, μ.val v = apexMate v := by
    intro v hv
    have hvH : v ∈ H := (Finset.mem_filter.mp hv).1
    have hμH : μ.val v ∈ H := (Finset.mem_filter.mp hv).2
    have hvP : isApexPad v := (Finset.mem_filter.mp (Finset.mem_filter.mp hvH).1).2
    have hμP : isApexPad (μ.val v) := (Finset.mem_filter.mp (Finset.mem_filter.mp hμH).1).2
    have hr1 : apexRank k v (μ.val v) ≤ k := (Finset.mem_filter.mp hvH).2
    have hr2 : apexRank k (μ.val v) v ≤ k := by
      have := (Finset.mem_filter.mp hμH).2; rwa [hinv] at this
    by_contra hne
    have := apex_nonmate_sum hk hvP hμP (hH_acc v hvH) hne
    omega
  have hH_part : H = H_mate ∪ (H_pad ∪ H_party) := by
    ext v; constructor
    · intro hv
      have hvP : isApexPad v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hrv : apexRank k v (μ.val v) ≤ k := (Finset.mem_filter.mp hv).2
      rcases apex_happy_partner hk hvP (hH_acc v hv) hrv with hpad | ⟨_, _, ha⟩
      · by_cases hμ : apexRank k (μ.val v) (μ.val (μ.val v)) ≤ k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad⟩, hμ⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad⟩, hμ⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, ha⟩))
    · intro hv
      rcases Finset.mem_union.mp hv with h1 | h23
      · exact (Finset.mem_filter.mp h1).1
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
  have hdisj_mp : Disjoint H_pad H_party := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hL : μ.val v ∈ L := (Finset.mem_filter.mp h1).2
    have ha : μ.val v = .aStar := (Finset.mem_filter.mp h2).2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
    rw [ha] at this; exact this
  have hdisj_m : Disjoint H_mate (H_pad ∪ H_party) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hH : μ.val v ∈ H := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hp | hpa
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2 (Finset.mem_filter.mp hH).2
    · have ha : μ.val v = .aStar := (Finset.mem_filter.mp hpa).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      rw [ha] at this; exact this
  have hH_card : H.card = H_mate.card + H_pad.card + H_party.card := by
    conv_lhs => rw [hH_part]
    rw [Finset.card_union_of_disjoint hdisj_m, Finset.card_union_of_disjoint hdisj_mp]
    omega
  have hP_card : P.card = H.card + L.card := by
    simpa [H, L] using (Finset.filter_card_add_filter_neg_card_eq_card
      (s := P) (p := fun v ↦ apexRank k v (μ.val v) ≤ k)).symm
  have hH_mate_even : 2 ∣ H_mate.card := by
    refine even_card_of_fpf_invol H_mate μ.val ?_ (fun x _ ↦ hinv x) ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, ?_⟩
      rw [hinv]; exact (Finset.mem_filter.mp hx).1
    · intro x hx hfix
      have hax := hH_acc x (Finset.mem_filter.mp hx).1
      rw [hfix] at hax
      exact (apexGraph k).loopless x hax
  -- `mate` maps `L` injectively into `H_pad ∪ H_party`
  have hL_le : L.card ≤ H_pad.card + H_party.card := by
    rw [← Finset.card_union_of_disjoint hdisj_mp]
    refine Finset.card_le_card_of_injOn apexMate ?_ ?_
    · intro v hv
      have hmH : apexMate v ∈ H := hmate_H v hv
      rw [hH_part] at hmH
      rcases Finset.mem_union.mp hmH with hm_mate | hm_rest
      · exfalso
        have hEq := hH_mate_eq (apexMate v) hm_mate
        rw [apexMate_invol] at hEq
        have hmv : μ.val (apexMate v) ∈ H := (Finset.mem_filter.mp hm_mate).2
        rw [hEq] at hmv
        exact (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hmv).2
      · exact hm_rest
    · intro u _ v _ heq
      have := congrArg apexMate heq; rwa [apexMate_invol, apexMate_invol] at this
  -- `μ` maps `H_pad` injectively into `L`
  have hH_pad_le : H_pad.card ≤ L.card := by
    refine Finset.card_le_card_of_injOn μ.val (fun v hv ↦ (Finset.mem_filter.mp hv).2) ?_
    intro u _ v _ heq; have := congrArg μ.val heq; rwa [hinv, hinv] at this
  -- `H_party.card ≤ 1`
  have hH_party_le : H_party.card ≤ 1 := by
    have hsub : H_party ⊆ {μ.val .aStar} := by
      intro v hv
      have ha : μ.val v = .aStar := (Finset.mem_filter.mp hv).2
      exact Finset.mem_singleton.mpr (by rw [← ha, hinv])
    exact le_trans (Finset.card_le_card hsub) (by simp)
  -- Helper: vertices of `H_pad.image μ.val` are in `L` and matched into `P`
  let L_used : Finset (ApexV k) := H_pad.image μ.val
  have hL_used_sub : L_used ⊆ L := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have hL_used_card : L_used.card = H_pad.card :=
    Finset.card_image_of_injective _ (fun u v h ↦ by have := congrArg μ.val h; rwa [hinv, hinv] at this)
  -- Case split on `H_party.card = 0` vs `H_party.card = 1`
  by_cases hp0 : H_party.card = 0
  · -- Case 1: `H_party = ∅`, so `H_pad.card = L.card`, hence `L_used = L` and `μ` maps `P` into `P`
    have hL_eq : L_used = L := Finset.eq_of_subset_of_card_le hL_used_sub (by omega)
    have hP_closed : ∀ v : ApexV k, isApexPad v → isApexPad (μ.val v) := by
      intro v hvP
      have hv : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP⟩
      by_cases hr : apexRank k v (μ.val v) ≤ k
      · have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hv, hr⟩
        rw [hH_part] at hvH
        rcases Finset.mem_union.mp hvH with h1 | h23
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).1).2
        · rcases Finset.mem_union.mp h23 with h2 | h3
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).1).2
          · exfalso; have := Finset.card_pos.mpr ⟨v, h3⟩; omega
      · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨hv, hr⟩
        rw [← hL_eq] at hvL
        rcases Finset.mem_image.mp hvL with ⟨u, hu, huw⟩
        rw [← huw, hinv]
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
    -- Hence `μ` maps `{aStar, bStar, cStar}` into itself!
    have hnot_pad : ∀ v : ApexV k, ¬ isApexPad v → ¬ isApexPad (μ.val v) := by
      intro v hv hμ; exact hv (by rw [← hinv v]; exact hP_closed _ hμ)
    -- Case analysis on `μ.val aStar` and `μ.val bStar`
    have ha_cl : μ.val .aStar = .aStar ∨ μ.val .aStar = .bStar ∨ μ.val .aStar = .cStar := by
      have h := hnot_pad .aStar (by simp [isApexPad])
      cases hma : μ.val .aStar <;> simp [isApexPad, hma] at h ⊢
    have hb_cl : μ.val .bStar = .aStar ∨ μ.val .bStar = .bStar ∨ μ.val .bStar = .cStar := by
      have h := hnot_pad .bStar (by simp [isApexPad])
      cases hmb : μ.val .bStar <;> simp [isApexPad, hmb] at h ⊢
    rcases ha_cl with ha | ha | ha
    · rcases hb_cl with hb | hb | hb
      · have := congrArg μ.val hb; rw [hinv, ha] at this; cases this
      · exact hnb .aStar .bStar ⟨by simp [apexGraph, ApexV.part],
          (by rw [ha]; intro h; cases h),
          (by rw [ha]; simp [apexRank]; omega),
          (by rw [hb]; simp [apexRank]; omega)⟩
      · have hc : μ.val .cStar = .bStar := by rw [← hb, hinv]
        exact hnb .cStar .aStar ⟨by simp [apexGraph, ApexV.part],
          (by rw [hc]; intro h; cases h),
          (by rw [hc]; simp [apexRank]; omega),
          (by rw [ha]; simp [apexRank]; omega)⟩
    · have hb : μ.val .bStar = .aStar := by rw [← ha, hinv]
      have hc : μ.val .cStar = .cStar := by
        have h := hnot_pad .cStar (by simp [isApexPad])
        cases hmc : μ.val .cStar with
        | aStar => have := congrArg μ.val hmc; rw [hinv, ha] at this; cases this
        | bStar => have := congrArg μ.val hmc; rw [hinv, hb] at this; cases this
        | cStar => rfl
        | x _ => simp [isApexPad, hmc] at h
        | y _ => simp [isApexPad, hmc] at h
      exact hnb .bStar .cStar ⟨by simp [apexGraph, ApexV.part],
        (by rw [hb]; intro h; cases h),
        (by rw [hb]; simp [apexRank]; omega),
        (by rw [hc]; simp [apexRank]; omega)⟩
    · have hc : μ.val .cStar = .aStar := by rw [← ha, hinv]
      have hb : μ.val .bStar = .bStar := by
        rcases hb_cl with hb | hb | hb
        · have := congrArg μ.val hb; rw [hinv, ha] at this; cases this
        · exact hb
        · have := congrArg μ.val hb; rw [hinv, hc] at this; cases this
      exact hnb .aStar .bStar ⟨by simp [apexGraph, ApexV.part],
        (by rw [ha]; intro h; cases h),
        (by rw [ha]; simp [apexRank]; omega),
        (by rw [hb]; simp [apexRank]; omega)⟩
  · -- Case 2: `H_party.card = 1`, so `μ.val aStar = .x i₀` and `(L \ L_used).card = 1`
    have hp1 : H_party.card = 1 := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < H_party.card)
    have hv₀H : v₀ ∈ H := (Finset.mem_filter.mp hv₀).1
    have hv₀a : μ.val v₀ = .aStar := (Finset.mem_filter.mp hv₀).2
    have hma_v₀ : μ.val .aStar = v₀ := by rw [← hv₀a, hinv]
    have hv₀P : isApexPad v₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀H).1).2
    have hv₀x : ∃ i₀, v₀ = .x i₀ := by
      rcases apex_happy_partner hk hv₀P (hH_acc v₀ hv₀H) (Finset.mem_filter.mp hv₀H).2 with hpad | ⟨i₀, hx, _⟩
      · rw [hv₀a] at hpad; exact False.elim hpad
      · exact ⟨i₀, hx⟩
    obtain ⟨i₀, rfl⟩ := hv₀x
    have hra_ge : 2 * k + 1 ≤ apexRank k .aStar (μ.val .aStar) := by
      rw [hma_v₀]; simp [apexRank]
    -- Parity forces `L.card = H_pad.card + 1`, so `(L \ L_used).card = 1`
    have hdiff_card : (L \ L_used).card = 1 := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card hL_used_sub
      rw [hL_used_card] at hsdiff
      rcases hP_even with ⟨p, hp⟩
      rcases hH_mate_even with ⟨q, hq⟩
      omega
    -- Step 2a: `(aStar, cStar)` forces `μ.val cStar ∈ P`
    have hc_pad : isApexPad (μ.val .cStar) := by
      by_contra hnot
      have hne_ca : μ.val .cStar ≠ .aStar := by
        intro h; have := congrArg μ.val h; rw [hinv, hma_v₀] at this; cases this
      have hrc_ge : k + 1 ≤ apexRank k .cStar (μ.val .cStar) := by
        cases hmc : μ.val .cStar with
        | aStar => exact absurd hmc hne_ca
        | bStar => simp [apexRank]
        | cStar => simp [apexRank]; omega
        | x _ => simp [isApexPad, hmc] at hnot
        | y _ => simp [isApexPad, hmc] at hnot
      have h1 : apexRank k .aStar .cStar = k + 1 := rfl
      have h2 : apexRank k .cStar .aStar = 1 := rfl
      exact hnb .aStar .cStar ⟨by simp [apexGraph, ApexV.part],
        (by rw [hma_v₀]; intro h; cases h),
        (by rw [h1]; omega),
        (by rw [h2]; omega)⟩
    -- `μ.val cStar` lies in `L \ L_used`
    have hc_mem_diff : μ.val .cStar ∈ L \ L_used := by
      have hμcP : μ.val .cStar ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_pad⟩
      have hμcL : μ.val .cStar ∈ L := by
        refine Finset.mem_filter.mpr ⟨hμcP, ?_⟩
        rw [hinv]
        cases hmc : μ.val .cStar <;> simp [isApexPad, hmc] at hc_pad <;> simp [apexRank] <;> omega
      refine Finset.mem_sdiff.mpr ⟨hμcL, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, huw⟩
      have huP : isApexPad u := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
      have hcu : u = .cStar := by have := congrArg μ.val huw; rwa [hinv, hinv] at this
      rw [hcu] at huP; exact huP
    -- Step 2b: `bStar` must be single (cannot match `aStar`, `cStar`, or any pad!)
    have hb_fix : μ.val .bStar = .bStar := by
      rcases hacc .bStar with hfix | hadjb
      · exact hfix
      · exfalso
        cases hmb : μ.val .bStar with
        | aStar =>
          have := congrArg μ.val hmb; rw [hinv, hma_v₀] at this; cases this
        | bStar => rw [hmb] at hadjb; exact (apexGraph k).loopless _ hadjb
        | cStar =>
          have := congrArg μ.val hmb; rw [hinv] at this; rw [← this] at hc_pad; exact hc_pad
        | x _ => rw [hmb] at hadjb; exact hadjb rfl
        | y j =>
          have hyP : ApexV.y j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
          have hyL : ApexV.y j ∈ L := by
            refine Finset.mem_filter.mpr ⟨hyP, ?_⟩
            have hmb' : μ.val (.y j) = .bStar := by rw [← hmb, hinv]
            rw [hmb']; simp [apexRank]; omega
          have hy_diff : ApexV.y j ∈ L \ L_used := by
            refine Finset.mem_sdiff.mpr ⟨hyL, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨u, hu, huw⟩
            have huP : isApexPad u := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
            have hbu : u = .bStar := by
              have := congrArg μ.val huw; rw [hinv] at this
              have hmb' : μ.val (.y j) = .bStar := by rw [← hmb, hinv]
              rw [hmb'] at this; exact this
            rw [hbu] at huP; exact huP
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff_card
          rw [hz] at hc_mem_diff hy_diff
          have heq : μ.val .cStar = .y j :=
            (Finset.mem_singleton.mp hc_mem_diff).trans (Finset.mem_singleton.mp hy_diff).symm
          have hbc : μ.val .cStar = μ.val .bStar := heq.trans hmb.symm
          have := congrArg μ.val hbc; rw [hinv, hinv] at this; cases this
    -- Now `(aStar, bStar)` k-blocks `μ`!
    have h1 : apexRank k .aStar .bStar = 1 := rfl
    exact hnb .aStar .bStar ⟨by simp [apexGraph, ApexV.part],
      (by rw [hma_v₀]; intro h; cases h),
      (by rw [h1]; omega),
      (by rw [hb_fix]; simp only [apexRank]; omega)⟩

private lemma completeMultipartite_part_card {r : ℕ} (a : Fin r → ℕ) (l : Fin r) :
    (Finset.univ.filter fun w : (i : Fin r) × Fin (a i) ↦ w.1 = l).card = a l := by
  rw [← Fintype.card_fin (a l)]
  symm
  refine Finset.card_bij (fun x _ ↦ (⟨l, x⟩ : (i : Fin r) × Fin (a i)))
    (fun x _ ↦ by simp) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2) ?_
  intro y hy; rcases y with ⟨l', x⟩; have h1 : l' = l := by simpa using hy
  subst h1; exact ⟨x, Finset.mem_univ _, rfl⟩

private lemma completeMultipartite_degree {r : ℕ} (a : Fin r → ℕ)
    (v : (i : Fin r) × Fin (a i)) :
    (completeMultipartite a).degree v = ∑ l ∈ Finset.univ.erase v.1, a l := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (completeMultipartite a).neighborFinset v =
      (Finset.univ.erase v.1).biUnion
        (fun l ↦ Finset.univ.filter fun w : (i : Fin r) × Fin (a i) ↦ w.1 = l) := by
    ext w; simp [SimpleGraph.mem_neighborFinset, completeMultipartite, ne_comm]
  rw [hnb, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun l _ ↦ completeMultipartite_part_card a l
  · intro l₁ _ l₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((by simpa using h1 : w.1 = l₁).symm.trans (by simpa using h2 : w.1 = l₂))

/-- **Theorem 36a (general complete tripartite lower bound).** For every `k ≥ 1` and part sizes
`a ≥ 1`, `b ≥ 2 * k - 1`, `c ≥ 2 * k - 1`, `graphThreshold (K_{a, b, c}) ≥ k + 1`. -/
theorem graphThreshold_completeTripartite_ge_of_apex {a b c k : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 2 * k - 1 ≤ b) (hc : 2 * k - 1 ≤ c) :
    k + 1 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  by_cases hk1 : k = 1
  · subst hk1
    exact two_le_graphThreshold_of_triangle (completeMultipartite parts)
      (u := ⟨0, ⟨0, ha⟩⟩) (v := ⟨1, ⟨0, by dsimp [parts]; omega⟩⟩)
      (w := ⟨2, ⟨0, by dsimp [parts]; omega⟩⟩)
      (by simp [completeMultipartite]) (by simp [completeMultipartite]) (by simp [completeMultipartite])
  · have hk2 : 2 ≤ k := by omega
    have hnot : ¬ GraphBound (apexGraph k) k :=
      fun h ↦ let ⟨μ, hμ⟩ := h (apexProfile hk2); apex_no_stable hk2 μ hμ
    let f : ApexV k → (i : Fin 3) × Fin (parts i) := fun v ↦
      match v with
      | .aStar => ⟨0, ⟨0, ha⟩⟩
      | .bStar => ⟨1, ⟨0, by dsimp [parts]; omega⟩⟩
      | .cStar => ⟨2, ⟨0, by dsimp [parts]; omega⟩⟩
      | .x i => ⟨1, ⟨i.val + 1, by have := i.isLt; dsimp [parts]; omega⟩⟩
      | .y j => ⟨2, ⟨j.val + 1, by have := j.isLt; dsimp [parts]; omega⟩⟩
    have hf_inj : Function.Injective f := by
      intro u v h
      rcases u with _ | _ | _ | i1 | j1 <;> rcases v with _ | _ | _ | i2 | j2 <;>
        simp [f] at h <;> (try rfl)
      · exact congrArg ApexV.x (Fin.ext h)
      · exact congrArg ApexV.y (Fin.ext h)
    have hf_adj : ∀ u v, (apexGraph k).Adj u v → (completeMultipartite parts).Adj (f u) (f v) := by
      intro u v hadj
      rcases u with _ | _ | _ | i1 | j1 <;> rcases v with _ | _ | _ | i2 | j2 <;>
        simp [apexGraph, ApexV.part, completeMultipartite, f] at hadj ⊢
    refine le_graphThreshold fun j _ hj ↦ ?_
    by_contra hlt
    have hjk : j ≤ k := by omega
    have hjk_bound : GraphBound (completeMultipartite parts) k := fun p ↦
      let ⟨μ, hacc, hnb⟩ := hj p
      ⟨μ, hacc, fun i₁ j₁ ⟨h1, h2, h3, h4⟩ ↦ hnb i₁ j₁ ⟨h1, h2, by omega, by omega⟩⟩
    exact hnot (hjk_bound.of_injective f hf_inj hf_adj)

/-- **Theorem 36b (exact threshold of 1-apex balanced complete tripartite graphs).** For every
`b ≥ 1` (both odd and even), `graphThreshold (K_{1, b, b}) = (b + 3) / 2`. -/
theorem graphThreshold_completeTripartite_one_balanced_eq {b : ℕ} (hb : 1 ≤ b) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 1 | 1 => b | _ => b)) = (b + 3) / 2 := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => 1 | 1 => b | _ => b
  let k : ℕ := (b + 1) / 2
  have hk1 : 1 ≤ k := by omega
  have hge : (b + 3) / 2 ≤ graphThreshold (completeMultipartite parts) := by
    have h1 := graphThreshold_completeTripartite_ge_of_apex (a := 1) (b := b) (c := b) (k := k)
      hk1 le_rfl (by omega) (by omega)
    have heq : k + 1 = (b + 3) / 2 := by omega
    rwa [heq] at h1
  have hle : graphThreshold (completeMultipartite parts) ≤ (b + 3) / 2 := by
    let S : Finset ((i : Fin 3) × Fin (parts i)) := {⟨0, ⟨0, by dsimp [parts]; omega⟩⟩}
    refine graphThreshold_le_of_two_high_degree (k := (b + 3) / 2) (by omega) S (by simp [S]) ?_
    intro v hv
    have hv0 : v.1 ≠ 0 := by
      intro h0
      apply hv
      rcases v with ⟨i, x⟩
      dsimp only at h0; subst h0
      have hx0 : x = ⟨0, by dsimp [parts]; omega⟩ :=
        Fin.ext (show x.val = 0 by have hxlt : x.val < 1 := x.isLt; omega)
      subst hx0; simp [S]
    rw [completeMultipartite_degree]
    have hv12 : v.1 = 1 ∨ v.1 = 2 := by
      have hlt := v.1.isLt
      have hne0 : v.1.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      rcases (by omega : v.1.val = 1 ∨ v.1.val = 2) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hv12 with h1 | h2
    · rw [h1]; have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      rw [he]; simp [parts]; omega
    · rw [h2]; have he : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [he]; simp [parts]; omega
  exact le_antisymm hle hge

/-- **Theorem 36c (exact threshold of 2-apex odd-balanced complete tripartite graphs).** For every
`k ≥ 1`, `graphThreshold (K_{2, 2k - 1, 2k - 1}) = k + 1`. -/
theorem graphThreshold_completeTripartite_two_odd_balanced_eq {k : ℕ} (hk : 1 ≤ k) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => 2 * k - 1 | _ => 2 * k - 1)) = k + 1 := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => 2 | 1 => 2 * k - 1 | _ => 2 * k - 1
  have hge := graphThreshold_completeTripartite_ge_of_apex (a := 2) (b := 2 * k - 1) (c := 2 * k - 1)
    hk (by omega) le_rfl le_rfl
  have hle : graphThreshold (completeMultipartite parts) ≤ k + 1 := by
    let S : Finset ((i : Fin 3) × Fin (parts i)) :=
      {⟨0, ⟨0, by dsimp [parts]; omega⟩⟩, ⟨0, ⟨1, by dsimp [parts]; omega⟩⟩}
    have hScard : S.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    refine graphThreshold_le_of_two_high_degree (k := k + 1) (by omega) S hScard ?_
    intro v hv
    have hv0 : v.1 ≠ 0 := by
      intro h0
      apply hv
      rcases v with ⟨i, x⟩
      dsimp only at h0; subst h0
      have hxlt : x.val < 2 := by dsimp [parts] at x; exact x.isLt
      have hx01 : x.val = 0 ∨ x.val = 1 := by omega
      rcases hx01 with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext h)))))
    rw [completeMultipartite_degree]
    have hv12 : v.1 = 1 ∨ v.1 = 2 := by
      have hlt := v.1.isLt
      have hne0 : v.1.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      rcases (by omega : v.1.val = 1 ∨ v.1.val = 2) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hv12 with h1 | h2
    · rw [h1]; have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      rw [he]; simp [parts]; omega
    · rw [h2]; have he : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [he]; simp [parts]; omega
  exact le_antisymm hle hge

end ApexTripartite

section CompleteSplitLower

/-- The complete split graph `S_{t, m} = K_t ∨ I_m` on `Fin t ⊕ Fin m`: `Fin t` is a clique,
`Fin m` is an independent set, and every edge between `Fin t` and `Fin m` is present. -/
def completeSplit (t m : ℕ) : SimpleGraph (Fin t ⊕ Fin m) where
  Adj u v := u ≠ v ∧ (u.isLeft ∨ v.isLeft)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (t m : ℕ) : DecidableRel (completeSplit t m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.isLeft ∨ v.isLeft)))

/-- Vertex type for the complete split Lemma O obstruction on `S_{r + 3, r}` with `r = (4k + 1)/3`. -/
inductive SplitObsV (k : ℕ) where
  | party (t : Fin 3)
  | s (i : Fin ((4 * k + 1) / 3))
  | w (i : Fin ((4 * k + 1) / 3))
  deriving DecidableEq

private def splitObsVEquiv (k : ℕ) :
    SplitObsV k ≃ Fin 3 ⊕ (Fin ((4 * k + 1) / 3) ⊕ Fin ((4 * k + 1) / 3)) where
  toFun
    | .party t => .inl t
    | .s i => .inr (.inl i)
    | .w i => .inr (.inr i)
  invFun
    | .inl t => .party t
    | .inr (.inl i) => .s i
    | .inr (.inr i) => .w i
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance (k : ℕ) : Fintype (SplitObsV k) := Fintype.ofEquiv _ (splitObsVEquiv k).symm

/-- Whether a vertex of `SplitObsV k` belongs to the clique `K_{r + 3}`. -/
private def SplitObsV.inClique {k : ℕ} : SplitObsV k → Bool
  | .party _ => true
  | .s _ => true
  | .w _ => false

/-- The complete split graph `S_{r + 3, r}` on `SplitObsV k`. -/
def splitObsGraph (k : ℕ) : SimpleGraph (SplitObsV k) where
  Adj u v := u ≠ v ∧ (u.inClique = true ∨ v.inClique = true)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (k : ℕ) : DecidableRel (splitObsGraph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.inClique = true ∨ v.inClique = true)))

private lemma splitObsGraph_degree (k : ℕ) (u : SplitObsV k) :
    (splitObsGraph k).degree u =
      if u.inClique then 2 * ((4 * k + 1) / 3) + 2 else (4 * k + 1) / 3 + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have htot : Fintype.card (SplitObsV k) = 2 * ((4 * k + 1) / 3) + 3 := by
    rw [Fintype.card_congr (splitObsVEquiv k)]; simp; omega
  cases hu : u.inClique with
  | true =>
    have hnb : (splitObsGraph k).neighborFinset u = Finset.univ.erase u := by
      ext v; simp [SimpleGraph.mem_neighborFinset, splitObsGraph, hu, ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, htot]
    simp
  | false =>
    have hnb : (splitObsGraph k).neighborFinset u =
        Finset.univ.filter (fun v : SplitObsV k ↦ v.inClique = true) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, splitObsGraph, Finset.mem_filter,
        Finset.mem_univ, true_and, hu, Bool.false_eq_true, false_or]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; simp [hu] at h, h⟩⟩
    rw [hnb]
    have hcl : (Finset.univ.filter fun v : SplitObsV k ↦ v.inClique = true) =
        (Finset.univ.image SplitObsV.party) ∪ (Finset.univ.image SplitObsV.s) := by
      ext v; cases v <;> simp [SplitObsV.inClique]
    rw [hcl, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
    · simp; omega
    · rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h

/-- Explicit Lemma O ranking on `splitObsGraph k` (`k ≥ 1`, `r = (4k + 1) / 3`). -/
def splitObsRank (k : ℕ) : SplitObsV k → SplitObsV k → ℕ :=
  let r := (4 * k + 1) / 3
  let h := (r - 1) / 2
  let g := r - k
  fun u v ↦ match u, v with
  | .party t, .party t' =>
    if t' = t + 1 then 1
    else if t' = t + 2 then k + 1
    else 2 * r + 3
  | .party _, .s i => if i.val < k - 1 then 2 + i.val else 3 + i.val
  | .party _, .w i => r + 3 + i.val
  | .s i, .w j =>
    let d := cycDist i j
    if d = 0 then 1
    else if d ≤ g then 1 + d
    else 1 + h + d
  | .s i, .s j =>
    let d := cycDist i j
    if d = 0 then 2 * r + 3
    else if d ≤ h then 1 + g + d
    else r + d
  | .s _, .party t => 2 * r + t.val
  | .w i, .s j => 1 + cycDist i j
  | .w _, .party t => r + 1 + t.val
  | .w _, .w _ => r + 4

private lemma fin3_trichotomy (t t' : Fin 3) : t' = t ∨ t' = t + 1 ∨ t' = t + 2 := by
  revert t t'; decide

private lemma fin3_add1_ne_add2 (t : Fin 3) : t + 1 ≠ t + 2 := by revert t; decide
private lemma fin3_self_ne_add1 (t : Fin 3) : t ≠ t + 1 := by revert t; decide
private lemma fin3_self_ne_add2 (t : Fin 3) : t ≠ t + 2 := by revert t; decide

private lemma splitObs_r_arith {k : ℕ} (hk : 1 ≤ k) :
    k ≤ (4 * k + 1) / 3 ∧ 2 * k - 1 ≤ (4 * k + 1) / 3 + ((4 * k + 1) / 3 - 1) / 2 := by
  omega

/-- `splitObsRank k` is a valid strict `GraphProfile (splitObsGraph k)` for every `k ≥ 1`. -/
def splitObsProfile {k : ℕ} (hk : 1 ≤ k) : GraphProfile (splitObsGraph k) where
  rank := splitObsRank k
  rank_pos u v hadj := by
    rcases u with t | i | i <;> rcases v with t' | j | j <;>
      simp only [splitObsGraph, SplitObsV.inClique, ne_eq, Bool.false_eq_true, or_self,
        and_false] at hadj <;>
      simp only [splitObsRank] <;> (try split_ifs) <;> omega
  rank_le u v hadj := by
    rw [splitObsGraph_degree]
    have hr : 0 < (4 * k + 1) / 3 := by omega
    rcases u with t | i | i <;> rcases v with t' | j | j <;>
      simp only [splitObsGraph, SplitObsV.inClique, ne_eq, Bool.false_eq_true, or_self,
        and_false] at hadj ⊢ <;>
      simp only [splitObsRank] <;>
      (try have := t'.isLt) <;> (try have := j.isLt) <;>
      (try have := cycDist_lt hr i j) <;> (try split_ifs)
    all_goals
      first
      | omega
      | (exfalso; rcases fin3_trichotomy t t' with rfl | h1 | h2
         · exact hadj.1 rfl
         · exact ‹¬ t' = t + 1› h1
         · exact ‹¬ t' = t + 2› h2)
      | (exfalso; exact hadj.1 (congrArg SplitObsV.s ((cycDist_eq_zero_iff i j).mp ‹cycDist i j = 0›)))
  rank_inj u v₁ v₂ h₁ h₂ heq := by
    have hr : 0 < (4 * k + 1) / 3 := by omega
    rcases u with t | i | i <;>
      rcases v₁ with t1 | a1 | b1 <;> rcases v₂ with t2 | a2 | b2 <;>
      simp only [splitObsGraph, SplitObsV.inClique, ne_eq, Bool.false_eq_true, or_self,
        and_false] at h₁ h₂ <;>
      simp only [splitObsRank] at heq <;>
      (try have := t1.isLt) <;> (try have := t2.isLt) <;>
      (try have := a1.isLt) <;> (try have := a2.isLt) <;>
      (try have := b1.isLt) <;> (try have := b2.isLt) <;>
      (try have := cycDist_lt hr i a1) <;> (try have := cycDist_lt hr i a2) <;>
      (try have := cycDist_lt hr i b1) <;> (try have := cycDist_lt hr i b2) <;>
      (try split_ifs at heq) <;>
      (try omega)
    all_goals
      first
      | (subst_vars; rfl)
      | exact congrArg SplitObsV.party (Fin.ext (by omega))
      | exact congrArg SplitObsV.s (Fin.ext (by omega))
      | exact congrArg SplitObsV.w (Fin.ext (by omega))
      | (exfalso; exact h₁.1 (congrArg SplitObsV.s ((cycDist_eq_zero_iff i a1).mp ‹cycDist i a1 = 0›)))
      | (exact congrArg SplitObsV.s (cycDist_inj i a1 a2 (by omega)))
      | (exact congrArg SplitObsV.w (cycDist_inj i b1 b2 (by omega)))
  rank_self u := by
    rw [splitObsGraph_degree]
    cases u with
    | party t =>
      simp only [SplitObsV.inClique, ↓reduceIte, splitObsRank]
      rw [if_neg (fin3_self_ne_add1 t), if_neg (fin3_self_ne_add2 t)]
    | s i =>
      simp only [SplitObsV.inClique, ↓reduceIte, splitObsRank, cycDist_eq_zero_iff, ↓reduceIte]
    | w i =>
      simp only [SplitObsV.inClique, Bool.false_eq_true, ↓reduceIte, splitObsRank]

/-- **No `k`-stable matching exists for `splitObsProfile hk` on `splitObsGraph k` (`k ≥ 1`)**
(direct application of `not_isKStable_of_party`). -/
theorem splitObs_no_stable {k : ℕ} (hk : 1 ≤ k) (μ : Matching (SplitObsV k)) :
    ¬ IsKStable (splitObsGraph k) (splitObsProfile hk).rank k μ := by
  let pad : SplitObsV k → Prop := fun v ↦ match v with | .party _ => False | _ => True
  let mate : SplitObsV k → SplitObsV k := fun v ↦ match v with
    | .party t => .party t
    | .s i => .w i
    | .w i => .s i
  refine not_isKStable_of_party (splitObsGraph k) (splitObsProfile hk).rank k
    SplitObsV.party (fun _ _ h ↦ by cases h; rfl) pad mate ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ
  · intro t; exact ⟨fun h ↦ fin3_self_ne_add1 t (SplitObsV.party.inj h), Or.inl rfl⟩
  · intro t
    change splitObsRank k (.party t) (.party (t + 1)) + k ≤
      splitObsRank k (.party t) (.party (t + 2))
    simp only [splitObsRank, ↓reduceIte, if_neg (fin3_add1_ne_add2 t).symm]
    omega
  · intro t
    change splitObsRank k (.party t) (.party (t + 2)) + k ≤
      splitObsRank k (.party t) (.party t)
    simp only [splitObsRank, if_neg (fin3_add1_ne_add2 t).symm, ↓reduceIte,
      if_neg (fin3_self_ne_add1 t), if_neg (fin3_self_ne_add2 t)]
    omega
  · intro t y _; cases y with
    | party t' => exact Or.inl ⟨t', rfl⟩
    | s _ => exact Or.inr trivial
    | w _ => exact Or.inr trivial
  · intro x t hx h; rw [h] at hx; exact hx
  · intro x hx; cases x with
    | party _ => exact False.elim hx
    | s i =>
      refine ⟨trivial, rfl, ⟨(fun h ↦ by cases h), Or.inl rfl⟩, ?_⟩
      change splitObsRank k (.s i) (.w i) = 1
      simp [splitObsRank, cycDist_eq_zero_iff]
    | w i =>
      refine ⟨trivial, rfl, ⟨(fun h ↦ by cases h), Or.inr rfl⟩, ?_⟩
      change splitObsRank k (.w i) (.s i) = 1
      simp [splitObsRank, cycDist_eq_zero_iff]
  · intro x hx; cases x with
    | party _ => exact False.elim hx
    | s i =>
      change k < splitObsRank k (.s i) (.s i)
      simp only [splitObsRank, cycDist_eq_zero_iff, ↓reduceIte]; omega
    | w i =>
      change k < splitObsRank k (.w i) (.w i)
      simp only [splitObsRank]; omega
  · intro x y hx hadj hne hr
    change splitObsRank k x y ≤ k at hr
    have harith := splitObs_r_arith hk
    cases x <;> cases y <;>
      simp only [pad, mate, splitObsGraph, SplitObsV.inClique, ne_eq, Bool.false_eq_true,
        or_self, and_false] at hx hadj hne <;>
      simp only [splitObsRank] at hr
    · omega
    · rename_i i j
      have hij : i ≠ j := fun h ↦ hadj.1 (congrArg SplitObsV.s h)
      have hd0 : cycDist i j ≠ 0 := fun h0 ↦ hij ((cycDist_eq_zero_iff i j).mp h0)
      have hsym := cycDist_symm_add hij
      have hsym0 : cycDist j i ≠ 0 := fun h0 ↦ hij ((cycDist_eq_zero_iff j i).mp h0).symm
      simp only [if_neg hd0] at hr
      refine ⟨trivial, ?_⟩
      change k < splitObsRank k (.s j) (.s i)
      simp only [splitObsRank, if_neg hsym0]
      split_ifs at hr ⊢ <;> omega
    · rename_i i j
      have hij : i ≠ j := fun h ↦ hne (congrArg SplitObsV.w h.symm)
      have hd0 : cycDist i j ≠ 0 := fun h0 ↦ hij ((cycDist_eq_zero_iff i j).mp h0)
      have hsym := cycDist_symm_add hij
      simp only [if_neg hd0] at hr
      refine ⟨trivial, ?_⟩
      change k < splitObsRank k (.w j) (.s i)
      simp only [splitObsRank]
      split_ifs at hr <;> omega
    · omega
    · rename_i i j
      have hij : i ≠ j := fun h ↦ hne (congrArg SplitObsV.s h.symm)
      have hsym := cycDist_symm_add hij
      have hsym0 : cycDist j i ≠ 0 := fun h0 ↦ hij ((cycDist_eq_zero_iff j i).mp h0).symm
      refine ⟨trivial, ?_⟩
      change k < splitObsRank k (.s j) (.w i)
      simp only [splitObsRank, if_neg hsym0]
      split_ifs <;> omega

/-- **Theorem 36d (complete split lower bound by threshold `k`).** For every `k ≥ 1`, letting
`r = (4 * k + 1) / 3`, `k + 1 ≤ graphThreshold (completeSplit (r + 3) r)`. -/
theorem graphThreshold_completeSplit_ge {k : ℕ} (hk : 1 ≤ k) :
    k + 1 ≤ graphThreshold (completeSplit ((4 * k + 1) / 3 + 3) ((4 * k + 1) / 3)) := by
  let r := (4 * k + 1) / 3
  have hnot : ¬ GraphBound (splitObsGraph k) k :=
    fun h ↦ let ⟨μ, hμ⟩ := h (splitObsProfile hk); splitObs_no_stable hk μ hμ
  let f : SplitObsV k → Fin (r + 3) ⊕ Fin r := fun v ↦
    match v with
    | .party t => .inl ⟨t.val, by have := t.isLt; omega⟩
    | .s i => .inl ⟨i.val + 3, by have := i.isLt; omega⟩
    | .w i => .inr i
  have hf_inj : Function.Injective f := by
    intro u v h
    rcases u with t1 | i1 | i1 <;> rcases v with t2 | i2 | i2 <;> simp [f] at h
    · exact congrArg SplitObsV.party (Fin.ext h)
    · have := t1.isLt; omega
    · have := t2.isLt; omega
    · exact congrArg SplitObsV.s (Fin.ext h)
    · exact congrArg SplitObsV.w h
  have hf_adj : ∀ u v, (splitObsGraph k).Adj u v → (completeSplit (r + 3) r).Adj (f u) (f v) := by
    intro u v ⟨hne, hcl⟩
    refine ⟨fun heq ↦ hne (hf_inj heq), ?_⟩
    rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;>
      simp [f, SplitObsV.inClique] at hcl ⊢
  refine le_graphThreshold fun j _ hj ↦ ?_
  by_contra hlt
  have hjk : j ≤ k := by omega
  have hjk_bound : GraphBound (completeSplit (r + 3) r) k := fun p ↦
    let ⟨μ, hacc, hnb⟩ := hj p
    ⟨μ, hacc, fun i₁ j₁ ⟨h1, h2, h3, h4⟩ ↦ hnb i₁ j₁ ⟨h1, h2, by omega, by omega⟩⟩
  exact hnot (hjk_bound.of_injective f hf_inj hf_adj)

/-- **Theorem 36e (complete split lower bound by clique size `t`).** For every `t ≥ 4` and
`m ≥ t - 3`, `(3 * t - 4) / 4 ≤ graphThreshold (completeSplit t m)`. -/
theorem graphThreshold_completeSplit_ge_of_clique {t m : ℕ} (ht : 4 ≤ t) (hm : t - 3 ≤ m) :
    (3 * t - 4) / 4 ≤ graphThreshold (completeSplit t m) := by
  let k : ℕ := (3 * (t - 3) + 1) / 4
  have hk : 1 ≤ k := by omega
  have hr_le : (4 * k + 1) / 3 ≤ t - 3 := by omega
  have hk_eq : k + 1 = (3 * t - 4) / 4 := by omega
  have hbase := graphThreshold_completeSplit_ge hk
  let r := (4 * k + 1) / 3
  let f : Fin (r + 3) ⊕ Fin r → Fin t ⊕ Fin m := fun v ↦
    match v with
    | .inl i => .inl ⟨i.val, by have := i.isLt; omega⟩
    | .inr j => .inr ⟨j.val, by have := j.isLt; omega⟩
  have hf_inj : Function.Injective f := by
    intro u v h
    rcases u with i1 | j1 <;> rcases v with i2 | j2 <;> simp [f] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr (Fin.ext h)
  have hf_adj : ∀ u v, (completeSplit (r + 3) r).Adj u v → (completeSplit t m).Adj (f u) (f v) := by
    intro u v ⟨hne, hcl⟩
    refine ⟨fun heq ↦ hne (hf_inj heq), ?_⟩
    rcases u with _ | _ <;> rcases v with _ | _ <;> simp [f] at hcl ⊢
  rw [← hk_eq]
  refine le_graphThreshold fun j hjpos hj ↦ ?_
  have hle : graphThreshold (completeSplit (r + 3) r) ≤ j :=
    graphThreshold_le hjpos (hj.of_injective f hf_inj hf_adj)
  exact le_trans hbase hle

/-- **Theorem 36f (`3 / 4` lower bound on the vertex-cover threshold function `V(τ)`).**
For every `t ≥ 4`, there exists a finite simple graph `G` admitting a vertex cover `S` of exact
size `t` (with no maximum-degree cap on `G`) such that `(3 * t - 4) / 4 ≤ graphThreshold G`. -/
theorem exists_vertexCover_graphThreshold_ge {t : ℕ} (ht : 4 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = t ∧
      (3 * t - 4) / 4 ≤ graphThreshold G := by
  refine ⟨Fin t ⊕ Fin (t - 3), inferInstance, inferInstance,
    completeSplit t (t - 3), inferInstance,
    Finset.univ.image Sum.inl, ?_, ?_, graphThreshold_completeSplit_ge_of_clique ht le_rfl⟩
  · intro u hu v hv ⟨_, hcl⟩
    rcases u with i | j <;> rcases v with i' | j'
    · exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact hv (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
    · simp at hcl
  · rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp

end CompleteSplitLower

end Roommates
