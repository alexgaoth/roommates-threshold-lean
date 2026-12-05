import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.CompleteLower
import RoommatesGraph.ApexTripartite
import RoommatesGraph.Multipartite
import RoommatesGraph.Card
import RoommatesGraph.RelaxedOrientation
import RoommatesGraph.VertexCoverTight
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tighter vertex-cover bound `K(G) ≤ τ(G) - 2`, sharp `3 / 4` split lower bounds, exact `V(5), V(6), V(7)`, and exact complete split thresholds (Theorem 44)

With **no maximum-degree cap on `G`**, we sharpen Theorem 38's linear vertex-cover bound by a full
unit across all `τ(G) ≥ 5` (`K(G) ≤ τ(G) - 2`) and sharpen Theorem 36e's complete-split lower bound
to `⌊(3t - 1) / 4⌋` via Relaxed Lemma O (Theorem 43.0 / `RelaxedOrientation.lean`). Together these
close **three consecutive vertex-cover extrema** with zero gap: `V(5) = 3`, `V(6) = 4`, and
`V(7) = 5`, and yield exact closed-form thresholds for every complete split graph `S_{t, m}` with
`t ∈ {5, 6, 7}` (for all `m ≥ 0`) as well as every `S_{t, a}` with `1 ≤ a ≤ 4`, `a + 3 ≤ t`, and
`7 ≤ t + a`.

Pure end statements proved in this file (all in `namespace Roommates`):
* `Roommates.graphBound_of_vertexCover_le_add_two`: `3 ≤ k` and `|S| ≤ k + 2 ⇒ GraphBound G k`.
* `Roommates.graphThreshold_le_vertexCover_sub_two`: `5 ≤ |S| ⇒ K(G) ≤ |S| - 2`.
* `Roommates.graphThreshold_le_three_of_vertexCover_le_five`: `|S| ≤ 5 ⇒ K(G) ≤ 3`.
* `Roommates.graphThreshold_le_four_of_vertexCover_le_six`: `|S| ≤ 6 ⇒ K(G) ≤ 4`.
* `Roommates.graphThreshold_le_five_of_vertexCover_le_seven`: `|S| ≤ 7 ⇒ K(G) ≤ 5`.
* `Roommates.graphThreshold_completeMultipartite_le_of_cover_sub_two`:
  `5 ≤ ∑_{l ≠ i₀} a l ⇒ K(K_{a_0, …, a_{r-1}}) ≤ (∑_{l ≠ i₀} a l) - 2` (unrestricted part `a i₀`).
* `Roommates.graphThreshold_completeSplit_ge_relaxed`:
  `1 ≤ p ⇒ (3 * p + 4) / 4 + 1 ≤ K(completeSplit (p + 3) p)`.
* `Roommates.graphThreshold_completeSplit_ge_of_clique_relaxed`:
  `4 ≤ t` and `t - 3 ≤ m ⇒ (3 * t - 1) / 4 ≤ K(completeSplit t m)`.
* `Roommates.exists_vertexCover_graphThreshold_ge_relaxed`:
  `4 ≤ t ⇒ ∃ G` with vertex cover `|S| = t` and `(3 * t - 1) / 4 ≤ K(G)`.
* `Roommates.exists_vertexCover_five_graphThreshold_eq_three`:
  explicit `|S| = 5`, `K(G) = 3` witness (`completeSplit 5 2`), completing exact `V(5) = 3`.
* `Roommates.exists_vertexCover_seven_graphThreshold_eq_five`:
  explicit `|S| = 7`, `K(G) = 5` witness (`completeSplit 7 4`), completing exact `V(7) = 5`
  (while `V(6) = 4` pairs `graphThreshold_le_four_of_vertexCover_le_six` with Theorem 38's
  `exists_vertexCover_six_graphThreshold_eq_four`).
* `Roommates.graphThreshold_completeSplit_eq_of_indep_le_four`:
  `1 ≤ a ≤ 4`, `a + 3 ≤ t`, `7 ≤ t + a ⇒ K(completeSplit t a) = (t + a - 1) / 2`.
* `Roommates.graphThreshold_completeSplit_five_eq`: `∀ m, K(completeSplit 5 m) = 3`.
* `Roommates.graphThreshold_completeSplit_six_eq`:
  `∀ m, K(completeSplit 6 m) = if m ≤ 2 then 3 else 4`.
* `Roommates.graphThreshold_completeSplit_seven_eq`:
  `∀ m, K(completeSplit 7 m) = if m ≤ 1 then 3 else if m ≤ 3 then 4 else 5`.
-/

namespace Roommates

section MatchingOps

variable {α : Type*}

private noncomputable def addPairVCS (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) : Matching α := by
  classical
  let ν : Equiv.Perm α := Equiv.swap x y * μ.val
  have hinv : ∀ z, μ.val (μ.val z) = z := μ.2
  have hne' : ∀ z, z ≠ x → z ≠ y → μ.val z ≠ x ∧ μ.val z ≠ y := by
    intro z hzx hzy
    refine ⟨fun h ↦ hzx ?_, fun h ↦ hzy ?_⟩
    · have := hinv z; rw [h, hx] at this; exact this.symm
    · have := hinv z; rw [h, hy] at this; exact this.symm
  have hνx : ν x = y := by show Equiv.swap x y (μ.val x) = y; rw [hx, Equiv.swap_apply_left]
  have hνy : ν y = x := by show Equiv.swap x y (μ.val y) = x; rw [hy, Equiv.swap_apply_right]
  have hνz : ∀ z, z ≠ x → z ≠ y → ν z = μ.val z := fun z hzx hzy ↦
    Equiv.swap_apply_of_ne_of_ne (hne' z hzx hzy).1 (hne' z hzx hzy).2
  refine ⟨ν, fun z ↦ ?_⟩
  by_cases hzx : z = x
  · rw [hzx, hνx, hνy]
  by_cases hzy : z = y
  · rw [hzy, hνy, hνx]
  rw [hνz z hzx hzy, hνz _ (hne' z hzx hzy).1 (hne' z hzx hzy).2, hinv]

private lemma addPairVCS_left (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) :
    (addPairVCS μ x y hx hy).val x = y := by
  classical
  show Equiv.swap x y (μ.val x) = y
  rw [hx, Equiv.swap_apply_left]

private lemma addPairVCS_right (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) :
    (addPairVCS μ x y hx hy).val y = x := by
  classical
  show Equiv.swap x y (μ.val y) = x
  rw [hy, Equiv.swap_apply_right]

private lemma addPairVCS_of_ne (μ : Matching α) (x y : α)
    (hx : μ.val x = x) (hy : μ.val y = y) {z : α} (hzx : z ≠ x) (hzy : z ≠ y) :
    (addPairVCS μ x y hx hy).val z = μ.val z := by
  classical
  have hinv : ∀ w, μ.val (μ.val w) = w := μ.2
  have h1 : μ.val z ≠ x := fun h ↦ hzx (by have := hinv z; rw [h, hx] at this; exact this.symm)
  have h2 : μ.val z ≠ y := fun h ↦ hzy (by have := hinv z; rw [h, hy] at this; exact this.symm)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma isAcceptable_addPairVCS {G : SimpleGraph α} (μ : Matching α)
    (hacc : IsAcceptable G μ) (x y : α) (hadj : G.Adj x y) (hx : μ.val x = x) (hy : μ.val y = y) :
    IsAcceptable G (addPairVCS μ x y hx hy) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; right; rw [addPairVCS_left]; exact hadj
  by_cases hzy : z = y
  · subst hzy; right; rw [addPairVCS_right]; exact hadj.symm
  rw [addPairVCS_of_ne _ _ _ _ _ hzx hzy]
  exact hacc z

/-- Remove the matched pair `(x, μ x)` from a matching `μ`, fixing both `x` and `μ x`. -/
private noncomputable def delPairVCS (μ : Matching α) (x : α) : Matching α := by
  classical
  let y := μ.val x
  let ν : Equiv.Perm α := Equiv.swap x y * μ.val
  have hinv : ∀ z, μ.val (μ.val z) = z := μ.2
  have hne' : ∀ z, z ≠ x → z ≠ y → μ.val z ≠ x ∧ μ.val z ≠ y := by
    intro z hzx hzy
    refine ⟨fun h ↦ hzy ?_, fun h ↦ hzx ?_⟩
    · have := hinv z; rw [h] at this; exact this.symm
    · have := hinv z; rw [h, show μ.val y = x from hinv x] at this; exact this.symm
  have hνx : ν x = x := by show Equiv.swap x y (μ.val x) = x; exact Equiv.swap_apply_right x y
  have hνy : ν y = y := by
    show Equiv.swap x y (μ.val y) = y
    rw [show μ.val y = x from hinv x, Equiv.swap_apply_left]
  have hνz : ∀ z, z ≠ x → z ≠ y → ν z = μ.val z := fun z hzx hzy ↦
    Equiv.swap_apply_of_ne_of_ne (hne' z hzx hzy).1 (hne' z hzx hzy).2
  refine ⟨ν, fun z ↦ ?_⟩
  by_cases hzx : z = x
  · rw [hzx, hνx, hνx]
  by_cases hzy : z = y
  · rw [hzy, hνy, hνy]
  rw [hνz z hzx hzy, hνz _ (hne' z hzx hzy).1 (hne' z hzx hzy).2, hinv]

private lemma delPairVCS_self (μ : Matching α) (x : α) :
    (delPairVCS μ x).val x = x := by
  classical
  show Equiv.swap x (μ.val x) (μ.val x) = x
  exact Equiv.swap_apply_right x (μ.val x)

private lemma delPairVCS_mate (μ : Matching α) (x : α) :
    (delPairVCS μ x).val (μ.val x) = μ.val x := by
  classical
  show Equiv.swap x (μ.val x) (μ.val (μ.val x)) = μ.val x
  rw [μ.2 x, Equiv.swap_apply_left]

private lemma delPairVCS_of_ne (μ : Matching α) (x : α) {z : α}
    (hzx : z ≠ x) (hzm : z ≠ μ.val x) :
    (delPairVCS μ x).val z = μ.val z := by
  classical
  have hinv : ∀ w, μ.val (μ.val w) = w := μ.2
  have h1 : μ.val z ≠ x := fun h ↦ hzm (by have := hinv z; rw [h] at this; exact this.symm)
  have h2 : μ.val z ≠ μ.val x := fun h ↦ hzx (μ.val.injective h)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private lemma isAcceptable_delPairVCS {G : SimpleGraph α} (μ : Matching α)
    (hacc : IsAcceptable G μ) (x : α) :
    IsAcceptable G (delPairVCS μ x) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; left; exact delPairVCS_self μ z
  by_cases hzm : z = μ.val x
  · subst hzm; left; exact delPairVCS_mate μ x
  rw [delPairVCS_of_ne μ x hzx hzm]
  exact hacc z

private noncomputable def emptyMatchingVCS : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩

private lemma isAcceptable_emptyVCS (G : SimpleGraph α) : IsAcceptable G (emptyMatchingVCS (α := α)) :=
  fun _ ↦ Or.inl rfl

end MatchingOps

section VertexCoverSubTwoHelpers

variable {α : Type*} [Fintype α]

open Classical in
private def restrictProfileVCS {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
    (hBG : B ≤ G) (p : GraphProfile G) : GraphProfile B where
  rank i j :=
    if B.Adj i j then
      ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      B.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset B i j).mpr h, le_rfl⟩⟩
  rank_le i j h := by
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    have hlt : ∀ a b, B.Adj i a → B.Adj i b → p.rank i a < p.rank i b →
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i a).card <
        ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i b).card := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hBG h₁) (hBG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (B.loopless i)]

open Classical in
private lemma restrictProfileVCS_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileVCS hBG p).rank i a < (restrictProfileVCS hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

private lemma oneStable_partner_of_prefers_vcs {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G)
    {ν : Matching α} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileVCS hBG p).rank 1 ν)
    {x y : α} (hBxy : B.Adj x y) (hpref : p.rank x y < p.rank x (ν.val x)) :
    ν.val y ≠ y ∧ p.rank y (ν.val y) ≤ p.rank y x := by
  have hne : ν.val x ≠ y := fun h ↦ by rw [h] at hpref; omega
  have h1x : (restrictProfileVCS hBG p).rank x y + 1 ≤
      (restrictProfileVCS hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileVCS hBG p).rank_self]
      have := (restrictProfileVCS hBG p).rank_le x y hBxy; omega
    · have hlt := restrictProfileVCS_rank_lt hBG p hBxy ((hν_acc x).resolve_left hfx) hpref
      omega
  have hny : ν.val y ≠ y := by
    intro hfy
    apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
    rw [hfy, (restrictProfileVCS hBG p).rank_self]
    have := (restrictProfileVCS hBG p).rank_le y x hBxy.symm; omega
  refine ⟨hny, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
  have hlt := restrictProfileVCS_rank_lt hBG p hBxy.symm ((hν_acc y).resolve_left hny) hgt
  omega

/-- Exact count of neighbors strictly better than `μ s`: `p.rank s (μ s) = |Better| + 1`. -/
private lemma rank_eq_card_better_add_one_vcs [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) (s : α) :
    p.rank s (μ.val s) =
      ((G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μ.val s)).card + 1 := by
  have himg_eq : (G.neighborFinset s).image (p.rank s) = Finset.Icc 1 (G.degree s) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have hxadj := (SimpleGraph.mem_neighborFinset G s x).mp hx
      exact Finset.mem_Icc.mpr ⟨p.rank_pos s x hxadj, p.rank_le s x hxadj⟩
    · rw [Finset.card_image_of_injOn]
      · rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
      · intro x hx y hy hxy
        exact p.rank_inj s x y ((SimpleGraph.mem_neighborFinset G s x).mp hx)
          ((SimpleGraph.mem_neighborFinset G s y).mp hy) hxy
  rcases hacc s with hfix | hadj
  · rw [hfix, p.rank_self]
    have heq : (G.neighborFinset s).filter (fun x ↦ p.rank s x < G.degree s + 1) =
        G.neighborFinset s := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      have := p.rank_le s x ((SimpleGraph.mem_neighborFinset G s x).mp hx)
      omega
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
  · set r := p.rank s (μ.val s)
    have hr_pos : 1 ≤ r := p.rank_pos s (μ.val s) hadj
    have hr_le : r ≤ G.degree s := p.rank_le s (μ.val s) hadj
    have himg : ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).image (p.rank s) =
        Finset.Ico 1 r := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨x, ⟨hxN, hxr⟩, rfl⟩
        exact ⟨p.rank_pos s x ((SimpleGraph.mem_neighborFinset G s x).mp hxN), hxr⟩
      · rintro ⟨ht1, htr⟩
        have ht_mem : t ∈ (G.neighborFinset s).image (p.rank s) := by
          rw [himg_eq]; exact Finset.mem_Icc.mpr ⟨ht1, by omega⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht_mem
        exact ⟨x, ⟨hx, htr⟩, rfl⟩
    have hcard : ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).card =
        (Finset.Ico 1 r).card := by
      rw [← himg, Finset.card_image_of_injOn]
      intro x hx y hy hxy
      exact p.rank_inj s x y
        ((SimpleGraph.mem_neighborFinset G s x).mp (Finset.mem_filter.mp hx).1)
        ((SimpleGraph.mem_neighborFinset G s y).mp (Finset.mem_filter.mp hy).1) hxy
    rw [hcard, Nat.card_Ico]; omega

/-- If `M ≤ G.degree s`, then `s` has exactly `M` neighbors of rank `≤ M`. -/
private lemma card_rank_le_eq_of_le_deg [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) (s : α) {M : ℕ} (hM : M ≤ G.degree s) :
    ((G.neighborFinset s).filter fun x ↦ p.rank s x ≤ M).card = M := by
  have himg_eq : (G.neighborFinset s).image (p.rank s) = Finset.Icc 1 (G.degree s) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have hxadj := (SimpleGraph.mem_neighborFinset G s x).mp hx
      exact Finset.mem_Icc.mpr ⟨p.rank_pos s x hxadj, p.rank_le s x hxadj⟩
    · rw [Finset.card_image_of_injOn]
      · rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
      · intro x hx y hy hxy
        exact p.rank_inj s x y ((SimpleGraph.mem_neighborFinset G s x).mp hx)
          ((SimpleGraph.mem_neighborFinset G s y).mp hy) hxy
  have himg : ((G.neighborFinset s).filter fun x ↦ p.rank s x ≤ M).image (p.rank s) =
      Finset.Icc 1 M := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hxN, hxM⟩, rfl⟩
      exact ⟨p.rank_pos s x ((SimpleGraph.mem_neighborFinset G s x).mp hxN), hxM⟩
    · rintro ⟨ht1, htM⟩
      have ht_mem : t ∈ (G.neighborFinset s).image (p.rank s) := by
        rw [himg_eq]; exact Finset.mem_Icc.mpr ⟨ht1, le_trans htM hM⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht_mem
      exact ⟨x, ⟨hx, htM⟩, rfl⟩
  have hcard : ((G.neighborFinset s).filter fun x ↦ p.rank s x ≤ M).card =
      (Finset.Icc 1 M).card := by
    rw [← himg, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact p.rank_inj s x y
      ((SimpleGraph.mem_neighborFinset G s x).mp (Finset.mem_filter.mp hx).1)
      ((SimpleGraph.mem_neighborFinset G s y).mp (Finset.mem_filter.mp hy).1) hxy
  rw [hcard, Nat.card_Icc]; omega

/-- Generic `1`-stable bipartite matching between disjoint sets `T` and `J` in `G`. -/
private lemma exists_bipartite_matching_vcs [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (T J : Finset α) (hdisj : Disjoint T J) :
    ∃ μB : Matching α,
      IsAcceptable G μB ∧
      (∀ x, μB.val x ≠ x → (x ∈ T ∧ μB.val x ∈ J) ∨ (x ∈ J ∧ μB.val x ∈ T)) ∧
      (∀ u ∈ T, ∀ v ∈ J, G.Adj u v → p.rank u v < p.rank u (μB.val u) →
        μB.val v ∈ T.erase u ∧ p.rank v (μB.val v) ≤ p.rank v u) := by
  classical
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ T ∧ v ∈ J) ∨ (v ∈ T ∧ u ∈ J))
      symm := fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBcol : ∀ u v, B.Adj u v → decide (u ∈ T) ≠ decide (v ∈ T) := by
    intro u v ⟨_, hc⟩
    rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ T := Finset.disjoint_right.mp hdisj hv
      simp [hu, hv']
    · have hu' : u ∉ T := Finset.disjoint_right.mp hdisj hu
      simp [hu', hv]
  obtain ⟨μB, hμB_acc, hμB_stab⟩ :=
    graphBound_one_of_bipartite (G := B) (fun x ↦ decide (x ∈ T)) hBcol (restrictProfileVCS hBG p)
  have hμB_accG : IsAcceptable G μB := fun x ↦ (hμB_acc x).imp id (fun h ↦ hBG h)
  refine ⟨μB, hμB_accG, ?_, ?_⟩
  · intro x hx
    rcases ((hμB_acc x).resolve_left hx).2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  · intro u hu v hv hadj hpref
    have hBuv : B.Adj u v := ⟨hadj, Or.inl ⟨hu, hv⟩⟩
    obtain ⟨hmv, hle⟩ :=
      oneStable_partner_of_prefers_vcs hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBuv hpref
    have hBvm : B.Adj v (μB.val v) := (hμB_acc v).resolve_left hmv
    have hmvT : μB.val v ∈ T := by
      rcases hBvm.2 with ⟨hvT, _⟩ | ⟨hmvT, _⟩
      · exact absurd hvT (Finset.disjoint_right.mp hdisj hv)
      · exact hmvT
    have hmv_ne : μB.val v ≠ u := by
      intro hEq
      have : μB.val u = v := by rw [← hEq, μB.2 v]
      rw [this] at hpref; omega
    exact ⟨Finset.mem_erase.mpr ⟨hmv_ne, hmvT⟩, hle⟩

/-- Elementary graph trichotomy: a simple graph `H` on `S'` with at least one edge and no two
vertex-disjoint edges is either a star (one vertex hits every edge) or a triangle (all edges lie
inside a `3`-clique `{x 0, x 1, x 2}`). -/
private lemma star_or_triangle_of_no_two_disjoint [DecidableEq α]
    (H : SimpleGraph α) (S' : Finset α)
    (hHS' : ∀ u v, H.Adj u v → u ∈ S' ∧ v ∈ S')
    (hEdge : ∃ u v, H.Adj u v)
    (hNo2 : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂) :
    (∃ v ∈ S', ∀ u w, H.Adj u w → u = v ∨ w = v) ∨
    (∃ x : Fin 3 → α, (∀ r, x r ∈ S') ∧ (∀ r, H.Adj (x r) (x (r + 1))) ∧
      (∀ u w, H.Adj u w → (∃ r, u = x r) ∧ (∃ r, w = x r))) := by
  by_cases hstar : ∃ v ∈ S', ∀ u w, H.Adj u w → u = v ∨ w = v
  · exact Or.inl hstar
  · right
    push_neg at hstar
    obtain ⟨a, b, hab⟩ := hEdge
    have haS' : a ∈ S' := (hHS' a b hab).1
    have hbS' : b ∈ S' := (hHS' a b hab).2
    have hab_ne : a ≠ b := H.ne_of_adj hab
    -- `a` does not hit all edges: find an edge avoiding `a`.
    obtain ⟨u₁, v₁, huv₁, hu₁a, hv₁a⟩ := hstar a haS'
    -- By `hNo2` with `(a, b)`, one of `u₁, v₁` equals `b`.
    have hc_ex : ∃ c, H.Adj b c ∧ c ≠ a := by
      rcases hNo2 a b u₁ v₁ hab huv₁ with rfl | rfl | rfl | rfl
      · exact absurd rfl hu₁a
      · exact absurd rfl hv₁a
      · exact ⟨v₁, huv₁, hv₁a⟩
      · exact ⟨u₁, huv₁.symm, hu₁a⟩
    obtain ⟨c, hbc, hca⟩ := hc_ex
    have hcb : c ≠ b := (H.ne_of_adj hbc).symm
    -- `b` does not hit all edges: find an edge avoiding `b`.
    obtain ⟨u₂, v₂, huv₂, hu₂b, hv₂b⟩ := hstar b hbS'
    -- That edge must hit `{a, b}` (hence `a`) and `{b, c}` (hence `c`), so it is `{a, c}`!
    have hac : H.Adj a c := by
      have ha_in : u₂ = a ∨ v₂ = a := by
        rcases hNo2 a b u₂ v₂ hab huv₂ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hu₂b
        · exact absurd rfl hv₂b
      have hc_in : u₂ = c ∨ v₂ = c := by
        rcases hNo2 b c u₂ v₂ hbc huv₂ with rfl | rfl | rfl | rfl
        · exact absurd rfl hu₂b
        · exact absurd rfl hv₂b
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases ha_in with rfl | rfl <;> rcases hc_in with h | h
      · exact absurd h.symm hca
      · rw [← h]; exact huv₂
      · rw [← h]; exact huv₂.symm
      · exact absurd h.symm hca
    let x : Fin 3 → α := ![a, b, c]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro r; fin_cases r
      · exact haS'
      · exact hbS'
      · exact (hHS' b c hbc).2
    · intro r; fin_cases r
      · exact hab
      · exact hbc
      · exact hac.symm
    · intro u w huw
      -- If `u ∉ {a, b, c}`, then `w` must hit all three of `{a,b}, {b,c}, {c,a}`, impossible.
      have hmem : ∀ p q, H.Adj p q → ∃ r : Fin 3, p = x r := by
        intro p q hpq
        by_contra hnot
        push_neg at hnot
        have hpa : p ≠ a := hnot 0
        have hpb : p ≠ b := hnot 1
        have hpc : p ≠ c := hnot 2
        have hqab : q = a ∨ q = b := by
          rcases hNo2 a b p q hab hpq with h | h | h | h
          · exact absurd h.symm hpa
          · exact Or.inl h.symm
          · exact absurd h.symm hpb
          · exact Or.inr h.symm
        have hqbc : q = b ∨ q = c := by
          rcases hNo2 b c p q hbc hpq with h | h | h | h
          · exact absurd h.symm hpb
          · exact Or.inl h.symm
          · exact absurd h.symm hpc
          · exact Or.inr h.symm
        have hqac : q = a ∨ q = c := by
          rcases hNo2 a c p q hac hpq with h | h | h | h
          · exact absurd h.symm hpa
          · exact Or.inl h.symm
          · exact absurd h.symm hpc
          · exact Or.inr h.symm
        rcases hqab with rfl | rfl
        · rcases hqbc with h | h
          · exact hab_ne h
          · exact hca h.symm
        · rcases hqac with h | h
          · exact hab_ne h.symm
          · exact hcb h.symm
      exact ⟨hmem u w huw, hmem w u huw.symm⟩

private lemma fin3_add1_ne_add2_vcs (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private lemma fin3_ne_add1_vcs (r : Fin 3) : r ≠ r + 1 := by revert r; decide
private lemma fin3_ne_add2_vcs (r : Fin 3) : r ≠ r + 2 := by revert r; decide
private lemma fin3_add1_add1_vcs (r : Fin 3) : r + 1 + 1 = r + 2 := by revert r; decide
private lemma fin3_add2_add1_vcs (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private lemma fin3_add1_add2_vcs (r : Fin 3) : r + 1 + 2 = r := by revert r; decide
private lemma fin3_add2_add2_vcs (r : Fin 3) : r + 2 + 2 = r + 1 := by revert r; decide
private lemma fin3_cases_vcs (r s : Fin 3) : s = r ∨ s = r + 1 ∨ s = r + 2 := by revert r s; decide

/-- Rank bound for any `1`-stable bipartite matching `μB` between `T ⊆ S'` and `I' = (V \ S) \ V(ν)`:
every `s ∈ T` satisfies `p.rank s (μB.val s) ≤ (S.card - 1) + MI.card + T.card`, where
`MI = {x ∉ S | ν x ≠ x}`. -/
private lemma rank_le_bipartite_vcs [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α)
    (ν : Matching α) (T : Finset α) (hT_sub : T ⊆ S.filter fun x ↦ ν.val x = x)
    {μB : Matching α} (hμB_acc : IsAcceptable G μB)
    (hμB_pref : ∀ u ∈ T, ∀ v ∈ (Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x),
      G.Adj u v → p.rank u v < p.rank u (μB.val u) →
        μB.val v ∈ T.erase u ∧ p.rank v (μB.val v) ≤ p.rank v u)
    {s : α} (hsT : s ∈ T) :
    p.rank s (μB.val s) ≤
      (S.card - 1) + (Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x).card + T.card := by
  classical
  let Better := (G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μB.val s)
  have hr_eq : p.rank s (μB.val s) = Better.card + 1 :=
    rank_eq_card_better_add_one_vcs p hμB_acc s
  have hpart1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Better) (p := fun x ↦ x ∈ S)
  set BetterI := Better.filter fun x ↦ x ∉ S
  have hpart2 := Finset.filter_card_add_filter_neg_card_eq_card (s := BetterI) (p := fun x ↦ ν.val x = x)
  have hsS : s ∈ S := (Finset.mem_filter.mp (hT_sub hsT)).1
  have hBS_le : (Better.filter fun x ↦ x ∈ S).card ≤ S.card - 1 := by
    have hsub : Better.filter (fun x ↦ x ∈ S) ⊆ S.erase s := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxN := (Finset.mem_filter.mp hx.1).1
      have hne : x ≠ s := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G s x).mp hxN)).symm
      exact Finset.mem_erase.mpr ⟨hne, hx.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hsS] at this
    exact this
  have hBM_le : (BetterI.filter fun x ↦ ¬ ν.val x = x).card ≤
      (Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    have hxI : x ∉ S := (Finset.mem_filter.mp hx.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI, hx.2⟩
  have hBF_le : (BetterI.filter fun x ↦ ν.val x = x).card ≤ T.card - 1 := by
    have hcard_er : (T.erase s).card = T.card - 1 := Finset.card_erase_of_mem hsT
    rw [← hcard_er]
    refine Finset.card_le_card_of_injOn μB.val (fun w hw ↦ ?_) (fun a _ b _ h ↦ μB.val.injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hwBI, hwfix⟩ := hw
    rw [Finset.mem_filter] at hwBI
    obtain ⟨hwB, hwI⟩ := hwBI
    rw [Finset.mem_filter] at hwB
    obtain ⟨hwN, hwpref⟩ := hwB
    have hsw : G.Adj s w := (SimpleGraph.mem_neighborFinset G s w).mp hwN
    have hwI' : w ∈ Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, hwfix⟩
    exact Finset.mem_coe.mpr (hμB_pref s hsT w hwI' hsw hwpref).1
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨s, hsT⟩
  omega

/-- If every vertex moved by `ν` keeps its `ν`-partner (at rank `≤ k`) and every vertex fixed by
`ν` has rank `≤ 2 * k`, then maximality of `ν` forces `μ` to be `k`-stable. -/
private lemma isKStable_of_agree_nu_rank_le_two_k {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    {ν μ : Matching α} (hμ_acc : IsAcceptable G μ)
    (hν_good : ∀ v, ν.val v ≠ v → p.rank v (ν.val v) ≤ k)
    (hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hagree : ∀ v, ν.val v ≠ v → μ.val v = ν.val v)
    (hle : ∀ v, ν.val v = v → p.rank v (μ.val v) ≤ 2 * k) :
    IsKStable G p.rank k μ := by
  refine ⟨hμ_acc, fun a b ⟨hab, _, hra, hrb⟩ ↦ ?_⟩
  have hfa : ν.val a = a := by
    by_contra h
    rw [hagree a h] at hra
    have := hν_good a h; have := p.rank_pos a b hab; omega
  have hfb : ν.val b = b := by
    by_contra h
    rw [hagree b h] at hrb
    have := hν_good b h; have := p.rank_pos b a hab.symm; omega
  have ha2 := hle a hfa
  have hb2 := hle b hfb
  exact hν_max a b hab hfa hfb ⟨by omega, by omega⟩

/-- Subcase C2a: `H` is a triangle `{x 0, x 1, x 2}` with cyclic ranks `rank (x r) (x (r+1)) = 1`,
`rank (x r) (x (r+2)) = k + 1`, `rank (x r) w ≤ 2 * k` for all `w ∈ S \ {x r}`, and
`Y = S' \ {x 0, x 1, x 2}` is nonempty. -/
private lemma vcs_subcase_C2a [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 3 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card = k + 2)
    (ν : Matching α) (hν_acc : IsAcceptable G ν)
    (hν_good : ∀ v, ν.val v ≠ v → p.rank v (ν.val v) ≤ k)
    (hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hν_noSS : ∀ u ∈ S, ν.val u ≠ u → ν.val u ∉ S)
    (x : Fin 3 → α) (hxS' : ∀ r, x r ∈ S.filter fun v ↦ ν.val v = v)
    (hx_adj : ∀ r, G.Adj (x r) (x (r + 1)))
    (hx_r1 : ∀ r, p.rank (x r) (x (r + 1)) = 1)
    (hx_r2 : ∀ r, p.rank (x r) (x (r + 2)) = k + 1)
    (hx_topS : ∀ r, ∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k)
    (hH_only : ∀ u ∈ S.filter fun v ↦ ν.val v = v, ∀ v ∈ S.filter fun v ↦ ν.val v = v,
      G.Adj u v → p.rank u v ≤ 2 * k → p.rank v u ≤ 2 * k → (∃ r, u = x r) ∧ (∃ r, v = x r))
    (hY_ne : ((S.filter fun v ↦ ν.val v = v) \ {x 0, x 1, x 2}).Nonempty) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  classical
  set S' : Finset α := S.filter fun v ↦ ν.val v = v
  set I' : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v = v
  set X : Finset α := {x 0, x 1, x 2}
  set Y : Finset α := S' \ X
  have hx_inj : Function.Injective x := by
    intro r s hrs
    rcases fin3_cases_vcs r s with rfl | rfl | rfl
    · rfl
    · exact absurd hrs (G.ne_of_adj (hx_adj r))
    · have h2 := (hx_adj (r + 2)).symm; rw [fin3_add2_add1_vcs] at h2
      exact absurd hrs (G.ne_of_adj h2)
  have hX_sub : X ⊆ S' := by
    intro v hv; simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact hxS' _
  have hX_card : X.card = 3 := by
    have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hx_inj h) (by decide)
    have h02 : x 0 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    have h12 : x 1 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    simp [X, h01, h02, h12]
  have hY_card : Y.card + 3 = S'.card := by
    have := Finset.card_sdiff_add_card_eq_card hX_sub
    change Y.card + X.card = S'.card at this
    omega
  have hMI_eq_MS : (Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v).card =
      (S.filter fun v ↦ ν.val v ≠ v).card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hadj : G.Adj v (ν.val v) := (hν_acc v).resolve_left hv.2.2
      have hνS : ν.val v ∈ S := by by_contra h; exact hI_indep v hv.2.1 (ν.val v) h hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hνS, by rw [ν.2]; exact hv.2.2.symm⟩)
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hne : ν.val v ≠ v := hv.2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_noSS v hv.1 hne, by rw [ν.2]; exact hne.symm⟩)
  have hS_split : S'.card + (S.filter fun v ↦ ν.val v ≠ v).card = S.card := by
    simpa only [ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v ↦ ν.val v = v)
  -- Stage 1: match `x 2` to its best neighbor in `I'` (or leave `x 2` unmatched if none).
  have hx2_disj : Disjoint ({x 2} : Finset α) I' := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp (hxS' 2)).1
  obtain ⟨μx2, hμx2_acc, hμx2_sup, hμx2_pref⟩ := exists_bipartite_matching_vcs p {x 2} I' hx2_disj
  have hμx2_rank : p.rank (x 2) (μx2.val (x 2)) ≤ 2 * k := by
    have h1 := rank_le_bipartite_vcs p S ν {x 2}
      (Finset.singleton_subset_iff.mpr (hxS' 2)) hμx2_acc hμx2_pref (Finset.mem_singleton_self _)
    have hY_pos : 1 ≤ Y.card := Finset.card_pos.mpr hY_ne
    rw [Finset.card_singleton, hMI_eq_MS] at h1
    omega
  -- Stage 2: run Gale–Shapley between `Y` and `J = I' \ {μx2 (x 2)}`.
  set J : Finset α := I'.erase (μx2.val (x 2))
  have hYJ_disj : Disjoint Y J := by
    rw [Finset.disjoint_left]
    intro v hvY hvJ
    have hvS : v ∈ S := (Finset.mem_filter.mp (Finset.sdiff_subset hvY)).1
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hvJ)).2.1 hvS
  obtain ⟨μY, hμY_acc, hμY_sup, hμY_pref⟩ := exists_bipartite_matching_vcs p Y J hYJ_disj
  -- Every `y ∈ Y` has `p.rank y (μY.val y) ≤ 2 * k`!
  have hμY_rank : ∀ y ∈ Y, p.rank y (μY.val y) ≤ 2 * k := by
    intro y hyY
    by_contra hgt
    push_neg at hgt
    have hyS' : y ∈ S' := Finset.sdiff_subset hyY
    have hyS : y ∈ S := (Finset.mem_filter.mp hyS').1
    have hyX : y ∉ X := (Finset.mem_sdiff.mp hyY).2
    -- `2 * k ≤ G.degree y`, because `p.rank y (μY y) ≥ 2 * k + 1` and `p.rank y (μY y) ≤ deg y + 1`.
    have hdeg_y : 2 * k ≤ G.degree y := by
      rcases hμY_acc y with hfix | hadj
      · rw [hfix, p.rank_self] at hgt; omega
      · have := p.rank_le y (μY.val y) hadj; omega
    let Ly := (G.neighborFinset y).filter fun w ↦ p.rank y w ≤ 2 * k
    have hLy_card : Ly.card = 2 * k := card_rank_le_eq_of_le_deg p y hdeg_y
    -- Split `Ly` into `Ly ∩ S` and `Ly ∩ I`.
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := Ly) (p := fun w ↦ w ∈ S)
    -- Every `w ∈ Ly ∩ S` avoids `{x 0, x 1, x 2, y}` (size `≤ S.card - 4 = k - 2`).
    have hLyS_le : (Ly.filter fun w ↦ w ∈ S).card ≤ S.card - 4 := by
      have hsub : Ly.filter (fun w ↦ w ∈ S) ⊆ (S \ X).erase y := by
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hwL, hwS⟩ := hw
        rw [Finset.mem_filter] at hwL
        obtain ⟨hwN, hwy_le⟩ := hwL
        have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hwN
        have hwy_ne : w ≠ y := (G.ne_of_adj hyw).symm
        have hwX : w ∉ X := by
          intro hwX
          have hr : ∃ r : Fin 3, w = x r := by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hwX
            rcases hwX with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          obtain ⟨r, rfl⟩ := hr
          have hy_er : y ∈ S.erase (x r) := Finset.mem_erase.mpr ⟨hwy_ne.symm, hyS⟩
          have hxr_le : p.rank (x r) y ≤ 2 * k := (hx_topS r y hy_er).2
          have ⟨_, ⟨s, hys⟩⟩ := hH_only (x r) (hxS' r) y hyS' hyw.symm hxr_le hwy_le
          apply hyX; subst hys; fin_cases s <;> simp [X]
        exact Finset.mem_erase.mpr ⟨hwy_ne, Finset.mem_sdiff.mpr ⟨hwS, hwX⟩⟩
      have hX_subS : X ⊆ S := fun v hv ↦ (Finset.mem_filter.mp (hX_sub hv)).1
      have hSX_card : (S \ X).card = S.card - 3 := by
        have := Finset.card_sdiff_add_card_eq_card hX_subS; omega
      have hySX : y ∈ S \ X := Finset.mem_sdiff.mpr ⟨hyS, hyX⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hySX, hSX_card] at this
      omega
    -- Every `w ∈ Ly ∩ I` lies in `MI ∪ {μx2 (x 2)} ∪ μY(Y \ {y})`, size `≤ MI.card + 1 + (Y.card - 1) = S.card - 3`.
    set LyI := Ly.filter fun w ↦ w ∉ S
    have hsplitI := Finset.filter_card_add_filter_neg_card_eq_card (s := LyI) (p := fun w ↦ ν.val w = w)
    have hLyIM_le : (LyI.filter fun w ↦ ¬ ν.val w = w).card ≤
        (Finset.univ.filter fun w ↦ w ∉ S ∧ ν.val w ≠ w).card := by
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw.1).2, hw.2⟩
    set LyIF := LyI.filter fun w ↦ ν.val w = w
    have hsplitF := Finset.filter_card_add_filter_neg_card_eq_card (s := LyIF)
      (p := fun w ↦ w = μx2.val (x 2))
    have hF1 : (LyIF.filter fun w ↦ w = μx2.val (x 2)).card ≤ 1 := by
      have hsub : (LyIF.filter fun w ↦ w = μx2.val (x 2)) ⊆ {μx2.val (x 2)} := fun w hw ↦
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hw).2
      simpa using Finset.card_le_card hsub
    have hF2 : (LyIF.filter fun w ↦ ¬ w = μx2.val (x 2)).card ≤ Y.card - 1 := by
      have hcard_er : (Y.erase y).card = Y.card - 1 := Finset.card_erase_of_mem hyY
      rw [← hcard_er]
      refine Finset.card_le_card_of_injOn μY.val (fun w hw ↦ ?_) (fun a _ b _ h ↦ μY.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hw
      obtain ⟨hwIF, hwnx⟩ := hw
      rw [Finset.mem_filter] at hwIF
      obtain ⟨hwI, hwfix⟩ := hwIF
      rw [Finset.mem_filter] at hwI
      obtain ⟨hwL, hwNotS⟩ := hwI
      rw [Finset.mem_filter] at hwL
      obtain ⟨hwN, hwy_le⟩ := hwL
      have hwJ : w ∈ J := Finset.mem_erase.mpr
        ⟨hwnx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwNotS, hwfix⟩⟩
      exact Finset.mem_coe.mpr
        (hμY_pref y hyY w hwJ ((SimpleGraph.mem_neighborFinset G y w).mp hwN) (by omega)).1
    have hY_pos : 1 ≤ Y.card := Finset.card_pos.mpr hY_ne
    rw [hMI_eq_MS] at hLyIM_le
    omega
  -- Assemble `μ = ν ∪ {(x 0, x 1)} ∪ μx2 ∪ μY`!
  have hdisj_x2 : ∀ v, μx2.val v ≠ v → ν.val v = v := by
    intro v hv
    rcases hμx2_sup v hv with ⟨hv0, _⟩ | ⟨hvI, _⟩
    · rw [Finset.mem_singleton.mp hv0]; exact (Finset.mem_filter.mp (hxS' 2)).2
    · exact (Finset.mem_filter.mp hvI).2.2
  let μ1 := unionDisjoint ν μx2 hdisj_x2
  have hμ1_acc : IsAcceptable G μ1 := isAcceptable_unionDisjoint hdisj_x2 hν_acc hμx2_acc
  have hdisj_Y : ∀ v, μY.val v ≠ v → μ1.val v = v := by
    intro v hv
    have hνv : ν.val v = v := by
      rcases hμY_sup v hv with ⟨hvY, _⟩ | ⟨hvJ, _⟩
      · exact (Finset.mem_filter.mp (Finset.sdiff_subset hvY)).2
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hvJ)).2.2
    rw [unionDisjoint_apply_of_fixed hdisj_x2 hνv]
    by_contra hmv
    rcases hμx2_sup v hmv with ⟨hv2, _⟩ | ⟨hvI, hv2⟩
    · rw [Finset.mem_singleton.mp hv2] at hv
      rcases hμY_sup (x 2) hv with ⟨hY2, _⟩ | ⟨hJ2, _⟩
      · exact (Finset.mem_sdiff.mp hY2).2 (by simp [X])
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ2)).2.1
          (Finset.mem_filter.mp (hxS' 2)).1
    · have hveq : v = μx2.val (x 2) := by
        have h1 : μx2.val v = x 2 := Finset.mem_singleton.mp hv2
        rw [← h1, μx2.2]
      rcases hμY_sup v hv with ⟨hvY, _⟩ | ⟨hvJ, _⟩
      · exact (Finset.mem_filter.mp hvI).2.1 (Finset.mem_filter.mp (Finset.sdiff_subset hvY)).1
      · exact (Finset.mem_erase.mp hvJ).1 hveq
  let μ2 := unionDisjoint μ1 μY hdisj_Y
  have hμ2_acc : IsAcceptable G μ2 := isAcceptable_unionDisjoint hdisj_Y hμ1_acc hμY_acc
  have hx0_fix : μ2.val (x 0) = x 0 := by
    have hν0 : ν.val (x 0) = x 0 := (Finset.mem_filter.mp (hxS' 0)).2
    have hμ10 : μ1.val (x 0) = x 0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_x2 hν0]
      by_contra hmv
      rcases hμx2_sup (x 0) hmv with ⟨h02, _⟩ | ⟨hI0, _⟩
      · exact absurd (hx_inj (Finset.mem_singleton.mp h02)) (by decide)
      · exact (Finset.mem_filter.mp hI0).2.1 (Finset.mem_filter.mp (hxS' 0)).1
    rw [unionDisjoint_apply_of_fixed hdisj_Y hμ10]
    by_contra hmv
    rcases hμY_sup (x 0) hmv with ⟨hY0, _⟩ | ⟨hJ0, _⟩
    · exact (Finset.mem_sdiff.mp hY0).2 (by simp [X])
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ0)).2.1
        (Finset.mem_filter.mp (hxS' 0)).1
  have hx1_fix : μ2.val (x 1) = x 1 := by
    have hν1 : ν.val (x 1) = x 1 := (Finset.mem_filter.mp (hxS' 1)).2
    have hμ11 : μ1.val (x 1) = x 1 := by
      rw [unionDisjoint_apply_of_fixed hdisj_x2 hν1]
      by_contra hmv
      rcases hμx2_sup (x 1) hmv with ⟨h12, _⟩ | ⟨hI1, _⟩
      · exact absurd (hx_inj (Finset.mem_singleton.mp h12)) (by decide)
      · exact (Finset.mem_filter.mp hI1).2.1 (Finset.mem_filter.mp (hxS' 1)).1
    rw [unionDisjoint_apply_of_fixed hdisj_Y hμ11]
    by_contra hmv
    rcases hμY_sup (x 1) hmv with ⟨hY1, _⟩ | ⟨hJ1, _⟩
    · exact (Finset.mem_sdiff.mp hY1).2 (by simp [X])
    · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ1)).2.1
        (Finset.mem_filter.mp (hxS' 1)).1
  let μ := addPairVCS μ2 (x 0) (x 1) hx0_fix hx1_fix
  have hμ_acc : IsAcceptable G μ := isAcceptable_addPairVCS μ2 hμ2_acc (x 0) (x 1) (hx_adj 0) hx0_fix hx1_fix
  -- Verify `μ` agrees with `ν` on `V(ν)` and gives EVERY vertex outside `V(ν)` rank `≤ 2 * k`!
  refine ⟨μ, isKStable_of_agree_nu_rank_le_two_k p hμ_acc hν_good hν_max ?_ ?_⟩
  · intro v hνv
    have hne0 : v ≠ x 0 := fun h ↦ hνv (h ▸ (Finset.mem_filter.mp (hxS' 0)).2)
    have hne1 : v ≠ x 1 := fun h ↦ hνv (h ▸ (Finset.mem_filter.mp (hxS' 1)).2)
    rw [addPairVCS_of_ne _ _ _ _ _ hne0 hne1]
    have hμ1v : μ1.val v = ν.val v := unionDisjoint_apply_of_moved hdisj_x2 hνv
    rw [unionDisjoint_apply_of_moved hdisj_Y (hμ1v ▸ hνv), hμ1v]
  · intro v hνv
    by_cases hv0 : v = x 0
    · subst hv0; rw [addPairVCS_left]; have := hx_r1 0; simp only [zero_add] at this; omega
    by_cases hv1 : v = x 1
    · subst hv1; rw [addPairVCS_right]; have := hx_r2 1; simp only [show (1 : Fin 3) + 2 = 0 by decide] at this; omega
    rw [addPairVCS_of_ne _ _ _ _ _ hv0 hv1]
    by_cases hvS : v ∈ S
    · have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hvS, hνv⟩
      by_cases hv2 : v = x 2
      · subst hv2
        have hμ12 : μ1.val (x 2) = μx2.val (x 2) := unionDisjoint_apply_of_fixed hdisj_x2 hνv
        have hμ22 : μ2.val (x 2) = μx2.val (x 2) := by
          by_cases hmv : μ1.val (x 2) = x 2
          · rw [unionDisjoint_apply_of_fixed hdisj_Y hmv, ← hμ12, hmv]
            by_contra hY2
            rcases hμY_sup (x 2) hY2 with ⟨h2Y, _⟩ | ⟨h2J, _⟩
            · exact (Finset.mem_sdiff.mp h2Y).2 (by simp [X])
            · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2J)).2.1
                (Finset.mem_filter.mp (hxS' 2)).1
          · rw [unionDisjoint_apply_of_moved hdisj_Y hmv, hμ12]
        rw [hμ22]; exact hμx2_rank
      · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨hvS', by simp [X, hv0, hv1, hv2]⟩
        have hμ1v : μ1.val v = v := by
          rw [unionDisjoint_apply_of_fixed hdisj_x2 hνv]
          by_contra hmv
          rcases hμx2_sup v hmv with ⟨h2, _⟩ | ⟨hI, _⟩
          · exact hv2 (Finset.mem_singleton.mp h2)
          · exact (Finset.mem_filter.mp hI).2.1 hvS
        rw [unionDisjoint_apply_of_fixed hdisj_Y hμ1v]
        exact hμY_rank v hvY
    · -- `v ∈ I'`: `G.degree v ≤ S.card = k + 2`, so `p.rank v (μ2 v) ≤ G.degree v + 1 ≤ k + 3 ≤ 2 * k`!
      have hdeg_v : G.degree v ≤ S.card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun w hw ↦ ?_
        by_contra hwI
        exact hI_indep v hvS w hwI ((SimpleGraph.mem_neighborFinset G v w).mp hw)
      rcases hμ2_acc v with hfix | hadj
      · rw [hfix, p.rank_self]; omega
      · have := p.rank_le v (μ2.val v) hadj; omega

/-- Helper: if `S` is a vertex cover and `z ∉ S`, then `G.degree z ≤ S.card`. -/
private lemma deg_le_of_not_mem_cover [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) {z : α} (hz : z ∉ S) :
    G.degree z ≤ S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw ↦ ?_
  by_contra hwI
  exact hI_indep z hz w hwI ((SimpleGraph.mem_neighborFinset G z w).mp hw)

/-- Helper for Subcase C2b: if no `k`-stable matching exists, then for every `y ∈ MS` and `r : Fin 3`
with `p.rank (ν y) (x r) ≤ k`, we get `p.rank (x r) y ≤ k`, `p.rank y (x r) = k + 1`,
`p.rank y (ν y) = 1`, and `y` is adjacent to every `w ∈ (S.erase y) ∪ MI` at rank `≤ 2 * k`. -/
private lemma c2b_extract_key [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 3 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card = k + 2)
    (ν : Matching α) (hν_acc : IsAcceptable G ν)
    (hν_good : ∀ v, ν.val v ≠ v → p.rank v (ν.val v) ≤ k)
    (hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hν_noSS : ∀ u ∈ S, ν.val u ≠ u → ν.val u ∉ S)
    (x : Fin 3 → α) (hxS' : ∀ r, x r ∈ S.filter fun v ↦ ν.val v = v)
    (hx_adj : ∀ r, G.Adj (x r) (x (r + 1)))
    (hx_r1 : ∀ r, p.rank (x r) (x (r + 1)) = 1)
    (hx_r2 : ∀ r, p.rank (x r) (x (r + 2)) = k + 1)
    (hx_topS : ∀ r, ∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k)
    (hx_topMI : ∀ r, ∀ z, z ∉ S → ν.val z ≠ z → G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k)
    (hY_empty : (S.filter fun v ↦ ν.val v = v) = {x 0, x 1, x 2})
    (hno : ∀ μ : Matching α, ¬ IsKStable G p.rank k μ)
    {y : α} (hy : y ∈ S.filter fun v ↦ ν.val v ≠ v) {r : Fin 3}
    (hzr_le : p.rank (ν.val y) (x r) ≤ k) :
    p.rank (x r) y ≤ k ∧ p.rank y (x r) = k + 1 ∧ p.rank y (ν.val y) = 1 ∧
      (∀ w, w ∈ (S.erase y) ∪ (Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v) →
        G.Adj y w ∧ p.rank y w ≤ 2 * k) := by
  classical
  set S' : Finset α := S.filter fun v ↦ ν.val v = v
  set MS : Finset α := S.filter fun v ↦ ν.val v ≠ v
  set MI : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v
  set I' : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v = v
  set z : α := ν.val y
  have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
  have hymv : ν.val y ≠ y := (Finset.mem_filter.mp hy).2
  have hx_inj : Function.Injective x := by
    intro a b hab
    rcases fin3_cases_vcs a b with rfl | rfl | rfl
    · rfl
    · exact absurd hab (G.ne_of_adj (hx_adj a))
    · have h2 := (hx_adj (a + 2)).symm; rw [fin3_add2_add1_vcs] at h2
      exact absurd hab (G.ne_of_adj h2)
  have hS'_card : S'.card = 3 := by
    rw [hY_empty]
    have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hx_inj h) (by decide)
    have h02 : x 0 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    have h12 : x 1 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    simp [h01, h02, h12]
  have hS_split : S'.card + MS.card = S.card := by
    simpa only [S', MS, ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v ↦ ν.val v = v)
  have hMI_eq_MS : MI.card = MS.card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hadj : G.Adj v (ν.val v) := (hν_acc v).resolve_left hv.2.2
      have hνS : ν.val v ∈ S := by by_contra h; exact hI_indep v hv.2.1 (ν.val v) h hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hνS, by rw [ν.2]; exact hv.2.2.symm⟩)
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_noSS v hv.1 hv.2, by rw [ν.2]; exact hv.2.symm⟩)
  have hMI_card : MI.card = k - 1 := by omega
  have hzI : z ∉ S := hν_noSS y hyS hymv
  have hzmv : ν.val z ≠ z := by show ν.val (ν.val y) ≠ ν.val y; rw [ν.2]; exact hymv.symm
  have hx_ne_y : ∀ q : Fin 3, x q ≠ y := fun q h ↦ hymv (h ▸ (Finset.mem_filter.mp (hxS' q)).2)
  have hx_ne_z : ∀ q : Fin 3, x q ≠ z := fun q h ↦ hzI (h ▸ (Finset.mem_filter.mp (hxS' q)).1)
  have hx_adj2 : G.Adj (x (r + 1)) (x (r + 2)) := by
    have := hx_adj (r + 1); rwa [fin3_add1_add1_vcs] at this
  have hxr_y : G.Adj (x r) y ∧ p.rank (x r) y ≤ 2 * k :=
    hx_topS r y (Finset.mem_erase.mpr ⟨(hx_ne_y r).symm, hyS⟩)
  have hxr_z : G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k := hx_topMI r z hzI hzmv
  have hrank_I_le : ∀ w, w ∉ S → ∀ u, (u = w ∨ G.Adj w u) → p.rank w u ≤ k + 3 := by
    intro w hw u hu
    have hdeg := deg_le_of_not_mem_cover S hI_indep hw
    rcases hu with rfl | hadj
    · rw [p.rank_self]; omega
    · have := p.rank_le w u hadj; omega
  have hmem_X : ∀ a ∈ S', a = x r ∨ a = x (r + 1) ∨ a = x (r + 2) := by
    intro a ha
    rw [hY_empty] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rcases fin3_cases_vcs r 0 with h | h | h
      · exact Or.inl (congrArg x h)
      · exact Or.inr (Or.inl (congrArg x h))
      · exact Or.inr (Or.inr (congrArg x h))
    · rcases fin3_cases_vcs r 1 with h | h | h
      · exact Or.inl (congrArg x h)
      · exact Or.inr (Or.inl (congrArg x h))
      · exact Or.inr (Or.inr (congrArg x h))
    · rcases fin3_cases_vcs r 2 with h | h | h
      · exact Or.inl (congrArg x h)
      · exact Or.inr (Or.inl (congrArg x h))
      · exact Or.inr (Or.inr (congrArg x h))
  -- Base matching `ν1 = (ν \ {(y, z)}) ∪ {(x (r+1), x (r+2))}` (fixing `y, z, x r`, and `I'`).
  let ν0 := delPairVCS ν y
  have hν0_acc : IsAcceptable G ν0 := isAcceptable_delPairVCS ν hν_acc y
  have hν0_x : ∀ q : Fin 3, ν0.val (x q) = x q := fun q ↦ by
    rw [delPairVCS_of_ne ν y (hx_ne_y q) (hx_ne_z q)]
    exact (Finset.mem_filter.mp (hxS' q)).2
  let ν1 := addPairVCS ν0 (x (r + 1)) (x (r + 2)) (hν0_x (r + 1)) (hν0_x (r + 2))
  have hν1_acc : IsAcceptable G ν1 :=
    isAcceptable_addPairVCS ν0 hν0_acc (x (r + 1)) (x (r + 2)) hx_adj2 (hν0_x _) (hν0_x _)
  have hν1_xr : ν1.val (x r) = x r := by
    rw [addPairVCS_of_ne _ _ _ _ _
      (fun h ↦ fin3_ne_add1_vcs r (hx_inj h)) (fun h ↦ fin3_ne_add2_vcs r (hx_inj h))]
    exact hν0_x r
  have hν1_y : ν1.val y = y := by
    rw [addPairVCS_of_ne _ _ _ _ _ (hx_ne_y _).symm (hx_ne_y _).symm]
    exact delPairVCS_self ν y
  have hν1_z : ν1.val z = z := by
    rw [addPairVCS_of_ne _ _ _ _ _ (hx_ne_z _).symm (hx_ne_z _).symm]
    exact delPairVCS_mate ν y
  have hν1_I' : ∀ w ∈ I', ν1.val w = w := fun w hw ↦ by
    have hwI := (Finset.mem_filter.mp hw).2.1
    have hwfix := (Finset.mem_filter.mp hw).2.2
    have h1 : w ≠ x (r + 1) := fun h ↦ hwI (h ▸ (Finset.mem_filter.mp (hxS' (r + 1))).1)
    have h2 : w ≠ x (r + 2) := fun h ↦ hwI (h ▸ (Finset.mem_filter.mp (hxS' (r + 2))).1)
    have h3 : w ≠ y := fun h ↦ hwI (h ▸ hyS)
    have h4 : w ≠ z := fun h ↦ hzmv (h ▸ hwfix)
    rw [addPairVCS_of_ne ν0 (x (r + 1)) (x (r + 2)) (hν0_x (r + 1)) (hν0_x (r + 2)) h1 h2,
        delPairVCS_of_ne ν y h3 h4]
    exact hwfix
  have hν1_oth : ∀ w, ν.val w ≠ w → w ≠ y → w ≠ z → ν1.val w = ν.val w := fun w hmv hwy hwz ↦ by
    have hwx : ∀ q : Fin 3, w ≠ x q := fun q h ↦ hmv (h ▸ (Finset.mem_filter.mp (hxS' q)).2)
    rw [addPairVCS_of_ne _ _ _ _ _ (hwx (r + 1)) (hwx (r + 2))]
    exact delPairVCS_of_ne ν y hwy hwz
  -- Stage 1: build `μstar = ν1 ∪ {(x r, z)} ∪ μy` (matching `y` to best in `I'`).
  have hyI'_disj : Disjoint ({y} : Finset α) I' := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact (Finset.mem_filter.mp h).2.1 hyS
  obtain ⟨μy, hμy_acc, hμy_sup, hμy_pref⟩ := exists_bipartite_matching_vcs p {y} I' hyI'_disj
  let ν2 := addPairVCS ν1 (x r) z hν1_xr hν1_z
  have hν2_acc : IsAcceptable G ν2 := isAcceptable_addPairVCS ν1 hν1_acc (x r) z hxr_z.1 hν1_xr hν1_z
  have hdisj_μy : ∀ w, μy.val w ≠ w → ν2.val w = w := by
    intro w hw
    rcases hμy_sup w hw with ⟨hwy, _⟩ | ⟨hwI', _⟩
    · rw [Finset.mem_singleton.mp hwy, addPairVCS_of_ne _ _ _ _ _ (hx_ne_y r).symm hymv.symm]
      exact hν1_y
    · have hwI := (Finset.mem_filter.mp hwI').2.1
      have hwfix := (Finset.mem_filter.mp hwI').2.2
      have h1 : w ≠ x r := fun h ↦ hwI (h ▸ (Finset.mem_filter.mp (hxS' r)).1)
      have h2 : w ≠ z := fun h ↦ hzmv (h ▸ hwfix)
      rw [addPairVCS_of_ne ν1 (x r) z hν1_xr hν1_z h1 h2]
      exact hν1_I' w hwI'
  let μstar := unionDisjoint ν2 μy hdisj_μy
  have hμstar_acc : IsAcceptable G μstar := isAcceptable_unionDisjoint hdisj_μy hν2_acc hμy_acc
  have hμstar_y : μstar.val y = μy.val y :=
    unionDisjoint_apply_of_fixed hdisj_μy (by
      rw [addPairVCS_of_ne _ _ _ _ _ (hx_ne_y r).symm hymv.symm]; exact hν1_y)
  have hμstar_xr : μstar.val (x r) = z := by
    have h1 : ν2.val (x r) = z := addPairVCS_left ν1 (x r) z hν1_xr hν1_z
    rw [unionDisjoint_apply_of_moved hdisj_μy (h1 ▸ (hx_ne_z r).symm), h1]
  have hμstar_z : μstar.val z = x r := by
    have h1 : ν2.val z = x r := addPairVCS_right ν1 (x r) z hν1_xr hν1_z
    rw [unionDisjoint_apply_of_moved hdisj_μy (h1 ▸ hx_ne_z r), h1]
  have hμstar_x1 : μstar.val (x (r + 1)) = x (r + 2) := by
    have h1 : ν2.val (x (r + 1)) = x (r + 2) := by
      rw [addPairVCS_of_ne _ _ _ _ _ (fun h ↦ (fin3_ne_add1_vcs r).symm (hx_inj h)) (hx_ne_z _),
          addPairVCS_left]
    rw [unionDisjoint_apply_of_moved hdisj_μy (h1 ▸ fun h ↦ (fin3_add1_ne_add2_vcs r).symm (hx_inj h)), h1]
  have hμstar_x2 : μstar.val (x (r + 2)) = x (r + 1) := by
    have h1 : ν2.val (x (r + 2)) = x (r + 1) := by
      rw [addPairVCS_of_ne _ _ _ _ _ (fun h ↦ (fin3_ne_add2_vcs r).symm (hx_inj h)) (hx_ne_z _),
          addPairVCS_right]
    rw [unionDisjoint_apply_of_moved hdisj_μy (h1 ▸ fun h ↦ fin3_add1_ne_add2_vcs r (hx_inj h)), h1]
  have hμstar_oth : ∀ w, ν.val w ≠ w → w ≠ y → w ≠ z → μstar.val w = ν.val w := by
    intro w hmv hwy hwz
    have hwx : w ≠ x r := fun h ↦ hmv (h ▸ (Finset.mem_filter.mp (hxS' r)).2)
    have h1 : ν2.val w = ν.val w := by
      rw [addPairVCS_of_ne _ _ _ _ _ hwx hwz]; exact hν1_oth w hmv hwy hwz
    rw [unionDisjoint_apply_of_moved hdisj_μy (h1 ▸ hmv), h1]
  have hμstar_I' : ∀ w ∈ I', μstar.val w = μy.val w := fun w hw ↦ by
    have hwI := (Finset.mem_filter.mp hw).2.1
    have hwfix := (Finset.mem_filter.mp hw).2.2
    have h1 : w ≠ x r := fun h ↦ hwI (h ▸ (Finset.mem_filter.mp (hxS' r)).1)
    have h2 : w ≠ z := fun h ↦ hzmv (h ▸ hwfix)
    exact unionDisjoint_apply_of_fixed hdisj_μy (by
      rw [addPairVCS_of_ne ν1 (x r) z hν1_xr hν1_z h1 h2]
      exact hν1_I' w hw)
  -- Predecessors of `μy y` all lie in `(S.erase y) ∪ MI`, size `2 * k`.
  let BetterY := (G.neighborFinset y).filter fun w ↦ p.rank y w < p.rank y (μy.val y)
  have hBY_sub : BetterY ⊆ (S.erase y) ∪ MI := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hw.1
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hyw).symm, hwS⟩)
    · by_cases hwmv : ν.val w = w
      · have hwI' : w ∈ I' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hwmv⟩
        have hmem := (hμy_pref y (Finset.mem_singleton_self y) w hwI' hyw hw.2).1
        simp at hmem
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hwmv⟩)
  have hSM_card : ((S.erase y) ∪ MI).card = 2 * k := by
    have hdisj : Disjoint (S.erase y) MI := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      (Finset.mem_filter.mp hw2).2.1 (Finset.mem_of_mem_erase hw1)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hyS, hS_card, hMI_card]
    omega
  have hμy_rank_eq : p.rank y (μy.val y) = BetterY.card + 1 :=
    rank_eq_card_better_add_one_vcs p hμy_acc y
  have hμy_rank_le : p.rank y (μy.val y) ≤ 2 * k + 1 := by
    have := Finset.card_le_card hBY_sub; omega
  -- Extract a blocking pair of `μstar`; it MUST be `{x r, y}`!
  have hblk_star : ∃ u v, IsKBlockingPair G p.rank k μstar u v := by
    by_contra hnone; push_neg at hnone; exact hno μstar ⟨hμstar_acc, hnone⟩
  obtain ⟨u, v, hblk_uv⟩ := hblk_star
  have hblk_symm : ∀ a b, IsKBlockingPair G p.rank k μstar a b → IsKBlockingPair G p.rank k μstar b a :=
    fun a b ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, fun h ↦ h2 (by rw [← h, μstar.2]), h4, h3⟩
  have hnot_low : ∀ a b, IsKBlockingPair G p.rank k μstar a b →
      a ≠ z ∧ a ≠ x (r + 1) ∧ (ν.val a ≠ a → a = y ∨ a = z) := by
    intro a b ⟨hab, _, hra, _⟩
    have hpos := p.rank_pos a b hab
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; rw [hμstar_z] at hra; omega
    · rintro rfl; rw [hμstar_x1] at hra; have := hx_r1 (r + 1); rw [fin3_add1_add1_vcs] at this; omega
    · intro hmv
      by_contra hnot; push_neg at hnot
      rw [hμstar_oth a hmv hnot.1 hnot.2] at hra
      have := hν_good a hmv; omega
  have hno_x2 : ∀ a b, IsKBlockingPair G p.rank k μstar a b → a ≠ x (r + 2) := by
    rintro a b ⟨hab, _, hra, hrb⟩ rfl
    rw [hμstar_x2] at hra
    have hr2 : p.rank (x (r + 2)) (x (r + 1)) = k + 1 := by
      have := hx_r2 (r + 2); rwa [fin3_add2_add2_vcs] at this
    have hbr1 : p.rank (x (r + 2)) b = 1 := by have := p.rank_pos _ _ hab; omega
    have hbxr : b = x r := by
      have hr1' : p.rank (x (r + 2)) (x r) = 1 := by
        have := hx_r1 (r + 2); rwa [fin3_add2_add1_vcs] at this
      have hadj' : G.Adj (x (r + 2)) (x r) := by
        have := hx_adj (r + 2); rwa [fin3_add2_add1_vcs] at this
      exact p.rank_inj (x (r + 2)) b (x r) hab hadj' (by omega)
    subst hbxr
    rw [hμstar_xr] at hrb
    have := hx_r2 r; omega
  have hno_I' : ∀ a b, IsKBlockingPair G p.rank k μstar a b → a ∉ I' := by
    intro a b hblk haI'
    have ⟨hab, _, hra, hrb⟩ := hblk
    have haI : a ∉ S := (Finset.mem_filter.mp haI').2.1
    have hafix : ν.val a = a := (Finset.mem_filter.mp haI').2.2
    have hbS : b ∈ S := by by_contra hbI; exact hI_indep a haI b hbI hab
    have ⟨hbz, hbx1, hbmv⟩ := hnot_low b a (hblk_symm a b hblk)
    have hbx2 := hno_x2 b a (hblk_symm a b hblk)
    by_cases hbfix : ν.val b = b
    · have hbxr : b = x r := by
        rcases hmem_X b (Finset.mem_filter.mpr ⟨hbS, hbfix⟩) with h | h | h
        · exact h
        · exact absurd h hbx1
        · exact absurd h hbx2
      subst hbxr
      rw [hμstar_xr] at hrb
      have hba_le : p.rank (x r) a ≤ k := by omega
      have hab_gt : k < p.rank a (x r) := by
        by_contra hle; push_neg at hle
        exact hν_max (x r) a hab.symm (Finset.mem_filter.mp (hxS' r)).2 hafix ⟨hba_le, hle⟩
      have ha_le := hrank_I_le a haI (μstar.val a) (hμstar_acc a)
      omega
    · have hby : b = y := (hbmv hbfix).resolve_right hbz
      rw [hby, hμstar_y] at hrb
      rw [hby, hμstar_I' a haI'] at hra
      have hle := (hμy_pref y (Finset.mem_singleton_self y) a haI' (hby ▸ hab).symm (by omega)).2
      omega
  have hmem_xry : ∀ a b, IsKBlockingPair G p.rank k μstar a b → a = x r ∨ a = y := by
    intro a b hblk
    have ⟨haz, hax1, hamv⟩ := hnot_low a b hblk
    have hax2 := hno_x2 a b hblk
    have haI' := hno_I' a b hblk
    by_cases haS : a ∈ S
    · by_cases hafix : ν.val a = a
      · rcases hmem_X a (Finset.mem_filter.mpr ⟨haS, hafix⟩) with h | h | h
        · exact Or.inl h
        · exact absurd h hax1
        · exact absurd h hax2
      · exact Or.inr ((hamv hafix).resolve_right haz)
    · by_cases hafix : ν.val a = a
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS, hafix⟩) haI'
      · exact absurd ((hamv hafix).resolve_right haz) (fun h ↦ haS (h ▸ hyS))
  have hxr_y_le : p.rank (x r) y ≤ k := by
    have hne : u ≠ v := G.ne_of_adj hblk_uv.1
    rcases hmem_xry u v hblk_uv with hu | hu
    · rcases hmem_xry v u (hblk_symm _ _ hblk_uv) with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · have := hblk_uv.2.2.1; rw [hu, hv, hμstar_xr] at this; omega
    · rcases hmem_xry v u (hblk_symm _ _ hblk_uv) with hv | hv
      · have := hblk_uv.2.2.2; rw [hu, hv, hμstar_xr] at this; omega
      · exact absurd (hu.trans hv.symm) hne
  have hy_xr_le : p.rank y (x r) + k ≤ p.rank y (μy.val y) := by
    have hne : u ≠ v := G.ne_of_adj hblk_uv.1
    rcases hmem_xry u v hblk_uv with hu | hu
    · rcases hmem_xry v u (hblk_symm _ _ hblk_uv) with hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · have := hblk_uv.2.2.2; rw [hu, hv, hμstar_y] at this; exact this
    · rcases hmem_xry v u (hblk_symm _ _ hblk_uv) with hv | hv
      · have := hblk_uv.2.2.1; rw [hu, hv, hμstar_y] at this; exact this
      · exact absurd (hu.trans hv.symm) hne
  -- Stage 2: build `μdstar = ν1 ∪ {(x r, y)}` (leaving `z` unmatched!).
  let μdstar := addPairVCS ν1 (x r) y hν1_xr hν1_y
  have hμdstar_acc : IsAcceptable G μdstar :=
    isAcceptable_addPairVCS ν1 hν1_acc (x r) y hxr_y.1 hν1_xr hν1_y
  have hμd_xr : μdstar.val (x r) = y := addPairVCS_left ν1 (x r) y hν1_xr hν1_y
  have hμd_y : μdstar.val y = x r := addPairVCS_right ν1 (x r) y hν1_xr hν1_y
  have hμd_x1 : μdstar.val (x (r + 1)) = x (r + 2) := by
    rw [addPairVCS_of_ne _ _ _ _ _ (fun h ↦ (fin3_ne_add1_vcs r).symm (hx_inj h)) (hx_ne_y _),
        addPairVCS_left]
  have hμd_x2 : μdstar.val (x (r + 2)) = x (r + 1) := by
    rw [addPairVCS_of_ne _ _ _ _ _ (fun h ↦ (fin3_ne_add2_vcs r).symm (hx_inj h)) (hx_ne_y _),
        addPairVCS_right]
  have hμd_oth : ∀ w, ν.val w ≠ w → w ≠ y → w ≠ z → μdstar.val w = ν.val w := by
    intro w hmv hwy hwz
    have hwx : w ≠ x r := fun h ↦ hmv (h ▸ (Finset.mem_filter.mp (hxS' r)).2)
    rw [addPairVCS_of_ne _ _ _ _ _ hwx hwy]; exact hν1_oth w hmv hwy hwz
  have hblk_d : ∃ a b, IsKBlockingPair G p.rank k μdstar a b := by
    by_contra hnone; push_neg at hnone; exact hno μdstar ⟨hμdstar_acc, hnone⟩
  obtain ⟨a, b, hblk_ab⟩ := hblk_d
  have hblk_dsymm : ∀ p₁ p₂, IsKBlockingPair G p.rank k μdstar p₁ p₂ →
      IsKBlockingPair G p.rank k μdstar p₂ p₁ :=
    fun p₁ p₂ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, fun h ↦ h2 (by rw [← h, μdstar.2]), h4, h3⟩
  have hnot_low_d : ∀ u₁ u₂, IsKBlockingPair G p.rank k μdstar u₁ u₂ →
      u₁ ≠ x r ∧ u₁ ≠ x (r + 1) ∧ u₁ ≠ x (r + 2) ∧ (ν.val u₁ ≠ u₁ → u₁ = y ∨ u₁ = z) := by
    intro u₁ u₂ ⟨h12, _, hr1, hr2_o⟩
    have hpos := p.rank_pos u₁ u₂ h12
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; rw [hμd_xr] at hr1; omega
    · rintro rfl; rw [hμd_x1] at hr1; have := hx_r1 (r + 1); rw [fin3_add1_add1_vcs] at this; omega
    · rintro rfl; rw [hμd_x2] at hr1
      have hr2 : p.rank (x (r + 2)) (x (r + 1)) = k + 1 := by
        have := hx_r2 (r + 2); rwa [fin3_add2_add2_vcs] at this
      have hu2_xr : u₂ = x r := by
        have hr1' : p.rank (x (r + 2)) (x r) = 1 := by
          have := hx_r1 (r + 2); rwa [fin3_add2_add1_vcs] at this
        have hadj' : G.Adj (x (r + 2)) (x r) := by
          have := hx_adj (r + 2); rwa [fin3_add2_add1_vcs] at this
        exact p.rank_inj (x (r + 2)) u₂ (x r) h12 hadj' (by omega)
      subst hu2_xr
      rw [hμd_xr] at hr2_o
      have := p.rank_pos (x r) (x (r + 2)) h12.symm
      omega
    · intro hmv
      by_contra hnot; push_neg at hnot
      rw [hμd_oth u₁ hmv hnot.1 hnot.2] at hr1
      have := hν_good u₁ hmv; omega
  -- In `μdstar`, EVERY vertex of `S \ {y}` is ruled out!
  have hS_only_y : ∀ u₁ u₂, IsKBlockingPair G p.rank k μdstar u₁ u₂ → u₁ ∈ S → u₁ = y := by
    intro u₁ u₂ hblk huS
    have ⟨hxr, hx1, hx2, hmv⟩ := hnot_low_d u₁ u₂ hblk
    by_cases hfix : ν.val u₁ = u₁
    · rcases hmem_X u₁ (Finset.mem_filter.mpr ⟨huS, hfix⟩) with h | h | h
      · exact absurd h hxr
      · exact absurd h hx1
      · exact absurd h hx2
    · exact (hmv hfix).resolve_right (fun h ↦ hzI (h ▸ huS))
  -- Since `I` is independent, one of `a, b` is in `S` (hence `= y`) and the other is `∉ S`.
  have hpair_yz : ∃ w, w ∉ S ∧ G.Adj y w ∧ p.rank y w + k ≤ p.rank y (x r) ∧
      (ν.val w ≠ w → w = z) := by
    by_cases haS : a ∈ S
    · have hay : a = y := hS_only_y a b hblk_ab haS
      have hbI : b ∉ S := fun hbS ↦ G.ne_of_adj hblk_ab.1 (hay.trans (hS_only_y b a (hblk_dsymm _ _ hblk_ab) hbS).symm)
      rcases hay with rfl
      have hra := hblk_ab.2.2.1; rw [hμd_y] at hra
      exact ⟨b, hbI, hblk_ab.1, hra, fun hmv ↦ (hnot_low_d b a (hblk_dsymm _ _ hblk_ab)).2.2.2 hmv |>.resolve_left (fun h ↦ hbI (h ▸ hyS))⟩
    · have hbS : b ∈ S := by by_contra hbI; exact hI_indep a haS b hbI hblk_ab.1
      have hby : b = y := hS_only_y b a (hblk_dsymm _ _ hblk_ab) hbS
      rcases hby with rfl
      have hrb := hblk_ab.2.2.2; rw [hμd_y] at hrb
      exact ⟨a, haS, hblk_ab.1.symm, hrb, fun hmv ↦ (hnot_low_d a b hblk_ab).2.2.2 hmv |>.resolve_left (fun h ↦ haS (h ▸ hyS))⟩
  obtain ⟨w, hwI, hyw, hyw_le, hw_mv⟩ := hpair_yz
  have hyw_pos : 1 ≤ p.rank y w := p.rank_pos y w hyw
  have hy_xr_eq : p.rank y (x r) = k + 1 := by omega
  have hμy_rank_eq2 : p.rank y (μy.val y) = 2 * k + 1 := by omega
  have hBY_eq : BetterY = (S.erase y) ∪ MI := Finset.eq_of_subset_of_card_le hBY_sub (by omega)
  have hall_y : ∀ t, t ∈ (S.erase y) ∪ MI → G.Adj y t ∧ p.rank y t ≤ 2 * k := by
    intro t ht
    rw [← hBY_eq] at ht
    have ⟨hN, hlt⟩ := Finset.mem_filter.mp ht
    exact ⟨(SimpleGraph.mem_neighborFinset G y t).mp hN, by omega⟩
  have hyw_eq1 : p.rank y w = 1 := by omega
  have hw_in_BY : w ∈ BetterY :=
    Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G y w).mpr hyw, by omega⟩
  rw [hBY_eq] at hw_in_BY
  have hw_MI : w ∈ MI := by
    rcases Finset.mem_union.mp hw_in_BY with hS | hMI
    · exact absurd (Finset.mem_of_mem_erase hS) hwI
    · exact hMI
  have hw_eq_z : w = z := hw_mv (Finset.mem_filter.mp hw_MI).2.2
  subst hw_eq_z
  exact ⟨hxr_y_le, hy_xr_eq, hyw_eq1, hall_y⟩

/-- Subcase C2b: `H` is a triangle `{x 0, x 1, x 2}` and `S' = {x 0, x 1, x 2}` (`Y = ∅`),
so `|MI| = |MS| = k - 1` and `W = S ∪ MI` has exact order `2 * k + 1`. -/
private lemma vcs_subcase_C2b [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 3 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card = k + 2)
    (ν : Matching α) (hν_acc : IsAcceptable G ν)
    (hν_good : ∀ v, ν.val v ≠ v → p.rank v (ν.val v) ≤ k)
    (hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hν_noSS : ∀ u ∈ S, ν.val u ≠ u → ν.val u ∉ S)
    (x : Fin 3 → α) (hxS' : ∀ r, x r ∈ S.filter fun v ↦ ν.val v = v)
    (hx_adj : ∀ r, G.Adj (x r) (x (r + 1)))
    (hx_r1 : ∀ r, p.rank (x r) (x (r + 1)) = 1)
    (hx_r2 : ∀ r, p.rank (x r) (x (r + 2)) = k + 1)
    (hx_topS : ∀ r, ∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k)
    (hx_topMI : ∀ r, ∀ z, z ∉ S → ν.val z ≠ z → G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k)
    (hY_empty : (S.filter fun v ↦ ν.val v = v) = {x 0, x 1, x 2}) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  classical
  by_contra hno
  push_neg at hno
  set S' : Finset α := S.filter fun v ↦ ν.val v = v
  set MS : Finset α := S.filter fun v ↦ ν.val v ≠ v
  set MI : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v
  set W : Finset α := S ∪ MI
  have hx_inj : Function.Injective x := by
    intro a b hab
    rcases fin3_cases_vcs a b with rfl | rfl | rfl
    · rfl
    · exact absurd hab (G.ne_of_adj (hx_adj a))
    · have h2 := (hx_adj (a + 2)).symm; rw [fin3_add2_add1_vcs] at h2
      exact absurd hab (G.ne_of_adj h2)
  have hS'_card : S'.card = 3 := by
    rw [hY_empty]
    have h01 : x 0 ≠ x 1 := fun h ↦ absurd (hx_inj h) (by decide)
    have h02 : x 0 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    have h12 : x 1 ≠ x 2 := fun h ↦ absurd (hx_inj h) (by decide)
    simp [h01, h02, h12]
  have hS_split : S'.card + MS.card = S.card := by
    simpa only [S', MS, ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v ↦ ν.val v = v)
  have hMI_eq_MS : MI.card = MS.card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hadj : G.Adj v (ν.val v) := (hν_acc v).resolve_left hv.2.2
      have hνS : ν.val v ∈ S := by by_contra h; exact hI_indep v hv.2.1 (ν.val v) h hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hνS, by rw [ν.2]; exact hv.2.2.symm⟩)
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_noSS v hv.1 hv.2, by rw [ν.2]; exact hv.2.symm⟩)
  have hMI_card : MI.card = k - 1 := by omega
  have hSMI_disj : Disjoint S MI := by
    rw [Finset.disjoint_left]; intro v hvS hvMI; exact (Finset.mem_filter.mp hvMI).2.1 hvS
  have hW_card : W.card = 2 * k + 1 := by
    rw [Finset.card_union_of_disjoint hSMI_disj]; omega
  -- Every `v ∈ S` has ALL `2 * k` vertices of `W.erase v` as neighbors at ranks `≤ 2 * k`.
  have hS_topW : ∀ v ∈ S, ∀ w ∈ W.erase v, G.Adj v w ∧ p.rank v w ≤ 2 * k := by
    intro v hvS w hw
    have hw_ne : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwW : w ∈ W := Finset.mem_of_mem_erase hw
    by_cases hfix : ν.val v = v
    · have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hvS, hfix⟩
      rw [hY_empty] at hvS'
      have hvx : ∃ r : Fin 3, v = x r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvS'
        rcases hvS' with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨r, rfl⟩ := hvx
      rcases Finset.mem_union.mp hwW with hwS | hwMI
      · exact hx_topS r w (Finset.mem_erase.mpr ⟨hw_ne, hwS⟩)
      · exact hx_topMI r w (Finset.mem_filter.mp hwMI).2.1 (Finset.mem_filter.mp hwMI).2.2
    · have hvMS : v ∈ MS := Finset.mem_filter.mpr ⟨hvS, hfix⟩
      set z := ν.val v
      have hzI : z ∉ S := hν_noSS v hvS hfix
      have hzmv : ν.val z ≠ z := by show ν.val (ν.val v) ≠ ν.val v; rw [ν.2]; exact Ne.symm hfix
      have hzx_adj : ∀ r : Fin 3, G.Adj z (x r) := fun r ↦ (hx_topMI r z hzI hzmv).1.symm
      have hdeg_z : G.degree z ≤ k + 2 := hS_card ▸ deg_le_of_not_mem_cover S hI_indep hzI
      -- Pigeonhole on the 3 distinct ranks `p.rank z (x 0), p.rank z (x 1), p.rank z (x 2) ≤ k + 2`.
      have hzr_ex : ∃ r : Fin 3, p.rank z (x r) ≤ k := by
        by_contra hall; push_neg at hall
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
        have h0u := le_trans (p.rank_le z (x 0) (hzx_adj 0)) hdeg_z
        have h1u := le_trans (p.rank_le z (x 1) (hzx_adj 1)) hdeg_z
        have h2u := le_trans (p.rank_le z (x 2) (hzx_adj 2)) hdeg_z
        have hne01 : p.rank z (x 0) ≠ p.rank z (x 1) := fun h ↦
          absurd (hx_inj (p.rank_inj z (x 0) (x 1) (hzx_adj 0) (hzx_adj 1) h)) (by decide)
        have hne02 : p.rank z (x 0) ≠ p.rank z (x 2) := fun h ↦
          absurd (hx_inj (p.rank_inj z (x 0) (x 2) (hzx_adj 0) (hzx_adj 2) h)) (by decide)
        have hne12 : p.rank z (x 1) ≠ p.rank z (x 2) := fun h ↦
          absurd (hx_inj (p.rank_inj z (x 1) (x 2) (hzx_adj 1) (hzx_adj 2) h)) (by decide)
        omega
      obtain ⟨r, hzr⟩ := hzr_ex
      have hkey := (c2b_extract_key p hk S hI_indep hS_card ν hν_acc hν_good hν_max hν_noSS
        x hxS' hx_adj hx_r1 hx_r2 hx_topS hx_topMI hY_empty hno hvMS hzr).2.2.2
      apply hkey w
      rcases Finset.mem_union.mp hwW with hwS | hwMI
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw_ne, hwS⟩)
      · exact Finset.mem_union_right _ hwMI
  -- Build the induced graph `GW` on `W` (order `2 * k + 1`) and its exact inherited profile `pW`.
  let GW : SimpleGraph {u : α // u ∈ W} :=
    { Adj := fun u w ↦ G.Adj u.1 w.1
      symm := fun _ _ h ↦ h.symm
      loopless := fun u h ↦ G.loopless u.1 h }
  have hdeg_W_S : ∀ u : {u : α // u ∈ W}, u.1 ∈ S → GW.degree u = 2 * k := by
    intro u huS
    have hnb : GW.neighborFinset u = Finset.univ.erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · exact fun h ↦ (GW.ne_of_adj h).symm
      · intro hne
        exact (hS_topW u.1 huS w.1 (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h), w.2⟩)).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_coe, hW_card]
    omega
  have hdeg_W_MI : ∀ u : {u : α // u ∈ W}, u.1 ∉ S → GW.degree u = G.degree u.1 := by
    intro u huI
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · refine Finset.card_le_card_of_injOn
        (fun w ↦ if h : w ∈ W then (⟨w, h⟩ : {u : α // u ∈ W}) else u)
        (fun w hw ↦ ?_) (fun a ha b hb hab ↦ ?_)
      · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
        have hwS : w ∈ S := by by_contra hwI; exact hI_indep u.1 huI w hwI hw
        have hwW : w ∈ W := Finset.mem_union_left _ hwS
        simp only [dif_pos hwW]; exact hw
      · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
        have haW : a ∈ W := Finset.mem_union_left _ (by by_contra h; exact hI_indep u.1 huI a h ha)
        have hbW : b ∈ W := Finset.mem_union_left _ (by by_contra h; exact hI_indep u.1 huI b h hb)
        simp only [dif_pos haW, dif_pos hbW, Subtype.mk.injEq] at hab
        exact hab
  let pW : GraphProfile GW :=
    { rank := fun u w ↦ if w = u then GW.degree u + 1 else p.rank u.1 w.1
      rank_pos := fun u w h ↦ by
        rw [if_neg (GW.ne_of_adj h).symm]; exact p.rank_pos u.1 w.1 h
      rank_le := fun u w h ↦ by
        rw [if_neg (GW.ne_of_adj h).symm]
        by_cases huS : u.1 ∈ S
        · rw [hdeg_W_S u huS]
          exact (hS_topW u.1 huS w.1 (Finset.mem_erase.mpr ⟨(G.ne_of_adj h).symm, w.2⟩)).2
        · rw [hdeg_W_MI u huS]; exact p.rank_le u.1 w.1 h
      rank_inj := fun u w₁ w₂ h₁ h₂ heq ↦ by
        rw [if_neg (GW.ne_of_adj h₁).symm, if_neg (GW.ne_of_adj h₂).symm] at heq
        exact Subtype.ext (p.rank_inj u.1 w₁.1 w₂.1 h₁ h₂ heq)
      rank_self := fun u ↦ by simp }
  -- Since `|W| = 2 * k + 1 < 2 * k + 3` and `k ≥ 3`, `card_ge_of_no_stable` yields a `k`-stable matching on `GW`.
  have hex_W : ∃ μ : Matching {u : α // u ∈ W}, IsKStable GW pW.rank k μ := by
    by_contra hnoW; push_neg at hnoW
    have hge := card_ge_of_no_stable GW pW hk hnoW
    rw [Fintype.card_coe, hW_card] at hge
    omega
  -- Choose a `k`-stable matching `μ0` of `GW` maximizing the number of matched vertices.
  let stabSet : Finset (Matching {u : α // u ∈ W}) :=
    Finset.univ.filter fun μ ↦ IsKStable GW pW.rank k μ
  have hstabSet_ne : stabSet.Nonempty := by
    obtain ⟨μ, hμ⟩ := hex_W
    exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ⟩⟩
  obtain ⟨μ0, hμ0_mem, hμ0_max⟩ :=
    Finset.exists_max_image stabSet (fun μ ↦ (Finset.univ.filter fun u ↦ μ.val u ≠ u).card) hstabSet_ne
  have hμ0_stab : IsKStable GW pW.rank k μ0 := (Finset.mem_filter.mp hμ0_mem).2
  -- No two unmatched vertices of `μ0` are adjacent in `GW`.
  have hμ0_indep : ∀ u w : {u : α // u ∈ W}, μ0.val u = u → μ0.val w = w → ¬ GW.Adj u w := by
    intro u w hu hw hadj
    let μ' := addPairVCS μ0 u w hu hw
    have hμ'_acc : IsAcceptable GW μ' := isAcceptable_addPairVCS μ0 hμ0_stab.1 u w hadj hu hw
    have hμ'_le : ∀ z, pW.rank z (μ'.val z) ≤ pW.rank z (μ0.val z) := by
      intro z
      by_cases hzu : z = u
      · subst hzu; rw [addPairVCS_left, hu, pW.rank_self]
        exact le_of_lt (lt_of_le_of_lt (pW.rank_le z w hadj) (Nat.lt_succ_self _))
      · by_cases hzw : z = w
        · subst hzw; rw [addPairVCS_right, hw, pW.rank_self]
          exact le_of_lt (lt_of_le_of_lt (pW.rank_le z u hadj.symm) (Nat.lt_succ_self _))
        · rw [addPairVCS_of_ne _ _ _ _ _ hzu hzw]
    have hμ'_stab : IsKStable GW pW.rank k μ' := by
      refine ⟨hμ'_acc, fun a b ⟨hab, hnm, ha, hb⟩ ↦ ?_⟩
      have ha0 : pW.rank a b + k ≤ pW.rank a (μ0.val a) := le_trans ha (hμ'_le a)
      have hb0 : pW.rank b a + k ≤ pW.rank b (μ0.val b) := le_trans hb (hμ'_le b)
      have hnm0 : μ0.val a ≠ b := by
        intro hEq
        have hpos := pW.rank_pos a b hab
        rw [hEq] at ha0; omega
      exact hμ0_stab.2 a b ⟨hab, hnm0, ha0, hb0⟩
    have hcard_le := hμ0_max μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ'_stab⟩)
    have hsub : (Finset.univ.filter fun z ↦ μ0.val z ≠ z) ⊂
        (Finset.univ.filter fun z ↦ μ'.val z ≠ z) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun h ↦ (Finset.mem_filter.mp h).2 hu⟩
        rw [addPairVCS_left]; exact (GW.ne_of_adj hadj).symm
      · intro z hz
        have hmv := (Finset.mem_filter.mp hz).2
        have hzu : z ≠ u := fun h ↦ hmv (h ▸ hu)
        have hzw : z ≠ w := fun h ↦ hmv (h ▸ hw)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [addPairVCS_of_ne _ _ _ _ _ hzu hzw]; exact hmv
    exact absurd (Finset.card_lt_card hsub) (not_lt_of_ge hcard_le)
  -- Lift `μ0` to a matching `μLift` on all of `α` (fixing `α \ W`).
  let fLift : α → α := fun u ↦ if h : u ∈ W then (μ0.val ⟨u, h⟩).1 else u
  have hfLift_inv : ∀ u, fLift (fLift u) = u := by
    intro u
    by_cases hu : u ∈ W
    · simp only [fLift, dif_pos hu]; rw [dif_pos (μ0.val ⟨u, hu⟩).2, Subtype.coe_eta, μ0.2]
    · simp only [fLift, dif_neg hu]
  let μLift : Matching α :=
    ⟨{ toFun := fLift, invFun := fLift, left_inv := hfLift_inv, right_inv := hfLift_inv }, hfLift_inv⟩
  have hμLift_W : ∀ u : {u : α // u ∈ W}, μLift.val u.1 = (μ0.val u).1 := fun u ↦ by
    change fLift u.1 = (μ0.val u).1; simp [fLift, u.2]
  have hμLift_out : ∀ u, u ∉ W → μLift.val u = u := fun u hu ↦ by
    change fLift u = u; simp [fLift, hu]
  have hμLift_acc : IsAcceptable G μLift := by
    intro u
    by_cases hu : u ∈ W
    · rw [show μLift.val u = (μ0.val ⟨u, hu⟩).1 from hμLift_W ⟨u, hu⟩]
      rcases hμ0_stab.1 ⟨u, hu⟩ with hfix | hadj
      · left; exact congrArg Subtype.val hfix
      · right; exact hadj
    · left; exact hμLift_out u hu
  -- Helper: any `u ∈ S` has `p.rank u w ≥ 2 * k + 1` for every `w ∉ W` with `G.Adj u w`.
  have hS_out_gt : ∀ u ∈ S, ∀ w, w ∉ W → G.Adj u w → 2 * k + 1 ≤ p.rank u w := by
    intro u huS w hwW hadj
    by_contra hlt; push_neg at hlt
    -- `W.erase u` injects into `Finset.Icc 1 (2 * k)` via `p.rank u`, with cardinality `2 * k`,
    -- so its image equals `Icc 1 (2 * k)`; thus `p.rank u w` collides with some `t ∈ W.erase u`!
    have himg : (W.erase u).image (p.rank u) = Finset.Icc 1 (2 * k) := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        have ht' := hS_topW u huS t ht
        exact Finset.mem_Icc.mpr ⟨p.rank_pos u t ht'.1, ht'.2⟩
      · have hinj : Set.InjOn (p.rank u) (W.erase u : Set α) := fun a ha b hb heq ↦
          p.rank_inj u a b (hS_topW u huS a ha).1 (hS_topW u huS b hb).1 heq
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_union_left _ huS),
          hW_card, Nat.card_Icc]
    have hw_mem : p.rank u w ∈ (W.erase u).image (p.rank u) := by
      rw [himg]; exact Finset.mem_Icc.mpr ⟨p.rank_pos u w hadj, by omega⟩
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hw_mem
    have htw : t = w := p.rank_inj u t w (hS_topW u huS t ht).1 hadj hteq
    exact hwW (htw ▸ Finset.mem_of_mem_erase ht)
  -- Helper: if `μ` agrees with `μLift` on all of `W` except possibly matching one unmatched `v ∈ S`
  -- to some `w ∉ W` with `p.rank v w = 2 * k + 1`, then `μ` is `k`-stable in `G`!
  have hfinish : ∀ μ : Matching α, IsAcceptable G μ →
      (∀ u : {u : α // u ∈ W}, p.rank u.1 (μ.val u.1) = pW.rank u (μ0.val u)) →
      (∀ u ∈ S, ∀ w, w ∉ W → G.Adj u w → p.rank u (μ.val u) ≤ p.rank u w) →
      IsKStable G p.rank k μ := by
    intro μ hμ_acc hrankW hSout
    refine ⟨hμ_acc, fun a b ⟨hab, hnm, ha, hb⟩ ↦ ?_⟩
    by_cases haW : a ∈ W
    · by_cases hbW : b ∈ W
      · -- Both `a, b ∈ W`: reduces directly to `hμ0_stab` on `GW`!
        let ua : {u : α // u ∈ W} := ⟨a, haW⟩
        let ub : {u : α // u ∈ W} := ⟨b, hbW⟩
        have hne : ua ≠ ub := fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h)
        have ha' : pW.rank ua ub + k ≤ pW.rank ua (μ0.val ua) := by
          rw [← hrankW ua]; simp only [pW, if_neg hne.symm]; exact ha
        have hb' : pW.rank ub ua + k ≤ pW.rank ub (μ0.val ub) := by
          rw [← hrankW ub]; simp only [pW, if_neg hne]; exact hb
        have hnm0 : μ0.val ua ≠ ub := by
          intro hEq
          have hpos := pW.rank_pos ua ub hab
          rw [hEq] at ha'; omega
        exact hμ0_stab.2 ua ub ⟨hab, hnm0, ha', hb'⟩
      · -- `a ∈ W`, `b ∉ W`: since `I` is independent, `a ∈ S`, contradicting `hSout`.
        have haS : a ∈ S := by
          by_contra haI
          exact hI_indep a haI b (fun hbS ↦ hbW (Finset.mem_union_left _ hbS)) hab
        have := hSout a haS b hbW hab
        omega
    · -- `a ∉ W`: since `I` is independent, `b ∈ S ⊆ W`, contradicting `hSout`.
      have hbS : b ∈ S := by
        by_contra hbI
        exact hI_indep a (fun haS ↦ haW (Finset.mem_union_left _ haS)) b hbI hab
      have := hSout b hbS a haW hab.symm
      omega
  -- Split on whether any `v ∈ S` is unmatched in `μ0`.
  by_cases hex_unm : ∃ v : {u : α // u ∈ W}, v.1 ∈ S ∧ μ0.val v = v
  · obtain ⟨v, hvS, hvfix⟩ := hex_unm
    -- `v` is the UNIQUE vertex of `S` unmatched in `μ0`!
    have hv_uniq : ∀ u : {u : α // u ∈ W}, u.1 ∈ S → μ0.val u = u → u = v := by
      intro u huS hufix
      by_contra hne
      have hadj : GW.Adj u v :=
        (hS_topW u.1 huS v.1 (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h.symm), v.2⟩)).1
      exact hμ0_indep u v hufix hvfix hadj
    -- Check whether `G.degree v.1 = 2 * k` or `2 * k < G.degree v.1`.
    have hdeg_v_ge : 2 * k ≤ G.degree v.1 := by
      rw [← hdeg_W_S v hvS, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ by rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw)
        (fun _ _ _ _ h ↦ Subtype.ext h)
    by_cases hdeg_gt : 2 * k < G.degree v.1
    · -- `v.1` has a neighbor `wBest` at exact rank `2 * k + 1`; it must lie outside `W`!
      obtain ⟨wBest, hvw_adj, hvw_rk⟩ := p.exists_rank_eq v.1 (by omega) (by omega : 2 * k + 1 ≤ G.degree v.1)
      have hwBest_out : wBest ∉ W := by
        intro hwW
        have hw_ne : wBest ≠ v.1 := (G.ne_of_adj hvw_adj).symm
        have := (hS_topW v.1 hvS wBest (Finset.mem_erase.mpr ⟨hw_ne, hwW⟩)).2
        omega
      have hv_lift : μLift.val v.1 = v.1 := by rw [hμLift_W v, hvfix]
      have hw_lift : μLift.val wBest = wBest := hμLift_out wBest hwBest_out
      let μ := addPairVCS μLift v.1 wBest hv_lift hw_lift
      have hμ_acc : IsAcceptable G μ :=
        isAcceptable_addPairVCS μLift hμLift_acc v.1 wBest hvw_adj hv_lift hw_lift
      refine hno μ (hfinish μ hμ_acc ?_ ?_)
      · intro u
        by_cases huv : u = v
        · subst huv
          rw [addPairVCS_left, hvw_rk, hvfix, pW.rank_self, hdeg_W_S u hvS]
        · have hne1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
          have hne2 : u.1 ≠ wBest := fun h ↦ hwBest_out (h ▸ u.2)
          rw [addPairVCS_of_ne _ _ _ _ _ hne1 hne2, hμLift_W u]
          by_cases hfix : μ0.val u = u
          · rw [hfix, pW.rank_self]
            have huI : u.1 ∉ S := fun huS ↦ huv (hv_uniq u huS hfix)
            rw [p.rank_self, hdeg_W_MI u huI]
          · simp only [pW, if_neg hfix]
      · intro u huS w hwW hadj
        have hge := hS_out_gt u huS w hwW hadj
        by_cases huv : u = v.1
        · subst huv; rw [addPairVCS_left, hvw_rk]; exact hge
        · have huW : u ∈ W := Finset.mem_union_left _ huS
          have hne2 : u ≠ wBest := fun h ↦ hwBest_out (h ▸ huW)
          rw [addPairVCS_of_ne _ _ _ _ _ huv hne2, hμLift_W ⟨u, huW⟩]
          have hmv : μ0.val ⟨u, huW⟩ ≠ ⟨u, huW⟩ := fun h ↦ huv (congrArg Subtype.val (hv_uniq ⟨u, huW⟩ huS h))
          have hadj0 : GW.Adj ⟨u, huW⟩ (μ0.val ⟨u, huW⟩) := (hμ0_stab.1 ⟨u, huW⟩).resolve_left hmv
          have hle2k : p.rank u (μ0.val ⟨u, huW⟩).1 ≤ 2 * k :=
            (hS_topW u huS (μ0.val ⟨u, huW⟩).1
              (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj0).symm, (μ0.val ⟨u, huW⟩).2⟩)).2
          omega
    · -- `G.degree v.1 = 2 * k`: `v.1` has NO neighbors outside `W`, so `μLift` itself is `k`-stable!
      have hdeg_eq : G.degree v.1 = 2 * k := by omega
      refine hno μLift (hfinish μLift hμLift_acc ?_ ?_)
      · intro u
        rw [hμLift_W u]
        by_cases hfix : μ0.val u = u
        · rw [hfix, pW.rank_self, p.rank_self]
          by_cases huS : u.1 ∈ S
          · have huv : u = v := hv_uniq u huS hfix
            subst huv; rw [hdeg_eq, hdeg_W_S u hvS]
          · rw [hdeg_W_MI u huS]
        · simp only [pW, if_neg hfix]
      · intro u huS w hwW hadj
        have hge := hS_out_gt u huS w hwW hadj
        have huW : u ∈ W := Finset.mem_union_left _ huS
        by_cases huv : u = v.1
        · subst huv
          have hle := p.rank_le v.1 w hadj
          omega
        · rw [hμLift_W ⟨u, huW⟩]
          have hmv : μ0.val ⟨u, huW⟩ ≠ ⟨u, huW⟩ := fun h ↦ huv (congrArg Subtype.val (hv_uniq ⟨u, huW⟩ huS h))
          have hadj0 : GW.Adj ⟨u, huW⟩ (μ0.val ⟨u, huW⟩) := (hμ0_stab.1 ⟨u, huW⟩).resolve_left hmv
          have hle2k : p.rank u (μ0.val ⟨u, huW⟩).1 ≤ 2 * k :=
            (hS_topW u huS (μ0.val ⟨u, huW⟩).1
              (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj0).symm, (μ0.val ⟨u, huW⟩).2⟩)).2
          omega
  · -- No `v ∈ S` is unmatched in `μ0`: `μLift` itself is `k`-stable!
    push_neg at hex_unm
    refine hno μLift (hfinish μLift hμLift_acc ?_ ?_)
    · intro u
      rw [hμLift_W u]
      by_cases hfix : μ0.val u = u
      · have huI : u.1 ∉ S := fun huS ↦ hex_unm u huS hfix
        rw [hfix, pW.rank_self, p.rank_self, hdeg_W_MI u huI]
      · simp only [pW, if_neg hfix]
    · intro u huS w hwW hadj
      have hge := hS_out_gt u huS w hwW hadj
      have huW : u ∈ W := Finset.mem_union_left _ huS
      rw [hμLift_W ⟨u, huW⟩]
      have hmv : μ0.val ⟨u, huW⟩ ≠ ⟨u, huW⟩ := hex_unm ⟨u, huW⟩ huS
      have hadj0 : GW.Adj ⟨u, huW⟩ (μ0.val ⟨u, huW⟩) := (hμ0_stab.1 ⟨u, huW⟩).resolve_left hmv
      have hle2k : p.rank u (μ0.val ⟨u, huW⟩).1 ≤ 2 * k :=
        (hS_topW u huS (μ0.val ⟨u, huW⟩).1
          (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj0).symm, (μ0.val ⟨u, huW⟩).2⟩)).2
      omega

/-- Helper: when `p.rank s (μB.val s)` attains the upper bound `(S.card - 1) + MI.card + T.card`,
every `w ∈ S.erase s` and every `z ∈ MI` is adjacent to `s` at rank `< p.rank s (μB.val s)`. -/
private lemma rank_eq_bipartite_top_vcs [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α)
    (ν : Matching α) (T : Finset α) (hT_sub : T ⊆ S.filter fun x ↦ ν.val x = x)
    {μB : Matching α} (hμB_acc : IsAcceptable G μB)
    (hμB_pref : ∀ u ∈ T, ∀ v ∈ (Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x),
      G.Adj u v → p.rank u v < p.rank u (μB.val u) →
        μB.val v ∈ T.erase u ∧ p.rank v (μB.val v) ≤ p.rank v u)
    {s : α} (hsT : s ∈ T)
    (hEq : p.rank s (μB.val s) =
      (S.card - 1) + (Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x).card + T.card) :
    (∀ w ∈ S.erase s, G.Adj s w ∧ p.rank s w < p.rank s (μB.val s)) ∧
    (∀ z, z ∉ S → ν.val z ≠ z → G.Adj s z ∧ p.rank s z < p.rank s (μB.val s)) := by
  classical
  let Better := (G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μB.val s)
  have hr_eq : p.rank s (μB.val s) = Better.card + 1 :=
    rank_eq_card_better_add_one_vcs p hμB_acc s
  have hpart1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Better) (p := fun x ↦ x ∈ S)
  set BetterI := Better.filter fun x ↦ x ∉ S
  have hpart2 := Finset.filter_card_add_filter_neg_card_eq_card (s := BetterI) (p := fun x ↦ ν.val x = x)
  have hsS : s ∈ S := (Finset.mem_filter.mp (hT_sub hsT)).1
  have hBS_sub : Better.filter (fun x ↦ x ∈ S) ⊆ S.erase s := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxN := (Finset.mem_filter.mp hx.1).1
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G s x).mp hxN)).symm, hx.2⟩
  have hBS_le : (Better.filter fun x ↦ x ∈ S).card ≤ S.card - 1 := by
    have := Finset.card_le_card hBS_sub; rwa [Finset.card_erase_of_mem hsS] at this
  set MI : Finset α := Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x
  have hBM_sub : BetterI.filter (fun x ↦ ¬ ν.val x = x) ⊆ MI := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx.1).2, hx.2⟩
  have hBM_le : (BetterI.filter fun x ↦ ¬ ν.val x = x).card ≤ MI.card := Finset.card_le_card hBM_sub
  have hBF_le : (BetterI.filter fun x ↦ ν.val x = x).card ≤ T.card - 1 := by
    rw [← Finset.card_erase_of_mem hsT]
    refine Finset.card_le_card_of_injOn μB.val (fun w hw ↦ ?_) (fun a _ b _ h ↦ μB.val.injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hwBI, hwfix⟩ := hw
    rw [Finset.mem_filter] at hwBI
    obtain ⟨hwB, hwI⟩ := hwBI
    rw [Finset.mem_filter] at hwB
    have hsw : G.Adj s w := (SimpleGraph.mem_neighborFinset G s w).mp hwB.1
    have hwI' : w ∈ Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, hwfix⟩
    exact Finset.mem_coe.mpr (hμB_pref s hsT w hwI' hsw hwB.2).1
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨s, hsT⟩
  have hBS_eq : Better.filter (fun x ↦ x ∈ S) = S.erase s :=
    Finset.eq_of_subset_of_card_le hBS_sub (by rw [Finset.card_erase_of_mem hsS]; omega)
  have hBM_eq : BetterI.filter (fun x ↦ ¬ ν.val x = x) = MI :=
    Finset.eq_of_subset_of_card_le hBM_sub (by omega)
  refine ⟨fun w hw ↦ ?_, fun z hzI hzmv ↦ ?_⟩
  · rw [← hBS_eq] at hw
    have hwB := (Finset.mem_filter.mp hw).1
    exact ⟨(SimpleGraph.mem_neighborFinset G s w).mp (Finset.mem_filter.mp hwB).1,
      (Finset.mem_filter.mp hwB).2⟩
  · have hzMI : z ∈ MI := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzI, hzmv⟩
    rw [← hBM_eq] at hzMI
    have hzB := (Finset.mem_filter.mp (Finset.mem_filter.mp hzMI).1).1
    exact ⟨(SimpleGraph.mem_neighborFinset G s z).mp (Finset.mem_filter.mp hzB).1,
      (Finset.mem_filter.mp hzB).2⟩

/-- Triangle case of Theorem 44a: when the mutual-top-`2k` graph `H` on `S'` is a triangle
`{x 0, x 1, x 2}`, a `k`-stable matching always exists. -/
private lemma vcs_triangle_case [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 3 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card = k + 2)
    (ν : Matching α) (hν_acc : IsAcceptable G ν)
    (hν_good : ∀ v, ν.val v ≠ v → p.rank v (ν.val v) ≤ k)
    (hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hν_noSS : ∀ u ∈ S, ν.val u ≠ u → ν.val u ∉ S)
    (x : Fin 3 → α) (hxS' : ∀ r, x r ∈ S.filter fun v ↦ ν.val v = v)
    (hx_adj : ∀ r, G.Adj (x r) (x (r + 1)))
    (hx_top2k : ∀ r, p.rank (x r) (x (r + 1)) ≤ 2 * k ∧ p.rank (x (r + 1)) (x r) ≤ 2 * k)
    (hH_only : ∀ u ∈ S.filter fun v ↦ ν.val v = v, ∀ v ∈ S.filter fun v ↦ ν.val v = v,
      G.Adj u v → p.rank u v ≤ 2 * k → p.rank v u ≤ 2 * k → (∃ r, u = x r) ∧ (∃ r, v = x r)) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  classical
  by_contra hno
  push_neg at hno
  set S' : Finset α := S.filter fun v ↦ ν.val v = v
  set MI : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v
  set I' : Finset α := Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v = v
  have hx_inj : Function.Injective x := by
    intro a b hab
    rcases fin3_cases_vcs a b with rfl | rfl | rfl
    · rfl
    · exact absurd hab (G.ne_of_adj (hx_adj a))
    · have h2 := (hx_adj (a + 2)).symm; rw [fin3_add2_add1_vcs] at h2
      exact absurd hab (G.ne_of_adj h2)
  have hMI_eq_MS : MI.card = (S.filter fun v ↦ ν.val v ≠ v).card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      have hadj : G.Adj v (ν.val v) := (hν_acc v).resolve_left hv.2.2
      have hνS : ν.val v ∈ S := by by_contra h; exact hI_indep v hv.2.1 (ν.val v) h hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hνS, by rw [ν.2]; exact hv.2.2.symm⟩)
    · refine Finset.card_le_card_of_injOn ν.val (fun v hv ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_noSS v hv.1 hv.2, by rw [ν.2]; exact hv.2.symm⟩)
  have hS_split : S'.card + (S.filter fun v ↦ ν.val v ≠ v).card = S.card := by
    simpa only [S', ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v ↦ ν.val v = v)
  -- For each `r : Fin 3`, test matching `(x (r + 1), x (r + 2))` + GS on `T_r = S' \ {x(r+1), x(r+2)}`.
  have hstep : ∀ r : Fin 3,
      (∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k) ∧
      (∀ z, z ∉ S → ν.val z ≠ z → G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k) ∧
      ((p.rank (x r) (x (r + 1)) = k + 1 ∧ p.rank (x (r + 1)) (x r) + k ≤ p.rank (x (r + 1)) (x (r + 2))) ∨
       (p.rank (x r) (x (r + 2)) = k + 1 ∧ p.rank (x (r + 2)) (x r) + k ≤ p.rank (x (r + 2)) (x (r + 1)))) := by
    intro r
    let a := x (r + 1)
    let b := x (r + 2)
    have hab_ne : a ≠ b := fun h ↦ fin3_add1_ne_add2_vcs r (hx_inj h)
    have hxa_ne : x r ≠ a := fun h ↦ fin3_ne_add1_vcs r (hx_inj h)
    have hxb_ne : x r ≠ b := fun h ↦ fin3_ne_add2_vcs r (hx_inj h)
    have hab_adj : G.Adj a b := by
      have := hx_adj (r + 1); rwa [fin3_add1_add1_vcs] at this
    have hab_rk : p.rank a b ≤ 2 * k ∧ p.rank b a ≤ 2 * k := by
      have := hx_top2k (r + 1); rwa [fin3_add1_add1_vcs] at this
    let T : Finset α := (S'.erase a).erase b
    have hT_sub : T ⊆ S' := fun v hv ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
    have hxr_T : x r ∈ T :=
      Finset.mem_erase.mpr ⟨hxb_ne, Finset.mem_erase.mpr ⟨hxa_ne, hxS' r⟩⟩
    have hT_card : T.card + 2 = S'.card := by
      have hb_in : b ∈ S'.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hxS' (r + 2)⟩
      have h1 : T.card + 1 = (S'.erase a).card := Finset.card_erase_add_one hb_in
      have h2 : (S'.erase a).card + 1 = S'.card := Finset.card_erase_add_one (hxS' (r + 1))
      omega
    have hTI'_disj : Disjoint T I' := by
      rw [Finset.disjoint_left]; intro v hvT hvI'
      exact (Finset.mem_filter.mp hvI').2.1 (Finset.mem_filter.mp (hT_sub hvT)).1
    obtain ⟨μB, hμB_acc, hμB_sup, hμB_pref⟩ := exists_bipartite_matching_vcs p T I' hTI'_disj
    have hfa : ν.val a = a := (Finset.mem_filter.mp (hxS' (r + 1))).2
    have hfb : ν.val b = b := (Finset.mem_filter.mp (hxS' (r + 2))).2
    let νab := addPairVCS ν a b hfa hfb
    have hνab_acc : IsAcceptable G νab := isAcceptable_addPairVCS ν hν_acc a b hab_adj hfa hfb
    have hdisj : ∀ v, μB.val v ≠ v → νab.val v = v := by
      intro v hv
      rcases hμB_sup v hv with ⟨hvT, _⟩ | ⟨hvI', _⟩
      · have hne_b : v ≠ b := (Finset.mem_erase.mp hvT).1
        have hne_a : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvT)).1
        rw [addPairVCS_of_ne _ _ _ _ _ hne_a hne_b]
        exact (Finset.mem_filter.mp (hT_sub hvT)).2
      · have hvI : v ∉ S := (Finset.mem_filter.mp hvI').2.1
        have hne_a : v ≠ a := fun h ↦ hvI (h ▸ (Finset.mem_filter.mp (hxS' (r + 1))).1)
        have hne_b : v ≠ b := fun h ↦ hvI (h ▸ (Finset.mem_filter.mp (hxS' (r + 2))).1)
        rw [addPairVCS_of_ne _ _ _ _ _ hne_a hne_b]
        exact (Finset.mem_filter.mp hvI').2.2
    let μ := unionDisjoint νab μB hdisj
    have hμ_acc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hνab_acc hμB_acc
    have hμ_a : μ.val a = b := by
      have h1 : νab.val a = b := addPairVCS_left ν a b hfa hfb
      rw [unionDisjoint_apply_of_moved hdisj (by rw [h1]; exact hab_ne.symm), h1]
    have hμ_b : μ.val b = a := by
      have h1 : νab.val b = a := addPairVCS_right ν a b hfa hfb
      rw [unionDisjoint_apply_of_moved hdisj (by rw [h1]; exact hab_ne), h1]
    have hμ_oth : ∀ v, ν.val v = v → v ≠ a → v ≠ b → μ.val v = μB.val v := fun v hfv hva hvb ↦ by
      have h1 : νab.val v = v := by rw [addPairVCS_of_ne _ _ _ _ _ hva hvb, hfv]
      exact unionDisjoint_apply_of_fixed hdisj h1
    have hμ_mv : ∀ v, ν.val v ≠ v → μ.val v = ν.val v := fun v hmv ↦ by
      have hva : v ≠ a := fun h ↦ hmv (h ▸ hfa)
      have hvb : v ≠ b := fun h ↦ hmv (h ▸ hfb)
      have h1 : νab.val v = ν.val v := addPairVCS_of_ne _ _ _ _ _ hva hvb
      rw [unionDisjoint_apply_of_moved hdisj (by rw [h1]; exact hmv), h1]
    have hrank_T : ∀ v ∈ T, p.rank v (μB.val v) ≤ 2 * k + 1 := fun v hv ↦ by
      have h1 := rank_le_bipartite_vcs p S ν T hT_sub hμB_acc hμB_pref hv
      change p.rank v (μB.val v) ≤ (S.card - 1) + MI.card + T.card at h1
      omega
    have hrank_I' : ∀ v ∈ I', p.rank v (μB.val v) ≤ k + 3 := fun v hv ↦ by
      have hdeg := deg_le_of_not_mem_cover S hI_indep (Finset.mem_filter.mp hv).2.1
      rcases hμB_acc v with hfix | hadj
      · rw [hfix, p.rank_self]; omega
      · have := p.rank_le v (μB.val v) hadj; omega
    -- Extract a `k`-blocking pair `(u₁, u₂)` of `μ`.
    have hblk_ex : ∃ u₁ u₂, IsKBlockingPair G p.rank k μ u₁ u₂ := by
      by_contra hnone; push_neg at hnone; exact hno μ ⟨hμ_acc, hnone⟩
    obtain ⟨u₁, u₂, hu12, hnm12, hr1, hr2⟩ := hblk_ex
    have hfu1 : ν.val u₁ = u₁ := by
      by_contra h; rw [hμ_mv u₁ h] at hr1; have := hν_good u₁ h; have := p.rank_pos u₁ u₂ hu12; omega
    have hfu2 : ν.val u₂ = u₂ := by
      by_contra h; rw [hμ_mv u₂ h] at hr2; have := hν_good u₂ h; have := p.rank_pos u₂ u₁ hu12.symm; omega
    -- Neither `u₁` nor `u₂` can lie in `I'`.
    have hnot_I' : ∀ v₁ v₂, G.Adj v₁ v₂ → μ.val v₁ ≠ v₂ → ν.val v₁ = v₁ → ν.val v₂ = v₂ →
        p.rank v₁ v₂ + k ≤ p.rank v₁ (μ.val v₁) → p.rank v₂ v₁ + k ≤ p.rank v₂ (μ.val v₂) →
        v₁ ∈ S := by
      intro v₁ v₂ hv12 _ hfv1 hfv2 hv1 hv2
      by_contra hv1I
      have hv1I' : v₁ ∈ I' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1I, hfv1⟩
      have hv2S : v₂ ∈ S := by by_contra hv2I; exact hI_indep v₁ hv1I v₂ hv2I hv12
      have hne1a : v₁ ≠ a := fun h ↦ hv1I (h ▸ (Finset.mem_filter.mp (hxS' (r + 1))).1)
      have hne1b : v₁ ≠ b := fun h ↦ hv1I (h ▸ (Finset.mem_filter.mp (hxS' (r + 2))).1)
      rw [hμ_oth v₁ hfv1 hne1a hne1b] at hv1
      have hrv1 : p.rank v₁ (μB.val v₁) ≤ k + 3 := hrank_I' v₁ hv1I'
      by_cases hv2a : v₂ = a
      · subst hv2a; rw [hμ_a] at hv2
        exact hν_max v₁ a hv12 hfv1 hfv2 ⟨by omega, by omega⟩
      · by_cases hv2b : v₂ = b
        · subst hv2b; rw [hμ_b] at hv2
          exact hν_max v₁ b hv12 hfv1 hfv2 ⟨by omega, by omega⟩
        · have hv2T : v₂ ∈ T :=
            Finset.mem_erase.mpr ⟨hv2b, Finset.mem_erase.mpr ⟨hv2a, Finset.mem_filter.mpr ⟨hv2S, hfv2⟩⟩⟩
          rw [hμ_oth v₂ hfv2 hv2a hv2b] at hv2
          have := hμB_pref v₂ hv2T v₁ hv1I' hv12.symm (by omega)
          omega
    have hu1S : u₁ ∈ S := hnot_I' u₁ u₂ hu12 hnm12 hfu1 hfu2 hr1 hr2
    have hu2S : u₂ ∈ S := hnot_I' u₂ u₁ hu12.symm (fun h ↦ hnm12 (by rw [← h, μ.2])) hfu2 hfu1 hr2 hr1
    have hu1S' : u₁ ∈ S' := Finset.mem_filter.mpr ⟨hu1S, hfu1⟩
    have hu2S' : u₂ ∈ S' := Finset.mem_filter.mpr ⟨hu2S, hfu2⟩
    -- Both `u₁, u₂` have `p.rank _ (μ _) ≤ 2 * k + 1`, so `(u₁, u₂)` is an edge of `H`, hence in `{x 0, x 1, x 2}`!
    have hμ_le_S' : ∀ v ∈ S', p.rank v (μ.val v) ≤ 2 * k + 1 := fun v hv ↦ by
      by_cases hva : v = a
      · subst hva; rw [hμ_a]; omega
      · by_cases hvb : v = b
        · subst hvb; rw [hμ_b]; omega
        · rw [hμ_oth v (Finset.mem_filter.mp hv).2 hva hvb]
          exact hrank_T v (Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hv⟩⟩)
    have hru1 := hμ_le_S' u₁ hu1S'
    have hru2 := hμ_le_S' u₂ hu2S'
    have ⟨⟨q₁, hq1⟩, ⟨q₂, hq2⟩⟩ := hH_only u₁ hu1S' u₂ hu2S' hu12 (by omega) (by omega)
    -- Therefore `{u₁, u₂}` must be `{x r, a}` or `{x r, b}`!
    have hpair_x : (u₁ = x r ∧ (u₂ = a ∨ u₂ = b)) ∨ (u₂ = x r ∧ (u₁ = a ∨ u₁ = b)) := by
      have hne_m : u₁ ≠ u₂ := G.ne_of_adj hu12
      rcases fin3_cases_vcs r q₁ with h1 | h1 | h1 <;> rcases fin3_cases_vcs r q₂ with h2 | h2 | h2
      · exact absurd (by rw [hq1, h1, hq2, h2]) hne_m
      · exact Or.inl ⟨by rw [hq1, h1], Or.inl (by rw [hq2, h2])⟩
      · exact Or.inl ⟨by rw [hq1, h1], Or.inr (by rw [hq2, h2])⟩
      · exact Or.inr ⟨by rw [hq2, h2], Or.inl (by rw [hq1, h1])⟩
      · exact absurd (by rw [hq1, h1, hq2, h2]) hne_m
      · exfalso; apply hnm12; rw [hq1, h1, hμ_a, hq2, h2]
      · exact Or.inr ⟨by rw [hq2, h2], Or.inr (by rw [hq1, h1])⟩
      · exfalso; apply hnm12; rw [hq1, h1, hμ_b, hq2, h2]
      · exact absurd (by rw [hq1, h1, hq2, h2]) hne_m
    -- Extract the tight rank `p.rank (x r) (μB (x r)) = 2 * k + 1` and the directed edge!
    have hxr_extract : ∀ s : Fin 3, (s = r + 1 ∨ s = r + 2) →
        G.Adj (x r) (x s) →
        p.rank (x r) (x s) + k ≤ p.rank (x r) (μ.val (x r)) →
        p.rank (x s) (x r) + k ≤ p.rank (x s) (μ.val (x s)) →
        (∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k) ∧
        (∀ z, z ∉ S → ν.val z ≠ z → G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k) ∧
        ((p.rank (x r) (x (r + 1)) = k + 1 ∧ p.rank (x (r + 1)) (x r) + k ≤ p.rank (x (r + 1)) (x (r + 2))) ∨
         (p.rank (x r) (x (r + 2)) = k + 1 ∧ p.rank (x (r + 2)) (x r) + k ≤ p.rank (x (r + 2)) (x (r + 1)))) := by
      intro s hs hadj_rs h1 h2
      rw [hμ_oth (x r) (Finset.mem_filter.mp (hxS' r)).2 hxa_ne hxb_ne] at h1
      have hμs_le : p.rank (x s) (μ.val (x s)) ≤ 2 * k := by
        rcases hs with rfl | rfl
        · rw [hμ_a]; exact hab_rk.1
        · rw [hμ_b]; exact hab_rk.2
      have hsr_le_k : p.rank (x s) (x r) ≤ k := by omega
      have hrs_gt_k : k < p.rank (x r) (x s) := by
        by_contra hle; push_neg at hle
        exact hν_max (x r) (x s) hadj_rs (Finset.mem_filter.mp (hxS' r)).2
          (Finset.mem_filter.mp (hxS' s)).2 ⟨hle, hsr_le_k⟩
      have hB_le : p.rank (x r) (μB.val (x r)) ≤ 2 * k + 1 := hrank_T (x r) hxr_T
      have hB_eq : p.rank (x r) (μB.val (x r)) = 2 * k + 1 := by omega
      have hrs_eq : p.rank (x r) (x s) = k + 1 := by omega
      have hB_eq' : p.rank (x r) (μB.val (x r)) =
          (S.card - 1) + (Finset.univ.filter fun v ↦ v ∉ S ∧ ν.val v ≠ v).card + T.card := by
        change p.rank (x r) (μB.val (x r)) = (S.card - 1) + MI.card + T.card; omega
      have htop := rank_eq_bipartite_top_vcs p S ν T hT_sub hμB_acc hμB_pref hxr_T hB_eq'
      refine ⟨fun w hw ↦ ⟨(htop.1 w hw).1, by have := (htop.1 w hw).2; omega⟩,
        fun z hzI hzmv ↦ ⟨(htop.2 z hzI hzmv).1, by have := (htop.2 z hzI hzmv).2; omega⟩, ?_⟩
      rcases hs with rfl | rfl
      · left; rw [hμ_a] at h2; exact ⟨hrs_eq, h2⟩
      · right; rw [hμ_b] at h2; exact ⟨hrs_eq, h2⟩
    rcases hpair_x with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact hxr_extract (r + 1) (Or.inl rfl) hu12 hr1 hr2
    · exact hxr_extract (r + 2) (Or.inr rfl) hu12 hr1 hr2
    · exact hxr_extract (r + 1) (Or.inl rfl) hu12.symm hr2 hr1
    · exact hxr_extract (r + 2) (Or.inr rfl) hu12.symm hr2 hr1
  -- Orient the triangle consistently using `hstep` on `0, 1, 2`.
  have htopS_all : ∀ r : Fin 3, ∀ w ∈ S.erase (x r), G.Adj (x r) w ∧ p.rank (x r) w ≤ 2 * k :=
    fun r ↦ (hstep r).1
  have htopMI_all : ∀ r : Fin 3, ∀ z, z ∉ S → ν.val z ≠ z → G.Adj (x r) z ∧ p.rank (x r) z ≤ 2 * k :=
    fun r ↦ (hstep r).2.1
  have hori : ∀ r : Fin 3,
      (p.rank (x r) (x (r + 1)) = k + 1 ∧ p.rank (x (r + 1)) (x r) + k ≤ p.rank (x (r + 1)) (x (r + 2))) ∨
      (p.rank (x r) (x (r + 2)) = k + 1 ∧ p.rank (x (r + 2)) (x r) + k ≤ p.rank (x (r + 2)) (x (r + 1))) :=
    fun r ↦ (hstep r).2.2
  have hdispatch : ∀ y : Fin 3 → α,
      (∀ r, y r ∈ S') → (∀ r, G.Adj (y r) (y (r + 1))) →
      (∀ r, p.rank (y r) (y (r + 1)) = 1) → (∀ r, p.rank (y r) (y (r + 2)) = k + 1) →
      (∀ r, ∀ w ∈ S.erase (y r), G.Adj (y r) w ∧ p.rank (y r) w ≤ 2 * k) →
      (∀ r, ∀ z, z ∉ S → ν.val z ≠ z → G.Adj (y r) z ∧ p.rank (y r) z ≤ 2 * k) →
      (∀ u ∈ S', ∀ v ∈ S', G.Adj u v → p.rank u v ≤ 2 * k → p.rank v u ≤ 2 * k →
        (∃ r, u = y r) ∧ (∃ r, v = y r)) →
      False := by
    intro y hyS' hy_adj hy_r1 hy_r2 hy_topS hy_topMI hyH_only
    by_cases hYne : (S' \ {y 0, y 1, y 2}).Nonempty
    · obtain ⟨μ, hμ⟩ := vcs_subcase_C2a p hk S hI_indep hS_card ν hν_acc hν_good hν_max hν_noSS
        y hyS' hy_adj hy_r1 hy_r2 hy_topS hyH_only hYne
      exact hno μ hμ
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hYne
      have hYeq : S' = {y 0, y 1, y 2} := Finset.Subset.antisymm hYne (by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact hyS' _)
      obtain ⟨μ, hμ⟩ := vcs_subcase_C2b p hk S hI_indep hS_card ν hν_acc hν_good hν_max hν_noSS
        y hyS' hy_adj hy_r1 hy_r2 hy_topS hy_topMI hYeq
      exact hno μ hμ
  -- Two cyclic orientations: either `p.rank (x r) (x (r+2)) = k + 1` for all `r`, or `p.rank (x r) (x (r+1)) = k + 1` for all `r`.
  have h0 := hori 0; have h1 := hori 1; have h2 := hori 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
  have hpos01 := p.rank_pos (x 0) (x 1) (hx_adj 0)
  have hpos10 := p.rank_pos (x 1) (x 0) (hx_adj 0).symm
  have hpos12 := p.rank_pos (x 1) (x 2) (hx_adj 1)
  have hpos21 := p.rank_pos (x 2) (x 1) (hx_adj 1).symm
  have hpos20 := p.rank_pos (x 2) (x 0) (hx_adj 2)
  have hpos02 := p.rank_pos (x 0) (x 2) (hx_adj 2).symm
  rcases h0 with ⟨h01, h10⟩ | ⟨h02, h20⟩
  · -- `rank (x 0) (x 1) = k + 1`, `rank (x 1) (x 0) + k ≤ rank (x 1) (x 2) ≤ 2k`, so `rank (x 1) (x 0) ≤ k`,
    -- forcing `h1` into its first branch (`rank (x 1) (x 2) = k + 1`) and `h2` into its first branch!
    have h1_br : p.rank (x 1) (x 2) = k + 1 ∧ p.rank (x 2) (x 1) + k ≤ p.rank (x 2) (x 0) := by
      rcases h1 with h | ⟨h10_eq, _⟩
      · exact h
      · have := (hx_top2k 1).1; omega
    have h2_br : p.rank (x 2) (x 0) = k + 1 ∧ p.rank (x 0) (x 2) + k ≤ p.rank (x 0) (x 1) := by
      rcases h2 with h | ⟨h21_eq, _⟩
      · exact h
      · have := (hx_top2k 2).1; omega
    -- Reverse `x`: `y r := x (-r)` (`y 0 = x 0, y 1 = x 2, y 2 = x 1`)!
    let y : Fin 3 → α := fun r ↦ x (-r)
    refine hdispatch y (fun r ↦ hxS' (-r)) (fun r ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_)
      (fun r ↦ htopS_all (-r)) (fun r ↦ htopMI_all (-r)) (fun u hu v hv hadj h1' h2' ↦ ?_)
    · fin_cases r
      · exact (hx_adj 2).symm
      · exact (hx_adj 1).symm
      · exact (hx_adj 0).symm
    · fin_cases r
      · change p.rank (x 0) (x 2) = 1; omega
      · change p.rank (x 2) (x 1) = 1; omega
      · change p.rank (x 1) (x 0) = 1; omega
    · fin_cases r
      · change p.rank (x 0) (x 1) = k + 1; omega
      · change p.rank (x 2) (x 0) = k + 1; omega
      · change p.rank (x 1) (x 2) = k + 1; omega
    · obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := hH_only u hu v hv hadj h1' h2'
      exact ⟨⟨-r1, by simp [y, hr1]⟩, ⟨-r2, by simp [y, hr2]⟩⟩
  · -- `rank (x 0) (x 2) = k + 1`, forcing `h2` and `h1` into their second branches!
    have h2_br : p.rank (x 2) (x 1) = k + 1 ∧ p.rank (x 1) (x 2) + k ≤ p.rank (x 1) (x 0) := by
      rcases h2 with ⟨h20_eq, _⟩ | h
      · have := (hx_top2k 1).2; omega
      · exact h
    have h1_br : p.rank (x 1) (x 0) = k + 1 ∧ p.rank (x 0) (x 1) + k ≤ p.rank (x 0) (x 2) := by
      rcases h1 with ⟨h12_eq, _⟩ | h
      · have := (hx_top2k 0).2; omega
      · exact h
    refine hdispatch x hxS' hx_adj (fun r ↦ ?_) (fun r ↦ ?_) htopS_all htopMI_all hH_only
    · fin_cases r
      · change p.rank (x 0) (x 1) = 1; omega
      · change p.rank (x 1) (x 2) = 1; omega
      · change p.rank (x 2) (x 0) = 1; omega
    · fin_cases r
      · change p.rank (x 0) (x 2) = k + 1; omega
      · change p.rank (x 1) (x 0) = k + 1; omega
      · change p.rank (x 2) (x 1) = k + 1; omega
end VertexCoverSubTwoHelpers

section VertexCoverSubTwoMain

variable {α : Type*} [Fintype α]

/-- **Theorem 44a (`K(G) ≤ k` for `|S| ≤ k + 2`, `k ≥ 3`, with no maximum-degree cap).** -/
theorem graphBound_of_vertexCover_le_add_two [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card ≤ k + 2) :
    GraphBound G k := by
  classical
  -- If `|S| ≤ k + 1`, delegate directly to Theorem 38 (`graphBound_of_vertexCover_tight`).
  by_cases hle1 : S.card ≤ k + 1
  · refine graphBound_of_vertexCover_tight (by omega) S hI_indep (by omega) fun u hu ↦ ?_
    have hsub : (G.neighborFinset u).filter (fun v ↦ v ∈ S) ⊆ S.erase u := by
      intro v hv
      have ⟨hvN, hvS⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u v).mp hvN)).symm, hvS⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at hcard
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hS_eq : S.card = k + 2 := by omega
  intro p
  obtain ⟨ν, hν_acc, hν_good, hν_max0⟩ := exists_max_good_matching G p k
  have hν_max : ∀ u v, G.Adj u v → ν.val u = u → ν.val v = v → ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k) :=
    fun u v hadj hu hv ↦ hν_max0 u v hu hv hadj
  set S' : Finset α := S.filter fun x ↦ ν.val x = x
  set MS : Finset α := S.filter fun x ↦ ν.val x ≠ x
  set MI : Finset α := Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x
  set I' : Finset α := Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x
  have hS_split : S'.card + MS.card = S.card := by
    simpa only [S', MS, ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ ν.val x = x)
  have hdisj_S'I' : Disjoint S' I' := by
    rw [Finset.disjoint_left]
    intro x hxS' hxI'
    exact (Finset.mem_filter.mp hxI').2.1 (Finset.mem_filter.mp hxS').1
  have hI'_rank : ∀ μ : Matching α, IsAcceptable G μ → ∀ x ∈ I', p.rank x (μ.val x) ≤ 2 * k := by
    intro μ hμ x hx
    have hxI : x ∉ S := (Finset.mem_filter.mp hx).2.1
    have hdeg : G.degree x ≤ S.card := deg_le_of_not_mem_cover S hI_indep hxI
    have hr : p.rank x (μ.val x) ≤ G.degree x + 1 := by
      rcases hμ x with hfix | hadj
      · rw [hfix, p.rank_self]
      · exact le_trans (p.rank_le x (μ.val x) hadj) (Nat.le_succ _)
    omega
  -- Helper: assemble `μ = ν ∪ μB` on `T ⊆ S'` vs `I'`, and check stability/ranks.
  have hnu_disj : ∀ T ⊆ S', ∀ μB : Matching α,
      (∀ x, μB.val x ≠ x → (x ∈ T ∧ μB.val x ∈ I') ∨ (x ∈ I' ∧ μB.val x ∈ T)) →
      ∀ x, μB.val x ≠ x → ν.val x = x := by
    intro T hT μB hsup x hx
    rcases hsup x hx with ⟨hxT, _⟩ | ⟨hxI', _⟩
    · exact (Finset.mem_filter.mp (hT hxT)).2
    · exact (Finset.mem_filter.mp hxI').2.2
  -- Case 0: `ν` matches some edge inside `S`, so `|MI| ≤ |MS| - 2`.
  by_cases hSS : ∃ u ∈ S, ν.val u ≠ u ∧ ν.val u ∈ S
  · obtain ⟨u₀, hu₀S, hu₀mv, hνu₀S⟩ := hSS
    have hu₀MS : u₀ ∈ MS := Finset.mem_filter.mpr ⟨hu₀S, hu₀mv⟩
    have hνu₀MS : ν.val u₀ ∈ MS := Finset.mem_filter.mpr ⟨hνu₀S, by rw [ν.2 u₀]; exact hu₀mv.symm⟩
    have h2_MS : 2 ≤ MS.card := by
      have hsub : ({u₀, ν.val u₀} : Finset α) ⊆ MS := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.card_pair hu₀mv.symm) ▸ Finset.card_le_card hsub
    have hMI_le : MI.card ≤ MS.card - 2 := by
      have hcard_er : ((MS.erase u₀).erase (ν.val u₀)).card = MS.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀mv, hνu₀MS⟩),
          Finset.card_erase_of_mem hu₀MS]
        omega
      rw [← hcard_er]
      refine Finset.card_le_card_of_injOn ν.val (fun x hx ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      obtain ⟨_, hxI, hxmv⟩ := hx
      have hadj : G.Adj x (ν.val x) := (hν_acc x).resolve_left hxmv
      have hνxS : ν.val x ∈ S := by
        by_contra hnot; exact hI_indep x hxI (ν.val x) hnot hadj
      have hνxMS : ν.val x ∈ MS := Finset.mem_filter.mpr ⟨hνxS, by rw [ν.2 x]; exact hxmv.symm⟩
      have hne1 : ν.val x ≠ u₀ := fun h ↦ hxI (by have := ν.2 x; rw [h] at this; rw [← this]; exact hνu₀S)
      have hne2 : ν.val x ≠ ν.val u₀ := fun h ↦ hxI (by have := ν.val.injective h; rw [this]; exact hu₀S)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hνxMS⟩⟩)
    obtain ⟨μB0, hμB0_acc, hμB0_sup, hμB0_pref⟩ := exists_bipartite_matching_vcs p S' I' hdisj_S'I'
    have hdisj0 := hnu_disj S' (Finset.Subset.refl _) μB0 hμB0_sup
    let μ0 := unionDisjoint ν μB0 hdisj0
    have hμ0_acc : IsAcceptable G μ0 := isAcceptable_unionDisjoint hdisj0 hν_acc hμB0_acc
    by_cases hstab0 : IsKStable G p.rank k μ0
    · exact ⟨μ0, hstab0⟩
    · have hblk0 : ∃ a b, IsKBlockingPair G p.rank k μ0 a b := by
        by_contra hnone; push_neg at hnone; exact hstab0 ⟨hμ0_acc, hnone⟩
      obtain ⟨a, b, hab_adj, _, hab_a, hab_b⟩ := hblk0
      have hfa : ν.val a = a := by
        by_contra h; rw [unionDisjoint_apply_of_moved hdisj0 h] at hab_a
        have := hν_good a h; have := p.rank_pos a b hab_adj; omega
      have hfb : ν.val b = b := by
        by_contra h; rw [unionDisjoint_apply_of_moved hdisj0 h] at hab_b
        have := hν_good b h; have := p.rank_pos b a hab_adj.symm; omega
      rw [unionDisjoint_apply_of_fixed hdisj0 hfa] at hab_a
      rw [unionDisjoint_apply_of_fixed hdisj0 hfb] at hab_b
      have haS : a ∈ S := by
        by_contra haI
        have hbS : b ∈ S := by by_contra hbI; exact hI_indep a haI b hbI hab_adj
        have hle := (hμB0_pref b (Finset.mem_filter.mpr ⟨hbS, hfb⟩) a
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haI, hfa⟩) hab_adj.symm (by omega)).2
        omega
      have hbS : b ∈ S := by
        by_contra hbI
        have hle := (hμB0_pref a (Finset.mem_filter.mpr ⟨haS, hfa⟩) b
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbI, hfb⟩) hab_adj (by omega)).2
        omega
      have haS' : a ∈ S' := Finset.mem_filter.mpr ⟨haS, hfa⟩
      have hbS' : b ∈ S' := Finset.mem_filter.mpr ⟨hbS, hfb⟩
      have hba_ne : b ≠ a := (G.ne_of_adj hab_adj).symm
      have hra0 : p.rank a (μB0.val a) ≤ (S.card - 1) + MI.card + S'.card :=
        rank_le_bipartite_vcs p S ν S' (Finset.Subset.refl _) hμB0_acc hμB0_pref haS'
      have hrb0 : p.rank b (μB0.val b) ≤ (S.card - 1) + MI.card + S'.card :=
        rank_le_bipartite_vcs p S ν S' (Finset.Subset.refl _) hμB0_acc hμB0_pref hbS'
      have hrab : p.rank a b ≤ 2 * k := by omega
      have hrba : p.rank b a ≤ 2 * k := by omega
      -- Match `(a, b)` and re-match `T = (S'.erase a).erase b` against `I'`.
      let T : Finset α := (S'.erase a).erase b
      have hT_sub : T ⊆ S' := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have h2_S' : 2 ≤ S'.card := by
        have hsub : ({a, b} : Finset α) ⊆ S' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.card_pair hba_ne.symm) ▸ Finset.card_le_card hsub
      have hT_card : T.card = S'.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba_ne, hbS'⟩),
          Finset.card_erase_of_mem haS']; omega
      obtain ⟨μB1, hμB1_acc, hμB1_sup, hμB1_pref⟩ :=
        exists_bipartite_matching_vcs p T I' (Finset.disjoint_of_subset_left hT_sub hdisj_S'I')
      have hdisj1 := hnu_disj T hT_sub μB1 hμB1_sup
      let μ1_base := unionDisjoint ν μB1 hdisj1
      have hμ1_base_acc := isAcceptable_unionDisjoint hdisj1 hν_acc hμB1_acc
      have hfix_a : μ1_base.val a = a := by
        rw [unionDisjoint_apply_of_fixed hdisj1 hfa]
        by_contra hmv
        rcases hμB1_sup a hmv with ⟨haT, _⟩ | ⟨haI', _⟩
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase haT)).1 rfl
        · exact (Finset.mem_filter.mp haI').2.1 haS
      have hfix_b : μ1_base.val b = b := by
        rw [unionDisjoint_apply_of_fixed hdisj1 hfb]
        by_contra hmv
        rcases hμB1_sup b hmv with ⟨hbT, _⟩ | ⟨hbI', _⟩
        · exact (Finset.mem_erase.mp hbT).1 rfl
        · exact (Finset.mem_filter.mp hbI').2.1 hbS
      let μ1 := addPairVCS μ1_base a b hfix_a hfix_b
      have hμ1_acc := isAcceptable_addPairVCS μ1_base hμ1_base_acc a b hab_adj hfix_a hfix_b
      refine ⟨μ1, isKStable_of_agree_nu_rank_le_two_k p hμ1_acc hν_good hν_max ?_ ?_⟩
      · intro v hv
        have hva : v ≠ a := fun h ↦ hv (h ▸ hfa)
        have hvb : v ≠ b := fun h ↦ hv (h ▸ hfb)
        rw [addPairVCS_of_ne _ _ _ _ _ hva hvb, unionDisjoint_apply_of_moved hdisj1 hv]
      · intro v hfv
        by_cases hva : v = a
        · subst hva; rw [addPairVCS_left]; exact hrab
        by_cases hvb : v = b
        · subst hvb; rw [addPairVCS_right]; exact hrba
        rw [addPairVCS_of_ne _ _ _ _ _ hva hvb]
        by_cases hvS : v ∈ S
        · have hvT : v ∈ T := Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨hvS, hfv⟩⟩⟩
          rw [unionDisjoint_apply_of_fixed hdisj1 hfv]
          have hrv : p.rank v (μB1.val v) ≤ (S.card - 1) + MI.card + T.card :=
            rank_le_bipartite_vcs p S ν T hT_sub hμB1_acc hμB1_pref hvT
          omega
        · have hvI' : v ∈ I' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hfv⟩
          exact hI'_rank μ1_base hμ1_base_acc v hvI'
  -- Now `ν` has NO edge inside `S`: `hν_noSS` holds and `|MI| = |MS|`.
  push_neg at hSS
  have hν_noSS : ∀ u ∈ S, ν.val u ≠ u → ν.val u ∉ S := hSS
  have hMI_eq_MS : MI.card = MS.card := by
    apply le_antisymm
    · refine Finset.card_le_card_of_injOn ν.val (fun x hx ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      obtain ⟨_, hxI, hxmv⟩ := hx
      have hadj : G.Adj x (ν.val x) := (hν_acc x).resolve_left hxmv
      have hνxS : ν.val x ∈ S := by by_contra hnot; exact hI_indep x hxI (ν.val x) hnot hadj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hνxS, by rw [ν.2 x]; exact hxmv.symm⟩)
    · refine Finset.card_le_card_of_injOn ν.val (fun x hx ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_noSS x hx.1 hx.2, by rw [ν.2 x]; exact hx.2.symm⟩)
  -- Define the mutual-top-`2k` graph `H` on `S'`.
  let H : SimpleGraph α :=
    { Adj := fun u v ↦ u ∈ S' ∧ v ∈ S' ∧ G.Adj u v ∧ p.rank u v ≤ 2 * k ∧ p.rank v u ≤ 2 * k
      symm := fun _ _ ⟨hu, hv, hadj, h1, h2⟩ ↦ ⟨hv, hu, hadj.symm, h2, h1⟩
      loopless := fun u ⟨_, _, hadj, _, _⟩ ↦ G.loopless u hadj }
  -- Case 1: `H` has two vertex-disjoint edges `(a₁, b₁)` and `(a₂, b₂)`.
  by_cases hTwo : ∃ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ ∧ H.Adj a₂ b₂ ∧
      a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂
  · obtain ⟨a₁, b₁, a₂, b₂, h1, h2, h12a, h12b, h12c, h12d⟩ := hTwo
    have ha₁b₁ : a₁ ≠ b₁ := G.ne_of_adj h1.2.2.1
    have ha₂b₂ : a₂ ≠ b₂ := G.ne_of_adj h2.2.2.1
    let T : Finset α := (((S'.erase a₁).erase b₁).erase a₂).erase b₂
    have hT_sub : T ⊆ S' := fun x hx ↦
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have h4_S' : 4 ≤ S'.card := by
      have hsub : ({a₁, b₁, a₂, b₂} : Finset α) ⊆ S' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2.1
        · exact h2.1
        · exact h2.2.1
      have hc : ({a₁, b₁, a₂, b₂} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair ha₂b₂]
        · simp [h12c, h12d]
        · simp [ha₁b₁, h12a, h12b]
      exact hc ▸ Finset.card_le_card hsub
    have hT_card : T.card = S'.card - 4 := by
      have hb1_in : b₁ ∈ S'.erase a₁ := Finset.mem_erase.mpr ⟨ha₁b₁.symm, h1.2.1⟩
      have ha2_in : a₂ ∈ (S'.erase a₁).erase b₁ :=
        Finset.mem_erase.mpr ⟨h12c.symm, Finset.mem_erase.mpr ⟨h12a.symm, h2.1⟩⟩
      have hb2_in : b₂ ∈ ((S'.erase a₁).erase b₁).erase a₂ :=
        Finset.mem_erase.mpr ⟨ha₂b₂.symm, Finset.mem_erase.mpr ⟨h12d.symm, Finset.mem_erase.mpr ⟨h12b.symm, h2.2.1⟩⟩⟩
      rw [Finset.card_erase_of_mem hb2_in, Finset.card_erase_of_mem ha2_in,
        Finset.card_erase_of_mem hb1_in, Finset.card_erase_of_mem h1.1]
      omega
    obtain ⟨μB, hμB_acc, hμB_sup, hμB_pref⟩ :=
      exists_bipartite_matching_vcs p T I' (Finset.disjoint_of_subset_left hT_sub hdisj_S'I')
    have hdisj := hnu_disj T hT_sub μB hμB_sup
    let μ0 := unionDisjoint ν μB hdisj
    have hμ0_acc := isAcceptable_unionDisjoint hdisj hν_acc hμB_acc
    have hfix_notT : ∀ v ∈ S', v ∉ T → μ0.val v = v := by
      intro v hvS' hvT
      have hfv := (Finset.mem_filter.mp hvS').2
      rw [unionDisjoint_apply_of_fixed hdisj hfv]
      by_contra hmv
      rcases hμB_sup v hmv with ⟨h1', _⟩ | ⟨h2', _⟩
      · exact hvT h1'
      · exact (Finset.mem_filter.mp h2').2.1 (Finset.mem_filter.mp hvS').1
    have hfa1 : μ0.val a₁ = a₁ := hfix_notT a₁ h1.1 fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))).1 rfl
    have hfb1 : μ0.val b₁ = b₁ := hfix_notT b₁ h1.2.1 fun h ↦
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
    let μ1 := addPairVCS μ0 a₁ b₁ hfa1 hfb1
    have hμ1_acc := isAcceptable_addPairVCS μ0 hμ0_acc a₁ b₁ h1.2.2.1 hfa1 hfb1
    have hfa2 : μ1.val a₂ = a₂ := by
      rw [addPairVCS_of_ne _ _ _ _ _ h12a.symm h12c.symm]
      exact hfix_notT a₂ h2.1 fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hfb2 : μ1.val b₂ = b₂ := by
      rw [addPairVCS_of_ne _ _ _ _ _ h12b.symm h12d.symm]
      exact hfix_notT b₂ h2.2.1 fun h ↦ (Finset.mem_erase.mp h).1 rfl
    let μ2 := addPairVCS μ1 a₂ b₂ hfa2 hfb2
    have hμ2_acc := isAcceptable_addPairVCS μ1 hμ1_acc a₂ b₂ h2.2.2.1 hfa2 hfb2
    refine ⟨μ2, isKStable_of_agree_nu_rank_le_two_k p hμ2_acc hν_good hν_max ?_ ?_⟩
    · intro v hv
      have hva2 : v ≠ a₂ := fun h ↦ hv (h ▸ (Finset.mem_filter.mp h2.1).2)
      have hvb2 : v ≠ b₂ := fun h ↦ hv (h ▸ (Finset.mem_filter.mp h2.2.1).2)
      have hva1 : v ≠ a₁ := fun h ↦ hv (h ▸ (Finset.mem_filter.mp h1.1).2)
      have hvb1 : v ≠ b₁ := fun h ↦ hv (h ▸ (Finset.mem_filter.mp h1.2.1).2)
      rw [addPairVCS_of_ne _ _ _ _ _ hva2 hvb2, addPairVCS_of_ne _ _ _ _ _ hva1 hvb1,
        unionDisjoint_apply_of_moved hdisj hv]
    · intro v hfv
      by_cases hva2 : v = a₂
      · subst hva2; rw [addPairVCS_left]; exact h2.2.2.2.1
      by_cases hvb2 : v = b₂
      · subst hvb2; rw [addPairVCS_right]; exact h2.2.2.2.2
      rw [addPairVCS_of_ne _ _ _ _ _ hva2 hvb2]
      by_cases hva1 : v = a₁
      · subst hva1; rw [addPairVCS_left]; exact h1.2.2.2.1
      by_cases hvb1 : v = b₁
      · subst hvb1; rw [addPairVCS_right]; exact h1.2.2.2.2
      rw [addPairVCS_of_ne _ _ _ _ _ hva1 hvb1]
      by_cases hvS : v ∈ S
      · have hvT : v ∈ T := Finset.mem_erase.mpr ⟨hvb2, Finset.mem_erase.mpr ⟨hva2,
          Finset.mem_erase.mpr ⟨hvb1, Finset.mem_erase.mpr ⟨hva1, Finset.mem_filter.mpr ⟨hvS, hfv⟩⟩⟩⟩⟩
        rw [unionDisjoint_apply_of_fixed hdisj hfv]
        have hrv : p.rank v (μB.val v) ≤ (S.card - 1) + MI.card + T.card :=
          rank_le_bipartite_vcs p S ν T hT_sub hμB_acc hμB_pref hvT
        omega
      · exact hI'_rank μ0 hμ0_acc v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hfv⟩)
  -- Now `H` has no two vertex-disjoint edges.
  -- Case 2: `H` has no edge at all.
  by_cases hEdge : ∃ u v, H.Adj u v
  swap
  · push_neg at hEdge
    obtain ⟨μB, hμB_acc, hμB_sup, hμB_pref⟩ := exists_bipartite_matching_vcs p S' I' hdisj_S'I'
    have hdisj := hnu_disj S' (Finset.Subset.refl _) μB hμB_sup
    let μ := unionDisjoint ν μB hdisj
    have hμ_acc := isAcceptable_unionDisjoint hdisj hν_acc hμB_acc
    refine ⟨μ, hμ_acc, fun a b ⟨hab_adj, _, hab_a, hab_b⟩ ↦ ?_⟩
    have hfa : ν.val a = a := by
      by_contra h; rw [unionDisjoint_apply_of_moved hdisj h] at hab_a
      have := hν_good a h; have := p.rank_pos a b hab_adj; omega
    have hfb : ν.val b = b := by
      by_contra h; rw [unionDisjoint_apply_of_moved hdisj h] at hab_b
      have := hν_good b h; have := p.rank_pos b a hab_adj.symm; omega
    rw [unionDisjoint_apply_of_fixed hdisj hfa] at hab_a
    rw [unionDisjoint_apply_of_fixed hdisj hfb] at hab_b
    have haS : a ∈ S := by
      by_contra haI
      have hbS : b ∈ S := by by_contra hbI; exact hI_indep a haI b hbI hab_adj
      have hle := (hμB_pref b (Finset.mem_filter.mpr ⟨hbS, hfb⟩) a
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haI, hfa⟩) hab_adj.symm (by omega)).2
      omega
    have hbS : b ∈ S := by
      by_contra hbI
      have hle := (hμB_pref a (Finset.mem_filter.mpr ⟨haS, hfa⟩) b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbI, hfb⟩) hab_adj (by omega)).2
      omega
    have haS' : a ∈ S' := Finset.mem_filter.mpr ⟨haS, hfa⟩
    have hbS' : b ∈ S' := Finset.mem_filter.mpr ⟨hbS, hfb⟩
    have hra : p.rank a (μB.val a) ≤ (S.card - 1) + MI.card + S'.card :=
      rank_le_bipartite_vcs p S ν S' (Finset.Subset.refl _) hμB_acc hμB_pref haS'
    have hrb : p.rank b (μB.val b) ≤ (S.card - 1) + MI.card + S'.card :=
      rank_le_bipartite_vcs p S ν S' (Finset.Subset.refl _) hμB_acc hμB_pref hbS'
    exact hEdge a b ⟨haS', hbS', hab_adj, by omega, by omega⟩
  -- Apply star-or-triangle trichotomy to `H`.
  have hNo2 : ∀ a₁ b₁ a₂ b₂, H.Adj a₁ b₁ → H.Adj a₂ b₂ →
      a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h1 h2
    by_contra hnot
    push_neg at hnot
    exact hTwo ⟨a₁, b₁, a₂, b₂, h1, h2, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
  rcases star_or_triangle_of_no_two_disjoint H S' (fun _ _ h ↦ ⟨h.1, h.2.1⟩) hEdge hNo2 with
    ⟨v₀, hv₀S', hv₀_star⟩ | ⟨x, hxS', hxH, hH_only⟩
  · -- Case 3: `H` is a star centered at `v₀ ∈ S'`.
    have hNne : (S'.filter fun w ↦ H.Adj v₀ w).Nonempty := by
      obtain ⟨u, w, huw⟩ := hEdge
      rcases hv₀_star u w huw with rfl | rfl
      · exact ⟨w, Finset.mem_filter.mpr ⟨huw.2.1, huw⟩⟩
      · exact ⟨u, Finset.mem_filter.mpr ⟨huw.1, huw.symm⟩⟩
    obtain ⟨b, hbN, hb_min⟩ := Finset.exists_min_image (S'.filter fun w ↦ H.Adj v₀ w) (fun w ↦ p.rank v₀ w) hNne
    have hbS' : b ∈ S' := (Finset.mem_filter.mp hbN).1
    have hHvb : H.Adj v₀ b := (Finset.mem_filter.mp hbN).2
    have hvb_ne : v₀ ≠ b := G.ne_of_adj hHvb.2.2.1
    let T : Finset α := (S'.erase v₀).erase b
    have hT_sub : T ⊆ S' := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have h2_S' : 2 ≤ S'.card := by
      have hsub : ({v₀, b} : Finset α) ⊆ S' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.card_pair hvb_ne) ▸ Finset.card_le_card hsub
    have hT_card : T.card = S'.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvb_ne.symm, hbS'⟩),
        Finset.card_erase_of_mem hv₀S']; omega
    obtain ⟨μB, hμB_acc, hμB_sup, hμB_pref⟩ :=
      exists_bipartite_matching_vcs p T I' (Finset.disjoint_of_subset_left hT_sub hdisj_S'I')
    have hdisj := hnu_disj T hT_sub μB hμB_sup
    let μ0 := unionDisjoint ν μB hdisj
    have hμ0_acc := isAcceptable_unionDisjoint hdisj hν_acc hμB_acc
    have hfv₀ : ν.val v₀ = v₀ := (Finset.mem_filter.mp hv₀S').2
    have hfb : ν.val b = b := (Finset.mem_filter.mp hbS').2
    have hfix_v0 : μ0.val v₀ = v₀ := by
      rw [unionDisjoint_apply_of_fixed hdisj hfv₀]
      by_contra hmv
      rcases hμB_sup v₀ hmv with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hv₀S').1
    have hfix_b : μ0.val b = b := by
      rw [unionDisjoint_apply_of_fixed hdisj hfb]
      by_contra hmv
      rcases hμB_sup b hmv with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (Finset.mem_erase.mp h1).1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hbS').1
    let μ := addPairVCS μ0 v₀ b hfix_v0 hfix_b
    have hμ_acc := isAcceptable_addPairVCS μ0 hμ0_acc v₀ b hHvb.2.2.1 hfix_v0 hfix_b
    refine ⟨μ, hμ_acc, fun u w ⟨huw_adj, _, huw_u, huw_w⟩ ↦ ?_⟩
    have hfu : ν.val u = u := by
      by_contra h
      have hu1 : u ≠ v₀ := fun he ↦ h (he ▸ hfv₀)
      have hu2 : u ≠ b := fun he ↦ h (he ▸ hfb)
      rw [addPairVCS_of_ne _ _ _ _ _ hu1 hu2, unionDisjoint_apply_of_moved hdisj h] at huw_u
      have := hν_good u h; have := p.rank_pos u w huw_adj; omega
    have hfw : ν.val w = w := by
      by_contra h
      have hw1 : w ≠ v₀ := fun he ↦ h (he ▸ hfv₀)
      have hw2 : w ≠ b := fun he ↦ h (he ▸ hfb)
      rw [addPairVCS_of_ne _ _ _ _ _ hw1 hw2, unionDisjoint_apply_of_moved hdisj h] at huw_w
      have := hν_good w h; have := p.rank_pos w u huw_adj.symm; omega
    -- Helper: an `I'`-vertex cannot block with any vertex of `S'` in `μ`.
    have hno_I'_blk : ∀ z x, z ∈ I' → x ∈ S' → G.Adj z x →
        p.rank z x + k ≤ p.rank z (μ.val z) → p.rank x z + k ≤ p.rank x (μ.val x) → False := by
      intro z x hzI' hxS' hzx hrz hrx
      have hzS : z ∉ S := (Finset.mem_filter.mp hzI').2.1
      have hfz : ν.val z = z := (Finset.mem_filter.mp hzI').2.2
      have hfx : ν.val x = x := (Finset.mem_filter.mp hxS').2
      have hz_ne_v0 : z ≠ v₀ := fun h ↦ hzS (h ▸ (Finset.mem_filter.mp hv₀S').1)
      have hz_ne_b : z ≠ b := fun h ↦ hzS (h ▸ (Finset.mem_filter.mp hbS').1)
      have hμz : μ.val z = μB.val z := by
        rw [addPairVCS_of_ne _ _ _ _ _ hz_ne_v0 hz_ne_b, unionDisjoint_apply_of_fixed hdisj hfz]
      have hrz2k : p.rank z (μ.val z) ≤ 2 * k := hI'_rank μ hμ_acc z hzI'
      by_cases hx1 : x = v₀
      · rw [hx1, addPairVCS_left] at hrx; rw [hx1] at hzx hfx hrz
        have := hHvb.2.2.2.1; exact hν_max z v₀ hzx hfz hfx ⟨by omega, by omega⟩
      by_cases hx2 : x = b
      · rw [hx2, addPairVCS_right] at hrx; rw [hx2] at hzx hfx hrz
        have := hHvb.2.2.2.2; exact hν_max z b hzx hfz hfx ⟨by omega, by omega⟩
      have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hxS'⟩⟩
      rw [addPairVCS_of_ne _ _ _ _ _ hx1 hx2, unionDisjoint_apply_of_fixed hdisj hfx] at hrx
      rw [hμz] at hrz
      have hle := (hμB_pref x hxT z hzI' hzx.symm (by omega)).2
      omega
    have huS : u ∈ S := by
      by_contra huI
      have hwS : w ∈ S := by by_contra hwI; exact hI_indep u huI w hwI huw_adj
      exact hno_I'_blk u w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI, hfu⟩)
        (Finset.mem_filter.mpr ⟨hwS, hfw⟩) huw_adj huw_u huw_w
    have hwS : w ∈ S := by
      by_contra hwI
      exact hno_I'_blk w u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, hfw⟩)
        (Finset.mem_filter.mpr ⟨huS, hfu⟩) huw_adj.symm huw_w huw_u
    have huS' : u ∈ S' := Finset.mem_filter.mpr ⟨huS, hfu⟩
    have hwS' : w ∈ S' := Finset.mem_filter.mpr ⟨hwS, hfw⟩
    have hrank_S' : ∀ s ∈ S', p.rank s (μ.val s) ≤ 2 * k + 1 := by
      intro s hsS'
      by_cases hs1 : s = v₀
      · subst hs1; rw [addPairVCS_left]; have := hHvb.2.2.2.1; omega
      by_cases hs2 : s = b
      · subst hs2; rw [addPairVCS_right]; have := hHvb.2.2.2.2; omega
      have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hs2, Finset.mem_erase.mpr ⟨hs1, hsS'⟩⟩
      rw [addPairVCS_of_ne _ _ _ _ _ hs1 hs2,
        unionDisjoint_apply_of_fixed hdisj (Finset.mem_filter.mp hsS').2]
      have hle : p.rank s (μB.val s) ≤ (S.card - 1) + MI.card + T.card :=
        rank_le_bipartite_vcs p S ν T hT_sub hμB_acc hμB_pref hsT
      omega
    have hru2k1 := hrank_S' u huS'
    have hrw2k1 := hrank_S' w hwS'
    have hHuw : H.Adj u w := ⟨huS', hwS', huw_adj, by omega, by omega⟩
    rcases hv₀_star u w hHuw with rfl | rfl
    · have hmin := hb_min w (Finset.mem_filter.mpr ⟨hwS', hHuw⟩)
      rw [addPairVCS_left] at huw_u; omega
    · have hmin := hb_min u (Finset.mem_filter.mpr ⟨huS', hHuw.symm⟩)
      rw [addPairVCS_left] at huw_w; omega
  · -- Case 4: `H` is a triangle `{x 0, x 1, x 2}` — delegate to `vcs_triangle_case`.
    exact vcs_triangle_case p hk S hI_indep hS_eq ν hν_acc hν_good hν_max hν_noSS
      x hxS' (fun r ↦ (hxH r).2.2.1) (fun r ↦ (hxH r).2.2.2)
      (fun u hu v hv hadj h1 h2 ↦ hH_only u v ⟨hu, hv, hadj, h1, h2⟩)

/-- **Theorem 44b (`K(G) ≤ τ(G) - 2` for all `τ(G) ≥ 5`).** With no maximum-degree cap on `G`,
every finite simple graph admitting a vertex cover `S` of size `|S| ≥ 5` satisfies
`graphThreshold G ≤ S.card - 2`, strictly improving Theorem 38b (`τ(G) - 1`) by `1` for every
`τ(G) ≥ 5`. -/
theorem graphThreshold_le_vertexCover_sub_two [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (h5 : 5 ≤ S.card) :
    graphThreshold G ≤ S.card - 2 :=
  graphThreshold_le (by omega)
    (graphBound_of_vertexCover_le_add_two (k := S.card - 2) (by omega) S hI_indep (by omega))

/-- **Theorem 44c (`τ(G) ≤ 5 ⇒ K(G) ≤ 3`, upper half of exact `V(5) = 3`).** -/
theorem graphThreshold_le_three_of_vertexCover_le_five [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hS5 : S.card ≤ 5) :
    graphThreshold G ≤ 3 :=
  graphThreshold_le (by omega)
    (graphBound_of_vertexCover_le_add_two (k := 3) (by omega) S hI_indep (by omega))

/-- **Theorem 44d (`τ(G) ≤ 6 ⇒ K(G) ≤ 4`, upper half of exact `V(6) = 4`).** -/
theorem graphThreshold_le_four_of_vertexCover_le_six [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hS6 : S.card ≤ 6) :
    graphThreshold G ≤ 4 :=
  graphThreshold_le (by omega)
    (graphBound_of_vertexCover_le_add_two (k := 4) (by omega) S hI_indep (by omega))

/-- **Theorem 44e (`τ(G) ≤ 7 ⇒ K(G) ≤ 5`, upper half of exact `V(7) = 5`).** -/
theorem graphThreshold_le_five_of_vertexCover_le_seven [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hS7 : S.card ≤ 7) :
    graphThreshold G ≤ 5 :=
  graphThreshold_le (by omega)
    (graphBound_of_vertexCover_le_add_two (k := 5) (by omega) S hI_indep (by omega))

/-- **Theorem 44f (unrestricted-part complete multipartite `τ - 2` upper bound).** For any fixed
part `i₀ : Fin r` of completely unrestricted size `a i₀`, if `5 ≤ ∑ l ≠ i₀, a l`, then
`graphThreshold (completeMultipartite a) ≤ (∑ l ≠ i₀, a l) - 2`. -/
theorem graphThreshold_completeMultipartite_le_of_cover_sub_two {r : ℕ} (a : Fin r → ℕ)
    (i₀ : Fin r) (h5 : 5 ≤ ∑ l ∈ Finset.univ.erase i₀, a l) :
    graphThreshold (completeMultipartite a) ≤ (∑ l ∈ Finset.univ.erase i₀, a l) - 2 := by
  classical
  let S : Finset ((i : Fin r) × Fin (a i)) := Finset.univ.filter fun v ↦ v.1 ≠ i₀
  have hpart_card : ∀ l : Fin r,
      (Finset.univ.filter fun v : (i : Fin r) × Fin (a i) ↦ v.1 = l).card = a l := by
    intro l
    rw [← Fintype.card_fin (a l)]
    symm
    refine Finset.card_bij (fun x _ ↦ (⟨l, x⟩ : (i : Fin r) × Fin (a i))) ?_ ?_ ?_
    · intro x _; simp
    · intro x₁ _ x₂ _ h; exact eq_of_heq (Sigma.mk.inj h).2
    · intro y hy
      have h1 : y.1 = l := by simpa using hy
      rcases y with ⟨l', x⟩
      dsimp only at h1; subst h1
      exact ⟨x, Finset.mem_univ _, rfl⟩
  have hS_card : S.card = ∑ l ∈ Finset.univ.erase i₀, a l := by
    have hmap : S = (Finset.univ.erase i₀).biUnion
        (fun l ↦ Finset.univ.filter fun v : (i : Fin r) × Fin (a i) ↦ v.1 = l) := by
      ext v; simp [S]
    rw [hmap, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun l _ ↦ hpart_card l
    · intro l₁ _ l₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((by simpa using hv₁ : v.1 = l₁).symm.trans (by simpa using hv₂ : v.1 = l₂))
  have hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ (completeMultipartite a).Adj u v := by
    intro u hu v hv hadj
    have hu0 : u.1 = i₀ := by by_contra h; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv0 : v.1 = i₀ := by by_contra h; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact hadj (hu0.trans hv0.symm)
  rw [← hS_card]
  exact graphThreshold_le_vertexCover_sub_two S hI_indep (by omega)

end VertexCoverSubTwoMain

section CompleteSplitRelaxed

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Double-counting touching edges of `H` via ordered adjacent pairs outside `S`:
if every edge of `H` has both endpoints in `P` and `R = P \ S`, then
`2 * touchEdges H S + |{(u, v) ∈ R × R : H.Adj u v}| = |{(u, v) ∈ P × P : H.Adj u v}|`. -/
private lemma two_mul_touchEdges_add_outside (H : SimpleGraph α) [DecidableRel H.Adj]
    (P S : Finset α) (hHP : ∀ u v, H.Adj u v → u ∈ P ∧ v ∈ P) :
    2 * touchEdges H S + (((P \ S) ×ˢ (P \ S)).filter fun q ↦ H.Adj q.1 q.2).card =
      ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card := by
  classical
  let E_touch := H.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e
  let E_out := H.edgeFinset.filter fun e ↦ ¬ (∃ v ∈ S, v ∈ e)
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card
    (s := H.edgeFinset) (p := fun e ↦ ∃ v ∈ S, v ∈ e)
  have htwo_all : 2 * H.edgeFinset.card = ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card := by
    let Pairs := (P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2
    have hmap : ∀ e ∈ H.edgeFinset, (Pairs.filter fun q ↦ s(q.1, q.2) = e).card = 2 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he
        have hne : u ≠ v := H.ne_of_adj huv
        have hEq : Pairs.filter (fun q ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨(hHP a b huv).1, (hHP a b huv).2⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨(hHP b a huv).2, (hHP b a huv).1⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hEq, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Pairs) (t := H.edgeFinset)
      (f := fun q ↦ s(q.1, q.2)) (by
        intro q hq
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2)
    rw [hfib, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  have htwo_out : 2 * E_out.card = (((P \ S) ×ˢ (P \ S)).filter fun q ↦ H.Adj q.1 q.2).card := by
    let Pairs := ((P \ S) ×ˢ (P \ S)).filter fun q ↦ H.Adj q.1 q.2
    have hmap : ∀ e ∈ E_out, (Pairs.filter fun q ↦ s(q.1, q.2) = e).card = 2 := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := he.1
        have hne : u ≠ v := H.ne_of_adj huv
        have huS : u ∉ S := fun h ↦ he.2 ⟨u, h, by simp⟩
        have hvS : v ∉ S := fun h ↦ he.2 ⟨v, h, by simp⟩
        have hEq : Pairs.filter (fun q ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨⟨(hHP a b huv).1, huS⟩, ⟨(hHP a b huv).2, hvS⟩⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨⟨(hHP b a huv).2, hvS⟩, ⟨(hHP b a huv).1, huS⟩⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hEq, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Pairs) (t := E_out)
      (f := fun q ↦ s(q.1, q.2)) (by
        intro q hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff] at hq
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hq.2, ?_⟩
        rintro ⟨v, hvS, hve⟩
        simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hq.1.1.2 hvS
        · exact hq.1.2.2 hvS)
    rw [hfib, Finset.sum_congr rfl hmap, Finset.sum_const, smul_eq_mul, mul_comm]
  change E_touch.card + E_out.card = H.edgeFinset.card at hpart
  change 2 * E_touch.card + (((P \ S) ×ˢ (P \ S)).filter fun q ↦ H.Adj q.1 q.2).card = _
  omega

/-- Helper: degree of any vertex in `completeSplit t m`. -/
private lemma completeSplit_degree (t m : ℕ) (v : Fin t ⊕ Fin m) :
    (completeSplit t m).degree v = match v with
      | Sum.inl _ => t + m - 1
      | Sum.inr _ => t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    have hnb : (completeSplit t m).neighborFinset (Sum.inl i) = Finset.univ.erase (Sum.inl i) := by
      ext w; simp [SimpleGraph.mem_neighborFinset, completeSplit, ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  | inr j =>
    have hnb : (completeSplit t m).neighborFinset (Sum.inr j) =
        Finset.univ.image (Sum.inl : Fin t → Fin t ⊕ Fin m) := by
      ext w
      cases w with
      | inl i => simp [SimpleGraph.mem_neighborFinset, completeSplit]
      | inr j' => simp [SimpleGraph.mem_neighborFinset, completeSplit]
    rw [hnb, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `completeSplit`: `t₁ ≤ t₂` and `m₁ ≤ m₂` imply
`graphThreshold (completeSplit t₁ m₁) ≤ graphThreshold (completeSplit t₂ m₂)`. -/
private lemma graphThreshold_completeSplit_mono {t₁ t₂ m₁ m₂ : ℕ}
    (ht : t₁ ≤ t₂) (hm : m₁ ≤ m₂) :
    graphThreshold (completeSplit t₁ m₁) ≤ graphThreshold (completeSplit t₂ m₂) := by
  let f : Fin t₁ ⊕ Fin m₁ → Fin t₂ ⊕ Fin m₂ :=
    Sum.map (Fin.castLE ht) (Fin.castLE hm)
  have hf_inj : Function.Injective f := by
    intro u v h
    cases u <;> cases v <;> simp [f, Fin.ext_iff] at h ⊢ <;> exact h
  have hf_adj : ∀ u v, (completeSplit t₁ m₁).Adj u v → (completeSplit t₂ m₂).Adj (f u) (f v) := by
    intro u v ⟨hne, hlr⟩
    refine ⟨fun h ↦ hne (hf_inj h), ?_⟩
    cases u <;> cases v <;> simp [f] at hlr ⊢
  set j := graphThreshold (completeSplit t₂ m₂)
  have hj_pos : 1 ≤ j := (graphThreshold_spec (completeSplit t₂ m₂)).1
  have hj_gb : GraphBound (completeSplit t₂ m₂) j := (graphThreshold_spec (completeSplit t₂ m₂)).2
  exact graphThreshold_le hj_pos (hj_gb.of_injective f hf_inj hf_adj)

/-- Pure arithmetic core of Theorem 44g's Hakimi cut condition on `completeSplit (p + 3) p`. -/
private lemma completeSplit_cut_arith {p k s y' z' mR touch E_out : ℕ}
    (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkp : k ≤ p) (h4k : 4 * k ≤ 3 * p + 4) (h4k_ge : 3 * p + 1 ≤ 4 * k)
    (hy'_le : y' ≤ p) (hsum : y' + z' + s = 2 * p)
    (hmR : y' + z' ≤ p + mR)
    (hE_out : E_out + 2 * mR = y' * (y' - 1) + 2 * y' * z')
    (htouch : 2 * touch + E_out = 3 * p * (p - 1)) :
    s * (k - 1) ≤ touch + 3 * min (2 * p + 2 - 2 * k) s := by
  by_cases hsp : s ≤ p
  · have htouch_ge : 2 * (s * (p - 1)) ≤ 2 * touch := by
      have hy_ge : (p - y') * (p - y') + (p - y') * (2 * p - 2 * s) ≥ p - y' := by
        cases p - y' with
        | zero => simp
        | succ m => nlinarith
      by_cases hy0 : y' = 0
      · subst hy0; simp at hE_out hsum hmR; zify [hp] at htouch hsum hmR hE_out ⊢; nlinarith
      · have hy1 : 1 ≤ y' := Nat.pos_of_ne_zero hy0
        zify [hp, hy1, hy'_le, hsp, show 2 * s ≤ 2 * p by omega] at htouch hE_out hmR hsum hy_ge ⊢
        nlinarith
    have hmul : s * (k - 1) ≤ s * (p - 1) := Nat.mul_le_mul_left s (by omega)
    omega
  · by_cases hp1 : p = 1
    · subst hp1; have : k = 1 := by omega
      rw [this]; simp
    have h2k_ge : p + 2 ≤ 2 * k := by omega
    have hmin_eq : min (2 * p + 2 - 2 * k) s = 2 * p + 2 - 2 * k := min_eq_left (by omega)
    rw [hmin_eq]
    obtain ⟨q, hq_eq⟩ : ∃ q, y' + z' = q := ⟨y' + z', rfl⟩
    have hqs : q + s = 2 * p := by omega
    have hq_lt : q < p := by omega
    have hrem_le : y' * (y' - 1) + 2 * y' * z' ≤ q * (q - 1) := by
      have hqy : y' ≤ q := by omega
      have hdiff : (q - y') * (q - y') ≥ q - y' := by
        cases q - y' with
        | zero => simp
        | succ n => nlinarith
      by_cases hy0 : y' = 0
      · subst hy0; simp
      · have hy1 : 1 ≤ y' := Nat.pos_of_ne_zero hy0
        have hq1 : 1 ≤ q := by omega
        zify [hy1, hq1, hqy] at hdiff hq_eq ⊢
        nlinarith
    have hqle : q * (q - 1) ≤ 3 * p * (p - 1) := by
      have h1 : q * (q - 1) ≤ p * (p - 1) := Nat.mul_le_mul (le_of_lt hq_lt) (by omega)
      calc q * (q - 1) ≤ p * (p - 1) := h1
        _ ≤ 3 * (p * (p - 1)) := by omega
        _ = 3 * p * (p - 1) := by ring
    have h2touch : 3 * p * (p - 1) - q * (q - 1) ≤ 2 * touch := by omega
    have hpoly : 2 * (s * (k - 1)) ≤ 3 * p * (p - 1) - q * (q - 1) + 2 * (3 * (2 * p + 2 - 2 * k)) := by
      by_cases hq0 : q = 0
      · subst hq0; simp at hqs hqle ⊢
        zify [hp, hk1, show 2 * k ≤ 2 * p + 2 by omega] at hqs h4k ⊢
        have hterm1 : 0 ≤ ((p : ℤ) + 3) * (3 * (p : ℤ) + 4 - 4 * (k : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have hfac :
            3 * (p : ℤ) * ((p : ℤ) - 1) + 2 * (3 * (2 * (p : ℤ) + 2 - 2 * (k : ℤ))) -
              2 * ((s : ℤ) * ((k : ℤ) - 1)) =
            ((p : ℤ) + 3) * (3 * (p : ℤ) + 4 - 4 * (k : ℤ)) := by
          rw [hqs]; ring
        linarith only [hfac, hterm1]
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        zify [hp, hk1, hq1, hqle, show 2 * k ≤ 2 * p + 2 by omega] at hqs h4k hq_lt h2k_ge ⊢
        have hfac :
            3 * (p : ℤ) * ((p : ℤ) - 1) - (q : ℤ) * ((q : ℤ) - 1) +
              2 * (3 * (2 * (p : ℤ) + 2 - 2 * (k : ℤ))) -
              2 * ((s : ℤ) * ((k : ℤ) - 1)) =
            ((p : ℤ) + 3) * (3 * (p : ℤ) + 4 - 4 * (k : ℤ)) +
              (q : ℤ) * (2 * (k : ℤ) - 1 - (q : ℤ)) := by
          have hs_z : (s : ℤ) = 2 * (p : ℤ) - (q : ℤ) := by omega
          rw [hs_z]; ring
        have hterm1 : 0 ≤ ((p : ℤ) + 3) * (3 * (p : ℤ) + 4 - 4 * (k : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have hterm2 : 0 ≤ (q : ℤ) * (2 * (k : ℤ) - 1 - (q : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        linarith only [hfac, hterm1, hterm2]
    omega

/-- **Theorem 44g (sharp `3/4` complete-split lower bound via Relaxed Lemma O).**
For every `p ≥ 1`, `K(completeSplit (p + 3) p) ≥ (3 * p + 4) / 4 + 1`. -/
theorem graphThreshold_completeSplit_ge_relaxed {p : ℕ} (hp : 1 ≤ p) :
    (3 * p + 4) / 4 + 1 ≤ graphThreshold (completeSplit (p + 3) p) := by
  classical
  set k : ℕ := (3 * p + 4) / 4
  have hk1 : 1 ≤ k := by omega
  have hkp : k ≤ p := by omega
  have h4k : 4 * k ≤ 3 * p + 4 := by omega
  let G := completeSplit (p + 3) p
  let b : Fin 3 → Fin (p + 3) ⊕ Fin p := fun r ↦ Sum.inl ⟨r.val, by omega⟩
  have hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)) := by
    intro r
    refine ⟨?_, Or.inl rfl⟩
    intro h
    have hval : r.val = (r + 1).val := by simpa [b] using h
    have : r = r + 1 := Fin.ext hval
    exact fin3_ne_add1_vcs r this
  have hb_deg : ∀ r : Fin 3, G.degree (b r) = 2 * p + 2 := by
    intro r; simp only [G, completeSplit_degree, b]; omega
  let mate : Fin (p + 3) ⊕ Fin p → Fin (p + 3) ⊕ Fin p
    | Sum.inl i => if h : 3 ≤ i.val then Sum.inr ⟨i.val - 3, by omega⟩ else Sum.inl i
    | Sum.inr j => Sum.inl ⟨j.val + 3, by omega⟩
  have hpad_iff : ∀ x : Fin (p + 3) ⊕ Fin p, (∀ r : Fin 3, x ≠ b r) ↔
      (∃ i : Fin (p + 3), x = Sum.inl i ∧ 3 ≤ i.val) ∨ (∃ j : Fin p, x = Sum.inr j) := by
    intro x; cases x with
    | inl i =>
      constructor
      · intro h; left; refine ⟨i, rfl, ?_⟩
        by_contra hlt; push_neg at hlt
        exact h ⟨i.val, hlt⟩ (by simp [b])
      · rintro (⟨i', hi', h3⟩ | ⟨j, hj⟩)
        · cases hi'; intro r hr; have := congrArg (fun z ↦ match z with | Sum.inl u => u.val | Sum.inr _ => 0) hr
          simp [b] at this; omega
        · cases hj
    | inr j =>
      constructor
      · intro _; right; exact ⟨j, rfl⟩
      · intro _ r hr; cases hr
  have hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r := by
    intro x hx r
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · simp [mate, hi, b]
    · simp only [mate, b, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
  have hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x := by
    intro x hx
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · simp only [mate, dif_pos hi, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp only [mate, show 3 ≤ j.val + 3 by omega, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
  have hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x) := by
    intro x hx
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · simp [G, completeSplit, mate, hi]
    · simp [G, completeSplit, mate]
  refine graphThreshold_ge_of_triangle_pad_matching_cut hk1 b hb_adj
    (fun r ↦ by rw [hb_deg r]; omega) mate hm_pad hm_inv hm_adj ?_
  intro S hS_pad
  let H : SimpleGraph (Fin (p + 3) ⊕ Fin p) :=
    { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  let P : Finset (Fin (p + 3) ⊕ Fin p) := Finset.univ.filter fun x ↦ ∀ r : Fin 3, x ≠ b r
  have hS_sub : S ⊆ P := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_pad x hx⟩
  -- Every `x ∈ S` is adjacent to every `b r`.
  have hdon_card : ∀ r : Fin 3, (S.filter fun x ↦ G.Adj (b r) x).card = S.card := by
    intro r
    have hEq : S.filter (fun x ↦ G.Adj (b r) x) = S := by
      rw [Finset.filter_eq_self]
      intro x hx
      exact ⟨(hS_pad x hx r).symm, Or.inl rfl⟩
    rw [hEq]
  have hdon_sum : ∑ r : Fin 3, min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card =
      3 * min (2 * p + 2 - 2 * k) S.card := by
    simp only [hb_deg, hdon_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hdon_sum]
  -- Count ordered pairs of `H` inside any `A ⊆ P` via `A_Y = A ∩ Y`, `A_Z = A ∩ Z`, and mate pairs inside `A`.
  let Y : Finset (Fin (p + 3) ⊕ Fin p) := P.filter fun x ↦ x.isLeft = true
  let Z : Finset (Fin (p + 3) ⊕ Fin p) := P.filter fun x ↦ ¬ (x.isLeft = true)
  have hY_card : Y.card = p := by
    calc Y.card = (Finset.univ : Finset (Fin p)).card := by
          symm
          refine Finset.card_bij (fun j : Fin p ↦ fun _ ↦ (Sum.inl ⟨j.val + 3, by omega⟩ : Fin (p + 3) ⊕ Fin p))
            (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun x hx ↦ ?_)
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, fun r hr ↦ ?_⟩, rfl⟩
            simp only [b, Sum.inl.injEq, Fin.ext_iff] at hr; omega
          · simp only [Sum.inl.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega)
          · rw [Finset.mem_filter, Finset.mem_filter] at hx
            rcases (hpad_iff x).mp hx.1.2 with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
            · refine ⟨⟨i.val - 3, by omega⟩, Finset.mem_univ _, ?_⟩
              simp only [Sum.inl.injEq, Fin.ext_iff]; omega
            · simp at hx
      _ = p := by simp
  have hZ_card : Z.card = p := by
    calc Z.card = (Finset.univ : Finset (Fin p)).card := by
          symm
          refine Finset.card_bij (fun j : Fin p ↦ fun _ ↦ (Sum.inr j : Fin (p + 3) ⊕ Fin p))
            (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ Sum.inr_injective h) (fun x hx ↦ ?_)
          · rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, fun r hr ↦ by cases hr⟩, by simp⟩
          · rw [Finset.mem_filter, Finset.mem_filter] at hx
            cases x with
            | inl i => simp at hx
            | inr j => exact ⟨j, Finset.mem_univ _, rfl⟩
      _ = p := by simp
  have hP_card : P.card = 2 * p := by
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card (s := P) (p := fun x ↦ x.isLeft = true)
    change Y.card + Z.card = P.card at hsp; omega
  -- Exact count of ordered `H`-adjacent pairs in any `A ⊆ P`:
  -- `|{(u,v) ∈ A × A : H.Adj u v}| + 2 * |{j : Fin p | y_j ∈ A ∧ z_j ∈ A}| = aY*(aY - 1) + 2 * aY * aZ`.
  have hcount : ∀ A : Finset (Fin (p + 3) ⊕ Fin p), A ⊆ P →
      ((A ×ˢ A).filter fun q ↦ H.Adj q.1 q.2).card +
        2 * (Finset.univ.filter fun j : Fin p ↦
          Sum.inl ⟨j.val + 3, by omega⟩ ∈ A ∧ Sum.inr j ∈ A).card =
      (A.filter fun x ↦ x.isLeft = true).card * ((A.filter fun x ↦ x.isLeft = true).card - 1) +
        2 * (A.filter fun x ↦ x.isLeft = true).card * (A.filter fun x ↦ ¬ (x.isLeft = true)).card := by
    intro A hAP
    let AY := A.filter fun x ↦ x.isLeft = true
    let AZ := A.filter fun x ↦ ¬ (x.isLeft = true)
    let All := (A ×ˢ A).filter fun q ↦ G.Adj q.1 q.2
    let M := (A ×ˢ A).filter fun q ↦ G.Adj q.1 q.2 ∧ q.2 = mate q.1
    have hpart_all : ((A ×ˢ A).filter fun q ↦ H.Adj q.1 q.2).card + M.card = All.card := by
      have h1 : (A ×ˢ A).filter (fun q ↦ H.Adj q.1 q.2) = All.filter (fun q ↦ ¬ q.2 = mate q.1) := by
        ext ⟨u, v⟩
        simp only [All, H, Finset.mem_filter, Finset.mem_product, ne_eq]
        constructor
        · rintro ⟨⟨hu, hv⟩, _, _, hadj, hnm⟩; exact ⟨⟨⟨hu, hv⟩, hadj⟩, hnm⟩
        · rintro ⟨⟨⟨hu, hv⟩, hadj⟩, hnm⟩
          exact ⟨⟨hu, hv⟩, (Finset.mem_filter.mp (hAP hu)).2, (Finset.mem_filter.mp (hAP hv)).2, hadj, hnm⟩
      have h2 : M = All.filter (fun q ↦ q.2 = mate q.1) := by
        ext ⟨u, v⟩; simp [M, All, and_assoc]
      rw [h1, h2, add_comm]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := All) (p := fun q ↦ q.2 = mate q.1)
    -- `All` is the disjoint union of `(AY ×ˢ AY).offDiag`, `AY ×ˢ AZ`, and `AZ ×ˢ AY`.
    have hAll_eq : All = AY.offDiag ∪ (AY ×ˢ AZ ∪ AZ ×ˢ AY) := by
      ext ⟨u, v⟩
      simp only [All, AY, AZ, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_offDiag, G, completeSplit]
      cases u <;> cases v <;> (simp; try tauto)
    have hAll_card : All.card = AY.card * (AY.card - 1) + 2 * AY.card * AZ.card := by
      rw [hAll_eq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rw [Finset.offDiag_card, Finset.card_product, Finset.card_product]
        have : AY.card * AY.card - AY.card = AY.card * (AY.card - 1) := by
          cases AY.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        rw [this]; ring
      · rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
        simp only [AY, AZ, Finset.mem_product, Finset.mem_filter] at h1 h2
        exact h2.1.2 h1.1.2
      · rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
        simp only [AY, AZ, Finset.mem_offDiag, Finset.mem_union, Finset.mem_product, Finset.mem_filter] at h1 h2
        rcases h2 with ⟨_, h2b⟩ | ⟨h2a, _⟩
        · exact h2b.2 h1.2.1.2
        · exact h2a.2 h1.1.2
    -- `M` has size `2 * |{j | y_j ∈ A ∧ z_j ∈ A}|`.
    let J := Finset.univ.filter fun j : Fin p ↦ Sum.inl ⟨j.val + 3, by omega⟩ ∈ A ∧ Sum.inr j ∈ A
    have hM_card : M.card = 2 * J.card := by
      have hM_eq : M = J.image (fun j ↦ (Sum.inl ⟨j.val + 3, by omega⟩, Sum.inr j)) ∪
          J.image (fun j ↦ (Sum.inr j, Sum.inl ⟨j.val + 3, by omega⟩)) := by
        ext ⟨u, v⟩
        simp only [M, J, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, hadj, hmv⟩
          rcases (hpad_iff u).mp (Finset.mem_filter.mp (hAP hu)).2 with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
          · left; refine ⟨⟨i.val - 3, by omega⟩, ⟨?_, ?_⟩, ?_, ?_⟩
            · convert hu using 2; ext; simp; omega
            · simp only [mate, dif_pos hi] at hmv; rw [← hmv]; exact hv
            · simp only [Sum.inl.injEq, Fin.ext_iff]; omega
            · simp only [mate, dif_pos hi] at hmv; exact hmv.symm
          · right; refine ⟨j, ⟨?_, hu⟩, rfl, ?_⟩
            · simp only [mate] at hmv; rw [← hmv]; exact hv
            · simp only [mate] at hmv; exact hmv.symm
        · rintro (⟨j, ⟨hy, hz⟩, rfl, rfl⟩ | ⟨j, ⟨hy, hz⟩, rfl, rfl⟩)
          · refine ⟨⟨hy, hz⟩, by simp [G, completeSplit], ?_⟩
            simp only [mate, show 3 ≤ j.val + 3 by omega, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]; omega
          · refine ⟨⟨hz, hy⟩, by simp [G, completeSplit], by simp [mate]⟩
      rw [hM_eq, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective]
      · omega
      · intro j₁ j₂ h; exact Sum.inr_injective (Prod.mk.inj h).1
      · intro j₁ j₂ h; exact Sum.inr_injective (Prod.mk.inj h).2
      · rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, h, _⟩; cases h
    rw [hM_card, hAll_card] at hpart_all
    exact hpart_all
  -- Instantiate `hcount` on `P` and on `R = P \ S`.
  have hP_pairs : ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card = 3 * p * (p - 1) := by
    have hc := hcount P (Finset.Subset.refl _)
    have hJP : (Finset.univ.filter fun j : Fin p ↦
        Sum.inl ⟨j.val + 3, by omega⟩ ∈ P ∧ Sum.inr j ∈ P).card = p := by
      have hEq : (Finset.univ.filter fun j : Fin p ↦
          Sum.inl ⟨j.val + 3, by omega⟩ ∈ P ∧ Sum.inr j ∈ P) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ by cases hr⟩
        simp only [b, Sum.inl.injEq, Fin.ext_iff] at hr; omega
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    change ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card + 2 * _ = Y.card * (Y.card - 1) + 2 * Y.card * Z.card at hc
    rw [hJP, hY_card, hZ_card] at hc
    have : p * (p - 1) + 2 * p * p = 3 * p * (p - 1) + 2 * p := by
      cases p with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega
  set R : Finset (Fin (p + 3) ⊕ Fin p) := P \ S
  have hR_sub : R ⊆ P := Finset.sdiff_subset
  have hR_card : R.card + S.card = 2 * p := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    change R.card + S.card = P.card at h1; omega
  have hR_split := Finset.filter_card_add_filter_neg_card_eq_card (s := R) (p := fun x ↦ x.isLeft = true)
  set y' : ℕ := (R.filter fun x ↦ x.isLeft = true).card
  set z' : ℕ := (R.filter fun x ↦ ¬ (x.isLeft = true)).card
  have hy'_le : y' ≤ p := by
    rw [← hY_card]; exact Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨hR_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hz'_le : z' ≤ p := by
    rw [← hZ_card]; exact Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨hR_sub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  set mR : ℕ := (Finset.univ.filter fun j : Fin p ↦
    Sum.inl ⟨j.val + 3, by omega⟩ ∈ R ∧ Sum.inr j ∈ R).card
  -- Inclusion-exclusion on `Fin p`: `y' + z' ≤ p + mR`.
  have hmR_ge : y' + z' ≤ p + mR := by
    let JY : Finset (Fin p) := Finset.univ.filter fun j ↦ Sum.inl ⟨j.val + 3, by omega⟩ ∈ R
    let JZ : Finset (Fin p) := Finset.univ.filter fun j ↦ Sum.inr j ∈ R
    have hJY : JY.card = y' := by
      refine Finset.card_bij (fun j _ ↦ (Sum.inl ⟨j.val + 3, by omega⟩ : Fin (p + 3) ⊕ Fin p))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
        (fun j₁ _ j₂ _ h ↦ by simp only [Sum.inl.injEq, Fin.ext_iff] at h; exact Fin.ext (by omega))
        (fun x hx ↦ ?_)
      rw [Finset.mem_filter] at hx
      rcases (hpad_iff x).mp (Finset.mem_filter.mp (hR_sub hx.1)).2 with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
      · refine ⟨⟨i.val - 3, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hx.1 using 2; ext; simp; omega
        · simp only [Sum.inl.injEq, Fin.ext_iff]; omega
      · simp at hx
    have hJZ : JZ.card = z' := by
      refine Finset.card_bij (fun j _ ↦ (Sum.inr j : Fin (p + 3) ⊕ Fin p))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by simp⟩)
        (fun j₁ _ j₂ _ h ↦ Sum.inr_injective h) (fun x hx ↦ ?_)
      rw [Finset.mem_filter] at hx
      cases x with
      | inl i => simp at hx
      | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
    have hJinter : (JY ∩ JZ).card = mR := by
      congr 1; ext j; simp [JY, JZ]
    have hunion : (JY ∪ JZ).card ≤ p := by
      calc (JY ∪ JZ).card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
        _ = p := by simp
    have hiu := Finset.card_union_add_card_inter JY JZ
    omega
  have hR_pairs := hcount R hR_sub
  change ((R ×ˢ R).filter fun q ↦ H.Adj q.1 q.2).card + 2 * mR = y' * (y' - 1) + 2 * y' * z' at hR_pairs
  have htouch := two_mul_touchEdges_add_outside H P S (fun u v h ↦
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩)
  change 2 * touchEdges H S + ((R ×ˢ R).filter fun q ↦ H.Adj q.1 q.2).card =
    ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card at htouch
  rw [hP_pairs] at htouch
  exact completeSplit_cut_arith hp hk1 hkp h4k (by omega) hy'_le (by omega) hmR_ge hR_pairs htouch

/-- **Theorem 44h (monotonicity form of the sharp `3/4` complete-split lower bound).**
For every `t ≥ 4` and `m ≥ t - 3`, `(3 * t - 1) / 4 ≤ graphThreshold (completeSplit t m)`,
strictly improving Theorem 36e's `(3 * t - 4) / 4` by `1` whenever `t ≡ 1, 2, 3 (mod 4)`. -/
theorem graphThreshold_completeSplit_ge_of_clique_relaxed {t m : ℕ} (ht : 4 ≤ t) (hm : t - 3 ≤ m) :
    (3 * t - 1) / 4 ≤ graphThreshold (completeSplit t m) := by
  have hbase := graphThreshold_completeSplit_ge_relaxed (p := t - 3) (by omega)
  have hmono := graphThreshold_completeSplit_mono (t₁ := t - 3 + 3) (t₂ := t) (m₁ := t - 3) (m₂ := m)
    (by omega) hm
  have hval : (3 * (t - 3) + 4) / 4 + 1 = (3 * t - 1) / 4 := by omega
  omega

/-- **Theorem 44i (sharpened `3/4` lower bound on the vertex-cover threshold function `V(τ)`).**
For every `t ≥ 4`, there exists a finite simple graph admitting a vertex cover `S` of exact size `t`
with `(3 * t - 1) / 4 ≤ graphThreshold G`. -/
theorem exists_vertexCover_graphThreshold_ge_relaxed {t : ℕ} (ht : 4 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = t ∧ (3 * t - 1) / 4 ≤ graphThreshold G := by
  refine ⟨Fin t ⊕ Fin (t - 3), inferInstance, inferInstance,
    completeSplit t (t - 3), inferInstance, Finset.univ.image Sum.inl, ?_, ?_,
    graphThreshold_completeSplit_ge_of_clique_relaxed ht le_rfl⟩
  · intro u hu v hv hadj
    cases u with
    | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    | inr i =>
      cases v with
      | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      | inr j => exact absurd hadj.2 (by simp)
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

/-- Pure arithmetic core of Relaxed Lemma O on `completeSplit (3 + a + 2c) a` for `1 ≤ a ≤ 4`. -/
private lemma completeSplit_small_indep_arith {a k s w m2 touch E_out : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hka : a ≤ k)
    (hs1 : 1 ≤ s) (hws : w + s = 2 * k)
    (hm2_ge : w ≤ m2 + s)
    (hE_le : E_out + m2 ≤ w * (w - 1))
    (htouch : 2 * touch + E_out + a * (a - 1) + 2 * k = 2 * k * (2 * k - 1)) :
    s * (k - 1) ≤ touch + 3 * min 2 s := by
  have ha12 : a * (a - 1) ≤ 12 := by
    interval_cases a <;> norm_num
  have hmin_ge : 2 * (s * (k - 1)) ≤ 2 * touch + 2 * (3 * min 2 s) := by
    have hk1 : 1 ≤ k := by omega
    have h2k1 : 1 ≤ 2 * k := by omega
    by_cases hs2 : s = 1
    · subst hs2
      have hmin1 : min 2 1 = 1 := rfl
      rw [hmin1]
      have hw1 : 1 ≤ w := by omega
      have ha4_k : a * (a - 1) ≤ 2 * k + 4 := by
        interval_cases a <;> omega
      zify [hk1, h2k1, hw1] at hws hm2_ge hE_le htouch ha4_k ⊢
      have hw_z : (w : ℤ) = 2 * (k : ℤ) - 1 := by omega
      rw [hw_z] at hE_le hm2_ge
      linarith
    · have hs_ge2 : 2 ≤ s := by omega
      have hmin2 : min 2 s = 2 := min_eq_left hs_ge2
      rw [hmin2]
      by_cases hw0 : w = 0
      · subst hw0
        simp at hws hE_le
        rcases hE_le with ⟨hE0, _⟩
        rw [hE0] at htouch
        zify [hk1, h2k1] at hws htouch ha12 ⊢
        have hs_z : (s : ℤ) = 2 * (k : ℤ) := by omega
        rw [hs_z]
        linarith
      · have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
        zify [hk1, h2k1, hw1] at hws hm2_ge hE_le htouch ha12 hs_ge2 ⊢
        have hw_z : (w : ℤ) = 2 * (k : ℤ) - (s : ℤ) := by omega
        rw [hw_z] at hE_le hm2_ge
        by_cases hsk : (s : ℤ) ≤ (k : ℤ)
        · have hprod : 0 ≤ (s : ℤ) * (2 * (k : ℤ) - (s : ℤ) - 1) :=
            mul_nonneg (by omega) (by omega)
          have hlin :
              2 * (k : ℤ) * (2 * (k : ℤ) - 1) - (2 * (k : ℤ) - (s : ℤ)) * (2 * (k : ℤ) - (s : ℤ) - 1) -
                2 * (k : ℤ) + (2 * (k : ℤ) - 2 * (s : ℤ)) - 2 * ((s : ℤ) * ((k : ℤ) - 1)) =
              (s : ℤ) * (2 * (k : ℤ) - (s : ℤ) - 1) := by ring
          linarith
        · have hprod : 0 ≤ (2 * (k : ℤ) - (s : ℤ)) * ((s : ℤ) - 1) :=
            mul_nonneg (by omega) (by omega)
          have hlin :
              2 * (k : ℤ) * (2 * (k : ℤ) - 1) - (2 * (k : ℤ) - (s : ℤ)) * (2 * (k : ℤ) - (s : ℤ) - 1) -
                2 * (k : ℤ) - 2 * ((s : ℤ) * ((k : ℤ) - 1)) =
              (2 * (k : ℤ) - (s : ℤ)) * ((s : ℤ) - 1) := by ring
          linarith
  omega

/-- Helper: Relaxed Lemma O lower bound `a + c + 1 ≤ graphThreshold (completeSplit (3 + a + 2c) a)`
for `1 ≤ a ≤ 4` and any `c : ℕ`. -/
private lemma graphThreshold_completeSplit_ge_small_indep {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (c : ℕ) :
    a + c + 1 ≤ graphThreshold (completeSplit (3 + a + 2 * c) a) := by
  classical
  set k : ℕ := a + c
  set t : ℕ := 3 + a + 2 * c
  have hk1 : 1 ≤ k := by omega
  let G := completeSplit t a
  let b : Fin 3 → Fin t ⊕ Fin a := fun r ↦ Sum.inl ⟨r.val, by omega⟩
  have hb_adj : ∀ r : Fin 3, G.Adj (b r) (b (r + 1)) := by
    intro r; refine ⟨?_, Or.inl rfl⟩
    intro h; exact fin3_ne_add1_vcs r (Fin.ext (by simpa [b] using h))
  have hb_deg : ∀ r : Fin 3, G.degree (b r) = 2 * k + 2 := by
    intro r; simp only [G, completeSplit_degree, b]; omega
  let mate : Fin t ⊕ Fin a → Fin t ⊕ Fin a
    | Sum.inl i =>
      if h1 : 3 ≤ i.val ∧ i.val < 3 + 2 * c then
        if (i.val - 3) % 2 = 0 then Sum.inl ⟨i.val + 1, by omega⟩
        else Sum.inl ⟨i.val - 1, by omega⟩
      else if h2 : 3 + 2 * c ≤ i.val then
        Sum.inr ⟨i.val - (3 + 2 * c), by omega⟩
      else Sum.inl i
    | Sum.inr j => Sum.inl ⟨3 + 2 * c + j.val, by omega⟩
  have hpad_iff : ∀ x : Fin t ⊕ Fin a, (∀ r : Fin 3, x ≠ b r) ↔
      (∃ i : Fin t, x = Sum.inl i ∧ 3 ≤ i.val) ∨ (∃ j : Fin a, x = Sum.inr j) := by
    intro x; cases x with
    | inl i =>
      constructor
      · intro h; left; refine ⟨i, rfl, ?_⟩
        by_contra hlt; push_neg at hlt
        exact h ⟨i.val, hlt⟩ (by simp [b])
      · rintro (⟨i', hi', h3⟩ | ⟨j, hj⟩)
        · cases hi'; intro r hr
          have := congrArg (fun z ↦ match z with | Sum.inl u => u.val | Sum.inr _ => 0) hr
          simp [b] at this; omega
        · cases hj
    | inr j =>
      constructor
      · intro _; right; exact ⟨j, rfl⟩
      · intro _ r hr; cases hr
  have hm_pad : ∀ x, (∀ r, x ≠ b r) → ∀ r, mate x ≠ b r := by
    intro x hx r
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · dsimp only [mate]
      split_ifs with h1 hmod h2
      · simp only [b, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [b, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp [b]
      · omega
    · simp only [mate, b, ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
  have hm_inv : ∀ x, (∀ r, x ≠ b r) → mate (mate x) = x := by
    intro x hx
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · dsimp only [mate]
      split_ifs with h1 hmod h2
      · have h1' : 3 ≤ i.val + 1 ∧ i.val + 1 < 3 + 2 * c := by omega
        have hmod' : ¬ (i.val + 1 - 3) % 2 = 0 := by omega
        simp only [dif_pos h1', if_neg hmod', Sum.inl.injEq, Fin.ext_iff]; omega
      · have h1' : 3 ≤ i.val - 1 ∧ i.val - 1 < 3 + 2 * c := by omega
        have hmod' : (i.val - 1 - 3) % 2 = 0 := by omega
        simp only [dif_pos h1', if_pos hmod', Sum.inl.injEq, Fin.ext_iff]; omega
      · simp only [Sum.inl.injEq, Fin.ext_iff]; omega
      · omega
    · dsimp only [mate]
      have h1' : ¬ (3 ≤ 3 + 2 * c + j.val ∧ 3 + 2 * c + j.val < 3 + 2 * c) := by omega
      have h2' : 3 + 2 * c ≤ 3 + 2 * c + j.val := by omega
      simp only [dif_neg h1', dif_pos h2', Sum.inr.injEq, Fin.ext_iff]; omega
  have hm_adj : ∀ x, (∀ r, x ≠ b r) → G.Adj x (mate x) := by
    intro x hx
    rcases (hpad_iff x).mp hx with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · dsimp only [mate]
      split_ifs with h1 hmod h2
      · refine ⟨?_, Or.inl rfl⟩; simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
      · refine ⟨?_, Or.inl rfl⟩; simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]; omega
      · simp [G, completeSplit]
      · omega
    · simp [G, completeSplit, mate]
  refine graphThreshold_ge_of_triangle_pad_matching_cut hk1 b hb_adj
    (fun r ↦ by rw [hb_deg r]; omega) mate hm_pad hm_inv hm_adj ?_
  intro S hS_pad
  by_cases hS0 : S.card = 0
  · simp [hS0]
  have hs1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
  let H : SimpleGraph (Fin t ⊕ Fin a) :=
    { Adj := fun x y ↦ (∀ r, x ≠ b r) ∧ (∀ r, y ≠ b r) ∧ G.Adj x y ∧ y ≠ mate x
      symm := fun x y ⟨hx, hy, hadj, hnm⟩ ↦
        ⟨hy, hx, hadj.symm, fun h ↦ hnm (by rw [h, hm_inv y hy])⟩
      loopless := fun x ⟨_, _, hadj, _⟩ ↦ G.loopless x hadj }
  let P : Finset (Fin t ⊕ Fin a) := Finset.univ.filter fun x ↦ ∀ r : Fin 3, x ≠ b r
  have hS_sub : S ⊆ P := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_pad x hx⟩
  have hdon_card : ∀ r : Fin 3, (S.filter fun x ↦ G.Adj (b r) x).card = S.card := by
    intro r
    rw [Finset.filter_eq_self.mpr fun x hx ↦ ⟨(hS_pad x hx r).symm, Or.inl rfl⟩]
  have hdon_sum : ∑ r : Fin 3, min (G.degree (b r) - 2 * k) (S.filter fun x ↦ G.Adj (b r) x).card =
      3 * min 2 S.card := by
    have hcap : ∀ r : Fin 3, G.degree (b r) - 2 * k = 2 := fun r ↦ by rw [hb_deg r]; omega
    simp only [hcap, hdon_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hdon_sum]
  -- Card of `P` is `2 * k` (`|V| - 3 = (t + a) - 3 = 2k`).
  have hP_card : P.card = 2 * k := by
    have hB : (Finset.univ.filter fun x : Fin t ⊕ Fin a ↦ ¬ ∀ r : Fin 3, x ≠ b r) =
        Finset.univ.image b := by
      ext x; simp [eq_comm]
    have hb_inj : Function.Injective b := by
      intro r₁ r₂ h
      have := congrArg (fun z ↦ match z with | Sum.inl u => u.val | Sum.inr _ => 0) h
      exact Fin.ext (by simpa [b] using this)
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin t ⊕ Fin a))) (p := fun x ↦ ∀ r : Fin 3, x ≠ b r)
    rw [hB, Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin] at hsp
    have htot : (Finset.univ : Finset (Fin t ⊕ Fin a)).card = t + a := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    change P.card + 3 = (Finset.univ : Finset (Fin t ⊕ Fin a)).card at hsp
    omega
  -- Exact count of ordered `H`-adjacent pairs in `P`: `|H-pairs(P)| + a*(a-1) + 2*k = 2k*(2k - 1)`.
  let Z : Finset (Fin t ⊕ Fin a) := Finset.univ.image Sum.inr
  have hZ_card : Z.card = a := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hP_pairs : ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card + a * (a - 1) + 2 * k =
      2 * k * (2 * k - 1) := by
    let MP : Finset ((Fin t ⊕ Fin a) × (Fin t ⊕ Fin a)) := P.image fun u ↦ (u, mate u)
    have hMP_card : MP.card = 2 * k := by
      rw [Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ (Prod.mk.inj h).1), hP_card]
    have hZoff_card : Z.offDiag.card = a * (a - 1) := by
      rw [Finset.offDiag_card, hZ_card]
      cases a with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    have hPoff_card : P.offDiag.card = 2 * k * (2 * k - 1) := by
      rw [Finset.offDiag_card, hP_card]
      cases h2k : 2 * k with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    have hEq : P.offDiag = ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2) ∪ (Z.offDiag ∪ MP) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        MP, Z, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, H, G, completeSplit]
      constructor
      · rintro ⟨huP, hvP, hne⟩
        by_cases hmv : v = mate u
        · right; right; exact ⟨u, huP, rfl, hmv.symm⟩
        · cases u with
          | inl i => left; exact ⟨⟨huP, hvP⟩, (Finset.mem_filter.mp huP).2, (Finset.mem_filter.mp hvP).2, ⟨hne, Or.inl rfl⟩, hmv⟩
          | inr i =>
            cases v with
            | inl j => left; exact ⟨⟨huP, hvP⟩, (Finset.mem_filter.mp huP).2, (Finset.mem_filter.mp hvP).2, ⟨hne, Or.inr rfl⟩, hmv⟩
            | inr j => right; left; exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩
      · rintro (⟨⟨huP, hvP⟩, _, _, ⟨hne, _⟩, _⟩ | ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩ | ⟨w, hwP, rfl, rfl⟩)
        · exact ⟨huP, hvP, hne⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ by cases hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ by cases hr⟩, hne⟩
        · have hw := (Finset.mem_filter.mp hwP).2
          exact ⟨hwP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pad w hw⟩, (hm_adj w hw).1⟩
    have hd1 : Disjoint Z.offDiag MP := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Z, MP, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, _⟩
      rcases h2 with ⟨w, _, rfl, hmv⟩
      simp [mate] at hmv
    have hd2 : Disjoint ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2) (Z.offDiag ∪ MP) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_offDiag, Z, MP,
        Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, H, G, completeSplit] at h1 h2
      rcases h2 with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, _⟩ | ⟨w, _, rfl, rfl⟩
      · exact absurd h1.2.2.2.1.2 (by simp)
      · exact h1.2.2.2.2 rfl
    have hcard := congrArg Finset.card hEq
    rw [hPoff_card, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hZoff_card, hMP_card] at hcard
    omega
  -- Upper bound ordered `H`-adjacent pairs in `R = P \ S`:
  -- `|H-pairs(R)| + |{u ∈ R | mate u ∈ R}| ≤ |R.offDiag| = |R|*(|R| - 1)`.
  let R : Finset (Fin t ⊕ Fin a) := P \ S
  have hR_sub : R ⊆ P := Finset.sdiff_subset
  have hR_card : R.card + S.card = 2 * k := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    change R.card + S.card = P.card at h1; omega
  let MR : Finset ((Fin t ⊕ Fin a) × (Fin t ⊕ Fin a)) :=
    (R.filter fun u ↦ mate u ∈ R).image fun u ↦ (u, mate u)
  have hMR_card : MR.card = (R.filter fun u ↦ mate u ∈ R).card :=
    Finset.card_image_of_injective _ (fun u₁ u₂ h ↦ (Prod.mk.inj h).1)
  have hR_le : ((R ×ˢ R).filter fun q ↦ H.Adj q.1 q.2).card + MR.card ≤ R.card * (R.card - 1) := by
    have hRoff : R.offDiag.card = R.card * (R.card - 1) := by
      rw [Finset.offDiag_card]
      cases R.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    rw [← hRoff, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card ?_
      rintro ⟨u, v⟩ hq
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, MR, Finset.mem_image,
        Prod.mk.injEq, Finset.mem_offDiag] at hq ⊢
      rcases hq with ⟨⟨hu, hv⟩, hH⟩ | ⟨w, ⟨hwR, hmwR⟩, rfl, rfl⟩
      · exact ⟨hu, hv, H.ne_of_adj hH⟩
      · exact ⟨hwR, hmwR, (hm_adj w (Finset.mem_filter.mp (hR_sub hwR)).2).1⟩
    · rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_filter, MR, Finset.mem_image, Prod.mk.injEq, H] at h1 h2
      rcases h2 with ⟨w, _, rfl, rfl⟩
      exact h1.2.2.2.2 rfl
  -- Lower bound `MR.card`: `R \ {u ∈ R | mate u ∈ R}` maps via `mate` injectively into `S`.
  have hMR_ge : R.card ≤ MR.card + S.card := by
    have hsp := Finset.filter_card_add_filter_neg_card_eq_card (s := R) (p := fun u ↦ mate u ∈ R)
    have hle : (R.filter fun u ↦ mate u ∉ R).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn mate (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter] at hu
        have huP := (Finset.mem_filter.mp (hR_sub hu.1)).2
        have hmP : mate u ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pad u huP⟩
        have hmS : mate u ∈ S := by
          by_contra hnot; exact hu.2 (Finset.mem_sdiff.mpr ⟨hmP, hnot⟩)
        exact Finset.mem_coe.mpr hmS
      · have h1 := (Finset.mem_filter.mp (hR_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1)).2
        have h2 := (Finset.mem_filter.mp (hR_sub (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).1)).2
        have := congrArg mate h; rwa [hm_inv u₁ h1, hm_inv u₂ h2] at this
    omega
  have htouch := two_mul_touchEdges_add_outside H P S (fun u v h ↦
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩)
  change 2 * touchEdges H S + ((R ×ˢ R).filter fun q ↦ H.Adj q.1 q.2).card =
    ((P ×ˢ P).filter fun q ↦ H.Adj q.1 q.2).card at htouch
  have hgoal := completeSplit_small_indep_arith (touch := touchEdges H S) ha1 ha4 (by omega) hs1 hR_card hMR_ge hR_le (by omega)
  exact hgoal

/-- **Theorem 44j (exact `V(5) = 3`, matching lower bound via `completeSplit 5 2`).** -/
theorem exists_vertexCover_five_graphThreshold_eq_three :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = 5 ∧ graphThreshold G = 3 := by
  refine ⟨Fin 5 ⊕ Fin 2, inferInstance, inferInstance,
    completeSplit 5 2, inferInstance, Finset.univ.image Sum.inl, ?_, ?_, ?_⟩
  · intro u hu v hv hadj
    cases u with
    | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    | inr i =>
      cases v with
      | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      | inr j => exact absurd hadj.2 (by simp)
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · have hge : 3 ≤ graphThreshold (completeSplit 5 2) :=
      graphThreshold_completeSplit_ge_of_clique_relaxed (t := 5) (m := 2) (by omega) (by omega)
    have hle : graphThreshold (completeSplit 5 2) ≤ 3 := by
      refine graphThreshold_le_three_of_vertexCover_le_five (Finset.univ.image Sum.inl) ?_ ?_
      · intro u hu v hv hadj
        cases u with
        | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | inr i =>
          cases v with
          | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          | inr j => exact absurd hadj.2 (by simp)
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Theorem 44k (exact `V(7) = 5`, matching lower bound via `completeSplit 7 4`).** -/
theorem exists_vertexCover_seven_graphThreshold_eq_five :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = 7 ∧ graphThreshold G = 5 := by
  refine ⟨Fin 7 ⊕ Fin 4, inferInstance, inferInstance,
    completeSplit 7 4, inferInstance, Finset.univ.image Sum.inl, ?_, ?_, ?_⟩
  · intro u hu v hv hadj
    cases u with
    | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    | inr i =>
      cases v with
      | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      | inr j => exact absurd hadj.2 (by simp)
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · have hge : 5 ≤ graphThreshold (completeSplit 7 4) :=
      graphThreshold_completeSplit_ge_of_clique_relaxed (t := 7) (m := 4) (by omega) (by omega)
    have hle : graphThreshold (completeSplit 7 4) ≤ 5 := by
      refine graphThreshold_le_five_of_vertexCover_le_seven (Finset.univ.image Sum.inl) ?_ ?_
      · intro u hu v hv hadj
        cases u with
        | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | inr i =>
          cases v with
          | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          | inr j => exact absurd hadj.2 (by simp)
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Theorem 44l (exact complete split threshold for independent set size `1 ≤ a ≤ 4`).**
Whenever `1 ≤ a ≤ 4`, `a + 3 ≤ t`, and `7 ≤ t + a`, `graphThreshold (completeSplit t a) = (t + a - 1) / 2`. -/
theorem graphThreshold_completeSplit_eq_of_indep_le_four {t a : ℕ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (ht : a + 3 ≤ t) (h7 : 7 ≤ t + a) :
    graphThreshold (completeSplit t a) = (t + a - 1) / 2 := by
  have hle : graphThreshold (completeSplit t a) ≤ (t + a - 1) / 2 := by
    have hcard : 7 ≤ Fintype.card (Fin t ⊕ Fin a) := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact h7
    have hgb := graphBound_of_card (completeSplit t a) hcard
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hgb
    exact graphThreshold_le (by omega) hgb
  have hge : (t + a - 1) / 2 ≤ graphThreshold (completeSplit t a) := by
    set c : ℕ := (t - (3 + a)) / 2
    have hbase := graphThreshold_completeSplit_ge_small_indep ha1 ha4 c
    have hmono := graphThreshold_completeSplit_mono (t₁ := 3 + a + 2 * c) (t₂ := t) (m₁ := a) (m₂ := a)
      (by omega) le_rfl
    have hval : (t + a - 1) / 2 = a + c + 1 := by omega
    omega
  omega

/-- Helper: `graphThreshold (completeSplit t 0) = graphThreshold (⊤ : SimpleGraph (Fin t))`. -/
private lemma graphThreshold_completeSplit_zero (t : ℕ) :
    graphThreshold (completeSplit t 0) = graphThreshold (⊤ : SimpleGraph (Fin t)) := by
  let e : Fin t ⊕ Fin 0 ≃ Fin t := Equiv.sumEmpty (Fin t) (Fin 0)
  have hadj : ∀ u v, (completeSplit t 0).Adj u v ↔ (⊤ : SimpleGraph (Fin t)).Adj (e u) (e v) := by
    intro u v
    rcases u with i | i; swap; exact i.elim0
    rcases v with j | j; swap; exact j.elim0
    simp [completeSplit, e]
  have hle1 : graphThreshold (completeSplit t 0) ≤ graphThreshold (⊤ : SimpleGraph (Fin t)) := by
    have hspec := graphThreshold_spec (⊤ : SimpleGraph (Fin t))
    exact graphThreshold_le hspec.1 (hspec.2.of_injective e e.injective fun u v h ↦ (hadj u v).mp h)
  have hle2 : graphThreshold (⊤ : SimpleGraph (Fin t)) ≤ graphThreshold (completeSplit t 0) := by
    have hspec := graphThreshold_spec (completeSplit t 0)
    exact graphThreshold_le hspec.1 (hspec.2.of_injective e.symm e.symm.injective fun u v h ↦
      (hadj (e.symm u) (e.symm v)).mpr (by simpa using h))
  omega

/-- **Theorem 44m (complete exact formula for `completeSplit 5 m`).**
For every `m : ℕ`, `graphThreshold (completeSplit 5 m) = 3`. -/
theorem graphThreshold_completeSplit_five_eq (m : ℕ) :
    graphThreshold (completeSplit 5 m) = 3 := by
  have hge : 3 ≤ graphThreshold (completeSplit 5 m) := by
    have h0 := graphThreshold_completeSplit_zero 5
    have hK5 : graphThreshold (⊤ : SimpleGraph (Fin 5)) = 3 := by
      rw [graphThreshold_top_eq (by omega)]; norm_num
    have hmono := graphThreshold_completeSplit_mono (t₁ := 5) (t₂ := 5) (m₁ := 0) (m₂ := m) le_rfl (Nat.zero_le m)
    omega
  have hle : graphThreshold (completeSplit 5 m) ≤ 3 := by
    refine graphThreshold_le_three_of_vertexCover_le_five (Finset.univ.image Sum.inl) ?_ ?_
    · intro u hu v hv hadj
      cases u with
      | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      | inr i =>
        cases v with
        | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        | inr j => exact absurd hadj.2 (by simp)
    · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Theorem 44n (complete exact formula for `completeSplit 6 m`).**
For every `m : ℕ`, `graphThreshold (completeSplit 6 m) = if m ≤ 2 then 3 else 4`. -/
theorem graphThreshold_completeSplit_six_eq (m : ℕ) :
    graphThreshold (completeSplit 6 m) = if m ≤ 2 then 3 else 4 := by
  split_ifs with hm2
  · have hge : 3 ≤ graphThreshold (completeSplit 6 m) := by
      have h5 := graphThreshold_completeSplit_five_eq m
      have hmono := graphThreshold_completeSplit_mono (t₁ := 5) (t₂ := 6) (m₁ := m) (m₂ := m) (by omega) le_rfl
      omega
    have hle : graphThreshold (completeSplit 6 m) ≤ 3 := by
      have hmono := graphThreshold_completeSplit_mono (t₁ := 6) (t₂ := 6) (m₁ := m) (m₂ := 2) le_rfl hm2
      have h62 := graphThreshold_completeSplit_eq_of_indep_le_four (t := 6) (a := 2) (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  · have hge : 4 ≤ graphThreshold (completeSplit 6 m) :=
      graphThreshold_completeSplit_ge_of_clique_relaxed (t := 6) (m := m) (by omega) (by omega)
    have hle : graphThreshold (completeSplit 6 m) ≤ 4 := by
      refine graphThreshold_le_four_of_vertexCover_le_six (Finset.univ.image Sum.inl) ?_ ?_
      · intro u hu v hv hadj
        cases u with
        | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | inr i =>
          cases v with
          | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          | inr j => exact absurd hadj.2 (by simp)
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    omega

/-- **Theorem 44o (complete exact formula for `completeSplit 7 m`).**
For every `m : ℕ`, `graphThreshold (completeSplit 7 m) = if m ≤ 1 then 3 else if m ≤ 3 then 4 else 5`. -/
theorem graphThreshold_completeSplit_seven_eq (m : ℕ) :
    graphThreshold (completeSplit 7 m) = if m ≤ 1 then 3 else if m ≤ 3 then 4 else 5 := by
  split_ifs with hm1 hm3
  · have hge : 3 ≤ graphThreshold (completeSplit 7 m) := by
      have h5 := graphThreshold_completeSplit_five_eq m
      have hmono := graphThreshold_completeSplit_mono (t₁ := 5) (t₂ := 7) (m₁ := m) (m₂ := m) (by omega) le_rfl
      omega
    have hle : graphThreshold (completeSplit 7 m) ≤ 3 := by
      have hmono := graphThreshold_completeSplit_mono (t₁ := 7) (t₂ := 7) (m₁ := m) (m₂ := 1) le_rfl hm1
      have h71 := graphThreshold_completeSplit_eq_of_indep_le_four (t := 7) (a := 1) (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  · have hge : 4 ≤ graphThreshold (completeSplit 7 m) := by
      have h72 := graphThreshold_completeSplit_eq_of_indep_le_four (t := 7) (a := 2) (by omega) (by omega) (by omega) (by omega)
      have hmono := graphThreshold_completeSplit_mono (t₁ := 7) (t₂ := 7) (m₁ := 2) (m₂ := m) le_rfl (by omega)
      omega
    have hle : graphThreshold (completeSplit 7 m) ≤ 4 := by
      have h73 := graphThreshold_completeSplit_eq_of_indep_le_four (t := 7) (a := 3) (by omega) (by omega) (by omega) (by omega)
      have hmono := graphThreshold_completeSplit_mono (t₁ := 7) (t₂ := 7) (m₁ := m) (m₂ := 3) le_rfl hm3
      omega
    omega
  · have hge : 5 ≤ graphThreshold (completeSplit 7 m) :=
      graphThreshold_completeSplit_ge_of_clique_relaxed (t := 7) (m := m) (by omega) (by omega)
    have hle : graphThreshold (completeSplit 7 m) ≤ 5 := by
      refine graphThreshold_le_five_of_vertexCover_le_seven (Finset.univ.image Sum.inl) ?_ ?_
      · intro u hu v hv hadj
        cases u with
        | inl i => exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        | inr i =>
          cases v with
          | inl j => exact hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          | inr j => exact absurd hadj.2 (by simp)
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    omega

end CompleteSplitRelaxed

end Roommates
