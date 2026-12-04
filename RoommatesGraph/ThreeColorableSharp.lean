import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.ThreeColorableBound
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Sharp symmetric 3-colorable stability threshold bounds and exact complete tripartite thresholds (Theorem 40)

With **no maximum-degree cap on `G`** and **no size cap on the third color class `C`**, we prove:
* **Local 3-stage bound:** for every proper 3-coloring `(A, B, C)` and `k ≥ 1`, if
  `d_A(y) + |A| + |B| ≤ 3 * k` for all `y ∈ B` and `d_G(z) ≤ 2 * k - 1` for all `z ∈ C`, then
  `GraphBound G k` (improving Theorem 39's `2 * k` threshold on `B` to `3 * k` via a preliminary
  maximal mutual-top-`k` matching `ν` on all of `G`).
* **Global symmetric bound:** `|A| + |B| ≤ 2 * k - 1 ⇒ K(G) ≤ k`, hence
  `K(G) ≤ (|A| + |B| + 2) / 2` for every proper 3-coloring `(A, B, C)` of `G`.
* **Universal 3-colorable order bound:** `K(G) ≤ |V| / 3 + 1` for every 3-colorable graph `G`.
* **Exact pointwise sharpness at every split `a + b = 2 * k` (`1 ≤ a, 1 ≤ b`):** for every
  `k ≥ 1` and every split `a + b = 2 * k` (`1 ≤ a, 1 ≤ b`), `K(K_{a, b, 2 * k - 1}) = k + 1`,
  proved for all `2 ≤ a ≤ 2 * k - 2` via a unified 1-exception pad/party profile.
* **Exact complete tripartite thresholds:** for all `1 ≤ a`, `1 ≤ b`, and
  `2 * ((a + b) / 2) - 1 ≤ c`, `K(K_{a, b, c}) = (a + b + 2) / 2`.
-/

namespace Roommates

section ThreeColorableSharpUpper

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `H ≤ G`. -/
private def restrictProfileTCS {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (p : GraphProfile G) : GraphProfile H where
  rank i j :=
    if H.Adj i j then
      ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      H.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H i j).mpr h, le_rfl⟩⟩
  rank_le i j h := by
    rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    rw [if_pos h₁, if_pos h₂] at heq
    have hlt : ∀ a b, H.Adj i a → H.Adj i b → p.rank i a < p.rank i b →
        ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i a).card <
        ((H.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i b).card := by
      intro a b ha hb hab
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hHG h₁) (hHG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (H.loopless i)]

open Classical in
private lemma restrictProfileTCS_lt_iff {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : H.Adj i a) (hb : H.Adj i b) :
    (restrictProfileTCS hHG p).rank i a < (restrictProfileTCS hHG p).rank i b ↔
      p.rank i a < p.rank i b := by
  have hmono : ∀ u v, H.Adj i u → H.Adj i v → p.rank i u < p.rank i v →
      (restrictProfileTCS hHG p).rank i u < (restrictProfileTCS hHG p).rank i v := by
    intro u v hu hv huv
    simp only [restrictProfileTCS, if_pos hu, if_pos hv]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨v, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset H i v).mpr hv, le_rfl⟩, ?_⟩
      intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt huv)⟩
  constructor
  · intro hlt
    rcases lt_trichotomy (p.rank i a) (p.rank i b) with h1 | h2 | h3
    · exact h1
    · exfalso
      have heq : a = b := p.rank_inj i a b (hHG ha) (hHG hb) h2
      subst heq; exact lt_irrefl _ hlt
    · exact absurd (lt_trans hlt (hmono b a hb ha h3)) (lt_irrefl _)
  · exact hmono a b ha hb

open Classical in
private lemma restrictProfileTCS_lt_self {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a : α} (ha : H.Adj i a) :
    (restrictProfileTCS hHG p).rank i a < (restrictProfileTCS hHG p).rank i i := by
  have hle := (restrictProfileTCS hHG p).rank_le i a ha
  have hself := (restrictProfileTCS hHG p).rank_self i
  omega

private lemma rank_eq_card_lt_add_one_tcs {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {y w : α} (hw : w = y ∨ G.Adj y w) :
    p.rank y w = ((G.neighborFinset y).filter fun z ↦ p.rank y z < p.rank y w).card + 1 := by
  rcases hw with rfl | hadj
  · rw [p.rank_self w]
    have hfilt : (G.neighborFinset w).filter (fun z ↦ p.rank w z < G.degree w + 1) =
        G.neighborFinset w := by
      ext z
      simp only [Finset.mem_filter, and_iff_left_iff_imp, SimpleGraph.mem_neighborFinset]
      intro hz; have := p.rank_le w z hz; omega
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
  · let S := (G.neighborFinset y).filter fun z ↦ p.rank y z < p.rank y w
    have hbij : S.card = (Finset.Ico 1 (p.rank y w)).card := by
      refine Finset.card_bij (fun z _ ↦ p.rank y z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
        exact Finset.mem_Ico.mpr ⟨p.rank_pos y z hz.1, hz.2⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz₁ hz₂
        exact p.rank_inj y z₁ z₂ hz₁.1 hz₂.1 hEq
      · intro r hr
        rw [Finset.mem_Ico] at hr
        have hcard_img : ((G.neighborFinset y).image (p.rank y)).card =
            (Finset.Icc 1 (G.degree y)).card := by
          rw [Finset.card_image_of_injOn]
          · rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]; omega
          · intro a ha b hb hEq
            exact p.rank_inj y a b ((SimpleGraph.mem_neighborFinset G y a).mp ha)
              ((SimpleGraph.mem_neighborFinset G y b).mp hb) hEq
        have hsub : (G.neighborFinset y).image (p.rank y) ⊆ Finset.Icc 1 (G.degree y) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          have hu' := (SimpleGraph.mem_neighborFinset G y u).mp hu
          exact Finset.mem_Icc.mpr ⟨p.rank_pos y u hu', p.rank_le y u hu'⟩
        have heq_img := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
        have hr_mem : r ∈ (G.neighborFinset y).image (p.rank y) := by
          rw [heq_img, Finset.mem_Icc]
          have := p.rank_le y w hadj
          omega
        rcases Finset.mem_image.mp hr_mem with ⟨z, hz, hzr⟩
        exact ⟨z, Finset.mem_filter.mpr ⟨hz, by omega⟩, hzr⟩
    rw [hbij, Nat.card_Ico]
    have := p.rank_pos y w hadj
    omega

/-- **Theorem 40a (local sharp 3-colorable bound, no degree cap on `A` or `B`, no size cap on `C`).**
Let `(A, B, C)` be a proper 3-coloring of `G` and `k ≥ 1`. If every `y ∈ B` satisfies
`d_A(y) + |A| + |B| ≤ 3 * k` and every `z ∈ C` satisfies `d_G(z) ≤ 2 * k - 1`, then
`GraphBound G k`. -/
theorem graphBound_of_threeColorable_sharp_local [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hdegB : ∀ y ∈ B, (G.neighborFinset y ∩ A).card + A.card + B.card ≤ 3 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k - 1) :
    GraphBound G k := by
  classical
  intro p
  -- Stage 0: maximal mutual-top-k matching ν on all of G.
  obtain ⟨ν, hν_acc, hν_rk, hν_max⟩ := exists_max_good_matching G p k
  let A1 : Finset α := A.filter fun u ↦ ν.val u = u
  let B1 : Finset α := B.filter fun u ↦ ν.val u = u
  let C1 : Finset α := C.filter fun u ↦ ν.val u = u
  let A0 : Finset α := A.filter fun u ↦ ν.val u ≠ u
  let B0 : Finset α := B.filter fun u ↦ ν.val u ≠ u
  let C0 : Finset α := C.filter fun u ↦ ν.val u ≠ u
  let BC1 : Finset α := B1 ∪ C1
  have hA1_disj_B1 : Disjoint A1 B1 := hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hA1_disj_C1 : Disjoint A1 C1 := hAC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hB1_disj_C1 : Disjoint B1 C1 := hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hA1_disj_BC1 : Disjoint A1 BC1 := Finset.disjoint_union_right.mpr ⟨hA1_disj_B1, hA1_disj_C1⟩
  -- Stage 1: bipartite G1 between A1 and B1 ∪ C1 with rank ≤ 2k on B1 and rank ≤ k on C1.
  let G1 : SimpleGraph α :=
    { Adj := fun u v ↦
        G.Adj u v ∧
          ((u ∈ A1 ∧ ((v ∈ B1 ∧ p.rank v u ≤ 2 * k) ∨ (v ∈ C1 ∧ p.rank v u ≤ k))) ∨
           (v ∈ A1 ∧ ((u ∈ B1 ∧ p.rank u v ≤ 2 * k) ∨ (u ∈ C1 ∧ p.rank u v ≤ k))))
      symm := fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hG1_le : G1 ≤ G := fun _ _ h ↦ h.1
  have hG1_bip : ∀ u v, G1.Adj u v → decide (u ∈ A1) ≠ decide (v ∈ A1) := by
    intro u v ⟨_, h⟩
    rcases h with ⟨huA1, hv⟩ | ⟨hvA1, hu⟩
    · have hvBC1 : v ∈ BC1 := by
        rcases hv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h1
      have hvA1 : v ∉ A1 := Finset.disjoint_right.mp hA1_disj_BC1 hvBC1
      simp [huA1, hvA1]
    · have huBC1 : u ∈ BC1 := by
        rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h1
      have huA1 : u ∉ A1 := Finset.disjoint_right.mp hA1_disj_BC1 huBC1
      simp [huA1, hvA1]
  obtain ⟨μ1, hμ1⟩ := graphBound_one_of_bipartite (G := G1) (fun u ↦ decide (u ∈ A1)) hG1_bip
    (restrictProfileTCS hG1_le p)
  have hμ1_B1_rank : ∀ y ∈ B1, μ1.val y ≠ y → p.rank y (μ1.val y) ≤ 2 * k := by
    intro y hyB1 hne
    have hadj1 : G1.Adj y (μ1.val y) := (hμ1.1 y).resolve_left hne
    rcases hadj1.2 with ⟨hyA1, _⟩ | ⟨_, hcond⟩
    · exact absurd hyA1 (Finset.disjoint_right.mp hA1_disj_B1 hyB1)
    · rcases hcond with ⟨_, hrk⟩ | ⟨hyC1, _⟩
      · exact hrk
      · exact absurd hyC1 (Finset.disjoint_left.mp hB1_disj_C1 hyB1)
  have hμ1_C1_rank : ∀ z ∈ C1, μ1.val z ≠ z → p.rank z (μ1.val z) ≤ k := by
    intro z hzC1 hne
    have hadj1 : G1.Adj z (μ1.val z) := (hμ1.1 z).resolve_left hne
    rcases hadj1.2 with ⟨hzA1, _⟩ | ⟨_, hcond⟩
    · exact absurd hzA1 (Finset.disjoint_right.mp hA1_disj_C1 hzC1)
    · rcases hcond with ⟨hzB1, _⟩ | ⟨_, hrk⟩
      · exact absurd hzB1 (Finset.disjoint_right.mp hB1_disj_C1 hzC1)
      · exact hrk
  have hμ1_C1_to_A1 : ∀ z ∈ C1, μ1.val z ≠ z → μ1.val z ∈ A1 := by
    intro z hzC1 hne
    have hadj1 : G1.Adj z (μ1.val z) := (hμ1.1 z).resolve_left hne
    rcases hadj1.2 with ⟨hzA1, _⟩ | ⟨hmA1, _⟩
    · exact absurd hzA1 (Finset.disjoint_right.mp hA1_disj_C1 hzC1)
    · exact hmA1
  have hμ1_disj_ν : ∀ x, μ1.val x ≠ x → ν.val x = x := by
    intro x hx
    have hadj1 : G1.Adj x (μ1.val x) := (hμ1.1 x).resolve_left hx
    rcases hadj1.2 with ⟨hxA1, _⟩ | ⟨_, hcond⟩
    · exact (Finset.mem_filter.mp hxA1).2
    · rcases hcond with ⟨hxB1, _⟩ | ⟨hxC1, _⟩
      · exact (Finset.mem_filter.mp hxB1).2
      · exact (Finset.mem_filter.mp hxC1).2
  -- Stage 2: bipartite G2 between B2 and C2 (vertices of B1, C1 left unmatched by μ1).
  let B2 : Finset α := B1.filter fun y ↦ μ1.val y = y
  let C2 : Finset α := C1.filter fun z ↦ μ1.val z = z
  let G2 : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ B2 ∧ v ∈ C2) ∨ (v ∈ B2 ∧ u ∈ C2))
      symm := fun _ _ ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hG2_le : G2 ≤ G := fun _ _ h ↦ h.1
  have hB2_disj_C2 : Disjoint B2 C2 :=
    hB1_disj_C1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hG2_bip : ∀ u v, G2.Adj u v → decide (u ∈ B2) ≠ decide (v ∈ B2) := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ B2 := Finset.disjoint_right.mp hB2_disj_C2 hv
      simp [hu, hv']
    · have hu' : u ∉ B2 := Finset.disjoint_right.mp hB2_disj_C2 hu
      simp [hu', hv]
  obtain ⟨μ2, hμ2⟩ := graphBound_one_of_bipartite (G := G2) (fun u ↦ decide (u ∈ B2)) hG2_bip
    (restrictProfileTCS hG2_le p)
  have hμ2_disj_μ1 : ∀ x, μ2.val x ≠ x → μ1.val x = x := by
    intro x hx
    have hadj2 : G2.Adj x (μ2.val x) := (hμ2.1 x).resolve_left hx
    rcases hadj2.2 with ⟨hxB2, _⟩ | ⟨_, hxC2⟩
    · exact (Finset.mem_filter.mp hxB2).2
    · exact (Finset.mem_filter.mp hxC2).2
  let μ12 : Matching α := unionDisjoint μ1 μ2 hμ2_disj_μ1
  have hμ12_disj_ν : ∀ x, μ12.val x ≠ x → ν.val x = x := by
    intro x hx
    by_cases h1 : μ1.val x = x
    · rw [unionDisjoint_apply_of_fixed hμ2_disj_μ1 h1] at hx
      have hadj2 : G2.Adj x (μ2.val x) := (hμ2.1 x).resolve_left hx
      rcases hadj2.2 with ⟨hxB2, _⟩ | ⟨_, hxC2⟩
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxB2).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxC2).1).2
    · exact hμ1_disj_ν x h1
  let μ : Matching α := unionDisjoint ν μ12 hμ12_disj_ν
  have hμ_of_ν : ∀ x, ν.val x ≠ x → μ.val x = ν.val x :=
    fun _ hx ↦ unionDisjoint_apply_of_moved hμ12_disj_ν hx
  have hμ_of_ν_fix : ∀ x, ν.val x = x → μ.val x = μ12.val x :=
    fun _ hx ↦ unionDisjoint_apply_of_fixed hμ12_disj_ν hx
  have hμ_of_μ1 : ∀ x, ν.val x = x → μ1.val x ≠ x → μ.val x = μ1.val x := by
    intro x hνx h1
    rw [hμ_of_ν_fix x hνx]
    exact unionDisjoint_apply_of_moved hμ2_disj_μ1 h1
  have hμ_of_μ2 : ∀ x, ν.val x = x → μ1.val x = x → μ.val x = μ2.val x := by
    intro x hνx h1
    rw [hμ_of_ν_fix x hνx]
    exact unionDisjoint_apply_of_fixed hμ2_disj_μ1 h1
  have hμ_acc : IsAcceptable G μ := by
    intro x
    by_cases h0 : ν.val x = x
    · by_cases h1 : μ1.val x = x
      · rw [hμ_of_μ2 x h0 h1]
        rcases hμ2.1 x with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (hG2_le h2)
      · rw [hμ_of_μ1 x h0 h1]
        exact Or.inr (hG1_le ((hμ1.1 x).resolve_left h1))
    · rw [hμ_of_ν x h0]
      exact Or.inr ((hν_acc x).resolve_left h0)
  refine ⟨μ, hμ_acc, ?_⟩
  intro u v ⟨hadj, hne, hu_blk, hv_blk⟩
  have hν_u : ν.val u = u := by
    by_contra h0
    rw [hμ_of_ν u h0] at hu_blk
    have := hν_rk u h0; have := p.rank_pos u v hadj; omega
  have hν_v : ν.val v = v := by
    by_contra h0
    rw [hμ_of_ν v h0] at hv_blk
    have := hν_rk v h0; have := p.rank_pos v u hadj.symm; omega
  have hnot_C1_moved : ∀ z w, z ∈ C1 → μ1.val z ≠ z → p.rank z w + k ≤ p.rank z (μ.val z) →
      G.Adj z w → False := by
    intro z w hzC1 hz1 hblk hadjzw
    have hνz : ν.val z = z := (Finset.mem_filter.mp hzC1).2
    rw [hμ_of_μ1 z hνz hz1] at hblk
    have := hμ1_C1_rank z hzC1 hz1; have := p.rank_pos z w hadjzw; omega
  have hμ_A1 : ∀ x ∈ A1, μ.val x = μ1.val x := by
    intro x hxA1
    have hνx : ν.val x = x := (Finset.mem_filter.mp hxA1).2
    by_cases h1 : μ1.val x = x
    · have hx2 : μ2.val x = x := by
        by_contra hne2
        have hadj2 : G2.Adj x (μ2.val x) := (hμ2.1 x).resolve_left hne2
        rcases hadj2.2 with ⟨hxB2, _⟩ | ⟨_, hxC2⟩
        · exact Finset.disjoint_left.mp hA1_disj_B1 hxA1 (Finset.mem_filter.mp hxB2).1
        · exact Finset.disjoint_left.mp hA1_disj_C1 hxA1 (Finset.mem_filter.mp hxC2).1
      rw [hμ_of_μ2 x hνx h1, hx2, h1]
    · exact hμ_of_μ1 x hνx h1
  have hnot_G1_unmatched : ∀ x y, G1.Adj x y → μ.val x = μ1.val x → μ1.val y = y →
      μ.val x ≠ y → p.rank x y + k ≤ p.rank x (μ.val x) → False := by
    intro x y hadj1 hμx hy1 hnexy hx_blk
    rw [hμx] at hnexy hx_blk
    have hlt_x : (restrictProfileTCS hG1_le p).rank x y <
        (restrictProfileTCS hG1_le p).rank x (μ1.val x) := by
      rcases hμ1.1 x with hx1 | hx1
      · rw [hx1]; exact restrictProfileTCS_lt_self hG1_le p hadj1
      · exact (restrictProfileTCS_lt_iff hG1_le p hadj1 hx1).mpr (by omega)
    have hlt_y : (restrictProfileTCS hG1_le p).rank y x <
        (restrictProfileTCS hG1_le p).rank y (μ1.val y) := by
      rw [hy1]; exact restrictProfileTCS_lt_self hG1_le p hadj1.symm
    exact hμ1.2 x y ⟨hadj1, hnexy, by omega, by omega⟩
  have hrank_C_le : ∀ z ∈ C, p.rank z (μ.val z) ≤ 2 * k := by
    intro z hzC
    have hle : p.rank z (μ.val z) ≤ G.degree z + 1 := by
      rcases hμ_acc z with heq | hadjz
      · rw [heq, p.rank_self z]
      · have := p.rank_le z (μ.val z) hadjz; omega
    have hdeg := hdegC z hzC
    omega
  -- Helper: B1-C1 edge cannot k-block μ.
  have hnot_B1C1 : ∀ b c, b ∈ B1 → c ∈ C1 → G.Adj b c → μ.val b ≠ c →
      p.rank b c + k ≤ p.rank b (μ.val b) → p.rank c b + k ≤ p.rank c (μ.val c) → False := by
    intro b c hbB1 hcC1 hbc hnebc hb_blk hc_blk
    by_cases hc1 : μ1.val c ≠ c
    · exact hnot_C1_moved c b hcC1 hc1 hc_blk hbc.symm
    · push_neg at hc1
      by_cases hb1 : μ1.val b ≠ b
      · have hνb : ν.val b = b := (Finset.mem_filter.mp hbB1).2
        have hνc : ν.val c = c := (Finset.mem_filter.mp hcC1).2
        rw [hμ_of_μ1 b hνb hb1] at hb_blk
        have hrb_le : p.rank b (μ1.val b) ≤ 2 * k := hμ1_B1_rank b hbB1 hb1
        have hrbc_le : p.rank b c ≤ k := by omega
        have hrcb_gt : k < p.rank c b := by
          by_contra hle; push_neg at hle
          exact hν_max b c hνb hνc hbc ⟨hrbc_le, hle⟩
        have := hrank_C_le c (Finset.mem_filter.mp hcC1).1
        omega
      · push_neg at hb1
        have hνb : ν.val b = b := (Finset.mem_filter.mp hbB1).2
        have hνc : ν.val c = c := (Finset.mem_filter.mp hcC1).2
        have hbB2 : b ∈ B2 := Finset.mem_filter.mpr ⟨hbB1, hb1⟩
        have hcC2 : c ∈ C2 := Finset.mem_filter.mpr ⟨hcC1, hc1⟩
        rw [hμ_of_μ2 b hνb hb1] at hnebc hb_blk
        rw [hμ_of_μ2 c hνc hc1] at hc_blk
        have hadj2 : G2.Adj b c := ⟨hbc, Or.inl ⟨hbB2, hcC2⟩⟩
        have hlt_b : (restrictProfileTCS hG2_le p).rank b c <
            (restrictProfileTCS hG2_le p).rank b (μ2.val b) := by
          rcases hμ2.1 b with hb2 | hb2
          · rw [hb2]; exact restrictProfileTCS_lt_self hG2_le p hadj2
          · exact (restrictProfileTCS_lt_iff hG2_le p hadj2 hb2).mpr (by omega)
        have hlt_c : (restrictProfileTCS hG2_le p).rank c b <
            (restrictProfileTCS hG2_le p).rank c (μ2.val c) := by
          rcases hμ2.1 c with hc2 | hc2
          · rw [hc2]; exact restrictProfileTCS_lt_self hG2_le p hadj2.symm
          · exact (restrictProfileTCS_lt_iff hG2_le p hadj2.symm hc2).mpr (by omega)
        exact hμ2.2 b c ⟨hadj2, hnebc, by omega, by omega⟩
  -- Helper: A1-C1 edge cannot k-block μ.
  have hnot_A1C1 : ∀ x c, x ∈ A1 → c ∈ C1 → G.Adj x c → μ.val x ≠ c →
      p.rank x c + k ≤ p.rank x (μ.val x) → p.rank c x + k ≤ p.rank c (μ.val c) → False := by
    intro x c hxA1 hcC1 hxc hnexc hx_blk hc_blk
    by_cases hc1 : μ1.val c ≠ c
    · exact hnot_C1_moved c x hcC1 hc1 hc_blk hxc.symm
    · push_neg at hc1
      by_cases hrk : p.rank c x ≤ k
      · exact hnot_G1_unmatched x c ⟨hxc, Or.inl ⟨hxA1, Or.inr ⟨hcC1, hrk⟩⟩⟩
          (hμ_A1 x hxA1) hc1 hnexc hx_blk
      · have := hrank_C_le c (Finset.mem_filter.mp hcC1).1
        omega
  -- Helper: A1-B1 edge cannot k-block μ.
  have hnot_A1B1 : ∀ x y, x ∈ A1 → y ∈ B1 → G.Adj x y → μ.val x ≠ y →
      p.rank x y + k ≤ p.rank x (μ.val x) → p.rank y x + k ≤ p.rank y (μ.val y) → False := by
    intro x y hxA1 hyB1 hxy hnexy hx_blk hy_blk
    have hνy : ν.val y = y := (Finset.mem_filter.mp hyB1).2
    by_cases hy1 : μ1.val y ≠ y
    · -- y ∈ B1 matched by μ1: rank y (μ y) ≤ 2k ⇒ rank y x ≤ k ≤ 2k ⇒ G1.Adj x y!
      rw [hμ_of_μ1 y hνy hy1] at hy_blk
      have hry_le : p.rank y (μ1.val y) ≤ 2 * k := hμ1_B1_rank y hyB1 hy1
      have hadj1 : G1.Adj x y := ⟨hxy, Or.inl ⟨hxA1, Or.inl ⟨hyB1, by omega⟩⟩⟩
      rw [hμ_A1 x hxA1] at hnexy hx_blk
      have hlt_x : (restrictProfileTCS hG1_le p).rank x y <
          (restrictProfileTCS hG1_le p).rank x (μ1.val x) := by
        rcases hμ1.1 x with hx1 | hx1
        · rw [hx1]; exact restrictProfileTCS_lt_self hG1_le p hadj1
        · exact (restrictProfileTCS_lt_iff hG1_le p hadj1 hx1).mpr (by omega)
      have hlt_y : (restrictProfileTCS hG1_le p).rank y x <
          (restrictProfileTCS hG1_le p).rank y (μ1.val y) := by
        have hy_adj1 : G1.Adj y (μ1.val y) := (hμ1.1 y).resolve_left hy1
        exact (restrictProfileTCS_lt_iff hG1_le p hadj1.symm hy_adj1).mpr (by omega)
      exact hμ1.2 x y ⟨hadj1, hnexy, by omega, by omega⟩
    · push_neg at hy1
      by_cases hrk : p.rank y x ≤ 2 * k
      · exact hnot_G1_unmatched x y ⟨hxy, Or.inl ⟨hxA1, Or.inl ⟨hyB1, hrk⟩⟩⟩
          (hμ_A1 x hxA1) hy1 hnexy hx_blk
      · -- p.rank y x ≥ 2k + 1 ⇒ p.rank y (μ y) ≥ 3k + 1; count strictly better neighbors of y!
        have hyB : y ∈ B := (Finset.mem_filter.mp hyB1).1
        have hyB2 : y ∈ B2 := Finset.mem_filter.mpr ⟨hyB1, hy1⟩
        have hμy_eq : μ.val y = μ2.val y := hμ_of_μ2 y hνy hy1
        have hrank_y := rank_eq_card_lt_add_one_tcs p (hμ_acc y)
        let W : Finset α := (G.neighborFinset y).filter fun w ↦ p.rank y w < p.rank y (μ.val y)
        let W_A : Finset α := W ∩ A
        let W_C0 : Finset α := W ∩ C0
        let W_C1m : Finset α := W ∩ (C1.filter fun z ↦ μ1.val z ≠ z)
        let W_C2 : Finset α := W ∩ C2
        have hW_sub : W ⊆ W_A ∪ (W_C0 ∪ (W_C1m ∪ W_C2)) := by
          intro w hw
          have hwy : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_filter.mp hw).1
          rcases hcov w with hwA | hwB | hwC
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwA⟩)
          · exact absurd hwy (hB y hyB w hwB)
          · apply Finset.mem_union_right
            by_cases hνw : ν.val w = w
            · apply Finset.mem_union_right
              have hwC1 : w ∈ C1 := Finset.mem_filter.mpr ⟨hwC, hνw⟩
              by_cases hw1 : μ1.val w = w
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hwC1, hw1⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hwC1, hw1⟩⟩)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hwC, hνw⟩⟩)
        have hWA_le : W_A.card ≤ (G.neighborFinset y ∩ A).card := by
          apply Finset.card_le_card; intro w hw; rw [Finset.mem_inter] at hw ⊢
          exact ⟨(Finset.mem_filter.mp hw.1).1, hw.2⟩
        have hWC0_le : W_C0.card ≤ A0.card + B0.card := by
          refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
          have hcard_u : (A0 ∪ B0).card = A0.card + B0.card :=
            Finset.card_union_of_disjoint (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          rw [← hcard_u]
          refine Finset.card_le_card_of_injOn (fun z ↦ ν.val z) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_filter] at hz
            have hadjz : G.Adj z (ν.val z) := (hν_acc z).resolve_left hz.2
            have hne_mz : ν.val (ν.val z) ≠ ν.val z := by rw [ν.2 z]; exact fun h ↦ hz.2 h.symm
            rcases hcov (ν.val z) with hmA | hmB | hmC
            · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmA, hne_mz⟩))
            · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmB, hne_mz⟩))
            · exact absurd hadjz (hC z hz.1 (ν.val z) hmC)
          · intro z₁ _ z₂ _ hEq; exact ν.val.injective hEq
        have hWC1m_le : W_C1m.card ≤ A1.card := by
          refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
          refine Finset.card_le_card_of_injOn (fun z ↦ μ1.val z) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_filter] at hz
            exact Finset.mem_coe.mpr (hμ1_C1_to_A1 z hz.1 hz.2)
          · intro z₁ _ z₂ _ hEq; exact μ1.val.injective hEq
        have hWC2_le : W_C2.card ≤ (B2.erase y).card := by
          refine Finset.card_le_card_of_injOn (fun z ↦ μ2.val z) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_inter] at hz
            have hzW := Finset.mem_filter.mp hz.1
            have hzy : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hzW.1
            have hzlt : p.rank y z < p.rank y (μ2.val y) := by rw [← hμy_eq]; exact hzW.2
            have hadj2 : G2.Adj y z := ⟨hzy, Or.inl ⟨hyB2, hz.2⟩⟩
            have hne_yz : μ2.val y ≠ z := by intro hEq; rw [hEq] at hzlt; exact lt_irrefl _ hzlt
            have hz_moved : μ2.val z ≠ z := by
              intro hzfix
              have hlt_y : (restrictProfileTCS hG2_le p).rank y z <
                  (restrictProfileTCS hG2_le p).rank y (μ2.val y) := by
                rcases hμ2.1 y with hy2 | hy2
                · rw [hy2]; exact restrictProfileTCS_lt_self hG2_le p hadj2
                · exact (restrictProfileTCS_lt_iff hG2_le p hadj2 hy2).mpr hzlt
              have hlt_z : (restrictProfileTCS hG2_le p).rank z y <
                  (restrictProfileTCS hG2_le p).rank z (μ2.val z) := by
                rw [hzfix]; exact restrictProfileTCS_lt_self hG2_le p hadj2.symm
              exact hμ2.2 y z ⟨hadj2, hne_yz, by omega, by omega⟩
            have hadj2_z : G2.Adj z (μ2.val z) := (hμ2.1 z).resolve_left hz_moved
            have hmzB2 : μ2.val z ∈ B2 := by
              rcases hadj2_z.2 with ⟨hzB2, _⟩ | ⟨hmB2, _⟩
              · exact absurd hzB2 (Finset.disjoint_right.mp hB2_disj_C2 hz.2)
              · exact hmB2
            have hmz_ne_y : μ2.val z ≠ y := by
              intro hEq
              have : μ2.val y = z := by rw [← hEq, μ2.2 z]
              exact hne_yz this
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hmz_ne_y, hmzB2⟩)
          · intro z₁ _ z₂ _ hEq; exact μ2.val.injective hEq
        have hA_split : A0.card + A1.card = A.card := by
          have := Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun u ↦ ν.val u = u)
          change A1.card + A0.card = A.card at this; omega
        have hB_split : B0.card + B1.card = B.card := by
          have := Finset.filter_card_add_filter_neg_card_eq_card (s := B) (p := fun u ↦ ν.val u = u)
          change B1.card + B0.card = B.card at this; omega
        have hB2_erase : (B2.erase y).card + 1 ≤ B1.card := by
          rw [Finset.card_erase_add_one hyB2]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have hW_card : W.card ≤ W_A.card + W_C0.card + W_C1m.card + W_C2.card := by
          calc W.card
            _ ≤ (W_A ∪ (W_C0 ∪ (W_C1m ∪ W_C2))).card := Finset.card_le_card hW_sub
            _ ≤ W_A.card + (W_C0 ∪ (W_C1m ∪ W_C2)).card := Finset.card_union_le _ _
            _ ≤ W_A.card + (W_C0.card + (W_C1m ∪ W_C2).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ W_A.card + (W_C0.card + (W_C1m.card + W_C2.card)) :=
                Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
            _ = W_A.card + W_C0.card + W_C1m.card + W_C2.card := by omega
        have hdeg_y := hdegB y hyB
        change p.rank y (μ.val y) = W.card + 1 at hrank_y
        omega
  -- Dispatch all 9 color pairs for (u, v).
  rcases hcov u with huA | huB | huC <;> rcases hcov v with hvA | hvB | hvC
  · exact hA u huA v hvA hadj
  · exact hnot_A1B1 u v (Finset.mem_filter.mpr ⟨huA, hν_u⟩) (Finset.mem_filter.mpr ⟨hvB, hν_v⟩)
      hadj hne hu_blk hv_blk
  · exact hnot_A1C1 u v (Finset.mem_filter.mpr ⟨huA, hν_u⟩) (Finset.mem_filter.mpr ⟨hvC, hν_v⟩)
      hadj hne hu_blk hv_blk
  · exact hnot_A1B1 v u (Finset.mem_filter.mpr ⟨hvA, hν_v⟩) (Finset.mem_filter.mpr ⟨huB, hν_u⟩)
      hadj.symm (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
  · exact hB u huB v hvB hadj
  · exact hnot_B1C1 u v (Finset.mem_filter.mpr ⟨huB, hν_u⟩) (Finset.mem_filter.mpr ⟨hvC, hν_v⟩)
      hadj hne hu_blk hv_blk
  · exact hnot_A1C1 v u (Finset.mem_filter.mpr ⟨hvA, hν_v⟩) (Finset.mem_filter.mpr ⟨huC, hν_u⟩)
      hadj.symm (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
  · exact hnot_B1C1 v u (Finset.mem_filter.mpr ⟨hvB, hν_v⟩) (Finset.mem_filter.mpr ⟨huC, hν_u⟩)
      hadj.symm (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
  · exact hC u huC v hvC hadj

/-- **Theorem 40a (threshold form).** -/
theorem graphThreshold_le_of_threeColorable_sharp_local [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hdegB : ∀ y ∈ B, (G.neighborFinset y ∩ A).card + A.card + B.card ≤ 3 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_threeColorable_sharp_local hk A B C hAB hAC hBC hcov
    hA hB hC hdegB hdegC)

/-- **Theorem 40b (sharp symmetric 3-colorable bound: `|A| + |B| ≤ 2k - 1 ⇒ K(G) ≤ k`).**
With **no degree cap on `G`** and **no size cap on `C`**, if `(A, B, C)` is a proper 3-coloring
of `G` and `|A| + |B| ≤ 2 * k - 1` (`k ≥ 1`), then `GraphBound G k`. -/
theorem graphBound_of_threeColorable_sum [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hsz : A.card + B.card ≤ 2 * k - 1) :
    GraphBound G k := by
  have hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k - 1 := by
    intro z hzC
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset z ⊆ A ∪ B := by
      intro w hw
      have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp hw
      rcases hcov w with hwA | hwB | hwC
      · exact Finset.mem_union_left _ hwA
      · exact Finset.mem_union_right _ hwB
      · exact absurd hzw (hC z hzC w hwC)
    calc (G.neighborFinset z).card
      _ ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 * k - 1 := hsz
  rcases le_total A.card B.card with hle | hle
  · refine graphBound_of_threeColorable_sharp_local hk A B C hAB hAC hBC hcov hA hB hC ?_ hdegC
    intro y _
    have h1 : (G.neighborFinset y ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · refine graphBound_of_threeColorable_sharp_local hk B A C hAB.symm hBC hAC
      (fun v ↦ by rcases hcov v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      hB hA hC ?_ hdegC
    intro y _
    have h1 : (G.neighborFinset y ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega

/-- **Theorem 40b (threshold form).** -/
theorem graphThreshold_le_of_threeColorable_sum [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hsz : A.card + B.card ≤ 2 * k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_threeColorable_sum hk A B C hAB hAC hBC hcov hA hB hC hsz)

/-- **Theorem 40b (closed-form symmetric parts bound).** For every proper 3-coloring `(A, B, C)`
of `G`, `graphThreshold G ≤ (|A| + |B| + 2) / 2` (with no degree cap on `G` and no cap on `|C|`). -/
theorem graphThreshold_le_of_threeColorable_sum_parts [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v) :
    graphThreshold G ≤ (A.card + B.card + 2) / 2 :=
  graphThreshold_le_of_threeColorable_sum (k := (A.card + B.card + 2) / 2)
    (by omega) A B C hAB hAC hBC hcov hA hB hC (by omega)

/-- **Theorem 40c (universal 3-colorable order bound: `K(G) ≤ |V| / 3 + 1`).**
Every 3-colorable graph `G` (of any order and any maximum degree) satisfies
`graphThreshold G ≤ Fintype.card α / 3 + 1`, improving the universal `⌊(|V| - 1) / 2⌋` slope
from `1/2` to `1/3`. -/
theorem graphThreshold_le_card_div_three_add_one [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v) :
    graphThreshold G ≤ Fintype.card α / 3 + 1 := by
  have hsum : A.card + B.card + C.card = Fintype.card α := by
    have huniv : A ∪ (B ∪ C) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hcov v
    have hdisj : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj,
      Finset.card_union_of_disjoint hBC]
    omega
  by_cases h1 : A.card ≤ C.card ∧ B.card ≤ C.card
  · have h := graphThreshold_le_of_threeColorable_sum_parts A B C hAB hAC hBC hcov hA hB hC
    omega
  · by_cases h2 : A.card ≤ B.card ∧ C.card ≤ B.card
    · have h := graphThreshold_le_of_threeColorable_sum_parts A C B hAC hAB hBC.symm
        (fun v ↦ by rcases hcov v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        hA hC hB
      omega
    · have h := graphThreshold_le_of_threeColorable_sum_parts B C A hBC hAB.symm hAC.symm
        (fun v ↦ by rcases hcov v with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
        hB hC hA
      omega

/-- **Theorem 40d (symmetric complete tripartite upper bound, unrestricted third part `c`).**
For all `a, b, c : ℕ`, `graphThreshold (K_{a, b, c}) ≤ (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_le_sum (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ (a + b + 2) / 2 := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let V := (i : Fin 3) × Fin (parts i)
  let A : Finset V := Finset.univ.filter fun v ↦ v.1 = 0
  let B : Finset V := Finset.univ.filter fun v ↦ v.1 = 1
  let C : Finset V := Finset.univ.filter fun v ↦ v.1 = 2
  have hcard : ∀ i₀ : Fin 3, (Finset.univ.filter fun v : V ↦ v.1 = i₀).card = parts i₀ := by
    intro i₀
    have heq : (Finset.univ.filter fun v : V ↦ v.1 = i₀) =
        (Finset.univ : Finset (Fin (parts i₀))).image (fun x ↦ ⟨i₀, x⟩) := by
      ext ⟨i, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; subst hi; exact ⟨x, rfl⟩
      · rintro ⟨y, h⟩; exact (Sigma.mk.inj h).1.symm
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact eq_of_heq (Sigma.mk.inj h).2
  have hA_card : A.card = a := hcard 0
  have hB_card : B.card = b := hcard 1
  have h := graphThreshold_le_of_threeColorable_sum_parts
    (G := completeMultipartite parts) A B C
    (by rw [Finset.disjoint_left]; intro v h1 h2; exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide))
    (by rw [Finset.disjoint_left]; intro v h1 h2; exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide))
    (by rw [Finset.disjoint_left]; intro v h1 h2; exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide))
    (fun v ↦ by
      have hlt := v.1.isLt
      rcases (by omega : v.1.val = 0 ∨ v.1.val = 1 ∨ v.1.val = 2) with h0 | h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h0⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h1⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩)))
    (fun u hu v hv hadj ↦ hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    (fun u hu v hv hadj ↦ hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
    (fun u hu v hv hadj ↦ hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
  rwa [hA_card, hB_card] at h

end ThreeColorableSharpUpper

section OneExceptionObstruction

/-- **1-exception pad/party obstruction lemma.**
Like `not_isKStable_of_party` (`Obstruction.lean`), except that one distinguished pad `x₀` is
allowed to rank party vertex `b 0` within its top `k`, provided `b 0` ranks `x₀` at least `k`
positions below `b 2`. No matching is `k`-stable. -/
private theorem not_isKStable_of_party_one_exc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (rank : V → V → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (b : Fin 3 → V) (hb : Function.Injective b)
    (pad : V → Prop) [DecidablePred pad] (mate : V → V) (x₀ : V)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, rank (b r) (b (r + 1)) + k ≤ rank (b r) (b (r + 2)))
    (hb2 : ∀ r, rank (b r) (b (r + 2)) + k ≤ rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hx₀_pad : pad x₀)
    (hb0_x₀ : rank (b 0) (b 2) + k ≤ rank (b 0) x₀)
    (hm : ∀ x, pad x → pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < rank x x)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → rank x y ≤ k →
      (x = x₀ ∧ y = b 0) ∨ (pad y ∧ k < rank y x))
    (μ : Matching V) : ¬ IsKStable G rank k μ := by
  classical
  rintro ⟨hacc, hnb⟩
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.property
  let P : Finset V := Finset.univ.filter pad
  let U : Finset V := P.filter fun x ↦ k < rank x (μ.val x)
  let H : Finset V := P.filter fun x ↦ μ.val x ≠ mate x ∧ rank x (μ.val x) ≤ k
  -- Step 1: mate maps U injectively into H, so |U| ≤ |H|.
  have hU_le_H : U.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn mate ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hxP : pad x := (Finset.mem_filter.mp hx.1).2
      obtain ⟨hmp, hmm, hadj, hr1⟩ := hm x hxP
      obtain ⟨-, -, -, hrm1⟩ := hm (mate x) hmp
      rw [hmm] at hrm1
      have hne_m : μ.val x ≠ mate x := by
        intro hEq; rw [hEq, hr1] at hx; omega
      have hne_mx : μ.val (mate x) ≠ x := by
        intro hEq
        have := congrArg μ.val hEq
        rw [hinv] at this
        exact hne_m this.symm
      have hrm_le : rank (mate x) (μ.val (mate x)) ≤ k := by
        by_contra hgt; push_neg at hgt
        exact hnb x (mate x) ⟨hadj, hne_m, by omega, by omega⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩, by rw [hmm]; exact hne_mx, hrm_le⟩)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : pad x₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
      have h2 : pad x₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
      have := congrArg mate hEq
      rwa [(hm x₁ h1).2.1, (hm x₂ h2).2.1] at this
  -- Step 2: any h ∈ H with ¬(h = x₀ ∧ μ h = b 0) has μ h ∈ U.
  have hH_to_U : ∀ x ∈ H, ¬ (x = x₀ ∧ μ.val x = b 0) → μ.val x ∈ U := by
    intro x hx hno
    rw [Finset.mem_filter] at hx
    have hxP : pad x := (Finset.mem_filter.mp hx.1).2
    have hne_x : μ.val x ≠ x := by
      intro hEq; rw [hEq] at hx; have := hself x hxP; omega
    have hadj : G.Adj x (μ.val x) := (hacc x).resolve_left hne_x
    rcases hlow x (μ.val x) hxP hadj hx.2.1 hx.2.2 with hexc | ⟨hpy, hgt⟩
    · exact absurd hexc hno
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpy⟩, ?_⟩
      rwa [hinv x]
  -- Helper: if x ∈ P and μ x ∉ P, then either x ∈ U or (x = x₀ ∧ μ x = b 0).
  have hP_out : ∀ x ∈ P, ¬ pad (μ.val x) → x ∈ U ∨ (x = x₀ ∧ μ.val x = b 0) := by
    intro x hx hnotp
    have hxP : pad x := (Finset.mem_filter.mp hx).2
    by_cases hgt : k < rank x (μ.val x)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hgt⟩)
    · push_neg at hgt
      have hne_m : μ.val x ≠ mate x := fun hEq ↦ hnotp (hEq ▸ (hm x hxP).1)
      have hxH : x ∈ H := Finset.mem_filter.mpr ⟨hx, hne_m, hgt⟩
      by_contra hno
      push_neg at hno
      have hmemU := hH_to_U x hxH (fun ⟨h1, h2⟩ ↦ hno.2 h1 h2)
      exact hnotp (Finset.mem_filter.mp (Finset.mem_filter.mp hmemU).1).2
  -- Case split on whether μ x₀ = b 0.
  by_cases hmatch : μ.val x₀ = b 0
  · -- Case 2: μ x₀ = b 0, so μ (b 0) = x₀.
    have hμb0 : μ.val (b 0) = x₀ := by rw [← hmatch, hinv]
    let H' : Finset V := H.erase x₀
    let Uhit : Finset V := H'.image μ.val
    have hUhit_sub : Uhit ⊆ U := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_erase.mp hx
      exact hH_to_U x hx'.2 (fun h ↦ hx'.1 h.1)
    have hUhit_card : Uhit.card = H'.card :=
      Finset.card_image_of_injective H' μ.val.injective
    have hH'_card : H.card ≤ H'.card + 1 := by
      dsimp only [H']
      by_cases hx0H : x₀ ∈ H
      · rw [Finset.card_erase_add_one hx0H]
      · rw [Finset.erase_eq_of_notMem hx0H]; omega
    -- At most 1 vertex in U \ Uhit!
    have hUdiff_le : (U \ Uhit).card ≤ 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hUhit_sub
      rw [hUhit_card] at hadd; omega
    -- Any party vertex b r (r ≠ 0) matched to a pad must match into U \ Uhit!
    have hparty_in_diff : ∀ r : Fin 3, r ≠ 0 → pad (μ.val (b r)) → μ.val (b r) ∈ U \ Uhit := by
      intro r hr hpr
      have hmemP : μ.val (b r) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr⟩
      have hnotp : ¬ pad (μ.val (μ.val (b r))) := by
        rw [hinv]; intro hp; exact hpb (b r) r hp rfl
      have hmemU : μ.val (b r) ∈ U := by
        rcases hP_out (μ.val (b r)) hmemP hnotp with hU | ⟨_, hEq⟩
        · exact hU
        · rw [hinv] at hEq; exact absurd (hb hEq) hr
      refine Finset.mem_sdiff.mpr ⟨hmemU, ?_⟩
      intro hhit
      rcases Finset.mem_image.mp hhit with ⟨x, hx, hEq⟩
      have hxP : pad x := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1).2
      have : b r = x := by rw [← hinv (b r), ← hEq, hinv]
      exact hpb x r hxP this.symm
    -- Helper: what b 1 and b 2 can be matched to.
    have hb_ne0 : ∀ r : Fin 3, r ≠ 0 → μ.val (b r) ≠ b 0 := by
      intro r hr hEq
      have : b r = x₀ := by rw [← hinv (b r), hEq, hμb0]
      exact hpb x₀ r hx₀_pad this.symm
    have hblk_01 : μ.val (b 1) = b 1 → False := by
      intro hfix1
      have hadj01 : G.Adj (b 0) (b 1) := hbb 0
      have hne01 : μ.val (b 0) ≠ b 1 := by rw [hμb0]; exact hpb x₀ 1 hx₀_pad
      have h0_1 := hb1 0
      have h1_2 := hb2 1
      change rank (b 0) (b 1) + k ≤ rank (b 0) (b 2) at h0_1
      change rank (b 1) (b 0) + k ≤ rank (b 1) (b 1) at h1_2
      exact hnb (b 0) (b 1) ⟨hadj01, hne01, by rw [hμb0]; omega, by rw [hfix1]; exact h1_2⟩
    have hblk_02 : μ.val (b 2) = b 1 ∨ μ.val (b 2) = b 2 → False := by
      intro hcase
      have hadj02 : G.Adj (b 0) (b 2) := (hbb 2).symm
      have hne02 : μ.val (b 0) ≠ b 2 := by rw [hμb0]; exact hpb x₀ 2 hx₀_pad
      have h2_1 := hb1 2
      have h2_2 := hb2 2
      change rank (b 2) (b 0) + k ≤ rank (b 2) (b 1) at h2_1
      change rank (b 2) (b 1) + k ≤ rank (b 2) (b 2) at h2_2
      have h2_blk : rank (b 2) (b 0) + k ≤ rank (b 2) (μ.val (b 2)) := by
        rcases hcase with h | h <;> rw [h] <;> omega
      exact hnb (b 0) (b 2) ⟨hadj02, hne02, by rw [hμb0]; exact hb0_x₀, h2_blk⟩
    -- Classify μ (b 1) and μ (b 2): both cannot be pads since |U \ Uhit| ≤ 1.
    have hfin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    have hb1_cases : μ.val (b 1) = b 1 ∨ μ.val (b 1) = b 2 ∨ pad (μ.val (b 1)) := by
      rcases hacc (b 1) with hfix | hadj
      · exact Or.inl hfix
      · rcases hbn 1 _ hadj with ⟨s, hs⟩ | hp
        · rcases hfin3 s with rfl | rfl | rfl
          · exact absurd hs (hb_ne0 1 (by decide))
          · exact Or.inl hs
          · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hp)
    have hb2_cases : μ.val (b 2) = b 2 ∨ μ.val (b 2) = b 1 ∨ pad (μ.val (b 2)) := by
      rcases hacc (b 2) with hfix | hadj
      · exact Or.inl hfix
      · rcases hbn 2 _ hadj with ⟨s, hs⟩ | hp
        · rcases hfin3 s with rfl | rfl | rfl
          · exact absurd hs (hb_ne0 2 (by decide))
          · exact Or.inr (Or.inl hs)
          · exact Or.inl hs
        · exact Or.inr (Or.inr hp)
    rcases hb1_cases with h1 | h1 | hp1
    · exact hblk_01 h1
    · exact hblk_02 (Or.inl (by rw [← h1, hinv]))
    · rcases hb2_cases with h2 | h2 | hp2
      · exact hblk_02 (Or.inr h2)
      · exact hblk_02 (Or.inl h2)
      · -- Both μ (b 1) and μ (b 2) are distinct elements of U \ Uhit, contradicting |U \ Uhit| ≤ 1!
        have hm1 : μ.val (b 1) ∈ U \ Uhit := hparty_in_diff 1 (by decide) hp1
        have hm2 : μ.val (b 2) ∈ U \ Uhit := hparty_in_diff 2 (by decide) hp2
        have hne12 : μ.val (b 1) ≠ μ.val (b 2) := fun h ↦ by
          have := hb (μ.val.injective h); exact absurd this (by decide)
        have h2le : 2 ≤ (U \ Uhit).card := by
          have hsub : ({μ.val (b 1), μ.val (b 2)} : Finset V) ⊆ U \ Uhit := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc 2 = ({μ.val (b 1), μ.val (b 2)} : Finset V).card := (Finset.card_pair hne12).symm
            _ ≤ (U \ Uhit).card := Finset.card_le_card hsub
        omega
  · -- Case 1: μ x₀ ≠ b 0 ⇒ μ maps H bijectively onto U ⇒ no party vertex matched to a pad!
    have hH_sub : H.image μ.val ⊆ U := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hH_to_U x hx (fun ⟨h1, h2⟩ ↦ hmatch (h1 ▸ h2))
    have hH_le_U : H.card ≤ U.card := by
      rw [← Finset.card_image_of_injective H μ.val.injective]
      exact Finset.card_le_card hH_sub
    have hEq_img : H.image μ.val = U :=
      Finset.eq_of_subset_of_card_le hH_sub (by rw [Finset.card_image_of_injective H μ.val.injective]; omega)
    have hno_party_pad : ∀ r : Fin 3, ¬ pad (μ.val (b r)) := by
      intro r hpr
      have hmemP : μ.val (b r) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr⟩
      have hnotp : ¬ pad (μ.val (μ.val (b r))) := by
        rw [hinv]; intro hp; exact hpb (b r) r hp rfl
      have hmemU : μ.val (b r) ∈ U := by
        rcases hP_out (μ.val (b r)) hmemP hnotp with hU | ⟨hx0, hEq⟩
        · exact hU
        · exact absurd (hx0 ▸ hEq) hmatch
      rw [← hEq_img] at hmemU
      rcases Finset.mem_image.mp hmemU with ⟨x, hxH, hEq⟩
      have hxP : pad x := (Finset.mem_filter.mp (Finset.mem_filter.mp hxH).1).2
      have : b r = x := by rw [← hinv (b r), ← hEq, hinv]
      exact hpb x r hxP this.symm
    -- Now μ restricts to an involution of {b 0, b 1, b 2}, which has a fixed point → blocking edge!
    have hcl : ∀ r, ∃ s, μ.val (b r) = b s := by
      intro r
      rcases hacc (b r) with hfix | hadj
      · exact ⟨r, hfix⟩
      · rcases hbn r _ hadj with ⟨s, hs⟩ | hp
        · exact ⟨s, hs⟩
        · exact absurd hp (hno_party_pad r)
    choose σ hσ using hcl
    have hσσ : ∀ r, σ (σ r) = r := fun r ↦ hb (by rw [← hσ (σ r), ← hσ r, hinv])
    have hfix_ex : ∃ r : Fin 3, σ r = r := by
      have : ∀ f : Fin 3 → Fin 3, (∀ r, f (f r) = r) → ∃ r, f r = r := by decide
      exact this σ hσσ
    obtain ⟨r, hr⟩ := hfix_ex
    have hfix : μ.val (b r) = b r := by rw [hσ r, hr]
    have e1 : ∀ r : Fin 3, r + 2 + 1 = r := by decide
    have e2 : ∀ r : Fin 3, r + 2 + 2 = r + 1 := by decide
    have e3 : ∀ r : Fin 3, r + 2 ≠ r := by decide
    have e4 : ∀ r s : Fin 3, s = r ∨ s = r + 1 ∨ s = r + 2 := by decide
    have hadj : G.Adj (b (r + 2)) (b r) := by have := hbb (r + 2); rwa [e1] at this
    have hne : μ.val (b (r + 2)) ≠ b r := fun h ↦ e3 r (hb (by rw [← hinv (b (r + 2)), h, hfix]))
    have h1 := hb1 (r + 2); have h2 := hb2 (r + 2)
    rw [e1, e2] at h1; rw [e2] at h2
    have hc : rank (b (r + 2)) (b r) + k ≤ rank (b (r + 2)) (μ.val (b (r + 2))) := by
      rcases e4 r (σ (r + 2)) with hs | hs | hs
      · exact absurd (by rw [hσ, hs]) hne
      · rw [hσ, hs]; exact h1
      · rw [hσ, hs]; omega
    exact hnb _ _ ⟨hadj, hne, hc, by rw [hfix]; exact hb2 r⟩

end OneExceptionObstruction

section UnifiedTripartiteLower

/-- Vertex type for `K_{pA + 1, pB + 1, pA + pB + 1}` with `pA + pB = 2 * k - 2` (`k ≥ 2`,
`1 ≤ pA`, `1 ≤ pB`). -/
private inductive TriV (pA pB : ℕ) where
  | aStar
  | bStar
  | cStar
  | aPad (i : Fin pA)
  | bPad (j : Fin pB)
  | cPad (t : Fin (pA + pB))
  deriving DecidableEq

private def triVEquiv (pA pB : ℕ) :
    TriV pA pB ≃ (Unit ⊕ Unit ⊕ Unit) ⊕ (Fin pA ⊕ Fin pB ⊕ Fin (pA + pB)) where
  toFun
    | .aStar => .inl (.inl ())
    | .bStar => .inl (.inr (.inl ()))
    | .cStar => .inl (.inr (.inr ()))
    | .aPad i => .inr (.inl i)
    | .bPad j => .inr (.inr (.inl j))
    | .cPad t => .inr (.inr (.inr t))
  invFun
    | .inl (.inl ()) => .aStar
    | .inl (.inr (.inl ())) => .bStar
    | .inl (.inr (.inr ())) => .cStar
    | .inr (.inl i) => .aPad i
    | .inr (.inr (.inl j)) => .bPad j
    | .inr (.inr (.inr t)) => .cPad t
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((⟨⟩ | ⟨⟩ | ⟨⟩) | (_ | _ | _)) <;> rfl

private instance (pA pB : ℕ) : Fintype (TriV pA pB) :=
  Fintype.ofEquiv _ (triVEquiv pA pB).symm

/-- Part index in `Fin 3` of a vertex of `TriV pA pB`. -/
private def TriV.part {pA pB : ℕ} : TriV pA pB → Fin 3
  | .aStar => 0
  | .aPad _ => 0
  | .bStar => 1
  | .bPad _ => 1
  | .cStar => 2
  | .cPad _ => 2

/-- The complete tripartite graph `K_{pA + 1, pB + 1, pA + pB + 1}` on `TriV pA pB`. -/
private def triGraph (pA pB : ℕ) : SimpleGraph (TriV pA pB) where
  Adj u v := u.part ≠ v.part
  symm _ _ h := h.symm
  loopless _ h := h rfl

private instance (pA pB : ℕ) : DecidableRel (triGraph pA pB).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.part ≠ v.part))

private lemma tri_card_part0 (pA pB : ℕ) :
    (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 0).card = pA + 1 := by
  have h1 : (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 0) =
      insert TriV.aStar (Finset.univ.image TriV.aPad) := by
    ext v; cases v <;> simp [TriV.part]
  rw [h1, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  · simp
  · simp

private lemma tri_card_part1 (pA pB : ℕ) :
    (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 1).card = pB + 1 := by
  have h1 : (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 1) =
      insert TriV.bStar (Finset.univ.image TriV.bPad) := by
    ext v; cases v <;> simp [TriV.part]
  rw [h1, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  · simp
  · simp

private lemma tri_card_part2 (pA pB : ℕ) :
    (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 2).card = pA + pB + 1 := by
  have h1 : (Finset.univ.filter fun v : TriV pA pB ↦ v.part = 2) =
      insert TriV.cStar (Finset.univ.image TriV.cPad) := by
    ext v; cases v <;> simp [TriV.part]
  rw [h1, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  · simp
  · simp

private lemma triGraph_degree (pA pB : ℕ) (u : TriV pA pB) :
    (triGraph pA pB).degree u = match u.part.val with
      | 0 => pA + 2 * pB + 2
      | 1 => 2 * pA + pB + 2
      | _ => pA + pB + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (triGraph pA pB).neighborFinset u =
      Finset.univ.filter (fun v : TriV pA pB ↦ v.part ≠ u.part) := by
    ext v; simp [SimpleGraph.mem_neighborFinset, triGraph, ne_comm]
  rw [hnb]
  have htot : Fintype.card (TriV pA pB) = 2 * pA + 2 * pB + 3 := by
    rw [Fintype.card_congr (triVEquiv pA pB)]; simp; omega
  have hsub : ∀ p0 : Fin 3, (Finset.univ.filter fun v : TriV pA pB ↦ v.part = p0).card +
      (Finset.univ.filter fun v : TriV pA pB ↦ v.part ≠ p0).card = 2 * pA + 2 * pB + 3 := fun p0 ↦ by
    simpa [htot] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (TriV pA pB))) (p := fun v ↦ v.part = p0)
  cases u with
  | aStar | aPad _ =>
    have := hsub 0; rw [tri_card_part0] at this
    change (Finset.univ.filter fun v : TriV pA pB ↦ v.part ≠ 0).card = pA + 2 * pB + 2; omega
  | bStar | bPad _ =>
    have := hsub 1; rw [tri_card_part1] at this
    change (Finset.univ.filter fun v : TriV pA pB ↦ v.part ≠ 1).card = 2 * pA + pB + 2; omega
  | cStar | cPad _ =>
    have := hsub 2; rw [tri_card_part2] at this
    change (Finset.univ.filter fun v : TriV pA pB ↦ v.part ≠ 2).card = pA + pB + 2; omega

/-- Cyclic distance in `Fin m`: returns `0` iff `i = j`, else in `1 .. m - 1`. -/
private def cycDistTCS {m : ℕ} (i j : Fin m) : ℕ :=
  (j.val + m - i.val) % m

private lemma cycDistTCS_lt {m : ℕ} (hm : 0 < m) (i j : Fin m) : cycDistTCS i j < m :=
  Nat.mod_lt _ hm

private lemma cycDistTCS_eq_zero_iff {m : ℕ} (i j : Fin m) : cycDistTCS i j = 0 ↔ i = j := by
  unfold cycDistTCS
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    by_cases hle : i.val ≤ j.val
    · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro rfl
    have h1 : i.val + m - i.val = m := by omega
    rw [h1, Nat.mod_self]

private lemma cycDistTCS_inj {m : ℕ} (i j₁ j₂ : Fin m) (h : cycDistTCS i j₁ = cycDistTCS i j₂) :
    j₁ = j₂ := by
  unfold cycDistTCS at h
  have hi := i.isLt; have h1 := j₁.isLt; have h2 := j₂.isLt
  have hval : ∀ j : Fin m, (j.val + m - i.val) % m =
      if i.val ≤ j.val then j.val - i.val else j.val + m - i.val := by
    intro j; have hj := j.isLt
    split_ifs with hle
    · have : j.val + m - i.val = (j.val - i.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hval j₁, hval j₂] at h
  split_ifs at h <;> exact Fin.ext (by omega)

private lemma cycDistTCS_symm_add {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    cycDistTCS i j + cycDistTCS j i = m := by
  unfold cycDistTCS
  have hi := i.isLt; have hj := j.isLt
  have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  by_cases hlt : i.val < j.val
  · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have h2 : i.val + m - j.val = (i.val - j.val) + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Index in `Fin (pA + pB)` of `aPad i` (`i.val`) and `bPad j` (`pA + j.val`). -/
private def aFin {pA pB : ℕ} (i : Fin pA) : Fin (pA + pB) := ⟨i.val, by omega⟩
private def bFin {pA pB : ℕ} (j : Fin pB) : Fin (pA + pB) := ⟨pA + j.val, by omega⟩

/-- Closed-form unified 1-exception strict ranking on `triGraph pA pB` (`pA + pB = 2 * k - 2`,
`k ≥ 2`, `1 ≤ pA`, `1 ≤ pB`). -/
private def triRank (k pA pB : ℕ) : TriV pA pB → TriV pA pB → ℕ
  | .aStar, .bStar => 1
  | .aStar, .cStar => k + 1
  | .aStar, .cPad t => if t.val < k - 1 then 2 + t.val else 3 + t.val
  | .aStar, .bPad j => (pA + pB) + 3 + j.val
  | .aStar, _ => pA + 2 * pB + 3
  | .bStar, .cStar => 1
  | .bStar, .aStar => k + 1
  | .bStar, .cPad t => if t.val < k - 1 then 2 + t.val else 3 + t.val
  | .bStar, .aPad i => (pA + pB) + 3 + i.val
  | .bStar, _ => 2 * pA + pB + 3
  | .cStar, .aStar => 1
  | .cStar, .bStar => k + 1
  | .cStar, .aPad i => if i.val < k - 1 then 2 + i.val else 3 + i.val
  | .cStar, .bPad j => if pA + j.val < k - 1 then 2 + (pA + j.val) else 3 + (pA + j.val)
  | .cStar, _ => pA + pB + 3
  | .cPad t, .aPad i => 1 + cycDistTCS t (aFin i)
  | .cPad t, .bPad j => 1 + cycDistTCS t (bFin j)
  | .cPad _, .aStar => pA + pB + 1
  | .cPad _, .bStar => pA + pB + 2
  | .cPad _, _ => pA + pB + 3
  | .aPad i, .cPad t =>
      let d := cycDistTCS (aFin i) t
      if d < k - 1 then 1 + d else 1 + pB + d
  | .aPad _, .bPad j => k + j.val
  | .aPad _, .bStar => pA + 2 * pB + 1
  | .aPad _, .cStar => pA + 2 * pB + 2
  | .aPad _, _ => pA + 2 * pB + 3
  | .bPad j, .cPad t =>
      let d := cycDistTCS (bFin j) t
      if j.val = 0 then (if d < k - 1 then 1 + d else 2 + d)
      else (if d < k - 1 then 1 + d else 1 + pA + d)
  | .bPad j, .aStar => if j.val = 0 then k else 2 * pA + pB + 1
  | .bPad j, .aPad i => if j.val = 0 then pA + pB + 2 + i.val else k + i.val
  | .bPad _, .cStar => 2 * pA + pB + 2
  | .bPad _, _ => 2 * pA + pB + 3

private def triProfile {k pA pB : ℕ} (hk : 2 ≤ k) (hpA : 1 ≤ pA) (hpB : 1 ≤ pB)
    (hm : pA + pB = 2 * k - 2) : GraphProfile (triGraph pA pB) where
  rank := triRank k pA pB
  rank_pos i j hadj := by
    have hmp : 0 < pA + pB := by omega
    rcases i with _ | _ | _ | i | j' | t <;> rcases j with _ | _ | _ | i2 | j2 | t2 <;>
      simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at hadj <;>
      simp only [triRank] <;> (try split_ifs) <;> omega
  rank_le i j hadj := by
    have hdeg := triGraph_degree pA pB i
    rw [hdeg]
    have hmp : 0 < pA + pB := by omega
    rcases i with _ | _ | _ | i | j' | t <;> rcases j with _ | _ | _ | i2 | j2 | t2 <;>
      simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at hadj ⊢ <;>
      simp only [triRank] <;>
      (try have := i2.isLt) <;> (try have := j2.isLt) <;> (try have := t2.isLt) <;>
      (try have := cycDistTCS_lt hmp t (aFin i2)) <;>
      (try have := cycDistTCS_lt hmp t (bFin j2)) <;>
      (try have := cycDistTCS_lt hmp (aFin i) t2) <;>
      (try have := cycDistTCS_lt hmp (bFin j') t2) <;>
      (try split_ifs) <;> omega
  rank_inj i j₁ j₂ h₁ h₂ heq := by
    have hmp : 0 < pA + pB := by omega
    cases i with
    | aStar =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := b1.isLt) <;> (try have := b2.isLt) <;>
        (try have := c1.isLt) <;> (try have := c2.isLt) <;>
        (try split_ifs at heq) <;> (try omega) <;>
        first | exact congrArg TriV.bPad (Fin.ext (by omega)) | exact congrArg TriV.cPad (Fin.ext (by omega))
    | bStar =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := a1.isLt) <;> (try have := a2.isLt) <;>
        (try have := c1.isLt) <;> (try have := c2.isLt) <;>
        (try split_ifs at heq) <;> (try omega) <;>
        first | exact congrArg TriV.aPad (Fin.ext (by omega)) | exact congrArg TriV.cPad (Fin.ext (by omega))
    | cStar =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := a1.isLt) <;> (try have := a2.isLt) <;>
        (try have := b1.isLt) <;> (try have := b2.isLt) <;>
        (try split_ifs at heq) <;> (try omega) <;>
        first | exact congrArg TriV.aPad (Fin.ext (by omega)) | exact congrArg TriV.bPad (Fin.ext (by omega))
    | aPad i =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := b1.isLt) <;> (try have := b2.isLt) <;>
        (try have := cycDistTCS_lt hmp (aFin i) c1) <;> (try have := cycDistTCS_lt hmp (aFin i) c2) <;>
        (try split_ifs at heq) <;> (try omega)
      · exact congrArg TriV.bPad (Fin.ext (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (aFin i) c1 c2 (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (aFin i) c1 c2 (by omega))
    | bPad j' =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := a1.isLt) <;> (try have := a2.isLt) <;>
        (try have := cycDistTCS_lt hmp (bFin j') c1) <;> (try have := cycDistTCS_lt hmp (bFin j') c2) <;>
        (try split_ifs at heq) <;> (try omega)
      · exact congrArg TriV.aPad (Fin.ext (by omega))
      · exact congrArg TriV.aPad (Fin.ext (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (bFin j') c1 c2 (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (bFin j') c1 c2 (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (bFin j') c1 c2 (by omega))
      · exact congrArg TriV.cPad (cycDistTCS_inj (bFin j') c1 c2 (by omega))
    | cPad t =>
      rcases j₁ with _ | _ | _ | a1 | b1 | c1 <;> rcases j₂ with _ | _ | _ | a2 | b2 | c2 <;>
        simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at h₁ h₂ <;>
        simp only [triRank] at heq <;> (try rfl) <;>
        (try have := a1.isLt) <;> (try have := a2.isLt) <;>
        (try have := b1.isLt) <;> (try have := b2.isLt) <;>
        (try have := cycDistTCS_lt hmp t (aFin a1)) <;> (try have := cycDistTCS_lt hmp t (aFin a2)) <;>
        (try have := cycDistTCS_lt hmp t (bFin b1)) <;> (try have := cycDistTCS_lt hmp t (bFin b2)) <;>
        (try omega)
      · have hEq := cycDistTCS_inj t (aFin a1) (aFin a2) (by omega)
        exact congrArg TriV.aPad (Fin.ext (by simpa [aFin] using congrArg Fin.val hEq))
      · exfalso
        have hEq := cycDistTCS_inj t (aFin a1) (bFin b2) (by omega)
        have hval := congrArg Fin.val hEq; dsimp [aFin, bFin] at hval; omega
      · exfalso
        have hEq := cycDistTCS_inj t (bFin b1) (aFin a2) (by omega)
        have hval := congrArg Fin.val hEq; dsimp [aFin, bFin] at hval; omega
      · have hEq := cycDistTCS_inj t (bFin b1) (bFin b2) (by omega)
        have hval := congrArg Fin.val hEq; dsimp [bFin] at hval
        exact congrArg TriV.bPad (Fin.ext (by omega))
  rank_self i := by
    rw [triGraph_degree pA pB i]
    rcases i with _ | _ | _ | i | j | t <;> simp [TriV.part, triRank]

private def isTriPad {pA pB : ℕ} : TriV pA pB → Prop
  | .aPad _ => True
  | .bPad _ => True
  | .cPad _ => True
  | _ => False

private instance {pA pB : ℕ} : DecidablePred (@isTriPad pA pB) := fun v ↦ by
  cases v <;> unfold isTriPad <;> infer_instance

private def triMate {pA pB : ℕ} : TriV pA pB → TriV pA pB
  | .aPad i => .cPad (aFin i)
  | .bPad j => .cPad (bFin j)
  | .cPad t =>
      if h : t.val < pA then .aPad ⟨t.val, h⟩
      else .bPad ⟨t.val - pA, by omega⟩
  | v => v

private theorem not_graphBound_triGraph {k pA pB : ℕ} (hk : 2 ≤ k) (hpA : 1 ≤ pA) (hpB : 1 ≤ pB)
    (hm : pA + pB = 2 * k - 2) : ¬ GraphBound (triGraph pA pB) k := by
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb (triProfile hk hpA hpB hm)
  let b : Fin 3 → TriV pA pB := fun r ↦ match r.val with
    | 0 => .aStar
    | 1 => .bStar
    | _ => .cStar
  let x₀ : TriV pA pB := .bPad ⟨0, by omega⟩
  refine not_isKStable_of_party_one_exc (triGraph pA pB) (triProfile hk hpA hpB hm).rank k
    (by omega) b ?_ isTriPad triMate x₀ ?_ ?_ ?_ ?_ ?_ trivial ?_ ?_ ?_ ?_ μ hμ
  · intro r s hEq
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> rcases hfin3 s with rfl | rfl | rfl <;>
      first | rfl | (simp [b] at hEq)
  · intro r
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> simp [b, triGraph, TriV.part]
  · intro r
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> (simp [b, triProfile, triRank]; omega)
  · intro r
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> (simp [b, triProfile, triRank]; omega)
  · intro r y _
    rcases y with _ | _ | _ | i | j | t
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inr trivial
  · intro x r hx hEq
    have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> (subst hEq; exact hx)
  · change triRank k pA pB .aStar .cStar + k ≤ triRank k pA pB .aStar (.bPad ⟨0, by omega⟩)
    simp [triRank]; omega
  · intro x hx
    rcases x with _ | _ | _ | i | j | t
    · exact False.elim hx
    · exact False.elim hx
    · exact False.elim hx
    · refine ⟨trivial, ?_, by simp [triMate, triGraph, TriV.part], ?_⟩
      · simp [triMate, aFin, i.isLt]
      · change triRank k pA pB (.aPad i) (.cPad (aFin i)) = 1
        have h0 : cycDistTCS (aFin (pB := pB) i) (aFin (pB := pB) i) = 0 :=
          (cycDistTCS_eq_zero_iff _ _).mpr rfl
        simp [triRank, h0]; omega
    · refine ⟨trivial, ?_, by simp [triMate, triGraph, TriV.part], ?_⟩
      · have hnot : ¬ (pA + j.val < pA) := by omega
        simp [triMate, bFin, hnot]
      · change triRank k pA pB (.bPad j) (.cPad (bFin j)) = 1
        have h0 : cycDistTCS (bFin (pA := pA) j) (bFin (pA := pA) j) = 0 :=
          (cycDistTCS_eq_zero_iff _ _).mpr rfl
        simp [triRank, h0]; split_ifs <;> omega
    · by_cases ht : t.val < pA
      · simp only [triMate, dif_pos ht]
        refine ⟨trivial, congrArg TriV.cPad (Fin.ext rfl), by simp [triGraph, TriV.part], ?_⟩
        change triRank k pA pB (.cPad t) (.aPad ⟨t.val, ht⟩) = 1
        simp only [triRank]
        have hEq : aFin (pB := pB) ⟨t.val, ht⟩ = t := Fin.ext rfl
        rw [hEq, (cycDistTCS_eq_zero_iff t t).mpr rfl]
      · simp only [triMate, dif_neg ht]
        refine ⟨trivial, congrArg TriV.cPad (Fin.ext (by dsimp [bFin]; omega)),
          by simp [triGraph, TriV.part], ?_⟩
        change triRank k pA pB (.cPad t) (.bPad ⟨t.val - pA, by omega⟩) = 1
        simp only [triRank]
        have hEq : bFin (pA := pA) ⟨t.val - pA, by omega⟩ = t := Fin.ext (by dsimp [bFin]; omega)
        rw [hEq, (cycDistTCS_eq_zero_iff t t).mpr rfl]
  · intro x hx
    rcases x with _ | _ | _ | i | j | t
    · exact False.elim hx
    · exact False.elim hx
    · exact False.elim hx
    · change k < triRank k pA pB (.aPad i) (.aPad i); simp [triRank]; omega
    · change k < triRank k pA pB (.bPad j) (.bPad j); simp [triRank]; omega
    · change k < triRank k pA pB (.cPad t) (.cPad t); simp [triRank]; omega
  · intro x y hx hadj hne hrk
    change triRank k pA pB x y ≤ k at hrk
    have hmp : 0 < pA + pB := by omega
    rcases x with _ | _ | _ | i | j | t <;> rcases y with _ | _ | _ | i2 | j2 | t2 <;>
      simp only [isTriPad, triGraph, TriV.part, ne_eq, not_true_eq_false] at hx hadj
    · -- aPad i -> bStar: rank = pA + 2*pB + 1 > k
      simp [triRank] at hrk; omega
    · -- aPad i -> cStar: rank = pA + 2*pB + 2 > k
      simp [triRank] at hrk; omega
    · -- aPad i -> bPad j2: rank = k + j2.val ≤ k ⇒ j2.val = 0 ⇒ rank(bPad 0, aPad i) = pA + pB + 2 + i > k
      simp only [triRank] at hrk
      have hj0 : j2.val = 0 := by omega
      right; refine ⟨trivial, ?_⟩
      change k < triRank k pA pB (.bPad j2) (.aPad i)
      simp [triRank, hj0]; omega
    · -- aPad i -> cPad t2: d < k - 1 and d ≠ 0 ⇒ cycDist t2 (aFin i) = m - d ≥ k ⇒ rank ≥ k + 1
      have hne_fin : aFin i ≠ t2 := fun h ↦ hne (by simp [triMate, h])
      have hsymm := cycDistTCS_symm_add hne_fin
      simp only [triRank] at hrk
      split_ifs at hrk with hd
      · right; refine ⟨trivial, ?_⟩
        change k < triRank k pA pB (.cPad t2) (.aPad i)
        simp [triRank]; omega
      · omega
    · -- bPad j -> aStar: rank ≤ k forces j.val = 0, which is the unique exception (x₀, b 0)!
      simp only [triRank] at hrk
      split_ifs at hrk with hj0
      · left; exact ⟨congrArg TriV.bPad (Fin.ext hj0), rfl⟩
      · omega
    · -- bPad j -> cStar
      simp [triRank] at hrk; omega
    · -- bPad j -> aPad i2: rank ≤ k forces j.val ≠ 0 and i2.val = 0 ⇒ rank(aPad i2, bPad j) = k + j.val > k
      simp only [triRank] at hrk
      split_ifs at hrk with hj0
      · omega
      · right; refine ⟨trivial, ?_⟩
        change k < triRank k pA pB (.aPad i2) (.bPad j)
        simp [triRank]; omega
    · -- bPad j -> cPad t2
      have hne_fin : bFin j ≠ t2 := fun h ↦ hne (by simp [triMate, h])
      have hsymm := cycDistTCS_symm_add hne_fin
      simp only [triRank] at hrk
      split_ifs at hrk with hj0 hd hd2
      · right; refine ⟨trivial, ?_⟩
        change k < triRank k pA pB (.cPad t2) (.bPad j)
        simp [triRank]; omega
      · omega
      · right; refine ⟨trivial, ?_⟩
        change k < triRank k pA pB (.cPad t2) (.bPad j)
        simp [triRank]; omega
      · omega
    · -- cPad t -> aStar
      simp [triRank] at hrk; omega
    · -- cPad t -> bStar
      simp [triRank] at hrk; omega
    · -- cPad t -> aPad i2: 1 + cycDist t (aFin i2) ≤ k and t ≠ aFin i2 ⇒ cycDist (aFin i2) t ≥ k - 1
      have hne_fin : t ≠ aFin i2 := by
        intro hEq; apply hne
        have hval : t.val = i2.val := congrArg Fin.val hEq
        have ht : t.val < pA := by omega
        simp only [triMate, dif_pos ht]
        exact congrArg TriV.aPad (Fin.ext (by dsimp; omega))
      have hsymm := cycDistTCS_symm_add hne_fin
      simp only [triRank] at hrk
      right; refine ⟨trivial, ?_⟩
      change k < triRank k pA pB (.aPad i2) (.cPad t)
      simp only [triRank]; split_ifs <;> omega
    · -- cPad t -> bPad j2
      have hne_fin : t ≠ bFin j2 := by
        intro hEq; apply hne
        have hval : t.val = pA + j2.val := congrArg Fin.val hEq
        have ht : ¬ (t.val < pA) := by omega
        simp only [triMate, dif_neg ht]
        exact congrArg TriV.bPad (Fin.ext (by dsimp; omega))
      have hsymm := cycDistTCS_symm_add hne_fin
      simp only [triRank] at hrk
      right; refine ⟨trivial, ?_⟩
      change k < triRank k pA pB (.bPad j2) (.cPad t)
      simp only [triRank]; split_ifs <;> omega

/-- Embed `triGraph pA pB` into `completeMultipartite (a, b, c)` whenever `pA + 1 ≤ a`,
`pB + 1 ≤ b`, `pA + pB + 1 ≤ c`. -/
private lemma graphThreshold_completeTripartite_ge_of_triGraph {a b c k pA pB : ℕ}
    (hk : 2 ≤ k) (hpA : 1 ≤ pA) (hpB : 1 ≤ pB) (hm : pA + pB = 2 * k - 2)
    (ha : pA + 1 ≤ a) (hb : pB + 1 ≤ b) (hc : pA + pB + 1 ≤ c) :
    k + 1 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let emb : TriV pA pB → (i : Fin 3) × Fin (parts i) := fun v ↦
    match v with
    | .aStar => ⟨0, ⟨0, by dsimp [parts]; omega⟩⟩
    | .aPad i => ⟨0, ⟨i.val + 1, by dsimp [parts]; omega⟩⟩
    | .bStar => ⟨1, ⟨0, by dsimp [parts]; omega⟩⟩
    | .bPad j => ⟨1, ⟨j.val + 1, by dsimp [parts]; omega⟩⟩
    | .cStar => ⟨2, ⟨0, by dsimp [parts]; omega⟩⟩
    | .cPad t => ⟨2, ⟨t.val + 1, by dsimp [parts]; omega⟩⟩
  have hinj : Function.Injective emb := by
    intro u v hEq
    cases u <;> cases v <;> simp only [emb] at hEq
    all_goals first
      | rfl
      | (have h1 := (Sigma.mk.inj hEq).1; exact absurd h1 (by decide))
      | (have h2 := eq_of_heq (Sigma.mk.inj hEq).2
         have hval := congrArg Fin.val h2; dsimp at hval
         first
           | omega
           | exact congrArg TriV.aPad (Fin.ext (by omega))
           | exact congrArg TriV.bPad (Fin.ext (by omega))
           | exact congrArg TriV.cPad (Fin.ext (by omega)))
  have hmap : ∀ u v, (triGraph pA pB).Adj u v → (completeMultipartite parts).Adj (emb u) (emb v) := by
    intro u v hadj
    cases u <;> cases v <;> simp only [triGraph, TriV.part, ne_eq, not_true_eq_false] at hadj <;>
      simp [emb, completeMultipartite]
  have hnot : ¬ GraphBound (completeMultipartite parts) k := by
    intro hgb
    exact not_graphBound_triGraph hk hpA hpB hm (hgb.of_injective emb hinj hmap)
  refine le_graphThreshold fun j _ hgb ↦ ?_
  by_contra hlt
  refine hnot fun p ↦ ?_
  obtain ⟨μ, hacc, hnb⟩ := hgb p
  exact ⟨μ, hacc, fun u v ⟨ha, hne, h1, h2⟩ ↦ hnb u v ⟨ha, hne, by omega, by omega⟩⟩

/-- Helper: swapping parts `0` and `1` of `K_{a, b, c}` preserves `graphThreshold`. -/
private lemma graphThreshold_completeTripartite_swap_ab (a b c : ℕ) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) =
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => b | 1 => a | _ => c)) := by
  let p1 : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  let p2 : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => b | 1 => a | _ => c
  let sw : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2
  have hp12 : ∀ i : Fin 3, p1 i = p2 (sw i) := by
    rintro ⟨_ | _ | _ | n, hn⟩; rfl; rfl; rfl; omega
  have hp21 : ∀ i : Fin 3, p2 i = p1 (sw i) := by
    rintro ⟨_ | _ | _ | n, hn⟩; rfl; rfl; rfl; omega
  let f : ((i : Fin 3) × Fin (p1 i)) → ((i : Fin 3) × Fin (p2 i)) :=
    fun ⟨i, x⟩ ↦ ⟨sw i, ⟨x.val, by rw [← hp12 i]; exact x.isLt⟩⟩
  let g : ((i : Fin 3) × Fin (p2 i)) → ((i : Fin 3) × Fin (p1 i)) :=
    fun ⟨i, x⟩ ↦ ⟨sw i, ⟨x.val, by rw [← hp21 i]; exact x.isLt⟩⟩
  have hfg : ∀ v, g (f v) = v := by
    rintro ⟨⟨_ | _ | _ | n, hn⟩, x⟩
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · omega
  have hgf : ∀ v, f (g v) = v := by
    rintro ⟨⟨_ | _ | _ | n, hn⟩, x⟩
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    · omega
  have hsw_inj : Function.Injective sw := by
    have : ∀ i j : Fin 3, sw i = sw j → i = j := by decide
    exact fun i j h ↦ this i j h
  apply le_antisymm
  · obtain ⟨hk, hgb⟩ := graphThreshold_spec (completeMultipartite p2)
    exact graphThreshold_le hk (hgb.of_injective f (Function.LeftInverse.injective hfg)
      (fun ⟨i, _⟩ ⟨j, _⟩ hadj h ↦ hadj (hsw_inj h)))
  · obtain ⟨hk, hgb⟩ := graphThreshold_spec (completeMultipartite p1)
    exact graphThreshold_le hk (hgb.of_injective g (Function.LeftInverse.injective hgf)
      (fun ⟨i, _⟩ ⟨j, _⟩ hadj h ↦ hadj (hsw_inj h)))

/-- **Theorem 40e (general complete tripartite lower bound).**
For every `k ≥ 1` and `a, b, c : ℕ` with `1 ≤ a`, `1 ≤ b`, `2 * k ≤ a + b`, and `2 * k - 1 ≤ c`,
`k + 1 ≤ graphThreshold (K_{a, b, c})`. -/
theorem graphThreshold_completeTripartite_ge_of_sum {a b c k : ℕ} (hk : 1 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 * k ≤ a + b) (hc : 2 * k - 1 ≤ c) :
    k + 1 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) := by
  by_cases ha1 : a = 1
  · subst ha1
    exact graphThreshold_completeTripartite_ge_of_apex (a := 1) (b := b) (c := c) (k := k)
      hk le_rfl (by omega) hc
  · by_cases hb1 : b = 1
    · subst hb1
      rw [graphThreshold_completeTripartite_swap_ab a 1 c]
      exact graphThreshold_completeTripartite_ge_of_apex (a := 1) (b := a) (c := c) (k := k)
        hk le_rfl (by omega) hc
    · by_cases hk1 : k = 1
      · subst hk1
        exact graphThreshold_completeTripartite_ge_of_apex (a := a) (b := b) (c := c) (k := 1)
          le_rfl ha hb hc
      · -- Now k ≥ 2, a ≥ 2, b ≥ 2, a + b ≥ 2k, c ≥ 2k - 1.
        let pA := min (a - 1) (2 * k - 3)
        let pB := 2 * k - 2 - pA
        have hpA : 1 ≤ pA := by omega
        have hpB : 1 ≤ pB := by omega
        have hm : pA + pB = 2 * k - 2 := by omega
        exact graphThreshold_completeTripartite_ge_of_triGraph (by omega) hpA hpB hm
          (by omega) (by omega) (by omega)

/-- **Theorem 40f (exact complete tripartite threshold whenever `c ≥ 2 * ⌊(a + b) / 2⌋ - 1`).**
For all `1 ≤ a`, `1 ≤ b`, and `2 * ((a + b) / 2) - 1 ≤ c`,
`graphThreshold (K_{a, b, c}) = (a + b + 2) / 2`. -/
theorem graphThreshold_completeTripartite_eq_of_large_third {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 2 * ((a + b) / 2) - 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) = (a + b + 2) / 2 := by
  apply le_antisymm
  · exact graphThreshold_completeTripartite_le_sum a b c
  · have h := graphThreshold_completeTripartite_ge_of_sum (a := a) (b := b) (c := c)
      (k := (a + b) / 2) (by omega) ha hb (by omega) hc
    have heq : (a + b) / 2 + 1 = (a + b + 2) / 2 := by omega
    rwa [heq] at h

/-- **Theorem 40g (exact threshold of `K_{2, b, c}` for all odd `b ≤ c` and all `b < c`).**
Resolves both halves of Theorem 39's within-1 sandwich on `K_{2, b, c}` except the single
even-diagonal family `K_{2, 2m, 2m}`. -/
theorem graphThreshold_completeTripartite_two_eq {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c)
    (h : b % 2 = 1 ∨ b < c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 2 | 1 => b | _ => c)) = (b + 4) / 2 := by
  have hc : 2 * ((2 + b) / 2) - 1 ≤ c := by rcases h with hodd | hlt <;> omega
  have heq := graphThreshold_completeTripartite_eq_of_large_third (a := 2) (b := b) (c := c)
    (by omega) hb hc
  have harith : (2 + b + 2) / 2 = (b + 4) / 2 := by omega
  rwa [harith] at heq

/-- **Theorem 40h (exact threshold of `K_{t, t, c}` for all `t ≥ 1, c ≥ 2 * t - 1`).** -/
theorem graphThreshold_completeTripartite_sym_third_eq {t c : ℕ} (ht : 1 ≤ t)
    (hc : 2 * t - 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => t | 1 => t | _ => c)) = t + 1 := by
  have heq := graphThreshold_completeTripartite_eq_of_large_third (a := t) (b := t) (c := c)
    ht ht (by omega)
  have harith : (t + t + 2) / 2 = t + 1 := by omega
  rwa [harith] at heq

/-- **Theorem 40i (exact pointwise sharpness at EVERY split `a + b = 2 * k`, `1 ≤ a, 1 ≤ b`).**
For every `k ≥ 1` and every split `a + b = 2 * k` (`1 ≤ a`, `1 ≤ b`), there exists a 3-colorable
graph `(A, B, C)` with `|A| = a`, `|B| = b`, `|C| = 2 * k - 1`, and `graphThreshold G = k + 1`
(attained by `K_{a, b, 2 * k - 1}`). -/
theorem exists_threeColorable_sum_sharp {k a b : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = 2 * k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B C : Finset V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C) ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v) ∧
      A.card = a ∧ B.card = b ∧ C.card = 2 * k - 1 ∧ graphThreshold G = k + 1 := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => 2 * k - 1
  let V := (i : Fin 3) × Fin (parts i)
  let A : Finset V := Finset.univ.filter fun v ↦ v.1 = 0
  let B : Finset V := Finset.univ.filter fun v ↦ v.1 = 1
  let C : Finset V := Finset.univ.filter fun v ↦ v.1 = 2
  have hcard : ∀ i₀ : Fin 3, (Finset.univ.filter fun v : V ↦ v.1 = i₀).card = parts i₀ := by
    intro i₀
    have heq : (Finset.univ.filter fun v : V ↦ v.1 = i₀) =
        (Finset.univ : Finset (Fin (parts i₀))).image (fun x ↦ ⟨i₀, x⟩) := by
      ext ⟨i, x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; subst hi; exact ⟨x, rfl⟩
      · rintro ⟨y, h⟩; exact (Sigma.mk.inj h).1.symm
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y h; exact eq_of_heq (Sigma.mk.inj h).2
  have hthr : graphThreshold (completeMultipartite parts) = k + 1 := by
    have h := graphThreshold_completeTripartite_eq_of_large_third (a := a) (b := b)
      (c := 2 * k - 1) ha hb (by omega)
    have harith : (a + b + 2) / 2 = k + 1 := by omega
    rwa [harith] at h
  refine ⟨V, inferInstance, inferInstance, completeMultipartite parts, inferInstance,
    A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcard 0, hcard 1, hcard 2, hthr⟩
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  · intro v
    have hlt := v.1.isLt
    rcases (by omega : v.1.val = 0 ∨ v.1.val = 1 ∨ v.1.val = 2) with h0 | h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h0⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h1⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h2⟩))
  · intro u hu v hv hadj
    exact hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu v hv hadj
    exact hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu v hv hadj
    exact hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

end UnifiedTripartiteLower

end Roommates
