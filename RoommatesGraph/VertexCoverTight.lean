import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.HighDegBipartite
import RoommatesGraph.CompleteLower
import RoommatesGraph.ApexTripartite
import RoommatesGraph.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tight vertex-cover stability threshold bounds, exact `V(4) = 3`, and exact `K(S_{6,3}) = 4` (Theorem 38)

With **no maximum-degree cap on `G`**, we sharpen Theorem 34's vertex-cover bound by `2` in the
degree-plus-cover sum (`d_{G[S]}(u) + |S| ≤ 2k + 2` together with `|S| ≤ 2k - 1`), saving `1`
unit of threshold across all `τ(G) ≥ 3` and proving exact `V(4) = 3`.

The key extra ingredient beyond Theorem 34 (`VertexCoverGeneral.lean`) is a two-stage
maximal-matching plus Gale–Shapley rematching argument over **all of `G`**: first take a maximal
mutual-top-`k` matching `ν` on all of `G`, and let `S' = {s ∈ S | ν s = s}` and
`I' = {v ∈ V \ S | ν v = v}`. Because `I = V \ S` is independent, `|I ∩ V(ν)| ≤ |S ∩ V(ν)|`, so
any `1`-stable matching `μ_B` on `G[T, I']` (`T ⊆ S'`) gives every `s ∈ T` rank at most
`d_{G[S]}(s) + |S ∩ V(ν)| + |T|`. Taking `T = S'` yields `μ_0 = ν ∪ μ_{B0}` with every `s ∈ S'`
having rank `≤ d_{G[S]}(s) + |S| ≤ 2k + 2`. If `μ_0` is not `k`-stable, any `k`-blocking edge
`{a, b}` lies inside `S'` (forcing `2 ≤ |S'| ≤ 2k - 1`, hence `k ≥ 2`, and
`rank_a(b), rank_b(a) ≤ k + 2`). Pairing `(a, b)` and replacing `μ_{B0}` by a `1`-stable matching
`μ_{B1}` on `G[S' \ {a, b}, I']` drops every remaining `s ∈ S' \ {a, b}` to rank
`≤ d_{G[S]}(s) + |S| - 2 ≤ 2k` (and every `x ∈ I'` has `d_G(x) + 1 ≤ |S| + 1 ≤ 2k`), while
maximality of `ν` on all of `G` rules out every `k`-blocking edge involving `{a, b}` or inside `T`.

We also give a pure kernel-checked (`3`-fold symmetric, `9`-leaf refutation tree: `3` leaves per case)
exact proof of `K(S_{6, 3}) = 4`, sharpening Theorem 36e's lower bound `⌊(3·6 - 4)/4⌋ = 3` at
`t = 6` and giving `V(6) ≥ 4`.

Pure end statements proved in this file (all in `namespace Roommates`):
* `Roommates.graphBound_of_vertexCover_tight` /
  `Roommates.graphThreshold_le_of_vertexCover_tight`:
  for `k ≥ 1` and any vertex cover `S` with `|S| ≤ 2 * k - 1` and `d_{G[S]}(u) + |S| ≤ 2 * k + 2`
  for all `u ∈ S`, `K(G) ≤ k`.
* `Roommates.graphThreshold_le_vertexCover_sub_one`:
  `3 ≤ |S| ⇒ K(G) ≤ |S| - 1` (strictly improving Theorem 34a `K(G) ≤ τ(G)` by `1` for every
  `τ(G) ≥ 3`).
* `Roommates.graphThreshold_le_of_vertexCover_internal_deg_tight`:
  if `d_{G[S]}(u) ≤ d` for all `u ∈ S` with `3 ≤ d`, then `K(G) ≤ (|S| + d - 1) / 2`.
* `Roommates.graphThreshold_le_three_of_vertexCover_le_four`:
  `|S| ≤ 4 ⇒ K(G) ≤ 3`.
* `Roommates.exists_vertexCover_four_graphThreshold_eq_three`:
  exact `V(4) = max { K(G) : τ(G) ≤ 4 } = 3` (attained by `K_5`).
* `Roommates.graphThreshold_completeMultipartite_le_of_cover_parts_tight`:
  tightened unrestricted-part complete multipartite bound (`S_sz ≤ 2 * k - 1` and
  `2 * S_sz - a j ≤ 2 * k + 2` for all `j ≠ i₀` implies `K(K_{a_0, …, a_{r-1}}) ≤ k`).
* `Roommates.graphThreshold_completeSplit_six_three`:
  exact `K(S_{6, 3}) = 4` (pure kernel-checked proof).
* `Roommates.exists_vertexCover_six_graphThreshold_eq_four`:
  witness with `|S| = 6` and `K(G) = 4` (`V(6) ≥ 4`).
-/

namespace Roommates

section VertexCoverTight

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G`. -/
private def restrictProfileVCT {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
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
private lemma restrictProfileVCT_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileVCT hBG p).rank i a < (restrictProfileVCT hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

private lemma oneStable_partner_of_prefers_vct {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G)
    {ν : Matching α} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileVCT hBG p).rank 1 ν)
    {x y : α} (hBxy : B.Adj x y) (hpref : p.rank x y < p.rank x (ν.val x)) :
    ν.val y ≠ y ∧ p.rank y (ν.val y) ≤ p.rank y x := by
  have hne : ν.val x ≠ y := fun h ↦ by rw [h] at hpref; omega
  have h1x : (restrictProfileVCT hBG p).rank x y + 1 ≤
      (restrictProfileVCT hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileVCT hBG p).rank_self]
      have := (restrictProfileVCT hBG p).rank_le x y hBxy; omega
    · have hlt := restrictProfileVCT_rank_lt hBG p hBxy ((hν_acc x).resolve_left hfx) hpref
      omega
  have hny : ν.val y ≠ y := by
    intro hfy
    apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
    rw [hfy, (restrictProfileVCT hBG p).rank_self]
    have := (restrictProfileVCT hBG p).rank_le y x hBxy.symm; omega
  refine ⟨hny, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
  have hlt := restrictProfileVCT_rank_lt hBG p hBxy.symm ((hν_acc y).resolve_left hny) hgt
  omega

private lemma rank_le_card_better_add_one_vct [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) (s : α) :
    p.rank s (μ.val s) ≤
      ((G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μ.val s)).card + 1 := by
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
    have hsub : Finset.Ico 1 r ⊆
        ((G.neighborFinset s).filter fun x ↦ p.rank s x < r).image (p.rank s) := by
      intro t ht
      have ⟨ht1, htr⟩ := Finset.mem_Ico.mp ht
      have ht_mem : t ∈ (G.neighborFinset s).image (p.rank s) := by
        rw [himg_eq]; exact Finset.mem_Icc.mpr ⟨ht1, by omega⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht_mem
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, htr⟩, rfl⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Ico] at hcard
    omega

/-- Helper: given a maximal good matching `ν`, vertex cover `S`, and subset `T ⊆ S \ V(ν)`,
build a `1`-stable bipartite matching `μB` between `T` and `I' = (V \ S) \ V(ν)` and bound
`p.rank s (μB.val s)` for every `s ∈ T`. -/
private lemma exists_bipartite_rank_bound [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (ν : Matching α) (hν_acc : IsAcceptable G ν)
    (T : Finset α) (hT_sub : T ⊆ S.filter fun x ↦ ν.val x = x) :
    ∃ μB : Matching α,
      IsAcceptable G μB ∧
      (∀ x, μB.val x ≠ x → (x ∈ T ∧ μB.val x ∉ S ∧ ν.val (μB.val x) = μB.val x) ∨
        (x ∉ S ∧ ν.val x = x ∧ μB.val x ∈ T)) ∧
      (∀ u ∈ T, ∀ v, v ∉ S → ν.val v = v → G.Adj u v →
        p.rank u v < p.rank u (μB.val u) → p.rank v (μB.val v) ≤ p.rank v u) ∧
      (∀ s ∈ T, p.rank s (μB.val s) ≤
        ((G.neighborFinset s).filter fun v ↦ v ∈ S).card +
        (S.filter fun x ↦ ν.val x ≠ x).card + T.card) := by
  classical
  let I' : Finset α := Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x = x
  have hTI_disj : ∀ x, x ∈ T → x ∉ I' := fun x hxT hxI ↦
    (Finset.mem_filter.mp hxI).2.1 (Finset.mem_filter.mp (hT_sub hxT)).1
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ T ∧ v ∈ I') ∨ (v ∈ T ∧ u ∈ I'))
      symm := fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBcol : ∀ u v, B.Adj u v → decide (u ∈ T) ≠ decide (v ∈ T) := by
    intro u v ⟨_, hc⟩
    rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ T := fun h ↦ hTI_disj v h hv
      simp [hu, hv']
    · have hu' : u ∉ T := fun h ↦ hTI_disj u h hu
      simp [hu', hv]
  obtain ⟨μB, hμB_acc, hμB_stab⟩ :=
    graphBound_one_of_bipartite (G := B) (fun x ↦ decide (x ∈ T)) hBcol (restrictProfileVCT hBG p)
  have hμB_accG : IsAcceptable G μB := fun x ↦ (hμB_acc x).imp id (fun h ↦ hBG h)
  -- `|I ∩ V(ν)| ≤ |S ∩ V(ν)|` because `I` is independent.
  let MI : Finset α := Finset.univ.filter fun x ↦ x ∉ S ∧ ν.val x ≠ x
  let MS : Finset α := S.filter fun x ↦ ν.val x ≠ x
  have hMI_le_MS : MI.card ≤ MS.card := by
    refine Finset.card_le_card_of_injOn ν.val (fun x hx ↦ ?_) (fun a _ b _ h ↦ ν.val.injective h)
    have ⟨hxI, hxmv⟩ := (Finset.mem_filter.mp hx).2
    have hadj : G.Adj x (ν.val x) := (hν_acc x).resolve_left hxmv
    have hνxS : ν.val x ∈ S := by
      by_contra hnot
      exact hI_indep x hxI (ν.val x) hnot hadj
    have hνxmv : ν.val (ν.val x) ≠ ν.val x := by
      rw [ν.2 x]; exact hxmv.symm
    exact Finset.mem_filter.mpr ⟨hνxS, hνxmv⟩
  refine ⟨μB, hμB_accG, ?_, ?_, ?_⟩
  · intro x hx
    have hBx : B.Adj x (μB.val x) := (hμB_acc x).resolve_left hx
    rcases hBx.2 with ⟨hxT, hmyI⟩ | ⟨hmyT, hxI⟩
    · have ⟨h1, h2⟩ := (Finset.mem_filter.mp hmyI).2
      exact Or.inl ⟨hxT, h1, h2⟩
    · have ⟨h1, h2⟩ := (Finset.mem_filter.mp hxI).2
      exact Or.inr ⟨h1, h2, hmyT⟩
  · intro u hu v hvI hvfix hadj hpref
    have hBuv : B.Adj u v := ⟨hadj, Or.inl ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI, hvfix⟩⟩⟩
    exact (oneStable_partner_of_prefers_vct hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBuv hpref).2
  · intro s hsT
    let Better := (G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μB.val s)
    have hr_le : p.rank s (μB.val s) ≤ Better.card + 1 :=
      rank_le_card_better_add_one_vct p hμB_accG s
    have hpart1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Better) (p := fun x ↦ x ∈ S)
    set BetterI := Better.filter fun x ↦ x ∉ S
    have hpart2 := Finset.filter_card_add_filter_neg_card_eq_card (s := BetterI) (p := fun x ↦ ν.val x = x)
    have hBS_le : (Better.filter fun x ↦ x ∈ S).card ≤
        ((G.neighborFinset s).filter fun v ↦ v ∈ S).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      have ⟨hxB, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxB).1, hxS⟩
    have hBM_le : (BetterI.filter fun x ↦ ¬ ν.val x = x).card ≤ MI.card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      have ⟨hxBI, hxmv⟩ := Finset.mem_filter.mp hx
      have hxI : x ∉ S := (Finset.mem_filter.mp hxBI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI, hxmv⟩
    have hBF_le : (BetterI.filter fun x ↦ ν.val x = x).card ≤ T.card - 1 := by
      have hcard_er : (T.erase s).card = T.card - 1 := Finset.card_erase_of_mem hsT
      have hinj : (BetterI.filter fun x ↦ ν.val x = x).card ≤ (T.erase s).card := by
        apply Finset.card_le_card_of_injOn μB.val
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_filter] at hw
          obtain ⟨hwBI, hwfix⟩ := hw
          rw [Finset.mem_filter] at hwBI
          obtain ⟨hwB, hwI⟩ := hwBI
          rw [Finset.mem_filter] at hwB
          obtain ⟨hwN, hwpref⟩ := hwB
          have hsw : G.Adj s w := (SimpleGraph.mem_neighborFinset G s w).mp hwN
          have hBsw : B.Adj s w :=
            ⟨hsw, Or.inl ⟨hsT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI, hwfix⟩⟩⟩
          obtain ⟨hmw, _⟩ := oneStable_partner_of_prefers_vct hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBsw hwpref
          have hBwm : B.Adj w (μB.val w) := (hμB_acc w).resolve_left hmw
          have hmwT : μB.val w ∈ T := by
            rcases hBwm.2 with ⟨hwT, _⟩ | ⟨hmwT, _⟩
            · exact absurd (Finset.mem_filter.mp (hT_sub hwT)).1 hwI
            · exact hmwT
          have hmw_ne : μB.val w ≠ s := by
            intro hEq
            have : μB.val s = w := by rw [← hEq, μB.2 w]
            rw [this] at hwpref; omega
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hmw_ne, hmwT⟩)
        · intro x _ y _ h; exact μB.val.injective h
      omega
    have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨s, hsT⟩
    have hMI_le_MS' : MI.card ≤ (S.filter fun x ↦ ν.val x ≠ x).card := hMI_le_MS
    omega

/-- **Theorem 38 (tight vertex-cover bound, `GraphBound` form).** With **no maximum-degree cap
on `G`**, if `k ≥ 1`, `S` is a vertex cover (`V \ S` independent), `|S| ≤ 2 * k - 1`, and every
`u ∈ S` satisfies `d_{G[S]}(u) + |S| ≤ 2 * k + 2`, then `GraphBound G k`. -/
theorem graphBound_of_vertexCover_tight [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card ≤ 2 * k - 1)
    (hS_deg : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card + S.card ≤ 2 * k + 2) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨ν, hν_acc, hν_good, hν_max⟩ := exists_max_good_matching G p k
  set S' : Finset α := S.filter fun x ↦ ν.val x = x
  have hS_split : S'.card + (S.filter fun x ↦ ν.val x ≠ x).card = S.card := by
    simpa only [ne_eq] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ ν.val x = x)
  obtain ⟨μB0, hμB0_acc, hμB0_sup, hμB0_stab, hμB0_rank⟩ :=
    exists_bipartite_rank_bound p S hI_indep ν hν_acc S' (Finset.Subset.refl _)
  have hdisj0 : ∀ x, μB0.val x ≠ x → ν.val x = x := by
    intro x hx
    rcases hμB0_sup x hx with ⟨hxS', _, _⟩ | ⟨_, hxfix, _⟩
    · exact (Finset.mem_filter.mp hxS').2
    · exact hxfix
  let μ0 := unionDisjoint ν μB0 hdisj0
  have hμ0_acc : IsAcceptable G μ0 := isAcceptable_unionDisjoint hdisj0 hν_acc hμB0_acc
  by_cases hstab0 : IsKStable G p.rank k μ0
  · exact ⟨μ0, hstab0⟩
  · -- Extract a `k`-blocking pair `(a, b)` of `μ0`; it must lie inside `S'`.
    have hblk0 : ∃ a b, IsKBlockingPair G p.rank k μ0 a b := by
      by_contra hnone
      push_neg at hnone
      exact hstab0 ⟨hμ0_acc, hnone⟩
    obtain ⟨a, b, hab_adj, hab_ne_match, hab_a, hab_b⟩ := hblk0
    have hab_ne : a ≠ b := G.ne_of_adj hab_adj
    have hfa : ν.val a = a := by
      by_contra h
      rw [unionDisjoint_apply_of_moved hdisj0 h] at hab_a
      have := hν_good a h; have := p.rank_pos a b hab_adj; omega
    have hfb : ν.val b = b := by
      by_contra h
      rw [unionDisjoint_apply_of_moved hdisj0 h] at hab_b
      have := hν_good b h; have := p.rank_pos b a hab_adj.symm; omega
    have hμ0a : μ0.val a = μB0.val a := unionDisjoint_apply_of_fixed hdisj0 hfa
    have hμ0b : μ0.val b = μB0.val b := unionDisjoint_apply_of_fixed hdisj0 hfb
    rw [hμ0a] at hab_a
    rw [hμ0b] at hab_b
    have haS : a ∈ S := by
      by_contra haI
      have hbS : b ∈ S := by
        by_contra hbI; exact hI_indep a haI b hbI hab_adj
      have hbS' : b ∈ S' := Finset.mem_filter.mpr ⟨hbS, hfb⟩
      have hle := hμB0_stab b hbS' a haI hfa hab_adj.symm (by omega)
      omega
    have hbS : b ∈ S := by
      by_contra hbI
      have haS' : a ∈ S' := Finset.mem_filter.mpr ⟨haS, hfa⟩
      have hle := hμB0_stab a haS' b hbI hfb hab_adj (by omega)
      omega
    have haS' : a ∈ S' := Finset.mem_filter.mpr ⟨haS, hfa⟩
    have hbS' : b ∈ S' := Finset.mem_filter.mpr ⟨hbS, hfb⟩
    -- Since `a, b ∈ S'` are distinct, `2 ≤ S'.card ≤ S.card ≤ 2 * k - 1`, hence `2 ≤ k`.
    have h2_le_S' : 2 ≤ S'.card := by
      have hpair : ({a, b} : Finset α) ⊆ S' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpc : ({a, b} : Finset α).card = 2 := Finset.card_pair hab_ne
      exact hpc ▸ Finset.card_le_card hpair
    have h2k : 2 ≤ k := by omega
    -- Rank bounds for `a` and `b` in `μ0`, hence for `{a, b}` matched to each other.
    have hrank_ab : p.rank a b ≤ k + 2 := by
      have h1 := hμB0_rank a haS'
      have h2 := hS_deg a haS
      omega
    have hrank_ba : p.rank b a ≤ k + 2 := by
      have h1 := hμB0_rank b hbS'
      have h2 := hS_deg b hbS
      omega
    -- Match `(a, b)` together and run Gale–Shapley on `T = S' \ {a, b}` against `I'`.
    let T : Finset α := (S'.erase a).erase b
    have hT_sub : T ⊆ S' := fun x hx ↦
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hT_card : T.card + 2 = S'.card := by
      have hb_in : b ∈ S'.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS'⟩
      have h1 : T.card + 1 = (S'.erase a).card := Finset.card_erase_add_one hb_in
      have h2 : (S'.erase a).card + 1 = S'.card := Finset.card_erase_add_one haS'
      omega
    obtain ⟨μB1, hμB1_acc, hμB1_sup, hμB1_stab, hμB1_rank⟩ :=
      exists_bipartite_rank_bound p S hI_indep ν hν_acc T hT_sub
    let e : Matching α := ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩
    have he_acc : IsAcceptable G e := by
      intro x
      by_cases hxa : x = a
      · subst hxa; right; simp [e, hab_adj]
      · by_cases hxb : x = b
        · subst hxb; right; simp [e, hab_adj.symm]
        · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb
    have hdisj_e : ∀ x, e.val x ≠ x → ν.val x = x := by
      intro x hx
      by_cases hxa : x = a
      · exact hxa ▸ hfa
      · by_cases hxb : x = b
        · exact hxb ▸ hfb
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hxa hxb) hx
    let νe := unionDisjoint ν e hdisj_e
    have hνe_acc : IsAcceptable G νe := isAcceptable_unionDisjoint hdisj_e hν_acc he_acc
    have hdisj1 : ∀ x, μB1.val x ≠ x → νe.val x = x := by
      intro x hx
      have hfixν : ν.val x = x := by
        rcases hμB1_sup x hx with ⟨hxT, _, _⟩ | ⟨_, hxfix, _⟩
        · exact (Finset.mem_filter.mp (hT_sub hxT)).2
        · exact hxfix
      have hne_ab : x ≠ a ∧ x ≠ b := by
        rcases hμB1_sup x hx with ⟨hxT, _, _⟩ | ⟨hxI, _, _⟩
        · exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hxT)).1,
            (Finset.mem_erase.mp hxT).1⟩
        · exact ⟨fun h ↦ hxI (h ▸ haS), fun h ↦ hxI (h ▸ hbS)⟩
      rw [unionDisjoint_apply_of_fixed hdisj_e hfixν]
      exact Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2
    let μ1 := unionDisjoint νe μB1 hdisj1
    have hμ1_acc : IsAcceptable G μ1 := isAcceptable_unionDisjoint hdisj1 hνe_acc hμB1_acc
    -- Helper: `μ1` on `a`, `b`, and outside `{a, b}` (when fixed by `ν`).
    have hμ1_a : μ1.val a = b := by
      have hνe_a : νe.val a = b := by
        rw [unionDisjoint_apply_of_fixed hdisj_e hfa]; simp [e]
      have hmv : νe.val a ≠ a := by rw [hνe_a]; exact hab_ne.symm
      rw [unionDisjoint_apply_of_moved hdisj1 hmv, hνe_a]
    have hμ1_b : μ1.val b = a := by
      have hνe_b : νe.val b = a := by
        rw [unionDisjoint_apply_of_fixed hdisj_e hfb]; simp [e]
      have hmv : νe.val b ≠ b := by rw [hνe_b]; exact hab_ne
      rw [unionDisjoint_apply_of_moved hdisj1 hmv, hνe_b]
    have hμ1_other : ∀ x, ν.val x = x → x ≠ a → x ≠ b → μ1.val x = μB1.val x := by
      intro x hfx hxa hxb
      have hνe_x : νe.val x = x := by
        rw [unionDisjoint_apply_of_fixed hdisj_e hfx]
        exact Equiv.swap_apply_of_ne_of_ne hxa hxb
      exact unionDisjoint_apply_of_fixed hdisj1 hνe_x
    -- Rank bound for every `x` outside `{a, b}` with `ν.val x = x` (both `x ∈ T` and `x ∈ I'`).
    have hrank_other : ∀ x, ν.val x = x → x ≠ a → x ≠ b → p.rank x (μ1.val x) ≤ 2 * k := by
      intro x hfx hxa hxb
      rw [hμ1_other x hfx hxa hxb]
      by_cases hxS : x ∈ S
      · have hxT : x ∈ T :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hxS, hfx⟩⟩⟩
        have h1 := hμB1_rank x hxT
        have h2 := hS_deg x hxS
        omega
      · have hdeg_le : G.degree x ≤ S.card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card fun w hw ↦ ?_
          by_contra hwI
          exact hI_indep x hxS w hwI ((SimpleGraph.mem_neighborFinset G x w).mp hw)
        have hle : p.rank x (μB1.val x) ≤ G.degree x + 1 := by
          rcases hμB1_acc x with hfix | hadj
          · rw [hfix, p.rank_self]
          · have := p.rank_le x (μB1.val x) hadj; omega
        omega
    -- Symmetry helper: no edge `(x, y)` with `x ∈ {a, b}` and `y ∉ {a, b}` `k`-blocks `μ1`.
    have hno_ab_other : ∀ x y, (x = a ∨ x = b) → ν.val y = y → y ≠ a → y ≠ b →
        ¬ IsKBlockingPair G p.rank k μ1 x y := by
      intro x y hxab hfy hya hyb ⟨hxy, _, hx_blk, hy_blk⟩
      have hfx : ν.val x = x := hxab.elim (· ▸ hfa) (· ▸ hfb)
      have hrx_le : p.rank x (μ1.val x) ≤ k + 2 := by
        rcases hxab with rfl | rfl
        · rw [hμ1_a]; exact hrank_ab
        · rw [hμ1_b]; exact hrank_ba
      have hxy_le : p.rank x y ≤ k := by omega
      have hyx_gt : k < p.rank y x := by
        by_contra hle; push_neg at hle
        exact hν_max x y hfx hfy hxy ⟨hxy_le, hle⟩
      have hry_le := hrank_other y hfy hya hyb
      omega
    -- Prove `μ1` is `k`-stable!
    refine ⟨μ1, hμ1_acc, fun i j hblk ↦ ?_⟩
    obtain ⟨hij, hne_m, hi_blk, hj_blk⟩ := hblk
    have hfi : ν.val i = i := by
      by_contra h
      have hνe_i : νe.val i = ν.val i := unionDisjoint_apply_of_moved hdisj_e h
      have hmv : νe.val i ≠ i := by rw [hνe_i]; exact h
      rw [unionDisjoint_apply_of_moved hdisj1 hmv, hνe_i] at hi_blk
      have := hν_good i h; have := p.rank_pos i j hij; omega
    have hfj : ν.val j = j := by
      by_contra h
      have hνe_j : νe.val j = ν.val j := unionDisjoint_apply_of_moved hdisj_e h
      have hmv : νe.val j ≠ j := by rw [hνe_j]; exact h
      rw [unionDisjoint_apply_of_moved hdisj1 hmv, hνe_j] at hj_blk
      have := hν_good j h; have := p.rank_pos j i hij.symm; omega
    by_cases hiab : i = a ∨ i = b
    · by_cases hjab : j = a ∨ j = b
      · rcases hiab with rfl | rfl <;> rcases hjab with rfl | rfl
        · exact G.loopless _ hij
        · exact hne_m hμ1_a
        · exact hne_m hμ1_b
        · exact G.loopless _ hij
      · push_neg at hjab
        exact hno_ab_other i j hiab hfj hjab.1 hjab.2 ⟨hij, hne_m, hi_blk, hj_blk⟩
    · push_neg at hiab
      by_cases hjab : j = a ∨ j = b
      · have hne_m' : μ1.val j ≠ i := fun h ↦ hne_m (by rw [← h, μ1.2 j])
        exact hno_ab_other j i hjab hfi hiab.1 hiab.2 ⟨hij.symm, hne_m', hj_blk, hi_blk⟩
      · push_neg at hjab
        -- Both `i, j` are outside `{a, b}` and fixed by `ν`.
        by_cases hiS : i ∈ S
        · by_cases hjS : j ∈ S
          · have hri := hrank_other i hfi hiab.1 hiab.2
            have hrj := hrank_other j hfj hjab.1 hjab.2
            exact hν_max i j hfi hfj hij ⟨by omega, by omega⟩
          · have hiT : i ∈ T := Finset.mem_erase.mpr
              ⟨hiab.2, Finset.mem_erase.mpr ⟨hiab.1, Finset.mem_filter.mpr ⟨hiS, hfi⟩⟩⟩
            rw [hμ1_other i hfi hiab.1 hiab.2] at hi_blk
            rw [hμ1_other j hfj hjab.1 hjab.2] at hj_blk
            have hle := hμB1_stab i hiT j hjS hfj hij (by omega)
            omega
        · by_cases hjS : j ∈ S
          · have hjT : j ∈ T := Finset.mem_erase.mpr
              ⟨hjab.2, Finset.mem_erase.mpr ⟨hjab.1, Finset.mem_filter.mpr ⟨hjS, hfj⟩⟩⟩
            rw [hμ1_other i hfi hiab.1 hiab.2] at hi_blk
            rw [hμ1_other j hfj hjab.1 hjab.2] at hj_blk
            have hle := hμB1_stab j hjT i hiS hfi hij.symm (by omega)
            omega
          · exact hI_indep i hiS j hjS hij

/-- **Theorem 38a (tight vertex-cover threshold bound).** -/
theorem graphThreshold_le_of_vertexCover_tight [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card ≤ 2 * k - 1)
    (hS_deg : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card + S.card ≤ 2 * k + 2) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_vertexCover_tight hk S hI_indep hS_card hS_deg)

/-- **Theorem 38b (`K(G) ≤ τ(G) - 1` for all `τ(G) ≥ 3`).** Every finite simple graph admitting a
vertex cover `S` of size `|S| ≥ 3` (with arbitrary maximum degree `Δ(G)`) satisfies
`graphThreshold G ≤ S.card - 1`. Strictly improves `K(G) ≤ τ(G)` (Theorem 34a) by `1` for every
`τ ≥ 3`. -/
theorem graphThreshold_le_vertexCover_sub_one [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (h3 : 3 ≤ S.card) :
    graphThreshold G ≤ S.card - 1 := by
  refine graphThreshold_le_of_vertexCover_tight (k := S.card - 1) (by omega) S hI_indep
    (by omega) fun u hu ↦ ?_
  have hsub : (G.neighborFinset u).filter (fun v ↦ v ∈ S) ⊆ S.erase u := by
    intro v hv
    have ⟨hvN, hvS⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u v).mp hvN)).symm, hvS⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at this
  omega

/-- **Theorem 38c (sharpened internal-degree vertex-cover bound for `Δ(G[S]) ≥ 3`).**
If `S` is a vertex cover with `d_{G[S]}(u) ≤ d` for all `u ∈ S` and `3 ≤ d`, then
`graphThreshold G ≤ (S.card + d - 1) / 2`, strictly beating Theorem 34's `⌈(|S| + d) / 2⌉` by `1`
across both even and odd parities of `|S| + d`. -/
theorem graphThreshold_le_of_vertexCover_internal_deg_tight [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    {d : ℕ} (hd : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card ≤ d)
    (hd3 : 3 ≤ d) :
    graphThreshold G ≤ (S.card + d - 1) / 2 := by
  refine graphThreshold_le_of_vertexCover_tight (k := (S.card + d - 1) / 2) (by omega) S hI_indep
    (by omega) fun u hu ↦ ?_
  have := hd u hu; omega

/-- **Theorem 38d (`τ(G) ≤ 4 ⇒ K(G) ≤ 3`, upper half of exact `V(4) = 3`).** -/
theorem graphThreshold_le_three_of_vertexCover_le_four [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hS4 : S.card ≤ 4) :
    graphThreshold G ≤ 3 := by
  refine graphThreshold_le_of_vertexCover_tight (k := 3) (by omega) S hI_indep
    (by omega) fun u hu ↦ ?_
  have hsub : (G.neighborFinset u).filter (fun v ↦ v ∈ S) ⊆ S.erase u := by
    intro v hv
    have ⟨hvN, hvS⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u v).mp hvN)).symm, hvS⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at this
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

/-- **Theorem 38e (exact `V(4) = 3`, matching lower bound via `K_5`).** -/
theorem exists_vertexCover_four_graphThreshold_eq_three :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = 4 ∧ graphThreshold G = 3 := by
  refine ⟨Fin 5, inferInstance, inferInstance, ⊤, inferInstance,
    Finset.univ.erase (0 : Fin 5), ?_, ?_, ?_⟩
  · intro u hu v hv hadj
    have hu0 : u = 0 := by simpa using hu
    have hv0 : v = 0 := by simpa using hv
    exact hadj (hu0.trans hv0.symm)
  · simp
  · rw [graphThreshold_top_eq (by omega)]
    norm_num

/-- **Theorem 38f (tightened complete multipartite bound with one unrestricted part).**
In `K_{a_0, …, a_{r-1}}`, for any fixed part `i₀ : Fin r` (of completely unrestricted size `a i₀`),
letting `S_sz = ∑ l ∈ Finset.univ.erase i₀, a l`, if `k ≥ 1`, `S_sz ≤ 2 * k - 1`, and
`2 * S_sz - a j ≤ 2 * k + 2` for every `j ≠ i₀`, then `graphThreshold (completeMultipartite a) ≤ k`. -/
theorem graphThreshold_completeMultipartite_le_of_cover_parts_tight {r : ℕ} (a : Fin r → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (i₀ : Fin r)
    (hS_le : ∑ l ∈ Finset.univ.erase i₀, a l ≤ 2 * k - 1)
    (hparts : ∀ j : Fin r, j ≠ i₀ →
      2 * (∑ l ∈ Finset.univ.erase i₀, a l) - a j ≤ 2 * k + 2) :
    graphThreshold (completeMultipartite a) ≤ k := by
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
      have h1 : v.1 = l₁ := by simpa using hv₁
      have h2 : v.1 = l₂ := by simpa using hv₂
      exact hne (h1.symm.trans h2)
  refine graphThreshold_le_of_vertexCover_tight hk S ?_ (hS_card ▸ hS_le) ?_
  · intro u hu v hv hadj
    have hu0 : u.1 = i₀ := by simpa [S] using hu
    have hv0 : v.1 = i₀ := by simpa [S] using hv
    exact hadj (hu0.trans hv0.symm)
  · intro u hu
    have hu_ne : u.1 ≠ i₀ := (Finset.mem_filter.mp hu).2
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun v ↦ v.1 = u.1)
    have hsame : (S.filter fun v ↦ v.1 = u.1) =
        Finset.univ.filter fun v : (i : Fin r) × Fin (a i) ↦ v.1 = u.1 := by
      ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hu_ne, h⟩⟩
    have hnbr : ((completeMultipartite a).neighborFinset u).filter (fun v ↦ v ∈ S) =
        S.filter (fun v ↦ ¬ v.1 = u.1) := by
      ext v; simp [SimpleGraph.mem_neighborFinset, completeMultipartite, S, ne_comm, and_comm]
    rw [hnbr]
    rw [hsame, hpart_card u.1, hS_card] at hsplit
    have := hparts u.1 hu_ne
    omega

end VertexCoverTight

section CompleteSplitSixThree

/-- The complete split graph `S_{6, 3}` on `Fin 9` (clique `{0..5}`, independent set `{6..8}`). -/
private def s63Graph : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ (u.val < 6 ∨ v.val < 6)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

private instance : DecidableRel s63Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 6 ∨ v.val < 6)))

/-- Order-`3` rotational symmetry of `s63Graph` preserving each block `{0,1,2}`, `{3,4,5}`, `{6,7,8}`. -/
private def s63Rot : Equiv.Perm (Fin 9) where
  toFun v := ⟨(v.val / 3) * 3 + (v.val + 1) % 3, by omega⟩
  invFun v := ⟨(v.val / 3) * 3 + (v.val + 2) % 3, by omega⟩
  left_inv v := by fin_cases v <;> decide
  right_inv v := by fin_cases v <;> decide

private lemma s63Rot_adj (u v : Fin 9) :
    s63Graph.Adj (s63Rot u) (s63Rot v) ↔ s63Graph.Adj u v := by
  revert u v; decide

/-- Preference lists of the 3-fold symmetric witness profile on `S_{6, 3}` with no `3`-stable matching. -/
private def s63Prefs (u : Fin 9) : List (Fin 9) :=
  match u.val with
  | 0 => [7, 8, 4, 1, 5, 2, 3, 6]
  | 1 => [8, 6, 5, 2, 3, 0, 4, 7]
  | 2 => [6, 7, 3, 0, 4, 1, 5, 8]
  | 3 => [4, 8, 0, 5, 1, 6, 7, 2]
  | 4 => [5, 6, 1, 3, 2, 7, 8, 0]
  | 5 => [3, 7, 2, 4, 0, 8, 6, 1]
  | 6 => [2, 0, 5, 4, 3, 1]
  | 7 => [0, 1, 3, 5, 4, 2]
  | _ => [1, 2, 4, 3, 5, 0]

private def s63Rank (u v : Fin 9) : ℕ :=
  (s63Prefs u).idxOf v + 1

private lemma s63_deg (u : Fin 9) : s63Graph.degree u = (s63Prefs u).length := by
  revert u; decide

private def s63Profile : GraphProfile s63Graph where
  rank := s63Rank
  rank_pos := by intro i j h; revert i j h; decide
  rank_le := by
    intro i j h
    rw [s63_deg i]
    revert i j h; decide
  rank_inj := by intro i j j' h h' heq; revert i j j' h h' heq; decide
  rank_self := by
    intro i
    rw [s63_deg i]
    revert i; decide

private lemma s63Rank_rot (u v : Fin 9) : s63Rank (s63Rot u) (s63Rot v) = s63Rank u v := by
  revert u v; decide

/-- Conjugating a matching by `s63Rot` preserves `3`-stability under `s63Profile`. -/
private def s63Conj (μ : Matching (Fin 9)) : Matching (Fin 9) :=
  ⟨s63Rot.symm * μ.val * s63Rot, by
    intro x
    change s63Rot.symm (μ.val (s63Rot (s63Rot.symm (μ.val (s63Rot x))))) = x
    rw [Equiv.apply_symm_apply, μ.2, Equiv.symm_apply_apply]⟩

private lemma s63Conj_isKStable {μ : Matching (Fin 9)}
    (hμ : IsKStable s63Graph s63Profile.rank 3 μ) :
    IsKStable s63Graph s63Profile.rank 3 (s63Conj μ) := by
  refine ⟨fun x ↦ ?_, fun i j ⟨hadj, hne, hi, hj⟩ ↦ ?_⟩
  · rcases hμ.1 (s63Rot x) with hfix | hadj
    · left; change s63Rot.symm (μ.val (s63Rot x)) = x; rw [hfix]; simp
    · right
      rw [← s63Rot_adj]
      change s63Graph.Adj (s63Rot x) (s63Rot (s63Rot.symm (μ.val (s63Rot x))))
      simpa using hadj
  · apply hμ.2 (s63Rot i) (s63Rot j)
    refine ⟨(s63Rot_adj i j).mpr hadj, ?_, ?_, ?_⟩
    · intro hEq; apply hne
      change s63Rot.symm (μ.val (s63Rot i)) = j
      rw [hEq]; simp
    · change s63Rank (s63Rot i) (s63Rot j) + 3 ≤ s63Rank (s63Rot i) (μ.val (s63Rot i))
      have h1 : s63Rank (s63Rot i) (s63Rot j) = s63Rank i j := s63Rank_rot i j
      have h2 : s63Rank (s63Rot i) (μ.val (s63Rot i)) = s63Rank i ((s63Conj μ).val i) := by
        rw [← s63Rank_rot i ((s63Conj μ).val i)]
        change s63Rank (s63Rot i) (μ.val (s63Rot i)) =
          s63Rank (s63Rot i) (s63Rot (s63Rot.symm (μ.val (s63Rot i))))
        simp
      rw [h1, h2]; exact hi
    · change s63Rank (s63Rot j) (s63Rot i) + 3 ≤ s63Rank (s63Rot j) (μ.val (s63Rot j))
      have h1 : s63Rank (s63Rot j) (s63Rot i) = s63Rank j i := s63Rank_rot j i
      have h2 : s63Rank (s63Rot j) (μ.val (s63Rot j)) = s63Rank j ((s63Conj μ).val j) := by
        rw [← s63Rank_rot j ((s63Conj μ).val j)]
        change s63Rank (s63Rot j) (μ.val (s63Rot j)) =
          s63Rank (s63Rot j) (s63Rot (s63Rot.symm (μ.val (s63Rot j))))
        simp
      rw [h1, h2]; exact hj

/-- Every involution on `Fin 9` (odd order) has a fixed point. -/
private lemma exists_fixed_fin9 (μ : Matching (Fin 9)) : ∃ u : Fin 9, μ.val u = u := by
  classical
  by_contra hnone
  push_neg at hnone
  let P := (Finset.univ : Finset (Fin 9)).filter fun x ↦ x < μ.val x
  let Q := (Finset.univ : Finset (Fin 9)).filter fun x ↦ μ.val x < x
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun x _ ↦ μ.val x) ?_ ?_ ?_
    · intro x hx
      have hlt : x < μ.val x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [μ.2 x]; exact hlt⟩
    · intro a _ b _ h; exact μ.val.injective h
    · intro y hy
      have hlt : μ.val y < y := (Finset.mem_filter.mp hy).2
      refine ⟨μ.val y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, μ.2 y⟩
      rw [μ.2 y]; exact hlt
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    have h1 := (Finset.mem_filter.mp hxP).2
    have h2 := (Finset.mem_filter.mp hxQ).2
    exact lt_asymm h1 h2
  have hunion : P ∪ Q = Finset.univ := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hnone x).symm
  have htot : (Finset.univ : Finset (Fin 9)).card = P.card + Q.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h9 : (Finset.univ : Finset (Fin 9)).card = 9 := by simp
  omega

/-- Helper: if `μ` is `3`-stable on `s63Graph` and `u, v` are adjacent with `μ u ≠ v` and
`s63Rank u v + 3 ≤ s63Rank u (μ u)`, then `s63Rank v (μ v) < s63Rank v u + 3`. -/
private lemma s63_step {μ : Matching (Fin 9)}
    (hμ : IsKStable s63Graph s63Profile.rank 3 μ) {u v : Fin 9}
    (hadj : s63Graph.Adj u v) (hne : μ.val u ≠ v)
    (hu : s63Rank u v + 3 ≤ s63Rank u (μ.val u)) :
    s63Rank v (μ.val v) < s63Rank v u + 3 := by
  by_contra hge
  push_neg at hge
  exact hμ.2 u v ⟨hadj, hne, hu, hge⟩

private lemma s63_symm {μ : Matching (Fin 9)} {u v : Fin 9} (h : μ.val u = v) : μ.val v = u := by
  rw [← h, μ.2 u]

private lemma s63_case0 {μ : Matching (Fin 9)}
    (hμ : IsKStable s63Graph s63Profile.rank 3 μ) (h0 : μ.val 0 = 0) : False := by
  have h7lt : s63Rank 7 (μ.val 7) < 4 :=
    s63_step hμ (u := 0) (v := 7) (by decide) (by rw [h0]; decide) (by rw [h0]; decide)
  have h7ne0 : μ.val 7 ≠ 0 := fun h ↦ by have := s63_symm h; rw [h0] at this; exact absurd this (by decide)
  have h7 : μ.val 7 = 1 ∨ μ.val 7 = 3 := by
    revert h7lt h7ne0; generalize μ.val 7 = w; revert w; decide
  rcases h7 with h71 | h73
  · have h17 := s63_symm h71
    have h8lt : s63Rank 8 (μ.val 8) < 4 :=
      s63_step hμ (u := 1) (v := 8) (by decide) (by rw [h17]; decide) (by rw [h17]; decide)
    have h8ne1 : μ.val 8 ≠ 1 := fun h ↦ by have := s63_symm h; rw [h17] at this; exact absurd this (by decide)
    have h8 : μ.val 8 = 2 ∨ μ.val 8 = 4 := by
      revert h8lt h8ne1; generalize μ.val 8 = w; revert w; decide
    rcases h8 with h82 | h84
    · have h28 := s63_symm h82
      exact hμ.2 0 2 ⟨by decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h28]; decide⟩
    · have h48 := s63_symm h84
      have h3lt : s63Rank 3 (μ.val 3) < 4 :=
        s63_step hμ (u := 4) (v := 3) (by decide) (by rw [h48]; decide) (by rw [h48]; decide)
      have h3ne0 : μ.val 3 ≠ 0 := fun h ↦ by have := s63_symm h; rw [h0] at this; exact absurd this (by decide)
      have h3ne4 : μ.val 3 ≠ 4 := fun h ↦ by have := s63_symm h; rw [h48] at this; exact absurd this (by decide)
      have h3ne8 : μ.val 3 ≠ 8 := fun h ↦ by have := s63_symm h; rw [h84] at this; exact absurd this (by decide)
      revert h3lt h3ne0 h3ne4 h3ne8; generalize μ.val 3 = w; revert w; decide
  · have h37 := s63_symm h73
    have h5lt : s63Rank 5 (μ.val 5) < 4 :=
      s63_step hμ (u := 3) (v := 5) (by decide) (by rw [h37]; decide) (by rw [h37]; decide)
    have h5ne3 : μ.val 5 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h37] at this; exact absurd this (by decide)
    have h5ne7 : μ.val 5 ≠ 7 := fun h ↦ by have := s63_symm h; rw [h73] at this; exact absurd this (by decide)
    have h52 : μ.val 5 = 2 := by
      revert h5lt h5ne3 h5ne7; generalize μ.val 5 = w; revert w; decide
    have h25 := s63_symm h52
    exact hμ.2 0 2 ⟨by decide, by rw [h0]; decide, by rw [h0]; decide, by rw [h25]; decide⟩

private lemma s63_case3 {μ : Matching (Fin 9)}
    (hμ : IsKStable s63Graph s63Profile.rank 3 μ) (h3 : μ.val 3 = 3) : False := by
  have h5lt : s63Rank 5 (μ.val 5) < 4 :=
    s63_step hμ (u := 3) (v := 5) (by decide) (by rw [h3]; decide) (by rw [h3]; decide)
  have h5ne3 : μ.val 5 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h3] at this; exact absurd this (by decide)
  have h5 : μ.val 5 = 7 ∨ μ.val 5 = 2 := by
    revert h5lt h5ne3; generalize μ.val 5 = w; revert w; decide
  rcases h5 with h57 | h52
  · have h75 := s63_symm h57
    have h0lt : s63Rank 0 (μ.val 0) < 4 :=
      s63_step hμ (u := 7) (v := 0) (by decide) (by rw [h75]; decide) (by rw [h75]; decide)
    have h0ne7 : μ.val 0 ≠ 7 := fun h ↦ by have := s63_symm h; rw [h75] at this; exact absurd this (by decide)
    have h0 : μ.val 0 = 8 ∨ μ.val 0 = 4 := by
      revert h0lt h0ne7; generalize μ.val 0 = w; revert w; decide
    rcases h0 with h08 | h04
    · have h80 := s63_symm h08
      have h1lt : s63Rank 1 (μ.val 1) < 4 :=
        s63_step hμ (u := 8) (v := 1) (by decide) (by rw [h80]; decide) (by rw [h80]; decide)
      have h1ne8 : μ.val 1 ≠ 8 := fun h ↦ by have := s63_symm h; rw [h80] at this; exact absurd this (by decide)
      have h1ne5 : μ.val 1 ≠ 5 := fun h ↦ by have := s63_symm h; rw [h57] at this; exact absurd this (by decide)
      have h16 : μ.val 1 = 6 := by
        revert h1lt h1ne8 h1ne5; generalize μ.val 1 = w; revert w; decide
      have h61 := s63_symm h16
      have h2lt : s63Rank 2 (μ.val 2) < 4 :=
        s63_step hμ (u := 6) (v := 2) (by decide) (by rw [h61]; decide) (by rw [h61]; decide)
      have h2ne6 : μ.val 2 ≠ 6 := fun h ↦ by have := s63_symm h; rw [h61] at this; exact absurd this (by decide)
      have h2ne7 : μ.val 2 ≠ 7 := fun h ↦ by have := s63_symm h; rw [h75] at this; exact absurd this (by decide)
      have h2ne3 : μ.val 2 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h3] at this; exact absurd this (by decide)
      revert h2lt h2ne6 h2ne7 h2ne3; generalize μ.val 2 = w; revert w; decide
    · have h40 := s63_symm h04
      exact hμ.2 3 4 ⟨by decide, by rw [h3]; decide, by rw [h3]; decide, by rw [h40]; decide⟩
  · have h25 := s63_symm h52
    have h6lt : s63Rank 6 (μ.val 6) < 4 :=
      s63_step hμ (u := 2) (v := 6) (by decide) (by rw [h25]; decide) (by rw [h25]; decide)
    have h6ne2 : μ.val 6 ≠ 2 := fun h ↦ by have := s63_symm h; rw [h25] at this; exact absurd this (by decide)
    have h6ne5 : μ.val 6 ≠ 5 := fun h ↦ by have := s63_symm h; rw [h52] at this; exact absurd this (by decide)
    have h60 : μ.val 6 = 0 := by
      revert h6lt h6ne2 h6ne5; generalize μ.val 6 = w; revert w; decide
    have h06 := s63_symm h60
    have h7lt : s63Rank 7 (μ.val 7) < 4 :=
      s63_step hμ (u := 0) (v := 7) (by decide) (by rw [h06]; decide) (by rw [h06]; decide)
    have h7ne0 : μ.val 7 ≠ 0 := fun h ↦ by have := s63_symm h; rw [h06] at this; exact absurd this (by decide)
    have h7ne3 : μ.val 7 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h3] at this; exact absurd this (by decide)
    have h71 : μ.val 7 = 1 := by
      revert h7lt h7ne0 h7ne3; generalize μ.val 7 = w; revert w; decide
    have h17 := s63_symm h71
    exact hμ.2 1 3 ⟨by decide, by rw [h17]; decide, by rw [h17]; decide, by rw [h3]; decide⟩

private lemma s63_case6 {μ : Matching (Fin 9)}
    (hμ : IsKStable s63Graph s63Profile.rank 3 μ) (h6 : μ.val 6 = 6) : False := by
  have h2lt : s63Rank 2 (μ.val 2) < 4 :=
    s63_step hμ (u := 6) (v := 2) (by decide) (by rw [h6]; decide) (by rw [h6]; decide)
  have h2ne6 : μ.val 2 ≠ 6 := fun h ↦ by have := s63_symm h; rw [h6] at this; exact absurd this (by decide)
  have h2 : μ.val 2 = 7 ∨ μ.val 2 = 3 := by
    revert h2lt h2ne6; generalize μ.val 2 = w; revert w; decide
  rcases h2 with h27 | h23
  · have h72 := s63_symm h27
    have h0lt : s63Rank 0 (μ.val 0) < 4 :=
      s63_step hμ (u := 7) (v := 0) (by decide) (by rw [h72]; decide) (by rw [h72]; decide)
    have h0ne7 : μ.val 0 ≠ 7 := fun h ↦ by have := s63_symm h; rw [h72] at this; exact absurd this (by decide)
    have h0 : μ.val 0 = 8 ∨ μ.val 0 = 4 := by
      revert h0lt h0ne7; generalize μ.val 0 = w; revert w; decide
    rcases h0 with h08 | h04
    · have h80 := s63_symm h08
      have h1lt : s63Rank 1 (μ.val 1) < 4 :=
        s63_step hμ (u := 8) (v := 1) (by decide) (by rw [h80]; decide) (by rw [h80]; decide)
      have h1ne8 : μ.val 1 ≠ 8 := fun h ↦ by have := s63_symm h; rw [h80] at this; exact absurd this (by decide)
      have h1ne6 : μ.val 1 ≠ 6 := fun h ↦ by have := s63_symm h; rw [h6] at this; exact absurd this (by decide)
      have h15 : μ.val 1 = 5 := by
        revert h1lt h1ne8 h1ne6; generalize μ.val 1 = w; revert w; decide
      have h51 := s63_symm h15
      have h4lt : s63Rank 4 (μ.val 4) < 4 :=
        s63_step hμ (u := 5) (v := 4) (by decide) (by rw [h51]; decide) (by rw [h51]; decide)
      have h4ne5 : μ.val 4 ≠ 5 := fun h ↦ by have := s63_symm h; rw [h51] at this; exact absurd this (by decide)
      have h4ne6 : μ.val 4 ≠ 6 := fun h ↦ by have := s63_symm h; rw [h6] at this; exact absurd this (by decide)
      have h4ne1 : μ.val 4 ≠ 1 := fun h ↦ by have := s63_symm h; rw [h15] at this; exact absurd this (by decide)
      revert h4lt h4ne5 h4ne6 h4ne1; generalize μ.val 4 = w; revert w; decide
    · have h40 := s63_symm h04
      exact hμ.2 4 6 ⟨by decide, by rw [h40]; decide, by rw [h40]; decide, by rw [h6]; decide⟩
  · have h32 := s63_symm h23
    have h5lt : s63Rank 5 (μ.val 5) < 4 :=
      s63_step hμ (u := 3) (v := 5) (by decide) (by rw [h32]; decide) (by rw [h32]; decide)
    have h5ne3 : μ.val 5 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h32] at this; exact absurd this (by decide)
    have h5ne2 : μ.val 5 ≠ 2 := fun h ↦ by have := s63_symm h; rw [h23] at this; exact absurd this (by decide)
    have h57 : μ.val 5 = 7 := by
      revert h5lt h5ne3 h5ne2; generalize μ.val 5 = w; revert w; decide
    have h75 := s63_symm h57
    have h4lt : s63Rank 4 (μ.val 4) < 5 :=
      s63_step hμ (u := 6) (v := 4) (by decide) (by rw [h6]; decide) (by rw [h6]; decide)
    have h4ne5 : μ.val 4 ≠ 5 := fun h ↦ by have := s63_symm h; rw [h57] at this; exact absurd this (by decide)
    have h4ne6 : μ.val 4 ≠ 6 := fun h ↦ by have := s63_symm h; rw [h6] at this; exact absurd this (by decide)
    have h4ne3 : μ.val 4 ≠ 3 := fun h ↦ by have := s63_symm h; rw [h32] at this; exact absurd this (by decide)
    have h41 : μ.val 4 = 1 := by
      revert h4lt h4ne5 h4ne6 h4ne3; generalize μ.val 4 = w; revert w; decide
    have h14 := s63_symm h41
    have h8lt : s63Rank 8 (μ.val 8) < 4 :=
      s63_step hμ (u := 1) (v := 8) (by decide) (by rw [h14]; decide) (by rw [h14]; decide)
    have h8ne1 : μ.val 8 ≠ 1 := fun h ↦ by have := s63_symm h; rw [h14] at this; exact absurd this (by decide)
    have h8ne2 : μ.val 8 ≠ 2 := fun h ↦ by have := s63_symm h; rw [h23] at this; exact absurd this (by decide)
    have h8ne4 : μ.val 8 ≠ 4 := fun h ↦ by have := s63_symm h; rw [h41] at this; exact absurd this (by decide)
    revert h8lt h8ne1 h8ne2 h8ne4; generalize μ.val 8 = w; revert w; decide

private theorem s63_not_graphBound_three : ¬ GraphBound s63Graph 3 := by
  intro hgb
  obtain ⟨μ, hμ⟩ := hgb s63Profile
  obtain ⟨u, hu⟩ := exists_fixed_fin9 μ
  have h1 := s63Conj_isKStable hμ
  have h2 := s63Conj_isKStable h1
  fin_cases u
  · exact s63_case0 hμ hu
  · have hu' : μ.val 1 = 1 := hu
    exact s63_case0 h1 (by change s63Rot.symm (μ.val (s63Rot 0)) = 0; change s63Rot.symm (μ.val 1) = 0; rw [hu']; decide)
  · have hu' : μ.val 2 = 2 := hu
    exact s63_case0 h2 (by change s63Rot.symm (s63Rot.symm (μ.val (s63Rot (s63Rot 0)))) = 0; change s63Rot.symm (s63Rot.symm (μ.val 2)) = 0; rw [hu']; decide)
  · exact s63_case3 hμ hu
  · have hu' : μ.val 4 = 4 := hu
    exact s63_case3 h1 (by change s63Rot.symm (μ.val (s63Rot 3)) = 3; change s63Rot.symm (μ.val 4) = 3; rw [hu']; decide)
  · have hu' : μ.val 5 = 5 := hu
    exact s63_case3 h2 (by change s63Rot.symm (s63Rot.symm (μ.val (s63Rot (s63Rot 3)))) = 3; change s63Rot.symm (s63Rot.symm (μ.val 5)) = 3; rw [hu']; decide)
  · exact s63_case6 hμ hu
  · have hu' : μ.val 7 = 7 := hu
    exact s63_case6 h1 (by change s63Rot.symm (μ.val (s63Rot 6)) = 6; change s63Rot.symm (μ.val 7) = 6; rw [hu']; decide)
  · have hu' : μ.val 8 = 8 := hu
    exact s63_case6 h2 (by change s63Rot.symm (s63Rot.symm (μ.val (s63Rot (s63Rot 6)))) = 6; change s63Rot.symm (s63Rot.symm (μ.val 8)) = 6; rw [hu']; decide)

/-- **Theorem 38g (exact threshold of the complete split graph `S_{6, 3}`).**
`graphThreshold (completeSplit 6 3) = 4` (pure kernel-checked proof),
strictly sharpening Theorem 36e's lower bound `⌊(3·6 - 4)/4⌋ = 3` at `t = 6`. -/
theorem graphThreshold_completeSplit_six_three :
    graphThreshold (completeSplit 6 3) = 4 := by
  have hge : 4 ≤ graphThreshold (completeSplit 6 3) := by
    let e : Fin 9 ≃ Fin 6 ⊕ Fin 3 :=
      { toFun := fun v ↦ if h : v.val < 6 then .inl ⟨v.val, h⟩ else .inr ⟨v.val - 6, by omega⟩
        invFun := fun
          | .inl i => ⟨i.val, by omega⟩
          | .inr j => ⟨j.val + 6, by omega⟩
        left_inv := fun v ↦ by fin_cases v <;> decide
        right_inv := fun v ↦ by
          rcases v with i | j
          · fin_cases i <;> decide
          · fin_cases j <;> decide }
    have hadj : ∀ u v, s63Graph.Adj u v → (completeSplit 6 3).Adj (e u) (e v) := by
      intro u v h
      refine ⟨fun hEq ↦ h.1 (e.injective hEq), ?_⟩
      rcases h.2 with hu | hv
      · left; simp [e, hu]
      · right; simp [e, hv]
    refine le_graphThreshold fun j _ hj ↦ ?_
    by_contra hlt
    have hj3 : GraphBound (completeSplit 6 3) 3 := fun p ↦
      let ⟨μ, hacc, hnb⟩ := hj p
      ⟨μ, hacc, fun i₁ j₁ ⟨h1, h2, h3, h4⟩ ↦ hnb i₁ j₁ ⟨h1, h2, by omega, by omega⟩⟩
    exact s63_not_graphBound_three (hj3.of_injective e e.injective hadj)
  have hle : graphThreshold (completeSplit 6 3) ≤ 4 := by
    have hcard : 7 ≤ Fintype.card (Fin 6 ⊕ Fin 3) := by simp
    have hgb := graphBound_of_card (completeSplit 6 3) hcard
    have h9 : (Fintype.card (Fin 6 ⊕ Fin 3) - 1) / 2 = 4 := by simp
    rw [h9] at hgb
    exact graphThreshold_le (by omega) hgb
  exact le_antisymm hle hge

/-- **Theorem 38h (`V(6) ≥ 4` witness via `S_{6, 3}`).** There exists a finite simple graph with
a vertex cover of exact size `6` and `graphThreshold G = 4`. -/
theorem exists_vertexCover_six_graphThreshold_eq_four :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (S : Finset V),
      (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) ∧ S.card = 6 ∧ graphThreshold G = 4 := by
  refine ⟨Fin 6 ⊕ Fin 3, inferInstance, inferInstance, completeSplit 6 3, inferInstance,
    Finset.univ.image Sum.inl, ?_, ?_, graphThreshold_completeSplit_six_three⟩
  · intro u hu v hv ⟨_, hcl⟩
    rcases u with i | j <;> rcases v with i' | j'
    · exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact hv (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
    · simp at hcl
  · rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp

end CompleteSplitSixThree

end Roommates
