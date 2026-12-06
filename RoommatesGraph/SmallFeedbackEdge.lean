import RoommatesGraph.TwoCoreThreshold

/-!
# Small Feedback Edge Number Thresholds and `2`-Core Two-High-Degree Bound (Theorem 52)

This module proves three main results for the `k`-stable roommates threshold `K(G)`:

1. **`2`-Core Two-High-Degree Bound (`graphBound_of_twoCore_two_high_degree`):**
   for every `k ≥ 2` and every finite simple graph `G`, if at most `2` vertices of `twoCore G`
   have `twoCoreDeg G v ≥ 2 * k`, then `GraphBound G k` (`K(G) ≤ k`), with no restriction on
   `Δ(G)` or on the core degrees of those `≤ 2` vertices.
2. **Improved Linear Feedback-Edge Bound (`graphBound_of_feedbackEdgeLe_three_mul`):**
   for every `k ≥ 2`, `FeedbackEdgeLe G (3 * k - 3) → GraphBound G k`, giving
   `K(G) ≤ max 2 ((e + 2) / 3 + 1)` (i.e., `max(2, ⌈e / 3⌉ + 1)`) and, at `e = 6`, the exact
   value `max { K(G) : fen(G) ≤ 6 } = 3` (sharp via `K_5`).
3. **Sharp `fen(G) ≤ 5` Bound (`graphBound_two_of_feedbackEdgeLe_five`):**
   every finite simple graph `G` with `FeedbackEdgeLe G 5` satisfies `GraphBound G 2`
   (`K(G) ≤ 2`), closing the exact small-`fen` table for all `e ∈ {0, 1, 2, 3, 4, 5, 6}`:
   `max { K(G) : fen(G) ≤ e } = 1` (`e = 0`), `2` (`1 ≤ e ≤ 5`), `3` (`e = 6`).
-/

namespace Roommates

section SmallFeedbackEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 1: Abstract `2`-core subset matching engine & Theorem 52.1–52.2 -/

omit [Fintype V] in
private def addEdgeSF (μ : Matching V) {a b : V} (_hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) : Matching V :=
  ⟨Equiv.swap a b * μ.val, by
    intro x
    show Equiv.swap a b (μ.val (Equiv.swap a b (μ.val x))) = x
    by_cases hxa : x = a
    · rw [hxa, ha, Equiv.swap_apply_left, hb, Equiv.swap_apply_right]
    by_cases hxb : x = b
    · rw [hxb, hb, Equiv.swap_apply_right, ha, Equiv.swap_apply_left]
    have hμa : μ.val x ≠ a := fun h ↦
      hxa (by have := μ.2 x; rw [h, ha] at this; exact this.symm)
    have hμb : μ.val x ≠ b := fun h ↦
      hxb (by have := μ.2 x; rw [h, hb] at this; exact this.symm)
    rw [Equiv.swap_apply_of_ne_of_ne hμa hμb, μ.2 x, Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩

omit [Fintype V] in
private lemma addEdgeSF_left (μ : Matching V) {a b : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) :
    (addEdgeSF μ hab ha hb).val a = b := by
  show Equiv.swap a b (μ.val a) = b; rw [ha, Equiv.swap_apply_left]

omit [Fintype V] in
private lemma addEdgeSF_right (μ : Matching V) {a b : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) :
    (addEdgeSF μ hab ha hb).val b = a := by
  show Equiv.swap a b (μ.val b) = a; rw [hb, Equiv.swap_apply_right]

omit [Fintype V] in
private lemma addEdgeSF_other (μ : Matching V) {a b x : V} (hab : a ≠ b)
    (ha : μ.val a = a) (hb : μ.val b = b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (addEdgeSF μ hab ha hb).val x = μ.val x := by
  show Equiv.swap a b (μ.val x) = μ.val x
  have hμa : μ.val x ≠ a := fun h ↦
    hxa (by have := μ.2 x; rw [h, ha] at this; exact this.symm)
  have hμb : μ.val x ≠ b := fun h ↦
    hxb (by have := μ.2 x; rw [h, hb] at this; exact this.symm)
  exact Equiv.swap_apply_of_ne_of_ne hμa hμb

omit [Fintype V] in
private lemma isAcceptable_addEdgeSF {G : SimpleGraph V} {μ : Matching V} {a b : V}
    (hacc : IsAcceptable G μ) (hadj : G.Adj a b) (ha : μ.val a = a) (hb : μ.val b = b) :
    IsAcceptable G (addEdgeSF μ (G.ne_of_adj hadj) ha hb) := by
  intro x
  by_cases hxa : x = a
  · right; rw [hxa, addEdgeSF_left]; exact hadj
  by_cases hxb : x = b
  · right; rw [hxb, addEdgeSF_right]; exact hadj.symm
  rw [addEdgeSF_other _ _ _ _ hxa hxb]; exact hacc x

omit [Fintype V] in
private lemma addEdgeSF_supp {μ : Matching V} {B : Finset V} {a b : V}
    (hab : a ≠ b) (ha : μ.val a = a) (hb : μ.val b = b)
    (haB : a ∈ B) (hbB : b ∈ B) (hsupp : ∀ x, μ.val x ≠ x → x ∈ B) :
    ∀ x, (addEdgeSF μ hab ha hb).val x ≠ x → x ∈ B := by
  intro x hx
  by_cases hxa : x = a
  · exact hxa ▸ haB
  by_cases hxb : x = b
  · exact hxb ▸ hbB
  rw [addEdgeSF_other _ _ _ _ hxa hxb] at hx
  exact hsupp x hx

/-- Effective rank of `v` under a matching `μ` and fallback ceiling `cap : V → ℕ`. -/
private def effRank {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G) (cap : V → ℕ)
    (μ : Matching V) (v : V) : ℕ :=
  if μ.val v = v then cap v else p.rank v (μ.val v)

private lemma effRank_eq_of_fix {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ)
    (μ : Matching V) {v : V} (hv : μ.val v = v) :
    effRank p cap μ v = cap v := if_pos hv

private lemma effRank_eq_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ)
    (μ : Matching V) {v : V} (hv : μ.val v ≠ v) :
    effRank p cap μ v = p.rank v (μ.val v) := if_neg hv

/-- Maximum-cardinality mutual-top-`k` matching supported inside a set `W`, only using edges
strictly better than `cap` at both ends. -/
private lemma exists_max_good_in_cap {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ) (k : ℕ) (W : Finset V) :
    ∃ μ₀ : Matching V,
      IsAcceptable G μ₀ ∧
      (∀ x, μ₀.val x ≠ x → x ∈ W) ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k ∧ p.rank x (μ₀.val x) < cap x) ∧
      (∀ u ∈ W, ∀ v ∈ W, μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        p.rank u v < cap u → p.rank v u < cap v →
        ¬(p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let Good : Matching V → Prop := fun μ ↦
    IsAcceptable G μ ∧
    (∀ x, μ.val x ≠ x → x ∈ W) ∧
    (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k ∧ p.rank x (μ.val x) < cap x)
  let f : Matching V → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching V)).filter Good).Nonempty :=
    ⟨emptyMatching V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image _ f hne
  have hg : Good μ₀ := (Finset.mem_filter.mp hμ₀).2
  refine ⟨μ₀, hg.1, hg.2.1, hg.2.2, ?_⟩
  intro u huW v hvW hfu hfv hadj hcu hcv ⟨hru, hrv⟩
  have huv : u ≠ v := G.ne_of_adj hadj
  let μ' := addEdgeSF μ₀ huv hfu hfv
  have hg' : Good μ' := by
    refine ⟨isAcceptable_addEdgeSF hg.1 hadj hfu hfv,
      addEdgeSF_supp huv hfu hfv huW hvW hg.2.1, ?_⟩
    intro x hx
    by_cases hxu : x = u
    · subst hxu; rw [addEdgeSF_left]; exact ⟨hru, hcu⟩
    by_cases hxv : x = v
    · subst hxv; rw [addEdgeSF_right]; exact ⟨hrv, hcv⟩
    rw [addEdgeSF_other _ _ _ _ hxu hxv] at hx ⊢
    exact hg.2.2 x hx
  have hlt : f μ₀ < f μ' := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [addEdgeSF_left]; exact huv.symm
      · rw [Finset.mem_filter]; exact fun h ↦ h.2 hfu
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hxu : x ≠ u := fun h ↦ hx.2 (h ▸ hfu)
      have hxv : x ≠ v := fun h ↦ hx.2 (h ▸ hfv)
      rw [addEdgeSF_other _ _ _ _ hxu hxv]; exact hx.2
  exact absurd (hmax μ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩)) (not_le.mpr hlt)

/-- Match a single fixed vertex `x` to its best eligible neighbor in `U` (eligible = `G.Adj x u`,
`p.rank x u < cap x`, `p.rank u x < cap u`). Leaves every vertex outside `{x} ∪ U` untouched. -/
private lemma extend_one_cap {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ) (μ₀ : Matching V) (hacc : IsAcceptable G μ₀)
    {B : Finset V} (hsupp : ∀ z, μ₀.val z ≠ z → z ∈ B)
    (x : V) (hxB : x ∈ B) (U : Finset V) (hUB : U ⊆ B) (hxU : x ∉ U)
    (hfx : μ₀.val x = x) (hfU : ∀ u ∈ U, μ₀.val u = u) :
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ z, μ.val z ≠ z → z ∈ B) ∧
      (∀ z, z ≠ x → z ∉ U → μ.val z = μ₀.val z) ∧
      (∀ z, μ₀.val z ≠ z → μ.val z = μ₀.val z) ∧
      (∀ z ∈ B, μ.val z ≠ z → μ₀.val z = z → p.rank z (μ.val z) < cap z) ∧
      (∀ u ∈ U, μ.val u = x ∨ μ.val u = u) ∧
      (∀ u ∈ U, G.Adj x u → p.rank u x < cap u → effRank p cap μ x ≤ p.rank x u) := by
  classical
  let N := U.filter fun u ↦ G.Adj x u ∧ p.rank x u < cap x ∧ p.rank u x < cap u
  by_cases hN : N.Nonempty
  · obtain ⟨w, hwN, hw_min⟩ := Finset.exists_min_image N (p.rank x) hN
    obtain ⟨hwU, hxw, hcxw, hcwx⟩ := Finset.mem_filter.mp hwN
    have hne : x ≠ w := G.ne_of_adj hxw
    let μ := addEdgeSF μ₀ hne hfx (hfU w hwU)
    refine ⟨μ, isAcceptable_addEdgeSF hacc hxw hfx (hfU w hwU),
      addEdgeSF_supp hne hfx (hfU w hwU) hxB (hUB hwU) hsupp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hzx hzU
      exact addEdgeSF_other _ _ _ _ hzx (fun h ↦ hzU (h ▸ hwU))
    · intro z hzm
      exact addEdgeSF_other _ _ _ _ (fun h ↦ hzm (h ▸ hfx)) (fun h ↦ hzm (h ▸ hfU w hwU))
    · intro z _ hzm hz0
      by_cases hzx : z = x
      · subst hzx; rw [addEdgeSF_left]; exact hcxw
      by_cases hzw : z = w
      · subst hzw; rw [addEdgeSF_right]; exact hcwx
      rw [addEdgeSF_other _ _ _ _ hzx hzw] at hzm
      exact absurd hz0 hzm
    · intro u huU
      by_cases huw : u = w
      · left; subst huw; exact addEdgeSF_right _ _ _ _
      · right
        have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
        rw [addEdgeSF_other _ _ _ _ hux huw, hfU u huU]
    · intro u huU hxu hcux
      have hμx : μ.val x = w := addEdgeSF_left _ _ _ _
      rw [effRank_eq_of_ne p cap μ (by rw [hμx]; exact hne.symm), hμx]
      by_cases hcxu : p.rank x u < cap x
      · exact hw_min u (Finset.mem_filter.mpr ⟨huU, hxu, hcxu, hcux⟩)
      · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hN
    refine ⟨μ₀, hacc, hsupp, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h1 h2 ↦ absurd h2 h1,
      fun u huU ↦ Or.inr (hfU u huU), ?_⟩
    intro u huU hxu hcux
    rw [effRank_eq_of_fix p cap μ₀ hfx]
    by_contra hlt
    push_neg at hlt
    have hmem : u ∈ N := Finset.mem_filter.mpr ⟨huU, hxu, hlt, hcux⟩
    rw [hN] at hmem
    exact Finset.notMem_empty u hmem

/-- `1`-stable bipartite matching between `{a, b}` (`a ≠ b`) and `U`, keeping only edges strictly
better than `cap` at both ends. -/
private lemma extend_two_bipartite_cap {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ) (μ₀ : Matching V) (hacc : IsAcceptable G μ₀)
    {B : Finset V} (hsupp : ∀ z, μ₀.val z ≠ z → z ∈ B)
    {a b : V} (hab : a ≠ b) (haB : a ∈ B) (hbB : b ∈ B)
    (U : Finset V) (hUB : U ⊆ B) (haU : a ∉ U) (hbU : b ∉ U)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfU : ∀ u ∈ U, μ₀.val u = u) :
    ∃ μ₁ : Matching V,
      IsAcceptable G μ₁ ∧
      (∀ z, μ₁.val z ≠ z → z ∈ B) ∧
      (∀ z, μ₀.val z ≠ z → μ₁.val z = μ₀.val z) ∧
      (∀ z ∈ B, μ₁.val z ≠ z → μ₀.val z = z → p.rank z (μ₁.val z) < cap z) ∧
      (∀ u ∈ U, μ₁.val u = u ∨ μ₁.val u = a ∨ μ₁.val u = b) ∧
      (∀ s ∈ ({a, b} : Finset V), ∀ u ∈ U, G.Adj s u → p.rank u s < cap u →
        effRank p cap μ₁ s ≤ p.rank s u ∨ effRank p cap μ₁ u < p.rank u s) := by
  classical
  let elig : V → V → Prop := fun s u ↦ G.Adj s u ∧ p.rank s u < cap s ∧ p.rank u s < cap u
  have match_order :
      ∀ (x y wx : V), x ≠ y → (x = a ∧ y = b ∨ x = b ∧ y = a) →
        wx ∈ U → elig x wx →
        (∀ u ∈ U, elig x u → p.rank x wx ≤ p.rank x u) →
        (elig y wx → p.rank wx x < p.rank wx y) →
        ∃ μ₁ : Matching V,
          IsAcceptable G μ₁ ∧
          (∀ z, μ₁.val z ≠ z → z ∈ B) ∧
          (∀ z, μ₀.val z ≠ z → μ₁.val z = μ₀.val z) ∧
          (∀ z ∈ B, μ₁.val z ≠ z → μ₀.val z = z → p.rank z (μ₁.val z) < cap z) ∧
          (∀ u ∈ U, μ₁.val u = u ∨ μ₁.val u = a ∨ μ₁.val u = b) ∧
          (∀ s ∈ ({a, b} : Finset V), ∀ u ∈ U, G.Adj s u → p.rank u s < cap u →
            effRank p cap μ₁ s ≤ p.rank s u ∨ effRank p cap μ₁ u < p.rank u s) := by
    intro x y wx hxy hxy_eq hwxU hwx_el hwx_best hwx_pref
    have hxB : x ∈ B := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyB : y ∈ B := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hfx : μ₀.val x = x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hfy : μ₀.val y = y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxU : x ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyU : y ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hx_ne_wx : x ≠ wx := G.ne_of_adj hwx_el.1
    let μx := addEdgeSF μ₀ hx_ne_wx hfx (hfU wx hwxU)
    have hacc_x : IsAcceptable G μx := isAcceptable_addEdgeSF hacc hwx_el.1 hfx (hfU wx hwxU)
    have hsupp_x : ∀ z, μx.val z ≠ z → z ∈ B :=
      addEdgeSF_supp hx_ne_wx hfx (hfU wx hwxU) hxB (hUB hwxU) hsupp
    have hfy_x : μx.val y = y := by
      rw [addEdgeSF_other _ _ _ _ hxy.symm (fun h ↦ hyU (h ▸ hwxU)), hfy]
    have hfU_x : ∀ u ∈ U.erase wx, μx.val u = u := fun u hu ↦ by
      have huU : u ∈ U := Finset.mem_of_mem_erase hu
      have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
      rw [addEdgeSF_other _ _ _ _ hux (Finset.ne_of_mem_erase hu), hfU u huU]
    obtain ⟨μ₁, hacc₁, hsupp₁, _, hagree₁, hcap₁, hU₁, hy_best⟩ :=
      extend_one_cap p cap μx hacc_x hsupp_x y hyB (U.erase wx)
        (Finset.erase_subset wx U |>.trans hUB)
        (fun h ↦ hyU (Finset.mem_of_mem_erase h)) hfy_x hfU_x
    have hμ₁x : μ₁.val x = wx := by
      rw [hagree₁ x (by rw [addEdgeSF_left]; exact hx_ne_wx.symm), addEdgeSF_left]
    have hμ₁wx : μ₁.val wx = x := by
      rw [hagree₁ wx (by rw [addEdgeSF_right]; exact hx_ne_wx), addEdgeSF_right]
    refine ⟨μ₁, hacc₁, hsupp₁, ?_, ?_, ?_, ?_⟩
    · intro z hzm
      have hzx : μx.val z = μ₀.val z :=
        addEdgeSF_other _ _ _ _ (fun h ↦ hzm (h ▸ hfx)) (fun h ↦ hzm (h ▸ hfU wx hwxU))
      rw [hagree₁ z (by rw [hzx]; exact hzm), hzx]
    · intro z hzB hzm hz0
      by_cases hzx : z = x
      · subst hzx; rw [hμ₁x]; exact hwx_el.2.1
      by_cases hzw : z = wx
      · subst hzw; rw [hμ₁wx]; exact hwx_el.2.2
      have hzx0 : μx.val z = z := by rw [addEdgeSF_other _ _ _ _ hzx hzw, hz0]
      exact hcap₁ z hzB hzm hzx0
    · intro u huU
      by_cases huwx : u = wx
      · subst huwx; rw [hμ₁wx]
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hU₁ u (Finset.mem_erase.mpr ⟨huwx, huU⟩) with huy | huf
        · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr huy)
          · exact Or.inr (Or.inl huy)
        · exact Or.inl huf
    · intro s hs u huU hsu hcus
      have hs_cases : s = x ∨ s = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs
        · exact hs.symm
      rcases hs_cases with hsx | hsy
      · subst s; left
        rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁x]; exact hx_ne_wx.symm), hμ₁x]
        by_cases hcxu : p.rank x u < cap x
        · exact hwx_best u huU ⟨hsu, hcxu, hcus⟩
        · have := hwx_el.2.1; omega
      · subst s
        by_cases huwx : u = wx
        · subst huwx
          by_cases hcyu : p.rank y u < cap y
          · right
            rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁wx]; exact hx_ne_wx), hμ₁wx]
            exact hwx_pref ⟨hsu, hcyu, hcus⟩
          · left
            have hle : effRank p cap μ₁ y ≤ cap y := by
              by_cases hym : μ₁.val y = y
              · rw [effRank_eq_of_fix p cap μ₁ hym]
              · rw [effRank_eq_of_ne p cap μ₁ hym]
                exact le_of_lt (hcap₁ y hyB hym hfy_x)
            omega
        · left; exact hy_best u (Finset.mem_erase.mpr ⟨huwx, huU⟩) hsu hcus
  let Na := U.filter (elig a)
  let Nb := U.filter (elig b)
  by_cases hNa : Na.Nonempty
  · obtain ⟨wa, hwaN, hwa_min⟩ := Finset.exists_min_image Na (p.rank a) hNa
    obtain ⟨hwaU, hwa_el⟩ := Finset.mem_filter.mp hwaN
    by_cases hNb : Nb.Nonempty
    · obtain ⟨wb, hwbN, hwb_min⟩ := Finset.exists_min_image Nb (p.rank b) hNb
      obtain ⟨hwbU, hwb_el⟩ := Finset.mem_filter.mp hwbN
      by_cases hweq : wb = wa
      · subst hweq
        have hrne : p.rank wb a ≠ p.rank wb b := fun h ↦
          hab (p.rank_inj wb a b hwa_el.1.symm hwb_el.1.symm h)
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · exact match_order a b wb hab (Or.inl ⟨rfl, rfl⟩) hwaU hwa_el
            (fun u huU hu ↦ hwa_min u (Finset.mem_filter.mpr ⟨huU, hu⟩)) (fun _ ↦ hlt)
        · exact match_order b a wb hab.symm (Or.inr ⟨rfl, rfl⟩) hwbU hwb_el
            (fun u huU hu ↦ hwb_min u (Finset.mem_filter.mpr ⟨huU, hu⟩)) (fun _ ↦ hgt)
      · have hwa_ne_a : a ≠ wa := G.ne_of_adj hwa_el.1
        have hwb_ne_b : b ≠ wb := G.ne_of_adj hwb_el.1
        let μa := addEdgeSF μ₀ hwa_ne_a hfa (hfU wa hwaU)
        have hfb_a : μa.val b = b := by
          rw [addEdgeSF_other _ _ _ _ hab.symm (fun h ↦ hbU (h ▸ hwaU)), hfb]
        have hfwb_a : μa.val wb = wb := by
          have hwba : wb ≠ a := fun h ↦ haU (h ▸ hwbU)
          rw [addEdgeSF_other _ _ _ _ hwba hweq, hfU wb hwbU]
        let μ₁ := addEdgeSF μa hwb_ne_b hfb_a hfwb_a
        have hμ₁a : μ₁.val a = wa := by
          rw [addEdgeSF_other _ _ _ _ hab (fun h ↦ haU (h ▸ hwbU)), addEdgeSF_left]
        have hμ₁b : μ₁.val b = wb := addEdgeSF_left _ _ _ _
        refine ⟨μ₁,
          isAcceptable_addEdgeSF (isAcceptable_addEdgeSF hacc hwa_el.1 hfa (hfU wa hwaU))
            hwb_el.1 hfb_a hfwb_a,
          addEdgeSF_supp hwb_ne_b hfb_a hfwb_a hbB (hUB hwbU)
            (addEdgeSF_supp hwa_ne_a hfa (hfU wa hwaU) haB (hUB hwaU) hsupp),
          ?_, ?_, ?_, ?_⟩
        · intro z hzm
          have hzb : z ≠ b := fun h ↦ hzm (h ▸ hfb)
          have hzwb : z ≠ wb := fun h ↦ hzm (h ▸ hfU wb hwbU)
          have hza : z ≠ a := fun h ↦ hzm (h ▸ hfa)
          have hzwa : z ≠ wa := fun h ↦ hzm (h ▸ hfU wa hwaU)
          rw [addEdgeSF_other _ _ _ _ hzb hzwb, addEdgeSF_other _ _ _ _ hza hzwa]
        · intro z _ hzm hz0
          by_cases hzb : z = b
          · subst hzb; rw [hμ₁b]; exact hwb_el.2.1
          by_cases hzwb : z = wb
          · subst hzwb; rw [addEdgeSF_right]; exact hwb_el.2.2
          by_cases hza : z = a
          · subst hza; rw [hμ₁a]; exact hwa_el.2.1
          by_cases hzwa : z = wa
          · subst hzwa
            rw [addEdgeSF_other _ _ _ _ hzb hzwb, addEdgeSF_right]; exact hwa_el.2.2
          rw [addEdgeSF_other _ _ _ _ hzb hzwb, addEdgeSF_other _ _ _ _ hza hzwa] at hzm
          exact absurd hz0 hzm
        · intro u huU
          by_cases huwb : u = wb
          · subst huwb; right; right; exact addEdgeSF_right _ _ _ _
          have hub : u ≠ b := fun h ↦ hbU (h ▸ huU)
          have hua : u ≠ a := fun h ↦ haU (h ▸ huU)
          by_cases huwa : u = wa
          · subst huwa; right; left
            rw [addEdgeSF_other _ _ _ _ hub huwb, addEdgeSF_right]
          · left
            rw [addEdgeSF_other _ _ _ _ hub huwb, addEdgeSF_other _ _ _ _ hua huwa, hfU u huU]
        · intro s hs u huU hsu hcus
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hsa | hsb
          · subst s; left
            rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁a]; exact hwa_ne_a.symm), hμ₁a]
            by_cases hcau : p.rank a u < cap a
            · exact hwa_min u (Finset.mem_filter.mpr ⟨huU, hsu, hcau, hcus⟩)
            · have := hwa_el.2.1; omega
          · subst s; left
            rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁b]; exact hwb_ne_b.symm), hμ₁b]
            by_cases hcbu : p.rank b u < cap b
            · exact hwb_min u (Finset.mem_filter.mpr ⟨huU, hsu, hcbu, hcus⟩)
            · have := hwb_el.2.1; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hNb
      obtain ⟨μ₁, hacc₁, hsupp₁, hfix_out₁, hagree₁, hcap₁, hU₁, ha_best⟩ :=
        extend_one_cap p cap μ₀ hacc hsupp a haB U hUB haU hfa hfU
      refine ⟨μ₁, hacc₁, hsupp₁, hagree₁, hcap₁, fun u huU ↦ ?_, ?_⟩
      · rcases hU₁ u huU with hua | huf
        · exact Or.inr (Or.inl hua)
        · exact Or.inl huf
      · intro s hs u huU hsu hcus
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with hsa | hsb
        · subst s; left; exact ha_best u huU hsu hcus
        · subst s; left
          have hfb₁ : μ₁.val b = b := by rw [hfix_out₁ b hab.symm hbU, hfb]
          rw [effRank_eq_of_fix p cap μ₁ hfb₁]
          by_contra hlt; push_neg at hlt
          have hmem : u ∈ Nb := Finset.mem_filter.mpr ⟨huU, hsu, hlt, hcus⟩
          rw [hNb] at hmem; exact Finset.notMem_empty u hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hNa
    obtain ⟨μ₁, hacc₁, hsupp₁, hfix_out₁, hagree₁, hcap₁, hU₁, hb_best⟩ :=
      extend_one_cap p cap μ₀ hacc hsupp b hbB U hUB hbU hfb hfU
    refine ⟨μ₁, hacc₁, hsupp₁, hagree₁, hcap₁, fun u huU ↦ ?_, ?_⟩
    · rcases hU₁ u huU with hub | huf
      · exact Or.inr (Or.inr hub)
      · exact Or.inl huf
    · intro s hs u huU hsu hcus
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hsa | hsb
      · subst s; left
        have hfa₁ : μ₁.val a = a := by rw [hfix_out₁ a hab haU, hfa]
        rw [effRank_eq_of_fix p cap μ₁ hfa₁]
        by_contra hlt; push_neg at hlt
        have hmem : u ∈ Na := Finset.mem_filter.mpr ⟨huU, hsu, hlt, hcus⟩
        rw [hNa] at hmem; exact Finset.notMem_empty u hmem
      · subst s; left; exact hb_best u huU hsu hcus

/-- **Abstract `|S| ≤ 2` Subset Matching Engine:**
Given any vertex subset `B : Finset V`, a subset `S ⊆ B` of size `≤ 2`, `k ≥ 1`, and a fallback
ceiling `cap : V → ℕ` such that every `v ∈ B \ S` satisfies `cap v ≤ 2 * k`, there is an
acceptable matching `μ` supported inside `B` whose matched vertices all satisfy
`p.rank x (μ x) < cap x` and such that no edge `{i, j}` inside `B` `k`-blocks `(μ, cap)`. -/
private lemma exists_twoHighDeg_matching_on_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (cap : V → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (B S : Finset V) (hSB : S ⊆ B) (hS_card : S.card ≤ 2)
    (hcap : ∀ v ∈ B, v ∉ S → cap v ≤ 2 * k) :
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → x ∈ B) ∧
      (∀ x ∈ B, μ.val x ≠ x → p.rank x (μ.val x) < cap x) ∧
      (∀ i ∈ B, ∀ j ∈ B, G.Adj i j → μ.val i ≠ j →
        ¬(p.rank i j + k ≤ effRank p cap μ i ∧ p.rank j i + k ≤ effRank p cap μ j)) := by
  classical
  let W : Finset V := B \ S
  obtain ⟨μ₀, hμ₀_acc, hμ₀_supp, hμ₀_rk, hμ₀_max⟩ := exists_max_good_in_cap p cap k W
  have hμ₀_suppB : ∀ x, μ₀.val x ≠ x → x ∈ B := fun x hx ↦
    (Finset.mem_sdiff.mp (hμ₀_supp x hx)).1
  have hμ₀_fixS : ∀ x ∈ S, μ₀.val x = x := fun x hxS ↦ by
    by_contra hm
    exact (Finset.mem_sdiff.mp (hμ₀_supp x hm)).2 hxS
  let U : Finset V := W.filter fun u ↦ μ₀.val u = u
  have hUW : U ⊆ W := Finset.filter_subset _ _
  have hUB : U ⊆ B := fun u hu ↦ (Finset.mem_sdiff.mp (hUW hu)).1
  have hfU : ∀ u ∈ U, μ₀.val u = u := fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hnotS_U : ∀ x ∈ S, x ∉ U := fun x hxS hxU ↦
    (Finset.mem_sdiff.mp (hUW hxU)).2 hxS
  have hmemU : ∀ u ∈ B, u ∉ S → μ₀.val u = u → u ∈ U := fun u huB huS hfu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huB, huS⟩, hfu⟩
  -- Helper: no edge touching `moved(μ₀)` or with both ends in `U` can `k`-block any extension of `μ₀`
  -- respecting `cap`.
  have no_blk_base : ∀ (μ : Matching V),
      (∀ z, μ₀.val z ≠ z → μ.val z = μ₀.val z) →
      (∀ z ∈ B, μ.val z ≠ z → p.rank z (μ.val z) < cap z) →
      ∀ i ∈ B, ∀ j ∈ B, G.Adj i j →
      (μ₀.val i ≠ i ∨ μ₀.val j ≠ j ∨ (i ∉ S ∧ j ∉ S)) →
      ¬(p.rank i j + k ≤ effRank p cap μ i ∧ p.rank j i + k ≤ effRank p cap μ j) := by
    intro μ hagree hcapμ i hiB j hjB hadj hcase ⟨hig, hjg⟩
    have hblk_m : ∀ x y, G.Adj x y → μ₀.val x ≠ x →
        p.rank x y + k ≤ effRank p cap μ x → False := by
      intro x y hxy hxm hgain
      have hμx : μ.val x = μ₀.val x := hagree x hxm
      have hne : μ.val x ≠ x := by rw [hμx]; exact hxm
      rw [effRank_eq_of_ne p cap μ hne, hμx] at hgain
      have h1 := p.rank_pos x y hxy
      have h2 := (hμ₀_rk x hxm).1
      omega
    rcases hcase with him | hjm | ⟨hiS, hjS⟩
    · exact hblk_m i j hadj him hig
    · exact hblk_m j i hadj.symm hjm hjg
    · by_cases him : μ₀.val i ≠ i
      · exact hblk_m i j hadj him hig
      by_cases hjm : μ₀.val j ≠ j
      · exact hblk_m j i hadj.symm hjm hjg
      push_neg at him hjm
      have hri_le : effRank p cap μ i ≤ cap i := by
        by_cases hm : μ.val i = i
        · rw [effRank_eq_of_fix p cap μ hm]
        · rw [effRank_eq_of_ne p cap μ hm]; exact le_of_lt (hcapμ i hiB hm)
      have hrj_le : effRank p cap μ j ≤ cap j := by
        by_cases hm : μ.val j = j
        · rw [effRank_eq_of_fix p cap μ hm]
        · rw [effRank_eq_of_ne p cap μ hm]; exact le_of_lt (hcapμ j hjB hm)
      have hci := hcap i hiB hiS
      have hcj := hcap j hjB hjS
      exact hμ₀_max i (Finset.mem_sdiff.mpr ⟨hiB, hiS⟩) j (Finset.mem_sdiff.mpr ⟨hjB, hjS⟩)
        him hjm hadj (by omega) (by omega) ⟨by omega, by omega⟩
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨μ₀, hμ₀_acc, hμ₀_suppB, fun x _ hx ↦ (hμ₀_rk x hx).2, ?_⟩
    intro i hiB j hjB hadj _
    exact no_blk_base μ₀ (fun _ _ ↦ rfl) (fun x _ hx ↦ (hμ₀_rk x hx).2)
      i hiB j hjB hadj (Or.inr (Or.inr ⟨by simp [hSe], by simp [hSe]⟩))
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have haB : a ∈ B := hSB (Finset.mem_singleton_self a)
    have haU : a ∉ U := hnotS_U a (Finset.mem_singleton_self a)
    obtain ⟨μ, hacc, hsupp, _, hagree, hcap_new, _, ha_best⟩ :=
      extend_one_cap p cap μ₀ hμ₀_acc hμ₀_suppB a haB U hUB haU
        (hμ₀_fixS a (Finset.mem_singleton_self a)) hfU
    have hcapμ : ∀ z ∈ B, μ.val z ≠ z → p.rank z (μ.val z) < cap z := by
      intro z hzB hzm
      by_cases hz0 : μ₀.val z = z
      · exact hcap_new z hzB hzm hz0
      · rw [hagree z hz0]; exact (hμ₀_rk z hz0).2
    refine ⟨μ, hacc, hsupp, hcapμ, ?_⟩
    intro i hiB j hjB hadj _ hblk
    by_cases him : μ₀.val i ≠ i
    · exact no_blk_base μ hagree hcapμ i hiB j hjB hadj (Or.inl him) hblk
    by_cases hjm : μ₀.val j ≠ j
    · exact no_blk_base μ hagree hcapμ i hiB j hjB hadj (Or.inr (Or.inl hjm)) hblk
    push_neg at him hjm
    have heff_le : ∀ z ∈ B, effRank p cap μ z ≤ cap z := fun z hzB ↦ by
      by_cases hm : μ.val z = z
      · rw [effRank_eq_of_fix p cap μ hm]
      · rw [effRank_eq_of_ne p cap μ hm]; exact le_of_lt (hcapμ z hzB hm)
    by_cases hia : i = a
    · subst hia
      have hjU : j ∈ U := hmemU j hjB (by simp [(G.ne_of_adj hadj).symm]) hjm
      have hcj : p.rank j i < cap j := by have := heff_le j hjB; omega
      have := ha_best j hjU hadj hcj
      omega
    by_cases hja : j = a
    · subst hja
      have hiU : i ∈ U := hmemU i hiB (by simp [hia]) him
      have hci : p.rank i j < cap i := by have := heff_le i hiB; omega
      have := ha_best i hiU hadj.symm hci
      omega
    exact no_blk_base μ hagree hcapμ i hiB j hjB hadj
      (Or.inr (Or.inr ⟨by simp [hia], by simp [hja]⟩)) hblk
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have haS : a ∈ ({a, b} : Finset V) := by simp
    have hbS : b ∈ ({a, b} : Finset V) := by simp
    have haB : a ∈ B := hSB haS
    have hbB : b ∈ B := hSB hbS
    have haU : a ∉ U := hnotS_U a haS
    have hbU : b ∉ U := hnotS_U b hbS
    have hfa : μ₀.val a = a := hμ₀_fixS a haS
    have hfb : μ₀.val b = b := hμ₀_fixS b hbS
    obtain ⟨μ₁, hacc₁, hsupp₁, hagree₁, hcap_new₁, hU₁, hstab₁⟩ :=
      extend_two_bipartite_cap p cap μ₀ hμ₀_acc hμ₀_suppB hab haB hbB U hUB haU hbU hfa hfb hfU
    have hcap₁ : ∀ z ∈ B, μ₁.val z ≠ z → p.rank z (μ₁.val z) < cap z := by
      intro z hzB hzm
      by_cases hz0 : μ₀.val z = z
      · exact hcap_new₁ z hzB hzm hz0
      · rw [hagree₁ z hz0]; exact (hμ₀_rk z hz0).2
    -- Helper: assemble full no-blocking once `{a, b}` and `{a, b} × U` are ruled out.
    have check_all : ∀ (μ : Matching V),
        (∀ z, μ₀.val z ≠ z → μ.val z = μ₀.val z) →
        (∀ z ∈ B, μ.val z ≠ z → p.rank z (μ.val z) < cap z) →
        (G.Adj a b → μ.val a ≠ b →
          ¬(p.rank a b + k ≤ effRank p cap μ a ∧ p.rank b a + k ≤ effRank p cap μ b)) →
        (∀ s ∈ ({a, b} : Finset V), ∀ u ∈ U, G.Adj s u → μ.val s ≠ u →
          ¬(p.rank s u + k ≤ effRank p cap μ s ∧ p.rank u s + k ≤ effRank p cap μ u)) →
        ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → μ.val i ≠ j →
          ¬(p.rank i j + k ≤ effRank p cap μ i ∧ p.rank j i + k ≤ effRank p cap μ j) := by
      intro μ hagree hcapμ hnab hsu i hiB j hjB hadj hne hblk
      by_cases him : μ₀.val i ≠ i
      · exact no_blk_base μ hagree hcapμ i hiB j hjB hadj (Or.inl him) hblk
      by_cases hjm : μ₀.val j ≠ j
      · exact no_blk_base μ hagree hcapμ i hiB j hjB hadj (Or.inr (Or.inl hjm)) hblk
      push_neg at him hjm
      by_cases hiS : i ∈ ({a, b} : Finset V)
      · by_cases hjS : j ∈ ({a, b} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hiS hjS
          rcases hiS with hia | hib <;> rcases hjS with hja | hjb
          · subst i; subst j; exact G.loopless _ hadj
          · subst i; subst j; exact hnab hadj hne hblk
          · subst i; subst j
            exact hnab hadj.symm (fun h ↦ hne (by have := μ.2 a; rw [h] at this; exact this))
              ⟨hblk.2, hblk.1⟩
          · subst i; subst j; exact G.loopless _ hadj
        · exact hsu i hiS j (hmemU j hjB hjS hjm) hadj hne hblk
      · by_cases hjS : j ∈ ({a, b} : Finset V)
        · exact hsu j hjS i (hmemU i hiB hiS him) hadj.symm
            (fun h ↦ hne (by have := μ.2 j; rw [h] at this; exact this)) ⟨hblk.2, hblk.1⟩
        · exact no_blk_base μ hagree hcapμ i hiB j hjB hadj (Or.inr (Or.inr ⟨hiS, hjS⟩)) hblk
    -- Check if `{a, b}` `k`-blocks `μ₁`.
    by_cases hblk_ab : G.Adj a b ∧ μ₁.val a ≠ b ∧
        p.rank a b + k ≤ effRank p cap μ₁ a ∧ p.rank b a + k ≤ effRank p cap μ₁ b
    · rcases hblk_ab with ⟨hadj_ab, _, hgain_a, hgain_b⟩
      -- Note `p.rank a b < cap a` and `p.rank b a < cap b`.
      have heff₁_le : ∀ z ∈ B, effRank p cap μ₁ z ≤ cap z := fun z hzB ↦ by
        by_cases hm : μ₁.val z = z
        · rw [effRank_eq_of_fix p cap μ₁ hm]
        · rw [effRank_eq_of_ne p cap μ₁ hm]; exact le_of_lt (hcap₁ z hzB hm)
      have hcab : p.rank a b < cap a := by have := heff₁_le a haB; omega
      have hcba : p.rank b a < cap b := by have := heff₁_le b hbB; omega
      let ν := addEdgeSF μ₀ hab hfa hfb
      have hacc_ν : IsAcceptable G ν := isAcceptable_addEdgeSF hμ₀_acc hadj_ab hfa hfb
      have hsupp_ν : ∀ z, ν.val z ≠ z → z ∈ B := addEdgeSF_supp hab hfa hfb haB hbB hμ₀_suppB
      have hagree_ν : ∀ z, μ₀.val z ≠ z → ν.val z = μ₀.val z := fun z hzm ↦
        addEdgeSF_other _ _ _ _ (fun h ↦ hzm (h ▸ hfa)) (fun h ↦ hzm (h ▸ hfb))
      have hcap_ν : ∀ z ∈ B, ν.val z ≠ z → p.rank z (ν.val z) < cap z := by
        intro z _ hzm
        by_cases hza : z = a
        · subst hza; rw [addEdgeSF_left]; exact hcab
        by_cases hzb : z = b
        · subst hzb; rw [addEdgeSF_right]; exact hcba
        rw [addEdgeSF_other _ _ _ _ hza hzb] at hzm ⊢
        exact (hμ₀_rk z hzm).2
      have hν_ab : G.Adj a b → ν.val a ≠ b →
          ¬(p.rank a b + k ≤ effRank p cap ν a ∧ p.rank b a + k ≤ effRank p cap ν b) :=
        fun _ hne _ ↦ hne (addEdgeSF_left _ _ _ _)
      by_cases hν_blk : ∃ s ∈ ({a, b} : Finset V), ∃ w ∈ U, G.Adj s w ∧ ν.val s ≠ w ∧
          p.rank s w + k ≤ effRank p cap ν s ∧ p.rank w s + k ≤ effRank p cap ν w
      · rcases hν_blk with ⟨x, hxS, w, hwU, hxw, _, hgx_ν, hgw_ν⟩
        obtain ⟨y, hxy, hxy_eq, hνx, hgain_x, hgain_y⟩ :
            ∃ y, x ≠ y ∧ (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ ν.val x = y ∧
              p.rank x y + k ≤ effRank p cap μ₁ x ∧ p.rank y x + k ≤ effRank p cap μ₁ y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · exact ⟨b, hab, Or.inl ⟨rfl, rfl⟩, addEdgeSF_left _ _ _ _, hgain_a, hgain_b⟩
          · exact ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩, addEdgeSF_right _ _ _ _, hgain_b, hgain_a⟩
        have hxB : x ∈ B := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hyB : y ∈ B := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hxU : x ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hyU : y ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hfx : μ₀.val x = x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hfy : μ₀.val y = y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hνw : ν.val w = w := by
          have hwa : w ≠ a := fun h ↦ haU (h ▸ hwU)
          have hwb : w ≠ b := fun h ↦ hbU (h ▸ hwU)
          rw [addEdgeSF_other _ _ _ _ hwa hwb, hfU w hwU]
        rw [effRank_eq_of_ne p cap ν (by rw [hνx]; exact hxy.symm), hνx] at hgx_ν
        rw [effRank_eq_of_fix p cap ν hνw] at hgw_ν
        have hwx_le : p.rank w x ≤ k := by
          have := hcap w (hUB hwU) (Finset.mem_sdiff.mp (hUW hwU)).2
          omega
        have hcwx : p.rank w x < cap w := by omega
        have hcxw : p.rank x w < cap x := by
          have := heff₁_le x hxB; omega
        -- In `μ₁`, `w` must have been matched to `y`.
        have hμ₁w_eq_y : μ₁.val w = y := by
          have hst := hstab₁ x hxS w hwU hxw hcwx
          have hlt_w : effRank p cap μ₁ w < p.rank w x := by
            rcases hst with h | h
            · omega
            · exact h
          rcases hU₁ w hwU with hw_fix | hwa | hwb
          · rw [effRank_eq_of_fix p cap μ₁ hw_fix] at hlt_w; omega
          · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hμ₁x : μ₁.val x = w := by have := μ₁.2 w; rw [hwa] at this; exact this
              rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁x]; exact G.ne_of_adj hxw |>.symm),
                  hμ₁x] at hgain_x
              omega
            · exact hwa
          · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwb
            · have hμ₁x : μ₁.val x = w := by have := μ₁.2 w; rw [hwb] at this; exact this
              rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁x]; exact G.ne_of_adj hxw |>.symm),
                  hμ₁x] at hgain_x
              omega
        -- Build `σ`: add `{x, w}` to `μ₀`, then extend `y` into `U.erase w`.
        have hx_ne_w : x ≠ w := G.ne_of_adj hxw
        let μx := addEdgeSF μ₀ hx_ne_w hfx (hfU w hwU)
        have hacc_x : IsAcceptable G μx := isAcceptable_addEdgeSF hμ₀_acc hxw hfx (hfU w hwU)
        have hsupp_x : ∀ z, μx.val z ≠ z → z ∈ B :=
          addEdgeSF_supp hx_ne_w hfx (hfU w hwU) hxB (hUB hwU) hμ₀_suppB
        have hfy_x : μx.val y = y := by
          rw [addEdgeSF_other _ _ _ _ hxy.symm (fun h ↦ hyU (h ▸ hwU)), hfy]
        have hfU_x : ∀ u ∈ U.erase w, μx.val u = u := fun u hu ↦ by
          have huU : u ∈ U := Finset.mem_of_mem_erase hu
          have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
          rw [addEdgeSF_other _ _ _ _ hux (Finset.ne_of_mem_erase hu), hfU u huU]
        obtain ⟨σ, hacc_σ, hsupp_σ, _, hagree_σ, hcap_new_σ, _, hy_best⟩ :=
          extend_one_cap p cap μx hacc_x hsupp_x y hyB (U.erase w)
            (Finset.erase_subset w U |>.trans hUB)
            (fun h ↦ hyU (Finset.mem_of_mem_erase h)) hfy_x hfU_x
        have hσx : σ.val x = w := by
          rw [hagree_σ x (by rw [addEdgeSF_left]; exact hx_ne_w.symm), addEdgeSF_left]
        have hσw : σ.val w = x := by
          rw [hagree_σ w (by rw [addEdgeSF_right]; exact hx_ne_w), addEdgeSF_right]
        have hagree_σ₀ : ∀ z, μ₀.val z ≠ z → σ.val z = μ₀.val z := fun z hzm ↦ by
          have hzx : μx.val z = μ₀.val z :=
            addEdgeSF_other _ _ _ _ (fun h ↦ hzm (h ▸ hfx)) (fun h ↦ hzm (h ▸ hfU w hwU))
          rw [hagree_σ z (by rw [hzx]; exact hzm), hzx]
        have hcap_σ : ∀ z ∈ B, σ.val z ≠ z → p.rank z (σ.val z) < cap z := by
          intro z hzB hzm
          by_cases hzx : z = x
          · subst hzx; rw [hσx]; exact hcxw
          by_cases hzw : z = w
          · subst hzw; rw [hσw]; exact hcwx
          by_cases hz0 : μ₀.val z = z
          · have hzx0 : μx.val z = z := by rw [addEdgeSF_other _ _ _ _ hzx hzw, hz0]
            exact hcap_new_σ z hzB hzm hzx0
          · rw [hagree_σ₀ z hz0]; exact (hμ₀_rk z hz0).2
        have heff_σ_le : ∀ z ∈ B, effRank p cap σ z ≤ cap z := fun z hzB ↦ by
          by_cases hm : σ.val z = z
          · rw [effRank_eq_of_fix p cap σ hm]
          · rw [effRank_eq_of_ne p cap σ hm]; exact le_of_lt (hcap_σ z hzB hm)
        refine ⟨σ, hacc_σ, hsupp_σ, hcap_σ, check_all σ hagree_σ₀ hcap_σ ?_ ?_⟩
        · intro _ _ ⟨hga, hgb⟩
          rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [effRank_eq_of_ne p cap σ (by rw [hσx]; exact hx_ne_w.symm), hσx] at hga
            omega
          · rw [effRank_eq_of_ne p cap σ (by rw [hσx]; exact hx_ne_w.symm), hσx] at hgb
            omega
        · intro s hs u huU hsu hne ⟨hgs, hgu⟩
          have hs_cases : s = x ∨ s = y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs
            · exact hs.symm
          rcases hs_cases with hsx | hsy
          · subst s
            by_cases huw : u = w
            · exact hne (huw ▸ hσx)
            · rw [effRank_eq_of_ne p cap σ (by rw [hσx]; exact hx_ne_w.symm), hσx] at hgs
              have hcu : p.rank u x < cap u := by have := heff_σ_le u (hUB huU); omega
              have hst := hstab₁ x hxS u huU hsu hcu
              have hlt_u : effRank p cap μ₁ u < p.rank u x := by
                rcases hst with h | h
                · omega
                · exact h
              rcases hU₁ u huU with hu_fix | hua | hub
              · rw [effRank_eq_of_fix p cap μ₁ hu_fix] at hlt_u; omega
              · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hμ₁x : μ₁.val x = u := by have := μ₁.2 u; rw [hua] at this; exact this
                  rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁x]; exact G.ne_of_adj hsu |>.symm),
                      hμ₁x] at hgain_x
                  omega
                · have hw_eq : u = w := by
                    have h1 := μ₁.2 u; rw [hua] at h1
                    have h2 := μ₁.2 w; rw [hμ₁w_eq_y] at h2
                    exact h1.symm.trans h2
                  exact huw hw_eq
              · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hw_eq : u = w := by
                    have h1 := μ₁.2 u; rw [hub] at h1
                    have h2 := μ₁.2 w; rw [hμ₁w_eq_y] at h2
                    exact h1.symm.trans h2
                  exact huw hw_eq
                · have hμ₁x : μ₁.val x = u := by have := μ₁.2 u; rw [hub] at this; exact this
                  rw [effRank_eq_of_ne p cap μ₁ (by rw [hμ₁x]; exact G.ne_of_adj hsu |>.symm),
                      hμ₁x] at hgain_x
                  omega
          · subst s
            by_cases huw : u = w
            · subst huw
              rw [effRank_eq_of_ne p cap σ (by rw [hσw]; exact hx_ne_w), hσw] at hgu
              have := p.rank_pos u y hsu.symm
              omega
            · have hcu : p.rank u y < cap u := by have := heff_σ_le u (hUB huU); omega
              have := hy_best u (Finset.mem_erase.mpr ⟨huw, huU⟩) hsu hcu
              omega
      · exact ⟨ν, hacc_ν, hsupp_ν, hcap_ν, check_all ν hagree_ν hcap_ν hν_ab
          fun s hs u hu hadj hne ⟨h1, h2⟩ ↦ hν_blk ⟨s, hs, u, hu, hadj, hne, h1, h2⟩⟩
    · refine ⟨μ₁, hacc₁, hsupp₁, hcap₁, check_all μ₁ hagree₁ hcap₁ ?_ ?_⟩
      · intro hadj hne hblk; exact hblk_ab ⟨hadj, hne, hblk.1, hblk.2⟩
      · intro s hs u huU hsu _ ⟨hgs, hgu⟩
        have heff₁_le : effRank p cap μ₁ u ≤ cap u := by
          by_cases hm : μ₁.val u = u
          · rw [effRank_eq_of_fix p cap μ₁ hm]
          · rw [effRank_eq_of_ne p cap μ₁ hm]; exact le_of_lt (hcap₁ u (hUB huU) hm)
        have hcu : p.rank u s < cap u := by omega
        rcases hstab₁ s hs u huU hsu hcu with h | h <;> omega

/-- **Theorem 52.1 (`2`-Core Two-High-Degree Bound):**
For every `k ≥ 2` and every finite simple graph `G`, if there is a set `S ⊆ twoCore G` of size at
most `2` such that every `v ∈ twoCore G \ S` has `twoCoreDeg G v ≤ 2 * k - 1`, then
`GraphBound G k` (hence `K(G) ≤ k`), with no restriction on `Δ(G)` or on `twoCoreDeg` inside `S`. -/
theorem graphBound_of_twoCore_two_high_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (S : Finset V) (hSC : S ⊆ twoCore G) (hS_card : S.card ≤ 2)
    (hdeg : ∀ v ∈ twoCore G, v ∉ S → twoCoreDeg G v ≤ 2 * k - 1) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μS, haccS, hsuppS, _, hno_blk⟩ :=
    exists_twoHighDeg_matching_on_subset p (bestOutRank G p) (by omega : 1 ≤ k)
      (twoCore G) S hSC hS_card (fun v hvC hvS ↦ by
        have h1 := bestOutRank_le_twoCoreDeg_add_one G p v
        have h2 := hdeg v hvC hvS
        omega)
  obtain ⟨μ, hacc, hkeep, hfix, hout⟩ := exists_twoCore_extension G p μS haccS hsuppS
  refine ⟨μ, hacc, fun i j ⟨hadj, hne, hig, hjg⟩ ↦ ?_⟩
  by_cases hiC : i ∈ twoCore G
  · by_cases hjC : j ∈ twoCore G
    · have hri : p.rank i (μ.val i) = effRank p (bestOutRank G p) μS i := by
        by_cases hm : μS.val i = i
        · rw [effRank_eq_of_fix _ _ _ hm, hfix i hiC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep i hiC hm]
      have hrj : p.rank j (μ.val j) = effRank p (bestOutRank G p) μS j := by
        by_cases hm : μS.val j = j
        · rw [effRank_eq_of_fix _ _ _ hm, hfix j hjC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep j hjC hm]
      have hneS : μS.val i ≠ j := fun h ↦ by
        have hm : μS.val i ≠ i := by rw [h]; exact (G.ne_of_adj hadj).symm
        exact hne (by rw [hkeep i hiC hm, h])
      rw [hri] at hig; rw [hrj] at hjg
      exact hno_blk i hiC j hjC hadj hneS ⟨hig, hjg⟩
    · rcases hout i j hadj (Or.inr hjC) hne with hi2 | hj2
      · have := p.rank_pos i j hadj; omega
      · have := p.rank_pos j i hadj.symm; omega
  · rcases hout i j hadj (Or.inl hiC) hne with hi2 | hj2
    · have := p.rank_pos i j hadj; omega
    · have := p.rank_pos j i hadj.symm; omega

/-- Threshold wrapper for `graphBound_of_twoCore_two_high_degree`. -/
theorem graphThreshold_le_of_twoCore_two_high_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (S : Finset V) (hSC : S ⊆ twoCore G) (hS_card : S.card ≤ 2)
    (hdeg : ∀ v ∈ twoCore G, v ∉ S → twoCoreDeg G v ≤ 2 * k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_twoCore_two_high_degree hk S hSC hS_card hdeg)

/-- **Theorem 52.2 (Improved Linear Feedback-Edge Bound):**
For every `k ≥ 2` and every finite simple graph `G`, `FeedbackEdgeLe G (3 * k - 3)` implies
`GraphBound G k` (improving `2 * k - 1` from Theorem 50.3 by a factor of `3 / 2`). -/
theorem graphBound_of_feedbackEdgeLe_three_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) (hfe : FeedbackEdgeLe G (3 * k - 3)) :
    GraphBound G k := by
  classical
  by_cases hempty : twoCore G = ∅
  · intro p
    obtain ⟨μ, hacc, hstab⟩ := graphBound_one_of_twoCore_eq_empty hempty p
    exact ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hstab i j ⟨h1, h2, by omega, by omega⟩⟩
  · have hne : (twoCore G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsum := sum_twoCoreDeg_sub_two_le hfe hne
    let High := (twoCore G).filter fun v ↦ 2 * k ≤ twoCoreDeg G v
    have hHigh_card : High.card ≤ 2 := by
      have h1 : High.card * (2 * k - 2) ≤ ∑ v ∈ High, (twoCoreDeg G v - 2) := by
        calc High.card * (2 * k - 2)
            = ∑ _v ∈ High, (2 * k - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ High, (twoCoreDeg G v - 2) := Finset.sum_le_sum fun v hv ↦ by
                have := (Finset.mem_filter.mp hv).2; omega
      have h2 : ∑ v ∈ High, (twoCoreDeg G v - 2) ≤ ∑ v ∈ twoCore G, (twoCoreDeg G v - 2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h3 : High.card * (2 * k - 2) < 3 * (2 * k - 2) := by omega
      have hpos : 0 < 2 * k - 2 := by omega
      have hlt : High.card < 3 := Nat.lt_of_mul_lt_mul_right h3
      omega
    exact graphBound_of_twoCore_two_high_degree hk High (Finset.filter_subset _ _) hHigh_card
      fun v hvC hvH ↦ by
        have : ¬(2 * k ≤ twoCoreDeg G v) := fun h ↦ hvH (Finset.mem_filter.mpr ⟨hvC, h⟩)
        omega

/-- **Corollary (`⌈e / 3⌉ + 1` Feedback-Edge Threshold Bound):**
for all `e : ℕ`, `FeedbackEdgeLe G e → graphThreshold G ≤ max 2 ((e + 2) / 3 + 1)`. -/
theorem graphThreshold_le_of_feedbackEdgeLe_div_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : ℕ} (hfe : FeedbackEdgeLe G e) :
    graphThreshold G ≤ max 2 ((e + 2) / 3 + 1) := by
  have hk : 2 ≤ max 2 ((e + 2) / 3 + 1) := le_max_left _ _
  have hle : e ≤ 3 * max 2 ((e + 2) / 3 + 1) - 3 := by
    have h1 : (e + 2) / 3 + 1 ≤ max 2 ((e + 2) / 3 + 1) := le_max_right _ _
    omega
  obtain ⟨F, hFc, hTac⟩ := hfe
  exact graphThreshold_le (by omega)
    (graphBound_of_feedbackEdgeLe_three_mul hk ⟨F, le_trans hFc hle, hTac⟩)

/-- **Exact `fen(G) ≤ 6` Upper Bound:** `FeedbackEdgeLe G 6 → graphThreshold G ≤ 3`
(sharp at `e = 6` via `K_5` and `exists_connected_feedbackEdgeLe_six_graphThreshold_eq_three`). -/
theorem graphThreshold_le_three_of_feedbackEdgeLe_six {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 6) : graphThreshold G ≤ 3 :=
  graphThreshold_le (by omega) (graphBound_of_feedbackEdgeLe_three_mul (k := 3) (by omega) hfe)
/-! ### Section 2: Ear decomposition of `D_2 = {w ∈ twoCore G : twoCoreDeg G w = 2}` -/

/-- Branching vertices of the `2`-core (`twoCoreDeg ≥ 3`). -/
private noncomputable def branchCore (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (twoCore G).filter fun v ↦ 3 ≤ twoCoreDeg G v

/-- Degree-`2` vertices of the `2`-core (`twoCoreDeg = 2`). -/
private noncomputable def degTwoCore (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (twoCore G).filter fun v ↦ twoCoreDeg G v = 2

private lemma twoCore_partition (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ twoCore G ↔ v ∈ branchCore G ∨ v ∈ degTwoCore G := by
  classical
  simp only [branchCore, degTwoCore, Finset.mem_filter]
  constructor
  · intro hv
    have h2 := two_le_twoCoreDeg_of_mem hv
    by_cases h3 : 3 ≤ twoCoreDeg G v
    · exact Or.inl ⟨hv, h3⟩
    · exact Or.inr ⟨hv, by omega⟩
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

private lemma branchCore_disj_degTwoCore (G : SimpleGraph V) [DecidableRel G.Adj] :
    Disjoint (branchCore G) (degTwoCore G) := by
  classical
  rw [Finset.disjoint_left]
  intro v h1 h2
  have := (Finset.mem_filter.mp h1).2
  have := (Finset.mem_filter.mp h2).2
  omega

/-- For any `w ∈ degTwoCore G` and `prev ∈ twoCore G` adjacent to `w`, there is a unique
`next ∈ twoCore G` adjacent to `w` with `next ≠ prev`. -/
private lemma existsUnique_other_twoCore_nbr {G : SimpleGraph V} [DecidableRel G.Adj]
    {w prev : V} (hw : w ∈ degTwoCore G) (hprev : prev ∈ twoCore G) (hadj : G.Adj prev w) :
    ∃! nxt : V, nxt ∈ twoCore G ∧ G.Adj w nxt ∧ nxt ≠ prev := by
  classical
  let N := (twoCore G).filter (G.Adj w)
  have hNcard : N.card = 2 := (Finset.mem_filter.mp hw).2
  have hprevN : prev ∈ N := Finset.mem_filter.mpr ⟨hprev, hadj.symm⟩
  have her : (N.erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hprevN, hNcard]
  obtain ⟨nxt, hnxt_eq⟩ := Finset.card_eq_one.mp her
  refine ⟨nxt, ?_, ?_⟩
  · have hm : nxt ∈ N.erase prev := by rw [hnxt_eq]; exact Finset.mem_singleton_self nxt
    obtain ⟨hne, hmN⟩ := Finset.mem_erase.mp hm
    obtain ⟨hC, ha⟩ := Finset.mem_filter.mp hmN
    exact ⟨hC, ha, hne⟩
  · intro y ⟨hyC, hya, hyne⟩
    have hm : y ∈ N.erase prev := Finset.mem_erase.mpr ⟨hyne, Finset.mem_filter.mpr ⟨hyC, hya⟩⟩
    rw [hnxt_eq, Finset.mem_singleton] at hm
    exact hm

/-- Given `w ∈ degTwoCore G` and `prev ∈ twoCore G` adjacent to `w`, pick the unique other
`twoCore` neighbor of `w`. -/
private noncomputable def otherDegTwoNbr (G : SimpleGraph V) [DecidableRel G.Adj]
    (w prev : V) : V :=
  let s := ((twoCore G).filter (G.Adj w)).erase prev
  if h : s.Nonempty then h.choose else prev

private lemma otherDegTwoNbr_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {w prev : V} (hw : w ∈ degTwoCore G) (hprev : prev ∈ twoCore G) (hadj : G.Adj prev w) :
    let nxt := otherDegTwoNbr G w prev
    nxt ∈ twoCore G ∧ G.Adj w nxt ∧ nxt ≠ prev ∧
    ∀ y ∈ twoCore G, G.Adj w y → y ≠ prev → y = nxt := by
  classical
  obtain ⟨nxt0, h0, huniq⟩ := existsUnique_other_twoCore_nbr hw hprev hadj
  have hne : (((twoCore G).filter (G.Adj w)).erase prev).Nonempty :=
    ⟨nxt0, Finset.mem_erase.mpr ⟨h0.2.2, Finset.mem_filter.mpr ⟨h0.1, h0.2.1⟩⟩⟩
  have hdef : otherDegTwoNbr G w prev = hne.choose := by
    unfold otherDegTwoNbr; exact dif_pos hne
  have hmem := hne.choose_spec
  rw [← hdef] at hmem
  obtain ⟨hne_p, hmem'⟩ := Finset.mem_erase.mp hmem
  obtain ⟨hC, ha⟩ := Finset.mem_filter.mp hmem'
  refine ⟨hC, ha, hne_p, fun y hyC hya hyne ↦ ?_⟩
  have h1 := huniq y ⟨hyC, hya, hyne⟩
  have h2 := huniq (otherDegTwoNbr G w prev) ⟨hC, ha, hne_p⟩
  exact h1.trans h2.symm

/-- An ear of `G` is a simple path `(u, verts, z)` of `≥ 1` degree-`2` core vertices connecting
branching vertices `u, z ∈ branchCore G`. -/
private structure Ear (G : SimpleGraph V) [DecidableRel G.Adj] where
  u : V
  z : V
  verts : List V
  hu : u ∈ branchCore G
  hz : z ∈ branchCore G
  hne : verts ≠ []
  hnodup : verts.Nodup
  hdeg2 : ∀ w ∈ verts, w ∈ degTwoCore G
  hadj_u : G.Adj u (verts.head hne)
  hadj_z : G.Adj (verts.getLast hne) z
  hchain : ∀ (i : ℕ) (hi : i + 1 < verts.length), G.Adj verts[i] verts[i + 1]
  hvalid_len1 : verts.length = 1 → u ≠ z

/-- Reverse an ear `(u, verts, z)` to `(z, verts.reverse, u)`. -/
private def Ear.reverse {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G) : Ear G where
  u := e.z
  z := e.u
  verts := e.verts.reverse
  hu := e.hz
  hz := e.hu
  hne := List.reverse_ne_nil_iff.mpr e.hne
  hnodup := List.nodup_reverse.mpr e.hnodup
  hdeg2 := fun w hw ↦ e.hdeg2 w (List.mem_reverse.mp hw)
  hadj_u := by
    rw [List.head_reverse]
    exact e.hadj_z.symm
  hadj_z := by
    rw [List.getLast_reverse]
    exact e.hadj_u.symm
  hchain := by
    intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hlt : e.verts.length - 1 - (i + 1) + 1 < e.verts.length := by omega
    have hadj := e.hchain (e.verts.length - 1 - (i + 1)) hlt
    have heq : e.verts[e.verts.length - 1 - (i + 1) + 1] = e.verts[e.verts.length - 1 - i] := by
      congr 1; omega
    rw [heq] at hadj; exact hadj.symm
  hvalid_len1 := fun h ↦ (e.hvalid_len1 (by simpa using h)).symm

/-- Trace a maximal `degTwoCore` path forward from `u ∈ branchCore G` through `v₁ ∈ degTwoCore G`,
stopping upon reaching `branchCore G`. -/
private lemma trace_ear_from {G : SimpleGraph V} [DecidableRel G.Adj]
    (u v₁ : V) (hu : u ∈ branchCore G) (hv₁ : v₁ ∈ degTwoCore G) (hadj : G.Adj u v₁) :
    ∃ e : Ear G, e.u = u ∧ e.verts.head e.hne = v₁ := by
  classical
  -- Stepping forward from a nodup `degTwoCore` chain starting at `u ∈ branchCore G` cannot revisit
  -- any vertex already in `acc`.
  have nxt_not_mem : ∀ (acc : List V) (hne : acc ≠ []),
      acc.Nodup → (∀ w ∈ acc, w ∈ degTwoCore G) →
      G.Adj u (acc.head hne) →
      (∀ (i : ℕ) (hi : i + 1 < acc.length), G.Adj acc[i] acc[i + 1]) →
      let last := acc.getLast hne
      let prev := if h1 : 1 < acc.length then acc[acc.length - 2] else u
      otherDegTwoNbr G last prev ∉ acc := by
    intro acc hne hnd hd2 hau hch last prev hmem_acc
    have hlast_d2 : last ∈ degTwoCore G := hd2 last (List.getLast_mem hne)
    have hpos_acc : 0 < acc.length := List.length_pos_iff.mpr hne
    have hlast_eq : last = acc[acc.length - 1] := List.getLast_eq_getElem hne
    have hprev_C : prev ∈ twoCore G := by
      dsimp only [prev]
      split_ifs with h1
      · exact (Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).1
      · exact (Finset.mem_filter.mp hu).1
    have hprev_adj : G.Adj prev last := by
      dsimp only [prev]
      split_ifs with h1
      · have h := hch (acc.length - 2) (by omega)
        have heq : acc[acc.length - 2 + 1] = acc[acc.length - 1] := by congr 1; omega
        rw [heq] at h; rw [hlast_eq]; exact h
      · have hlen : acc.length = 1 := by
          have := List.length_pos_iff.mpr hne; omega
        have hget : last = acc.head hne := by
          rw [hlast_eq, List.head_eq_getElem_zero]; congr 1; omega
        rw [hget]; exact hau
    obtain ⟨_, hnxt_adj, hnxt_ne, _⟩ := otherDegTwoNbr_spec hlast_d2 hprev_C hprev_adj
    set nxt := otherDegTwoNbr G last prev
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_acc
    have hj_lt : j < acc.length - 1 := by
      by_contra hge
      have hjeq : j = acc.length - 1 := by omega
      have : nxt = last := by rw [← hj_eq, hlast_eq]; congr 1
      exact G.loopless _ (this ▸ hnxt_adj)
    have hlast_ne_succ : last ≠ acc[j + 1] := by
      intro heq
      rw [hlast_eq] at heq
      have hj1 : j + 1 = acc.length - 1 := ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
      have h1 : 1 < acc.length := by omega
      have hpeq : prev = acc[j] := by
        dsimp only [prev]; rw [dif_pos h1]; congr 1; omega
      exact hnxt_ne (hj_eq.symm.trans hpeq.symm)
    let prevj : V := if hj0 : j = 0 then u else acc[j - 1]
    have hprev_j_mem : prevj ∈ twoCore G := by
      dsimp only [prevj]; split_ifs with hj0
      · exact (Finset.mem_filter.mp hu).1
      · exact (Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).1
    have hprev_j_adj : G.Adj prevj acc[j] := by
      dsimp only [prevj]; split_ifs with hj0
      · subst hj0; rw [← List.head_eq_getElem_zero hne]; exact hau
      · have h := hch (j - 1) (by omega)
        have heq : acc[j - 1 + 1] = acc[j] := by congr 1; omega
        rw [heq] at h; exact h
    have hlast_ne_prevj : last ≠ prevj := by
      dsimp only [prevj]; split_ifs with hj0
      · intro heq; exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hu (heq ▸ hlast_d2)
      · intro heq
        rw [hlast_eq] at heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
    have hsucc_ne_prevj : acc[j + 1] ≠ prevj := by
      dsimp only [prevj]; split_ifs with hj0
      · intro heq
        exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hu
          (heq ▸ hd2 _ (List.getElem_mem _))
      · intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
    have hsub : ({last, acc[j + 1], prevj} : Finset V) ⊆ (twoCore G).filter (G.Adj acc[j]) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hlast_d2).1, (hj_eq ▸ hnxt_adj).symm⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).1,
          hch j (by omega)⟩
      · exact Finset.mem_filter.mpr ⟨hprev_j_mem, hprev_j_adj.symm⟩
    have hcard3 : ({last, acc[j + 1], prevj} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hsucc_ne_prevj]
      simp [hlast_ne_succ, hlast_ne_prevj]
    have hle := Finset.card_le_card hsub
    have hd2j : ((twoCore G).filter (G.Adj acc[j])).card = 2 :=
      (Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).2
    omega
  -- Now walk forward by induction on `(degTwoCore G \ acc.toFinset).card`.
  have aux : ∀ (k : ℕ) (acc : List V) (hne : acc ≠ []),
      acc.Nodup → (∀ w ∈ acc, w ∈ degTwoCore G) →
      G.Adj u (acc.head hne) →
      (∀ (i : ℕ) (hi : i + 1 < acc.length), G.Adj acc[i] acc[i + 1]) →
      (degTwoCore G \ acc.toFinset).card ≤ k →
      ∃ e : Ear G, e.u = u ∧ e.verts.head e.hne = acc.head hne := by
    intro k
    induction k with
    | zero =>
      intro acc hne hnd hd2 hau hch hrem
      let last := acc.getLast hne
      have hlast_d2 : last ∈ degTwoCore G := hd2 last (List.getLast_mem hne)
      let prev := if h1 : 1 < acc.length then acc[acc.length - 2] else u
      have hprev_C : prev ∈ twoCore G := by
        dsimp only [prev]; split_ifs with h1
        · exact (Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).1
        · exact (Finset.mem_filter.mp hu).1
      have hprev_adj : G.Adj prev last := by
        dsimp only [prev]; split_ifs with h1
        · have h := hch (acc.length - 2) (by omega)
          have heq : acc[acc.length - 2 + 1] = acc[acc.length - 1] := by congr 1; omega
          rw [heq] at h; dsimp only [last]; rw [List.getLast_eq_getElem]; exact h
        · have hlen : acc.length = 1 := by
            have := List.length_pos_iff.mpr hne; omega
          have hget : last = acc.head hne := by
            dsimp only [last]; rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; congr 1; omega
          rw [hget]; exact hau
      obtain ⟨hnxtC, hnxt_adj, hnxt_ne, _⟩ := otherDegTwoNbr_spec hlast_d2 hprev_C hprev_adj
      set nxt := otherDegTwoNbr G last prev
      have hnxt_not_acc : nxt ∉ acc := nxt_not_mem acc hne hnd hd2 hau hch
      have hnxt_not_d2 : nxt ∉ degTwoCore G := by
        intro hd
        have hrem0 : degTwoCore G \ acc.toFinset = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
        have hmem : nxt ∈ degTwoCore G \ acc.toFinset :=
          Finset.mem_sdiff.mpr ⟨hd, by simpa using hnxt_not_acc⟩
        rw [hrem0] at hmem; exact Finset.notMem_empty _ hmem
      have hnxt_B : nxt ∈ branchCore G :=
        ((twoCore_partition G nxt).mp hnxtC).resolve_right hnxt_not_d2
      exact ⟨⟨u, nxt, acc, hu, hnxt_B, hne, hnd, hd2, hau, hnxt_adj, hch, fun h1 ↦ by
        have hp : prev = u := by dsimp only [prev]; rw [dif_neg (by omega)]
        exact (hp ▸ hnxt_ne).symm⟩, rfl, rfl⟩
    | succ k ih =>
      intro acc hne hnd hd2 hau hch hrem
      let last := acc.getLast hne
      have hlast_d2 : last ∈ degTwoCore G := hd2 last (List.getLast_mem hne)
      let prev := if h1 : 1 < acc.length then acc[acc.length - 2] else u
      have hprev_C : prev ∈ twoCore G := by
        dsimp only [prev]; split_ifs with h1
        · exact (Finset.mem_filter.mp (hd2 _ (List.getElem_mem _))).1
        · exact (Finset.mem_filter.mp hu).1
      have hprev_adj : G.Adj prev last := by
        dsimp only [prev]; split_ifs with h1
        · have h := hch (acc.length - 2) (by omega)
          have heq : acc[acc.length - 2 + 1] = acc[acc.length - 1] := by congr 1; omega
          rw [heq] at h; dsimp only [last]; rw [List.getLast_eq_getElem]; exact h
        · have hlen : acc.length = 1 := by
            have := List.length_pos_iff.mpr hne; omega
          have hget : last = acc.head hne := by
            dsimp only [last]; rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; congr 1; omega
          rw [hget]; exact hau
      obtain ⟨hnxtC, hnxt_adj, hnxt_ne, _⟩ := otherDegTwoNbr_spec hlast_d2 hprev_C hprev_adj
      set nxt := otherDegTwoNbr G last prev
      have hnxt_not_acc : nxt ∉ acc := nxt_not_mem acc hne hnd hd2 hau hch
      by_cases hnxt_d2 : nxt ∈ degTwoCore G
      · let acc' := acc ++ [nxt]
        have hne' : acc' ≠ [] := by simp [acc']
        have hnd' : acc'.Nodup := by
          rw [List.nodup_append]; refine ⟨hnd, List.nodup_singleton _, ?_⟩
          intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
          exact fun h ↦ hnxt_not_acc (h ▸ hx)
        have hd2' : ∀ w ∈ acc', w ∈ degTwoCore G := by
          intro w hw
          simp only [acc', List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hd2 w hw
          · exact hnxt_d2
        have hhead' : acc'.head hne' = acc.head hne := List.head_append_of_ne_nil hne
        have hau' : G.Adj u (acc'.head hne') := hhead'.symm ▸ hau
        have hch' : ∀ (i : ℕ) (hi : i + 1 < acc'.length), G.Adj acc'[i] acc'[i + 1] := by
          intro i hi
          simp only [acc', List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < acc.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hch i hlt
          · have hi_eq : i = acc.length - 1 := by omega
            have hi1_eq : i + 1 = acc.length := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hi1_eq, Nat.sub_self, List.getElem_singleton]
            have hgl : acc[i] = last := by
              dsimp only [last]; rw [List.getLast_eq_getElem]; congr 1
            rw [hgl]; exact hnxt_adj
        have hrem' : (degTwoCore G \ acc'.toFinset).card ≤ k := by
          have hss : degTwoCore G \ acc'.toFinset ⊂ degTwoCore G \ acc.toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨nxt, Finset.mem_sdiff.mpr ⟨hnxt_d2, by simpa using hnxt_not_acc⟩, ?_⟩
              simp [acc']
            · intro x hx
              rw [Finset.mem_sdiff] at hx ⊢
              exact ⟨hx.1, fun h ↦ hx.2 (by simp [acc', h])⟩
          have := Finset.card_lt_card hss; omega
        obtain ⟨e, heu, heh⟩ := ih acc' hne' hnd' hd2' hau' hch' hrem'
        exact ⟨e, heu, heh.trans hhead'⟩
      · have hnxt_B : nxt ∈ branchCore G :=
          ((twoCore_partition G nxt).mp hnxtC).resolve_right hnxt_d2
        exact ⟨⟨u, nxt, acc, hu, hnxt_B, hne, hnd, hd2, hau, hnxt_adj, hch, fun h1 ↦ by
        have hp : prev = u := by dsimp only [prev]; rw [dif_neg (by omega)]
        exact (hp ▸ hnxt_ne).symm⟩, rfl, rfl⟩
  exact aux (degTwoCore G \ {v₁}).card [v₁] (by simp) (List.nodup_singleton _)
    (by simp [hv₁]) hadj (by intro i hi; simp at hi) (by simp)
/-- Every internal vertex of an ear has its two `twoCore` neighbors uniquely determined by the ear. -/
private lemma ear_twoCore_nbrs {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) :
    let prev : V := if _ : i = 0 then e.u else e.verts[i - 1]
    let nxt : V := if h1 : i + 1 < e.verts.length then e.verts[i + 1] else e.z
    ∀ y ∈ twoCore G, G.Adj e.verts[i] y → y = prev ∨ y = nxt := by
  classical
  intro prev nxt y hyC hadj
  have hprev_C : prev ∈ twoCore G := by
    dsimp only [prev]; split_ifs with h0
    · exact (Finset.mem_filter.mp e.hu).1
    · exact (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem _))).1
  have hprev_adj : G.Adj prev e.verts[i] := by
    dsimp only [prev]; split_ifs with h0
    · subst h0; rw [← List.head_eq_getElem_zero e.hne]; exact e.hadj_u
    · have h := e.hchain (i - 1) (by omega)
      have heq : e.verts[i - 1 + 1] = e.verts[i] := by congr 1; omega
      rw [heq] at h; exact h
  have hnxt_C : nxt ∈ twoCore G := by
    dsimp only [nxt]; split_ifs with h1
    · exact (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem _))).1
    · exact (Finset.mem_filter.mp e.hz).1
  have hnxt_adj : G.Adj e.verts[i] nxt := by
    dsimp only [nxt]; split_ifs with h1
    · exact e.hchain i h1
    · have heq : e.verts[i] = e.verts.getLast e.hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [heq]; exact e.hadj_z
  have hne : prev ≠ nxt := by
    dsimp only [prev, nxt]
    split_ifs with h0 h1
    · intro h
      exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
        (h ▸ e.hdeg2 _ (List.getElem_mem _))
    · exact e.hvalid_len1 (by omega)
    · intro h
      have := (List.Nodup.getElem_inj_iff e.hnodup).mp h
      omega
    · intro h
      exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
        (h.symm ▸ e.hdeg2 _ (List.getElem_mem _))
  obtain ⟨_, _, _, huniq⟩ := otherDegTwoNbr_spec (e.hdeg2 _ (List.getElem_mem hi)) hprev_C hprev_adj
  by_cases hyp : y = prev
  · exact Or.inl hyp
  · right
    have h1 := huniq y hyC hadj hyp
    have h2 := huniq nxt hnxt_C hnxt_adj hne.symm
    exact h1.trans h2.symm

/-- Two ears with the same starting half-edge `(u, verts.head)` are identical (`verts`, `z`). -/
private lemma ear_verts_eq_of_head {G : SimpleGraph V} [DecidableRel G.Adj]
    (e₁ e₂ : Ear G) (hu : e₁.u = e₂.u) (hh : e₁.verts.head e₁.hne = e₂.verts.head e₂.hne) :
    e₁.verts = e₂.verts ∧ e₁.z = e₂.z := by
  classical
  have hprefix : ∀ (k : ℕ) (hk1 : k < e₁.verts.length) (hk2 : k < e₂.verts.length),
      e₁.verts[k] = e₂.verts[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hk2
      cases k with
      | zero =>
        rw [← List.head_eq_getElem_zero e₁.hne, ← List.head_eq_getElem_zero e₂.hne]
        exact hh
      | succ k =>
        have hk_eq : e₁.verts[k] = e₂.verts[k] := ih k (by omega) (by omega) (by omega)
        have hprev_eq : (if h0 : k = 0 then e₁.u else e₁.verts[k - 1]) =
            (if h0 : k = 0 then e₂.u else e₂.verts[k - 1]) := by
          split_ifs with h0
          · exact hu
          · exact ih (k - 1) (by omega) (by omega) (by omega)
        have h2_mem : e₂.verts[k + 1] ∈ twoCore G :=
          (Finset.mem_filter.mp (e₂.hdeg2 _ (List.getElem_mem hk2))).1
        have h2_adj : G.Adj e₁.verts[k] e₂.verts[k + 1] := hk_eq ▸ e₂.hchain k hk2
        rcases ear_twoCore_nbrs e₁ k (by omega) e₂.verts[k + 1] h2_mem h2_adj with hp | hn
        · rw [hprev_eq] at hp
          split_ifs at hp with h0
          · exact False.elim (Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e₂.hu
              (hp ▸ e₂.hdeg2 _ (List.getElem_mem hk2)))
          · have := (List.Nodup.getElem_inj_iff e₂.hnodup).mp hp
            omega
        · rw [dif_pos hk1] at hn; exact hn.symm
  have hlen : e₁.verts.length = e₂.verts.length := by
    by_contra hne
    have hlt_cases : e₁.verts.length < e₂.verts.length ∨ e₂.verts.length < e₁.verts.length :=
      lt_or_gt_of_ne hne
    have aux_not_lt : ∀ (a b : Ear G), a.u = b.u →
        (∀ (k : ℕ) (hka : k < a.verts.length) (hkb : k < b.verts.length), a.verts[k] = b.verts[k]) →
        a.verts.length < b.verts.length → False := by
      intro a b hab_u hpref hlt
      let m := a.verts.length - 1
      have hm_pos : 0 < a.verts.length := List.length_pos_iff.mpr a.hne
      have hm_lt : m < a.verts.length := by omega
      have hm1_lt : m + 1 < b.verts.length := by omega
      have hm_eq : a.verts[m] = b.verts[m] := hpref m hm_lt (by omega)
      have hprev_eq : (if h0 : m = 0 then a.u else a.verts[m - 1]) =
          (if h0 : m = 0 then b.u else b.verts[m - 1]) := by
        split_ifs with h0
        · exact hab_u
        · exact hpref (m - 1) (by omega) (by omega)
      have hbm1_mem : b.verts[m + 1] ∈ twoCore G :=
        (Finset.mem_filter.mp (b.hdeg2 _ (List.getElem_mem hm1_lt))).1
      have hbm1_adj : G.Adj a.verts[m] b.verts[m + 1] := hm_eq ▸ b.hchain m hm1_lt
      rcases ear_twoCore_nbrs a m hm_lt b.verts[m + 1] hbm1_mem hbm1_adj with hp | hn
      · rw [hprev_eq] at hp
        split_ifs at hp with h0
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) b.hu
            (hp ▸ b.hdeg2 _ (List.getElem_mem hm1_lt))
        · have := (List.Nodup.getElem_inj_iff b.hnodup).mp hp
          omega
      · rw [dif_neg (by omega)] at hn
        exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) a.hz
          (hn ▸ b.hdeg2 _ (List.getElem_mem hm1_lt))
    rcases hlt_cases with hlt | hgt
    · exact aux_not_lt e₁ e₂ hu hprefix hlt
    · exact aux_not_lt e₂ e₁ hu.symm (fun k h2 h1 ↦ (hprefix k h1 h2).symm) hgt
  have hv_eq : e₁.verts = e₂.verts := List.ext_getElem hlen fun k hk1 hk2 ↦ hprefix k hk1 hk2
  refine ⟨hv_eq, ?_⟩
  let m := e₁.verts.length - 1
  have hm_pos : 0 < e₁.verts.length := List.length_pos_iff.mpr e₁.hne
  have hm1 : m < e₁.verts.length := by omega
  have hm2 : m < e₂.verts.length := by omega
  have hgl2 : e₂.verts.getLast e₂.hne = e₂.verts[m] := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  have hz2_adj : G.Adj e₁.verts[m] e₂.z := by
    rw [hprefix m hm1 hm2, ← hgl2]; exact e₂.hadj_z
  have hz2_C : e₂.z ∈ twoCore G := (Finset.mem_filter.mp e₂.hz).1
  rcases ear_twoCore_nbrs e₁ m hm1 e₂.z hz2_C hz2_adj with hp | hn
  · split_ifs at hp with h0
    · exact False.elim (e₂.hvalid_len1 (by omega) (hu.symm.trans hp.symm))
    · exact False.elim (Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e₂.hz
        (hp ▸ e₁.hdeg2 _ (List.getElem_mem _)))
  · rw [dif_neg (by omega)] at hn; exact hn.symm

/-- Stepping backwards along two ears that match at `(i, j)` with the same predecessor reaches the
same starting half-edge. -/
private lemma ear_walk_back_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (e₁ e₂ : Ear G) :
    ∀ (i : ℕ) (hi : i < e₁.verts.length) (j : ℕ) (hj : j < e₂.verts.length),
      e₁.verts[i] = e₂.verts[j] →
      (if _ : i = 0 then e₁.u else e₁.verts[i - 1]) =
      (if _ : j = 0 then e₂.u else e₂.verts[j - 1]) →
      e₁.u = e₂.u ∧ e₁.verts.head e₁.hne = e₂.verts.head e₂.hne := by
  intro i
  induction i with
  | zero =>
    intro hi j hj hij hprev
    rw [dif_pos rfl] at hprev
    by_cases hj0 : j = 0
    · subst hj0
      rw [dif_pos rfl] at hprev
      refine ⟨hprev, ?_⟩
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      exact hij
    · rw [dif_neg hj0] at hprev
      exact False.elim (Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e₁.hu
        (hprev ▸ e₂.hdeg2 _ (List.getElem_mem _)))
  | succ i ih =>
    intro hi j hj hij hprev
    rw [dif_neg (Nat.succ_ne_zero i)] at hprev
    by_cases hj0 : j = 0
    · subst hj0
      rw [dif_pos rfl] at hprev
      exact False.elim (Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e₂.hu
        (hprev.symm ▸ e₁.hdeg2 _ (List.getElem_mem _)))
    · rw [dif_neg hj0] at hprev
      have hi' : i < e₁.verts.length := by omega
      have hj' : j - 1 < e₂.verts.length := by omega
      have hmatch' : e₁.verts[i] = e₂.verts[j - 1] := by simpa using hprev
      let p1 : V := if h0 : i = 0 then e₁.u else e₁.verts[i - 1]
      have hp1_C : p1 ∈ twoCore G := by
        dsimp only [p1]; split_ifs with h0
        · exact (Finset.mem_filter.mp e₁.hu).1
        · exact (Finset.mem_filter.mp (e₁.hdeg2 _ (List.getElem_mem _))).1
      have hp1_adj : G.Adj e₂.verts[j - 1] p1 := by
        rw [← hmatch']
        dsimp only [p1]; split_ifs with h0
        · subst h0; rw [← List.head_eq_getElem_zero e₁.hne]; exact e₁.hadj_u.symm
        · have h := e₁.hchain (i - 1) (by omega)
          have heq : e₁.verts[i - 1 + 1] = e₁.verts[i] := by congr 1; omega
          rw [heq] at h; exact h.symm
      have hp1_ne_succ : p1 ≠ e₁.verts[i + 1] := by
        dsimp only [p1]; split_ifs with h0
        · intro h
          exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e₁.hu
            (h ▸ e₁.hdeg2 _ (List.getElem_mem hi))
        · intro h
          have := (List.Nodup.getElem_inj_iff e₁.hnodup).mp h
          omega
      rcases ear_twoCore_nbrs e₂ (j - 1) hj' p1 hp1_C hp1_adj with hback | hfwd
      · exact ih hi' (j - 1) hj' hmatch' hback
      · have hj1 : j - 1 + 1 < e₂.verts.length := by omega
        rw [dif_pos hj1] at hfwd
        have heq2 : e₂.verts[j - 1 + 1] = e₂.verts[j] := by congr 1; omega
        rw [heq2, ← hij] at hfwd
        exact False.elim (hp1_ne_succ hfwd)

/-- If two ears share any internal vertex, they have either the same starting half-edge or reversed
half-edges. -/
private lemma ear_disj_or_eq_or_rev {G : SimpleGraph V} [DecidableRel G.Adj]
    (e₁ e₂ : Ear G) {w : V} (hw₁ : w ∈ e₁.verts) (hw₂ : w ∈ e₂.verts) :
    (e₁.u = e₂.u ∧ e₁.verts.head e₁.hne = e₂.verts.head e₂.hne) ∨
    (e₁.u = e₂.z ∧ e₁.verts.head e₁.hne = e₂.verts.getLast e₂.hne) := by
  classical
  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hw₁
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hw₂
  have hij : e₁.verts[i] = e₂.verts[j] := hi_eq.trans hj_eq.symm
  let p1 : V := if h0 : i = 0 then e₁.u else e₁.verts[i - 1]
  have hp1_C : p1 ∈ twoCore G := by
    dsimp only [p1]; split_ifs with h0
    · exact (Finset.mem_filter.mp e₁.hu).1
    · exact (Finset.mem_filter.mp (e₁.hdeg2 _ (List.getElem_mem _))).1
  have hp1_adj : G.Adj e₂.verts[j] p1 := by
    rw [← hij]
    dsimp only [p1]; split_ifs with h0
    · subst h0; rw [← List.head_eq_getElem_zero e₁.hne]; exact e₁.hadj_u.symm
    · have h := e₁.hchain (i - 1) (by omega)
      have heq : e₁.verts[i - 1 + 1] = e₁.verts[i] := by congr 1; omega
      rw [heq] at h; exact h.symm
  rcases ear_twoCore_nbrs e₂ j hj p1 hp1_C hp1_adj with hback | hfwd
  · exact Or.inl (ear_walk_back_eq e₁ e₂ i hi j hj hij hback)
  · right
    let j' := e₂.verts.length - 1 - j
    have hj' : j' < e₂.reverse.verts.length := by
      show j' < e₂.verts.reverse.length; rw [List.length_reverse]; omega
    have hij' : e₁.verts[i] = e₂.reverse.verts[j'] := by
      show e₁.verts[i] = e₂.verts.reverse[j']
      rw [List.getElem_reverse]
      have : e₂.verts.length - 1 - j' = j := by omega
      rw [hij]; congr 1; exact this.symm
    have hprev' : p1 = (if h0 : j' = 0 then e₂.reverse.u else e₂.reverse.verts[j' - 1]) := by
      dsimp only [Ear.reverse]
      split_ifs at hfwd with h1
      · have hj'ne : j' ≠ 0 := by omega
        rw [dif_neg hj'ne, List.getElem_reverse]
        have : e₂.verts.length - 1 - (j' - 1) = j + 1 := by omega
        rw [hfwd]; congr 1; exact this.symm
      · have hj'0 : j' = 0 := by omega
        rw [dif_pos hj'0]; exact hfwd
    have hres := ear_walk_back_eq e₁ e₂.reverse i hi j' hj' hij' hprev'
    refine ⟨hres.1, ?_⟩
    simpa [Ear.reverse, List.head_reverse] using hres.2

/-- The two endpoint half-edges of an ear are always distinct. -/
private lemma ear_halfEdges_ne {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G) :
    (e.u, e.verts.head e.hne) ≠ (e.z, e.verts.getLast e.hne) := by
  intro h
  have h1 : e.u = e.z := (Prod.mk.inj h).1
  have h2 : e.verts.head e.hne = e.verts.getLast e.hne := (Prod.mk.inj h).2
  by_cases hl : e.verts.length = 1
  · exact e.hvalid_len1 hl h1
  · have hpos : 0 < e.verts.length := List.length_pos_iff.mpr e.hne
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at h2
    have := (List.Nodup.getElem_inj_iff e.hnodup).mp h2
    omega

/-- All directed half-edges `(u, w)` from `branchCore G` into `degTwoCore G`. -/
private noncomputable def earHalfEdges (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  (branchCore G ×ˢ degTwoCore G).filter fun p ↦ G.Adj p.1 p.2

/-- **Ear Decomposition Theorem:**
There is a finite list `ears : List (Ear G)` of vertex-disjoint ears whose `2 * ears.length`
endpoint half-edges partition `earHalfEdges G`. -/
private lemma exists_ear_decomposition (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ ears : List (Ear G),
      2 * ears.length = (earHalfEdges G).card ∧
      (∀ (i j : ℕ) (hi : i < ears.length) (hj : j < ears.length), i ≠ j →
        ∀ w, w ∈ ears[i].verts → w ∉ ears[j].verts) ∧
      (∀ p ∈ earHalfEdges G, ∃ e ∈ ears,
        p = (e.u, e.verts.head e.hne) ∨ p = (e.z, e.verts.getLast e.hne)) ∧
      (∀ (i j : ℕ) (hi : i < ears.length) (hj : j < ears.length), i ≠ j →
        (ears[i].u, ears[i].verts.head ears[i].hne) ≠
          (ears[j].u, ears[j].verts.head ears[j].hne) ∧
        (ears[i].u, ears[i].verts.head ears[i].hne) ≠
          (ears[j].z, ears[j].verts.getLast ears[j].hne) ∧
        (ears[i].z, ears[i].verts.getLast ears[i].hne) ≠
          (ears[j].u, ears[j].verts.head ears[j].hne) ∧
        (ears[i].z, ears[i].verts.getLast ears[i].hne) ≠
          (ears[j].z, ears[j].verts.getLast ears[j].hne)) := by
  classical
  -- Peel pairs of opposite half-edges from any `opp`-closed subset `R ⊆ earHalfEdges G`.
  have peel : ∀ (n : ℕ) (R : Finset (V × V)),
      R ⊆ earHalfEdges G → R.card ≤ n →
      (∀ e : Ear G, (e.u, e.verts.head e.hne) ∈ R → (e.z, e.verts.getLast e.hne) ∈ R) →
      ∃ ears : List (Ear G),
        2 * ears.length = R.card ∧
        (∀ e ∈ ears, (e.u, e.verts.head e.hne) ∈ R ∧ (e.z, e.verts.getLast e.hne) ∈ R) ∧
        (∀ p ∈ R, ∃ e ∈ ears,
          p = (e.u, e.verts.head e.hne) ∨ p = (e.z, e.verts.getLast e.hne)) ∧
        (∀ (i j : ℕ) (hi : i < ears.length) (hj : j < ears.length), i ≠ j →
          ∀ w, w ∈ ears[i].verts → w ∉ ears[j].verts) ∧
        (∀ (i j : ℕ) (hi : i < ears.length) (hj : j < ears.length), i ≠ j →
          (ears[i].u, ears[i].verts.head ears[i].hne) ≠
            (ears[j].u, ears[j].verts.head ears[j].hne) ∧
          (ears[i].u, ears[i].verts.head ears[i].hne) ≠
            (ears[j].z, ears[j].verts.getLast ears[j].hne) ∧
          (ears[i].z, ears[i].verts.getLast ears[i].hne) ≠
            (ears[j].u, ears[j].verts.head ears[j].hne) ∧
          (ears[i].z, ears[i].verts.getLast ears[i].hne) ≠
            (ears[j].z, ears[j].verts.getLast ears[j].hne)) := by
    intro n
    induction n with
    | zero =>
      intro R _ hRc _
      have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hRc)
      refine ⟨[], by simp [hRe], by simp, by simp [hRe], by simp, by simp⟩
    | succ n ih =>
      intro R hRsub hRc hRclosed
      by_cases hRne : R.Nonempty
      · obtain ⟨⟨u, v₁⟩, hpR⟩ := hRne
        have hpH := hRsub hpR
        simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product] at hpH
        obtain ⟨e, heu, heh⟩ := trace_ear_from u v₁ hpH.1.1 hpH.1.2 hpH.2
        let p₁ : V × V := (e.u, e.verts.head e.hne)
        let p₂ : V × V := (e.z, e.verts.getLast e.hne)
        have hp₁R : p₁ ∈ R := by
          have : p₁ = (u, v₁) := Prod.ext heu heh
          rw [this]; exact hpR
        have hp₂R : p₂ ∈ R := hRclosed e hp₁R
        have hpne : p₁ ≠ p₂ := ear_halfEdges_ne e
        let R' : Finset (V × V) := (R.erase p₁).erase p₂
        have hR'sub : R' ⊆ earHalfEdges G := fun x hx ↦
          hRsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have hR'card : R'.card + 2 = R.card := by
          have h2in : p₂ ∈ R.erase p₁ := Finset.mem_erase.mpr ⟨hpne.symm, hp₂R⟩
          rw [Finset.card_erase_of_mem h2in, Finset.card_erase_of_mem hp₁R]
          have : 2 ≤ R.card := by
            have hsub2 : ({p₁, p₂} : Finset (V × V)) ⊆ R := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub2
            rwa [Finset.card_pair hpne] at this
          omega
        have hR'closed : ∀ e' : Ear G,
            (e'.u, e'.verts.head e'.hne) ∈ R' → (e'.z, e'.verts.getLast e'.hne) ∈ R' := by
          intro e' h'
          have h'ne2 : (e'.u, e'.verts.head e'.hne) ≠ p₂ := (Finset.mem_erase.mp h').1
          have h'ne1 : (e'.u, e'.verts.head e'.hne) ≠ p₁ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp h').2).1
          have h'R : (e'.u, e'.verts.head e'.hne) ∈ R :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h')
          have hoppR : (e'.z, e'.verts.getLast e'.hne) ∈ R := hRclosed e' h'R
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hoppR⟩⟩
          · intro heq
            have hrev := ear_verts_eq_of_head e'.reverse e.reverse
              (Prod.mk.inj heq).1 (by simpa [Ear.reverse, List.head_reverse] using (Prod.mk.inj heq).2)
            have hhead_eq : e'.verts.head e'.hne = e.verts.head e.hne := by
              have hveq : e'.verts = e.verts := by simpa [Ear.reverse] using hrev.1
              have h1 := List.head_eq_getElem_zero e'.hne
              have h2 := List.head_eq_getElem_zero e.hne
              rw [h1, h2]; simp [hveq]
            exact h'ne1 (Prod.ext hrev.2 hhead_eq)
          · intro heq
            have hrev := ear_verts_eq_of_head e'.reverse e
              (Prod.mk.inj heq).1 (by simpa [Ear.reverse, List.head_reverse] using (Prod.mk.inj heq).2)
            have hveq : e'.verts.reverse = e.verts := hrev.1
            have hhead_eq : e'.verts.head e'.hne = e.verts.getLast e.hne := by
              have := List.getLast_reverse (l := e'.verts) (List.reverse_ne_nil_iff.mpr e'.hne)
              rw [← this]; simp [hveq]
            exact h'ne2 (Prod.ext hrev.2 hhead_eq)
        obtain ⟨ears', hlen', hmem', hcov', hdisj', hdiff'⟩ := ih R' hR'sub (by omega) hR'closed
        refine ⟨e :: ears', by simp; omega, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hp₁R, hp₂R⟩
          · have hm := hmem' x hx'
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm.1),
                   Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm.2)⟩
        · intro p hp
          by_cases h1 : p = p₁
          · exact ⟨e, List.mem_cons_self, Or.inl h1⟩
          by_cases h2 : p = p₂
          · exact ⟨e, List.mem_cons_self, Or.inr h2⟩
          have hpR' : p ∈ R' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hp⟩⟩
          obtain ⟨e', he', hpe'⟩ := hcov' p hpR'
          exact ⟨e', List.mem_cons_of_mem _ he', hpe'⟩
        · intro i j hi hj hij w hwi hwj
          have hpair_ne : ∀ e' ∈ ears',
              (e'.u, e'.verts.head e'.hne) ≠ p₁ ∧ (e'.u, e'.verts.head e'.hne) ≠ p₂ := fun e' he' ↦ by
            have hm := (hmem' e' he').1
            exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
          cases i with
          | zero =>
            cases j with
            | zero => exact hij rfl
            | succ j =>
              have hj' : j < ears'.length := by simpa using hj
              have he'_mem : ears'[j] ∈ ears' := List.getElem_mem hj'
              rcases ear_disj_or_eq_or_rev ears'[j] e hwj hwi with ⟨hu, hh⟩ | ⟨hu, hh⟩
              · exact (hpair_ne _ he'_mem).1 (Prod.ext hu hh)
              · exact (hpair_ne _ he'_mem).2 (Prod.ext hu hh)
          | succ i =>
            cases j with
            | zero =>
              have hi' : i < ears'.length := by simpa using hi
              have he'_mem : ears'[i] ∈ ears' := List.getElem_mem hi'
              rcases ear_disj_or_eq_or_rev ears'[i] e hwi hwj with ⟨hu, hh⟩ | ⟨hu, hh⟩
              · exact (hpair_ne _ he'_mem).1 (Prod.ext hu hh)
              · exact (hpair_ne _ he'_mem).2 (Prod.ext hu hh)
            | succ j =>
              exact hdisj' i j (by simpa using hi) (by simpa using hj) (by omega) w hwi hwj
        · intro i j hi hj hij
          have hmem_ne : ∀ e' ∈ ears',
              (e'.u, e'.verts.head e'.hne) ≠ p₁ ∧ (e'.u, e'.verts.head e'.hne) ≠ p₂ ∧
              (e'.z, e'.verts.getLast e'.hne) ≠ p₁ ∧ (e'.z, e'.verts.getLast e'.hne) ≠ p₂ := by
            intro e' he'
            obtain ⟨h1, h2⟩ := hmem' e' he'
            exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).1, (Finset.mem_erase.mp h1).1,
                   (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1, (Finset.mem_erase.mp h2).1⟩
          cases i with
          | zero =>
            cases j with
            | zero => exact False.elim (hij rfl)
            | succ j =>
              have hj' : j < ears'.length := by simpa using hj
              have h := hmem_ne ears'[j] (List.getElem_mem hj')
              exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
          | succ i =>
            cases j with
            | zero =>
              have hi' : i < ears'.length := by simpa using hi
              have h := hmem_ne ears'[i] (List.getElem_mem hi')
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
            | succ j =>
              exact hdiff' i j (by simpa using hi) (by simpa using hj) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hRne
        refine ⟨[], by simp [hRne], by simp, by simp [hRne], by simp, by simp⟩
  obtain ⟨ears, hlen, _, hcov, hdisj, hdiff⟩ :=
    peel (earHalfEdges G).card (earHalfEdges G) (Finset.Subset.refl _) (le_refl _)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e.hz, e.hdeg2 _ (List.getLast_mem e.hne)⟩,
        e.hadj_z.symm⟩)
  exact ⟨ears, hlen, hdisj, hcov, hdiff⟩
/-! ### Section 3: Universal `k = 2` Ear Usability & `EarBothUsable` Trichotomy -/

/-- If `w ∈ degTwoCore G` has `bestOutRank G p w = 3`, then BOTH of its `twoCore` neighbors have
`p.rank w · ≤ 2`. -/
private lemma rank_le_two_of_degTwo_bestOutRank_eq_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {w y : V} (hw : w ∈ degTwoCore G) (hb : bestOutRank G p w = 3)
    (hyC : y ∈ twoCore G) (hwy : G.Adj w y) : p.rank w y ≤ 2 := by
  classical
  by_contra hgt
  push_neg at hgt
  -- Count `twoCore` neighbors of `w` with rank `< 3`: at most `twoCoreDeg G w - 1 = 1` (since `y`
  -- has rank `≥ 3`).
  have hd2 : ((twoCore G).filter (G.Adj w)).card = 2 := (Finset.mem_filter.mp hw).2
  have hy_mem : y ∈ (twoCore G).filter (G.Adj w) := Finset.mem_filter.mpr ⟨hyC, hwy⟩
  let S12 : Finset V := Finset.univ.filter fun x ↦ G.Adj w x ∧ p.rank w x ≤ 2
  have hS12_sub_in : S12 ⊆ ((twoCore G).filter (G.Adj w)).erase y := by
    intro x hx
    obtain ⟨hwx, hrx⟩ := (Finset.mem_filter.mp hx).2
    have hxy : x ≠ y := fun h ↦ by subst h; omega
    have hxC : x ∈ twoCore G := by
      by_contra hxnot
      have hne : ((Finset.univ \ twoCore G).filter (G.Adj w)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩, hwx⟩⟩
      have hle : bestOutRank G p w ≤ p.rank w x := by
        unfold bestOutRank
        rw [dif_pos hne]
        exact ((Finset.exists_min_image _ (p.rank w) hne).choose_spec).2 x
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩, hwx⟩)
      omega
    exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_filter.mpr ⟨hxC, hwx⟩⟩
  have hS12_le1 : S12.card ≤ 1 := by
    have := Finset.card_le_card hS12_sub_in
    rw [Finset.card_erase_of_mem hy_mem, hd2] at this
    exact this
  -- Yet `G.degree w ≥ 2`, so ranks `1` and `2` are both realized by distinct neighbors of `w`!
  have hdeg_ge2 : 2 ≤ G.degree w := by
    have hsub : (twoCore G).filter (G.Adj w) ⊆ G.neighborFinset w := fun x hx ↦
      (SimpleGraph.mem_neighborFinset G w x).mpr (Finset.mem_filter.mp hx).2
    have := Finset.card_le_card hsub
    rw [hd2, SimpleGraph.card_neighborFinset_eq_degree] at this
    exact this
  have hex : ∀ r : ℕ, 1 ≤ r → r ≤ G.degree w → ∃ x : V, G.Adj w x ∧ p.rank w x = r := by
    intro r hr1 hr2
    have hbij : Set.BijOn (p.rank w) (G.neighborFinset w : Set V) (Set.Icc 1 (G.degree w)) := by
      refine ⟨fun x hx ↦ ⟨p.rank_pos w x ((SimpleGraph.mem_neighborFinset G w x).mp hx),
          p.rank_le w x ((SimpleGraph.mem_neighborFinset G w x).mp hx)⟩,
        fun x hx y hy h ↦ p.rank_inj w x y ((SimpleGraph.mem_neighborFinset G w x).mp hx)
          ((SimpleGraph.mem_neighborFinset G w y).mp hy) h, ?_⟩
      -- Surjectivity from injectivity on equal-cardinality finite sets!
      have hfin : (G.neighborFinset w).image (p.rank w) = Finset.Icc 1 (G.degree w) := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_Icc.mpr ⟨p.rank_pos w x ((SimpleGraph.mem_neighborFinset G w x).mp hx),
            p.rank_le w x ((SimpleGraph.mem_neighborFinset G w x).mp hx)⟩
        · rw [Finset.card_image_of_injOn (fun x hx y hy h ↦ p.rank_inj w x y
            ((SimpleGraph.mem_neighborFinset G w x).mp hx)
            ((SimpleGraph.mem_neighborFinset G w y).mp hy) h),
            SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]
          omega
      intro t ht
      have ht' : t ∈ (G.neighborFinset w).image (p.rank w) := by
        rw [hfin]; exact Finset.mem_Icc.mpr ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht'
      exact ⟨x, hx, rfl⟩
    obtain ⟨x, hx, hrx⟩ := hbij.2.2 ⟨hr1, hr2⟩
    exact ⟨x, (SimpleGraph.mem_neighborFinset G w x).mp hx, hrx⟩
  obtain ⟨x1, hx1a, hx1r⟩ := hex 1 (by omega) (by omega)
  obtain ⟨x2, hx2a, hx2r⟩ := hex 2 (by omega) (by omega)
  have hne12 : x1 ≠ x2 := fun h ↦ by subst h; omega
  have hsub2 : ({x1, x2} : Finset V) ⊆ S12 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1a, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2a, by omega⟩
  have hcard2 := Finset.card_le_card hsub2
  rw [Finset.card_pair hne12] at hcard2
  omega

/-- Every `w ∈ degTwoCore G` has `bestOutRank G p w ≤ 3`. -/
private lemma bestOutRank_le_three_of_degTwo {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {w : V} (hw : w ∈ degTwoCore G) : bestOutRank G p w ≤ 3 := by
  have h1 := bestOutRank_le_twoCoreDeg_add_one G p w
  have h2 : twoCoreDeg G w = 2 := (Finset.mem_filter.mp hw).2
  omega

/-- No internal edge of `e.verts` `2`-blocks `(μ, bestOutRank)`. -/
private def EarIntStable {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G)
    (e : Ear G) (μ : Matching V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < e.verts.length), μ.val e.verts[i] ≠ e.verts[i + 1] →
    ¬(p.rank e.verts[i] e.verts[i + 1] + 2 ≤ effRank p (bestOutRank G p) μ e.verts[i] ∧
      p.rank e.verts[i + 1] e.verts[i] + 2 ≤ effRank p (bestOutRank G p) μ e.verts[i + 1])

/-- Build the alternating matching pairing `(v_a, v_{a+1}), (v_{a+2}, v_{a+3}), ..., (v_{a+2k-2}, v_{a+2k-1})`
inside an ear `e`. -/
private lemma exists_pairSlice {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (a k : ℕ) (hk : a + 2 * k ≤ e.verts.length) :
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → ∃ j, a ≤ j ∧ j < a + 2 * k ∧ ∃ hj : j < e.verts.length, x = e.verts[j]) ∧
      (∀ (t : ℕ) (ht : t < k),
        μ.val (e.verts[a + 2 * t]'(by omega)) = e.verts[a + 2 * t + 1]'(by omega) ∧
        μ.val (e.verts[a + 2 * t + 1]'(by omega)) = e.verts[a + 2 * t]'(by omega)) := by
  induction k with
  | zero =>
    refine ⟨emptyMatching V, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h,
      fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩
  | succ k ih =>
    obtain ⟨μ, hacc, hsupp, hpair⟩ := ih (by omega)
    let x := e.verts[a + 2 * k]'(by omega)
    let y := e.verts[a + 2 * k + 1]'(by omega)
    have hxy : G.Adj x y := e.hchain (a + 2 * k) (by omega)
    have hfx : μ.val x = x := by
      by_contra hm
      obtain ⟨j, _, hj2, hj, heq⟩ := hsupp x hm
      have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq
      omega
    have hfy : μ.val y = y := by
      by_contra hm
      obtain ⟨j, _, hj2, hj, heq⟩ := hsupp y hm
      have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq
      omega
    let μ' := addEdgeSF μ (G.ne_of_adj hxy) hfx hfy
    refine ⟨μ', isAcceptable_addEdgeSF hacc hxy hfx hfy, ?_, ?_⟩
    · intro w hw
      by_cases hwx : w = x
      · exact ⟨a + 2 * k, by omega, by omega, by omega, hwx⟩
      by_cases hwy : w = y
      · exact ⟨a + 2 * k + 1, by omega, by omega, by omega, hwy⟩
      rw [addEdgeSF_other _ _ _ _ hwx hwy] at hw
      obtain ⟨j, hj1, hj2, hj, heq⟩ := hsupp w hw
      exact ⟨j, hj1, by omega, hj, heq⟩
    · intro t ht
      by_cases htk : t = k
      · subst htk
        exact ⟨addEdgeSF_left _ _ _ _, addEdgeSF_right _ _ _ _⟩
      · have hlt : t < k := by omega
        have h1 : e.verts[a + 2 * t]'(by omega) ≠ x := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have h2 : e.verts[a + 2 * t]'(by omega) ≠ y := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have h3 : e.verts[a + 2 * t + 1]'(by omega) ≠ x := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have h4 : e.verts[a + 2 * t + 1]'(by omega) ≠ y := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        rw [addEdgeSF_other _ _ _ _ h1 h2, addEdgeSF_other _ _ _ _ h3 h4]
        exact hpair t hlt

/-- **Template `(0, 1)` + `(0, 0)` Usability at `z` (`EarUsableAtZ`):**
`e` has both a `(0, 0)` internal matching and a `(0, 1)` matching (matching `z` to `verts.getLast`)
with zero internal `2`-blocking and `u_clean` (`effRank(v_0) < p.rank v_0 u + 2`). -/
private def EarUsableAtZ {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G)
    (e : Ear G) : Prop :=
  (∃ μ₀ : Matching V,
    IsAcceptable G μ₀ ∧
    (∀ x, μ₀.val x ≠ x → x ∈ e.verts) ∧
    EarIntStable p e μ₀ ∧
    effRank p (bestOutRank G p) μ₀ (e.verts.head e.hne) <
      p.rank (e.verts.head e.hne) e.u + 2) ∧
  (∃ μ₁ : Matching V,
    IsAcceptable G μ₁ ∧
    (∀ x, μ₁.val x ≠ x → x = e.z ∨ x ∈ e.verts) ∧
    μ₁.val e.z = e.verts.getLast e.hne ∧
    EarIntStable p e μ₁ ∧
    effRank p (bestOutRank G p) μ₁ (e.verts.head e.hne) <
      p.rank (e.verts.head e.hne) e.u + 2)

/-- **Mutual Usability (`EarBothUsable`):**
all four boundary configurations `(0,0)`, `(0,1)`, `(1,0)`, `(1,1)` exist with zero internal
`2`-blocking, and `(0,0)` is both `u_clean` and `z_clean`. -/
private def EarBothUsable {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G)
    (e : Ear G) : Prop :=
  2 ≤ e.verts.length ∧
  (∃ μ00 : Matching V,
    IsAcceptable G μ00 ∧ (∀ x, μ00.val x ≠ x → x ∈ e.verts) ∧ EarIntStable p e μ00 ∧
    effRank p (bestOutRank G p) μ00 (e.verts.head e.hne) <
      p.rank (e.verts.head e.hne) e.u + 2 ∧
    effRank p (bestOutRank G p) μ00 (e.verts.getLast e.hne) <
      p.rank (e.verts.getLast e.hne) e.z + 2) ∧
  (∃ μ01 : Matching V,
    IsAcceptable G μ01 ∧ (∀ x, μ01.val x ≠ x → x = e.z ∨ x ∈ e.verts) ∧
    μ01.val e.z = e.verts.getLast e.hne ∧ EarIntStable p e μ01) ∧
  (∃ μ10 : Matching V,
    IsAcceptable G μ10 ∧ (∀ x, μ10.val x ≠ x → x = e.u ∨ x ∈ e.verts) ∧
    μ10.val e.u = e.verts.head e.hne ∧ EarIntStable p e μ10) ∧
  (e.u ≠ e.z → ∃ μ11 : Matching V,
    IsAcceptable G μ11 ∧ (∀ x, μ11.val x ≠ x → x = e.u ∨ x = e.z ∨ x ∈ e.verts) ∧
    μ11.val e.u = e.verts.head e.hne ∧ μ11.val e.z = e.verts.getLast e.hne ∧
    EarIntStable p e μ11)

/-- **`Subcase 4.2` Forced-`u` Ear Extension (`exists_ear_match_u`):**
For EVERY ear `e` (with `e.u ≠ e.z`), matching `(e.u, v_0)` always extends to either `(1, 0)`
(`useZ = false`) or `(1, 1)` (`useZ = true`) with zero internal `2`-blocking. -/
private lemma exists_ear_match_u {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (huz : e.u ≠ e.z) :
    ∃ (useZ : Bool) (μ : Matching V),
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → x = e.u ∨ (useZ = true ∧ x = e.z) ∨ x ∈ e.verts) ∧
      μ.val e.u = e.verts.head e.hne ∧
      (useZ = true → μ.val e.z = e.verts.getLast e.hne) ∧
      (useZ = false → μ.val e.z = e.z) ∧
      EarIntStable p e μ := by
  classical
  -- Tail protection from index `a` (`0 ≤ a < r`) rightward, producing `effRank(v_a) ≤ 2`.
  have tail_prot : ∀ (d a : ℕ) (ha : a < e.verts.length), e.verts.length - a ≤ d →
      ∃ (useZ : Bool) (μ : Matching V),
        IsAcceptable G μ ∧
        (∀ x, μ.val x ≠ x → (useZ = true ∧ x = e.z) ∨
          ∃ j, a ≤ j ∧ ∃ hj : j < e.verts.length, x = e.verts[j]) ∧
        (useZ = true → μ.val e.z = e.verts.getLast e.hne) ∧
        (useZ = false → μ.val e.z = e.z) ∧
        (∀ (i : ℕ) (hi : i + 1 < e.verts.length), a ≤ i → μ.val e.verts[i] ≠ e.verts[i + 1] →
          ¬(p.rank e.verts[i] e.verts[i + 1] + 2 ≤ effRank p (bestOutRank G p) μ e.verts[i] ∧
            p.rank e.verts[i + 1] e.verts[i] + 2 ≤ effRank p (bestOutRank G p) μ e.verts[i + 1])) ∧
        effRank p (bestOutRank G p) μ e.verts[a] ≤ 2 := by
    intro d
    induction d with
    | zero => intro a ha hle; omega
    | succ d ih =>
      intro a ha hle
      by_cases hfw : bestOutRank G p e.verts[a] ≤ 2
      · -- Leave `v_a` fixed (`effRank ≤ 2`!) and run max mutual-top-`2` on `{v_{a+1}, ..., v_{r-1}}`.
        let W : Finset V := Finset.univ.filter fun w ↦
          ∃ j, a + 1 ≤ j ∧ ∃ hj : j < e.verts.length, w = e.verts[j]
        obtain ⟨μ₀, hacc₀, hsupp₀, hrk₀, hmax₀⟩ :=
          exists_max_good_in_cap p (bestOutRank G p) 2 W
        have hva_fix : μ₀.val e.verts[a] = e.verts[a] := by
          by_contra hm
          obtain ⟨j, hj1, _, heq⟩ := (Finset.mem_filter.mp (hsupp₀ _ hm)).2
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq
          omega
        have hz_fix : μ₀.val e.z = e.z := by
          by_contra hm
          obtain ⟨j, _, hj, heq⟩ := (Finset.mem_filter.mp (hsupp₀ _ hm)).2
          exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
            (heq ▸ e.hdeg2 _ (List.getElem_mem hj))
        refine ⟨false, μ₀, hacc₀, ?_, Bool.noConfusion, fun _ ↦ hz_fix, ?_, ?_⟩
        · intro x hx
          obtain ⟨j, hj1, hj, heq⟩ := (Finset.mem_filter.mp (hsupp₀ x hx)).2
          exact Or.inr ⟨j, by omega, hj, heq⟩
        · intro i hi hia _ ⟨h1, h2⟩
          by_cases hia_eq : i = a
          · subst hia_eq
            rw [effRank_eq_of_fix _ _ _ hva_fix] at h1
            have := p.rank_pos _ _ (e.hchain i hi)
            omega
          · have hiW : e.verts[i] ∈ W :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, by omega, rfl⟩
            have hi1W : e.verts[i + 1] ∈ W :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i + 1, by omega, hi, rfl⟩
            by_cases hm1 : μ₀.val e.verts[i] ≠ e.verts[i]
            · rw [effRank_eq_of_ne _ _ _ hm1] at h1
              have := (hrk₀ _ hm1).1; have := p.rank_pos _ _ (e.hchain i hi); omega
            by_cases hm2 : μ₀.val e.verts[i + 1] ≠ e.verts[i + 1]
            · rw [effRank_eq_of_ne _ _ _ hm2] at h2
              have := (hrk₀ _ hm2).1; have := p.rank_pos _ _ (e.hchain i hi).symm; omega
            push_neg at hm1 hm2
            rw [effRank_eq_of_fix _ _ _ hm1] at h1
            rw [effRank_eq_of_fix _ _ _ hm2] at h2
            have hb1 : bestOutRank G p e.verts[i] ≤ 3 :=
              bestOutRank_le_three_of_degTwo p (e.hdeg2 _ (List.getElem_mem _))
            have hb2 : bestOutRank G p e.verts[i + 1] ≤ 3 :=
              bestOutRank_le_three_of_degTwo p (e.hdeg2 _ (List.getElem_mem _))
            have hp1 := p.rank_pos _ _ (e.hchain i hi)
            have hp2 := p.rank_pos _ _ (e.hchain i hi).symm
            exact hmax₀ _ hiW _ hi1W hm1 hm2 (e.hchain i hi) (by omega) (by omega)
              ⟨by omega, by omega⟩
        · rw [effRank_eq_of_fix _ _ _ hva_fix]; exact hfw
      · -- `bestOutRank(v_a) = 3`!
        have hb3 : bestOutRank G p e.verts[a] = 3 := by
          have := bestOutRank_le_three_of_degTwo p (e.hdeg2 _ (List.getElem_mem ha)); omega
        by_cases hlast : a + 1 = e.verts.length
        · -- Base `a = r - 1`: match `(v_a, z)`!
          have hgl : e.verts.getLast e.hne = e.verts[a] := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have haz : G.Adj e.verts[a] e.z := hgl ▸ e.hadj_z
          let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj haz) rfl rfl
          have hrk : p.rank e.verts[a] e.z ≤ 2 :=
            rank_le_two_of_degTwo_bestOutRank_eq_three p (e.hdeg2 _ (List.getElem_mem ha))
              hb3 (Finset.mem_filter.mp e.hz).1 haz
          refine ⟨true, μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) haz rfl rfl,
            ?_, (fun _ ↦ by rw [hgl]; exact addEdgeSF_right _ _ _ _), Bool.noConfusion,
            (fun i hi hia _ _ ↦ by omega), ?_⟩
          · intro x hx
            by_cases hxa : x = e.verts[a]
            · exact Or.inr ⟨a, le_refl a, ha, hxa⟩
            by_cases hxz : x = e.z
            · exact Or.inl ⟨rfl, hxz⟩
            rw [addEdgeSF_other _ _ _ _ hxa hxz] at hx
            exact absurd rfl hx
          · rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj haz).symm),
                addEdgeSF_left]
            exact hrk
        · -- `a + 1 < r`: match `(v_a, v_{a+1})` (`p.rank v_a v_{a+1} ≤ 2`) and recurse on `a + 2`!
          have ha1 : a + 1 < e.verts.length := by omega
          have hadj_a : G.Adj e.verts[a] e.verts[a + 1] := e.hchain a ha1
          have hrk_a : p.rank e.verts[a] e.verts[a + 1] ≤ 2 :=
            rank_le_two_of_degTwo_bestOutRank_eq_three p (e.hdeg2 _ (List.getElem_mem ha))
              hb3 (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem ha1))).1 hadj_a
          by_cases ha2 : a + 2 < e.verts.length
          · obtain ⟨useZ, μ', hacc', hsupp', hzt', hzf', hstab', heff'⟩ :=
              ih (a + 2) ha2 (by omega)
            have hfa : μ'.val e.verts[a] = e.verts[a] := by
              by_contra hm
              rcases hsupp' _ hm with ⟨_, hz⟩ | ⟨j, hj1, _, heq⟩
              · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                  (hz ▸ e.hdeg2 _ (List.getElem_mem ha))
              · have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
            have hfa1 : μ'.val e.verts[a + 1] = e.verts[a + 1] := by
              by_contra hm
              rcases hsupp' _ hm with ⟨_, hz⟩ | ⟨j, hj1, _, heq⟩
              · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                  (hz ▸ e.hdeg2 _ (List.getElem_mem ha1))
              · have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
            have hza : e.z ≠ e.verts[a] := fun h ↦
              Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                (h ▸ e.hdeg2 _ (List.getElem_mem ha))
            have hza1 : e.z ≠ e.verts[a + 1] := fun h ↦
              Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                (h ▸ e.hdeg2 _ (List.getElem_mem ha1))
            let μ := addEdgeSF μ' (G.ne_of_adj hadj_a) hfa hfa1
            refine ⟨useZ, μ, isAcceptable_addEdgeSF hacc' hadj_a hfa hfa1, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              by_cases h1 : x = e.verts[a]
              · exact Or.inr ⟨a, le_refl a, ha, h1⟩
              by_cases h2 : x = e.verts[a + 1]
              · exact Or.inr ⟨a + 1, by omega, ha1, h2⟩
              rw [addEdgeSF_other _ _ _ _ h1 h2] at hx
              rcases hsupp' x hx with h | ⟨j, hj1, hj, heq⟩
              · exact Or.inl h
              · exact Or.inr ⟨j, by omega, hj, heq⟩
            · intro ht; rw [addEdgeSF_other _ _ _ _ hza hza1]; exact hzt' ht
            · intro hf; rw [addEdgeSF_other _ _ _ _ hza hza1]; exact hzf' hf
            · intro i hi hia hne ⟨h1, h2⟩
              by_cases hia0 : i = a
              · subst hia0; exact hne (addEdgeSF_left _ _ _ _)
              by_cases hia1 : i = a + 1
              · subst hia1
                have hne_a : e.verts[a + 2] ≠ e.verts[a] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have hne_a1 : e.verts[a + 2] ≠ e.verts[a + 1] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have heq2 : effRank p (bestOutRank G p) μ e.verts[a + 2] =
                    effRank p (bestOutRank G p) μ' e.verts[a + 2] := by
                  unfold effRank; rw [addEdgeSF_other _ _ _ _ hne_a hne_a1]
                rw [heq2] at h2
                have := p.rank_pos _ _ (e.hchain (a + 1) hi).symm
                omega
              · have hne1 : e.verts[i] ≠ e.verts[a] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have hne2 : e.verts[i] ≠ e.verts[a + 1] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have hne3 : e.verts[i + 1] ≠ e.verts[a] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have hne4 : e.verts[i + 1] ≠ e.verts[a + 1] := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
                have hμi : μ.val e.verts[i] = μ'.val e.verts[i] :=
                  addEdgeSF_other _ _ _ _ hne1 hne2
                have hμi1 : μ.val e.verts[i + 1] = μ'.val e.verts[i + 1] :=
                  addEdgeSF_other _ _ _ _ hne3 hne4
                have hei : effRank p (bestOutRank G p) μ e.verts[i] =
                    effRank p (bestOutRank G p) μ' e.verts[i] := by unfold effRank; rw [hμi]
                have hei1 : effRank p (bestOutRank G p) μ e.verts[i + 1] =
                    effRank p (bestOutRank G p) μ' e.verts[i + 1] := by unfold effRank; rw [hμi1]
                rw [hei] at h1; rw [hei1] at h2; rw [hμi] at hne
                exact hstab' i hi (by omega) hne ⟨h1, h2⟩
            · rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj_a).symm),
                  addEdgeSF_left]
              exact hrk_a
          · -- `a + 2 = r`, so `{v_a, v_{a+1}}` is the last edge!
            let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj_a) rfl rfl
            have hza : e.z ≠ e.verts[a] := fun h ↦
              Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                (h ▸ e.hdeg2 _ (List.getElem_mem ha))
            have hza1 : e.z ≠ e.verts[a + 1] := fun h ↦
              Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
                (h ▸ e.hdeg2 _ (List.getElem_mem ha1))
            refine ⟨false, μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj_a rfl rfl,
              ?_, Bool.noConfusion, fun _ ↦ addEdgeSF_other _ _ _ _ hza hza1, ?_, ?_⟩
            · intro x hx
              by_cases h1 : x = e.verts[a]
              · exact Or.inr ⟨a, le_refl a, ha, h1⟩
              by_cases h2 : x = e.verts[a + 1]
              · exact Or.inr ⟨a + 1, by omega, ha1, h2⟩
              rw [addEdgeSF_other _ _ _ _ h1 h2] at hx
              exact absurd rfl hx
            · intro i hi hia hne _
              have hia0 : i = a := by omega
              subst hia0; exact hne (addEdgeSF_left _ _ _ _)
            · rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj_a).symm),
                  addEdgeSF_left]
              exact hrk_a
  -- Now match `(e.u, v_0)` and attach `tail_prot 1` if `r ≥ 2`!
  by_cases hr1 : e.verts.length = 1
  · let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj e.hadj_u) rfl rfl
    have hzv0 : e.z ≠ e.verts.head e.hne := fun h ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
        (h ▸ e.hdeg2 _ (List.head_mem e.hne))
    refine ⟨false, μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) e.hadj_u rfl rfl,
      ?_, addEdgeSF_left _ _ _ _, Bool.noConfusion,
      fun _ ↦ addEdgeSF_other _ _ _ _ huz.symm hzv0, fun i hi _ _ ↦ by omega⟩
    intro x hx
    by_cases hxu : x = e.u
    · exact Or.inl hxu
    by_cases hxh : x = e.verts.head e.hne
    · exact Or.inr (Or.inr (hxh ▸ List.head_mem e.hne))
    rw [addEdgeSF_other _ _ _ _ hxu hxh] at hx; exact absurd rfl hx
  · have hr2 : 1 < e.verts.length := by
      have := List.length_pos_iff.mpr e.hne; omega
    obtain ⟨useZ, μ', hacc', hsupp', hzt', hzf', hstab', heff'⟩ :=
      tail_prot e.verts.length 1 hr2 (by omega)
    have hfu : μ'.val e.u = e.u := by
      by_contra hm
      rcases hsupp' _ hm with ⟨_, hz⟩ | ⟨j, _, hj, heq⟩
      · exact huz hz
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
          (heq ▸ e.hdeg2 _ (List.getElem_mem hj))
    have hfh : μ'.val (e.verts.head e.hne) = e.verts.head e.hne := by
      by_contra hm
      rcases hsupp' _ hm with ⟨_, hz⟩ | ⟨j, hj1, _, heq⟩
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
          (hz ▸ e.hdeg2 _ (List.head_mem e.hne))
      · rw [List.head_eq_getElem_zero] at heq
        have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
    have hzv0 : e.z ≠ e.verts.head e.hne := fun h ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
        (h ▸ e.hdeg2 _ (List.head_mem e.hne))
    let μ := addEdgeSF μ' (G.ne_of_adj e.hadj_u) hfu hfh
    refine ⟨useZ, μ, isAcceptable_addEdgeSF hacc' e.hadj_u hfu hfh, ?_,
      addEdgeSF_left _ _ _ _,
      fun ht ↦ by rw [addEdgeSF_other _ _ _ _ huz.symm hzv0]; exact hzt' ht,
      fun hf ↦ by rw [addEdgeSF_other _ _ _ _ huz.symm hzv0]; exact hzf' hf, ?_⟩
    · intro x hx
      by_cases hxu : x = e.u
      · exact Or.inl hxu
      by_cases hxh : x = e.verts.head e.hne
      · exact Or.inr (Or.inr (hxh ▸ List.head_mem e.hne))
      rw [addEdgeSF_other _ _ _ _ hxu hxh] at hx
      rcases hsupp' x hx with h | ⟨j, _, hj, heq⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (heq ▸ List.getElem_mem hj))
    · intro i hi hne ⟨h1, h2⟩
      cases i with
      | zero =>
        have hv1u : e.verts[1] ≠ e.u := fun h ↦
          Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
            (h ▸ e.hdeg2 _ (List.getElem_mem hi))
        have hv10 : e.verts[1] ≠ e.verts.head e.hne := fun h ↦ by
          rw [List.head_eq_getElem_zero] at h
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have heq1 : effRank p (bestOutRank G p) μ e.verts[1] =
            effRank p (bestOutRank G p) μ' e.verts[1] := by
          unfold effRank; rw [addEdgeSF_other _ _ _ _ hv1u hv10]
        rw [heq1] at h2
        have := p.rank_pos _ _ (e.hchain 0 hi).symm
        omega
      | succ i =>
        have hne1 : e.verts[i + 1] ≠ e.u := fun h ↦
          Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
            (h ▸ e.hdeg2 _ (List.getElem_mem (by omega)))
        have hne2 : e.verts[i + 1] ≠ e.verts.head e.hne := fun h ↦ by
          rw [List.head_eq_getElem_zero] at h
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have hne3 : e.verts[i + 2] ≠ e.u := fun h ↦
          Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
            (h ▸ e.hdeg2 _ (List.getElem_mem hi))
        have hne4 : e.verts[i + 2] ≠ e.verts.head e.hne := fun h ↦ by
          rw [List.head_eq_getElem_zero] at h
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega
        have hμi : μ.val e.verts[i + 1] = μ'.val e.verts[i + 1] :=
          addEdgeSF_other _ _ _ _ hne1 hne2
        have hμi1 : μ.val e.verts[i + 2] = μ'.val e.verts[i + 2] :=
          addEdgeSF_other _ _ _ _ hne3 hne4
        have hei : effRank p (bestOutRank G p) μ e.verts[i + 1] =
            effRank p (bestOutRank G p) μ' e.verts[i + 1] := by unfold effRank; rw [hμi]
        have hei1 : effRank p (bestOutRank G p) μ e.verts[i + 2] =
            effRank p (bestOutRank G p) μ' e.verts[i + 2] := by unfold effRank; rw [hμi1]
        rw [hei] at h1; rw [hei1] at h2; rw [hμi] at hne
        exact hstab' (i + 1) hi (by omega) hne ⟨h1, h2⟩
/-! ### Section 3b: Finite-Automaton Proof of Universal Ear Usability -/

/-- Exact 4-bit behavioral classification of an internal ear vertex `v_i` with left neighbor `L`,
right neighbor `R`, and `b = bestOutRank(v_i) ≤ 3`:
- `blF`: `b ≥ rL + 2` (so `b = 3, rL = 1, rR = 2`)
- `brF`: `b ≥ rR + 2` (so `b = 3, rL = 2, rR = 1`)
- `lrF`: `b < rL + 2, b < rR + 2, rL ≥ rR + 2`
- `rlF`: `b < rL + 2, b < rR + 2, rR ≥ rL + 2`
- `all`: all four inequalities `b < rL + 2, b < rR + 2, rL < rR + 2, rR < rL + 2` hold. -/
private inductive EarVType : Type
  | blF | brF | lrF | rlF | all
  deriving DecidableEq, Repr

private def EarVType.rev : EarVType → EarVType
  | .blF => .brF
  | .brF => .blF
  | .lrF => .rlF
  | .rlF => .lrF
  | .all => .all

private def EarVType.bl : EarVType → Bool | .blF => false | _ => true
private def EarVType.br : EarVType → Bool | .brF => false | _ => true
private def EarVType.lr : EarVType → Bool | .lrF => false | _ => true
private def EarVType.rl : EarVType → Bool | .rlF => false | _ => true

private def EarVType.revWord (w : List EarVType) : List EarVType :=
  (w.map EarVType.rev).reverse

/-- The 5 reachable 3-bit DP states `(A, B, C)` along an ear prefix. -/
private inductive EarSt : Type
  | FFT | FTF | FTT | TTF | TTT
  deriving DecidableEq, Repr

private def EarSt.A : EarSt → Bool | .TTF | .TTT => true | _ => false
private def EarSt.B : EarSt → Bool | .FFT => false | _ => true
private def EarSt.C : EarSt → Bool | .FFT | .FTT | .TTT => true | _ => false
private def EarSt.isOk (s : EarSt) : Bool := s.B && s.C

private def EarSt.ofABC (a b c : Bool) : EarSt :=
  match a, b, c with
  | false, false, true  => .FFT
  | false, true,  false => .FTF
  | false, true,  true  => .FTT
  | true,  true,  false => .TTF
  | true,  true,  true  => .TTT
  | _,     _,     _     => .FFT -- unreachable

private def earDPInit (t : EarVType) : EarSt :=
  EarSt.ofABC (t.bl && t.br) t.bl t.rl

private def earDPStep (s : EarSt) (t : EarVType) : EarSt :=
  let unm := s.A || (s.B && t.bl)
  let ml  := s.C
  EarSt.ofABC ((unm && t.br) || (ml && t.lr)) (unm || ml) (s.A || (s.B && t.rl))

private lemma earDPInit_A (t : EarVType) : (earDPInit t).A = (t.bl && t.br) := by
  cases t <;> rfl
private lemma earDPInit_B (t : EarVType) : (earDPInit t).B = t.bl := by
  cases t <;> rfl
private lemma earDPInit_C (t : EarVType) : (earDPInit t).C = t.rl := by
  cases t <;> rfl

private lemma earDPStep_A (s : EarSt) (t : EarVType) :
    (earDPStep s t).A = (((s.A || (s.B && t.bl)) && t.br) || (s.C && t.lr)) := by
  cases s <;> cases t <;> rfl
private lemma earDPStep_B (s : EarSt) (t : EarVType) :
    (earDPStep s t).B = ((s.A || (s.B && t.bl)) || s.C) := by
  cases s <;> cases t <;> rfl
private lemma earDPStep_C (s : EarSt) (t : EarVType) :
    (earDPStep s t).C = (s.A || (s.B && t.rl)) := by
  cases s <;> cases t <;> rfl

private def earDPRun : (w : List EarVType) → w ≠ [] → EarSt
  | [t], _ => earDPInit t
  | t :: u :: rest, _ => (u :: rest).foldl earDPStep (earDPInit t)

private lemma earDPRun_snoc (w : List EarVType) (hw : w ≠ []) (t : EarVType) :
    earDPRun (w ++ [t]) (by simp) = earDPStep (earDPRun w hw) t := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b r =>
      simp [earDPRun, List.foldl_append]

private lemma earDPRun_cons_foldl (t : EarVType) (l : List EarVType) :
    earDPRun (t :: l) (List.cons_ne_nil _ _) = l.foldl earDPStep (earDPInit t) := by
  cases l <;> rfl

/-- Collapsed forward + reverse product state `(sf, srOk, okf)` for tracking both `w` and
`revWord w` simultaneously in a single left-to-right pass. -/
private structure EarProdSt where
  sf    : EarSt
  srOk  : Bool
  okFFT : Bool
  okFTF : Bool
  okFTT : Bool
  okTTF : Bool
  okTTT : Bool
  deriving DecidableEq

private def EarProdSt.eval (p : EarProdSt) : EarSt → Bool
  | .FFT => p.okFFT
  | .FTF => p.okFTF
  | .FTT => p.okFTT
  | .TTF => p.okTTF
  | .TTT => p.okTTT

private def EarProdSt.isOk (p : EarProdSt) : Bool := p.sf.isOk || p.srOk

private def earProdInit (t : EarVType) : EarProdSt :=
  let tr := t.rev
  ⟨earDPInit t, (earDPInit tr).isOk,
   (earDPStep .FFT tr).isOk, (earDPStep .FTF tr).isOk, (earDPStep .FTT tr).isOk,
   (earDPStep .TTF tr).isOk, (earDPStep .TTT tr).isOk⟩

private def earProdStep (p : EarProdSt) (t : EarVType) : EarProdSt :=
  let tr := t.rev
  ⟨earDPStep p.sf t, p.eval (earDPInit tr),
   p.eval (earDPStep .FFT tr), p.eval (earDPStep .FTF tr), p.eval (earDPStep .FTT tr),
   p.eval (earDPStep .TTF tr), p.eval (earDPStep .TTT tr)⟩

private def earProdRun : (w : List EarVType) → w ≠ [] → EarProdSt
  | [t], _ => earProdInit t
  | t :: u :: rest, _ => (u :: rest).foldl earProdStep (earProdInit t)

private lemma earProdRun_snoc (w : List EarVType) (hw : w ≠ []) (t : EarVType) :
    earProdRun (w ++ [t]) (by simp) = earProdStep (earProdRun w hw) t := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b r => simp [earProdRun, List.foldl_append]

private lemma earProdRun_spec (w : List EarVType) (hw : w ≠ []) :
    (earProdRun w hw).sf = earDPRun w hw ∧
    (earProdRun w hw).srOk = (earDPRun (EarVType.revWord w) (by simp [EarVType.revWord, hw])).isOk ∧
    ∀ s : EarSt, (earProdRun w hw).eval s =
      ((EarVType.revWord w).foldl earDPStep s).isOk := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton w t ih =>
    cases w with
    | nil =>
      refine ⟨rfl, rfl, fun s ↦ by cases s <;> rfl⟩
    | cons a l =>
      have hne : a :: l ≠ [] := List.cons_ne_nil _ _
      obtain ⟨hsf, _, heval⟩ := ih hne
      rw [earProdRun_snoc _ hne t, earDPRun_snoc _ hne t]
      have hrev : EarVType.revWord ((a :: l) ++ [t]) = t.rev :: EarVType.revWord (a :: l) := by
        simp [EarVType.revWord]
      refine ⟨by simp [earProdStep, hsf], ?_, ?_⟩
      · simp only [earProdStep, hrev, earDPRun_cons_foldl]
        exact heval (earDPInit t.rev)
      · intro s
        simp only [hrev, List.foldl_cons]
        have hstep : (earProdStep (earProdRun (a :: l) hne) t).eval s =
            (earProdRun (a :: l) hne).eval (earDPStep s t.rev) := by
          cases s <;> rfl
        rw [hstep]
        exact heval (earDPStep s t.rev)

private def R1List : List EarProdSt := [
  ⟨.FFT, true, false, true, true, true, true⟩,
  ⟨.FTT, false, false, false, true, true, true⟩,
  ⟨.TTF, true, false, true, true, true, true⟩,
  ⟨.TTT, false, false, false, false, true, true⟩,
  ⟨.TTT, true, false, true, true, true, true⟩,
]

private def R2List : List EarProdSt := [
  ⟨.FTF, true, true, true, true, true, true⟩,
  ⟨.FTT, false, true, false, true, true, true⟩,
  ⟨.TTF, false, true, false, true, true, true⟩,
  ⟨.TTF, true, false, true, true, true, true⟩,
  ⟨.TTF, true, true, true, true, true, true⟩,
  ⟨.TTT, false, true, false, true, false, true⟩,
  ⟨.TTT, false, true, false, true, true, true⟩,
  ⟨.TTT, true, false, true, true, true, true⟩,
  ⟨.TTT, true, true, true, true, true, true⟩,
]

private def R3List : List EarProdSt := [
  ⟨.FFT, true, true, true, true, true, true⟩,
  ⟨.FTF, true, true, true, true, true, true⟩,
  ⟨.FTT, false, true, false, true, true, true⟩,
  ⟨.FTT, true, true, true, true, true, true⟩,
  ⟨.TTF, true, false, true, true, true, true⟩,
  ⟨.TTF, true, true, true, true, true, true⟩,
  ⟨.TTT, false, false, false, false, true, true⟩,
  ⟨.TTT, false, true, false, true, false, true⟩,
  ⟨.TTT, false, true, false, true, true, true⟩,
  ⟨.TTT, true, false, true, true, true, true⟩,
  ⟨.TTT, true, true, true, true, true, true⟩,
]

private lemma earProdInit_mem_R1 (t : EarVType) : earProdInit t ∈ R1List := by
  cases t <;> decide

private lemma earProdStep_R1_to_R2 :
    ∀ p ∈ R1List, ∀ t : EarVType, earProdStep p t ∈ R2List := by
  intro p hp t
  simp only [R1List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> cases t <;> decide

private lemma earProdStep_R2_to_R3 :
    ∀ p ∈ R2List, ∀ t : EarVType, earProdStep p t ∈ R3List := by
  intro p hp t
  simp only [R2List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases t <;> decide

private lemma earProdStep_R3_to_R3 :
    ∀ p ∈ R3List, ∀ t : EarVType, earProdStep p t ∈ R3List := by
  intro p hp t
  simp only [R3List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases t <;> decide

private lemma R1List_isOk : ∀ p ∈ R1List, p.isOk = true := by
  intro p hp
  simp only [R1List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma R3List_isOk : ∀ p ∈ R3List, p.isOk = true := by
  intro p hp
  simp only [R3List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma earProd_len2_ok_or_bad (t1 t2 : EarVType) :
    (earProdStep (earProdInit t1) t2).isOk = true ∨ (t1 = .blF ∧ t2 = .brF) := by
  cases t1 <;> cases t2 <;> decide

/-- **Pure Finite-Automaton Ear Dichotomy (for arbitrary length `≥ 1`):**
Every non-empty word `w : List EarVType` is accepted forward (`(earDPRun w).isOk = true`),
or accepted in reverse (`(earDPRun (revWord w)).isOk = true`), or `w = [.blF, .brF]`. -/
private theorem earDP_fwd_or_rev_or_bad2 (w : List EarVType) (hw : w ≠ []) :
    (earDPRun w hw).isOk = true ∨
    (earDPRun (EarVType.revWord w) (by simp [EarVType.revWord, hw])).isOk = true ∨
    w = [.blF, .brF] := by
  have hok_imp : (earProdRun w hw).isOk = true →
      (earDPRun w hw).isOk = true ∨
      (earDPRun (EarVType.revWord w) (by simp [EarVType.revWord, hw])).isOk = true := by
    intro h
    obtain ⟨hsf, hsr, _⟩ := earProdRun_spec w hw
    simp only [EarProdSt.isOk, hsf, hsr, Bool.or_eq_true] at h
    exact h
  match w with
  | [t1] =>
    exact (hok_imp (R1List_isOk _ (earProdInit_mem_R1 t1))).imp_right Or.inl
  | [t1, t2] =>
    rcases earProd_len2_ok_or_bad t1 t2 with h | ⟨rfl, rfl⟩
    · exact (hok_imp h).imp_right Or.inl
    · exact Or.inr (Or.inr rfl)
  | t1 :: t2 :: t3 :: rest =>
    have hmem : (t2 :: t3 :: rest).foldl earProdStep (earProdInit t1) ∈ R3List := by
      have h2 : earProdStep (earProdInit t1) t2 ∈ R2List :=
        earProdStep_R1_to_R2 _ (earProdInit_mem_R1 t1) t2
      have h3 : earProdStep (earProdStep (earProdInit t1) t2) t3 ∈ R3List :=
        earProdStep_R2_to_R3 _ h2 t3
      change rest.foldl earProdStep (earProdStep (earProdStep (earProdInit t1) t2) t3) ∈ R3List
      have hfold : ∀ (l : List EarVType) (init : EarProdSt),
          init ∈ R3List → l.foldl earProdStep init ∈ R3List := by
        intro l
        induction l with
        | nil => intro init h; exact h
        | cons a l ih => intro init h; exact ih _ (earProdStep_R3_to_R3 _ h a)
      exact hfold rest _ h3
    exact (hok_imp (R3List_isOk _ hmem)).imp_right Or.inl
/-- Left neighbor of `e.verts[i]` along the ear `e` (`e.u` when `i = 0`, `e.verts[i - 1]` when `i > 0`). -/
private def earLeftNbr {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : V :=
  if i = 0 then e.u else e.verts[i - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi)

/-- Right neighbor of `e.verts[i]` along the ear `e` (`e.verts[i + 1]` when `i + 1 < r`, `e.z` when `i + 1 = r`). -/
private def earRightNbr {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (_hi : i < e.verts.length) : V :=
  if h1 : i + 1 < e.verts.length then e.verts[i + 1]'h1 else e.z

private lemma earLeftNbr_adj {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : G.Adj e.verts[i] (earLeftNbr e i hi) := by
  unfold earLeftNbr
  split_ifs with h0
  · subst h0
    have := e.hadj_u
    rw [List.head_eq_getElem_zero] at this
    exact this.symm
  · have hstep := e.hchain (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simp only [hidx] at hstep
    exact hstep.symm

private lemma earRightNbr_adj {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : G.Adj e.verts[i] (earRightNbr e i hi) := by
  unfold earRightNbr
  split_ifs with h1
  · exact e.hchain i h1
  · have hlast : e.verts.getLast e.hne = e.verts[i] := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    exact hlast ▸ e.hadj_z

private lemma earLeftNbr_mem_twoCore {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : earLeftNbr e i hi ∈ twoCore G := by
  unfold earLeftNbr
  split_ifs with h0
  · exact (Finset.mem_filter.mp e.hu).1
  · exact (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem _))).1

private lemma earRightNbr_mem_twoCore {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : earRightNbr e i hi ∈ twoCore G := by
  unfold earRightNbr
  split_ifs with h1
  · exact (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem _))).1
  · exact (Finset.mem_filter.mp e.hz).1

private lemma earLeftNbr_ne_earRightNbr {G : SimpleGraph V} [DecidableRel G.Adj] (e : Ear G)
    (i : ℕ) (hi : i < e.verts.length) : earLeftNbr e i hi ≠ earRightNbr e i hi := by
  unfold earLeftNbr earRightNbr
  split_ifs with h0 h1 h1
  · intro h
    exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
      (h ▸ e.hdeg2 _ (List.getElem_mem _))
  · exact e.hvalid_len1 (by omega)
  · intro h
    have := (List.Nodup.getElem_inj_iff e.hnodup).mp h
    omega
  · intro h
    exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
      (h ▸ e.hdeg2 _ (List.getElem_mem _))

/-- Exact `EarVType` of vertex `e.verts[i]` along ear `e`. -/
private noncomputable def earVTypeOf {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (i : ℕ) (hi : i < e.verts.length) : EarVType :=
  let v := e.verts[i]
  let rL := p.rank v (earLeftNbr e i hi)
  let rR := p.rank v (earRightNbr e i hi)
  let b := bestOutRank G p v
  if ¬(b < rL + 2) then .blF
  else if ¬(b < rR + 2) then .brF
  else if ¬(rL < rR + 2) then .lrF
  else if ¬(rR < rL + 2) then .rlF
  else .all

private lemma earVTypeOf_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (i : ℕ) (hi : i < e.verts.length) :
    let t := earVTypeOf p e i hi
    let v := e.verts[i]
    let rL := p.rank v (earLeftNbr e i hi)
    let rR := p.rank v (earRightNbr e i hi)
    let b := bestOutRank G p v
    (t.bl = true ↔ b < rL + 2) ∧
    (t.br = true ↔ b < rR + 2) ∧
    (t.lr = true ↔ rL < rR + 2) ∧
    (t.rl = true ↔ rR < rL + 2) := by
  unfold earVTypeOf
  dsimp only
  have hdeg2 : e.verts[i] ∈ degTwoCore G := e.hdeg2 _ (List.getElem_mem hi)
  have hb3 : bestOutRank G p e.verts[i] ≤ 3 := bestOutRank_le_three_of_degTwo p hdeg2
  have hrL_pos : 1 ≤ p.rank e.verts[i] (earLeftNbr e i hi) :=
    p.rank_pos _ _ (earLeftNbr_adj e i hi)
  have hrR_pos : 1 ≤ p.rank e.verts[i] (earRightNbr e i hi) :=
    p.rank_pos _ _ (earRightNbr_adj e i hi)
  have hr_ne : p.rank e.verts[i] (earLeftNbr e i hi) ≠ p.rank e.verts[i] (earRightNbr e i hi) :=
    fun h ↦ earLeftNbr_ne_earRightNbr e i hi
      (p.rank_inj _ _ _ (earLeftNbr_adj e i hi) (earRightNbr_adj e i hi) h)
  have hb3_imp : bestOutRank G p e.verts[i] = 3 →
      p.rank e.verts[i] (earLeftNbr e i hi) ≤ 2 ∧
      p.rank e.verts[i] (earRightNbr e i hi) ≤ 2 := fun h3 ↦
    ⟨rank_le_two_of_degTwo_bestOutRank_eq_three p hdeg2 h3
       (earLeftNbr_mem_twoCore e i hi) (earLeftNbr_adj e i hi),
     rank_le_two_of_degTwo_bestOutRank_eq_three p hdeg2 h3
       (earRightNbr_mem_twoCore e i hi) (earRightNbr_adj e i hi)⟩
  by_cases h1 : ¬(bestOutRank G p e.verts[i] < p.rank e.verts[i] (earLeftNbr e i hi) + 2)
  · simp only [if_pos h1]
    have ⟨hL2, hR2⟩ := hb3_imp (by omega)
    exact ⟨by simp [EarVType.bl]; omega, by simp [EarVType.br]; omega,
           by simp [EarVType.lr]; omega, by simp [EarVType.rl]; omega⟩
  simp only [if_neg h1]
  by_cases h2 : ¬(bestOutRank G p e.verts[i] < p.rank e.verts[i] (earRightNbr e i hi) + 2)
  · simp only [if_pos h2]
    have ⟨hL2, hR2⟩ := hb3_imp (by omega)
    exact ⟨by simp [EarVType.bl]; omega, by simp [EarVType.br]; omega,
           by simp [EarVType.lr]; omega, by simp [EarVType.rl]; omega⟩
  simp only [if_neg h2]
  by_cases h3 : ¬(p.rank e.verts[i] (earLeftNbr e i hi) < p.rank e.verts[i] (earRightNbr e i hi) + 2)
  · simp only [if_pos h3]
    exact ⟨by simp [EarVType.bl]; omega, by simp [EarVType.br]; omega,
           by simp [EarVType.lr]; omega, by simp [EarVType.rl]; omega⟩
  simp only [if_neg h3]
  by_cases h4 : ¬(p.rank e.verts[i] (earRightNbr e i hi) < p.rank e.verts[i] (earLeftNbr e i hi) + 2)
  · simp only [if_pos h4]
    exact ⟨by simp [EarVType.bl]; omega, by simp [EarVType.br]; omega,
           by simp [EarVType.lr]; omega, by simp [EarVType.rl]; omega⟩
  simp only [if_neg h4]
  exact ⟨by simp [EarVType.bl]; omega, by simp [EarVType.br]; omega,
         by simp [EarVType.lr]; omega, by simp [EarVType.rl]; omega⟩

private lemma earVTypeOf_reverse {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (i : ℕ) (hi : i < e.verts.length) :
    earVTypeOf p e.reverse i (by simp [Ear.reverse]; exact hi) =
      (earVTypeOf p e (e.verts.length - 1 - i) (by omega)).rev := by
  have hi' : i < e.reverse.verts.length := by simp [Ear.reverse]; exact hi
  have hj : e.verts.length - 1 - i < e.verts.length := by omega
  have hv : e.reverse.verts[i]'hi' = e.verts[e.verts.length - 1 - i]'hj := by
    simp [Ear.reverse, List.getElem_reverse]
  have hL : earLeftNbr e.reverse i hi' = earRightNbr e (e.verts.length - 1 - i) hj := by
    unfold earLeftNbr earRightNbr
    split_ifs with h0 h1 h1
    · omega
    · rfl
    · simp only [Ear.reverse, List.getElem_reverse]
      congr 1; omega
    · omega
  have hR : earRightNbr e.reverse i hi' = earLeftNbr e (e.verts.length - 1 - i) hj := by
    unfold earLeftNbr earRightNbr
    split_ifs with h1 h0 h0
    · simp only [Ear.reverse, List.length_reverse] at h1; omega
    · simp only [Ear.reverse, List.getElem_reverse]
      congr 1
    · rfl
    · simp only [Ear.reverse, List.length_reverse] at h1; omega
  have hs1 := earVTypeOf_spec p e.reverse i hi'
  have hs2 := earVTypeOf_spec p e (e.verts.length - 1 - i) hj
  dsimp only at hs1 hs2
  rw [hv, hL, hR] at hs1
  have hbl : (earVTypeOf p e.reverse i hi').bl = (earVTypeOf p e (e.verts.length - 1 - i) hj).rev.bl := by
    apply Bool.eq_iff_iff.mpr
    rw [hs1.1]
    have : ∀ t : EarVType, t.rev.bl = t.br := fun t ↦ by cases t <;> rfl
    rw [this, hs2.2.1]
  have hbr : (earVTypeOf p e.reverse i hi').br = (earVTypeOf p e (e.verts.length - 1 - i) hj).rev.br := by
    apply Bool.eq_iff_iff.mpr
    rw [hs1.2.1]
    have : ∀ t : EarVType, t.rev.br = t.bl := fun t ↦ by cases t <;> rfl
    rw [this, hs2.1]
  have hlr : (earVTypeOf p e.reverse i hi').lr = (earVTypeOf p e (e.verts.length - 1 - i) hj).rev.lr := by
    apply Bool.eq_iff_iff.mpr
    rw [hs1.2.2.1]
    have : ∀ t : EarVType, t.rev.lr = t.rl := fun t ↦ by cases t <;> rfl
    rw [this, hs2.2.2.2]
  have hrl : (earVTypeOf p e.reverse i hi').rl = (earVTypeOf p e (e.verts.length - 1 - i) hj).rev.rl := by
    apply Bool.eq_iff_iff.mpr
    rw [hs1.2.2.2]
    have : ∀ t : EarVType, t.rev.rl = t.lr := fun t ↦ by cases t <;> rfl
    rw [this, hs2.2.2.1]
  revert hbl hbr hlr hrl
  generalize earVTypeOf p e.reverse i hi' = t1
  generalize (earVTypeOf p e (e.verts.length - 1 - i) hj).rev = t2
  cases t1 <;> cases t2 <;> simp [EarVType.bl, EarVType.br, EarVType.lr, EarVType.rl]

/-- The word of `EarVType`s along an ear `e`. -/
private noncomputable def earWord {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) : List EarVType :=
  List.ofFn fun i : Fin e.verts.length ↦ earVTypeOf p e i.1 i.2

private lemma earWord_length {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) : (earWord p e).length = e.verts.length := by
  simp [earWord]

private lemma earWord_ne_nil {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) : earWord p e ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [earWord_length] at this
  exact e.hne (List.eq_nil_of_length_eq_zero this)

private lemma earWord_reverse {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) :
    earWord p e.reverse = EarVType.revWord (earWord p e) := by
  apply List.ext_getElem
  · simp [earWord, EarVType.revWord, Ear.reverse]
  · intro i hi1 hi2
    simp only [earWord, EarVType.revWord, List.getElem_ofFn, List.getElem_reverse,
      List.getElem_map, List.length_map, List.length_ofFn]
    exact earVTypeOf_reverse p e i (by simp [earWord, Ear.reverse] at hi1; exact hi1)
/-- Prefix matching predicate on `{e.verts[0], ..., e.verts[m]}` (`u_clean`, no internal `2`-blocking). -/
private def EarPrefixGood {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G)
    (e : Ear G) (m : ℕ) (hm : m < e.verts.length) (μ : Matching V) : Prop :=
  IsAcceptable G μ ∧
  (∀ x, μ.val x ≠ x → ∃ j, j ≤ m ∧ ∃ hj : j < e.verts.length, x = e.verts[j]) ∧
  (∀ (i : ℕ) (hi : i + 1 ≤ m), μ.val (e.verts[i]'(by omega)) ≠ e.verts[i + 1]'(by omega) →
    ¬(p.rank (e.verts[i]'(by omega)) (e.verts[i + 1]'(by omega)) + 2 ≤
        effRank p (bestOutRank G p) μ (e.verts[i]'(by omega)) ∧
      p.rank (e.verts[i + 1]'(by omega)) (e.verts[i]'(by omega)) + 2 ≤
        effRank p (bestOutRank G p) μ (e.verts[i + 1]'(by omega)))) ∧
  effRank p (bestOutRank G p) μ (e.verts.head e.hne) <
    p.rank (e.verts.head e.hne) e.u + 2

/-- Prefix predicate for `C(m)`: matching on `{e.verts[0], ..., e.verts[m - 1]}` ready to pair
`e.verts[m]` with `earRightNbr e m hm`. -/
private def EarPrefixC {G : SimpleGraph V} [DecidableRel G.Adj] (p : GraphProfile G)
    (e : Ear G) (m : ℕ) (hm : m < e.verts.length) : Prop :=
  if h0 : m = 0 then
    p.rank (e.verts[0]'(by omega)) (earRightNbr e 0 (by omega)) <
      p.rank (e.verts[0]'(by omega)) e.u + 2
  else
    ∃ μ : Matching V,
      EarPrefixGood p e (m - 1) (by omega) μ ∧
      (effRank p (bestOutRank G p) μ (e.verts[m - 1]'(by omega)) <
          p.rank (e.verts[m - 1]'(by omega)) (e.verts[m]'hm) + 2 ∨
       p.rank (e.verts[m]'hm) (earRightNbr e m hm) <
          p.rank (e.verts[m]'hm) (e.verts[m - 1]'(by omega)) + 2)

/-- **Soundness of the 3-bit DP along prefixes of `earWord p e`:**
for every `m < e.verts.length`, letting `st = earDPRun ((earWord p e).take (m + 1))`:
- `st.A = true` yields an `EarPrefixGood p e m` matching with `effRank(v_m) < p.rank v_m (right m) + 2`;
- `st.B = true` yields an `EarPrefixGood p e m` matching;
- `st.C = true` yields `EarPrefixC p e m hm`. -/
private lemma earDP_sound {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (m : ℕ) (hm : m < e.verts.length) :
    let pref := (earWord p e).take (m + 1)
    let hne : pref ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, earWord_length, List.length_nil] at this
      omega
    let st := earDPRun pref hne
    (st.A = true → ∃ μ, EarPrefixGood p e m hm μ ∧
      effRank p (bestOutRank G p) μ (e.verts[m]'hm) <
        p.rank (e.verts[m]'hm) (earRightNbr e m hm) + 2) ∧
    (st.B = true → ∃ μ, EarPrefixGood p e m hm μ) ∧
    (st.C = true → EarPrefixC p e m hm) := by
  induction m with
  | zero =>
    dsimp only
    have htake : (earWord p e).take 1 = [earVTypeOf p e 0 hm] := by
      apply List.ext_getElem
      · simp [earWord_length]; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; exact hi2
        subst hi0; simp [earWord]
    have hne1 : (earWord p e).take 1 ≠ [] := by rw [htake]; exact List.cons_ne_nil _ _
    have hst : earDPRun ((earWord p e).take 1) hne1 = earDPInit (earVTypeOf p e 0 hm) := by
      revert hne1; rw [htake]; intro _; rfl
    have hsp := earVTypeOf_spec p e 0 hm
    dsimp only at hsp
    have hL0 : earLeftNbr e 0 hm = e.u := by simp [earLeftNbr]
    have hhd : e.verts.head e.hne = e.verts[0]'hm := List.head_eq_getElem_zero e.hne
    rw [hst, earDPInit_A, earDPInit_B, earDPInit_C]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp only [Bool.and_eq_true] at h
      have hbl := hsp.1.mp h.1
      have hbr := hsp.2.1.mp h.2
      rw [hL0] at hbl
      refine ⟨emptyMatching V, ⟨isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h,
        fun i hi ↦ by omega, ?_⟩, ?_⟩
      · rw [effRank_eq_of_fix _ _ _ rfl, hhd]; exact hbl
      · rw [effRank_eq_of_fix _ _ _ rfl]; exact hbr
    · intro h
      have hbl := hsp.1.mp h
      rw [hL0] at hbl
      refine ⟨emptyMatching V, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h,
        fun i hi ↦ by omega, ?_⟩
      rw [effRank_eq_of_fix _ _ _ rfl, hhd]; exact hbl
    · intro h
      have hrl := hsp.2.2.2.mp h
      rw [hL0] at hrl
      simp [EarPrefixC, hrl]
  | succ m ih =>
    dsimp only
    have hm' : m < e.verts.length := by omega
    obtain ⟨ihA, ihB, ihC⟩ := ih hm'
    have htake : (earWord p e).take (m + 2) =
        (earWord p e).take (m + 1) ++ [earVTypeOf p e (m + 1) hm] := by
      apply List.ext_getElem
      · simp [earWord_length]; omega
      · intro i hi1 hi2
        by_cases hlt : i < m + 1
        · rw [List.getElem_append_left (by simp [earWord_length]; omega)]
          simp [earWord]
        · have heq : i = m + 1 := by simp [earWord_length] at hi1; omega
          subst heq
          rw [List.getElem_append_right (by rw [List.length_take, earWord_length]; omega)]
          simp [earWord]
    have hne_prev : (earWord p e).take (m + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, earWord_length, List.length_nil] at this; omega
    have hne2 : (earWord p e).take (m + 2) ≠ [] := by rw [htake]; simp
    have hst : earDPRun ((earWord p e).take (m + 2)) hne2 =
        earDPStep (earDPRun ((earWord p e).take (m + 1)) hne_prev)
          (earVTypeOf p e (m + 1) hm) := by
      revert hne2; rw [htake]; intro _; exact earDPRun_snoc _ hne_prev _
    set sp := earDPRun ((earWord p e).take (m + 1)) hne_prev
    set t := earVTypeOf p e (m + 1) hm
    have hsp := earVTypeOf_spec p e (m + 1) hm
    dsimp only at hsp
    have hLm : earLeftNbr e (m + 1) hm = e.verts[m]'hm' := by simp [earLeftNbr]
    have hRm : earRightNbr e m hm' = e.verts[m + 1]'hm := by simp [earRightNbr, hm]
    -- Helper 1: leave `v_{m+1}` fixed on top of `sp.A || (sp.B && t.bl)`
    have mk_unm : (sp.A || (sp.B && t.bl)) = true →
        ∃ μ, EarPrefixGood p e (m + 1) hm μ ∧ μ.val (e.verts[m + 1]'hm) = e.verts[m + 1]'hm := by
      intro hunm
      have hbuild : ∃ μ, EarPrefixGood p e m hm' μ ∧
          (effRank p (bestOutRank G p) μ (e.verts[m]'hm') <
              p.rank (e.verts[m]'hm') (e.verts[m + 1]'hm) + 2 ∨
           bestOutRank G p (e.verts[m + 1]'hm) <
              p.rank (e.verts[m + 1]'hm) (e.verts[m]'hm') + 2) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hunm
        rcases hunm with hA | ⟨hB, hbl⟩
        · obtain ⟨μ, hg, he⟩ := ihA hA
          rw [hRm] at he
          exact ⟨μ, hg, Or.inl he⟩
        · obtain ⟨μ, hg⟩ := ihB hB
          have h1 := hsp.1.mp hbl; rw [hLm] at h1
          exact ⟨μ, hg, Or.inr h1⟩
      obtain ⟨μ, ⟨hacc, hsupp, hstab, hucl⟩, hcut⟩ := hbuild
      have hfix : μ.val (e.verts[m + 1]'hm) = e.verts[m + 1]'hm := by
        by_contra hne
        obtain ⟨j, hj1, _, heq⟩ := hsupp _ hne
        have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
      refine ⟨μ, ⟨hacc, fun x hx ↦ ?_, fun i hi hne ⟨h1, h2⟩ ↦ ?_, hucl⟩, hfix⟩
      · obtain ⟨j, hj1, hj, heq⟩ := hsupp x hx; exact ⟨j, by omega, hj, heq⟩
      · by_cases him : i = m
        · subst him
          rw [effRank_eq_of_fix _ _ _ hfix] at h2
          rcases hcut with hc | hc <;> omega
        · exact hstab i (by omega) hne ⟨h1, h2⟩
    -- Helper 2: match `(v_m, v_{m+1})` on top of `sp.C`
    have mk_ml : sp.C = true →
        ∃ μ, EarPrefixGood p e (m + 1) hm μ ∧ μ.val (e.verts[m + 1]'hm) = e.verts[m]'hm' := by
      intro hC
      have hPC := ihC hC
      have hadj : G.Adj (e.verts[m]'hm') (e.verts[m + 1]'hm) := e.hchain m hm
      cases m with
      | zero =>
        simp only [EarPrefixC, ↓reduceDIte, hRm] at hPC
        let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj) rfl rfl
        have hhd : e.verts.head e.hne = e.verts[0]'hm' := List.head_eq_getElem_zero e.hne
        refine ⟨μ, ⟨isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj rfl rfl,
          ?_, ?_, ?_⟩, addEdgeSF_right _ _ _ _⟩
        · intro x hx
          by_cases h0 : x = e.verts[0]'hm'
          · exact ⟨0, by omega, hm', h0⟩
          by_cases h1 : x = e.verts[1]'hm
          · exact ⟨1, by omega, hm, h1⟩
          rw [addEdgeSF_other _ _ _ _ h0 h1] at hx; exact absurd rfl hx
        · intro i hi hne _
          have hi0 : i = 0 := by omega
          subst hi0; exact hne (addEdgeSF_left _ _ _ _)
        · rw [hhd, effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj).symm),
              addEdgeSF_left]
          exact hPC
      | succ m' =>
        simp only [EarPrefixC, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hPC
        obtain ⟨μ₀, ⟨hacc₀, hsupp₀, hstab₀, hucl₀⟩, hcut⟩ := hPC
        rw [hRm] at hcut
        have hfm : μ₀.val (e.verts[m' + 1]'hm') = e.verts[m' + 1]'hm' := by
          by_contra hne
          obtain ⟨j, hj1, _, heq⟩ := hsupp₀ _ hne
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
        have hfm1 : μ₀.val (e.verts[m' + 2]'hm) = e.verts[m' + 2]'hm := by
          by_contra hne
          obtain ⟨j, hj1, _, heq⟩ := hsupp₀ _ hne
          have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
        let μ := addEdgeSF μ₀ (G.ne_of_adj hadj) hfm hfm1
        have hne_idx : ∀ (k : ℕ) (hk : k ≤ m'),
            e.verts[k]'(by omega) ≠ e.verts[m' + 1]'hm' ∧
            e.verts[k]'(by omega) ≠ e.verts[m' + 2]'hm := fun k hk ↦
          ⟨fun h ↦ by have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega,
           fun h ↦ by have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega⟩
        refine ⟨μ, ⟨isAcceptable_addEdgeSF hacc₀ hadj hfm hfm1, ?_, ?_, ?_⟩,
          addEdgeSF_right _ _ _ _⟩
        · intro x hx
          by_cases h1 : x = e.verts[m' + 1]'hm'
          · exact ⟨m' + 1, by omega, hm', h1⟩
          by_cases h2 : x = e.verts[m' + 2]'hm
          · exact ⟨m' + 2, by omega, hm, h2⟩
          rw [addEdgeSF_other _ _ _ _ h1 h2] at hx
          obtain ⟨j, hj1, hj, heq⟩ := hsupp₀ x hx; exact ⟨j, by omega, hj, heq⟩
        · intro i hi hne ⟨h1, h2⟩
          by_cases hi1 : i = m' + 1
          · subst hi1; exact hne (addEdgeSF_left _ _ _ _)
          by_cases hi2 : i = m'
          · subst hi2
            have ⟨ha1, ha2⟩ := hne_idx i (le_refl i)
            have he1 : effRank p (bestOutRank G p) μ (e.verts[i]'(by omega)) =
                effRank p (bestOutRank G p) μ₀ (e.verts[i]'(by omega)) := by
              unfold effRank; rw [addEdgeSF_other _ _ _ _ ha1 ha2]
            have he2 : effRank p (bestOutRank G p) μ (e.verts[i + 1]'hm') =
                p.rank (e.verts[i + 1]'hm') (e.verts[i + 2]'hm) := by
              rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj).symm),
                  addEdgeSF_left]
            change p.rank (e.verts[i]'(by omega)) (e.verts[i + 1]'hm') + 2 ≤
                effRank p (bestOutRank G p) μ (e.verts[i]'(by omega)) at h1
            change p.rank (e.verts[i + 1]'hm') (e.verts[i]'(by omega)) + 2 ≤
                effRank p (bestOutRank G p) μ (e.verts[i + 1]'hm') at h2
            rw [he1] at h1; rw [he2] at h2
            change effRank p (bestOutRank G p) μ₀ (e.verts[i]'(by omega)) <
                p.rank (e.verts[i]'(by omega)) (e.verts[i + 1]'hm') + 2 ∨
              p.rank (e.verts[i + 1]'hm') (e.verts[i + 2]'hm) <
                p.rank (e.verts[i + 1]'hm') (e.verts[i]'(by omega)) + 2 at hcut
            rcases hcut with hc | hc <;> omega
          · have ⟨ha1, ha2⟩ := hne_idx i (by omega)
            have ⟨hb1, hb2⟩ := hne_idx (i + 1) (by omega)
            have hμi : μ.val (e.verts[i]'(by omega)) = μ₀.val (e.verts[i]'(by omega)) :=
              addEdgeSF_other _ _ _ _ ha1 ha2
            have hμi1 : μ.val (e.verts[i + 1]'(by omega)) = μ₀.val (e.verts[i + 1]'(by omega)) :=
              addEdgeSF_other _ _ _ _ hb1 hb2
            have he1 : effRank p (bestOutRank G p) μ (e.verts[i]'(by omega)) =
                effRank p (bestOutRank G p) μ₀ (e.verts[i]'(by omega)) := by unfold effRank; rw [hμi]
            have he2 : effRank p (bestOutRank G p) μ (e.verts[i + 1]'(by omega)) =
                effRank p (bestOutRank G p) μ₀ (e.verts[i + 1]'(by omega)) := by unfold effRank; rw [hμi1]
            rw [he1] at h1; rw [he2] at h2; rw [hμi] at hne
            exact hstab₀ i (by omega) hne ⟨h1, h2⟩
        · have hhd : e.verts.head e.hne = e.verts[0]'(by omega) := List.head_eq_getElem_zero e.hne
          have ⟨ha1, ha2⟩ := hne_idx 0 (Nat.zero_le m')
          have he0 : effRank p (bestOutRank G p) μ (e.verts.head e.hne) =
              effRank p (bestOutRank G p) μ₀ (e.verts.head e.hne) := by
            unfold effRank; rw [hhd, addEdgeSF_other _ _ _ _ ha1 ha2]
          rw [he0]; exact hucl₀
    -- Now dispatch `A`, `B`, `C` from `earDPStep`!
    rw [hst, earDPStep_A, earDPStep_B, earDPStep_C]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hunm, hbr⟩ | ⟨hC, hlr⟩
      · obtain ⟨μ, hg, hfix⟩ := mk_unm (by simp [hunm])
        refine ⟨μ, hg, ?_⟩
        rw [effRank_eq_of_fix _ _ _ hfix]
        exact hsp.2.1.mp hbr
      · obtain ⟨μ, hg, hmat⟩ := mk_ml hC
        refine ⟨μ, hg, ?_⟩
        rw [effRank_eq_of_ne _ _ _ (by rw [hmat]; exact G.ne_of_adj (e.hchain m hm)), hmat]
        have := hsp.2.2.1.mp hlr; rw [hLm] at this; exact this
    · intro h
      simp only [Bool.or_eq_true] at h
      rcases h with hunm | hC
      · obtain ⟨μ, hg, _⟩ := mk_unm (by simpa [Bool.or_eq_true] using hunm); exact ⟨μ, hg⟩
      · obtain ⟨μ, hg, _⟩ := mk_ml hC; exact ⟨μ, hg⟩
    · intro h
      simp only [EarPrefixC, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with hA | ⟨hB, hrl⟩
      · obtain ⟨μ, hg, he⟩ := ihA hA
        rw [hRm] at he
        exact ⟨μ, hg, Or.inl he⟩
      · obtain ⟨μ, hg⟩ := ihB hB
        have := hsp.2.2.2.mp hrl; rw [hLm] at this
        exact ⟨μ, hg, Or.inr this⟩

/-- If `(earDPRun (earWord p e) _).isOk = true`, then `EarUsableAtZ p e` holds! -/
private lemma earUsableAtZ_of_dpOk {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G)
    (hok : (earDPRun (earWord p e) (earWord_ne_nil p e)).isOk = true) :
    EarUsableAtZ p e := by
  have hr : 0 < e.verts.length := List.length_pos_iff.mpr e.hne
  have hm : e.verts.length - 1 < e.verts.length := by omega
  have htake : (earWord p e).take (e.verts.length - 1 + 1) = earWord p e := by
    rw [show e.verts.length - 1 + 1 = (earWord p e).length by rw [earWord_length]; omega,
        List.take_length]
  obtain ⟨_, hB_fn, hC_fn⟩ := earDP_sound p e (e.verts.length - 1) hm
  simp only [EarSt.isOk, Bool.and_eq_true] at hok
  have hne_take : (earWord p e).take (e.verts.length - 1 + 1) ≠ [] := by
    rw [htake]; exact earWord_ne_nil p e
  have hB : (earDPRun ((earWord p e).take (e.verts.length - 1 + 1)) hne_take).B = true := by
    simpa [htake] using hok.1
  have hC : (earDPRun ((earWord p e).take (e.verts.length - 1 + 1)) hne_take).C = true := by
    simpa [htake] using hok.2
  refine ⟨?_, ?_⟩
  · -- `(0, 0)` from `hB`!
    obtain ⟨μ₀, hacc, hsupp, hstab, hucl⟩ := hB_fn hB
    refine ⟨μ₀, hacc, fun x hx ↦ ?_, fun i hi hne ↦ hstab i (by omega) hne, hucl⟩
    obtain ⟨j, _, hj, heq⟩ := hsupp x hx
    exact heq ▸ List.getElem_mem hj
  · -- `(0, 1)` from `hC`!
    have hPC := hC_fn hC
    have hgl : e.verts.getLast e.hne = e.verts[e.verts.length - 1]'hm := List.getLast_eq_getElem e.hne
    have hRz : earRightNbr e (e.verts.length - 1) hm = e.z := by
      unfold earRightNbr; rw [dif_neg (by omega)]
    by_cases hr1 : e.verts.length = 1
    · -- `r = 1`: match `(v_0, z)`!
      have h0 : e.verts.length - 1 = 0 := by omega
      simp only [EarPrefixC, h0, ↓reduceDIte] at hPC
      have hRz0 : earRightNbr e 0 (by omega) = e.z := by
        unfold earRightNbr; rw [dif_neg (by omega)]
      rw [hRz0] at hPC
      have hhd : e.verts.head e.hne = e.verts[0]'(by omega) := List.head_eq_getElem_zero e.hne
      have hgl0 : e.verts.getLast e.hne = e.verts[0]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1
      have hadj : G.Adj (e.verts[0]'(by omega)) e.z := hgl0 ▸ e.hadj_z
      let μ₁ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj) rfl rfl
      refine ⟨μ₁, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj rfl rfl,
        ?_, ?_, fun i hi _ _ ↦ by omega, ?_⟩
      · intro x hx
        by_cases h1 : x = e.verts[0]'(by omega)
        · exact Or.inr (h1 ▸ List.getElem_mem (by omega))
        by_cases h2 : x = e.z
        · exact Or.inl h2
        rw [addEdgeSF_other _ _ _ _ h1 h2] at hx; exact absurd rfl hx
      · rw [hgl0]; exact addEdgeSF_right _ _ _ _
      · rw [hhd, effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj).symm),
            addEdgeSF_left]
        exact hPC
    · -- `r ≥ 2`: match `(v_{r-1}, z)` on top of `hPC`!
      have hm_pos : e.verts.length - 1 ≠ 0 := by omega
      simp only [EarPrefixC, hm_pos, ↓reduceDIte, hRz] at hPC
      obtain ⟨μ₀, ⟨hacc₀, hsupp₀, hstab₀, hucl₀⟩, hcut⟩ := hPC
      have hadj : G.Adj (e.verts[e.verts.length - 1]'hm) e.z := hgl ▸ e.hadj_z
      have hfv : μ₀.val (e.verts[e.verts.length - 1]'hm) = e.verts[e.verts.length - 1]'hm := by
        by_contra hne
        obtain ⟨j, hj1, _, heq⟩ := hsupp₀ _ hne
        have := (List.Nodup.getElem_inj_iff e.hnodup).mp heq; omega
      have hfz : μ₀.val e.z = e.z := by
        by_contra hne
        obtain ⟨j, _, hj, heq⟩ := hsupp₀ _ hne
        exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
          (heq ▸ e.hdeg2 _ (List.getElem_mem hj))
      let μ₁ := addEdgeSF μ₀ (G.ne_of_adj hadj) hfv hfz
      have hne_idx : ∀ (k : ℕ) (hk : k ≤ e.verts.length - 2),
          e.verts[k]'(by omega) ≠ e.verts[e.verts.length - 1]'hm ∧
          e.verts[k]'(by omega) ≠ e.z := fun k hk ↦
        ⟨fun h ↦ by have := (List.Nodup.getElem_inj_iff e.hnodup).mp h; omega,
         fun h ↦ Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
           (h ▸ e.hdeg2 _ (List.getElem_mem (by omega)))⟩
      refine ⟨μ₁, isAcceptable_addEdgeSF hacc₀ hadj hfv hfz, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h1 : x = e.verts[e.verts.length - 1]'hm
        · exact Or.inr (h1 ▸ List.getElem_mem hm)
        by_cases h2 : x = e.z
        · exact Or.inl h2
        rw [addEdgeSF_other _ _ _ _ h1 h2] at hx
        obtain ⟨j, _, hj, heq⟩ := hsupp₀ x hx
        exact Or.inr (heq ▸ List.getElem_mem hj)
      · rw [hgl]; exact addEdgeSF_right _ _ _ _
      · intro i hi hne ⟨h1, h2⟩
        by_cases hil : i = e.verts.length - 2
        · subst hil
          have ⟨ha1, ha2⟩ := hne_idx (e.verts.length - 2) (le_refl _)
          have hsub : e.verts.length - 1 - 1 = e.verts.length - 2 := by omega
          have hadd : e.verts.length - 2 + 1 = e.verts.length - 1 := by omega
          have he1 : effRank p (bestOutRank G p) μ₁ (e.verts[e.verts.length - 2]'(by omega)) =
              effRank p (bestOutRank G p) μ₀ (e.verts[e.verts.length - 2]'(by omega)) := by
            unfold effRank; rw [addEdgeSF_other _ _ _ _ ha1 ha2]
          have hveq : e.verts[e.verts.length - 2 + 1]'hi = e.verts[e.verts.length - 1]'hm := by
            congr 1
          have he2 : effRank p (bestOutRank G p) μ₁ (e.verts[e.verts.length - 2 + 1]'hi) =
              p.rank (e.verts[e.verts.length - 2 + 1]'hi) e.z := by
            rw [hveq, effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj).symm),
                addEdgeSF_left]
          rw [he1] at h1; rw [he2] at h2
          simp only [hsub] at hcut
          rw [hveq] at h1 h2
          rcases hcut with hc | hc <;> omega
        · have ⟨ha1, ha2⟩ := hne_idx i (by omega)
          have ⟨hb1, hb2⟩ := hne_idx (i + 1) (by omega)
          have hμi : μ₁.val (e.verts[i]'(by omega)) = μ₀.val (e.verts[i]'(by omega)) :=
            addEdgeSF_other _ _ _ _ ha1 ha2
          have hμi1 : μ₁.val (e.verts[i + 1]'hi) = μ₀.val (e.verts[i + 1]'hi) :=
            addEdgeSF_other _ _ _ _ hb1 hb2
          have he1 : effRank p (bestOutRank G p) μ₁ (e.verts[i]'(by omega)) =
              effRank p (bestOutRank G p) μ₀ (e.verts[i]'(by omega)) := by unfold effRank; rw [hμi]
          have he2 : effRank p (bestOutRank G p) μ₁ (e.verts[i + 1]'hi) =
              effRank p (bestOutRank G p) μ₀ (e.verts[i + 1]'hi) := by unfold effRank; rw [hμi1]
          rw [he1] at h1; rw [he2] at h2; rw [hμi] at hne
          exact hstab₀ i (by omega) hne ⟨h1, h2⟩
      · have hhd : e.verts.head e.hne = e.verts[0]'(by omega) := List.head_eq_getElem_zero e.hne
        have ⟨ha1, ha2⟩ := hne_idx 0 (by omega)
        have he0 : effRank p (bestOutRank G p) μ₁ (e.verts.head e.hne) =
            effRank p (bestOutRank G p) μ₀ (e.verts.head e.hne) := by
          unfold effRank; rw [hhd, addEdgeSF_other _ _ _ _ ha1 ha2]
        rw [he0]; exact hucl₀
/-- When `earWord p e = [.blF, .brF]`, `e` has length `2` with `v_0 = (rL=1, rR=2, b=3)` and
`v_1 = (rL=2, rR=1, b=3)`, so `EarBothUsable p e` holds! -/
private lemma earBothUsable_of_bad2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) (hw : earWord p e = [.blF, .brF]) :
    EarBothUsable p e := by
  have hlen : e.verts.length = 2 := by
    have := congrArg List.length hw
    rw [earWord_length] at this; exact this
  have h0 : 0 < e.verts.length := by omega
  have h1 : 1 < e.verts.length := by omega
  set v0 := e.verts[0]'h0
  set v1 := e.verts[1]'h1
  have hhd : e.verts.head e.hne = v0 := List.head_eq_getElem_zero e.hne
  have hgl : e.verts.getLast e.hne = v1 := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  have ht0 : earVTypeOf p e 0 h0 = .blF := by
    have h := congrArg (fun l ↦ l[0]?) hw
    simp [earWord, h0] at h; exact h
  have ht1 : earVTypeOf p e 1 h1 = .brF := by
    have h := congrArg (fun l ↦ l[1]?) hw
    simp [earWord, h1] at h; exact h
  have hsp0 := earVTypeOf_spec p e 0 h0
  have hsp1 := earVTypeOf_spec p e 1 h1
  dsimp only at hsp0 hsp1
  rw [ht0] at hsp0; rw [ht1] at hsp1
  have hL0 : earLeftNbr e 0 h0 = e.u := by simp [earLeftNbr]
  have hR0 : earRightNbr e 0 h0 = v1 := by simp [earRightNbr, h1, v1]
  have hL1 : earLeftNbr e 1 h1 = v0 := by simp [earLeftNbr, v0]
  have hR1 : earRightNbr e 1 h1 = e.z := by simp [earRightNbr, hlen]
  rw [hL0, hR0] at hsp0; rw [hL1, hR1] at hsp1
  have hb0_le : bestOutRank G p v0 ≤ 3 :=
    bestOutRank_le_three_of_degTwo p (e.hdeg2 _ (List.getElem_mem h0))
  have hb1_le : bestOutRank G p v1 ≤ 3 :=
    bestOutRank_le_three_of_degTwo p (e.hdeg2 _ (List.getElem_mem h1))
  have hv0_not_bl : ¬(bestOutRank G p v0 < p.rank v0 e.u + 2) := by
    intro h; have := hsp0.1.mpr h; cases this
  have hv1_not_br : ¬(bestOutRank G p v1 < p.rank v1 e.z + 2) := by
    intro h; have := hsp1.2.1.mpr h; cases this
  have hr0u_pos : 1 ≤ p.rank v0 e.u := p.rank_pos v0 e.u (hhd ▸ e.hadj_u).symm
  have hr1z_pos : 1 ≤ p.rank v1 e.z := p.rank_pos v1 e.z (hgl ▸ e.hadj_z)
  have hb0_3 : bestOutRank G p v0 = 3 := by omega
  have hb1_3 : bestOutRank G p v1 = 3 := by omega
  have hadj01 : G.Adj v0 v1 := e.hchain 0 h1
  have hadj0u : G.Adj e.u v0 := hhd ▸ e.hadj_u
  have hadj1z : G.Adj v1 e.z := hgl ▸ e.hadj_z
  have hr0u_1 : p.rank v0 e.u = 1 := by omega
  have hr1z_1 : p.rank v1 e.z = 1 := by omega
  have hr01_le2 : p.rank v0 v1 ≤ 2 :=
    rank_le_two_of_degTwo_bestOutRank_eq_three p (e.hdeg2 _ (List.getElem_mem h0)) hb0_3
      (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem h1))).1 hadj01
  have hr10_le2 : p.rank v1 v0 ≤ 2 :=
    rank_le_two_of_degTwo_bestOutRank_eq_three p (e.hdeg2 _ (List.getElem_mem h1)) hb1_3
      (Finset.mem_filter.mp (e.hdeg2 _ (List.getElem_mem h0))).1 hadj01.symm
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · -- `M_00 = {(v0, v1)}`
    let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj01) rfl rfl
    refine ⟨μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj01 rfl rfl,
      ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hx0 : x = v0
      · exact hx0 ▸ List.getElem_mem h0
      by_cases hx1 : x = v1
      · exact hx1 ▸ List.getElem_mem h1
      rw [addEdgeSF_other _ _ _ _ hx0 hx1] at hx; exact absurd rfl hx
    · intro i hi hne _
      have hi0 : i = 0 := by omega
      subst hi0; exact hne (addEdgeSF_left _ _ _ _)
    · rw [hhd, effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj01).symm),
          addEdgeSF_left]; omega
    · rw [hgl, effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_right]; exact G.ne_of_adj hadj01),
          addEdgeSF_right]; omega
  · -- `M_01 = {(v1, z)}`
    let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj1z) rfl rfl
    refine ⟨μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj1z rfl rfl,
      ?_, by rw [hgl]; exact addEdgeSF_right _ _ _ _, ?_⟩
    · intro x hx
      by_cases hx1 : x = v1
      · exact Or.inr (hx1 ▸ List.getElem_mem h1)
      by_cases hxz : x = e.z
      · exact Or.inl hxz
      rw [addEdgeSF_other _ _ _ _ hx1 hxz] at hx; exact absurd rfl hx
    · intro i hi _ ⟨_, h2⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have he1 : effRank p (bestOutRank G p) μ v1 = p.rank v1 e.z := by
        rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj1z).symm),
            addEdgeSF_left]
      have hp10 := p.rank_pos v1 v0 hadj01.symm
      change p.rank v1 v0 + 2 ≤ effRank p (bestOutRank G p) μ v1 at h2
      rw [he1] at h2; omega
  · -- `M_10 = {(u, v0)}`
    let μ := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj0u) rfl rfl
    refine ⟨μ, isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj0u rfl rfl,
      ?_, by rw [hhd]; exact addEdgeSF_left _ _ _ _, ?_⟩
    · intro x hx
      by_cases hxu : x = e.u
      · exact Or.inl hxu
      by_cases hx0 : x = v0
      · exact Or.inr (hx0 ▸ List.getElem_mem h0)
      rw [addEdgeSF_other _ _ _ _ hxu hx0] at hx; exact absurd rfl hx
    · intro i hi _ ⟨h1', _⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have he0 : effRank p (bestOutRank G p) μ v0 = p.rank v0 e.u := by
        rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_right]; exact G.ne_of_adj hadj0u),
            addEdgeSF_right]
      have hp01 := p.rank_pos v0 v1 hadj01
      change p.rank v0 v1 + 2 ≤ effRank p (bestOutRank G p) μ v0 at h1'
      rw [he0] at h1'; omega
  · -- `M_11 = {(u, v0), (v1, z)}` when `u ≠ z`
    intro huz
    let μ1 := addEdgeSF (emptyMatching V) (G.ne_of_adj hadj0u) rfl rfl
    have hv1u : v1 ≠ e.u := fun h ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu
        (h ▸ e.hdeg2 _ (List.getElem_mem h1))
    have hv10 : v1 ≠ v0 := (G.ne_of_adj hadj01).symm
    have hzv0 : e.z ≠ v0 := fun h ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz
        (h ▸ e.hdeg2 _ (List.getElem_mem h0))
    have hfv1 : μ1.val v1 = v1 := addEdgeSF_other _ _ _ _ hv1u hv10
    have hfz : μ1.val e.z = e.z := addEdgeSF_other _ _ _ _ huz.symm hzv0
    let μ := addEdgeSF μ1 (G.ne_of_adj hadj1z) hfv1 hfz
    refine ⟨μ, isAcceptable_addEdgeSF (isAcceptable_addEdgeSF (isAcceptable_emptyMatching G) hadj0u rfl rfl)
        hadj1z hfv1 hfz, ?_, ?_, by rw [hgl]; exact addEdgeSF_right _ _ _ _, ?_⟩
    · intro x hx
      by_cases hx1 : x = v1
      · exact Or.inr (Or.inr (hx1 ▸ List.getElem_mem h1))
      by_cases hxz : x = e.z
      · exact Or.inr (Or.inl hxz)
      rw [addEdgeSF_other _ _ _ _ hx1 hxz] at hx
      by_cases hxu : x = e.u
      · exact Or.inl hxu
      by_cases hx0 : x = v0
      · exact Or.inr (Or.inr (hx0 ▸ List.getElem_mem h0))
      rw [addEdgeSF_other _ _ _ _ hxu hx0] at hx; exact absurd rfl hx
    · rw [hhd, addEdgeSF_other _ _ _ _ hv1u.symm huz]
      exact addEdgeSF_left _ _ _ _
    · intro i hi _ ⟨_, h2⟩
      have hi0 : i = 0 := by omega
      subst hi0
      have he1 : effRank p (bestOutRank G p) μ v1 = p.rank v1 e.z := by
        rw [effRank_eq_of_ne _ _ _ (by rw [addEdgeSF_left]; exact (G.ne_of_adj hadj1z).symm),
            addEdgeSF_left]
      have hp10 := p.rank_pos v1 v0 hadj01.symm
      change p.rank v1 v0 + 2 ≤ effRank p (bestOutRank G p) μ v1 at h2
      rw [he1] at h2; omega

/-- **Universal `k = 2` Ear Usability Theorem (`ear_usable_or_rev_or_both`):**
Every ear `e` of any length `r ≥ 1` satisfies either `EarUsableAtZ p e`,
`EarUsableAtZ p e.reverse`, or `EarBothUsable p e`! -/
private theorem ear_usable_or_rev_or_both {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) :
    EarUsableAtZ p e ∨ EarUsableAtZ p e.reverse ∨ EarBothUsable p e := by
  rcases earDP_fwd_or_rev_or_bad2 (earWord p e) (earWord_ne_nil p e) with hfwd | hrev | hbad
  · exact Or.inl (earUsableAtZ_of_dpOk p e hfwd)
  · refine Or.inr (Or.inl (earUsableAtZ_of_dpOk p e.reverse ?_))
    simpa [earWord_reverse] using hrev
  · exact Or.inr (Or.inr (earBothUsable_of_bad2 p e hbad))
/-! ### Section 4a: Ear Orientation, Private Endpoints, `privRank`, and Stitching -/

/-- Canonical orientation of an ear `e` under `p`:
- if `EarUsableAtZ p e`, keep `e`;
- else if `EarUsableAtZ p e.reverse`, take `e.reverse`;
- else `EarBothUsable p e`: if `e.u = e.z` and `p.rank e.u head < p.rank e.z last`, flip so `z`
  always gets the better-ranked endpoint! -/
private noncomputable def orientEar {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) : Ear G := by
  classical
  exact
    if EarUsableAtZ p e then e
    else if EarUsableAtZ p e.reverse then e.reverse
    else if e.u = e.z ∧ p.rank e.u (e.verts.head e.hne) < p.rank e.z (e.verts.getLast e.hne) then
      e.reverse
    else e

private lemma earBothUsable_reverse {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) {e : Ear G} (hb : EarBothUsable p e) : EarBothUsable p e.reverse := by
  rcases hb with ⟨hlen, ⟨μ00, h00a, h00s, h00st, h00u, h00z⟩, ⟨μ01, h01a, h01s, h01z, h01st⟩,
    ⟨μ10, h10a, h10s, h10u, h10st⟩, h11⟩
  have hst_rev : ∀ μ, EarIntStable p e μ → EarIntStable p e.reverse μ := by
    intro μ hst i hi hne ⟨h1, h2⟩
    have hi' : i + 1 < e.verts.length := by simpa [Ear.reverse] using hi
    have hj : e.verts.length - 1 - (i + 1) + 1 < e.verts.length := by omega
    have hv1 : e.reverse.verts[i]'(by omega) = e.verts[e.verts.length - 1 - i]'(by omega) := by
      simp [Ear.reverse, List.getElem_reverse]
    have hv2 : e.reverse.verts[i + 1]'hi = e.verts[e.verts.length - 1 - (i + 1)]'(by omega) := by
      simp [Ear.reverse, List.getElem_reverse]
    have hidx : e.verts.length - 1 - (i + 1) + 1 = e.verts.length - 1 - i := by omega
    rw [hv1, hv2] at hne h1 h2
    have hne' : μ.val (e.verts[e.verts.length - 1 - (i + 1)]'(by omega)) ≠
        e.verts[e.verts.length - 1 - (i + 1) + 1]'hj := by
      intro heq
      have := congrArg μ.val heq
      rw [μ.prop] at this
      apply hne
      convert this.symm using 2; congr 1; omega
    apply hst (e.verts.length - 1 - (i + 1)) hj hne'
    have hveq : e.verts[e.verts.length - 1 - (i + 1) + 1]'hj =
        e.verts[e.verts.length - 1 - i]'(by omega) := by congr 1
    rw [hveq]
    exact ⟨h2, h1⟩
  refine ⟨by simpa [Ear.reverse] using hlen, ?_, ?_, ?_, ?_⟩
  · refine ⟨μ00, h00a, fun x hx ↦ by simpa [Ear.reverse] using h00s x hx, hst_rev _ h00st, ?_, ?_⟩
    · simpa [Ear.reverse, List.head_reverse] using h00z
    · simpa [Ear.reverse, List.getLast_reverse] using h00u
  · refine ⟨μ10, h10a, fun x hx ↦ ?_, by simpa [Ear.reverse, List.getLast_reverse] using h10u,
      hst_rev _ h10st⟩
    rcases h10s x hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Ear.reverse] using h)
  · refine ⟨μ01, h01a, fun x hx ↦ ?_, by simpa [Ear.reverse, List.head_reverse] using h01z,
      hst_rev _ h01st⟩
    rcases h01s x hx with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [Ear.reverse] using h)
  · intro hne
    obtain ⟨μ11, h11a, h11s, h11u, h11z, h11st⟩ := h11 (Ne.symm hne)
    refine ⟨μ11, h11a, fun x hx ↦ ?_,
      by simpa [Ear.reverse, List.head_reverse] using h11z,
      by simpa [Ear.reverse, List.getLast_reverse] using h11u, hst_rev _ h11st⟩
    rcases h11s x hx with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (by simpa [Ear.reverse] using h))

private lemma orientEar_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) :
    let e' := orientEar p e
    (EarUsableAtZ p e' ∨
      (EarBothUsable p e' ∧
        (e'.u = e'.z → p.rank e'.z (e'.verts.getLast e'.hne) ≤ p.rank e'.u (e'.verts.head e'.hne)))) ∧
    (∀ w, w ∈ e'.verts ↔ w ∈ e.verts) ∧
    (((e'.u, e'.verts.head e'.hne) = (e.u, e.verts.head e.hne) ∧
      (e'.z, e'.verts.getLast e'.hne) = (e.z, e.verts.getLast e.hne)) ∨
     ((e'.u, e'.verts.head e'.hne) = (e.z, e.verts.getLast e.hne) ∧
      (e'.z, e'.verts.getLast e'.hne) = (e.u, e.verts.head e.hne))) := by
  classical
  dsimp only [orientEar]
  have hrev_spec : (∀ w, w ∈ e.reverse.verts ↔ w ∈ e.verts) ∧
      (((e.reverse.u, e.reverse.verts.head e.reverse.hne) = (e.u, e.verts.head e.hne) ∧
        (e.reverse.z, e.reverse.verts.getLast e.reverse.hne) = (e.z, e.verts.getLast e.hne)) ∨
       ((e.reverse.u, e.reverse.verts.head e.reverse.hne) = (e.z, e.verts.getLast e.hne) ∧
        (e.reverse.z, e.reverse.verts.getLast e.reverse.hne) = (e.u, e.verts.head e.hne))) :=
    ⟨fun w ↦ by simp [Ear.reverse],
     Or.inr ⟨by simp [Ear.reverse, List.head_reverse], by simp [Ear.reverse, List.getLast_reverse]⟩⟩
  split_ifs with h1 h2 h3
  · exact ⟨Or.inl h1, fun _ ↦ Iff.rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨Or.inl h2, hrev_spec.1, hrev_spec.2⟩
  · have hb : EarBothUsable p e := by
      rcases ear_usable_or_rev_or_both p e with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine ⟨Or.inr ⟨earBothUsable_reverse p hb, fun _ ↦ ?_⟩, hrev_spec.1, hrev_spec.2⟩
    have hlt := h3.2
    simp only [Ear.reverse, List.head_reverse, List.getLast_reverse]
    exact le_of_lt hlt
  · have hb : EarBothUsable p e := by
      rcases ear_usable_or_rev_or_both p e with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine ⟨Or.inr ⟨hb, fun heq ↦ ?_⟩, fun _ ↦ Iff.rfl, Or.inl ⟨rfl, rfl⟩⟩
    push_neg at h3
    exact h3 heq

/-- Whether an oriented ear `e` is owned at BOTH distinct endpoints (`u ≠ z`, `EarBothUsable`, not `EarUsableAtZ`). -/
private def earDualOwned {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (e : Ear G) : Prop :=
  ¬EarUsableAtZ p e ∧ e.u ≠ e.z

/-- Private usable ear-endpoints owned by `v ∈ branchCore G` from an oriented ear list `oears`. -/
private noncomputable def privEnds {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦
    ∃ e ∈ oears,
      (e.z = v ∧ e.verts.getLast e.hne = w) ∨
      (earDualOwned p e ∧ e.u = v ∧ e.verts.head e.hne = w)

private lemma privEnds_sub_degTwo_nbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) :
    privEnds p oears v ⊆ (degTwoCore G).filter (G.Adj v) := by
  classical
  intro w hw
  obtain ⟨e, _, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := (Finset.mem_filter.mp hw).2
  · exact Finset.mem_filter.mpr ⟨e.hdeg2 _ (List.getLast_mem e.hne), e.hadj_z.symm⟩
  · exact Finset.mem_filter.mpr ⟨e.hdeg2 _ (List.head_mem e.hne), e.hadj_u⟩

private lemma privEnds_sub_twoCore_nbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) :
    privEnds p oears v ⊆ (twoCore G).filter (G.Adj v) := by
  intro w hw
  have h := privEnds_sub_degTwo_nbrs p oears v hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,
    (Finset.mem_filter.mp h).2⟩

/-- Effective fallback ceiling `privRank p oears v`: the better of `bestOutRank G p v` and
the best-ranked private usable ear-endpoint in `privEnds p oears v`. -/
private noncomputable def privRank {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) : ℕ := by
  classical
  exact if h : (privEnds p oears v).Nonempty then
    min (bestOutRank G p v) (p.rank v (Finset.exists_min_image (privEnds p oears v) (p.rank v) h).choose)
  else
    bestOutRank G p v

private lemma privRank_le_bestOutRank {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) :
    privRank p oears v ≤ bestOutRank G p v := by
  classical
  unfold privRank
  split_ifs
  · exact min_le_left _ _
  · exact le_refl _

private lemma privRank_le_of_mem_privEnds {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) {v w : V} (hw : w ∈ privEnds p oears v) :
    privRank p oears v ≤ p.rank v w := by
  classical
  unfold privRank
  have hne : (privEnds p oears v).Nonempty := ⟨w, hw⟩
  rw [dif_pos hne]
  exact le_trans (min_le_right _ _)
    ((Finset.exists_min_image (privEnds p oears v) (p.rank v) hne).choose_spec.2 w hw)

private lemma privRank_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) :
    1 ≤ privRank p oears v := by
  classical
  have hbo : 1 ≤ bestOutRank G p v := by
    unfold bestOutRank; dsimp only; split_ifs with hne
    · exact p.rank_pos v _ (Finset.mem_filter.mp
        (Finset.exists_min_image _ (p.rank v) hne).choose_spec.1).2
    · rw [p.rank_self v]; omega
  unfold privRank
  split_ifs with h
  · refine le_min hbo ?_
    have hmem := (Finset.exists_min_image (privEnds p oears v) (p.rank v) h).choose_spec.1
    exact p.rank_pos v _ (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p oears v hmem)).2
  · exact hbo

/-- **Key Private-Rank Degree Bound:**
`privRank p oears v + (privEnds p oears v).card ≤ twoCoreDeg G v + 1`. -/
private lemma privRank_add_privEnds_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (v : V) :
    privRank p oears v + (privEnds p oears v).card ≤ twoCoreDeg G v + 1 := by
  classical
  -- Every neighbor `w` of `v` with `p.rank v w < privRank p oears v` must lie in
  -- `((twoCore G).filter (G.Adj v)) \ privEnds p oears v`!
  let lowNbrs : Finset V := (G.neighborFinset v).filter fun w ↦ p.rank v w < privRank p oears v
  have hsub : lowNbrs ⊆ ((twoCore G).filter (G.Adj v)) \ privEnds p oears v := by
    intro w hw
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_filter.mp hw).1
    have hlt : p.rank v w < privRank p oears v := (Finset.mem_filter.mp hw).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, hadj⟩, ?_⟩
    · by_contra hnot
      have hne : ((Finset.univ \ twoCore G).filter (G.Adj v)).Nonempty :=
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hadj⟩⟩
      have hbo : bestOutRank G p v ≤ p.rank v w := by
        unfold bestOutRank; rw [dif_pos hne]
        exact (Finset.exists_min_image _ (p.rank v) hne).choose_spec.2 w
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hadj⟩)
      have := privRank_le_bestOutRank p oears v
      omega
    · intro hmem
      have := privRank_le_of_mem_privEnds p oears hmem
      omega
  -- Also `privRank p oears v ≤ G.degree v + 1`, so `lowNbrs.card = privRank p oears v - 1`!
  have hpr_le_deg : privRank p oears v ≤ G.degree v + 1 := by
    refine le_trans (privRank_le_bestOutRank p oears v) ?_
    unfold bestOutRank; dsimp only
    split_ifs with hne
    · have hmem := (Finset.exists_min_image _ (p.rank v) hne).choose_spec.1
      have := p.rank_le v _ (Finset.mem_filter.mp hmem).2
      omega
    · rw [p.rank_self v]
  have hlow_card : privRank p oears v - 1 ≤ lowNbrs.card := by
    -- Image of `G.neighborFinset v` under `p.rank v` is `Finset.Icc 1 (G.degree v)`.
    have himg : (G.neighborFinset v).image (p.rank v) = Finset.Icc 1 (G.degree v) := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_Icc.mpr ⟨p.rank_pos v w ((SimpleGraph.mem_neighborFinset G v w).mp hw),
          p.rank_le v w ((SimpleGraph.mem_neighborFinset G v w).mp hw)⟩
      · rw [Finset.card_image_of_injOn (fun x hx y hy h ↦ p.rank_inj v x y
          ((SimpleGraph.mem_neighborFinset G v x).mp hx)
          ((SimpleGraph.mem_neighborFinset G v y).mp hy) h),
          SimpleGraph.card_neighborFinset_eq_degree, Nat.card_Icc]
        omega
    have hsub_icc : Finset.Icc 1 (privRank p oears v - 1) ⊆ lowNbrs.image (p.rank v) := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hr2 := (Finset.mem_Icc.mp hr).2
      have hrmem : r ∈ (G.neighborFinset v).image (p.rank v) := by
        rw [himg]; exact Finset.mem_Icc.mpr ⟨hr1, by omega⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hrmem
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, by omega⟩, rfl⟩
    have h1 := Finset.card_le_card hsub_icc
    have h2 := Finset.card_image_le (s := lowNbrs) (f := p.rank v)
    rw [Nat.card_Icc] at h1
    omega
  have hcard_sdiff := Finset.card_le_card hsub
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (privEnds_sub_twoCore_nbrs p oears v)] at hcard_sdiff
  have hpe_le : (privEnds p oears v).card ≤ ((twoCore G).filter (G.Adj v)).card :=
    Finset.card_le_card (privEnds_sub_twoCore_nbrs p oears v)
  have hpos := privRank_pos p oears v
  change privRank p oears v + (privEnds p oears v).card ≤ ((twoCore G).filter (G.Adj v)).card + 1
  omega

/-- Every oriented ear `e ∈ oears` contributes at least one private endpoint (`e.verts.getLast`)
to `∑ v ∈ branchCore G, (privEnds p oears v).card`, and disjoint ear interiors give injectivity! -/
private lemma ears_le_sum_privEnds {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G))
    (hdisj : ∀ i j (hi : i < oears.length) (hj : j < oears.length), i ≠ j →
      ∀ w, w ∈ oears[i].verts → w ∉ oears[j].verts) :
    oears.length ≤ ∑ v ∈ branchCore G, (privEnds p oears v).card := by
  classical
  -- Map `i : Fin oears.length ↦ (oears[i].z, oears[i].verts.getLast oears[i].hne)` into the
  -- sigma finset `{(v, w) : v ∈ branchCore G, w ∈ privEnds p oears v}`!
  let S : Finset (Σ _v : V, V) :=
    (branchCore G).sigma (privEnds p oears)
  have hS_card : S.card = ∑ v ∈ branchCore G, (privEnds p oears v).card :=
    Finset.card_sigma _ _
  let f : Fin oears.length → Σ _v : V, V :=
    fun i ↦ ⟨oears[i.1].z, oears[i.1].verts.getLast oears[i.1].hne⟩
  have hf_mem : ∀ i : Fin oears.length, f i ∈ S := fun i ↦
    Finset.mem_sigma.mpr ⟨oears[i.1].hz,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, oears[i.1], List.getElem_mem i.2, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hveq : oears[i.1].verts.getLast oears[i.1].hne =
        oears[j.1].verts.getLast oears[j.1].hne := by
      have := congrArg Sigma.snd hij
      exact this
    exact hdisj i.1 j.1 i.2 j.2 (fun h ↦ hne (Fin.ext h)) _
      (List.getLast_mem oears[i.1].hne) (hveq ▸ List.getLast_mem oears[j.1].hne)
  have hsub : (Finset.univ : Finset (Fin oears.length)).image f ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem i
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hS_card] at hle
  exact hle
/-- Disjoint union of two matchings whose active supports `{x | μ x ≠ x}` are disjoint. -/
private noncomputable def unionDisjMatching (μ₁ μ₂ : Matching V)
    (hdisj : ∀ x, μ₁.val x ≠ x → μ₂.val x = x) : Matching V := by
  classical
  let f : V → V := fun x ↦ if μ₁.val x ≠ x then μ₁.val x else μ₂.val x
  have hinv : Function.Involutive f := by
    intro x
    dsimp only [f]
    by_cases h1 : μ₁.val x ≠ x
    · have h1' : μ₁.val (μ₁.val x) ≠ μ₁.val x := by
        rw [μ₁.prop]; exact Ne.symm h1
      simp [h1, h1']; exact μ₁.prop x
    · push_neg at h1
      simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h2 : μ₂.val x = x
      · simp [h2, h1]
      · have h1' : μ₁.val (μ₂.val x) = μ₂.val x := by
          by_contra hne
          have := hdisj (μ₂.val x) hne
          rw [μ₂.prop] at this
          exact h2 this.symm
        simp [h1']; exact μ₂.prop x
  exact ⟨⟨f, f, hinv, hinv⟩, hinv⟩

omit [Fintype V] in
private lemma unionDisjMatching_left (μ₁ μ₂ : Matching V)
    (hdisj : ∀ x, μ₁.val x ≠ x → μ₂.val x = x) {x : V} (hx : μ₁.val x ≠ x) :
    (unionDisjMatching μ₁ μ₂ hdisj).val x = μ₁.val x := by
  classical
  simp [unionDisjMatching, hx]

omit [Fintype V] in
private lemma unionDisjMatching_right (μ₁ μ₂ : Matching V)
    (hdisj : ∀ x, μ₁.val x ≠ x → μ₂.val x = x) {x : V} (hx : μ₁.val x = x) :
    (unionDisjMatching μ₁ μ₂ hdisj).val x = μ₂.val x := by
  classical
  simp [unionDisjMatching, hx]

omit [Fintype V] in
private lemma isAcceptable_unionDisjMatching {G : SimpleGraph V} {μ₁ μ₂ : Matching V}
    (hdisj : ∀ x, μ₁.val x ≠ x → μ₂.val x = x)
    (h1 : IsAcceptable G μ₁) (h2 : IsAcceptable G μ₂) :
    IsAcceptable G (unionDisjMatching μ₁ μ₂ hdisj) := by
  classical
  intro x
  by_cases h1x : μ₁.val x ≠ x
  · rw [unionDisjMatching_left μ₁ μ₂ hdisj h1x]; exact h1 x
  · push_neg at h1x
    rw [unionDisjMatching_right μ₁ μ₂ hdisj h1x]
    exact h2 x

omit [Fintype V] in
/-- Combine a list of pairwise-disjointly-supported matchings into one matching. -/
private lemma exists_union_disj_list {G : SimpleGraph V} (ms : List (Matching V))
    (hacc : ∀ μ ∈ ms, IsAcceptable G μ)
    (hdisj : ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j →
      ∀ x, ms[i].val x ≠ x → ms[j].val x = x) :
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → ∃ i, ∃ hi : i < ms.length, ms[i].val x ≠ x ∧ μ.val x = ms[i].val x) ∧
      (∀ (i : ℕ) (hi : i < ms.length) x, ms[i].val x ≠ x → μ.val x = ms[i].val x) ∧
      (∀ x, (∀ (i : ℕ) (hi : i < ms.length), ms[i].val x = x) → μ.val x = x) := by
  induction ms with
  | nil =>
    refine ⟨emptyMatching V, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h,
      fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun _ _ ↦ rfl⟩
  | cons m rest ih =>
    obtain ⟨μr, haccr, hsuppr, hagr, hfixr⟩ := ih
      (fun μ hμ ↦ hacc μ (List.mem_cons_of_mem _ hμ))
      (fun i j hi hj hij x hx ↦ hdisj (i + 1) (j + 1) (by simpa using hi) (by simpa using hj)
        (by omega) x hx)
    have hdm : ∀ x, m.val x ≠ x → μr.val x = x := fun x hx ↦
      hfixr x (fun i hi ↦ hdisj 0 (i + 1) (by simp) (by simpa using hi) (by omega) x hx)
    let μ := unionDisjMatching m μr hdm
    refine ⟨μ, isAcceptable_unionDisjMatching hdm (hacc m List.mem_cons_self) haccr, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hmx : m.val x ≠ x
      · exact ⟨0, by simp, hmx, unionDisjMatching_left m μr hdm hmx⟩
      · push_neg at hmx
        have heq := unionDisjMatching_right m μr hdm hmx
        rw [heq] at hx
        obtain ⟨i, hi, hne, hval⟩ := hsuppr x hx
        exact ⟨i + 1, by simpa using hi, hne, heq.trans hval⟩
    · intro i hi x hx
      cases i with
      | zero => exact unionDisjMatching_left m μr hdm hx
      | succ i =>
        have hmx : m.val x = x := by
          by_contra hne
          exact hx (hdisj 0 (i + 1) (by simp) hi (by omega) x hne)
        rw [unionDisjMatching_right m μr hdm hmx]
        exact hagr i (by simpa using hi) x hx
    · intro x hfix
      have hmx : m.val x = x := hfix 0 (by simp)
      rw [unionDisjMatching_right m μr hdm hmx]
      exact hfixr x (fun i hi ↦ hfix (i + 1) (by simpa using hi))

/-- An oriented ear decomposition packaged cleanly for stitching and accounting. -/
private structure OrientedEarDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (p : GraphProfile G) where
  oears : List (Ear G)
  hlen  : 2 * oears.length = (earHalfEdges G).card
  hdisj : ∀ i j (hi : i < oears.length) (hj : j < oears.length), i ≠ j →
    ∀ w, w ∈ oears[i].verts → w ∉ oears[j].verts
  hcov  : ∀ q ∈ earHalfEdges G, ∃ e ∈ oears,
    q = (e.u, e.verts.head e.hne) ∨ q = (e.z, e.verts.getLast e.hne)
  hdiff : ∀ i j (hi : i < oears.length) (hj : j < oears.length), i ≠ j →
    (oears[i].u, oears[i].verts.head oears[i].hne) ≠ (oears[j].u, oears[j].verts.head oears[j].hne) ∧
    (oears[i].u, oears[i].verts.head oears[i].hne) ≠ (oears[j].z, oears[j].verts.getLast oears[j].hne) ∧
    (oears[i].z, oears[i].verts.getLast oears[i].hne) ≠ (oears[j].u, oears[j].verts.head oears[j].hne) ∧
    (oears[i].z, oears[i].verts.getLast oears[i].hne) ≠ (oears[j].z, oears[j].verts.getLast oears[j].hne)
  horient : ∀ e ∈ oears, EarUsableAtZ p e ∨
    (EarBothUsable p e ∧
      (e.u = e.z → p.rank e.z (e.verts.getLast e.hne) ≤ p.rank e.u (e.verts.head e.hne)))

private lemma exists_oriented_ear_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : GraphProfile G) : Nonempty (OrientedEarDecomp G p) := by
  obtain ⟨ears, hlen, hdisj, hcov, hdiff⟩ := exists_ear_decomposition G
  let oears := ears.map (orientEar p)
  refine ⟨⟨oears, by simp [oears, hlen], ?_, ?_, ?_, ?_⟩⟩
  · intro i j hi hj hij w hwi hwj
    have hi' : i < ears.length := by simpa [oears] using hi
    have hj' : j < ears.length := by simpa [oears] using hj
    simp only [oears, List.getElem_map] at hwi hwj
    exact hdisj i j hi' hj' hij w (((orientEar_spec p ears[i]).2.1 w).mp hwi)
      (((orientEar_spec p ears[j]).2.1 w).mp hwj)
  · intro q hq
    obtain ⟨e, he, hqe⟩ := hcov q hq
    refine ⟨orientEar p e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rcases (orientEar_spec p e).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hqe with h | h
      · exact Or.inl (h.trans h1.symm)
      · exact Or.inr (h.trans h2.symm)
    · rcases hqe with h | h
      · exact Or.inr (h.trans h2.symm)
      · exact Or.inl (h.trans h1.symm)
  · intro i j hi hj hij
    have hi' : i < ears.length := by simpa [oears] using hi
    have hj' : j < ears.length := by simpa [oears] using hj
    obtain ⟨d1, d2, d3, d4⟩ := hdiff i j hi' hj' hij
    have si := (orientEar_spec p ears[i]).2.2
    have sj := (orientEar_spec p ears[j]).2.2
    simp only [oears, List.getElem_map]
    rcases si with ⟨i1, i2⟩ | ⟨i1, i2⟩ <;> rcases sj with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;>
      rw [i1, i2, j1, j2]
    · exact ⟨d1, d2, d3, d4⟩
    · exact ⟨d2, d1, d4, d3⟩
    · exact ⟨d3, d4, d1, d2⟩
    · exact ⟨d4, d3, d2, d1⟩
  · intro e' he'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp he'
    exact (orientEar_spec p e).1
/-- Chosen private ear-endpoint for an unmatched branch vertex `v` when `privRank v < bestOutRank v`. -/
private noncomputable def chosenPrivEnd {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (μB : Matching V) (v : V) : Option V := by
  classical
  exact if h : v ∈ branchCore G ∧ μB.val v = v ∧ privRank p oears v < bestOutRank G p v then
    have hne : (privEnds p oears v).Nonempty := by
      by_contra hempty
      have hpr : privRank p oears v = bestOutRank G p v := by
        unfold privRank; rw [dif_neg hempty]
      omega
    some (Finset.exists_min_image (privEnds p oears v) (p.rank v) hne).choose
  else none

private lemma chosenPrivEnd_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (μB : Matching V) {v w : V}
    (h : chosenPrivEnd p oears μB v = some w) :
    v ∈ branchCore G ∧ μB.val v = v ∧ w ∈ privEnds p oears v ∧
    p.rank v w = privRank p oears v := by
  classical
  unfold chosenPrivEnd at h
  by_cases hc : v ∈ branchCore G ∧ μB.val v = v ∧ privRank p oears v < bestOutRank G p v
  · rw [dif_pos hc] at h
    cases h
    have hne : (privEnds p oears v).Nonempty := by
      by_contra hempty
      have hpr : privRank p oears v = bestOutRank G p v := by
        unfold privRank; rw [dif_neg hempty]
      have := hc.2.2; omega
    have hspec := (Finset.exists_min_image (privEnds p oears v) (p.rank v) hne).choose_spec
    refine ⟨hc.1, hc.2.1, hspec.1, ?_⟩
    have hpr : privRank p oears v =
        min (bestOutRank G p v) (p.rank v (Finset.exists_min_image (privEnds p oears v) (p.rank v) hne).choose) := by
      unfold privRank; rw [dif_pos hne]
    have hlt := hc.2.2
    omega
  · rw [dif_neg hc] at h; cases h

private lemma chosenPrivEnd_none_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (oears : List (Ear G)) (μB : Matching V) {v : V}
    (hv : v ∈ branchCore G) (hfix : μB.val v = v)
    (h : chosenPrivEnd p oears μB v = none) :
    bestOutRank G p v = privRank p oears v := by
  classical
  unfold chosenPrivEnd at h
  by_cases hc : v ∈ branchCore G ∧ μB.val v = v ∧ privRank p oears v < bestOutRank G p v
  · rw [dif_pos hc] at h; cases h
  · have hle := privRank_le_bestOutRank p oears v
    have hge : ¬(privRank p oears v < bestOutRank G p v) := fun hlt ↦ hc ⟨hv, hfix, hlt⟩
    omega

/-- Select the matching `μ_e` for an oriented ear `e ∈ D.oears` given a branch matching `μB`. -/
private lemma exists_ear_matching_for_branch {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (μB : Matching V)
    {e : Ear G} (he : e ∈ D.oears) :
    let useZ : Prop := chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
    let useU : Prop := earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → (useZ ∧ x = e.z) ∨ (useU ∧ x = e.u) ∨ x ∈ e.verts) ∧
      (useZ → μ.val e.z = e.verts.getLast e.hne) ∧
      (useU → μ.val e.u = e.verts.head e.hne) ∧
      EarIntStable p e μ ∧
      (¬useU →
        effRank p (bestOutRank G p) μ (e.verts.head e.hne) <
          p.rank (e.verts.head e.hne) e.u + 2 ∨
        earDualOwned p e ∨
        (e.u = e.z ∧ useZ ∧
          p.rank e.z (e.verts.getLast e.hne) ≤ p.rank e.u (e.verts.head e.hne))) := by
  classical
  dsimp only
  by_cases hus : EarUsableAtZ p e
  · have huF : ¬(earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)) :=
      fun h ↦ h.1.1 hus
    rcases hus with ⟨⟨μ₀, h0a, h0s, h0st, h0u⟩, ⟨μ₁, h1a, h1s, h1z, h1st, h1u⟩⟩
    by_cases hz : chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
    · refine ⟨μ₁, h1a, fun x hx ↦ ?_, fun _ ↦ h1z, fun h ↦ absurd h huF, h1st, fun _ ↦ Or.inl h1u⟩
      rcases h1s x hx with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr (Or.inr h)
    · exact ⟨μ₀, h0a, fun x hx ↦ Or.inr (Or.inr (h0s x hx)), fun h ↦ absurd h hz,
        fun h ↦ absurd h huF, h0st, fun _ ↦ Or.inl h0u⟩
  · have hbu_pair : EarBothUsable p e ∧
        (e.u = e.z → p.rank e.z (e.verts.getLast e.hne) ≤ p.rank e.u (e.verts.head e.hne)) := by
      rcases D.horient e he with h | h
      · exact absurd h hus
      · exact h
    rcases hbu_pair with ⟨⟨_, ⟨μ00, h00a, h00s, h00st, h00u, _⟩, ⟨μ01, h01a, h01s, h01z, h01st⟩,
      ⟨μ10, h10a, h10s, h10u, h10st⟩, h11⟩, hloop⟩
    by_cases huz : e.u = e.z
    · have huF : ¬(earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)) :=
        fun h ↦ h.1.2 huz
      by_cases hz : chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
      · refine ⟨μ01, h01a, fun x hx ↦ ?_, fun _ ↦ h01z, fun h ↦ absurd h huF, h01st,
          fun _ ↦ Or.inr (Or.inr ⟨huz, hz, hloop huz⟩)⟩
        rcases h01s x hx with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr (Or.inr h)
      · exact ⟨μ00, h00a, fun x hx ↦ Or.inr (Or.inr (h00s x hx)), fun h ↦ absurd h hz,
          fun h ↦ absurd h huF, h00st, fun _ ↦ Or.inl h00u⟩
    · have hdual : earDualOwned p e := ⟨hus, huz⟩
      by_cases hu : earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)
      · by_cases hz : chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
        · obtain ⟨μ11, h11a, h11s, h11u, h11z, h11st⟩ := h11 huz
          refine ⟨μ11, h11a, fun x hx ↦ ?_, fun _ ↦ h11z, fun _ ↦ h11u, h11st,
            fun h ↦ absurd hu h⟩
          rcases h11s x hx with h | h | h
          · exact Or.inr (Or.inl ⟨hu, h⟩)
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr (Or.inr h)
        · refine ⟨μ10, h10a, fun x hx ↦ ?_, fun h ↦ absurd h hz, fun _ ↦ h10u, h10st,
            fun h ↦ absurd hu h⟩
          rcases h10s x hx with h | h
          · exact Or.inr (Or.inl ⟨hu, h⟩)
          · exact Or.inr (Or.inr h)
      · by_cases hz : chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
        · refine ⟨μ01, h01a, fun x hx ↦ ?_, fun _ ↦ h01z, fun h ↦ absurd h hu, h01st,
            fun _ ↦ Or.inr (Or.inl hdual)⟩
          rcases h01s x hx with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr (Or.inr h)
        · exact ⟨μ00, h00a, fun x hx ↦ Or.inr (Or.inr (h00s x hx)), fun h ↦ absurd h hz,
            fun h ↦ absurd h hu, h00st, fun _ ↦ Or.inl h00u⟩

/-- Every `twoCore` neighbor of an internal vertex `x ∈ e.verts` of an ear `e` either lies in
`e.verts`, or is `e.u` (with `x = e.verts.head`), or is `e.z` (with `x = e.verts.getLast`). -/
private lemma ear_verts_twoCore_nbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : Ear G) {x y : V} (hx : x ∈ e.verts) (hy : y ∈ twoCore G) (hadj : G.Adj x y) :
    y ∈ e.verts ∨ (y = e.u ∧ x = e.verts.head e.hne) ∨
      (y = e.z ∧ x = e.verts.getLast e.hne) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rcases ear_twoCore_nbrs e i hi y hy hadj with hprev | hnxt
  · by_cases h0 : i = 0
    · subst h0; simp only [↓reduceDIte] at hprev
      exact Or.inr (Or.inl ⟨hprev, (List.head_eq_getElem e.hne).symm⟩)
    · simp only [h0, ↓reduceDIte] at hprev
      exact Or.inl (hprev ▸ List.getElem_mem _)
  · by_cases h1 : i + 1 < e.verts.length
    · simp only [h1, ↓reduceDIte] at hnxt
      exact Or.inl (hnxt ▸ List.getElem_mem _)
    · simp only [h1, ↓reduceDIte] at hnxt
      refine Or.inr (Or.inr ⟨hnxt, ?_⟩)
      rw [List.getLast_eq_getElem]; congr 1; omega

/-- The `degTwoCore` vertices not belonging to any ear in `D.oears` (i.e., pure degree-`2` cycles
in the `2`-core). -/
private noncomputable def unearDegTwo {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) : Finset V := by
  classical
  exact (degTwoCore G).filter (fun v ↦ ∀ e ∈ D.oears, v ∉ e.verts)

private lemma unearDegTwo_closed {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) {x y : V}
    (hx : x ∈ unearDegTwo p D) (hy : y ∈ twoCore G) (hadj : G.Adj x y) :
    y ∈ unearDegTwo p D := by
  classical
  simp only [unearDegTwo, Finset.mem_filter] at hx ⊢
  have hy_not_br : y ∉ branchCore G := by
    intro hyb
    have hq : (y, x) ∈ earHalfEdges G := by
      simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hyb, hx.1⟩, hadj.symm⟩
    obtain ⟨e, he, hmem⟩ := D.hcov (y, x) hq
    have hx_in : x ∈ e.verts := by
      simp only [Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact List.head_mem e.hne
      · exact List.getLast_mem e.hne
    exact hx.2 e he hx_in
  have hy_d2 : y ∈ degTwoCore G :=
    ((twoCore_partition G y).mp hy).resolve_left hy_not_br
  refine ⟨hy_d2, fun e he hy_e ↦ ?_⟩
  rcases ear_verts_twoCore_nbrs e hy_e ((twoCore_partition G x).mpr (Or.inr hx.1)) hadj.symm with
    hx_e | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hx.2 e he hx_e
  · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu hx.1
  · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz hx.1

/-- Build a matching on `unearDegTwo p D` with no `2`-blocking edges inside it under
`bestOutRank G p`. -/
private lemma exists_unearDegTwo_matching {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) :
    ∃ μ : Matching V,
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → x ∈ unearDegTwo p D) ∧
      (∀ x ∈ unearDegTwo p D, ∀ y ∈ unearDegTwo p D, G.Adj x y → μ.val x ≠ y →
        ¬(p.rank x y + 2 ≤ effRank p (bestOutRank G p) μ x ∧
          p.rank y x + 2 ≤ effRank p (bestOutRank G p) μ y)) := by
  classical
  obtain ⟨μ, hacc, hsupp, _, hstab⟩ :=
    exists_twoHighDeg_matching_on_subset (G := G) p (bestOutRank G p) (k := 2) (by omega)
      (unearDegTwo p D) ∅ (Finset.empty_subset _) (by simp)
      (fun v hv _ ↦ by
        have hv2 : v ∈ degTwoCore G := (Finset.mem_filter.mp hv).1
        have hle := bestOutRank_le_three_of_degTwo p hv2
        omega)
  exact ⟨μ, hacc, hsupp, hstab⟩

/-- The ear matching chosen for `e` given branch matching `μB`. -/
private noncomputable def earMatchFor {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (μB : Matching V) (e : Ear G) :
    Matching V := by
  classical
  exact if he : e ∈ D.oears then (exists_ear_matching_for_branch p D μB he).choose
    else ⟨Equiv.refl V, fun _ ↦ rfl⟩

/-- Stitch a branch-core matching `μB` (which never `2`-blocks inside `branchCore G` under
`privRank` and respects every branch vertex's private ear endpoints) together with the oriented
ear matchings and pure degree-`2` cycles into a full `2`-stable matching of `G`. -/
private lemma stitch_branch_matching_to_kStable {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (μB : Matching V)
    (hB_acc : IsAcceptable G μB)
    (hB_supp : ∀ x, μB.val x ≠ x → x ∈ branchCore G)
    (hB_priv : ∀ x ∈ branchCore G, μB.val x ≠ x →
      ∀ w ∈ privEnds p D.oears x, p.rank x (μB.val x) < p.rank x w + 2)
    (hB_stab : ∀ i ∈ branchCore G, ∀ j ∈ branchCore G, G.Adj i j → μB.val i ≠ j →
      ¬(p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i ∧
        p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j)) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  obtain ⟨μC, hC_acc, hC_supp, hC_stab⟩ := exists_unearDegTwo_matching p D
  let earMs : List (Matching V) := D.oears.map (earMatchFor p D μB)
  have hear_spec : ∀ {e : Ear G} (he : e ∈ D.oears),
      let μ := earMatchFor p D μB e
      let useZ : Prop := chosenPrivEnd p D.oears μB e.z = some (e.verts.getLast e.hne)
      let useU : Prop := earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)
      IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → (useZ ∧ x = e.z) ∨ (useU ∧ x = e.u) ∨ x ∈ e.verts) ∧
      (useZ → μ.val e.z = e.verts.getLast e.hne) ∧
      (useU → μ.val e.u = e.verts.head e.hne) ∧
      EarIntStable p e μ ∧
      (¬useU →
        effRank p (bestOutRank G p) μ (e.verts.head e.hne) <
          p.rank (e.verts.head e.hne) e.u + 2 ∨
        earDualOwned p e ∨
        (e.u = e.z ∧ useZ ∧
          p.rank e.z (e.verts.getLast e.hne) ≤ p.rank e.u (e.verts.head e.hne))) := by
    intro e he
    simp only [earMatchFor, dif_pos he]
    exact (exists_ear_matching_for_branch p D μB he).choose_spec
  -- Combine `earMs` via `exists_union_disj_list`.
  have hearMs_acc : ∀ μ ∈ earMs, IsAcceptable G μ := by
    intro μ hμ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hμ
    exact (hear_spec he).1
  have hearMs_disj : ∀ i j (hi : i < earMs.length) (hj : j < earMs.length), i ≠ j →
      ∀ x, earMs[i].val x ≠ x → earMs[j].val x = x := by
    intro i j hi hj hij x hxi
    have hi' : i < D.oears.length := by simpa [earMs] using hi
    have hj' : j < D.oears.length := by simpa [earMs] using hj
    have hei : D.oears[i] ∈ D.oears := List.getElem_mem hi'
    have hej : D.oears[j] ∈ D.oears := List.getElem_mem hj'
    by_contra hxj
    have hxi' : (earMatchFor p D μB D.oears[i]).val x ≠ x := by simpa [earMs] using hxi
    have hxj' : (earMatchFor p D μB D.oears[j]).val x ≠ x := by simpa [earMs] using hxj
    have hsi := (hear_spec hei).2.1 x hxi'
    have hsj := (hear_spec hej).2.1 x hxj'
    -- Helper: if `x ∈ e.verts` then `x ∉ branchCore G`.
    have not_br_of_verts : ∀ (e : Ear G), x ∈ e.verts → x ∉ branchCore G := fun e hx hbr ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hbr (e.hdeg2 x hx)
    rcases hsi with ⟨hzi, rfl⟩ | ⟨⟨_, hui⟩, rfl⟩ | hvi
    · rcases hsj with ⟨hzj, heq⟩ | ⟨⟨_, huj⟩, heq⟩ | hvj
      · rw [← heq, hzi] at hzj
        have hw := Option.some.inj hzj
        exact D.hdisj i j hi' hj' hij _ (List.getLast_mem _) (hw.symm ▸ List.getLast_mem _)
      · rw [← heq, hzi] at huj
        have hw := Option.some.inj huj
        exact D.hdisj i j hi' hj' hij _ (List.getLast_mem _) (hw ▸ List.head_mem _)
      · exact not_br_of_verts _ hvj D.oears[i].hz
    · rcases hsj with ⟨hzj, heq⟩ | ⟨⟨_, huj⟩, heq⟩ | hvj
      · rw [← heq, hui] at hzj
        have hw := Option.some.inj hzj
        exact D.hdisj i j hi' hj' hij _ (List.head_mem _) (hw ▸ List.getLast_mem _)
      · rw [← heq, hui] at huj
        have hw := Option.some.inj huj
        exact D.hdisj i j hi' hj' hij _ (List.head_mem _) (hw.symm ▸ List.head_mem _)
      · exact not_br_of_verts _ hvj D.oears[i].hu
    · rcases hsj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hvj
      · exact not_br_of_verts _ hvi D.oears[j].hz
      · exact not_br_of_verts _ hvi D.oears[j].hu
      · exact D.hdisj i j hi' hj' hij x hvi hvj
  obtain ⟨μE, hE_acc, hE_supp, hE_agree, _⟩ := exists_union_disj_list earMs hearMs_acc hearMs_disj
  have hE_agree_ear : ∀ {e : Ear G} (he : e ∈ D.oears) (x : V),
      (earMatchFor p D μB e).val x ≠ x → μE.val x = (earMatchFor p D μB e).val x := by
    intro e he x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < earMs.length := by simpa [earMs] using hi
    have h := hE_agree i hi' x (by simpa [earMs] using hx)
    simpa [earMs] using h
  have hE_supp_mem : ∀ x, μE.val x ≠ x → ∃ e ∈ D.oears, (earMatchFor p D μB e).val x ≠ x := by
    intro x hx
    obtain ⟨i, hi, hmx⟩ := hE_supp x hx
    have hi' : i < D.oears.length := by simpa [earMs] using hi
    exact ⟨D.oears[i], List.getElem_mem hi', by simpa [earMs] using hmx.1⟩
  -- Disjointness of `μB`, `μE`, `μC`.
  have hBE_disj : ∀ x, μB.val x ≠ x → μE.val x = x := by
    intro x hBx
    by_contra hEx
    obtain ⟨e, he, hmx⟩ := hE_supp_mem x hEx
    rcases (hear_spec he).2.1 x hmx with ⟨hz, rfl⟩ | ⟨⟨_, hu⟩, rfl⟩ | hv
    · exact hBx (chosenPrivEnd_spec p D.oears μB hz).2.1
    · exact hBx (chosenPrivEnd_spec p D.oears μB hu).2.1
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) (hB_supp x hBx) (e.hdeg2 x hv)
  let μBE := unionDisjMatching μB μE hBE_disj
  have hBE_acc : IsAcceptable G μBE := isAcceptable_unionDisjMatching hBE_disj hB_acc hE_acc
  have hBEC_disj : ∀ x, μBE.val x ≠ x → μC.val x = x := by
    intro x hBEx
    by_contra hCx
    have hxC : x ∈ unearDegTwo p D := hC_supp x hCx
    simp only [unearDegTwo, Finset.mem_filter] at hxC
    by_cases hBx : μB.val x ≠ x
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) (hB_supp x hBx) hxC.1
    · push_neg at hBx
      rw [unionDisjMatching_right μB μE hBE_disj hBx] at hBEx
      obtain ⟨e, he, hmx⟩ := hE_supp_mem x hBEx
      rcases (hear_spec he).2.1 x hmx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hv
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz hxC.1
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu hxC.1
      · exact hxC.2 e he hv
  let μtc := unionDisjMatching μBE μC hBEC_disj
  have htc_acc : IsAcceptable G μtc := isAcceptable_unionDisjMatching hBEC_disj hBE_acc hC_acc
  have htc_supp : ∀ x, μtc.val x ≠ x → x ∈ twoCore G := by
    intro x hx
    by_cases hBEx : μBE.val x ≠ x
    · by_cases hBx : μB.val x ≠ x
      · exact (twoCore_partition G x).mpr (Or.inl (hB_supp x hBx))
      · push_neg at hBx
        rw [unionDisjMatching_right μB μE hBE_disj hBx] at hBEx
        obtain ⟨e, he, hmx⟩ := hE_supp_mem x hBEx
        rcases (hear_spec he).2.1 x hmx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hv
        · exact (twoCore_partition G _).mpr (Or.inl e.hz)
        · exact (twoCore_partition G _).mpr (Or.inl e.hu)
        · exact (twoCore_partition G _).mpr (Or.inr (e.hdeg2 x hv))
    · push_neg at hBEx
      rw [unionDisjMatching_right μBE μC hBEC_disj hBEx] at hx
      exact (twoCore_partition G x).mpr (Or.inr (Finset.mem_filter.mp (hC_supp x hx)).1)
  -- Helper: `μtc` agrees with `earMatchFor p D μB e` on every `x ∈ e.verts`.
  have htc_eq_ear : ∀ {e : Ear G} (he : e ∈ D.oears) {x : V}, x ∈ e.verts →
      μtc.val x = (earMatchFor p D μB e).val x := by
    intro e he x hx
    have hx_not_B : μB.val x = x := by
      by_contra hBx
      exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) (hB_supp x hBx) (e.hdeg2 x hx)
    have hx_not_C : μC.val x = x := by
      by_contra hCx
      exact (Finset.mem_filter.mp (hC_supp x hCx)).2 e he hx
    by_cases hmx : (earMatchFor p D μB e).val x ≠ x
    · have hEx : μE.val x = (earMatchFor p D μB e).val x := hE_agree_ear he x hmx
      have hBEx : μBE.val x = (earMatchFor p D μB e).val x := by
        rw [unionDisjMatching_right μB μE hBE_disj hx_not_B, hEx]
      rw [unionDisjMatching_left μBE μC hBEC_disj (hBEx ▸ hmx), hBEx]
    · push_neg at hmx
      have hEx : μE.val x = x := by
        by_contra hEx_ne
        obtain ⟨e', he', hmx'⟩ := hE_supp_mem x hEx_ne
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
        by_cases hij : i = j
        · subst hij; exact hmx' hmx
        · rcases (hear_spec he').2.1 x hmx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hv'
          · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) D.oears[j].hz
              (D.oears[i].hdeg2 _ hx)
          · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) D.oears[j].hu
              (D.oears[i].hdeg2 _ hx)
          · exact D.hdisj i j hi hj hij x hx hv'
      have hBEx : μBE.val x = x := by
        rw [unionDisjMatching_right μB μE hBE_disj hx_not_B, hEx]
      rw [unionDisjMatching_right μBE μC hBEC_disj hBEx, hx_not_C, hmx]
  -- Helper: `μtc` agrees with `μC` on every `x ∈ unearDegTwo p D`.
  have htc_eq_C : ∀ {x : V}, x ∈ unearDegTwo p D → μtc.val x = μC.val x := by
    intro x hx
    simp only [unearDegTwo, Finset.mem_filter] at hx
    have hBEx : μBE.val x = x := by
      by_contra hne
      by_cases hBx : μB.val x ≠ x
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) (hB_supp x hBx) hx.1
      · push_neg at hBx
        rw [unionDisjMatching_right μB μE hBE_disj hBx] at hne
        obtain ⟨e, he, hmx⟩ := hE_supp_mem x hne
        rcases (hear_spec he).2.1 x hmx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hv
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz hx.1
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu hx.1
        · exact hx.2 e he hv
    rw [unionDisjMatching_right μBE μC hBEC_disj hBEx]
  -- Helper: Exact `effRank` identity on `branchCore G`!
  have heff_B : ∀ {x : V}, x ∈ branchCore G →
      effRank p (bestOutRank G p) μtc x = effRank p (privRank p D.oears) μB x := by
    intro x hx
    by_cases hBx : μB.val x ≠ x
    · have hBEx : μBE.val x = μB.val x := unionDisjMatching_left μB μE hBE_disj hBx
      have htcx : μtc.val x = μB.val x := by
        rw [unionDisjMatching_left μBE μC hBEC_disj (hBEx ▸ hBx), hBEx]
      rw [effRank_eq_of_ne _ _ _ (htcx ▸ hBx), htcx, effRank_eq_of_ne _ _ _ hBx]
    · push_neg at hBx
      rw [effRank_eq_of_fix _ _ _ hBx]
      cases hcp : chosenPrivEnd p D.oears μB x with
      | none =>
        have hEx : μE.val x = x := by
          by_contra hne
          obtain ⟨e, he, hmx⟩ := hE_supp_mem x hne
          rcases (hear_spec he).2.1 x hmx with ⟨hz, rfl⟩ | ⟨⟨_, hu⟩, rfl⟩ | hv
          · rw [hcp] at hz; cases hz
          · rw [hcp] at hu; cases hu
          · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx (e.hdeg2 x hv)
        have hBEx : μBE.val x = x := by rw [unionDisjMatching_right μB μE hBE_disj hBx, hEx]
        have hCx : μC.val x = x := by
          by_contra hne
          exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx
            (Finset.mem_filter.mp (hC_supp x hne)).1
        have htcx : μtc.val x = x := by rw [unionDisjMatching_right μBE μC hBEC_disj hBEx, hCx]
        rw [effRank_eq_of_fix _ _ _ htcx, chosenPrivEnd_none_spec p D.oears μB hx hBx hcp]
      | some w =>
        have hsp := chosenPrivEnd_spec p D.oears μB hcp
        have hw_mem := hsp.2.2.1
        simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        obtain ⟨e, he, hw_end⟩ := hw_mem
        have hmx_eq : (earMatchFor p D μB e).val x = w := by
          rcases hw_end with ⟨rfl, rfl⟩ | ⟨hdual, rfl, rfl⟩
          · exact (hear_spec he).2.2.1 hcp
          · exact (hear_spec he).2.2.2.1 ⟨hdual, hcp⟩
        have hxw : w ≠ x := by
          intro heq
          have hw_d2 : w ∈ degTwoCore G := by
            rcases hw_end with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · exact e.hdeg2 _ (List.getLast_mem e.hne)
            · exact e.hdeg2 _ (List.head_mem e.hne)
          exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx (heq ▸ hw_d2)
        have hmx_ne : (earMatchFor p D μB e).val x ≠ x := hmx_eq ▸ hxw
        have hEx : μE.val x = w := by rw [hE_agree_ear he x hmx_ne, hmx_eq]
        have hBEx : μBE.val x = w := by rw [unionDisjMatching_right μB μE hBE_disj hBx, hEx]
        have htcx : μtc.val x = w := by
          rw [unionDisjMatching_left μBE μC hBEC_disj (hBEx ▸ hxw), hBEx]
        rw [effRank_eq_of_ne _ _ _ (htcx ▸ hxw), htcx, hsp.2.2.2]
  -- Helper: `x ∈ branchCore G` does NOT `2`-block any `w ∈ privEnds p D.oears x` under `μtc`.
  have hpriv_no_blk : ∀ {x w : V}, x ∈ branchCore G → w ∈ privEnds p D.oears x →
      effRank p (bestOutRank G p) μtc x < p.rank x w + 2 := by
    intro x w hx hw
    rw [heff_B hx]
    by_cases hBx : μB.val x ≠ x
    · rw [effRank_eq_of_ne _ _ _ hBx]
      exact hB_priv x hx hBx w hw
    · push_neg at hBx
      rw [effRank_eq_of_fix _ _ _ hBx]
      have hle := privRank_le_of_mem_privEnds p D.oears hw
      omega
  -- Helper: no `2`-blocking between `x ∈ branchCore G` and `y ∈ e.verts` (`e ∈ D.oears`).
  have hbr_ear_no_blk : ∀ {x y : V} {e : Ear G}, e ∈ D.oears →
      x ∈ branchCore G → y ∈ e.verts → G.Adj x y →
      ¬(p.rank x y + 2 ≤ effRank p (bestOutRank G p) μtc x ∧
        p.rank y x + 2 ≤ effRank p (bestOutRank G p) μtc y) := by
    intro x y e he hx hy hadj ⟨hbx, hby⟩
    rcases ear_verts_twoCore_nbrs e hy ((twoCore_partition G x).mpr (Or.inl hx)) hadj.symm with
      hx_e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx (e.hdeg2 x hx_e)
    · -- `(x, y) = (e.u, e.verts.head e.hne)`
      by_cases hu : earDualOwned p e ∧ chosenPrivEnd p D.oears μB e.u = some (e.verts.head e.hne)
      · have hw_priv : e.verts.head e.hne ∈ privEnds p D.oears e.u := by
          simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, he, Or.inr ⟨hu.1, rfl, rfl⟩⟩
        have := hpriv_no_blk hx hw_priv; omega
      · rcases (hear_spec he).2.2.2.2.2 hu with hy_ok | hdual | ⟨huz, hz, hloop⟩
        · have hy_eq : effRank p (bestOutRank G p) μtc (e.verts.head e.hne) =
              effRank p (bestOutRank G p) (earMatchFor p D μB e) (e.verts.head e.hne) := by
            simp only [effRank, htc_eq_ear he (List.head_mem e.hne)]
          omega
        · have hw_priv : e.verts.head e.hne ∈ privEnds p D.oears e.u := by
            simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e, he, Or.inr ⟨hdual, rfl, rfl⟩⟩
          have := hpriv_no_blk hx hw_priv; omega
        · -- `e.u = e.z` and `chosenPrivEnd e.z = some last` and `rank e.z last ≤ rank e.u head`.
          have hsp := chosenPrivEnd_spec p D.oears μB hz
          have hBx : μB.val e.u = e.u := huz ▸ hsp.2.1
          have heff_u : effRank p (bestOutRank G p) μtc e.u = p.rank e.z (e.verts.getLast e.hne) := by
            rw [heff_B hx, effRank_eq_of_fix _ _ _ hBx, huz, ← hsp.2.2.2]
          omega
    · -- `(x, y) = (e.z, e.verts.getLast e.hne)`
      have hw_priv : e.verts.getLast e.hne ∈ privEnds p D.oears e.z := by
        simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      have := hpriv_no_blk hx hw_priv; omega
  -- Extend `μtc` from `twoCore G` to all of `G` via `exists_twoCore_extension`!
  obtain ⟨μ, hacc, hkeep, hfix, hout⟩ := exists_twoCore_extension G p μtc htc_acc htc_supp
  refine ⟨μ, hacc, fun i j ⟨hadj, hne, hig, hjg⟩ ↦ ?_⟩
  by_cases hiC : i ∈ twoCore G
  · by_cases hjC : j ∈ twoCore G
    · have hri : p.rank i (μ.val i) = effRank p (bestOutRank G p) μtc i := by
        by_cases hm : μtc.val i = i
        · rw [effRank_eq_of_fix _ _ _ hm, hfix i hiC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep i hiC hm]
      have hrj : p.rank j (μ.val j) = effRank p (bestOutRank G p) μtc j := by
        by_cases hm : μtc.val j = j
        · rw [effRank_eq_of_fix _ _ _ hm, hfix j hjC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep j hjC hm]
      rw [hri] at hig; rw [hrj] at hjg
      rcases (twoCore_partition G i).mp hiC with hiB | hi2
      · rcases (twoCore_partition G j).mp hjC with hjB | hj2
        · -- Both in `branchCore G`.
          have hBne : μB.val i ≠ j := by
            intro hEq
            have hBi : μB.val i ≠ i := hEq ▸ hadj.ne.symm
            have hBEx : μBE.val i = j := by rw [unionDisjMatching_left μB μE hBE_disj hBi, hEq]
            have htcx : μtc.val i = j := by
              rw [unionDisjMatching_left μBE μC hBEC_disj (hBEx ▸ hadj.ne.symm), hBEx]
            exact hne (by rw [hkeep i hiC (htcx ▸ hadj.ne.symm), htcx])
          rw [heff_B hiB] at hig; rw [heff_B hjB] at hjg
          exact hB_stab i hiB j hjB hadj hBne ⟨hig, hjg⟩
        · -- `i ∈ branchCore G`, `j ∈ degTwoCore G`.
          have hq : (i, j) ∈ earHalfEdges G := by
            simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hiB, hj2⟩, hadj⟩
          obtain ⟨e, he, hmem⟩ := D.hcov (i, j) hq
          have hj_e : j ∈ e.verts := by
            simp only [Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact List.head_mem e.hne
            · exact List.getLast_mem e.hne
          exact hbr_ear_no_blk he hiB hj_e hadj ⟨hig, hjg⟩
      · rcases (twoCore_partition G j).mp hjC with hjB | hj2
        · -- `i ∈ degTwoCore G`, `j ∈ branchCore G`.
          have hq : (j, i) ∈ earHalfEdges G := by
            simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hjB, hi2⟩, hadj.symm⟩
          obtain ⟨e, he, hmem⟩ := D.hcov (j, i) hq
          have hi_e : i ∈ e.verts := by
            simp only [Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact List.head_mem e.hne
            · exact List.getLast_mem e.hne
          exact hbr_ear_no_blk he hjB hi_e hadj.symm ⟨hjg, hig⟩
        · -- Both in `degTwoCore G`.
          by_cases hiU : i ∈ unearDegTwo p D
          · have hjU : j ∈ unearDegTwo p D := unearDegTwo_closed p D hiU hjC hadj
            have hCne : μC.val i ≠ j := by
              intro hEq
              have htcx : μtc.val i = j := by rw [htc_eq_C hiU, hEq]
              exact hne (by rw [hkeep i hiC (htcx ▸ hadj.ne.symm), htcx])
            have heff_i : effRank p (bestOutRank G p) μtc i = effRank p (bestOutRank G p) μC i := by
              simp only [effRank, htc_eq_C hiU]
            have heff_j : effRank p (bestOutRank G p) μtc j = effRank p (bestOutRank G p) μC j := by
              simp only [effRank, htc_eq_C hjU]
            rw [heff_i] at hig; rw [heff_j] at hjg
            exact hC_stab i hiU j hjU hadj hCne ⟨hig, hjg⟩
          · simp only [unearDegTwo, Finset.mem_filter, hi2, true_and, not_forall, not_not] at hiU
            obtain ⟨e, he, hi_e⟩ := hiU
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hi_e
            rcases ear_twoCore_nbrs e idx hidx j hjC hadj with hj_prev | hj_nxt
            · by_cases h0 : idx = 0
              · subst h0; simp only [↓reduceDIte] at hj_prev
                exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu (hj_prev ▸ hj2)
              · simp only [h0, ↓reduceDIte] at hj_prev
                have hInt := (hear_spec he).2.2.2.2.1 (idx - 1) (by omega)
                have hstep : e.verts[idx - 1 + 1] = e.verts[idx] := by congr 1; omega
                rw [hstep] at hInt
                have hj_e : j ∈ e.verts := hj_prev ▸ List.getElem_mem _
                have heff_i : effRank p (bestOutRank G p) μtc e.verts[idx] =
                    effRank p (bestOutRank G p) (earMatchFor p D μB e) e.verts[idx] := by
                  simp only [effRank, htc_eq_ear he hi_e]
                have heff_j : effRank p (bestOutRank G p) μtc j =
                    effRank p (bestOutRank G p) (earMatchFor p D μB e) j := by
                  simp only [effRank, htc_eq_ear he hj_e]
                rw [heff_i] at hig; rw [heff_j, hj_prev] at hjg; rw [hj_prev] at hig
                have hme_ne : (earMatchFor p D μB e).val e.verts[idx - 1] ≠ e.verts[idx] := by
                  intro hEq
                  have htcj : μtc.val j = e.verts[idx] := by
                    rw [htc_eq_ear he hj_e, hj_prev, hEq]
                  have hμj : μ.val j = e.verts[idx] := by
                    rw [hkeep j hjC (htcj ▸ hadj.ne), htcj]
                  exact hne (by rw [← hμj, μ.prop j])
                exact hInt hme_ne ⟨hjg, hig⟩
            · by_cases h1 : idx + 1 < e.verts.length
              · simp only [h1, ↓reduceDIte] at hj_nxt
                have hInt := (hear_spec he).2.2.2.2.1 idx h1
                have hj_e : j ∈ e.verts := hj_nxt ▸ List.getElem_mem _
                have heff_i : effRank p (bestOutRank G p) μtc e.verts[idx] =
                    effRank p (bestOutRank G p) (earMatchFor p D μB e) e.verts[idx] := by
                  simp only [effRank, htc_eq_ear he hi_e]
                have heff_j : effRank p (bestOutRank G p) μtc j =
                    effRank p (bestOutRank G p) (earMatchFor p D μB e) j := by
                  simp only [effRank, htc_eq_ear he hj_e]
                rw [heff_i] at hig; rw [heff_j, hj_nxt] at hjg; rw [hj_nxt] at hig
                have hme_ne : (earMatchFor p D μB e).val e.verts[idx] ≠ e.verts[idx + 1] := by
                  intro hEq
                  have htci : μtc.val e.verts[idx] = j := by
                    rw [htc_eq_ear he hi_e, hEq, ← hj_nxt]
                  exact hne (by rw [hkeep _ hiC (htci ▸ hadj.ne.symm), htci])
                exact hInt hme_ne ⟨hig, hjg⟩
              · simp only [h1, ↓reduceDIte] at hj_nxt
                exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz (hj_nxt ▸ hj2)
    · have h1 := p.rank_pos i j hadj
      have h2 := p.rank_pos j i hadj.symm
      rcases hout i j hadj (Or.inr hjC) hne with h | h <;> omega
  · have h1 := p.rank_pos i j hadj
    have h2 := p.rank_pos j i hadj.symm
    rcases hout i j hadj (Or.inl hiC) hne with h | h <;> omega

/-- If at most `2` branch vertices have `privRank ≥ 5`, then `G` admits a `2`-stable matching. -/
private lemma exists_kStable_of_two_high_privRank {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p)
    (hcard : ((branchCore G).filter (fun v ↦ 5 ≤ privRank p D.oears v)).card ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  let H := (branchCore G).filter (fun v ↦ 5 ≤ privRank p D.oears v)
  obtain ⟨μB, hB_acc, hB_supp, hB_rk, hB_stab⟩ :=
    exists_twoHighDeg_matching_on_subset (G := G) p (privRank p D.oears) (k := 2) (by omega)
      (branchCore G) H (Finset.filter_subset _ _) hcard
      (fun v hv hvH ↦ by
        simp only [H, Finset.mem_filter, hv, true_and, not_le] at hvH
        omega)
  refine stitch_branch_matching_to_kStable p D μB hB_acc hB_supp (fun x hx hne w hw ↦ ?_) hB_stab
  have h1 := hB_rk x hx hne
  have h2 := privRank_le_of_mem_privEnds p D.oears hw
  omega
/-! ### Section 4b: Excess accounting under `FeedbackEdgeLe G 5` -/

/-- For any predicate `P` on `branchCore G`, the number of ear half-edges `(v, w)` with `P v`
equals `(oears.filter (P e.u)).length + (oears.filter (P e.z)).length`. -/
private lemma card_earHalfEdges_filter_fst {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (P : V → Prop) [DecidablePred P] :
    ((earHalfEdges G).filter (fun q ↦ P q.1)).card =
      (D.oears.filter (fun e ↦ decide (P e.u))).length +
      (D.oears.filter (fun e ↦ decide (P e.z))).length := by
  classical
  -- Build the list of all `2 * D.oears.length` half-edges `(e.u, head)` and `(e.z, last)`.
  let L : List (V × V) :=
    D.oears.flatMap (fun e ↦ [(e.u, e.verts.head e.hne), (e.z, e.verts.getLast e.hne)])
  have hL_len : L.length = 2 * D.oears.length := by
    simp only [L, List.length_flatMap]
    have hconst : ∀ e ∈ D.oears,
        ([(e.u, e.verts.head e.hne), (e.z, e.verts.getLast e.hne)] : List (V × V)).length = 2 :=
      fun _ _ ↦ rfl
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have hL_sub : ∀ q ∈ L, q ∈ earHalfEdges G := by
    intro q hq
    simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨e, _, rfl | rfl⟩ := hq
    · simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨e.hu, e.hdeg2 _ (List.head_mem e.hne)⟩, e.hadj_u⟩
    · simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨e.hz, e.hdeg2 _ (List.getLast_mem e.hne)⟩, e.hadj_z.symm⟩
  have hL_cov : ∀ q ∈ earHalfEdges G, q ∈ L := by
    intro q hq
    obtain ⟨e, he, hmem⟩ := D.hcov q hq
    simp only [L, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨e, he, hmem⟩
  -- Since `L.toFinset = earHalfEdges G` and `L.length = (earHalfEdges G).card`, `L` is `Nodup`.
  have hL_toFinset : L.toFinset = earHalfEdges G := by
    ext q; simp only [List.mem_toFinset]
    exact ⟨hL_sub q, hL_cov q⟩
  have hL_nodup : L.Nodup := by
    have hcard : L.toFinset.card = L.length := by rw [hL_toFinset, hL_len, D.hlen]
    have hdedup : L.dedup.length = L.length := by simpa [List.card_toFinset] using hcard
    have hsub := List.dedup_sublist L
    have heq := List.Sublist.eq_of_length hsub hdedup
    exact heq ▸ List.nodup_dedup L
  have hfilt_eq : ((earHalfEdges G).filter (fun q ↦ P q.1)) =
      (L.filter (fun q ↦ decide (P q.1))).toFinset := by
    ext q
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      ← hL_toFinset]
  rw [hfilt_eq, List.toFinset_card_of_nodup (hL_nodup.filter _)]
  -- Compute `(L.filter (P ·.1)).length` by induction on `D.oears`.
  have haux : ∀ (es : List (Ear G)),
      ((es.flatMap (fun e ↦ [(e.u, e.verts.head e.hne), (e.z, e.verts.getLast e.hne)])).filter
        (fun q ↦ decide (P q.1))).length =
      (es.filter (fun e ↦ decide (P e.u))).length +
      (es.filter (fun e ↦ decide (P e.z))).length := by
    intro es
    induction es with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons, ih]
      cases decide (P e.u) <;> cases decide (P e.z) <;> simp <;> omega
  exact haux D.oears

/-- The number of oriented ears with `e.z ∈ S` is at most `∑ v ∈ S, (privEnds p D.oears v).card`. -/
private lemma count_z_mem_le_sum_privEnds {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (S : Finset V) :
    (D.oears.filter (fun e ↦ decide (e.z ∈ S))).length ≤
      ∑ v ∈ S, (privEnds p D.oears v).card := by
  classical
  -- Map each ear index `i` with `D.oears[i].z ∈ S` to `(D.oears[i].z, D.oears[i].verts.getLast)`.
  let I : Finset (Fin D.oears.length) :=
    Finset.univ.filter (fun i ↦ D.oears[i.1].z ∈ S)
  have hI_card : I.card = (D.oears.filter (fun e ↦ decide (e.z ∈ S))).length := by
    have h1 : (D.oears.filter (fun e ↦ decide (e.z ∈ S))).length =
        (List.finRange D.oears.length |>.filter (fun i ↦ decide (D.oears[i.1].z ∈ S))).length := by
      have hmap : D.oears = (List.finRange D.oears.length).map (fun i ↦ D.oears[i.1]) := by
        refine List.ext_getElem (by simp) (fun k hk _ ↦ by simp)
      conv_lhs => rw [hmap, List.filter_map, List.length_map]
      rfl
    rw [h1]
    have hnd : (List.finRange D.oears.length |>.filter (fun i ↦ decide (D.oears[i.1].z ∈ S))).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp [I]
  let f : Fin D.oears.length → V × V :=
    fun i ↦ (D.oears[i.1].z, D.oears[i.1].verts.getLast D.oears[i.1].hne)
  have hf_inj : Set.InjOn f I := by
    intro i _ j _ heq
    by_contra hij
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hw : D.oears[i.1].verts.getLast D.oears[i.1].hne =
        D.oears[j.1].verts.getLast D.oears[j.1].hne := congrArg Prod.snd heq
    exact D.hdisj i.1 j.1 i.2 j.2 hne _ (List.getLast_mem _) (hw.symm ▸ List.getLast_mem _)
  let T : Finset (V × V) := S.biUnion (fun v ↦ (privEnds p D.oears v).map
    ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
  have hf_sub : I.image f ⊆ T := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hzS : D.oears[i.1].z ∈ S := (Finset.mem_filter.mp hi).2
    refine Finset.mem_biUnion.mpr ⟨D.oears[i.1].z, hzS, ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨D.oears[i.1].verts.getLast D.oears[i.1].hne, ?_, rfl⟩
    simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨D.oears[i.1], List.getElem_mem i.2, Or.inl ⟨rfl, rfl⟩⟩
  have hT_card : T.card = ∑ v ∈ S, (privEnds p D.oears v).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ Finset.card_map _
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq1 hq2
      obtain ⟨_, _, rfl⟩ := hq1
      obtain ⟨_, _, h2⟩ := hq2
      exact hne (Prod.mk.inj h2).1.symm
  calc (D.oears.filter (fun e ↦ decide (e.z ∈ S))).length
      = I.card := hI_card.symm
    _ = (I.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ T.card := Finset.card_le_card hf_sub
    _ = ∑ v ∈ S, (privEnds p D.oears v).card := hT_card

/-- Structural characterization of the unique tight configuration (`Subcase 4.2`) arising when
`FeedbackEdgeLe G 5` and `|{v ∈ branchCore G : privRank v ≥ 5}| ≥ 3`. -/
private structure Subcase42Data {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) where
  H : Finset V
  Q : Finset V
  hHQ_union : H ∪ Q = branchCore G
  hHQ_disj : Disjoint H Q
  hH_card : H.card = 3
  hQ_card : Q.card = 2
  hH_clique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v
  hQ_indep : ∀ x ∈ Q, ∀ y ∈ Q, ¬G.Adj x y
  hH_deg : ∀ h ∈ H, twoCoreDeg G h = 4
  hH_priv : ∀ h ∈ H, privEnds p D.oears h = ∅
  hH_bor : ∀ h ∈ H, bestOutRank G p h = 5
  hQ_deg : ∀ q ∈ Q, twoCoreDeg G q = 3
  hQ_bor : ∀ q ∈ Q, bestOutRank G p q ≤ 4
  hears : ∀ e ∈ D.oears, e.u ∈ H ∧ e.z ∈ Q ∧ EarUsableAtZ p e

/-- **Section 4b Excess Accounting:** Under `FeedbackEdgeLe G 5`, either `H = {v ∈ branchCore G :
5 ≤ privRank v}` has `H.card ≤ 2` (handled immediately by `exists_kStable_of_two_high_privRank`),
or the graph satisfies `Subcase42Data p D`. -/
private lemma feedbackEdgeLe_five_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (hfe : FeedbackEdgeLe G 5) :
    ((branchCore G).filter (fun v ↦ 5 ≤ privRank p D.oears v)).card ≤ 2 ∨
    Nonempty (Subcase42Data p D) := by
  classical
  let H : Finset V := (branchCore G).filter (fun v ↦ 5 ≤ privRank p D.oears v)
  let Q : Finset V := branchCore G \ H
  by_cases hle2 : H.card ≤ 2
  · exact Or.inl hle2
  push_neg at hle2
  have hH_ge3 : 3 ≤ H.card := hle2
  have hH_sub : H ⊆ branchCore G := Finset.filter_subset _ _
  have hQ_sub : Q ⊆ branchCore G := Finset.sdiff_subset
  have hHQ_union : H ∪ Q = branchCore G := Finset.union_sdiff_of_subset hH_sub
  have hHQ_disj : Disjoint H Q := Finset.disjoint_sdiff
  have htc_ne : (twoCore G).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    exact ⟨v, (twoCore_partition G v).mpr (Or.inl (hH_sub hv))⟩
  -- Total excess bound `∑ v ∈ branchCore G, (twoCoreDeg G v - 2) ≤ 8`.
  have hsum_all : ∑ v ∈ branchCore G, (twoCoreDeg G v - 2) ≤ 8 := by
    have h1 := sum_twoCoreDeg_sub_two_le hfe htc_ne
    have hsub : branchCore G ⊆ twoCore G := fun v hv ↦ (twoCore_partition G v).mpr (Or.inl hv)
    have h2 : ∑ v ∈ branchCore G, (twoCoreDeg G v - 2) ≤ ∑ v ∈ twoCore G, (twoCoreDeg G v - 2) :=
      Finset.sum_le_sum_of_subset hsub
    omega
  set E_H : ℕ := ∑ h ∈ H, (twoCoreDeg G h - 2)
  set E_Q : ℕ := ∑ q ∈ Q, (twoCoreDeg G q - 2)
  set P_H : ℕ := ∑ h ∈ H, (privEnds p D.oears h).card
  have hE_sum : E_H + E_Q ≤ 8 := by
    have hsplit : E_H + E_Q = ∑ v ∈ branchCore G, (twoCoreDeg G v - 2) := by
      rw [← hHQ_union, Finset.sum_union hHQ_disj]
    omega
  -- Per-vertex excess lower bounds in `H` and `Q`.
  have hH_excess : ∀ h ∈ H, 2 + (privEnds p D.oears h).card ≤ twoCoreDeg G h - 2 := by
    intro h hh
    have hpr : 5 ≤ privRank p D.oears h := (Finset.mem_filter.mp hh).2
    have hadd := privRank_add_privEnds_le p D.oears h
    omega
  have hQ_excess : ∀ q ∈ Q, 1 ≤ twoCoreDeg G q - 2 := by
    intro q hq
    have hdeg3 : 3 ≤ twoCoreDeg G q := (Finset.mem_filter.mp (hQ_sub hq)).2
    omega
  have hEH_ge : 2 * H.card + P_H ≤ E_H := by
    calc 2 * H.card + P_H
        = ∑ _h ∈ H, 2 + ∑ h ∈ H, (privEnds p D.oears h).card := by simp [mul_comm, P_H]
      _ = ∑ h ∈ H, (2 + (privEnds p D.oears h).card) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ h ∈ H, (twoCoreDeg G h - 2) := Finset.sum_le_sum hH_excess
  have hEQ_ge : Q.card ≤ E_Q := by
    calc Q.card = ∑ _q ∈ Q, 1 := by simp
      _ ≤ ∑ q ∈ Q, (twoCoreDeg G q - 2) := Finset.sum_le_sum hQ_excess
  -- Decompose `twoCoreDeg G v` into `H`-neighbors + `Q`-neighbors + `degTwoCore`-neighbors.
  have hdeg_split : ∀ v : V, twoCoreDeg G v =
      (H.filter (G.Adj v)).card + (Q.filter (G.Adj v)).card +
      ((degTwoCore G).filter (G.Adj v)).card := by
    intro v
    have h1 : (twoCore G).filter (G.Adj v) =
        (branchCore G).filter (G.Adj v) ∪ (degTwoCore G).filter (G.Adj v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union, twoCore_partition]
      tauto
    have h2 : (branchCore G).filter (G.Adj v) =
        H.filter (G.Adj v) ∪ Q.filter (G.Adj v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union, ← hHQ_union]
      tauto
    have hd1 : Disjoint ((branchCore G).filter (G.Adj v)) ((degTwoCore G).filter (G.Adj v)) :=
      Finset.disjoint_filter_filter (branchCore_disj_degTwoCore G)
    have hd2 : Disjoint (H.filter (G.Adj v)) (Q.filter (G.Adj v)) :=
      Finset.disjoint_filter_filter hHQ_disj
    rw [twoCoreDeg, h1, Finset.card_union_of_disjoint hd1, h2, Finset.card_union_of_disjoint hd2]
  -- Count `H`-`Q` direct edges symmetrically: `∑ h ∈ H, |Q ∩ N(h)| = ∑ q ∈ Q, |H ∩ N(q)|`.
  set d_HQ : ℕ := ∑ h ∈ H, (Q.filter (G.Adj h)).card
  have hdHQ_symm : ∑ q ∈ Q, (H.filter (G.Adj q)).card = d_HQ := by
    have h1 : d_HQ = ((H ×ˢ Q).filter (fun e ↦ G.Adj e.1 e.2)).card := by
      simp only [d_HQ, Finset.card_filter, Finset.sum_product]
    have h2 : ∑ q ∈ Q, (H.filter (G.Adj q)).card =
        ((Q ×ˢ H).filter (fun e ↦ G.Adj e.1 e.2)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
    rw [h2, h1]
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
    · intro e₁ _ e₂ _ heq
      cases e₁; cases e₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product] at he
      exact ⟨(e.2, e.1), by simp [he.1.1, he.1.2, he.2.symm], rfl⟩
  set d_QQ : ℕ := ∑ q ∈ Q, (Q.filter (G.Adj q)).card
  -- Count ear half-edges incident to `H` and `Q`.
  set uH : ℕ := (D.oears.filter (fun e ↦ decide (e.u ∈ H))).length
  set zH : ℕ := (D.oears.filter (fun e ↦ decide (e.z ∈ H))).length
  set uQ : ℕ := (D.oears.filter (fun e ↦ decide (e.u ∈ Q))).length
  set zQ : ℕ := (D.oears.filter (fun e ↦ decide (e.z ∈ Q))).length
  have hsum_deg2_S : ∀ S : Finset V, S ⊆ branchCore G →
      ∑ v ∈ S, ((degTwoCore G).filter (G.Adj v)).card =
        ((earHalfEdges G).filter (fun q ↦ q.1 ∈ S)).card := by
    intro S hS
    have h1 : ((earHalfEdges G).filter (fun q ↦ q.1 ∈ S)).card =
        ((S ×ˢ degTwoCore G).filter (fun q ↦ G.Adj q.1 q.2)).card := by
      congr 1; ext ⟨a, b⟩
      simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨_, hb⟩, hadj⟩, haS⟩ ↦ ⟨⟨haS, hb⟩, hadj⟩,
        fun ⟨⟨haS, hb⟩, hadj⟩ ↦ ⟨⟨⟨hS haS, hb⟩, hadj⟩, haS⟩⟩
    rw [h1]
    simp only [Finset.card_filter, Finset.sum_product]
  have hdeg2_H : ∑ h ∈ H, ((degTwoCore G).filter (G.Adj h)).card = uH + zH := by
    rw [hsum_deg2_S H hH_sub]; exact card_earHalfEdges_filter_fst p D (· ∈ H)
  have hdeg2_Q : ∑ q ∈ Q, ((degTwoCore G).filter (G.Adj q)).card = uQ + zQ := by
    rw [hsum_deg2_S Q hQ_sub]; exact card_earHalfEdges_filter_fst p D (· ∈ Q)
  -- Partition `D.oears` by `e.u ∈ H` vs `e.u ∈ Q` (and same for `e.z`).
  have hu_tot : uH + uQ = D.oears.length := by
    have haux : ∀ (es : List (Ear G)), (∀ e ∈ es, e.u ∈ branchCore G) →
        (es.filter (fun e ↦ decide (e.u ∈ H))).length +
        (es.filter (fun e ↦ decide (e.u ∈ Q))).length = es.length := by
      intro es hes
      induction es with
      | nil => simp
      | cons e rest ih =>
        have hmem : e.u ∈ H ∨ e.u ∈ Q := by
          have := hes e (List.mem_cons_self ..); rwa [← hHQ_union, Finset.mem_union] at this
        have hnot : ¬(e.u ∈ H ∧ e.u ∈ Q) := fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hHQ_disj h1 h2
        have hrest := ih (fun e' he' ↦ hes e' (List.mem_cons_of_mem _ he'))
        simp only [List.filter_cons, List.length_cons]
        rcases hmem with h1 | h2
        · have h2' : e.u ∉ Q := fun h ↦ hnot ⟨h1, h⟩
          simp [h1, h2']; omega
        · have h1' : e.u ∉ H := fun h ↦ hnot ⟨h, h2⟩
          simp [h1', h2]; omega
    exact haux D.oears (fun e _ ↦ e.hu)
  have hz_tot : zH + zQ = D.oears.length := by
    have haux : ∀ (es : List (Ear G)), (∀ e ∈ es, e.z ∈ branchCore G) →
        (es.filter (fun e ↦ decide (e.z ∈ H))).length +
        (es.filter (fun e ↦ decide (e.z ∈ Q))).length = es.length := by
      intro es hes
      induction es with
      | nil => simp
      | cons e rest ih =>
        have hmem : e.z ∈ H ∨ e.z ∈ Q := by
          have := hes e (List.mem_cons_self ..); rwa [← hHQ_union, Finset.mem_union] at this
        have hnot : ¬(e.z ∈ H ∧ e.z ∈ Q) := fun ⟨h1, h2⟩ ↦ Finset.disjoint_left.mp hHQ_disj h1 h2
        have hrest := ih (fun e' he' ↦ hes e' (List.mem_cons_of_mem _ he'))
        simp only [List.filter_cons, List.length_cons]
        rcases hmem with h1 | h2
        · have h2' : e.z ∉ Q := fun h ↦ hnot ⟨h1, h⟩
          simp [h1, h2']; omega
        · have h1' : e.z ∉ H := fun h ↦ hnot ⟨h, h2⟩
          simp [h1', h2]; omega
    exact haux D.oears (fun e _ ↦ e.hz)
  have hzH_le_PH : zH ≤ P_H := count_z_mem_le_sum_privEnds p D H
  -- Sum `hdeg_split` over `H` and over `Q`.
  have hsum_H_deg : E_H + 2 * H.card =
      (∑ h ∈ H, (H.filter (G.Adj h)).card) + d_HQ + (uH + zH) := by
    have h1 : E_H + 2 * H.card = ∑ h ∈ H, twoCoreDeg G h := by
      calc E_H + 2 * H.card
          = ∑ h ∈ H, (twoCoreDeg G h - 2) + ∑ _h ∈ H, 2 := by simp [mul_comm, E_H]
        _ = ∑ h ∈ H, ((twoCoreDeg G h - 2) + 2) := (Finset.sum_add_distrib).symm
        _ = ∑ h ∈ H, twoCoreDeg G h := Finset.sum_congr rfl fun h hh ↦ by
            have := hH_excess h hh; omega
    rw [h1]
    calc ∑ h ∈ H, twoCoreDeg G h
        = ∑ h ∈ H, ((H.filter (G.Adj h)).card + (Q.filter (G.Adj h)).card +
            ((degTwoCore G).filter (G.Adj h)).card) := Finset.sum_congr rfl fun h _ ↦ hdeg_split h
      _ = (∑ h ∈ H, (H.filter (G.Adj h)).card) + d_HQ + (uH + zH) := by
          simp only [Finset.sum_add_distrib, d_HQ, hdeg2_H]
  have hsum_Q_deg : E_Q + 2 * Q.card = d_HQ + d_QQ + (uQ + zQ) := by
    have h1 : E_Q + 2 * Q.card = ∑ q ∈ Q, twoCoreDeg G q := by
      calc E_Q + 2 * Q.card
          = ∑ q ∈ Q, (twoCoreDeg G q - 2) + ∑ _q ∈ Q, 2 := by simp [mul_comm, E_Q]
        _ = ∑ q ∈ Q, ((twoCoreDeg G q - 2) + 2) := (Finset.sum_add_distrib).symm
        _ = ∑ q ∈ Q, twoCoreDeg G q := Finset.sum_congr rfl fun q hq ↦ by
            have := hQ_excess q hq; omega
    rw [h1]
    calc ∑ q ∈ Q, twoCoreDeg G q
        = ∑ q ∈ Q, ((H.filter (G.Adj q)).card + (Q.filter (G.Adj q)).card +
            ((degTwoCore G).filter (G.Adj q)).card) := Finset.sum_congr rfl fun q _ ↦ hdeg_split q
      _ = d_HQ + d_QQ + (uQ + zQ) := by
          simp only [Finset.sum_add_distrib, hdHQ_symm, d_QQ, hdeg2_Q]
  -- Every `h ∈ H` has at most `H.card - 1` neighbors in `H` (simple graph: `¬G.Adj h h`).
  have hH_int_le : ∀ h ∈ H, (H.filter (G.Adj h)).card ≤ H.card - 1 := by
    intro h hh
    have hsub : H.filter (G.Adj h) ⊆ H.erase h := fun w hw ↦ by
      simp only [Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hh] at this
    exact this
  have hsum_H_int_le : ∑ h ∈ H, (H.filter (G.Adj h)).card ≤ H.card * (H.card - 1) := by
    calc ∑ h ∈ H, (H.filter (G.Adj h)).card
        ≤ ∑ _h ∈ H, (H.card - 1) := Finset.sum_le_sum hH_int_le
      _ = H.card * (H.card - 1) := by simp
  -- NOW THE ONE-SHOT MASTER INEQUALITY!
  -- First force `H.card = 3` (since `H.card ≥ 4 ⇒ 2 * H.card ≤ E_H ≤ 8 ⇒ H.card = 4, Q.card = 0, E_H = 8, P_H = 0, zH = 0`,
  -- then `d_HQ = 0, uQ = 0, zQ = 0, uH = 0`, giving `E_H + 8 = 16 ≤ 4 * 3 = 12`, contradiction!).
  have hH_card : H.card = 3 := by
    by_contra hne3
    have hge4 : 4 ≤ H.card := by omega
    have hH4 : H.card = 4 := by omega
    have hQ0 : Q.card = 0 := by omega
    have hEQ0 : E_Q = 0 := by omega
    have hPH0 : P_H = 0 := by omega
    have hzH0 : zH = 0 := by omega
    have huQ0 : uQ = 0 := by omega
    have hzQ0 : zQ = 0 := by omega
    have hdHQ0 : d_HQ = 0 := by omega
    have hsum12 : ∑ h ∈ H, (H.filter (G.Adj h)).card ≤ 12 := by
      have := hsum_H_int_le; rw [hH4] at this; exact this
    omega
  -- Now with `H.card = 3`, `hsum_H_int_le` gives `∑ h ∈ H, |H ∩ N(h)| ≤ 6 = 2 * H.card`!
  have hsum_H_int_le6 : ∑ h ∈ H, (H.filter (G.Adj h)).card ≤ 6 := by
    have := hsum_H_int_le; rw [hH_card] at this; exact this
  -- Master equality chain!
  have hQ_card : Q.card = 2 := by omega
  have huQ0 : uQ = 0 := by omega
  have hdQQ0 : d_QQ = 0 := by omega
  have hEQ2 : E_Q = 2 := by omega
  have hEH6 : E_H = 6 := by omega
  have hPH0 : P_H = 0 := by omega
  have hzH0 : zH = 0 := by omega
  have hsum_H_int_eq6 : ∑ h ∈ H, (H.filter (G.Adj h)).card = 6 := by omega
  -- Extract every single structural fact for `Subcase42Data`!
  have hH_priv : ∀ h ∈ H, privEnds p D.oears h = ∅ := by
    intro h hh
    have h0 : (privEnds p D.oears h).card = 0 := by
      have hle : (privEnds p D.oears h).card ≤ P_H :=
        Finset.single_le_sum (f := fun v ↦ (privEnds p D.oears v).card)
          (fun _ _ ↦ Nat.zero_le _) hh
      omega
    exact Finset.card_eq_zero.mp h0
  have hH_deg : ∀ h ∈ H, twoCoreDeg G h = 4 := by
    intro h hh
    have hge : 2 ≤ twoCoreDeg G h - 2 := by have := hH_excess h hh; omega
    by_contra hne
    have hgt : 3 ≤ twoCoreDeg G h - 2 := by omega
    have hsum_gt : 7 ≤ E_H := by
      have hsplit : (twoCoreDeg G h - 2) + ∑ v ∈ H.erase h, (twoCoreDeg G v - 2) = E_H :=
        Finset.add_sum_erase H (fun v ↦ twoCoreDeg G v - 2) hh
      have hrest : ∑ v ∈ H.erase h, 2 ≤ ∑ v ∈ H.erase h, (twoCoreDeg G v - 2) :=
        Finset.sum_le_sum fun v hv ↦ by
          have := hH_excess v (Finset.mem_of_mem_erase hv); omega
      simp only [Finset.sum_const, Finset.card_erase_of_mem hh, hH_card, smul_eq_mul] at hrest
      omega
    omega
  have hQ_deg : ∀ q ∈ Q, twoCoreDeg G q = 3 := by
    intro q hq
    have hge : 1 ≤ twoCoreDeg G q - 2 := hQ_excess q hq
    by_contra hne
    have hgt : 2 ≤ twoCoreDeg G q - 2 := by omega
    have hsum_gt : 3 ≤ E_Q := by
      have hsplit : (twoCoreDeg G q - 2) + ∑ v ∈ Q.erase q, (twoCoreDeg G v - 2) = E_Q :=
        Finset.add_sum_erase Q (fun v ↦ twoCoreDeg G v - 2) hq
      have hrest : ∑ v ∈ Q.erase q, 1 ≤ ∑ v ∈ Q.erase q, (twoCoreDeg G v - 2) :=
        Finset.sum_le_sum fun v hv ↦ hQ_excess v (Finset.mem_of_mem_erase hv)
      simp only [Finset.sum_const, Finset.card_erase_of_mem hq, hQ_card, smul_eq_mul] at hrest
      omega
    omega
  have hH_clique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    have hu_card2 : (H.filter (G.Adj u)).card = 2 := by
      have hle2' : (H.filter (G.Adj u)).card ≤ 2 := by have := hH_int_le u hu; omega
      by_contra hne2
      have hlt2 : (H.filter (G.Adj u)).card ≤ 1 := by omega
      have hsum_lt6 : ∑ h ∈ H, (H.filter (G.Adj h)).card ≤ 5 := by
        have hsplit : (H.filter (G.Adj u)).card +
            ∑ h ∈ H.erase u, (H.filter (G.Adj h)).card =
            ∑ h ∈ H, (H.filter (G.Adj h)).card :=
          Finset.add_sum_erase H (fun h ↦ (H.filter (G.Adj h)).card) hu
        have hrest : ∑ h ∈ H.erase u, (H.filter (G.Adj h)).card ≤ ∑ _h ∈ H.erase u, 2 :=
          Finset.sum_le_sum fun h hh ↦ by
            have := hH_int_le h (Finset.mem_of_mem_erase hh); omega
        simp only [Finset.sum_const, Finset.card_erase_of_mem hu, hH_card, smul_eq_mul] at hrest
        omega
      omega
    have hsub : H.filter (G.Adj u) ⊆ H.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
        (Finset.mem_filter.mp hw).1⟩
    have heq : H.filter (G.Adj u) = H.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hu, hH_card, hu_card2])
    have hv_in : v ∈ H.filter (G.Adj u) := heq ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    exact (Finset.mem_filter.mp hv_in).2
  have hQ_indep : ∀ x ∈ Q, ∀ y ∈ Q, ¬G.Adj x y := by
    intro x hx y hy hadj
    have h0 : (Q.filter (G.Adj x)).card = 0 := by
      have hle : (Q.filter (G.Adj x)).card ≤ d_QQ :=
        Finset.single_le_sum (f := fun q ↦ (Q.filter (G.Adj q)).card)
          (fun _ _ ↦ Nat.zero_le _) hx
      omega
    have hpos : 0 < (Q.filter (G.Adj x)).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
    omega
  have hH_bor : ∀ h ∈ H, bestOutRank G p h = 5 := by
    intro h hh
    have h1 := bestOutRank_le_twoCoreDeg_add_one G p h
    have h2 := hH_deg h hh
    have h3 : 5 ≤ privRank p D.oears h := (Finset.mem_filter.mp hh).2
    have h4 := privRank_le_bestOutRank p D.oears h
    omega
  have hQ_bor : ∀ q ∈ Q, bestOutRank G p q ≤ 4 := by
    intro q hq
    have h1 := bestOutRank_le_twoCoreDeg_add_one G p q
    have h2 := hQ_deg q hq
    omega
  have hears : ∀ e ∈ D.oears, e.u ∈ H ∧ e.z ∈ Q ∧ EarUsableAtZ p e := by
    intro e he
    have hu_notQ : e.u ∉ Q := by
      intro hmem
      have hpos : 0 < uQ := List.length_pos_of_mem
        (List.mem_filter.mpr ⟨he, decide_eq_true hmem⟩)
      omega
    have huH : e.u ∈ H :=
      (Finset.mem_union.mp (hHQ_union.symm ▸ e.hu)).resolve_right hu_notQ
    have hz_notH : e.z ∉ H := by
      intro hmem
      have hpos : 0 < zH := List.length_pos_of_mem
        (List.mem_filter.mpr ⟨he, decide_eq_true hmem⟩)
      omega
    have hzQ : e.z ∈ Q :=
      (Finset.mem_union.mp (hHQ_union.symm ▸ e.hz)).resolve_left hz_notH
    have hus : EarUsableAtZ p e := by
      by_contra hno
      have huz : e.u ≠ e.z := fun h ↦ Finset.disjoint_left.mp hHQ_disj huH (h ▸ hzQ)
      have hmem : e.verts.head e.hne ∈ privEnds p D.oears e.u := by
        simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, Or.inr ⟨⟨hno, huz⟩, rfl, rfl⟩⟩
      rw [hH_priv e.u huH] at hmem
      exact Finset.notMem_empty _ hmem
    exact ⟨huH, hzQ, hus⟩
  exact Or.inr ⟨⟨H, Q, hHQ_union, hHQ_disj, hH_card, hQ_card, hH_clique, hQ_indep,
    hH_deg, hH_priv, hH_bor, hQ_deg, hQ_bor, hears⟩⟩
/-! ### Section 4c: Subcase 4.2 (`|H| = 3`, `|Q| = 2`) and `FeedbackEdgeLe G 5 → GraphBound G 2` -/

/-- Every rank `r` with `1 ≤ r < bestOutRank G p v` is achieved by some `twoCore` neighbor of `v`. -/
private lemma exists_twoCore_nbr_of_rank_lt_bestOutRank {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (v : V) {r : ℕ} (hr1 : 1 ≤ r) (hr : r < bestOutRank G p v) :
    ∃ w ∈ twoCore G, G.Adj v w ∧ p.rank v w = r := by
  classical
  have hle_deg : r ≤ G.degree v := by
    have hbor_le : bestOutRank G p v ≤ G.degree v + 1 := by
      unfold bestOutRank
      dsimp only
      split_ifs with hne
      · have hmem := (Finset.exists_min_image _ (p.rank v) hne).choose_spec.1
        have hadj : G.Adj v _ := (Finset.mem_filter.mp hmem).2
        have hle := p.rank_le v _ hadj
        omega
      · rw [p.rank_self v]
    omega
  -- By surjectivity of `p.rank v` on `G.neighborFinset v`, pick `w` with `G.Adj v w ∧ p.rank v w = r`.
  let N : Finset V := G.neighborFinset v
  have hN_card : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have himg_sub : N.image (p.rank v) ⊆ Finset.Icc 1 N.card := by
    intro k hk
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    exact Finset.mem_Icc.mpr ⟨p.rank_pos v w hadj, hN_card.symm ▸ p.rank_le v w hadj⟩
  have hinj : Set.InjOn (p.rank v) N := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact p.rank_inj v w₁ w₂ ((G.mem_neighborFinset v w₁).mp hw₁)
      ((G.mem_neighborFinset v w₂).mp hw₂) heq
  have himg_eq : N.image (p.rank v) = Finset.Icc 1 N.card :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega)
  have hr_in : r ∈ N.image (p.rank v) := himg_eq ▸ Finset.mem_Icc.mpr ⟨hr1, by omega⟩
  obtain ⟨w, hw, hrw⟩ := Finset.mem_image.mp hr_in
  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
  have hw_tc : w ∈ twoCore G := by
    by_contra hout
    have hmem_out : w ∈ (Finset.univ \ twoCore G).filter (G.Adj v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩, hadj⟩
    have hne : ((Finset.univ \ twoCore G).filter (G.Adj v)).Nonempty := ⟨w, hmem_out⟩
    have hle : bestOutRank G p v ≤ p.rank v w := by
      unfold bestOutRank; dsimp only; rw [dif_pos hne]
      exact (Finset.exists_min_image _ (p.rank v) hne).choose_spec.2 w hmem_out
    omega
  exact ⟨w, hw_tc, hadj, hrw⟩

/-- In `Subcase42Data`, every `twoCore` neighbor of `h ∈ S.H` has `p.rank h w ≤ 4`. -/
private lemma Subcase42Data.rank_H_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {h w : V} (hh : h ∈ S.H) (hw : w ∈ twoCore G) (hadj : G.Adj h w) :
    p.rank h w ≤ 4 := by
  classical
  have hbor : bestOutRank G p h = 5 := S.hH_bor h hh
  let T : Finset V := (twoCore G).filter (G.Adj h)
  have hdeg : T.card = 4 := S.hH_deg h hh
  -- The subset of `T` with `p.rank h u ≤ 4` has image containing `{1, 2, 3, 4}`, so card ≥ 4 = T.card.
  let T4 : Finset V := T.filter (fun u ↦ p.rank h u ≤ 4)
  have hsub_img : Finset.Icc 1 4 ⊆ T4.image (p.rank h) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    obtain ⟨u, hu_tc, hu_adj, hu_rk⟩ :=
      exists_twoCore_nbr_of_rank_lt_bestOutRank p h hr.1 (by omega)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu_tc, hu_adj⟩,
      by omega⟩, hu_rk⟩
  have hcard_ge : 4 ≤ T4.card := by
    calc 4 = (Finset.Icc 1 4).card := by decide
      _ ≤ (T4.image (p.rank h)).card := Finset.card_le_card hsub_img
      _ ≤ T4.card := Finset.card_image_le
  have hT4_eq : T4 = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hw_in : w ∈ T4 := hT4_eq ▸ Finset.mem_filter.mpr ⟨hw, hadj⟩
  exact (Finset.mem_filter.mp hw_in).2

private lemma Subcase42Data.privRank_H {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {h : V} (hh : h ∈ S.H) : privRank p D.oears h = 5 := by
  classical
  unfold privRank
  have hempty : ¬(privEnds p D.oears h).Nonempty := by rw [S.hH_priv h hh]; simp
  rw [dif_neg hempty]
  exact S.hH_bor h hh

private lemma Subcase42Data.privRank_Q_le_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {q : V} (hq : q ∈ S.Q) : privRank p D.oears q ≤ 4 :=
  le_trans (privRank_le_bestOutRank p D.oears q) (S.hQ_bor q hq)

/-- Every `twoCore` neighbor `w` of `q ∈ S.Q` is either in `S.H`, or is `e.verts.getLast` for an
ear `e ∈ D.oears` with `e.z = q` and `e.u ∈ S.H`. -/
private lemma Subcase42Data.twoCore_nbr_of_Q {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {q w : V} (hq : q ∈ S.Q) (hw : w ∈ twoCore G) (hadj : G.Adj q w) :
    w ∈ S.H ∨ ∃ e ∈ D.oears, e.z = q ∧ w = e.verts.getLast e.hne := by
  rcases (twoCore_partition G w).mp hw with hwB | hw2
  · rw [← S.hHQ_union, Finset.mem_union] at hwB
    rcases hwB with hwH | hwQ
    · exact Or.inl hwH
    · exact absurd hadj (S.hQ_indep q hq w hwQ)
  · right
    have hqB : q ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hq
    have hmem : (q, w) ∈ earHalfEdges G := by
      simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hqB, hw2⟩, hadj⟩
    obtain ⟨e, he, hcov⟩ := D.hcov (q, w) hmem
    simp only [Prod.mk.injEq] at hcov
    rcases hcov with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact absurd (S.hears e he).1 (Finset.disjoint_right.mp S.hHQ_disj hq)
    · exact ⟨e, he, rfl, rfl⟩

/-- Single-edge matching swapping `u` and `v`. -/
private def swapMatching (u v : V) : Matching V :=
  ⟨Equiv.swap u v, fun x ↦ Equiv.swap_apply_self u v x⟩

omit [Fintype V] in
private lemma isAcceptable_swapMatching {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    IsAcceptable G (swapMatching u v) := by
  intro x
  by_cases hxu : x = u
  · subst hxu; right; simp [swapMatching, hadj]
  · by_cases hxv : x = v
    · subst hxv; right; simp [swapMatching, hadj.symm]
    · left; simp [swapMatching, Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Two-edge matching swapping `(u₁, v₁)` and `(u₂, v₂)` on four pairwise-disjoint endpoints. -/
private noncomputable def doubleSwapMatching (u₁ v₁ u₂ v₂ : V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂) : Matching V :=
  unionDisjMatching (swapMatching u₁ v₁) (swapMatching u₂ v₂) (fun x hx ↦ by
    have hx1 : x = u₁ ∨ x = v₁ := by
      by_contra h; push_neg at h
      exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    rcases hx1 with rfl | rfl
    · exact Equiv.swap_apply_of_ne_of_ne h12 h13
    · exact Equiv.swap_apply_of_ne_of_ne h22 h23)

omit [Fintype V] in
private lemma isAcceptable_doubleSwapMatching {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂) :
    IsAcceptable G (doubleSwapMatching u₁ v₁ u₂ v₂ h12 h13 h22 h23) :=
  isAcceptable_unionDisjMatching _ (isAcceptable_swapMatching h1) (isAcceptable_swapMatching h2)
/-- Per-ear matching selector for the 1-ear override on `e0 ∈ D.oears`. -/
private noncomputable def earMatchOv {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphProfile G) (D : OrientedEarDecomp G p) (S : Subcase42Data p D)
    (e0 : Ear G) (μ0 : Matching V) (earQ earQ' : Option (Ear G)) (e : Ear G) : Matching V := by
  classical
  exact if e = e0 then μ0
    else if he : e ∈ D.oears then
      if earQ = some e ∨ earQ' = some e then
        (S.hears e he).2.2.2.choose
      else
        (S.hears e he).2.2.1.choose
    else ⟨Equiv.refl V, fun _ ↦ rfl⟩

/-- Combine `μ0` on `e0` with `(0, 1)` matchings on `earQ` / `earQ'` and `(0, 0)` on all other
oriented ears of `D`. -/
private lemma Subcase42Data.exists_ear_union_override {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {e0 : Ear G} (he0 : e0 ∈ D.oears)
    {useZ : Bool} {μ0 : Matching V}
    (h0_acc : IsAcceptable G μ0)
    (h0_supp : ∀ x, μ0.val x ≠ x → x = e0.u ∨ (useZ = true ∧ x = e0.z) ∨ x ∈ e0.verts)
    (h0_u : μ0.val e0.u = e0.verts.head e0.hne)
    (h0_zT : useZ = true → μ0.val e0.z = e0.verts.getLast e0.hne)
    (h0_zF : useZ = false → μ0.val e0.z = e0.z)
    (h0_int : EarIntStable p e0 μ0)
    (earQ earQ' : Option (Ear G))
    (hQ : ∀ e1, earQ = some e1 → useZ = false ∧ e1 ∈ D.oears ∧ e1 ≠ e0 ∧ e1.z = e0.z)
    (hQ' : ∀ e2, earQ' = some e2 → e2 ∈ D.oears ∧ e2 ≠ e0 ∧ e2.z ≠ e0.z) :
    ∃ μE : Matching V,
      IsAcceptable G μE ∧
      (∀ x, μE.val x ≠ x →
        x = e0.u ∨
        (useZ = true ∧ x = e0.z) ∨
        (earQ.isSome ∧ x = e0.z) ∨
        (∃ e2, earQ' = some e2 ∧ x = e2.z) ∨
        ∃ e ∈ D.oears, x ∈ e.verts) ∧
      μE.val e0.u = e0.verts.head e0.hne ∧
      (useZ = true → μE.val e0.z = e0.verts.getLast e0.hne) ∧
      (∀ e1, earQ = some e1 → μE.val e0.z = e1.verts.getLast e1.hne) ∧
      (useZ = false → earQ = none → μE.val e0.z = e0.z) ∧
      (∀ e2, earQ' = some e2 → μE.val e2.z = e2.verts.getLast e2.hne) ∧
      (∀ q' ∈ S.Q, q' ≠ e0.z → (∀ e2, earQ' = some e2 → e2.z ≠ q') → μE.val q' = q') ∧
      (∀ e ∈ D.oears, ∀ x ∈ e.verts, μE.val x = (earMatchOv p D S e0 μ0 earQ earQ' e).val x) ∧
      (∀ e ∈ D.oears, EarIntStable p e (earMatchOv p D S e0 μ0 earQ earQ' e)) ∧
      (∀ e ∈ D.oears, e ≠ e0 →
        effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) (e.verts.head e.hne) <
          p.rank (e.verts.head e.hne) e.u + 2) := by
  classical
  let f : Ear G → Matching V := earMatchOv p D S e0 μ0 earQ earQ'
  let ms : List (Matching V) := D.oears.map f
  have hQ_ne_Q' : ∀ e1 e2, earQ = some e1 → earQ' = some e2 → e1 ≠ e2 := by
    intro e1 e2 h1 h2 heq
    subst heq; exact (hQ' e1 h2).2.2 (hQ e1 h1).2.2.2
  have hf_acc : ∀ e ∈ D.oears, IsAcceptable G (f e) := by
    intro e he
    simp only [f, earMatchOv]
    split_ifs with h1 h2
    · exact h0_acc
    · exact (S.hears e he).2.2.2.choose_spec.1
    · exact (S.hears e he).2.2.1.choose_spec.1
  have hf_supp : ∀ e ∈ D.oears, ∀ x, (f e).val x ≠ x →
      (e = e0 ∧ (x = e0.u ∨ (useZ = true ∧ x = e0.z))) ∨
      (earQ = some e ∧ x = e0.z) ∨
      (earQ' = some e ∧ x = e.z) ∨
      x ∈ e.verts := by
    intro e he x hx
    simp only [f, earMatchOv] at hx
    split_ifs at hx with h1 h2
    · subst h1
      rcases h0_supp x hx with rfl | ⟨ht, rfl⟩ | hv
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨ht, rfl⟩⟩
      · exact Or.inr (Or.inr (Or.inr hv))
    · rcases (S.hears e he).2.2.2.choose_spec.2.1 x hx with rfl | hv
      · rcases h2 with hq1 | hq2
        · exact Or.inr (Or.inl ⟨hq1, (hQ e hq1).2.2.2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hq2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr hv))
    · exact Or.inr (Or.inr (Or.inr ((S.hears e he).2.2.1.choose_spec.2.1 x hx)))
  have hdisj : ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j →
      ∀ x, ms[i].val x ≠ x → ms[j].val x = x := by
    intro i j hi hj hij x hxi
    have hi' : i < D.oears.length := by simpa [ms] using hi
    have hj' : j < D.oears.length := by simpa [ms] using hj
    have hei : D.oears[i] ∈ D.oears := List.getElem_mem hi'
    have hej : D.oears[j] ∈ D.oears := List.getElem_mem hj'
    have hne_ear : D.oears[i] ≠ D.oears[j] := fun heq ↦
      D.hdisj i j hi' hj' hij (D.oears[i].verts.head D.oears[i].hne) (List.head_mem _)
        (by rw [← heq]; exact List.head_mem _)
    by_contra hxj
    have hsi := hf_supp _ hei x (by simpa [ms] using hxi)
    have hsj := hf_supp _ hej x (by simpa [ms] using hxj)
    have not_br : ∀ (e : Ear G), x ∈ e.verts → x ∉ branchCore G := fun e hv hbr ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hbr (e.hdeg2 x hv)
    have hu_ne_z : ∀ (e : Ear G), e ∈ D.oears → e0.u ≠ e.z := fun e he heq ↦
      Finset.disjoint_left.mp S.hHQ_disj (S.hears e0 he0).1 (heq ▸ (S.hears e he).2.1)
    rcases hsi with ⟨heqi, rfl | ⟨ht, rfl⟩⟩ | ⟨hq1i, rfl⟩ | ⟨hq2i, rfl⟩ | hvi
    · rcases hsj with ⟨heqj, _⟩ | ⟨hq1j, heq⟩ | ⟨hq2j, heq⟩ | hvj
      · exact hne_ear (heqi.trans heqj.symm)
      · exact hu_ne_z e0 he0 heq
      · exact hu_ne_z _ hej heq
      · exact not_br _ hvj e0.hu
    · rcases hsj with ⟨heqj, _⟩ | ⟨hq1j, _⟩ | ⟨hq2j, heq⟩ | hvj
      · exact hne_ear (heqi.trans heqj.symm)
      · have := (hQ _ hq1j).1; rw [ht] at this; cases this
      · exact (hQ' _ hq2j).2.2 heq.symm
      · exact not_br _ hvj e0.hz
    · rcases hsj with ⟨_, heq | ⟨ht, _⟩⟩ | ⟨hq1j, _⟩ | ⟨hq2j, heq⟩ | hvj
      · exact hu_ne_z e0 he0 heq.symm
      · have := (hQ _ hq1i).1; rw [ht] at this; cases this
      · rw [hq1i] at hq1j; exact hne_ear (Option.some.inj hq1j)
      · exact (hQ' _ hq2j).2.2 heq.symm
      · exact not_br _ hvj e0.hz
    · rcases hsj with ⟨_, heq | ⟨_, heq⟩⟩ | ⟨hq1j, heq⟩ | ⟨hq2j, _⟩ | hvj
      · exact hu_ne_z _ hei heq.symm
      · exact (hQ' _ hq2i).2.2 heq
      · exact (hQ' _ hq2i).2.2 heq
      · rw [hq2i] at hq2j; exact hne_ear (Option.some.inj hq2j)
      · exact not_br _ hvj D.oears[i].hz
    · rcases hsj with ⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hvj
      · exact not_br _ hvi e0.hu
      · exact not_br _ hvi e0.hz
      · exact not_br _ hvi e0.hz
      · exact not_br _ hvi D.oears[j].hz
      · exact D.hdisj i j hi' hj' hij x hvi hvj
  obtain ⟨μE, hE_acc, hE_supp, hE_agree, hE_fix⟩ :=
    exists_union_disj_list ms (fun μ hμ ↦ by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hμ; exact hf_acc e he) hdisj
  have hE_ear : ∀ {e : Ear G} (he : e ∈ D.oears) (x : V),
      (f e).val x ≠ x → μE.val x = (f e).val x := by
    intro e he x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < ms.length := by simpa [ms] using hi
    simpa [ms] using hE_agree i hi' x (by simpa [ms] using hx)
  have hfe0 : f e0 = μ0 := by simp [f, earMatchOv]
  have hhead_ne_u : ∀ (e : Ear G), e.verts.head e.hne ≠ e.u := fun e h ↦
    Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu (h ▸ e.hdeg2 _ (List.head_mem _))
  have hlast_ne_z : ∀ (e : Ear G), e.verts.getLast e.hne ≠ e.z := fun e h ↦
    Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz (h ▸ e.hdeg2 _ (List.getLast_mem _))
  refine ⟨μE, hE_acc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Support of `μE`.
    intro x hx
    obtain ⟨i, hi, hmx, _⟩ := hE_supp x hx
    have hi' : i < D.oears.length := by simpa [ms] using hi
    have hei := List.getElem_mem hi'
    rcases hf_supp _ hei x (by simpa [ms] using hmx) with
      ⟨_, rfl | ⟨ht, rfl⟩⟩ | ⟨hq1, rfl⟩ | ⟨hq2, rfl⟩ | hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ht, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [hq1], rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨D.oears[i], hq2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨D.oears[i], hei, hv⟩)))
  · -- `μE e0.u = e0.verts.head`.
    have hne : (f e0).val e0.u ≠ e0.u := by rw [hfe0, h0_u]; exact hhead_ne_u e0
    rw [hE_ear he0 _ hne, hfe0, h0_u]
  · -- `useZ = true → μE e0.z = e0.verts.getLast`.
    intro ht
    have hne : (f e0).val e0.z ≠ e0.z := by rw [hfe0, h0_zT ht]; exact hlast_ne_z e0
    rw [hE_ear he0 _ hne, hfe0, h0_zT ht]
  · -- `earQ = some e1 → μE e0.z = e1.verts.getLast`.
    intro e1 h1
    have hs := hQ e1 h1
    have hfe1 : (f e1).val e0.z = e1.verts.getLast e1.hne := by
      have hz_eq : e1.z = e0.z := hs.2.2.2
      simp only [f, earMatchOv, hs.2.2.1, ↓reduceIte, hs.2.1, ↓reduceDIte, h1, true_or]
      exact (congrArg (S.hears e1 hs.2.1).2.2.2.choose.val hz_eq.symm).trans
        (S.hears e1 hs.2.1).2.2.2.choose_spec.2.2.1
    have hne : (f e1).val e0.z ≠ e0.z := by rw [hfe1, ← hs.2.2.2]; exact hlast_ne_z e1
    rw [hE_ear hs.2.1 _ hne, hfe1]
  · -- `useZ = false → earQ = none → μE e0.z = e0.z`.
    intro hf hnone
    apply hE_fix
    intro i hi
    have hi' : i < D.oears.length := by simpa [ms] using hi
    have hei := List.getElem_mem hi'
    by_contra hne
    rcases hf_supp _ hei e0.z (by simpa [ms] using hne) with
      ⟨_, heq | ⟨ht, _⟩⟩ | ⟨hq1, _⟩ | ⟨hq2, heq⟩ | hv
    · exact Finset.disjoint_left.mp S.hHQ_disj (S.hears e0 he0).1 (heq ▸ (S.hears e0 he0).2.1)
    · rw [hf] at ht; cases ht
    · rw [hnone] at hq1; cases hq1
    · exact (hQ' _ hq2).2.2 heq.symm
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz (D.oears[i].hdeg2 _ hv)
  · -- `earQ' = some e2 → μE e2.z = e2.verts.getLast`.
    intro e2 h2
    have hs := hQ' e2 h2
    have hfe2 : (f e2).val e2.z = e2.verts.getLast e2.hne := by
      simp only [f, earMatchOv, hs.2.1, ↓reduceIte, hs.1, ↓reduceDIte, h2, or_true]
      exact (S.hears e2 hs.1).2.2.2.choose_spec.2.2.1
    have hne : (f e2).val e2.z ≠ e2.z := by rw [hfe2]; exact hlast_ne_z e2
    rw [hE_ear hs.1 _ hne, hfe2]
  · -- Unchosen `q' ∈ S.Q \ {e0.z}` is fixed by `μE`.
    intro q' hq'Q hq'ne hnone
    apply hE_fix
    intro i hi
    have hi' : i < D.oears.length := by simpa [ms] using hi
    have hei := List.getElem_mem hi'
    by_contra hne
    rcases hf_supp _ hei q' (by simpa [ms] using hne) with
      ⟨_, heq | ⟨_, heq⟩⟩ | ⟨_, heq⟩ | ⟨hq2, heq⟩ | hv
    · exact Finset.disjoint_left.mp S.hHQ_disj (S.hears e0 he0).1 (heq ▸ hq'Q)
    · exact hq'ne heq
    · exact hq'ne heq
    · exact hnone _ hq2 heq.symm
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G)
        (S.hHQ_union ▸ Finset.mem_union_right _ hq'Q) (D.oears[i].hdeg2 _ hv)
  · -- Agreement on `e.verts`.
    intro e he x hx
    by_cases hmx : (f e).val x ≠ x
    · exact hE_ear he x hmx
    · push_neg at hmx
      rw [hmx]
      apply hE_fix
      intro i hi
      have hi' : i < D.oears.length := by simpa [ms] using hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      by_cases hij : i = j
      · subst hij; simpa [ms] using hmx
      · by_contra hne
        rcases hf_supp _ (List.getElem_mem hi') x (by simpa [ms] using hne) with
          ⟨_, rfl | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hv
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hu (D.oears[j].hdeg2 _ hx)
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz (D.oears[j].hdeg2 _ hx)
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz (D.oears[j].hdeg2 _ hx)
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) D.oears[i].hz
            (D.oears[j].hdeg2 _ hx)
        · exact D.hdisj i j hi' hj hij x hv hx
  · -- `EarIntStable` on every ear.
    intro e he
    simp only [earMatchOv]
    split_ifs with h1 h2
    · subst h1; exact h0_int
    · exact (S.hears e he).2.2.2.choose_spec.2.2.2.1
    · exact (S.hears e he).2.2.1.choose_spec.2.2.1
  · -- `u`-clean on every ear `e ≠ e0`.
    intro e he hne
    simp only [earMatchOv, hne, ↓reduceIte, he, ↓reduceDIte]
    split_ifs
    · exact (S.hears e he).2.2.2.choose_spec.2.2.2.2
    · exact (S.hears e he).2.2.1.choose_spec.2.2.2
/-- Full 1-ear-override stitcher for Branch 1 of `Subcase42Data`. -/
private lemma Subcase42Data.stitch_one_ear_override {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {e0 : Ear G} (he0 : e0 ∈ D.oears)
    {u v q' : V} (huH : u ∈ S.H) (hvH : v ∈ S.H) (hq'Q : q' ∈ S.Q)
    (huv : u ≠ v) (huw : u ≠ e0.u) (hvw : v ≠ e0.u) (hqq' : q' ≠ e0.z)
    (hH_eq : S.H = {u, v, e0.u}) (hQ_eq : S.Q = {e0.z, q'})
    (huv_rk : p.rank u v ≤ 2) (hwv_rk : 3 ≤ p.rank e0.u v)
    (hq'_pr : privRank p D.oears q' ≤ 2)
    (hmin_q : ∀ y ∈ twoCore G, G.Adj e0.z y →
      p.rank e0.z (e0.verts.getLast e0.hne) ≤ p.rank e0.z y)
    {useZ : Bool} {μ0 : Matching V}
    (h0_acc : IsAcceptable G μ0)
    (h0_supp : ∀ x, μ0.val x ≠ x → x = e0.u ∨ (useZ = true ∧ x = e0.z) ∨ x ∈ e0.verts)
    (h0_u : μ0.val e0.u = e0.verts.head e0.hne)
    (h0_zT : useZ = true → μ0.val e0.z = e0.verts.getLast e0.hne)
    (h0_zF : useZ = false → μ0.val e0.z = e0.z)
    (h0_int : EarIntStable p e0 μ0)
    (hq_okF : useZ = false →
      bestOutRank G p e0.z ≤ 2 ∨
      ∃ e1 ∈ D.oears, e1 ≠ e0 ∧ e1.z = e0.z ∧ p.rank e0.z (e1.verts.getLast e1.hne) ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have hwH : e0.u ∈ S.H := (S.hears e0 he0).1
  have hqQ : e0.z ∈ S.Q := (S.hears e0 he0).2.1
  have hq'_ear_or : bestOutRank G p q' ≤ 2 ∨
      ∃ e2 ∈ D.oears, e2.z = q' ∧ p.rank q' (e2.verts.getLast e2.hne) ≤ 2 := by
    by_cases hbor : bestOutRank G p q' ≤ 2
    · exact Or.inl hbor
    · right
      have hne : (privEnds p D.oears q').Nonempty := by
        by_contra hempty
        have hpr : privRank p D.oears q' = bestOutRank G p q' := by
          unfold privRank; rw [dif_neg hempty]
        omega
      obtain ⟨w2, hw2_mem, hw2_min⟩ :=
        Finset.exists_min_image (privEnds p D.oears q') (p.rank q') hne
      have hw2_rk : p.rank q' w2 ≤ 2 := by
        have hpr_eq : privRank p D.oears q' = min (bestOutRank G p q') (p.rank q' w2) := by
          unfold privRank; rw [dif_pos hne]
          have hcs := (Finset.exists_min_image (privEnds p D.oears q') (p.rank q') hne).choose_spec
          have hle1 := hcs.2 w2 hw2_mem
          have hle2 := hw2_min _ hcs.1
          omega
        omega
      simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hw2_mem
      obtain ⟨e2, he2, hcase⟩ := hw2_mem
      rcases hcase with ⟨hz_eq, hlast⟩ | ⟨hdual, _, _⟩
      · exact ⟨e2, he2, hz_eq, hlast ▸ hw2_rk⟩
      · exact absurd (S.hears e2 he2).2.2 hdual.1
  let earQ : Option (Ear G) :=
    if h : useZ = false ∧ ¬(bestOutRank G p e0.z ≤ 2) then
      some ((hq_okF h.1).resolve_left h.2).choose
    else none
  let earQ' : Option (Ear G) :=
    if h : ¬(bestOutRank G p q' ≤ 2) then
      some (hq'_ear_or.resolve_left h).choose
    else none
  have hQ_spec : ∀ e1, earQ = some e1 →
      useZ = false ∧ e1 ∈ D.oears ∧ e1 ≠ e0 ∧ e1.z = e0.z ∧
      p.rank e0.z (e1.verts.getLast e1.hne) ≤ 2 := by
    intro e1 h1
    dsimp only [earQ] at h1
    split_ifs at h1 with hc
    · cases h1
      have hs := ((hq_okF hc.1).resolve_left hc.2).choose_spec
      exact ⟨hc.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hQ'_spec : ∀ e2, earQ' = some e2 →
      e2 ∈ D.oears ∧ e2 ≠ e0 ∧ e2.z = q' ∧
      p.rank q' (e2.verts.getLast e2.hne) ≤ 2 := by
    intro e2 h2
    dsimp only [earQ'] at h2
    split_ifs at h2 with hc
    · cases h2
      have hs := (hq'_ear_or.resolve_left hc).choose_spec
      exact ⟨hs.1, fun heq ↦ hqq' (heq ▸ hs.2.1).symm, hs.2.1, hs.2.2⟩
  obtain ⟨μE, hE_acc, hE_supp, hE_u, hE_zT, hE_zQ, hE_zF, hE_q'S, hE_q'F, hE_verts, hE_int, hE_uclean⟩ :=
    S.exists_ear_union_override he0 h0_acc h0_supp h0_u h0_zT h0_zF h0_int earQ earQ'
      (fun e1 h1 ↦ let hs := hQ_spec e1 h1; ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩)
      (fun e2 h2 ↦ let hs := hQ'_spec e2 h2; ⟨hs.1, hs.2.1, hs.2.2.1.symm ▸ hqq'⟩)
  let μB : Matching V := swapMatching u v
  have hB_acc : IsAcceptable G μB := isAcceptable_swapMatching (S.hH_clique u huH v hvH huv)
  have hBE_disj : ∀ x, μB.val x ≠ x → μE.val x = x := by
    intro x hBx
    have hx_uv : x = u ∨ x = v := by
      by_contra h; push_neg at h
      exact hBx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    by_contra hEx
    have hxH : x ∈ S.H := by rcases hx_uv with rfl | rfl <;> assumption
    have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hxH
    rcases hE_supp x hEx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨e2, h2, rfl⟩ | ⟨e, _, hv⟩
    · rcases hx_uv with h | h <;> [exact huw h.symm; exact hvw h.symm]
    · exact Finset.disjoint_left.mp S.hHQ_disj hxH hqQ
    · exact Finset.disjoint_left.mp S.hHQ_disj hxH hqQ
    · exact Finset.disjoint_left.mp S.hHQ_disj hxH ((hQ'_spec e2 h2).2.2.1 ▸ hq'Q)
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hxB (e.hdeg2 x hv)
  let μBE := unionDisjMatching μB μE hBE_disj
  have hBE_acc : IsAcceptable G μBE := isAcceptable_unionDisjMatching hBE_disj hB_acc hE_acc
  obtain ⟨μC, hC_acc, hC_supp, hC_stab⟩ := exists_unearDegTwo_matching p D
  have hBEC_disj : ∀ x, μBE.val x ≠ x → μC.val x = x := by
    intro x hBEx
    by_contra hCx
    have hxC : x ∈ unearDegTwo p D := hC_supp x hCx
    simp only [unearDegTwo, Finset.mem_filter] at hxC
    by_cases hBx : μB.val x ≠ x
    · have hx_uv : x = u ∨ x = v := by
        by_contra h; push_neg at h; exact hBx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ (by rcases hx_uv with rfl | rfl <;> assumption)
      exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hxB hxC.1
    · push_neg at hBx
      rw [unionDisjMatching_right μB μE hBE_disj hBx] at hBEx
      rcases hE_supp x hBEx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨e2, h2, rfl⟩ | ⟨e, he, hv⟩
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hu hxC.1
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz hxC.1
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz hxC.1
      · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e2.hz hxC.1
      · exact hxC.2 e he hv
  let μtc := unionDisjMatching μBE μC hBEC_disj
  have htc_acc : IsAcceptable G μtc := isAcceptable_unionDisjMatching hBEC_disj hBE_acc hC_acc
  have htc_supp : ∀ x, μtc.val x ≠ x → x ∈ twoCore G := by
    intro x hx
    by_cases hBEx : μBE.val x ≠ x
    · by_cases hBx : μB.val x ≠ x
      · have hx_uv : x = u ∨ x = v := by
          by_contra h; push_neg at h; exact hBx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
        have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ (by rcases hx_uv with rfl | rfl <;> assumption)
        exact (twoCore_partition G x).mpr (Or.inl hxB)
      · push_neg at hBx
        rw [unionDisjMatching_right μB μE hBE_disj hBx] at hBEx
        rcases hE_supp x hBEx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨e2, _, rfl⟩ | ⟨e, _, hv⟩
        · exact (twoCore_partition G _).mpr (Or.inl e0.hu)
        · exact (twoCore_partition G _).mpr (Or.inl e0.hz)
        · exact (twoCore_partition G _).mpr (Or.inl e0.hz)
        · exact (twoCore_partition G _).mpr (Or.inl e2.hz)
        · exact (twoCore_partition G x).mpr (Or.inr (e.hdeg2 x hv))
    · push_neg at hBEx
      rw [unionDisjMatching_right μBE μC hBEC_disj hBEx] at hx
      exact (twoCore_partition G x).mpr (Or.inr (Finset.mem_filter.mp (hC_supp x hx)).1)
  -- Helper values of `μtc` on `branchCore`, `e.verts`, `unearDegTwo`.
  have htc_C_fix_br : ∀ x ∈ branchCore G, μC.val x = x := fun x hx ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx
      (Finset.mem_filter.mp (hC_supp x hne)).1
  have htc_eq_BE_br : ∀ x ∈ branchCore G, μtc.val x = μBE.val x := fun x hx ↦ by
    by_cases h : μBE.val x ≠ x
    · exact unionDisjMatching_left μBE μC hBEC_disj h
    · push_neg at h; rw [unionDisjMatching_right μBE μC hBEC_disj h, htc_C_fix_br x hx, h]
  have htc_u : μtc.val u = v := by
    rw [htc_eq_BE_br u (S.hHQ_union ▸ Finset.mem_union_left _ huH),
      unionDisjMatching_left μB μE hBE_disj (by simp [μB, swapMatching, huv.symm])]
    simp [μB, swapMatching]
  have htc_v : μtc.val v = u := by
    rw [htc_eq_BE_br v (S.hHQ_union ▸ Finset.mem_union_left _ hvH),
      unionDisjMatching_left μB μE hBE_disj (by simp [μB, swapMatching, huv])]
    simp [μB, swapMatching]
  have htc_w : μtc.val e0.u = e0.verts.head e0.hne := by
    rw [htc_eq_BE_br e0.u e0.hu,
      unionDisjMatching_right μB μE hBE_disj (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm), hE_u]
  have htc_q : μtc.val e0.z = μE.val e0.z := by
    have hq_ne_u : e0.z ≠ u := fun h ↦ Finset.disjoint_left.mp S.hHQ_disj huH (h ▸ hqQ)
    have hq_ne_v : e0.z ≠ v := fun h ↦ Finset.disjoint_left.mp S.hHQ_disj hvH (h ▸ hqQ)
    rw [htc_eq_BE_br e0.z e0.hz,
      unionDisjMatching_right μB μE hBE_disj (Equiv.swap_apply_of_ne_of_ne hq_ne_u hq_ne_v)]
  have htc_q' : μtc.val q' = μE.val q' := by
    have hq'_ne_u : q' ≠ u := fun h ↦ Finset.disjoint_left.mp S.hHQ_disj huH (h ▸ hq'Q)
    have hq'_ne_v : q' ≠ v := fun h ↦ Finset.disjoint_left.mp S.hHQ_disj hvH (h ▸ hq'Q)
    rw [htc_eq_BE_br q' (S.hHQ_union ▸ Finset.mem_union_right _ hq'Q),
      unionDisjMatching_right μB μE hBE_disj (Equiv.swap_apply_of_ne_of_ne hq'_ne_u hq'_ne_v)]
  have htc_eq_ear : ∀ {e : Ear G}, e ∈ D.oears → ∀ {x : V}, x ∈ e.verts →
      μtc.val x = (earMatchOv p D S e0 μ0 earQ earQ' e).val x := by
    intro e he x hx
    have hx_d2 : x ∈ degTwoCore G := e.hdeg2 x hx
    have hx_not_B : μB.val x = x := by
      by_contra hne
      have hx_uv : x = u ∨ x = v := by
        by_contra h; push_neg at h; exact hne (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ (by rcases hx_uv with rfl | rfl <;> assumption)
      exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hxB hx_d2
    have hx_not_C : μC.val x = x := by
      by_contra hne; exact (Finset.mem_filter.mp (hC_supp x hne)).2 e he hx
    have hBE_x : μBE.val x = (earMatchOv p D S e0 μ0 earQ earQ' e).val x := by
      rw [unionDisjMatching_right μB μE hBE_disj hx_not_B, hE_verts e he x hx]
    by_cases h : μBE.val x ≠ x
    · rw [unionDisjMatching_left μBE μC hBEC_disj h, hBE_x]
    · push_neg at h; rw [unionDisjMatching_right μBE μC hBEC_disj h, hx_not_C, ← hBE_x, h]
  have htc_eq_C : ∀ {x : V}, x ∈ unearDegTwo p D → μtc.val x = μC.val x := by
    intro x hx
    simp only [unearDegTwo, Finset.mem_filter] at hx
    have hBEx : μBE.val x = x := by
      by_contra hne
      by_cases hBx : μB.val x ≠ x
      · have hx_uv : x = u ∨ x = v := by
          by_contra h; push_neg at h; exact hBx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
        have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ (by rcases hx_uv with rfl | rfl <;> assumption)
        exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hxB hx.1
      · push_neg at hBx
        rw [unionDisjMatching_right μB μE hBE_disj hBx] at hne
        rcases hE_supp x hne with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨e2, _, rfl⟩ | ⟨e, he, hv⟩
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hu hx.1
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz hx.1
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz hx.1
        · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e2.hz hx.1
        · exact hx.2 e he hv
    rw [unionDisjMatching_right μBE μC hBEC_disj hBEx]
  -- Key `effRank` bounds at all 5 branch vertices!
  have heff_u : effRank p (bestOutRank G p) μtc u ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (htc_u ▸ huv.symm), htc_u]; exact huv_rk
  have heff_w : effRank p (bestOutRank G p) μtc e0.u ≤ 4 := by
    have hne : e0.verts.head e0.hne ≠ e0.u := fun h ↦
      Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hu (h ▸ e0.hdeg2 _ (List.head_mem _))
    rw [effRank_eq_of_ne _ _ _ (htc_w ▸ hne), htc_w]
    exact S.rank_H_le_four hwH ((twoCore_partition G _).mpr (Or.inr (e0.hdeg2 _ (List.head_mem _)))) e0.hadj_u
  have heff_q'_le2 : effRank p (bestOutRank G p) μtc q' ≤ 2 := by
    cases h2 : earQ' with
    | none =>
      have hbor : bestOutRank G p q' ≤ 2 := by
        by_contra hgt; dsimp only [earQ'] at h2; rw [dif_pos hgt] at h2; cases h2
      have hfix : μtc.val q' = q' := by
        rw [htc_q']; exact hE_q'F q' hq'Q hqq' (fun _ h ↦ by rw [h2] at h; cases h)
      rw [effRank_eq_of_fix _ _ _ hfix]; exact hbor
    | some e2 =>
      have hs := hQ'_spec e2 h2
      have hne : e2.verts.getLast e2.hne ≠ q' := fun h ↦
        Finset.disjoint_left.mp (branchCore_disj_degTwoCore G)
          (S.hHQ_union ▸ Finset.mem_union_right _ hq'Q) (h ▸ e2.hdeg2 _ (List.getLast_mem _))
      have hm : μtc.val q' = e2.verts.getLast e2.hne := by
        rw [htc_q', ← hs.2.2.1]; exact hE_q'S e2 h2
      rw [effRank_eq_of_ne _ _ _ (hm ▸ hne), hm]; exact hs.2.2.2
  -- Key: `e0.z` NEVER `2`-blocks ANY `twoCore` neighbor `y`!
  have hq_no_blk : ∀ y ∈ twoCore G, G.Adj e0.z y →
      effRank p (bestOutRank G p) μtc e0.z < p.rank e0.z y + 2 := by
    intro y hy hadj
    cases huse : useZ
    · cases h1 : earQ with
      | none =>
        have hbor : bestOutRank G p e0.z ≤ 2 := by
          by_contra hgt
          dsimp only [earQ] at h1; rw [dif_pos ⟨huse, hgt⟩] at h1; cases h1
        have hfix : μtc.val e0.z = e0.z := by rw [htc_q]; exact hE_zF huse h1
        rw [effRank_eq_of_fix _ _ _ hfix]
        have := p.rank_pos e0.z y hadj; omega
      | some e1 =>
        have hs := hQ_spec e1 h1
        have hne : e1.verts.getLast e1.hne ≠ e0.z := fun h ↦
          Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz
            (h ▸ e1.hdeg2 _ (List.getLast_mem _))
        have hm : μtc.val e0.z = e1.verts.getLast e1.hne := by rw [htc_q]; exact hE_zQ e1 h1
        rw [effRank_eq_of_ne _ _ _ (hm ▸ hne), hm]
        have := p.rank_pos e0.z y hadj; omega
    · have hm : μtc.val e0.z = e0.verts.getLast e0.hne := by rw [htc_q]; exact hE_zT huse
      have hne : e0.verts.getLast e0.hne ≠ e0.z := fun h ↦
        Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e0.hz
          (h ▸ e0.hdeg2 _ (List.getLast_mem _))
      rw [effRank_eq_of_ne _ _ _ (hm ▸ hne), hm]
      have := hmin_q y hy hadj; omega
  -- Helper: no `2`-blocking between `x ∈ branchCore G` and `y ∈ e.verts`.
  have hbr_ear_no_blk : ∀ {x y : V} {e : Ear G}, e ∈ D.oears →
      x ∈ branchCore G → y ∈ e.verts → G.Adj x y →
      ¬(p.rank x y + 2 ≤ effRank p (bestOutRank G p) μtc x ∧
        p.rank y x + 2 ≤ effRank p (bestOutRank G p) μtc y) := by
    intro x y e he hx hy hadj ⟨hbx, hby⟩
    rcases ear_verts_twoCore_nbrs e hy ((twoCore_partition G x).mpr (Or.inl hx)) hadj.symm with
      hx_e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) hx (e.hdeg2 x hx_e)
    · -- `(x, y) = (e.u, e.verts.head)`.
      by_cases heq : e = e0
      · subst heq
        have hne : e.verts.head e.hne ≠ e.u := fun h ↦
          Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu (h ▸ e.hdeg2 _ (List.head_mem _))
        rw [effRank_eq_of_ne _ _ _ (htc_w ▸ hne), htc_w] at hbx; omega
      · have huc := hE_uclean e he heq
        have hy_eq : effRank p (bestOutRank G p) μtc (e.verts.head e.hne) =
            effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) (e.verts.head e.hne) := by
          simp only [effRank, htc_eq_ear he (List.head_mem e.hne)]
        omega
    · -- `(x, y) = (e.z, e.verts.getLast)`. Since `e.z ∈ S.Q = {e0.z, q'}`, either `e.z = e0.z` or `e.z = q'`.
      have hzQ : e.z ∈ S.Q := (S.hears e he).2.1
      rw [hQ_eq, Finset.mem_insert, Finset.mem_singleton] at hzQ
      rcases hzQ with hz_eq | hz_eq
      · rw [hz_eq] at hbx hadj
        have := hq_no_blk _ ((twoCore_partition G _).mpr (Or.inr (e.hdeg2 _ (List.getLast_mem _)))) hadj
        omega
      · rw [hz_eq] at hbx hadj
        have := p.rank_pos q' _ hadj; omega
  -- Extend `μtc` from `twoCore G` to all of `G` via `exists_twoCore_extension`!
  obtain ⟨μ, hacc, hkeep, hfix, hout⟩ := exists_twoCore_extension G p μtc htc_acc htc_supp
  refine ⟨μ, hacc, fun i j ⟨hadj, hne, hig, hjg⟩ ↦ ?_⟩
  by_cases hiC : i ∈ twoCore G
  · by_cases hjC : j ∈ twoCore G
    · have hri : p.rank i (μ.val i) = effRank p (bestOutRank G p) μtc i := by
        by_cases hm : μtc.val i = i
        · rw [effRank_eq_of_fix _ _ _ hm, hfix i hiC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep i hiC hm]
      have hrj : p.rank j (μ.val j) = effRank p (bestOutRank G p) μtc j := by
        by_cases hm : μtc.val j = j
        · rw [effRank_eq_of_fix _ _ _ hm, hfix j hjC hm]
        · rw [effRank_eq_of_ne _ _ _ hm, hkeep j hjC hm]
      rw [hri] at hig; rw [hrj] at hjg
      rcases (twoCore_partition G i).mp hiC with hiB | hi2
      · rcases (twoCore_partition G j).mp hjC with hjB | hj2
        · -- Both in `branchCore G = {u, v, e0.u} ∪ {e0.z, q'}`.
          rw [← S.hHQ_union, Finset.mem_union, hH_eq, hQ_eq] at hiB hjB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
          -- Check if either endpoint is `e0.z` or `q'` or `u`.
          rcases hiB with (rfl | rfl | hi) | (hi | rfl)
          · have := p.rank_pos i j hadj; omega
          · rcases hjB with (rfl | rfl | hj) | (hj | rfl)
            · have := p.rank_pos j i hadj.symm; omega
            · exact absurd hadj (G.loopless _)
            · rw [hj] at hadj hig hjg; omega
            · rw [hj] at hadj hig hjg; have := hq_no_blk i hiC hadj.symm; omega
            · have := p.rank_pos j i hadj.symm; omega
          · rw [hi] at hadj hig hjg
            rcases hjB with (rfl | rfl | hj) | (hj | rfl)
            · have := p.rank_pos j e0.u hadj.symm; omega
            · omega
            · rw [hj] at hadj; exact absurd hadj (G.loopless _)
            · rw [hj] at hadj hig hjg; have := hq_no_blk e0.u (hi ▸ hiC) hadj.symm; omega
            · have := p.rank_pos j e0.u hadj.symm; omega
          · rw [hi] at hadj hig hjg; have := hq_no_blk j hjC hadj; omega
          · have := p.rank_pos i j hadj; omega
        · have hq : (i, j) ∈ earHalfEdges G := by
            simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hiB, hj2⟩, hadj⟩
          obtain ⟨e, he, hmem⟩ := D.hcov (i, j) hq
          have hj_e : j ∈ e.verts := by
            simp only [Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact List.head_mem e.hne
            · exact List.getLast_mem e.hne
          exact hbr_ear_no_blk he hiB hj_e hadj ⟨hig, hjg⟩
      · rcases (twoCore_partition G j).mp hjC with hjB | hj2
        · have hq : (j, i) ∈ earHalfEdges G := by
            simp only [earHalfEdges, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hjB, hi2⟩, hadj.symm⟩
          obtain ⟨e, he, hmem⟩ := D.hcov (j, i) hq
          have hi_e : i ∈ e.verts := by
            simp only [Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact List.head_mem e.hne
            · exact List.getLast_mem e.hne
          exact hbr_ear_no_blk he hjB hi_e hadj.symm ⟨hjg, hig⟩
        · by_cases hiU : i ∈ unearDegTwo p D
          · have hjU : j ∈ unearDegTwo p D := unearDegTwo_closed p D hiU hjC hadj
            have hCne : μC.val i ≠ j := by
              intro hEq
              have htcx : μtc.val i = j := by rw [htc_eq_C hiU, hEq]
              exact hne (by rw [hkeep i hiC (htcx ▸ hadj.ne.symm), htcx])
            have heff_i : effRank p (bestOutRank G p) μtc i = effRank p (bestOutRank G p) μC i := by
              simp only [effRank, htc_eq_C hiU]
            have heff_j : effRank p (bestOutRank G p) μtc j = effRank p (bestOutRank G p) μC j := by
              simp only [effRank, htc_eq_C hjU]
            rw [heff_i] at hig; rw [heff_j] at hjg
            exact hC_stab i hiU j hjU hadj hCne ⟨hig, hjg⟩
          · simp only [unearDegTwo, Finset.mem_filter, hi2, true_and, not_forall, not_not] at hiU
            obtain ⟨e, he, hi_e⟩ := hiU
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hi_e
            rcases ear_twoCore_nbrs e idx hidx j hjC hadj with hj_prev | hj_nxt
            · by_cases h0 : idx = 0
              · subst h0; simp only [↓reduceDIte] at hj_prev
                exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hu (hj_prev ▸ hj2)
              · simp only [h0, ↓reduceDIte] at hj_prev
                have hInt := hE_int e he (idx - 1) (by omega)
                have hstep : e.verts[idx - 1 + 1] = e.verts[idx] := by congr 1; omega
                rw [hstep] at hInt
                have hj_e : j ∈ e.verts := hj_prev ▸ List.getElem_mem _
                have heff_i : effRank p (bestOutRank G p) μtc e.verts[idx] =
                    effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) e.verts[idx] := by
                  simp only [effRank, htc_eq_ear he hi_e]
                have heff_j : effRank p (bestOutRank G p) μtc j =
                    effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) j := by
                  simp only [effRank, htc_eq_ear he hj_e]
                rw [heff_i] at hig; rw [heff_j, hj_prev] at hjg; rw [hj_prev] at hig
                have hme_ne : (earMatchOv p D S e0 μ0 earQ earQ' e).val e.verts[idx - 1] ≠ e.verts[idx] := by
                  intro hEq
                  have htcj : μtc.val j = e.verts[idx] := by
                    rw [htc_eq_ear he hj_e, hj_prev, hEq]
                  have hμj : μ.val j = e.verts[idx] := by
                    rw [hkeep j hjC (htcj ▸ hadj.ne), htcj]
                  exact hne (by rw [← hμj, μ.prop j])
                exact hInt hme_ne ⟨hjg, hig⟩
            · by_cases h1 : idx + 1 < e.verts.length
              · simp only [h1, ↓reduceDIte] at hj_nxt
                have hInt := hE_int e he idx h1
                have hj_e : j ∈ e.verts := hj_nxt ▸ List.getElem_mem _
                have heff_i : effRank p (bestOutRank G p) μtc e.verts[idx] =
                    effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) e.verts[idx] := by
                  simp only [effRank, htc_eq_ear he hi_e]
                have heff_j : effRank p (bestOutRank G p) μtc j =
                    effRank p (bestOutRank G p) (earMatchOv p D S e0 μ0 earQ earQ' e) j := by
                  simp only [effRank, htc_eq_ear he hj_e]
                rw [heff_i] at hig; rw [heff_j, hj_nxt] at hjg; rw [hj_nxt] at hig
                have hme_ne : (earMatchOv p D S e0 μ0 earQ earQ' e).val e.verts[idx] ≠ e.verts[idx + 1] := by
                  intro hEq
                  have htci : μtc.val e.verts[idx] = j := by
                    rw [htc_eq_ear he hi_e, hEq, ← hj_nxt]
                  exact hne (by rw [hkeep _ hiC (htci ▸ hadj.ne.symm), htci])
                exact hInt hme_ne ⟨hig, hjg⟩
              · simp only [h1, ↓reduceDIte] at hj_nxt
                exact Finset.disjoint_left.mp (branchCore_disj_degTwoCore G) e.hz (hj_nxt ▸ hj2)
    · have h1 := p.rank_pos i j hadj
      have h2 := p.rank_pos j i hadj.symm
      rcases hout i j hadj (Or.inr hjC) hne with h | h <;> omega
  · have h1 := p.rank_pos i j hadj
    have h2 := p.rank_pos j i hadj.symm
    rcases hout i j hadj (Or.inl hiC) hne with h | h <;> omega
/-- Wrapper: stitch a single-edge matching `swapMatching u v` (`u, v ∈ S.H`) via
`stitch_branch_matching_to_kStable`. Since `privEnds = ∅` on `S.H`, `hB_priv` is vacuous! -/
private lemma Subcase42Data.stitch_single_H {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {u v : V} (huH : u ∈ S.H) (hvH : v ∈ S.H) (huv : u ≠ v)
    (hstab : ∀ i ∈ branchCore G, ∀ j ∈ branchCore G, G.Adj i j → (swapMatching u v).val i ≠ j →
      ¬(p.rank i j + 2 ≤ effRank p (privRank p D.oears) (swapMatching u v) i ∧
        p.rank j i + 2 ≤ effRank p (privRank p D.oears) (swapMatching u v) j)) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  refine stitch_branch_matching_to_kStable p D (swapMatching u v)
    (isAcceptable_swapMatching (S.hH_clique u huH v hvH huv)) ?_ ?_ hstab
  · intro x hx
    have hx_uv : x = u ∨ x = v := by
      by_contra h; push_neg at h; exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    exact S.hHQ_union ▸ Finset.mem_union_left _ (by rcases hx_uv with rfl | rfl <;> assumption)
  · intro x _ hx w hw
    have hx_uv : x = u ∨ x = v := by
      by_contra h; push_neg at h; exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
    have hxH : x ∈ S.H := by rcases hx_uv with rfl | rfl <;> assumption
    rw [S.hH_priv x hxH] at hw; exact absurd hw (Finset.notMem_empty _)

/-- Wrapper: stitch a two-edge matching `doubleSwapMatching a b c d` in `branchCore G` via
`stitch_branch_matching_to_kStable`. -/
private lemma stitch_double_branch {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} (D : OrientedEarDecomp G p)
    {a b c d : V}
    (haB : a ∈ branchCore G) (hbB : b ∈ branchCore G)
    (hcB : c ∈ branchCore G) (hdB : d ∈ branchCore G)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hpriv : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ w ∈ privEnds p D.oears x,
      p.rank x ((doubleSwapMatching a b c d hac had hbc hbd).val x) < p.rank x w + 2)
    (hstab : ∀ i ∈ branchCore G, ∀ j ∈ branchCore G, G.Adj i j →
      (doubleSwapMatching a b c d hac had hbc hbd).val i ≠ j →
      ¬(p.rank i j + 2 ≤ effRank p (privRank p D.oears) (doubleSwapMatching a b c d hac had hbc hbd) i ∧
        p.rank j i + 2 ≤ effRank p (privRank p D.oears) (doubleSwapMatching a b c d hac had hbc hbd) j)) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  let μB := doubleSwapMatching a b c d hac had hbc hbd
  have hsupp_abcd : ∀ x, μB.val x ≠ x → x ∈ ({a, b, c, d} : Finset V) := by
    intro x hx
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h1 : (swapMatching a b).val x = x := Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2.1
    have h2 : (swapMatching c d).val x = x := Equiv.swap_apply_of_ne_of_ne hnot.2.2.1 hnot.2.2.2
    exact hx (by simp only [μB, doubleSwapMatching]; rw [unionDisjMatching_right _ _ _ h1, h2])
  refine stitch_branch_matching_to_kStable p D μB
    (isAcceptable_doubleSwapMatching hab hcd hac had hbc hbd)
    (fun x hx ↦ by
      have hmem := hsupp_abcd x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> assumption)
    (fun x _ hx w hw ↦ hpriv x (hsupp_abcd x hx) w hw) hstab

/-- **Lemma 0 (`good_H_pair_wins`):** If any pair `(u, v)` in `S.H` satisfies `p.rank u v ≤ 2`
and `p.rank v u ≤ 2`, then one of `{(u, v)}`, `{(u, v), (w, x)}`, `{(u, v), (w, y)}` yields a
`2`-stable matching of `G`. -/
private lemma Subcase42Data.good_H_pair_wins {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {u v w x y : V}
    (huH : u ∈ S.H) (hvH : v ∈ S.H) (hwH : w ∈ S.H) (hxQ : x ∈ S.Q) (hyQ : y ∈ S.Q)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxy : x ≠ y)
    (hH_eq : S.H = {u, v, w}) (hQ_eq : S.Q = {x, y})
    (huv_rk : p.rank u v ≤ 2) (hvu_rk : p.rank v u ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have huB : u ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ huH
  have hvB : v ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hvH
  have hwB : w ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hwH
  have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hxQ
  have hyB : y ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hyQ
  have hdisj_HQ : ∀ a ∈ S.H, ∀ b ∈ S.Q, a ≠ b := fun a ha b hb heq ↦
    Finset.disjoint_left.mp S.hHQ_disj ha (heq ▸ hb)
  have hux : u ≠ x := hdisj_HQ u huH x hxQ
  have huy : u ≠ y := hdisj_HQ u huH y hyQ
  have hvx : v ≠ x := hdisj_HQ v hvH x hxQ
  have hvy : v ≠ y := hdisj_HQ v hvH y hyQ
  have hwx : w ≠ x := hdisj_HQ w hwH x hxQ
  have hwy : w ≠ y := hdisj_HQ w hwH y hyQ
  -- Helper: if `{(u, v), (w, q)}` is given with `p.rank q w ≤ 2` and `p.rank w q ≤ 2` (4 of 5 have eff ≤ 2), done!
  have hfour_le2 : ∀ q ∈ S.Q, G.Adj w q → p.rank w q ≤ 2 → p.rank q w ≤ 2 →
      ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
    intro q hqQ hadj_wq hwq hqw
    have huq : u ≠ q := hdisj_HQ u huH q hqQ
    have hvq : v ≠ q := hdisj_HQ v hvH q hqQ
    have hqB : q ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hqQ
    set μB := doubleSwapMatching u v w q huw huq hvw hvq
    have hm_u : μB.val u = v := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
    have hm_v : μB.val v = u := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv])]; simp [swapMatching]
    have hm_w : μB.val w = q := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm)]
      simp [swapMatching]
    have hm_q : μB.val q = w := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huq.symm hvq.symm)]
      simp [swapMatching]
    have heff_le2 : ∀ z ∈ ({u, v, w, q} : Finset V),
        effRank p (privRank p D.oears) μB z ≤ 2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huv.symm), hm_u]; exact huv_rk
      · rw [effRank_eq_of_ne _ _ _ (hm_v ▸ huv), hm_v]; exact hvu_rk
      · rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hadj_wq.ne.symm), hm_w]; exact hwq
      · rw [effRank_eq_of_ne _ _ _ (hm_q ▸ hadj_wq.ne), hm_q]; exact hqw
    refine stitch_double_branch D huB hvB hwB hqB (S.hH_clique u huH v hvH huv) hadj_wq
      huw huq hvw hvq ?_ ?_
    · intro z hz a ha
      change p.rank z (μB.val z) < p.rank z a + 2
      have ha_adj : G.Adj z a := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z ha)).2
      have h1 := p.rank_pos z a ha_adj
      have h2 := heff_le2 z hz
      have hne : μB.val z ≠ z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hm_u ▸ huv.symm
        · exact hm_v ▸ huv
        · exact hm_w ▸ hadj_wq.ne.symm
        · exact hm_q ▸ hadj_wq.ne
      rw [effRank_eq_of_ne _ _ _ hne] at h2; omega
    · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
      change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i at hbi
      change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j at hbj
      have h1 := p.rank_pos i j hadj
      have h2 := p.rank_pos j i hadj.symm
      by_cases hi4 : i ∈ ({u, v, w, q} : Finset V)
      · have := heff_le2 i hi4; omega
      · by_cases hj4 : j ∈ ({u, v, w, q} : Finset V)
        · have := heff_le2 j hj4; omega
        · -- Both `i, j ∈ branchCore G \ {u, v, w, q}`, which has size 1!
          rw [← S.hHQ_union, Finset.mem_union, hH_eq, hQ_eq] at hiB hjB
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi4 hj4 hiB hjB
          have hiQ : i ∈ S.Q := by
            rcases hiB with (h | h | h) | (h | h)
            · exact absurd h hi4.1
            · exact absurd h hi4.2.1
            · exact absurd h hi4.2.2.1
            · exact h ▸ hxQ
            · exact h ▸ hyQ
          have hjQ : j ∈ S.Q := by
            rcases hjB with (h | h | h) | (h | h)
            · exact absurd h hj4.1
            · exact absurd h hj4.2.1
            · exact absurd h hj4.2.2.1
            · exact h ▸ hxQ
            · exact h ▸ hyQ
          exact S.hQ_indep i hiQ j hjQ hadj
  -- Helper: try `{(u, v), (w, q)}` when `G.Adj w q ∧ p.rank q w ≤ 2` (with other `q' ∈ S.Q \ {q}`)!
  have htry_wq : ∀ q q' : V, q ∈ S.Q → q' ∈ S.Q → q ≠ q' → S.Q = {q, q'} →
      G.Adj w q → p.rank q w ≤ 2 →
      ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
    intro q q' hqQ hq'Q hqq' hQ' hadj_wq hqw
    have huq : u ≠ q := hdisj_HQ u huH q hqQ
    have hvq : v ≠ q := hdisj_HQ v hvH q hqQ
    have hqB : q ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hqQ
    set μB := doubleSwapMatching u v w q huw huq hvw hvq
    have hm_u : μB.val u = v := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
    have hm_v : μB.val v = u := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv])]; simp [swapMatching]
    have hm_w : μB.val w = q := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm)]
      simp [swapMatching]
    have hm_q : μB.val q = w := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huq.symm hvq.symm)]
      simp [swapMatching]
    have hm_q' : μB.val q' = q' := by
      have h1 : q' ≠ u := (hdisj_HQ u huH q' hq'Q).symm
      have h2 : q' ≠ v := (hdisj_HQ v hvH q' hq'Q).symm
      have h3 : q' ≠ w := (hdisj_HQ w hwH q' hq'Q).symm
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne h1 h2)]
      exact Equiv.swap_apply_of_ne_of_ne h3 hqq'.symm
    have heff_u : effRank p (privRank p D.oears) μB u ≤ 2 := by
      rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huv.symm), hm_u]; exact huv_rk
    have heff_v : effRank p (privRank p D.oears) μB v ≤ 2 := by
      rw [effRank_eq_of_ne _ _ _ (hm_v ▸ huv), hm_v]; exact hvu_rk
    have heff_q : effRank p (privRank p D.oears) μB q ≤ 2 := by
      rw [effRank_eq_of_ne _ _ _ (hm_q ▸ hadj_wq.ne), hm_q]; exact hqw
    have heff_w : effRank p (privRank p D.oears) μB w ≤ 4 := by
      rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hadj_wq.ne.symm), hm_w]
      exact S.rank_H_le_four hwH ((twoCore_partition G q).mpr (Or.inl hqB)) hadj_wq
    by_cases hblk : G.Adj w q' ∧ p.rank w q' + 2 ≤ effRank p (privRank p D.oears) μB w ∧
        p.rank q' w + 2 ≤ privRank p D.oears q'
    · have hpr_q' := S.privRank_Q_le_four hq'Q
      exact hfour_le2 q' hq'Q hblk.1 (by omega) (by omega)
    · refine stitch_double_branch D huB hvB hwB hqB (S.hH_clique u huH v hvH huv) hadj_wq
        huw huq hvw hvq ?_ ?_
      · intro z hz a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · rw [S.hH_priv z huH] at ha; exact absurd ha (Finset.notMem_empty _)
        · rw [S.hH_priv z hvH] at ha; exact absurd ha (Finset.notMem_empty _)
        · rw [S.hH_priv z hwH] at ha; exact absurd ha (Finset.notMem_empty _)
        · have ha_adj : G.Adj z a := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z ha)).2
          have h1 := p.rank_pos z a ha_adj; rw [hm_q]; omega
      · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
        change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i at hbi
        change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j at hbj
        have h1 := p.rank_pos i j hadj
        have h2 := p.rank_pos j i hadj.symm
        rw [← S.hHQ_union, Finset.mem_union, hH_eq, hQ'] at hiB hjB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
        rcases hiB with (rfl | rfl | rfl) | (rfl | rfl)
        · omega
        · omega
        · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
          · omega
          · omega
          · exact absurd hadj (G.loopless _)
          · omega
          · rw [effRank_eq_of_fix _ _ _ hm_q'] at hbj
            exact hblk ⟨hadj, hbi, hbj⟩
        · omega
        · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
          · omega
          · omega
          · rw [effRank_eq_of_fix _ _ _ hm_q'] at hbi
            exact hblk ⟨hadj.symm, hbj, hbi⟩
          · omega
          · exact absurd hadj (G.loopless _)
  -- Now try `{(u, v)}`! Only `(w, x)` or `(w, y)` can `2`-block!
  by_cases hbx : G.Adj w x ∧ p.rank x w ≤ 2
  · exact htry_wq x y hxQ hyQ hxy hQ_eq hbx.1 hbx.2
  · by_cases hby : G.Adj w y ∧ p.rank y w ≤ 2
    · exact htry_wq y x hyQ hxQ hxy.symm (by rw [hQ_eq, Finset.pair_comm]) hby.1 hby.2
    · -- Neither `x` nor `y` can `2`-block with `w` (since `privRank q ≤ 4 ⇒ rank q w + 2 ≤ 4 ⇒ rank q w ≤ 2`)!
      refine S.stitch_single_H huH hvH huv ?_
      intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
      have h1 := p.rank_pos i j hadj
      have h2 := p.rank_pos j i hadj.symm
      have heff_u : effRank p (privRank p D.oears) (swapMatching u v) u ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (by simp [swapMatching, huv.symm])]; simpa [swapMatching] using huv_rk
      have heff_v : effRank p (privRank p D.oears) (swapMatching u v) v ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (by simp [swapMatching, huv])]; simpa [swapMatching] using hvu_rk
      have hm_x : (swapMatching u v).val x = x := Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm
      have hm_y : (swapMatching u v).val y = y := Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm
      have hpr_x := S.privRank_Q_le_four hxQ
      have hpr_y := S.privRank_Q_le_four hyQ
      rw [← S.hHQ_union, Finset.mem_union, hH_eq, hQ_eq] at hiB hjB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
      rcases hiB with (rfl | rfl | rfl) | (rfl | rfl)
      · omega
      · omega
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · omega
        · omega
        · exact absurd hadj (G.loopless _)
        · rw [effRank_eq_of_fix _ _ _ hm_x] at hbj; exact hbx ⟨hadj, by omega⟩
        · rw [effRank_eq_of_fix _ _ _ hm_y] at hbj; exact hby ⟨hadj, by omega⟩
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · omega
        · omega
        · rw [effRank_eq_of_fix _ _ _ hm_x] at hbi; exact hbx ⟨hadj.symm, by omega⟩
        · exact absurd hadj (G.loopless _)
        · exact S.hQ_indep i hxQ j hyQ hadj
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · omega
        · omega
        · rw [effRank_eq_of_fix _ _ _ hm_y] at hbi; exact hby ⟨hadj.symm, by omega⟩
        · exact S.hQ_indep i hyQ j hxQ hadj
        · exact absurd hadj (G.loopless _)
private lemma finset_triple_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_swap13 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_swap12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Branch 1 (`privRank x ≤ 2 ∧ privRank y ≤ 2`)** of `Subcase42Data`. -/
private lemma Subcase42Data.branch1_solve {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {a b c x y : V}
    (haH : a ∈ S.H) (hbH : b ∈ S.H) (hcH : c ∈ S.H) (hxQ : x ∈ S.Q) (hyQ : y ∈ S.Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxy : x ≠ y)
    (hH_eq : S.H = {a, b, c}) (hQ_eq : S.Q = {x, y})
    (hpr_x : privRank p D.oears x ≤ 2) (hpr_y : privRank p D.oears y ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have hdisj_HQ : ∀ u ∈ S.H, ∀ q ∈ S.Q, u ≠ q := fun u hu q hq heq ↦
    Finset.disjoint_left.mp S.hHQ_disj hu (heq ▸ hq)
  -- Helper: try single-edge matching `swapMatching u v` on `{u, v, w} = S.H`.
  have htry_single : ∀ u v w : V, u ∈ S.H → v ∈ S.H → w ∈ S.H →
      u ≠ v → u ≠ w → v ≠ w → S.H = {u, v, w} →
      ¬(p.rank u w + 2 ≤ p.rank u v ∧ p.rank w u ≤ 3) →
      ¬(p.rank v w + 2 ≤ p.rank v u ∧ p.rank w v ≤ 3) →
      ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
    intro u v w hu hv hw huv huw hvw hH' hnu hnv
    refine S.stitch_single_H hu hv huv ?_
    intro i hiB j hjB hadj hne ⟨hbi, hbj⟩
    have h1 := p.rank_pos i j hadj
    have h2 := p.rank_pos j i hadj.symm
    have hux := hdisj_HQ u hu x hxQ; have huy := hdisj_HQ u hu y hyQ
    have hvx := hdisj_HQ v hv x hxQ; have hvy := hdisj_HQ v hv y hyQ
    have hm_x : (swapMatching u v).val x = x := Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm
    have hm_y : (swapMatching u v).val y = y := Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm
    have hm_w : (swapMatching u v).val w = w := Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm
    have heff_x : effRank p (privRank p D.oears) (swapMatching u v) x ≤ 2 := by
      rw [effRank_eq_of_fix _ _ _ hm_x]; exact hpr_x
    have heff_y : effRank p (privRank p D.oears) (swapMatching u v) y ≤ 2 := by
      rw [effRank_eq_of_fix _ _ _ hm_y]; exact hpr_y
    have heff_w : effRank p (privRank p D.oears) (swapMatching u v) w = 5 := by
      rw [effRank_eq_of_fix _ _ _ hm_w]; exact S.privRank_H hw
    have heff_u : effRank p (privRank p D.oears) (swapMatching u v) u = p.rank u v := by
      rw [effRank_eq_of_ne _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
    have heff_v : effRank p (privRank p D.oears) (swapMatching u v) v = p.rank v u := by
      rw [effRank_eq_of_ne _ _ _ (by simp [swapMatching, huv])]; simp [swapMatching]
    rw [← S.hHQ_union, Finset.mem_union, hH', hQ_eq] at hiB hjB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
    rcases hiB with (rfl | rfl | rfl) | (rfl | rfl)
    · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
      · exact absurd hadj (G.loopless _)
      · exact absurd (by simp [swapMatching]) hne
      · exact hnu ⟨by omega, by omega⟩
      · omega
      · omega
    · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
      · exact absurd (by simp [swapMatching]) hne
      · exact absurd hadj (G.loopless _)
      · exact hnv ⟨by omega, by omega⟩
      · omega
      · omega
    · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
      · exact hnu ⟨by omega, by omega⟩
      · exact hnv ⟨by omega, by omega⟩
      · exact absurd hadj (G.loopless _)
      · omega
      · omega
    · omega
    · omega
  -- Helper: given a directed `3`-cycle `u0 → u1 → u2 → u0` on `S.H`, solve via `x`'s min-rank
  -- `twoCore` neighbor!
  have hsolve_cycle : ∀ u0 u1 u2 : V,
      u0 ∈ S.H → u1 ∈ S.H → u2 ∈ S.H →
      u0 ≠ u1 → u0 ≠ u2 → u1 ≠ u2 → S.H = {u0, u1, u2} →
      p.rank u0 u1 ≤ 2 → 3 ≤ p.rank u0 u2 →
      p.rank u1 u2 ≤ 2 → 3 ≤ p.rank u1 u0 →
      p.rank u2 u0 ≤ 2 → 3 ≤ p.rank u2 u1 →
      ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
    intro u0 u1 u2 h0 h1 h2 h01 h02 h12 hHc r01 r02 r12 r10 r20 r21
    -- Helper: match `{(u, v), (w, x)}` for any cyclic rotation `(u, v, w)` when `G.Adj w x` and
    -- `x` doesn't `2`-block any `twoCore` neighbor under `eff(x) = p.rank x w`.
    have hmatch_dir : ∀ u v w : V, u ∈ S.H → v ∈ S.H → w ∈ S.H →
        u ≠ v → u ≠ w → v ≠ w → S.H = {u, v, w} →
        p.rank u v ≤ 2 → 3 ≤ p.rank w v →
        G.Adj w x →
        (∀ z ∈ twoCore G, G.Adj x z → p.rank x w < p.rank x z + 2) →
        ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
      intro u v w hu hv hw huv huw hvw hH' huv_le hwv_ge hadj_wx hx_ok
      have huB : u ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hu
      have hvB : v ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hv
      have hwB : w ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hw
      have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hxQ
      have hux := hdisj_HQ u hu x hxQ; have hvx := hdisj_HQ v hv x hxQ
      have huy := hdisj_HQ u hu y hyQ; have hvy := hdisj_HQ v hv y hyQ
      have hwy := hdisj_HQ w hw y hyQ
      set μB := doubleSwapMatching u v w x huw hux hvw hvx
      have hm_u : μB.val u = v := by
        simp only [μB, doubleSwapMatching]
        rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
      have hm_w : μB.val w = x := by
        simp only [μB, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm)]
        simp [swapMatching]
      have hm_x : μB.val x = w := by
        simp only [μB, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm)]
        simp [swapMatching]
      have hm_y : μB.val y = y := by
        simp only [μB, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm)]
        exact Equiv.swap_apply_of_ne_of_ne hwy.symm hxy.symm
      have heff_u : effRank p (privRank p D.oears) μB u ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huv.symm), hm_u]; exact huv_le
      have heff_w : effRank p (privRank p D.oears) μB w ≤ 4 := by
        rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hadj_wx.ne.symm), hm_w]
        exact S.rank_H_le_four hw ((twoCore_partition G x).mpr (Or.inl hxB)) hadj_wx
      have heff_x : effRank p (privRank p D.oears) μB x = p.rank x w := by
        rw [effRank_eq_of_ne _ _ _ (hm_x ▸ hadj_wx.ne), hm_x]
      have heff_y : effRank p (privRank p D.oears) μB y ≤ 2 := by
        rw [effRank_eq_of_fix _ _ _ hm_y]; exact hpr_y
      refine stitch_double_branch D huB hvB hwB hxB (S.hH_clique u hu v hv huv) hadj_wx
        huw hux hvw hvx ?_ ?_
      · intro z hz a ha
        change p.rank z (μB.val z) < p.rank z a + 2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · rw [S.hH_priv z hu] at ha; exact absurd ha (Finset.notMem_empty _)
        · rw [S.hH_priv z hv] at ha; exact absurd ha (Finset.notMem_empty _)
        · rw [S.hH_priv z hw] at ha; exact absurd ha (Finset.notMem_empty _)
        · have ha_tc := Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z ha)
          rw [hm_x]; exact hx_ok a ha_tc.1 ha_tc.2
      · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
        change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i at hbi
        change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j at hbj
        have h1 := p.rank_pos i j hadj
        have h2 := p.rank_pos j i hadj.symm
        have hiC : i ∈ twoCore G := (twoCore_partition G i).mpr (Or.inl hiB)
        have hjC : j ∈ twoCore G := (twoCore_partition G j).mpr (Or.inl hjB)
        rw [← S.hHQ_union, Finset.mem_union, hH', hQ_eq] at hiB hjB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
        rcases hiB with (rfl | rfl | rfl) | (rfl | rfl)
        · omega
        · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
          · omega
          · exact absurd hadj (G.loopless _)
          · omega
          · have := hx_ok i hiC hadj.symm; omega
          · omega
        · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
          · omega
          · omega
          · exact absurd hadj (G.loopless _)
          · have := hx_ok i hiC hadj.symm; omega
          · omega
        · have := hx_ok j hjC hadj; omega
        · omega
    -- Helper: dispatch `w ∈ S.H` to the matching cyclic rotation!
    have hmatch_dir_any : ∀ w ∈ S.H, G.Adj w x →
        (∀ z ∈ twoCore G, G.Adj x z → p.rank x w < p.rank x z + 2) →
        ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
      intro w hw hadj hx_ok
      rw [hHc] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hmatch_dir u1 u2 w h1 h2 h0 h12 h01.symm h02.symm
          (hHc.trans (finset_triple_rot ..)) r12 r02 hadj hx_ok
      · exact hmatch_dir u2 u0 w h2 h0 h1 h02.symm h12.symm h01
          (hHc.trans (finset_triple_rot2 ..)) r20 r10 hadj hx_ok
      · exact hmatch_dir u0 u1 w h0 h1 h2 h01 h02 h12 hHc r01 r21 hadj hx_ok
    -- Pick `w_min` minimizing `p.rank x` over `(twoCore G).filter (G.Adj x)`.
    let Nx : Finset V := (twoCore G).filter (G.Adj x)
    have hNx_ne : Nx.Nonempty := Finset.card_pos.mp (by rw [show Nx.card = twoCoreDeg G x from rfl, S.hQ_deg x hxQ]; omega)
    obtain ⟨wmin, hwmin_mem, hwmin_le⟩ := Finset.exists_min_image Nx (p.rank x) hNx_ne
    have hwmin_tc : wmin ∈ twoCore G := (Finset.mem_filter.mp hwmin_mem).1
    have hwmin_adj : G.Adj x wmin := (Finset.mem_filter.mp hwmin_mem).2
    have hmin_all : ∀ z ∈ twoCore G, G.Adj x z → p.rank x wmin ≤ p.rank x z :=
      fun z hz hadj ↦ hwmin_le z (Finset.mem_filter.mpr ⟨hz, hadj⟩)
    rcases S.twoCore_nbr_of_Q hxQ hwmin_tc hwmin_adj with hwmin_H | ⟨e0, he0, he0z, hwmin_eq⟩
    · exact hmatch_dir_any wmin hwmin_H hwmin_adj.symm (fun z hz hadj ↦ by have := hmin_all z hz hadj; omega)
    · -- `wmin = e0.verts.getLast e0.hne` (`e0 ∈ D.oears`, `e0.z = x`, `e0.u ∈ S.H`)!
      have he0_uH : e0.u ∈ S.H := (S.hears e0 he0).1
      have huz : e0.u ≠ e0.z := fun heq ↦
        Finset.disjoint_left.mp S.hHQ_disj he0_uH (heq ▸ (S.hears e0 he0).2.1)
      obtain ⟨useZ, μ0, h0_acc, h0_supp, h0_u, h0_zT, h0_zF, h0_int⟩ :=
        exists_ear_match_u p e0 huz
      by_cases hok : useZ = true ∨ bestOutRank G p x ≤ 2 ∨
          ∃ e1 ∈ D.oears, e1 ≠ e0 ∧ e1.z = x ∧ p.rank x (e1.verts.getLast e1.hne) ≤ 2
      · -- Apply `S.stitch_one_ear_override` on `e0` with the matching cyclic rotation!
        have hmin_e0 : ∀ z ∈ twoCore G, G.Adj e0.z z →
            p.rank e0.z (e0.verts.getLast e0.hne) ≤ p.rank e0.z z := by
          rw [he0z, ← hwmin_eq]; exact hmin_all
        have hq_okF : useZ = false → bestOutRank G p e0.z ≤ 2 ∨
            ∃ e1 ∈ D.oears, e1 ≠ e0 ∧ e1.z = e0.z ∧ p.rank e0.z (e1.verts.getLast e1.hne) ≤ 2 := by
          intro hf; rw [he0z]
          rcases hok with ht | hbor | hex
          · rw [hf] at ht; cases ht
          · exact Or.inl hbor
          · exact Or.inr hex
        have he0u_mem : e0.u ∈ ({u0, u1, u2} : Finset V) := hHc ▸ he0_uH
        simp only [Finset.mem_insert, Finset.mem_singleton] at he0u_mem
        rcases he0u_mem with hu_eq | hu_eq | hu_eq
        · exact S.stitch_one_ear_override he0 h1 h2 hyQ h12 (hu_eq.symm ▸ h01.symm)
            (hu_eq.symm ▸ h02.symm) (he0z.symm ▸ hxy.symm)
            (by rw [hHc, hu_eq]; exact finset_triple_rot ..) (by rw [hQ_eq, he0z])
            r12 (hu_eq.symm ▸ r02) hpr_y hmin_e0 h0_acc h0_supp h0_u h0_zT h0_zF h0_int hq_okF
        · exact S.stitch_one_ear_override he0 h2 h0 hyQ h02.symm (hu_eq.symm ▸ h12.symm)
            (hu_eq.symm ▸ h01) (he0z.symm ▸ hxy.symm)
            (by rw [hHc, hu_eq]; exact finset_triple_rot2 ..) (by rw [hQ_eq, he0z])
            r20 (hu_eq.symm ▸ r10) hpr_y hmin_e0 h0_acc h0_supp h0_u h0_zT h0_zF h0_int hq_okF
        · exact S.stitch_one_ear_override he0 h0 h1 hyQ h01 (hu_eq.symm ▸ h02)
            (hu_eq.symm ▸ h12) (he0z.symm ▸ hxy.symm)
            (by rw [hHc, hu_eq]) (by rw [hQ_eq, he0z])
            r01 (hu_eq.symm ▸ r21) hpr_y hmin_e0 h0_acc h0_supp h0_u h0_zT h0_zF h0_int hq_okF
      · -- `¬hok`: `bestOutRank x ≥ 3` and every ear `e1 ≠ e0` of `x` has rank `≥ 3`!
        -- So `x`'s rank-`2` `twoCore` neighbor `z2` lies in `S.H`!
        push_neg at hok
        have hbor3 : 3 ≤ bestOutRank G p x := by omega
        obtain ⟨z1, hz1_tc, hz1_adj, hz1_rk⟩ :=
          exists_twoCore_nbr_of_rank_lt_bestOutRank p x (r := 1) (by omega) (by omega)
        obtain ⟨z2, hz2_tc, hz2_adj, hz2_rk⟩ :=
          exists_twoCore_nbr_of_rank_lt_bestOutRank p x (r := 2) (by omega) (by omega)
        have hwmin_rk1 : p.rank x wmin = 1 := by
          have := hmin_all z1 hz1_tc hz1_adj
          have := p.rank_pos x wmin hwmin_adj
          omega
        rcases S.twoCore_nbr_of_Q hxQ hz2_tc hz2_adj with hz2_H | ⟨e1, he1, he1z, hz2_eq⟩
        · exact hmatch_dir_any z2 hz2_H hz2_adj.symm (fun z _ hadj ↦ by
            have := p.rank_pos x z hadj; omega)
        · by_cases heq : e1 = e0
          · subst heq; rw [← hwmin_eq] at hz2_eq; rw [hz2_eq] at hz2_rk; omega
          · have := hok.2.2 e1 he1 heq he1z; rw [← hz2_eq] at this; omega
  -- Try the three edges `(a,b)`, `(b,c)`, `(c,a)`. If all fail, deduce a directed `3`-cycle!
  by_cases h_ab : ¬(p.rank a c + 2 ≤ p.rank a b ∧ p.rank c a ≤ 3) ∧
      ¬(p.rank b c + 2 ≤ p.rank b a ∧ p.rank c b ≤ 3)
  · exact htry_single a b c haH hbH hcH hab hac hbc hH_eq h_ab.1 h_ab.2
  by_cases h_bc : ¬(p.rank b a + 2 ≤ p.rank b c ∧ p.rank a b ≤ 3) ∧
      ¬(p.rank c a + 2 ≤ p.rank c b ∧ p.rank a c ≤ 3)
  · exact htry_single b c a hbH hcH haH hbc hab.symm hac.symm
      (hH_eq.trans (finset_triple_rot ..)) h_bc.1 h_bc.2
  by_cases h_ca : ¬(p.rank c b + 2 ≤ p.rank c a ∧ p.rank b c ≤ 3) ∧
      ¬(p.rank a b + 2 ≤ p.rank a c ∧ p.rank b a ≤ 3)
  · exact htry_single c a b hcH haH hbH hac.symm hbc.symm hab
      (hH_eq.trans (finset_triple_rot2 ..)) h_ca.1 h_ca.2
  -- Extract the 4-bound on all `H-H` ranks and deduce the directed `3`-cycle!
  have raB : p.rank a b ≤ 4 := S.rank_H_le_four haH ((twoCore_partition G b).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ hbH))) (S.hH_clique a haH b hbH hab)
  have raC : p.rank a c ≤ 4 := S.rank_H_le_four haH ((twoCore_partition G c).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ hcH))) (S.hH_clique a haH c hcH hac)
  have rbA : p.rank b a ≤ 4 := S.rank_H_le_four hbH ((twoCore_partition G a).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ haH))) (S.hH_clique b hbH a haH hab.symm)
  have rbC : p.rank b c ≤ 4 := S.rank_H_le_four hbH ((twoCore_partition G c).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ hcH))) (S.hH_clique b hbH c hcH hbc)
  have rcA : p.rank c a ≤ 4 := S.rank_H_le_four hcH ((twoCore_partition G a).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ haH))) (S.hH_clique c hcH a haH hac.symm)
  have rcB : p.rank c b ≤ 4 := S.rank_H_le_four hcH ((twoCore_partition G b).mpr (Or.inl (S.hHQ_union ▸ Finset.mem_union_left _ hbH))) (S.hH_clique c hcH b hbH hbc.symm)
  have ha1 : 1 ≤ p.rank a b := p.rank_pos a b (S.hH_clique a haH b hbH hab)
  have ha2 : 1 ≤ p.rank a c := p.rank_pos a c (S.hH_clique a haH c hcH hac)
  have hb1 : 1 ≤ p.rank b a := p.rank_pos b a (S.hH_clique b hbH a haH hab.symm)
  have hb2 : 1 ≤ p.rank b c := p.rank_pos b c (S.hH_clique b hbH c hcH hbc)
  have hc1 : 1 ≤ p.rank c a := p.rank_pos c a (S.hH_clique c hcH a haH hac.symm)
  have hc2 : 1 ≤ p.rank c b := p.rank_pos c b (S.hH_clique c hcH b hbH hbc.symm)
  have hab_or : (p.rank a c + 2 ≤ p.rank a b ∧ p.rank c a ≤ 3) ∨
      (p.rank b c + 2 ≤ p.rank b a ∧ p.rank c b ≤ 3) := by
    by_contra h; exact h_ab ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  have hbc_or : (p.rank b a + 2 ≤ p.rank b c ∧ p.rank a b ≤ 3) ∨
      (p.rank c a + 2 ≤ p.rank c b ∧ p.rank a c ≤ 3) := by
    by_contra h; exact h_bc ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  have hca_or : (p.rank c b + 2 ≤ p.rank c a ∧ p.rank b c ≤ 3) ∨
      (p.rank a b + 2 ≤ p.rank a c ∧ p.rank b a ≤ 3) := by
    by_contra h; exact h_ca ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  by_cases hab_dir : p.rank a b + 2 ≤ p.rank a c
  · have hbc_dir : p.rank b c + 2 ≤ p.rank b a := by
      rcases hab_or with h | h <;> omega
    have hca_dir : p.rank c a + 2 ≤ p.rank c b := by
      rcases hbc_or with h | h <;> omega
    exact hsolve_cycle a b c haH hbH hcH hab hac hbc hH_eq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hac_dir : p.rank a c + 2 ≤ p.rank a b := by
      rcases hca_or with h | h
      · rcases hbc_or with h' | h' <;> [omega; omega]
      · omega
    have hcb_dir : p.rank c b + 2 ≤ p.rank c a := by
      rcases hca_or with h | h <;> omega
    have hba_dir : p.rank b a + 2 ≤ p.rank b c := by
      rcases hbc_or with h | h <;> omega
    exact hsolve_cycle a c b haH hcH hbH hac hab hbc.symm
      (hH_eq.trans (finset_triple_swap23 ..))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Branch 2 (`3 ≤ privRank q ∧ privRank q' ≤ 2`)** of `Subcase42Data`. -/
private lemma Subcase42Data.branch2_solve {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {a b c q q' : V}
    (haH : a ∈ S.H) (hbH : b ∈ S.H) (hcH : c ∈ S.H) (hqQ : q ∈ S.Q) (hq'Q : q' ∈ S.Q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hqq' : q ≠ q')
    (hH_eq : S.H = {a, b, c}) (hQ_eq : S.Q = {q, q'})
    (hpr_q : 3 ≤ privRank p D.oears q) (hpr_q' : privRank p D.oears q' ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have hbor_q : 3 ≤ bestOutRank G p q := le_trans hpr_q (privRank_le_bestOutRank p D.oears q)
  obtain ⟨w1, hw1_tc, hw1_adj, hw1_rk⟩ :=
    exists_twoCore_nbr_of_rank_lt_bestOutRank p q (r := 1) (by omega) (by omega)
  -- `w1` cannot be an ear endpoint of `q` since `privRank q ≥ 3 > 1 = p.rank q w1`.
  have hw1_H : w1 ∈ S.H := by
    rcases S.twoCore_nbr_of_Q hqQ hw1_tc hw1_adj with h | ⟨e, he, hez, hlast⟩
    · exact h
    · have hw1_priv : w1 ∈ privEnds p D.oears q := by
        simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨e, he, Or.inl ⟨hez, hlast.symm⟩⟩
      have := privRank_le_of_mem_privEnds p D.oears hw1_priv
      omega
  -- Helper: given `{u, v, w} = S.H` with `G.Adj w q ∧ p.rank q w = 1`, try `{(u, v), (w, q)}`.
  have htry : ∀ u v w : V, u ∈ S.H → v ∈ S.H → w ∈ S.H →
      u ≠ v → u ≠ w → v ≠ w → S.H = {u, v, w} →
      G.Adj w q → p.rank q w = 1 →
      ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
    intro u v w hu hv hw huv huw hvw hH' hadj_wq hqw1
    have huB : u ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hu
    have hvB : v ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hv
    have hwB : w ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hw
    have hqB : q ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hqQ
    have hdisj_HQ : ∀ s ∈ S.H, ∀ t ∈ S.Q, s ≠ t := fun s hs t ht heq ↦
      Finset.disjoint_left.mp S.hHQ_disj hs (heq ▸ ht)
    have huq := hdisj_HQ u hu q hqQ; have hvq := hdisj_HQ v hv q hqQ
    have huq' := hdisj_HQ u hu q' hq'Q; have hvq' := hdisj_HQ v hv q' hq'Q
    have hwq' := hdisj_HQ w hw q' hq'Q
    by_cases hbu : p.rank u w ≤ 2 ∧ p.rank w u ≤ 2
    · exact S.good_H_pair_wins hu hw hv hqQ hq'Q huw huv hvw.symm hqq'
        (hH'.trans (finset_triple_swap23 ..)) hQ_eq hbu.1 hbu.2
    by_cases hbv : p.rank v w ≤ 2 ∧ p.rank w v ≤ 2
    · exact S.good_H_pair_wins hv hw hu hqQ hq'Q hvw huv.symm huw.symm hqq'
        (hH'.trans (finset_triple_rot ..)) hQ_eq hbv.1 hbv.2
    -- Otherwise `{(u, v), (w, q)}` has NO `2`-blocking edge!
    set μB := doubleSwapMatching u v w q huw huq hvw hvq
    have hm_u : μB.val u = v := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
    have hm_v : μB.val v = u := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv])]; simp [swapMatching]
    have hm_w : μB.val w = q := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm)]
      simp [swapMatching]
    have hm_q : μB.val q = w := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huq.symm hvq.symm)]
      simp [swapMatching]
    have hm_q' : μB.val q' = q' := by
      simp only [μB, doubleSwapMatching]
      rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huq'.symm hvq'.symm)]
      exact Equiv.swap_apply_of_ne_of_ne hwq'.symm hqq'.symm
    have heff_u : effRank p (privRank p D.oears) μB u ≤ 4 := by
      rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huv.symm), hm_u]
      exact S.rank_H_le_four hu ((twoCore_partition G v).mpr (Or.inl hvB)) (S.hH_clique u hu v hv huv)
    have heff_v : effRank p (privRank p D.oears) μB v ≤ 4 := by
      rw [effRank_eq_of_ne _ _ _ (hm_v ▸ huv), hm_v]
      exact S.rank_H_le_four hv ((twoCore_partition G u).mpr (Or.inl huB)) (S.hH_clique v hv u hu huv.symm)
    have heff_w : effRank p (privRank p D.oears) μB w ≤ 4 := by
      rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hadj_wq.ne.symm), hm_w]
      exact S.rank_H_le_four hw ((twoCore_partition G q).mpr (Or.inl hqB)) hadj_wq
    have heff_q : effRank p (privRank p D.oears) μB q = 1 := by
      rw [effRank_eq_of_ne _ _ _ (hm_q ▸ hadj_wq.ne), hm_q]; exact hqw1
    have heff_q' : effRank p (privRank p D.oears) μB q' ≤ 2 := by
      rw [effRank_eq_of_fix _ _ _ hm_q']; exact hpr_q'
    refine stitch_double_branch D huB hvB hwB hqB (S.hH_clique u hu v hv huv) hadj_wq
      huw huq hvw hvq ?_ ?_
    · intro z hz s hs
      change p.rank z (μB.val z) < p.rank z s + 2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [S.hH_priv z hu] at hs; exact absurd hs (Finset.notMem_empty _)
      · rw [S.hH_priv z hv] at hs; exact absurd hs (Finset.notMem_empty _)
      · rw [S.hH_priv z hw] at hs; exact absurd hs (Finset.notMem_empty _)
      · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
        have := p.rank_pos z s hs_adj; rw [hm_q, hqw1]; omega
    · intro i hiB j hjB hadj hne ⟨hbi, hbj⟩
      change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i at hbi
      change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j at hbj
      have h1 := p.rank_pos i j hadj
      have h2 := p.rank_pos j i hadj.symm
      rw [← S.hHQ_union, Finset.mem_union, hH', hQ_eq] at hiB hjB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
      rcases hiB with (rfl | rfl | rfl) | (rfl | rfl)
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · exact absurd hadj (G.loopless _)
        · exact absurd hm_u hne
        · exact hbu ⟨by omega, by omega⟩
        · omega
        · omega
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · exact absurd hm_v hne
        · exact absurd hadj (G.loopless _)
        · exact hbv ⟨by omega, by omega⟩
        · omega
        · omega
      · rcases hjB with (rfl | rfl | rfl) | (rfl | rfl)
        · exact hbu ⟨by omega, by omega⟩
        · exact hbv ⟨by omega, by omega⟩
        · exact absurd hadj (G.loopless _)
        · omega
        · omega
      · omega
      · omega
  rw [hH_eq] at hw1_H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_H
  rcases hw1_H with rfl | rfl | rfl
  · exact htry b c w1 hbH hcH haH hbc hab.symm hac.symm
      (hH_eq.trans (finset_triple_rot ..)) hw1_adj.symm hw1_rk
  · exact htry c a w1 hcH haH hbH hac.symm hbc.symm hab
      (hH_eq.trans (finset_triple_rot2 ..)) hw1_adj.symm hw1_rk
  · exact htry a b w1 haH hbH hcH hab hac hbc hH_eq hw1_adj.symm hw1_rk
/-- Helper: a 4-vertex double swap where ALL FOUR matched vertices have `effRank ≤ 2` always
yields a `2`-stable matching of `G`. -/
private lemma finset_union_3_2 {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c} : Finset α) ∪ {d, e} = {a, b, c, d, e} := by
  ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_quint_wxuyv {α : Type*} [DecidableEq α] (u v w x y : α) :
    ({u, v, w, x, y} : Finset α) = {w, x, u, y, v} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_quint_vxwyu {α : Type*} [DecidableEq α] (u v w x y : α) :
    ({u, v, w, x, y} : Finset α) = {v, x, w, y, u} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma stitch_four_le2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} (D : OrientedEarDecomp G p)
    {a b c d e : V}
    (hB_eq : branchCore G = {a, b, c, d, e})
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : p.rank a b ≤ 2) (h2 : p.rank b a ≤ 2) (h3 : p.rank c d ≤ 2) (h4 : p.rank d c ≤ 2) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have haB : a ∈ branchCore G := by rw [hB_eq]; simp
  have hbB : b ∈ branchCore G := by rw [hB_eq]; simp
  have hcB : c ∈ branchCore G := by rw [hB_eq]; simp
  have hdB : d ∈ branchCore G := by rw [hB_eq]; simp
  set μB := doubleSwapMatching a b c d hac had hbc hbd
  have hm_a : μB.val a = b := by
    simp only [μB, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hab.ne.symm])]; simp [swapMatching]
  have hm_b : μB.val b = a := by
    simp only [μB, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hab.ne])]; simp [swapMatching]
  have hm_c : μB.val c = d := by
    simp only [μB, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm)]
    simp [swapMatching]
  have hm_d : μB.val d = c := by
    simp only [μB, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm)]
    simp [swapMatching]
  have heff_a : effRank p (privRank p D.oears) μB a ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_a ▸ hab.ne.symm), hm_a]; exact h1
  have heff_b : effRank p (privRank p D.oears) μB b ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_b ▸ hab.ne), hm_b]; exact h2
  have heff_c : effRank p (privRank p D.oears) μB c ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_c ▸ hcd.ne.symm), hm_c]; exact h3
  have heff_d : effRank p (privRank p D.oears) μB d ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_d ▸ hcd.ne), hm_d]; exact h4
  refine stitch_double_branch D haB hbB hcB hdB hab hcd hac had hbc hbd ?_ ?_
  · intro z hz s hs
    change p.rank z (μB.val z) < p.rank z s + 2
    have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
    have hpos := p.rank_pos z s hs_adj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hm_a]; omega
    · rw [hm_b]; omega
    · rw [hm_c]; omega
    · rw [hm_d]; omega
  · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
    change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μB i at hbi
    change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μB j at hbj
    have hp1 := p.rank_pos i j hadj
    have hp2 := p.rank_pos j i hadj.symm
    rw [hB_eq] at hiB hjB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
    rcases hiB with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · exact absurd hadj (G.loopless _)

/-- Helper for Branch 3: given `{u, v, w} = S.H`, `{x, y} = S.Q`, `G.Adj v y`, `p.rank y v ≤ 2`,
`p.rank u w ≤ 2`, and `p.rank w u = 3`, solve via `{(u, w), (v, y)}`. -/
private lemma Subcase42Data.branch3_uw_vy {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {u v w x y : V}
    (huH : u ∈ S.H) (hvH : v ∈ S.H) (hwH : w ∈ S.H) (hxQ : x ∈ S.Q) (hyQ : y ∈ S.Q)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hxy : x ≠ y)
    (hH_eq : S.H = {u, v, w}) (hQ_eq : S.Q = {x, y})
    (hvy_adj : G.Adj v y) (hyv_le2 : p.rank y v ≤ 2)
    (huw_le2 : p.rank u w ≤ 2) (hwu_eq3 : p.rank w u = 3) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  have huB : u ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ huH
  have hvB : v ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hvH
  have hwB : w ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hwH
  have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hxQ
  have hyB : y ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hyQ
  have hdisj : ∀ s ∈ S.H, ∀ t ∈ S.Q, s ≠ t := fun s hs t ht heq ↦
    Finset.disjoint_left.mp S.hHQ_disj hs (heq ▸ ht)
  have hux := hdisj u huH x hxQ; have huy := hdisj u huH y hyQ
  have hvx := hdisj v hvH x hxQ; have hvy := hdisj v hvH y hyQ
  have hwx := hdisj w hwH x hxQ; have hwy := hdisj w hwH y hyQ
  have hB5 : branchCore G = {u, v, w, x, y} := by
    rw [← S.hHQ_union, hH_eq, hQ_eq]; exact finset_union_3_2 u v w x y
  have hpr_x := S.privRank_Q_le_four hxQ
  have hpr_y := S.privRank_Q_le_four hyQ
  -- Case A: `(v, w)` is a good H-pair (`p.rank v w ≤ 2 ∧ p.rank w v ≤ 2`).
  by_cases hvw_good : p.rank v w ≤ 2 ∧ p.rank w v ≤ 2
  · exact S.good_H_pair_wins hvH hwH huH hxQ hyQ hvw huv.symm huw.symm hxy
      (hH_eq.trans (finset_triple_rot ..)) hQ_eq hvw_good.1 hvw_good.2
  -- Case B: `(w, x)` has `G.Adj w x ∧ p.rank w x = 1 ∧ p.rank x w ≤ 2`.
  by_cases hwx_good : G.Adj w x ∧ p.rank w x = 1 ∧ p.rank x w ≤ 2
  · -- Try `{(w, x), (v, y)}`: `w, x, y` all have `eff ≤ 2`, so ONLY `(u, v)` can `2`-block!
    by_cases huv_blk : p.rank u v ≤ 3 ∧ p.rank v u ≤ 2
    · by_cases huv_good : p.rank u v ≤ 2
      · exact S.good_H_pair_wins huH hvH hwH hxQ hyQ huv huw hvw hxy hH_eq hQ_eq huv_good huv_blk.2
      · -- `p.rank u v = 3`, `p.rank v u ≤ 2`. Try `{(u, v), (w, x)}`: `v, w, x` have `eff ≤ 2`,
        -- so ONLY `(u, y)` can `2`-block!
        by_cases huy_blk : G.Adj u y ∧ p.rank u y = 1 ∧ p.rank y u ≤ 2
        · -- `{(w, x), (u, y)}` has ALL FOUR matched vertices with `eff ≤ 2`!
          exact stitch_four_le2 D (hB5.trans (finset_quint_wxuyv u v w x y))
            hwx_good.1 huy_blk.1 huw.symm hwy hux.symm hxy
            (by omega) hwx_good.2.2 (by omega) huy_blk.2.2
        · set μ3 := doubleSwapMatching u v w x huw hux hvw hvx
          have hm_u : μ3.val u = v := by
            simp only [μ3, doubleSwapMatching]
            rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv.symm])]; simp [swapMatching]
          have hm_v : μ3.val v = u := by
            simp only [μ3, doubleSwapMatching]
            rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huv])]; simp [swapMatching]
          have hm_w : μ3.val w = x := by
            simp only [μ3, doubleSwapMatching]
            rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm)]
            simp [swapMatching]
          have hm_x : μ3.val x = w := by
            simp only [μ3, doubleSwapMatching]
            rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hux.symm hvx.symm)]
            simp [swapMatching]
          have hm_y : μ3.val y = y := by
            simp only [μ3, doubleSwapMatching]
            rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm)]
            exact Equiv.swap_apply_of_ne_of_ne hwy.symm hxy.symm
          have heff_u : effRank p (privRank p D.oears) μ3 u = 3 := by
            rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huv.symm), hm_u]; omega
          have heff_v : effRank p (privRank p D.oears) μ3 v ≤ 2 := by
            rw [effRank_eq_of_ne _ _ _ (hm_v ▸ huv), hm_v]; exact huv_blk.2
          have heff_w : effRank p (privRank p D.oears) μ3 w ≤ 2 := by
            rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hwx.symm), hm_w]; omega
          have heff_x : effRank p (privRank p D.oears) μ3 x ≤ 2 := by
            rw [effRank_eq_of_ne _ _ _ (hm_x ▸ hwx), hm_x]; exact hwx_good.2.2
          have heff_y : effRank p (privRank p D.oears) μ3 y ≤ 4 := by
            rw [effRank_eq_of_fix _ _ _ hm_y]; exact hpr_y
          refine stitch_double_branch D huB hvB hwB hxB (S.hH_clique u huH v hvH huv) hwx_good.1
            huw hux hvw hvx ?_ ?_
          · intro z hz s hs
            change p.rank z (μ3.val z) < p.rank z s + 2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · rw [S.hH_priv z huH] at hs; exact absurd hs (Finset.notMem_empty _)
            · rw [S.hH_priv z hvH] at hs; exact absurd hs (Finset.notMem_empty _)
            · rw [S.hH_priv z hwH] at hs; exact absurd hs (Finset.notMem_empty _)
            · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
              have := p.rank_pos z s hs_adj; rw [hm_x]; omega
          · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
            change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μ3 i at hbi
            change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μ3 j at hbj
            have hp1 := p.rank_pos i j hadj; have hp2 := p.rank_pos j i hadj.symm
            rw [hB5] at hiB hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
            rcases hiB with rfl | rfl | rfl | rfl | rfl
            · rcases hjB with rfl | rfl | rfl | rfl | rfl
              · exact absurd hadj (G.loopless _)
              · omega
              · omega
              · omega
              · exact huy_blk ⟨hadj, by omega, by omega⟩
            · omega
            · omega
            · omega
            · rcases hjB with rfl | rfl | rfl | rfl | rfl
              · exact huy_blk ⟨hadj.symm, by omega, by omega⟩
              · omega
              · omega
              · omega
              · exact absurd hadj (G.loopless _)
    · -- `{(w, x), (v, y)}` is `2`-stable!
      set μ2 := doubleSwapMatching w x v y hvw.symm hwy hvx.symm hxy
      have hm_w : μ2.val w = x := by
        simp only [μ2, doubleSwapMatching]
        rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hwx.symm])]; simp [swapMatching]
      have hm_x : μ2.val x = w := by
        simp only [μ2, doubleSwapMatching]
        rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hwx])]; simp [swapMatching]
      have hm_v : μ2.val v = y := by
        simp only [μ2, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hvw hvx)]
        simp [swapMatching]
      have hm_y : μ2.val y = v := by
        simp only [μ2, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hwy.symm hxy.symm)]
        simp [swapMatching]
      have hm_u : μ2.val u = u := by
        simp only [μ2, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw hux)]
        exact Equiv.swap_apply_of_ne_of_ne huv huy
      have heff_w : effRank p (privRank p D.oears) μ2 w ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_w ▸ hwx.symm), hm_w]; omega
      have heff_x : effRank p (privRank p D.oears) μ2 x ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_x ▸ hwx), hm_x]; exact hwx_good.2.2
      have heff_y : effRank p (privRank p D.oears) μ2 y ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_y ▸ hvy), hm_y]; exact hyv_le2
      have heff_v : effRank p (privRank p D.oears) μ2 v ≤ 4 := by
        rw [effRank_eq_of_ne _ _ _ (hm_v ▸ hvy.symm), hm_v]
        exact S.rank_H_le_four hvH ((twoCore_partition G y).mpr (Or.inl hyB)) hvy_adj
      have heff_u : effRank p (privRank p D.oears) μ2 u = 5 := by
        rw [effRank_eq_of_fix _ _ _ hm_u]; exact S.privRank_H huH
      refine stitch_double_branch D hwB hxB hvB hyB hwx_good.1 hvy_adj hvw.symm hwy hvx.symm hxy ?_ ?_
      · intro z hz s hs
        change p.rank z (μ2.val z) < p.rank z s + 2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · rw [S.hH_priv z hwH] at hs; exact absurd hs (Finset.notMem_empty _)
        · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
          have := p.rank_pos z s hs_adj; rw [hm_x]; omega
        · rw [S.hH_priv z hvH] at hs; exact absurd hs (Finset.notMem_empty _)
        · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
          have := p.rank_pos z s hs_adj; rw [hm_y]; omega
      · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
        change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μ2 i at hbi
        change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μ2 j at hbj
        have hp1 := p.rank_pos i j hadj; have hp2 := p.rank_pos j i hadj.symm
        rw [hB5] at hiB hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
        rcases hiB with rfl | rfl | rfl | rfl | rfl
        · rcases hjB with rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj (G.loopless _)
          · exact huv_blk ⟨by omega, by omega⟩
          · omega
          · omega
          · omega
        · rcases hjB with rfl | rfl | rfl | rfl | rfl
          · exact huv_blk ⟨by omega, by omega⟩
          · exact absurd hadj (G.loopless _)
          · omega
          · omega
          · omega
        · omega
        · omega
        · omega
  -- Case C: `(v, x)` has `G.Adj v x ∧ p.rank v x ≤ 2 ∧ p.rank x v ≤ 2`.
  by_cases hvx_good : G.Adj v x ∧ p.rank v x ≤ 2 ∧ p.rank x v ≤ 2
  · -- Try `{(u, w), (v, x)}`: `u, v, x` have `eff ≤ 2`, so ONLY `(w, y)` can `2`-block!
    by_cases hwy_blk : G.Adj w y ∧ p.rank w y = 1 ∧ p.rank y w ≤ 2
    · -- `{(v, x), (w, y)}` has ALL FOUR matched vertices with `eff ≤ 2`!
      exact stitch_four_le2 D (hB5.trans (finset_quint_vxwyu u v w x y))
        hvx_good.1 hwy_blk.1 hvw hvy hwx.symm hxy
        hvx_good.2.1 hvx_good.2.2 (by omega) hwy_blk.2.2
    · set μ4 := doubleSwapMatching u w v x huv hux hvw.symm hwx
      have hm_u : μ4.val u = w := by
        simp only [μ4, doubleSwapMatching]
        rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huw.symm])]; simp [swapMatching]
      have hm_w : μ4.val w = u := by
        simp only [μ4, doubleSwapMatching]
        rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huw])]; simp [swapMatching]
      have hm_v : μ4.val v = x := by
        simp only [μ4, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huv.symm hvw)]
        simp [swapMatching]
      have hm_x : μ4.val x = v := by
        simp only [μ4, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hux.symm hwx.symm)]
        simp [swapMatching]
      have hm_y : μ4.val y = y := by
        simp only [μ4, doubleSwapMatching]
        rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huy.symm hwy.symm)]
        exact Equiv.swap_apply_of_ne_of_ne hvy.symm hxy.symm
      have heff_u : effRank p (privRank p D.oears) μ4 u ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huw.symm), hm_u]; exact huw_le2
      have heff_w : effRank p (privRank p D.oears) μ4 w = 3 := by
        rw [effRank_eq_of_ne _ _ _ (hm_w ▸ huw), hm_w]; exact hwu_eq3
      have heff_v : effRank p (privRank p D.oears) μ4 v ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_v ▸ hvx.symm), hm_v]; exact hvx_good.2.1
      have heff_x : effRank p (privRank p D.oears) μ4 x ≤ 2 := by
        rw [effRank_eq_of_ne _ _ _ (hm_x ▸ hvx), hm_x]; exact hvx_good.2.2
      have heff_y : effRank p (privRank p D.oears) μ4 y ≤ 4 := by
        rw [effRank_eq_of_fix _ _ _ hm_y]; exact hpr_y
      refine stitch_double_branch D huB hwB hvB hxB (S.hH_clique u huH w hwH huw) hvx_good.1
        huv hux hvw.symm hwx ?_ ?_
      · intro z hz s hs
        change p.rank z (μ4.val z) < p.rank z s + 2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · rw [S.hH_priv z huH] at hs; exact absurd hs (Finset.notMem_empty _)
        · rw [S.hH_priv z hwH] at hs; exact absurd hs (Finset.notMem_empty _)
        · rw [S.hH_priv z hvH] at hs; exact absurd hs (Finset.notMem_empty _)
        · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
          have := p.rank_pos z s hs_adj; rw [hm_x]; omega
      · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
        change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μ4 i at hbi
        change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μ4 j at hbj
        have hp1 := p.rank_pos i j hadj; have hp2 := p.rank_pos j i hadj.symm
        rw [hB5] at hiB hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
        rcases hiB with rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · rcases hjB with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact absurd hadj (G.loopless _)
          · omega
          · exact hwy_blk ⟨hadj, by omega, by omega⟩
        · omega
        · rcases hjB with rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · exact hwy_blk ⟨hadj.symm, by omega, by omega⟩
          · omega
          · exact absurd hadj (G.loopless _)
  -- Otherwise `{(u, w), (v, y)}` is `2`-stable!
  set μ1 := doubleSwapMatching u w v y huv huy hvw.symm hwy
  have hm_u : μ1.val u = w := by
    simp only [μ1, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huw.symm])]; simp [swapMatching]
  have hm_w : μ1.val w = u := by
    simp only [μ1, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, huw])]; simp [swapMatching]
  have hm_v : μ1.val v = y := by
    simp only [μ1, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huv.symm hvw)]
    simp [swapMatching]
  have hm_y : μ1.val y = v := by
    simp only [μ1, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huy.symm hwy.symm)]
    simp [swapMatching]
  have hm_x : μ1.val x = x := by
    simp only [μ1, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne hux.symm hwx.symm)]
    exact Equiv.swap_apply_of_ne_of_ne hvx.symm hxy
  have heff_u : effRank p (privRank p D.oears) μ1 u ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_u ▸ huw.symm), hm_u]; exact huw_le2
  have heff_w : effRank p (privRank p D.oears) μ1 w = 3 := by
    rw [effRank_eq_of_ne _ _ _ (hm_w ▸ huw), hm_w]; exact hwu_eq3
  have heff_v : effRank p (privRank p D.oears) μ1 v ≤ 4 := by
    rw [effRank_eq_of_ne _ _ _ (hm_v ▸ hvy.symm), hm_v]
    exact S.rank_H_le_four hvH ((twoCore_partition G y).mpr (Or.inl hyB)) hvy_adj
  have heff_y : effRank p (privRank p D.oears) μ1 y ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_y ▸ hvy), hm_y]; exact hyv_le2
  have heff_x : effRank p (privRank p D.oears) μ1 x ≤ 4 := by
    rw [effRank_eq_of_fix _ _ _ hm_x]; exact hpr_x
  refine stitch_double_branch D huB hwB hvB hyB (S.hH_clique u huH w hwH huw) hvy_adj
    huv huy hvw.symm hwy ?_ ?_
  · intro z hz s hs
    change p.rank z (μ1.val z) < p.rank z s + 2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [S.hH_priv z huH] at hs; exact absurd hs (Finset.notMem_empty _)
    · rw [S.hH_priv z hwH] at hs; exact absurd hs (Finset.notMem_empty _)
    · rw [S.hH_priv z hvH] at hs; exact absurd hs (Finset.notMem_empty _)
    · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
      have := p.rank_pos z s hs_adj; rw [hm_y]; omega
  · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
    change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μ1 i at hbi
    change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μ1 j at hbj
    have hp1 := p.rank_pos i j hadj; have hp2 := p.rank_pos j i hadj.symm
    rw [hB5] at hiB hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
    rcases hiB with rfl | rfl | rfl | rfl | rfl
    · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact absurd hadj (G.loopless _)
      · exact hvw_good ⟨by omega, by omega⟩
      · exact hvx_good ⟨hadj, by omega, by omega⟩
      · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact hvw_good ⟨by omega, by omega⟩
      · exact absurd hadj (G.loopless _)
      · exact hwx_good ⟨hadj, by omega, by omega⟩
      · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact hvx_good ⟨hadj.symm, by omega, by omega⟩
      · exact hwx_good ⟨hadj.symm, by omega, by omega⟩
      · exact absurd hadj (G.loopless _)
      · omega
    · omega
/-- **Branch 3 (`3 ≤ privRank x ∧ 3 ≤ privRank y`)** of `Subcase42Data`. -/
private lemma Subcase42Data.branch3_solve {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D)
    {x y : V} (hxQ : x ∈ S.Q) (hyQ : y ∈ S.Q) (hxy : x ≠ y) (hQ_eq : S.Q = {x, y})
    (hpr_x : 3 ≤ privRank p D.oears x) (hpr_y : 3 ≤ privRank p D.oears y) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  -- Helper: any `q ∈ S.Q` with `3 ≤ privRank q` has two distinct direct neighbors `w1, w2 ∈ S.H`
  -- of ranks `1` and `2`.
  have htwo_dir : ∀ q ∈ S.Q, 3 ≤ privRank p D.oears q →
      ∃ w1 ∈ S.H, ∃ w2 ∈ S.H, w1 ≠ w2 ∧
        G.Adj q w1 ∧ p.rank q w1 = 1 ∧ G.Adj q w2 ∧ p.rank q w2 = 2 := by
    intro q hq hpr
    have hbor : 3 ≤ bestOutRank G p q := le_trans hpr (privRank_le_bestOutRank p D.oears q)
    obtain ⟨w1, hw1_tc, hw1_adj, hw1_rk⟩ :=
      exists_twoCore_nbr_of_rank_lt_bestOutRank p q (r := 1) (by omega) (by omega)
    obtain ⟨w2, hw2_tc, hw2_adj, hw2_rk⟩ :=
      exists_twoCore_nbr_of_rank_lt_bestOutRank p q (r := 2) (by omega) (by omega)
    have hnot_ear : ∀ w ∈ twoCore G, G.Adj q w → p.rank q w ≤ 2 → w ∈ S.H := by
      intro w hwtc hwadj hwrk
      rcases S.twoCore_nbr_of_Q hq hwtc hwadj with h | ⟨e, he, hez, hlast⟩
      · exact h
      · have hpriv : w ∈ privEnds p D.oears q := by
          simp only [privEnds, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, he, Or.inl ⟨hez, hlast.symm⟩⟩
        have := privRank_le_of_mem_privEnds p D.oears hpriv; omega
    exact ⟨w1, hnot_ear w1 hw1_tc hw1_adj (by omega), w2, hnot_ear w2 hw2_tc hw2_adj (by omega),
      fun heq ↦ by rw [heq] at hw1_rk; omega, hw1_adj, hw1_rk, hw2_adj, hw2_rk⟩
  obtain ⟨a1, ha1H, a2, ha2H, ha12, ha1_adj, ha1_rk, ha2_adj, ha2_rk⟩ := htwo_dir x hxQ hpr_x
  obtain ⟨b1, hb1H, b2, hb2H, hb12, hb1_adj, hb1_rk, hb2_adj, hb2_rk⟩ := htwo_dir y hyQ hpr_y
  -- Pick `u ≠ v ∈ S.H` with `G.Adj u x`, `p.rank x u ≤ 2`, `G.Adj v y`, `p.rank y v ≤ 2`.
  have hex_uv : ∃ u ∈ S.H, ∃ v ∈ S.H, u ≠ v ∧
      G.Adj u x ∧ p.rank x u ≤ 2 ∧ G.Adj v y ∧ p.rank y v ≤ 2 := by
    by_cases h11 : a1 ≠ b1
    · exact ⟨a1, ha1H, b1, hb1H, h11, ha1_adj.symm, by omega, hb1_adj.symm, by omega⟩
    · push_neg at h11
      exact ⟨a1, ha1H, b2, hb2H, h11 ▸ hb12, ha1_adj.symm, by omega, hb2_adj.symm, by omega⟩
  obtain ⟨u, huH, v, hvH, huv, hux_adj, hxu_le2, hvy_adj, hyv_le2⟩ := hex_uv
  -- Pick the 3rd vertex `w ∈ S.H \ {u, v}` so `S.H = {u, v, w}`.
  have hex_w : ∃ w ∈ S.H, u ≠ w ∧ v ≠ w ∧ S.H = {u, v, w} := by
    have hcard : (S.H \ {u, v}).card = 1 := by
      have hsub : ({u, v} : Finset V) ⊆ S.H := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, S.hH_card, Finset.card_pair huv]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
    have hw_mem : w ∈ S.H \ {u, v} := hw_eq ▸ Finset.mem_singleton_self w
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
    refine ⟨w, hw_mem.1, Ne.symm hw_mem.2.1, Ne.symm hw_mem.2.2, ?_⟩
    have hsub : ({u, v} : Finset V) ⊆ S.H := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hunion : S.H = (S.H \ {u, v}) ∪ {u, v} := (Finset.sdiff_union_of_subset hsub).symm
    rw [hunion, hw_eq]
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨w, hwH, huw, hvw, hH'⟩ := hex_w
  -- Now try `M = {(u, x), (v, y)}`! Only `(u, v)`, `(u, w)`, or `(v, w)` can `2`-block!
  have huB : u ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ huH
  have hvB : v ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hvH
  have hwB : w ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_left _ hwH
  have hxB : x ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hxQ
  have hyB : y ∈ branchCore G := S.hHQ_union ▸ Finset.mem_union_right _ hyQ
  have hdisj : ∀ s ∈ S.H, ∀ t ∈ S.Q, s ≠ t := fun s hs t ht heq ↦
    Finset.disjoint_left.mp S.hHQ_disj hs (heq ▸ ht)
  have hux := hdisj u huH x hxQ; have huy := hdisj u huH y hyQ
  have hvx := hdisj v hvH x hxQ; have hvy := hdisj v hvH y hyQ
  have hwx := hdisj w hwH x hxQ; have hwy := hdisj w hwH y hyQ
  have hB5 : branchCore G = {u, v, w, x, y} := by
    rw [← S.hHQ_union, hH', hQ_eq]; exact finset_union_3_2 u v w x y
  by_cases huv_good : p.rank u v ≤ 2 ∧ p.rank v u ≤ 2
  · exact S.good_H_pair_wins huH hvH hwH hxQ hyQ huv huw hvw hxy hH' hQ_eq huv_good.1 huv_good.2
  by_cases huw_blk : p.rank u w ≤ 2 ∧ p.rank w u ≤ 3
  · by_cases hwu2 : p.rank w u ≤ 2
    · exact S.good_H_pair_wins huH hwH hvH hxQ hyQ huw huv hvw.symm hxy
        (hH'.trans (finset_triple_swap23 ..)) hQ_eq huw_blk.1 hwu2
    · exact S.branch3_uw_vy huH hvH hwH hxQ hyQ huv huw hvw hxy hH' hQ_eq
        hvy_adj hyv_le2 huw_blk.1 (by omega)
  by_cases hvw_blk : p.rank v w ≤ 2 ∧ p.rank w v ≤ 3
  · by_cases hwv2 : p.rank w v ≤ 2
    · exact S.good_H_pair_wins hvH hwH huH hxQ hyQ hvw huv.symm huw.symm hxy
        (hH'.trans (finset_triple_rot ..)) hQ_eq hvw_blk.1 hwv2
    · exact S.branch3_uw_vy hvH huH hwH hyQ hxQ huv.symm hvw huw hxy.symm
        (hH'.trans (finset_triple_swap12 ..)) (by rw [hQ_eq, Finset.pair_comm])
        hux_adj hxu_le2 hvw_blk.1 (by omega)
  -- Otherwise `{(u, x), (v, y)}` is `2`-stable!
  set μM := doubleSwapMatching u x v y huv huy hvx.symm hxy
  have hm_u : μM.val u = x := by
    simp only [μM, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hux.symm])]; simp [swapMatching]
  have hm_x : μM.val x = u := by
    simp only [μM, doubleSwapMatching]
    rw [unionDisjMatching_left _ _ _ (by simp [swapMatching, hux])]; simp [swapMatching]
  have hm_v : μM.val v = y := by
    simp only [μM, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huv.symm hvx)]
    simp [swapMatching]
  have hm_y : μM.val y = v := by
    simp only [μM, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huy.symm hxy.symm)]
    simp [swapMatching]
  have hm_w : μM.val w = w := by
    simp only [μM, doubleSwapMatching]
    rw [unionDisjMatching_right _ _ _ (Equiv.swap_apply_of_ne_of_ne huw.symm hwx)]
    exact Equiv.swap_apply_of_ne_of_ne hvw.symm hwy
  have heff_u : effRank p (privRank p D.oears) μM u ≤ 4 := by
    rw [effRank_eq_of_ne _ _ _ (hm_u ▸ hux.symm), hm_u]
    exact S.rank_H_le_four huH ((twoCore_partition G x).mpr (Or.inl hxB)) hux_adj
  have heff_v : effRank p (privRank p D.oears) μM v ≤ 4 := by
    rw [effRank_eq_of_ne _ _ _ (hm_v ▸ hvy.symm), hm_v]
    exact S.rank_H_le_four hvH ((twoCore_partition G y).mpr (Or.inl hyB)) hvy_adj
  have heff_w : effRank p (privRank p D.oears) μM w = 5 := by
    rw [effRank_eq_of_fix _ _ _ hm_w]; exact S.privRank_H hwH
  have heff_x : effRank p (privRank p D.oears) μM x ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_x ▸ hux), hm_x]; exact hxu_le2
  have heff_y : effRank p (privRank p D.oears) μM y ≤ 2 := by
    rw [effRank_eq_of_ne _ _ _ (hm_y ▸ hvy), hm_y]; exact hyv_le2
  refine stitch_double_branch D huB hxB hvB hyB hux_adj hvy_adj huv huy hvx.symm hxy ?_ ?_
  · intro z hz s hs
    change p.rank z (μM.val z) < p.rank z s + 2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [S.hH_priv z huH] at hs; exact absurd hs (Finset.notMem_empty _)
    · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
      have := p.rank_pos z s hs_adj; rw [hm_x]; omega
    · rw [S.hH_priv z hvH] at hs; exact absurd hs (Finset.notMem_empty _)
    · have hs_adj := (Finset.mem_filter.mp (privEnds_sub_twoCore_nbrs p D.oears z hs)).2
      have := p.rank_pos z s hs_adj; rw [hm_y]; omega
  · intro i hiB j hjB hadj _ ⟨hbi, hbj⟩
    change p.rank i j + 2 ≤ effRank p (privRank p D.oears) μM i at hbi
    change p.rank j i + 2 ≤ effRank p (privRank p D.oears) μM j at hbj
    have hp1 := p.rank_pos i j hadj; have hp2 := p.rank_pos j i hadj.symm
    rw [hB5] at hiB hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hiB hjB
    rcases hiB with rfl | rfl | rfl | rfl | rfl
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · exact absurd hadj (G.loopless _)
      · exact huv_good ⟨by omega, by omega⟩
      · exact huw_blk ⟨by omega, by omega⟩
      · omega
      · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · exact huv_good ⟨by omega, by omega⟩
      · exact absurd hadj (G.loopless _)
      · exact hvw_blk ⟨by omega, by omega⟩
      · omega
      · omega
    · rcases hjB with rfl | rfl | rfl | rfl | rfl
      · exact huw_blk ⟨by omega, by omega⟩
      · exact hvw_blk ⟨by omega, by omega⟩
      · exact absurd hadj (G.loopless _)
      · omega
      · omega
    · omega
    · omega

/-- Every `Subcase42Data` instance admits a `2`-stable matching. -/
private lemma Subcase42Data.exists_kStable {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : GraphProfile G} {D : OrientedEarDecomp G p} (S : Subcase42Data p D) :
    ∃ μ : Matching V, IsKStable G p.rank 2 μ := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hH_eq⟩ := Finset.card_eq_three.mp S.hH_card
  obtain ⟨x, y, hxy, hQ_eq⟩ := Finset.card_eq_two.mp S.hQ_card
  have haH : a ∈ S.H := by rw [hH_eq]; simp
  have hbH : b ∈ S.H := by rw [hH_eq]; simp
  have hcH : c ∈ S.H := by rw [hH_eq]; simp
  have hxQ : x ∈ S.Q := by rw [hQ_eq]; simp
  have hyQ : y ∈ S.Q := by rw [hQ_eq]; simp
  by_cases hx2 : privRank p D.oears x ≤ 2
  · by_cases hy2 : privRank p D.oears y ≤ 2
    · exact S.branch1_solve haH hbH hcH hxQ hyQ hab hac hbc hxy hH_eq hQ_eq hx2 hy2
    · exact S.branch2_solve haH hbH hcH hyQ hxQ hab hac hbc hxy.symm hH_eq
        (by rw [hQ_eq, Finset.pair_comm]) (by omega) hx2
  · by_cases hy2 : privRank p D.oears y ≤ 2
    · exact S.branch2_solve haH hbH hcH hxQ hyQ hab hac hbc hxy hH_eq hQ_eq (by omega) hy2
    · exact S.branch3_solve hxQ hyQ hxy hQ_eq (by omega) (by omega)

/-- **Theorem 52.3 (`fen(G) ≤ 5 → K(G) ≤ 2`):** Every finite simple graph `G` with feedback edge
number at most `5` admits a `2`-stable matching for every strict preference profile. Together
with `K_5` (`fen(K_5) = 6`, `K(K_5) = 3`), this settles the exact worst-case `max { K(G) :
fen(G) ≤ e }` for all `e ∈ {0, 1, 2, 3, 4, 5, 6}`: `1, 2, 2, 2, 2, 2, 3`. -/
theorem graphBound_two_of_feedbackEdgeLe_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 5) : GraphBound G 2 := by
  classical
  intro p
  obtain ⟨D⟩ := exists_oriented_ear_decomp G p
  rcases feedbackEdgeLe_five_dichotomy p D hfe with hle2 | hne
  · exact exists_kStable_of_two_high_privRank p D hle2
  · obtain ⟨S⟩ := hne
    exact S.exists_kStable

/-- **Threshold Wrapper (`fen(G) ≤ 5 → K(G) ≤ 2`):** -/
theorem graphThreshold_le_two_of_feedbackEdgeLe_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfe : FeedbackEdgeLe G 5) : graphThreshold G ≤ 2 :=
  graphThreshold_le (by omega) (graphBound_two_of_feedbackEdgeLe_five hfe)
end SmallFeedbackEdge

end Roommates
