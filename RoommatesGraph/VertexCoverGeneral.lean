import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.HighDegBipartite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# General vertex-cover stability threshold bounds (Theorem 34)

With **no maximum-degree cap on `G`** (vertices in the vertex cover `S` may have arbitrarily
large degree), we combine a maximal mutual-top-`k` matching `ν_S` inside `S` with a `1`-stable
matching `μ_B` (Gale–Shapley, `Bipartite.lean`) on the bipartite subgraph `G[S', V \ S]` between
`S' = {s ∈ S | ν_S s = s}` and the independent set `I = V \ S`.

For every `s ∈ S'`, every `I`-neighbor strictly preferred by `s` to `μ_B s` must be matched by
`μ_B` to a distinct vertex of `S' \ {s}`, yielding the rank bound
`p.rank s (μ s) ≤ d_{G[S]}(s) + |S'| ≤ d_{G[S]}(s) + |S|`. Consequently,
`K(G) ≤ max(1, ⌈(|S| + Δ(G[S])) / 2⌉)` for every vertex cover `S` of every finite simple graph
`G`.

Pure end statements proved in this file:
* `Roommates.graphBound_of_vertexCover_internal_deg` /
  `Roommates.graphThreshold_le_of_vertexCover_internal_deg`:
  for `k ≥ 1` and any vertex cover `S` with `d_{G[S]}(u) + |S| ≤ 2 * k` for all `u ∈ S`,
  `K(G) ≤ k`.
* `Roommates.graphThreshold_le_of_vertexCover_le`:
  `τ(G) ≤ k ⇒ K(G) ≤ k` for every `k ≥ 1` (i.e., `K(G) ≤ τ(G)` for every graph with at least one
  edge; sharp at `k = 1` via `K_3`).
* `Roommates.graphThreshold_le_of_vertexCover_add_one_maxDeg`:
  for `k ≥ 1`, any vertex cover `S` with `|S| ≤ k + 1` and `Δ(G[S]) ≤ k - 1` gives `K(G) ≤ k`.
* `Roommates.graphThreshold_le_of_vertexCover_matching`:
  for `k ≥ 1`, any near-bipartite graph admitting a vertex cover `S` of size `≤ 2 * k - 1` with
  `Δ(G[S]) ≤ 1` (a matching plus isolated vertices) satisfies `K(G) ≤ k`.
* `Roommates.graphThreshold_completeMultipartite_le_of_cover_parts`:
  for any complete multipartite graph `K_{a_0, …, a_{r-1}}` and any part `i₀` (of completely
  unrestricted size `a i₀`), letting `S_sz = ∑_{l ≠ i₀} a l`, if `2 * S_sz - a j ≤ 2 * k` for
  every `j ≠ i₀`, then `K(K_{a_0, …, a_{r-1}}) ≤ k`.
* `Roommates.graphThreshold_completeTripartite_le_of_two_parts`:
  for all `a, b, c : ℕ` (with `c` completely unrestricted!) and `k ≥ 1`, if `a + 2 * b ≤ 2 * k`
  and `2 * a + b ≤ 2 * k`, then `K(K_{a, b, c}) ≤ k` (in particular `K(K_{2, 2, c}) ≤ 3` and
  `K(K_{2m, 2m, c}) ≤ 3m` for all `c ≥ 1`).
-/

namespace Roommates

section VertexCoverGeneral

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G`, preserving the strict preference
order on `B`-neighbors. -/
private def restrictProfileVCG {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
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
private lemma restrictProfileVCG_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileVCG hBG p).rank i a < (restrictProfileVCG hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

/-- If `ν` is `1`-stable on `B ≤ G` under `restrictProfileVCG hBG p`, then for every `B`-edge
`(x, y)` with `p.rank x y < p.rank x (ν.val x)`, `y` is matched in `ν` (`ν.val y ≠ y`) and
`p.rank y (ν.val y) ≤ p.rank y x`. -/
private lemma oneStable_partner_of_prefers {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G)
    {ν : Matching α} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileVCG hBG p).rank 1 ν)
    {x y : α} (hBxy : B.Adj x y) (hpref : p.rank x y < p.rank x (ν.val x)) :
    ν.val y ≠ y ∧ p.rank y (ν.val y) ≤ p.rank y x := by
  have hne : ν.val x ≠ y := fun h ↦ by rw [h] at hpref; omega
  have h1x : (restrictProfileVCG hBG p).rank x y + 1 ≤
      (restrictProfileVCG hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileVCG hBG p).rank_self]
      have := (restrictProfileVCG hBG p).rank_le x y hBxy; omega
    · have hlt := restrictProfileVCG_rank_lt hBG p hBxy ((hν_acc x).resolve_left hfx) hpref
      omega
  have hny : ν.val y ≠ y := by
    intro hfy
    apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
    rw [hfy, (restrictProfileVCG hBG p).rank_self]
    have := (restrictProfileVCG hBG p).rank_le y x hBxy.symm; omega
  refine ⟨hny, ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hν_stab.2 x y ⟨hBxy, hne, h1x, ?_⟩
  have hlt := restrictProfileVCG_rank_lt hBG p hBxy.symm ((hν_acc y).resolve_left hny) hgt
  omega

/-- For any acceptable matching `μ` and any vertex `s`, `p.rank s (μ.val s)` is at most
`1 + |{x ∈ N_G(s) | p.rank s x < p.rank s (μ.val s)}|`. -/
private lemma rank_le_card_better_add_one [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) (s : α) :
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

/-- Existence of a maximal mutual-top-`k` matching supported inside a vertex set `S`. -/
private lemma exists_max_good_in [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (S : Finset α) :
    ∃ ν : Matching α,
      IsAcceptable G ν ∧
      (∀ x, ν.val x ≠ x → x ∈ S) ∧
      (∀ x, ν.val x ≠ x → p.rank x (ν.val x) ≤ k) ∧
      (∀ u ∈ S, ∀ v ∈ S, ν.val u = u → ν.val v = v → G.Adj u v →
        ¬ (p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  classical
  let isGoodIn (ν : Matching α) : Prop :=
    IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ S) ∧ (∀ x, ν.val x ≠ x → p.rank x (ν.val x) ≤ k)
  let goods : Finset (Matching α) := Finset.univ.filter isGoodIn
  have hne : goods.Nonempty := ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨ν, hν_mem, hν_max⟩ :=
    Finset.exists_max_image goods (fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card) hne
  obtain ⟨hacc, hsup, hgood⟩ := (Finset.mem_filter.mp hν_mem).2
  refine ⟨ν, hacc, hsup, hgood, fun u hu v hv hfu hfv huv ⟨hruv, hrvu⟩ ↦ ?_⟩
  let e : Matching α := ⟨Equiv.swap u v, fun x ↦ Equiv.swap_apply_self u v x⟩
  have hdisj : ∀ x, e.val x ≠ x → ν.val x = x := by
    intro x hx
    by_cases hxu : x = u
    · exact hxu ▸ hfu
    · by_cases hxv : x = v
      · exact hxv ▸ hfv
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
  have he_acc : IsAcceptable G e := by
    intro x
    by_cases hxu : x = u
    · subst hxu; right; simp [e, huv]
    · by_cases hxv : x = v
      · subst hxv; right; simp [e, huv.symm]
      · left; exact Equiv.swap_apply_of_ne_of_ne hxu hxv
  let ν' := unionDisjoint ν e hdisj
  have hgood' : isGoodIn ν' := by
    refine ⟨isAcceptable_unionDisjoint hdisj hacc he_acc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hfx : ν.val x = x
      · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hx
        by_cases hxu : x = u
        · exact hxu ▸ hu
        · by_cases hxv : x = v
          · exact hxv ▸ hv
          · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
      · exact hsup x hfx
    · by_cases hfx : ν.val x = x
      · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hx ⊢
        by_cases hxu : x = u
        · subst hxu; simp [e, hruv]
        · by_cases hxv : x = v
          · subst hxv; simp [e, hrvu]
          · exact absurd (Equiv.swap_apply_of_ne_of_ne hxu hxv) hx
      · rw [unionDisjoint_apply_of_moved hdisj hfx]; exact hgood x hfx
  have hsub : (Finset.univ.filter fun x ↦ ν.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ ν'.val x ≠ x) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hfu]⟩
      rw [unionDisjoint_apply_of_fixed hdisj hfu]; simp [e]; exact (G.ne_of_adj huv).symm
    · intro x hx
      have hmx : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [unionDisjoint_apply_of_moved hdisj hmx]; exact hmx⟩
  exact not_lt.mpr (hν_max ν' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood'⟩))
    (Finset.card_lt_card hsub)

/-- **Theorem 34 (master vertex-cover bound, `GraphBound` form).** With **no maximum-degree cap
on `G`**, if `k ≥ 1`, `S` is a vertex cover (`V \ S` independent), and every `u ∈ S` satisfies
`d_{G[S]}(u) + |S| ≤ 2 * k`, then `GraphBound G k`. -/
theorem graphBound_of_vertexCover_internal_deg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_deg : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card + S.card ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨νS, hνS_acc, hνS_sup, hνS_good, hνS_max⟩ := exists_max_good_in p k S
  set S' : Finset α := S.filter fun x ↦ νS.val x = x
  have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
  -- Bipartite subgraph between `S'` and `I = Sᶜ`.
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ S' ∧ v ∉ S) ∨ (v ∈ S' ∧ u ∉ S))
      symm := fun u v ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBcol : ∀ u v, B.Adj u v → decide (u ∈ S') ≠ decide (v ∈ S') := by
    intro u v ⟨_, hc⟩
    rcases hc with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ S' := fun h ↦ hv (hS'_sub h)
      simp [hu, hv']
    · have hu' : u ∉ S' := fun h ↦ hu (hS'_sub h)
      simp [hu', hv]
  obtain ⟨μB, hμB_acc, hμB_stab⟩ :=
    graphBound_one_of_bipartite (G := B) (fun x ↦ decide (x ∈ S')) hBcol (restrictProfileVCG hBG p)
  have hdisj : ∀ x, μB.val x ≠ x → νS.val x = x := by
    intro x hx
    have hBx : B.Adj x (μB.val x) := (hμB_acc x).resolve_left hx
    rcases hBx.2 with ⟨hxS', _⟩ | ⟨_, hxI⟩
    · exact (Finset.mem_filter.mp hxS').2
    · by_contra hmv; exact hxI (hνS_sup x hmv)
  have hμB_accG : IsAcceptable G μB := fun x ↦
    (hμB_acc x).imp id (fun h ↦ hBG h)
  let μ := unionDisjoint νS μB hdisj
  have hμ_acc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hνS_acc hμB_accG
  -- For every `s ∈ S'`, bound `p.rank s (μ.val s) ≤ d_{G[S]}(s) + |S'| ≤ 2 * k`.
  have hrank_S' : ∀ s ∈ S', p.rank s (μ.val s) ≤ 2 * k := by
    intro s hsS'
    have hsS : s ∈ S := hS'_sub hsS'
    have hfs : νS.val s = s := (Finset.mem_filter.mp hsS').2
    have hμs : μ.val s = μB.val s := unionDisjoint_apply_of_fixed hdisj hfs
    let Better := (G.neighborFinset s).filter fun x ↦ p.rank s x < p.rank s (μ.val s)
    have hr_le : p.rank s (μ.val s) ≤ Better.card + 1 := rank_le_card_better_add_one p hμ_acc s
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := Better) (p := fun x ↦ x ∈ S)
    have hBS_le : (Better.filter fun x ↦ x ∈ S).card ≤
        ((G.neighborFinset s).filter fun v ↦ v ∈ S).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      have ⟨hxB, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxB).1, hxS⟩
    have hBI_le : (Better.filter fun x ↦ x ∉ S).card ≤ S'.card - 1 := by
      have hcard_er : (S'.erase s).card = S'.card - 1 := Finset.card_erase_of_mem hsS'
      rw [← hcard_er]
      refine Finset.card_le_card_of_injOn μB.val (fun w hw ↦ ?_)
        (fun a _ b _ h ↦ μB.val.injective h)
      have ⟨hwB, hwI⟩ := Finset.mem_filter.mp hw
      have ⟨hwN, hw_pref⟩ := Finset.mem_filter.mp hwB
      rw [hμs] at hw_pref
      have hsw : G.Adj s w := (SimpleGraph.mem_neighborFinset G s w).mp hwN
      have hBsw : B.Adj s w := ⟨hsw, Or.inl ⟨hsS', hwI⟩⟩
      have ⟨hmw, _⟩ := oneStable_partner_of_prefers hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBsw hw_pref
      have hBwm : B.Adj w (μB.val w) := (hμB_acc w).resolve_left hmw
      have hmw_S' : μB.val w ∈ S' := by
        rcases hBwm.2 with ⟨hwS', _⟩ | ⟨hmwS', _⟩
        · exact absurd (hS'_sub hwS') hwI
        · exact hmwS'
      have hmw_ne : μB.val w ≠ s := by
        intro hEq
        have : μB.val s = w := by rw [← hEq, μB.2 w]
        rw [this] at hw_pref; omega
      exact Finset.mem_erase.mpr ⟨hmw_ne, hmw_S'⟩
    have hS'_pos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨s, hsS'⟩
    have hS'_le : S'.card ≤ S.card := Finset.card_le_card hS'_sub
    have hS_bound := hS_deg s hsS
    omega
  refine ⟨μ, hμ_acc, fun i j ⟨hadj, hne, hi, hj⟩ ↦ ?_⟩
  have hfi : νS.val i = i := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hi
    have := hνS_good i h; have := p.rank_pos i j hadj; omega
  have hfj : νS.val j = j := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hj
    have := hνS_good j h; have := p.rank_pos j i hadj.symm; omega
  have hμi : μ.val i = μB.val i := unionDisjoint_apply_of_fixed hdisj hfi
  have hμj : μ.val j = μB.val j := unionDisjoint_apply_of_fixed hdisj hfj
  rw [hμi] at hne hi
  rw [hμj] at hj
  by_cases hiS : i ∈ S
  · have hiS' : i ∈ S' := Finset.mem_filter.mpr ⟨hiS, hfi⟩
    by_cases hjS : j ∈ S
    · have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨hjS, hfj⟩
      have hri := hrank_S' i hiS'
      have hrj := hrank_S' j hjS'
      rw [hμi] at hri; rw [hμj] at hrj
      exact hνS_max i hiS j hjS hfi hfj hadj ⟨by omega, by omega⟩
    · have hBij : B.Adj i j := ⟨hadj, Or.inl ⟨hiS', hjS⟩⟩
      have ⟨_, hle⟩ := oneStable_partner_of_prefers hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBij (by omega)
      omega
  · by_cases hjS : j ∈ S
    · have hjS' : j ∈ S' := Finset.mem_filter.mpr ⟨hjS, hfj⟩
      have hBji : B.Adj j i := ⟨hadj.symm, Or.inl ⟨hjS', hiS⟩⟩
      have ⟨_, hle⟩ := oneStable_partner_of_prefers hBG p hμB_acc ⟨hμB_acc, hμB_stab⟩ hBji (by omega)
      omega
    · exact hI_indep i hiS j hjS hadj

/-- **Theorem 34 (master vertex-cover threshold bound).** For `k ≥ 1` and any vertex cover `S`
of `G` (`V \ S` independent), if `d_{G[S]}(u) + |S| ≤ 2 * k` for every `u ∈ S` (with **no**
degree cap on `G`), then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_vertexCover_internal_deg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_deg : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card + S.card ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_vertexCover_internal_deg hk S hI_indep hS_deg)

/-- **Theorem 34a (`K(G) ≤ τ(G)`).** Every graph admitting a vertex cover `S` of size at most
`k ≥ 1` (with arbitrary maximum degree `Δ(G)`) satisfies `graphThreshold G ≤ k`. Sharp at
`k = 1` (`K_3` has `τ = 2, K = 2`). -/
theorem graphThreshold_le_of_vertexCover_le [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hS_card : S.card ≤ k) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_vertexCover_internal_deg hk S hI_indep fun u hu ↦ ?_
  have hsub : (G.neighborFinset u).filter (fun v ↦ v ∈ S) ⊆ S.erase u := by
    intro v hv
    have ⟨hvN, hvS⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u v).mp hvN)).symm, hvS⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at this
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  omega

/-- **Theorem 34b (`|S| ≤ k + 1` with `Δ(G[S]) ≤ k - 1`).** For `k ≥ 1`, if `S` is a vertex cover
of size at most `k + 1` and no vertex of `S` has more than `k - 1` neighbors inside `S` (no
degree cap on `G`), then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_vertexCover_add_one_maxDeg [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card ≤ k + 1)
    (hS_int : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card ≤ k - 1) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_vertexCover_internal_deg hk S hI_indep fun u hu ↦ ?_
  have := hS_int u hu; omega

/-- **Theorem 34c (near-bipartite vertex cover with `Δ(G[S]) ≤ 1`).** For `k ≥ 1`, if `S` is a
vertex cover of size at most `2 * k - 1` such that `G[S]` has maximum degree at most `1` (a
matching plus isolated vertices, with no degree cap on `G`), then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_vertexCover_matching [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI_indep : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hS_card : S.card ≤ 2 * k - 1)
    (hS_m : ∀ u ∈ S, ((G.neighborFinset u).filter fun v ↦ v ∈ S).card ≤ 1) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_vertexCover_internal_deg hk S hI_indep fun u hu ↦ ?_
  have := hS_m u hu; omega

/-- **Theorem 34d (complete multipartite bound with one unrestricted part).** In `K_{a_0, …, a_{r-1}}`,
for any fixed part `i₀ : Fin r` (of completely unrestricted size `a i₀`), letting
`S_sz = ∑ l ∈ Finset.univ.erase i₀, a l`, if `2 * S_sz - a j ≤ 2 * k` for every `j ≠ i₀` (`k ≥ 1`),
then `graphThreshold (completeMultipartite a) ≤ k`. -/
theorem graphThreshold_completeMultipartite_le_of_cover_parts {r : ℕ} (a : Fin r → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (i₀ : Fin r)
    (hparts : ∀ j : Fin r, j ≠ i₀ →
      2 * (∑ l ∈ Finset.univ.erase i₀, a l) - a j ≤ 2 * k) :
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
  refine graphThreshold_le_of_vertexCover_internal_deg hk S ?_ ?_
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

/-- **Theorem 34e (complete tripartite bound independent of `c`).** For all `a, b, c : ℕ`
(with `c` completely unrestricted!) and `k ≥ 1`, if `a + 2 * b ≤ 2 * k` and `2 * a + b ≤ 2 * k`,
then `K(K_{a, b, c}) ≤ k`. In particular, `K(K_{2, 2, c}) ≤ 3` and `K(K_{2m, 2m, c}) ≤ 3 * m`
for every `c ≥ 1` (sharp at `k = 1` via `K_{1, 1, 1} = K_3`, where `a + 2 * b = 3`). -/
theorem graphThreshold_completeTripartite_le_of_two_parts {a b c k : ℕ} (hk : 1 ≤ k)
    (hab : a + 2 * b ≤ 2 * k) (hba : 2 * a + b ≤ 2 * k) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ k := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  have her : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hsum : ∑ l ∈ (Finset.univ : Finset (Fin 3)).erase 2, parts l = a + b := by
    rw [her]; simp [parts]
  refine graphThreshold_completeMultipartite_le_of_cover_parts parts hk 2 fun j hj ↦ ?_
  rw [hsum]
  have hj_lt : j.val < 3 := j.isLt
  have hj2 : j.val ≠ 2 := fun h ↦ hj (Fin.ext h)
  have hj01 : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj01 with h0 | h1
  · have : parts j = a := by simp [parts, h0]
    rw [this]; omega
  · have : parts j = b := by simp [parts, h1]
    rw [this]; omega

end VertexCoverGeneral

end Roommates
