import RoommatesGraph.MaxDegBound
import RoommatesGraph.Multipartite

/-!
# Bipartite high-degree subgraphs and asymmetric complete multipartite bounds

Let `k ≥ 1` and let `G = (V, E)` be a finite simple graph with high-degree vertex set
`H = {v : 2 * k ≤ G.degree v}`.

We prove:

* `Roommates.graphBound_of_highDeg_bipartite_asym` /
  `Roommates.graphThreshold_le_of_highDeg_bipartite_asym`:
  if `G[H]` is bipartite (`H = A ⊔ B` with `A` and `B` independent sets in `G`) and every vertex
  of `B` satisfies `G.degree v ≤ 2 * k` (with **no** degree cap on `A`), then `K(G) ≤ k`.
* `Roommates.graphBound_of_maxDeg_bipartite` /
  `Roommates.graphThreshold_le_of_maxDeg_bipartite`:
  in particular, if `Δ(G) ≤ 2 * k` and the maximum-degree subgraph `G[{v : G.degree v = 2 * k}]`
  is bipartite, then `K(G) ≤ k`. Equivalently, every graph with `Δ(G) ≤ 2 * k` and `K(G) = k + 1`
  must contain an odd cycle consisting entirely of degree-`2 * k` vertices.
* `Roommates.graphBound_completeMultipartite_of_two_large_parts` /
  `Roommates.graphThreshold_completeMultipartite_le_of_two_large_parts`:
  for every complete `r`-partite graph `K_{a_0, …, a_{r-1}}` (`N = ∑ j, a j`) and `k ≥ 1`, if at
  most two parts `i₀, i₁` have degree `N - a i ≥ 2 * k` and part `i₁` has degree `N - a i₁ ≤ 2 * k`
  (while part `i₀` has unrestricted degree), then `K(K_{a_0, …, a_{r-1}}) ≤ k`.
* `Roommates.graphThreshold_completeTripartite_le_of_sum_le`:
  for every complete tripartite graph `K_{a, b, c}` and `k ≥ 1` with `a + c ≤ 2 * k` and
  `a + b < 2 * k`, `K(K_{a, b, c}) ≤ k`. In particular `K(K_{t - d, t, t + d}) ≤ t` for all
  `1 ≤ d ≤ t` (covering `K_{2,3,4}` and `K_{1,3,5}` at `t = 3`, strictly sharpening Theorem 11
  and sharp against `K(K_{3,3,3}) = 4`).
-/

namespace Roommates

section HighDegBipartite

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G` while preserving the strict
preference order on `B`-neighbours. -/
private def restrictProfileHB {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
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
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        omega
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hBG h₁) (hBG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by
    rw [if_neg (B.loopless i)]

open Classical in
private theorem restrictProfileHB_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileHB hBG p).rank i a < (restrictProfileHB hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    omega
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

/-- **Asymmetric bipartite high-degree bound**: if `G` has a 2-coloring `col : α → Bool` of the
high-degree set `{v : 2 * k ≤ G.degree v}` such that every high-degree vertex with `col v = false`
has degree at most `2 * k` (while high-degree vertices with `col v = true` have unrestricted
degree), then every preference profile on `G` admits a `k`-stable matching. -/
theorem graphBound_of_highDeg_bipartite_asym {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v)
    (hcap : ∀ v, 2 * k ≤ G.degree v → col v = false → G.degree v ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  let isA : α → Prop := fun v ↦ 2 * k ≤ G.degree v ∧ col v = true
  let isB : α → Prop := fun v ↦ 2 * k ≤ G.degree v ∧ col v = false
  let isL : α → Prop := fun v ↦ G.degree v < 2 * k
  -- Stage 1 bipartite graph B₁ on U: A–B edges and A–L edges with rank_L(A) ≤ k.
  let B₁ : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        ((isA u ∧ isB v) ∨ (isB u ∧ isA v) ∨
         (isA u ∧ isL v ∧ p.rank v u ≤ k) ∨ (isL u ∧ isA v ∧ p.rank u v ≤ k))
      symm := by
        intro u v ⟨hadj, hu, hv, hcase⟩
        refine ⟨hadj.symm, hv, hu, ?_⟩
        rcases hcase with h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inl ⟨h.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hB₁G : B₁ ≤ G := fun _ _ h ↦ h.1
  let c₁ : α → Bool := fun v ↦ decide (isA v)
  have hc₁ : ∀ u v, B₁.Adj u v → c₁ u ≠ c₁ v := by
    intro u v ⟨_, _, _, hcase⟩
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isA v := fun h ↦ Bool.noConfusion (hv.2.symm.trans h.2)
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Bool.noConfusion (hu.2.symm.trans h.2)
      simp [c₁, hnu, hv]
    · have hnv : ¬ isA v := fun h ↦ Nat.not_le_of_gt hv h.1
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Nat.not_le_of_gt hu h.1
      simp [c₁, hnu, hv]
  let p₁ := restrictProfileHB hB₁G p
  obtain ⟨ν₁, hν₁_acc, hν₁_stab⟩ := graphBound_one_of_bipartite c₁ hc₁ p₁
  have hdisj₁ : ∀ x, ν₁.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν₁_acc x).resolve_left hx).2.1
  have hν₁_Gacc : IsAcceptable G ν₁ := fun x ↦ (hν₁_acc x).imp id (fun h ↦ hB₁G h)
  -- Stage 2 bipartite graph B₂ on U \ moved(ν₁): B–L edges with rank_L(B) ≤ k.
  let B₂ : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        ν₁.val u = u ∧ ν₁.val v = v ∧
        ((isB u ∧ isL v ∧ p.rank v u ≤ k) ∨ (isL u ∧ isB v ∧ p.rank u v ≤ k))
      symm := by
        intro u v ⟨hadj, hmu, hmv, hnu, hnv, hcase⟩
        refine ⟨hadj.symm, hmv, hmu, hnv, hnu, ?_⟩
        rcases hcase with h | h
        · exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
        · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hB₂G : B₂ ≤ G := fun _ _ h ↦ h.1
  let c₂ : α → Bool := fun v ↦ decide (isB v)
  have hc₂ : ∀ u v, B₂.Adj u v → c₂ u ≠ c₂ v := by
    intro u v ⟨_, _, _, _, _, hcase⟩
    rcases hcase with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isB v := fun h ↦ Nat.not_le_of_gt hv h.1
      simp [c₂, hu, hnv]
    · have hnu : ¬ isB u := fun h ↦ Nat.not_le_of_gt hu h.1
      simp [c₂, hnu, hv]
  let p₂ := restrictProfileHB hB₂G p
  obtain ⟨ν₂, hν₂_acc, hν₂_stab⟩ := graphBound_one_of_bipartite c₂ hc₂ p₂
  let μ₁ := unionDisjoint μ₀ ν₁ hdisj₁
  have hμ₁_acc : IsAcceptable G μ₁ := isAcceptable_unionDisjoint hdisj₁ hmax.1 hν₁_Gacc
  have hdisj₂ : ∀ x, ν₂.val x ≠ x → μ₁.val x = x := by
    intro x hx
    have hB₂x := (hν₂_acc x).resolve_left hx
    have hμ₀x : μ₀.val x = x := hB₂x.2.1
    have hν₁x : ν₁.val x = x := hB₂x.2.2.2.1
    rw [unionDisjoint_apply_of_fixed hdisj₁ hμ₀x, hν₁x]
  have hν₂_Gacc : IsAcceptable G ν₂ := fun x ↦ (hν₂_acc x).imp id (fun h ↦ hB₂G h)
  let μ := unionDisjoint μ₁ ν₂ hdisj₂
  -- Helper lemmas describing μ(x) cleanly in each stage.
  have hμ_of_μ₀ : ∀ x, μ₀.val x ≠ x → μ.val x = μ₀.val x := by
    intro x hx
    have h1 : μ₁.val x = μ₀.val x := unionDisjoint_apply_of_moved hdisj₁ hx
    have h2 : μ₁.val x ≠ x := by rw [h1]; exact hx
    rw [unionDisjoint_apply_of_moved hdisj₂ h2, h1]
  have hμ_of_ν₁ : ∀ x, μ₀.val x = x → ν₁.val x ≠ x → μ.val x = ν₁.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = ν₁.val x := unionDisjoint_apply_of_fixed hdisj₁ h0
    have hne : μ₁.val x ≠ x := by rw [hμ₁x]; exact h1
    rw [unionDisjoint_apply_of_moved hdisj₂ hne, hμ₁x]
  have hμ_of_ν₂ : ∀ x, μ₀.val x = x → ν₁.val x = x → μ.val x = ν₂.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = x := by rw [unionDisjoint_apply_of_fixed hdisj₁ h0, h1]
    exact unionDisjoint_apply_of_fixed hdisj₂ hμ₁x
  -- No A-vertex is moved by ν₂.
  have hν₂_fix_A : ∀ x, isA x → ν₂.val x = x := by
    intro x hxA
    by_contra hxne
    have hcase := ((hν₂_acc x).resolve_left hxne).2.2.2.2.2
    rcases hcase with ⟨hxB, _, _⟩ | ⟨hxL, _, _⟩
    · exact Bool.noConfusion (hxA.2.symm.trans hxB.2)
    · exact Nat.not_le_of_gt hxL hxA.1
  have hμ_eq_ν₁_of_A : ∀ x, isA x → μ₀.val x = x → μ.val x = ν₁.val x := by
    intro x hxA h0
    by_cases h1 : ν₁.val x = x
    · rw [hμ_of_ν₂ x h0 h1, hν₂_fix_A x hxA, h1]
    · exact hμ_of_ν₁ x h0 h1
  -- Every L-vertex in U that is matched in μ has rank ≤ k (permanently shielded).
  have hL_shield : ∀ x, isL x → μ₀.val x = x → μ.val x ≠ x → p.rank x (μ.val x) ≤ k := by
    intro x hxL h0 hμx
    by_cases h1 : ν₁.val x = x
    · rw [hμ_of_ν₂ x h0 h1] at hμx ⊢
      have hcase := ((hν₂_acc x).resolve_left hμx).2.2.2.2.2
      rcases hcase with ⟨hxB, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL hxB.1)
      · exact hrk
    · rw [hμ_of_ν₁ x h0 h1]
      have hcase := ((hν₁_acc x).resolve_left h1).2.2.2
      rcases hcase with ⟨hxA, _⟩ | ⟨hxB, _⟩ | ⟨hxA, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL hxA.1)
      · exact False.elim (Nat.not_le_of_gt hxL hxB.1)
      · exact False.elim (Nat.not_le_of_gt hxL hxA.1)
      · exact hrk
  -- Any L-vertex participating in a k-blocking pair of μ must be unmatched and rank the other ≤ k.
  have hL_unmatched_and_top : ∀ x y, isL x → μ₀.val x = x → G.Adj x y →
      p.rank x y + k ≤ p.rank x (μ.val x) →
      μ.val x = x ∧ ν₁.val x = x ∧ ν₂.val x = x ∧ p.rank x y ≤ k := by
    intro x y hxL h0 hadj hgain
    have hμx : μ.val x = x := by
      by_contra hne
      have hrk := hL_shield x hxL h0 hne
      have hpos := p.rank_pos x y hadj
      omega
    have hν₁x : ν₁.val x = x := by
      by_contra h1
      have hμeq := hμ_of_ν₁ x h0 h1
      exact h1 (hμeq.symm.trans hμx)
    have hν₂x : ν₂.val x = x := by
      rw [← hμ_of_ν₂ x h0 hν₁x]; exact hμx
    have hrk : p.rank x y ≤ k := by
      rw [hμx, p.rank_self] at hgain
      change G.degree x < 2 * k at hxL
      omega
    exact ⟨hμx, hν₁x, hν₂x, hrk⟩
  -- Lift a B₁-edge strictly improved in p to a 1-blocker of ν₁ on B₁.
  have hno_blk_B₁ : ∀ a b, B₁.Adj a b → ν₁.val a ≠ b →
      p.rank a b < p.rank a (ν₁.val a) →
      (ν₁.val b = b ∨ p.rank b a < p.rank b (ν₁.val b)) → False := by
    intro a b hBab hne ha_lt hb_cond
    apply hν₁_stab a b
    refine ⟨hBab, hne, ?_, ?_⟩
    · by_cases hνa : ν₁.val a = a
      · rw [hνa]; have := p₁.rank_lt_self hBab; omega
      · have hBa : B₁.Adj a (ν₁.val a) := (hν₁_acc a).resolve_left hνa
        have hlt : p₁.rank a b < p₁.rank a (ν₁.val a) :=
          restrictProfileHB_rank_lt hB₁G p hBab hBa ha_lt
        omega
    · rcases hb_cond with hνb | hb_lt
      · rw [hνb]; have := p₁.rank_lt_self hBab.symm; omega
      · by_cases hνb : ν₁.val b = b
        · rw [hνb]; have := p₁.rank_lt_self hBab.symm; omega
        · have hBb : B₁.Adj b (ν₁.val b) := (hν₁_acc b).resolve_left hνb
          have hlt : p₁.rank b a < p₁.rank b (ν₁.val b) :=
            restrictProfileHB_rank_lt hB₁G p hBab.symm hBb hb_lt
          omega
  -- Lift a B₂-edge strictly improved in p to a 1-blocker of ν₂ on B₂.
  have hno_blk_B₂ : ∀ a b, B₂.Adj a b → ν₂.val a ≠ b →
      p.rank a b < p.rank a (ν₂.val a) →
      (ν₂.val b = b ∨ p.rank b a < p.rank b (ν₂.val b)) → False := by
    intro a b hBab hne ha_lt hb_cond
    apply hν₂_stab a b
    refine ⟨hBab, hne, ?_, ?_⟩
    · by_cases hνa : ν₂.val a = a
      · rw [hνa]; have := p₂.rank_lt_self hBab; omega
      · have hBa : B₂.Adj a (ν₂.val a) := (hν₂_acc a).resolve_left hνa
        have hlt : p₂.rank a b < p₂.rank a (ν₂.val a) :=
          restrictProfileHB_rank_lt hB₂G p hBab hBa ha_lt
        omega
    · rcases hb_cond with hνb | hb_lt
      · rw [hνb]; have := p₂.rank_lt_self hBab.symm; omega
      · by_cases hνb : ν₂.val b = b
        · rw [hνb]; have := p₂.rank_lt_self hBab.symm; omega
        · have hBb : B₂.Adj b (ν₂.val b) := (hν₂_acc b).resolve_left hνb
          have hlt : p₂.rank b a < p₂.rank b (ν₂.val b) :=
            restrictProfileHB_rank_lt hB₂G p hBab.symm hBb hb_lt
          omega
  -- Case contradictions for (A, B), (A, L), (B, L).
  have hno_AB : ∀ a b, isA a → isB b → G.Adj a b → μ₀.val a = a → μ₀.val b = b →
      μ.val a ≠ b → p.rank a b + k ≤ p.rank a (μ.val a) →
      p.rank b a + k ≤ p.rank b (μ.val b) → False := by
    intro a b haA hbB hadj h0a h0b hne ha_gain hb_gain
    have hBab : B₁.Adj a b := ⟨hadj, h0a, h0b, Or.inl ⟨haA, hbB⟩⟩
    have hμa : μ.val a = ν₁.val a := hμ_eq_ν₁_of_A a haA h0a
    rw [hμa] at hne ha_gain
    have ha_lt : p.rank a b < p.rank a (ν₁.val a) := by omega
    by_cases h1b : ν₁.val b = b
    · exact hno_blk_B₁ a b hBab hne ha_lt (Or.inl h1b)
    · have hμb : μ.val b = ν₁.val b := hμ_of_ν₁ b h0b h1b
      rw [hμb] at hb_gain
      exact hno_blk_B₁ a b hBab hne ha_lt (Or.inr (by omega))
  have hno_AL : ∀ a c, isA a → isL c → G.Adj a c → μ₀.val a = a → μ₀.val c = c →
      μ.val a ≠ c → p.rank a c + k ≤ p.rank a (μ.val a) →
      p.rank c a + k ≤ p.rank c (μ.val c) → False := by
    intro a c haA hcL hadj h0a h0c hne ha_gain hc_gain
    obtain ⟨_, h1c, _, hrca⟩ := hL_unmatched_and_top c a hcL h0c hadj.symm hc_gain
    have hBac : B₁.Adj a c := ⟨hadj, h0a, h0c, Or.inr (Or.inr (Or.inl ⟨haA, hcL, hrca⟩))⟩
    have hμa : μ.val a = ν₁.val a := hμ_eq_ν₁_of_A a haA h0a
    rw [hμa] at hne ha_gain
    exact hno_blk_B₁ a c hBac hne (by omega) (Or.inl h1c)
  have hno_BL : ∀ b c, isB b → isL c → G.Adj b c → μ₀.val b = b → μ₀.val c = c →
      μ.val b ≠ c → p.rank b c + k ≤ p.rank b (μ.val b) →
      p.rank c b + k ≤ p.rank c (μ.val c) → False := by
    intro b c hbB hcL hadj h0b h0c hne hb_gain hc_gain
    obtain ⟨_, h1c, h2c, hrcb⟩ := hL_unmatched_and_top c b hcL h0c hadj.symm hc_gain
    by_cases h1b : ν₁.val b = b
    · have hBbc : B₂.Adj b c := ⟨hadj, h0b, h0c, h1b, h1c, Or.inl ⟨hbB, hcL, hrcb⟩⟩
      have hμb : μ.val b = ν₂.val b := hμ_of_ν₂ b h0b h1b
      rw [hμb] at hne hb_gain
      exact hno_blk_B₂ b c hBbc hne (by omega) (Or.inl h2c)
    · have hμb : μ.val b = ν₁.val b := hμ_of_ν₁ b h0b h1b
      have hGadj_b : G.Adj b (ν₁.val b) := hB₁G ((hν₁_acc b).resolve_left h1b)
      have hrk_μb : p.rank b (ν₁.val b) ≤ G.degree b := p.rank_le b (ν₁.val b) hGadj_b
      have hdeg_b : G.degree b ≤ 2 * k := hcap b hbB.1 hbB.2
      have hnot_good : ¬(p.rank b c ≤ k ∧ p.rank c b ≤ k) := hmax.2.2 b c h0b h0c hadj
      have hrbc_gt : k < p.rank b c := by
        by_contra hle; exact hnot_good ⟨Nat.le_of_not_lt hle, hrcb⟩
      rw [hμb] at hb_gain
      omega
  -- Final assembly: μ is acceptable and k-stable.
  refine ⟨μ, isAcceptable_unionDisjoint hdisj₂ hμ₁_acc hν₂_Gacc, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, hne_m, hi_gain, hj_gain⟩ := hb
  have h0i : μ₀.val i = i := by
    by_contra h
    rw [hμ_of_μ₀ i h] at hi_gain
    have := hmax.2.1 i h; have := p.rank_pos i j hadj; omega
  have h0j : μ₀.val j = j := by
    by_contra h
    rw [hμ_of_μ₀ j h] at hj_gain
    have := hmax.2.1 j h; have := p.rank_pos j i hadj.symm; omega
  have hne_ji : μ.val j ≠ i := fun h ↦ hne_m (by rw [← h, μ.prop j])
  by_cases hiH : 2 * k ≤ G.degree i
  · by_cases hjH : 2 * k ≤ G.degree j
    · have hcol_ne := hbip i j hadj hiH hjH
      cases hci : col i <;> cases hcj : col j
      · exact hcol_ne (by rw [hci, hcj])
      · exact hno_AB j i ⟨hjH, hcj⟩ ⟨hiH, hci⟩ hadj.symm h0j h0i hne_ji hj_gain hi_gain
      · exact hno_AB i j ⟨hiH, hci⟩ ⟨hjH, hcj⟩ hadj h0i h0j hne_m hi_gain hj_gain
      · exact hcol_ne (by rw [hci, hcj])
    · have hjL : isL j := Nat.lt_of_not_ge hjH
      cases hci : col i
      · exact hno_BL i j ⟨hiH, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
      · exact hno_AL i j ⟨hiH, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
  · have hiL : isL i := Nat.lt_of_not_ge hiH
    by_cases hjH : 2 * k ≤ G.degree j
    · cases hcj : col j
      · exact hno_BL j i ⟨hjH, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
      · exact hno_AL j i ⟨hjH, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
    · have hjL : isL j := Nat.lt_of_not_ge hjH
      obtain ⟨_, _, _, hrij⟩ := hL_unmatched_and_top i j hiL h0i hadj hi_gain
      obtain ⟨_, _, _, hrji⟩ := hL_unmatched_and_top j i hjL h0j hadj.symm hj_gain
      exact hmax.2.2 i j h0i h0j hadj ⟨hrij, hrji⟩

/-- Threshold wrapper for `graphBound_of_highDeg_bipartite_asym`. -/
theorem graphThreshold_le_of_highDeg_bipartite_asym {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v)
    (hcap : ∀ v, 2 * k ≤ G.degree v → col v = false → G.degree v ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_highDeg_bipartite_asym hk col hbip hcap)

/-- **Bipartite maximum-degree subgraph bound**: if `Δ(G) ≤ 2 * k` (`k ≥ 1`) and the subgraph
induced by the degree-`2 * k` vertices is bipartite, then every profile on `G` admits a `k`-stable
matching. Equivalently, any graph with `Δ(G) ≤ 2 * k` and `K(G) = k + 1` must contain an odd cycle
whose vertices all have degree `2 * k`. -/
theorem graphBound_of_maxDeg_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → G.degree u = 2 * k → G.degree v = 2 * k → col u ≠ col v) :
    GraphBound G k :=
  graphBound_of_highDeg_bipartite_asym hk col
    (fun u v hadj hu hv ↦ hbip u v hadj (le_antisymm (hdeg u) hu) (le_antisymm (hdeg v) hv))
    (fun v _ _ ↦ hdeg v)

/-- Threshold wrapper for `graphBound_of_maxDeg_bipartite`. -/
theorem graphThreshold_le_of_maxDeg_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → G.degree u = 2 * k → G.degree v = 2 * k → col u ≠ col v) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_maxDeg_bipartite hk hdeg col hbip)

end HighDegBipartite

section CompleteMultipartiteAsym

/-- Degree of a vertex `(i, j)` in `completeMultipartite a`: `(∑ l, a l) - a i`. -/
theorem completeMultipartite_degree {r : ℕ} (a : Fin r → ℕ) (v : (i : Fin r) × Fin (a i)) :
    (completeMultipartite a).degree v = (∑ l : Fin r, a l) - a v.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : ∀ i : Fin r,
      (Finset.univ.filter (fun u : (l : Fin r) × Fin (a l) ↦ u.1 = i)).card = a i := by
    intro i
    have hbij : (Finset.univ.filter (fun u : (l : Fin r) × Fin (a l) ↦ u.1 = i)).card =
        (Finset.univ : Finset (Fin (a i))).card := by
      refine Finset.card_bij
        (fun (u : (l : Fin r) × Fin (a l)) (hu : u ∈ Finset.univ.filter (fun u ↦ u.1 = i)) ↦
          (Finset.mem_filter.mp hu).2 ▸ u.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 : u₁.1 = i := (Finset.mem_filter.mp hu₁).2
        have h2 : u₂.1 = i := (Finset.mem_filter.mp hu₂).2
        cases u₁ with
        | mk i₁ j₁ =>
          cases u₂ with
          | mk i₂ j₂ =>
            dsimp only at h1 h2 heq
            subst h1; subst h2
            simp only at heq
            subst heq; rfl
      · intro j _
        exact ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_fin]
  have hcard : (Finset.univ : Finset ((i : Fin r) × Fin (a i))).card = ∑ l : Fin r, a l := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u : (i : Fin r) × Fin (a i) ↦ u.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun l _ ↦ hpart l
  have hnb : (completeMultipartite a).neighborFinset v =
      Finset.univ.filter (fun u : (i : Fin r) × Fin (a i) ↦ ¬ u.1 = v.1) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, completeMultipartite, ne_comm]
  have hsame := hpart v.1
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset ((i : Fin r) × Fin (a i))))
    (p := fun u ↦ u.1 = v.1)
  rw [hnb]
  omega

/-- **Asymmetric complete multipartite bound**: in `K_{a_0, …, a_{r-1}}` (`N = ∑ l, a l`), if at
most two parts `i₀, i₁` have vertex degree `N - a i ≥ 2 * k` and part `i₁` has degree at most
`2 * k` (with **no** cap on part `i₀`), then `GraphBound (completeMultipartite a) k`. -/
theorem graphBound_completeMultipartite_of_two_large_parts {r : ℕ} (a : Fin r → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (i₀ i₁ : Fin r)
    (hother : ∀ i : Fin r, i ≠ i₀ → i ≠ i₁ → (∑ l : Fin r, a l) - a i < 2 * k)
    (hi₁ : (∑ l : Fin r, a l) - a i₁ ≤ 2 * k) :
    GraphBound (completeMultipartite a) k := by
  refine graphBound_of_highDeg_bipartite_asym hk (fun v ↦ decide (v.1 = i₀)) ?_ ?_
  · intro u v hadj hu hv
    rw [completeMultipartite_degree] at hu hv
    have hu_in : u.1 = i₀ ∨ u.1 = i₁ := by
      by_contra h
      push_neg at h
      exact Nat.not_le_of_gt (hother u.1 h.1 h.2) hu
    have hv_in : v.1 = i₀ ∨ v.1 = i₁ := by
      by_contra h
      push_neg at h
      exact Nat.not_le_of_gt (hother v.1 h.1 h.2) hv
    change u.1 ≠ v.1 at hadj
    rcases hu_in with hu0 | hu1 <;> rcases hv_in with hv0 | hv1
    · exact False.elim (hadj (hu0.trans hv0.symm))
    · have hne : v.1 ≠ i₀ := by rw [← hu0]; exact hadj.symm
      simp [hu0, hne]
    · have hne : u.1 ≠ i₀ := by rw [← hv0]; exact hadj
      simp [hv0, hne]
    · exact False.elim (hadj (hu1.trans hv1.symm))
  · intro v hv hcol
    rw [completeMultipartite_degree] at hv ⊢
    have hne : v.1 ≠ i₀ := by simpa using hcol
    have hvi₁ : v.1 = i₁ := by
      by_contra hne₁
      exact Nat.not_le_of_gt (hother v.1 hne hne₁) hv
    rw [hvi₁]
    exact hi₁

/-- Threshold wrapper for `graphBound_completeMultipartite_of_two_large_parts`. -/
theorem graphThreshold_completeMultipartite_le_of_two_large_parts {r : ℕ} (a : Fin r → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (i₀ i₁ : Fin r)
    (hother : ∀ i : Fin r, i ≠ i₀ → i ≠ i₁ → (∑ l : Fin r, a l) - a i < 2 * k)
    (hi₁ : (∑ l : Fin r, a l) - a i₁ ≤ 2 * k) :
    graphThreshold (completeMultipartite a) ≤ k :=
  graphThreshold_le hk
    (graphBound_completeMultipartite_of_two_large_parts a hk i₀ i₁ hother hi₁)

/-- **Complete tripartite sum bound**: for every `a, b, c : ℕ` and `k ≥ 1`, if `a + c ≤ 2 * k`
and `a + b < 2 * k` (with **no** bound on `b + c`), then `K(K_{a, b, c}) ≤ k`. In particular,
`K(K_{t - d, t, t + d}) ≤ t` for all `1 ≤ d ≤ t` (covering `K_{2,3,4}` and `K_{1,3,5}` at `t = 3`,
and sharp against `K(K_{3,3,3}) = 4` where `a + c = a + b = 6`). -/
theorem graphThreshold_completeTripartite_le_of_sum_le {a b c k : ℕ} (hk : 1 ≤ k)
    (hac : a + c ≤ 2 * k) (hab : a + b < 2 * k) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ k := by
  let parts : Fin 3 → ℕ := fun i ↦ match i.val with | 0 => a | 1 => b | _ => c
  have hsum : ∑ l : Fin 3, parts l = a + b + c := by
    have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [h3]
    simp [parts, add_assoc]
  refine graphThreshold_completeMultipartite_le_of_two_large_parts parts hk 0 1 ?_ ?_
  · intro i hi0 hi1
    have hi2 : i.val = 2 := by
      have := i.isLt
      have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have h1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      omega
    have hai : parts i = c := by simp [parts, hi2]
    rw [hsum, hai]; omega
  · have ha1 : parts 1 = b := rfl
    rw [hsum, ha1]; omega

end CompleteMultipartiteAsym

end Roommates
