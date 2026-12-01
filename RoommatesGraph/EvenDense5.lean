import RoommatesGraph.MaxDegBound
import Mathlib.Data.Finset.Card

/-!
# Even-order `|V| - 5` bound without maximum-degree `K_3 ⊔ K_1`, and vertex-cover bipartite extension (Theorem 28)

We prove two general bipartite-extension lemmas on the unmatched set `U` of a maximal mutual-top-`k`
matching `μ₀`, and derive four pure end-statement theorems depending only on `(G, k)` and graph
structure:

* `Roommates.graphBound_of_vertexCover_large_indep` /
  `Roommates.graphThreshold_le_of_vertexCover_large_indep`:
  for any `k ≥ 1` and vertex cover `A` of `G` (so `V \ A` is independent), if every `a ∈ A` has
  `G.degree a ≤ 2 * k` and every `a ∈ A` with `G.degree a = 2 * k` and a neighbor in `A` satisfies
  `|N_G(a) \ A| ≥ |A|`, then `K(G) ≤ k`.
* `Roommates.graphBound_of_even_minDeg_sub_five_no_maxDeg_claw` /
  `Roommates.graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw`:
  for any `k ≥ 1` and even-order finite simple graph `G` with `|V| - 5 ≤ G.degree v ≤ 2 * k` for
  all `v`, if `G` contains no `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices all
  have degree `2 * k`, then `K(G) ≤ k`. This strictly generalizes both Theorem 20(b)–(c)
  (`EvenDense4`, `|V| - 4` with claw-free complement) and Theorem 26 (`EvenDense4MaxDeg`, dropping
  both `|V| - 4` to `|V| - 5` and the separate `K_3 ⊔ K_3` condition).
* `Roommates.graphBound_of_even_minDeg_sub_five_clawFree` /
  `Roommates.graphThreshold_le_of_even_minDeg_sub_five_clawFree`:
  the claw-free-complement corollary (`|V|` even, `|V| - 5 ≤ G.degree v ≤ 2 * k`, no induced
  `K_3 ⊔ K_1` ⇒ `K(G) ≤ k`).
* `Roommates.graphThreshold_le_of_order_twoK_add_four_minDeg_sub_five_no_maxDeg_claw`:
  critical even-order specialization (`|V| = 2 * k + 4`, `2 * k - 1 ≤ G.degree v ≤ 2 * k`, no
  max-degree `K_3 ⊔ K_1` ⇒ `K(G) ≤ k`), settling 15 non-regular edge-maximal `(n = 12, Δ ≤ 8)`
  graphs and all 6 claw-free 8-regular 12-vertex graphs purely in Lean.
-/

namespace Roommates

section EvenDense5

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G` while preserving the strict
preference order on `B`-neighbours. -/
private def restrictProfileED5 {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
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
private lemma restrictProfileED5_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileED5 hBG p).rank i a < (restrictProfileED5 hBG p).rank i b := by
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

/-- Helper: if `ν` is `1`-stable on a subgraph `B ≤ G` with respect to `restrictProfileED5 hBG p`,
then no `B`-edge `(x, y)` can `k`-block (`k ≥ 1`) any matching `μ` that agrees with `ν` on `x`
and `y`. -/
private lemma no_kBlock_of_bipartite_oneStable {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    {ν : Matching α} (hν_acc : IsAcceptable B ν)
    (hν_stab : IsKStable B (restrictProfileED5 hBG p).rank 1 ν)
    {x y : α} (hBxy : B.Adj x y) (hne : ν.val x ≠ y)
    (hbx : p.rank x y + k ≤ p.rank x (ν.val x))
    (hby : p.rank y x + k ≤ p.rank y (ν.val y)) : False := by
  have h1x : (restrictProfileED5 hBG p).rank x y + 1 ≤ (restrictProfileED5 hBG p).rank x (ν.val x) := by
    by_cases hfx : ν.val x = x
    · rw [hfx, (restrictProfileED5 hBG p).rank_self]
      have hle := (restrictProfileED5 hBG p).rank_le x y hBxy
      omega
    · have hadj : B.Adj x (ν.val x) := (hν_acc x).resolve_left hfx
      have hlt := restrictProfileED5_rank_lt hBG p hBxy hadj (by omega)
      omega
  have h1y : (restrictProfileED5 hBG p).rank y x + 1 ≤ (restrictProfileED5 hBG p).rank y (ν.val y) := by
    by_cases hfy : ν.val y = y
    · rw [hfy, (restrictProfileED5 hBG p).rank_self]
      have hle := (restrictProfileED5 hBG p).rank_le y x hBxy.symm
      omega
    · have hadj : B.Adj y (ν.val y) := (hν_acc y).resolve_left hfy
      have hlt := restrictProfileED5_rank_lt hBG p hBxy.symm hadj (by omega)
      omega
  exact hν_stab.2 x y ⟨hBxy, hne, h1x, h1y⟩

/-- **Bipartite-unmatched extension lemma**: if `μ₀` is any acceptable mutual-top-`k` matching
(`k ≥ 1`) whose unmatched set `U = {x | μ₀ x = x}` induces a bipartite subgraph of `G`, then
`(G, p)` admits a `k`-stable matching `μ₀ ∪ ν`. -/
theorem isKStable_union_of_bipartite_unmatched {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hgood₀ : ∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k)
    (col : α → Bool)
    (hbip : ∀ u v, μ₀.val u = u → μ₀.val v = v → G.Adj u v → col u ≠ col v) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  classical
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v
      symm := fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  have hBcol : ∀ u v, B.Adj u v → col u ≠ col v := fun u v ⟨h, hu, hv⟩ ↦ hbip u v hu hv h
  obtain ⟨ν, hν_acc, hν_stab⟩ := graphBound_one_of_bipartite col hBcol (restrictProfileED5 hBG p)
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν_acc x).resolve_left hx).2.1
  refine ⟨unionDisjoint μ₀ ν hdisj, ?_, ?_⟩
  · exact isAcceptable_unionDisjoint hdisj hacc₀ (fun x ↦ (hν_acc x).imp_right fun h ↦ h.1)
  · intro x y ⟨hxy, hne, hbx, hby⟩
    by_cases hfx : μ₀.val x = x
    · by_cases hfy : μ₀.val y = y
      · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hne hbx
        rw [unionDisjoint_apply_of_fixed hdisj hfy] at hby
        exact no_kBlock_of_bipartite_oneStable hBG p hk hν_acc ⟨hν_acc, hν_stab⟩
          ⟨hxy, hfx, hfy⟩ hne hbx hby
      · rw [unionDisjoint_apply_of_moved hdisj hfy] at hby
        have hpos := p.rank_pos y x hxy.symm
        have hle := hgood₀ y hfy
        omega
    · rw [unionDisjoint_apply_of_moved hdisj hfx] at hbx
      have hpos := p.rank_pos x y hxy
      have hle := hgood₀ x hfx
      omega

/-- **Bipartite-cover-`A` extension lemma**: let `k ≥ 1`, `μ₀` be a maximal `M_k`-matching with
unmatched set `U = {x | μ₀ x = x}`, and `A ⊆ U` be a vertex cover of `G[U]` (so `U \ A` is
independent in `G`). If every `a ∈ A` that has a `G`-neighbor in `A` satisfies `G.degree a ≤ 2 * k`
and whenever `G.degree a = 2 * k` also `A.card ≤ |{b ∈ U \ A : G.Adj a b}|`, then `(G, p)` admits
a `k`-stable matching. -/
theorem isKStable_union_of_bipartite_cover_edges {G : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableEq α] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching α}
    (hmax : IsMaxGoodMatching G p k μ₀)
    (A : Finset α) (hAU : ∀ a ∈ A, μ₀.val a = a)
    (hB_indep : ∀ u v, μ₀.val u = u → μ₀.val v = v → u ∉ A → v ∉ A → ¬G.Adj u v)
    (hA_deg : ∀ a ∈ A, (∃ a' ∈ A, G.Adj a a') → G.degree a ≤ 2 * k)
    (hA_cov : ∀ a ∈ A, G.degree a = 2 * k → (∃ a' ∈ A, G.Adj a a') →
      A.card ≤ ((Finset.univ.filter fun b ↦ μ₀.val b = b ∧ b ∉ A ∧ G.Adj a b)).card) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  classical
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
      symm := fun _ _ ⟨h, hu, hv, hor⟩ ↦
        ⟨h.symm, hv, hu, hor.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  let col : α → Bool := fun v ↦ decide (v ∈ A)
  have hBcol : ∀ u v, B.Adj u v → col u ≠ col v := by
    intro u v ⟨_, _, _, hor⟩
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [col, hu, hv]
  obtain ⟨ν, hν_acc, hν_stab⟩ := graphBound_one_of_bipartite col hBcol (restrictProfileED5 hBG p)
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν_acc x).resolve_left hx).2.1
  -- Key pigeonhole: any `a ∈ A` with `A.card ≤ |N_B(a)|` must be matched by `ν`.
  have hmatched_of_degB : ∀ a ∈ A,
      A.card ≤ (Finset.univ.filter fun b ↦ μ₀.val b = b ∧ b ∉ A ∧ G.Adj a b).card →
      ν.val a ≠ a := by
    intro a ha hcard hfa
    let NB := Finset.univ.filter fun b ↦ μ₀.val b = b ∧ b ∉ A ∧ G.Adj a b
    -- Every `b ∈ NB` must be matched in `ν` (else `(a, b)` 1-blocks `ν` in `B`), and its mate lies in `A \ {a}`.
    have hmap : ∀ b ∈ NB, ν.val b ∈ A.erase a := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hfb, hbA, hab⟩
      have hBab : B.Adj a b := ⟨hab, hAU a ha, hfb, Or.inl ⟨ha, hbA⟩⟩
      have hnb : ν.val b ≠ b := by
        intro hfb'
        have hne_ab : ν.val a ≠ b := by rw [hfa]; exact G.ne_of_adj hab
        have h1a : (restrictProfileED5 hBG p).rank a b + 1 ≤ (restrictProfileED5 hBG p).rank a (ν.val a) := by
          rw [hfa, (restrictProfileED5 hBG p).rank_self]
          have := (restrictProfileED5 hBG p).rank_le a b hBab; omega
        have h1b : (restrictProfileED5 hBG p).rank b a + 1 ≤ (restrictProfileED5 hBG p).rank b (ν.val b) := by
          rw [hfb', (restrictProfileED5 hBG p).rank_self]
          have := (restrictProfileED5 hBG p).rank_le b a hBab.symm; omega
        exact hν_stab a b ⟨hBab, hne_ab, h1a, h1b⟩
      have hBbm : B.Adj b (ν.val b) := (hν_acc b).resolve_left hnb
      have hmA : ν.val b ∈ A := by
        rcases hBbm.2.2.2 with ⟨hbA', _⟩ | ⟨_, hmA⟩
        · exact absurd hbA' hbA
        · exact hmA
      have hmne : ν.val b ≠ a := by
        intro heq
        have := ν.2 b
        rw [heq, hfa] at this
        exact hbA (this ▸ ha)
      exact Finset.mem_erase.mpr ⟨hmne, hmA⟩
    have hinj : Set.InjOn ν.val NB := fun x _ y _ h ↦ ν.val.injective h
    have hle : NB.card ≤ (A.erase a).card := Finset.card_le_card_of_injOn ν.val hmap hinj
    have hlt : (A.erase a).card < A.card := Finset.card_erase_lt_of_mem ha
    have hcard' : A.card ≤ NB.card := hcard
    omega
  refine ⟨unionDisjoint μ₀ ν hdisj, ?_, ?_⟩
  · exact isAcceptable_unionDisjoint hdisj hmax.1 (fun x ↦ (hν_acc x).imp_right fun h ↦ h.1)
  · intro x y ⟨hxy, hne, hbx, hby⟩
    by_cases hfx : μ₀.val x = x
    · by_cases hfy : μ₀.val y = y
      · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hne hbx
        rw [unionDisjoint_apply_of_fixed hdisj hfy] at hby
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · -- Both `x, y ∈ A`: since `μ₀` is maximal `M_k`, not both ranks are `≤ k`.
            have hnotM := hmax.2.2 x y hfx hfy hxy
            have hdx := hA_deg x hxA ⟨y, hyA, hxy⟩
            have hdy := hA_deg y hyA ⟨x, hxA, hxy.symm⟩
            by_cases hrx : k < p.rank x y
            · by_cases hfx' : ν.val x = x
              · have hdx_lt : G.degree x < 2 * k := by
                  by_contra hge
                  have hdeq : G.degree x = 2 * k := by omega
                  exact hmatched_of_degB x hxA (hA_cov x hxA hdeq ⟨y, hyA, hxy⟩) hfx'
                rw [hfx', p.rank_self] at hbx; omega
              · have hadj : G.Adj x (ν.val x) := ((hν_acc x).resolve_left hfx').1
                have hle := p.rank_le x (ν.val x) hadj
                omega
            · have hry : k < p.rank y x := by omega
              by_cases hfy' : ν.val y = y
              · have hdy_lt : G.degree y < 2 * k := by
                  by_contra hge
                  have hdeq : G.degree y = 2 * k := by omega
                  exact hmatched_of_degB y hyA (hA_cov y hyA hdeq ⟨x, hxA, hxy.symm⟩) hfy'
                rw [hfy', p.rank_self] at hby; omega
              · have hadj : G.Adj y (ν.val y) := ((hν_acc y).resolve_left hfy').1
                have hle := p.rank_le y (ν.val y) hadj
                omega
          · exact no_kBlock_of_bipartite_oneStable hBG p hk hν_acc ⟨hν_acc, hν_stab⟩
              ⟨hxy, hfx, hfy, Or.inl ⟨hxA, hyA⟩⟩ hne hbx hby
        · by_cases hyA : y ∈ A
          · exact no_kBlock_of_bipartite_oneStable hBG p hk hν_acc ⟨hν_acc, hν_stab⟩
              ⟨hxy, hfx, hfy, Or.inr ⟨hxA, hyA⟩⟩ hne hbx hby
          · exact hB_indep x y hfx hfy hxA hyA hxy
      · rw [unionDisjoint_apply_of_moved hdisj hfy] at hby
        have hpos := p.rank_pos y x hxy.symm
        have hle := hmax.2.1 y hfy
        omega
    · rw [unionDisjoint_apply_of_moved hdisj hfx] at hbx
      have hpos := p.rank_pos x y hxy
      have hle := hmax.2.1 x hfx
      omega

/-- **Vertex-cover with large independent-side neighborhood bound (Theorem 28(1))**:
for any `k ≥ 1` and vertex cover `A` of `G` (so `V \ A` is independent), if every `a ∈ A` satisfies
`G.degree a ≤ 2 * k` and every `a ∈ A` with `G.degree a = 2 * k` that has a neighbor in `A` has at
least `|A|` neighbors outside `A`, then `GraphBound G k`. -/
theorem graphBound_of_vertexCover_large_indep {G : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (A : Finset α)
    (hvc : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A)
    (hA_deg : ∀ a ∈ A, G.degree a ≤ 2 * k)
    (hA_cov : ∀ a ∈ A, G.degree a = 2 * k → (∃ a' ∈ A, G.Adj a a') →
      A.card ≤ (G.neighborFinset a \ A).card) :
    GraphBound G k := by
  classical
  intro p
  -- Take a maximal `M_k`-matching inside `G[A]` only (leaving all of `V \ A` unmatched!).
  let GA : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∈ A ∧ v ∈ A
      symm := fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  let GoodA : Matching α → Prop := fun μ ↦
    IsAcceptable GA μ ∧ ∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k
  let f : Matching α → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter GoodA).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching GA,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmaxA⟩ := Finset.exists_max_image _ f hne
  have hgoodA : GoodA μ₀ := (Finset.mem_filter.1 hμ₀).2
  have hfixB : ∀ b, b ∉ A → μ₀.val b = b := by
    intro b hb
    by_contra hmv
    exact hb ((hgoodA.1 b).resolve_left hmv).2.1
  -- No edge inside `A' = {a ∈ A | μ₀ a = a}` belongs to `M_k(p)`.
  have hmax_A' : ∀ u v, u ∈ A → v ∈ A → μ₀.val u = u → μ₀.val v = v → G.Adj u v →
      ¬(p.rank u v ≤ k ∧ p.rank v u ≤ k) := by
    intro u v hu hv hfu hfv hadj ⟨hruv, hrvu⟩
    have huv : u ≠ v := G.ne_of_adj hadj
    have hinv := μ₀.2
    have hne' : ∀ x, x ≠ u → x ≠ v → μ₀.val x ≠ u ∧ μ₀.val x ≠ v := by
      intro x hxu hxv
      refine ⟨fun h ↦ hxu ?_, fun h ↦ hxv ?_⟩
      · have := hinv x; rw [h, hfu] at this; exact this.symm
      · have := hinv x; rw [h, hfv] at this; exact this.symm
    let ν : Equiv.Perm α := Equiv.swap u v * μ₀.val
    have hνu : ν u = v := by show Equiv.swap u v (μ₀.val u) = v; rw [hfu, Equiv.swap_apply_left]
    have hνv : ν v = u := by show Equiv.swap u v (μ₀.val v) = u; rw [hfv, Equiv.swap_apply_right]
    have hνx : ∀ x, x ≠ u → x ≠ v → ν x = μ₀.val x := fun x hxu hxv ↦ by
      show Equiv.swap u v (μ₀.val x) = μ₀.val x
      exact Equiv.swap_apply_of_ne_of_ne (hne' x hxu hxv).1 (hne' x hxu hxv).2
    have hνinv : Function.Involutive ν := by
      intro x
      by_cases hxu : x = u
      · rw [hxu, hνu, hνv]
      by_cases hxv : x = v
      · rw [hxv, hνv, hνu]
      rw [hνx x hxu hxv, hνx _ (hne' x hxu hxv).1 (hne' x hxu hxv).2, hinv]
    let μ' : Matching α := ⟨ν, hνinv⟩
    have hgood' : GoodA μ' := by
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
      · show ν x = x ∨ GA.Adj x (ν x)
        by_cases hxu : x = u
        · right; rw [hxu, hνu]; exact ⟨hadj, hu, hv⟩
        by_cases hxv : x = v
        · right; rw [hxv, hνv]; exact ⟨hadj.symm, hv, hu⟩
        rw [hνx x hxu hxv]; exact hgoodA.1 x
      · show p.rank x (ν x) ≤ k
        have hx' : ν x ≠ x := hx
        by_cases hxu : x = u
        · rw [hxu, hνu]; exact hruv
        by_cases hxv : x = v
        · rw [hxv, hνv]; exact hrvu
        rw [hνx x hxu hxv] at hx' ⊢; exact hgoodA.2 x hx'
    have hlt : f μ₀ < f μ' := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by show ν u ≠ u; rw [hνu]; exact huv.symm⟩,
          fun h ↦ (Finset.mem_filter.1 h).2 hfu⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        show ν x ≠ x
        have hxu : x ≠ u := fun h ↦ hx.2 (by rw [h, hfu])
        have hxv : x ≠ v := fun h ↦ hx.2 (by rw [h, hfv])
        rw [hνx x hxu hxv]; exact hx.2
    exact absurd (hmaxA μ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)) (not_le.2 hlt)
  -- Now run Gale–Shapley on the bipartite graph between `A' = {a ∈ A | μ₀ a = a}` and `V \ A`.
  let A' : Finset α := A.filter fun a ↦ μ₀.val a = a
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ A' ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A'))
      symm := fun _ _ ⟨h, hor⟩ ↦
        ⟨h.symm, hor.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  let col : α → Bool := fun v ↦ decide (v ∈ A)
  have hBcol : ∀ u v, B.Adj u v → col u ≠ col v := by
    intro u v ⟨_, hor⟩
    rcases hor with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have huA : u ∈ A := (Finset.mem_filter.mp hu).1
      simp [col, huA, hv]
    · have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
      simp [col, hu, hvA]
  obtain ⟨ν, hν_acc, hν_stab⟩ := graphBound_one_of_bipartite col hBcol (restrictProfileED5 hBG p)
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
    intro x hx
    rcases ((hν_acc x).resolve_left hx).2 with ⟨hxA', _⟩ | ⟨hxB, _⟩
    · exact (Finset.mem_filter.mp hxA').2
    · exact hfixB x hxB
  have hmatched_of_degB : ∀ a ∈ A', A.card ≤ (G.neighborFinset a \ A).card → ν.val a ≠ a := by
    intro a ha' hcard hfa
    have haA : a ∈ A := (Finset.mem_filter.mp ha').1
    let NB := G.neighborFinset a \ A
    have hmap : ∀ b ∈ NB, ν.val b ∈ A'.erase a := by
      intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hnb_mem, hbA⟩
      have hab : G.Adj a b := (SimpleGraph.mem_neighborFinset G a b).mp hnb_mem
      have hBab : B.Adj a b := ⟨hab, Or.inl ⟨ha', hbA⟩⟩
      have hnb : ν.val b ≠ b := by
        intro hfb'
        have hne_ab : ν.val a ≠ b := by rw [hfa]; exact G.ne_of_adj hab
        have h1a : (restrictProfileED5 hBG p).rank a b + 1 ≤ (restrictProfileED5 hBG p).rank a (ν.val a) := by
          rw [hfa, (restrictProfileED5 hBG p).rank_self]
          have := (restrictProfileED5 hBG p).rank_le a b hBab; omega
        have h1b : (restrictProfileED5 hBG p).rank b a + 1 ≤ (restrictProfileED5 hBG p).rank b (ν.val b) := by
          rw [hfb', (restrictProfileED5 hBG p).rank_self]
          have := (restrictProfileED5 hBG p).rank_le b a hBab.symm; omega
        exact hν_stab a b ⟨hBab, hne_ab, h1a, h1b⟩
      have hBbm : B.Adj b (ν.val b) := (hν_acc b).resolve_left hnb
      have hmA' : ν.val b ∈ A' := by
        rcases hBbm.2 with ⟨hbA', _⟩ | ⟨_, hmA'⟩
        · exact absurd (Finset.mem_filter.mp hbA').1 hbA
        · exact hmA'
      have hmne : ν.val b ≠ a := by
        intro heq
        have := ν.2 b
        rw [heq, hfa] at this
        exact hbA (this ▸ haA)
      exact Finset.mem_erase.mpr ⟨hmne, hmA'⟩
    have hinj : Set.InjOn ν.val NB := fun x _ y _ h ↦ ν.val.injective h
    have hle : NB.card ≤ (A'.erase a).card := Finset.card_le_card_of_injOn ν.val hmap hinj
    have hsub : A'.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hlt : (A'.erase a).card < A'.card := Finset.card_erase_lt_of_mem ha'
    have hcard' : A.card ≤ NB.card := hcard
    omega
  refine ⟨unionDisjoint μ₀ ν hdisj, ?_, ?_⟩
  · exact isAcceptable_unionDisjoint hdisj
      (fun x ↦ (hgoodA.1 x).imp_right fun h ↦ h.1)
      (fun x ↦ (hν_acc x).imp_right fun h ↦ h.1)
  · intro x y ⟨hxy, hne, hbx, hby⟩
    by_cases hfx : μ₀.val x = x
    · by_cases hfy : μ₀.val y = y
      · rw [unionDisjoint_apply_of_fixed hdisj hfx] at hne hbx
        rw [unionDisjoint_apply_of_fixed hdisj hfy] at hby
        by_cases hxA : x ∈ A
        · by_cases hyA : y ∈ A
          · have hxA' : x ∈ A' := Finset.mem_filter.mpr ⟨hxA, hfx⟩
            have hyA' : y ∈ A' := Finset.mem_filter.mpr ⟨hyA, hfy⟩
            have hnotM := hmax_A' x y hxA hyA hfx hfy hxy
            have hdx := hA_deg x hxA
            have hdy := hA_deg y hyA
            by_cases hrx : k < p.rank x y
            · by_cases hfx' : ν.val x = x
              · have hdx_lt : G.degree x < 2 * k := by
                  by_contra hge
                  have hdeq : G.degree x = 2 * k := by omega
                  exact hmatched_of_degB x hxA' (hA_cov x hxA hdeq ⟨y, hyA, hxy⟩) hfx'
                rw [hfx', p.rank_self] at hbx; omega
              · have hadj : G.Adj x (ν.val x) := ((hν_acc x).resolve_left hfx').1
                have hle := p.rank_le x (ν.val x) hadj
                omega
            · have hry : k < p.rank y x := by omega
              by_cases hfy' : ν.val y = y
              · have hdy_lt : G.degree y < 2 * k := by
                  by_contra hge
                  have hdeq : G.degree y = 2 * k := by omega
                  exact hmatched_of_degB y hyA' (hA_cov y hyA hdeq ⟨x, hxA, hxy.symm⟩) hfy'
                rw [hfy', p.rank_self] at hby; omega
              · have hadj : G.Adj y (ν.val y) := ((hν_acc y).resolve_left hfy').1
                have hle := p.rank_le y (ν.val y) hadj
                omega
          · have hxA' : x ∈ A' := Finset.mem_filter.mpr ⟨hxA, hfx⟩
            exact no_kBlock_of_bipartite_oneStable hBG p hk hν_acc ⟨hν_acc, hν_stab⟩
              ⟨hxy, Or.inl ⟨hxA', hyA⟩⟩ hne hbx hby
        · by_cases hyA : y ∈ A
          · have hyA' : y ∈ A' := Finset.mem_filter.mpr ⟨hyA, hfy⟩
            exact no_kBlock_of_bipartite_oneStable hBG p hk hν_acc ⟨hν_acc, hν_stab⟩
              ⟨hxy, Or.inr ⟨hxA, hyA'⟩⟩ hne hbx hby
          · rcases hvc x y hxy with h | h
            · exact absurd h hxA
            · exact absurd h hyA
      · rw [unionDisjoint_apply_of_moved hdisj hfy] at hby
        have hpos := p.rank_pos y x hxy.symm
        have hle := hgoodA.2 y hfy
        omega
    · rw [unionDisjoint_apply_of_moved hdisj hfx] at hbx
      have hpos := p.rank_pos x y hxy
      have hle := hgoodA.2 x hfx
      omega

/-- Threshold form of `graphBound_of_vertexCover_large_indep`. -/
theorem graphThreshold_le_of_vertexCover_large_indep {G : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (A : Finset α)
    (hvc : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A)
    (hA_deg : ∀ a ∈ A, G.degree a ≤ 2 * k)
    (hA_cov : ∀ a ∈ A, G.degree a = 2 * k → (∃ a' ∈ A, G.Adj a a') →
      A.card ≤ (G.neighborFinset a \ A).card) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_vertexCover_large_indep hk A hvc hA_deg hA_cov)

/-! ### Part 2: Matching augmentation and even-order `|V| - 5` theorem -/

private def mkEdgeED5 [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdgeED5 [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdgeED5 a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdgeED5, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdgeED5, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- Add an edge `{u, v}` between two unmatched vertices of `ν`. -/
private def addEdgeED5 [DecidableEq α] (ν : Matching α) (u v : α)
    (hfu : ν.val u = u) (hfv : ν.val v = v) : Matching α :=
  ⟨Equiv.swap u v * ν.val, by
    intro x
    have hinv := ν.2
    show Equiv.swap u v (ν.val (Equiv.swap u v (ν.val x))) = x
    by_cases hxu : x = u
    · subst hxu; rw [hfu, Equiv.swap_apply_left, hfv, Equiv.swap_apply_right]
    by_cases hxv : x = v
    · subst hxv; rw [hfv, Equiv.swap_apply_right, hfu, Equiv.swap_apply_left]
    have h1 : ν.val x ≠ u := fun h ↦ hxu (by have := hinv x; rw [h, hfu] at this; exact this.symm)
    have h2 : ν.val x ≠ v := fun h ↦ hxv (by have := hinv x; rw [h, hfv] at this; exact this.symm)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hinv x, Equiv.swap_apply_of_ne_of_ne hxu hxv]⟩

omit [Fintype α] in
private lemma addEdgeED5_spec [DecidableEq α] {G : SimpleGraph α} (ν : Matching α) (u v : α)
    (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v)
    (hacc : IsAcceptable G ν) (hadj : G.Adj u v) :
    let ν' := addEdgeED5 ν u v hfu hfv
    IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z ↔ ν.val z ≠ z ∨ z = u ∨ z = v) := by
  have hinv := ν.2
  have hne : ∀ z, z ≠ u → z ≠ v → ν.val z ≠ u ∧ ν.val z ≠ v := by
    intro z hzu hzv
    exact ⟨fun h ↦ hzu (by have := hinv z; rw [h, hfu] at this; exact this.symm),
           fun h ↦ hzv (by have := hinv z; rw [h, hfv] at this; exact this.symm)⟩
  have hval_u : (addEdgeED5 ν u v hfu hfv).val u = v := by
    show Equiv.swap u v (ν.val u) = v; rw [hfu, Equiv.swap_apply_left]
  have hval_v : (addEdgeED5 ν u v hfu hfv).val v = u := by
    show Equiv.swap u v (ν.val v) = u; rw [hfv, Equiv.swap_apply_right]
  have hval_other : ∀ z, z ≠ u → z ≠ v → (addEdgeED5 ν u v hfu hfv).val z = ν.val z := by
    intro z hzu hzv
    show Equiv.swap u v (ν.val z) = ν.val z
    exact Equiv.swap_apply_of_ne_of_ne (hne z hzu hzv).1 (hne z hzu hzv).2
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hzu : z = u
    · subst hzu; right; rw [hval_u]; exact hadj
    by_cases hzv : z = v
    · subst hzv; right; rw [hval_v]; exact hadj.symm
    rw [hval_other z hzu hzv]; exact hacc z
  · by_cases hzu : z = u
    · subst hzu; rw [hval_u]; simp [huv.symm]
    by_cases hzv : z = v
    · subst hzv; rw [hval_v]; simp [huv]
    rw [hval_other z hzu hzv]; simp [hzu, hzv]

/-- Replace matched edge `{x, ν x}` by `{u, ν x}` for unmatched `u`, leaving `x` unmatched. -/
private def swapOneEdgeED5 [DecidableEq α] (ν : Matching α) (u x : α)
    (hfu : ν.val u = u) (hx : ν.val x ≠ x) : Matching α := by
  have hinv := ν.2
  have hux : u ≠ x := fun h ↦ hx (by rw [← h, hfu])
  have huy : u ≠ ν.val x := fun h ↦ hux (by rw [← hinv x, ← h, hfu])
  let f : α → α := fun z ↦
    if z = u then ν.val x
    else if z = ν.val x then u
    else if z = x then x
    else ν.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; simp [f, huy.symm]
    by_cases hzy : z = ν.val x
    · subst hzy; simp [f]
    by_cases hzx : z = x
    · subst hzx; simp [f, hux.symm, hx.symm]
    have h1 : ν.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
    have h2 : ν.val z ≠ ν.val x := fun h ↦ hzx (by rw [← hinv z, h, hinv x])
    have h3 : ν.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
    simp [f, hzu, hzy, hzx, h1, h2, h3, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

omit [Fintype α] in
private lemma swapOneEdgeED5_spec [DecidableEq α] {G : SimpleGraph α} (ν : Matching α) (u x : α)
    (hfu : ν.val u = u) (hx : ν.val x ≠ x)
    (hacc : IsAcceptable G ν) (huy_adj : G.Adj u (ν.val x)) :
    let ν' := swapOneEdgeED5 ν u x hfu hx
    IsAcceptable G ν' ∧
    (∀ z, ν'.val z ≠ z ↔ (ν.val z ≠ z ∧ z ≠ x) ∨ z = u) := by
  have hinv := ν.2
  have hux : u ≠ x := fun h ↦ hx (by rw [← h, hfu])
  have huy : u ≠ ν.val x := fun h ↦ hux (by rw [← hinv x, ← h, hfu])
  have hxy : x ≠ ν.val x := hx.symm
  dsimp only
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hzu : z = u
    · subst hzu; right; simp [swapOneEdgeED5, huy_adj]
    by_cases hzy : z = ν.val x
    · subst hzy; right; simp [swapOneEdgeED5, huy.symm, huy_adj.symm]
    by_cases hzx : z = x
    · subst hzx; left; simp [swapOneEdgeED5, hux.symm, hxy]
    have heq : (swapOneEdgeED5 ν u x hfu hx).val z = ν.val z := by
      simp [swapOneEdgeED5, hzu, hzy, hzx]
    rw [heq]; exact hacc z
  · by_cases hzu : z = u
    · subst hzu; simp [swapOneEdgeED5, huy.symm]
    by_cases hzy : z = ν.val x
    · subst hzy; simp [swapOneEdgeED5, huy, huy.symm, hxy, hxy.symm, hinv x]
    by_cases hzx : z = x
    · subst hzx; simp [swapOneEdgeED5, hux.symm, hxy]
    have heq : (swapOneEdgeED5 ν u x hfu hx).val z = ν.val z := by
      simp [swapOneEdgeED5, hzu, hzy, hzx]
    rw [heq]; simp [hzu, hzx]

/-- Replace matched edge `{x, ν x}` by `{u, x}` and `{v, ν x}` for unmatched distinct `u, v`
and matched `x`. -/
private def augmentPath3ED5 [DecidableEq α] (ν : Matching α) (u v x : α)
    (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v) (hx : ν.val x ≠ x) : Matching α := by
  have hinv := ν.2
  have hxy : x ≠ ν.val x := hx.symm
  have hux : u ≠ x := fun h ↦ hx (by rw [← h, hfu])
  have hvx : v ≠ x := fun h ↦ hx (by rw [← h, hfv])
  have huy : u ≠ ν.val x := fun h ↦ hux (by rw [← hinv x, ← h, hfu])
  have hvy : v ≠ ν.val x := fun h ↦ hvx (by rw [← hinv x, ← h, hfv])
  let f : α → α := fun z ↦
    if z = u then x
    else if z = x then u
    else if z = v then ν.val x
    else if z = ν.val x then v
    else ν.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; simp [f, hux.symm]
    by_cases hzx : z = x
    · subst hzx; simp [f]
    by_cases hzv : z = v
    · subst hzv; simp [f, huv.symm, hvx, huy.symm, hxy.symm, hvy.symm]
    by_cases hzy : z = ν.val x
    · subst hzy; simp [f, huv.symm, hvx, huy.symm, hxy.symm, hvy.symm]
    have h1 : ν.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
    have h2 : ν.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
    have h3 : ν.val z ≠ v := fun h ↦ hzv (by rw [← hinv z, h, hfv])
    have h4 : ν.val z ≠ ν.val x := fun h ↦ hzx (by rw [← hinv z, h, hinv x])
    simp [f, hzu, hzx, hzv, hzy, h1, h2, h3, h4, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

omit [Fintype α] in
private lemma augmentPath3ED5_spec [DecidableEq α] {G : SimpleGraph α} (ν : Matching α)
    (u v x : α) (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v) (hx : ν.val x ≠ x)
    (hacc : IsAcceptable G ν) (hux_adj : G.Adj u x) (hvy_adj : G.Adj v (ν.val x)) :
    let ν' := augmentPath3ED5 ν u v x huv hfu hfv hx
    IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z ↔ ν.val z ≠ z ∨ z = u ∨ z = v) := by
  have hinv := ν.2
  have hxy : x ≠ ν.val x := hx.symm
  have hux : u ≠ x := fun h ↦ hx (by rw [← h, hfu])
  have hvx : v ≠ x := fun h ↦ hx (by rw [← h, hfv])
  have huy : u ≠ ν.val x := fun h ↦ hux (by rw [← hinv x, ← h, hfu])
  have hvy : v ≠ ν.val x := fun h ↦ hvx (by rw [← hinv x, ← h, hfv])
  dsimp only
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hzu : z = u
    · subst hzu; right; simp [augmentPath3ED5, hux_adj]
    by_cases hzx : z = x
    · subst hzx; right; simp [augmentPath3ED5, hux.symm, hux_adj.symm]
    by_cases hzv : z = v
    · subst hzv; right; simp [augmentPath3ED5, huv.symm, hvx, hvy_adj]
    by_cases hzy : z = ν.val x
    · subst hzy; right; simp [augmentPath3ED5, huy.symm, hxy.symm, hvy.symm, hvy_adj.symm]
    have heq : (augmentPath3ED5 ν u v x huv hfu hfv hx).val z = ν.val z := by
      simp [augmentPath3ED5, hzu, hzx, hzv, hzy]
    rw [heq]; exact hacc z
  · by_cases hzu : z = u
    · subst hzu; simp [augmentPath3ED5, hux.symm]
    by_cases hzx : z = x
    · subst hzx; simp [augmentPath3ED5, hux, hux.symm, hx]
    by_cases hzv : z = v
    · subst hzv; simp [augmentPath3ED5, huv.symm, hvx, hvy.symm]
    by_cases hzy : z = ν.val x
    · subst hzy; simp [augmentPath3ED5, huy.symm, hxy, hxy.symm, hvy, hvy.symm, hinv x]
    have heq : (augmentPath3ED5 ν u v x huv hfu hfv hx).val z = ν.val z := by
      simp [augmentPath3ED5, hzu, hzx, hzv, hzy]
    rw [heq]; simp [hzu, hzv]

/-- Evenness of the moved set of any matching `ν` (fixed-point-free involution on moved vertices). -/
private lemma even_card_moved [DecidableEq α] (ν : Matching α) :
    2 ∣ (Finset.univ.filter fun x : α ↦ ν.val x ≠ x).card := by
  classical
  let M : Finset α := Finset.univ.filter fun x ↦ ν.val x ≠ x
  have hinv_mem : ∀ x ∈ M, ν.val x ∈ M := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun h ↦ hx.2 ?_⟩
    have := ν.2 x; rw [h] at this; exact this
  -- Partition `M` into unordered pairs `{x, ν x}` using strong induction on `S.card`.
  suffices ∀ (S : Finset α), (∀ x ∈ S, ν.val x ∈ S ∧ ν.val x ≠ x) → 2 ∣ S.card from
    this M (fun x hx ↦ ⟨hinv_mem x hx, (Finset.mem_filter.mp hx).2⟩)
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hS
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have ⟨hyS, hxy⟩ := hS x hx
      let S' := (S.erase x).erase (ν.val x)
      have hcard' : S'.card + 2 = S.card := by
        have hmem_e : ν.val x ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hyS⟩
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hmem_e
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS' : ∀ z ∈ S', ν.val z ∈ S' ∧ ν.val z ≠ z := by
        intro z hz
        have hz1 : z ≠ ν.val x := (Finset.mem_erase.mp hz).1
        have hz2 : z ∈ S.erase x := (Finset.mem_erase.mp hz).2
        have hz3 : z ≠ x := (Finset.mem_erase.mp hz2).1
        have hzS : z ∈ S := (Finset.mem_erase.mp hz2).2
        have ⟨hνzS, hνz⟩ := hS z hzS
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hνzS⟩⟩, hνz⟩
        · intro h; exact hz3 (by have := ν.2 z; rw [h, ν.2 x] at this; exact this.symm)
        · intro h; exact hz1 (by have := ν.2 z; rw [h] at this; exact this.symm)
      obtain ⟨m, hm⟩ := ih S'.card (by omega) S' rfl hS'
      exact ⟨m + 1, by omega⟩
    · have h0 : n = 0 := by rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      rw [h0]; exact ⟨0, rfl⟩

/-- Lexicographically optimal matching in `G[U]`: maximizes `|moved ∩ R| * (|V| + 1) + |moved|`. -/
private lemma exists_lex_max_matching [DecidableEq α] {G : SimpleGraph α}
    (U R : Finset α) :
    ∃ ν : Matching α,
      IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧
      (∀ ν' : Matching α, IsAcceptable G ν' → (∀ x, ν'.val x ≠ x → x ∈ U) →
        ((Finset.univ.filter fun x ↦ ν'.val x ≠ x) ∩ R).card * (Fintype.card α + 1) +
          (Finset.univ.filter fun x ↦ ν'.val x ≠ x).card ≤
        ((Finset.univ.filter fun x ↦ ν.val x ≠ x) ∩ R).card * (Fintype.card α + 1) +
          (Finset.univ.filter fun x ↦ ν.val x ≠ x).card) := by
  classical
  let Good : Matching α → Prop := fun ν ↦ IsAcceptable G ν ∧ ∀ x, ν.val x ≠ x → x ∈ U
  let score : Matching α → ℕ := fun ν ↦
    ((Finset.univ.filter fun x ↦ ν.val x ≠ x) ∩ R).card * (Fintype.card α + 1) +
      (Finset.univ.filter fun x ↦ ν.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨ν, hν, hmax⟩ := Finset.exists_max_image _ score hne
  have hgood := (Finset.mem_filter.1 hν).2
  exact ⟨ν, hgood.1, hgood.2, fun ν' h1 h2 ↦ hmax ν' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)⟩

/-- Helper: strict increase of `score` when `moved'` strictly extends `moved` (subset + new element). -/
private lemma score_lt_of_ssubset [DecidableEq α] (R M M' : Finset α)
    (hsub : M ⊆ M') (hstrict : M.card < M'.card) :
    (M ∩ R).card * (Fintype.card α + 1) + M.card <
    (M' ∩ R).card * (Fintype.card α + 1) + M'.card := by
  have hR : (M ∩ R).card ≤ (M' ∩ R).card := Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hmul : (M ∩ R).card * (Fintype.card α + 1) ≤ (M' ∩ R).card * (Fintype.card α + 1) :=
    Nat.mul_le_mul_right _ hR
  omega

/-- For any even subset `U` with `8 ≤ |U|`, if every `v ∈ U` has `|U| - 5` neighbors in `U` and
every `u ∈ R ⊆ U` has `|U| - 4` neighbors in `U`, then `G[U]` admits a matching covering `R`. -/
private lemma even_ge_eight_exists_R_cover [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {U R : Finset α} (hRU : R ⊆ U) (heven : 2 ∣ U.card) (h8 : 8 ≤ U.card)
    (hdegU : ∀ v ∈ U, U.card - 5 ≤ (G.neighborFinset v ∩ U).card)
    (hdegR : ∀ u ∈ R, U.card - 4 ≤ (G.neighborFinset u ∩ U).card) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧ (∀ u ∈ R, ν.val u ≠ u) := by
  classical
  obtain ⟨ν, hacc, hsupp, hmax⟩ := exists_lex_max_matching (G := G) U R
  refine ⟨ν, hacc, hsupp, ?_⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨u₀, hu₀R, hfu₀⟩ := hnot
  have hu₀U : u₀ ∈ U := hRU hu₀R
  let M : Finset α := Finset.univ.filter fun x ↦ ν.val x ≠ x
  have hMU : M ⊆ U := fun x hx ↦ hsupp x (Finset.mem_filter.mp hx).2
  have hMeven : 2 ∣ M.card := even_card_moved ν
  let F : Finset α := U \ M
  have hFcard : F.card + M.card = U.card := by
    have := Finset.card_sdiff_add_card_eq_card hMU; omega
  have hFeven : 2 ∣ F.card := by
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hMeven
    exact ⟨a - b, by omega⟩
  have hu₀F : u₀ ∈ F := Finset.mem_sdiff.mpr ⟨hu₀U, fun h ↦ (Finset.mem_filter.mp h).2 hfu₀⟩
  have hF_ge2 : 2 ≤ F.card := by
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨u₀, hu₀F⟩
    obtain ⟨c, hc⟩ := hFeven; omega
  obtain ⟨v₀, hv₀F, hv₀_ne⟩ : ∃ v₀ ∈ F, v₀ ≠ u₀ := by
    have : (F.erase u₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀F]; omega)
    obtain ⟨v₀, hv₀⟩ := this
    exact ⟨v₀, (Finset.mem_erase.mp hv₀).2, (Finset.mem_erase.mp hv₀).1⟩
  have hv₀U : v₀ ∈ U := (Finset.mem_sdiff.mp hv₀F).1
  have hfv₀ : ν.val v₀ = v₀ := by
    by_contra hmv; exact (Finset.mem_sdiff.mp hv₀F).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
  -- No two vertices in `F` can be adjacent (adding the edge strictly increases `score`).
  have hF_indep : ∀ a ∈ F, ∀ b ∈ F, ¬G.Adj a b := by
    intro a ha b hb hab
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hfa : ν.val a = a := by
      by_contra hmv; exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
    have hfb : ν.val b = b := by
      by_contra hmv; exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
    let ν' := addEdgeED5 ν a b hfa hfb
    obtain ⟨hacc', hmv'⟩ := addEdgeED5_spec ν a b hab_ne hfa hfb hacc hab
    have hsupp' : ∀ x, ν'.val x ≠ x → x ∈ U := by
      intro x hx
      rcases (hmv' x).mp hx with h | rfl | rfl
      · exact hsupp x h
      · exact (Finset.mem_sdiff.mp ha).1
      · exact (Finset.mem_sdiff.mp hb).1
    let M' : Finset α := Finset.univ.filter fun x ↦ ν'.val x ≠ x
    have hsub : M ⊆ M' := fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmv' x).mpr (Or.inl (Finset.mem_filter.mp hx).2)⟩
    have haM' : a ∈ M' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmv' a).mpr (Or.inr (Or.inl rfl))⟩
    have haM : a ∉ M := (Finset.mem_sdiff.mp ha).2
    have hlt : M.card < M'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ haM (heq ▸ haM')⟩)
    have hsc := score_lt_of_ssubset R M M' hsub hlt
    exact absurd (hmax ν' hacc' hsupp') (not_le.mpr hsc)
  -- Helper: no augmenting path of length 3 between `v₀` and `u₀`.
  have hno_aug : ∀ x ∈ M, ¬(G.Adj v₀ x ∧ G.Adj u₀ (ν.val x)) := by
    intro x hx ⟨hv₀x, hu₀y⟩
    have hxmv : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
    let ν' := augmentPath3ED5 ν v₀ u₀ x hv₀_ne hfv₀ hfu₀ hxmv
    obtain ⟨hacc', hmv'⟩ := augmentPath3ED5_spec ν v₀ u₀ x hv₀_ne hfv₀ hfu₀ hxmv hacc hv₀x hu₀y
    have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ U := by
      intro z hz
      rcases (hmv' z).mp hz with h | rfl | rfl
      · exact hsupp z h
      · exact hv₀U
      · exact hu₀U
    let M' : Finset α := Finset.univ.filter fun z ↦ ν'.val z ≠ z
    have hsub : M ⊆ M' := fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmv' z).mpr (Or.inl (Finset.mem_filter.mp hz).2)⟩
    have huM' : u₀ ∈ M' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmv' u₀).mpr (Or.inr (Or.inr rfl))⟩
    have huM : u₀ ∉ M := (Finset.mem_sdiff.mp hu₀F).2
    have hlt : M.card < M'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ huM (heq ▸ huM')⟩)
    have hsc := score_lt_of_ssubset R M M' hsub hlt
    exact absurd (hmax ν' hacc' hsupp') (not_le.mpr hsc)
  -- All `U`-neighbors of `u₀` and `v₀` lie in `M`.
  have hNu₀ : G.neighborFinset u₀ ∩ U ⊆ M := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hnb, hwU⟩
    by_contra hwM
    exact hF_indep u₀ hu₀F w (Finset.mem_sdiff.mpr ⟨hwU, hwM⟩) ((SimpleGraph.mem_neighborFinset G _ _).mp hnb)
  have hNv₀ : G.neighborFinset v₀ ∩ U ⊆ M := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hnb, hwU⟩
    by_contra hwM
    exact hF_indep v₀ hv₀F w (Finset.mem_sdiff.mpr ⟨hwU, hwM⟩) ((SimpleGraph.mem_neighborFinset G _ _).mp hnb)
  have hM_ge : U.card - 4 ≤ M.card := le_trans (hdegR u₀ hu₀R) (Finset.card_le_card hNu₀)
  -- Since `F.card` is even and `2 ≤ F.card ≤ 4`, either `F.card = 4` or `F.card = 2`.
  have hF_cases : F.card = 4 ∨ F.card = 2 := by
    obtain ⟨c, hc⟩ := hFeven; omega
  rcases hF_cases with hF4 | hF2
  · -- `M.card = U.card - 4`, so `N(u₀) ∩ U = M`. Any neighbor of `v₀` in `M` gives an augmenting path!
    have hNu₀_eq : G.neighborFinset u₀ ∩ U = M :=
      Finset.eq_of_subset_of_card_le hNu₀ (by have := hdegR u₀ hu₀R; omega)
    have hNv₀_pos : (G.neighborFinset v₀ ∩ U).Nonempty :=
      Finset.card_pos.mp (by have := hdegU v₀ hv₀U; omega)
    obtain ⟨x, hx⟩ := hNv₀_pos
    have hxM : x ∈ M := hNv₀ hx
    have hv₀x : G.Adj v₀ x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1
    have hνxM : ν.val x ∈ M := by
      rw [Finset.mem_filter] at hxM ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ hxM.2 ?_⟩
      have := ν.2 x; rw [h] at this; exact this
    have hνx_nb : ν.val x ∈ G.neighborFinset u₀ ∩ U := hNu₀_eq.symm ▸ hνxM
    have hu₀y : G.Adj u₀ (ν.val x) := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hνx_nb).1
    exact hno_aug x hxM ⟨hv₀x, hu₀y⟩
  · -- `M.card = U.card - 2`. Let `A₁ = N(u₀) ∩ U ⊆ M` and `A₂ = ν(N(v₀) ∩ U) ⊆ M`.
    let A₁ : Finset α := G.neighborFinset u₀ ∩ U
    let A₂ : Finset α := (G.neighborFinset v₀ ∩ U).image ν.val
    have hA₂_sub : A₂ ⊆ M := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hxM := hNv₀ hx
      rw [Finset.mem_filter] at hxM ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ hxM.2 ?_⟩
      have := ν.2 x; rw [h] at this; exact this
    have hA₂_card : A₂.card = (G.neighborFinset v₀ ∩ U).card :=
      Finset.card_image_of_injective _ ν.val.injective
    have hunion : (A₁ ∪ A₂).card ≤ M.card :=
      Finset.card_le_card (Finset.union_subset hNu₀ hA₂_sub)
    have hadd := Finset.card_union_add_card_inter A₁ A₂
    have h1 : U.card - 4 ≤ A₁.card := hdegR u₀ hu₀R
    have h2 : U.card - 5 ≤ A₂.card := hA₂_card ▸ hdegU v₀ hv₀U
    have hinter_pos : 0 < (A₁ ∩ A₂).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hinter_pos
    have hy1 : y ∈ A₁ := (Finset.mem_inter.mp hy).1
    have hy2 : y ∈ A₂ := (Finset.mem_inter.mp hy).2
    obtain ⟨x, hx, hνx_eq⟩ := Finset.mem_image.mp hy2
    have hxM : x ∈ M := hNv₀ hx
    have hv₀x : G.Adj v₀ x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1
    have hu₀y : G.Adj u₀ (ν.val x) := hνx_eq ▸ (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy1).1
    exact hno_aug x hxM ⟨hv₀x, hu₀y⟩

/-- Build a 2-edge matching `{(a₁, b₁), (a₂, b₂)}` on four pairwise distinct vertices. -/
private def mkTwoEdgesED5 [DecidableEq α] (a₁ b₁ a₂ b₂ : α)
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h34 : a₂ ≠ b₂) : Matching α := by
  let f : α → α := fun z ↦
    if z = a₁ then b₁ else if z = b₁ then a₁
    else if z = a₂ then b₂ else if z = b₂ then a₂ else z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases h1 : z = a₁; · subst h1; simp [f, h12.symm]
    by_cases h2 : z = b₁; · subst h2; simp [f]
    by_cases h3 : z = a₂; · subst h3; simp [f, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    by_cases h4 : z = b₂; · subst h4; simp [f, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    simp [f, h1, h2, h3, h4]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- Build a 3-edge matching `{(a₁, b₁), (a₂, b₂), (a₃, b₃)}` on six pairwise distinct vertices. -/
private def mkThreeEdgesED5 [DecidableEq α] (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (h12 : a₁ ≠ b₁) (h13 : a₁ ≠ a₂) (h14 : a₁ ≠ b₂) (h15 : a₁ ≠ a₃) (h16 : a₁ ≠ b₃)
    (h23 : b₁ ≠ a₂) (h24 : b₁ ≠ b₂) (h25 : b₁ ≠ a₃) (h26 : b₁ ≠ b₃)
    (h34 : a₂ ≠ b₂) (h35 : a₂ ≠ a₃) (h36 : a₂ ≠ b₃)
    (h45 : b₂ ≠ a₃) (h46 : b₂ ≠ b₃) (h56 : a₃ ≠ b₃) : Matching α := by
  let f : α → α := fun z ↦
    if z = a₁ then b₁ else if z = b₁ then a₁
    else if z = a₂ then b₂ else if z = b₂ then a₂
    else if z = a₃ then b₃ else if z = b₃ then a₃ else z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases h1 : z = a₁; · subst h1; simp [f, h12.symm]
    by_cases h2 : z = b₁; · subst h2; simp [f]
    by_cases h3 : z = a₂; · subst h3; simp [f, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    by_cases h4 : z = b₂; · subst h4; simp [f, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    by_cases h5 : z = a₃; · subst h5; simp [f, h15.symm, h25.symm, h35.symm, h45.symm, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm]
    by_cases h6 : z = b₃; · subst h6; simp [f, h15.symm, h25.symm, h35.symm, h45.symm, h16.symm, h26.symm, h36.symm, h46.symm, h56.symm]
    simp [f, h1, h2, h3, h4, h5, h6]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- 6-vertex structural dichotomy: if `|U| = 6`, every `v ∈ U` has degree `≥ 1` in `U`,
every `u ∈ R ⊆ U` has degree `≥ 2` in `U`, and `G[U]` contains no triangle in `R` together
with a fourth vertex non-adjacent to all three, then either `G[U]` has a matching covering `R`,
or `U` admits a vertex cover `A ⊆ U` with `B = U \ A` independent and `|A| ≤ |N_B(a)|` for all `a ∈ A`. -/
private lemma even_six_case [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {U R : Finset α} (hRU : R ⊆ U) (h6 : U.card = 6)
    (hdegU : ∀ v ∈ U, 1 ≤ (G.neighborFinset v ∩ U).card)
    (hdegR : ∀ u ∈ R, 2 ≤ (G.neighborFinset u ∩ U).card)
    (hno_claw : ∀ a b c d : α, a ∈ R → b ∈ R → c ∈ R → d ∈ U →
      G.Adj a b → G.Adj b c → G.Adj a c → ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧ (∀ u ∈ R, ν.val u ≠ u)) ∨
    (∃ A : Finset α, A ⊆ U ∧
      (∀ u ∈ U \ A, ∀ v ∈ U \ A, ¬G.Adj u v) ∧
      (∀ a ∈ A, A.card ≤ (G.neighborFinset a ∩ (U \ A)).card)) := by
  classical
  obtain ⟨ν, hacc, hsupp, hmax⟩ := exists_lex_max_matching (G := G) U R
  by_cases hcov : ∀ u ∈ R, ν.val u ≠ u
  · exact Or.inl ⟨ν, hacc, hsupp, hcov⟩
  push_neg at hcov
  obtain ⟨u₀, hu₀R, hfu₀⟩ := hcov
  have hu₀U : u₀ ∈ U := hRU hu₀R
  let M : Finset α := Finset.univ.filter fun x ↦ ν.val x ≠ x
  have hMU : M ⊆ U := fun x hx ↦ hsupp x (Finset.mem_filter.mp hx).2
  have hMeven : 2 ∣ M.card := even_card_moved ν
  let F : Finset α := U \ M
  have hFcard : F.card + M.card = 6 := by
    have h1 : F.card + M.card = U.card := Finset.card_sdiff_add_card_eq_card hMU
    omega
  have hu₀F : u₀ ∈ F := Finset.mem_sdiff.mpr ⟨hu₀U, fun h ↦ (Finset.mem_filter.mp h).2 hfu₀⟩
  have hF_indep : ∀ a ∈ F, ∀ b ∈ F, ¬G.Adj a b := by
    intro a ha b hb hab
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hfa : ν.val a = a := by
      by_contra hmv; exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
    have hfb : ν.val b = b := by
      by_contra hmv; exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
    let ν' := addEdgeED5 ν a b hfa hfb
    obtain ⟨hacc', hmv'⟩ := addEdgeED5_spec ν a b hab_ne hfa hfb hacc hab
    have hsupp' : ∀ x, ν'.val x ≠ x → x ∈ U := by
      intro x hx
      rcases (hmv' x).mp hx with h | rfl | rfl
      · exact hsupp x h
      · exact (Finset.mem_sdiff.mp ha).1
      · exact (Finset.mem_sdiff.mp hb).1
    let M' : Finset α := Finset.univ.filter fun x ↦ ν'.val x ≠ x
    have hsub : M ⊆ M' := fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmv' x).mpr (Or.inl (Finset.mem_filter.mp hx).2)⟩
    have haM' : a ∈ M' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmv' a).mpr (Or.inr (Or.inl rfl))⟩
    have haM : a ∉ M := (Finset.mem_sdiff.mp ha).2
    have hlt : M.card < M'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ haM (heq ▸ haM')⟩)
    exact absurd (hmax ν' hacc' hsupp') (not_le.mpr (score_lt_of_ssubset R M M' hsub hlt))
  have hNu₀ : G.neighborFinset u₀ ∩ U ⊆ M := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hnb, hwU⟩
    by_contra hwM
    exact hF_indep u₀ hu₀F w (Finset.mem_sdiff.mpr ⟨hwU, hwM⟩) ((SimpleGraph.mem_neighborFinset G _ _).mp hnb)
  have hM_ge2 : 2 ≤ M.card := le_trans (hdegR u₀ hu₀R) (Finset.card_le_card hNu₀)
  have hF_ge2 : 2 ≤ F.card := by
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨u₀, hu₀F⟩
    obtain ⟨b, hb⟩ := hMeven
    have hF6 : F.card + M.card = 6 := hFcard
    omega
  obtain ⟨v₀, hv₀F, hv₀_ne⟩ : ∃ v₀ ∈ F, v₀ ≠ u₀ := by
    have : (F.erase u₀).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu₀F]; omega)
    obtain ⟨v₀, hv₀⟩ := this
    exact ⟨v₀, (Finset.mem_erase.mp hv₀).2, (Finset.mem_erase.mp hv₀).1⟩
  have hv₀U : v₀ ∈ U := (Finset.mem_sdiff.mp hv₀F).1
  have hfv₀ : ν.val v₀ = v₀ := by
    by_contra hmv; exact (Finset.mem_sdiff.mp hv₀F).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩)
  have hNv₀ : G.neighborFinset v₀ ∩ U ⊆ M := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hnb, hwU⟩
    by_contra hwM
    exact hF_indep v₀ hv₀F w (Finset.mem_sdiff.mpr ⟨hwU, hwM⟩) ((SimpleGraph.mem_neighborFinset G _ _).mp hnb)
  have hno_aug : ∀ x ∈ M, ¬(G.Adj v₀ x ∧ G.Adj u₀ (ν.val x)) := by
    intro x hx ⟨hv₀x, hu₀y⟩
    have hxmv : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
    let ν' := augmentPath3ED5 ν v₀ u₀ x hv₀_ne hfv₀ hfu₀ hxmv
    obtain ⟨hacc', hmv'⟩ := augmentPath3ED5_spec ν v₀ u₀ x hv₀_ne hfv₀ hfu₀ hxmv hacc hv₀x hu₀y
    have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ U := by
      intro z hz
      rcases (hmv' z).mp hz with h | rfl | rfl
      · exact hsupp z h
      · exact hv₀U
      · exact hu₀U
    let M' : Finset α := Finset.univ.filter fun z ↦ ν'.val z ≠ z
    have hsub : M ⊆ M' := fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmv' z).mpr (Or.inl (Finset.mem_filter.mp hz).2)⟩
    have huM' : u₀ ∈ M' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmv' u₀).mpr (Or.inr (Or.inr rfl))⟩
    have huM : u₀ ∉ M := (Finset.mem_sdiff.mp hu₀F).2
    have hlt : M.card < M'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq ↦ huM (heq ▸ huM')⟩)
    exact absurd (hmax ν' hacc' hsupp') (not_le.mpr (score_lt_of_ssubset R M M' hsub hlt))
  have hM_cases : M.card = 2 ∨ M.card = 4 := by
    obtain ⟨b, hb⟩ := hMeven; omega
  rcases hM_cases with hM2 | hM4
  · -- `|M| = 2`: `N(u₀) ∩ U = M`, and `v₀` has a neighbor in `M`, giving an augmenting path!
    have hNu₀_eq : G.neighborFinset u₀ ∩ U = M :=
      Finset.eq_of_subset_of_card_le hNu₀ (by have := hdegR u₀ hu₀R; omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hdegU v₀ hv₀U; omega : 0 < (G.neighborFinset v₀ ∩ U).card)
    have hxM : x ∈ M := hNv₀ hx
    have hv₀x : G.Adj v₀ x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1
    have hνxM : ν.val x ∈ M := by
      rw [Finset.mem_filter] at hxM ⊢
      refine ⟨Finset.mem_univ _, fun h ↦ hxM.2 ?_⟩
      have := ν.2 x; rw [h] at this; exact this
    have hu₀y : G.Adj u₀ (ν.val x) :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (hNu₀_eq.symm ▸ hνxM)).1
    exact absurd ⟨hv₀x, hu₀y⟩ (hno_aug x hxM)
  · -- `|M| = 4`, `F = {u₀, v₀}`.
    -- Helper: if `u₀` is adjacent to `ν x` for `x ∈ M`, then `x ∈ R` (otherwise swap increases `|M ∩ R|`).
    have hswap_R : ∀ x ∈ M, G.Adj u₀ (ν.val x) → x ∈ R := by
      intro x hx hu₀y
      by_contra hxR
      have hxmv : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
      let ν' := swapOneEdgeED5 ν u₀ x hfu₀ hxmv
      obtain ⟨hacc', hmv'⟩ := swapOneEdgeED5_spec ν u₀ x hfu₀ hxmv hacc hu₀y
      have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ U := by
        intro z hz
        rcases (hmv' z).mp hz with ⟨h, _⟩ | rfl
        · exact hsupp z h
        · exact hu₀U
      let M' : Finset α := Finset.univ.filter fun z ↦ ν'.val z ≠ z
      have hM'eq : M' = insert u₀ (M.erase x) := by
        ext z
        simp only [M', M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        rw [hmv' z]; tauto
      have hu₀M : u₀ ∉ M := (Finset.mem_sdiff.mp hu₀F).2
      have hcardM' : M'.card = M.card := by
        rw [hM'eq, Finset.card_insert_of_notMem (fun h ↦ hu₀M (Finset.mem_erase.mp h).2),
          Finset.card_erase_add_one hx]
      have hR_eq : M' ∩ R = insert u₀ (M ∩ R) := by
        ext z
        simp only [hM'eq, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzM⟩, hzR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzM, hzR⟩
        · rintro (rfl | ⟨hzM, hzR⟩)
          · exact ⟨Or.inl rfl, hu₀R⟩
          · exact ⟨Or.inr ⟨fun h ↦ hxR (h ▸ hzR), hzM⟩, hzR⟩
      have hcardR' : (M' ∩ R).card = (M ∩ R).card + 1 := by
        rw [hR_eq, Finset.card_insert_of_notMem (fun h ↦ hu₀M (Finset.mem_inter.mp h).1)]
      have hsc : (M ∩ R).card * (Fintype.card α + 1) + M.card <
          (M' ∩ R).card * (Fintype.card α + 1) + M'.card := by
        rw [hcardR', hcardM', Nat.add_mul, one_mul]; omega
      exact absurd (hmax ν' hacc' hsupp') (not_le.mpr hsc)
    by_cases hboth : ∃ x ∈ M, G.Adj u₀ x ∧ G.Adj u₀ (ν.val x)
    · -- Subcase 3a: `{u₀, x, ν x}` is a triangle in `R` and `v₀` is non-adjacent to all three!
      obtain ⟨x, hxM, hu₀x, hu₀y⟩ := hboth
      have hxmv : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
      have hνxM : ν.val x ∈ M := by
        rw [Finset.mem_filter] at hxM ⊢
        refine ⟨Finset.mem_univ _, fun h ↦ hxM.2 ?_⟩
        have := ν.2 x; rw [h] at this; exact this
      have hxR : x ∈ R := hswap_R x hxM hu₀y
      have hyR : ν.val x ∈ R := hswap_R (ν.val x) hνxM (by rw [ν.2 x]; exact hu₀x)
      have hxy : G.Adj x (ν.val x) := (hacc x).resolve_left hxmv
      have hv₀u₀ : ¬G.Adj v₀ u₀ := hF_indep v₀ hv₀F u₀ hu₀F
      have hv₀x : ¬G.Adj v₀ x := fun h ↦ hno_aug x hxM ⟨h, hu₀y⟩
      have hv₀y : ¬G.Adj v₀ (ν.val x) := fun h ↦ hno_aug (ν.val x) hνxM ⟨h, by rw [ν.2 x]; exact hu₀x⟩
      exact absurd (hno_claw u₀ x (ν.val x) v₀ hu₀R hxR hyR hv₀U hu₀x hxy hu₀y hv₀u₀ hv₀x hv₀y) id
    · -- Subcase 3b: `u₀` has at most 1 neighbor on each of the 2 matched edges `{x₁, y₁}` and `{x₂, y₂}`.
      push_neg at hboth
      obtain ⟨x₁, hx₁_nb⟩ := Finset.card_pos.mp (by have := hdegR u₀ hu₀R; omega : 0 < (G.neighborFinset u₀ ∩ U).card)
      have hx₁M : x₁ ∈ M := hNu₀ hx₁_nb
      have hu₀x₁ : G.Adj u₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx₁_nb).1
      let y₁ := ν.val x₁
      have hx₁_mv : y₁ ≠ x₁ := (Finset.mem_filter.mp hx₁M).2
      have hy₁M : y₁ ∈ M := by
        rw [Finset.mem_filter] at hx₁M ⊢
        refine ⟨Finset.mem_univ _, fun h ↦ hx₁M.2 ?_⟩
        have := ν.2 x₁; rw [h] at this; exact this
      have hu₀y₁ : ¬G.Adj u₀ y₁ := hboth x₁ hx₁M hu₀x₁
      obtain ⟨x₂, hx₂_e⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hx₁_nb]; have := hdegR u₀ hu₀R; omega :
        0 < ((G.neighborFinset u₀ ∩ U).erase x₁).card)
      have hx₂_ne_x₁ : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_e).1
      have hx₂_nb : x₂ ∈ G.neighborFinset u₀ ∩ U := (Finset.mem_erase.mp hx₂_e).2
      have hx₂M : x₂ ∈ M := hNu₀ hx₂_nb
      have hu₀x₂ : G.Adj u₀ x₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx₂_nb).1
      have hx₂_ne_y₁ : x₂ ≠ y₁ := fun h ↦ hu₀y₁ (h ▸ hu₀x₂)
      let y₂ := ν.val x₂
      have hx₂_mv : y₂ ≠ x₂ := (Finset.mem_filter.mp hx₂M).2
      have hy₂M : y₂ ∈ M := by
        rw [Finset.mem_filter] at hx₂M ⊢
        refine ⟨Finset.mem_univ _, fun h ↦ hx₂M.2 ?_⟩
        have := ν.2 x₂; rw [h] at this; exact this
      have hu₀y₂ : ¬G.Adj u₀ y₂ := hboth x₂ hx₂M hu₀x₂
      have hy₂_ne_x₁ : y₂ ≠ x₁ := fun h ↦ hx₂_ne_y₁ (by
        have h1 : ν.val y₂ = x₂ := ν.2 x₂
        rw [h] at h1; exact h1.symm)
      have hy₂_ne_y₁ : y₂ ≠ y₁ := fun h ↦ hx₂_ne_x₁ (ν.val.injective h)
      -- Establish pairwise distinctness of `{u₀, v₀, x₁, y₁, x₂, y₂}` and that it equals `U`.
      have hu₀_ne_M : ∀ z ∈ M, u₀ ≠ z := fun z hz h ↦ (Finset.mem_sdiff.mp hu₀F).2 (h ▸ hz)
      have hv₀_ne_M : ∀ z ∈ M, v₀ ≠ z := fun z hz h ↦ (Finset.mem_sdiff.mp hv₀F).2 (h ▸ hz)
      have hM_eq : ({x₁, y₁, x₂, y₂} : Finset α) = M := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · omega
          · simp [hx₂_mv.symm]
          · simp [hx₂_ne_y₁.symm, hy₂_ne_y₁.symm]
          · simp [hx₁_mv.symm, hx₂_ne_x₁.symm, hy₂_ne_x₁.symm]
      have hF_eq : ({u₀, v₀} : Finset α) = F := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hv₀_ne.symm]; omega
      have hv₀y₁ : ¬G.Adj v₀ y₁ := fun h ↦ hno_aug y₁ hy₁M ⟨h, by simp only [y₁, ν.2 x₁]; exact hu₀x₁⟩
      have hv₀y₂ : ¬G.Adj v₀ y₂ := fun h ↦ hno_aug y₂ hy₂M ⟨h, by simp only [y₂, ν.2 x₂]; exact hu₀x₂⟩
      have hv₀_adj : G.Adj v₀ x₁ ∨ G.Adj v₀ x₂ := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdegU v₀ hv₀U; omega : 0 < (G.neighborFinset v₀ ∩ U).card)
        have hwM : w ∈ M := hNv₀ hw
        have hv₀w : G.Adj v₀ w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1
        rw [← hM_eq] at hwM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with rfl | rfl | rfl | rfl
        · exact Or.inl hv₀w
        · exact absurd hv₀w hv₀y₁
        · exact Or.inr hv₀w
        · exact absurd hv₀w hv₀y₂
      by_cases hy₁y₂ : G.Adj y₁ y₂
      · -- Perfect matching of all 6 vertices of `U`!
        have hu₀_ne_v₀ : u₀ ≠ v₀ := hv₀_ne.symm
        have hu₀_ne_x₁ : u₀ ≠ x₁ := hu₀_ne_M x₁ hx₁M
        have hu₀_ne_y₁ : u₀ ≠ y₁ := hu₀_ne_M y₁ hy₁M
        have hu₀_ne_x₂ : u₀ ≠ x₂ := hu₀_ne_M x₂ hx₂M
        have hu₀_ne_y₂ : u₀ ≠ y₂ := hu₀_ne_M y₂ hy₂M
        have hv₀_ne_x₁ : v₀ ≠ x₁ := hv₀_ne_M x₁ hx₁M
        have hv₀_ne_y₁ : v₀ ≠ y₁ := hv₀_ne_M y₁ hy₁M
        have hv₀_ne_x₂ : v₀ ≠ x₂ := hv₀_ne_M x₂ hx₂M
        have hv₀_ne_y₂ : v₀ ≠ y₂ := hv₀_ne_M y₂ hy₂M
        have hy₁_ne_y₂ : y₁ ≠ y₂ := hy₂_ne_y₁.symm
        have hx₁_ne_x₂ : x₁ ≠ x₂ := hx₂_ne_x₁.symm
        have hx₁_ne_y₁ : x₁ ≠ y₁ := hx₁_mv.symm
        have hx₁_ne_y₂ : x₁ ≠ y₂ := hy₂_ne_x₁.symm
        have hx₂_ne_y₂ : x₂ ≠ y₂ := hx₂_mv.symm
        have hy₁_ne_x₂ : y₁ ≠ x₂ := hx₂_ne_y₁.symm
        rcases hv₀_adj with hv₀x₁ | hv₀x₂
        · let νpm := mkThreeEdgesED5 v₀ x₁ u₀ x₂ y₁ y₂
            hv₀_ne_x₁ hv₀_ne hv₀_ne_x₂ hv₀_ne_y₁ hv₀_ne_y₂
            hu₀_ne_x₁.symm hx₁_ne_x₂ hx₁_ne_y₁ hx₁_ne_y₂
            hu₀_ne_x₂ hu₀_ne_y₁ hu₀_ne_y₂ hy₁_ne_x₂.symm hx₂_ne_y₂ hy₁_ne_y₂
          refine Or.inl ⟨νpm, ?_, ?_, ?_⟩
          · intro z
            by_cases h1 : z = v₀; · subst h1; right; simp [νpm, mkThreeEdgesED5, hv₀x₁]
            by_cases h2 : z = x₁; · subst h2; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_x₁.symm, hv₀x₁.symm]
            by_cases h3 : z = u₀; · subst h3; right; simp [νpm, mkThreeEdgesED5, hu₀_ne_v₀, hu₀_ne_x₁, hu₀x₂]
            by_cases h4 : z = x₂; · subst h4; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_x₂.symm, hx₂_ne_x₁, hu₀_ne_x₂.symm, hu₀x₂.symm]
            by_cases h5 : z = y₁; · subst h5; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_y₁.symm, hx₁_mv, hu₀_ne_y₁.symm, hy₁_ne_x₂, hy₁y₂]
            by_cases h6 : z = y₂; · subst h6; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_y₂.symm, hy₂_ne_x₁, hu₀_ne_y₂.symm, hx₂_mv, hy₂_ne_y₁, hy₁y₂.symm]
            left; simp [νpm, mkThreeEdgesED5, h1, h2, h3, h4, h5, h6]
          · intro z hz
            by_cases h1 : z = v₀; · exact h1 ▸ hv₀U
            by_cases h2 : z = x₁; · exact h2 ▸ hMU hx₁M
            by_cases h3 : z = u₀; · exact h3 ▸ hu₀U
            by_cases h4 : z = x₂; · exact h4 ▸ hMU hx₂M
            by_cases h5 : z = y₁; · exact h5 ▸ hMU hy₁M
            by_cases h6 : z = y₂; · exact h6 ▸ hMU hy₂M
            exact absurd (by simp [νpm, mkThreeEdgesED5, h1, h2, h3, h4, h5, h6]) hz
          · intro z hz
            have hzU : z ∈ U := hRU hz
            by_cases hzM : z ∈ M
            · rw [← hM_eq] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
              rcases hzM with rfl | rfl | rfl | rfl
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₁, hv₀_ne_x₁.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_y₁.symm, hx₁_mv, hu₀_ne_y₁.symm, hy₁_ne_x₂, hy₂_ne_y₁]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₂.symm, hx₂_ne_x₁, hu₀_ne_x₂, hu₀_ne_x₂.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_y₂.symm, hy₂_ne_x₁, hu₀_ne_y₂.symm, hx₂_mv, hy₂_ne_y₁, hy₁_ne_y₂]
            · have hzF : z ∈ F := Finset.mem_sdiff.mpr ⟨hzU, hzM⟩
              rw [← hF_eq] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
              rcases hzF with rfl | rfl
              · simp [νpm, mkThreeEdgesED5, hu₀_ne_v₀, hu₀_ne_x₁, hu₀_ne_x₂.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₁.symm]
        · let νpm := mkThreeEdgesED5 v₀ x₂ u₀ x₁ y₁ y₂
            hv₀_ne_x₂ hv₀_ne hv₀_ne_x₁ hv₀_ne_y₁ hv₀_ne_y₂
            hu₀_ne_x₂.symm hx₂_ne_x₁ hy₁_ne_x₂.symm hx₂_ne_y₂
            hu₀_ne_x₁ hu₀_ne_y₁ hu₀_ne_y₂ hx₁_ne_y₁ hx₁_ne_y₂ hy₁_ne_y₂
          refine Or.inl ⟨νpm, ?_, ?_, ?_⟩
          · intro z
            by_cases h1 : z = v₀; · subst h1; right; simp [νpm, mkThreeEdgesED5, hv₀x₂]
            by_cases h2 : z = x₂; · subst h2; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_x₂.symm, hv₀x₂.symm]
            by_cases h3 : z = u₀; · subst h3; right; simp [νpm, mkThreeEdgesED5, hu₀_ne_v₀, hu₀_ne_x₂, hu₀x₁]
            by_cases h4 : z = x₁; · subst h4; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_x₁.symm, hx₁_ne_x₂, hu₀_ne_x₁.symm, hu₀x₁.symm]
            by_cases h5 : z = y₁; · subst h5; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_y₁.symm, hy₁_ne_x₂, hu₀_ne_y₁.symm, hx₁_mv, hy₁y₂]
            by_cases h6 : z = y₂; · subst h6; right; simp [νpm, mkThreeEdgesED5, hv₀_ne_y₂.symm, hx₂_mv, hu₀_ne_y₂.symm, hy₂_ne_x₁, hy₂_ne_y₁, hy₁y₂.symm]
            left; simp [νpm, mkThreeEdgesED5, h1, h2, h3, h4, h5, h6]
          · intro z hz
            by_cases h1 : z = v₀; · exact h1 ▸ hv₀U
            by_cases h2 : z = x₂; · exact h2 ▸ hMU hx₂M
            by_cases h3 : z = u₀; · exact h3 ▸ hu₀U
            by_cases h4 : z = x₁; · exact h4 ▸ hMU hx₁M
            by_cases h5 : z = y₁; · exact h5 ▸ hMU hy₁M
            by_cases h6 : z = y₂; · exact h6 ▸ hMU hy₂M
            exact absurd (by simp [νpm, mkThreeEdgesED5, h1, h2, h3, h4, h5, h6]) hz
          · intro z hz
            have hzU : z ∈ U := hRU hz
            by_cases hzM : z ∈ M
            · rw [← hM_eq] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
              rcases hzM with rfl | rfl | rfl | rfl
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₁.symm, hx₁_ne_x₂, hu₀_ne_x₁, hu₀_ne_x₁.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_y₁.symm, hy₁_ne_x₂, hu₀_ne_y₁.symm, hx₁_mv, hy₂_ne_y₁]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₂, hv₀_ne_x₂.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_y₂.symm, hx₂_mv, hu₀_ne_y₂.symm, hy₂_ne_x₁, hy₂_ne_y₁, hy₁_ne_y₂]
            · have hzF : z ∈ F := Finset.mem_sdiff.mpr ⟨hzU, hzM⟩
              rw [← hF_eq] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
              rcases hzF with rfl | rfl
              · simp [νpm, mkThreeEdgesED5, hu₀_ne_v₀, hu₀_ne_x₂, hu₀_ne_x₁.symm]
              · simp [νpm, mkThreeEdgesED5, hv₀_ne_x₂.symm]
      · -- `¬G.Adj y₁ y₂`: `A = {x₁, x₂}` has `B = U \ A = {u₀, v₀, y₁, y₂}` independent and `|N_B(xᵢ)| ≥ 2`!
        let A : Finset α := {x₁, x₂}
        have hAU : A ⊆ U := by
          intro z hz
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hMU hx₁M
          · exact hMU hx₂M
        have hB_mem : ∀ z ∈ U \ A, z = u₀ ∨ z = v₀ ∨ z = y₁ ∨ z = y₂ := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzU, hzA⟩
          have hz1 : z ≠ x₁ := fun h ↦ hzA (by simp [A, h])
          have hz2 : z ≠ x₂ := fun h ↦ hzA (by simp [A, h])
          by_cases hzM : z ∈ M
          · rw [← hM_eq] at hzM; simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
            rcases hzM with rfl | rfl | rfl | rfl
            · exact absurd rfl hz1
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd rfl hz2
            · exact Or.inr (Or.inr (Or.inr rfl))
          · have hzF : z ∈ F := Finset.mem_sdiff.mpr ⟨hzU, hzM⟩
            rw [← hF_eq] at hzF; simp only [Finset.mem_insert, Finset.mem_singleton] at hzF
            rcases hzF with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        have hu₀v₀ : ¬G.Adj u₀ v₀ := hF_indep u₀ hu₀F v₀ hv₀F
        have hu₀_ne_x₁ : u₀ ≠ x₁ := hu₀_ne_M x₁ hx₁M
        have hu₀_ne_x₂ : u₀ ≠ x₂ := hu₀_ne_M x₂ hx₂M
        have hx₁_y₁ : G.Adj x₁ y₁ := (hacc x₁).resolve_left hx₁_mv
        have hx₂_y₂ : G.Adj x₂ y₂ := (hacc x₂).resolve_left hx₂_mv
        refine Or.inr ⟨A, hAU, ?_, ?_⟩
        · intro a ha b hb hab
          rcases hB_mem a ha with rfl | rfl | rfl | rfl <;>
            rcases hB_mem b hb with rfl | rfl | rfl | rfl
          · exact G.loopless _ hab
          · exact hu₀v₀ hab
          · exact hu₀y₁ hab
          · exact hu₀y₂ hab
          · exact hu₀v₀ hab.symm
          · exact G.loopless _ hab
          · exact hv₀y₁ hab
          · exact hv₀y₂ hab
          · exact hu₀y₁ hab.symm
          · exact hv₀y₁ hab.symm
          · exact G.loopless _ hab
          · exact hy₁y₂ hab
          · exact hu₀y₂ hab.symm
          · exact hv₀y₂ hab.symm
          · exact hy₁y₂ hab.symm
          · exact G.loopless _ hab
        · intro a ha
          have hAcard : A.card = 2 := Finset.card_pair hx₂_ne_x₁.symm
          rw [hAcard]
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha1 | ha2
          · rw [ha1]
            have hsub : ({u₀, y₁} : Finset α) ⊆ G.neighborFinset x₁ ∩ (U \ A) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu₀x₁.symm,
                  Finset.mem_sdiff.mpr ⟨hu₀U, by simp [A, hu₀_ne_x₁, hu₀_ne_x₂]⟩⟩
              · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hx₁_y₁,
                  Finset.mem_sdiff.mpr ⟨hMU hy₁M, by simp [A, hx₁_mv, hx₂_ne_y₁.symm]⟩⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair (hu₀_ne_M y₁ hy₁M)] at h2
            exact h2
          · rw [ha2]
            have hsub : ({u₀, y₂} : Finset α) ⊆ G.neighborFinset x₂ ∩ (U \ A) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu₀x₂.symm,
                  Finset.mem_sdiff.mpr ⟨hu₀U, by simp [A, hu₀_ne_x₁, hu₀_ne_x₂]⟩⟩
              · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hx₂_y₂,
                  Finset.mem_sdiff.mpr ⟨hMU hy₂M, by simp [A, hy₂_ne_x₁, hx₂_mv]⟩⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair (hu₀_ne_M y₂ hy₂M)] at h2
            exact h2

omit [Fintype α] in
/-- 4-vertex structural dichotomy: if `|U| = 4` and `G[U]` contains no triangle in `R ⊆ U`
together with a fourth vertex non-adjacent to all three, then either `G[U]` admits a matching
covering every `u ∈ R` that has a neighbor in `U`, or `G[U]` is bipartite. -/
private lemma even_four_case [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {U R : Finset α} (hRU : R ⊆ U) (h4 : U.card = 4)
    (hno_claw : ∀ a b c d : α, a ∈ R → b ∈ R → c ∈ R → d ∈ U →
      G.Adj a b → G.Adj b c → G.Adj a c → ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧
      (∀ u ∈ R, (∃ v ∈ U, G.Adj u v) → ν.val u ≠ u)) ∨
    (∃ col : α → Bool, ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → col u ≠ col v) := by
  classical
  -- If `G[U]` has no edge, it is trivially bipartite.
  by_cases hedge : ∃ a ∈ U, ∃ b ∈ U, G.Adj a b
  · obtain ⟨a, haU, b, hbU, hab⟩ := hedge
    have hab_ne : a ≠ b := G.ne_of_adj hab
    let U2 := (U.erase a).erase b
    have hU2_card : U2.card = 2 := by
      have hb_e : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbU⟩
      have h1 : U2.card + 1 = (U.erase a).card := Finset.card_erase_add_one hb_e
      have h2 : (U.erase a).card + 1 = U.card := Finset.card_erase_add_one haU
      omega
    obtain ⟨c, d, hcd_ne, hU2_eq⟩ := Finset.card_eq_two.mp hU2_card
    have hcU2 : c ∈ U2 := hU2_eq.symm ▸ Finset.mem_insert_self c {d}
    have hdU2 : d ∈ U2 := hU2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcU2).2).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hcU2).1
    have hcU : c ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hcU2).2).2
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hdU2).2).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hdU2).1
    have hdU : d ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hdU2).2).2
    have hU_mem : ∀ z ∈ U, z = a ∨ z = b ∨ z = c ∨ z = d := by
      intro z hz
      by_cases hza : z = a; · exact Or.inl hza
      by_cases hzb : z = b; · exact Or.inr (Or.inl hzb)
      have hzU2 : z ∈ U2 := Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
      rw [hU2_eq] at hzU2; simp only [Finset.mem_insert, Finset.mem_singleton] at hzU2
      rcases hzU2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    -- Helper: any 2-edge matching on `{a, b, c, d}` covers all of `U`.
    have hpm : ∀ x₁ y₁ x₂ y₂ : α,
        x₁ ∈ U → y₁ ∈ U → x₂ ∈ U → y₂ ∈ U →
        x₁ ≠ y₁ → x₁ ≠ x₂ → x₁ ≠ y₂ → y₁ ≠ x₂ → y₁ ≠ y₂ → x₂ ≠ y₂ →
        G.Adj x₁ y₁ → G.Adj x₂ y₂ →
        ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ U) ∧
          (∀ u ∈ R, (∃ v ∈ U, G.Adj u v) → ν.val u ≠ u) := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h12 h13 h14 h23 h24 h34 he1 he2
      have hset : ({x₁, y₁, x₂, y₂} : Finset α) = U := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · omega
          · simp [h34]
          · simp [h23, h24]
          · simp [h12, h13, h14]
      let ν := mkTwoEdgesED5 x₁ y₁ x₂ y₂ h12 h13 h14 h23 h24 h34
      refine ⟨ν, ?_, ?_, ?_⟩
      · intro z
        by_cases h1 : z = x₁; · subst h1; right; simp [ν, mkTwoEdgesED5, he1]
        by_cases h2 : z = y₁; · subst h2; right; simp [ν, mkTwoEdgesED5, h12.symm, he1.symm]
        by_cases h3 : z = x₂; · subst h3; right; simp [ν, mkTwoEdgesED5, h13.symm, h23.symm, he2]
        by_cases h4 : z = y₂; · subst h4; right; simp [ν, mkTwoEdgesED5, h14.symm, h24.symm, h34.symm, he2.symm]
        left; simp [ν, mkTwoEdgesED5, h1, h2, h3, h4]
      · intro z hz
        by_cases h1 : z = x₁; · exact h1 ▸ hx₁
        by_cases h2 : z = y₁; · exact h2 ▸ hy₁
        by_cases h3 : z = x₂; · exact h3 ▸ hx₂
        by_cases h4 : z = y₂; · exact h4 ▸ hy₂
        exact absurd (by simp [ν, mkTwoEdgesED5, h1, h2, h3, h4]) hz
      · intro u hu _
        have huU := hRU hu
        rw [← hset] at huU; simp only [Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl | rfl | rfl
        · simp [ν, mkTwoEdgesED5, h12.symm]
        · simp [ν, mkTwoEdgesED5, h12, h12.symm]
        · simp [ν, mkTwoEdgesED5, h13.symm, h23.symm, h34.symm]
        · simp [ν, mkTwoEdgesED5, h14.symm, h24.symm, h34, h34.symm]
    -- Case 1: `G.Adj c d` gives a 2-edge matching `{(a, b), (c, d)}`.
    by_cases hcd : G.Adj c d
    · exact Or.inl (hpm a b c d haU hbU hcU hdU hab_ne hca.symm hda.symm hcb.symm hdb.symm hcd_ne hab hcd)
    -- Case 2: `G.Adj a c ∧ G.Adj b d` gives `{(a, c), (b, d)}`.
    by_cases hac_bd : G.Adj a c ∧ G.Adj b d
    · exact Or.inl (hpm a c b d haU hcU hbU hdU hca.symm hab_ne hda.symm hcb hcd_ne hdb.symm hac_bd.1 hac_bd.2)
    -- Case 3: `G.Adj a d ∧ G.Adj b c` gives `{(a, d), (b, c)}`.
    by_cases had_bc : G.Adj a d ∧ G.Adj b c
    · exact Or.inl (hpm a d b c haU hdU hbU hcU hda.symm hab_ne hca.symm hdb hcd_ne.symm hcb.symm had_bc.1 had_bc.2)
    -- Now check triangles `{a, b, c}` and `{a, b, d}`.
    by_cases htri_c : G.Adj a c ∧ G.Adj b c
    · -- `d` is isolated in `G[U]` (else `d ∼ a` gives `had_bc`, `d ∼ b` gives `hac_bd`, `d ∼ c` gives `hcd`).
      have hda_n : ¬G.Adj d a := fun h ↦ had_bc ⟨h.symm, htri_c.2⟩
      have hdb_n : ¬G.Adj d b := fun h ↦ hac_bd ⟨htri_c.1, h.symm⟩
      have hdc_n : ¬G.Adj d c := fun h ↦ hcd h.symm
      -- At least one of `{a, b, c}` is not in `R` (by `hno_claw`), so a single edge covers all `R`-vertices in `{a, b, c}`!
      have hnot_all_R : ¬(a ∈ R ∧ b ∈ R ∧ c ∈ R) :=
        fun ⟨haR, hbR, hcR⟩ ↦ hno_claw a b c d haR hbR hcR hdU hab htri_c.2 htri_c.1 hda_n hdb_n hdc_n
      have hd_iso : ¬∃ v ∈ U, G.Adj d v := by
        rintro ⟨v, hvU, hdv⟩
        rcases hU_mem v hvU with rfl | rfl | rfl | rfl
        · exact hda_n hdv
        · exact hdb_n hdv
        · exact hdc_n hdv
        · exact G.loopless _ hdv
      by_cases haR : a ∈ R
      · by_cases hbR : b ∈ R
        · have hcR : c ∉ R := fun h ↦ hnot_all_R ⟨haR, hbR, h⟩
          refine Or.inl ⟨mkEdgeED5 a b, isAcceptable_mkEdgeED5 hab, ?_, ?_⟩
          · intro z hz
            by_cases h1 : z = a; · exact h1 ▸ haU
            by_cases h2 : z = b; · exact h2 ▸ hbU
            exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
          · intro u hu hnb
            rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
            · simp [mkEdgeED5, hab_ne.symm]
            · simp [mkEdgeED5, hab_ne]
            · exact absurd hu hcR
            · exact absurd hnb hd_iso
        · refine Or.inl ⟨mkEdgeED5 a c, isAcceptable_mkEdgeED5 htri_c.1, ?_, ?_⟩
          · intro z hz
            by_cases h1 : z = a; · exact h1 ▸ haU
            by_cases h2 : z = c; · exact h2 ▸ hcU
            exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
          · intro u hu hnb
            rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
            · simp [mkEdgeED5, hca]
            · exact absurd hu hbR
            · simp [mkEdgeED5, hca.symm]
            · exact absurd hnb hd_iso
      · refine Or.inl ⟨mkEdgeED5 b c, isAcceptable_mkEdgeED5 htri_c.2, ?_, ?_⟩
        · intro z hz
          by_cases h1 : z = b; · exact h1 ▸ hbU
          by_cases h2 : z = c; · exact h2 ▸ hcU
          exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
        · intro u hu hnb
          rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
          · exact absurd hu haR
          · simp [mkEdgeED5, hcb]
          · simp [mkEdgeED5, hcb.symm]
          · exact absurd hnb hd_iso
    by_cases htri_d : G.Adj a d ∧ G.Adj b d
    · have hca_n : ¬G.Adj c a := fun h ↦ hac_bd ⟨h.symm, htri_d.2⟩
      have hcb_n : ¬G.Adj c b := fun h ↦ had_bc ⟨htri_d.1, h.symm⟩
      have hcd_n : ¬G.Adj c d := hcd
      have hnot_all_R : ¬(a ∈ R ∧ b ∈ R ∧ d ∈ R) :=
        fun ⟨haR, hbR, hdR⟩ ↦ hno_claw a b d c haR hbR hdR hcU hab htri_d.2 htri_d.1 hca_n hcb_n hcd_n
      have hc_iso : ¬∃ v ∈ U, G.Adj c v := by
        rintro ⟨v, hvU, hcv⟩
        rcases hU_mem v hvU with rfl | rfl | rfl | rfl
        · exact hca_n hcv
        · exact hcb_n hcv
        · exact G.loopless _ hcv
        · exact hcd_n hcv
      by_cases haR : a ∈ R
      · by_cases hbR : b ∈ R
        · have hdR : d ∉ R := fun h ↦ hnot_all_R ⟨haR, hbR, h⟩
          refine Or.inl ⟨mkEdgeED5 a b, isAcceptable_mkEdgeED5 hab, ?_, ?_⟩
          · intro z hz
            by_cases h1 : z = a; · exact h1 ▸ haU
            by_cases h2 : z = b; · exact h2 ▸ hbU
            exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
          · intro u hu hnb
            rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
            · simp [mkEdgeED5, hab_ne.symm]
            · simp [mkEdgeED5, hab_ne]
            · exact absurd hnb hc_iso
            · exact absurd hu hdR
        · refine Or.inl ⟨mkEdgeED5 a d, isAcceptable_mkEdgeED5 htri_d.1, ?_, ?_⟩
          · intro z hz
            by_cases h1 : z = a; · exact h1 ▸ haU
            by_cases h2 : z = d; · exact h2 ▸ hdU
            exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
          · intro u hu hnb
            rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
            · simp [mkEdgeED5, hda]
            · exact absurd hu hbR
            · exact absurd hnb hc_iso
            · simp [mkEdgeED5, hda.symm]
      · refine Or.inl ⟨mkEdgeED5 b d, isAcceptable_mkEdgeED5 htri_d.2, ?_, ?_⟩
        · intro z hz
          by_cases h1 : z = b; · exact h1 ▸ hbU
          by_cases h2 : z = d; · exact h2 ▸ hdU
          exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
        · intro u hu hnb
          rcases hU_mem u (hRU hu) with rfl | rfl | rfl | rfl
          · exact absurd hu haR
          · simp [mkEdgeED5, hdb]
          · exact absurd hnb hc_iso
          · simp [mkEdgeED5, hdb.symm]
    -- Otherwise, `G[U]` has no `2`-edge matching and no triangle, so all edges from `{c, d}`
    -- hit at most one of `{a, b}`: `G[U]` is bipartite (star `K_{1,t}` + isolated vertices)!
    by_cases hbc_or_bd : G.Adj b c ∨ G.Adj b d
    · -- Neither `c` nor `d` can be adjacent to `a` (by `htri_c`, `htri_d`, `hac_bd`, `had_bc`)!
      have hna_c : ¬G.Adj a c := by
        intro h; rcases hbc_or_bd with hbc | hbd
        · exact htri_c ⟨h, hbc⟩
        · exact hac_bd ⟨h, hbd⟩
      have hna_d : ¬G.Adj a d := by
        intro h; rcases hbc_or_bd with hbc | hbd
        · exact had_bc ⟨h, hbc⟩
        · exact htri_d ⟨h, hbd⟩
      refine Or.inr ⟨fun z ↦ decide (z = b), ?_⟩
      intro u hu v hv huv
      rcases hU_mem u hu with rfl | rfl | rfl | rfl <;>
        rcases hU_mem v hv with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd huv (G.loopless _)
        | exact absurd huv hna_c
        | exact absurd huv.symm hna_c
        | exact absurd huv hna_d
        | exact absurd huv.symm hna_d
        | exact absurd huv hcd
        | exact absurd huv.symm hcd
        | simp [hab_ne, hcb, hdb]
    · -- Neither `c` nor `d` is adjacent to `b`, so `col z = decide (z = a)` properly 2-colors `G[U]`!
      push_neg at hbc_or_bd
      refine Or.inr ⟨fun z ↦ decide (z = a), ?_⟩
      intro u hu v hv huv
      rcases hU_mem u hu with rfl | rfl | rfl | rfl <;>
        rcases hU_mem v hv with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd huv (G.loopless _)
        | exact absurd huv hbc_or_bd.1
        | exact absurd huv.symm hbc_or_bd.1
        | exact absurd huv hbc_or_bd.2
        | exact absurd huv.symm hbc_or_bd.2
        | exact absurd huv hcd
        | exact absurd huv.symm hcd
        | simp [hab_ne.symm, hca, hda]
  · push_neg at hedge
    exact Or.inr ⟨fun _ ↦ false, fun u hu v hv huv ↦ absurd huv (hedge u hu v hv)⟩

/-- Helper: induced degree lower bound on any subset `U`:
`(N(v) ∩ U).card + (|V| - |U|) ≥ deg(v)`. -/
private lemma deg_inter_ge [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (U : Finset α) (v : α) :
    G.degree v ≤ (G.neighborFinset v ∩ U).card + (Fintype.card α - U.card) := by
  have hpart : (G.neighborFinset v ∩ U).card + (G.neighborFinset v \ U).card =
      (G.neighborFinset v).card := Finset.card_inter_add_card_sdiff (G.neighborFinset v) U
  have hsub : G.neighborFinset v \ U ⊆ Finset.univ \ U :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  have hle : (G.neighborFinset v \ U).card ≤ (Finset.univ \ U).card := Finset.card_le_card hsub
  have hcomp : (Finset.univ \ U).card + U.card = Fintype.card α := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simpa only [Finset.card_univ] using this
  have hdeg : G.degree v = (G.neighborFinset v).card := rfl
  omega

/-- **Theorem 28(2) (Even-order `|V| - 5` bound without max-degree `K_3 ⊔ K_1`)**:
For any graph `G` on an even number of vertices with `|V| - 5 ≤ deg(v) ≤ 2k` for all `v`,
if `G` contains no `K_3 ⊔ K_1` whose triangle consists of three degree-`2k` vertices,
then every strict preference profile on `G` admits a `k`-stable matching.

This strictly generalizes Theorems 20 (`EvenDense4`) and 26 (`Dense5`), lowering the
even-order minimum-degree threshold from `|V| - 4` to `|V| - 5` and dropping the `K_3 ⊔ K_3`
hypothesis completely. -/
theorem graphBound_of_even_minDeg_sub_five_no_maxDeg_claw {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v : α, Fintype.card α - 5 ≤ G.degree v)
    (hmax : ∀ v : α, G.degree v ≤ 2 * k)
    (hno_claw : ∀ a b c d : α,
      G.degree a = 2 * k → G.degree b = 2 * k → G.degree c = 2 * k →
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ₀, hmax_m⟩ := exists_max_good_matching G p k
  let U : Finset α := Finset.univ.filter fun x ↦ μ₀.val x = x
  let M : Finset α := Finset.univ.filter fun x ↦ μ₀.val x ≠ x
  have hUM : U.card + M.card = Fintype.card α := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun x ↦ μ₀.val x = x)
    simpa only [U, M, Finset.card_univ] using h1
  have hMeven : 2 ∣ M.card := even_card_moved μ₀
  have hUeven : 2 ∣ U.card := by
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hMeven
    exact ⟨a - b, by omega⟩
  have hmemU : ∀ x, x ∈ U ↔ μ₀.val x = x := by intro x; simp [U]
  let R : Finset α := U.filter fun u ↦ G.degree u = 2 * k
  have hRU : R ⊆ U := Finset.filter_subset _ _
  -- Check `U.card`: since `2 ∣ U.card`, either `U.card = 0`, `2`, `4`, `6`, or `8 ≤ U.card`.
  by_cases hU0 : U.card = 0
  · refine isKStable_union_of_bipartite_unmatched p hk hmax_m.1 hmax_m.2.1 (fun _ ↦ false) ?_
    intro u v hfu _ _
    have huU : u ∈ U := (hmemU u).mpr hfu
    have := Finset.card_pos.mpr ⟨u, huU⟩
    omega
  by_cases hU2 : U.card = 2
  · obtain ⟨u₀, v₀, huv_ne, hUeq⟩ := Finset.card_eq_two.mp hU2
    refine isKStable_union_of_bipartite_unmatched p hk hmax_m.1 hmax_m.2.1 (fun z ↦ decide (z = u₀)) ?_
    intro u v hfu hfv huv
    have huU : u ∈ U := (hmemU u).mpr hfu
    have hvU : v ∈ U := (hmemU v).mpr hfv
    rw [hUeq] at huU hvU
    simp only [Finset.mem_insert, Finset.mem_singleton] at huU hvU
    rcases huU with rfl | rfl <;> rcases hvU with rfl | rfl
    · exact absurd huv (G.loopless _)
    · simp [huv_ne.symm]
    · simp [huv_ne.symm]
    · exact absurd huv (G.loopless _)
  -- Now `U.card ≥ 4`, so `U` is nonempty, giving `Fintype.card α ≤ 2 * k + 4` (by parity!).
  have hU_ge4 : 4 ≤ U.card := by
    obtain ⟨c, hc⟩ := hUeven; omega
  have hcard_le : Fintype.card α ≤ 2 * k + 4 := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have h1 := hmin v
    have h2 := hmax v
    obtain ⟨a, ha⟩ := heven
    omega
  have hdegU : ∀ v ∈ U, U.card - 5 ≤ (G.neighborFinset v ∩ U).card := by
    intro v _
    have h1 := hmin v
    have h2 := deg_inter_ge (G := G) U v
    have hUle : U.card ≤ Fintype.card α := by omega
    omega
  have hdegR : ∀ u ∈ R, U.card - 4 ≤ (G.neighborFinset u ∩ U).card := by
    intro u hu
    have hdu : G.degree u = 2 * k := (Finset.mem_filter.mp hu).2
    have h2 := deg_inter_ge (G := G) U u
    have hUle : U.card ≤ Fintype.card α := by omega
    omega
  have hno_clawU : ∀ a b c d : α, a ∈ R → b ∈ R → c ∈ R → d ∈ U →
      G.Adj a b → G.Adj b c → G.Adj a c → ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False := by
    intro a b c d ha hb hc _ hab hbc hac hda hdb hdc
    exact hno_claw a b c d (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hc).2 hab hbc hac hda hdb hdc
  by_cases hU4 : U.card = 4
  · rcases even_four_case hRU hU4 hno_clawU with ⟨ν, hν_acc, hν_supp, hν_cov⟩ | ⟨col, hcol⟩
    · have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (hmemU x).mp (hν_supp x hx)
      refine ⟨unionDisjoint μ₀ ν hdisj,
        isKStable_union_of_covers_highDeg p hmax hmax_m hν_acc hdisj ?_⟩
      intro x hfx hνx hdx y hfy hxy
      exact hν_cov x (Finset.mem_filter.mpr ⟨(hmemU x).mpr hfx, hdx⟩)
        ⟨y, (hmemU y).mpr hfy, hxy⟩ hνx
    · exact isKStable_union_of_bipartite_unmatched p hk hmax_m.1 hmax_m.2.1 col
        fun u v hfu hfv huv ↦ hcol u ((hmemU u).mpr hfu) v ((hmemU v).mpr hfv) huv
  by_cases hU6 : U.card = 6
  · have hdegU6 : ∀ v ∈ U, 1 ≤ (G.neighborFinset v ∩ U).card := by
      intro v hv; have := hdegU v hv; omega
    have hdegR6 : ∀ u ∈ R, 2 ≤ (G.neighborFinset u ∩ U).card := by
      intro u hu; have := hdegR u hu; omega
    rcases even_six_case hRU hU6 hdegU6 hdegR6 hno_clawU with ⟨ν, hν_acc, hν_supp, hν_cov⟩ | ⟨A, hAU, hB_indep, hA_cov⟩
    · have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (hmemU x).mp (hν_supp x hx)
      refine ⟨unionDisjoint μ₀ ν hdisj,
        isKStable_union_of_covers_highDeg p hmax hmax_m hν_acc hdisj ?_⟩
      intro x hfx hνx hdx _ _ _
      exact hν_cov x (Finset.mem_filter.mpr ⟨(hmemU x).mpr hfx, hdx⟩) hνx
    · refine isKStable_union_of_bipartite_cover_edges p hk hmax_m A
        (fun a ha ↦ (hmemU a).mp (hAU ha))
        (fun u v hfu hfv huA hvA ↦ hB_indep u (Finset.mem_sdiff.mpr ⟨(hmemU u).mpr hfu, huA⟩)
          v (Finset.mem_sdiff.mpr ⟨(hmemU v).mpr hfv, hvA⟩))
        (fun a _ _ ↦ hmax a) ?_
      intro a ha _ _
      have heq : (Finset.univ.filter fun b ↦ μ₀.val b = b ∧ b ∉ A ∧ G.Adj a b) =
          G.neighborFinset a ∩ (U \ A) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, hmemU]
        tauto
      rw [heq]
      exact hA_cov a ha
  · have hU8 : 8 ≤ U.card := by
      obtain ⟨c, hc⟩ := hUeven; omega
    obtain ⟨ν, hν_acc, hν_supp, hν_cov⟩ := even_ge_eight_exists_R_cover hRU hUeven hU8 hdegU hdegR
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (hmemU x).mp (hν_supp x hx)
    refine ⟨unionDisjoint μ₀ ν hdisj,
      isKStable_union_of_covers_highDeg p hmax hmax_m hν_acc hdisj ?_⟩
    intro x hfx hνx hdx _ _ _
    exact hν_cov x (Finset.mem_filter.mpr ⟨(hmemU x).mpr hfx, hdx⟩) hνx

/-- Threshold form of `graphBound_of_even_minDeg_sub_five_no_maxDeg_claw`. -/
theorem graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v : α, Fintype.card α - 5 ≤ G.degree v)
    (hmax : ∀ v : α, G.degree v ≤ 2 * k)
    (hno_claw : ∀ a b c d : α,
      G.degree a = 2 * k → G.degree b = 2 * k → G.degree c = 2 * k →
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_minDeg_sub_five_no_maxDeg_claw hk heven hmin hmax hno_claw)

/-- **Theorem 28(3) (Claw-free complement corollary)**:
Every even-order graph with `|V| - 5 ≤ deg(v) ≤ 2k` whose complement is claw-free
(equivalently, `G` contains no `K_3 ⊔ K_1`) satisfies `GraphBound G k`. -/
theorem graphBound_of_even_minDeg_sub_five_clawFree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v : α, Fintype.card α - 5 ≤ G.degree v)
    (hmax : ∀ v : α, G.degree v ≤ 2 * k)
    (hno_claw : ∀ a b c d : α,
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    GraphBound G k :=
  graphBound_of_even_minDeg_sub_five_no_maxDeg_claw hk heven hmin hmax
    (fun a b c d _ _ _ hab hbc hac hda hdb hdc ↦ hno_claw a b c d hab hbc hac hda hdb hdc)

/-- Threshold form of `graphBound_of_even_minDeg_sub_five_clawFree`. -/
theorem graphThreshold_le_of_even_minDeg_sub_five_clawFree {G : SimpleGraph α}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v : α, Fintype.card α - 5 ≤ G.degree v)
    (hmax : ∀ v : α, G.degree v ≤ 2 * k)
    (hno_claw : ∀ a b c d : α,
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_minDeg_sub_five_clawFree hk heven hmin hmax hno_claw)

/-- **Theorem 28(4) (Order `2k + 4` near-regular specialization)**:
Every graph on `2k + 4` vertices with `2k - 1 ≤ deg(v) ≤ 2k` for all `v` and no `K_3 ⊔ K_1`
whose triangle consists of three degree-`2k` vertices satisfies `K(G) ≤ k`. -/
theorem graphThreshold_le_of_order_twoK_add_four_minDeg_sub_five_no_maxDeg_claw
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k + 4)
    (hmin : ∀ v : α, 2 * k - 1 ≤ G.degree v)
    (hmax : ∀ v : α, G.degree v ≤ 2 * k)
    (hno_claw : ∀ a b c d : α,
      G.degree a = 2 * k → G.degree b = 2 * k → G.degree c = 2 * k →
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬G.Adj d a → ¬G.Adj d b → ¬G.Adj d c → False) :
    graphThreshold G ≤ k :=
  graphThreshold_le_of_even_minDeg_sub_five_no_maxDeg_claw hk ⟨k + 2, by omega⟩
    (fun v ↦ by have := hmin v; omega) hmax hno_claw

end EvenDense5

end Roommates
