import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import RoommatesGraph.ApexTripartite
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Asymmetric 3-colorable stability threshold bounds and exact `K(K_{1,b,c})` (Theorem 39)

With **no maximum-degree cap on `G`** and **no size cap on the third color class `C`**, we prove
that every 3-colorable graph `(A, B, C)` with `2|A| + |B| ≤ 2k` (`k ≥ 1`) satisfies `K(G) ≤ k`,
and that this bound is **exactly sharp at `2|A| + |B| = 2k + 1` for every `k ≥ 1`** (attained by
`K_{1, 2k - 1, 2k - 1}`).

The proof is a two-stage Gale–Shapley cascade:
1. Run `1`-stable bipartite matching (`Bipartite.lean`) on the bipartite subgraph `G₁` between
   `A` and `B ∪ C` keeping only edges `(x, y)` (`x ∈ A, y ∈ B ∪ C`) with `p.rank y x ≤ k`. Every
   `B ∪ C` vertex matched in `μ₁` has partner rank `≤ k` and is permanently immune to `k`-blocking.
2. Run `1`-stable bipartite matching `μ₂` on `G[B', C']`, where `B' ⊆ B` and `C' ⊆ C` are the
   vertices left unmatched by `μ₁`. Set `μ = μ₁ ∪ μ₂`.

Every `B-C` edge is covered by `μ₁` or `1`-stability of `μ₂`; every `A-(B ∪ C)` edge `(x, y)` with
`p.rank y x ≤ k` is blocked by `1`-stability of `μ₁` (when `μ₁ y = y`); and for `p.rank y x ≥ k + 1`,
every `z ∈ C'` has `d_G(z) ≤ |A| + |B| ≤ 2k - 1` (so `rank ≤ 2k`), while every `y ∈ B'` has strictly
better neighbors partitioned into `A` (`≤ d_A(y) ≤ |A|`), `C \ C'` (`≤ |A|` via `μ₁`), and `C'`
(`≤ |B'| - 1 ≤ |B| - 1` via `μ₂`), giving `p.rank y (μ y) ≤ d_A(y) + |A| + |B| ≤ 2k`.

As an immediate consequence, combining with Theorem 36a (`ApexTripartite.lean`) settles the
**entire infinite two-parameter family `K_{1, b, c}`** (`b, c ≥ 1`, arbitrary and unbalanced):
`K(K_{1, b, c}) = ⌊(min(b, c) + 3) / 2⌋`, completely generalizing Theorem 36b (`b = c`), and
sandwiches the entire two-parameter family `K_{2, b, c}` to within `1`.

Pure end statements proved in this file (all in `namespace Roommates`):
* `Roommates.graphBound_of_threeColorable_local` /
  `Roommates.graphThreshold_le_of_threeColorable_local`:
  local degree form (`d_A(y) + |A| + |B| ≤ 2k` for `y ∈ B`, `d_G(z) ≤ 2k - 1` for `z ∈ C`).
* `Roommates.graphBound_of_threeColorable` /
  `Roommates.graphThreshold_le_of_threeColorable`:
  `2 * |A| + |B| ≤ 2 * k ⇒ K(G) ≤ k` (no degree cap on `G`, unrestricted `C`).
* `Roommates.graphThreshold_le_of_threeColorable_parts`:
  `K(G) ≤ max 1 ((2 * |A| + |B| + 1) / 2)` for every 3-colorable graph `(A, B, C)`.
* `Roommates.graphThreshold_completeTripartite_le_asymmetric`:
  `2 * a + b ≤ 2 * k ⇒ K(K_{a, b, c}) ≤ k` (`c` completely unrestricted).
* `Roommates.graphThreshold_completeTripartite_one_eq`:
  exact `K(K_{1, b, c}) = (min b c + 3) / 2` for all `b, c ≥ 1`.
* `Roommates.graphThreshold_completeTripartite_two_sandwich`:
  `(min b c + 3) / 2 ≤ K(K_{2, b, c}) ≤ (min b c + 5) / 2` for all `b, c ≥ 1`.
* `Roommates.exists_threeColorable_sharp`:
  sharpness at `2|A| + |B| = 2k + 1` (`|A| = 1, |B| = 2k - 1`, `K(G) = k + 1`) for every `k ≥ 1`.
-/

namespace Roommates

section ThreeColorableBound

variable {α : Type*} [Fintype α]

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `H ≤ G`. -/
private def restrictProfileTC {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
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
private lemma restrictProfileTC_lt_iff {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : H.Adj i a) (hb : H.Adj i b) :
    (restrictProfileTC hHG p).rank i a < (restrictProfileTC hHG p).rank i b ↔
      p.rank i a < p.rank i b := by
  have hmono : ∀ u v, H.Adj i u → H.Adj i v → p.rank i u < p.rank i v →
      (restrictProfileTC hHG p).rank i u < (restrictProfileTC hHG p).rank i v := by
    intro u v hu hv huv
    simp only [restrictProfileTC, if_pos hu, if_pos hv]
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
private lemma restrictProfileTC_lt_self {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G) (p : GraphProfile G) {i a : α} (ha : H.Adj i a) :
    (restrictProfileTC hHG p).rank i a < (restrictProfileTC hHG p).rank i i := by
  have hle := (restrictProfileTC hHG p).rank_le i a ha
  have hself := (restrictProfileTC hHG p).rank_self i
  omega

/-- For any acceptable partner `w` of `y` (either `w = y` or `G.Adj y w`),
`p.rank y w = |{z ∈ N_G(y) | p.rank y z < p.rank y w}| + 1`. -/
private lemma rank_eq_card_lt_add_one {G : SimpleGraph α} [DecidableRel G.Adj]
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

/-- **Theorem 39a (local asymmetric 3-colorable bound, no degree cap on `A` or `B`, no size cap
on `C`).** Let `G` have a proper 3-coloring `(A, B, C)` and let `k ≥ 1`. If every `y ∈ B`
satisfies `d_A(y) + |A| + |B| ≤ 2 * k` and every `z ∈ C` satisfies `d_G(z) ≤ 2 * k - 1`, then
`GraphBound G k`. -/
theorem graphBound_of_threeColorable_local [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hdegB : ∀ y ∈ B, (G.neighborFinset y ∩ A).card + A.card + B.card ≤ 2 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k - 1) :
    GraphBound G k := by
  classical
  intro p
  let BC : Finset α := B ∪ C
  -- Step 1: bipartite subgraph G1 between A and BC with p.rank y x ≤ k on the BC endpoint.
  let G1 : SimpleGraph α :=
    { Adj := fun u v ↦
        G.Adj u v ∧ ((u ∈ A ∧ v ∈ BC ∧ p.rank v u ≤ k) ∨ (v ∈ A ∧ u ∈ BC ∧ p.rank u v ≤ k))
      symm := fun u v ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hG1_le : G1 ≤ G := fun _ _ h ↦ h.1
  have hA_disj_BC : Disjoint A BC := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have hG1_bip : ∀ u v, G1.Adj u v → decide (u ∈ A) ≠ decide (v ∈ A) := by
    intro u v ⟨_, h⟩
    rcases h with ⟨huA, hvBC, _⟩ | ⟨hvA, huBC, _⟩
    · have hvA : v ∉ A := Finset.disjoint_right.mp hA_disj_BC hvBC
      simp [huA, hvA]
    · have huA : u ∉ A := Finset.disjoint_right.mp hA_disj_BC huBC
      simp [huA, hvA]
  obtain ⟨μ1, hμ1⟩ := graphBound_one_of_bipartite (G := G1) (fun u ↦ decide (u ∈ A)) hG1_bip
    (restrictProfileTC hG1_le p)
  -- Helper: any BC vertex matched by μ1 has p.rank y (μ1 y) ≤ k.
  have hμ1_BC_rank : ∀ y ∈ BC, μ1.val y ≠ y → p.rank y (μ1.val y) ≤ k := by
    intro y hyBC hne
    have hadj1 : G1.Adj y (μ1.val y) := (hμ1.1 y).resolve_left hne
    rcases hadj1.2 with ⟨hyA, _, _⟩ | ⟨_, _, hrk⟩
    · exact absurd hyA (Finset.disjoint_right.mp hA_disj_BC hyBC)
    · exact hrk
  have hμ1_BC_to_A : ∀ y ∈ BC, μ1.val y ≠ y → μ1.val y ∈ A := by
    intro y hyBC hne
    have hadj1 : G1.Adj y (μ1.val y) := (hμ1.1 y).resolve_left hne
    rcases hadj1.2 with ⟨hyA, _, _⟩ | ⟨hmA, _, _⟩
    · exact absurd hyA (Finset.disjoint_right.mp hA_disj_BC hyBC)
    · exact hmA
  -- Step 2: bipartite subgraph G2 between B' and C' (vertices in B, C left unmatched by μ1).
  let B' : Finset α := B.filter fun y ↦ μ1.val y = y
  let C' : Finset α := C.filter fun z ↦ μ1.val z = z
  let G2 : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ B' ∧ v ∈ C') ∨ (v ∈ B' ∧ u ∈ C'))
      symm := fun u v ⟨hadj, h⟩ ↦ ⟨hadj.symm, h.symm⟩
      loopless := fun u ⟨h, _⟩ ↦ G.loopless u h }
  have hG2_le : G2 ≤ G := fun _ _ h ↦ h.1
  have hB'_disj_C' : Disjoint B' C' :=
    hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hG2_bip : ∀ u v, G2.Adj u v → decide (u ∈ B') ≠ decide (v ∈ B') := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hv' : v ∉ B' := Finset.disjoint_right.mp hB'_disj_C' hv
      simp [hu, hv']
    · have hu' : u ∉ B' := Finset.disjoint_right.mp hB'_disj_C' hu
      simp [hu', hv]
  obtain ⟨μ2, hμ2⟩ := graphBound_one_of_bipartite (G := G2) (fun u ↦ decide (u ∈ B')) hG2_bip
    (restrictProfileTC hG2_le p)
  -- Combine μ1 and μ2 (disjoint supports).
  have hdisj_supp : ∀ x, μ2.val x ≠ x → μ1.val x = x := by
    intro x hx
    have hadj2 : G2.Adj x (μ2.val x) := (hμ2.1 x).resolve_left hx
    rcases hadj2.2 with ⟨hxB', _⟩ | ⟨_, hxC'⟩
    · exact (Finset.mem_filter.mp hxB').2
    · exact (Finset.mem_filter.mp hxC').2
  let μ : Matching α := unionDisjoint μ1 μ2 hdisj_supp
  have hμ_of_μ1 : ∀ x, μ1.val x ≠ x → μ.val x = μ1.val x :=
    fun _ hx ↦ unionDisjoint_apply_of_moved hdisj_supp hx
  have hμ_of_μ1_fix : ∀ x, μ1.val x = x → μ.val x = μ2.val x :=
    fun _ hx ↦ unionDisjoint_apply_of_fixed hdisj_supp hx
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability of μ in G
    intro x
    by_cases h1 : μ1.val x = x
    · rw [hμ_of_μ1_fix x h1]
      rcases hμ2.1 x with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (hG2_le h2)
    · rw [hμ_of_μ1 x h1]
      exact Or.inr (hG1_le ((hμ1.1 x).resolve_left h1))
  · -- No k-blocking edge
    intro u v ⟨hadj, hne, hu_blk, hv_blk⟩
    -- Helper: if w ∈ BC is matched by μ1, then w cannot be an endpoint of a k-blocking edge.
    have hnot_μ1_BC : ∀ w z, w ∈ BC → μ1.val w ≠ w → p.rank w z + k ≤ p.rank w (μ.val w) →
        G.Adj w z → False := by
      intro w z hwBC hw1 hblk hadjwz
      rw [hμ_of_μ1 w hw1] at hblk
      have h1 := hμ1_BC_rank w hwBC hw1
      have h2 := p.rank_pos w z hadjwz
      omega
    -- Helper: a B'-C' edge cannot k-block μ because μ2 is 1-stable on G2.
    have hnot_B'C' : ∀ b c, b ∈ B' → c ∈ C' → G.Adj b c → μ.val b ≠ c →
        p.rank b c + k ≤ p.rank b (μ.val b) → p.rank c b + k ≤ p.rank c (μ.val c) → False := by
      intro b c hbB' hcC' hbc hnebc hb_blk hc_blk
      have hb1 : μ1.val b = b := (Finset.mem_filter.mp hbB').2
      have hc1 : μ1.val c = c := (Finset.mem_filter.mp hcC').2
      rw [hμ_of_μ1_fix b hb1] at hnebc hb_blk
      rw [hμ_of_μ1_fix c hc1] at hc_blk
      have hadj2 : G2.Adj b c := ⟨hbc, Or.inl ⟨hbB', hcC'⟩⟩
      have hlt_b : (restrictProfileTC hG2_le p).rank b c <
          (restrictProfileTC hG2_le p).rank b (μ2.val b) := by
        rcases hμ2.1 b with hb2 | hb2
        · rw [hb2]; exact restrictProfileTC_lt_self hG2_le p hadj2
        · exact (restrictProfileTC_lt_iff hG2_le p hadj2 hb2).mpr (by omega)
      have hlt_c : (restrictProfileTC hG2_le p).rank c b <
          (restrictProfileTC hG2_le p).rank c (μ2.val c) := by
        rcases hμ2.1 c with hc2 | hc2
        · rw [hc2]; exact restrictProfileTC_lt_self hG2_le p hadj2.symm
        · exact (restrictProfileTC_lt_iff hG2_le p hadj2.symm hc2).mpr (by omega)
      exact hμ2.2 b c ⟨hadj2, hnebc, by omega, by omega⟩
    -- Helper: an A-BC edge {x, y} with x ∈ A, y ∈ BC cannot k-block μ.
    have hnot_ABC : ∀ x y, x ∈ A → y ∈ BC → G.Adj x y → μ.val x ≠ y →
        p.rank x y + k ≤ p.rank x (μ.val x) → p.rank y x + k ≤ p.rank y (μ.val y) → False := by
      intro x y hxA hyBC hxy hnexy hx_blk hy_blk
      by_cases hy1 : μ1.val y ≠ y
      · exact hnot_μ1_BC y x hyBC hy1 hy_blk hxy.symm
      · push_neg at hy1
        by_cases hrk : p.rank y x ≤ k
        · -- Then G1.Adj x y! Since μ1 y = y, 1-stability of μ1 on G1 forces μ1 x ≠ x and
          -- p.rank x (μ1 x) < p.rank x y, contradicting hx_blk.
          have hadj1 : G1.Adj x y := ⟨hxy, Or.inl ⟨hxA, hyBC, hrk⟩⟩
          -- Notice μ2 x = x because x ∈ A is disjoint from B' ∪ C'.
          have hx2 : μ2.val x = x := by
            by_contra hne2
            have hadj2 : G2.Adj x (μ2.val x) := (hμ2.1 x).resolve_left hne2
            rcases hadj2.2 with ⟨hxB', _⟩ | ⟨_, hxC'⟩
            · exact Finset.disjoint_left.mp hAB hxA (Finset.mem_filter.mp hxB').1
            · exact Finset.disjoint_left.mp hAC hxA (Finset.mem_filter.mp hxC').1
          have hμx : μ.val x = μ1.val x := by
            by_cases hx1 : μ1.val x = x
            · rw [hμ_of_μ1_fix x hx1, hx2, hx1]
            · exact hμ_of_μ1 x hx1
          rw [hμx] at hnexy hx_blk
          have hlt_x : (restrictProfileTC hG1_le p).rank x y <
              (restrictProfileTC hG1_le p).rank x (μ1.val x) := by
            rcases hμ1.1 x with hx1 | hx1
            · rw [hx1]; exact restrictProfileTC_lt_self hG1_le p hadj1
            · exact (restrictProfileTC_lt_iff hG1_le p hadj1 hx1).mpr (by omega)
          have hlt_y : (restrictProfileTC hG1_le p).rank y x <
              (restrictProfileTC hG1_le p).rank y (μ1.val y) := by
            rw [hy1]; exact restrictProfileTC_lt_self hG1_le p hadj1.symm
          exact hμ1.2 x y ⟨hadj1, hnexy, by omega, by omega⟩
        · -- Subcase 2b: p.rank y x ≥ k + 1, so p.rank y (μ y) ≥ 2k + 1.
          have hy_ge : 2 * k + 1 ≤ p.rank y (μ.val y) := by omega
          rcases Finset.mem_union.mp hyBC with hyB | hyC
          · -- y ∈ B'
            have hyB' : y ∈ B' := Finset.mem_filter.mpr ⟨hyB, hy1⟩
            have hμy_eq : μ.val y = μ2.val y := hμ_of_μ1_fix y hy1
            have hμy_acc : μ.val y = y ∨ G.Adj y (μ.val y) := by
              rw [hμy_eq]
              rcases hμ2.1 y with h | h
              · exact Or.inl h
              · exact Or.inr (hG2_le h)
            have hrank_y := rank_eq_card_lt_add_one p hμy_acc
            let W : Finset α := (G.neighborFinset y).filter fun w ↦ p.rank y w < p.rank y (μ.val y)
            let W_A : Finset α := W ∩ A
            let W_C1 : Finset α := W ∩ (C.filter fun z ↦ μ1.val z ≠ z)
            let W_C' : Finset α := W ∩ C'
            have hW_sub : W ⊆ W_A ∪ (W_C1 ∪ W_C') := by
              intro w hw
              have hwy : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_filter.mp hw).1
              rcases hcov w with hwA | hwB | hwC
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwA⟩)
              · exact absurd hwy (hB y hyB w hwB)
              · apply Finset.mem_union_right
                by_cases hw1 : μ1.val w = w
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hwC, hw1⟩⟩)
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, Finset.mem_filter.mpr ⟨hwC, hw1⟩⟩)
            -- Bound |W_A| ≤ (G.neighborFinset y ∩ A).card
            have hWA_le : W_A.card ≤ (G.neighborFinset y ∩ A).card := by
              apply Finset.card_le_card
              intro w hw
              rw [Finset.mem_inter] at hw ⊢
              exact ⟨(Finset.mem_filter.mp hw.1).1, hw.2⟩
            -- Bound |W_C1| ≤ (C.filter (μ1 ≠ id)).card ≤ A.card (via injection μ1 : C \ C' → A)
            have hWC1_le : W_C1.card ≤ A.card := by
              refine le_trans (Finset.card_le_card (Finset.inter_subset_right)) ?_
              refine Finset.card_le_card_of_injOn (fun z ↦ μ1.val z) ?_ ?_
              · intro z hz
                rw [Finset.mem_coe, Finset.mem_filter] at hz
                exact Finset.mem_coe.mpr (hμ1_BC_to_A z (Finset.mem_union_right _ hz.1) hz.2)
              · intro z₁ _ z₂ _ hEq; exact μ1.val.injective hEq
            -- Bound |W_C'| ≤ B'.card - 1 ≤ B.card - 1 (via injection μ2 : W_C' → B' \ {y})
            have hWC'_le : W_C'.card ≤ (B'.erase y).card := by
              refine Finset.card_le_card_of_injOn (fun z ↦ μ2.val z) ?_ ?_
              · intro z hz
                rw [Finset.mem_coe, Finset.mem_inter] at hz
                have hzW := Finset.mem_filter.mp hz.1
                have hzy : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hzW.1
                have hzlt : p.rank y z < p.rank y (μ2.val y) := by rw [← hμy_eq]; exact hzW.2
                have hadj2 : G2.Adj y z := ⟨hzy, Or.inl ⟨hyB', hz.2⟩⟩
                have hne_yz : μ2.val y ≠ z := by
                  intro hEq; rw [hEq] at hzlt; exact lt_irrefl _ hzlt
                -- Since y strictly prefers z to μ2 y in G2, 1-stability of μ2 forces μ2 z ≠ z
                -- (and μ2 z ∈ B' \ {y}).
                have hz_moved : μ2.val z ≠ z := by
                  intro hzfix
                  have hlt_y : (restrictProfileTC hG2_le p).rank y z <
                      (restrictProfileTC hG2_le p).rank y (μ2.val y) := by
                    rcases hμ2.1 y with hy2 | hy2
                    · rw [hy2]; exact restrictProfileTC_lt_self hG2_le p hadj2
                    · exact (restrictProfileTC_lt_iff hG2_le p hadj2 hy2).mpr hzlt
                  have hlt_z : (restrictProfileTC hG2_le p).rank z y <
                      (restrictProfileTC hG2_le p).rank z (μ2.val z) := by
                    rw [hzfix]; exact restrictProfileTC_lt_self hG2_le p hadj2.symm
                  exact hμ2.2 y z ⟨hadj2, hne_yz, by omega, by omega⟩
                have hadj2_z : G2.Adj z (μ2.val z) := (hμ2.1 z).resolve_left hz_moved
                have hmzB' : μ2.val z ∈ B' := by
                  rcases hadj2_z.2 with ⟨hzB', _⟩ | ⟨hmB', _⟩
                  · exact absurd hzB' (Finset.disjoint_right.mp hB'_disj_C' hz.2)
                  · exact hmB'
                have hmz_ne_y : μ2.val z ≠ y := by
                  intro hEq
                  have : μ2.val y = z := by rw [← hEq, μ2.2 z]
                  exact hne_yz this
                exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hmz_ne_y, hmzB'⟩)
              · intro z₁ _ z₂ _ hEq; exact μ2.val.injective hEq
            have hB'_erase : (B'.erase y).card + 1 ≤ B.card := by
              rw [Finset.card_erase_add_one hyB']
              exact Finset.card_le_card (Finset.filter_subset _ _)
            have hW_card : W.card ≤ W_A.card + W_C1.card + W_C'.card := by
              calc W.card
                _ ≤ (W_A ∪ (W_C1 ∪ W_C')).card := Finset.card_le_card hW_sub
                _ ≤ W_A.card + (W_C1 ∪ W_C').card := Finset.card_union_le _ _
                _ ≤ W_A.card + (W_C1.card + W_C'.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
                _ = W_A.card + W_C1.card + W_C'.card := by omega
            have hdeg_y := hdegB y hyB
            change p.rank y (μ.val y) = W.card + 1 at hrank_y
            omega
          · -- y ∈ C': p.rank y (μ y) ≤ G.degree y + 1 ≤ 2k
            have hμy_acc : μ.val y = y ∨ G.Adj y (μ.val y) := by
              rw [hμ_of_μ1_fix y hy1]
              rcases hμ2.1 y with h | h
              · exact Or.inl h
              · exact Or.inr (hG2_le h)
            have hrank_le : p.rank y (μ.val y) ≤ G.degree y + 1 := by
              rcases hμy_acc with heq | hadjy
              · rw [heq, p.rank_self y]
              · have := p.rank_le y (μ.val y) hadjy; omega
            have hdeg_y := hdegC y hyC
            omega
    -- Dispatch all 9 color combinations for (u, v).
    rcases hcov u with huA | huB | huC <;> rcases hcov v with hvA | hvB | hvC
    · exact hA u huA v hvA hadj
    · exact hnot_ABC u v huA (Finset.mem_union_left _ hvB) hadj hne hu_blk hv_blk
    · exact hnot_ABC u v huA (Finset.mem_union_right _ hvC) hadj hne hu_blk hv_blk
    · exact hnot_ABC v u hvA (Finset.mem_union_left _ huB) hadj.symm
        (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
    · exact hB u huB v hvB hadj
    · by_cases hu1 : μ1.val u ≠ u
      · exact hnot_μ1_BC u v (Finset.mem_union_left _ huB) hu1 hu_blk hadj
      · by_cases hv1 : μ1.val v ≠ v
        · exact hnot_μ1_BC v u (Finset.mem_union_right _ hvC) hv1 hv_blk hadj.symm
        · push_neg at hu1 hv1
          exact hnot_B'C' u v (Finset.mem_filter.mpr ⟨huB, hu1⟩)
            (Finset.mem_filter.mpr ⟨hvC, hv1⟩) hadj hne hu_blk hv_blk
    · exact hnot_ABC v u hvA (Finset.mem_union_right _ huC) hadj.symm
        (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
    · by_cases hu1 : μ1.val u ≠ u
      · exact hnot_μ1_BC u v (Finset.mem_union_right _ huC) hu1 hu_blk hadj
      · by_cases hv1 : μ1.val v ≠ v
        · exact hnot_μ1_BC v u (Finset.mem_union_left _ hvB) hv1 hv_blk hadj.symm
        · push_neg at hu1 hv1
          exact hnot_B'C' v u (Finset.mem_filter.mpr ⟨hvB, hv1⟩)
            (Finset.mem_filter.mpr ⟨huC, hu1⟩) hadj.symm
            (fun h ↦ hne (by rw [← h, μ.2 v])) hv_blk hu_blk
    · exact hC u huC v hvC hadj

/-- **Theorem 39a (threshold form).** -/
theorem graphThreshold_le_of_threeColorable_local [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hdegB : ∀ y ∈ B, (G.neighborFinset y ∩ A).card + A.card + B.card ≤ 2 * k)
    (hdegC : ∀ z ∈ C, G.degree z ≤ 2 * k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_threeColorable_local hk A B C hAB hAC hBC hcov hA hB hC hdegB hdegC)

/-- **Theorem 39b (asymmetric 3-colorable bound: `2|A| + |B| ≤ 2k ⇒ K(G) ≤ k`).**
With **no degree cap on `G`** and **no size cap on `C`**, if `(A, B, C)` is a proper 3-coloring
with `2 * |A| + |B| ≤ 2 * k` (`k ≥ 1`), then `GraphBound G k`. Sharp at `2|A| + |B| = 2k + 1`
for every `k ≥ 1` (`exists_threeColorable_sharp`). -/
theorem graphBound_of_threeColorable [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hsz : 2 * A.card + B.card ≤ 2 * k) :
    GraphBound G k := by
  by_cases hA0 : A.card = 0
  · have hA_empty : ∀ v : α, v ∉ A := by
      intro v hv; have := Finset.card_pos.mpr ⟨v, hv⟩; omega
    have hbip : GraphBound G 1 := by
      refine graphBound_one_of_bipartite (fun v ↦ decide (v ∈ B)) fun u v hadj ↦ ?_
      rcases hcov u with huA | huB | huC
      · exact absurd huA (hA_empty u)
      · rcases hcov v with hvA | hvB | hvC
        · exact absurd hvA (hA_empty v)
        · exact absurd hadj (hB u huB v hvB)
        · have hvB : v ∉ B := Finset.disjoint_right.mp hBC hvC
          simp [huB, hvB]
      · rcases hcov v with hvA | hvB | hvC
        · exact absurd hvA (hA_empty v)
        · have huB : u ∉ B := Finset.disjoint_right.mp hBC huC
          simp [huB, hvB]
        · exact absurd hadj (hC u huC v hvC)
    exact fun p ↦ let ⟨μ, hacc, hnb⟩ := hbip p
      ⟨μ, hacc, fun i j ⟨h1, h2, h3, h4⟩ ↦ hnb i j ⟨h1, h2, by omega, by omega⟩⟩
  · refine graphBound_of_threeColorable_local hk A B C hAB hAC hBC hcov hA hB hC ?_ ?_
    · intro y _
      have h1 : (G.neighborFinset y ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      omega
    · intro z hzC
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset z ⊆ A ∪ B := by
        intro w hw
        have hzw := (SimpleGraph.mem_neighborFinset G z w).mp hw
        rcases hcov w with hwA | hwB | hwC
        · exact Finset.mem_union_left _ hwA
        · exact Finset.mem_union_right _ hwB
        · exact absurd hzw (hC z hzC w hwC)
      have hle : (G.neighborFinset z).card ≤ A.card + B.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

theorem graphThreshold_le_of_threeColorable [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hsz : 2 * A.card + B.card ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_threeColorable hk A B C hAB hAC hBC hcov hA hB hC hsz)

theorem graphThreshold_le_of_threeColorable_parts [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ v : α, v ∈ A ∨ v ∈ B ∨ v ∈ C)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hC : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v) :
    graphThreshold G ≤ max 1 ((2 * A.card + B.card + 1) / 2) :=
  graphThreshold_le_of_threeColorable (k := max 1 ((2 * A.card + B.card + 1) / 2))
    (le_max_left _ _) A B C hAB hAC hBC hcov hA hB hC (by omega)

end ThreeColorableBound


section ThreeColorableCorollaries

/-- Helper: complete tripartite graph `K_{a, b, c}` via `completeMultipartite`. -/
private abbrev triParts (a b c : ℕ) : Fin 3 → ℕ :=
  fun i ↦ match i.val with | 0 => a | 1 => b | _ => c

private lemma triParts_zero (a b c : ℕ) : triParts a b c 0 = a := rfl
private lemma triParts_one (a b c : ℕ) : triParts a b c 1 = b := rfl
private lemma triParts_two (a b c : ℕ) : triParts a b c 2 = c := rfl

private lemma filter_part_card (parts : Fin 3 → ℕ) (i₀ : Fin 3) :
    ((Finset.univ : Finset ((i : Fin 3) × Fin (parts i))).filter fun v ↦ v.1 = i₀).card =
      parts i₀ := by
  have heq : ((Finset.univ : Finset ((i : Fin 3) × Fin (parts i))).filter fun v ↦ v.1 = i₀) =
      (Finset.univ : Finset (Fin (parts i₀))).image (fun x ↦ ⟨i₀, x⟩) := by
    ext ⟨i, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; subst hi; exact ⟨x, rfl⟩
    · rintro ⟨y, h⟩; exact (Sigma.mk.inj h).1.symm
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y h; exact eq_of_heq (Sigma.mk.inj h).2

/-- **Theorem 39c (asymmetric complete tripartite bound, unrestricted third part `c`).**
For all `a, b, c : ℕ` (with `c` completely unrestricted!) and `k ≥ 1`,
if `2 * a + b ≤ 2 * k`, then `graphThreshold (K_{a, b, c}) ≤ k`. -/
theorem graphThreshold_completeTripartite_le_asymmetric {a b c k : ℕ} (hk : 1 ≤ k)
    (hsz : 2 * a + b ≤ 2 * k) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => a | 1 => b | _ => c)) ≤ k := by
  let parts := triParts a b c
  let V := (i : Fin 3) × Fin (parts i)
  let A : Finset V := Finset.univ.filter fun v ↦ v.1 = 0
  let B : Finset V := Finset.univ.filter fun v ↦ v.1 = 1
  let C : Finset V := Finset.univ.filter fun v ↦ v.1 = 2
  have hA_card : A.card = a := filter_part_card parts 0
  have hB_card : B.card = b := filter_part_card parts 1
  refine graphThreshold_le_of_threeColorable hk A B C ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hA_card, hB_card]; exact hsz)
  · rw [Finset.disjoint_left]; intro v hvA hvB
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_left]; intro v hvA hvC
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_left]; intro v hvB hvC
    have h1 := (Finset.mem_filter.mp hvB).2; have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · intro v
    have hlt := v.1.isLt
    rcases (by omega : v.1.val = 0 ∨ v.1.val = 1 ∨ v.1.val = 2) with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩))
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)

/-- Swapping the last two parts of `K_{a, b, c}` preserves `graphThreshold`. -/
private lemma graphThreshold_completeTripartite_swap_bc (a b c : ℕ) :
    graphThreshold (completeMultipartite (triParts a b c)) =
      graphThreshold (completeMultipartite (triParts a c b)) := by
  let swapIdx : Fin 3 → Fin 3 := fun i ↦
    if i = 0 then 0 else if i = 1 then 2 else 1
  have hpart : ∀ i : Fin 3, triParts a b c i = triParts a c b (swapIdx i) := by
    rintro ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  let f : ((i : Fin 3) × Fin (triParts a b c i)) → ((i : Fin 3) × Fin (triParts a c b i)) :=
    fun ⟨i, x⟩ ↦ ⟨swapIdx i, ⟨x.val, by rw [← hpart i]; exact x.isLt⟩⟩
  have hpart' : ∀ i : Fin 3, triParts a c b i = triParts a b c (swapIdx i) := by
    rintro ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  let g : ((i : Fin 3) × Fin (triParts a c b i)) → ((i : Fin 3) × Fin (triParts a b c i)) :=
    fun ⟨i, x⟩ ↦ ⟨swapIdx i, ⟨x.val, by rw [← hpart' i]; exact x.isLt⟩⟩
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
  have hswap_inj : Function.Injective swapIdx := by
    have : ∀ i j : Fin 3, swapIdx i = swapIdx j → i = j := by decide
    exact fun i j h ↦ this i j h
  have hle1 : graphThreshold (completeMultipartite (triParts a b c)) ≤
      graphThreshold (completeMultipartite (triParts a c b)) := by
    obtain ⟨hk, hgb⟩ := graphThreshold_spec (completeMultipartite (triParts a c b))
    refine graphThreshold_le hk (hgb.of_injective f (Function.LeftInverse.injective hfg) ?_)
    rintro ⟨i, x⟩ ⟨j, y⟩ hadj
    exact fun h ↦ hadj (hswap_inj h)
  have hle2 : graphThreshold (completeMultipartite (triParts a c b)) ≤
      graphThreshold (completeMultipartite (triParts a b c)) := by
    obtain ⟨hk, hgb⟩ := graphThreshold_spec (completeMultipartite (triParts a b c))
    refine graphThreshold_le hk (hgb.of_injective g (Function.LeftInverse.injective hgf) ?_)
    rintro ⟨i, x⟩ ⟨j, y⟩ hadj
    exact fun h ↦ hadj (hswap_inj h)
  exact le_antisymm hle1 hle2

/-- **Theorem 39d (exact threshold of ALL 1-apex complete tripartite graphs `K_{1, b, c}`).**
For every `b ≥ 1` and `c ≥ 1` (arbitrary, unbalanced!),
`graphThreshold (K_{1, b, c}) = (min b c + 3) / 2`.
This completely generalizes Theorem 36b (`b = c`) to the entire infinite two-parameter family. -/
theorem graphThreshold_completeTripartite_one_eq {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    graphThreshold (completeMultipartite (fun i : Fin 3 ↦
      match i.val with | 0 => 1 | 1 => b | _ => c)) = (min b c + 3) / 2 := by
  let m := min b c
  have hm : 1 ≤ m := le_min hb hc
  have hge : (m + 3) / 2 ≤ graphThreshold (completeMultipartite (triParts 1 b c)) := by
    let k := (m + 1) / 2
    have hk : 1 ≤ k := by omega
    have h1 := graphThreshold_completeTripartite_ge_of_apex (a := 1) (b := b) (c := c) (k := k)
      hk le_rfl (by have := min_le_left b c; omega) (by have := min_le_right b c; omega)
    have heq : k + 1 = (m + 3) / 2 := by omega
    rwa [heq] at h1
  have hle : graphThreshold (completeMultipartite (triParts 1 b c)) ≤ (m + 3) / 2 := by
    rcases le_total b c with hbc | hcb
    · have hm_eq : m = b := min_eq_left hbc
      exact graphThreshold_completeTripartite_le_asymmetric (a := 1) (b := b) (c := c)
        (k := (m + 3) / 2) (by omega) (by omega)
    · have hm_eq : m = c := min_eq_right hcb
      rw [graphThreshold_completeTripartite_swap_bc 1 b c]
      exact graphThreshold_completeTripartite_le_asymmetric (a := 1) (b := c) (c := b)
        (k := (m + 3) / 2) (by omega) (by omega)
  exact le_antisymm hle hge

/-- **Theorem 39e (within-1 sandwich for ALL 2-apex complete tripartite graphs `K_{2, b, c}`).**
For every `b ≥ 1` and `c ≥ 1`,
`(min b c + 3) / 2 ≤ graphThreshold (K_{2, b, c}) ≤ (min b c + 5) / 2`. -/
theorem graphThreshold_completeTripartite_two_sandwich {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (min b c + 3) / 2 ≤ graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 2 | 1 => b | _ => c)) ∧
      graphThreshold (completeMultipartite (fun i : Fin 3 ↦
        match i.val with | 0 => 2 | 1 => b | _ => c)) ≤ (min b c + 5) / 2 := by
  let m := min b c
  have hm : 1 ≤ m := le_min hb hc
  constructor
  · let k := (m + 1) / 2
    have hk : 1 ≤ k := by omega
    have h1 := graphThreshold_completeTripartite_ge_of_apex (a := 2) (b := b) (c := c) (k := k)
      hk (by omega) (by have := min_le_left b c; omega) (by have := min_le_right b c; omega)
    have heq : k + 1 = (m + 3) / 2 := by omega
    rwa [heq] at h1
  · rcases le_total b c with hbc | hcb
    · have hm_eq : m = b := min_eq_left hbc
      exact graphThreshold_completeTripartite_le_asymmetric (a := 2) (b := b) (c := c)
        (k := (m + 5) / 2) (by omega) (by omega)
    · have hm_eq : m = c := min_eq_right hcb
      rw [graphThreshold_completeTripartite_swap_bc 2 b c]
      exact graphThreshold_completeTripartite_le_asymmetric (a := 2) (b := c) (c := b)
        (k := (m + 5) / 2) (by omega) (by omega)

/-- **Theorem 39f (exact sharpness of `2|A| + |B| ≤ 2k` for every `k ≥ 1`).**
For every `k ≥ 1`, there exists a 3-colorable graph `(A, B, C)` with `|A| = 1`, `|B| = 2k - 1`
(so `2|A| + |B| = 2k + 1`), and `graphThreshold G = k + 1` (attained by `K_{1, 2k - 1, 2k - 1}`). -/
theorem exists_threeColorable_sharp {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B C : Finset V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ C) ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
      (∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v) ∧
      A.card = 1 ∧ B.card = 2 * k - 1 ∧ graphThreshold G = k + 1 := by
  let parts := triParts 1 (2 * k - 1) (2 * k - 1)
  let V := (i : Fin 3) × Fin (parts i)
  let A : Finset V := Finset.univ.filter fun v ↦ v.1 = 0
  let B : Finset V := Finset.univ.filter fun v ↦ v.1 = 1
  let C : Finset V := Finset.univ.filter fun v ↦ v.1 = 2
  have hA_card : A.card = 1 := filter_part_card parts 0
  have hB_card : B.card = 2 * k - 1 := filter_part_card parts 1
  have hthr : graphThreshold (completeMultipartite parts) = k + 1 := by
    have h := graphThreshold_completeTripartite_one_eq (b := 2 * k - 1) (c := 2 * k - 1) (by omega) (by omega)
    have hmin : (min (2 * k - 1) (2 * k - 1) + 3) / 2 = k + 1 := by omega
    rw [hmin] at h
    exact h
  refine ⟨V, inferInstance, inferInstance, completeMultipartite parts, inferInstance,
    A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA_card, hB_card, hthr⟩
  · rw [Finset.disjoint_left]; intro v hvA hvB
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_left]; intro v hvA hvC
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · rw [Finset.disjoint_left]; intro v hvB hvC
    have h1 := (Finset.mem_filter.mp hvB).2; have h2 := (Finset.mem_filter.mp hvC).2
    rw [h1] at h2; exact absurd h2 (by decide)
  · intro v
    have hlt := v.1.isLt
    rcases (by omega : v.1.val = 0 ∨ v.1.val = 1 ∨ v.1.val = 2) with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext h⟩))
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)
  · intro u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
    exact hadj (h1.trans h2.symm)

end ThreeColorableCorollaries

end Roommates
