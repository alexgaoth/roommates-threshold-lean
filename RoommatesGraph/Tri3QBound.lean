import RoommatesGraph.OddDenseBound
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `|U| = 3` `Q`-reachability partition and degree bounds (Theorem 21)

Continuing `RoommatesGraph.OddDenseBound` (Theorem 17), for a counterexample profile `p` under
`Δ(G) ≤ 2 * k` and a maximal `M_k`-matching `μ₀` leaving `U = {a, b, c}` (`P = V \ U`), define
for each party vertex `u ∈ U`:
* `R_u := {w ∈ P : G.Adj w u ∧ p.rank w u ≤ k}` (pad vertices ranking `u` in their top `k`),
* `S_u := {y ∈ P : ∃ x ∈ P, x ≠ y ∧ x ≠ μ₀ y ∧ {y, x} ∈ M_k ∧ (μ₀ x, u) ∈ R}` (the `Q`-neighbours
  of the mate set `μ₀(R_u)`),
* `D_u := R_u ∪ S_u` (the `Q`-reachable zone of `u`).

We prove:
* `tri3_qReach_disjoint_party`: the three zones `D_a, D_b, D_c` are pairwise disjoint subsets of `P`.
* `tri3_qReach_disjoint_mates` and `tri3_mates_R_qIndep`: for every `u ∈ U`, `D_u` is disjoint
  from `μ₀(R_u)`, and in particular `μ₀(R_u)` is an independent set in the `Q`-graph (no non-mate
  `M_k`-edge joins two vertices of `μ₀(R_u)`).
* `tri3_card_qReach_le`: for every `u ∈ U`, `|R_u ∪ S_u| ≤ k - 1`, strictly sharpening `|R_u| ≤ k - 1`
  by charging every `Q`-neighbour of `μ₀(R_u)` against `u`'s `k - 1` non-party top-`k` slots.
* `tri3_sum_card_qReach_le`: `∑ u ∈ U, |R_u ∪ S_u| ≤ 3 * (k - 1)` and `≤ |V(G)| - 3`.
* `tri3_qDeg_le_of_mate_in_R`: every vertex `x ∈ μ₀(R_u)` has at most `k - 2` `Q`-neighbours in `P`.
-/

namespace Roommates

section Tri3QBound

variable {α : Type*} [Fintype α]

/-- Pad vertices in `P` that rank party vertex `u` in their top `k`. -/
def tri3PartyR [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ₀ : Matching α) (u : α) : Finset α :=
  Finset.univ.filter fun w ↦ μ₀.val w ≠ w ∧ G.Adj w u ∧ p.rank w u ≤ k

/-- Pad vertices in `P` linked by a `Q`-edge (non-mate `M_k`-edge) to a mate of `R_u`. -/
def tri3PartyS [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ₀ : Matching α) (u : α) : Finset α :=
  Finset.univ.filter fun y ↦ μ₀.val y ≠ y ∧
    ∃ x : α, μ₀.val x ≠ x ∧ x ≠ y ∧ x ≠ μ₀.val y ∧
      G.Adj y x ∧ p.rank y x ≤ k ∧ p.rank x y ≤ k ∧
      G.Adj (μ₀.val x) u ∧ p.rank (μ₀.val x) u ≤ k

/-- Combined `Q`-reachable zone `D_u := R_u ∪ S_u` for a party vertex `u ∈ U`. -/
def tri3PartyZone [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ₀ : Matching α) (u : α) : Finset α :=
  tri3PartyR p k μ₀ u ∪ tri3PartyS p k μ₀ u

/-- **Pairwise disjointness of party `Q`-zones (Theorem 21(1)).**
For distinct `u₁, u₂ ∈ U`, the zones `D_{u₁} = R_{u₁} ∪ S_{u₁}` and `D_{u₂} = R_{u₂} ∪ S_{u₂}`
are disjoint. -/
theorem tri3_qReach_disjoint_party [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {u₁ u₂ : α} (hfu₁ : μ₀.val u₁ = u₁) (hfu₂ : μ₀.val u₂ = u₂) (hne : u₁ ≠ u₂) :
    Disjoint (tri3PartyZone p k μ₀ u₁) (tri3PartyZone p k μ₀ u₂) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  have h1 := Finset.mem_union.mp hy1
  have h2 := Finset.mem_union.mp hy2
  rcases h1 with hR1 | hS1 <;> rcases h2 with hR2 | hS2
  · have hm1 := (Finset.mem_filter.mp hR1).2
    have hm2 := (Finset.mem_filter.mp hR2).2
    exact hne (no_isKStable_card_unmatched_eq_three_pad_unique_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU hm1.1 hfu₁ hfu₂ hm1.2.1 hm1.2.2 hm2.2.1 hm2.2.2)
  · have hm1 := (Finset.mem_filter.mp hR1).2
    have hm2 := (Finset.mem_filter.mp hS2).2
    obtain ⟨x, hx, hxy, hxmy, hadj_yx, hryx, hrxy, hadj_xu2, hrxu2⟩ := hm2.2
    let v := μ₀.val y
    have hv : μ₀.val v ≠ v := by dsimp [v]; rw [μ₀.2 y]; exact hm1.1.symm
    have hvy_eq : μ₀.val v = y := μ₀.2 y
    have hvx : v ≠ x := hxmy.symm
    have hvmx : v ≠ μ₀.val x := fun h ↦ hxy (by have := congrArg μ₀.val h; dsimp [v] at this; rw [μ₀.2 y, μ₀.2 x] at this; exact this.symm)
    exact hne (tri3_qEdge_same_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hv hx hvx hvmx hfu₁ hfu₂ (hvy_eq.symm ▸ hadj_yx) (hvy_eq.symm ▸ hryx) (hvy_eq.symm ▸ hrxy)
      (hvy_eq.symm ▸ hm1.2.1) (hvy_eq.symm ▸ hm1.2.2) hadj_xu2 hrxu2)
  · have hm1 := (Finset.mem_filter.mp hS1).2
    have hm2 := (Finset.mem_filter.mp hR2).2
    obtain ⟨x, hx, hxy, hxmy, hadj_yx, hryx, hrxy, hadj_xu1, hrxu1⟩ := hm1.2
    let v := μ₀.val y
    have hv : μ₀.val v ≠ v := by dsimp [v]; rw [μ₀.2 y]; exact hm2.1.symm
    have hvy_eq : μ₀.val v = y := μ₀.2 y
    have hvx : v ≠ x := hxmy.symm
    have hvmx : v ≠ μ₀.val x := fun h ↦ hxy (by have := congrArg μ₀.val h; dsimp [v] at this; rw [μ₀.2 y, μ₀.2 x] at this; exact this.symm)
    exact hne.symm (tri3_qEdge_same_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hv hx hvx hvmx hfu₂ hfu₁ (hvy_eq.symm ▸ hadj_yx) (hvy_eq.symm ▸ hryx) (hvy_eq.symm ▸ hrxy)
      (hvy_eq.symm ▸ hm2.2.1) (hvy_eq.symm ▸ hm2.2.2) hadj_xu1 hrxu1)
  · have hm1 := (Finset.mem_filter.mp hS1).2
    have hm2 := (Finset.mem_filter.mp hS2).2
    obtain ⟨x1, hx1, hxy1, hxmy1, hadj_yx1, hryx1, hrxy1, hadj_x1u1, hrx1u1⟩ := hm1.2
    obtain ⟨x2, hx2, hxy2, hxmy2, hadj_yx2, hryx2, hrxy2, hadj_x2u2, hrx2u2⟩ := hm2.2
    let v := μ₀.val y
    have hv : μ₀.val v ≠ v := by dsimp [v]; rw [μ₀.2 y]; exact hm1.1.symm
    have hvy_eq : μ₀.val v = y := μ₀.2 y
    have hvx1 : v ≠ x1 := hxmy1.symm
    have hvmx1 : v ≠ μ₀.val x1 := fun h ↦ hxy1 (by have := congrArg μ₀.val h; dsimp [v] at this; rw [μ₀.2 y, μ₀.2 x1] at this; exact this.symm)
    have hvx2 : v ≠ x2 := hxmy2.symm
    have hvmx2 : v ≠ μ₀.val x2 := fun h ↦ hxy2 (by have := congrArg μ₀.val h; dsimp [v] at this; rw [μ₀.2 y, μ₀.2 x2] at this; exact this.symm)
    exact hne (tri3_qEdge_unique_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hv hx1 hvx1 hvmx1 hfu₁ (hvy_eq.symm ▸ hadj_yx1) (hvy_eq.symm ▸ hryx1) (hvy_eq.symm ▸ hrxy1)
      hadj_x1u1 hrx1u1
      hx2 hvx2 hvmx2 hfu₂ (hvy_eq.symm ▸ hadj_yx2) (hvy_eq.symm ▸ hryx2) (hvy_eq.symm ▸ hrxy2)
      hadj_x2u2 hrx2u2)

/-- **Mate disjointness (Theorem 21(2)).**
For every party vertex `u ∈ U`, the zone `D_u = R_u ∪ S_u` is disjoint from the mate image
`μ₀(R_u)`. -/
theorem tri3_qReach_disjoint_mates [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {u : α} (hfu : μ₀.val u = u) :
    Disjoint (tri3PartyZone p k μ₀ u) ((tri3PartyR p k μ₀ u).image μ₀.val) := by
  rw [Finset.disjoint_left]
  intro y hyD hyM
  obtain ⟨w, hwR, rfl⟩ := Finset.mem_image.mp hyM
  have hwm := (Finset.mem_filter.mp hwR).2
  rcases Finset.mem_union.mp hyD with hR | hS
  · have h1 := (Finset.mem_filter.mp hR).2
    have hprop := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU hwm.1 hfu hwm.2.1 hwm.2.2
    omega
  · have h2 := (Finset.mem_filter.mp hS).2
    obtain ⟨x, hx, hxy, hxmy, hadj_yx, hryx, hrxy, hadj_xu, hrxu⟩ := h2.2
    have hwx : w ≠ x := by
      have : x ≠ μ₀.val (μ₀.val w) := hxmy
      rw [μ₀.2 w] at this; exact this.symm
    have hwmx : w ≠ μ₀.val x := fun h ↦ hxy (by rw [h, μ₀.2 x])
    have hprop := tri3_qEdge_pad_to_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hwm.1 hx hwx hwmx hfu hadj_yx hryx hrxy hadj_xu hrxu
    have := hwm.2.2
    omega

/-- **Corollary 21(2'): `μ₀(R_u)` is an independent set in the `Q`-graph.**
No non-mate `M_k`-edge can join two vertices `x, y ∈ μ₀(R_u)`. -/
theorem tri3_mates_R_qIndep [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {u x y : α} (hfu : μ₀.val u = u)
    (hx : x ∈ (tri3PartyR p k μ₀ u).image μ₀.val)
    (hy : y ∈ (tri3PartyR p k μ₀ u).image μ₀.val)
    (hxy : x ≠ y) (hxmy : x ≠ μ₀.val y)
    (hadj : G.Adj y x) : ¬(p.rank y x ≤ k ∧ p.rank x y ≤ k) := by
  rintro ⟨hryx, hrxy⟩
  obtain ⟨wx, hwxR, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨wy, hwyR, rfl⟩ := Finset.mem_image.mp hy
  have hwx := (Finset.mem_filter.mp hwxR).2
  have hwy := (Finset.mem_filter.mp hwyR).2
  have hmx_moved : μ₀.val (μ₀.val wx) ≠ μ₀.val wx := by rw [μ₀.2 wx]; exact hwx.1.symm
  have hmy_moved : μ₀.val (μ₀.val wy) ≠ μ₀.val wy := by rw [μ₀.2 wy]; exact hwy.1.symm
  have hyS : μ₀.val wy ∈ tri3PartyS p k μ₀ u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmy_moved, μ₀.val wx, hmx_moved,
      hxy, hxmy, hadj, hryx, hrxy, ?_, ?_⟩
    · rw [μ₀.2 wx]; exact hwx.2.1
    · rw [μ₀.2 wx]; exact hwx.2.2
  have hdisj := tri3_qReach_disjoint_mates p hdeg hno hmax hab hbc hca hfa hfb hfc hU hfu
  exact Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hyS)
    (Finset.mem_image_of_mem μ₀.val hwyR)

/-- **Per-party `Q`-zone size bound (Theorem 21(3)).**
For every party vertex `u ∈ U`, `|R_u ∪ S_u| ≤ k - 1`. -/
theorem tri3_card_qReach_le [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {u : α} (hfu : μ₀.val u = u) :
    (tri3PartyZone p k μ₀ u).card ≤ k - 1 := by
  obtain ⟨⟨hadj_ab, hadj_bc, hadj_ca⟩, _, hcyc, _⟩ :=
    no_isKStable_card_unmatched_eq_three p hdeg hno hmax hab hbc hca hfa hfb hfc hU
  -- u has a party neighbour u1 ∈ U at rank 1
  have hu1 : ∃ u1 : α, μ₀.val u1 = u1 ∧ G.Adj u u1 ∧ p.rank u u1 = 1 := by
    rcases hU u hfu with rfl | rfl | rfl <;> rcases hcyc with
      ⟨r1, r2, r3, _, _, _⟩ | ⟨r1, r2, r3, _, _, _⟩
    · exact ⟨b, hfb, hadj_ab, r1⟩
    · exact ⟨c, hfc, hadj_ca.symm, r1⟩
    · exact ⟨c, hfc, hadj_bc, r2⟩
    · exact ⟨a, hfa, hadj_ab.symm, r3⟩
    · exact ⟨a, hfa, hadj_ca, r3⟩
    · exact ⟨b, hfb, hadj_bc.symm, r2⟩
  obtain ⟨u1, hfu1, hadj_uu1, hr_uu1⟩ := hu1
  -- Every y ∈ D_u has G.Adj u (μ₀ y) and 2 ≤ p.rank u (μ₀ y) ≤ k
  have hmem_prop : ∀ y ∈ tri3PartyZone p k μ₀ u,
      G.Adj u (μ₀.val y) ∧ 2 ≤ p.rank u (μ₀.val y) ∧ p.rank u (μ₀.val y) ≤ k := by
    intro y hy
    have hadj_rk : G.Adj u (μ₀.val y) ∧ p.rank u (μ₀.val y) ≤ k ∧ μ₀.val y ≠ y := by
      rcases Finset.mem_union.mp hy with hR | hS
      · have hm := (Finset.mem_filter.mp hR).2
        have hprop := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
          hab hbc hca hfa hfb hfc hU hm.1 hfu hm.2.1 hm.2.2
        exact ⟨hprop.1, hprop.2.2.2.2.1, hm.1⟩
      · have hm := (Finset.mem_filter.mp hS).2
        obtain ⟨x, hx, hxy, hxmy, hadj_yx, hryx, hrxy, hadj_xu, hrxu⟩ := hm.2
        let v := μ₀.val y
        have hv : μ₀.val v ≠ v := by dsimp [v]; rw [μ₀.2 y]; exact hm.1.symm
        have hvy_eq : μ₀.val v = y := μ₀.2 y
        have hvx : v ≠ x := hxmy.symm
        have hvmx : v ≠ μ₀.val x := fun h ↦ hxy (by have := congrArg μ₀.val h; dsimp [v] at this; rw [μ₀.2 y, μ₀.2 x] at this; exact this.symm)
        have hprop := tri3_qEdge_pad_to_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
          hv hx hvx hvmx hfu (hvy_eq.symm ▸ hadj_yx) (hvy_eq.symm ▸ hryx) (hvy_eq.symm ▸ hrxy)
          hadj_xu hrxu
        exact ⟨hprop.1, hprop.2.2.2.2.1, hm.1⟩
    have hpos := p.rank_pos u (μ₀.val y) hadj_rk.1
    have hne1 : p.rank u (μ₀.val y) ≠ 1 := by
      intro hr1
      have heq : μ₀.val y = u1 := p.rank_inj u (μ₀.val y) u1 hadj_rk.1 hadj_uu1 (hr1.trans hr_uu1.symm)
      have := congrArg μ₀.val heq
      rw [μ₀.2 y, hfu1] at this
      exact hadj_rk.2.2 (heq.trans this.symm)
    exact ⟨hadj_rk.1, by omega, hadj_rk.2.1⟩
  let f : α → ℕ := fun y ↦ p.rank u (μ₀.val y) - 2
  have hinj : Set.InjOn f (tri3PartyZone p k μ₀ u : Set α) := by
    intro y1 hy1 y2 hy2 hfeq
    have h1 := hmem_prop y1 hy1
    have h2 := hmem_prop y2 hy2
    have hr_eq : p.rank u (μ₀.val y1) = p.rank u (μ₀.val y2) := by
      dsimp only [f] at hfeq; omega
    have hmeq : μ₀.val y1 = μ₀.val y2 := p.rank_inj u (μ₀.val y1) (μ₀.val y2) h1.1 h2.1 hr_eq
    exact μ₀.val.injective hmeq
  have hsub : (tri3PartyZone p k μ₀ u).image f ⊆ Finset.range (k - 1) := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    have hp := hmem_prop y hy
    exact Finset.mem_range.mpr (by dsimp only [f]; omega)
  calc (tri3PartyZone p k μ₀ u).card
      = ((tri3PartyZone p k μ₀ u).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (k - 1)).card := Finset.card_le_card hsub
    _ = k - 1 := Finset.card_range (k - 1)

/-- **Global `Q`-zone sum bound (Theorem 21(4)).**
Summing over `U = {a, b, c}`, `∑ u ∈ U, |R_u ∪ S_u| ≤ 3 * (k - 1)` AND `≤ |V(G)| - 3`. -/
theorem tri3_sum_card_qReach_le [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c) :
    let U := Finset.univ.filter fun u : α ↦ μ₀.val u = u
    (∑ u ∈ U, (tri3PartyZone p k μ₀ u).card) ≤ 3 * (k - 1) ∧
    (∑ u ∈ U, (tri3PartyZone p k μ₀ u).card) ≤ Fintype.card α - 3 := by
  intro U
  have hU_eq : U = {a, b, c} := by
    ext z; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨hU z, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hca.symm]
  have hP_card : (Finset.univ.filter fun v : α ↦ μ₀.val v ≠ v).card = Fintype.card α - 3 := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset α)) (p := fun v : α ↦ μ₀.val v = v)
    rw [Finset.card_univ] at h1
    change U.card + (Finset.univ.filter fun v : α ↦ ¬μ₀.val v = v).card = Fintype.card α at h1
    have heq : (Finset.univ.filter fun v : α ↦ μ₀.val v ≠ v) =
        (Finset.univ.filter fun v : α ↦ ¬μ₀.val v = v) := by ext; simp
    rw [heq]; omega
  constructor
  · calc ∑ u ∈ U, (tri3PartyZone p k μ₀ u).card
        ≤ ∑ _u ∈ U, (k - 1) := Finset.sum_le_sum fun u hu ↦
          tri3_card_qReach_le p hdeg hno hmax hab hbc hca hfa hfb hfc hU (Finset.mem_filter.mp hu).2
      _ = U.card * (k - 1) := by simp
      _ = 3 * (k - 1) := by rw [hU_card]
  · have hpw : (U : Set α).PairwiseDisjoint (tri3PartyZone p k μ₀) := by
      intro u1 hu1 u2 hu2 hne
      exact tri3_qReach_disjoint_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2 hne
    have hsub : U.biUnion (tri3PartyZone p k μ₀) ⊆ Finset.univ.filter fun v : α ↦ μ₀.val v ≠ v := by
      intro y hy
      obtain ⟨u, _, hyD⟩ := Finset.mem_biUnion.mp hy
      rcases Finset.mem_union.mp hyD with hR | hS
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hR).2.1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hS).2.1⟩
    calc ∑ u ∈ U, (tri3PartyZone p k μ₀ u).card
        = (U.biUnion (tri3PartyZone p k μ₀)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ.filter fun v : α ↦ μ₀.val v ≠ v).card := Finset.card_le_card hsub
      _ = Fintype.card α - 3 := hP_card

/-- **`Q`-degree bound on mates of `R` (Theorem 21(5)).**
For every party vertex `u ∈ U` and every `x ∈ P` whose mate satisfies `(μ₀ x, u) ∈ R`, the number
of `Q`-neighbours of `x` in `P` is at most `k - 2`. -/
theorem tri3_qDeg_le_of_mate_in_R [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {u x : α} (hfu : μ₀.val u = u) (hx : μ₀.val x ≠ x)
    (hadj_mxu : G.Adj (μ₀.val x) u) (hrmxu : p.rank (μ₀.val x) u ≤ k) :
    (Finset.univ.filter fun y ↦ μ₀.val y ≠ y ∧ y ≠ x ∧ y ≠ μ₀.val x ∧
      G.Adj y x ∧ p.rank y x ≤ k ∧ p.rank x y ≤ k).card ≤ k - 2 := by
  let NQx := Finset.univ.filter fun y ↦ μ₀.val y ≠ y ∧ y ≠ x ∧ y ≠ μ₀.val x ∧
    G.Adj y x ∧ p.rank y x ≤ k ∧ p.rank x y ≤ k
  have hmx_in : μ₀.val x ∈ tri3PartyZone p k μ₀ u := by
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hadj_mxu, hrmxu⟩)
    rw [μ₀.2 x]; exact hx.symm
  have hsub : NQx ⊆ (tri3PartyZone p k μ₀ u).erase (μ₀.val x) := by
    intro y hy
    have h1 := (Finset.mem_filter.mp hy).2
    refine Finset.mem_erase.mpr ⟨h1.2.2.1, Finset.mem_union_right _ ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, x, hx, h1.2.1.symm, ?_,
      h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, hadj_mxu, hrmxu⟩
    intro heq
    have := congrArg μ₀.val heq
    rw [μ₀.2 y] at this
    exact h1.2.2.1 this.symm
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmx_in] at hle1
  have hle2 := tri3_card_qReach_le p hdeg hno hmax hab hbc hca hfa hfb hfc hU hfu
  change NQx.card ≤ k - 2
  omega

end Tri3QBound

end Roommates
