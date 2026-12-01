import RoommatesGraph.EvenDense4Struct

/-!
# Even-Order `|V| - 4` Stability Without Maximum-Degree Obstructions (Theorem 26)

This module harvests the structural reduction `even_minDeg_sub_four_no_isKStable_reduction`
(`RoommatesGraph/EvenDense4Struct.lean`, Theorem 25) to prove two strictly stronger end-statement
existence theorems generalizing `even_minDeg_sub_four_exists_isKStable` (Theorem 20):

1. `Roommates.even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction`:
   Every even-order finite simple graph `G` with `|V(G)| - 4 ≤ d_G(v) ≤ 2 * k` satisfies
   `K(G) ≤ k` provided:
   - `G` contains no `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices all have
     degree `2 * k`, AND
   - either `|V(G)| < 2 * k + 4` OR `G` contains no `6`-vertex induced `K_3 ⊔ K_3`.

2. `Roommates.even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw`:
   Every finite simple graph `G` on `|V(G)| = 2 * k + 2` vertices with
   `2 * k - 2 ≤ d_G(v) ≤ 2 * k` whose complement `Gᶜ` contains no isolated `K_{1,3}` component
   satisfies `K(G) ≤ k` (in particular covering infinite families with `K_{3,3}` and non-isolated
   `K_{1,3}` claws in `Gᶜ` and arbitrarily many degree-`2 * k` vertices, outside Theorems 20,
   `TwoHighDeg`, `DenseBound`, and `MaxDegBound`).
-/

namespace Roommates

section EvenDense4MaxDeg

variable {α : Type*} [Fintype α]

/-- If `μ₀` is a maximal `M_k`-matching in a graph of maximum degree at most `2 * k` and `μ₀` is
not `k`-stable, then some `μ₀`-unmatched vertex has degree `2 * k`. -/
private theorem exists_unmatched_deg_eq_two_mul_of_not_isKStable
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hns : ¬IsKStable G p.rank k μ₀) :
    ∃ u : α, μ₀.val u = u ∧ G.degree u = 2 * k := by
  unfold IsKStable at hns
  push_neg at hns
  obtain ⟨x, y, hblk⟩ := hns hmax.1
  obtain ⟨hadj, hne, hgx, hgy⟩ := hblk
  have hfx : μ₀.val x = x := by
    by_contra hmx
    have h1 : 1 ≤ p.rank x y := p.rank_pos x y hadj
    have h2 : p.rank x (μ₀.val x) ≤ k := hmax.2.1 x hmx
    omega
  have hfy : μ₀.val y = y := by
    by_contra hmy
    have h1 : 1 ≤ p.rank y x := p.rank_pos y x hadj.symm
    have h2 : p.rank y (μ₀.val y) ≤ k := hmax.2.1 y hmy
    omega
  rw [hfx, p.rank_self x] at hgx
  rw [hfy, p.rank_self y] at hgy
  have hdx := hmaxdeg x
  have hdy := hmaxdeg y
  by_cases hx2k : G.degree x = 2 * k
  · exact ⟨x, hfx, hx2k⟩
  · by_cases hy2k : G.degree y = 2 * k
    · exact ⟨y, hfy, hy2k⟩
    · have hrx : p.rank x y ≤ k := by omega
      have hry : p.rank y x ≤ k := by omega
      exact absurd ⟨hrx, hry⟩ (hmax.2.2 x y hfx hfy hadj)

/-- A vertex non-adjacent to three distinct other vertices has degree at most `|V| - 4`. -/
private theorem degree_le_card_sub_four_of_three_nonadj [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {u v₁ v₂ v₃ : α}
    (hv₁ : u ≠ v₁) (hv₂ : u ≠ v₂) (hv₃ : u ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hn₁ : ¬G.Adj u v₁) (hn₂ : ¬G.Adj u v₂) (hn₃ : ¬G.Adj u v₃) :
    G.degree u ≤ Fintype.card α - 4 := by
  let S : Finset α := {u, v₁, v₂, v₃}
  have hScard : S.card = 4 := by
    simp [S, hv₁, hv₂, hv₃, h12, h13, h23]
  have hsub : G.neighborFinset u ⊆ Finset.univ \ S := by
    intro w hw
    have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).1 hw
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ w, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => G.loopless u (h ▸ hadj),
      fun h => hn₁ (h ▸ hadj), fun h => hn₂ (h ▸ hadj), fun h => hn₃ (h ▸ hadj)⟩
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hScard] at hle
  exact hle

/-- **Even-order `|V| - 4` stability without maximum-degree obstructions (Theorem 26(a)).**
Every even-order finite simple graph `G` with `|V(G)| - 4 ≤ d_G(v) ≤ 2 * k` has a `k`-stable
matching for every strict profile `p`, provided:
1. `G` contains no `4`-vertex induced `K_3 ⊔ K_1` whose three triangle vertices all have degree
   `2 * k`, and
2. either `|V(G)| < 2 * k + 4` or `G` contains no `6`-vertex induced `K_3 ⊔ K_3`.

This strictly generalizes `even_minDeg_sub_four_exists_isKStable` (Theorem 20). -/
theorem even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction
    [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno_k3_k1 : ¬∃ a b c d : α,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k)
    (hcase2 : Fintype.card α < 2 * k + 4 ∨
      ¬∃ a b c x y z : α,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
        ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
        ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmax, hred⟩ :=
    even_minDeg_sub_four_no_isKStable_reduction p heven hmin hmaxdeg hno
  rcases hred with
    ⟨-, a, b, c, d, -, -, -, -, -, -, -, hab_a, hbc_a, hca_a, hda, hdb, hdc,
      ⟨hda2k, hdb2k, hdc2k⟩, -, -⟩ |
    ⟨hcard6, a, b, c, x, y, z, hUeq, hab, hac, hbc, hxy, hxz, hyz,
      hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz,
      hab_a, hbc_a, hca_a, hxy_a, hyz_a, hzx_a,
      hnax, hnay, hnaz, hnbx, hnby, hnbz, hncx, hncy, hncz⟩
  · exact hno_k3_k1 ⟨a, b, c, d, hab_a, hbc_a, hca_a, hda, hdb, hdc, hda2k, hdb2k, hdc2k⟩
  · rcases hcase2 with hcard_lt | hno_k3_k3
    · have hge6 : 6 ≤ Fintype.card α := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun w : α => μ₀.val w = w)
        omega
      obtain ⟨u, hfu, hdu2k⟩ :=
        exists_unmatched_deg_eq_two_mul_of_not_isKStable p hmaxdeg hmax (hno μ₀)
      have huU : u ∈ ({a, b, c, x, y, z} : Finset α) := by
        rw [← hUeq]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hfu⟩
      have hdu_le : G.degree u ≤ Fintype.card α - 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huU
        rcases huU with rfl | rfl | rfl | rfl | rfl | rfl
        · exact degree_le_card_sub_four_of_three_nonadj hax hay haz hxy hxz hyz hnax hnay hnaz
        · exact degree_le_card_sub_four_of_three_nonadj hbx hby hbz hxy hxz hyz hnbx hnby hnbz
        · exact degree_le_card_sub_four_of_three_nonadj hcx hcy hcz hxy hxz hyz hncx hncy hncz
        · exact degree_le_card_sub_four_of_three_nonadj hax.symm hbx.symm hcx.symm hab hac hbc
            (fun h => hnax h.symm) (fun h => hnbx h.symm) (fun h => hncx h.symm)
        · exact degree_le_card_sub_four_of_three_nonadj hay.symm hby.symm hcy.symm hab hac hbc
            (fun h => hnay h.symm) (fun h => hnby h.symm) (fun h => hncy h.symm)
        · exact degree_le_card_sub_four_of_three_nonadj haz.symm hbz.symm hcz.symm hab hac hbc
            (fun h => hnaz h.symm) (fun h => hnbz h.symm) (fun h => hncz h.symm)
      omega
    · exact hno_k3_k3 ⟨a, b, c, x, y, z, hab, hac, hbc, hxy, hxz, hyz,
        hax, hay, haz, hbx, hby, hbz, hcx, hcy, hcz,
        hab_a, hbc_a, hca_a, hxy_a, hyz_a, hzx_a,
        hnax, hnay, hnaz, hnbx, hnby, hnbz, hncx, hncy, hncz⟩

/-- Threshold form of Theorem 26(a). -/
theorem graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno_k3_k1 : ¬∃ a b c d : α,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c ∧
      G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k)
    (hcase2 : Fintype.card α < 2 * k + 4 ∨
      ¬∃ a b c x y z : α,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
        ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
        ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) :
    graphThreshold G ≤ k := by
  classical
  exact graphThreshold_le hk fun p =>
    even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction p heven hmin hmaxdeg
      hno_k3_k1 hcase2

/-- On a graph of order `2 * k + 2`, a vertex `a` of degree `2 * k` non-adjacent to `d ≠ a` is
adjacent to every vertex other than `a` and `d` (equivalently `a` has degree `1` in `Gᶜ`). -/
private theorem adj_of_deg_eq_two_mul_of_card_two_mul_add_two [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 2)
    {a d : α} (had : a ≠ d) (hna : ¬G.Adj d a) (hdeg : G.degree a = 2 * k) :
    ∀ v : α, v ≠ a → v ≠ d → G.Adj a v := by
  let T : Finset α := (Finset.univ.erase a).erase d
  have hsub : G.neighborFinset a ⊆ T := by
    intro w hw
    have hadj : G.Adj a w := (SimpleGraph.mem_neighborFinset G a w).1 hw
    refine Finset.mem_erase.2 ⟨fun h => hna (h ▸ hadj.symm),
      Finset.mem_erase.2 ⟨fun h => G.loopless a (h ▸ hadj), Finset.mem_univ w⟩⟩
  have hTcard : T.card = 2 * k := by
    have hd_mem : d ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨had.symm, Finset.mem_univ d⟩
    rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hcard]
    omega
  have heq : G.neighborFinset a = T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, hTcard])
  intro v hva hvd
  have hvT : v ∈ T := Finset.mem_erase.2 ⟨hvd, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩
  rw [← heq] at hvT
  exact (SimpleGraph.mem_neighborFinset G a v).1 hvT

/-- **Stability at order `2 * k + 2` without isolated `K_{1,3}` components in `Gᶜ` (Theorem 26(b)).**
Every finite simple graph `G` on `2 * k + 2` vertices with `2 * k - 2 ≤ d_G(v) ≤ 2 * k` whose
complement `Gᶜ` contains no isolated `K_{1,3}` connected component satisfies `K(G) ≤ k`. -/
theorem even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw
    [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 2)
    (hmin : ∀ v, 2 * k - 2 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno_iso_claw : ¬∃ a b c d : α,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c ∧
      (∀ v, v ≠ a → v ≠ d → G.Adj a v) ∧
      (∀ v, v ≠ b → v ≠ d → G.Adj b v) ∧
      (∀ v, v ≠ c → v ≠ d → G.Adj c v)) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  refine even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction p
    ⟨k + 1, by omega⟩ (fun v => by have := hmin v; omega) hmaxdeg ?_ (Or.inl (by omega))
  rintro ⟨a, b, c, d, hab_a, hbc_a, hca_a, hda, hdb, hdc, hda2k, hdb2k, hdc2k⟩
  have had : a ≠ d := fun h => hdb (h ▸ hab_a)
  have hbd : b ≠ d := fun h => hdc (h ▸ hbc_a)
  have hcd : c ≠ d := fun h => hda (h ▸ hca_a)
  exact hno_iso_claw ⟨a, b, c, d, hab_a, hbc_a, hca_a, hda, hdb, hdc,
    adj_of_deg_eq_two_mul_of_card_two_mul_add_two hcard had hda hda2k,
    adj_of_deg_eq_two_mul_of_card_two_mul_add_two hcard hbd hdb hdb2k,
    adj_of_deg_eq_two_mul_of_card_two_mul_add_two hcard hcd hdc hdc2k⟩

/-- Threshold form of Theorem 26(b): `K(G) ≤ k` for every graph `G` of order `2 * k + 2` with
`2 * k - 2 ≤ d_G(v) ≤ 2 * k` whose complement `Gᶜ` has no isolated `K_{1,3}` component. -/
theorem graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k + 2)
    (hmin : ∀ v, 2 * k - 2 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno_iso_claw : ¬∃ a b c d : α,
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c ∧
      (∀ v, v ≠ a → v ≠ d → G.Adj a v) ∧
      (∀ v, v ≠ b → v ≠ d → G.Adj b v) ∧
      (∀ v, v ≠ c → v ≠ d → G.Adj c v)) :
    graphThreshold G ≤ k := by
  classical
  exact graphThreshold_le hk fun p =>
    even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw p hcard hmin hmaxdeg hno_iso_claw

end EvenDense4MaxDeg

end Roommates
