import RoommatesGraph.MaxDegBound
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Structural and counting bounds for `|U| = 3` maximal mutual-top-`k` matchings

Continuing `RoommatesGraph.MaxDegBound`, we analyze a finite simple graph `G` with maximum degree
at most `2 * k` (`k ≥ 1`), a strict preference profile `p` with no `k`-stable matching, and a
maximal mutual-top-`k` matching `μ₀` leaving unmatched set `U = {x | μ₀ x = x}`.

Main results proved here:
* `no_isKStable_card_unmatched_eq_three_pad_to_party`: when `|U| = 3`, whenever a matched vertex
  `v ∈ P = V \ U` (with mate `w = μ₀ v`) ranks a party vertex `u ∈ U` in its top `k`, we must have
  `G.Adj u w`, `G.degree w = 2 * k`, `p.rank w u = k + 1`, and `p.rank u w + k ≤ p.rank u v`
  (in particular `p.rank u w ≤ k` and `k + 2 ≤ p.rank u v`).
* `no_isKStable_card_unmatched_eq_three_pad_unique_party`: every matched vertex `v ∈ P` ranks at
  most one party vertex `u ∈ U` in its top `k`.
* `no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched` and
  `no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul`: the set `R` of pad-to-party
  top-`k` arcs satisfies `|R| ≤ |P|` and `|R| ≤ 3 * (k - 1)`.
* `no_isKStable_card_unmatched_eq_three_master_bound`: letting `Q` be the set of ordered non-mate
  mutual-top-`k` pairs in `P × P`, every `|U| = 3` counterexample satisfies
  `6 * k - 3 ≤ Fintype.card α + 2 * R.card + Q.card`.
* `card_ge_six_mul_sub_three_of_card_unmatched_eq_three`: when `R = ∅` and `Q = ∅`,
  `6 * k - 3 ≤ Fintype.card α` (matching `Tight.G k` sharply without assuming the party-pad
  axioms of `Obstruction.lean`).
* `pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three` and
  `exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three`: at the critical order
  `|V| = 2 * k + 3`, every `|U| = 3` counterexample satisfies `4 * k - 6 ≤ 2 * |R| + |Q|`; when
  `4 ≤ k` and `Q = ∅` (`M_k(p) = μ₀`), pigeonhole forces a mate pair `{v, μ₀ v}` whose endpoints
  rank two distinct party vertices in their top `k`.
* `no_isKStable_even_card_unmatched_ge_four`: for even `|V|`, every maximal mutual-top-`k`
  matching `μ₀` leaves an even unmatched set of size `|U| ≥ 4`.
-/

namespace Roommates

section Tri3Bound

variable {α : Type*} [Fintype α]

/-- Helper matching used for the `|U| = 3` pad-to-party swap:
starting from a matching `μ₀` fixing distinct `a, b, c` and pairing `v` with `w = μ₀ v` (`v ≠ w`),
replace `{v, w}` by `{a, v}` and `{b, c}`, leaving `w` unmatched. -/
private def swapTri3 [DecidableEq α] (μ₀ : Matching α) (a b c v : α)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hv : μ₀.val v ≠ v) : Matching α := by
  let w := μ₀.val v
  have hinv : ∀ x, μ₀.val (μ₀.val x) = x := μ₀.2
  have hvw : v ≠ w := hv.symm
  have hva : v ≠ a := fun h ↦ hv (by rw [h, hfa])
  have hvb : v ≠ b := fun h ↦ hv (by rw [h, hfb])
  have hvc : v ≠ c := fun h ↦ hv (by rw [h, hfc])
  have hwa : w ≠ a := fun h ↦ hva (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfa])
  have hwb : w ≠ b := fun h ↦ hvb (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfb])
  have hwc : w ≠ c := fun h ↦ hvc (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfc])
  let f : α → α := fun x ↦
    if x = a then v
    else if x = v then a
    else if x = b then c
    else if x = c then b
    else if x = w then w
    else μ₀.val x
  have hff : ∀ x, f (f x) = x := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [f, hva]
    by_cases hxv : x = v
    · subst hxv; simp [f, hva]
    by_cases hxb : x = b
    · subst hxb; simp [f, hab.symm, hvb.symm, hbc.symm, hvc.symm, hca]
    by_cases hxc : x = c
    · subst hxc; simp [f, hca, hvc.symm, hbc.symm, hab.symm, hvb.symm]
    by_cases hxw : x = w
    · subst hxw; simp [f, hwa, hvw.symm, hwb, hwc]
    · have h1 : μ₀.val x ≠ a := fun h ↦ hxa (by rw [← hinv x, h, hfa])
      have h2 : μ₀.val x ≠ v := fun h ↦ hxw (by rw [← hinv x, h])
      have h3 : μ₀.val x ≠ b := fun h ↦ hxb (by rw [← hinv x, h, hfb])
      have h4 : μ₀.val x ≠ c := fun h ↦ hxc (by rw [← hinv x, h, hfc])
      have h5 : μ₀.val x ≠ w := fun h ↦ hxv (by rw [← hinv x, h, hinv v])
      simp [f, hxa, hxv, hxb, hxc, hxw, h1, h2, h3, h4, h5, hinv x]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- Core oriented step for the pad-to-party mate constraint: `a → b → c → a` has forward rank `1`
and backward rank `k + 1`. -/
private theorem pad_to_party_oriented [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    (hadj_ab : G.Adj a b) (hadj_bc : G.Adj b c) (hadj_ca : G.Adj c a)
    (hdega : G.degree a = 2 * k)
    (hrab : p.rank a b = 1) (hrbc : p.rank b c = 1) (hrca : p.rank c a = 1)
    (hrac : p.rank a c = k + 1) (hrcb : p.rank c b = k + 1)
    (hcross : ∀ u, μ₀.val u = u → ∀ y, μ₀.val y ≠ y → G.Adj u y → ¬(p.rank u y ≤ k ∧ p.rank y u ≤ k))
    {v : α} (hv : μ₀.val v ≠ v) (hadj_va : G.Adj v a) (hrva : p.rank v a ≤ k) :
    G.Adj a (μ₀.val v) ∧ G.degree (μ₀.val v) = 2 * k ∧
      p.rank (μ₀.val v) a = k + 1 ∧ p.rank a (μ₀.val v) + k ≤ p.rank a v ∧
      p.rank a (μ₀.val v) ≤ k ∧ k + 2 ≤ p.rank a v := by
  let w := μ₀.val v
  have hinv : ∀ x, μ₀.val (μ₀.val x) = x := μ₀.2
  have hvw : v ≠ w := hv.symm
  have hw_moved : μ₀.val w ≠ w := by
    show μ₀.val (μ₀.val v) ≠ μ₀.val v
    rw [hinv v]; exact hvw
  have hva : v ≠ a := fun h ↦ hv (by rw [h, hfa])
  have hvb : v ≠ b := fun h ↦ hv (by rw [h, hfb])
  have hvc : v ≠ c := fun h ↦ hv (by rw [h, hfc])
  have hwa : w ≠ a := fun h ↦ hva (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfa])
  have hwb : w ≠ b := fun h ↦ hvb (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfb])
  have hwc : w ≠ c := fun h ↦ hvc (by rw [← hinv v, show μ₀.val v = w from rfl, h, hfc])
  let μ' := swapTri3 μ₀ a b c v hab hbc hca hfa hfb hfc hv
  have hμ'_a : μ'.val a = v := by simp [μ', swapTri3]
  have hμ'_v : μ'.val v = a := by simp [μ', swapTri3, hva]
  have hμ'_b : μ'.val b = c := by simp [μ', swapTri3, hab.symm, hvb.symm]
  have hμ'_c : μ'.val c = b := by simp [μ', swapTri3, hca, hvc.symm, hbc.symm]
  have hμ'_w : μ'.val w = w := by simp [μ', swapTri3, hwa, hvw.symm, hwb, hwc, w]
  have hμ'_other : ∀ z, z ≠ a → z ≠ v → z ≠ b → z ≠ c → z ≠ w → μ'.val z = μ₀.val z := by
    intro z h1 h2 h3 h4 h5
    have h5' : z ≠ μ₀.val v := h5
    simp [μ', swapTri3, h1, h2, h3, h4, h5']
  have hacc : IsAcceptable G μ' := by
    intro z
    by_cases hza : z = a
    · subst hza; right; rw [hμ'_a]; exact hadj_va.symm
    by_cases hzv : z = v
    · subst hzv; right; rw [hμ'_v]; exact hadj_va
    by_cases hzb : z = b
    · subst hzb; right; rw [hμ'_b]; exact hadj_bc
    by_cases hzc : z = c
    · subst hzc; right; rw [hμ'_c]; exact hadj_bc.symm
    by_cases hzw : z = w
    · subst hzw; left; exact hμ'_w
    · rw [hμ'_other z hza hzv hzb hzc hzw]; exact hmax.1 z
  have hblk_ex : ∃ s t, G.Adj s t ∧ μ'.val s ≠ t ∧
      p.rank s t + k ≤ p.rank s (μ'.val s) ∧ p.rank t s + k ≤ p.rank t (μ'.val t) := by
    by_contra hnb
    push_neg at hnb
    refine hno μ' ⟨hacc, fun s t hblk ↦ ?_⟩
    exact absurd hblk.2.2.2 (not_le.mpr (hnb s t hblk.1 hblk.2.1 hblk.2.2.1))
  obtain ⟨s, t, hadj_st, hne_st, hgain_s, hgain_t⟩ := hblk_ex
  have hk1 : 1 ≤ k := by
    have := p.rank_pos v a hadj_va
    omega
  have hmem_acw : ∀ z y, G.Adj z y → μ'.val z ≠ y → p.rank z y + k ≤ p.rank z (μ'.val z) →
      z = a ∨ z = c ∨ z = w := by
    intro z y hadj_zy hne_zy hgain
    have hpos : 1 ≤ p.rank z y := p.rank_pos z y hadj_zy
    by_contra hnot
    push_neg at hnot
    obtain ⟨hza, hzc, hzw⟩ := hnot
    by_cases hzv : z = v
    · rw [hzv] at hgain hpos
      rw [hμ'_v] at hgain
      omega
    by_cases hzb : z = b
    · rw [hzb] at hgain hpos
      rw [hμ'_b] at hgain
      omega
    · rw [hμ'_other z hza hzv hzb hzc hzw] at hgain
      have hfz : μ₀.val z ≠ z := fun h ↦ by
        rcases hU z h with rfl | rfl | rfl
        · exact hza rfl
        · exact hzb rfl
        · exact hzc rfl
      have hle := hmax.2.1 z hfz
      omega
  have hs := hmem_acw s t hadj_st hne_st hgain_s
  have hne_ts : μ'.val t ≠ s := fun h ↦ hne_st (by rw [← h, μ'.2 t])
  have ht := hmem_acw t s hadj_st.symm hne_ts hgain_t
  have hst_ne : s ≠ t := G.ne_of_adj hadj_st
  have hno_ac : ¬(G.Adj a c ∧ p.rank a c + k ≤ p.rank a (μ'.val a)) := by
    rintro ⟨_, hga⟩
    rw [hμ'_a, hrac] at hga
    have hle := p.rank_le a v hadj_va.symm
    omega
  have hno_cw : ¬(G.Adj c w ∧ p.rank c w + k ≤ p.rank c (μ'.val c)) := by
    rintro ⟨hcw, hgc⟩
    rw [hμ'_c, hrcb] at hgc
    have hpos := p.rank_pos c w hcw
    have heq : p.rank c w = p.rank c a := by omega
    exact hwa (p.rank_inj c w a hcw hadj_ca heq)
  have haw_blk : G.Adj a w ∧ p.rank a w + k ≤ p.rank a (μ'.val a) ∧
      p.rank w a + k ≤ p.rank w (μ'.val w) := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact absurd rfl hst_ne
    · exact absurd ⟨hadj_st, hgain_s⟩ hno_ac
    · exact ⟨hadj_st, hgain_s, hgain_t⟩
    · exact absurd ⟨hadj_st.symm, hgain_t⟩ hno_ac
    · exact absurd rfl hst_ne
    · exact absurd ⟨hadj_st, hgain_s⟩ hno_cw
    · exact ⟨hadj_st.symm, hgain_t, hgain_s⟩
    · exact absurd ⟨hadj_st.symm, hgain_t⟩ hno_cw
    · exact absurd rfl hst_ne
  obtain ⟨hadj_aw, hga, hgw⟩ := haw_blk
  rw [hμ'_a] at hga
  rw [hμ'_w, p.rank_self w] at hgw
  have hdegw_le := hdeg w
  have hrav_le := p.rank_le a v hadj_va.symm
  have hraw_le : p.rank a w ≤ k := by omega
  have hnc := hcross a hfa w hw_moved hadj_aw
  have hrwa_gt : k < p.rank w a := by
    by_contra hle
    push_neg at hle
    exact hnc ⟨hraw_le, hle⟩
  have hrwa_eq : p.rank w a = k + 1 := by omega
  have hdegw_eq : G.degree w = 2 * k := by omega
  have hraw_pos := p.rank_pos a w hadj_aw
  have hraw_ne1 : p.rank a w ≠ 1 := fun h ↦ hwb (p.rank_inj a w b hadj_aw hadj_ab (by omega))
  exact ⟨hadj_aw, hdegw_eq, hrwa_eq, hga, hraw_le, by omega⟩

open Classical in
/-- **Pad-to-party mate constraint for `|U| = 3`.**
If `Δ(G) ≤ 2 * k`, `p` has no `k`-stable matching, and `μ₀` is a maximal mutual-top-`k` matching
with exactly three unmatched vertices `a, b, c`, then whenever a matched vertex `v` (`μ₀ v ≠ v`,
with mate `w = μ₀ v`) ranks an unmatched vertex `u` (`μ₀ u = u`) in its top `k`, we must have:
* `G.Adj u w`,
* `G.degree w = 2 * k`,
* `p.rank w u = k + 1`,
* `p.rank u w + k ≤ p.rank u v` (hence `p.rank u w ≤ k` and `k + 2 ≤ p.rank u v`). -/
theorem no_isKStable_card_unmatched_eq_three_pad_to_party {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c)
    {v u : α} (hv : μ₀.val v ≠ v) (hfu : μ₀.val u = u)
    (hadj_vu : G.Adj v u) (hrvu : p.rank v u ≤ k) :
    G.Adj u (μ₀.val v) ∧ G.degree (μ₀.val v) = 2 * k ∧
      p.rank (μ₀.val v) u = k + 1 ∧ p.rank u (μ₀.val v) + k ≤ p.rank u v ∧
      p.rank u (μ₀.val v) ≤ k ∧ k + 2 ≤ p.rank u v := by
  obtain ⟨⟨hadj_ab, hadj_bc, hadj_ca⟩, ⟨hdega, hdegb, hdegc⟩, hcyc, hcross⟩ :=
    no_isKStable_card_unmatched_eq_three p hdeg hno hmax hab hbc hca hfa hfb hfc hU
  rcases hU u hfu with rfl | rfl | rfl <;> rcases hcyc with
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact pad_to_party_oriented p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hadj_ab hadj_bc hadj_ca hdega h1 h2 h3 h4 h6 hcross hv hadj_vu hrvu
  · exact pad_to_party_oriented p hdeg hno hmax hca.symm hbc.symm hab.symm hfa hfc hfb
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ca.symm hadj_bc.symm hadj_ab.symm hdega h1 h2 h3 h4 h6 hcross hv hadj_vu hrvu
  · exact pad_to_party_oriented p hdeg hno hmax hbc hca hab hfb hfc hfa
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_bc hadj_ca hadj_ab hdegb h2 h3 h1 h5 h4 hcross hv hadj_vu hrvu
  · exact pad_to_party_oriented p hdeg hno hmax hab.symm hca.symm hbc.symm hfb hfa hfc
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ab.symm hadj_ca.symm hadj_bc.symm hdegb h3 h1 h2 h6 h5 hcross hv hadj_vu hrvu
  · exact pad_to_party_oriented p hdeg hno hmax hca hab hbc hfc hfa hfb
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ca hadj_ab hadj_bc hdegc h3 h1 h2 h6 h5 hcross hv hadj_vu hrvu
  · exact pad_to_party_oriented p hdeg hno hmax hbc.symm hab.symm hca.symm hfc hfb hfa
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_bc.symm hadj_ab.symm hadj_ca.symm hdegc h2 h3 h1 h5 h4 hcross hv hadj_vu hrvu

/-- **Unique party target per pad in `|U| = 3`.**
Every `μ₀`-matched vertex `v` ranks at most one unmatched vertex `u ∈ U` in its top `k`. -/
theorem no_isKStable_card_unmatched_eq_three_pad_unique_party
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c)
    {v u₁ u₂ : α} (hv : μ₀.val v ≠ v) (hfu₁ : μ₀.val u₁ = u₁) (hfu₂ : μ₀.val u₂ = u₂)
    (hadj₁ : G.Adj v u₁) (hr₁ : p.rank v u₁ ≤ k)
    (hadj₂ : G.Adj v u₂) (hr₂ : p.rank v u₂ ≤ k) :
    u₁ = u₂ := by
  have h1 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
    hab hbc hca hfa hfb hfc hU hv hfu₁ hadj₁ hr₁
  have h2 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
    hab hbc hca hfa hfb hfc hU hv hfu₂ hadj₂ hr₂
  exact p.rank_inj (μ₀.val v) u₁ u₂ h1.1.symm h2.1.symm (by rw [h1.2.2.1, h2.2.2.1])

open Classical in
/-- The number of pad-to-party top-`k` arcs `(v, u)` (`v ∈ P, u ∈ U, rank_v(u) ≤ k`) is at most
`|P| = Fintype.card α - 3`. -/
theorem no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c) :
    let P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
    let U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
    ((P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)).card ≤ P.card := by
  intro P U
  set R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
  have hinj : Set.InjOn Prod.fst (R : Set (α × α)) := by
    rintro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 hv_eq
    simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_product, P, U,
      Finset.mem_univ, true_and] at h1 h2
    dsimp only at hv_eq
    subst hv_eq
    congr 1
    exact no_isKStable_card_unmatched_eq_three_pad_unique_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU h1.1.1 h1.1.2 h2.1.2 h1.2.1 h1.2.2 h2.2.1 h2.2.2
  have hsub : R.image Prod.fst ⊆ P := by
    intro v hv
    obtain ⟨⟨v', u⟩, hvu, rfl⟩ := Finset.mem_image.mp hv
    exact ((Finset.mem_product.mp (Finset.mem_filter.mp hvu).1).1)
  calc R.card = (R.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.card := Finset.card_le_card hsub

open Classical in
/-- The number of pad-to-party top-`k` arcs `(v, u)` is at most `3 * (k - 1)`. -/
theorem no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c) :
    let P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
    let U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
    ((P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)).card ≤ 3 * (k - 1) := by
  intro P U
  set R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
  have hU_eq : U = {a, b, c} := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hU x, ?_⟩
    rintro (rfl | rfl | rfl) <;> assumption
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  -- Map `R` injectively into `U ×ˢ Finset.range (k - 1)` via `(v, u) ↦ (u, p.rank u v - (k + 2))`.
  let f : α × α → α × ℕ := fun e ↦ (e.2, p.rank e.2 e.1 - (k + 2))
  have hinj : Set.InjOn f (R : Set (α × α)) := by
    rintro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 hf
    simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_product, P, U,
      Finset.mem_univ, true_and] at h1 h2
    have hu : u₁ = u₂ := congrArg Prod.fst hf
    subst hu
    have hpt1 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU h1.1.1 h1.1.2 h1.2.1 h1.2.2
    have hpt2 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU h2.1.1 h2.1.2 h2.2.1 h2.2.2
    have hr : p.rank u₁ v₁ - (k + 2) = p.rank u₁ v₂ - (k + 2) := congrArg Prod.snd hf
    congr 1
    exact p.rank_inj u₁ v₁ v₂ h1.2.1.symm h2.2.1.symm (by omega)
  have hsub : R.image f ⊆ U ×ˢ Finset.range (k - 1) := by
    intro q hq
    obtain ⟨⟨v, u⟩, hvu, rfl⟩ := Finset.mem_image.mp hq
    simp only [R, Finset.mem_filter, Finset.mem_product, P, U, Finset.mem_univ, true_and] at hvu
    have hpt := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU hvu.1.1 hvu.1.2 hvu.2.1 hvu.2.2
    have hle : p.rank u v ≤ 2 * k := le_trans (p.rank_le u v hvu.2.1.symm) (hdeg u)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.1.2⟩,
      Finset.mem_range.mpr (by dsimp only [f]; omega)⟩
  calc R.card = (R.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (U ×ˢ Finset.range (k - 1)).card := Finset.card_le_card hsub
    _ = U.card * (Finset.range (k - 1)).card := Finset.card_product _ _
    _ = 3 * (k - 1) := by rw [hU_card, Finset.card_range]

open Classical in
/-- **Master order-and-edge-count bound for `|U| = 3`.**
Let `P = {v | μ₀ v ≠ v}`, `U = {u | μ₀ u = u}` (`|U| = 3`),
`R = {(v, u) ∈ P × U | G.Adj v u ∧ p.rank v u ≤ k}` (pad-to-party top-`k` arcs), and
`Q = {(x, y) ∈ P × P | G.Adj x y ∧ y ≠ μ₀ x ∧ p.rank x y ≤ k ∧ p.rank y x ≤ k}` (ordered non-mate
mutual-top-`k` pairs in `P`). Then for every `k ≥ 1` and every `|U| = 3` counterexample profile on
a graph with `Δ(G) ≤ 2 * k`,
`6 * k - 3 ≤ Fintype.card α + 2 * R.card + Q.card`. -/
theorem no_isKStable_card_unmatched_eq_three_master_bound
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c) :
    let P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
    let U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
    let R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
    let Q := (P ×ˢ P).filter
      (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
    6 * k - 3 ≤ Fintype.card α + 2 * R.card + Q.card := by
  intro P U R Q
  obtain ⟨⟨hadj_ab, hadj_bc, hadj_ca⟩, ⟨hdega, hdegb, hdegc⟩, _, _⟩ :=
    no_isKStable_card_unmatched_eq_three p hdeg hno hmax hab hbc hca hfa hfb hfc hU
  have hU_eq : U = {a, b, c} := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hU x, ?_⟩
    rintro (rfl | rfl | rfl) <;> assumption
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  have hPU_card : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    simpa [P, U, add_comm] using this
  -- Helper: double-counting `∑ x ∈ s, (t.filter (q x)).card = ((s ×ˢ t).filter (fun e ↦ q e.1 e.2)).card`.
  have hdouble : ∀ (s t : Finset α) (q : α → α → Prop) [∀ x y, Decidable (q x y)],
      ∑ x ∈ s, (t.filter (fun y ↦ q x y)).card =
        ((s ×ˢ t).filter (fun e ↦ q e.1 e.2)).card := by
    intro s t q _
    simp only [Finset.card_filter, Finset.sum_product]
  -- Step 1: For each `v ∈ P`, let `T(v) = {y ∈ N(v) | y ≠ μ₀ v ∧ p.rank v y ≤ k}`.
  -- Then `G.degree v ≤ 2 * (T v).card + 2`.
  let T : α → Finset α := fun v ↦
    (G.neighborFinset v).filter (fun y ↦ y ≠ μ₀.val v ∧ p.rank v y ≤ k)
  have hdeg_le_T : ∀ v ∈ P, G.degree v ≤ 2 * (T v).card + 2 := by
    intro v hv
    have hvm : μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
    have hadj_m : G.Adj v (μ₀.val v) := (hmax.1 v).resolve_left hvm
    have hrm_le : p.rank v (μ₀.val v) ≤ k := hmax.2.1 v hvm
    let S := (G.neighborFinset v).filter (fun y ↦ p.rank v y ≤ k)
    have hm_in_S : μ₀.val v ∈ S :=
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_m, hrm_le⟩
    have hT_eq : T v = S.erase (μ₀.val v) := by
      ext y
      simp only [T, S, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      tauto
    have hS_card : S.card = min k (G.degree v) := by
      have hbij : S.card = (Finset.range (min k (G.degree v))).card := by
        refine Finset.card_bij (fun y _ ↦ p.rank v y - 1) ?_ ?_ ?_
        · intro y hy
          simp only [S, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
          have h1 := p.rank_pos v y hy.1
          have h2 := p.rank_le v y hy.1
          exact Finset.mem_range.mpr (by dsimp only; omega)
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [S, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
          have h1 := p.rank_pos v y₁ hy₁.1
          have h2 := p.rank_pos v y₂ hy₂.1
          dsimp only at heq
          exact p.rank_inj v y₁ y₂ hy₁.1 hy₂.1 (by omega)
        · intro r hr
          rw [Finset.mem_range] at hr
          obtain ⟨y, hadj_vy, hry⟩ := p.exists_rank_eq v (r := r + 1) (by omega) (by omega)
          refine ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_vy,
            by omega⟩, by dsimp only; omega⟩
      rwa [Finset.card_range] at hbij
    have hT_card : (T v).card = min k (G.degree v) - 1 := by
      rw [hT_eq, Finset.card_erase_of_mem hm_in_S, hS_card]
    have hdeg_pos : 1 ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨μ₀.val v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_m⟩
    have hdeg_le := hdeg v
    omega
  -- Step 2: Sum `G.degree v` over `v ∈ P` and decompose into mates, `E_PP`, and `E_PU`.
  let E_PP := (P ×ˢ P).filter (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1)
  let E_PU := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2)
  have hsum_deg : ∑ v ∈ P, G.degree v = P.card + E_PP.card + E_PU.card := by
    have hpart : ∀ v ∈ P, G.degree v = 1 +
        (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v)).card +
        (U.filter (fun y ↦ G.Adj v y)).card := by
      intro v hv
      have hvm : μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
      have hadj_m : G.Adj v (μ₀.val v) := (hmax.1 v).resolve_left hvm
      have hm_mem : μ₀.val v ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_m
      have hm_P : μ₀.val v ∈ P := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun h ↦ hvm (by have h' := μ₀.2 v; rw [h] at h'; exact h')⟩
      let S1 : Finset α := {μ₀.val v}
      let S2 : Finset α := P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v)
      let S3 : Finset α := U.filter (fun y ↦ G.Adj v y)
      have hdisj1 : Disjoint S1 S2 := by
        rw [Finset.disjoint_singleton_left]; simp [S2]
      have hdisj2 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hyU : μ₀.val y = y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2
        rcases Finset.mem_union.mp hy1 with hy1 | hy1
        · rw [Finset.mem_singleton] at hy1
          subst hy1
          exact (Finset.mem_filter.mp hm_P).2 hyU
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2 hyU
      have hunion : S1 ∪ S2 ∪ S3 = G.neighborFinset v := by
        ext y
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, P, U, Finset.mem_univ, true_and]
        constructor
        · rintro ((rfl | ⟨_, hadj, _⟩) | ⟨_, hadj⟩)
          · exact hadj_m
          · exact hadj
          · exact hadj
        · intro hadj
          by_cases h1 : μ₀.val y = y
          · exact Or.inr ⟨h1, hadj⟩
          · by_cases h2 : y = μ₀.val v
            · exact Or.inl (Or.inl h2)
            · exact Or.inl (Or.inr ⟨h1, hadj, h2⟩)
      calc G.degree v = (G.neighborFinset v).card := (SimpleGraph.card_neighborFinset_eq_degree G v).symm
        _ = (S1 ∪ S2 ∪ S3).card := by rw [hunion]
        _ = S1.card + S2.card + S3.card := by
            rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
        _ = 1 + S2.card + S3.card := by rw [Finset.card_singleton]
    calc ∑ v ∈ P, G.degree v
        = ∑ v ∈ P, (1 + (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v)).card +
            (U.filter (fun y ↦ G.Adj v y)).card) := Finset.sum_congr rfl hpart
      _ = (∑ _v ∈ P, 1) +
            (∑ v ∈ P, (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v)).card) +
            (∑ v ∈ P, (U.filter (fun y ↦ G.Adj v y)).card) := by
          simp only [Finset.sum_add_distrib]
      _ = P.card + E_PP.card + E_PU.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_one,
            hdouble P P (fun v y ↦ G.Adj v y ∧ y ≠ μ₀.val v),
            hdouble P U (fun v y ↦ G.Adj v y)]
  -- Step 3: `E_PU.card = 6 * k - 6` (each of `a, b, c` has degree `2 * k` and 2 neighbours in `U`).
  have hE_PU : E_PU.card = 6 * k - 6 := by
    have hdeg_U : ∀ u ∈ U, (P.filter (fun v ↦ G.Adj u v)).card = 2 * k - 2 := by
      intro u hu
      have hsub_u : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x →
          G.Adj x y → G.Adj x z → G.degree x = 2 * k →
          (∀ w, μ₀.val w = w → w = x ∨ w = y ∨ w = z) →
          μ₀.val y = y → μ₀.val z = z →
          (P.filter (fun v ↦ G.Adj x v)).card = 2 * k - 2 := by
        intro x y z hxy hyz hzx hax_y hax_z hdx hUx hfy hfz
        have hEq : P.filter (fun v ↦ G.Adj x v) = ((G.neighborFinset x).erase y).erase z := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, P,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvp, hxv⟩
            refine ⟨fun hvz ↦ hvp (by rw [hvz, hfz]), fun hvy ↦ hvp (by rw [hvy, hfy]), hxv⟩
          · rintro ⟨hvz, hvy, hxv⟩
            refine ⟨fun hfv ↦ ?_, hxv⟩
            rcases hUx v hfv with rfl | rfl | rfl
            · exact G.loopless _ hxv
            · exact hvy rfl
            · exact hvz rfl
        have hmem_z : z ∈ (G.neighborFinset x).erase y :=
          Finset.mem_erase.mpr ⟨hyz.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr hax_z⟩
        have hmem_y : y ∈ G.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hax_y
        rw [hEq, Finset.card_erase_of_mem hmem_z, Finset.card_erase_of_mem hmem_y,
          SimpleGraph.card_neighborFinset_eq_degree, hdx]
        omega
      rcases hU u (Finset.mem_filter.mp hu).2 with hu_eq | hu_eq | hu_eq
      · rw [hu_eq]; exact hsub_u a b c hab hbc hca hadj_ab hadj_ca.symm hdega hU hfb hfc
      · rw [hu_eq]; exact hsub_u b c a hbc hca hab hadj_bc hadj_ab.symm hdegb
          (fun w hw ↦ by rcases hU w hw with h | h | h <;> tauto) hfc hfa
      · rw [hu_eq]; exact hsub_u c a b hca hab hbc hadj_ca hadj_bc.symm hdegc
          (fun w hw ↦ by rcases hU w hw with h | h | h <;> tauto) hfa hfb
    have hswap : E_PU.card = ((U ×ˢ P).filter (fun e ↦ G.Adj e.1 e.2)).card := by
      refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨v, u⟩ h
        simp only [E_PU, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
      · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2.symm⟩, rfl⟩
    rw [hswap, ← hdouble U P (fun u v ↦ G.Adj u v), Finset.sum_congr rfl hdeg_U,
      Finset.sum_const, hU_card, smul_eq_mul]
    omega
  -- Step 4: Decompose `∑ v ∈ P, (T v).card = R.card + A.card`, where `A ⊆ E_PP` is the set of
  -- non-mate pad-to-pad top-`k` arcs. Then `2 * A.card ≤ E_PP.card + Q.card`.
  let A := (P ×ˢ P).filter (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k)
  have hsum_T : ∑ v ∈ P, (T v).card = R.card + A.card := by
    have hpart_T : ∀ v ∈ P, (T v).card =
        (U.filter (fun u ↦ G.Adj v u ∧ p.rank v u ≤ k)).card +
        (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v ∧ p.rank v y ≤ k)).card := by
      intro v hv
      have hvm : μ₀.val v ≠ v := (Finset.mem_filter.mp hv).2
      let T1 := U.filter (fun u ↦ G.Adj v u ∧ p.rank v u ≤ k)
      let T2 := P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v ∧ p.rank v y ≤ k)
      have hdisj : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2
      have hun : T1 ∪ T2 = T v := by
        ext y
        simp only [T1, T2, T, Finset.mem_union, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, P, U, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hyU, hadj, hr⟩ | ⟨_, hadj, hne, hr⟩)
          · refine ⟨hadj, fun heq ↦ ?_, hr⟩
            rw [heq, μ₀.2 v] at hyU
            exact hvm hyU.symm
          · exact ⟨hadj, hne, hr⟩
        · rintro ⟨hadj, hne, hr⟩
          by_cases hyU : μ₀.val y = y
          · exact Or.inl ⟨hyU, hadj, hr⟩
          · exact Or.inr ⟨hyU, hadj, hne, hr⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    calc ∑ v ∈ P, (T v).card
        = ∑ v ∈ P, ((U.filter (fun u ↦ G.Adj v u ∧ p.rank v u ≤ k)).card +
            (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v ∧ p.rank v y ≤ k)).card) :=
          Finset.sum_congr rfl hpart_T
      _ = (∑ v ∈ P, (U.filter (fun u ↦ G.Adj v u ∧ p.rank v u ≤ k)).card) +
          (∑ v ∈ P, (P.filter (fun y ↦ G.Adj v y ∧ y ≠ μ₀.val v ∧ p.rank v y ≤ k)).card) :=
          Finset.sum_add_distrib
      _ = R.card + A.card := by
          rw [hdouble P U (fun v u ↦ G.Adj v u ∧ p.rank v u ≤ k),
            hdouble P P (fun v y ↦ G.Adj v y ∧ y ≠ μ₀.val v ∧ p.rank v y ≤ k)]
  -- Inclusion-exclusion on `A` and `A_rev`: `2 * A.card ≤ E_PP.card + Q.card`.
  let A_rev := A.image Prod.swap
  have hA_rev_card : A_rev.card = A.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hunion_sub : A ∪ A_rev ⊆ E_PP := by
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_union.mp hxy with h | h
    · simp only [A, Finset.mem_filter, Finset.mem_product] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h.1, h.2.1, h.2.2.1⟩
    · obtain ⟨⟨y', x'⟩, hyx, heq⟩ := Finset.mem_image.mp h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [A, Finset.mem_filter, Finset.mem_product] at hyx
      have hne' : y' ≠ μ₀.val x' := fun heq ↦ hyx.2.2.1 (by rw [heq, μ₀.2 x'])
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyx.1.2, hyx.1.1⟩, hyx.2.1.symm, hne'⟩
  have hinter_sub : A ∩ A_rev ⊆ Q := by
    intro ⟨x, y⟩ hxy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hxy
    simp only [A, Finset.mem_filter, Finset.mem_product] at h1
    obtain ⟨⟨y', x'⟩, hyx, heq⟩ := Finset.mem_image.mp h2
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_product] at hyx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hyx.2.2.2⟩
  have h2A : 2 * A.card ≤ E_PP.card + Q.card := by
    have hinc := Finset.card_union_add_card_inter A A_rev
    have hle1 : (A ∪ A_rev).card ≤ E_PP.card := Finset.card_le_card hunion_sub
    have hle2 : (A ∩ A_rev).card ≤ Q.card := Finset.card_le_card hinter_sub
    omega
  -- Step 5: Combine everything!
  have hsum_le : ∑ v ∈ P, G.degree v ≤ ∑ v ∈ P, (2 * (T v).card + 2) :=
    Finset.sum_le_sum hdeg_le_T
  have hsum_rhs : ∑ v ∈ P, (2 * (T v).card + 2) = 2 * (R.card + A.card) + 2 * P.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_T, Finset.sum_const, smul_eq_mul]
    omega
  rw [hsum_deg, hE_PU, hsum_rhs] at hsum_le
  omega

open Classical in
/-- **Sharp `6 * k - 3` order bound for `|U| = 3` without pad-to-party or non-mate `M_k` edges.**
If no matched vertex ranks a party vertex in its top `k` and no non-mate pair in `P` lies in
`M_k(p)`, then `6 * k - 3 ≤ Fintype.card α`. This generalizes `ObstructionMin.lean` to arbitrary
`|U| = 3` counterexample profiles without assuming the party-pad axioms of `Obstruction.lean`. -/
theorem card_ge_six_mul_sub_three_of_card_unmatched_eq_three
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c)
    (hnoR : ∀ v u, μ₀.val v ≠ v → μ₀.val u = u → G.Adj v u → k < p.rank v u)
    (hnoQ : ∀ x y, μ₀.val x ≠ x → μ₀.val y ≠ y → G.Adj x y → y ≠ μ₀.val x →
      ¬(p.rank x y ≤ k ∧ p.rank y x ≤ k)) :
    6 * k - 3 ≤ Fintype.card α := by
  have hm := no_isKStable_card_unmatched_eq_three_master_bound p hk hdeg hno hmax
    hab hbc hca hfa hfb hfc hU
  dsimp only at hm
  set P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
  set U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
  set R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
  set Q := (P ×ˢ P).filter
    (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
  have hR0 : R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨v, u⟩ h
    simp only [R, Finset.mem_filter, Finset.mem_product, P, U, Finset.mem_univ, true_and] at h
    exact absurd h.2.2 (not_le.mpr (hnoR v u h.1.1 h.1.2 h.2.1))
  have hQ0 : Q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    simp only [Q, Finset.mem_filter, Finset.mem_product, P, Finset.mem_univ, true_and] at h
    exact hnoQ x y h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2
  rw [hR0, hQ0, Finset.card_empty] at hm
  omega

open Classical in
/-- **Critical-order excess bound at `|V| = 2 * k + 3`.**
Every `|U| = 3` counterexample profile on a graph of order `2 * k + 3` with `Δ(G) ≤ 2 * k`
satisfies `4 * k - 6 ≤ 2 * R.card + Q.card`. -/
theorem pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hcard : Fintype.card α = 2 * k + 3)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c) :
    let P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
    let U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
    let R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
    let Q := (P ×ˢ P).filter
      (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
    4 * k - 6 ≤ 2 * R.card + Q.card := by
  have hm := no_isKStable_card_unmatched_eq_three_master_bound p hk hdeg hno hmax
    hab hbc hca hfa hfb hfc hU
  dsimp only at hm ⊢
  rw [hcard] at hm
  omega

open Classical in
/-- **Phase-transition mate collision at `k ≥ 4`, `|V| = 2 * k + 3`, `M_k(p) = μ₀`.**
Whereas at `k = 3`, `|V| = 9` every certified witness places at most one pad-to-party top-`k`
arc on each of the `3` mate pairs (`|R| = 3 = k`, `Q = ∅`), for every `k ≥ 4` any `|U| = 3`
counterexample on `2 * k + 3` vertices with `Δ(G) ≤ 2 * k` and `Q = ∅` forces `|R| ≥ 2 * k - 3 > k`
and hence a mate pair `{v, μ₀ v}` whose two endpoints rank two distinct party vertices `u₁ ≠ u₂`
in their top `k` (with full pad-to-party rank constraints). -/
theorem exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 4 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hcard : Fintype.card α = 2 * k + 3)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c)
    (hnoQ : ∀ x y, μ₀.val x ≠ x → μ₀.val y ≠ y → G.Adj x y → y ≠ μ₀.val x →
      ¬(p.rank x y ≤ k ∧ p.rank y x ≤ k)) :
    ∃ v u₁ u₂ : α, μ₀.val v ≠ v ∧ μ₀.val u₁ = u₁ ∧ μ₀.val u₂ = u₂ ∧ u₁ ≠ u₂ ∧
      G.Adj v u₁ ∧ p.rank v u₁ ≤ k ∧
      G.Adj (μ₀.val v) u₂ ∧ p.rank (μ₀.val v) u₂ ≤ k := by
  set P := Finset.univ.filter (fun v : α ↦ μ₀.val v ≠ v)
  set U := Finset.univ.filter (fun u : α ↦ μ₀.val u = u)
  set R := (P ×ˢ U).filter (fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k)
  set Q := (P ×ˢ P).filter
    (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
  have hex := pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three p (by omega) hdeg hcard
    hno hmax hab hbc hca hfa hfb hfc hU
  dsimp only at hex
  have hQ0 : Q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    simp only [Q, Finset.mem_filter, Finset.mem_product, P, Finset.mem_univ, true_and] at h
    exact hnoQ x y h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2
  change 4 * k - 6 ≤ 2 * R.card + Q.card at hex
  rw [hQ0, Finset.card_empty] at hex
  have hR_ge : 2 * k - 3 ≤ R.card := by omega
  -- `S = R.image Prod.fst ⊆ P` has `S.card = R.card ≥ 2 * k - 3`.
  set S := R.image Prod.fst
  have hinj : Set.InjOn Prod.fst (R : Set (α × α)) := by
    rintro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 hv_eq
    simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_product, P, U,
      Finset.mem_univ, true_and] at h1 h2
    dsimp only at hv_eq
    subst hv_eq
    congr 1
    exact no_isKStable_card_unmatched_eq_three_pad_unique_party p hdeg hno hmax
      hab hbc hca hfa hfb hfc hU h1.1.1 h1.1.2 h2.1.2 h1.2.1 h1.2.2 h2.2.1 h2.2.2
  have hS_card : S.card = R.card := Finset.card_image_of_injOn hinj
  have hS_sub : S ⊆ P := by
    intro v hv
    obtain ⟨⟨v', u⟩, hvu, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hvu).1).1
  have hU_eq : U = {a, b, c} := by
    ext x
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hU x, ?_⟩
    rintro (rfl | rfl | rfl) <;> assumption
  have hU_card : U.card = 3 := by
    rw [hU_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  have hPU_card : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    simpa [P, U, add_comm] using this
  have hP_card : P.card = 2 * k := by omega
  have hSm_sub : S.image μ₀.val ⊆ P := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hvP : μ₀.val v ≠ v := (Finset.mem_filter.mp (hS_sub hv)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hvP (by have h' := μ₀.2 v; rw [h] at h'; exact h')⟩
  have hSm_card : (S.image μ₀.val).card = S.card :=
    Finset.card_image_of_injective _ μ₀.val.injective
  -- Since `S.card + (S.image μ₀.val).card = 2 * R.card ≥ 4 * k - 6 > 2 * k = P.card` (as `k ≥ 4`),
  -- `S` and `S.image μ₀.val` cannot be disjoint.
  have hnot_disj : ¬Disjoint S (S.image μ₀.val) := by
    intro hdisj
    have hle : (S ∪ S.image μ₀.val).card ≤ P.card :=
      Finset.card_le_card (Finset.union_subset hS_sub hSm_sub)
    rw [Finset.card_union_of_disjoint hdisj, hSm_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨w, hwS, hwSm⟩ := hnot_disj
  obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hwSm
  obtain ⟨⟨v', u₁⟩, hvu₁, hv_eq⟩ := Finset.mem_image.mp hvS
  dsimp only at hv_eq; subst hv_eq
  obtain ⟨⟨w', u₂⟩, hwu₂, hw_eq⟩ := Finset.mem_image.mp hwS
  dsimp only at hw_eq; subst hw_eq
  simp only [R, Finset.mem_filter, Finset.mem_product, P, U, Finset.mem_univ, true_and] at hvu₁ hwu₂
  have hpt1 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
    hab hbc hca hfa hfb hfc hU hvu₁.1.1 hvu₁.1.2 hvu₁.2.1 hvu₁.2.2
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have : p.rank (μ₀.val v') u₁ = k + 1 := hpt1.2.2.1
    omega
  exact ⟨v', u₁, u₂, hvu₁.1.1, hvu₁.1.2, hwu₂.1.2, hu_ne, hvu₁.2.1, hvu₁.2.2, hwu₂.2.1, hwu₂.2.2⟩

open Classical in
/-- Helper: the set of vertices moved by an involution `μ` has even cardinality. -/
private theorem two_dvd_card_moved (μ : Matching α) :
    2 ∣ (Finset.univ.filter (fun x : α ↦ μ.val x ≠ x)).card := by
  -- Induction on finite sets `s` closed under `μ` and containing no fixed points of `μ`.
  have hgen : ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      (∀ x ∈ s, μ.val x ≠ x) → (∀ x ∈ s, μ.val x ∈ s) → 2 ∣ s.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hcard hmoved hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have hmx : μ.val x ∈ s := hclosed x hx
        have hne : μ.val x ≠ x := hmoved x hx
        let s' := (s.erase x).erase (μ.val x)
        have hmx_in : μ.val x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hmx⟩
        have hs'_card : s'.card + 2 = s.card := by
          have h1 : s'.card = (s.erase x).card - 1 := Finset.card_erase_of_mem hmx_in
          have h2 : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
          have hge : 2 ≤ s.card := by
            have hsub : ({x, μ.val x} : Finset α) ⊆ s := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hc2 : ({x, μ.val x} : Finset α).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              simp [hne.symm]
            have := Finset.card_le_card hsub
            omega
          omega
        have hs'_moved : ∀ z ∈ s', μ.val z ≠ z := fun z hz ↦
          hmoved z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hs'_closed : ∀ z ∈ s', μ.val z ∈ s' := by
          intro z hz
          have hz1 : z ≠ μ.val x := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzs : z ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
          refine Finset.mem_erase.mpr ⟨fun h ↦ hz2 (by rw [← μ.2 z, h, μ.2 x]),
            Finset.mem_erase.mpr ⟨fun h ↦ hz1 (by rw [← μ.2 z, h]), hclosed z hzs⟩⟩
        have h2 : 2 ∣ s'.card := ih s'.card (by omega) s' rfl hs'_moved hs'_closed
        obtain ⟨m, hm⟩ := h2
        exact ⟨m + 1, by omega⟩
  exact hgen _ _ rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun x hx ↦ by
    have hxm : μ.val x ≠ x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hxm (by have h' := μ.2 x; rw [h] at h'; exact h')⟩)

open Classical in
/-- **Even-order unmatched lower bound (`|U| ≥ 4`).**
For any graph `G` of even order with `Δ(G) ≤ 2 * k` and any profile `p` with no `k`-stable
matching, every maximal mutual-top-`k` matching `μ₀` leaves an even unmatched set `U` of
cardinality at least `4`. -/
theorem no_isKStable_even_card_unmatched_ge_four
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (heven : 2 ∣ Fintype.card α) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀) :
    4 ≤ (Finset.univ.filter (fun x : α ↦ μ₀.val x = x)).card ∧
      2 ∣ (Finset.univ.filter (fun x : α ↦ μ₀.val x = x)).card := by
  set U := Finset.univ.filter (fun x : α ↦ μ₀.val x = x)
  set P := Finset.univ.filter (fun x : α ↦ μ₀.val x ≠ x)
  have hPU : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    simpa [P, U, add_comm] using this
  have hP_even : 2 ∣ P.card := two_dvd_card_moved μ₀
  have hU_even : 2 ∣ U.card := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨r, hr⟩ := hP_even
    exact ⟨m - r, by omega⟩
  have hU_ge3 : 3 ≤ U.card := by
    by_contra hlt
    push_neg at hlt
    -- `U.card ∈ {0, 2}`; if `U.card = 0`, `μ₀` is `k`-stable; if `U.card = 2`, either `{a, b}` is an
    -- edge (match them) or not (empty matching on `U` covers all non-isolated vertices of `G[U]`).
    have huncov : ∀ ν : Matching α, IsAcceptable G ν → (∀ x, ν.val x ≠ x → μ₀.val x = x) →
        ∃ u, μ₀.val u = u ∧ ν.val u = u ∧ G.degree u = 2 * k ∧
          ∃ v, μ₀.val v = v ∧ G.Adj u v := by
      intro ν hν_acc hdisj
      by_contra hall
      push_neg at hall
      exact hno _ (isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hdisj hall)
    obtain ⟨a, hfa, -, -, b, hfb, hab⟩ :=
      huncov (emptyMatching α) (isAcceptable_emptyMatching G) (fun _ h ↦ absurd rfl h)
    have hne : a ≠ b := G.ne_of_adj hab
    let ν : Matching α := ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩
    have hν_acc : IsAcceptable G ν := by
      intro x
      show Equiv.swap a b x = x ∨ G.Adj x (Equiv.swap a b x)
      by_cases hxa : x = a
      · right; rw [hxa, Equiv.swap_apply_left]; exact hab
      by_cases hxb : x = b
      · right; rw [hxb, Equiv.swap_apply_right]; exact hab.symm
      · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb
    have hν_disj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
      intro x hx
      by_cases hxa : x = a
      · rw [hxa]; exact hfa
      by_cases hxb : x = b
      · rw [hxb]; exact hfb
      · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hxa hxb)
    obtain ⟨c, hfc, hce, -, -, -, -⟩ := huncov ν hν_acc hν_disj
    have hca : c ≠ a := fun h ↦ by
      have : ν.val a = b := Equiv.swap_apply_left a b
      rw [h] at hce; exact hne (hce.symm.trans this)
    have hcb : c ≠ b := fun h ↦ by
      have : ν.val b = a := Equiv.swap_apply_right a b
      rw [h] at hce; exact hne (this.symm.trans hce)
    have hsub : ({a, b, c} : Finset α) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hfa⟩
      · exact ⟨Finset.mem_univ _, hfb⟩
      · exact ⟨Finset.mem_univ _, hfc⟩
    have hcard3 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hne, hca.symm]
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht⟩ := hU_even
  exact ⟨by omega, ⟨t, ht⟩⟩

end Tri3Bound

end Roommates
