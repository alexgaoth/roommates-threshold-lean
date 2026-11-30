import RoommatesGraph.DenseBound
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `Q`-propagation for `|U| = 3` and odd-order dense bounds (`|U| ≥ 9` and `α(G) ≤ 2`, `|U| ≥ 7`)

Continuing `RoommatesGraph.Tri3Bound` and `RoommatesGraph.DenseBound`, we establish two new families
of structural obstructions for `k`-stability under `Δ(G) ≤ 2 * k`:

1. **`|U| = 3` with arbitrary `Q` (`Q`-propagation):**
   * `tri3_qEdge_pad_to_party`: whenever disjoint mate pairs `{v, μ₀ v}` and `{x, μ₀ x}` are
     linked by a `Q`-edge `{μ₀ v, x} ∈ M_k(p)` and `(μ₀ x, u) ∈ R` (`u ∈ U`), we must have
     `G.Adj u v`, `G.degree v = 2 * k`, `p.rank v u = k + 1`, and `p.rank u v + k ≤ p.rank u (μ₀ x)`.
   * `tri3_qEdge_same_party` and `tri3_qEdge_unique_party`: if in addition `(μ₀ v, u') ∈ R`,
     then `u' = u`; more generally, for any fixed `w ∈ P`, all `Q`-neighbours `x` of `w` whose
     mates `μ₀ x` target a party vertex in `R` must target the same party vertex `u ∈ U`.

2. **Odd unmatched sets `|U| ≥ 9` (general `|V| - 3 ≤ d_G(v) ≤ 2 * k`) and `|U| ≥ 7` (`α(G) ≤ 2`):**
   * `exists_pm_of_minDeg_sub_three_alpha_le_two`: when `|V| - 3 ≤ d_G(v)` and `G` has no
     independent triple (`α(G) ≤ 2`, e.g., `K_{2k+3} - C_{2k+3}`), every even subset `S` with
     `4 ≤ |S|` admits a perfect matching.
   * `dense_odd_unmatched_bijection` and `dense_alpha2_unmatched_bijection`: for any
     maximum-cardinality `M_k`-matching `μ₀` of a counterexample profile with `|U| ≥ 9` (or
     `|U| ≥ 7` when `α(G) ≤ 2`), there is a bijection `f : α ≃ α` preserving `U` such that every
     `v ∈ U` has `G.degree v = 2 * k`, `p.rank v (f.symm v) = 1`, `p.rank v (f v) = k + 1`, and
     no cross-`M_k` edge exists between `U` and `P = V \ U`.
   * `dense_odd_unmatched_card_le` and `dense_alpha2_unmatched_card_le`: unconditionally (for
     arbitrary `Q`), `|U| * (2 * k - 1) ≤ k * |V|`. In particular, for `|V| ≤ 2 * k + 3`:
     `dense_odd_unmatched_le_seven_of_le_six` rules out `|U| ≥ 9` for all `k ≤ 6`, and
     `dense_alpha2_unmatched_le_five_of_le_four` rules out `|U| ≥ 7` for all `k ≤ 4` when `α(G) ≤ 2`.
   * `dense_odd_unmatched_quad_bound` and `dense_alpha2_unmatched_quad_bound`: quadratic bound
     `|U| * (|U| - 4) ≤ |V| + |Q|`.
-/

namespace Roommates

section OddDenseBound

variable {α : Type*} [Fintype α]

/-! ### Part 1: `|U| = 3` `Q`-propagation -/

/-- Helper matching for `Q`-propagation in `|U| = 3`:
given `μ₀` fixing distinct `a, b, c`, and disjoint mate pairs `{v, w}` (`w = μ₀ v`) and
`{x, y}` (`y = μ₀ x`), replace `{v, w}` and `{x, y}` by `{w, x}`, `{y, a}`, and `{b, c}`,
leaving `v` unmatched. -/
private def swapTri3Q [DecidableEq α] (μ₀ : Matching α) (a b c v x : α)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hv : μ₀.val v ≠ v) (hx : μ₀.val x ≠ x)
    (hvx : v ≠ x) (hvy : v ≠ μ₀.val x) : Matching α := by
  set w := μ₀.val v with hw_def
  set y := μ₀.val x with hy_def
  have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
  have hvw : v ≠ w := hv.symm
  have hxy : x ≠ y := hx.symm
  have hwx : w ≠ x := fun h ↦ hvy (by rw [← hinv v, ← hw_def, h])
  have hwy : w ≠ y := fun h ↦ hvx (by rw [← hinv v, ← hw_def, h, hy_def, hinv x])
  have hva : v ≠ a := fun h ↦ hv (by rw [hw_def, h, hfa])
  have hvb : v ≠ b := fun h ↦ hv (by rw [hw_def, h, hfb])
  have hvc : v ≠ c := fun h ↦ hv (by rw [hw_def, h, hfc])
  have hwa : w ≠ a := fun h ↦ hva (by rw [← hinv v, ← hw_def, h, hfa])
  have hwb : w ≠ b := fun h ↦ hvb (by rw [← hinv v, ← hw_def, h, hfb])
  have hwc : w ≠ c := fun h ↦ hvc (by rw [← hinv v, ← hw_def, h, hfc])
  have hxa : x ≠ a := fun h ↦ hx (by rw [hy_def, h, hfa])
  have hxb : x ≠ b := fun h ↦ hx (by rw [hy_def, h, hfb])
  have hxc : x ≠ c := fun h ↦ hx (by rw [hy_def, h, hfc])
  have hya : y ≠ a := fun h ↦ hxa (by rw [← hinv x, ← hy_def, h, hfa])
  have hyb : y ≠ b := fun h ↦ hxb (by rw [← hinv x, ← hy_def, h, hfb])
  have hyc : y ≠ c := fun h ↦ hxc (by rw [← hinv x, ← hy_def, h, hfc])
  let f : α → α := fun z ↦
    if z = a then y
    else if z = y then a
    else if z = b then c
    else if z = c then b
    else if z = w then x
    else if z = x then w
    else if z = v then v
    else μ₀.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hza : z = a
    · subst hza; simp [f, hya]
    by_cases hzy : z = y
    · subst hzy; simp [f, hya]
    by_cases hzb : z = b
    · subst hzb; simp [f, hab.symm, hyb.symm, hbc.symm, hyc.symm, hca]
    by_cases hzc : z = c
    · subst hzc; simp [f, hca, hyc.symm, hbc.symm, hab.symm, hyb.symm]
    by_cases hzw : z = w
    · subst hzw; simp [f, hwa, hwy, hwb, hwc, hxa, hxy, hxb, hxc]
    by_cases hzx : z = x
    · subst hzx; simp [f, hxa, hxy, hxb, hxc, hwx.symm, hwa, hwy, hwb, hwc]
    by_cases hzv : z = v
    · subst hzv; simp [f, hva, hvy, hvb, hvc, hvw, hvx]
    · have h1 : μ₀.val z ≠ a := fun h ↦ hza (by rw [← hinv z, h, hfa])
      have h2 : μ₀.val z ≠ y := fun h ↦ hzx (by rw [← hinv z, h, hinv x])
      have h3 : μ₀.val z ≠ b := fun h ↦ hzb (by rw [← hinv z, h, hfb])
      have h4 : μ₀.val z ≠ c := fun h ↦ hzc (by rw [← hinv z, h, hfc])
      have h5 : μ₀.val z ≠ w := fun h ↦ hzv (by rw [← hinv z, h, hinv v])
      have h6 : μ₀.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
      have h7 : μ₀.val z ≠ v := fun h ↦ hzw (by rw [← hinv z, h])
      simp [f, hza, hzy, hzb, hzc, hzw, hzx, hzv, h1, h2, h3, h4, h5, h6, h7, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

private lemma qEdge_pad_to_party_oriented [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    (hadj_ab : G.Adj a b) (hadj_bc : G.Adj b c) (hadj_ca : G.Adj c a)
    (hdega : G.degree a = 2 * k)
    (hrab : p.rank a b = 1) (hrbc : p.rank b c = 1) (hrca : p.rank c a = 1)
    (hrac : p.rank a c = k + 1) (hrcb : p.rank c b = k + 1)
    (hcross : ∀ u, μ₀.val u = u → ∀ z, μ₀.val z ≠ z → G.Adj u z →
      ¬(p.rank u z ≤ k ∧ p.rank z u ≤ k))
    {v x : α} (hv : μ₀.val v ≠ v) (hx : μ₀.val x ≠ x)
    (hvx : v ≠ x) (hvy : v ≠ μ₀.val x)
    (hadj_wx : G.Adj (μ₀.val v) x) (hrwx : p.rank (μ₀.val v) x ≤ k) (hrxw : p.rank x (μ₀.val v) ≤ k)
    (hadj_ya : G.Adj (μ₀.val x) a) (hrya : p.rank (μ₀.val x) a ≤ k) :
    G.Adj a v ∧ G.degree v = 2 * k ∧ p.rank v a = k + 1 ∧
      p.rank a v + k ≤ p.rank a (μ₀.val x) ∧ p.rank a v ≤ k ∧ k + 2 ≤ p.rank a (μ₀.val x) := by
  set w := μ₀.val v with hw_def
  set y := μ₀.val x with hy_def
  have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
  have hvw : v ≠ w := hv.symm
  have hxy : x ≠ y := hx.symm
  have hwx : w ≠ x := fun h ↦ hvy (by rw [← hinv v, ← hw_def, h])
  have hwy : w ≠ y := fun h ↦ hvx (by rw [← hinv v, ← hw_def, h, hy_def, hinv x])
  have hva : v ≠ a := fun h ↦ hv (by rw [hw_def, h, hfa])
  have hvb : v ≠ b := fun h ↦ hv (by rw [hw_def, h, hfb])
  have hvc : v ≠ c := fun h ↦ hv (by rw [hw_def, h, hfc])
  have hwa : w ≠ a := fun h ↦ hva (by rw [← hinv v, ← hw_def, h, hfa])
  have hwb : w ≠ b := fun h ↦ hvb (by rw [← hinv v, ← hw_def, h, hfb])
  have hwc : w ≠ c := fun h ↦ hvc (by rw [← hinv v, ← hw_def, h, hfc])
  have hxa : x ≠ a := fun h ↦ hx (by rw [hy_def, h, hfa])
  have hxb : x ≠ b := fun h ↦ hx (by rw [hy_def, h, hfb])
  have hxc : x ≠ c := fun h ↦ hx (by rw [hy_def, h, hfc])
  have hya : y ≠ a := fun h ↦ hxa (by rw [← hinv x, ← hy_def, h, hfa])
  have hyb : y ≠ b := fun h ↦ hxb (by rw [← hinv x, ← hy_def, h, hfb])
  have hyc : y ≠ c := fun h ↦ hxc (by rw [← hinv x, ← hy_def, h, hfc])
  let μ' := swapTri3Q μ₀ a b c v x hab hbc hca hfa hfb hfc hv hx hvx hvy
  have hμ'_a : μ'.val a = y := by simp [μ', swapTri3Q, y]
  have hμ'_y : μ'.val y = a := by simp [μ', swapTri3Q, hya, y]
  have hμ'_b : μ'.val b = c := by simp [μ', swapTri3Q, hab.symm, hyb.symm, y]
  have hμ'_c : μ'.val c = b := by simp [μ', swapTri3Q, hca, hyc.symm, hbc.symm, y]
  have hμ'_w : μ'.val w = x := by simp [μ', swapTri3Q, hwa, hwy, hwb, hwc, w, y]
  have hμ'_x : μ'.val x = w := by simp [μ', swapTri3Q, hxa, hxy, hxb, hxc, hwx.symm, w, y]
  have hμ'_v : μ'.val v = v := by simp [μ', swapTri3Q, hva, hvy, hvb, hvc, hvw, hvx, w, y]
  have hμ'_other : ∀ z, z ≠ a → z ≠ y → z ≠ b → z ≠ c → z ≠ w → z ≠ x → z ≠ v →
      μ'.val z = μ₀.val z := fun z h1 h2 h3 h4 h5 h6 h7 ↦ by
    simp [μ', swapTri3Q, h1, h2, h3, h4, h5, h6, h7, w, y]
  have hacc : IsAcceptable G μ' := by
    intro z
    by_cases hza : z = a; · right; rw [hza, hμ'_a]; exact hadj_ya.symm
    by_cases hzy : z = y; · right; rw [hzy, hμ'_y]; exact hadj_ya
    by_cases hzb : z = b; · right; rw [hzb, hμ'_b]; exact hadj_bc
    by_cases hzc : z = c; · right; rw [hzc, hμ'_c]; exact hadj_bc.symm
    by_cases hzw : z = w; · right; rw [hzw, hμ'_w]; exact hadj_wx
    by_cases hzx : z = x; · right; rw [hzx, hμ'_x]; exact hadj_wx.symm
    by_cases hzv : z = v; · left; rw [hzv, hμ'_v]
    rw [hμ'_other z hza hzy hzb hzc hzw hzx hzv]; exact hmax.1 z
  have hk_pos : 1 ≤ k := by
    have := p.rank_pos y a hadj_ya
    omega
  have hnot := hno μ'
  unfold IsKStable at hnot
  push_neg at hnot
  obtain ⟨s, t, hadj_st, _, hgain_s, hgain_t⟩ := hnot hacc
  have hst_ne : s ≠ t := G.ne_of_adj hadj_st
  have hmem : ∀ z z', G.Adj z z' → p.rank z z' + k ≤ p.rank z (μ'.val z) →
      z = a ∨ z = c ∨ z = v := by
    intro z z' hadj_zz' hgain
    have hpos := p.rank_pos z z' hadj_zz'
    by_cases hza : z = a; · exact Or.inl hza
    by_cases hzc : z = c; · exact Or.inr (Or.inl hzc)
    by_cases hzv : z = v; · exact Or.inr (Or.inr hzv)
    exfalso
    by_cases hzy : z = y
    · subst hzy; rw [hμ'_y] at hgain; omega
    by_cases hzb : z = b
    · subst hzb; rw [hμ'_b, hrbc] at hgain; omega
    by_cases hzw : z = w
    · subst hzw; rw [hμ'_w] at hgain; omega
    by_cases hzx : z = x
    · subst hzx; rw [hμ'_x] at hgain; omega
    have hfz : μ₀.val z ≠ z := fun h ↦ by
      rcases hU z h with rfl | rfl | rfl
      · exact hza rfl
      · exact hzb rfl
      · exact hzc rfl
    rw [hμ'_other z hza hzy hzb hzc hzw hzx hzv] at hgain
    have hrz := hmax.2.1 z hfz
    omega
  have hs := hmem s t hadj_st hgain_s
  have ht := hmem t s hadj_st.symm hgain_t
  have hno_ac : ¬(G.Adj a c ∧ p.rank a c + k ≤ p.rank a (μ'.val a)) := by
    rintro ⟨_, hga⟩
    rw [hμ'_a, hrac] at hga
    have hle := p.rank_le a y hadj_ya.symm
    omega
  have hno_cv : ¬(G.Adj c v ∧ p.rank c v + k ≤ p.rank c (μ'.val c)) := by
    rintro ⟨hcv, hgc⟩
    rw [hμ'_c, hrcb] at hgc
    have hpos := p.rank_pos c v hcv
    have heq : p.rank c v = p.rank c a := by omega
    exact hva (p.rank_inj c v a hcv hadj_ca heq)
  have hav_blk : G.Adj a v ∧ p.rank a v + k ≤ p.rank a (μ'.val a) ∧
      p.rank v a + k ≤ p.rank v (μ'.val v) := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · exact absurd rfl hst_ne
    · exact absurd ⟨hadj_st, hgain_s⟩ hno_ac
    · exact ⟨hadj_st, hgain_s, hgain_t⟩
    · exact absurd ⟨hadj_st.symm, hgain_t⟩ hno_ac
    · exact absurd rfl hst_ne
    · exact absurd ⟨hadj_st, hgain_s⟩ hno_cv
    · exact ⟨hadj_st.symm, hgain_t, hgain_s⟩
    · exact absurd ⟨hadj_st.symm, hgain_t⟩ hno_cv
    · exact absurd rfl hst_ne
  obtain ⟨hadj_av, hga, hgv⟩ := hav_blk
  rw [hμ'_a] at hga
  rw [hμ'_v, p.rank_self v] at hgv
  have hdegv_le := hdeg v
  have hray_le := p.rank_le a y hadj_ya.symm
  have hrav_le : p.rank a v ≤ k := by omega
  have hnc := hcross a hfa v hv hadj_av
  have hrva_gt : k < p.rank v a := by
    by_contra hle; push_neg at hle; exact hnc ⟨hrav_le, hle⟩
  have hrva_eq : p.rank v a = k + 1 := by omega
  have hdegv_eq : G.degree v = 2 * k := by omega
  have hrav_pos := p.rank_pos a v hadj_av
  have hrav_ne1 : p.rank a v ≠ 1 := fun h ↦ hvb (p.rank_inj a v b hadj_av hadj_ab (by omega))
  exact ⟨hadj_av, hdegv_eq, hrva_eq, hga, hrav_le, by omega⟩

open Classical in
/-- **`Q`-propagation for `|U| = 3` (Theorem 17(1)).**
If `Δ(G) ≤ 2 * k`, `p` has no `k`-stable matching, `μ₀` is a maximal mutual-top-`k` matching with
three unmatched vertices `U = {a, b, c}`, and disjoint mate pairs `{v, μ₀ v}` and `{x, μ₀ x}`
satisfy `{μ₀ v, x} ∈ Q` (`G.Adj (μ₀ v) x`, `rank_{μ₀ v}(x) ≤ k`, `rank_x(μ₀ v) ≤ k`) and
`(μ₀ x, u) ∈ R` (`u ∈ U`, `G.Adj (μ₀ x) u`, `rank_{μ₀ x}(u) ≤ k`), then `v` must also satisfy:
* `G.Adj u v`,
* `G.degree v = 2 * k`,
* `p.rank v u = k + 1`,
* `p.rank u v + k ≤ p.rank u (μ₀ x)` (hence `p.rank u v ≤ k` and `k + 2 ≤ p.rank u (μ₀ x)`). -/
theorem tri3_qEdge_pad_to_party {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {v x u : α} (hv : μ₀.val v ≠ v) (hx : μ₀.val x ≠ x)
    (hvx : v ≠ x) (hvy : v ≠ μ₀.val x) (hfu : μ₀.val u = u)
    (hadj_wx : G.Adj (μ₀.val v) x) (hrwx : p.rank (μ₀.val v) x ≤ k) (hrxw : p.rank x (μ₀.val v) ≤ k)
    (hadj_yu : G.Adj (μ₀.val x) u) (hryu : p.rank (μ₀.val x) u ≤ k) :
    G.Adj u v ∧ G.degree v = 2 * k ∧ p.rank v u = k + 1 ∧
      p.rank u v + k ≤ p.rank u (μ₀.val x) ∧ p.rank u v ≤ k ∧ k + 2 ≤ p.rank u (μ₀.val x) := by
  obtain ⟨⟨hadj_ab, hadj_bc, hadj_ca⟩, ⟨hdega, hdegb, hdegc⟩, hcyc, hcross⟩ :=
    no_isKStable_card_unmatched_eq_three p hdeg hno hmax hab hbc hca hfa hfb hfc hU
  rcases hU u hfu with rfl | rfl | rfl <;> rcases hcyc with
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hab hbc hca hfa hfb hfc hU
      hadj_ab hadj_bc hadj_ca hdega h1 h2 h3 h4 h6 hcross hv hx hvx hvy hadj_wx hrwx hrxw hadj_yu hryu
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hca.symm hbc.symm hab.symm hfa hfc hfb
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ca.symm hadj_bc.symm hadj_ab.symm hdega h1 h2 h3 h4 h6 hcross hv hx hvx hvy
      hadj_wx hrwx hrxw hadj_yu hryu
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hbc hca hab hfb hfc hfa
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_bc hadj_ca hadj_ab hdegb h2 h3 h1 h5 h4 hcross hv hx hvx hvy hadj_wx hrwx hrxw hadj_yu hryu
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hab.symm hca.symm hbc.symm hfb hfa hfc
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ab.symm hadj_ca.symm hadj_bc.symm hdegb h3 h1 h2 h6 h5 hcross hv hx hvx hvy
      hadj_wx hrwx hrxw hadj_yu hryu
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hca hab hbc hfc hfa hfb
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_ca hadj_ab hadj_bc hdegc h3 h1 h2 h6 h5 hcross hv hx hvx hvy hadj_wx hrwx hrxw hadj_yu hryu
  · exact qEdge_pad_to_party_oriented p hdeg hno hmax hbc.symm hab.symm hca.symm hfc hfb hfa
      (fun z hz ↦ by rcases hU z hz with rfl | rfl | rfl <;> tauto)
      hadj_bc.symm hadj_ab.symm hadj_ca.symm hdegc h2 h3 h1 h5 h4 hcross hv hx hvx hvy
      hadj_wx hrwx hrxw hadj_yu hryu

/-- **Same-party alignment along a `Q`-edge (Theorem 17(2)).**
If `{v, μ₀ v}` and `{x, μ₀ x}` are disjoint mate pairs linked by `{μ₀ v, x} ∈ Q`, and
`(μ₀ v, u₁) ∈ R` and `(μ₀ x, u₂) ∈ R` (`u₁, u₂ ∈ U`), then `u₁ = u₂`. -/
theorem tri3_qEdge_same_party {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {v x u₁ u₂ : α} (hv : μ₀.val v ≠ v) (hx : μ₀.val x ≠ x)
    (hvx : v ≠ x) (hvy : v ≠ μ₀.val x) (hfu₁ : μ₀.val u₁ = u₁) (hfu₂ : μ₀.val u₂ = u₂)
    (hadj_wx : G.Adj (μ₀.val v) x) (hrwx : p.rank (μ₀.val v) x ≤ k) (hrxw : p.rank x (μ₀.val v) ≤ k)
    (hadj_wu₁ : G.Adj (μ₀.val v) u₁) (hrwu₁ : p.rank (μ₀.val v) u₁ ≤ k)
    (hadj_yu₂ : G.Adj (μ₀.val x) u₂) (hryu₂ : p.rank (μ₀.val x) u₂ ≤ k) :
    u₁ = u₂ := by
  have hw_moved : μ₀.val (μ₀.val v) ≠ μ₀.val v := by rw [μ₀.2 v]; exact hv.symm
  have h1 := no_isKStable_card_unmatched_eq_three_pad_to_party p hdeg hno hmax
    hab hbc hca hfa hfb hfc hU hw_moved hfu₁ hadj_wu₁ hrwu₁
  rw [μ₀.2 v] at h1
  have h2 := tri3_qEdge_pad_to_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
    hv hx hvx hvy hfu₂ hadj_wx hrwx hrxw hadj_yu₂ hryu₂
  exact p.rank_inj v u₁ u₂ h1.1.symm h2.1.symm (h1.2.2.1.trans h2.2.2.1.symm)

/-- **Unique party target for all `Q`-neighbours of a fixed pad vertex (Theorem 17(3)).**
For any matched vertex `v` (with mate `w = μ₀ v`), all `Q`-neighbours `x₁, x₂` of `w` (outside
`{v, w}`) whose mates `μ₀ x₁, μ₀ x₂` rank party vertices `u₁, u₂ ∈ U` in their top `k` must
target the exact same party vertex `u₁ = u₂`. -/
theorem tri3_qEdge_unique_party {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ z, G.degree z ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ z, μ₀.val z = z → z = a ∨ z = b ∨ z = c)
    {v x₁ x₂ u₁ u₂ : α} (hv : μ₀.val v ≠ v)
    (hx₁ : μ₀.val x₁ ≠ x₁) (hvx₁ : v ≠ x₁) (hvy₁ : v ≠ μ₀.val x₁) (hfu₁ : μ₀.val u₁ = u₁)
    (hadj_wx₁ : G.Adj (μ₀.val v) x₁) (hrwx₁ : p.rank (μ₀.val v) x₁ ≤ k)
    (hrx₁w : p.rank x₁ (μ₀.val v) ≤ k)
    (hadj_y₁u₁ : G.Adj (μ₀.val x₁) u₁) (hry₁u₁ : p.rank (μ₀.val x₁) u₁ ≤ k)
    (hx₂ : μ₀.val x₂ ≠ x₂) (hvx₂ : v ≠ x₂) (hvy₂ : v ≠ μ₀.val x₂) (hfu₂ : μ₀.val u₂ = u₂)
    (hadj_wx₂ : G.Adj (μ₀.val v) x₂) (hrwx₂ : p.rank (μ₀.val v) x₂ ≤ k)
    (hrx₂w : p.rank x₂ (μ₀.val v) ≤ k)
    (hadj_y₂u₂ : G.Adj (μ₀.val x₂) u₂) (hry₂u₂ : p.rank (μ₀.val x₂) u₂ ≤ k) :
    u₁ = u₂ := by
  have h1 := tri3_qEdge_pad_to_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
    hv hx₁ hvx₁ hvy₁ hfu₁ hadj_wx₁ hrwx₁ hrx₁w hadj_y₁u₁ hry₁u₁
  have h2 := tri3_qEdge_pad_to_party p hdeg hno hmax hab hbc hca hfa hfb hfc hU
    hv hx₂ hvx₂ hvy₂ hfu₂ hadj_wx₂ hrwx₂ hrx₂w hadj_y₂u₂ hry₂u₂
  exact p.rank_inj v u₁ u₂ h1.1.symm h2.1.symm (h1.2.2.1.trans h2.2.2.1.symm)

/-! ### Part 2: Odd unmatched sets (`|U| ≥ 9` general dense and `|U| ≥ 7` with `α(G) ≤ 2`) -/

/-- Single-edge matching swapping `a` and `b`. -/
private def mkEdgeOD [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdgeOD [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdgeOD a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdgeOD, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdgeOD, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

omit [Fintype α] in
private lemma exists_pm_four_of_edgesOD [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {u1 u2 v1 v2 : α}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ v1) (h14 : u1 ≠ v2)
    (h23 : u2 ≠ v1) (h24 : u2 ≠ v2) (h34 : v1 ≠ v2)
    (hpart : ∀ x, x ∈ S ↔ x = u1 ∨ x = u2 ∨ x = v1 ∨ x = v2)
    (hadj1 : G.Adj u1 u2) (hadj2 : G.Adj v1 v2) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  have hdisj : ∀ x, (mkEdgeOD v1 v2).val x ≠ x → (mkEdgeOD u1 u2).val x = x := by
    intro x hx
    by_cases hx1 : x = v1
    · subst hx1; exact Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm
    by_cases hx2 : x = v2
    · subst hx2; exact Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm
    · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hx1 hx2)
  refine ⟨unionDisjoint (mkEdgeOD u1 u2) (mkEdgeOD v1 v2) hdisj,
    isAcceptable_unionDisjoint hdisj (isAcceptable_mkEdgeOD hadj1) (isAcceptable_mkEdgeOD hadj2),
    fun x ↦ ?_⟩
  rw [hpart x]
  by_cases hx1 : x = u1
  · rw [hx1]
    have hm : (mkEdgeOD u1 u2).val u1 ≠ u1 := by rw [mkEdgeOD, Equiv.swap_apply_left]; exact h12.symm
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hm⟩
  by_cases hx2 : x = u2
  · rw [hx2]
    have hm : (mkEdgeOD u1 u2).val u2 ≠ u2 := by rw [mkEdgeOD, Equiv.swap_apply_right]; exact h12
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hm⟩
  have hfix1 : (mkEdgeOD u1 u2).val x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
  rw [unionDisjoint_apply_of_fixed hdisj hfix1]
  by_cases hx3 : x = v1
  · rw [hx3, mkEdgeOD, Equiv.swap_apply_left]
    exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ h34.symm⟩
  by_cases hx4 : x = v2
  · rw [hx4, mkEdgeOD, Equiv.swap_apply_right]
    exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ h34⟩
  have hfix2 : (mkEdgeOD v1 v2).val x = x := Equiv.swap_apply_of_ne_of_ne hx3 hx4
  rw [hfix2]; simp [hx1, hx2, hx3, hx4]

/-- Pure graph-theoretic perfect-matching lemma for `α(G) ≤ 2`:
if `|V| - 3 ≤ d_G(v)` for all `v` and `G` has no independent triple, then every even subset `S`
of size `|S| ≥ 4` admits a perfect matching in `G[S]`. -/
theorem exists_pm_of_minDeg_sub_three_alpha_le_two [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj]
    (hmin : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (halpha : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x → G.Adj x y ∨ G.Adj y z ∨ G.Adj z x)
    {S : Finset α} (heven : 2 ∣ S.card) (h4 : 4 ≤ S.card) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  by_cases h6 : 6 ≤ S.card
  · exact exists_pm_of_minDeg_sub_three hmin heven h6
  · have hcard4 : S.card = 4 := by obtain ⟨m, hm⟩ := heven; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hS1 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard4]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hS2 : ((S.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hS1]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    have hS3 : (((S.erase a).erase b).erase c).card = 1 := by
      rw [Finset.card_erase_of_mem hc, hS2]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hS3
    have hd_mem : d ∈ ((S.erase a).erase b).erase c := by rw [hd_eq]; exact Finset.mem_singleton_self d
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
    have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
    have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd_mem)).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))).1
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb
    have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hdS : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))
    have hpart : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      constructor
      · intro hx
        by_cases hxa : x = a; · exact Or.inl hxa
        by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
        by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
        have hxd : x ∈ ((S.erase a).erase b).erase c :=
          Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
        rw [hd_eq, Finset.mem_singleton] at hxd
        exact Or.inr (Or.inr (Or.inr hxd))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    have hnon_le2 : ∀ u : α, (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v).card ≤ 2 := by
      intro u
      have hsub : (S.filter fun v ↦ v ≠ u ∧ ¬G.Adj u v) ⊆
          (Finset.univ.erase u).filter fun v ↦ ¬G.Adj u v := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ v⟩, hv.2.2⟩
      have hle := Finset.card_le_card hsub
      have hpart_f := Finset.filter_card_add_filter_neg_card_eq_card
        (s := Finset.univ.erase u) (p := G.Adj u)
      have hdeg_eq : ((Finset.univ.erase u).filter (G.Adj u)).card = G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      have herase : (Finset.univ.erase u).card = Fintype.card α - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hm := hmin u
      omega
    have hnot_iso : ∀ x y z w : α, x ∈ S → y ∈ S → z ∈ S → w ∈ S →
        x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
        G.Adj x y ∨ G.Adj x z ∨ G.Adj x w := by
      intro x y z w _ hy hz hw hxy hxz hxw hyz hyw hzw
      by_contra hno_e
      push_neg at hno_e
      have hsub : ({y, z, w} : Finset α) ⊆ S.filter (fun v ↦ v ≠ x ∧ ¬G.Adj x v) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_filter]
        rcases hv with rfl | rfl | rfl
        · exact ⟨hy, hxy.symm, hno_e.1⟩
        · exact ⟨hz, hxz.symm, hno_e.2.1⟩
        · exact ⟨hw, hxw.symm, hno_e.2.2⟩
      have hcard3 : ({y, z, w} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzw]
        · simp [hyz, hyw]
      have := Finset.card_le_card hsub
      have := hnon_le2 x
      omega
    by_cases hab_cd : G.Adj a b ∧ G.Adj c d
    · exact exists_pm_four_of_edgesOD hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm
        hpart hab_cd.1 hab_cd.2
    by_cases hac_bd : G.Adj a c ∧ G.Adj b d
    · exact exists_pm_four_of_edgesOD hca.symm hba.symm hda.symm hcb hdc.symm hdb.symm
        (fun x ↦ by rw [hpart x]; tauto) hac_bd.1 hac_bd.2
    by_cases had_bc : G.Adj a d ∧ G.Adj b c
    · exact exists_pm_four_of_edgesOD hda.symm hba.symm hca.symm hdb hdc hcb.symm
        (fun x ↦ by rw [hpart x]; tauto) had_bc.1 had_bc.2
    exfalso
    have h1 := halpha a b c hba.symm hcb.symm hca
    have h2 := halpha a b d hba.symm hdb.symm hda
    have h3 := halpha a c d hca.symm hdc.symm hda
    have h4 := halpha b c d hcb.symm hdc.symm hdb
    have ha_e := hnot_iso a b c d ha hbS hcS hdS hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm
    have hb_e := hnot_iso b a c d hbS ha hcS hdS hba hcb.symm hdb.symm hca.symm hda.symm hdc.symm
    have hc_e := hnot_iso c a b d hcS ha hbS hdS hca hcb hdc.symm hba.symm hda.symm hdb.symm
    have hd_e := hnot_iso d a b c hdS ha hbS hcS hda hdb hdc hba.symm hca.symm hcb.symm
    have hba_iff : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    have hca_iff : G.Adj c a ↔ G.Adj a c := G.adj_comm c a
    have hda_iff : G.Adj d a ↔ G.Adj a d := G.adj_comm d a
    have hcb_iff : G.Adj c b ↔ G.Adj b c := G.adj_comm c b
    have hdb_iff : G.Adj d b ↔ G.Adj b d := G.adj_comm d b
    have hdc_iff : G.Adj d c ↔ G.Adj c d := G.adj_comm d c
    rw [hca_iff] at h1
    rw [hda_iff] at h2 h3
    rw [hdb_iff] at h4
    rw [hba_iff] at hb_e
    rw [hca_iff, hcb_iff] at hc_e
    rw [hda_iff, hdb_iff, hdc_iff] at hd_e
    rcases hd_e with had | hbd | hcd
    · have hnbc : ¬G.Adj b c := fun h ↦ had_bc ⟨had, h⟩
      rcases h1 with hab | hbc | hac
      · have hncd : ¬G.Adj c d := fun h ↦ hab_cd ⟨hab, h⟩
        rcases h4 with hbc | hcd | hbd
        · exact hnbc hbc
        · exact hncd hcd
        · have hnac : ¬G.Adj a c := fun h ↦ hac_bd ⟨h, hbd⟩
          rcases hc_e with hac | hbc | hcd
          · exact hnac hac
          · exact hnbc hbc
          · exact hncd hcd
      · exact hnbc hbc
      · have hnbd : ¬G.Adj b d := fun h ↦ hac_bd ⟨hac, h⟩
        rcases h4 with hbc | hcd | hbd
        · exact hnbc hbc
        · have hnab : ¬G.Adj a b := fun h ↦ hab_cd ⟨h, hcd⟩
          rcases hb_e with hab | hbc | hbd
          · exact hnab hab
          · exact hnbc hbc
          · exact hnbd hbd
        · exact hnbd hbd
    · have hnac : ¬G.Adj a c := fun h ↦ hac_bd ⟨h, hbd⟩
      rcases h1 with hab | hbc | hac
      · have hncd : ¬G.Adj c d := fun h ↦ hab_cd ⟨hab, h⟩
        rcases h3 with hac | hcd | had
        · exact hnac hac
        · exact hncd hcd
        · have hnbc : ¬G.Adj b c := fun h ↦ had_bc ⟨had, h⟩
          rcases hc_e with hac | hbc | hcd
          · exact hnac hac
          · exact hnbc hbc
          · exact hncd hcd
      · have hnad : ¬G.Adj a d := fun h ↦ had_bc ⟨h, hbc⟩
        rcases h3 with hac | hcd | had
        · exact hnac hac
        · have hnab : ¬G.Adj a b := fun h ↦ hab_cd ⟨h, hcd⟩
          rcases ha_e with hab | hac | had
          · exact hnab hab
          · exact hnac hac
          · exact hnad had
        · exact hnad had
      · exact hnac hac
    · have hnab : ¬G.Adj a b := fun h ↦ hab_cd ⟨h, hcd⟩
      rcases h2 with hab | hbd | had
      · exact hnab hab
      · have hnac : ¬G.Adj a c := fun h ↦ hac_bd ⟨h, hbd⟩
        rcases h1 with hab | hbc | hac
        · exact hnab hab
        · have hnad : ¬G.Adj a d := fun h ↦ had_bc ⟨h, hbc⟩
          rcases ha_e with hab | hac | had
          · exact hnab hab
          · exact hnac hac
          · exact hnad had
        · exact hnac hac
      · have hnbc : ¬G.Adj b c := fun h ↦ had_bc ⟨had, h⟩
        rcases h1 with hab | hbc | hac
        · exact hnab hab
        · exact hnbc hbc
        · have hnbd : ¬G.Adj b d := fun h ↦ hac_bd ⟨hac, h⟩
          rcases hb_e with hab | hbc | hbd
          · exact hnab hab
          · exact hnbc hbc
          · exact hnbd hbd

open Classical in
/-- A matching `μ` is a **maximum-cardinality** mutual-top-`k` matching for `(G, p)` when it is an
acceptable matching whose matched edges all lie in `M_k(p)`, and no other such matching matches
strictly more vertices. -/
def IsMaximumGoodMatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧
  (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k) ∧
  ∀ μ' : Matching α, IsAcceptable G μ' → (∀ x, μ'.val x ≠ x → p.rank x (μ'.val x) ≤ k) →
    (Finset.univ.filter fun x ↦ μ'.val x ≠ x).card ≤
      (Finset.univ.filter fun x ↦ μ.val x ≠ x).card

open Classical in
/-- Every strict profile on a finite simple graph admits a maximum-cardinality mutual-top-`k`
matching. -/
theorem exists_maximum_good_matching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) :
    ∃ μ₀ : Matching α, IsMaximumGoodMatching G p k μ₀ := by
  let Good : Matching α → Prop := fun μ ↦
    IsAcceptable G μ ∧ ∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k
  let f : Matching α → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image _ f hne
  have hgood : Good μ₀ := (Finset.mem_filter.1 hμ₀).2
  exact ⟨μ₀, hgood.1, hgood.2, fun μ' hacc' hrank' ↦
    hmax μ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hacc', hrank'⟩)⟩

open Classical in
/-- Every maximum-cardinality mutual-top-`k` matching is inclusion-maximal (`IsMaxGoodMatching`). -/
theorem IsMaximumGoodMatching.toMaxGood {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {k : ℕ} {μ₀ : Matching α}
    (hmax : IsMaximumGoodMatching G p k μ₀) :
    IsMaxGoodMatching G p k μ₀ := by
  refine ⟨hmax.1, hmax.2.1, ?_⟩
  intro u v hfu hfv hadj ⟨hruv, hrvu⟩
  have huv : u ≠ v := G.ne_of_adj hadj
  have hdisj : ∀ x, (mkEdgeOD u v).val x ≠ x → μ₀.val x = x := by
    intro x hx
    by_cases hxu : x = u; · rw [hxu]; exact hfu
    by_cases hxv : x = v; · rw [hxv]; exact hfv
    exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxv)
  let μ' := unionDisjoint μ₀ (mkEdgeOD u v) hdisj
  have hacc' : IsAcceptable G μ' :=
    isAcceptable_unionDisjoint hdisj hmax.1 (isAcceptable_mkEdgeOD hadj)
  have hrank' : ∀ x, μ'.val x ≠ x → p.rank x (μ'.val x) ≤ k := by
    intro x hx
    by_cases hm : μ₀.val x ≠ x
    · rw [unionDisjoint_apply_of_moved hdisj hm]; exact hmax.2.1 x hm
    · push_neg at hm
      rw [unionDisjoint_apply_of_fixed hdisj hm] at hx ⊢
      by_cases hxu : x = u
      · subst hxu; rw [mkEdgeOD, Equiv.swap_apply_left]; exact hruv
      by_cases hxv : x = v
      · subst hxv; rw [mkEdgeOD, Equiv.swap_apply_right]; exact hrvu
      exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hxu hxv)
  have hsub : (Finset.univ.filter fun x ↦ μ₀.val x ≠ x) ⊂
      (Finset.univ.filter fun x ↦ μ'.val x ≠ x) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [unionDisjoint_apply_of_moved hdisj hx.2]; exact hx.2
    · have hu_in : u ∈ Finset.univ.filter fun x ↦ μ'.val x ≠ x := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [unionDisjoint_apply_of_fixed hdisj hfu, mkEdgeOD, Equiv.swap_apply_left]
        exact huv.symm
      rw [← heq, Finset.mem_filter] at hu_in
      exact hu_in.2 hfu
  have hlt := Finset.card_lt_card hsub
  have hle := hmax.2.2 μ' hacc' hrank'
  omega

/-- Swap one matched edge `{x, y}` (`y = μ₀ x`) to `{u, x}` (`u` unmatched in `μ₀`), leaving `y`
unmatched and keeping the matched cardinality identical. -/
private def swapOneEdge [DecidableEq α] (μ₀ : Matching α) (u x : α)
    (hfu : μ₀.val u = u) (hx : μ₀.val x ≠ x) : Matching α := by
  set y := μ₀.val x with hy_def
  have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
  have hxy : x ≠ y := hx.symm
  have hxu : x ≠ u := fun h ↦ hx (by rw [hy_def, h, hfu])
  have hyu : y ≠ u := fun h ↦ hxu (by rw [← hinv x, ← hy_def, h, hfu])
  let f : α → α := fun z ↦
    if z = u then x
    else if z = x then u
    else if z = y then y
    else μ₀.val z
  have hff : ∀ z, f (f z) = z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; simp [f, hxu]
    by_cases hzx : z = x
    · subst hzx; simp [f, hxu]
    by_cases hzy : z = y
    · subst hzy; simp [f, hyu, hxy.symm]
    · have h1 : μ₀.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
      have h2 : μ₀.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
      have h3 : μ₀.val z ≠ y := fun h ↦ hzx (by rw [← hinv z, h, hy_def, hinv x])
      simp [f, hzu, hzx, hzy, h1, h2, h3, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

/-- Core `f`-bijection lemma for any maximal `M_k`-matching `μ₀` whose unmatched set `U` is large
enough that every even subset of size `≥ m` has a perfect matching (`m + 3 ≤ |U|`). -/
private lemma odd_unmatched_bijection_core [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k m : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    (hpm : ∀ S : Finset α, 2 ∣ S.card → m ≤ S.card →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S))
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hU_ge : m + 3 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    ∃ f : α ≃ α,
      (∀ v, μ₀.val v = v → μ₀.val (f v) = f v ∧ G.degree v = 2 * k ∧
        G.Adj v (f v) ∧ p.rank v (f v) = k + 1 ∧
        G.Adj v (f.symm v) ∧ p.rank v (f.symm v) = 1 ∧
        ∀ w, μ₀.val w = w → w ≠ f.symm v → G.Adj v w → k + 1 ≤ p.rank v w) ∧
      (∀ v, μ₀.val v ≠ v → f v = v) := by
  classical
  set U := Finset.univ.filter fun x ↦ μ₀.val x = x
  have hU_odd : ¬(2 ∣ U.card) := by
    intro heven
    obtain ⟨ν, hacc, hsupp⟩ := hpm U heven (by omega)
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    exact hno _ (isKStable_union_of_covers_highDeg p hmaxdeg hmax hacc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu)))
  have hstep : ∀ u : α, μ₀.val u = u →
      G.degree u = 2 * k ∧
      ∃ v : α, μ₀.val v = v ∧ v ≠ u ∧ G.Adj u v ∧ p.rank u v = k + 1 ∧ p.rank v u ≤ k ∧
        ∀ w : α, μ₀.val w = w → w ≠ u → w ≠ v → G.Adj v w → p.rank v u + k ≤ p.rank v w := by
    intro u hfu
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
    have hcard_erase : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem huU
    have heven_erase : 2 ∣ (U.erase u).card := by
      have : U.card % 2 = 1 := by omega
      omega
    obtain ⟨ν, hacc, hsupp⟩ := hpm (U.erase u) heven_erase (by omega)
    have hsupp' : ∀ x, ν.val x ≠ x ↔ μ₀.val x = x ∧ x ≠ u := by
      intro x
      rw [hsupp x, Finset.mem_erase, Finset.mem_filter]
      simp [and_comm]
    obtain ⟨hdegu, v, hfv, hvu, huv, hruv, hrvu, _, hno_w⟩ :=
      no_stable_nearPerfect_blocker p hmaxdeg hno hmax hfu ⟨ν, hacc, hsupp'⟩
    refine ⟨hdegu, v, hfv, hvu, huv, hruv, hrvu, ?_⟩
    intro w hfw hwu hwv hvw
    by_contra hlt
    push_neg at hlt
    have hvU : v ∈ U.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩⟩
    have hwU : w ∈ (U.erase u).erase v :=
      Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hfw⟩⟩⟩
    let S3 := ((U.erase u).erase v).erase w
    have hcard3 : S3.card = U.card - 3 := by
      rw [Finset.card_erase_of_mem hwU, Finset.card_erase_of_mem hvU, hcard_erase]; omega
    have heven3 : 2 ∣ S3.card := by
      have : U.card % 2 = 1 := by omega
      omega
    obtain ⟨ν', hacc', hsupp3⟩ := hpm S3 heven3 (by omega)
    refine hno_w w hfw hwu hwv hvw hlt ⟨ν', hacc', ?_⟩
    intro x
    rw [hsupp3 x]
    simp only [S3, Finset.mem_erase, U, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let g : α → α := fun u ↦
    if h : μ₀.val u = u then Classical.choose (hstep u h).2 else u
  have hg_spec : ∀ u (h : μ₀.val u = u),
      μ₀.val (g u) = g u ∧ g u ≠ u ∧ G.Adj u (g u) ∧ p.rank u (g u) = k + 1 ∧
      p.rank (g u) u ≤ k ∧
      ∀ w, μ₀.val w = w → w ≠ u → w ≠ g u → G.Adj (g u) w →
        p.rank (g u) u + k ≤ p.rank (g u) w := by
    intro u h
    have hdef : g u = Classical.choose (hstep u h).2 := dif_pos h
    rw [hdef]
    exact Classical.choose_spec (hstep u h).2
  have hg_fixed : ∀ u, μ₀.val u ≠ u → g u = u := fun u h ↦ dif_neg h
  have hginj : Function.Injective g := by
    intro u₁ u₂ heq
    by_cases h1 : μ₀.val u₁ = u₁
    · by_cases h2 : μ₀.val u₂ = u₂
      · obtain ⟨_, hne1, hadj1, _, hr1, hbound1⟩ := hg_spec u₁ h1
        obtain ⟨_, hne2, hadj2, _, hr2, _⟩ := hg_spec u₂ h2
        by_contra h12
        rw [← heq] at hne2 hadj2 hr2
        have hge := hbound1 u₂ h2 (Ne.symm h12) hne2.symm hadj2.symm
        have hpos := p.rank_pos (g u₁) u₁ hadj1.symm
        omega
      · have hs1 := (hg_spec u₁ h1).1
        rw [heq, hg_fixed u₂ h2] at hs1
        exact absurd hs1 h2
    · by_cases h2 : μ₀.val u₂ = u₂
      · have hs2 := (hg_spec u₂ h2).1
        rw [← heq, hg_fixed u₁ h1] at hs2
        exact absurd hs2 h1
      · rw [hg_fixed u₁ h1, hg_fixed u₂ h2] at heq; exact heq
  let f : α ≃ α := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hf_eq : ∀ u, f u = g u := fun _ ↦ rfl
  refine ⟨f, ?_, fun v hv ↦ hg_fixed v hv⟩
  intro v hfv
  have hdegv : G.degree v = 2 * k := (hstep v hfv).1
  obtain ⟨hffv, _, hadj_vf, hrvf, _, _⟩ := hg_spec v hfv
  set u := f.symm v with hu_def
  have hfu_eq : f u = v := f.apply_symm_apply v
  have hfu_fix : μ₀.val u = u := by
    by_contra hm
    have := hg_fixed u hm
    rw [← hf_eq, hfu_eq] at this
    exact hm (this.symm ▸ hfv)
  obtain ⟨_, hne_vu, hadj_uv, _, hrvu, hbound_v⟩ := hg_spec u hfu_fix
  rw [← hf_eq, hfu_eq] at hne_vu hadj_uv hrvu hbound_v
  have hfv_ne_u : f v ≠ u := by
    intro h
    rw [← hf_eq, h] at hrvf
    omega
  have hfv_ne_v : f v ≠ v := (hg_spec v hfv).2.1
  have hge_fv := hbound_v (f v) hffv hfv_ne_u hfv_ne_v hadj_vf
  have hpos_vu := p.rank_pos v u hadj_uv.symm
  rw [← hf_eq] at hrvf
  have hrvu_one : p.rank v u = 1 := by omega
  refine ⟨hffv, hdegv, hadj_vf, hrvf, hadj_uv.symm, hrvu_one, ?_⟩
  intro w hfw hwu hadj_vw
  have hwv : w ≠ v := (G.ne_of_adj hadj_vw).symm
  have hge := hbound_v w hfw hwu hwv hadj_vw
  omega

/-- Core no-cross-`M_k`-edge theorem for any maximum-cardinality `M_k`-matching `μ₀` under `hpm`
and `m + 3 ≤ |U|`. -/
private lemma odd_unmatched_no_cross_core [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k m : ℕ} (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    (hpm : ∀ S : Finset α, 2 ∣ S.card → m ≤ S.card →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S))
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : m + 3 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    ∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      ¬(p.rank u x ≤ k ∧ p.rank x u ≤ k) := by
  intro u x hfu hx hadj_ux ⟨hrux, hrxu⟩
  obtain ⟨f, hf_U, _⟩ := odd_unmatched_bijection_core p hmaxdeg hno hpm hmax.toMaxGood hU_ge
  set y := μ₀.val x with hy_def
  have hinv : ∀ z, μ₀.val (μ₀.val z) = z := μ₀.2
  have hxy : x ≠ y := hx.symm
  have hxu : x ≠ u := fun h ↦ hx (by rw [hy_def, h, hfu])
  have hyu : y ≠ u := fun h ↦ hxu (by rw [← hinv x, ← hy_def, h, hfu])
  let μ' := swapOneEdge μ₀ u x hfu hx
  have hμ'_u : μ'.val u = x := by simp [μ', swapOneEdge]
  have hμ'_x : μ'.val x = u := by simp [μ', swapOneEdge, hxu]
  have hμ'_y : μ'.val y = y := by
    show (if y = u then x else if y = x then u else if y = μ₀.val x then μ₀.val x else μ₀.val y) = y
    rw [if_neg hyu, if_neg hxy.symm, if_pos hy_def]
  have hμ'_other : ∀ z, z ≠ u → z ≠ x → z ≠ y → μ'.val z = μ₀.val z := by
    intro z h1 h2 h3
    show (if z = u then x else if z = x then u else if z = μ₀.val x then μ₀.val x else μ₀.val z) = μ₀.val z
    rw [if_neg h1, if_neg h2, if_neg (by rwa [← hy_def])]
  have hacc' : IsAcceptable G μ' := by
    intro z
    by_cases hzu : z = u; · right; rw [hzu, hμ'_u]; exact hadj_ux
    by_cases hzx : z = x; · right; rw [hzx, hμ'_x]; exact hadj_ux.symm
    by_cases hzy : z = y; · left; rw [hzy, hμ'_y]
    rw [hμ'_other z hzu hzx hzy]; exact hmax.1 z
  have hrank' : ∀ z, μ'.val z ≠ z → p.rank z (μ'.val z) ≤ k := by
    intro z hz
    by_cases hzu : z = u; · subst hzu; rw [hμ'_u]; exact hrux
    by_cases hzx : z = x; · subst hzx; rw [hμ'_x]; exact hrxu
    by_cases hzy : z = y; · subst hzy; exact absurd hμ'_y hz
    rw [hμ'_other z hzu hzx hzy] at hz ⊢
    exact hmax.2.1 z hz
  have hU'_eq : (Finset.univ.filter fun z ↦ μ'.val z = z) =
      insert y ((Finset.univ.filter fun z ↦ μ₀.val z = z).erase u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hzy : z = y
    · subst hzy; simp [hμ'_y]
    by_cases hzu : z = u
    · subst hzu; simp [hμ'_u, hxu, hyu.symm]
    by_cases hzx : z = x
    · subst hzx
      have hmz : μ₀.val z ≠ z := by rw [← hy_def]; exact hx
      simp [hμ'_x, hxu.symm, hmz, hxy]
    · rw [hμ'_other z hzu hzx hzy]; simp [hzy, hzu]
  have hy_not_in : y ∉ (Finset.univ.filter fun z ↦ μ₀.val z = z).erase u := by
    intro h
    have hyf := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
    have : μ₀.val y = x := by rw [hy_def, hinv x]
    exact hxy (this.symm.trans hyf)
  have hu_in : u ∈ (Finset.univ.filter fun z ↦ μ₀.val z = z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
  have hU'_card : (Finset.univ.filter fun z ↦ μ'.val z = z).card =
      (Finset.univ.filter fun z ↦ μ₀.val z = z).card := by
    rw [hU'_eq, Finset.card_insert_of_notMem hy_not_in, Finset.card_erase_of_mem hu_in]
    have := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  have hmax' : IsMaximumGoodMatching G p k μ' := by
    refine ⟨hacc', hrank', fun μ'' hacc'' hrank'' ↦ ?_⟩
    have hle := hmax.2.2 μ'' hacc'' hrank''
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun z ↦ μ'.val z = z)
    have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun z ↦ μ₀.val z = z)
    have hcard_eq : (Finset.univ.filter fun z ↦ μ'.val z ≠ z).card =
        (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).card := by
      have heq1 : (Finset.univ.filter fun z ↦ μ'.val z ≠ z) =
          (Finset.univ.filter fun z ↦ ¬μ'.val z = z) := by ext; simp
      have heq2 : (Finset.univ.filter fun z ↦ μ₀.val z ≠ z) =
          (Finset.univ.filter fun z ↦ ¬μ₀.val z = z) := by ext; simp
      rw [heq1, heq2]; omega
    refine hle.trans_eq ?_
    trans (Finset.univ.filter fun z ↦ μ₀.val z ≠ z).card
    · congr 1; ext; simp
    · rw [← hcard_eq]; congr 1; ext; simp
  obtain ⟨f', hf'_U, hf'_fix⟩ :=
    odd_unmatched_bijection_core p hmaxdeg hno hpm hmax'.toMaxGood (by rw [hU'_card]; exact hU_ge)
  set v := f u
  have hfv : μ₀.val v = v := (hf_U u hfu).1
  have hvu : v ≠ u := (G.ne_of_adj (hf_U u hfu).2.2.1).symm
  have hv_fix' : μ'.val v = v := by
    have hmem : v ∈ Finset.univ.filter fun z ↦ μ'.val z = z := by
      rw [hU'_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩⟩)
    exact (Finset.mem_filter.mp hmem).2
  have hv_u_adj : G.Adj v u := (hf_U u hfu).2.2.1.symm
  have hv_u_rank : p.rank v u = 1 := by
    have hspec := (hf_U v hfv).2.2.2.2.2.1
    simpa [v] using hspec
  set u' := f'.symm v
  have hspec' := hf'_U v hv_fix'
  have hu'_fix' : μ'.val u' = u' := by
    by_contra hm
    have h1 : f' u' = v := f'.apply_symm_apply v
    have : v = u' := h1.symm.trans (hf'_fix u' hm)
    exact hm (this ▸ hv_fix')
  have hv_u'_adj : G.Adj v u' := hspec'.2.2.2.2.1
  have hv_u'_rank : p.rank v u' = 1 := hspec'.2.2.2.2.2.1
  have heq : u' = u := p.rank_inj v u' u hv_u'_adj hv_u_adj (hv_u'_rank.trans hv_u_rank.symm)
  rw [heq, hμ'_u] at hu'_fix'
  exact hxu hu'_fix'

/-- Core double-counting bounds for any maximum-cardinality `M_k`-matching `μ₀` under
`|V| - 3 ≤ d_G(v) ≤ 2 * k`, `hpm`, and `m + 3 ≤ |U|` (`4 ≤ m`):
1. `U.card * (2 * k - 1) ≤ k * Fintype.card α` (unconditional, arbitrary `Q`), and
2. `U.card * (U.card - 4) ≤ Fintype.card α + Q.card`. -/
private lemma odd_unmatched_bounds_core [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k m : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    (hpm : ∀ S : Finset α, 2 ∣ S.card → m ≤ S.card →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S))
    (hm_ge : 4 ≤ m)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : m + 3 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    let U := Finset.univ.filter fun x : α ↦ μ₀.val x = x
    let P := Finset.univ.filter fun x : α ↦ μ₀.val x ≠ x
    let Q := (P ×ˢ P).filter
      (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
    U.card * (2 * k - 1) ≤ k * Fintype.card α ∧
      U.card * (U.card - 4) ≤ Fintype.card α + Q.card := by
  intro U P Q
  obtain ⟨f, hf_U, hf_fix⟩ := odd_unmatched_bijection_core p hmaxdeg hno hpm hmax.toMaxGood hU_ge
  have hnocross := odd_unmatched_no_cross_core p hmaxdeg hno hpm hmax hU_ge
  have hPU_card : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    have hP_eq : P = Finset.univ.filter (fun v : α ↦ ¬μ₀.val v = v) := by ext; simp [P]
    rw [Finset.card_univ] at this
    change U.card + (Finset.univ.filter (fun v : α ↦ ¬μ₀.val v = v)).card = Fintype.card α at this
    rw [hP_eq]; omega
  have hU_ge' : m + 3 ≤ U.card := hU_ge
  have hU_pos : 0 < U.card := by omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hU_pos
  have hu0_fix : μ₀.val u0 = u0 := (Finset.mem_filter.mp hu0).2
  have hk_pos : 1 ≤ k := by
    have hdeg0 := (hf_U u0 hu0_fix).2.1
    have hadj0 := (hf_U u0 hu0_fix).2.2.1
    have hpos := p.rank_pos u0 (f u0) hadj0
    have hle := p.rank_le u0 (f u0) hadj0
    omega
  -- Helper: number of neighbours of `x` with rank `≤ k` is `min k (G.degree x)`.
  have htop_card : ∀ x : α,
      ((G.neighborFinset x).filter fun y ↦ p.rank x y ≤ k).card = min k (G.degree x) := by
    intro x
    have hbij : ((G.neighborFinset x).filter fun y ↦ p.rank x y ≤ k).card =
        (Finset.range (min k (G.degree x))).card := by
      refine Finset.card_bij (fun y _ ↦ p.rank x y - 1) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        have hpos := p.rank_pos x y hy.1
        have hle := p.rank_le x y hy.1
        exact Finset.mem_range.mpr (by dsimp only; omega)
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        have h1 := p.rank_pos x y₁ hy₁.1
        have h2 := p.rank_pos x y₂ hy₂.1
        dsimp only at heq
        exact p.rank_inj x y₁ y₂ hy₁.1 hy₂.1 (by omega)
      · intro r hr
        rw [Finset.mem_range] at hr
        obtain ⟨y, hadj_xy, hr_eq⟩ := p.exists_rank_eq x (r := r + 1) (by omega) (by omega)
        exact ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_xy, by omega⟩,
          by dsimp only; omega⟩
    simpa using hbij
  -- Helper: number of neighbours of `x` with rank `≥ k + 1` is at most `k`.
  have hbot_le : ∀ x : α,
      ((G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y).card ≤ k := by
    intro x
    have hbij : ((G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y).card ≤
        (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun y ↦ p.rank x y - (k + 1)) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        have hle := p.rank_le x y hy.1
        have hdegx := hmaxdeg x
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
        dsimp only at heq
        exact p.rank_inj x y₁ y₂ hy₁.1 hy₂.1 (by omega)
    simpa using hbij
  -- Double-counting helper.
  have hdouble : ∀ (s t : Finset α) (q : α → α → Prop) [∀ x y, Decidable (q x y)],
      ∑ x ∈ s, (t.filter (fun y ↦ q x y)).card =
        ((s ×ˢ t).filter (fun e ↦ q e.1 e.2)).card := by
    intro s t q _
    simp only [Finset.card_filter, Finset.sum_product]
  -- Let `A = {(v, x) ∈ U × P | G.Adj v x ∧ p.rank v x ≤ k}`.
  set A := (U ×ˢ P).filter fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k
  -- Step 1: `A.card = U.card * (k - 1)`.
  have hA_eq : A.card = U.card * (k - 1) := by
    rw [← hdouble U P (fun v x ↦ G.Adj v x ∧ p.rank v x ≤ k)]
    have hrow : ∀ v ∈ U, (P.filter fun x ↦ G.Adj v x ∧ p.rank v x ≤ k).card = k - 1 := by
      intro v hv
      have hfv : μ₀.val v = v := (Finset.mem_filter.mp hv).2
      obtain ⟨_, hdegv, _, _, hadj_pre, hr_pre, hother⟩ := hf_U v hfv
      let S := (G.neighborFinset v).filter fun y ↦ p.rank v y ≤ k
      have hS_card : S.card = k := by
        rw [htop_card v, hdegv]; exact Nat.min_eq_left (by omega)
      have hpre_mem : f.symm v ∈ S :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_pre, by omega⟩
      have hfilt_eq : (P.filter fun x ↦ G.Adj v x ∧ p.rank v x ≤ k) = S.erase (f.symm v) := by
        ext x
        simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hmx, hadj_vx, hrvx⟩
          refine ⟨?_, hadj_vx, hrvx⟩
          intro hxeq
          have hpre_fix : μ₀.val (f.symm v) = f.symm v := by
            by_contra hm
            have hv_eq : v = f.symm v := (f.apply_symm_apply v).symm.trans (hf_fix _ hm)
            exact (G.ne_of_adj hadj_pre) hv_eq
          exact hmx (hxeq.symm ▸ hpre_fix)
        · rintro ⟨hxne, hadj_vx, hrvx⟩
          refine ⟨?_, hadj_vx, hrvx⟩
          intro hfx
          have hge := hother x hfx hxne hadj_vx
          omega
      rw [hfilt_eq, Finset.card_erase_of_mem hpre_mem, hS_card]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  -- Step 2: `A.card ≤ P.card * k`, yielding the unconditional linear bound!
  have hA_le_Pk : A.card ≤ P.card * k := by
    have hflip : A.card ≤ ((P ×ˢ Finset.univ).filter fun e ↦ G.Adj e.1 e.2 ∧ k + 1 ≤ p.rank e.1 e.2).card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at he
        rcases he with ⟨⟨hvU, hxP⟩, hadj_vx, hrvx⟩
        have hfv : μ₀.val e.1 = e.1 := (Finset.mem_filter.mp hvU).2
        have hmx : μ₀.val e.2 ≠ e.2 := (Finset.mem_filter.mp hxP).2
        have hnc := hnocross e.1 e.2 hfv hmx hadj_vx
        have hrxv : k + 1 ≤ p.rank e.2 e.1 := by by_contra hlt; push_neg at hlt; exact hnc ⟨hrvx, by omega⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hxP, Finset.mem_univ _⟩, hadj_vx.symm, hrxv⟩)
      · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    rw [← hdouble P Finset.univ (fun x y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y)] at hflip
    have hsum_le : ∑ x ∈ P, (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y).card ≤
        ∑ _x ∈ P, k := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have heq : (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y) =
          (G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y := by
        ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [heq]; exact hbot_le x
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    exact hflip.trans hsum_le
  have hlin : U.card * (2 * k - 1) ≤ k * Fintype.card α := by
    have h1 : U.card * (k - 1) ≤ P.card * k := hA_eq ▸ hA_le_Pk
    have h2 : U.card * (2 * k - 1) + U.card = U.card * (2 * k) := by
      rw [← mul_add_one]; congr 1; omega
    have h2b : U.card * (2 * k) = U.card * k + U.card * k := by
      rw [two_mul, mul_add]
    have h3 : U.card * (k - 1) + U.card = U.card * k := by
      rw [← mul_add_one]; congr 1; omega
    have h4 : k * Fintype.card α = P.card * k + U.card * k := by
      rw [← hPU_card, mul_add, mul_comm k P.card, mul_comm k U.card]
    omega
  -- Step 3: Quadratic bound `U.card * (U.card - 4) ≤ Fintype.card α + Q.card`!
  -- First, `k - 1 ≤ P.card`, so `k ≤ G.degree x` for every `x ∈ P`!
  have hP_ge : k - 1 ≤ P.card := by
    have hsub : A ⊆ U ×ˢ P := Finset.filter_subset _ _
    have hcard := Finset.card_le_card hsub
    rw [hA_eq, Finset.card_product] at hcard
    exact Nat.le_of_mul_le_mul_left hcard hU_pos
  set R := (P ×ˢ U).filter fun e ↦ G.Adj e.1 e.2 ∧ p.rank e.1 e.2 ≤ k
  set BP := (P ×ˢ P).filter fun e ↦
    G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ k + 1 ≤ p.rank e.2 e.1
  -- Bound on `R.card`: `R.card + U.card * U.card ≤ U.card * (k + 4)`.
  have hR_bound : R.card + U.card * U.card ≤ U.card * (k + 4) := by
    have hR_sum : R.card = ∑ v ∈ U, (P.filter fun x ↦ G.Adj x v ∧ p.rank x v ≤ k).card := by
      have hswap : R.card = ((U ×ˢ P).filter fun e ↦ G.Adj e.2 e.1 ∧ p.rank e.2 e.1 ≤ k).card := by
        refine Finset.card_bij (fun e _ ↦ e.swap) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter, Finset.mem_product] at he ⊢
          exact ⟨⟨he.1.2, he.1.1⟩, he.2.1, he.2.2⟩
        · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
        · intro e he
          rw [Finset.mem_filter, Finset.mem_product] at he
          exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he.1.2, he.1.1⟩, he.2.1, he.2.2⟩,
            Prod.swap_swap e⟩
      rw [hswap, ← hdouble U P (fun v x ↦ G.Adj x v ∧ p.rank x v ≤ k)]
    have hrow_R : ∀ v ∈ U,
        (P.filter fun x ↦ G.Adj x v ∧ p.rank x v ≤ k).card + U.card ≤ k + 4 := by
      intro v hv
      have hfv : μ₀.val v = v := (Finset.mem_filter.mp hv).2
      obtain ⟨hffv, hdegv, hadj_fv, hrvf, hadj_pre, hr_pre, hother⟩ := hf_U v hfv
      -- High-rank neighbours of `v` (`k + 2 ≤ p.rank v z`): at most `k - 1` total!
      let Hi := (G.neighborFinset v).filter fun z ↦ k + 2 ≤ p.rank v z
      have hHi_le : Hi.card ≤ k - 1 := by
        have hbij : Hi.card ≤ (Finset.range (k - 1)).card := by
          refine Finset.card_le_card_of_injOn (fun z ↦ p.rank v z - (k + 2)) ?_ ?_
          · intro z hz
            rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
            have hle := p.rank_le v z hz.1
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
          · intro z₁ hz₁ z₂ hz₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz₁ hz₂
            dsimp only at heq
            exact p.rank_inj v z₁ z₂ hz₁.1 hz₂.1 (by omega)
        simpa using hbij
      -- Two disjoint subsets of `Hi`:
      -- `S_P = {x ∈ P | G.Adj x v ∧ p.rank x v ≤ k}` and `S_U = {w ∈ U | G.Adj v w ∧ w ≠ f.symm v ∧ w ≠ f v}`.
      let SP := P.filter fun x ↦ G.Adj x v ∧ p.rank x v ≤ k
      let SU := U.filter fun w ↦ G.Adj v w ∧ w ≠ f.symm v ∧ w ≠ f v
      have hSP_sub : SP ⊆ Hi := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hmx : μ₀.val x ≠ x := (Finset.mem_filter.mp hx.1).2
        have hnc := hnocross v x hfv hmx hx.2.1.symm
        have hrvx_gt : k + 1 ≤ p.rank v x := by
          by_contra hlt; push_neg at hlt; exact hnc ⟨by omega, hx.2.2⟩
        have hrvx_ne : p.rank v x ≠ k + 1 := by
          intro heq
          have hx_eq : x = f v := p.rank_inj v x (f v) hx.2.1.symm hadj_fv (heq.trans hrvf.symm)
          exact hmx (hx_eq ▸ hffv)
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx.2.1.symm, by omega⟩
      have hSU_sub : SU ⊆ Hi := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hfw : μ₀.val w = w := (Finset.mem_filter.mp hw.1).2
        have hge := hother w hfw hw.2.2.1 hw.2.1
        have hne : p.rank v w ≠ k + 1 := by
          intro heq
          exact hw.2.2.2 (p.rank_inj v w (f v) hw.2.1 hadj_fv (heq.trans hrvf.symm))
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2.1, by omega⟩
      have hdisj : Disjoint SP SU := by
        rw [Finset.disjoint_left]
        intro z hzP hzU
        have h1 : μ₀.val z ≠ z := (Finset.mem_filter.mp (Finset.mem_filter.mp hzP).1).2
        have h2 : μ₀.val z = z := (Finset.mem_filter.mp (Finset.mem_filter.mp hzU).1).2
        exact h1 h2
      have hsum_Hi : SP.card + SU.card ≤ k - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_card (Finset.union_subset hSP_sub hSU_sub)).trans hHi_le
      -- Lower bound on `SU.card`: `U.card - 5 ≤ SU.card`!
      have hSU_ge : U.card ≤ SU.card + 5 := by
        -- `U \ SU ⊆ {v, f.symm v, f v} ∪ {w ∈ univ.erase v | ¬G.Adj v w}`!
        let NonNbr := (Finset.univ.erase v).filter fun w ↦ ¬G.Adj v w
        have hNon_le : NonNbr.card ≤ 2 := by
          have hpart := Finset.filter_card_add_filter_neg_card_eq_card
            (s := Finset.univ.erase v) (p := G.Adj v)
          have hdeg_eq : ((Finset.univ.erase v).filter (G.Adj v)).card = G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext w
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              SimpleGraph.mem_neighborFinset]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
          have herase : (Finset.univ.erase v).card = Fintype.card α - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          have hm := hmindeg v
          rw [hdeg_eq] at hpart
          change G.degree v + NonNbr.card = (Finset.univ.erase v).card at hpart
          omega
        have hU_sub : U ⊆ SU ∪ ({v, f.symm v, f v} ∪ NonNbr) := by
          intro w hw
          by_cases hwv : w = v
          · simp [hwv]
          by_cases hadj : G.Adj v w
          · by_cases h1 : w = f.symm v
            · simp [h1]
            by_cases h2 : w = f v
            · simp [h2]
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hadj, h1, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, hadj⟩))
        have hcard_le := Finset.card_le_card hU_sub
        have htri_le : ({v, f.symm v, f v} : Finset α).card ≤ 3 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        have hu1 := Finset.card_union_le SU ({v, f.symm v, f v} ∪ NonNbr)
        have hu2 := Finset.card_union_le ({v, f.symm v, f v} : Finset α) NonNbr
        omega
      change SP.card + U.card ≤ k + 4
      omega
    have hsum := Finset.sum_le_sum hrow_R
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul,
      ← hR_sum] at hsum
    exact hsum
  -- Step 4: Count top-`k` non-mate arcs out of `P`: `Q.card + BP.card + R.card = P.card * (k - 1)`.
  have hP_top_sum : Q.card + BP.card + R.card = P.card * (k - 1) := by
    have hrow : ∀ x ∈ P,
        (P.filter fun y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ p.rank y x ≤ k).card +
        (P.filter fun y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ k + 1 ≤ p.rank y x).card +
        (U.filter fun u ↦ G.Adj x u ∧ p.rank x u ≤ k).card = k - 1 := by
      intro x hx
      have hmx : μ₀.val x ≠ x := (Finset.mem_filter.mp hx).2
      have hdegx_ge : k ≤ G.degree x := by
        have hm := hmindeg x
        omega
      let S := (G.neighborFinset x).filter fun y ↦ p.rank x y ≤ k
      have hS_card : S.card = k := by
        rw [htop_card x]; exact Nat.min_eq_left hdegx_ge
      have hadj_m : G.Adj x (μ₀.val x) := (hmax.1 x).resolve_left hmx
      have hrm : p.rank x (μ₀.val x) ≤ k := hmax.2.1 x hmx
      have hm_in : μ₀.val x ∈ S :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_m, hrm⟩
      let S' := S.erase (μ₀.val x)
      have hS'_card : S'.card = k - 1 := by rw [Finset.card_erase_of_mem hm_in, hS_card]
      let S1 := P.filter fun y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ p.rank y x ≤ k
      let S2 := P.filter fun y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ k + 1 ≤ p.rank y x
      let S3 := U.filter fun u ↦ G.Adj x u ∧ p.rank x u ≤ k
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro y h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2.2.2
        have a2 := (Finset.mem_filter.mp h2).2.2.2.2
        omega
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]; intro y h12 h3
        have hyU : μ₀.val y = y := (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 hyU
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 hyU
      have hunion : S1 ∪ S2 ∪ S3 = S' := by
        ext y
        simp only [S1, S2, S3, S', S, P, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ((⟨_, hadj, hne, hr, _⟩ | ⟨_, hadj, hne, hr, _⟩) | ⟨hfy, hadj, hr⟩)
          · exact ⟨hne, hadj, hr⟩
          · exact ⟨hne, hadj, hr⟩
          · refine ⟨?_, hadj, hr⟩
            intro heq
            have hmy : μ₀.val (μ₀.val x) = μ₀.val x := heq ▸ hfy
            rw [μ₀.2 x] at hmy; exact hmx hmy.symm
        · rintro ⟨hne, hadj, hr⟩
          by_cases hfy : μ₀.val y = y
          · exact Or.inr ⟨hfy, hadj, hr⟩
          · by_cases hryx : p.rank y x ≤ k
            · exact Or.inl (Or.inl ⟨hfy, hadj, hne, hr, hryx⟩)
            · exact Or.inl (Or.inr ⟨hfy, hadj, hne, hr, by omega⟩)
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3, hunion, hS'_card]
    have hsum := Finset.sum_congr rfl hrow
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      hdouble P P (fun x y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ p.rank y x ≤ k),
      hdouble P P (fun x y ↦ G.Adj x y ∧ y ≠ μ₀.val x ∧ p.rank x y ≤ k ∧ k + 1 ≤ p.rank y x),
      hdouble P U (fun x u ↦ G.Adj x u ∧ p.rank x u ≤ k)] at hsum
    exact hsum
  -- Step 5: `A` (swapped into `P × U`) and `BP` (swapped into `P × P`) inject disjointly into
  -- `{(x, z) ∈ P × univ | G.Adj x z ∧ k + 1 ≤ p.rank x z}`, which has size `≤ P.card * k`!
  have hABP_le : A.card + BP.card ≤ P.card * k := by
    let Bot := (P ×ˢ (Finset.univ : Finset α)).filter fun e ↦ G.Adj e.1 e.2 ∧ k + 1 ≤ p.rank e.1 e.2
    let BotU := Bot.filter fun e ↦ μ₀.val e.2 = e.2
    let BotP := Bot.filter fun e ↦ μ₀.val e.2 ≠ e.2
    have hA_le_BotU : A.card ≤ BotU.card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at he
        rcases he with ⟨⟨hvU, hxP⟩, hadj_vx, hrvx⟩
        have hfv : μ₀.val e.1 = e.1 := (Finset.mem_filter.mp hvU).2
        have hmx : μ₀.val e.2 ≠ e.2 := (Finset.mem_filter.mp hxP).2
        have hnc := hnocross e.1 e.2 hfv hmx hadj_vx
        have hrxv : k + 1 ≤ p.rank e.2 e.1 := by by_contra hlt; push_neg at hlt; exact hnc ⟨hrvx, by omega⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxP, Finset.mem_univ _⟩, hadj_vx.symm, hrxv⟩, hfv⟩)
      · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    have hBP_le_BotP : BP.card ≤ BotP.card := by
      refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
      · intro e he
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at he
        rcases he with ⟨⟨hxP, hyP⟩, hadj_xy, _, _, hryx⟩
        have hmx : μ₀.val e.1 ≠ e.1 := (Finset.mem_filter.mp hxP).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyP, Finset.mem_univ _⟩, hadj_xy.symm, hryx⟩, hmx⟩)
      · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    have hBot_disj : Disjoint BotU BotP := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hBot_le : Bot.card ≤ P.card * k := by
      rw [← hdouble P Finset.univ (fun x y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y)]
      have hsum_le : ∑ x ∈ P, (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y).card ≤
          ∑ _x ∈ P, k := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have heq : (Finset.univ.filter fun y ↦ G.Adj x y ∧ k + 1 ≤ p.rank x y) =
            (G.neighborFinset x).filter fun y ↦ k + 1 ≤ p.rank x y := by
          ext y; simp [SimpleGraph.mem_neighborFinset]
        rw [heq]; exact hbot_le x
      rw [Finset.sum_const, smul_eq_mul] at hsum_le
      exact hsum_le
    calc A.card + BP.card ≤ BotU.card + BotP.card := Nat.add_le_add hA_le_BotU hBP_le_BotP
      _ = (BotU ∪ BotP).card := (Finset.card_union_of_disjoint hBot_disj).symm
      _ ≤ Bot.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ ≤ P.card * k := hBot_le
  -- Combine `hA_eq`, `hP_top_sum`, `hABP_le`, `hR_bound`, `hPU_card`!
  have hquad : U.card * (U.card - 4) ≤ Fintype.card α + Q.card := by
    have hU_k : U.card * (k - 1) + U.card = U.card * k := by
      rw [← mul_add_one]; congr 1; omega
    have hP_k : P.card * (k - 1) + P.card = P.card * k := by
      rw [← mul_add_one]; congr 1; omega
    have hU_4 : U.card * (U.card - 4) + 4 * U.card = U.card * U.card := by
      rw [mul_comm 4 U.card, ← mul_add]; congr 1; omega
    have hU_k4 : U.card * (k + 4) = U.card * k + 4 * U.card := by
      rw [mul_add, mul_comm U.card 4]
    omega
  exact ⟨hlin, hquad⟩

open Classical in
/-- **Bijection and zero cross-`M_k` edges for `|U| ≥ 9` under `|V| - 3 ≤ d_G(v) ≤ 2k`
(Theorem 18(1)).**
If `|V| - 3 ≤ d_G(v) ≤ 2 * k`, `p` has no `k`-stable matching, and `μ₀` is a maximum-cardinality
mutual-top-`k` matching with `9 ≤ |U|`, then there is a bijection `f : α ≃ α` preserving `U`
such that every `v ∈ U` has `G.degree v = 2 * k`, `p.rank v (f.symm v) = 1`, `p.rank v (f v) = k + 1`,
and no mutual-top-`k` edge connects `U` to `V \ U`. -/
theorem dense_odd_unmatched_bijection {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 9 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    (∃ f : α ≃ α,
      (∀ v, μ₀.val v = v → μ₀.val (f v) = f v ∧ G.degree v = 2 * k ∧
        G.Adj v (f v) ∧ p.rank v (f v) = k + 1 ∧
        G.Adj v (f.symm v) ∧ p.rank v (f.symm v) = 1 ∧
        ∀ w, μ₀.val w = w → w ≠ f.symm v → G.Adj v w → k + 1 ≤ p.rank v w) ∧
      (∀ v, μ₀.val v ≠ v → f v = v)) ∧
    (∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      ¬(p.rank u x ≤ k ∧ p.rank x u ≤ k)) := by
  exact ⟨odd_unmatched_bijection_core p hmaxdeg hno
      (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three hmindeg hev hge)
      hmax.toMaxGood hU_ge,
    odd_unmatched_no_cross_core p hmaxdeg hno
      (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three hmindeg hev hge) hmax hU_ge⟩

open Classical in
/-- **Bijection and zero cross-`M_k` edges for `|U| ≥ 7` under `|V| - 3 ≤ d_G(v) ≤ 2k` and
`α(G) ≤ 2` (Theorem 18(1')).**
Covers `K_{2k+3} - C_{2k+3}` and every `2`-factor complement with no triangle in the `2`-factor. -/
theorem dense_alpha2_unmatched_bijection {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (halpha : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x → G.Adj x y ∨ G.Adj y z ∨ G.Adj z x)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 7 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    (∃ f : α ≃ α,
      (∀ v, μ₀.val v = v → μ₀.val (f v) = f v ∧ G.degree v = 2 * k ∧
        G.Adj v (f v) ∧ p.rank v (f v) = k + 1 ∧
        G.Adj v (f.symm v) ∧ p.rank v (f.symm v) = 1 ∧
        ∀ w, μ₀.val w = w → w ≠ f.symm v → G.Adj v w → k + 1 ≤ p.rank v w) ∧
      (∀ v, μ₀.val v ≠ v → f v = v)) ∧
    (∀ u x : α, μ₀.val u = u → μ₀.val x ≠ x → G.Adj u x →
      ¬(p.rank u x ≤ k ∧ p.rank x u ≤ k)) := by
  exact ⟨odd_unmatched_bijection_core p hmaxdeg hno
      (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three_alpha_le_two hmindeg halpha hev hge)
      hmax.toMaxGood hU_ge,
    odd_unmatched_no_cross_core p hmaxdeg hno
      (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three_alpha_le_two hmindeg halpha hev hge) hmax hU_ge⟩

open Classical in
/-- **Unconditional linear bound for `|U| ≥ 9` under `|V| - 3 ≤ d_G(v) ≤ 2k` (Theorem 18(2)).**
Holds for arbitrary `Q`: `|U| * (2 * k - 1) ≤ k * |V|`. -/
theorem dense_odd_unmatched_card_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 9 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    (Finset.univ.filter fun x ↦ μ₀.val x = x).card * (2 * k - 1) ≤ k * Fintype.card α :=
  (odd_unmatched_bounds_core p hmaxdeg hmindeg hno
    (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three hmindeg hev hge) (by omega) hmax hU_ge).1

open Classical in
/-- **Quadratic bound for `|U| ≥ 9` under `|V| - 3 ≤ d_G(v) ≤ 2k` (Theorem 18(3)).**
`|U| * (|U| - 4) ≤ |V| + |Q|`, where `Q` is the set of ordered non-mate mutual-top-`k` pairs in `P`. -/
theorem dense_odd_unmatched_quad_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 9 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    let U := Finset.univ.filter fun x : α ↦ μ₀.val x = x
    let P := Finset.univ.filter fun x : α ↦ μ₀.val x ≠ x
    let Q := (P ×ˢ P).filter
      (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
    U.card * (U.card - 4) ≤ Fintype.card α + Q.card :=
  (odd_unmatched_bounds_core p hmaxdeg hmindeg hno
    (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three hmindeg hev hge) (by omega) hmax hU_ge).2

open Classical in
/-- **Corollary (`k ≤ 6`, `|V| ≤ 2k + 3`):** under `|V| - 3 ≤ d_G(v) ≤ 2 * k` and `k ≤ 6`,
every maximum-cardinality `M_k`-matching of a counterexample profile leaves at most `7` unmatched
vertices (`|U| ≤ 7`, ruling out `|U| ≥ 9` unconditionally for arbitrary `Q`). -/
theorem dense_odd_unmatched_le_seven {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : k ≤ 6)
    (hcard : Fintype.card α ≤ 2 * k + 3)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀) :
    (Finset.univ.filter fun x ↦ μ₀.val x = x).card ≤ 7 := by
  set U := Finset.univ.filter fun x ↦ μ₀.val x = x
  by_contra hgt
  push_neg at hgt
  by_cases h9 : 9 ≤ U.card
  · have hlin := dense_odd_unmatched_card_le p hmaxdeg hmindeg hno hmax h9
    change U.card * (2 * k - 1) ≤ k * Fintype.card α at hlin
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      refine hno (emptyMatching α) ⟨isAcceptable_emptyMatching G, fun i j ⟨hadj, _, _, _⟩ ↦ ?_⟩
      have hdeg0 := hmaxdeg i
      have hpos : 0 < G.degree i := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      omega
    have hmul : 9 * (2 * k - 1) ≤ U.card * (2 * k - 1) := Nat.mul_le_mul_right _ h9
    have hrh : k * Fintype.card α ≤ k * (2 * k + 3) := Nat.mul_le_mul_left k hcard
    have hle : 9 * (2 * k - 1) ≤ k * (2 * k + 3) := hmul.trans (hlin.trans hrh)
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hU8 : U.card = 8 := by omega
    obtain ⟨ν, hacc, hsupp⟩ := exists_pm_of_minDeg_sub_three hmindeg (by omega : 2 ∣ U.card) (by omega)
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    exact hno _ (isKStable_union_of_covers_highDeg p hmaxdeg hmax.toMaxGood hacc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu)))

open Classical in
/-- **Unconditional linear bound for `|U| ≥ 7` under `|V| - 3 ≤ d_G(v) ≤ 2k` and `α(G) ≤ 2`
(Theorem 18(4a)).**
Holds for arbitrary `Q`: `|U| * (2 * k - 1) ≤ k * |V|`. -/
theorem dense_alpha2_unmatched_card_le {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (halpha : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x → G.Adj x y ∨ G.Adj y z ∨ G.Adj z x)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 7 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    (Finset.univ.filter fun x ↦ μ₀.val x = x).card * (2 * k - 1) ≤ k * Fintype.card α :=
  (odd_unmatched_bounds_core p hmaxdeg hmindeg hno
    (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three_alpha_le_two hmindeg halpha hev hge)
    (by omega) hmax hU_ge).1

open Classical in
/-- **Quadratic bound for `|U| ≥ 7` under `|V| - 3 ≤ d_G(v) ≤ 2k` and `α(G) ≤ 2`
(Theorem 18(4b)).**
`|U| * (|U| - 4) ≤ |V| + |Q|`. -/
theorem dense_alpha2_unmatched_quad_bound {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ}
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (halpha : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x → G.Adj x y ∨ G.Adj y z ∨ G.Adj z x)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀)
    (hU_ge : 7 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card) :
    let U := Finset.univ.filter fun x : α ↦ μ₀.val x = x
    let P := Finset.univ.filter fun x : α ↦ μ₀.val x ≠ x
    let Q := (P ×ˢ P).filter
      (fun e ↦ G.Adj e.1 e.2 ∧ e.2 ≠ μ₀.val e.1 ∧ p.rank e.1 e.2 ≤ k ∧ p.rank e.2 e.1 ≤ k)
    U.card * (U.card - 4) ≤ Fintype.card α + Q.card :=
  (odd_unmatched_bounds_core p hmaxdeg hmindeg hno
    (fun _ hev hge ↦ exists_pm_of_minDeg_sub_three_alpha_le_two hmindeg halpha hev hge)
    (by omega) hmax hU_ge).2

open Classical in
/-- **Corollary (`k ≤ 4`, `|V| ≤ 2k + 3`, `α(G) ≤ 2`):** under `|V| - 3 ≤ d_G(v) ≤ 2 * k` and no
independent triple (covering `K_7 - C_7`, `K_9 - C_9`, and `K_{11} - C_{11}`), every
maximum-cardinality `M_k`-matching of a counterexample profile leaves at most `5` unmatched
vertices (`|U| ≤ 5`, unconditionally for arbitrary `Q`). -/
theorem dense_alpha2_unmatched_le_five {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : k ≤ 4)
    (hcard : Fintype.card α ≤ 2 * k + 3)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 3 ≤ G.degree v)
    (halpha : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x → G.Adj x y ∨ G.Adj y z ∨ G.Adj z x)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaximumGoodMatching G p k μ₀) :
    (Finset.univ.filter fun x ↦ μ₀.val x = x).card ≤ 5 := by
  set U := Finset.univ.filter fun x ↦ μ₀.val x = x
  by_contra hgt
  push_neg at hgt
  by_cases h7 : 7 ≤ U.card
  · have hlin := dense_alpha2_unmatched_card_le p hmaxdeg hmindeg halpha hno hmax h7
    change U.card * (2 * k - 1) ≤ k * Fintype.card α at hlin
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      refine hno (emptyMatching α) ⟨isAcceptable_emptyMatching G, fun i j ⟨hadj, _, _, _⟩ ↦ ?_⟩
      have hdeg0 := hmaxdeg i
      have hpos : 0 < G.degree i := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      omega
    have hmul : 7 * (2 * k - 1) ≤ U.card * (2 * k - 1) := Nat.mul_le_mul_right _ h7
    have hrh : k * Fintype.card α ≤ k * (2 * k + 3) := Nat.mul_le_mul_left k hcard
    have hle : 7 * (2 * k - 1) ≤ k * (2 * k + 3) := hmul.trans (hlin.trans hrh)
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  · have hU6 : U.card = 6 := by omega
    obtain ⟨ν, hacc, hsupp⟩ := exists_pm_of_minDeg_sub_three hmindeg (by omega : 2 ∣ U.card) (by omega)
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    exact hno _ (isKStable_union_of_covers_highDeg p hmaxdeg hmax.toMaxGood hacc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu)))

end OddDenseBound

end Roommates
