import RoommatesGraph.EvenDense4

/-!
# Cyclic-3-party and no-cross-`M_k` structure for `K_3 ⊔ K_1` unmatched sets (Theorem 25)

In any finite simple graph `G` with `Δ(G) ≤ 2 * k` and a preference profile `p` admitting no
`k`-stable matching, if a maximal `M_k`-matching `μ₀` leaves an unmatched set `U = {a, b, c, d}`
inducing `K_3 ⊔ K_1` (triangle `{a, b, c}` plus isolated vertex `d` in `G[U]`), then:
1. `a, b, c` each have degree `2 * k` and form a cyclic 3-party (`rank = 1` forward,
   `rank = k + 1` backward); and
2. no edge between `{a, b, c}` and any `μ₀`-matched vertex `y` lies in `M_k(p)`.

Combined with `even_minDeg_sub_four_unmatched_dichotomy` (`EvenDense4.lean`), this gives a
complete formal soundness bridge for the even-order `|V| - 4 ≤ d_G(v) ≤ 2 * k` cube-and-conquer
reduction (in particular for all `8`-regular `12`-vertex graphs at `k = 4`).
-/

namespace Roommates

section EvenDense4Struct

variable {α : Type*} [Fintype α]

open Classical in
/-- Helper: if `μ₀` is a maximal `M_k`-matching with unmatched set `{x, y, z, d}` where `d` is
isolated in `G[U]` and `G.Adj y z`, then matching `{y, z}` inside `U` must be `k`-blocked at `x`. -/
private theorem k3k1_match_one_blocker {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {x y z d : α} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hxd : x ≠ d) (hyd : y ≠ d) (hzd : z ≠ d)
    (hfx : μ₀.val x = x) (hfy : μ₀.val y = y) (hfz : μ₀.val z = z) (hfd : μ₀.val d = d)
    (hU : ∀ w, μ₀.val w = w → w = x ∨ w = y ∨ w = z ∨ w = d)
    (hdx : ¬G.Adj d x) (hdy : ¬G.Adj d y) (hdz : ¬G.Adj d z)
    (hyz_adj : G.Adj y z) :
    G.degree x = 2 * k ∧
    ((G.Adj x y ∧ p.rank x y = k + 1 ∧ p.rank y x ≤ k ∧ p.rank y x + k ≤ p.rank y z) ∨
     (G.Adj x z ∧ p.rank x z = k + 1 ∧ p.rank z x ≤ k ∧ p.rank z x + k ≤ p.rank z y)) := by
  let ν : Matching α := ⟨Equiv.swap y z, fun w ↦ Equiv.swap_apply_self y z w⟩
  have hdisj : ∀ w, ν.val w ≠ w → μ₀.val w = w := by
    intro w hw
    by_cases hwy : w = y
    · subst hwy; exact hfy
    by_cases hwz : w = z
    · subst hwz; exact hfz
    exfalso; exact hw (Equiv.swap_apply_of_ne_of_ne hwy hwz)
  have hacc_ν : IsAcceptable G ν := by
    intro w
    by_cases hwy : w = y
    · subst hwy; right; simpa [ν] using hyz_adj
    by_cases hwz : w = z
    · subst hwz; right; simpa [ν] using hyz_adj.symm
    left; exact Equiv.swap_apply_of_ne_of_ne hwy hwz
  let μ := unionDisjoint μ₀ ν hdisj
  have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hmax.1 hacc_ν
  have hnot : ¬IsKStable G p.rank k μ := hno μ
  unfold IsKStable at hnot
  push_neg at hnot
  obtain ⟨u, v, hb⟩ := hnot hacc
  obtain ⟨hadj, hne_m, hu_gain, hv_gain⟩ := hb
  have hfu : μ₀.val u = u := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hu_gain
    have := hmax.2.1 u h; have := p.rank_pos u v hadj; omega
  have hfv : μ₀.val v = v := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hv_gain
    have := hmax.2.1 v h; have := p.rank_pos v u hadj.symm; omega
  have hμx : μ.val x = x := by
    rw [unionDisjoint_apply_of_fixed hdisj hfx]
    exact Equiv.swap_apply_of_ne_of_ne hxy hzx.symm
  have hμy : μ.val y = z := by
    rw [unionDisjoint_apply_of_fixed hdisj hfy]; exact Equiv.swap_apply_left y z
  have hμz : μ.val z = y := by
    rw [unionDisjoint_apply_of_fixed hdisj hfz]; exact Equiv.swap_apply_right y z
  have hpair : (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ (u = x ∧ v = z) ∨ (u = z ∧ v = x) := by
    have huv : u ≠ v := G.ne_of_adj hadj
    rcases hU u hfu with rfl | rfl | rfl | rfl <;> rcases hU v hfv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · exact absurd hadj.symm hdx
    · right; left; exact ⟨rfl, rfl⟩
    · exact absurd rfl huv
    · exfalso; exact hne_m hμy
    · exact absurd hadj.symm hdy
    · right; right; right; exact ⟨rfl, rfl⟩
    · exfalso; exact hne_m hμz
    · exact absurd rfl huv
    · exact absurd hadj.symm hdz
    · exact absurd hadj hdx
    · exact absurd hadj hdy
    · exact absurd hadj hdz
    · exact absurd rfl huv
  have h_xy : G.Adj x y → p.rank x y + k ≤ p.rank x x → p.rank y x + k ≤ p.rank y z →
      G.degree x = 2 * k ∧ G.Adj x y ∧ p.rank x y = k + 1 ∧ p.rank y x ≤ k ∧
      p.rank y x + k ≤ p.rank y z := by
    intro h1 h2 h3
    have hd_x := hdeg x
    have hd_y := hdeg y
    have hsx := p.rank_self x
    have hryz := p.rank_le y z hyz_adj
    have hnotm := hmax.2.2 x y hfx hfy h1
    refine ⟨by omega, h1, by omega, by omega, h3⟩
  have h_xz : G.Adj x z → p.rank x z + k ≤ p.rank x x → p.rank z x + k ≤ p.rank z y →
      G.degree x = 2 * k ∧ G.Adj x z ∧ p.rank x z = k + 1 ∧ p.rank z x ≤ k ∧
      p.rank z x + k ≤ p.rank z y := by
    intro h1 h2 h3
    have hd_x := hdeg x
    have hd_z := hdeg z
    have hsx := p.rank_self x
    have hrzy := p.rank_le z y hyz_adj.symm
    have hnotm := hmax.2.2 x z hfx hfz h1
    refine ⟨by omega, h1, by omega, by omega, h3⟩
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hμx] at hu_gain; rw [hμy] at hv_gain
    have h := h_xy hadj hu_gain hv_gain; exact ⟨h.1, Or.inl h.2⟩
  · rw [hμy] at hu_gain; rw [hμx] at hv_gain
    have h := h_xy hadj.symm hv_gain hu_gain; exact ⟨h.1, Or.inl h.2⟩
  · rw [hμx] at hu_gain; rw [hμz] at hv_gain
    have h := h_xz hadj hu_gain hv_gain; exact ⟨h.1, Or.inr h.2⟩
  · rw [hμz] at hu_gain; rw [hμx] at hv_gain
    have h := h_xz hadj.symm hv_gain hu_gain; exact ⟨h.1, Or.inr h.2⟩

open Classical in
/-- Helper: in a `K_3 ⊔ K_1` unmatched set `{a, b, c, d}` (`d` isolated in `G[U]`) whose triangle
`{a, b, c}` is a cyclic 3-party (`rank c a = 1, rank b c = 1, rank c b = k + 1`), no edge
between `a` and a `μ₀`-matched vertex `y` can be mutually in top `k`. -/
private theorem no_cross_mk_of_k3k1 {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c d : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c) (hfd : μ₀.val d = d)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c ∨ w = d)
    (hbc_adj : G.Adj b c) (hca_adj : G.Adj c a)
    (hdc : ¬G.Adj d c)
    (hrc_a : p.rank c a = 1) (hrb_c : p.rank b c = 1) (hrc_b : p.rank c b = k + 1)
    {y : α} (hym : μ₀.val y ≠ y) (hay : G.Adj a y)
    (hray : p.rank a y ≤ k) (hrya : p.rank y a ≤ k) : False := by
  let x := μ₀.val y
  have hxy : x ≠ y := hym
  have hxm : μ₀.val x ≠ x := fun h ↦ hym ((μ₀.2 y).symm.trans h).symm
  have hxa : x ≠ a := fun h ↦ hxm (by rw [h, hfa])
  have hxb : x ≠ b := fun h ↦ hxm (by rw [h, hfb])
  have hxc : x ≠ c := fun h ↦ hxm (by rw [h, hfc])
  have hxd : x ≠ d := fun h ↦ hxm (by rw [h, hfd])
  have hya : y ≠ a := fun h ↦ hym (by rw [h, hfa])
  have hyb : y ≠ b := fun h ↦ hym (by rw [h, hfb])
  have hyc : y ≠ c := fun h ↦ hym (by rw [h, hfc])
  have hyd : y ≠ d := fun h ↦ hym (by rw [h, hfd])
  -- First matching `μ₁`: replace `{x, y}` by `{a, y}` and `{b, c}`, leaving `x` and `d` unmatched.
  let f1 : α → α := fun w ↦
    if w = x then x
    else if w = y then a
    else if w = a then y
    else if w = b then c
    else if w = c then b
    else if w = d then d
    else μ₀.val w
  have hf_other : ∀ w, w ≠ x → w ≠ y → w ≠ a → w ≠ b → w ≠ c → w ≠ d →
      μ₀.val w ≠ x ∧ μ₀.val w ≠ y ∧ μ₀.val w ≠ a ∧ μ₀.val w ≠ b ∧ μ₀.val w ≠ c ∧ μ₀.val w ≠ d := by
    intro w hwx hwy hwa hwb hwc hwd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply hwy; have := μ₀.2 w; rw [h] at this; exact this.symm.trans (μ₀.2 y)
    · intro h; apply hwx; have := μ₀.2 w; rw [h] at this; exact this.symm
    · intro h; apply hwa; have := μ₀.2 w; rw [h, hfa] at this; exact this.symm
    · intro h; apply hwb; have := μ₀.2 w; rw [h, hfb] at this; exact this.symm
    · intro h; apply hwc; have := μ₀.2 w; rw [h, hfc] at this; exact this.symm
    · intro h; apply hwd; have := μ₀.2 w; rw [h, hfd] at this; exact this.symm
  have hf1_inv : Function.Involutive f1 := by
    intro w
    by_cases hwx : w = x; · subst hwx; simp [f1]
    by_cases hwy : w = y; · subst hwy; simp [f1, hxy.symm, hxa.symm, hya.symm]
    by_cases hwa : w = a; · subst hwa; simp [f1, hxa.symm, hya.symm, hxy.symm]
    by_cases hwb : w = b; · subst hwb; simp [f1, hxb.symm, hyb.symm, hab.symm, hxc.symm, hyc.symm, hca, hbc.symm]
    by_cases hwc : w = c; · subst hwc; simp [f1, hxc.symm, hyc.symm, hca, hbc.symm, hxb.symm, hyb.symm, hab.symm]
    by_cases hwd : w = d; · subst hwd; simp [f1, hxd.symm, hyd.symm, had.symm, hbd.symm, hcd.symm]
    have ho := hf_other w hwx hwy hwa hwb hwc hwd
    have hfw : f1 w = μ₀.val w := by simp [f1, hwx, hwy, hwa, hwb, hwc, hwd]
    rw [hfw]; simp [f1, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2, μ₀.2 w]
  let μ₁ : Matching α := ⟨hf1_inv.toPerm, hf1_inv⟩
  have hacc1 : IsAcceptable G μ₁ := by
    intro w
    by_cases hwx : w = x; · subst hwx; left; show f1 x = x; simp [f1]
    by_cases hwy : w = y; · subst hwy; right; show G.Adj w (f1 w); simpa [f1, hxy.symm] using hay.symm
    by_cases hwa : w = a; · subst hwa; right; show G.Adj w (f1 w); simpa [f1, hxa.symm, hya.symm] using hay
    by_cases hwb : w = b; · subst hwb; right; show G.Adj w (f1 w); simpa [f1, hxb.symm, hyb.symm, hab.symm] using hbc_adj
    by_cases hwc : w = c; · subst hwc; right; show G.Adj w (f1 w); simpa [f1, hxc.symm, hyc.symm, hca, hbc.symm] using hbc_adj.symm
    by_cases hwd : w = d; · subst hwd; left; show f1 w = w; simp [f1, hxd.symm, hyd.symm, had.symm, hbd.symm, hcd.symm]
    have hfw : μ₁.val w = μ₀.val w := by show f1 w = μ₀.val w; simp [f1, hwx, hwy, hwa, hwb, hwc, hwd]
    rw [hfw]; exact hmax.1 w
  have himmune1 : ∀ w, w ≠ x → w ≠ c → w ≠ d → p.rank w (μ₁.val w) ≤ k := by
    intro w hwx hwc hwd
    by_cases hwy : w = y; · subst hwy; show p.rank w (f1 w) ≤ k; simpa [f1, hxy.symm] using hrya
    by_cases hwa : w = a; · subst hwa; show p.rank w (f1 w) ≤ k; simpa [f1, hxa.symm, hya.symm] using hray
    by_cases hwb : w = b
    · subst hwb
      have h1 : μ₁.val w = c := by show f1 w = c; simp [f1, hxb.symm, hyb.symm, hab.symm]
      rw [h1, hrb_c]; have := p.rank_pos a y hay; omega
    have hfw : μ₁.val w = μ₀.val w := by show f1 w = μ₀.val w; simp [f1, hwx, hwy, hwa, hwb, hwc, hwd]
    rw [hfw]
    have hwm : μ₀.val w ≠ w := by
      intro hfix
      rcases hU w hfix with rfl | rfl | rfl | rfl
      · exact hwa rfl
      · exact hwb rfl
      · exact hwc rfl
      · exact hwd rfl
    exact hmax.2.1 w hwm
  -- Since `μ₁` is not `k`-stable, it must have a `k`-blocking pair `{u, v}` inside `{x, c, d}`.
  have hnot1 := hno μ₁
  unfold IsKStable at hnot1
  push_neg at hnot1
  obtain ⟨u, v, hadj1, -, hu1, hv1⟩ := hnot1 hacc1
  have hfc1 : μ₁.val c = b := by show f1 c = b; simp [f1, hxc.symm, hyc.symm, hca, hbc.symm]
  have hfx1 : μ₁.val x = x := by show f1 x = x; simp [f1]
  have hfd1 : μ₁.val d = d := by show f1 d = d; simp [f1, hxd.symm, hyd.symm, had.symm, hbd.symm, hcd.symm]
  have h_xcd : ∀ w z, G.Adj w z → p.rank w z + k ≤ p.rank w (μ₁.val w) → w = x ∨ w = c ∨ w = d := by
    intro w z hwz hgain
    by_contra h; push_neg at h
    have h1 := himmune1 w h.1 h.2.1 h.2.2
    have h2 := p.rank_pos w z hwz; omega
  have hc_blk : ∀ w, G.Adj c w → p.rank c w + k ≤ p.rank c b → w = a := by
    intro w hcw hgain
    rw [hrc_b] at hgain
    have h1 := p.rank_pos c w hcw
    exact p.rank_inj c w a hcw hca_adj (by omega)
  have hxd_blk : G.Adj x d ∧ p.rank x d ≤ k + 1 ∧ p.rank d x ≤ k + 1 := by
    have hu_in := h_xcd u v hadj1 hu1
    have hv_in := h_xcd v u hadj1.symm hv1
    have hne_uv : u ≠ v := G.ne_of_adj hadj1
    have hsx := p.rank_self x; have hdx_deg := hdeg x
    have hsd := p.rank_self d; have hdd_deg := hdeg d
    rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
    · exact absurd rfl hne_uv
    · rw [hfc1] at hv1; exact absurd (hc_blk x hadj1.symm hv1) hxa
    · rw [hfx1] at hu1; rw [hfd1] at hv1; exact ⟨hadj1, by omega, by omega⟩
    · rw [hfc1] at hu1; exact absurd (hc_blk x hadj1 hu1) hxa
    · exact absurd rfl hne_uv
    · exact absurd hadj1.symm hdc
    · rw [hfd1] at hu1; rw [hfx1] at hv1; exact ⟨hadj1.symm, by omega, by omega⟩
    · exact absurd hadj1 hdc
    · exact absurd rfl hne_uv
  -- Second matching `μ₂`: add `{x, d}` to `μ₁`! Every vertex except `c, x, d` is shielded (`≤ k`),
  -- `{x, d}` is matched, `{c, d}` is not an edge, and `{c, x}` cannot block at `c`.
  let f2 : α → α := fun w ↦
    if w = x then d
    else if w = d then x
    else f1 w
  have hf2_inv : Function.Involutive f2 := by
    intro w
    by_cases hwx : w = x; · subst hwx; simp [f2, hxd.symm]
    by_cases hwd : w = d; · subst hwd; simp [f2]
    have hf1_ne_x : f1 w ≠ x := fun h ↦ by
      have := hf1_inv w; rw [h] at this; simp [f1] at this; exact hwx this.symm
    have hf1_ne_d : f1 w ≠ d := fun h ↦ by
      have := hf1_inv w; rw [h] at this
      have hfd' : f1 d = d := by simp [f1, hxd.symm, hyd.symm, had.symm, hbd.symm, hcd.symm]
      rw [hfd'] at this; exact hwd this.symm
    simp [f2, hwx, hwd, hf1_ne_x, hf1_ne_d, hf1_inv w]
  let μ₂ : Matching α := ⟨hf2_inv.toPerm, hf2_inv⟩
  have hacc2 : IsAcceptable G μ₂ := by
    intro w
    by_cases hwx : w = x; · subst hwx; right; show G.Adj x (f2 x); simpa [f2] using hxd_blk.1
    by_cases hwd : w = d; · subst hwd; right; show G.Adj w (f2 w); simpa [f2, hxd.symm] using hxd_blk.1.symm
    have hfw : μ₂.val w = μ₁.val w := by show f2 w = f1 w; simp [f2, hwx, hwd]
    rw [hfw]; exact hacc1 w
  apply hno μ₂
  refine ⟨hacc2, fun u v ⟨hadj2, hne_m2, hu2, hv2⟩ ↦ ?_⟩
  have h_xcd2 : ∀ w z, G.Adj w z → p.rank w z + k ≤ p.rank w (μ₂.val w) → w = x ∨ w = c ∨ w = d := by
    intro w z hwz hgain
    by_contra h; push_neg at h
    have hfw : μ₂.val w = μ₁.val w := by show f2 w = f1 w; simp [f2, h.1, h.2.2]
    rw [hfw] at hgain
    have h1 := himmune1 w h.1 h.2.1 h.2.2
    have h2 := p.rank_pos w z hwz; omega
  have hfc2 : μ₂.val c = b := by show f2 c = b; simp [f2, hxc.symm, hcd]; exact hfc1
  have hfx2 : μ₂.val x = d := by show f2 x = d; simp [f2]
  have hfd2 : μ₂.val d = x := by show f2 d = x; simp [f2, hxd.symm]
  have hu_in := h_xcd2 u v hadj2 hu2
  have hv_in := h_xcd2 v u hadj2.symm hv2
  have hne_uv : u ≠ v := G.ne_of_adj hadj2
  rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
  · exact hne_uv rfl
  · rw [hfc2] at hv2; exact hxa (hc_blk x hadj2.symm hv2)
  · exact hne_m2 hfx2
  · rw [hfc2] at hu2; exact hxa (hc_blk x hadj2 hu2)
  · exact hne_uv rfl
  · exact hdc hadj2.symm
  · exact hne_m2 hfd2
  · exact hdc hadj2
  · exact hne_uv rfl

/-- **Structure theorem for `K_3 ⊔ K_1` unmatched sets (Theorem 25(a)).**
If `Δ(G) ≤ 2 * k`, `p` has no `k`-stable matching, and `μ₀` is a maximal `M_k`-matching with
unmatched set `U = {a, b, c, d}` where `d` is isolated in `G[U]` (`¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c`)
and `a, b, c` are pairwise distinct, then `a, b, c` form a triangle of degree-`2 * k` vertices,
form a cyclic 3-party (`rank = 1` forward, `rank = k + 1` backward), and no edge between
`{a, b, c}` and any `μ₀`-matched vertex lies in `M_k(p)`. -/
theorem no_isKStable_card_unmatched_k3_k1 {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c d : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c) (hfd : μ₀.val d = d)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c ∨ w = d)
    (hda : ¬G.Adj d a) (hdb : ¬G.Adj d b) (hdc : ¬G.Adj d c)
    (hab_adj : G.Adj a b) (hbc_adj : G.Adj b c) (hca_adj : G.Adj c a) :
    (G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) ∧
    ((p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
      p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
     (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
      p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1)) ∧
    (∀ u, (u = a ∨ u = b ∨ u = c) → ∀ y, μ₀.val y ≠ y → G.Adj u y →
      ¬(p.rank u y ≤ k ∧ p.rank y u ≤ k)) := by
  have hU_bca : ∀ w, μ₀.val w = w → w = b ∨ w = c ∨ w = a ∨ w = d := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hU_cab : ∀ w, μ₀.val w = w → w = c ∨ w = a ∨ w = b ∨ w = d := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨hda_eq, ha_blk⟩ :=
    k3k1_match_one_blocker p hdeg hno hmax hab hbc hca had hbd hcd hfa hfb hfc hfd hU hda hdb hdc hbc_adj
  obtain ⟨hdb_eq, hb_blk⟩ :=
    k3k1_match_one_blocker p hdeg hno hmax hbc hca hab hbd hcd had hfb hfc hfa hfd hU_bca hdb hdc hda hca_adj
  obtain ⟨hdc_eq, hc_blk⟩ :=
    k3k1_match_one_blocker p hdeg hno hmax hca hab hbc hcd had hbd hfc hfa hfb hfd hU_cab hdc hda hdb hab_adj
  have hcyc :
      (p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
       p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
      (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
       p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1) := by
    have ha_pos1 := p.rank_pos a b hab_adj
    have ha_pos2 := p.rank_pos a c hca_adj.symm
    have hb_pos1 := p.rank_pos b c hbc_adj
    have hb_pos2 := p.rank_pos b a hab_adj.symm
    have hc_pos1 := p.rank_pos c a hca_adj
    have hc_pos2 := p.rank_pos c b hbc_adj.symm
    rcases ha_blk with ⟨_, ha1, ha2, ha3⟩ | ⟨_, ha1, ha2, ha3⟩ <;>
    rcases hb_blk with ⟨_, hb1, hb2, hb3⟩ | ⟨_, hb1, hb2, hb3⟩ <;>
    rcases hc_blk with ⟨_, hc1, hc2, hc3⟩ | ⟨_, hc1, hc2, hc3⟩
    · right; exact ⟨by omega, by omega, by omega, ha1, hc1, hb1⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · left; exact ⟨by omega, by omega, by omega, ha1, hb1, hc1⟩
  refine ⟨⟨hda_eq, hdb_eq, hdc_eq⟩, hcyc, ?_⟩
  intro u hu y hym huy ⟨h1, h2⟩
  rcases hcyc with ⟨hab1, hbc1, hca1, hac2, hba2, hcb2⟩ | ⟨hac1, hcb1, hba1, hab2, hca2, hbc2⟩
  · rcases hu with rfl | rfl | rfl
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hab hbc hca had hbd hcd hfa hfb hfc hfd hU
        hbc_adj hca_adj hdc hca1 hbc1 hcb2 hym huy h1 h2
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hbc hca hab hbd hcd had hfb hfc hfa hfd hU_bca
        hca_adj hab_adj hda hab1 hca1 hac2 hym huy h1 h2
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hca hab hbc hcd had hbd hfc hfa hfb hfd hU_cab
        hab_adj hbc_adj hdb hbc1 hab1 hba2 hym huy h1 h2
  · have hU_acb : ∀ w, μ₀.val w = w → w = a ∨ w = c ∨ w = b ∨ w = d := fun w hw ↦ by
      rcases hU w hw with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hU_cba : ∀ w, μ₀.val w = w → w = c ∨ w = b ∨ w = a ∨ w = d := fun w hw ↦ by
      rcases hU w hw with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hU_bac : ∀ w, μ₀.val w = w → w = b ∨ w = a ∨ w = c ∨ w = d := fun w hw ↦ by
      rcases hU w hw with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hu with rfl | rfl | rfl
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hca.symm hbc.symm hab.symm had hcd hbd hfa hfc hfb hfd hU_acb
        hbc_adj.symm hab_adj.symm hdb hba1 hcb1 hbc2 hym huy h1 h2
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hab.symm hca.symm hbc.symm hbd had hcd hfb hfa hfc hfd hU_bac
        hca_adj.symm hbc_adj.symm hdc hcb1 hac1 hca2 hym huy h1 h2
    · exact no_cross_mk_of_k3k1 p hdeg hno hmax hbc.symm hab.symm hca.symm hcd hbd had hfc hfb hfa hfd hU_cba
        hab_adj.symm hca_adj.symm hda hac1 hba1 hab2 hym huy h1 h2

/-- **Complete even-order `|V| - 4` reduction (Theorem 25(b)).**
For any even-order graph `G` with `|V(G)| - 4 ≤ d_G(v) ≤ 2 * k`, if a profile `p` has no
`k`-stable matching, then there exists a maximal `M_k`-matching `μ₀` whose unmatched set `U` is
either:
1. `K_3 ⊔ K_1` (`U = {a, b, c, d}`, `d` isolated in `G[U]`), where `{a, b, c}` is a cyclic 3-party
   of degree-`2 * k` vertices with NO cross-`M_k` edge to any `μ₀`-matched vertex; or
2. `K_3 ⊔ K_3` (`U = {a, b, c} ⊔ {x, y, z}`, two disjoint triangles with no edges between them). -/
theorem even_minDeg_sub_four_no_isKStable_reduction [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ) :
    ∃ μ₀ : Matching α, IsMaxGoodMatching G p k μ₀ ∧
      let U := Finset.univ.filter fun x ↦ μ₀.val x = x
      (U.card = 4 ∧ ∃ a b c d : α, U = {a, b, c, d} ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c ∧
        (G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) ∧
        ((p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
          p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
         (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
          p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1)) ∧
        (∀ u, (u = a ∨ u = b ∨ u = c) → ∀ y, μ₀.val y ≠ y → G.Adj u y →
          ¬(p.rank u y ≤ k ∧ p.rank y u ≤ k))) ∨
      (U.card = 6 ∧ ∃ a b c x y z : α, U = {a, b, c, x, y, z} ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
        ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
        ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) := by
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  refine ⟨μ₀, hmax, ?_⟩
  rcases even_minDeg_sub_four_unmatched_dichotomy p heven hmin hmaxdeg hno hmax with
    ⟨hcard, a, b, c, d, hUeq, hab, hac, had, hbc, hbd, hcd, hab_a, hbc_a, hca_a, hda, hdb, hdc⟩ | h6
  · left
    have hmem : ∀ w, μ₀.val w = w ↔ w = a ∨ w = b ∨ w = c ∨ w = d := by
      intro w
      have : w ∈ Finset.univ.filter (fun x ↦ μ₀.val x = x) ↔ w ∈ ({a, b, c, d} : Finset α) := by
        rw [hUeq]
      simpa using this
    have hfa : μ₀.val a = a := (hmem a).2 (Or.inl rfl)
    have hfb : μ₀.val b = b := (hmem b).2 (Or.inr (Or.inl rfl))
    have hfc : μ₀.val c = c := (hmem c).2 (Or.inr (Or.inr (Or.inl rfl)))
    have hfd : μ₀.val d = d := (hmem d).2 (Or.inr (Or.inr (Or.inr rfl)))
    have hst := no_isKStable_card_unmatched_k3_k1 p hmaxdeg hno hmax hab hbc hac.symm had hbd hcd
      hfa hfb hfc hfd (fun w hw ↦ (hmem w).1 hw) hda hdb hdc hab_a hbc_a hca_a
    exact ⟨hcard, a, b, c, d, hUeq, hab, hac, had, hbc, hbd, hcd,
      hab_a, hbc_a, hca_a, hda, hdb, hdc, hst.1, hst.2.1, hst.2.2⟩
  · exact Or.inr h6

end EvenDense4Struct

end Roommates
