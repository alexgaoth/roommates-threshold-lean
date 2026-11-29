import RoommatesGraph.Defs

/-!
# At most two high-degree vertices imply `K(G) ≤ k`

Let `k ≥ 1` and let `G` be a finite simple graph in which at most two vertices have degree at least
`2 * k` (equivalently, there is a set `S` of size at most `2` such that every vertex outside `S`
has degree at most `2 * k - 1`). Then every strict preference profile on `G` admits a `k`-stable
matching (`GraphBound G k`, hence `graphThreshold G ≤ k`).

This generalizes the degree bound of Fanelli and Moscardelli (ECAI 2025, Theorem 1; `Upper.lean`,
which is the case `S = ∅`) from `0` to `2` vertices of unrestricted degree. The bound `|S| ≤ 2`
is sharp at `k = 1` (by `K_3`, which has `3` vertices of degree `2` and `K(K_3) = 2`) and at
`k = 2` (by a `9`-vertex graph with `3` vertices of degree `6` and `6` vertices of degree `3`,
which has `K ≥ 3`).
-/

namespace Roommates

section TwoHighDeg

variable {α : Type*} [Fintype α]

open Classical in
/-- Given a matching `μ₀` supported outside `S` and a matching `μ` that agrees with `μ₀` on every
vertex matched by `μ₀`, if `μ₀` is a maximum-cardinality good matching outside `S` (every matched
vertex has rank `≤ k`) and every vertex outside `S` has degree `≤ 2 * k - 1`, then no edge
incident to a `μ₀`-matched vertex and no edge with both endpoints outside `S` can `k`-block `μ`. -/
private theorem not_blocking_outside_S {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k) (S : Finset α)
    (hdeg : ∀ v, v ∉ S → G.degree v ≤ 2 * k - 1)
    {μ₀ μ : Matching α}
    (hμ₀_rank : ∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k)
    (hμ₀_max : ∀ u v, u ∉ S → v ∉ S → μ₀.val u = u → μ₀.val v = v → G.Adj u v →
      ¬(p.rank u v ≤ k ∧ p.rank v u ≤ k))
    (hμ_acc : IsAcceptable G μ)
    (hagree : ∀ x, μ₀.val x ≠ x → μ.val x = μ₀.val x) :
    ∀ i j, (μ₀.val i ≠ i ∨ μ₀.val j ≠ j ∨ (i ∉ S ∧ j ∉ S)) →
      ¬IsKBlockingPair G p.rank k μ i j := by
  intro i j hcase hb
  rcases hb with ⟨hadj, _, hi_gain, hj_gain⟩
  have hblk_of_matched : ∀ x y, G.Adj x y → μ₀.val x ≠ x →
      p.rank x y + k ≤ p.rank x (μ.val x) → False := by
    intro x y hxy hxm hgain
    rw [hagree x hxm] at hgain
    have h1 := p.rank_pos x y hxy
    have h2 := hμ₀_rank x hxm
    omega
  rcases hcase with him | hjm | ⟨hiS, hjS⟩
  · exact hblk_of_matched i j hadj him hi_gain
  · exact hblk_of_matched j i hadj.symm hjm hj_gain
  · by_cases him : μ₀.val i ≠ i
    · exact hblk_of_matched i j hadj him hi_gain
    by_cases hjm : μ₀.val j ≠ j
    · exact hblk_of_matched j i hadj.symm hjm hj_gain
    push_neg at him hjm
    have hri_le : p.rank i (μ.val i) ≤ 2 * k := by
      have hself : p.rank i i = G.degree i + 1 := p.rank_self i
      have hdi := hdeg i hiS
      rcases hμ_acc i with hfix | hμadj
      · rw [hfix, hself]; omega
      · have := p.rank_le i (μ.val i) hμadj; omega
    have hrj_le : p.rank j (μ.val j) ≤ 2 * k := by
      have hself : p.rank j j = G.degree j + 1 := p.rank_self j
      have hdj := hdeg j hjS
      rcases hμ_acc j with hfix | hμadj
      · rw [hfix, hself]; omega
      · have := p.rank_le j (μ.val j) hμadj; omega
    exact hμ₀_max i j hiS hjS him hjm hadj ⟨by omega, by omega⟩

open Classical in
/-- A maximum-cardinality matching outside `S` whose matched vertices all have rank at most `k`. -/
private theorem exists_max_good_outside {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (S : Finset α) :
    ∃ μ₀ : Matching α,
      IsAcceptable G μ₀ ∧
      (∀ x ∈ S, μ₀.val x = x) ∧
      (∀ x, μ₀.val x ≠ x → p.rank x (μ₀.val x) ≤ k) ∧
      (∀ u v, u ∉ S → v ∉ S → μ₀.val u = u → μ₀.val v = v → G.Adj u v →
        ¬(p.rank u v ≤ k ∧ p.rank v u ≤ k)) := by
  let Good : Matching α → Prop := fun μ ↦
    IsAcceptable G μ ∧ (∀ x ∈ S, μ.val x = x) ∧ (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k)
  let f : Matching α → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ _ ↦ rfl, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image _ f hne
  have hgood : Good μ₀ := (Finset.mem_filter.1 hμ₀).2
  refine ⟨μ₀, hgood.1, hgood.2.1, hgood.2.2, ?_⟩
  intro u v huS hvS hfu hfv hadj ⟨hruv, hrvu⟩
  have huv : u ≠ v := G.ne_of_adj hadj
  have hinv : ∀ x, μ₀.val (μ₀.val x) = x := μ₀.2
  have hne' : ∀ x, x ≠ u → x ≠ v → μ₀.val x ≠ u ∧ μ₀.val x ≠ v := fun x hxu hxv ↦
    ⟨fun h ↦ hxu (by have := hinv x; rw [h, hfu] at this; exact this.symm),
     fun h ↦ hxv (by have := hinv x; rw [h, hfv] at this; exact this.symm)⟩
  let ν : Equiv.Perm α := Equiv.swap u v * μ₀.val
  have hνu : ν u = v := by show Equiv.swap u v (μ₀.val u) = v; rw [hfu, Equiv.swap_apply_left]
  have hνv : ν v = u := by show Equiv.swap u v (μ₀.val v) = u; rw [hfv, Equiv.swap_apply_right]
  have hνx : ∀ x, x ≠ u → x ≠ v → ν x = μ₀.val x := fun x hxu hxv ↦
    Equiv.swap_apply_of_ne_of_ne (hne' x hxu hxv).1 (hne' x hxu hxv).2
  have hνinv : Function.Involutive ν := fun x ↦ by
    by_cases hxu : x = u
    · rw [hxu, hνu, hνv]
    by_cases hxv : x = v
    · rw [hxv, hνv, hνu]
    rw [hνx x hxu hxv, hνx _ (hne' x hxu hxv).1 (hne' x hxu hxv).2, hinv]
  let μ' : Matching α := ⟨ν, hνinv⟩
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hxS ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxu : x = u
      · right; rw [hxu, hνu]; exact hadj
      by_cases hxv : x = v
      · right; rw [hxv, hνv]; exact hadj.symm
      rw [hνx x hxu hxv]; exact hgood.1 x
    · show ν x = x
      have hxu : x ≠ u := fun h ↦ huS (h ▸ hxS)
      have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
      rw [hνx x hxu hxv]; exact hgood.2.1 x hxS
    · show p.rank x (ν x) ≤ k
      have hx' : ν x ≠ x := hx
      by_cases hxu : x = u
      · rw [hxu, hνu]; exact hruv
      by_cases hxv : x = v
      · rw [hxv, hνv]; exact hrvu
      rw [hνx x hxu hxv] at hx' ⊢; exact hgood.2.2 x hx'
  have hlt : f μ₀ < f μ' := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ν u ≠ u; rw [hνu]; exact huv.symm
      · rw [Finset.mem_filter]; exact fun h ↦ h.2 hfu
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      show ν x ≠ x
      have hxu : x ≠ u := fun h ↦ hx.2 (by rw [h, hfu])
      have hxv : x ≠ v := fun h ↦ hx.2 (by rw [h, hfv])
      rw [hνx x hxu hxv]; exact hx.2
  exact absurd (hmax μ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)) (not_le.2 hlt)

/-- Extending a matching `μ₀` by one disjoint edge `{a, b}` (`a ≠ b`, both fixed by `μ₀`). -/
private noncomputable def addEdge (μ₀ : Matching α) {a b : α}
    (hab : a ≠ b) (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) : Matching α := by
  classical
  exact ⟨Equiv.swap a b * μ₀.val, fun x ↦ by
    have hinv : ∀ y, μ₀.val (μ₀.val y) = y := μ₀.2
    have hne : ∀ y, y ≠ a → y ≠ b → μ₀.val y ≠ a ∧ μ₀.val y ≠ b := fun y hya hyb ↦
      ⟨fun h ↦ hya (by have := hinv y; rw [h, hfa] at this; exact this.symm),
       fun h ↦ hyb (by have := hinv y; rw [h, hfb] at this; exact this.symm)⟩
    show Equiv.swap a b (μ₀.val (Equiv.swap a b (μ₀.val x))) = x
    by_cases hxa : x = a
    · subst hxa; rw [hfa, Equiv.swap_apply_left, hfb, Equiv.swap_apply_right]
    by_cases hxb : x = b
    · subst hxb; rw [hfb, Equiv.swap_apply_right, hfa, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_of_ne_of_ne (hne x hxa hxb).1 (hne x hxa hxb).2,
        hinv x, Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩

omit [Fintype α] in
private theorem addEdge_left (μ₀ : Matching α) {a b : α}
    (hab : a ≠ b) (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) :
    (addEdge μ₀ hab hfa hfb).val a = b := by
  classical
  change Equiv.swap a b (μ₀.val a) = b
  rw [hfa, Equiv.swap_apply_left]

omit [Fintype α] in
private theorem addEdge_right (μ₀ : Matching α) {a b : α}
    (hab : a ≠ b) (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) :
    (addEdge μ₀ hab hfa hfb).val b = a := by
  classical
  change Equiv.swap a b (μ₀.val b) = a
  rw [hfb, Equiv.swap_apply_right]

omit [Fintype α] in
private theorem addEdge_other (μ₀ : Matching α) {a b x : α}
    (hab : a ≠ b) (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (addEdge μ₀ hab hfa hfb).val x = μ₀.val x := by
  classical
  change Equiv.swap a b (μ₀.val x) = μ₀.val x
  have hinv := μ₀.2 x
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro h; rw [h, hfa] at hinv; exact hxa hinv.symm
  · intro h; rw [h, hfb] at hinv; exact hxb hinv.symm

omit [Fintype α] in
private theorem addEdge_acceptable {G : SimpleGraph α} {μ₀ : Matching α}
    (hacc : IsAcceptable G μ₀) {a b : α}
    (hadj : G.Adj a b) (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) :
    IsAcceptable G (addEdge μ₀ (G.ne_of_adj hadj) hfa hfb) := by
  intro x
  by_cases hxa : x = a
  · right; subst hxa; rw [addEdge_left]; exact hadj
  by_cases hxb : x = b
  · right; subst hxb; rw [addEdge_right]; exact hadj.symm
  rw [addEdge_other _ _ _ _ hxa hxb]; exact hacc x

open Classical in
/-- Match `x` (fixed by `μ₀`) to its best neighbour in `U` (all fixed by `μ₀`, not containing `x`),
if one exists. Returns a matching extending `μ₀`. -/
private theorem extend_one {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ₀ : Matching α) (hacc : IsAcceptable G μ₀)
    (x : α) (U : Finset α) (hxU : x ∉ U)
    (hfx : μ₀.val x = x) (hfU : ∀ u ∈ U, μ₀.val u = u) :
    ∃ μ : Matching α,
      IsAcceptable G μ ∧
      (∀ z, μ₀.val z ≠ z → μ.val z = μ₀.val z) ∧
      (∀ u ∈ U, μ.val u = x ∨ μ.val u = u) ∧
      (∀ u ∈ U, G.Adj x u → p.rank x (μ.val x) ≤ p.rank x u) := by
  let N := U.filter (fun u ↦ G.Adj x u)
  by_cases hN : N.Nonempty
  · obtain ⟨w, hwN, hw_min⟩ := Finset.exists_min_image N (p.rank x) hN
    have hwU : w ∈ U := (Finset.mem_filter.mp hwN).1
    have hxw : G.Adj x w := (Finset.mem_filter.mp hwN).2
    have hne : x ≠ w := G.ne_of_adj hxw
    let μ := addEdge μ₀ hne hfx (hfU w hwU)
    refine ⟨μ, addEdge_acceptable hacc hxw hfx (hfU w hwU), ?_, ?_, ?_⟩
    · intro z hzm
      have hzx : z ≠ x := fun h ↦ hzm (h ▸ hfx)
      have hzw : z ≠ w := fun h ↦ hzm (h ▸ hfU w hwU)
      exact addEdge_other μ₀ hne hfx (hfU w hwU) hzx hzw
    · intro u huU
      by_cases huw : u = w
      · left; subst huw; exact addEdge_right μ₀ hne hfx (hfU u huU)
      · right
        have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
        rw [addEdge_other μ₀ hne hfx (hfU w hwU) hux huw, hfU u huU]
    · intro u huU hxu
      rw [addEdge_left]
      exact hw_min u (Finset.mem_filter.mpr ⟨huU, hxu⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hN
    refine ⟨μ₀, hacc, fun _ _ ↦ rfl, fun u huU ↦ Or.inr (hfU u huU), ?_⟩
    intro u huU hxu
    have hmem : u ∈ N := Finset.mem_filter.mpr ⟨huU, hxu⟩
    rw [hN] at hmem
    exact False.elim (Finset.notMem_empty u hmem)

open Classical in
/-- Existence of a `1`-stable matching of the bipartite subgraph between `{a, b}` (`a ≠ b`) and `U`
(disjoint from `{a, b}`, all fixed by `μ₀`), extending `μ₀`. -/
private theorem extend_two_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ₀ : Matching α) (hacc : IsAcceptable G μ₀)
    {a b : α} (hab : a ≠ b) (U : Finset α) (haU : a ∉ U) (hbU : b ∉ U)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfU : ∀ u ∈ U, μ₀.val u = u) :
    ∃ μ₁ : Matching α,
      IsAcceptable G μ₁ ∧
      (∀ z, μ₀.val z ≠ z → μ₁.val z = μ₀.val z) ∧
      (∀ u ∈ U, μ₁.val u = u ∨ μ₁.val u = a ∨ μ₁.val u = b) ∧
      (∀ x ∈ ({a, b} : Finset α), ∀ u ∈ U, G.Adj x u →
        p.rank x (μ₁.val x) ≤ p.rank x u ∨ p.rank u (μ₁.val u) < p.rank u x) := by
  have match_order :
      ∀ (x y wx : α), x ≠ y → (x = a ∧ y = b ∨ x = b ∧ y = a) →
        wx ∈ U → G.Adj x wx →
        (∀ u ∈ U, G.Adj x u → p.rank x wx ≤ p.rank x u) →
        (G.Adj y wx → p.rank wx x < p.rank wx y) →
        ∃ μ₁ : Matching α,
          IsAcceptable G μ₁ ∧
          (∀ z, μ₀.val z ≠ z → μ₁.val z = μ₀.val z) ∧
          (∀ u ∈ U, μ₁.val u = u ∨ μ₁.val u = a ∨ μ₁.val u = b) ∧
          (∀ s ∈ ({a, b} : Finset α), ∀ u ∈ U, G.Adj s u →
            p.rank s (μ₁.val s) ≤ p.rank s u ∨ p.rank u (μ₁.val u) < p.rank u s) := by
    intro x y wx hxy hxy_eq hwxU hxwx hwx_best hwx_pref
    have hfx : μ₀.val x = x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hfy : μ₀.val y = y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxU : x ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyU : y ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hx_ne_wx : x ≠ wx := G.ne_of_adj hxwx
    let μx := addEdge μ₀ hx_ne_wx hfx (hfU wx hwxU)
    have hacc_x : IsAcceptable G μx := addEdge_acceptable hacc hxwx hfx (hfU wx hwxU)
    have hfy_x : μx.val y = y := by
      have hy_ne_wx : y ≠ wx := fun h ↦ hyU (h ▸ hwxU)
      rw [addEdge_other _ _ _ _ hxy.symm hy_ne_wx, hfy]
    have hfU_x : ∀ u ∈ U.erase wx, μx.val u = u := fun u hu ↦ by
      have huU : u ∈ U := Finset.mem_of_mem_erase hu
      have hu_ne_wx : u ≠ wx := Finset.ne_of_mem_erase hu
      have hu_ne_x : u ≠ x := fun h ↦ hxU (h ▸ huU)
      rw [addEdge_other _ _ _ _ hu_ne_x hu_ne_wx, hfU u huU]
    have hy_not_er : y ∉ U.erase wx := fun h ↦ hyU (Finset.mem_of_mem_erase h)
    obtain ⟨μ₁, hacc₁, hagree₁, hU₁, hy_best⟩ :=
      extend_one p μx hacc_x y (U.erase wx) hy_not_er hfy_x hfU_x
    have hμ₁x : μ₁.val x = wx := by
      have hxm : μx.val x ≠ x := by rw [addEdge_left]; exact hx_ne_wx.symm
      rw [hagree₁ x hxm, addEdge_left]
    have hμ₁wx : μ₁.val wx = x := by
      have hwxm : μx.val wx ≠ wx := by rw [addEdge_right]; exact hx_ne_wx
      rw [hagree₁ wx hwxm, addEdge_right]
    refine ⟨μ₁, hacc₁, ?_, ?_, ?_⟩
    · intro z hzm
      have hzx : z ≠ x := fun h ↦ hzm (h ▸ hfx)
      have hzwx : z ≠ wx := fun h ↦ hzm (h ▸ hfU wx hwxU)
      have hz_x : μx.val z = μ₀.val z := addEdge_other μ₀ hx_ne_wx hfx (hfU wx hwxU) hzx hzwx
      rw [hagree₁ z (by rw [hz_x]; exact hzm), hz_x]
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
    · intro s hs u huU hsu
      have hs_cases : s = x ∨ s = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs
        · exact hs.symm
      rcases hs_cases with rfl | rfl
      · left; rw [hμ₁x]; exact hwx_best u huU hsu
      · by_cases huwx : u = wx
        · right; subst huwx; rw [hμ₁wx]; exact hwx_pref hsu
        · left; exact hy_best u (Finset.mem_erase.mpr ⟨huwx, huU⟩) hsu
  let Na := U.filter (fun u ↦ G.Adj a u)
  let Nb := U.filter (fun u ↦ G.Adj b u)
  by_cases hNa : Na.Nonempty
  · obtain ⟨wa, hwaN, hwa_min⟩ := Finset.exists_min_image Na (p.rank a) hNa
    have hwaU : wa ∈ U := (Finset.mem_filter.mp hwaN).1
    have hawa : G.Adj a wa := (Finset.mem_filter.mp hwaN).2
    by_cases hNb : Nb.Nonempty
    · obtain ⟨wb, hwbN, hwb_min⟩ := Finset.exists_min_image Nb (p.rank b) hNb
      have hwbU : wb ∈ U := (Finset.mem_filter.mp hwbN).1
      have hbwb : G.Adj b wb := (Finset.mem_filter.mp hwbN).2
      by_cases hweq : wb = wa
      · rw [hweq] at hbwb hwb_min
        have hrne : p.rank wa a ≠ p.rank wa b := fun h ↦
          hab (p.rank_inj wa a b hawa.symm hbwb.symm h)
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · exact match_order a b wa hab (Or.inl ⟨rfl, rfl⟩) hwaU hawa
            (fun u huU hau ↦ hwa_min u (Finset.mem_filter.mpr ⟨huU, hau⟩)) (fun _ ↦ hlt)
        · exact match_order b a wa hab.symm (Or.inr ⟨rfl, rfl⟩) hwaU hbwb
            (fun u huU hbu ↦ hwb_min u (Finset.mem_filter.mpr ⟨huU, hbu⟩)) (fun _ ↦ hgt)
      · -- `wa ≠ wb`: match `a` to `wa` and `b` to `wb` directly.
        have hwa_ne_a : a ≠ wa := G.ne_of_adj hawa
        have hwb_ne_b : b ≠ wb := G.ne_of_adj hbwb
        let μa := addEdge μ₀ hwa_ne_a hfa (hfU wa hwaU)
        have hfb_a : μa.val b = b := by
          have hbwa : b ≠ wa := fun h ↦ hbU (h ▸ hwaU)
          rw [addEdge_other _ _ _ _ hab.symm hbwa, hfb]
        have hfwb_a : μa.val wb = wb := by
          have hwba : wb ≠ a := fun h ↦ haU (h ▸ hwbU)
          rw [addEdge_other _ _ _ _ hwba hweq, hfU wb hwbU]
        let μ₁ := addEdge μa hwb_ne_b hfb_a hfwb_a
        have hacc₁ : IsAcceptable G μ₁ :=
          addEdge_acceptable (addEdge_acceptable hacc hawa hfa (hfU wa hwaU)) hbwb hfb_a hfwb_a
        have hμ₁a : μ₁.val a = wa := by
          have hawb : a ≠ wb := fun h ↦ haU (h ▸ hwbU)
          rw [addEdge_other _ _ _ _ hab hawb, addEdge_left]
        have hμ₁b : μ₁.val b = wb := addEdge_left _ _ _ _
        refine ⟨μ₁, hacc₁, ?_, ?_, ?_⟩
        · intro z hzm
          have hza : z ≠ a := fun h ↦ hzm (h ▸ hfa)
          have hzb : z ≠ b := fun h ↦ hzm (h ▸ hfb)
          have hzwa : z ≠ wa := fun h ↦ hzm (h ▸ hfU wa hwaU)
          have hzwb : z ≠ wb := fun h ↦ hzm (h ▸ hfU wb hwbU)
          rw [addEdge_other _ _ _ _ hzb hzwb, addEdge_other _ _ _ _ hza hzwa]
        · intro u huU
          by_cases huwb : u = wb
          · subst huwb; right; right; exact addEdge_right _ _ _ _
          by_cases huwa : u = wa
          · rw [huwa]; right; left
            have hwab : wa ≠ b := fun h ↦ hbU (h ▸ hwaU)
            rw [addEdge_other _ _ _ _ hwab (by rw [← huwa]; exact huwb), addEdge_right]
          · left
            have hua : u ≠ a := fun h ↦ haU (h ▸ huU)
            have hub : u ≠ b := fun h ↦ hbU (h ▸ huU)
            rw [addEdge_other _ _ _ _ hub huwb, addEdge_other _ _ _ _ hua huwa, hfU u huU]
        · intro s hs u huU hsu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · left; rw [hμ₁a]; exact hwa_min u (Finset.mem_filter.mpr ⟨huU, hsu⟩)
          · left; rw [hμ₁b]; exact hwb_min u (Finset.mem_filter.mpr ⟨huU, hsu⟩)
    · -- `Nb` is empty: match only `a` via `extend_one`.
      rw [Finset.not_nonempty_iff_eq_empty] at hNb
      obtain ⟨μ₁, hacc₁, hagree₁, hU₁, ha_best⟩ := extend_one p μ₀ hacc a U haU hfa hfU
      refine ⟨μ₁, hacc₁, hagree₁, fun u huU ↦ ?_, ?_⟩
      · rcases hU₁ u huU with hua | huf
        · exact Or.inr (Or.inl hua)
        · exact Or.inl huf
      · intro s hs u huU hsu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · left; exact ha_best u huU hsu
        · have hmem : u ∈ Nb := Finset.mem_filter.mpr ⟨huU, hsu⟩
          rw [hNb] at hmem; exact False.elim (Finset.notMem_empty u hmem)
  · -- `Na` is empty: match only `b` via `extend_one`.
    rw [Finset.not_nonempty_iff_eq_empty] at hNa
    obtain ⟨μ₁, hacc₁, hagree₁, hU₁, hb_best⟩ := extend_one p μ₀ hacc b U hbU hfb hfU
    refine ⟨μ₁, hacc₁, hagree₁, fun u huU ↦ ?_, ?_⟩
    · rcases hU₁ u huU with hub | huf
      · exact Or.inr (Or.inr hub)
      · exact Or.inl huf
    · intro s hs u huU hsu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · have hmem : u ∈ Na := Finset.mem_filter.mpr ⟨huU, hsu⟩
        rw [hNa] at hmem; exact False.elim (Finset.notMem_empty u hmem)
      · left; exact hb_best u huU hsu

/-- **At most two high-degree vertices imply `GraphBound G k`.** If `k ≥ 1` and there is a set
`S` of at most `2` vertices such that every vertex outside `S` has degree at most `2 * k - 1`,
then every strict preference profile on `G` admits a `k`-stable matching. -/
theorem graphBound_of_two_high_degree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (S : Finset α) (hS_card : S.card ≤ 2)
    (hdeg : ∀ v, v ∉ S → G.degree v ≤ 2 * k - 1) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ₀, hμ₀_acc, hμ₀_fix, hμ₀_rank, hμ₀_max⟩ := exists_max_good_outside p k S
  let U : Finset α := Finset.univ.filter (fun u ↦ u ∉ S ∧ μ₀.val u = u)
  have hfU : ∀ u ∈ U, μ₀.val u = u := fun u hu ↦ (Finset.mem_filter.mp hu).2.2
  have hmemU : ∀ u, u ∉ S → μ₀.val u = u → u ∈ U := fun u huS hfu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS, hfu⟩
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · -- Case `S = ∅`
    have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨μ₀, hμ₀_acc, fun i j hb ↦ ?_⟩
    exact not_blocking_outside_S p hk S hdeg hμ₀_rank hμ₀_max hμ₀_acc (fun _ _ ↦ rfl)
      i j (Or.inr (Or.inr ⟨by simp [hSe], by simp [hSe]⟩)) hb
  · -- Case `S = {a}`
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have haU : a ∉ U := fun h ↦ (Finset.mem_filter.mp h).2.1 (Finset.mem_singleton_self a)
    obtain ⟨μ, hacc, hagree, _, ha_best⟩ :=
      extend_one p μ₀ hμ₀_acc a U haU (hμ₀_fix a (Finset.mem_singleton_self a)) hfU
    refine ⟨μ, hacc, fun i j hb ↦ ?_⟩
    by_cases him : μ₀.val i ≠ i
    · exact not_blocking_outside_S p hk {a} hdeg hμ₀_rank hμ₀_max hacc hagree i j (Or.inl him) hb
    by_cases hjm : μ₀.val j ≠ j
    · exact not_blocking_outside_S p hk {a} hdeg hμ₀_rank hμ₀_max hacc hagree i j (Or.inr (Or.inl hjm)) hb
    push_neg at him hjm
    by_cases hia : i = a
    · subst hia
      have hja : j ≠ i := (G.ne_of_adj hb.1).symm
      have hjU : j ∈ U := hmemU j (by simp [hja]) hjm
      have hle := ha_best j hjU hb.1
      have := hb.2.2.1
      omega
    by_cases hja : j = a
    · subst hja
      have hiU : i ∈ U := hmemU i (by simp [hia]) him
      have hle := ha_best i hiU hb.1.symm
      have := hb.2.2.2
      omega
    exact not_blocking_outside_S p hk {a} hdeg hμ₀_rank hμ₀_max hacc hagree i j
      (Or.inr (Or.inr ⟨by simp [hia], by simp [hja]⟩)) hb
  · -- Case `S = {a, b}` (`a ≠ b`)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have haS : a ∈ ({a, b} : Finset α) := by simp
    have hbS : b ∈ ({a, b} : Finset α) := by simp
    have haU : a ∉ U := fun h ↦ (Finset.mem_filter.mp h).2.1 haS
    have hbU : b ∉ U := fun h ↦ (Finset.mem_filter.mp h).2.1 hbS
    have hfa : μ₀.val a = a := hμ₀_fix a haS
    have hfb : μ₀.val b = b := hμ₀_fix b hbS
    obtain ⟨μ₁, hacc₁, hagree₁, hU₁, hstab₁⟩ :=
      extend_two_bipartite p μ₀ hμ₀_acc hab U haU hbU hfa hfb hfU
    -- Helper: check `IsKStable` for any `μ` extending `μ₀` once edges meeting `{a, b}` are ruled out.
    have check_kstable : ∀ (μ : Matching α), IsAcceptable G μ →
        (∀ z, μ₀.val z ≠ z → μ.val z = μ₀.val z) →
        (¬IsKBlockingPair G p.rank k μ a b) →
        (¬IsKBlockingPair G p.rank k μ b a) →
        (∀ s ∈ ({a, b} : Finset α), ∀ u ∈ U, ¬IsKBlockingPair G p.rank k μ s u) →
        IsKStable G p.rank k μ := by
      intro μ hacc hagree hnab hnba hsu
      refine ⟨hacc, fun i j hb ↦ ?_⟩
      by_cases him : μ₀.val i ≠ i
      · exact not_blocking_outside_S p hk {a, b} hdeg hμ₀_rank hμ₀_max hacc hagree i j (Or.inl him) hb
      by_cases hjm : μ₀.val j ≠ j
      · exact not_blocking_outside_S p hk {a, b} hdeg hμ₀_rank hμ₀_max hacc hagree i j (Or.inr (Or.inl hjm)) hb
      push_neg at him hjm
      by_cases hiS : i ∈ ({a, b} : Finset α)
      · by_cases hjS : j ∈ ({a, b} : Finset α)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hiS hjS
          rcases hiS with rfl | rfl <;> rcases hjS with rfl | rfl
          · exact G.loopless _ hb.1
          · exact hnab hb
          · exact hnba hb
          · exact G.loopless _ hb.1
        · exact hsu i hiS j (hmemU j hjS hjm) hb
      · by_cases hjS : j ∈ ({a, b} : Finset α)
        · exact hsu j hjS i (hmemU i hiS him)
            ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ.2 j; rw [h] at this; exact this),
              hb.2.2.2, hb.2.2.1⟩
        · exact not_blocking_outside_S p hk {a, b} hdeg hμ₀_rank hμ₀_max hacc hagree i j
            (Or.inr (Or.inr ⟨hiS, hjS⟩)) hb
    -- First check whether `{a, b}` `k`-blocks `μ₁`.
    by_cases hblk_ab : IsKBlockingPair G p.rank k μ₁ a b
    · -- `{a, b}` `k`-blocks `μ₁`: try `ν = μ₀ ∪ {{a, b}}`.
      have hadj_ab : G.Adj a b := hblk_ab.1
      have hgain_a : p.rank a b + k ≤ p.rank a (μ₁.val a) := hblk_ab.2.2.1
      have hgain_b : p.rank b a + k ≤ p.rank b (μ₁.val b) := hblk_ab.2.2.2
      let ν := addEdge μ₀ hab hfa hfb
      have hacc_ν : IsAcceptable G ν := addEdge_acceptable hμ₀_acc hadj_ab hfa hfb
      have hagree_ν : ∀ z, μ₀.val z ≠ z → ν.val z = μ₀.val z := fun z hzm ↦
        addEdge_other μ₀ hab hfa hfb (fun h ↦ hzm (h ▸ hfa)) (fun h ↦ hzm (h ▸ hfb))
      have hν_ab : ¬IsKBlockingPair G p.rank k ν a b := fun hb ↦
        hb.2.1 (addEdge_left μ₀ hab hfa hfb)
      have hν_ba : ¬IsKBlockingPair G p.rank k ν b a := fun hb ↦
        hb.2.1 (addEdge_right μ₀ hab hfa hfb)
      by_cases hν_blk : ∃ s ∈ ({a, b} : Finset α), ∃ w ∈ U, IsKBlockingPair G p.rank k ν s w
      · -- Some `{x, w}` (`x ∈ {a, b}`, `w ∈ U`) `k`-blocks `ν`.
        rcases hν_blk with ⟨x, hxS, w, hwU, hbxw⟩
        -- Let `y` be the other vertex of `{a, b}`.
        obtain ⟨y, hxy, hxy_eq, hνx, hgain_x⟩ :
            ∃ y, x ≠ y ∧ (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ ν.val x = y ∧
              p.rank x y + k ≤ p.rank x (μ₁.val x) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · exact ⟨b, hab, Or.inl ⟨rfl, rfl⟩, addEdge_left μ₀ hab hfa hfb, hgain_a⟩
          · exact ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩, addEdge_right μ₀ hab hfa hfb, hgain_b⟩
        have hxU : x ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hyU : y ∉ U := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hfx : μ₀.val x = x := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hfy : μ₀.val y = y := by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hxw : G.Adj x w := hbxw.1
        have hνw : ν.val w = w := by
          have hwa : w ≠ a := fun h ↦ haU (h ▸ hwU)
          have hwb : w ≠ b := fun h ↦ hbU (h ▸ hwU)
          rw [addEdge_other μ₀ hab hfa hfb hwa hwb, hfU w hwU]
        have hwx_le : p.rank w x ≤ k := by
          have hw_gain := hbxw.2.2.2
          rw [hνw, p.rank_self w] at hw_gain
          have hdw := hdeg w (Finset.mem_filter.mp hwU).2.1
          omega
        have hxw_lt_y : p.rank x w < p.rank x y := by
          have hx_gain := hbxw.2.2.1
          rw [hνx] at hx_gain
          omega
        have hxw_lt_μ₁ : p.rank x w < p.rank x (μ₁.val x) := by omega
        -- By `1`-stability of `μ₁` on `G[{a, b}, U]`, we must have `μ₁.val w = y`!
        have hμ₁w_eq_y : μ₁.val w = y := by
          have hst := hstab₁ x hxS w hwU hxw
          have hlt_w : p.rank w (μ₁.val w) < p.rank w x := by
            rcases hst with h | h
            · omega
            · exact h
          rcases hU₁ w hwU with hw_fix | hwa | hwb
          · rw [hw_fix] at hlt_w
            have := p.rank_lt_self hxw.symm
            omega
          · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hμ₁x : μ₁.val x = w := by have := μ₁.2 w; rw [hwa] at this; exact this
              rw [hμ₁x] at hxw_lt_μ₁; omega
            · exact hwa
          · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hwb
            · have hμ₁x : μ₁.val x = w := by have := μ₁.2 w; rw [hwb] at this; exact this
              rw [hμ₁x] at hxw_lt_μ₁; omega
        -- Build `σ`: add `{x, w}` to `μ₀`, then match `y` to its best neighbour in `U.erase w`.
        have hx_ne_w : x ≠ w := G.ne_of_adj hxw
        let μx := addEdge μ₀ hx_ne_w hfx (hfU w hwU)
        have hacc_x : IsAcceptable G μx := addEdge_acceptable hμ₀_acc hxw hfx (hfU w hwU)
        have hfy_x : μx.val y = y := by
          have hy_ne_w : y ≠ w := fun h ↦ hyU (h ▸ hwU)
          rw [addEdge_other _ _ _ _ hxy.symm hy_ne_w, hfy]
        have hfU_x : ∀ u ∈ U.erase w, μx.val u = u := fun u hu ↦ by
          have huU : u ∈ U := Finset.mem_of_mem_erase hu
          have hu_ne_w : u ≠ w := Finset.ne_of_mem_erase hu
          have hu_ne_x : u ≠ x := fun h ↦ hxU (h ▸ huU)
          rw [addEdge_other _ _ _ _ hu_ne_x hu_ne_w, hfU u huU]
        have hy_not_er : y ∉ U.erase w := fun h ↦ hyU (Finset.mem_of_mem_erase h)
        obtain ⟨σ, hacc_σ, hagree_σ, _, hy_best⟩ :=
          extend_one p μx hacc_x y (U.erase w) hy_not_er hfy_x hfU_x
        have hσx : σ.val x = w := by
          have hxm : μx.val x ≠ x := by rw [addEdge_left]; exact hx_ne_w.symm
          rw [hagree_σ x hxm, addEdge_left]
        have hσw : σ.val w = x := by
          have hwm : μx.val w ≠ w := by rw [addEdge_right]; exact hx_ne_w
          rw [hagree_σ w hwm, addEdge_right]
        have hagree_σ₀ : ∀ z, μ₀.val z ≠ z → σ.val z = μ₀.val z := fun z hzm ↦ by
          have hzx : z ≠ x := fun h ↦ hzm (h ▸ hfx)
          have hzw : z ≠ w := fun h ↦ hzm (h ▸ hfU w hwU)
          have hzx_eq : μx.val z = μ₀.val z := addEdge_other μ₀ hx_ne_w hfx (hfU w hwU) hzx hzw
          rw [hagree_σ z (by rw [hzx_eq]; exact hzm), hzx_eq]
        have hσ_xy : ¬IsKBlockingPair G p.rank k σ x y := fun hb ↦ by
          have := hb.2.2.1; rw [hσx] at this; omega
        have hσ_yx : ¬IsKBlockingPair G p.rank k σ y x := fun hb ↦ by
          have := hb.2.2.2; rw [hσx] at this; omega
        refine ⟨σ, check_kstable σ hacc_σ hagree_σ₀ ?_ ?_ ?_⟩
        · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hσ_xy
          · exact hσ_yx
        · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hσ_yx
          · exact hσ_xy
        · intro s hs u huU hb
          have hs_cases : s = x ∨ s = y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs
            · exact hs.symm
          rcases hs_cases with hsx | hsy
          · rw [hsx] at hb
            by_cases huw : u = w
            · subst huw; exact hb.2.1 hσx
            · -- `{x, u}` (`u ∈ U \ {w}`): show `p.rank x w ≤ p.rank x u`!
              have hle : p.rank x w ≤ p.rank x u := by
                by_contra hlt
                push_neg at hlt
                have hxu_lt_μ₁ : p.rank x u < p.rank x (μ₁.val x) := by omega
                have hst := hstab₁ x hxS u huU hb.1
                have hlt_u : p.rank u (μ₁.val u) < p.rank u x := by
                  rcases hst with h | h
                  · omega
                  · exact h
                rcases hU₁ u huU with hu_fix | hua | hub
                · rw [hu_fix] at hlt_u
                  have := p.rank_lt_self hb.1.symm
                  omega
                · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hμ₁x : μ₁.val x = u := by have := μ₁.2 u; rw [hua] at this; exact this
                    rw [hμ₁x] at hxu_lt_μ₁; omega
                  · have hμ₁y : μ₁.val y = u := by have := μ₁.2 u; rw [hua] at this; exact this
                    have hμ₁y' : μ₁.val y = w := by have := μ₁.2 w; rw [hμ₁w_eq_y] at this; exact this
                    exact huw (hμ₁y.symm.trans hμ₁y')
                · rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hμ₁y : μ₁.val y = u := by have := μ₁.2 u; rw [hub] at this; exact this
                    have hμ₁y' : μ₁.val y = w := by have := μ₁.2 w; rw [hμ₁w_eq_y] at this; exact this
                    exact huw (hμ₁y.symm.trans hμ₁y')
                  · have hμ₁x : μ₁.val x = u := by have := μ₁.2 u; rw [hub] at this; exact this
                    rw [hμ₁x] at hxu_lt_μ₁; omega
              have := hb.2.2.1; rw [hσx] at this; omega
          · rw [hsy] at hb
            by_cases huw : u = w
            · rw [huw] at hb
              have h1 := p.rank_pos w y hb.1.symm
              have h2 := hb.2.2.2
              rw [hσw] at h2
              omega
            · have hle := hy_best u (Finset.mem_erase.mpr ⟨huw, huU⟩) hb.1
              have := hb.2.2.1
              omega
      · -- `ν` has no `k`-blocking edge between `{a, b}` and `U`: `ν` is `k`-stable!
        push_neg at hν_blk
        exact ⟨ν, check_kstable ν hacc_ν hagree_ν hν_ab hν_ba hν_blk⟩
    · -- `{a, b}` does not `k`-block `μ₁`: `μ₁` is `k`-stable!
      have hblk_ba : ¬IsKBlockingPair G p.rank k μ₁ b a := fun hb ↦
        hblk_ab ⟨hb.1.symm, fun h ↦ hb.2.1 (by have := μ₁.2 a; rw [h] at this; exact this),
          hb.2.2.2, hb.2.2.1⟩
      refine ⟨μ₁, check_kstable μ₁ hacc₁ hagree₁ hblk_ab hblk_ba ?_⟩
      intro s hs u huU hb
      rcases hstab₁ s hs u huU hb.1 with h1 | h2
      · have := hb.2.2.1; omega
      · have := hb.2.2.2; omega

/-- If at most `2` vertices of `G` have degree at least `2 * k` (`k ≥ 1`), then
`graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_two_high_degree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (S : Finset α) (hS_card : S.card ≤ 2)
    (hdeg : ∀ v, v ∉ S → G.degree v ≤ 2 * k - 1) :
    graphThreshold G ≤ k :=
  graphThreshold_le (by omega) (graphBound_of_two_high_degree hk S hS_card hdeg)

end TwoHighDeg

end Roommates

