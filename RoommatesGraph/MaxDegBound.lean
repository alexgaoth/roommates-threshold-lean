import RoommatesGraph.Defs
import RoommatesGraph.Bipartite
import Mathlib.Data.Finset.Card

/-!
# Maximal mutual-top-`k` matchings, factor-critical reduction, and the cocktail party bound

For any finite simple graph `G` with maximum degree at most `2 * k` (`k ≥ 1`) and any strict
preference profile `p` on `G`, take a matching `μ₀` that is maximal in the mutual-top-`k` graph
`M_k(p)` (every matched agent has partner rank `≤ k`, and no edge between unmatched agents is
mutually in top `k`). Let `U = {x | μ₀ x = x}` be the unmatched set.

Main results proved here:
* `exists_max_good_matching`: such a maximal mutual-top-`k` matching `μ₀` always exists.
* `isKStable_union_of_covers_highDeg`: if `G[U]` admits a matching `ν` such that every
  `ν`-unmatched vertex of `U` of degree `2 * k` is isolated in `G[U]`, then `μ₀ ∪ ν` is `k`-stable.
* `no_isKStable_imp_exists_uncovered_max_good`: formal soundness theorem for the maximal-`M_k` +
  factor-critical cube-and-conquer split (every counterexample profile admits a maximal mutual-top-`k`
  matching `μ₀` with `|U| ≥ 3` and no such covering matching `ν` in `G[U]`).
* `no_isKStable_card_unmatched_eq_three`: when `|U| = 3`, `U` must be a triangle of degree-`2 * k`
  vertices forming a cyclic 3-party (`rank = 1` forward, `rank = k + 1` backward), and no edge
  between `U` and `V \ U` lies in `M_k(p)`.
* `graphBound_of_even_minDegree_sub_two` and `graphThreshold_cocktailParty_le`: every even-order
  graph with `|V| - 2 ≤ deg v ≤ 2 * k` satisfies `GraphBound G k` (`K(G) ≤ k`). In particular,
  the cocktail party graph `K_{2k+2} - M` (the unique `2 * k`-regular graph on `2 * k + 2`
  vertices) satisfies `graphThreshold (cocktailParty (k + 1)) ≤ k` for all `k ≥ 1`.
-/

namespace Roommates

section MaxDegBound

variable {α : Type*} [Fintype α]

/-- A matching `μ` is a maximal mutual-top-`k` matching for `(G, p)` when `μ` is acceptable,
every matched agent has rank at most `k`, and no edge between two unmatched agents is mutually
ranked at most `k`. -/
def IsMaxGoodMatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧
  (∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k) ∧
  (∀ u v, μ.val u = u → μ.val v = v → G.Adj u v → ¬(p.rank u v ≤ k ∧ p.rank v u ≤ k))

open Classical in
/-- Every strict profile on a finite graph admits a maximal mutual-top-`k` matching. -/
theorem exists_max_good_matching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) :
    ∃ μ₀ : Matching α, IsMaxGoodMatching G p k μ₀ := by
  let Good : Matching α → Prop := fun μ ↦
    IsAcceptable G μ ∧ ∀ x, μ.val x ≠ x → p.rank x (μ.val x) ≤ k
  let f : Matching α → ℕ := fun μ ↦ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image _ f hne
  have hgood : Good μ₀ := (Finset.mem_filter.1 hμ₀).2
  refine ⟨μ₀, hgood.1, hgood.2, ?_⟩
  intro u v hfu hfv hadj ⟨hruv, hrvu⟩
  have huv : u ≠ v := G.ne_of_adj hadj
  have hinv : ∀ x, μ₀.val (μ₀.val x) = x := μ₀.2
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
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxu : x = u
      · right; rw [hxu, hνu]; exact hadj
      by_cases hxv : x = v
      · right; rw [hxv, hνv]; exact hadj.symm
      rw [hνx x hxu hxv]; exact hgood.1 x
    · show p.rank x (ν x) ≤ k
      have hx' : ν x ≠ x := hx
      by_cases hxu : x = u
      · rw [hxu, hνu]; exact hruv
      by_cases hxv : x = v
      · rw [hxv, hνv]; exact hrvu
      rw [hνx x hxu hxv] at hx' ⊢; exact hgood.2 x hx'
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

/-- Disjoint-support union of two matchings `μ₀` and `ν`, where `ν` only moves fixed points of `μ₀`. -/
def unionDisjoint (μ₀ ν : Matching α) (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x) :
    Matching α :=
  ⟨μ₀.val * ν.val, by
    intro x
    show μ₀.val (ν.val (μ₀.val (ν.val x))) = x
    by_cases hν : ν.val x = x
    · rw [hν]
      have hνμ : ν.val (μ₀.val x) = μ₀.val x := by
        by_contra hne
        have h1 := hdisj (μ₀.val x) hne
        rw [μ₀.2 x] at h1
        rw [h1] at hν
        exact hne hν
      rw [hνμ, μ₀.2 x]
    · have hμν : μ₀.val (ν.val x) = ν.val x := by
        apply hdisj (ν.val x)
        rw [ν.2 x]
        exact fun h ↦ hν h.symm
      rw [hμν, ν.2 x, hdisj x hν]⟩

omit [Fintype α] in
theorem unionDisjoint_apply_of_moved {μ₀ ν : Matching α}
    (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x) {x : α} (hx : μ₀.val x ≠ x) :
    (unionDisjoint μ₀ ν hdisj).val x = μ₀.val x := by
  show μ₀.val (ν.val x) = μ₀.val x
  have hν : ν.val x = x := by
    by_contra hne
    exact hx (hdisj x hne)
  rw [hν]

omit [Fintype α] in
theorem unionDisjoint_apply_of_fixed {μ₀ ν : Matching α}
    (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x) {x : α} (hx : μ₀.val x = x) :
    (unionDisjoint μ₀ ν hdisj).val x = ν.val x := by
  show μ₀.val (ν.val x) = ν.val x
  by_cases hν : ν.val x = x
  · rw [hν, hx]
  · apply hdisj (ν.val x)
    rw [ν.2 x]
    exact fun h ↦ hν h.symm

omit [Fintype α] in
theorem isAcceptable_unionDisjoint {G : SimpleGraph α} {μ₀ ν : Matching α}
    (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x)
    (hμ₀ : IsAcceptable G μ₀) (hν : IsAcceptable G ν) :
    IsAcceptable G (unionDisjoint μ₀ ν hdisj) := by
  intro x
  by_cases hx : μ₀.val x = x
  · rw [unionDisjoint_apply_of_fixed hdisj hx]; exact hν x
  · rw [unionDisjoint_apply_of_moved hdisj hx]; exact hμ₀ x

/-- **Factor-critical extension lemma.** If `Δ(G) ≤ 2 * k`, `μ₀` is a maximal mutual-top-`k`
matching, and `ν` is an acceptable matching supported on the unmatched set `U = {x | μ₀ x = x}`
such that every `ν`-unmatched vertex of `U` of degree `2 * k` has no neighbour in `U`, then
`μ₀ ∪ ν` is `k`-stable. -/
theorem isKStable_union_of_covers_highDeg {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₀ ν : Matching α}
    (hmax : IsMaxGoodMatching G p k μ₀)
    (hν_acc : IsAcceptable G ν)
    (hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x)
    (hcov : ∀ u, μ₀.val u = u → ν.val u = u → G.degree u = 2 * k →
      ∀ v, μ₀.val v = v → ¬G.Adj u v) :
    IsKStable G p.rank k (unionDisjoint μ₀ ν hdisj) := by
  refine ⟨isAcceptable_unionDisjoint hdisj hmax.1 hν_acc, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, -, hi_gain, hj_gain⟩ := hb
  have hfi : μ₀.val i = i := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hi_gain
    have h1 := hmax.2.1 i h
    have h2 := p.rank_pos i j hadj
    omega
  have hfj : μ₀.val j = j := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hj_gain
    have h1 := hmax.2.1 j h
    have h2 := p.rank_pos j i hadj.symm
    omega
  have hri : p.rank i ((unionDisjoint μ₀ ν hdisj).val i) ≤ 2 * k := by
    rw [unionDisjoint_apply_of_fixed hdisj hfi]
    by_cases hνi : ν.val i = i
    · rw [hνi, p.rank_self]
      have hne2k : G.degree i ≠ 2 * k := fun h2k ↦ hcov i hfi hνi h2k j hfj hadj
      have hdi := hdeg i
      omega
    · have hνadj : G.Adj i (ν.val i) := (hν_acc i).resolve_left hνi
      exact (p.rank_le i (ν.val i) hνadj).trans (hdeg i)
  have hrj : p.rank j ((unionDisjoint μ₀ ν hdisj).val j) ≤ 2 * k := by
    rw [unionDisjoint_apply_of_fixed hdisj hfj]
    by_cases hνj : ν.val j = j
    · rw [hνj, p.rank_self]
      have hne2k : G.degree j ≠ 2 * k := fun h2k ↦ hcov j hfj hνj h2k i hfi hadj.symm
      have hdj := hdeg j
      omega
    · have hνadj : G.Adj j (ν.val j) := (hν_acc j).resolve_left hνj
      exact (p.rank_le j (ν.val j) hνadj).trans (hdeg j)
  exact hmax.2.2 i j hfi hfj hadj ⟨by omega, by omega⟩

/-- Helper: a single-edge matching `swap a b`. -/
private def edgeMatching [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private theorem isAcceptable_edgeMatching [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) :
    IsAcceptable G (edgeMatching a b) := by
  intro x
  show Equiv.swap a b x = x ∨ G.Adj x (Equiv.swap a b x)
  by_cases hxa : x = a
  · right; rw [hxa, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · right; rw [hxb, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

open Classical in
/-- **Formal soundness of the maximal-`M_k` + factor-critical cube-and-conquer split.**
If `G` has maximum degree at most `2 * k` and a strict profile `p` has no `k`-stable matching,
then there exists a maximal mutual-top-`k` matching `μ₀` whose unmatched set `U = {x | μ₀ x = x}`
has cardinality at least `3` and admits no acceptable matching `ν` supported on `U` that covers
every non-isolated degree-`2 * k` vertex of `G[U]`. -/
theorem no_isKStable_imp_exists_uncovered_max_good {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ) :
    ∃ μ₀ : Matching α,
      IsMaxGoodMatching G p k μ₀ ∧
      3 ≤ (Finset.univ.filter fun x ↦ μ₀.val x = x).card ∧
      (∀ ν : Matching α, IsAcceptable G ν → (∀ x, ν.val x ≠ x → μ₀.val x = x) →
        ∃ u, μ₀.val u = u ∧ ν.val u = u ∧ G.degree u = 2 * k ∧
          ∃ v, μ₀.val v = v ∧ G.Adj u v) := by
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  have huncov : ∀ ν : Matching α, IsAcceptable G ν → (∀ x, ν.val x ≠ x → μ₀.val x = x) →
      ∃ u, μ₀.val u = u ∧ ν.val u = u ∧ G.degree u = 2 * k ∧
        ∃ v, μ₀.val v = v ∧ G.Adj u v := by
    intro ν hν_acc hdisj
    by_contra hall
    push_neg at hall
    exact hno _ (isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hdisj hall)
  refine ⟨μ₀, hmax, ?_, huncov⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, hfa, -, -, b, hfb, hab⟩ :=
    huncov (emptyMatching α) (isAcceptable_emptyMatching G) (fun _ h ↦ absurd rfl h)
  have hne : a ≠ b := G.ne_of_adj hab
  have hdisj : ∀ x, (edgeMatching a b).val x ≠ x → μ₀.val x = x := by
    intro x hx
    show μ₀.val x = x
    by_cases hxa : x = a
    · rw [hxa]; exact hfa
    by_cases hxb : x = b
    · rw [hxb]; exact hfb
    · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hxa hxb)
  obtain ⟨c, hfc, hce, -, -, -, -⟩ := huncov (edgeMatching a b) (isAcceptable_edgeMatching hab) hdisj
  have hca : c ≠ a := fun h ↦ by
    have : (edgeMatching a b).val a = b := Equiv.swap_apply_left a b
    rw [h] at hce; exact hne (hce.symm.trans this)
  have hcb : c ≠ b := fun h ↦ by
    have : (edgeMatching a b).val b = a := Equiv.swap_apply_right a b
    rw [h] at hce; exact hne (this.symm.trans hce)
  have hsub : ({a, b, c} : Finset α) ⊆ Finset.univ.filter (fun x ↦ μ₀.val x = x) := by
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
  have hle := Finset.card_le_card hsub
  omega

open Classical in
/-- Helper for the `|U| = 3` case: matching `y` with `z` leaves `x` single and must be blocked by
an edge from `x` to `{y, z}`, giving an asymmetric arc `x → w` with `rank x w = k + 1`,
`rank w x ≤ k`, and `rank w (other) ≥ rank w x + k`. -/
private theorem three_unmatched_step {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hfx : μ₀.val x = x) (hfy : μ₀.val y = y) (hfz : μ₀.val z = z)
    (hU : ∀ w, μ₀.val w = w → w = x ∨ w = y ∨ w = z)
    (hyz_adj : G.Adj y z) :
    G.degree x = 2 * k ∧
    ((G.Adj x y ∧ p.rank x y = k + 1 ∧ p.rank y x ≤ k ∧ p.rank y x + k ≤ p.rank y z) ∨
     (G.Adj x z ∧ p.rank x z = k + 1 ∧ p.rank z x ≤ k ∧ p.rank z x + k ≤ p.rank z y)) := by
  have hdisj : ∀ w, (edgeMatching y z).val w ≠ w → μ₀.val w = w := by
    intro w hw
    by_cases hwy : w = y
    · rw [hwy]; exact hfy
    by_cases hwz : w = z
    · rw [hwz]; exact hfz
    · exfalso; exact hw (Equiv.swap_apply_of_ne_of_ne hwy hwz)
  let μ := unionDisjoint μ₀ (edgeMatching y z) hdisj
  have hacc : IsAcceptable G μ := isAcceptable_unionDisjoint hdisj hmax.1 (isAcceptable_edgeMatching hyz_adj)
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
    rcases hU u hfu with rfl | rfl | rfl <;> rcases hU v hfv with rfl | rfl | rfl
    · exact absurd rfl huv
    · left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · exact absurd rfl huv
    · exfalso; exact hne_m hμy
    · right; right; right; exact ⟨rfl, rfl⟩
    · exfalso; exact hne_m hμz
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
    have h := h_xy hadj hu_gain hv_gain
    exact ⟨h.1, Or.inl h.2⟩
  · rw [hμy] at hu_gain; rw [hμx] at hv_gain
    have h := h_xy hadj.symm hv_gain hu_gain
    exact ⟨h.1, Or.inl h.2⟩
  · rw [hμx] at hu_gain; rw [hμz] at hv_gain
    have h := h_xz hadj hu_gain hv_gain
    exact ⟨h.1, Or.inr h.2⟩
  · rw [hμz] at hu_gain; rw [hμx] at hv_gain
    have h := h_xz hadj.symm hv_gain hu_gain
    exact ⟨h.1, Or.inr h.2⟩

open Classical in
/-- Helper: in a cyclic 3-party `{a, b, c}` (`rank a b = 1, rank b c = 1, rank c a = 1`,
`rank a c = k + 1, rank b a = k + 1, rank c b = k + 1`), no edge between `a` and a matched vertex
`y` of `μ₀` can be mutually in top `k`. -/
private theorem no_cross_mk_of_cyclic3 {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c)
    (hbc_adj : G.Adj b c) (hca_adj : G.Adj c a)
    (hrc_a : p.rank c a = 1) (hrb_c : p.rank b c = 1) (hrc_b : p.rank c b = k + 1)
    {y : α} (hym : μ₀.val y ≠ y) (hay : G.Adj a y)
    (hray : p.rank a y ≤ k) (hrya : p.rank y a ≤ k) : False := by
  let x := μ₀.val y
  have hxy : x ≠ y := hym
  have hxm : μ₀.val x ≠ x := by
    intro h; rw [μ₀.2 y] at h; exact hym h.symm
  have hxa : x ≠ a := fun h ↦ hxm (by rw [h, hfa])
  have hxb : x ≠ b := fun h ↦ hxm (by rw [h, hfb])
  have hxc : x ≠ c := fun h ↦ hxm (by rw [h, hfc])
  have hya : y ≠ a := fun h ↦ hym (by rw [h, hfa])
  have hyb : y ≠ b := fun h ↦ hym (by rw [h, hfb])
  have hyc : y ≠ c := fun h ↦ hym (by rw [h, hfc])
  let f : α → α := fun w ↦
    if w = x then x
    else if w = y then a
    else if w = a then y
    else if w = b then c
    else if w = c then b
    else μ₀.val w
  have hf_other : ∀ w, w ≠ x → w ≠ y → w ≠ a → w ≠ b → w ≠ c →
      μ₀.val w ≠ x ∧ μ₀.val w ≠ y ∧ μ₀.val w ≠ a ∧ μ₀.val w ≠ b ∧ μ₀.val w ≠ c := by
    intro w hwx hwy hwa hwb hwc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply hwy; have := μ₀.2 w; rw [h] at this; exact this.symm.trans (μ₀.2 y)
    · intro h; apply hwx; have := μ₀.2 w; rw [h] at this; exact this.symm
    · intro h; apply hwa; have := μ₀.2 w; rw [h, hfa] at this; exact this.symm
    · intro h; apply hwb; have := μ₀.2 w; rw [h, hfb] at this; exact this.symm
    · intro h; apply hwc; have := μ₀.2 w; rw [h, hfc] at this; exact this.symm
  have hfinv : Function.Involutive f := by
    intro w
    by_cases hwx : w = x
    · subst hwx; simp [f]
    by_cases hwy : w = y
    · subst hwy; simp [f, hxy.symm, hxa.symm, hya.symm]
    by_cases hwa : w = a
    · subst hwa; simp [f, hxa.symm, hya.symm, hxy.symm]
    by_cases hwb : w = b
    · subst hwb; simp [f, hxb.symm, hyb.symm, hab.symm, hxc.symm, hyc.symm, hca, hbc.symm]
    by_cases hwc : w = c
    · subst hwc; simp [f, hxc.symm, hyc.symm, hca, hbc.symm, hxb.symm, hyb.symm, hab.symm]
    have ho := hf_other w hwx hwy hwa hwb hwc
    have hfw : f w = μ₀.val w := by simp [f, hwx, hwy, hwa, hwb, hwc]
    rw [hfw]
    simp [f, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, μ₀.2 w]
  let μ' : Matching α := ⟨hfinv.toPerm, hfinv⟩
  have hacc : IsAcceptable G μ' := by
    intro w
    show f w = w ∨ G.Adj w (f w)
    by_cases hwx : w = x
    · left; subst hwx; simp [f]
    by_cases hwy : w = y
    · right; subst hwy; simp [f, hxy.symm]; exact hay.symm
    by_cases hwa : w = a
    · right; subst hwa; simp [f, hxa.symm, hya.symm]; exact hay
    by_cases hwb : w = b
    · right; subst hwb; simp [f, hxb.symm, hyb.symm, hab.symm]; exact hbc_adj
    by_cases hwc : w = c
    · right; subst hwc; simp [f, hxc.symm, hyc.symm, hca, hbc.symm]; exact hbc_adj.symm
    have hfw : f w = μ₀.val w := by simp [f, hwx, hwy, hwa, hwb, hwc]
    rw [hfw]; exact hmax.1 w
  have himmune : ∀ w, w ≠ x → w ≠ c → p.rank w (μ'.val w) ≤ k := by
    intro w hwx hwc
    show p.rank w (f w) ≤ k
    by_cases hwy : w = y
    · subst hwy; simp [f, hxy.symm]; exact hrya
    by_cases hwa : w = a
    · subst hwa; simp [f, hxa.symm, hya.symm]; exact hray
    by_cases hwb : w = b
    · subst hwb; simp [f, hxb.symm, hyb.symm, hab.symm]
      have := p.rank_pos y a hay.symm; omega
    have hfw : f w = μ₀.val w := by simp [f, hwx, hwy, hwa, hwb, hwc]
    rw [hfw]
    have hwm : μ₀.val w ≠ w := by
      intro hwfix
      rcases hU w hwfix with rfl | rfl | rfl
      · exact hwa rfl
      · exact hwb rfl
      · exact hwc rfl
    exact hmax.2.1 w hwm
  apply hno μ'
  refine ⟨hacc, fun u v hb ↦ ?_⟩
  obtain ⟨hadj, -, hu_gain, hv_gain⟩ := hb
  have hfc' : μ'.val c = b := by
    show f c = b; simp [f, hxc.symm, hyc.symm, hca, hbc.symm]
  have h_xc : ∀ w z, G.Adj w z → p.rank w z + k ≤ p.rank w (μ'.val w) → w = x ∨ w = c := by
    intro w z hwz hgain
    by_contra h
    push_neg at h
    have h1 := himmune w h.1 h.2
    have h2 := p.rank_pos w z hwz
    omega
  have hu_xc := h_xc u v hadj hu_gain
  have hv_xc := h_xc v u hadj.symm hv_gain
  have hne_uv : u ≠ v := G.ne_of_adj hadj
  have hc_blk : G.Adj c x → p.rank c x + k ≤ p.rank c (μ'.val c) → False := by
    intro hcx hgain
    rw [hfc', hrc_b] at hgain
    have h1 := p.rank_pos c x hcx
    have hrcx : p.rank c x = 1 := by omega
    exact hxa (p.rank_inj c x a hcx hca_adj (hrcx.trans hrc_a.symm))
  rcases hu_xc with rfl | rfl <;> rcases hv_xc with rfl | rfl
  · exact hne_uv rfl
  · exact hc_blk hadj.symm hv_gain
  · exact hc_blk hadj hu_gain
  · exact hne_uv rfl

/-- **Structure theorem for `|U| = 3`.** If `Δ(G) ≤ 2 * k`, `p` has no `k`-stable matching, and
`μ₀` is a maximal mutual-top-`k` matching with exactly three unmatched vertices `a, b, c`, then
`a, b, c` form a triangle of degree-`2 * k` vertices, form a cyclic 3-party (`rank = 1` forward,
`rank = k + 1` backward), and no edge between `{a, b, c}` and a `μ₀`-matched vertex lies in
`M_k(p)`. -/
theorem no_isKStable_card_unmatched_eq_three {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hfa : μ₀.val a = a) (hfb : μ₀.val b = b) (hfc : μ₀.val c = c)
    (hU : ∀ w, μ₀.val w = w → w = a ∨ w = b ∨ w = c) :
    (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) ∧
    (G.degree a = 2 * k ∧ G.degree b = 2 * k ∧ G.degree c = 2 * k) ∧
    ((p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
      p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
     (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
      p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1)) ∧
    (∀ u, μ₀.val u = u → ∀ y, μ₀.val y ≠ y → G.Adj u y → ¬(p.rank u y ≤ k ∧ p.rank y u ≤ k)) := by
  -- First, G[U] must have at least one edge (otherwise ν = ∅ gives a k-stable matching).
  have hedge_exists : G.Adj a b ∨ G.Adj b c ∨ G.Adj c a := by
    by_contra hnone
    push_neg at hnone
    apply hno (unionDisjoint μ₀ (emptyMatching α) (fun _ h ↦ absurd rfl h))
    refine isKStable_union_of_covers_highDeg p hdeg hmax (isAcceptable_emptyMatching G) _ ?_
    intro u hfu _ _ v hfv huv
    rcases hU u hfu with rfl | rfl | rfl <;> rcases hU v hfv with rfl | rfl | rfl
    · exact G.loopless _ huv
    · exact hnone.1 huv
    · exact hnone.2.2 huv.symm
    · exact hnone.1 huv.symm
    · exact G.loopless _ huv
    · exact hnone.2.1 huv
    · exact hnone.2.2 huv
    · exact hnone.2.1 huv.symm
    · exact G.loopless _ huv
  have hU_bca : ∀ w, μ₀.val w = w → w = b ∨ w = c ∨ w = a := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hU_cab : ∀ w, μ₀.val w = w → w = c ∨ w = a ∨ w = b := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  have hU_acb : ∀ w, μ₀.val w = w → w = a ∨ w = c ∨ w = b := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hU_bac : ∀ w, μ₀.val w = w → w = b ∨ w = a ∨ w = c := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hU_cba : ∀ w, μ₀.val w = w → w = c ∨ w = b ∨ w = a := fun w hw ↦ by
    rcases hU w hw with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  -- Next, show all three edges of the triangle exist!
  have htri : G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
    have htwo : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x →
        μ₀.val x = x → μ₀.val y = y → μ₀.val z = z →
        (∀ w, μ₀.val w = w → w = x ∨ w = y ∨ w = z) →
        G.Adj x y → G.Adj y z → G.Adj x z := by
      intro x y z hxy hyz hzx hfx hfy hfz hU' hxy_a hyz_a
      by_contra hxz_na
      have hU_zyx : ∀ w, μ₀.val w = w → w = z ∨ w = y ∨ w = x := fun w hw ↦ by
        rcases hU' w hw with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      have s1 := three_unmatched_step p hdeg hno hmax hxy hyz hzx hfx hfy hfz hU' hyz_a
      have s2 := three_unmatched_step p hdeg hno hmax hyz.symm hxy.symm hzx.symm hfz hfy hfx
        hU_zyx hxy_a.symm
      rcases s1.2 with ⟨_, _, hryx, h1⟩ | ⟨hxz, _, _, _⟩
      · rcases s2.2 with ⟨_, _, hryz, _⟩ | ⟨hzx', _, _, _⟩
        · have := p.rank_pos y x hxy_a.symm; omega
        · exact hxz_na hzx'.symm
      · exact hxz_na hxz
    rcases hedge_exists with hab_a | hbc_a | hca_a
    · have s := three_unmatched_step p hdeg hno hmax hca hab hbc hfc hfa hfb hU_cab hab_a
      rcases s.2 with ⟨hca_a, _, _, _⟩ | ⟨hcb_a, _, _, _⟩
      · exact ⟨hab_a, (htwo c a b hca hab hbc hfc hfa hfb hU_cab hca_a hab_a).symm, hca_a⟩
      · have hca_a := htwo a b c hab hbc hca hfa hfb hfc hU hab_a hcb_a.symm
        exact ⟨hab_a, hcb_a.symm, hca_a.symm⟩
    · have s := three_unmatched_step p hdeg hno hmax hab hbc hca hfa hfb hfc hU hbc_a
      rcases s.2 with ⟨hab_a, _, _, _⟩ | ⟨hac_a, _, _, _⟩
      · have hca_a := htwo a b c hab hbc hca hfa hfb hfc hU hab_a hbc_a
        exact ⟨hab_a, hbc_a, hca_a.symm⟩
      · have hab_a := htwo b c a hbc hca hab hfb hfc hfa hU_bca hbc_a hac_a.symm
        exact ⟨hab_a.symm, hbc_a, hac_a.symm⟩
    · have s := three_unmatched_step p hdeg hno hmax hbc hca hab hfb hfc hfa hU_bca hca_a
      rcases s.2 with ⟨hbc_a, _, _, _⟩ | ⟨hba_a, _, _, _⟩
      · have hab_a := htwo b c a hbc hca hab hfb hfc hfa hU_bca hbc_a hca_a
        exact ⟨hab_a.symm, hbc_a, hca_a⟩
      · have hbc_a := htwo c a b hca hab hbc hfc hfa hfb hU_cab hca_a hba_a.symm
        exact ⟨hba_a.symm, hbc_a.symm, hca_a⟩
  -- Now apply three_unmatched_step to all three edges of the triangle!
  have s_a := three_unmatched_step p hdeg hno hmax hab hbc hca hfa hfb hfc hU htri.2.1
  have s_b := three_unmatched_step p hdeg hno hmax hbc hca hab hfb hfc hfa hU_bca htri.2.2
  have s_c := three_unmatched_step p hdeg hno hmax hca hab hbc hfc hfa hfb hU_cab htri.1
  have hcyc : (p.rank a b = 1 ∧ p.rank b c = 1 ∧ p.rank c a = 1 ∧
      p.rank a c = k + 1 ∧ p.rank b a = k + 1 ∧ p.rank c b = k + 1) ∨
     (p.rank a c = 1 ∧ p.rank c b = 1 ∧ p.rank b a = 1 ∧
      p.rank a b = k + 1 ∧ p.rank c a = k + 1 ∧ p.rank b c = k + 1) := by
    have hpa_b := p.rank_pos a b htri.1
    have hpa_c := p.rank_pos a c htri.2.2.symm
    have hpb_c := p.rank_pos b c htri.2.1
    have hpb_a := p.rank_pos b a htri.1.symm
    have hpc_a := p.rank_pos c a htri.2.2
    have hpc_b := p.rank_pos c b htri.2.1.symm
    rcases s_a.2 with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
    · rcases s_b.2 with ⟨_, h4, h5, h6⟩ | ⟨_, h4, h5, h6⟩
      · rcases s_c.2 with ⟨_, h7, h8, h9⟩ | ⟨_, h7, h8, h9⟩
        · exact Or.inr ⟨by omega, by omega, by omega, h1, h7, h4⟩
        · omega
      · omega
    · rcases s_b.2 with ⟨_, h4, h5, h6⟩ | ⟨_, h4, h5, h6⟩
      · omega
      · rcases s_c.2 with ⟨_, h7, h8, h9⟩ | ⟨_, h7, h8, h9⟩
        · omega
        · exact Or.inl ⟨by omega, by omega, by omega, h1, h4, h7⟩
  refine ⟨htri, ⟨s_a.1, s_b.1, s_c.1⟩, hcyc, ?_⟩
  intro u hfu y hym huy ⟨hruy, hryu⟩
  rcases hcyc with ⟨hrab, hrbc, hrca, hrac, hrba, hrcb⟩ | ⟨hrac, hrcb, hrba, hrab, hrca, hrbc⟩
  · rcases hU u hfu with rfl | rfl | rfl
    · exact no_cross_mk_of_cyclic3 p hno hmax hab hbc hca hfa hfb hfc hU htri.2.1 htri.2.2
        hrca hrbc hrcb hym huy hruy hryu
    · exact no_cross_mk_of_cyclic3 p hno hmax hbc hca hab hfb hfc hfa hU_bca htri.2.2 htri.1
        hrab hrca hrac hym huy hruy hryu
    · exact no_cross_mk_of_cyclic3 p hno hmax hca hab hbc hfc hfa hfb hU_cab htri.1 htri.2.1
        hrbc hrab hrba hym huy hruy hryu
  · rcases hU u hfu with rfl | rfl | rfl
    · exact no_cross_mk_of_cyclic3 p hno hmax hca.symm hbc.symm hab.symm hfa hfc hfb hU_acb
        htri.2.1.symm htri.1.symm hrba hrcb hrbc hym huy hruy hryu
    · exact no_cross_mk_of_cyclic3 p hno hmax hab.symm hca.symm hbc.symm hfb hfa hfc hU_bac
        htri.2.2.symm htri.2.1.symm hrcb hrac hrca hym huy hruy hryu
    · exact no_cross_mk_of_cyclic3 p hno hmax hbc.symm hab.symm hca.symm hfc hfb hfa hU_cba
        htri.1.symm htri.2.2.symm hrac hrba hrab hym huy hruy hryu

/-!
### Even-order graphs with minimum degree `|V| - 2` and cocktail party graphs `K_{2k+2} - M`
-/

omit [Fintype α] in
open Classical in
/-- Every even-cardinality finset `S` of size `2 * m` (`m ≥ 2`) in which each vertex has at most
one non-neighbour inside `S \ {v}` admits an acceptable matching supported on `S` that covers
every vertex of `S`. -/
private theorem exists_perfect_matching_of_atMostOne_nonAdj {G : SimpleGraph α}
    (m : ℕ) (hm : 2 ≤ m) :
    ∀ S : Finset α, S.card = 2 * m →
      (∀ u ∈ S, ∀ v₁ ∈ S, ∀ v₂ ∈ S, u ≠ v₁ → u ≠ v₂ → ¬G.Adj u v₁ → ¬G.Adj u v₂ → v₁ = v₂) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hcard hnon
    have h4 : S.card = 4 := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S1 := S.erase a
    have hS1 : S1.card = 3 := by rw [Finset.card_erase_of_mem ha, h4]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
    let S2 := S1.erase b
    have hS2 : S2.card = 2 := by rw [Finset.card_erase_of_mem hb, hS1]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
    let S3 := S2.erase c
    have hS3 : S3.card = 1 := by rw [Finset.card_erase_of_mem hc, hS2]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hS3
    have hd_mem : d ∈ S3 := by rw [hd]; exact Finset.mem_singleton_self d
    have hb_S : b ∈ S := Finset.mem_of_mem_erase hb
    have hc_S : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hd_S : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
    have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
    have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd_mem)).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd_mem))).1
    have hmem_iff : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      constructor
      · intro hx
        by_cases hxa : x = a; · exact Or.inl hxa
        by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
        by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
        have hx3 : x ∈ S3 := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
        rw [hd, Finset.mem_singleton] at hx3
        exact Or.inr (Or.inr (Or.inr hx3))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    -- Helper: two disjoint edges (u1, u2) and (v1, v2) partitioning S give the required matching.
    have mkPair : ∀ u1 u2 v1 v2 : α,
        u1 ≠ u2 → u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 → v1 ≠ v2 →
        (∀ x, x ∈ S ↔ x = u1 ∨ x = u2 ∨ x = v1 ∨ x = v2) →
        G.Adj u1 u2 → G.Adj v1 v2 →
        ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
      intro u1 u2 v1 v2 h12 h13 h14 h23 h24 h34 hpart hadj1 hadj2
      have hdisj : ∀ x, (edgeMatching v1 v2).val x ≠ x → (edgeMatching u1 u2).val x = x := by
        intro x hx
        by_cases hx1 : x = v1
        · subst hx1; exact Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm
        by_cases hx2 : x = v2
        · subst hx2; exact Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm
        · exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne hx1 hx2)
      refine ⟨unionDisjoint (edgeMatching u1 u2) (edgeMatching v1 v2) hdisj,
        isAcceptable_unionDisjoint hdisj (isAcceptable_edgeMatching hadj1) (isAcceptable_edgeMatching hadj2),
        fun x ↦ ?_⟩
      rw [hpart x]
      by_cases hx1 : x = u1
      · rw [hx1]
        have hm : (edgeMatching u1 u2).val u1 ≠ u1 := by rw [edgeMatching, Equiv.swap_apply_left]; exact h12.symm
        rw [unionDisjoint_apply_of_moved hdisj hm]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hm⟩
      by_cases hx2 : x = u2
      · rw [hx2]
        have hm : (edgeMatching u1 u2).val u2 ≠ u2 := by rw [edgeMatching, Equiv.swap_apply_right]; exact h12
        rw [unionDisjoint_apply_of_moved hdisj hm]
        exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hm⟩
      have hfix : (edgeMatching u1 u2).val x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
      rw [unionDisjoint_apply_of_fixed hdisj hfix]
      by_cases hx3 : x = v1
      · rw [hx3]
        have hm : (edgeMatching v1 v2).val v1 ≠ v1 := by rw [edgeMatching, Equiv.swap_apply_left]; exact h34.symm
        exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ hm⟩
      by_cases hx4 : x = v2
      · rw [hx4]
        have hm : (edgeMatching v1 v2).val v2 ≠ v2 := by rw [edgeMatching, Equiv.swap_apply_right]; exact h34
        exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ hm⟩
      have hfix2 : (edgeMatching v1 v2).val x = x := Equiv.swap_apply_of_ne_of_ne hx3 hx4
      simp [hfix2, hx1, hx2, hx3, hx4]
    -- Case split on whether (a, b) is an edge:
    by_cases hab_e : G.Adj a b
    · by_cases hcd_e : G.Adj c d
      · exact mkPair a b c d hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm hmem_iff hab_e hcd_e
      · -- c and d are non-adjacent, so both are adjacent to both a and b!
        have hac_e : G.Adj a c := by
          by_contra h; exact hda.symm (hnon c hc_S a ha d hd_S hca hdc.symm (fun h' ↦ h h'.symm) hcd_e)
        have hbd_e : G.Adj b d := by
          by_contra h; exact hcb.symm (hnon d hd_S b hb_S c hc_S hdb hdc (fun h' ↦ h h'.symm) (fun h' ↦ hcd_e h'.symm))
        exact mkPair a c b d hca.symm hba.symm hda.symm hcb hdc.symm hdb.symm
          (fun x ↦ by rw [hmem_iff]; tauto) hac_e hbd_e
    · -- a and b are non-adjacent, so a is adjacent to c and b is adjacent to d!
      have hac_e : G.Adj a c := by
        by_contra h; exact hcb.symm (hnon a ha b hb_S c hc_S hba.symm hca.symm hab_e h)
      have hbd_e : G.Adj b d := by
        by_contra h; exact hda.symm (hnon b hb_S a ha d hd_S hba hdb.symm (fun h' ↦ hab_e h'.symm) h)
      exact mkPair a c b d hca.symm hba.symm hda.symm hcb hdc.symm hdb.symm
        (fun x ↦ by rw [hmem_iff]; tauto) hac_e hbd_e
  | succ m hm ih =>
    intro S hcard hnon
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S1 := S.erase a
    have hS1 : S1.card = 2 * m + 1 := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, hS1]; omega : 0 < (S1.erase b).card)
    have hb_S : b ∈ S := Finset.mem_of_mem_erase hb
    have hc_S : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
    -- At least one of b, c is adjacent to a!
    have hex_adj : ∃ v ∈ S, v ≠ a ∧ G.Adj a v := by
      by_cases hab : G.Adj a b
      · exact ⟨b, hb_S, hba, hab⟩
      · refine ⟨c, hc_S, hca, ?_⟩
        by_contra hac
        exact hcb.symm (hnon a ha b hb_S c hc_S hba.symm hca.symm hab hac)
    obtain ⟨v, hv_S, hva, hav⟩ := hex_adj
    let S' := (S.erase a).erase v
    have hv1 : v ∈ S.erase a := Finset.mem_erase.mpr ⟨hva, hv_S⟩
    have hS'_card : S'.card = 2 * m := by
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem ha, hcard]; omega
    have hS'_sub : S' ⊆ S := (Finset.erase_subset v _).trans (Finset.erase_subset a S)
    obtain ⟨ν', hν'_acc, hν'_supp⟩ := ih S' hS'_card
      (fun u hu v₁ hv₁ v₂ hv₂ h1 h2 hn1 hn2 ↦ hnon u (hS'_sub hu) v₁ (hS'_sub hv₁) v₂ (hS'_sub hv₂) h1 h2 hn1 hn2)
    have hdisj : ∀ x, (edgeMatching a v).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_contra hxm
      have hx' : x ∈ S' := (hν'_supp x).mp hxm
      have hxv : x ≠ v := (Finset.mem_erase.mp hx').1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx')).1
      exact hx (Equiv.swap_apply_of_ne_of_ne hxa hxv)
    refine ⟨unionDisjoint ν' (edgeMatching a v) hdisj,
      isAcceptable_unionDisjoint hdisj hν'_acc (isAcceptable_edgeMatching hav), fun x ↦ ?_⟩
    by_cases hxa : x = a
    · rw [hxa]
      have hfix : ν'.val a = a := by
        by_contra hne; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((hν'_supp a).mp hne))).1 rfl
      rw [unionDisjoint_apply_of_fixed hdisj hfix]
      have hm : (edgeMatching a v).val a ≠ a := by rw [edgeMatching, Equiv.swap_apply_left]; exact hva
      exact ⟨fun _ ↦ ha, fun _ ↦ hm⟩
    by_cases hxv : x = v
    · rw [hxv]
      have hfix : ν'.val v = v := by
        by_contra hne; exact (Finset.mem_erase.mp ((hν'_supp v).mp hne)).1 rfl
      rw [unionDisjoint_apply_of_fixed hdisj hfix]
      have hm : (edgeMatching a v).val v ≠ v := by rw [edgeMatching, Equiv.swap_apply_right]; exact hva.symm
      exact ⟨fun _ ↦ hv_S, fun _ ↦ hm⟩
    by_cases hxm : ν'.val x = x
    · rw [unionDisjoint_apply_of_fixed hdisj hxm]
      have hfix2 : (edgeMatching a v).val x = x := Equiv.swap_apply_of_ne_of_ne hxa hxv
      rw [hfix2]
      refine ⟨fun h ↦ absurd rfl h, fun hxS ↦ ?_⟩
      have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxa, hxS⟩⟩
      exact absurd hxm ((hν'_supp x).mpr hx')
    · rw [unionDisjoint_apply_of_moved hdisj hxm]
      exact ⟨fun _ ↦ hS'_sub ((hν'_supp x).mp hxm), fun _ ↦ hxm⟩

open Classical in
/-- The number of vertices moved by any matching (involution) is even. -/
private theorem even_card_moved (μ : Matching α) :
    2 ∣ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
  let S := Finset.univ.filter fun x ↦ μ.val x ≠ x
  have hinv : ∀ x ∈ S, μ.val x ∈ S := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, fun h ↦ hx.2 ?_⟩
    have := μ.2 x; rw [h] at this; exact this
  have hne : ∀ x ∈ S, μ.val x ≠ x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  suffices ∀ n (T : Finset α), T.card = n →
      (∀ x ∈ T, μ.val x ∈ T) → (∀ x ∈ T, μ.val x ≠ x) → 2 ∣ T.card from
    this S.card S rfl hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hcl hfp
    by_cases h0 : T.card = 0
    · rw [h0]; exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hma : μ.val a ∈ T := hcl a ha
      have hne_a : μ.val a ≠ a := hfp a ha
      let T' := (T.erase a).erase (μ.val a)
      have hma1 : μ.val a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_a, hma⟩
      have hT'_card : T'.card = n - 2 := by
        rw [Finset.card_erase_of_mem hma1, Finset.card_erase_of_mem ha, hcard]; omega
      have h2 : 2 ≤ T.card := by
        have hsub : ({a, μ.val a} : Finset α) ⊆ T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc2 : ({a, μ.val a} : Finset α).card = 2 := Finset.card_pair hne_a.symm
        exact hc2 ▸ Finset.card_le_card hsub
      have hcl' : ∀ x ∈ T', μ.val x ∈ T' := by
        intro x hx
        have h1 := Finset.mem_erase.mp hx
        have h2' := Finset.mem_erase.mp h1.2
        refine Finset.mem_erase.mpr ⟨fun heq ↦ h2'.1 ?_, Finset.mem_erase.mpr ⟨fun heq ↦ h1.1 ?_, hcl x h2'.2⟩⟩
        · exact μ.val.injective heq
        · have := μ.2 x; rw [heq] at this; exact this.symm
      have hfp' : ∀ x ∈ T', μ.val x ≠ x := fun x hx ↦
        hfp x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hev := ih T'.card (by omega) T' rfl hcl' hfp'
      rw [hT'_card] at hev
      obtain ⟨r, hr⟩ := hev
      refine ⟨r + 1, ?_⟩
      omega

open Classical in
/-- **Even-order graphs with minimum degree at least `|V| - 2` and maximum degree at most `2 * k`
satisfy `GraphBound G k` (`K(G) ≤ k`).** -/
theorem graphBound_of_even_minDegree_sub_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (heven : 2 ∣ Fintype.card α)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 2 ≤ G.degree v) :
    GraphBound G k := by
  intro p
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmax, hcard3, huncov⟩ := no_isKStable_imp_exists_uncovered_max_good p hmaxdeg hno
  let U := Finset.univ.filter fun x ↦ μ₀.val x = x
  let M := Finset.univ.filter fun x ↦ μ₀.val x ≠ x
  have hsum : U.card + M.card = Fintype.card α := by
    have hdisj : Disjoint U M := Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
    have hunion : U ∪ M = Finset.univ := by
      ext x; simp only [U, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hM_even : 2 ∣ M.card := even_card_moved μ₀
  have hU_even : 2 ∣ U.card := by
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hM_even
    exact ⟨a - b, by omega⟩
  obtain ⟨m, hm⟩ := hU_even
  have hU3 : 3 ≤ U.card := hcard3
  have hm2 : 2 ≤ m := by omega
  have hnon : ∀ u ∈ U, ∀ v₁ ∈ U, ∀ v₂ ∈ U, u ≠ v₁ → u ≠ v₂ → ¬G.Adj u v₁ → ¬G.Adj u v₂ → v₁ = v₂ := by
    intro u _ v₁ _ v₂ _ hu1 hu2 hn1 hn2
    by_contra h12
    have hsub : G.neighborFinset u ⊆ ((Finset.univ.erase u).erase v₁).erase v₂ := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_erase.mpr ⟨fun h ↦ hn2 (h ▸ hw),
        Finset.mem_erase.mpr ⟨fun h ↦ hn1 (h ▸ hw),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hw).symm, Finset.mem_univ w⟩⟩⟩
    have hv1_m : v₁ ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu1.symm, Finset.mem_univ _⟩
    have hv2_m : v₂ ∈ (Finset.univ.erase u).erase v₁ :=
      Finset.mem_erase.mpr ⟨fun h ↦ h12 h.symm, Finset.mem_erase.mpr ⟨hu2.symm, Finset.mem_univ _⟩⟩
    have hcard_rhs : (((Finset.univ.erase u).erase v₁).erase v₂).card = Fintype.card α - 3 := by
      rw [Finset.card_erase_of_mem hv2_m, Finset.card_erase_of_mem hv1_m,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hcard_rhs] at hle
    have hdu := hmindeg u
    have hca : 3 ≤ Fintype.card α := by omega
    omega
  obtain ⟨ν, hν_acc, hν_supp⟩ := exists_perfect_matching_of_atMostOne_nonAdj m hm2 U (by omega) hnon
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ (Finset.mem_filter.mp ((hν_supp x).mp hx)).2
  obtain ⟨u, hfu, hνu, -, -, -, -⟩ := huncov ν hν_acc hdisj
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
  exact (hν_supp u).mpr huU hνu

/-- The cocktail party graph `K_{2,2,...,2} = K_{2*m} - M` on `Fin (2 * m)`: two distinct vertices
are adjacent iff they do not belong to the same matched pair `{2*r, 2*r+1}`. -/
def cocktailParty (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj i j := i ≠ j ∧ i.val / 2 ≠ j.val / 2
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance cocktailParty_decidableRel (m : ℕ) : DecidableRel (cocktailParty m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val / 2 ≠ j.val / 2))

/-- Every vertex of `cocktailParty m` has degree `2 * m - 2`. -/
theorem cocktailParty_degree {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (cocktailParty m).degree i = 2 * m - 2 := by
  have hi_lt : i.val < 2 * m := i.isLt
  let mate : Fin (2 * m) :=
    if h0 : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hmate_ne : mate ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    by_cases h0 : i.val % 2 = 0
    · simp [mate, h0] at hv
    · simp [mate, h0] at hv; omega
  have hmate_div : mate.val / 2 = i.val / 2 := by
    by_cases h0 : i.val % 2 = 0 <;> simp [mate, h0] <;> omega
  have hnb : (cocktailParty m).neighborFinset i = (Finset.univ.erase i).erase mate := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, cocktailParty, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨hij, hdiv⟩
      refine ⟨fun h ↦ hdiv (h ▸ hmate_div.symm), hij.symm⟩
    · rintro ⟨hjm, hji⟩
      refine ⟨hji.symm, fun hdiv ↦ hjm ?_⟩
      apply Fin.ext
      by_cases h0 : i.val % 2 = 0 <;> simp [mate, h0] <;>
        have : j.val ≠ i.val := fun h ↦ hji (Fin.ext h) <;> omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmate_ne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Cocktail party upper bound:** for every `k ≥ 1`, the unique `2 * k`-regular graph on
`2 * k + 2` vertices (`cocktailParty (k + 1) = K_{2k+2} - M`) satisfies `GraphBound _ k`. -/
theorem graphBound_cocktailParty {k : ℕ} (hk : 1 ≤ k) :
    GraphBound (cocktailParty (k + 1)) k := by
  refine graphBound_of_even_minDegree_sub_two ⟨k + 1, by simp [Fintype.card_fin]⟩
    (fun v ↦ ?_) (fun v ↦ ?_)
  · rw [cocktailParty_degree (by omega) v]; omega
  · rw [cocktailParty_degree (by omega) v, Fintype.card_fin]

/-- **Even-order minimum-degree threshold bound:** `graphThreshold G ≤ k` whenever `|V|` is even,
`1 ≤ k`, and `|V| - 2 ≤ deg v ≤ 2 * k` for every vertex `v`. -/
theorem graphThreshold_le_of_even_minDegree_sub_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hmindeg : ∀ v, Fintype.card α - 2 ≤ G.degree v) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_minDegree_sub_two heven hmaxdeg hmindeg)

/-- **Cocktail party threshold upper bound:** `graphThreshold (cocktailParty (k + 1)) ≤ k`
for every `k ≥ 1`. -/
theorem graphThreshold_cocktailParty_le {k : ℕ} (hk : 1 ≤ k) :
    graphThreshold (cocktailParty (k + 1)) ≤ k :=
  graphThreshold_le hk (graphBound_cocktailParty hk)

/-!
### Independent high-degree set theorem
-/

open Classical in
/-- Restrict a strict profile `p` on `G` to any subgraph `B ≤ G` while preserving the strict
preference order on `B`-neighbours. -/
private def restrictProfile {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
    (hBG : B ≤ G) (p : GraphProfile G) : GraphProfile B where
  rank i j :=
    if B.Adj i j then
      ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      B.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i j).mpr h, le_rfl⟩⟩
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
      · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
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
private theorem restrictProfile_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfile hBG p).rank i a < (restrictProfile hBG p).rank i b := by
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

open Classical in
/-- **Independent high-degree set theorem:** let `k ≥ 1` and let `G` be a finite simple graph in
which no two vertices of degree at least `2 * k` are adjacent (equivalently, every edge has at
least one endpoint of degree at most `2 * k - 1`, with no upper bound on the degrees of the
independent high-degree vertices). Then `GraphBound G k` (`K(G) ≤ k`). -/
theorem graphBound_of_highDeg_indep {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hindep : ∀ u v, G.Adj u v → ¬(2 * k ≤ G.degree u ∧ 2 * k ≤ G.degree v)) :
    GraphBound G k := by
  intro p
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  let B : SimpleGraph α :=
    { Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
        ((2 * k ≤ G.degree u ∧ G.degree v < 2 * k) ∨ (G.degree u < 2 * k ∧ 2 * k ≤ G.degree v))
      symm := fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1,
        h.2.2.2.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)⟩
      loopless := fun _ h ↦ G.loopless _ h.1 }
  have hBG : B ≤ G := fun _ _ h ↦ h.1
  let col : α → Bool := fun v ↦ decide (2 * k ≤ G.degree v)
  have hcol : ∀ u v, B.Adj u v → col u ≠ col v := by
    intro u v h
    rcases h.2.2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [col, hu, not_le.mpr hv]
    · simp [col, not_le.mpr hu, hv]
  let pB := restrictProfile hBG p
  obtain ⟨ν, hν_acc, hν_stab⟩ := graphBound_one_of_bipartite col hcol pB
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν_acc x).resolve_left hx).2.1
  have hν_Gacc : IsAcceptable G ν := fun x ↦
    (hν_acc x).imp id (fun h ↦ hBG h)
  have hblk_B : ∀ a b, B.Adj a b → ν.val a ≠ b →
      p.rank a b + k ≤ p.rank a (ν.val a) → p.rank b a + k ≤ p.rank b (ν.val b) → False := by
    intro a b hBab hne ha_gain hb_gain
    apply hν_stab a b
    refine ⟨hBab, hne, ?_, ?_⟩
    · by_cases hνa : ν.val a = a
      · rw [hνa]; have := pB.rank_lt_self hBab; omega
      · have hBa : B.Adj a (ν.val a) := (hν_acc a).resolve_left hνa
        have hlt : pB.rank a b < pB.rank a (ν.val a) :=
          restrictProfile_rank_lt hBG p hBab hBa (by omega)
        omega
    · by_cases hνb : ν.val b = b
      · rw [hνb]; have := pB.rank_lt_self hBab.symm; omega
      · have hBb : B.Adj b (ν.val b) := (hν_acc b).resolve_left hνb
        have hlt : pB.rank b a < pB.rank b (ν.val b) :=
          restrictProfile_rank_lt hBG p hBab.symm hBb (by omega)
        omega
  refine ⟨unionDisjoint μ₀ ν hdisj, isAcceptable_unionDisjoint hdisj hmax.1 hν_Gacc, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, hne_m, hi_gain, hj_gain⟩ := hb
  have hfi : μ₀.val i = i := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hi_gain
    have := hmax.2.1 i h; have := p.rank_pos i j hadj; omega
  have hfj : μ₀.val j = j := by
    by_contra h
    rw [unionDisjoint_apply_of_moved hdisj h] at hj_gain
    have := hmax.2.1 j h; have := p.rank_pos j i hadj.symm; omega
  rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_gain hne_m
  rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_gain
  by_cases hdi : 2 * k ≤ G.degree i <;> by_cases hdj : 2 * k ≤ G.degree j
  · exact hindep i j hadj ⟨hdi, hdj⟩
  · exact hblk_B i j ⟨hadj, hfi, hfj, Or.inl ⟨hdi, Nat.lt_of_not_le hdj⟩⟩ hne_m hi_gain hj_gain
  · exact hblk_B i j ⟨hadj, hfi, hfj, Or.inr ⟨Nat.lt_of_not_le hdi, hdj⟩⟩ hne_m hi_gain hj_gain
  · have hri : p.rank i (ν.val i) ≤ 2 * k := by
      rcases hν_Gacc i with hfix | hGadj
      · rw [hfix, p.rank_self]; omega
      · have := p.rank_le i (ν.val i) hGadj; omega
    have hrj : p.rank j (ν.val j) ≤ 2 * k := by
      rcases hν_Gacc j with hfix | hGadj
      · rw [hfix, p.rank_self]; omega
      · have := p.rank_le j (ν.val j) hGadj; omega
    exact hmax.2.2 i j hfi hfj hadj ⟨by omega, by omega⟩

/-- **Independent high-degree set threshold bound:** if `k ≥ 1` and no two vertices of degree
at least `2 * k` are adjacent in `G`, then `graphThreshold G ≤ k`. -/
theorem graphThreshold_le_of_highDeg_indep {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hindep : ∀ u v, G.Adj u v → ¬(2 * k ≤ G.degree u ∧ 2 * k ≤ G.degree v)) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_highDeg_indep hk hindep)

end MaxDegBound

end Roommates
