import RoommatesGraph.DenseBound
import Mathlib.Data.Finset.Card

/-!
# Even-order `|V| - 4` dense bound and complement-claw-free theorem (Theorem 20)

Continuing `RoommatesGraph.DenseBound`, we prove:
* `exists_pm_of_minDeg_half`: Dirac's perfect matching theorem for induced subgraphs — every even
  subset `S` with `|S| / 2 ≤ d_{G[S]}(u)` for all `u ∈ S` admits a perfect matching in `G[S]`.
* `exists_pm_of_minDeg_sub_four`: when `|V(G)| - 4 ≤ d_G(v)` for all `v`, every even subset `S`
  with `8 ≤ |S|` admits a perfect matching in `G[S]`.
* `even_four_trichotomy` and `even_six_minDeg_two_trichotomy`: exact structural classifications of
  4-vertex subsets (PM, independent triple, or `K_3 ⊔ K_1`) and 6-vertex subsets with minimum
  induced degree `≥ 2` (PM, independent 4-set complete to the remaining 2 vertices, or `K_3 ⊔ K_3`).
* `even_minDeg_sub_four_unmatched_dichotomy`: for any even-order graph with `|V| - 4 ≤ d_G(v) ≤ 2k`,
  any counterexample profile, and any maximal `M_k`-matching `μ₀` with unmatched set `U`, either
  `|U| = 4` with `G[U] ≅ K_3 ⊔ K_1` or `|U| = 6` with `G[U] ≅ K_3 ⊔ K_3`.
* `graphBound_of_even_minDeg_sub_four_clawFree`, `graphThreshold_le_of_even_minDeg_sub_four_clawFree`,
  and `graphThreshold_le_of_order_twoK_add_four_clawFree`: every even-order graph with
  `|V| - 4 ≤ d_G(v) ≤ 2k` whose complement `G^c` is claw-free (equivalently, `G` has no induced
  `K_3 ⊔ K_1`) satisfies `K(G) ≤ k`. This strictly generalizes `graphThreshold_le_of_even_minDeg_sub_three`
  and is sharp at `K_3 ⊔ K_3` (`not_graphBound_twoTrianglesGraph_one`).
-/

namespace Roommates

section EvenDense4

variable {α : Type*} [Fintype α]

private def mkEdge4 [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdge4 [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdge4 a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdge4, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdge4, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

omit [Fintype α] in
/-- Replace edge `{x, ν x}` by `{u, x}` and `{v, ν x}` for unmatched distinct `u, v`
and matched `x` (`ν x ≠ x`). Increases the moved set by `{u, v}`. -/
private def augmentPath3 [DecidableEq α] (ν : Matching α) (u v x : α)
    (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v) (hx : ν.val x ≠ x) : Matching α := by
  have hinv : ∀ z, ν.val (ν.val z) = z := ν.2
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
    · have h1 : ν.val z ≠ u := fun h ↦ hzu (by rw [← hinv z, h, hfu])
      have h2 : ν.val z ≠ x := fun h ↦ hzy (by rw [← hinv z, h])
      have h3 : ν.val z ≠ v := fun h ↦ hzv (by rw [← hinv z, h, hfv])
      have h4 : ν.val z ≠ ν.val x := fun h ↦ hzx (by rw [← hinv z, h, hinv x])
      simp [f, hzu, hzx, hzv, hzy, h1, h2, h3, h4, hinv z]
  exact ⟨⟨f, f, hff, hff⟩, hff⟩

omit [Fintype α] in
private lemma augmentPath3_spec [DecidableEq α] {G : SimpleGraph α}
    (ν : Matching α) (u v x : α)
    (huv : u ≠ v) (hfu : ν.val u = u) (hfv : ν.val v = v) (hx : ν.val x ≠ x)
    (hacc : IsAcceptable G ν) (hux_adj : G.Adj u x) (hvy_adj : G.Adj v (ν.val x)) :
    let ν' := augmentPath3 ν u v x huv hfu hfv hx
    IsAcceptable G ν' ∧
    (∀ z, ν'.val z ≠ z ↔ ν.val z ≠ z ∨ z = u ∨ z = v) := by
  have hinv : ∀ z, ν.val (ν.val z) = z := ν.2
  have hxy : x ≠ ν.val x := hx.symm
  have hux : u ≠ x := fun h ↦ hx (by rw [← h, hfu])
  have hvx : v ≠ x := fun h ↦ hx (by rw [← h, hfv])
  have huy : u ≠ ν.val x := fun h ↦ hux (by rw [← hinv x, ← h, hfu])
  have hvy : v ≠ ν.val x := fun h ↦ hvx (by rw [← hinv x, ← h, hfv])
  dsimp only
  constructor
  · intro z
    by_cases hzu : z = u
    · subst hzu; right; simp [augmentPath3, hux_adj]
    by_cases hzx : z = x
    · subst hzx; right; simp [augmentPath3, hux.symm, hux_adj.symm]
    by_cases hzv : z = v
    · subst hzv; right; simp [augmentPath3, huv.symm, hvx, hvy_adj]
    by_cases hzy : z = ν.val x
    · subst hzy; right; simp [augmentPath3, huy.symm, hxy.symm, hvy.symm, hvy_adj.symm]
    · simp only [augmentPath3, Equiv.coe_fn_mk, if_neg hzu, if_neg hzx, if_neg hzv, if_neg hzy]
      exact hacc z
  · intro z
    by_cases hzu : z = u
    · subst hzu; simp [augmentPath3, hux.symm]
    by_cases hzx : z = x
    · subst hzx; simp [augmentPath3, hux, hux.symm, hx]
    by_cases hzv : z = v
    · subst hzv; simp [augmentPath3, huv.symm, hvx, hvy.symm]
    by_cases hzy : z = ν.val x
    · subst hzy
      have hy_m : ν.val (ν.val x) ≠ ν.val x := by rw [hinv x]; exact hxy
      simp [augmentPath3, huy.symm, hxy.symm, hvy, hvy.symm, hy_m]
    · simp [augmentPath3, hzu, hzx, hzv, hzy]

omit [Fintype α] in
private lemma two_dvd_card_moved_on [DecidableEq α] (ν : Matching α) (S : Finset α)
    (hsupp : ∀ x, ν.val x ≠ x → x ∈ S) :
    2 ∣ (S.filter fun x ↦ ν.val x ≠ x).card := by
  let M := S.filter fun x ↦ ν.val x ≠ x
  suffices ∀ n (T : Finset α), T.card = n →
      (∀ x ∈ T, ν.val x ∈ T) → (∀ x ∈ T, ν.val x ≠ x) → 2 ∣ T.card by
    refine this M.card M rfl ?_ (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    intro x hx
    have hxm : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
    have hmy : ν.val (ν.val x) ≠ ν.val x := by rw [ν.2 x]; exact hxm.symm
    exact Finset.mem_filter.mpr ⟨hsupp (ν.val x) hmy, hmy⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hinv hne
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · let b := ν.val a
      have hb : b ∈ T := hinv a ha
      have hab : a ≠ b := (hne a ha).symm
      let T' := (T.erase a).erase b
      have hb' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have hT'_card : T'.card = n - 2 := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hcard]; omega
      have hle2 : 2 ≤ n := by
        have h1 := Finset.card_erase_of_mem ha
        have h2 := Finset.card_pos.mpr ⟨b, hb'⟩
        omega
      have h2' : 2 ∣ T'.card := ih (n - 2) (by omega) T' hT'_card
        (fun z hz ↦ by
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hz2.1 ?_, Finset.mem_erase.mpr ⟨fun heq ↦ hz1.1 ?_, hinv z hz2.2⟩⟩
          · have := congrArg ν.val heq; rw [ν.2 z, ν.2 a] at this; exact this
          · have := congrArg ν.val heq; rw [ν.2 z] at this; exact this)
        (fun z hz ↦ hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      obtain ⟨q, hq⟩ := h2'
      exact ⟨q + 1, by omega⟩

/-- Maximum-cardinality acceptable matching supported inside `S`. -/
private lemma exists_max_matching_on [DecidableEq α] (G : SimpleGraph α) (S : Finset α) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x → x ∈ S) ∧
      ∀ ν' : Matching α, IsAcceptable G ν' → (∀ x, ν'.val x ≠ x → x ∈ S) →
        (S.filter fun x ↦ ν'.val x ≠ x).card ≤ (S.filter fun x ↦ ν.val x ≠ x).card := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ ν : Matching α, IsAcceptable G ν ∧
    (∀ x, ν.val x ≠ x → x ∈ S) ∧ (S.filter fun x ↦ ν.val x ≠ x).card = m
  have hP0 : P 0 := ⟨emptyMatching α, isAcceptable_emptyMatching G,
    fun _ h ↦ absurd rfl h, by simp [emptyMatching]⟩
  let m0 := Nat.findGreatest P S.card
  have hm0 : P m0 := Nat.findGreatest_spec (Nat.zero_le S.card) hP0
  obtain ⟨ν, hacc, hsupp, hcard⟩ := hm0
  refine ⟨ν, hacc, hsupp, fun ν' hacc' hsupp' ↦ ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (Finset.card_le_card (Finset.filter_subset _ _))
    ⟨ν', hacc', hsupp', rfl⟩

/-- **Dirac's perfect matching theorem for induced subgraphs.**
Every even subset `S` with `|S| / 2 ≤ d_{G[S]}(u)` for every `u ∈ S` admits a perfect matching
in `G[S]`. -/
theorem exists_pm_of_minDeg_half [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {S : Finset α} (heven : 2 ∣ S.card)
    (hmin : ∀ u ∈ S, S.card / 2 ≤ (S.filter (G.Adj u)).card) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  obtain ⟨ν, hacc, hsupp, hmax⟩ := exists_max_matching_on G S
  let M := S.filter fun x ↦ ν.val x ≠ x
  let U := S.filter fun x ↦ ν.val x = x
  have hMU : M.card + U.card = S.card := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ ν.val x = x)
    have hM_eq : M = S.filter fun x ↦ ¬ν.val x = x := by ext; simp [M]
    change U.card + (S.filter fun x ↦ ¬ν.val x = x).card = S.card at this
    rw [hM_eq]; omega
  by_cases hU0 : U.card = 0
  · refine ⟨ν, hacc, fun x ↦ ⟨hsupp x, fun hxS ↦ ?_⟩⟩
    intro hfix
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxS, hfix⟩
    have := Finset.card_pos.mpr ⟨x, hxU⟩
    omega
  · exfalso
    have hM_even : 2 ∣ M.card := two_dvd_card_moved_on ν S hsupp
    have hU_even : 2 ∣ U.card := by
      obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hM_even; exact ⟨a - b, by omega⟩
    have hU_ge2 : 2 ≤ U.card := by obtain ⟨q, hq⟩ := hU_even; omega
    obtain ⟨u, huU, v, hvU, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    have hfu : ν.val u = u := (Finset.mem_filter.mp huU).2
    have hvS : v ∈ S := (Finset.mem_filter.mp hvU).1
    have hfv : ν.val v = v := (Finset.mem_filter.mp hvU).2
    have hno_U : ∀ a ∈ U, ∀ b ∈ U, ¬G.Adj a b := by
      intro a haU b hbU hab
      have hfa : ν.val a = a := (Finset.mem_filter.mp haU).2
      have hfb : ν.val b = b := (Finset.mem_filter.mp hbU).2
      have hdisj : ∀ z, (mkEdge4 a b).val z ≠ z → ν.val z = z := by
        intro z hz
        by_cases h1 : z = a; · rw [h1]; exact hfa
        by_cases h2 : z = b; · rw [h2]; exact hfb
        exfalso; exact hz (Equiv.swap_apply_of_ne_of_ne h1 h2)
      let ν' := unionDisjoint ν (mkEdge4 a b) hdisj
      have hacc' := isAcceptable_unionDisjoint hdisj hacc (isAcceptable_mkEdge4 hab)
      have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
        intro z hz
        by_cases hm : ν.val z ≠ z
        · exact hsupp z hm
        · push_neg at hm
          rw [unionDisjoint_apply_of_fixed hdisj hm] at hz
          by_cases h1 : z = a; · rw [h1]; exact (Finset.mem_filter.mp haU).1
          by_cases h2 : z = b; · rw [h2]; exact (Finset.mem_filter.mp hbU).1
          exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
      have hgt : M.card < (S.filter fun z ↦ ν'.val z ≠ z).card := by
        refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
        · have hzM := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨hzM.1, ?_⟩
          rw [unionDisjoint_apply_of_moved hdisj hzM.2]; exact hzM.2
        · have ha_in : a ∈ S.filter fun z ↦ ν'.val z ≠ z := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haU).1, ?_⟩
            rw [unionDisjoint_apply_of_fixed hdisj hfa, mkEdge4, Equiv.swap_apply_left]
            exact (G.ne_of_adj hab).symm
          exact (Finset.mem_filter.mp (hsub ha_in)).2 hfa
      have hmax' : (S.filter fun z ↦ ν'.val z ≠ z).card ≤ M.card := hmax ν' hacc' hsupp'
      omega
    let Nu := S.filter (G.Adj u)
    let Nv := S.filter (G.Adj v)
    have hNu_sub : Nu ⊆ M := fun x hx ↦ by
      have hxS := (Finset.mem_filter.mp hx).1
      have hux := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxS, fun hfx ↦ hno_U u huU x (Finset.mem_filter.mpr ⟨hxS, hfx⟩) hux⟩
    have hNv_sub : Nv ⊆ M := fun x hx ↦ by
      have hxS := (Finset.mem_filter.mp hx).1
      have hvx := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxS, fun hfx ↦ hno_U v hvU x (Finset.mem_filter.mpr ⟨hxS, hfx⟩) hvx⟩
    have himg_sub : Nu.image ν.val ⊆ M \ Nv := by
      intro y hy
      obtain ⟨x, hxNu, rfl⟩ := Finset.mem_image.mp hy
      have hxM : x ∈ M := hNu_sub hxNu
      have hx_moved : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
      have hux_adj : G.Adj u x := (Finset.mem_filter.mp hxNu).2
      have hy_moved : ν.val (ν.val x) ≠ ν.val x := by rw [ν.2 x]; exact hx_moved.symm
      have hyM : ν.val x ∈ M := Finset.mem_filter.mpr ⟨hsupp (ν.val x) hy_moved, hy_moved⟩
      refine Finset.mem_sdiff.mpr ⟨hyM, fun hyNv ↦ ?_⟩
      have hvy_adj : G.Adj v (ν.val x) := (Finset.mem_filter.mp hyNv).2
      obtain ⟨hacc', hmov'⟩ := augmentPath3_spec ν u v x huv hfu hfv hx_moved hacc hux_adj hvy_adj
      let ν' := augmentPath3 ν u v x huv hfu hfv hx_moved
      have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
        intro z hz
        rcases (hmov' z).mp hz with hm | rfl | rfl
        · exact hsupp z hm
        · exact huS
        · exact hvS
      have hgt : M.card < (S.filter fun z ↦ ν'.val z ≠ z).card := by
        refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
        · have hzM := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzM.1, (hmov' z).mpr (Or.inl hzM.2)⟩
        · have hu_in : u ∈ S.filter fun z ↦ ν'.val z ≠ z :=
            Finset.mem_filter.mpr ⟨huS, (hmov' u).mpr (Or.inr (Or.inl rfl))⟩
          exact (Finset.mem_filter.mp (hsub hu_in)).2 hfu
      have hmax' : (S.filter fun z ↦ ν'.val z ≠ z).card ≤ M.card := hmax ν' hacc' hsupp'
      omega
    have hcard_img : (Nu.image ν.val).card = Nu.card :=
      Finset.card_image_of_injective Nu ν.val.injective
    have hcard_sdiff : (M \ Nv).card = M.card - Nv.card := Finset.card_sdiff_of_subset hNv_sub
    have hle := Finset.card_le_card himg_sub
    rw [hcard_img, hcard_sdiff] at hle
    have h1 : S.card / 2 ≤ Nu.card := hmin u huS
    have h2 : S.card / 2 ≤ Nv.card := hmin v hvS
    have hNv_le_M : Nv.card ≤ M.card := Finset.card_le_card hNv_sub
    obtain ⟨m, hm⟩ := heven
    omega

/-- **Even-order `|V| - 4` perfect matching lemma (`|S| ≥ 8`).**
If `|V(G)| - 4 ≤ d_G(v)` for all `v`, then every even subset `S ⊆ V` with `8 ≤ |S|` admits a
perfect matching in `G[S]`. -/
theorem exists_pm_of_minDeg_sub_four [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    {S : Finset α} (heven : 2 ∣ S.card) (hcard : 8 ≤ S.card) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  refine exists_pm_of_minDeg_half heven (fun u huS ↦ ?_)
  have hdeg_S : S.card - 4 ≤ (S.filter (G.Adj u)).card := by
    let nonAdj := Finset.univ.filter fun w ↦ w ≠ u ∧ ¬G.Adj u w
    have hna_card : nonAdj.card ≤ 3 := by
      have hpart : (Finset.univ.filter (G.Adj u)).card + nonAdj.card + 1 = Fintype.card α := by
        have h1 := Finset.filter_card_add_filter_neg_card_eq_card
          (s := (Finset.univ.erase u : Finset α)) (p := G.Adj u)
        have heq1 : (Finset.univ.erase u).filter (G.Adj u) = Finset.univ.filter (G.Adj u) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
        have heq2 : (Finset.univ.erase u).filter (fun w ↦ ¬G.Adj u w) = nonAdj := by
          ext w; simp [nonAdj]
        rw [heq1, heq2, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
        omega
      have hdu : G.degree u = (Finset.univ.filter (G.Adj u)).card := by
        rw [SimpleGraph.degree]; congr 1
        ext w; simp [SimpleGraph.mem_neighborFinset]
      have := hmin u
      omega
    have hS_part : (S.filter (G.Adj u)).card + ((S.erase u).filter fun w ↦ ¬G.Adj u w).card + 1 = S.card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S.erase u) (p := G.Adj u)
      have heq1 : (S.erase u).filter (G.Adj u) = S.filter (G.Adj u) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
      rw [heq1, Finset.card_erase_of_mem huS] at h1
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
      omega
    have hsub : (S.erase u).filter (fun w ↦ ¬G.Adj u w) ⊆ nonAdj := fun w hw ↦ by
      have h1 := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_erase.mp h1.1).1, h1.2⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨m, hm⟩ := heven
  omega

omit [Fintype α] in
/-- Helper: two disjoint edges give a perfect matching on 4 distinct vertices. -/
private lemma exists_pm_four4 [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hS : S = {a, b, c, d}) (he1 : G.Adj a b) (he2 : G.Adj c d) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  have hdisj : ∀ x, (mkEdge4 c d).val x ≠ x → (mkEdge4 a b).val x = x := by
    intro x hx
    by_cases h1 : x = c; · subst h1; exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
    by_cases h2 : x = d; · subst h2; exact Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm
    exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne h1 h2)
  refine ⟨unionDisjoint (mkEdge4 a b) (mkEdge4 c d) hdisj,
    isAcceptable_unionDisjoint hdisj (isAcceptable_mkEdge4 he1) (isAcceptable_mkEdge4 he2), fun x ↦ ?_⟩
  rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : x = a
  · rw [h1]
    have hm : (mkEdge4 a b).val a ≠ a := by simp [mkEdge4, hab.symm]
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hm⟩
  by_cases h2 : x = b
  · rw [h2]
    have hm : (mkEdge4 a b).val b ≠ b := by simp [mkEdge4, hab]
    rw [unionDisjoint_apply_of_moved hdisj hm]; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hm⟩
  have hfix1 : (mkEdge4 a b).val x = x := Equiv.swap_apply_of_ne_of_ne h1 h2
  rw [unionDisjoint_apply_of_fixed hdisj hfix1]
  by_cases h3 : x = c
  · rw [h3]; simp [mkEdge4, hcd.symm]
  by_cases h4 : x = d
  · rw [h4]; simp [mkEdge4, hcd]
  have hfix2 : (mkEdge4 c d).val x = x := Equiv.swap_apply_of_ne_of_ne h3 h4
  simp [hfix2, h1, h2, h3, h4]

omit [Fintype α] in
/-- Helper: three pairwise disjoint edges give a perfect matching on 6 distinct vertices. -/
private lemma exists_pm_six4 [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} {a1 b1 a2 b2 a3 b3 : α}
    (h12 : a1 ≠ b1) (h13 : a1 ≠ a2) (h14 : a1 ≠ b2) (h15 : a1 ≠ a3) (h16 : a1 ≠ b3)
    (h23 : b1 ≠ a2) (h24 : b1 ≠ b2) (h25 : b1 ≠ a3) (h26 : b1 ≠ b3)
    (h34 : a2 ≠ b2) (h35 : a2 ≠ a3) (h36 : a2 ≠ b3) (h45 : b2 ≠ a3) (h46 : b2 ≠ b3) (h56 : a3 ≠ b3)
    (hS : S = {a1, b1, a2, b2, a3, b3})
    (he1 : G.Adj a1 b1) (he2 : G.Adj a2 b2) (he3 : G.Adj a3 b3) :
    ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  obtain ⟨ν12, hacc12, hsupp12⟩ := exists_pm_four4 (S := {a1, b1, a2, b2})
    h12 h13 h14 h23 h24 h34 rfl he1 he2
  have hdisj : ∀ x, (mkEdge4 a3 b3).val x ≠ x → ν12.val x = x := by
    intro x hx
    by_contra hm
    have hx4 := (hsupp12 x).mp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · exact hx (Equiv.swap_apply_of_ne_of_ne h15 h16)
    · exact hx (Equiv.swap_apply_of_ne_of_ne h25 h26)
    · exact hx (Equiv.swap_apply_of_ne_of_ne h35 h36)
    · exact hx (Equiv.swap_apply_of_ne_of_ne h45 h46)
  refine ⟨unionDisjoint ν12 (mkEdge4 a3 b3) hdisj,
    isAcceptable_unionDisjoint hdisj hacc12 (isAcceptable_mkEdge4 he3), fun x ↦ ?_⟩
  rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hm : ν12.val x ≠ x
  · rw [unionDisjoint_apply_of_moved hdisj hm]
    have hx4 := (hsupp12 x).mp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    exact ⟨fun _ ↦ by tauto, fun _ ↦ hm⟩
  · push_neg at hm
    rw [unionDisjoint_apply_of_fixed hdisj hm]
    have hx4 : x ≠ a1 ∧ x ≠ b1 ∧ x ≠ a2 ∧ x ≠ b2 := by
      have hn : x ∉ ({a1, b1, a2, b2} : Finset α) := fun h ↦ ((hsupp12 x).mpr h) hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; tauto
    by_cases h5 : x = a3
    · rw [h5]; simp [mkEdge4, h56.symm]
    by_cases h6 : x = b3
    · rw [h6]; simp [mkEdge4, h56]
    have hfix : (mkEdge4 a3 b3).val x = x := Equiv.swap_apply_of_ne_of_ne h5 h6
    simp [hfix, hx4.1, hx4.2.1, hx4.2.2.1, hx4.2.2.2, h5, h6]

private lemma four_graph_prop_exhaust (ab ac ad bc bd cd : Prop)
    (pm1 : ¬(ab ∧ cd)) (pm2 : ¬(ac ∧ bd)) (pm3 : ¬(ad ∧ bc))
    (i1 : ¬(¬ab ∧ ¬bc ∧ ¬ac)) (i2 : ¬(¬ab ∧ ¬bd ∧ ¬ad))
    (i3 : ¬(¬ac ∧ ¬cd ∧ ¬ad)) (i4 : ¬(¬bc ∧ ¬cd ∧ ¬bd))
    (t1 : ¬(ab ∧ bc ∧ ac ∧ ¬ad ∧ ¬bd ∧ ¬cd))
    (t2 : ¬(ab ∧ bd ∧ ad ∧ ¬ac ∧ ¬bc ∧ ¬cd))
    (t3 : ¬(ac ∧ cd ∧ ad ∧ ¬ab ∧ ¬bc ∧ ¬bd))
    (t4 : ¬(bc ∧ cd ∧ bd ∧ ¬ab ∧ ¬ac ∧ ¬ad)) : False := by
  by_cases hab : ab
  · have hcd : ¬cd := fun h ↦ pm1 ⟨hab, h⟩
    by_cases hbc : bc
    · have had : ¬ad := fun h ↦ pm3 ⟨h, hbc⟩
      by_cases hac : ac
      · have hbd : ¬bd := fun h ↦ pm2 ⟨hac, h⟩
        exact t1 ⟨hab, hbc, hac, had, hbd, hcd⟩
      · exact i3 ⟨hac, hcd, had⟩
    · by_cases hac : ac
      · have hbd : ¬bd := fun h ↦ pm2 ⟨hac, h⟩
        exact i4 ⟨hbc, hcd, hbd⟩
      · by_cases hbd : bd
        · by_cases had : ad
          · exact t2 ⟨hab, hbd, had, hac, hbc, hcd⟩
          · exact i3 ⟨hac, hcd, had⟩
        · exact i4 ⟨hbc, hcd, hbd⟩
  · by_cases hac : ac
    · have hbd : ¬bd := fun h ↦ pm2 ⟨hac, h⟩
      by_cases hcd : cd
      · by_cases had : ad
        · have hbc : ¬bc := fun h ↦ pm3 ⟨had, h⟩
          exact t3 ⟨hac, hcd, had, hab, hbc, hbd⟩
        · exact i2 ⟨hab, hbd, had⟩
      · by_cases had : ad
        · have hbc : ¬bc := fun h ↦ pm3 ⟨had, h⟩
          exact i4 ⟨hbc, hcd, hbd⟩
        · exact i2 ⟨hab, hbd, had⟩
    · by_cases hbc : bc
      · have had : ¬ad := fun h ↦ pm3 ⟨h, hbc⟩
        by_cases hbd : bd
        · by_cases hcd : cd
          · exact t4 ⟨hbc, hcd, hbd, hab, hac, had⟩
          · exact i3 ⟨hac, hcd, had⟩
        · exact i2 ⟨hab, hbd, had⟩
      · exact i1 ⟨hab, hbc, hac⟩

omit [Fintype α] in
/-- **Four-vertex trichotomy.**
Every 4-element subset `S` of a simple graph `G` either admits a perfect matching in `G[S]`,
contains an independent triple, or induces `K_3 ⊔ K_1` (a triangle plus an isolated vertex). -/
theorem even_four_trichotomy [DecidableEq α] {G : SimpleGraph α}
    {S : Finset α} (hcard : S.card = 4) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S)) ∨
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      ¬G.Adj x y ∧ ¬G.Adj y z ∧ ¬G.Adj z x) ∨
    (∃ a b c d : α, S = {a, b, c, d} ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c) := by
  classical
  obtain ⟨a, ha, hS1⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨b, hb, hS2⟩ := Finset.card_eq_succ.mp hS1.2.2
  obtain ⟨c, hc, hS3⟩ := Finset.card_eq_succ.mp hS2.2.2
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hS3.2.2
  have hS_eq : S = {a, b, c, d} := by
    rw [← hS1.2.1, ← hS2.2.1, ← hS3.2.1, hd]
  have hab : a ≠ b := fun h ↦ hS1.1 (by rw [← hS2.2.1, h]; simp)
  have hac : a ≠ c := fun h ↦ hS1.1 (by rw [← hS2.2.1, ← hS3.2.1, h]; simp)
  have had : a ≠ d := fun h ↦ hS1.1 (by rw [← hS2.2.1, ← hS3.2.1, hd, h]; simp)
  have hbc : b ≠ c := fun h ↦ hS2.1 (by rw [← hS3.2.1, h]; simp)
  have hbd : b ≠ d := fun h ↦ hS2.1 (by rw [← hS3.2.1, hd, h]; simp)
  have hcd : c ≠ d := fun h ↦ hS3.1 (by rw [hd, h]; simp)
  have haS : a ∈ S := by rw [hS_eq]; simp
  have hbS : b ∈ S := by rw [hS_eq]; simp
  have hcS : c ∈ S := by rw [hS_eq]; simp
  have hdS : d ∈ S := by rw [hS_eq]; simp
  have hS_acbd : S = {a, c, b, d} := by
    rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_adbc : S = {a, d, b, c} := by
    rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_abdc : S = {a, b, d, c} := by
    rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_acdb : S = {a, c, d, b} := by
    rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_bcda : S = {b, c, d, a} := by
    rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  by_cases pm1 : G.Adj a b ∧ G.Adj c d
  · exact Or.inl (exists_pm_four4 hab hac had hbc hbd hcd hS_eq pm1.1 pm1.2)
  by_cases pm2 : G.Adj a c ∧ G.Adj b d
  · exact Or.inl (exists_pm_four4 hac hab had hbc.symm hcd hbd hS_acbd pm2.1 pm2.2)
  by_cases pm3 : G.Adj a d ∧ G.Adj b c
  · exact Or.inl (exists_pm_four4 had hab hac hbd.symm hcd.symm hbc hS_adbc pm3.1 pm3.2)
  by_cases i1 : ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj a c
  · exact Or.inr (Or.inl ⟨a, haS, b, hbS, c, hcS, hab, hbc, hac.symm, i1.1, i1.2.1, fun h ↦ i1.2.2 h.symm⟩)
  by_cases i2 : ¬G.Adj a b ∧ ¬G.Adj b d ∧ ¬G.Adj a d
  · exact Or.inr (Or.inl ⟨a, haS, b, hbS, d, hdS, hab, hbd, had.symm, i2.1, i2.2.1, fun h ↦ i2.2.2 h.symm⟩)
  by_cases i3 : ¬G.Adj a c ∧ ¬G.Adj c d ∧ ¬G.Adj a d
  · exact Or.inr (Or.inl ⟨a, haS, c, hcS, d, hdS, hac, hcd, had.symm, i3.1, i3.2.1, fun h ↦ i3.2.2 h.symm⟩)
  by_cases i4 : ¬G.Adj b c ∧ ¬G.Adj c d ∧ ¬G.Adj b d
  · exact Or.inr (Or.inl ⟨b, hbS, c, hcS, d, hdS, hbc, hcd, hbd.symm, i4.1, i4.2.1, fun h ↦ i4.2.2 h.symm⟩)
  by_cases t1 : G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d ∧ ¬G.Adj c d
  · exact Or.inr (Or.inr ⟨a, b, c, d, hS_eq, hab, hac, had, hbc, hbd, hcd,
      t1.1, t1.2.1, t1.2.2.1.symm, fun h ↦ t1.2.2.2.1 h.symm, fun h ↦ t1.2.2.2.2.1 h.symm, fun h ↦ t1.2.2.2.2.2 h.symm⟩)
  by_cases t2 : G.Adj a b ∧ G.Adj b d ∧ G.Adj a d ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧ ¬G.Adj c d
  · exact Or.inr (Or.inr ⟨a, b, d, c, hS_abdc,
      hab, had, hac, hbd, hbc, hcd.symm,
      t2.1, t2.2.1, t2.2.2.1.symm, fun h ↦ t2.2.2.2.1 h.symm, fun h ↦ t2.2.2.2.2.1 h.symm, t2.2.2.2.2.2⟩)
  by_cases t3 : G.Adj a c ∧ G.Adj c d ∧ G.Adj a d ∧ ¬G.Adj a b ∧ ¬G.Adj b c ∧ ¬G.Adj b d
  · exact Or.inr (Or.inr ⟨a, c, d, b, hS_acdb,
      hac, had, hab, hcd, hbc.symm, hbd.symm,
      t3.1, t3.2.1, t3.2.2.1.symm, fun h ↦ t3.2.2.2.1 h.symm, t3.2.2.2.2.1, t3.2.2.2.2.2⟩)
  by_cases t4 : G.Adj b c ∧ G.Adj c d ∧ G.Adj b d ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj a d
  · exact Or.inr (Or.inr ⟨b, c, d, a, hS_bcda,
      hbc, hbd, hab.symm, hcd, hac.symm, had.symm,
      t4.1, t4.2.1, t4.2.2.1.symm, t4.2.2.2.1, t4.2.2.2.2.1, t4.2.2.2.2.2⟩)
  exact False.elim (four_graph_prop_exhaust (G.Adj a b) (G.Adj a c) (G.Adj a d)
    (G.Adj b c) (G.Adj b d) (G.Adj c d) pm1 pm2 pm3 i1 i2 i3 i4 t1 t2 t3 t4)

/-- **Six-vertex minimum-degree-2 trichotomy.**
Every 6-element subset `S` with `2 ≤ d_{G[S]}(u)` for all `u ∈ S` either:
1. admits a perfect matching in `G[S]`, or
2. partitions as `S = A ⊔ B` with `|B| ≤ |A|`, `A` independent, and `B` complete to `A`
   (specifically `|A| = 4`, `|B| = 2`), or
3. induces `K_3 ⊔ K_3` (two disjoint triangles with no edges between them). -/
theorem even_six_minDeg_two_trichotomy [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {S : Finset α} (hcard : S.card = 6)
    (hmin : ∀ u ∈ S, 2 ≤ (S.filter (G.Adj u)).card) :
    (∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S)) ∨
    (∃ A B : Finset α, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧ B.card ≤ A.card ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧ (∀ b ∈ B, ∀ a ∈ A, G.Adj b a)) ∨
    (∃ a b c x y z : α, S = {a, b, c, x, y, z} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
      ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
      ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) := by
  obtain ⟨ν, hacc, hsupp, hmax⟩ := exists_max_matching_on G S
  let M := S.filter fun x ↦ ν.val x ≠ x
  let U := S.filter fun x ↦ ν.val x = x
  have hMU : M.card + U.card = 6 := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun x ↦ ν.val x = x)
    have hM_eq : M = S.filter fun x ↦ ¬ν.val x = x := by ext; simp [M]
    change U.card + (S.filter fun x ↦ ¬ν.val x = x).card = S.card at this
    rw [← hM_eq, hcard] at this; omega
  have hM_even : 2 ∣ M.card := two_dvd_card_moved_on ν S hsupp
  -- Helper: no edge inside U
  have hno_U : ∀ a ∈ U, ∀ b ∈ U, ¬G.Adj a b := by
    intro a haU b hbU hab
    have hfa : ν.val a = a := (Finset.mem_filter.mp haU).2
    have hfb : ν.val b = b := (Finset.mem_filter.mp hbU).2
    have hdisj : ∀ z, (mkEdge4 a b).val z ≠ z → ν.val z = z := by
      intro z hz
      by_cases h1 : z = a; · rw [h1]; exact hfa
      by_cases h2 : z = b; · rw [h2]; exact hfb
      exfalso; exact hz (Equiv.swap_apply_of_ne_of_ne h1 h2)
    let ν' := unionDisjoint ν (mkEdge4 a b) hdisj
    have hacc' := isAcceptable_unionDisjoint hdisj hacc (isAcceptable_mkEdge4 hab)
    have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := by
      intro z hz
      by_cases hm : ν.val z ≠ z
      · exact hsupp z hm
      · push_neg at hm; rw [unionDisjoint_apply_of_fixed hdisj hm] at hz
        by_cases h1 : z = a; · rw [h1]; exact (Finset.mem_filter.mp haU).1
        by_cases h2 : z = b; · rw [h2]; exact (Finset.mem_filter.mp hbU).1
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
    have hgt : M.card < (S.filter fun z ↦ ν'.val z ≠ z).card := by
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
      · have hzM := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hzM.1, ?_⟩
        rw [unionDisjoint_apply_of_moved hdisj hzM.2]; exact hzM.2
      · have ha_in : a ∈ S.filter fun z ↦ ν'.val z ≠ z := by
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haU).1, ?_⟩
          rw [unionDisjoint_apply_of_fixed hdisj hfa, mkEdge4, Equiv.swap_apply_left]
          exact (G.ne_of_adj hab).symm
        exact (Finset.mem_filter.mp (hsub ha_in)).2 hfa
    have hmax' : (S.filter fun z ↦ ν'.val z ≠ z).card ≤ M.card := hmax ν' hacc' hsupp'
    omega
  -- Helper: no length-3 augmenting path from distinct u, v ∈ U across matched x
  have hno_aug : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ x ∈ M, ¬(G.Adj u x ∧ G.Adj v (ν.val x)) := by
    intro u huU v hvU huv x hxM ⟨hux_adj, hvy_adj⟩
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    have hfu : ν.val u = u := (Finset.mem_filter.mp huU).2
    have hvS : v ∈ S := (Finset.mem_filter.mp hvU).1
    have hfv : ν.val v = v := (Finset.mem_filter.mp hvU).2
    have hx_m : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
    obtain ⟨hacc', hmov'⟩ := augmentPath3_spec ν u v x huv hfu hfv hx_m hacc hux_adj hvy_adj
    let ν' := augmentPath3 ν u v x huv hfu hfv hx_m
    have hsupp' : ∀ z, ν'.val z ≠ z → z ∈ S := fun z hz ↦ by
      rcases (hmov' z).mp hz with hm | rfl | rfl
      · exact hsupp z hm
      · exact huS
      · exact hvS
    have hgt : M.card < (S.filter fun z ↦ ν'.val z ≠ z).card := by
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
      · have hzM := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzM.1, (hmov' z).mpr (Or.inl hzM.2)⟩
      · have hu_in : u ∈ S.filter fun z ↦ ν'.val z ≠ z :=
          Finset.mem_filter.mpr ⟨huS, (hmov' u).mpr (Or.inr (Or.inl rfl))⟩
        exact (Finset.mem_filter.mp (hsub hu_in)).2 hfu
    have hmax' : (S.filter fun z ↦ ν'.val z ≠ z).card ≤ M.card := hmax ν' hacc' hsupp'
    omega
  -- Case split on M.card ∈ {0, 2, 4, 6}
  by_cases hM6 : M.card = 6
  · left
    refine ⟨ν, hacc, fun x ↦ ⟨hsupp x, fun hxS ↦ ?_⟩⟩
    intro hfix
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxS, hfix⟩
    have := Finset.card_pos.mpr ⟨x, hxU⟩
    omega
  by_cases hM0 : M.card = 0
  · exfalso
    obtain ⟨u, huU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hmin u huS; omega : 0 < (S.filter (G.Adj u)).card)
    have hwS := (Finset.mem_filter.mp hw).1
    have huw := (Finset.mem_filter.mp hw).2
    have hfw : ν.val w = w := by
      by_contra hwm
      have hwM : w ∈ M := Finset.mem_filter.mpr ⟨hwS, hwm⟩
      have := Finset.card_pos.mpr ⟨w, hwM⟩
      omega
    exact hno_U u huU w (Finset.mem_filter.mpr ⟨hwS, hfw⟩) huw
  by_cases hM2 : M.card = 2
  · exfalso
    obtain ⟨u, huU, v, hvU, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    have hvS : v ∈ S := (Finset.mem_filter.mp hvU).1
    have hNu_sub : S.filter (G.Adj u) ⊆ M := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, fun hfx ↦
        hno_U u huU x (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hfx⟩) (Finset.mem_filter.mp hx).2⟩
    have hNv_sub : S.filter (G.Adj v) ⊆ M := fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, fun hfx ↦
        hno_U v hvU x (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hfx⟩) (Finset.mem_filter.mp hx).2⟩
    have hNu_eq : S.filter (G.Adj u) = M := Finset.eq_of_subset_of_card_le hNu_sub (by have := hmin u huS; omega)
    have hNv_eq : S.filter (G.Adj v) = M := Finset.eq_of_subset_of_card_le hNv_sub (by have := hmin v hvS; omega)
    obtain ⟨x, hxM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hx_m : ν.val x ≠ x := (Finset.mem_filter.mp hxM).2
    have hyM : ν.val x ∈ M := Finset.mem_filter.mpr
      ⟨hsupp (ν.val x) (by rw [ν.2 x]; exact hx_m.symm), by rw [ν.2 x]; exact hx_m.symm⟩
    have hux : G.Adj u x := (Finset.mem_filter.mp (hNu_eq.symm ▸ hxM)).2
    have hvy : G.Adj v (ν.val x) := (Finset.mem_filter.mp (hNv_eq.symm ▸ hyM)).2
    exact hno_aug u huU v hvU huv x hxM ⟨hux, hvy⟩
  -- Remaining case: M.card = 4, U.card = 2
  have hM4 : M.card = 4 := by obtain ⟨q, hq⟩ := hM_even; omega
  have hU2 : U.card = 2 := by omega
  obtain ⟨u, v, huv, hU_eq⟩ := Finset.card_eq_two.mp hU2
  have huU : u ∈ U := by rw [hU_eq]; simp
  have hvU : v ∈ U := by rw [hU_eq]; simp
  have huS : u ∈ S := (Finset.mem_filter.mp huU).1
  have hvS : v ∈ S := (Finset.mem_filter.mp hvU).1
  have hfu : ν.val u = u := (Finset.mem_filter.mp huU).2
  have hfv : ν.val v = v := (Finset.mem_filter.mp hvU).2
  have huv_nadj : ¬G.Adj u v := hno_U u huU v hvU
  -- Extract the two matched edges {x1, y1} and {x2, y2} of M
  obtain ⟨x1, hx1M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  let y1 := ν.val x1
  have hx1_m : y1 ≠ x1 := (Finset.mem_filter.mp hx1M).2
  have hx1y1 : x1 ≠ y1 := hx1_m.symm
  have hy1M : y1 ∈ M := Finset.mem_filter.mpr
    ⟨hsupp y1 (by dsimp [y1]; rw [ν.2 x1]; exact hx1y1), by dsimp [y1]; rw [ν.2 x1]; exact hx1y1⟩
  have hM_rem_card : ((M.erase x1).erase y1).card = 2 := by
    have hy1' : y1 ∈ M.erase x1 := Finset.mem_erase.mpr ⟨hx1_m, hy1M⟩
    rw [Finset.card_erase_of_mem hy1', Finset.card_erase_of_mem hx1M, hM4]
  obtain ⟨x2, hx2_rem⟩ := Finset.card_pos.mp (by omega : 0 < ((M.erase x1).erase y1).card)
  have hx2M : x2 ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2_rem)
  have hx2_ne_y1 : x2 ≠ y1 := (Finset.mem_erase.mp hx2_rem).1
  have hx2_ne_x1 : x2 ≠ x1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx2_rem)).1
  let y2 := ν.val x2
  have hx2_m : y2 ≠ x2 := (Finset.mem_filter.mp hx2M).2
  have hx2y2 : x2 ≠ y2 := hx2_m.symm
  have hy2M : y2 ∈ M := Finset.mem_filter.mpr
    ⟨hsupp y2 (by dsimp [y2]; rw [ν.2 x2]; exact hx2y2), by dsimp [y2]; rw [ν.2 x2]; exact hx2y2⟩
  have hy2_ne_x1 : y2 ≠ x1 := fun h ↦ hx2_ne_y1 (by dsimp [y1, y2] at *; rw [← h, ν.2 x2])
  have hy2_ne_y1 : y2 ≠ y1 := fun h ↦ hx2_ne_x1 (by dsimp [y1, y2] at *; have := congrArg ν.val h; rw [ν.2 x2, ν.2 x1] at this; exact this)
  have hM_eq : M = {x1, y1, x2, y2} := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · by_contra hnot
      have hne1 : z ≠ x1 := fun h ↦ hnot (by simp [h])
      have hne2 : z ≠ y1 := fun h ↦ hnot (by simp [h])
      have hne3 : z ≠ x2 := fun h ↦ hnot (by simp [h])
      have hne4 : z ≠ y2 := fun h ↦ hnot (by simp [h])
      have hz_rem : z ∈ (M.erase x1).erase y1 := Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hz⟩⟩
      have hy2_rem : y2 ∈ (M.erase x1).erase y1 := Finset.mem_erase.mpr ⟨hy2_ne_y1, Finset.mem_erase.mpr ⟨hy2_ne_x1, hy2M⟩⟩
      have h3sub : ({z, x2, y2} : Finset α) ⊆ (M.erase x1).erase y1 := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3c : ({z, x2, y2} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx2y2]
        simp [hne3, hne4]
      have := Finset.card_le_card h3sub
      omega
    · have h4c : ({x1, y1, x2, y2} : Finset α).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hx2y2]
        · simp [hx2_ne_y1.symm, hy2_ne_y1.symm]
        · simp [hx1y1, hx2_ne_x1.symm, hy2_ne_x1.symm]
      rw [h4c, hM4]
  have hS_eq : S = {u, v, x1, y1, x2, y2} := by
    ext z
    constructor
    · intro hzS
      by_cases hmz : ν.val z = z
      · have : z ∈ U := Finset.mem_filter.mpr ⟨hzS, hmz⟩
        rw [hU_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
      · have : z ∈ M := Finset.mem_filter.mpr ⟨hzS, hmz⟩
        rw [hM_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact huS
      · exact hvS
      · exact (Finset.mem_filter.mp hx1M).1
      · exact (Finset.mem_filter.mp hy1M).1
      · exact (Finset.mem_filter.mp hx2M).1
      · exact (Finset.mem_filter.mp hy2M).1
  -- All 6 vertices are pairwise distinct
  have hu_ne_M : ∀ z ∈ M, u ≠ z := fun z hz h ↦ (Finset.mem_filter.mp hz).2 (by rw [← h, hfu])
  have hv_ne_M : ∀ z ∈ M, v ≠ z := fun z hz h ↦ (Finset.mem_filter.mp hz).2 (by rw [← h, hfv])
  have hux1 : u ≠ x1 := hu_ne_M x1 hx1M
  have huy1 : u ≠ y1 := hu_ne_M y1 hy1M
  have hux2 : u ≠ x2 := hu_ne_M x2 hx2M
  have huy2 : u ≠ y2 := hu_ne_M y2 hy2M
  have hvx1 : v ≠ x1 := hv_ne_M x1 hx1M
  have hvy1 : v ≠ y1 := hv_ne_M y1 hy1M
  have hvx2 : v ≠ x2 := hv_ne_M x2 hx2M
  have hvy2 : v ≠ y2 := hv_ne_M y2 hy2M
  have he1 : G.Adj x1 y1 := (hacc x1).resolve_left hx1_m
  have he2 : G.Adj x2 y2 := (hacc x2).resolve_left hx2_m
  -- Neighborhoods of u and v lie inside M = {x1, y1, x2, y2}
  have hNu_sub : S.filter (G.Adj u) ⊆ M := fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, fun hfz ↦
      hno_U u huU z (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hfz⟩) (Finset.mem_filter.mp hz).2⟩
  have hNv_sub : S.filter (G.Adj v) ⊆ M := fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, fun hfz ↦
      hno_U v hvU z (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hfz⟩) (Finset.mem_filter.mp hz).2⟩
  have hdeg_u : 2 ≤ (M.filter (G.Adj u)).card := by
    have : S.filter (G.Adj u) ⊆ M.filter (G.Adj u) := fun z hz ↦
      Finset.mem_filter.mpr ⟨hNu_sub hz, (Finset.mem_filter.mp hz).2⟩
    have := Finset.card_le_card this; have := hmin u huS; omega
  have hdeg_v : 2 ≤ (M.filter (G.Adj v)).card := by
    have : S.filter (G.Adj v) ⊆ M.filter (G.Adj v) := fun z hz ↦
      Finset.mem_filter.mpr ⟨hNv_sub hz, (Finset.mem_filter.mp hz).2⟩
    have := Finset.card_le_card this; have := hmin v hvS; omega
  -- Helper for 6-vertex PM construction given a permutation of {u,v,x1,y1,x2,y2}
  have haug1 : ¬(G.Adj u x1 ∧ G.Adj v y1) := hno_aug u huU v hvU huv x1 hx1M
  have haug2 : ¬(G.Adj u y1 ∧ G.Adj v x1) := by
    have := hno_aug u huU v hvU huv y1 hy1M; dsimp [y1] at this; rw [ν.2 x1] at this; exact this
  have haug3 : ¬(G.Adj u x2 ∧ G.Adj v y2) := hno_aug u huU v hvU huv x2 hx2M
  have haug4 : ¬(G.Adj u y2 ∧ G.Adj v x2) := by
    have := hno_aug u huU v hvU huv y2 hy2M; dsimp [y2] at this; rw [ν.2 x2] at this; exact this
  -- Count incidences on M = {x1, y1, x2, y2} via Finset.card_filter + Finset.sum_insert
  have hcount : ∀ w, (M.filter (G.Adj w)).card =
      (if G.Adj w x1 then 1 else 0) + (if G.Adj w y1 then 1 else 0) +
      (if G.Adj w x2 then 1 else 0) + (if G.Adj w y2 then 1 else 0) := by
    intro w
    rw [Finset.card_filter, hM_eq,
      Finset.sum_insert (by simp [hx1y1, hx2_ne_x1.symm, hy2_ne_x1.symm]),
      Finset.sum_insert (by simp [hx2_ne_y1.symm, hy2_ne_y1.symm]),
      Finset.sum_insert (by simp [hx2y2]),
      Finset.sum_singleton]
    omega
  have hcu := hcount u
  have hcv := hcount v
  -- Helper for Type A+A: given b1 ∈ {x1,y1} and b2 ∈ {x2,y2} (with mates a1, a2) where u,v adj b1,b2
  -- and u,v non-adj a1,a2, produce either PM or independent 4-set {u,v,a1,a2} complete to {b1,b2}!
  have hcase_AA : ∀ (b1 a1 b2 a2 : α),
      ({b1, a1} : Finset α) = {x1, y1} → ({b2, a2} : Finset α) = {x2, y2} →
      b1 ≠ a1 → b2 ≠ a2 →
      G.Adj u b1 → G.Adj v b1 → ¬G.Adj u a1 → ¬G.Adj v a1 →
      G.Adj u b2 → G.Adj v b2 → ¬G.Adj u a2 → ¬G.Adj v a2 →
      (∃ ν' : Matching α, IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z ↔ z ∈ S)) ∨
      (∃ A B : Finset α, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧ B.card ≤ A.card ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧ (∀ b ∈ B, ∀ a ∈ A, G.Adj b a)) := by
    intro b1 a1 b2 a2 hp1 hp2 hba1 hba2 hub1 hvb1 hua1 hva1 hub2 hvb2 hua2 hva2
    have hb1M : b1 ∈ M := by
      have : b1 ∈ ({x1, y1} : Finset α) := by rw [← hp1]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have ha1M : a1 ∈ M := by
      have : a1 ∈ ({x1, y1} : Finset α) := by rw [← hp1]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hb2M : b2 ∈ M := by
      have : b2 ∈ ({x2, y2} : Finset α) := by rw [← hp2]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have ha2M : a2 ∈ M := by
      have : a2 ∈ ({x2, y2} : Finset α) := by rw [← hp2]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hdisj12 : ∀ p ∈ ({b1, a1} : Finset α), ∀ q ∈ ({b2, a2} : Finset α), p ≠ q := by
      intro p hp q hq
      rw [hp1] at hp; rw [hp2] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact hx2_ne_x1.symm
      · exact hy2_ne_x1.symm
      · exact hx2_ne_y1.symm
      · exact hy2_ne_y1.symm
    have hS_perm : S = {u, b1, v, b2, a1, a2} := by
      rw [hS_eq]; ext z
      have h1 : z ∈ ({b1, a1} : Finset α) ↔ z ∈ ({x1, y1} : Finset α) := by rw [hp1]
      have h2 : z ∈ ({b2, a2} : Finset α) ↔ z ∈ ({x2, y2} : Finset α) := by rw [hp2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      constructor
      · rintro (rfl | rfl | h | h | h | h)
        · simp
        · simp
        · rcases h1.mpr (Or.inl h) with rfl | rfl <;> simp
        · rcases h1.mpr (Or.inr h) with rfl | rfl <;> simp
        · rcases h2.mpr (Or.inl h) with rfl | rfl <;> simp
        · rcases h2.mpr (Or.inr h) with rfl | rfl <;> simp
      · rintro (rfl | h | rfl | h | h | h)
        · simp
        · rcases h1.mp (Or.inl h) with rfl | rfl <;> simp
        · simp
        · rcases h2.mp (Or.inl h) with rfl | rfl <;> simp
        · rcases h1.mp (Or.inr h) with rfl | rfl <;> simp
        · rcases h2.mp (Or.inr h) with rfl | rfl <;> simp
    by_cases ha12 : G.Adj a1 a2
    · left
      exact exists_pm_six4 (hu_ne_M b1 hb1M) huv (hu_ne_M b2 hb2M) (hu_ne_M a1 ha1M) (hu_ne_M a2 ha2M)
        (hv_ne_M b1 hb1M).symm (hdisj12 b1 (by simp) b2 (by simp)) hba1 (hdisj12 b1 (by simp) a2 (by simp))
        (hv_ne_M b2 hb2M) (hv_ne_M a1 ha1M) (hv_ne_M a2 ha2M)
        (hdisj12 a1 (by simp) b2 (by simp)).symm hba2 (hdisj12 a1 (by simp) a2 (by simp))
        hS_perm hub1 hvb2 ha12
    · right
      let A : Finset α := {u, v, a1, a2}
      let B : Finset α := {b1, b2}
      have hA_sub : A ⊆ S := by
        intro z hz; rw [hS_perm]; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl <;> simp
      have hB_sub : B ⊆ S := by
        intro z hz; rw [hS_perm]; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro z hzA hzB
        simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hzA hzB
        rcases hzA with hA | hA | hA | hA <;> rcases hzB with hB | hB
        · exact hu_ne_M b1 hb1M (hA.symm.trans hB)
        · exact hu_ne_M b2 hb2M (hA.symm.trans hB)
        · exact hv_ne_M b1 hb1M (hA.symm.trans hB)
        · exact hv_ne_M b2 hb2M (hA.symm.trans hB)
        · exact hba1.symm (hA.symm.trans hB)
        · exact hdisj12 a1 (by simp) b2 (by simp) (hA.symm.trans hB)
        · exact hdisj12 b1 (by simp) a2 (by simp) (hB.symm.trans hA)
        · exact hba2.symm (hA.symm.trans hB)
      have hAB_eq : A ∪ B = S := by
        rw [hS_perm]; ext z; simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      have hA_card : A.card = 4 := by
        have h_u_a1 : u ≠ a1 := hu_ne_M a1 ha1M
        have h_u_a2 : u ≠ a2 := hu_ne_M a2 ha2M
        have h_v_a1 : v ≠ a1 := hv_ne_M a1 ha1M
        have h_v_a2 : v ≠ a2 := hv_ne_M a2 ha2M
        have h_a1_a2 : a1 ≠ a2 := hdisj12 a1 (by simp) a2 (by simp)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h_a1_a2]
        · simp [h_v_a1, h_v_a2]
        · simp [huv, h_u_a1, h_u_a2]
      have hB_card : B.card = 2 := Finset.card_pair (hdisj12 b1 (by simp) b2 (by simp))
      have hA_indep : ∀ p ∈ A, ∀ q ∈ A, ¬G.Adj p q := by
        intro p hp q hq
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact G.loopless _
        · exact huv_nadj
        · exact hua1
        · exact hua2
        · exact fun h ↦ huv_nadj h.symm
        · exact G.loopless _
        · exact hva1
        · exact hva2
        · exact fun h ↦ hua1 h.symm
        · exact fun h ↦ hva1 h.symm
        · exact G.loopless _
        · exact ha12
        · exact fun h ↦ hua2 h.symm
        · exact fun h ↦ hva2 h.symm
        · exact fun h ↦ ha12 h.symm
        · exact G.loopless _
      have hBA_adj : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := by
        intro b hb a ha
        have haS : a ∈ S := hA_sub ha
        have hsub_B : S.filter (G.Adj a) ⊆ B := by
          intro w hw
          have hwS := (Finset.mem_filter.mp hw).1
          have haw := (Finset.mem_filter.mp hw).2
          rw [← hAB_eq] at hwS
          rcases Finset.mem_union.mp hwS with hwA | hwB
          · exact absurd haw (hA_indep a ha w hwA)
          · exact hwB
        have heq_B : S.filter (G.Adj a) = B :=
          Finset.eq_of_subset_of_card_le hsub_B (by have := hmin a haS; omega)
        exact ((Finset.mem_filter.mp (heq_B.symm ▸ hb)).2).symm
      exact ⟨A, B, hA_sub, hB_sub, hAB_disj, hAB_eq, by omega, hA_indep, hBA_adj⟩
  -- Helper for Type B+C: u adj {a1,a2} (mate pair 1), v adj {b1,b2} (mate pair 2), no cross adj from u,v
  have hcase_BC : ∀ (u0 v0 p1 q1 p2 q2 : α),
      ({u0, v0} : Finset α) = {u, v} → u0 ≠ v0 →
      ({p1, q1} : Finset α) = {x1, y1} → p1 ≠ q1 → G.Adj p1 q1 →
      ({p2, q2} : Finset α) = {x2, y2} → p2 ≠ q2 → G.Adj p2 q2 →
      G.Adj u0 p1 → G.Adj u0 q1 → ¬G.Adj u0 p2 → ¬G.Adj u0 q2 →
      ¬G.Adj v0 p1 → ¬G.Adj v0 q1 → G.Adj v0 p2 → G.Adj v0 q2 →
      (∃ ν' : Matching α, IsAcceptable G ν' ∧ (∀ z, ν'.val z ≠ z ↔ z ∈ S)) ∨
      (∃ a b c x y z : α, S = {a, b, c, x, y, z} ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
        ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
        ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) := by
    intro u0 v0 p1 q1 p2 q2 huv0 hne_uv hp1 hne1 hadj1 hp2 hne2 hadj2
      hup1 huq1 hup2 huq2 hvp1 hvq1 hvp2 hvq2
    have hdisj_UV_M : ∀ a ∈ ({u0, v0} : Finset α), ∀ b ∈ M, a ≠ b := by
      intro a ha b hb; rw [huv0] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hu_ne_M b hb
      · exact hv_ne_M b hb
    have hp1M : p1 ∈ M := by
      have : p1 ∈ ({x1, y1} : Finset α) := by rw [← hp1]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hq1M : q1 ∈ M := by
      have : q1 ∈ ({x1, y1} : Finset α) := by rw [← hp1]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hp2M : p2 ∈ M := by
      have : p2 ∈ ({x2, y2} : Finset α) := by rw [← hp2]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hq2M : q2 ∈ M := by
      have : q2 ∈ ({x2, y2} : Finset α) := by rw [← hp2]; simp
      rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
    have hdisj12 : ∀ a ∈ ({p1, q1} : Finset α), ∀ b ∈ ({p2, q2} : Finset α), a ≠ b := by
      intro a ha b hb; rw [hp1] at ha; rw [hp2] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hx2_ne_x1.symm
      · exact hy2_ne_x1.symm
      · exact hx2_ne_y1.symm
      · exact hy2_ne_y1.symm
    have huv0_nadj : ¬G.Adj u0 v0 := by
      have hu0 : u0 ∈ ({u, v} : Finset α) := by rw [← huv0]; simp
      have hv0 : v0 ∈ ({u, v} : Finset α) := by rw [← huv0]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0 hv0
      rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
      · exact absurd rfl hne_uv
      · exact huv_nadj
      · exact fun h ↦ huv_nadj h.symm
      · exact absurd rfl hne_uv
    have hS_base : ∀ z, z ∈ S ↔ z = u0 ∨ z = p1 ∨ z = q1 ∨ z = v0 ∨ z = p2 ∨ z = q2 := by
      intro z; rw [hS_eq]
      have h0 : z ∈ ({u0, v0} : Finset α) ↔ z ∈ ({u, v} : Finset α) := by rw [huv0]
      have h1 : z ∈ ({p1, q1} : Finset α) ↔ z ∈ ({x1, y1} : Finset α) := by rw [hp1]
      have h2 : z ∈ ({p2, q2} : Finset α) ↔ z ∈ ({x2, y2} : Finset α) := by rw [hp2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2 ⊢
      constructor
      · rintro (h | h | h | h | h | h)
        · rcases h0.mpr (Or.inl h) with rfl | rfl <;> simp
        · rcases h0.mpr (Or.inr h) with rfl | rfl <;> simp
        · rcases h1.mpr (Or.inl h) with rfl | rfl <;> simp
        · rcases h1.mpr (Or.inr h) with rfl | rfl <;> simp
        · rcases h2.mpr (Or.inl h) with rfl | rfl <;> simp
        · rcases h2.mpr (Or.inr h) with rfl | rfl <;> simp
      · rintro (h | h | h | h | h | h)
        · rcases h0.mp (Or.inl h) with rfl | rfl <;> simp
        · rcases h1.mp (Or.inl h) with rfl | rfl <;> simp
        · rcases h1.mp (Or.inr h) with rfl | rfl <;> simp
        · rcases h0.mp (Or.inr h) with rfl | rfl <;> simp
        · rcases h2.mp (Or.inl h) with rfl | rfl <;> simp
        · rcases h2.mp (Or.inr h) with rfl | rfl <;> simp
    have h_u0_p1 : u0 ≠ p1 := hdisj_UV_M u0 (by simp) p1 hp1M
    have h_u0_q1 : u0 ≠ q1 := hdisj_UV_M u0 (by simp) q1 hq1M
    have h_u0_p2 : u0 ≠ p2 := hdisj_UV_M u0 (by simp) p2 hp2M
    have h_u0_q2 : u0 ≠ q2 := hdisj_UV_M u0 (by simp) q2 hq2M
    have h_v0_p1 : v0 ≠ p1 := hdisj_UV_M v0 (by simp) p1 hp1M
    have h_v0_q1 : v0 ≠ q1 := hdisj_UV_M v0 (by simp) q1 hq1M
    have h_v0_p2 : v0 ≠ p2 := hdisj_UV_M v0 (by simp) p2 hp2M
    have h_v0_q2 : v0 ≠ q2 := hdisj_UV_M v0 (by simp) q2 hq2M
    have h_p1_p2 : p1 ≠ p2 := hdisj12 p1 (by simp) p2 (by simp)
    have h_p1_q2 : p1 ≠ q2 := hdisj12 p1 (by simp) q2 (by simp)
    have h_q1_p2 : q1 ≠ p2 := hdisj12 q1 (by simp) p2 (by simp)
    have h_q1_q2 : q1 ≠ q2 := hdisj12 q1 (by simp) q2 (by simp)
    by_cases e1 : G.Adj p1 p2
    · left
      exact exists_pm_six4 h_u0_q1 h_u0_p1 h_u0_p2 hne_uv h_u0_q2
        hne1.symm h_q1_p2 h_v0_q1.symm h_q1_q2
        h_p1_p2 h_v0_p1.symm h_p1_q2 h_v0_p2.symm hne2 h_v0_q2
        (by ext z; rw [hS_base z]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        huq1 e1 hvq2
    by_cases e2 : G.Adj p1 q2
    · left
      exact exists_pm_six4 h_u0_q1 h_u0_p1 h_u0_q2 hne_uv h_u0_p2
        hne1.symm h_q1_q2 h_v0_q1.symm h_q1_p2
        h_p1_q2 h_v0_p1.symm h_p1_p2 h_v0_q2.symm hne2.symm h_v0_p2
        (by ext z; rw [hS_base z]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        huq1 e2 hvp2
    by_cases e3 : G.Adj q1 p2
    · left
      exact exists_pm_six4 h_u0_p1 h_u0_q1 h_u0_p2 hne_uv h_u0_q2
        hne1 h_p1_p2 h_v0_p1.symm h_p1_q2
        h_q1_p2 h_v0_q1.symm h_q1_q2 h_v0_p2.symm hne2 h_v0_q2
        (by ext z; rw [hS_base z]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        hup1 e3 hvq2
    by_cases e4 : G.Adj q1 q2
    · left
      exact exists_pm_six4 h_u0_p1 h_u0_q1 h_u0_q2 hne_uv h_u0_p2
        hne1 h_p1_q2 h_v0_p1.symm h_p1_p2
        h_q1_q2 h_v0_q1.symm h_q1_p2 h_v0_q2.symm hne2.symm h_v0_p2
        (by ext z; rw [hS_base z]; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        hup1 e4 hvp2
    right
    exact ⟨u0, p1, q1, v0, p2, q2,
      by ext z; rw [hS_base z]; simp only [Finset.mem_insert, Finset.mem_singleton],
      h_u0_p1, h_u0_q1, hne1, h_v0_p2, h_v0_q2, hne2,
      hne_uv, h_u0_p2, h_u0_q2, h_v0_p1.symm, h_p1_p2, h_p1_q2, h_v0_q1.symm, h_q1_p2, h_q1_q2,
      hup1, hadj1, huq1.symm, hvp2, hadj2, hvq2.symm,
      huv0_nadj, hup2, huq2, fun h ↦ hvp1 h.symm, e1, e2, fun h ↦ hvq1 h.symm, e3, e4⟩
  -- Now dispatch the 6 exact incidence patterns forced by hdeg_u, hdeg_v, haug1..haug4!
  by_cases a_ux1 : G.Adj u x1 <;> by_cases a_uy1 : G.Adj u y1 <;>
    by_cases a_vx1 : G.Adj v x1 <;> by_cases a_vy1 : G.Adj v y1
  · exfalso; exact haug1 ⟨a_ux1, a_vy1⟩
  · exfalso; exact haug2 ⟨a_uy1, a_vx1⟩
  · exfalso; exact haug1 ⟨a_ux1, a_vy1⟩
  · have a_vx2 : G.Adj v x2 := by by_contra h; simp [a_vx1, a_vy1, h] at hcv; split_ifs at hcv <;> omega
    have a_vy2 : G.Adj v y2 := by by_contra h; simp [a_vx1, a_vy1, a_vx2, h] at hcv; omega
    have a_ux2 : ¬G.Adj u x2 := fun h ↦ haug3 ⟨h, a_vy2⟩
    have a_uy2 : ¬G.Adj u y2 := fun h ↦ haug4 ⟨h, a_vx2⟩
    rcases hcase_BC u v x1 y1 x2 y2 rfl huv rfl hx1y1 he1 rfl hx2y2 he2
      a_ux1 a_uy1 a_ux2 a_uy2 a_vx1 a_vy1 a_vx2 a_vy2 with hpm | hk33
    · exact Or.inl hpm
    · exact Or.inr (Or.inr hk33)
  · exfalso; exact haug1 ⟨a_ux1, a_vy1⟩
  · by_cases a_ux2 : G.Adj u x2
    · have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
      have a_vx2 : G.Adj v x2 := by by_contra h; simp [a_vx1, a_vy1, h, a_vy2] at hcv; omega
      have a_uy2 : ¬G.Adj u y2 := fun h ↦ haug4 ⟨h, a_vx2⟩
      rcases hcase_AA x1 y1 x2 y2 rfl rfl hx1y1 hx2y2 a_ux1 a_vx1 a_uy1 a_vy1 a_ux2 a_vx2 a_uy2 a_vy2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
      have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
      have a_vy2 : G.Adj v y2 := by by_contra h; simp [a_vx1, a_vy1, a_vx2, h] at hcv; omega
      rcases hcase_AA x1 y1 y2 x2 rfl (Finset.pair_comm y2 x2) hx1y1 hx2y2.symm
        a_ux1 a_vx1 a_uy1 a_vy1 a_uy2 a_vy2 a_ux2 a_vx2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · exfalso; exact haug1 ⟨a_ux1, a_vy1⟩
  · exfalso
    have a_vx2 : G.Adj v x2 := by by_contra h; simp [a_vx1, a_vy1, h] at hcv; split_ifs at hcv <;> omega
    have a_vy2 : G.Adj v y2 := by by_contra h; simp [a_vx1, a_vy1, a_vx2, h] at hcv; omega
    have a_ux2 : ¬G.Adj u x2 := fun h ↦ haug3 ⟨h, a_vy2⟩
    have a_uy2 : ¬G.Adj u y2 := fun h ↦ haug4 ⟨h, a_vx2⟩
    simp [a_ux1, a_uy1, a_ux2, a_uy2] at hcu; omega
  · exfalso; exact haug2 ⟨a_uy1, a_vx1⟩
  · exfalso; exact haug2 ⟨a_uy1, a_vx1⟩
  · by_cases a_ux2 : G.Adj u x2
    · have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
      have a_vx2 : G.Adj v x2 := by by_contra h; simp [a_vx1, a_vy1, h, a_vy2] at hcv; omega
      have a_uy2 : ¬G.Adj u y2 := fun h ↦ haug4 ⟨h, a_vx2⟩
      rcases hcase_AA y1 x1 x2 y2 (Finset.pair_comm y1 x1) rfl hx1y1.symm hx2y2
        a_uy1 a_vy1 a_ux1 a_vx1 a_ux2 a_vx2 a_uy2 a_vy2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
      have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
      have a_vy2 : G.Adj v y2 := by by_contra h; simp [a_vx1, a_vy1, a_vx2, h] at hcv; omega
      rcases hcase_AA y1 x1 y2 x2 (Finset.pair_comm y1 x1) (Finset.pair_comm y2 x2) hx1y1.symm hx2y2.symm
        a_uy1 a_vy1 a_ux1 a_vx1 a_uy2 a_vy2 a_ux2 a_vx2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  · exfalso
    have a_vx2 : G.Adj v x2 := by by_contra h; simp [a_vx1, a_vy1, h] at hcv; split_ifs at hcv <;> omega
    have a_vy2 : G.Adj v y2 := by by_contra h; simp [a_vx1, a_vy1, a_vx2, h] at hcv; omega
    have a_ux2 : ¬G.Adj u x2 := fun h ↦ haug3 ⟨h, a_vy2⟩
    have a_uy2 : ¬G.Adj u y2 := fun h ↦ haug4 ⟨h, a_vx2⟩
    simp [a_ux1, a_uy1, a_ux2, a_uy2] at hcu; omega
  · have a_ux2 : G.Adj u x2 := by by_contra h; simp [a_ux1, a_uy1, h] at hcu; split_ifs at hcu <;> omega
    have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
    have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
    have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
    rcases hcase_BC v u x1 y1 x2 y2 (Finset.pair_comm v u) huv.symm rfl hx1y1 he1 rfl hx2y2 he2
      a_vx1 a_vy1 a_vx2 a_vy2 a_ux1 a_uy1 a_ux2 a_uy2 with hpm | hk33
    · exact Or.inl hpm
    · exact Or.inr (Or.inr hk33)
  · exfalso
    have a_ux2 : G.Adj u x2 := by by_contra h; simp [a_ux1, a_uy1, h] at hcu; split_ifs at hcu <;> omega
    have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
    have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
    have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
    simp [a_vx1, a_vy1, a_vx2, a_vy2] at hcv; omega
  · exfalso
    have a_ux2 : G.Adj u x2 := by by_contra h; simp [a_ux1, a_uy1, h] at hcu; split_ifs at hcu <;> omega
    have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
    have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
    have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
    simp [a_vx1, a_vy1, a_vx2, a_vy2] at hcv; omega
  · exfalso
    have a_ux2 : G.Adj u x2 := by by_contra h; simp [a_ux1, a_uy1, h] at hcu; split_ifs at hcu <;> omega
    have a_uy2 : G.Adj u y2 := by by_contra h; simp [a_ux1, a_uy1, a_ux2, h] at hcu; omega
    have a_vx2 : ¬G.Adj v x2 := fun h ↦ haug4 ⟨a_uy2, h⟩
    have a_vy2 : ¬G.Adj v y2 := fun h ↦ haug3 ⟨a_ux2, h⟩
    simp only [a_vx1, a_vy1, a_vx2, a_vy2, ↓reduceIte] at hcv; omega

/-- Greedy matching covering `B` into an independent set `A` complete to `B` (`|B| ≤ |A|`), such
that every `b ∈ B` strictly prefers its matched partner `ν b ∈ A` to every `ν`-unmatched vertex
`a ∈ A`. -/
private lemma exists_greedy_bipartite_cover4 [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) :
    ∀ (n : ℕ) (A B : Finset α),
      B.card = n → B.card ≤ A.card → Disjoint A B →
      (∀ b ∈ B, ∀ a ∈ A, G.Adj b a) →
      ∃ ν : Matching α, IsAcceptable G ν ∧
        (∀ x, ν.val x ≠ x → x ∈ A ∨ x ∈ B) ∧
        (∀ b ∈ B, ν.val b ∈ A) ∧
        (∀ b ∈ B, ∀ a ∈ A, ν.val a = a → p.rank b (ν.val b) < p.rank b a) := by
  intro n
  induction n with
  | zero =>
    intro A B hB _ _ _
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB
    subst hBe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro A B hB hle hdisj hadj
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a0, ha0, ha0_min⟩ := Finset.exists_min_image A (p.rank b0) hA_ne
    let B' := B.erase b0
    let A' := A.erase a0
    have hB'_card : B'.card = m := by rw [Finset.card_erase_of_mem hb0, hB]; omega
    have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem ha0
    have hle' : B'.card ≤ A'.card := by omega
    have hdisj' : Disjoint A' B' :=
      hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hadj' : ∀ b ∈ B', ∀ a ∈ A', G.Adj b a := fun b hb a ha ↦
      hadj b (Finset.mem_of_mem_erase hb) a (Finset.mem_of_mem_erase ha)
    obtain ⟨ν', hacc', hsupp', hcov', hgreed'⟩ := ih A' B' hB'_card hle' hdisj' hadj'
    have hba0_adj : G.Adj b0 a0 := hadj b0 hb0 a0 ha0
    have hba0_ne : b0 ≠ a0 := G.ne_of_adj hba0_adj
    have hfix_b0 : ν'.val b0 = b0 := by
      by_contra hm
      rcases hsupp' b0 hm with h | h
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hb0
      · exact (Finset.mem_erase.mp h).1 rfl
    have hfix_a0 : ν'.val a0 = a0 := by
      by_contra hm
      rcases hsupp' a0 hm with h | h
      · exact (Finset.mem_erase.mp h).1 rfl
      · exact Finset.disjoint_left.mp hdisj ha0 (Finset.mem_of_mem_erase h)
    have hdisj_ν : ∀ x, (mkEdge4 b0 a0).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = b0; · rw [h1]; exact hfix_b0
      by_cases h2 : x = a0; · rw [h2]; exact hfix_a0
      exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne h1 h2)
    let ν := unionDisjoint ν' (mkEdge4 b0 a0) hdisj_ν
    have hν_b0 : ν.val b0 = a0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_b0, mkEdge4, Equiv.swap_apply_left]
    have hν_a0 : ν.val a0 = b0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_a0, mkEdge4, Equiv.swap_apply_right]
    refine ⟨ν, isAcceptable_unionDisjoint hdisj_ν hacc' (isAcceptable_mkEdge4 hba0_adj), ?_, ?_, ?_⟩
    · intro x hx
      by_cases h1 : x = b0; · right; exact h1 ▸ hb0
      by_cases h2 : x = a0; · left; exact h2 ▸ ha0
      by_cases hm : ν'.val x ≠ x
      · rcases hsupp' x hm with h | h
        · left; exact Finset.mem_of_mem_erase h
        · right; exact Finset.mem_of_mem_erase h
      · push_neg at hm
        rw [unionDisjoint_apply_of_fixed hdisj_ν hm] at hx
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    · intro b hb
      by_cases h1 : b = b0
      · rw [h1, hν_b0]; exact ha0
      · have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨h1, hb⟩
        have hcov_b : ν'.val b ∈ A' := hcov' b hb'
        have hm : ν'.val b ≠ b := fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase (h ▸ hcov_b)) hb
        rw [unionDisjoint_apply_of_moved hdisj_ν hm]
        exact Finset.mem_of_mem_erase hcov_b
    · intro b hb a ha hfix_a
      have ha_ne : a ≠ a0 := fun h ↦ by
        rw [h, hν_a0] at hfix_a; exact hba0_ne hfix_a
      have ha' : a ∈ A' := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
      have hfix'_a : ν'.val a = a := by
        by_contra hm
        rw [unionDisjoint_apply_of_moved hdisj_ν hm] at hfix_a
        exact hm hfix_a
      by_cases h1 : b = b0
      · rw [h1, hν_b0]
        have hle_rk : p.rank b0 a0 ≤ p.rank b0 a := ha0_min a ha
        have hne_rk : p.rank b0 a0 ≠ p.rank b0 a := fun h ↦
          ha_ne.symm (p.rank_inj b0 a0 a hba0_adj (hadj b0 hb0 a ha) h)
        omega
      · have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨h1, hb⟩
        have hcov_b : ν'.val b ∈ A' := hcov' b hb'
        have hm : ν'.val b ≠ b := fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase (h ▸ hcov_b)) hb
        rw [unionDisjoint_apply_of_moved hdisj_ν hm]
        exact hgreed' b hb' a ha' hfix'_a

/-- **General greedy bipartite cover extension.**
For ANY graph `G` with `Δ(G) ≤ 2k`, if a maximal `M_k`-matching `μ₀` has unmatched set
`U = A ⊔ B` with `|B| ≤ |A|`, `A` independent, and `B` complete to `A`, then `μ₀` extends to
a `k`-stable matching. -/
private lemma exists_isKStable_of_indep_complete_split [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    {A B : Finset α} (hdisj_AB : Disjoint A B)
    (hAB_eq : A ∪ B = Finset.univ.filter fun x ↦ μ₀.val x = x)
    (hle : B.card ≤ A.card) (hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (hBA_adj : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  obtain ⟨ν, hacc, hsupp, hcov, hgreed⟩ :=
    exists_greedy_bipartite_cover4 p B.card A B rfl hle hdisj_AB hBA_adj
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ by
    have hxU : x ∈ A ∪ B := Finset.mem_union.mpr (hsupp x hx)
    rw [hAB_eq] at hxU
    exact (Finset.mem_filter.mp hxU).2
  refine ⟨unionDisjoint μ₀ ν hdisj, isAcceptable_unionDisjoint hdisj hmax.1 hacc, ?_⟩
  intro i j ⟨hadj, _, hi_g, hj_g⟩
  have hfi : μ₀.val i = i := by
    by_contra hm_i
    rw [unionDisjoint_apply_of_moved hdisj hm_i] at hi_g
    have := hmax.2.1 i hm_i; have := p.rank_pos i j hadj; omega
  have hfj : μ₀.val j = j := by
    by_contra hm_j
    rw [unionDisjoint_apply_of_moved hdisj hm_j] at hj_g
    have := hmax.2.1 j hm_j; have := p.rank_pos j i hadj.symm; omega
  rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_g
  rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_g
  have hiAB : i ∈ A ∪ B := hAB_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
  have hjAB : j ∈ A ∪ B := hAB_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
  by_cases hmi : ν.val i ≠ i
  · by_cases hmj : ν.val j ≠ j
    · have hri := p.rank_le i (ν.val i) ((hacc i).resolve_left hmi)
      have hrj := p.rank_le j (ν.val j) ((hacc j).resolve_left hmj)
      have := hdeg i; have := hdeg j
      exact hmax.2.2 i j hfi hfj hadj ⟨by omega, by omega⟩
    · push_neg at hmj
      have hjA : j ∈ A := by
        rcases Finset.mem_union.mp hjAB with h | hjB
        · exact h
        · exfalso; have hcj := hcov j hjB; rw [hmj] at hcj
          exact Finset.disjoint_left.mp hdisj_AB hcj hjB
      have hiB : i ∈ B := by
        rcases Finset.mem_union.mp hiAB with hiA | h
        · exact absurd hadj (hA_indep i hiA j hjA)
        · exact h
      have hlt := hgreed i hiB j hjA hmj
      omega
  · push_neg at hmi
    have hiA : i ∈ A := by
      rcases Finset.mem_union.mp hiAB with h | hiB
      · exact h
      · exfalso; have hci := hcov i hiB; rw [hmi] at hci
        exact Finset.disjoint_left.mp hdisj_AB hci hiB
    have hjB : j ∈ B := by
      rcases Finset.mem_union.mp hjAB with hjA | h
      · exact absurd hadj (hA_indep i hiA j hjA)
      · exact h
    have hlt := hgreed j hjB i hiA hmi
    omega

/-- Helper: when `|U| = 4` contains an independent triple, `μ₀` extends to a `k`-stable matching
(by pairing the 4th vertex with its best neighbour in the triple, or leaving all 4 unmatched). -/
private lemma exists_isKStable_of_four_indep_triple [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ}
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀)
    (hcard : (Finset.univ.filter fun x ↦ μ₀.val x = x).card = 4)
    {x y z : α}
    (hx : x ∈ Finset.univ.filter fun v ↦ μ₀.val v = v)
    (hy : y ∈ Finset.univ.filter fun v ↦ μ₀.val v = v)
    (hz : z ∈ Finset.univ.filter fun v ↦ μ₀.val v = v)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hnxy : ¬G.Adj x y) (hnyz : ¬G.Adj y z) (hnzx : ¬G.Adj z x) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  let U := Finset.univ.filter fun v ↦ μ₀.val v = v
  let I : Finset α := {x, y, z}
  have hI_sub : I ⊆ U := by
    intro v hv; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hI_card : I.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hzx.symm]
  have hrem_card : (U \ I).card = 1 := by rw [Finset.card_sdiff_of_subset hI_sub, hcard, hI_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hwU : w ∈ U := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
  have hw_not_I : w ∉ I := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
  have hU_eq : ∀ v, v ∈ U ↔ v = w ∨ v ∈ I := by
    intro v; constructor
    · intro hv
      by_cases hvI : v ∈ I
      · exact Or.inr hvI
      · left; have : v ∈ U \ I := Finset.mem_sdiff.mpr ⟨hv, hvI⟩
        rw [hw_eq] at this; exact Finset.mem_singleton.mp this
    · rintro (rfl | hvI); · exact hwU
      · exact hI_sub hvI
  have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b := by
    intro a ha b hb
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact G.loopless _
    · exact hnxy
    · exact fun h ↦ hnzx h.symm
    · exact fun h ↦ hnxy h.symm
    · exact G.loopless _
    · exact hnyz
    · exact hnzx
    · exact fun h ↦ hnyz h.symm
    · exact G.loopless _
  let Nw := I.filter (G.Adj w)
  by_cases hNw : Nw.Nonempty
  · obtain ⟨a0, ha0, ha0_min⟩ := Finset.exists_min_image Nw (p.rank w) hNw
    have ha0I : a0 ∈ I := (Finset.mem_filter.mp ha0).1
    have hwa0 : G.Adj w a0 := (Finset.mem_filter.mp ha0).2
    have hdisj : ∀ v, (mkEdge4 w a0).val v ≠ v → μ₀.val v = v := by
      intro v hv
      by_cases h1 : v = w; · rw [h1]; exact (Finset.mem_filter.mp hwU).2
      by_cases h2 : v = a0; · rw [h2]; exact (Finset.mem_filter.mp (hI_sub ha0I)).2
      exfalso; exact hv (Equiv.swap_apply_of_ne_of_ne h1 h2)
    refine ⟨unionDisjoint μ₀ (mkEdge4 w a0) hdisj,
      isAcceptable_unionDisjoint hdisj hmax.1 (isAcceptable_mkEdge4 hwa0), ?_⟩
    intro i j ⟨hadj, hne_m, hi_g, hj_g⟩
    have hfi : μ₀.val i = i := by
      by_contra hm; rw [unionDisjoint_apply_of_moved hdisj hm] at hi_g
      have := hmax.2.1 i hm; have := p.rank_pos i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra hm; rw [unionDisjoint_apply_of_moved hdisj hm] at hj_g
      have := hmax.2.1 j hm; have := p.rank_pos j i hadj.symm; omega
    rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_g
    rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_g
    have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
    rcases (hU_eq i).mp hiU with rfl | hiI <;> rcases (hU_eq j).mp hjU with rfl | hjI
    · exact G.loopless _ hadj
    · have hjNw : j ∈ Nw := Finset.mem_filter.mpr ⟨hjI, hadj⟩
      rw [mkEdge4, Equiv.swap_apply_left] at hi_g
      by_cases hja : j = a0
      · subst hja
        rw [unionDisjoint_apply_of_fixed hdisj hfi, mkEdge4, Equiv.swap_apply_left] at hne_m
        exact hne_m rfl
      · have hle := ha0_min j hjNw
        have hne : p.rank i a0 ≠ p.rank i j := fun h ↦ hja (p.rank_inj i a0 j hwa0 hadj h).symm
        omega
    · have hiNw : i ∈ Nw := Finset.mem_filter.mpr ⟨hiI, hadj.symm⟩
      rw [mkEdge4, Equiv.swap_apply_left] at hj_g
      by_cases hia : i = a0
      · subst hia
        rw [unionDisjoint_apply_of_fixed hdisj hfi, mkEdge4, Equiv.swap_apply_right] at hne_m
        exact hne_m rfl
      · have hle := ha0_min i hiNw
        have hne : p.rank j a0 ≠ p.rank j i := fun h ↦ hia (p.rank_inj j a0 i hwa0 hadj.symm h).symm
        omega
    · exact hI_indep i hiI j hjI hadj
  · -- w has NO neighbour in I -> U is an independent set -> μ₀ itself is k-stable!
    refine ⟨μ₀, hmax.1, ?_⟩
    intro i j ⟨hadj, _, hi_g, hj_g⟩
    have hfi : μ₀.val i = i := by
      by_contra hm; have := hmax.2.1 i hm; have := p.rank_pos i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra hm; have := hmax.2.1 j hm; have := p.rank_pos j i hadj.symm; omega
    have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
    rcases (hU_eq i).mp hiU with rfl | hiI <;> rcases (hU_eq j).mp hjU with rfl | hjI
    · exact G.loopless _ hadj
    · exact hNw ⟨j, Finset.mem_filter.mpr ⟨hjI, hadj⟩⟩
    · exact hNw ⟨i, Finset.mem_filter.mpr ⟨hiI, hadj.symm⟩⟩
    · exact hI_indep i hiI j hjI hadj

/-- **Even-order `|V| - 4` unmatched-set dichotomy (Theorem 20(1)).**
Let `k ≥ 1`, `G` an even-order graph with `|V(G)| - 4 ≤ d_G(v) ≤ 2k` for all `v`, `p` a profile
with no `k`-stable matching, and `μ₀` any maximal `M_k`-matching with unmatched set `U`.
Then EITHER:
1. `|U| = 4` and `G[U] ≅ K_3 ⊔ K_1` (a triangle `{a, b, c}` plus an isolated vertex `d`), OR
2. `|U| = 6` and `G[U] ≅ K_3 ⊔ K_3` (two disjoint triangles with no edges between them). -/
theorem even_minDeg_sub_four_unmatched_dichotomy [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ}
    (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hno : ∀ μ : Matching α, ¬IsKStable G p.rank k μ)
    {μ₀ : Matching α} (hmax : IsMaxGoodMatching G p k μ₀) :
    let U := Finset.univ.filter fun x ↦ μ₀.val x = x
    (U.card = 4 ∧ ∃ a b c d : α, U = {a, b, c, d} ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c) ∨
    (U.card = 6 ∧ ∃ a b c x y z : α, U = {a, b, c, x, y, z} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
      ¬G.Adj a x ∧ ¬G.Adj a y ∧ ¬G.Adj a z ∧
      ¬G.Adj b x ∧ ¬G.Adj b y ∧ ¬G.Adj b z ∧
      ¬G.Adj c x ∧ ¬G.Adj c y ∧ ¬G.Adj c z) := by
  intro U
  have ⟨hU_ge4_raw, hU_even_raw⟩ := no_isKStable_even_card_unmatched_ge_four p heven hmaxdeg hno hmax
  have hU_ge4 : 4 ≤ U.card := by convert hU_ge4_raw
  have hU_even : 2 ∣ U.card := by convert hU_even_raw
  -- Helper: any PM on U yields a k-stable matching, contradicting hno
  have hno_pm : ¬∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ U) := by
    rintro ⟨ν, hacc, hsupp⟩
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
      (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    exact hno (unionDisjoint μ₀ ν hdisj) (isKStable_union_of_covers_highDeg p hmaxdeg hmax hacc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu)))
  by_cases hU8 : 8 ≤ U.card
  · exfalso; exact hno_pm (exists_pm_of_minDeg_sub_four hmin hU_even hU8)
  have h46 : U.card = 4 ∨ U.card = 6 := by obtain ⟨q, hq⟩ := hU_even; omega
  rcases h46 with hU4 | hU6
  · left
    refine ⟨hU4, ?_⟩
    rcases even_four_trichotomy hU4 with hpm | hindep | hk31
    · exact absurd hpm hno_pm
    · obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx, hnxy, hnyz, hnzx⟩ := hindep
      obtain ⟨μ, hst⟩ := exists_isKStable_of_four_indep_triple p hmax hU4
        hx hy hz hxy hyz hzx hnxy hnyz hnzx
      exact absurd hst (hno μ)
    · exact hk31
  · right
    refine ⟨hU6, ?_⟩
    have hmin_U : ∀ u ∈ U, 2 ≤ (U.filter (G.Adj u)).card := by
      intro u huU
      let nonAdj := Finset.univ.filter fun w ↦ w ≠ u ∧ ¬G.Adj u w
      have hna_card : nonAdj.card ≤ 3 := by
        have hpart : (Finset.univ.filter (G.Adj u)).card + nonAdj.card + 1 = Fintype.card α := by
          have h1 := Finset.filter_card_add_filter_neg_card_eq_card
            (s := (Finset.univ.erase u : Finset α)) (p := G.Adj u)
          have heq1 : (Finset.univ.erase u).filter (G.Adj u) = Finset.univ.filter (G.Adj u) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
          have heq2 : (Finset.univ.erase u).filter (fun w ↦ ¬G.Adj u w) = nonAdj := by
            ext w; simp [nonAdj]
          rw [heq1, heq2, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
          have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
          omega
        have hdu : G.degree u = (Finset.univ.filter (G.Adj u)).card := by
          rw [SimpleGraph.degree]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
        have := hmin u; omega
      have hU_part : (U.filter (G.Adj u)).card + ((U.erase u).filter fun w ↦ ¬G.Adj u w).card + 1 = U.card := by
        have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := U.erase u) (p := G.Adj u)
        have heq1 : (U.erase u).filter (G.Adj u) = U.filter (G.Adj u) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
        rw [heq1, Finset.card_erase_of_mem huU] at h1
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
        omega
      have hsub : (U.erase u).filter (fun w ↦ ¬G.Adj u w) ⊆ nonAdj := fun w hw ↦ by
        have h1 := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_erase.mp h1.1).1, h1.2⟩
      have := Finset.card_le_card hsub
      omega
    rcases even_six_minDeg_two_trichotomy hU6 hmin_U with hpm | hbip | hk33
    · exact absurd hpm hno_pm
    · obtain ⟨A, B, _, _, hdisj_AB, hAB_eq, hle, hA_indep, hBA_adj⟩ := hbip
      obtain ⟨μ, hst⟩ := exists_isKStable_of_indep_complete_split p hmaxdeg hmax
        hdisj_AB hAB_eq hle hA_indep hBA_adj
      exact absurd hst (hno μ)
    · exact hk33

/-- **Even-order `|V| - 4` complement-claw-free bound (Theorem 20(2)).**
For every `k ≥ 1` and every even-order graph `G` with `|V(G)| - 4 ≤ d_G(v) ≤ 2k` whose complement
`G^c` is claw-free (equivalently, `G` contains no induced `K_3 ⊔ K_1`), `GraphBound G k` holds.
This strictly generalizes `graphBound_of_even_minDeg_sub_three` (`|V| - 3`) and is sharp at
`K_3 ⊔ K_3` (`not_graphBound_twoTrianglesGraph_one`). -/
theorem graphBound_of_even_minDeg_sub_four_clawFree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hclaw : ¬∃ a b c d : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c) :
    GraphBound G k := by
  classical
  intro p
  by_contra hno
  push_neg at hno
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  rcases even_minDeg_sub_four_unmatched_dichotomy p heven hmin hmaxdeg hno hmax with
    ⟨_, a, b, c, d, _, _, _, _, _, _, _, hab, hbc, hca, hda, hdb, hdc⟩ |
    ⟨_, a, b, c, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hab, hbc, hca, _, _, _, hax, _, _, hbx, _, _, hcx, _, _⟩
  · exact hclaw ⟨a, b, c, d, hab, hbc, hca, hda, hdb, hdc⟩
  · exact hclaw ⟨a, b, c, x, hab, hbc, hca, fun h ↦ hax h.symm, fun h ↦ hbx h.symm, fun h ↦ hcx h.symm⟩

/-- **Threshold form of Theorem 20(2).** -/
theorem graphThreshold_le_of_even_minDeg_sub_four_clawFree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ Fintype.card α)
    (hmin : ∀ v, Fintype.card α - 4 ≤ G.degree v)
    (hmaxdeg : ∀ v, G.degree v ≤ 2 * k)
    (hclaw : ¬∃ a b c d : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_minDeg_sub_four_clawFree heven hmin hmaxdeg hclaw)

/-- **Corollary 20(3): `2k`-regular graphs on `2k + 4` vertices with claw-free cubic complement.**
In particular, every `2k`-regular graph `K_{2k+4} - H` whose 3-regular complement `H` is claw-free
(every vertex of `H` lies in a triangle, e.g., `K_{4,4,4} = K_{12} - 3K_4` and all claw-free cubic
complements on 12 vertices) satisfies `K(G) ≤ k`. -/
theorem graphThreshold_le_of_order_twoK_add_four_clawFree {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k + 4)
    (hreg : ∀ v, G.degree v = 2 * k)
    (hclaw : ¬∃ a b c d : α, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      ¬G.Adj d a ∧ ¬G.Adj d b ∧ ¬G.Adj d c) :
    graphThreshold G ≤ k :=
  graphThreshold_le_of_even_minDeg_sub_four_clawFree hk
    ⟨k + 2, by omega⟩ (fun v ↦ by have := hreg v; omega) (fun v ↦ (hreg v).le) hclaw

end EvenDense4

end Roommates
