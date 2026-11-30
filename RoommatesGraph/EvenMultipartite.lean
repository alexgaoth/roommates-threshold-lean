import RoommatesGraph.MaxDegBound
import RoommatesGraph.Multipartite
import Mathlib.Data.Finset.Card

/-!
# Even-order complete multipartite graphs and exact threshold of `K_{2m, 2m, 2m}`

Every even-order complete multipartite graph `G` with `Δ(G) ≤ 2 * k` satisfies `GraphBound G k`
(`K(G) ≤ k`). In particular, for every even `t ≥ 2`, the balanced complete tripartite graph
`K_{t,t,t}` has stability threshold **exactly `t`** (`graphThreshold (completeTripartite t) = t`),
resolving the even half of Theorem 7 (`t ≤ K(K_{t,t,t}) ≤ t + 1`) and showing `K(K_{4,4,4}) = 4`
(ruling out `K_{4,4,4}` as a 12-vertex `Δ ≤ 8` counterexample).

The proof combines:
* a balanced-coloring perfect matching lemma (`exists_pm_of_balanced_coloring`), and
* a greedy star-cover lemma (`exists_greedy_bipartite_cover`) for the unbalanced case where the
  largest color class `A` in `U` satisfies `|U \ A| < |A|`.
-/

namespace Roommates

section EvenMultipartite

variable {α : Type*} [Fintype α]

/-- Single-edge matching swapping `a` and `b`. -/
private def mkEdgeEM [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdgeEM [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdgeEM a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdgeEM, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdgeEM, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- Greedy matching covering `B` into an independent set `A` complete to `B` (`|B| ≤ |A|`), such
that every `b ∈ B` strictly prefers its matched partner `ν b ∈ A` to every `ν`-unmatched vertex
`a ∈ A`. -/
private lemma exists_greedy_bipartite_cover [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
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
    have hdisj_ν : ∀ x, (mkEdgeEM b0 a0).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = b0; · rw [h1]; exact hfix_b0
      by_cases h2 : x = a0; · rw [h2]; exact hfix_a0
      exfalso; exact hx (Equiv.swap_apply_of_ne_of_ne h1 h2)
    let ν := unionDisjoint ν' (mkEdgeEM b0 a0) hdisj_ν
    have hν_b0 : ν.val b0 = a0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_b0, mkEdgeEM, Equiv.swap_apply_left]
    have hν_a0 : ν.val a0 = b0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_a0, mkEdgeEM, Equiv.swap_apply_right]
    refine ⟨ν, isAcceptable_unionDisjoint hdisj_ν hacc' (isAcceptable_mkEdgeEM hba0_adj), ?_, ?_, ?_⟩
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
        rw [h, hν_a0] at hfix_a
        exact hba0_ne hfix_a
      have ha' : a ∈ A' := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
      have ha_ne_b0 : a ≠ b0 := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb0)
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

omit [Fintype α] in
/-- Pure graph-theoretic perfect-matching lemma for complete multipartite graphs:
given a coloring `c : α → β` with `G.Adj u v ↔ c u ≠ c v`, every even subset `S` whose largest
color class has size at most `|S| / 2` admits a perfect matching in `G[S]`. -/
private lemma exists_pm_of_balanced_coloring [DecidableEq α] {β : Type*} [DecidableEq β]
    {G : SimpleGraph α} (c : α → β) (hc : ∀ u v, G.Adj u v ↔ c u ≠ c v) :
    ∀ (m : ℕ) (S : Finset α),
      S.card = 2 * m →
      (∀ col : β, (S.filter fun x ↦ c x = col).card ≤ m) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  intro m
  induction m with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun x ↦ by simp [emptyMatching]⟩
  | succ r ih =>
    intro S hS hbal
    let C := S.image c
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
    have hC_ne : C.Nonempty := hS_ne.image c
    let cnt : β → ℕ := fun col ↦ (S.filter fun x ↦ c x = col).card
    obtain ⟨c1, hc1_C, hc1_max⟩ := Finset.exists_max_image C cnt hC_ne
    have hC2_ne : (C.erase c1).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : S ⊆ S.filter fun x ↦ c x = c1 := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        by_contra hne
        have hmem : c x ∈ C.erase c1 := Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem c hx⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have hle := Finset.card_le_card hsub
      have h1 := hbal c1
      omega
    obtain ⟨c2, hc2_C2, hc2_max⟩ := Finset.exists_max_image (C.erase c1) cnt hC2_ne
    have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2_C2).1
    have hc2_C : c2 ∈ C := Finset.mem_of_mem_erase hc2_C2
    obtain ⟨x, hxS, hcx⟩ := Finset.mem_image.mp hc1_C
    obtain ⟨y, hyS, hcy⟩ := Finset.mem_image.mp hc2_C
    have hxy_adj : G.Adj x y := (hc x y).mpr (by rw [hcx, hcy]; exact hc21.symm)
    have hxy_ne : x ≠ y := G.ne_of_adj hxy_adj
    let S' := (S.erase x).erase y
    have hy1 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyS⟩
    have hS'_card : S'.card = 2 * r := by
      rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hxS, hS]; omega
    have hbal' : ∀ col : β, (S'.filter fun z ↦ c z = col).card ≤ r := by
      intro col
      by_cases hcol1 : col = c1
      · rw [hcol1]
        have hx_in : x ∈ S.filter fun z ↦ c z = c1 := Finset.mem_filter.mpr ⟨hxS, hcx⟩
        have hsub : (S'.filter fun z ↦ c z = c1) ⊆ (S.filter fun z ↦ c z = c1).erase x := by
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1
          have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h2.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx_in] at hle
        have := hbal c1
        omega
      by_cases hcol2 : col = c2
      · rw [hcol2]
        have hy_in : y ∈ S.filter fun z ↦ c z = c2 := Finset.mem_filter.mpr ⟨hyS, hcy⟩
        have hsub : (S'.filter fun z ↦ c z = c2) ⊆ (S.filter fun z ↦ c z = c2).erase y := by
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1
          have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h1.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hy_in] at hle
        have := hbal c2
        omega
      · by_contra hgt
        push_neg at hgt
        have hsub : (S'.filter fun z ↦ c z = col) ⊆ (S.filter fun z ↦ c z = col) :=
          Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hcnt_col : r + 1 ≤ cnt col := (by omega : r + 1 ≤ _).trans (Finset.card_le_card hsub)
        have hcol_C : col ∈ C := by
          dsimp only [cnt] at hcnt_col
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun z ↦ c z = col).card)
          rw [Finset.mem_filter] at hz
          exact Finset.mem_image.mpr ⟨z, hz.1, hz.2⟩
        have hcol_C2 : col ∈ C.erase c1 := Finset.mem_erase.mpr ⟨hcol1, hcol_C⟩
        have hge2 : cnt col ≤ cnt c2 := hc2_max col hcol_C2
        have hge1 : cnt c2 ≤ cnt c1 := hc1_max c2 hc2_C
        -- Three disjoint color classes `c1, c2, col` in `S` each have size `≥ r + 1`, contradicting `|S| = 2r + 2`!
        let F1 := S.filter fun z ↦ c z = c1
        let F2 := S.filter fun z ↦ c z = c2
        let F3 := S.filter fun z ↦ c z = col
        have hd12 : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact hc21 ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
        have hd12_3 : Disjoint (F1 ∪ F2) F3 := by
          rw [Finset.disjoint_left]; intro z h12 h3
          have hz3 := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact hcol1 (hz3.symm.trans (Finset.mem_filter.mp h1).2)
          · exact hcol2 (hz3.symm.trans (Finset.mem_filter.mp h2).2)
        have hle_S : (F1 ∪ F2 ∪ F3).card ≤ S.card :=
          Finset.card_le_card (Finset.union_subset
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.filter_subset _ _))
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hle_S
        change cnt c1 + cnt c2 + cnt col ≤ S.card at hle_S
        omega
    obtain ⟨ν', hacc', hsupp'⟩ := ih S' hS'_card hbal'
    have hfix_x : ν'.val x = x := by
      by_contra hm
      have hx' := (hsupp' x).mp hm
      exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx')).1 rfl
    have hfix_y : ν'.val y = y := by
      by_contra hm
      exact (Finset.mem_erase.mp ((hsupp' y).mp hm)).1 rfl
    have hdisj : ∀ z, (mkEdgeEM x y).val z ≠ z → ν'.val z = z := by
      intro z hz
      by_cases hzx : z = x; · rw [hzx]; exact hfix_x
      by_cases hzy : z = y; · rw [hzy]; exact hfix_y
      exfalso; exact hz (Equiv.swap_apply_of_ne_of_ne hzx hzy)
    refine ⟨unionDisjoint ν' (mkEdgeEM x y) hdisj,
      isAcceptable_unionDisjoint hdisj hacc' (isAcceptable_mkEdgeEM hxy_adj), fun z ↦ ?_⟩
    by_cases hzx : z = x
    · rw [hzx, unionDisjoint_apply_of_fixed hdisj hfix_x, mkEdgeEM, Equiv.swap_apply_left]
      exact ⟨fun _ ↦ hxS, fun _ ↦ hxy_ne.symm⟩
    by_cases hzy : z = y
    · rw [hzy, unionDisjoint_apply_of_fixed hdisj hfix_y, mkEdgeEM, Equiv.swap_apply_right]
      exact ⟨fun _ ↦ hyS, fun _ ↦ hxy_ne⟩
    · have hfix_e : (mkEdgeEM x y).val z = z := Equiv.swap_apply_of_ne_of_ne hzx hzy
      by_cases hm : ν'.val z ≠ z
      · rw [unionDisjoint_apply_of_moved hdisj hm]
        exact ⟨fun _ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hsupp' z).mp hm)), fun _ ↦ hm⟩
      · push_neg at hm
        rw [unionDisjoint_apply_of_fixed hdisj hm, hfix_e]
        exact ⟨fun h ↦ absurd rfl h, fun hzS ↦
          absurd hm ((hsupp' z).mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzS⟩⟩))⟩

private lemma two_dvd_card_moved_em [DecidableEq α] (μ : Matching α) :
    2 ∣ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
  let S := Finset.univ.filter fun x ↦ μ.val x ≠ x
  suffices ∀ n (T : Finset α), T.card = n →
      (∀ x ∈ T, μ.val x ∈ T) → (∀ x ∈ T, μ.val x ≠ x) → 2 ∣ T.card from
    this S.card S rfl
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        (Finset.mem_filter.mp hx).2 (by have := μ.2 x; rw [h] at this; exact this)⟩)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hcard hinv hne
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let y := μ.val x
      have hy : y ∈ T := hinv x hx
      have hxy : x ≠ y := (hne x hx).symm
      let T' := (T.erase x).erase y
      have hy' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hT'_card : T'.card = n - 2 := by
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hcard]; omega
      have hle2 : 2 ≤ n := by
        have h1 := Finset.card_erase_of_mem hx
        have h2 := Finset.card_pos.mpr ⟨y, hy'⟩
        omega
      have h2' : 2 ∣ T'.card := ih (n - 2) (by omega) T' hT'_card
        (fun z hz ↦ by
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hz2.1 ?_, Finset.mem_erase.mpr ⟨fun heq ↦ hz1.1 ?_, hinv z hz2.2⟩⟩
          · have := congrArg μ.val heq; rw [μ.2 z, μ.2 x] at this; exact this
          · have := congrArg μ.val heq; rw [μ.2 z] at this; exact this)
        (fun z hz ↦ hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      obtain ⟨q, hq⟩ := h2'
      exact ⟨q + 1, by omega⟩

/-- **Even-order complete multipartite graph bound (Theorem 19(1)).**
Every even-order graph `G` admitting a proper coloring `c : α → β` with `G.Adj u v ↔ c u ≠ c v`
(i.e. every even-order complete multipartite graph) and `Δ(G) ≤ 2 * k` satisfies `GraphBound G k`. -/
theorem graphBound_of_even_multipartite {β : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → β) (hc : ∀ u v, G.Adj u v ↔ c u ≠ c v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ₀, hmax⟩ := exists_max_good_matching G p k
  let U := Finset.univ.filter fun x ↦ μ₀.val x = x
  let P := Finset.univ.filter fun x ↦ μ₀.val x ≠ x
  have hPU : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    have hP_eq : P = Finset.univ.filter fun v : α ↦ ¬μ₀.val v = v := by ext; simp [P]
    rw [Finset.card_univ] at this
    change U.card + (Finset.univ.filter fun v : α ↦ ¬μ₀.val v = v).card = Fintype.card α at this
    rw [hP_eq]; omega
  have hP_even : 2 ∣ P.card := two_dvd_card_moved_em μ₀
  have hU_even : 2 ∣ U.card := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨r, hr⟩ := hP_even
    exact ⟨m - r, by omega⟩
  obtain ⟨m, hm⟩ := hU_even
  by_cases hbal : ∀ col : β, (U.filter fun x ↦ c x = col).card ≤ m
  · obtain ⟨ν, hacc, hsupp⟩ := exists_pm_of_balanced_coloring c hc m U hm hbal
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
      (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    exact ⟨unionDisjoint μ₀ ν hdisj, isKStable_union_of_covers_highDeg p hdeg hmax hacc hdisj
      (fun u hfu hνu _ _ _ ↦ absurd ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩))
        (not_not.mpr hνu))⟩
  · push_neg at hbal
    obtain ⟨col0, hcol0⟩ := hbal
    let A := U.filter fun x ↦ c x = col0
    let B := U.filter fun x ↦ c x ≠ col0
    have hAB_card : A.card + B.card = U.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := U) (p := fun x ↦ c x = col0)
    have hA_gt : m < A.card := hcol0
    have hB_le_A : B.card ≤ A.card := by omega
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hA hB
      exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
    have hAB_adj : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := fun b hb a ha ↦
      (hc b a).mpr (by rw [(Finset.mem_filter.mp ha).2]; exact (Finset.mem_filter.mp hb).2)
    obtain ⟨ν, hacc, hsupp, hcov, hgreed⟩ :=
      exists_greedy_bipartite_cover p B.card A B rfl hB_le_A hAB_disj hAB_adj
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
      intro x hx
      rcases hsupp x hx with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    refine ⟨unionDisjoint μ₀ ν hdisj,
      isAcceptable_unionDisjoint hdisj hmax.1 hacc, ?_⟩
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
    have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
    by_cases hmi : ν.val i ≠ i
    · by_cases hmj : ν.val j ≠ j
      · have hri := p.rank_le i (ν.val i) ((hacc i).resolve_left hmi)
        have hrj := p.rank_le j (ν.val j) ((hacc j).resolve_left hmj)
        have := hdeg i; have := hdeg j
        exact hmax.2.2 i j hfi hfj hadj ⟨by omega, by omega⟩
      · push_neg at hmj
        have hjA : j ∈ A := by
          refine Finset.mem_filter.mpr ⟨hjU, ?_⟩
          by_contra hjB_c
          have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hjU, hjB_c⟩
          have hcov_j := hcov j hjB
          rw [hmj] at hcov_j
          exact Finset.disjoint_left.mp hAB_disj hcov_j hjB
        have hiB : i ∈ B := by
          refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
          intro hci
          have hcj := (Finset.mem_filter.mp hjA).2
          exact (hc i j).mp hadj (hci.trans hcj.symm)
        have hlt := hgreed i hiB j hjA hmj
        omega
    · push_neg at hmi
      have hiA : i ∈ A := by
        refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
        by_contra hiB_c
        have hiB : i ∈ B := Finset.mem_filter.mpr ⟨hiU, hiB_c⟩
        have hcov_i := hcov i hiB
        rw [hmi] at hcov_i
        exact Finset.disjoint_left.mp hAB_disj hcov_i hiB
      have hjB : j ∈ B := by
        refine Finset.mem_filter.mpr ⟨hjU, ?_⟩
        intro hcj
        have hci := (Finset.mem_filter.mp hiA).2
        exact (hc i j).mp hadj (hci.trans hcj.symm)
      have hlt := hgreed j hjB i hiA hmi
      omega

/-- **Even-order `completeMultipartite` bound (Theorem 19(2)).** -/
theorem graphBound_completeMultipartite_of_even {r : ℕ} (a : Fin r → ℕ)
    (heven : 2 ∣ Fintype.card ((i : Fin r) × Fin (a i)))
    {k : ℕ} (hdeg : ∀ v, (completeMultipartite a).degree v ≤ 2 * k) :
    GraphBound (completeMultipartite a) k :=
  graphBound_of_even_multipartite Sigma.fst (fun _ _ ↦ Iff.rfl) heven hdeg

/-- **Even-order `completeMultipartite` threshold bound (Theorem 19(2')).** -/
theorem graphThreshold_completeMultipartite_le_even {r : ℕ} (a : Fin r → ℕ)
    (heven : 2 ∣ Fintype.card ((i : Fin r) × Fin (a i)))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, (completeMultipartite a).degree v ≤ 2 * k) :
    graphThreshold (completeMultipartite a) ≤ k :=
  graphThreshold_le hk (graphBound_completeMultipartite_of_even a heven hdeg)

/-- **Balanced complete tripartite bound for even part size (Theorem 19(3)).**
For every even `t`, `K_{t,t,t}` satisfies `GraphBound (completeTripartite t) t`. -/
theorem graphBound_completeTripartite_of_even {t : ℕ} (heven : 2 ∣ t) :
    GraphBound (completeTripartite t) t := by
  refine graphBound_of_even_multipartite Prod.fst (fun _ _ ↦ Iff.rfl) ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact dvd_mul_of_dvd_right heven 3
  · intro v
    rw [completeTripartite_degree]

/-- **Exact stability threshold of `K_{t,t,t}` for all even `t ≥ 2` (Theorem 19(4)).**
Resolves the even half of Theorem 7 (`t ≤ K(K_{t,t,t}) ≤ t + 1`): for every even `t ≥ 2`,
`graphThreshold (completeTripartite t) = t` (in contrast with odd `t = 3`, where `K(K_{3,3,3}) = 4`). -/
theorem graphThreshold_completeTripartite_eq_even {t : ℕ} (ht : 2 ≤ t) (heven : 2 ∣ t) :
    graphThreshold (completeTripartite t) = t := by
  apply le_antisymm
  · exact graphThreshold_le (by omega) (graphBound_completeTripartite_of_even heven)
  · by_cases ht3 : 3 ≤ t
    · exact graphThreshold_completeTripartite_ge ht3
    · have ht2 : t = 2 := by omega
      subst ht2
      exact two_le_graphThreshold_of_triangle (completeTripartite 2)
        (u := (0, 0)) (v := (1, 0)) (w := (2, 0)) (by decide) (by decide) (by decide)

/-- **Exact stability threshold of `K_{4,4,4}`:** `graphThreshold (completeTripartite 4) = 4`.
Ruling out `K_{4,4,4}` as a 12-vertex `Δ ≤ 8` counterexample (`f(4)` witness). -/
theorem graphThreshold_completeTripartite_four :
    graphThreshold (completeTripartite 4) = 4 :=
  graphThreshold_completeTripartite_eq_even (by omega) (by decide)

end EvenMultipartite

end Roommates
