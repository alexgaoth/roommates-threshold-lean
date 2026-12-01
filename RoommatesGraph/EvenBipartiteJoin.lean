import RoommatesGraph.MaxDegBound
import RoommatesGraph.Bipartite
import Mathlib.Data.Finset.Card

/-!
# Even-order joins of arbitrary bipartite graphs (Theorem 31)

Every even-order finite simple graph `G` with `Δ(G) ≤ 2 * k` that is a complete join of arbitrary
bipartite graphs — i.e., admits a partition `c : α → β` with `c u ≠ c v → G.Adj u v` such that each
part `G[c⁻¹(b)]` is bipartite (`∃ col : α → Bool, ∀ u v, c u = c v → G.Adj u v → col u ≠ col v`) —
satisfies `GraphBound G k` (`K(G) ≤ k` for `k ≥ 1`).

This strictly generalizes both Theorem 19 (`EvenMultipartite.lean`, where each part is edgeless)
and `Bipartite.lean` on even graphs, and covers infinite families of `2k`-regular non-multipartite
graphs of order up to `4k` (such as `C_{2m} ∨ C_{2m}`, `|V| = 4k - 4`, `Q_d ∨ Q_d`, and all
even-order `4`-colorable graphs whose color pairs `{0,1}` and `{2,3}` are complete to each other).

## Pure end statements
* `Roommates.graphBound_of_even_bipartite_join` /
  `Roommates.graphThreshold_le_of_even_bipartite_join`
* `Roommates.graphThreshold_le_of_even_two_bipartite_join`
* `Roommates.graphThreshold_joinGraph_le_of_even_bipartite`
* `Roommates.graphThreshold_le_of_even_four_coloring_cross_complete`
-/

namespace Roommates

section EvenBipartiteJoin

variable {α : Type*} [Fintype α]

private def mkEdgeBJ [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

omit [Fintype α] in
private lemma isAcceptable_mkEdgeBJ [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdgeBJ a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdgeBJ, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdgeBJ, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

open Classical in
/-- Restrict `p : GraphProfile G` to a subgraph `B ≤ G` preserving strict relative order on
`B`-neighbors. -/
private def restrictProfileBJ {G B : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel B.Adj]
    (hBG : B ≤ G) (p : GraphProfile G) : GraphProfile B where
  rank i j :=
    if B.Adj i j then
      ((B.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card
    else
      B.degree i + 1
  rank_pos i j h := by
    rw [if_pos h]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset B i j).mpr h, le_rfl⟩⟩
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
      · refine ⟨b, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
        intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
      · intro w hw; rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, le_trans hw.2 (le_of_lt hab)⟩
    rcases lt_trichotomy (p.rank i j₁) (p.rank i j₂) with hlt12 | hEq | hgt12
    · exact absurd heq (ne_of_lt (hlt j₁ j₂ h₁ h₂ hlt12))
    · exact p.rank_inj i j₁ j₂ (hBG h₁) (hBG h₂) hEq
    · exact absurd heq.symm (ne_of_lt (hlt j₂ j₁ h₂ h₁ hgt12))
  rank_self i := by rw [if_neg (B.loopless i)]

open Classical in
private lemma restrictProfileBJ_rank_lt {G B : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel B.Adj] (hBG : B ≤ G) (p : GraphProfile G) {i a b : α}
    (ha : B.Adj i a) (hb : B.Adj i b) (hlt : p.rank i a < p.rank i b) :
    (restrictProfileBJ hBG p).rank i a < (restrictProfileBJ hBG p).rank i b := by
  show (if B.Adj i a then _ else _) < (if B.Adj i b then _ else _)
  rw [if_pos ha, if_pos hb]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset B i b).mpr hb, le_rfl⟩, ?_⟩
    intro hmem; have := (Finset.mem_filter.mp hmem).2; omega
  · intro w hw; rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, le_trans hw.2 (le_of_lt hlt)⟩

/-- Greedy matching covering `B` into `A` (`|B| ≤ |A|`, complete between `B` and `A`) so every
`b ∈ B` strictly prefers `ν b ∈ A` to every `ν`-unmatched `a ∈ A`. -/
private lemma exists_greedy_bipartite_cover_bj [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] (p : GraphProfile G) :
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
    have hdisj_ν : ∀ x, (mkEdgeBJ b0 a0).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = b0; · rw [h1]; exact hfix_b0
      by_cases h2 : x = a0; · rw [h2]; exact hfix_a0
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    let ν := unionDisjoint ν' (mkEdgeBJ b0 a0) hdisj_ν
    have hν_b0 : ν.val b0 = a0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_b0, mkEdgeBJ, Equiv.swap_apply_left]
    have hν_a0 : ν.val a0 = b0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_a0, mkEdgeBJ, Equiv.swap_apply_right]
    refine ⟨ν, isAcceptable_unionDisjoint hdisj_ν hacc' (isAcceptable_mkEdgeBJ hba0_adj), ?_, ?_, ?_⟩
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
      have ha_ne : a ≠ a0 := fun h ↦ by rw [h, hν_a0] at hfix_a; exact hba0_ne hfix_a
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

/-- Drop `r` matched pairs from an acceptable matching `ν` supported on `S` (provided `2 * r ≤ |M|`),
yielding an acceptable sub-matching supported on `S` with `|M'| = |M| - 2 * r`. -/
private lemma shrink_matching_bj [DecidableEq α] {G : SimpleGraph α} (S : Finset α) :
    ∀ (r : ℕ) (ν : Matching α),
      IsAcceptable G ν → (∀ x, ν.val x ≠ x → x ∈ S) →
      2 * r ≤ (Finset.univ.filter fun x ↦ ν.val x ≠ x).card →
      ∃ ν' : Matching α, IsAcceptable G ν' ∧
        (∀ x, ν'.val x ≠ x → x ∈ S) ∧
        (Finset.univ.filter fun x ↦ ν'.val x ≠ x).card + 2 * r =
          (Finset.univ.filter fun x ↦ ν.val x ≠ x).card := by
  intro r
  induction r with
  | zero =>
    intro ν hacc hsupp _
    exact ⟨ν, hacc, hsupp, by simp⟩
  | succ r ih =>
    intro ν hacc hsupp hle
    let M := Finset.univ.filter fun x ↦ ν.val x ≠ x
    have hM_pos : 0 < M.card := by dsimp only [M]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hM_pos
    have hmx : ν.val x ≠ x := (Finset.mem_filter.mp hx).2
    let y := ν.val x
    have hxy : x ≠ y := hmx.symm
    have hmy : ν.val y = x := ν.2 x
    let ν1 : Matching α :=
      ⟨(Equiv.swap x y).trans ν.val, by
        intro z
        simp only [Equiv.trans_apply]
        by_cases h1 : z = x
        · subst h1; rw [Equiv.swap_apply_left, hmy, Equiv.swap_apply_left, hmy]
        by_cases h2 : z = y
        · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hnz1 : ν.val z ≠ x := fun h ↦ h2 ((ν.2 z).symm.trans (congrArg ν.val h))
          have hnz2 : ν.val z ≠ y := fun h ↦ h1 ((ν.2 z).symm.trans ((congrArg ν.val h).trans hmy))
          rw [Equiv.swap_apply_of_ne_of_ne hnz1 hnz2, ν.2 z]⟩
    have hν1_x : ν1.val x = x := by show ν.val (Equiv.swap x y x) = x; rw [Equiv.swap_apply_left]; exact hmy
    have hν1_y : ν1.val y = y := by show ν.val (Equiv.swap x y y) = y; rw [Equiv.swap_apply_right]
    have hν1_other : ∀ z, z ≠ x → z ≠ y → ν1.val z = ν.val z := fun z h1 h2 ↦ by
      show ν.val (Equiv.swap x y z) = ν.val z; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hacc1 : IsAcceptable G ν1 := by
      intro z
      by_cases h1 : z = x; · left; rw [h1, hν1_x]
      by_cases h2 : z = y; · left; rw [h2, hν1_y]
      · rw [hν1_other z h1 h2]; exact hacc z
    have hsupp1 : ∀ z, ν1.val z ≠ z → z ∈ S := by
      intro z hz
      by_cases h1 : z = x; · exact absurd (h1 ▸ hν1_x) hz
      by_cases h2 : z = y; · exact absurd (h2 ▸ hν1_y) hz
      · rw [hν1_other z h1 h2] at hz; exact hsupp z hz
    have hM1_eq : (Finset.univ.filter fun z ↦ ν1.val z ≠ z) = (M.erase x).erase y := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, M]
      constructor
      · intro hz
        have h1 : z ≠ x := fun h ↦ hz (h ▸ hν1_x)
        have h2 : z ≠ y := fun h ↦ hz (h ▸ hν1_y)
        rw [hν1_other z h1 h2] at hz
        exact ⟨h2, h1, hz⟩
      · rintro ⟨h2, h1, hz⟩
        rw [hν1_other z h1 h2]; exact hz
    have hy_in : y ∈ M.erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmy]; exact hxy⟩⟩
    have hM1_card : (Finset.univ.filter fun z ↦ ν1.val z ≠ z).card + 2 = M.card := by
      rw [hM1_eq, Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hx]
      have h1 := Finset.card_erase_of_mem hx
      have h2 := Finset.card_pos.mpr ⟨y, hy_in⟩
      omega
    have hM_eq : M.card = (Finset.univ.filter fun x ↦ ν.val x ≠ x).card := rfl
    obtain ⟨ν', hacc', hsupp', hcard'⟩ := ih ν1 hacc1 hsupp1 (by omega)
    exact ⟨ν', hacc', hsupp', by omega⟩

omit [Fintype α] in
/-- Balanced complete-join perfect matching: if `c u ≠ c v → G.Adj u v` and `|S| = 2m` with every
`c`-fiber in `S` of size `≤ m`, then `G[S]` has a perfect matching. -/
private lemma exists_pm_of_balanced_join [DecidableEq α] {β : Type*} [DecidableEq β]
    {G : SimpleGraph α} (c : α → β) (hjoin : ∀ u v, c u ≠ c v → G.Adj u v) :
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
        intro x hx; refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        by_contra hne
        have hmem : c x ∈ C.erase c1 := Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem c hx⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hle := Finset.card_le_card hsub; have := hbal c1; omega
    obtain ⟨c2, hc2_C2, hc2_max⟩ := Finset.exists_max_image (C.erase c1) cnt hC2_ne
    have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2_C2).1
    have hc2_C : c2 ∈ C := Finset.mem_of_mem_erase hc2_C2
    obtain ⟨x, hxS, hcx⟩ := Finset.mem_image.mp hc1_C
    obtain ⟨y, hyS, hcy⟩ := Finset.mem_image.mp hc2_C
    have hxy_adj : G.Adj x y := hjoin x y (by rw [hcx, hcy]; exact hc21.symm)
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
          intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1; have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h2.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx_in] at hle
        have := hbal c1; omega
      by_cases hcol2 : col = c2
      · rw [hcol2]
        have hy_in : y ∈ S.filter fun z ↦ c z = c2 := Finset.mem_filter.mpr ⟨hyS, hcy⟩
        have hsub : (S'.filter fun z ↦ c z = c2) ⊆ (S.filter fun z ↦ c z = c2).erase y := by
          intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1; have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h1.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hy_in] at hle
        have := hbal c2; omega
      · by_contra hgt; push_neg at hgt
        have hsub : (S'.filter fun z ↦ c z = col) ⊆ (S.filter fun z ↦ c z = col) :=
          Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hcnt_col : r + 1 ≤ cnt col := (by omega : r + 1 ≤ _).trans (Finset.card_le_card hsub)
        have hcol_C : col ∈ C := by
          dsimp only [cnt] at hcnt_col
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun z ↦ c z = col).card)
          rw [Finset.mem_filter] at hz; exact Finset.mem_image.mpr ⟨z, hz.1, hz.2⟩
        have hge2 : cnt col ≤ cnt c2 := hc2_max col (Finset.mem_erase.mpr ⟨hcol1, hcol_C⟩)
        have hge1 : cnt c2 ≤ cnt c1 := hc1_max c2 hc2_C
        have h12 : Disjoint (S.filter fun z ↦ c z = c1) (S.filter fun z ↦ c z = c2) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hc21 ((Finset.mem_filter.mp hz2).2.symm.trans (Finset.mem_filter.mp hz1).2)
        have h13 : Disjoint (S.filter fun z ↦ c z = c1) (S.filter fun z ↦ c z = col) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hcol1 ((Finset.mem_filter.mp hz2).2.symm.trans (Finset.mem_filter.mp hz1).2)
        have h23 : Disjoint (S.filter fun z ↦ c z = c2) (S.filter fun z ↦ c z = col) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact hcol2 ((Finset.mem_filter.mp hz2).2.symm.trans (Finset.mem_filter.mp hz1).2)
        have hsub3 : (S.filter fun z ↦ c z = c1) ∪ (S.filter fun z ↦ c z = c2) ∪
            (S.filter fun z ↦ c z = col) ⊆ S :=
          Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
        have hcard3 : ((S.filter fun z ↦ c z = c1) ∪ (S.filter fun z ↦ c z = c2) ∪
            (S.filter fun z ↦ c z = col)).card = cnt c1 + cnt c2 + cnt col := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
            Finset.card_union_of_disjoint h12]
        have hleS : cnt c1 + cnt c2 + cnt col ≤ S.card := hcard3 ▸ Finset.card_le_card hsub3
        omega
    obtain ⟨ν', hacc', hsupp'⟩ := ih S' hS'_card hbal'
    have hdisj : ∀ z, (mkEdgeBJ x y).val z ≠ z → ν'.val z = z := by
      intro z hz
      by_cases h1 : z = x
      · rw [h1]; by_contra hm; have := (hsupp' x).mp hm
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
      by_cases h2 : z = y
      · rw [h2]; by_contra hm; have := (hsupp' y).mp hm
        exact (Finset.mem_erase.mp this).1 rfl
      · exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
    refine ⟨unionDisjoint ν' (mkEdgeBJ x y) hdisj,
      isAcceptable_unionDisjoint hdisj hacc' (isAcceptable_mkEdgeBJ hxy_adj), ?_⟩
    intro z
    constructor
    · intro hz
      by_cases h1 : z = x; · exact h1 ▸ hxS
      by_cases h2 : z = y; · exact h2 ▸ hyS
      by_cases hm : ν'.val z ≠ z
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hsupp' z).mp hm))
      · push_neg at hm; rw [unionDisjoint_apply_of_fixed hdisj hm] at hz
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hz
    · intro hzS
      by_cases h1 : z = x
      · rw [h1, unionDisjoint_apply_of_fixed hdisj (by
          by_contra hm; exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((hsupp' x).mp hm)).2).1 rfl)]
        show Equiv.swap x y x ≠ x; rw [Equiv.swap_apply_left]; exact hxy_ne.symm
      by_cases h2 : z = y
      · rw [h2, unionDisjoint_apply_of_fixed hdisj (by
          by_contra hm; exact (Finset.mem_erase.mp ((hsupp' y).mp hm)).1 rfl)]
        show Equiv.swap x y y ≠ y; rw [Equiv.swap_apply_right]; exact hxy_ne
      · have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hzS⟩⟩
        have hm : ν'.val z ≠ z := (hsupp' z).mpr hzS'
        rw [unionDisjoint_apply_of_moved hdisj hm]; exact hm

omit [Fintype α] in
/-- Complete bipartite matching between two disjoint sets of equal cardinality. -/
private lemma exists_complete_bipartite_pm_bj [DecidableEq α] {G : SimpleGraph α} :
    ∀ (n : ℕ) (A B : Finset α),
      A.card = n → B.card = n → Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ A ∨ x ∈ B) := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB _ _
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB
    subst hAe; subst hBe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun x ↦ by simp [emptyMatching]⟩
  | succ m ih =>
    intro A B hA hB hdisj hadj
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hab : G.Adj a b := hadj a ha b hb
    have hne : a ≠ b := G.ne_of_adj hab
    obtain ⟨ν', hacc', hsupp'⟩ := ih (A.erase a) (B.erase b)
      (by rw [Finset.card_erase_of_mem ha, hA]; omega)
      (by rw [Finset.card_erase_of_mem hb, hB]; omega)
      (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      (fun x hx y hy ↦ hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hfa : ν'.val a = a := by
      by_contra hm
      rcases (hsupp' a).mp hm with h | h
      · exact (Finset.mem_erase.mp h).1 rfl
      · exact Finset.disjoint_left.mp hdisj ha (Finset.mem_of_mem_erase h)
    have hfb : ν'.val b = b := by
      by_contra hm
      rcases (hsupp' b).mp hm with h | h
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hb
      · exact (Finset.mem_erase.mp h).1 rfl
    have hdisj_ν : ∀ x, (mkEdgeBJ a b).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = a; · exact h1 ▸ hfa
      by_cases h2 : x = b; · exact h2 ▸ hfb
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    refine ⟨unionDisjoint ν' (mkEdgeBJ a b) hdisj_ν,
      isAcceptable_unionDisjoint hdisj_ν hacc' (isAcceptable_mkEdgeBJ hab), ?_⟩
    intro x
    constructor
    · intro hx
      by_cases h1 : x = a; · left; exact h1 ▸ ha
      by_cases h2 : x = b; · right; exact h2 ▸ hb
      by_cases hm : ν'.val x ≠ x
      · rcases (hsupp' x).mp hm with h | h
        · left; exact Finset.mem_of_mem_erase h
        · right; exact Finset.mem_of_mem_erase h
      · push_neg at hm; rw [unionDisjoint_apply_of_fixed hdisj_ν hm] at hx
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    · intro hx
      by_cases h1 : x = a
      · rw [h1, unionDisjoint_apply_of_fixed hdisj_ν hfa]; show Equiv.swap a b a ≠ a
        rw [Equiv.swap_apply_left]; exact hne.symm
      by_cases h2 : x = b
      · rw [h2, unionDisjoint_apply_of_fixed hdisj_ν hfb]; show Equiv.swap a b b ≠ b
        rw [Equiv.swap_apply_right]; exact hne
      · have hm : ν'.val x ≠ x := (hsupp' x).mpr (by
          rcases hx with h | h
          · left; exact Finset.mem_erase.mpr ⟨h1, h⟩
          · right; exact Finset.mem_erase.mpr ⟨h2, h⟩)
        rw [unionDisjoint_apply_of_moved hdisj_ν hm]; exact hm

private def inducedOnBJ (G : SimpleGraph α) (S : Finset α) : SimpleGraph α where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless _ h := G.loopless _ h.2.2

/-- The number of moved vertices of any matching (involution) is even. -/
private lemma two_dvd_card_moved_bj [DecidableEq α] (μ : Matching α) :
    2 ∣ (Finset.univ.filter fun x ↦ μ.val x ≠ x).card := by
  have haux : ∀ (n : ℕ) (S : Finset α), S.card = n →
      (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x) → 2 ∣ S.card := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hS hinv
      by_cases hemp : S = ∅
      · rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have ⟨hmxS, hmx⟩ := hinv x hx
        let S' := (S.erase x).erase (μ.val x)
        have hmx_in : μ.val x ∈ S.erase x := Finset.mem_erase.mpr ⟨hmx, hmxS⟩
        have hS'_card : S'.card + 2 = S.card := by
          rw [Finset.card_erase_of_mem hmx_in, Finset.card_erase_of_mem hx]
          have := Finset.card_pos.mpr ⟨μ.val x, hmx_in⟩
          have := Finset.card_erase_of_mem hx
          omega
        have hinv' : ∀ z ∈ S', μ.val z ∈ S' ∧ μ.val z ≠ z := by
          intro z hz
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          have ⟨hmzS, hmz⟩ := hinv z hz2.2
          refine ⟨Finset.mem_erase.mpr ⟨fun h ↦ hz2.1 (by rw [← μ.2 z, h, μ.2 x]),
            Finset.mem_erase.mpr ⟨fun h ↦ hz1.1 (by rw [← μ.2 z, h]), hmzS⟩⟩, hmz⟩
        obtain ⟨r, hr⟩ := ih S'.card (by omega) S' rfl hinv'
        exact ⟨r + 1, by omega⟩
  exact haux _ _ rfl (fun x hx ↦ by
    have hmx := (Finset.mem_filter.mp hx).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hmx (h.symm.trans (μ.2 x))⟩, hmx⟩)

/-- **Main Theorem 31 (`GraphBound` form).** Every even-order finite simple graph `G` with
`Δ(G) ≤ 2 * k` that is a complete join of arbitrary bipartite graphs satisfies `GraphBound G k`. -/
theorem graphBound_of_even_bipartite_join {β : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : α → β) (col : α → Bool)
    (hjoin : ∀ u v, c u ≠ c v → G.Adj u v)
    (hbip : ∀ u v, c u = c v → G.Adj u v → col u ≠ col v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨μ0, hmax⟩ := exists_max_good_matching G p k
  let U : Finset α := Finset.univ.filter fun x ↦ μ0.val x = x
  have hU_even : 2 ∣ U.card := by
    obtain ⟨t, ht⟩ := heven
    have hP_even : 2 ∣ (Finset.univ.filter fun x ↦ μ0.val x ≠ x).card :=
      two_dvd_card_moved_bj μ0
    have hsum : (Finset.univ.filter fun x ↦ μ0.val x ≠ x).card + U.card = Fintype.card α := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
        (p := fun x ↦ μ0.val x = x)
      simp only [Finset.card_univ] at h1
      have hneg : (Finset.univ.filter fun x ↦ ¬μ0.val x = x) =
          Finset.univ.filter fun x ↦ μ0.val x ≠ x := rfl
      rw [hneg] at h1
      change U.card + (Finset.univ.filter fun x ↦ μ0.val x ≠ x).card = Fintype.card α at h1
      omega
    obtain ⟨r, hr⟩ := hP_even
    exact ⟨t - r, by omega⟩
  obtain ⟨m, hU_card⟩ := hU_even
  by_cases hbal : ∀ b : β, (U.filter fun x ↦ c x = b).card ≤ m
  · obtain ⟨ν, hacc, hsupp⟩ := exists_pm_of_balanced_join c hjoin m U hU_card hbal
    have hdisj : ∀ x, ν.val x ≠ x → μ0.val x = x := fun x hx ↦
      (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    have hcov : ∀ u, μ0.val u = u → ν.val u = u → G.degree u = 2 * k →
        ∀ v, μ0.val v = v → ¬G.Adj u v := fun u hfu hνu _ _ _ _ ↦
      ((hsupp u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩)) hνu
    exact ⟨unionDisjoint μ0 ν hdisj,
      isKStable_union_of_covers_highDeg p hdeg hmax hacc hdisj hcov⟩
  · push_neg at hbal
    obtain ⟨b0, hb0⟩ := hbal
    let U1 : Finset α := U.filter fun x ↦ c x = b0
    let U2 : Finset α := U.filter fun x ↦ c x ≠ b0
    have hU12_disj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hU12_sum : U1.card + U2.card = 2 * m := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := U) (p := fun x ↦ c x = b0)
      change U1.card + U2.card = U.card at h1
      omega
    have hU1_gt_U2 : U2.card < U1.card := by
      have hb0' : m < U1.card := hb0
      omega
    have hcross : ∀ u ∈ U1, ∀ v ∈ U2, G.Adj u v := fun u hu v hv ↦
      hjoin u v (by
        rw [(Finset.mem_filter.mp hu).2]; exact Ne.symm (Finset.mem_filter.mp hv).2)
    let B : SimpleGraph α := inducedOnBJ G U1
    letI : DecidableRel B.Adj := Classical.decRel _
    have hBG : B ≤ G := fun _ _ h ↦ h.2.2
    have hB_bip : ∀ u v, B.Adj u v → col u ≠ col v := fun u v h ↦
      hbip u v ((Finset.mem_filter.mp h.1).2.trans (Finset.mem_filter.mp h.2.1).2.symm) h.2.2
    obtain ⟨ν1, hν1_accB, hν1_stabB⟩ :=
      graphBound_one_of_bipartite col hB_bip (restrictProfileBJ hBG p)
    have hν1_acc : IsAcceptable G ν1 := fun x ↦ by
      rcases hν1_accB x with h | h
      · exact Or.inl h
      · exact Or.inr (hBG h)
    have hν1_supp : ∀ x, ν1.val x ≠ x → x ∈ U1 := fun x hx ↦
      ((hν1_accB x).resolve_left hx).1
    let M1 : Finset α := Finset.univ.filter fun x ↦ ν1.val x ≠ x
    let I : Finset α := U1.filter fun x ↦ ν1.val x = x
    have hM1_eq : M1 = U1.filter fun x ↦ ν1.val x ≠ x := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M1]
      exact ⟨fun h ↦ ⟨hν1_supp x h, h⟩, fun h ↦ h.2⟩
    have hI_M1_sum : I.card + M1.card = U1.card := by
      rw [hM1_eq]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := U1) (p := fun x ↦ ν1.val x = x)
    obtain ⟨q, hq⟩ := two_dvd_card_moved_bj ν1
    have hM1_card : M1.card = 2 * q := by dsimp [M1]; omega
    by_cases hI_le : I.card ≤ U2.card
    · -- Subcase 2a: shrink `ν1` by `(U2.card - I.card)/2` pairs, then match remaining `U1` to `U2`
      have heven_diff : 2 ∣ (U2.card - I.card) := by omega
      obtain ⟨r, hr⟩ := heven_diff
      have h2r_le : 2 * r ≤ M1.card := by omega
      obtain ⟨ν1', hν1'_acc, hν1'_supp, hν1'_card⟩ :=
        shrink_matching_bj U1 r ν1 hν1_acc hν1_supp h2r_le
      let I' : Finset α := U1.filter fun x ↦ ν1'.val x = x
      have hM1'_eq : (Finset.univ.filter fun x ↦ ν1'.val x ≠ x) =
          U1.filter fun x ↦ ν1'.val x ≠ x := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨hν1'_supp x h, h⟩, fun h ↦ h.2⟩
      have hI'_sum : I'.card + (Finset.univ.filter fun x ↦ ν1'.val x ≠ x).card = U1.card := by
        rw [hM1'_eq]
        exact Finset.filter_card_add_filter_neg_card_eq_card (s := U1) (p := fun x ↦ ν1'.val x = x)
      have hI'_card : I'.card = U2.card := by omega
      have hI'_U2_disj : Disjoint I' U2 := hU12_disj.mono_left (Finset.filter_subset _ _)
      have hI'_U2_adj : ∀ a ∈ I', ∀ b ∈ U2, G.Adj a b := fun a ha b hb ↦
        hcross a (Finset.mem_filter.mp ha).1 b hb
      obtain ⟨ν2, hν2_acc, hν2_supp⟩ :=
        exists_complete_bipartite_pm_bj U2.card I' U2 hI'_card rfl hI'_U2_disj hI'_U2_adj
      have hdisj12 : ∀ x, ν2.val x ≠ x → ν1'.val x = x := by
        intro x hx
        rcases (hν2_supp x).mp hx with h | h
        · exact (Finset.mem_filter.mp h).2
        · by_contra hm
          exact Finset.disjoint_left.mp hU12_disj (hν1'_supp x hm) h
      let ν := unionDisjoint ν1' ν2 hdisj12
      have hν_acc : IsAcceptable G ν := isAcceptable_unionDisjoint hdisj12 hν1'_acc hν2_acc
      have hν_disj0 : ∀ x, ν.val x ≠ x → μ0.val x = x := by
        intro x hx
        by_cases h1 : ν1'.val x ≠ x
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hν1'_supp x h1)).1).2
        · push_neg at h1
          rw [unionDisjoint_apply_of_fixed hdisj12 h1] at hx
          rcases (hν2_supp x).mp hx with h | h
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hν_cov : ∀ u, μ0.val u = u → ν.val u = u → G.degree u = 2 * k →
          ∀ v, μ0.val v = v → ¬G.Adj u v := by
        intro u hfu hνu _ _ _ _
        have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu⟩
        by_cases h1 : ν1'.val u ≠ u
        · rw [unionDisjoint_apply_of_moved hdisj12 h1] at hνu; exact h1 hνu
        · push_neg at h1
          rw [unionDisjoint_apply_of_fixed hdisj12 h1] at hνu
          have hmv : ν2.val u ≠ u := (hν2_supp u).mpr (by
            by_cases hcu : c u = b0
            · left; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huU, hcu⟩, h1⟩
            · right; exact Finset.mem_filter.mpr ⟨huU, hcu⟩)
          exact hmv hνu
      exact ⟨unionDisjoint μ0 ν hν_disj0,
        isKStable_union_of_covers_highDeg p hdeg hmax hν_acc hν_disj0 hν_cov⟩
    · -- Subcase 2b: `U2.card < I.card`; cover `U2` greedily into `I`, combine `ν1 ∪ ν2`
      have hU2_le_I : U2.card ≤ I.card := by omega
      have hI_U2_disj : Disjoint I U2 := hU12_disj.mono_left (Finset.filter_subset _ _)
      have hU2_I_adj : ∀ b ∈ U2, ∀ a ∈ I, G.Adj b a := fun b hb a ha ↦
        (hcross a (Finset.mem_filter.mp ha).1 b hb).symm
      obtain ⟨ν2, hν2_acc, hν2_supp, hν2_cov, hν2_greed⟩ :=
        exists_greedy_bipartite_cover_bj p U2.card I U2 rfl hU2_le_I hI_U2_disj hU2_I_adj
      have hdisj12 : ∀ x, ν2.val x ≠ x → ν1.val x = x := by
        intro x hx
        rcases hν2_supp x hx with h | h
        · exact (Finset.mem_filter.mp h).2
        · by_contra hm
          exact Finset.disjoint_left.mp hU12_disj (hν1_supp x hm) h
      let ν := unionDisjoint ν1 ν2 hdisj12
      have hν_acc : IsAcceptable G ν := isAcceptable_unionDisjoint hdisj12 hν1_acc hν2_acc
      have hν_disj0 : ∀ x, ν.val x ≠ x → μ0.val x = x := by
        intro x hx
        by_cases h1 : ν1.val x ≠ x
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hν1_supp x h1)).1).2
        · push_neg at h1
          rw [unionDisjoint_apply_of_fixed hdisj12 h1] at hx
          rcases hν2_supp x hx with h | h
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      let μ := unionDisjoint μ0 ν hν_disj0
      refine ⟨μ, isAcceptable_unionDisjoint hν_disj0 hmax.1 hν_acc, ?_⟩
      -- Helper properties of `I` from `1`-stability of `ν1` on `B`
      have hI_indep : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
        intro a ha b hb hadj
        have hBadj : B.Adj a b := ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hadj⟩
        have hfa : ν1.val a = a := (Finset.mem_filter.mp ha).2
        have hfb : ν1.val b = b := (Finset.mem_filter.mp hb).2
        have h1 : (restrictProfileBJ hBG p).rank a b + 1 ≤
            (restrictProfileBJ hBG p).rank a (ν1.val a) := by
          rw [hfa, (restrictProfileBJ hBG p).rank_self]
          have := (restrictProfileBJ hBG p).rank_le a b hBadj; omega
        have h2 : (restrictProfileBJ hBG p).rank b a + 1 ≤
            (restrictProfileBJ hBG p).rank b (ν1.val b) := by
          rw [hfb, (restrictProfileBJ hBG p).rank_self]
          have := (restrictProfileBJ hBG p).rank_le b a hBadj.symm; omega
        exact hν1_stabB a b ⟨hBadj, by rw [hfa]; exact G.ne_of_adj hadj, h1, h2⟩
      have hM1_pref : ∀ x, ν1.val x ≠ x → ∀ a ∈ I, G.Adj x a →
          p.rank x (ν1.val x) < p.rank x a := by
        intro x hmx a ha hadj
        have hxU1 : x ∈ U1 := hν1_supp x hmx
        have haU1 : a ∈ U1 := (Finset.mem_filter.mp ha).1
        have hfa : ν1.val a = a := (Finset.mem_filter.mp ha).2
        have hBadj_xa : B.Adj x a := ⟨hxU1, haU1, hadj⟩
        have hBadj_xm : B.Adj x (ν1.val x) := (hν1_accB x).resolve_left hmx
        have hne_am : a ≠ ν1.val x := by
          intro heq
          have : ν1.val a = x := by rw [heq, ν1.2 x]
          rw [hfa] at this
          exact hmx (by rw [← heq, this])
        by_contra hge; push_neg at hge
        have hlt : p.rank x a < p.rank x (ν1.val x) := by
          have hne_rk : p.rank x a ≠ p.rank x (ν1.val x) := fun h ↦
            hne_am (p.rank_inj x a (ν1.val x) hadj (hBG hBadj_xm) h)
          omega
        have hr1 : (restrictProfileBJ hBG p).rank x a + 1 ≤
            (restrictProfileBJ hBG p).rank x (ν1.val x) :=
          restrictProfileBJ_rank_lt hBG p hBadj_xa hBadj_xm hlt
        have hr2 : (restrictProfileBJ hBG p).rank a x + 1 ≤
            (restrictProfileBJ hBG p).rank a (ν1.val a) := by
          rw [hfa, (restrictProfileBJ hBG p).rank_self]
          have := (restrictProfileBJ hBG p).rank_le a x hBadj_xa.symm; omega
        exact hν1_stabB x a ⟨hBadj_xa, hne_am.symm, hr1, hr2⟩
      -- Helper: any vertex fixed by `ν` in `U` lies in `I` and is fixed by both `ν1` and `ν2`
      have hfix_mem_I : ∀ x ∈ U, ν.val x = x → x ∈ I ∧ ν2.val x = x := by
        intro x hxU hfx
        have h1 : ν1.val x = x := by
          by_contra hm
          rw [unionDisjoint_apply_of_moved hdisj12 hm] at hfx; exact hm hfx
        have h2 : ν2.val x = x := by
          rw [unionDisjoint_apply_of_fixed hdisj12 h1] at hfx; exact hfx
        have hcx : c x = b0 := by
          by_contra hne
          have hxU2 : x ∈ U2 := Finset.mem_filter.mpr ⟨hxU, hne⟩
          have hcov := hν2_cov x hxU2
          rw [h2] at hcov
          exact Finset.disjoint_left.mp hI_U2_disj hcov hxU2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxU, hcx⟩, h1⟩, h2⟩
      -- Check `IsKStable G p.rank k μ`
      have hblock_one : ∀ i j, i ∈ U → j ∈ U → G.Adj i j →
          ν.val i ≠ i → ν.val j = j → ¬ (p.rank i j + k ≤ p.rank i (ν.val i)) := by
        intro i j hiU hjU hadj hmi hfj hblk
        obtain ⟨hjI, hfj2⟩ := hfix_mem_I j hjU hfj
        by_cases h1i : ν1.val i ≠ i
        · rw [unionDisjoint_apply_of_moved hdisj12 h1i] at hblk
          have hlt := hM1_pref i h1i j hjI hadj
          omega
        · push_neg at h1i
          rw [unionDisjoint_apply_of_fixed hdisj12 h1i] at hmi hblk
          rcases hν2_supp i hmi with hiI | hiU2
          · exact hI_indep i hiI j hjI hadj
          · have hlt := hν2_greed i hiU2 j hjI hfj2
            omega
      intro i j ⟨hadj, _, hbi, hbj⟩
      have hfi : μ0.val i = i := by
        by_contra hmi
        change p.rank i j + k ≤ p.rank i ((unionDisjoint μ0 ν hν_disj0).val i) at hbi
        rw [unionDisjoint_apply_of_moved hν_disj0 hmi] at hbi
        have := hmax.2.1 i hmi; have := p.rank_pos i j hadj; omega
      have hfj : μ0.val j = j := by
        by_contra hmj
        change p.rank j i + k ≤ p.rank j ((unionDisjoint μ0 ν hν_disj0).val j) at hbj
        rw [unionDisjoint_apply_of_moved hν_disj0 hmj] at hbj
        have := hmax.2.1 j hmj; have := p.rank_pos j i hadj.symm; omega
      change p.rank i j + k ≤ p.rank i ((unionDisjoint μ0 ν hν_disj0).val i) at hbi
      change p.rank j i + k ≤ p.rank j ((unionDisjoint μ0 ν hν_disj0).val j) at hbj
      rw [unionDisjoint_apply_of_fixed hν_disj0 hfi] at hbi
      rw [unionDisjoint_apply_of_fixed hν_disj0 hfj] at hbj
      have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
      have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
      by_cases hmi : ν.val i ≠ i
      · by_cases hmj : ν.val j ≠ j
        · have hri := p.rank_le i (ν.val i) ((hν_acc i).resolve_left hmi)
          have hrj := p.rank_le j (ν.val j) ((hν_acc j).resolve_left hmj)
          have := hdeg i; have := hdeg j
          exact hmax.2.2 i j hfi hfj hadj ⟨by omega, by omega⟩
        · push_neg at hmj
          exact hblock_one i j hiU hjU hadj hmi hmj hbi
      · push_neg at hmi
        by_cases hmj : ν.val j ≠ j
        · exact hblock_one j i hjU hiU hadj.symm hmj hmi hbj
        · push_neg at hmj
          obtain ⟨hiI, _⟩ := hfix_mem_I i hiU hmi
          obtain ⟨hjI, _⟩ := hfix_mem_I j hjU hmj
          exact hI_indep i hiI j hjI hadj

/-- **Theorem 31(1) (general even-order join of arbitrary bipartite graphs).** -/
theorem graphThreshold_le_of_even_bipartite_join {β : Type*} {G : SimpleGraph α}
    [DecidableRel G.Adj]
    (c : α → β) (col : α → Bool)
    (hjoin : ∀ u v, c u ≠ c v → G.Adj u v)
    (hbip : ∀ u v, c u = c v → G.Adj u v → col u ≠ col v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le hk (graphBound_of_even_bipartite_join c col hjoin hbip heven hdeg)

/-- **Theorem 31(2) (even-order complete join of two bipartite subgraphs).** -/
theorem graphThreshold_le_of_even_two_bipartite_join {G : SimpleGraph α} [DecidableRel G.Adj]
    (side : α → Bool) (col : α → Bool)
    (hcross : ∀ u v, side u ≠ side v → G.Adj u v)
    (hbip : ∀ u v, side u = side v → G.Adj u v → col u ≠ col v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    graphThreshold G ≤ k :=
  graphThreshold_le_of_even_bipartite_join side col hcross hbip heven hk hdeg

/-- The complete graph join `G₁ ∨ G₂` on `α ⊕ β`: edges within `G₁`, edges within `G₂`, and all
edges between `α` and `β`. -/
def joinGraph {β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) : SimpleGraph (α ⊕ β) where
  Adj u v := match u, v with
    | Sum.inl a₁, Sum.inl a₂ => G₁.Adj a₁ a₂
    | Sum.inr b₁, Sum.inr b₂ => G₂.Adj b₁ b₂
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact G₁.symm h
    · trivial
    · trivial
    · exact G₂.symm h
  loopless := by
    rintro (a | b) h
    · exact G₁.loopless a h
    · exact G₂.loopless b h

instance instDecidableRelJoinGraph {β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (joinGraph G₁ G₂).Adj := by
  rintro (a₁ | b₁) (a₂ | b₂)
  · exact inferInstanceAs (Decidable (G₁.Adj a₁ a₂))
  · exact isTrue trivial
  · exact isTrue trivial
  · exact inferInstanceAs (Decidable (G₂.Adj b₁ b₂))

/-- **Theorem 31(3) (explicit binary graph join `G₁ ∨ G₂` of any two bipartite graphs).** -/
theorem graphThreshold_joinGraph_le_of_even_bipartite {β : Type*} [Fintype β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (col₁ : α → Bool) (hcol₁ : ∀ u v, G₁.Adj u v → col₁ u ≠ col₁ v)
    (col₂ : β → Bool) (hcol₂ : ∀ u v, G₂.Adj u v → col₂ u ≠ col₂ v)
    (heven : 2 ∣ (Fintype.card α + Fintype.card β))
    {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, (joinGraph G₁ G₂).degree v ≤ 2 * k) :
    graphThreshold (joinGraph G₁ G₂) ≤ k := by
  refine graphThreshold_le_of_even_bipartite_join
    (Sum.elim (fun _ ↦ false) (fun _ ↦ true))
    (Sum.elim col₁ col₂) ?_ ?_ (by simpa [Fintype.card_sum] using heven) hk hdeg
  · rintro (a₁ | b₁) (a₂ | b₂) hne
    · exact absurd rfl hne
    · trivial
    · trivial
    · exact absurd rfl hne
  · rintro (a₁ | b₁) (a₂ | b₂) heq hadj
    · exact hcol₁ a₁ a₂ hadj
    · simp at heq
    · simp at heq
    · exact hcol₂ b₁ b₂ hadj

/-- **Theorem 31(4) (even-order `4`-colorable graphs with complete `{0,1}`–`{2,3}` cross edges).** -/
theorem graphThreshold_le_of_even_four_coloring_cross_complete {G : SimpleGraph α}
    [DecidableRel G.Adj]
    (c : α → Fin 4)
    (hproper : ∀ u v, G.Adj u v → c u ≠ c v)
    (hcross : ∀ u v, (c u).val / 2 ≠ (c v).val / 2 → G.Adj u v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    graphThreshold G ≤ k := by
  refine graphThreshold_le_of_even_bipartite_join
    (fun x ↦ (c x).val / 2)
    (fun x ↦ decide ((c x).val % 2 = 0))
    hcross ?_ heven hk hdeg
  intro u v hdiv hadj hmod
  dsimp only at hdiv
  have hne : c u ≠ c v := hproper u v hadj
  have hval_ne : (c u).val ≠ (c v).val := fun h ↦ hne (Fin.ext h)
  have hu4 : (c u).val < 4 := (c u).isLt
  have hv4 : (c v).val < 4 := (c v).isLt
  have hmod_iff : ((c u).val % 2 = 0) ↔ ((c v).val % 2 = 0) := by
    simpa [decide_eq_decide] using hmod
  omega

end EvenBipartiteJoin

end Roommates
