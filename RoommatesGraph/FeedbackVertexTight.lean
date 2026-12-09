import RoommatesGraph.FeedbackVertexSet
import RoommatesGraph.VertexCoverGeneral
import RoommatesGraph.VertexCoverSubTwo
import RoommatesGraph.Transport
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tighter feedback vertex set stability bounds and sharp linear separation (Theorem 54)

Strengthens both sides of Theorem 53 (`RoommatesGraph/FeedbackVertexSet.lean`), shrinking the
asymptotic feedback-vertex-set slope interval `F(t) / t` from `[3 / 4, 3]` to `[1, 5 / 2]`,
establishing `F(t) ≤ 2t + 1` for all `1 ≤ t ≤ 6`, narrowing `F(2) ∈ {4, 5}`, and strictly
separating `F(t)` from the vertex-cover extremal function `V(t)` for every `t ≥ 1`:

* `exists_indep_transversal_of_isAcyclic_asym`: asymmetric forest independent transversal theorem:
  if `G` is a finite acyclic graph and `L : Fin n → Finset α` satisfies `n + i.1 ≤ (L i).card`
  for every `i : Fin n`, then there exists an injective independent transversal `f : Fin n → α`.
* `graphBound_of_feedbackVertexSet_tight` / `graphThreshold_le_of_feedbackVertexSet_tight`:
  for every finite simple graph `G` with a nonempty feedback vertex set `S`,
  `K(G) ≤ max (2 * S.card + 1) ((5 * S.card - 3) / 2)` with **no maximum-degree cap on `G`**.
* `graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six`:
  `1 ≤ fvs(G) ≤ 6 ⇒ K(G) ≤ 2 * fvs(G) + 1` (no degree cap).
* `FvsLower`: explicit connected `3t(2t^2 + 4t + 1)`-vertex family with a `t`-vertex feedback vertex set
  `FvsLower.S t` (in fact `fvs(G t) = t`, since `G t` contains `t` vertex-disjoint triangles) and
  `t + 2 ≤ K(G t)` for every `t ≥ 1`, yielding `F(t) ≥ t + 2`, `F(2) ∈ {4, 5}`, and strict
  separation `K(G) + 2 ≤ K(FvsLower.G t)` (and `K(G) + 4 ≤ K(FvsLower.G t)` for `t ≥ 5`)
  over all graphs with vertex cover `≤ t`.
-/

namespace Roommates

section FeedbackVertexTightUpper

/-! ### Part 1: Asymmetric forest independent transversal theorem -/

/-- **Theorem 54a (asymmetric forest independent transversal theorem).**
In any finite acyclic graph `G`, if `L : Fin n → Finset α` satisfies `n + i.1 ≤ (L i).card` for
every `i : Fin n` (list sizes `n, n + 1, …, 2n - 1`), then there exists an injective independent
transversal `f : Fin n → α` with `f i ∈ L i` and `¬ G.Adj (f i) (f j)`. -/
theorem exists_indep_transversal_of_isAcyclic_asym {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hacyc : G.IsAcyclic) :
    ∀ (n : ℕ) (L : Fin n → Finset α),
      (∀ i : Fin n, n + i.1 ≤ (L i).card) →
      ∃ f : Fin n → α,
        (∀ i : Fin n, f i ∈ L i) ∧
        Function.Injective f ∧
        (∀ i j : Fin n, ¬ G.Adj (f i) (f j)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro L hL
    let U : Finset α := Finset.univ.biUnion L
    have hU : U.Nonempty := by
      have h0 : 1 ≤ (L ⟨0, Nat.succ_pos n⟩).card := by
        have := hL ⟨0, Nat.succ_pos n⟩
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
      exact ⟨w, Finset.mem_biUnion.mpr ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _, hw⟩⟩
    obtain ⟨v, hvU, hvdeg⟩ := exists_deg_le_one_of_isAcyclic hacyc U hU
    let Sv : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ v ∈ L i)
    have hSv : Sv.Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hvU
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let j : Fin (n + 1) := Sv.min' hSv
    have hj_mem : v ∈ L j := (Finset.mem_filter.mp (Finset.min'_mem Sv hSv)).2
    have hj_min : ∀ i : Fin (n + 1), i < j → v ∉ L i := by
      intro i hilt hvi
      have hiSv : i ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      exact absurd (Finset.min'_le Sv i hiSv) (not_le.mpr hilt)
    let Nv : Finset α := U.filter (fun u ↦ G.Adj v u)
    have hNv_card : Nv.card ≤ 1 := hvdeg
    let B : Finset α := insert v Nv
    have hB_card : B.card ≤ 2 := by
      have h1 : B.card ≤ Nv.card + 1 := Finset.card_insert_le v Nv
      omega
    let L' : Fin n → Finset α := fun i ↦ L (j.succAbove i) \ B
    have hL' : ∀ i : Fin n, n + i.1 ≤ (L' i).card := by
      intro i
      have hsum : (L (j.succAbove i) \ B).card + (L (j.succAbove i) ∩ B).card =
          (L (j.succAbove i)).card := Finset.card_sdiff_add_card_inter _ _
      by_cases hlt : i.castSucc < j
      · have hval : j.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt j i hlt
        have hv_not : v ∉ L (j.succAbove i) := hj_min (j.succAbove i) (hval ▸ hlt)
        have hinter_sub : L (j.succAbove i) ∩ B ⊆ Nv := by
          intro x hx
          rw [Finset.mem_inter] at hx
          rcases Finset.mem_insert.mp hx.2 with rfl | hxNv
          · exact absurd hx.1 hv_not
          · exact hxNv
        have hinter : (L (j.succAbove i) ∩ B).card ≤ 1 :=
          le_trans (Finset.card_le_card hinter_sub) hNv_card
        have hLi := hL (j.succAbove i)
        have hidx : (j.succAbove i).1 = i.1 := by rw [hval]; rfl
        show n + i.1 ≤ (L (j.succAbove i) \ B).card
        omega
      · have hle : j ≤ i.castSucc := not_lt.mp hlt
        have hval : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i hle
        have hinter : (L (j.succAbove i) ∩ B).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) hB_card
        have hLi := hL (j.succAbove i)
        have hidx : (j.succAbove i).1 = i.1 + 1 := by rw [hval]; rfl
        show n + i.1 ≤ (L (j.succAbove i) \ B).card
        omega
    obtain ⟨f', hf'mem, hf'inj, hf'indep⟩ := ih L' hL'
    let f : Fin (n + 1) → α := j.insertNth v f'
    have hf_notB : ∀ i : Fin n, f' i ∉ B := fun i ↦ (Finset.mem_sdiff.mp (hf'mem i)).2
    have hf_inU : ∀ i : Fin n, f' i ∈ U := fun i ↦
      Finset.mem_biUnion.mpr ⟨j.succAbove i, Finset.mem_univ _,
        (Finset.mem_sdiff.mp (hf'mem i)).1⟩
    have hf_ne_v : ∀ i : Fin n, f' i ≠ v := fun i h ↦
      hf_notB i (h ▸ Finset.mem_insert_self v Nv)
    have hf_notAdj_v : ∀ i : Fin n, ¬ G.Adj v (f' i) := fun i hadj ↦
      hf_notB i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hf_inU i, hadj⟩))
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x
      by_cases hxj : x = j
      · subst hxj
        simp only [f, Fin.insertNth_apply_same]
        exact hj_mem
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
        simp only [f, Fin.insertNth_apply_succAbove]
        exact (Finset.mem_sdiff.mp (hf'mem i)).1
    · intro x y hxy
      by_cases hxj : x = j
      · subst hxj
        by_cases hyj : y = j
        · exact hyj.symm
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hyj
          simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
          exact absurd hxy.symm (hf_ne_v i)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
        by_cases hyj : y = j
        · subst hyj
          simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
          exact absurd hxy (hf_ne_v i)
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hyj
          simp only [f, Fin.insertNth_apply_succAbove] at hxy
          exact congrArg j.succAbove (hf'inj hxy)
    · intro x y
      by_cases hxj : x = j
      · subst hxj
        by_cases hyj : y = j
        · subst hyj
          simp only [f, Fin.insertNth_apply_same]
          exact G.loopless v
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hyj
          simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact hf_notAdj_v i
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
        by_cases hyj : y = j
        · subst hyj
          simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact fun h ↦ hf_notAdj_v i h.symm
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hyj
          simp only [f, Fin.insertNth_apply_succAbove]
          exact hf'indep i i'

/-! ### Part 2: Maximal mutual-top-`k` matching inside `S` and oriented-graph out-degree bound -/

/-- Every subset `S` admits an acceptable matching `μ₀` supported on an even-cardinality subset
`S \ R` whose matched edges are mutual top-`k` pairs, leaving a residual set `R ⊆ S` with no
mutual top-`k` edge. -/
lemma exists_maximal_mutual_top_matching {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (k : ℕ) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∃ (R : Finset α) (m : ℕ) (μ₀ : Matching α),
        R ⊆ S ∧
        (S \ R).card = 2 * m ∧
        2 * m + R.card = S.card ∧
        IsAcceptable G μ₀ ∧
        (∀ x, x ∉ S \ R → μ₀.val x = x) ∧
        (∀ s ∈ S \ R, p.rank s (μ₀.val s) ≤ k) ∧
        (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → p.rank u v ≤ k → ¬ (p.rank v u ≤ k)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hex : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ p.rank u v ≤ k ∧ p.rank v u ≤ k
    · obtain ⟨u, huS, v, hvS, hadj, hruv, hrvu⟩ := hex
      have huv : u ≠ v := G.ne_of_adj hadj
      let S' : Finset α := (S.erase u).erase v
      have hv_in_erase : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have hS'_card : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase u).card := by
          rw [Finset.card_erase_of_mem hv_in_erase]
          have := Finset.card_pos.mpr ⟨v, hv_in_erase⟩
          omega
        have h2 : (S.erase u).card + 1 = S.card := by
          rw [Finset.card_erase_of_mem huS]
          have := Finset.card_pos.mpr ⟨u, huS⟩
          omega
        omega
      have hS'_lt : S'.card < n := by omega
      obtain ⟨R, m, μ', hRS', hSR'_card, hmR', hμ'_acc, hμ'_out, hμ'_rank, hR_no⟩ :=
        ih S'.card hS'_lt S' rfl
      have hS'_sub : S' ⊆ S :=
        Finset.Subset.trans (Finset.erase_subset v _) (Finset.erase_subset u _)
      have hRS : R ⊆ S := Finset.Subset.trans hRS' hS'_sub
      have hu_notS' : u ∉ S' := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hv_notS' : v ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hu_notR : u ∉ R := fun h ↦ hu_notS' (hRS' h)
      have hv_notR : v ∉ R := fun h ↦ hv_notS' (hRS' h)
      have hSR_eq : S \ R = insert u (insert v (S' \ R)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, S', Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hxR⟩
          by_cases hxu : x = u
          · left; exact hxu
          · by_cases hxv : x = v
            · right; left; exact hxv
            · right; right; exact ⟨⟨hxv, hxu, hxS⟩, hxR⟩
        · rintro (rfl | rfl | ⟨⟨_, _, hxS⟩, hxR⟩)
          · exact ⟨huS, hu_notR⟩
          · exact ⟨hvS, hv_notR⟩
          · exact ⟨hxS, hxR⟩
      have hv_notSR' : v ∉ S' \ R := fun h ↦ hv_notS' (Finset.mem_sdiff.mp h).1
      have hu_not_ins : u ∉ insert v (S' \ R) := by
        simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
        exact ⟨huv, fun h ↦ hu_notS' h.1⟩
      have hSR_card : (S \ R).card = 2 * (m + 1) := by
        rw [hSR_eq, Finset.card_insert_of_notMem hu_not_ins,
          Finset.card_insert_of_notMem hv_notSR', hSR'_card]
        omega
      let μuv : Matching α := swapMatching u v
      have hdj : ∀ x, μuv.val x ≠ x → μ'.val x = x := by
        intro x hx
        by_cases hxu : x = u
        · rw [hxu]; exact hμ'_out u (fun h ↦ hu_notS' (Finset.mem_sdiff.mp h).1)
        · by_cases hxv : x = v
          · rw [hxv]; exact hμ'_out v (fun h ↦ hv_notS' (Finset.mem_sdiff.mp h).1)
          · exact absurd (swapMatching_apply_of_ne hxu hxv) hx
      let μ₀ : Matching α := unionDisjoint μ' μuv hdj
      refine ⟨R, m + 1, μ₀, hRS, hSR_card, by omega,
        isAcceptable_unionDisjoint hdj hμ'_acc (isAcceptable_swapMatching hadj), ?_, ?_, hR_no⟩
      · intro x hx
        rw [hSR_eq] at hx
        have hxu : x ≠ u := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
        have hxv : x ≠ v := fun h ↦
          hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hxSR' : x ∉ S' \ R := fun h ↦
          hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        rw [unionDisjoint_apply_of_fixed hdj (hμ'_out x hxSR')]
        exact swapMatching_apply_of_ne hxu hxv
      · intro s hs
        rw [hSR_eq] at hs
        rcases Finset.mem_insert.mp hs with hsu | hs'
        · rw [hsu, unionDisjoint_apply_of_fixed hdj
            (hμ'_out u (fun h ↦ hu_notS' (Finset.mem_sdiff.mp h).1)),
            swapMatching_apply_left]
          exact hruv
        · rcases Finset.mem_insert.mp hs' with hsv | hs''
          · rw [hsv, unionDisjoint_apply_of_fixed hdj
              (hμ'_out v (fun h ↦ hv_notS' (Finset.mem_sdiff.mp h).1)),
              swapMatching_apply_right]
            exact hrvu
          · have hsu : s ≠ u := fun h ↦ hu_notS' (h ▸ (Finset.mem_sdiff.mp hs'').1)
            have hsv : s ≠ v := fun h ↦ hv_notS' (h ▸ (Finset.mem_sdiff.mp hs'').1)
            by_cases hfx : μ'.val s = s
            · rw [unionDisjoint_apply_of_fixed hdj hfx, swapMatching_apply_of_ne hsu hsv]
              have h1 := hμ'_rank s hs''
              rwa [hfx] at h1
            · rw [unionDisjoint_apply_of_moved hdj hfx]
              exact hμ'_rank s hs''
    · push_neg at hex
      refine ⟨S, 0, emptyMatching α, Finset.Subset.refl S, by simp, by omega,
        isAcceptable_emptyMatching G, fun _ _ ↦ rfl, fun s hs ↦ absurd hs (by simp), ?_⟩
      intro u hu v hv hadj hruv hrvu
      exact absurd hrvu (not_le.mpr (hex u hu v hv hadj hruv))

/-- Every finite set `R` equipped with a weight `d : α → ℕ` admits a bijection
`e : Fin R.card ≃ {x : α // x ∈ R}` sorted in non-increasing order of `d`. -/
lemma exists_decreasing_equiv {α : Type*} [DecidableEq α] (d : α → ℕ) :
    ∀ (n : ℕ) (R : Finset α), R.card = n →
      ∃ e : Fin n ≃ {x : α // x ∈ R},
        ∀ i j : Fin n, i.1 ≤ j.1 → d (e j).1 ≤ d (e i).1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro R hR
    have hRemp : R = ∅ := Finset.card_eq_zero.mp hR
    have hempty : ∀ x : {x : α // x ∈ R}, False := fun x ↦ by
      have : x.1 ∈ (∅ : Finset α) := hRemp ▸ x.2
      exact Finset.notMem_empty _ this
    refine ⟨{
      toFun := Fin.elim0
      invFun := fun x ↦ False.elim (hempty x)
      left_inv := fun i ↦ i.elim0
      right_inv := fun x ↦ False.elim (hempty x) }, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro R hR
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmR, hmmax⟩ := Finset.exists_max_image R d hRne
    have herase_card : (R.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmR, hR]; omega
    obtain ⟨e', he'_mono⟩ := ih (R.erase m) herase_card
    let toF : Fin (n + 1) → {x : α // x ∈ R} :=
      Fin.cases ⟨m, hmR⟩ (fun i ↦ ⟨(e' i).1, Finset.mem_of_mem_erase (e' i).2⟩)
    have htoF_inj : Function.Injective toF := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          have hval : m = (e' j).1 := congrArg Subtype.val hab
          exact absurd hval.symm (Finset.mem_erase.mp (e' j).2).1
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          have hval : (e' i).1 = m := congrArg Subtype.val hab
          exact absurd hval (Finset.mem_erase.mp (e' i).2).1
        | succ j =>
          have hval : (e' i).1 = (e' j).1 := congrArg (fun z : {x : α // x ∈ R} ↦ z.1) hab
          exact congrArg Fin.succ (e'.injective (Subtype.ext hval))
    have hcard_eq : Fintype.card (Fin (n + 1)) = Fintype.card {x : α // x ∈ R} := by
      simp [hR]
    let e : Fin (n + 1) ≃ {x : α // x ∈ R} :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcard_eq⟩)
    refine ⟨e, fun i j hij ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      change d (toF j).1 ≤ d m
      exact hmmax (toF j).1 (toF j).2
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        change d (e' j').1 ≤ d (e' i').1
        exact he'_mono i' j' (by simpa using hij)

/-- In any asymmetric irreflexive relation `A` on a finite set `R` of size `r`, sorting `R` in
non-increasing order of out-degree `d(u) = |{v ∈ R : A u v}|` yields an ordering
`e : Fin r ≃ {x // x ∈ R}` satisfying `2 * d(e i) ≤ 2 * r - i.1 - 2` for every `i : Fin r`. -/
lemma exists_sorted_oriented_outdeg_bound {α : Type*} [DecidableEq α]
    (R : Finset α) (A : α → α → Prop) [DecidableRel A]
    (hirr : ∀ u ∈ R, ¬ A u u)
    (hasym : ∀ u ∈ R, ∀ v ∈ R, A u v → ¬ A v u) :
    ∃ e : Fin R.card ≃ {x : α // x ∈ R},
      ∀ i : Fin R.card,
        2 * (R.filter (fun v ↦ A (e i).1 v)).card + i.1 + 2 ≤ 2 * R.card := by
  classical
  let d : α → ℕ := fun u ↦ (R.filter (fun v ↦ A u v)).card
  obtain ⟨e, he_mono⟩ := exists_decreasing_equiv d R.card R rfl
  refine ⟨e, fun i ↦ ?_⟩
  let Pidx : Finset (Fin R.card) := Finset.univ.filter (fun j : Fin R.card ↦ j.1 ≤ i.1)
  have hPidx_card : Pidx.card = i.1 + 1 := by
    have hbij : Pidx.card = (Finset.range (i.1 + 1)).card := by
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · dsimp only
        rw [Finset.mem_range]
        have hle : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
        omega
      · rw [Finset.mem_range] at hm
        have hlt : m < R.card := lt_of_lt_of_le (by omega) i.2
        exact ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  let P : Finset α := Pidx.image (fun j ↦ (e j).1)
  have hP_sub : P ⊆ R := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact (e j).2
  have hP_card : P.card = i.1 + 1 := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ e.injective (Subtype.ext h)), hPidx_card]
  have hmono : ∀ u ∈ P, d (e i).1 ≤ d u := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact he_mono j i (Finset.mem_filter.mp hj).2
  have hsum_lb : (i.1 + 1) * d (e i).1 ≤ ∑ u ∈ P, d u := by
    calc (i.1 + 1) * d (e i).1
        = P.card * d (e i).1 := by rw [hP_card]
      _ = ∑ _u ∈ P, d (e i).1 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ P, d u := Finset.sum_le_sum hmono
  have hsplit : ∀ u ∈ P,
      d u = (P.filter (fun v ↦ A u v)).card + ((R \ P).filter (fun v ↦ A u v)).card := by
    intro u _
    have hdisj : Disjoint (P.filter (fun v ↦ A u v)) ((R \ P).filter (fun v ↦ A u v)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).2 (Finset.mem_filter.mp hv1).1
    have hunion : R.filter (fun v ↦ A u v) =
        P.filter (fun v ↦ A u v) ∪ (R \ P).filter (fun v ↦ A u v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvR, huv⟩
        by_cases hvP : v ∈ P
        · left; exact ⟨hvP, huv⟩
        · right; exact ⟨⟨hvR, hvP⟩, huv⟩
      · rintro (⟨hvP, huv⟩ | ⟨⟨hvR, _⟩, huv⟩)
        · exact ⟨hP_sub hvP, huv⟩
        · exact ⟨hvR, huv⟩
    rw [show d u = (R.filter (fun v ↦ A u v)).card from rfl, hunion, Finset.card_union_of_disjoint hdisj]
  have hout_ub : ∑ u ∈ P, ((R \ P).filter (fun v ↦ A u v)).card ≤ P.card * (R \ P).card := by
    calc ∑ u ∈ P, ((R \ P).filter (fun v ↦ A u v)).card
        ≤ ∑ _u ∈ P, (R \ P).card := Finset.sum_le_sum (fun u _ ↦ Finset.card_filter_le _ _)
      _ = P.card * (R \ P).card := by rw [Finset.sum_const, smul_eq_mul]
  have hin_ub : 2 * ∑ u ∈ P, (P.filter (fun v ↦ A u v)).card ≤ P.card * (P.card - 1) := by
    let E : Finset (α × α) := (P ×ˢ P).filter (fun q ↦ A q.1 q.2)
    let Erev : Finset (α × α) := E.image Prod.swap
    let Off : Finset (α × α) := (P ×ˢ P).filter (fun q ↦ q.1 ≠ q.2)
    have hE_eq : ∑ u ∈ P, (P.filter (fun v ↦ A u v)).card = E.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_filter]
    have hErev_card : Erev.card = E.card :=
      Finset.card_image_of_injective E Prod.swap_injective
    have hE_disj : Disjoint E Erev := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨q', hq'E, hswap⟩ := Finset.mem_image.mp hq2
      have h1 := Finset.mem_filter.mp hq1
      have h2 := Finset.mem_filter.mp hq'E
      have hmem1 := Finset.mem_product.mp h1.1
      have hq1_eq : q'.2 = q.1 := congrArg Prod.fst hswap
      have hq2_eq : q'.1 = q.2 := congrArg Prod.snd hswap
      have hA21 : A q.2 q.1 := by rw [← hq1_eq, ← hq2_eq]; exact h2.2
      exact hasym q.1 (hP_sub hmem1.1) q.2 (hP_sub hmem1.2) h1.2 hA21
    have hsub_Off : E ∪ Erev ⊆ Off := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqE | hqR
      · have h1 := Finset.mem_filter.mp hqE
        have hm := Finset.mem_product.mp h1.1
        refine Finset.mem_filter.mpr ⟨h1.1, fun heq ↦ ?_⟩
        rw [heq] at h1
        exact hirr q.2 (hP_sub hm.2) h1.2
      · obtain ⟨q', hq'E, rfl⟩ := Finset.mem_image.mp hqR
        have h1 := Finset.mem_filter.mp hq'E
        have hm := Finset.mem_product.mp h1.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2, hm.1⟩, fun heq ↦ ?_⟩
        dsimp only [Prod.swap] at heq
        rw [heq] at h1
        exact hirr q'.1 (hP_sub hm.1) h1.2
    have hOff_card : Off.card + P.card = P.card * P.card := by
      let Diag : Finset (α × α) := P.image (fun u ↦ (u, u))
      have hDiag_card : Diag.card = P.card :=
        Finset.card_image_of_injective P (fun _ _ h ↦ congrArg Prod.fst h)
      have hdisj_OD : Disjoint Off Diag := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq2
        exact (Finset.mem_filter.mp hq1).2 rfl
      have hunion_OD : Off ∪ Diag = P ×ˢ P := by
        ext ⟨u, v⟩
        simp only [Off, Diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro (⟨huv, _⟩ | ⟨w, hw, rfl, rfl⟩)
          · exact huv
          · exact ⟨hw, hw⟩
        · rintro ⟨hu, hv⟩
          by_cases huv : u = v
          · right; exact ⟨u, hu, rfl, huv⟩
          · left; exact ⟨⟨hu, hv⟩, huv⟩
      have h1 : Off.card + Diag.card = (P ×ˢ P).card := by
        rw [← Finset.card_union_of_disjoint hdisj_OD, hunion_OD]
      rw [hDiag_card, Finset.card_product] at h1
      exact h1
    have h2E : 2 * E.card ≤ Off.card := by
      have := Finset.card_le_card hsub_Off
      rw [Finset.card_union_of_disjoint hE_disj, hErev_card] at this
      omega
    have hOff_eq : Off.card = P.card * (P.card - 1) := by
      have h1 : P.card * (P.card - 1) + P.card = P.card * P.card := by
        cases hP : P.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      omega
    rw [hE_eq, ← hOff_eq]
    exact h2E
  have hRP_card : (R \ P).card = R.card - (i.1 + 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hP_sub
    omega
  have hsum_eq : ∑ u ∈ P, d u =
      ∑ u ∈ P, (P.filter (fun v ↦ A u v)).card +
      ∑ u ∈ P, ((R \ P).filter (fun v ↦ A u v)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  have hfinal : 2 * ((i.1 + 1) * d (e i).1) ≤
      (i.1 + 1) * i.1 + 2 * ((i.1 + 1) * (R.card - (i.1 + 1))) := by
    have h1 : P.card * (P.card - 1) = (i.1 + 1) * i.1 := by rw [hP_card]; simp
    have h2 : P.card * (R \ P).card = (i.1 + 1) * (R.card - (i.1 + 1)) := by
      rw [hP_card, hRP_card]
    omega
  have hi_lt : i.1 < R.card := i.2
  have hmul : (i.1 + 1) * (2 * d (e i).1 + i.1 + 2) ≤ (i.1 + 1) * (2 * R.card) := by
    have hsub_mul : (i.1 + 1) * (R.card - (i.1 + 1)) + (i.1 + 1) * (i.1 + 1) =
        (i.1 + 1) * R.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hlin : (i.1 + 1) * (2 * d (e i).1) = 2 * ((i.1 + 1) * d (e i).1) := by ring
    have hlin2 : (i.1 + 1) * (2 * d (e i).1 + i.1 + 2) =
        (i.1 + 1) * (2 * d (e i).1) + (i.1 + 1) * i.1 + 2 * (i.1 + 1) := by ring
    have hlin3 : 2 * ((i.1 + 1) * (i.1 + 1)) = 2 * ((i.1 + 1) * i.1) + 2 * (i.1 + 1) := by ring
    have hlin4 : (i.1 + 1) * (2 * R.card) = 2 * ((i.1 + 1) * R.card) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos i.1)

/-! ### Part 3: Tight Step 1 and improved linear FVS upper bound -/

/-- **Tight Step 1 of Theorem 54.** Given a feedback vertex set `S` (`t = S.card`), a threshold
`k ≥ (5 * t - 3) / 2` with `k ≥ 1`, and a profile `p`, there exist an independent set `W ⊆ V \ S`
of size `|W| ≤ t` and an acceptable matching `μS` supported on `S ∪ W` such that every `s ∈ S`
has `p.rank s (μS.val s) ≤ k`. -/
lemma exists_fvs_top_matching_tight {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic)
    (p : GraphProfile G) {k : ℕ} (hk : (5 * S.card - 3) / 2 ≤ k) (hk1 : 1 ≤ k) :
    ∃ (W : Finset α) (μS : Matching α),
      (∀ w ∈ W, w ∉ S) ∧
      W.card ≤ S.card ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj w₁ w₂) ∧
      IsAcceptable G μS ∧
      (∀ x, x ∉ S → x ∉ W → μS.val x = x) ∧
      (∀ s ∈ S, p.rank s (μS.val s) ≤ k) := by
  classical
  obtain ⟨R, m, μ₀, hRS, hSR_card, hmR, hμ₀_acc, hμ₀_out, hμ₀_rank, hR_no⟩ :=
    exists_maximal_mutual_top_matching p k S.card S rfl
  let Rhigh : Finset α := R.filter (fun s ↦ k ≤ G.degree s)
  let r : ℕ := Rhigh.card
  have hRhigh_sub_R : Rhigh ⊆ R := Finset.filter_subset _ _
  have h2mr : 2 * m + r ≤ S.card := by
    have : r ≤ R.card := Finset.card_filter_le _ _
    omega
  let A : α → α → Prop := fun u v ↦ G.Adj u v ∧ p.rank u v ≤ k
  have hirr : ∀ u ∈ Rhigh, ¬ A u u := fun u _ h ↦ G.loopless u h.1
  have hasym : ∀ u ∈ Rhigh, ∀ v ∈ Rhigh, A u v → ¬ A v u := fun u hu v hv huv hvu ↦
    hR_no u (hRhigh_sub_R hu) v (hRhigh_sub_R hv) huv.1 huv.2 hvu.2
  obtain ⟨e, he_deg⟩ := exists_sorted_oriented_outdeg_bound Rhigh A hirr hasym
  let L : Fin r → Finset {v : α // v ∉ S} := fun i ↦
    Finset.univ.filter (fun v : {v : α // v ∉ S} ↦ G.Adj (e i).1 v.1 ∧ p.rank (e i).1 v.1 ≤ k)
  have hL : ∀ i : Fin r, r + i.1 ≤ (L i).card := by
    intro i
    let s : α := (e i).1
    have hsRh : s ∈ Rhigh := (e i).2
    have hsR : s ∈ R := (Finset.mem_filter.mp hsRh).1
    have hsdeg : k ≤ G.degree s := (Finset.mem_filter.mp hsRh).2
    let Ts : Finset α := Finset.univ.filter (fun v ↦ G.Adj s v ∧ p.rank s v ≤ k)
    have hTs_card : Ts.card = k := by
      have hbij : Ts.card = (Finset.Icc 1 k).card := by
        refine Finset.card_bij (fun v _ ↦ p.rank s v)
          (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun q hq ↦ ?_)
        · simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_Icc.mpr ⟨p.rank_pos s v hv.1, hv.2⟩
        · simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact p.rank_inj s v₁ v₂ hv₁.1 hv₂.1 heq
        · rw [Finset.mem_Icc] at hq
          obtain ⟨v, hvadj, hvr⟩ := p.exists_rank_eq s hq.1 (le_trans hq.2 hsdeg)
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvadj, hvr ▸ hq.2⟩, hvr⟩
      rw [hbij, Nat.card_Icc]; omega
    have hL_eq : (L i).card = (Ts \ S).card := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, v.2⟩
      · rw [Finset.mem_sdiff] at hv
        simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨⟨v, hv.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩, rfl⟩
    have hTsR_sub : Ts ∩ S ⊆ (S \ R) ∪ Rhigh.filter (fun v ↦ A s v) := by
      intro v hv
      rw [Finset.mem_inter] at hv
      have hvTs := (Finset.mem_filter.mp hv.1).2
      by_cases hvR : v ∈ R
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvR, ?_⟩, hvTs⟩
        by_contra hlt
        push_neg at hlt
        have hrv : p.rank v s ≤ k := le_trans (p.rank_le v s hvTs.1.symm) (by omega)
        exact hR_no s hsR v hvR hvTs.1 hvTs.2 hrv
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hv.2, hvR⟩))
    have hTs_inter : (Ts ∩ S).card ≤ 2 * m + (Rhigh.filter (fun v ↦ A (e i).1 v)).card := by
      calc (Ts ∩ S).card
          ≤ ((S \ R) ∪ Rhigh.filter (fun v ↦ A s v)).card := Finset.card_le_card hTsR_sub
        _ ≤ (S \ R).card + (Rhigh.filter (fun v ↦ A s v)).card := Finset.card_union_le _ _
        _ = 2 * m + (Rhigh.filter (fun v ↦ A (e i).1 v)).card := by rw [hSR_card]
    have hsum : (Ts \ S).card + (Ts ∩ S).card = Ts.card := Finset.card_sdiff_add_card_inter Ts S
    have hdeg_i : 2 * (Rhigh.filter (fun v ↦ A (e i).1 v)).card + i.1 + 2 ≤ 2 * r := he_deg i
    have hi_lt : i.1 < r := i.2
    omega
  obtain ⟨f, hfmem, hfinj, hfindep⟩ :=
    exists_indep_transversal_of_isAcyclic_asym hacyc r L hL
  let W : Finset α := Finset.univ.image (fun i : Fin r ↦ (f i).1)
  have hW_notS : ∀ w ∈ W, w ∉ S := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact (f i).2
  have hW_card : W.card ≤ S.card := by
    calc W.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
      _ ≤ S.card := by omega
  have hW_indep : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp hw₂
    exact hfindep i₁ i₂ hadj
  let μ1fun : α → α := fun x ↦
    if hx : x ∈ Rhigh then (f (e.symm ⟨x, hx⟩)).1
    else if hw : ∃ i : Fin r, (f i).1 = x then (e hw.choose).1
    else x
  have hμ1_Rh : ∀ i : Fin r, μ1fun (e i).1 = (f i).1 := fun i ↦ by
    dsimp only [μ1fun]
    rw [dif_pos (e i).2]
    have hsym : e.symm ⟨(e i).1, (e i).2⟩ = i := by
      simp
    rw [hsym]
  have hμ1_W : ∀ i : Fin r, μ1fun (f i).1 = (e i).1 := fun i ↦ by
    have hnot : (f i).1 ∉ Rhigh := fun h ↦ (f i).2 (hRS (hRhigh_sub_R h))
    have hex : ∃ i' : Fin r, (f i').1 = (f i).1 := ⟨i, rfl⟩
    have hch : hex.choose = i := hfinj (Subtype.ext hex.choose_spec)
    dsimp only [μ1fun]
    rw [dif_neg hnot, dif_pos hex, hch]
  have hμ1_out : ∀ x, x ∉ Rhigh → x ∉ W → μ1fun x = x := fun x hx1 hx2 ↦ by
    have hno : ¬ ∃ i : Fin r, (f i).1 = x := by
      rintro ⟨i, hi⟩
      exact hx2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    dsimp only [μ1fun]
    rw [dif_neg hx1, dif_neg hno]
  have hμ1_inv : Function.Involutive μ1fun := by
    intro x
    by_cases hx : x ∈ Rhigh
    · let i := e.symm ⟨x, hx⟩
      have hei : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hei, hμ1_Rh i, hμ1_W i]
    · by_cases hw : x ∈ W
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        rw [hμ1_W i, hμ1_Rh i]
      · rw [hμ1_out x hx hw, hμ1_out x hx hw]
  let μ₁ : Matching α := ⟨Equiv.ofBijective μ1fun hμ1_inv.bijective, hμ1_inv⟩
  have hμ1_acc : IsAcceptable G μ₁ := by
    intro x
    show μ1fun x = x ∨ G.Adj x (μ1fun x)
    by_cases hx : x ∈ Rhigh
    · right
      let i := e.symm ⟨x, hx⟩
      have hei : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hei, hμ1_Rh i]
      exact (Finset.mem_filter.mp (hfmem i)).2.1
    · by_cases hw : x ∈ W
      · right
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        rw [hμ1_W i]
        exact ((Finset.mem_filter.mp (hfmem i)).2.1).symm
      · left; exact hμ1_out x hx hw
  have hdj : ∀ x, μ₁.val x ≠ x → μ₀.val x = x := by
    intro x hx
    apply hμ₀_out x
    intro hxSR
    have hxS := (Finset.mem_sdiff.mp hxSR).1
    have hxnotR := (Finset.mem_sdiff.mp hxSR).2
    have hxnotRh : x ∉ Rhigh := fun h ↦ hxnotR (hRhigh_sub_R h)
    have hxnotW : x ∉ W := fun h ↦ hW_notS x h hxS
    exact hx (hμ1_out x hxnotRh hxnotW)
  let μS : Matching α := unionDisjoint μ₀ μ₁ hdj
  refine ⟨W, μS, hW_notS, hW_card, hW_indep, isAcceptable_unionDisjoint hdj hμ₀_acc hμ1_acc, ?_, ?_⟩
  · intro x hxS hxW
    have hxnotSR : x ∉ S \ R := fun h ↦ hxS (Finset.mem_sdiff.mp h).1
    have hxnotRh : x ∉ Rhigh := fun h ↦ hxS (hRS (hRhigh_sub_R h))
    rw [unionDisjoint_apply_of_fixed hdj (hμ₀_out x hxnotSR)]
    exact hμ1_out x hxnotRh hxW
  · intro s hsS
    by_cases hsR : s ∈ R
    · have hsnotSR : s ∉ S \ R := fun h ↦ (Finset.mem_sdiff.mp h).2 hsR
      rw [unionDisjoint_apply_of_fixed hdj (hμ₀_out s hsnotSR)]
      by_cases hsRh : s ∈ Rhigh
      · let i := e.symm ⟨s, hsRh⟩
        have hei : (e i).1 = s := congrArg Subtype.val (e.apply_symm_apply ⟨s, hsRh⟩)
        change p.rank s (μ1fun s) ≤ k
        rw [← hei, hμ1_Rh i]
        exact (Finset.mem_filter.mp (hfmem i)).2.2
      · have hsnotW : s ∉ W := fun h ↦ hW_notS s h hsS
        change p.rank s (μ1fun s) ≤ k
        rw [hμ1_out s hsRh hsnotW, p.rank_self s]
        have hlt : G.degree s < k := by
          by_contra hge
          push_neg at hge
          exact hsRh (Finset.mem_filter.mpr ⟨hsR, hge⟩)
        omega
    · have hsSR : s ∈ S \ R := Finset.mem_sdiff.mpr ⟨hsS, hsR⟩
      have hsnotRh : s ∉ Rhigh := fun h ↦ hsR (hRhigh_sub_R h)
      have hsnotW : s ∉ W := fun h ↦ hW_notS s h hsS
      by_cases hfx : μ₀.val s = s
      · rw [unionDisjoint_apply_of_fixed hdj hfx]
        have hfix1 : μ₁.val s = s := hμ1_out s hsnotRh hsnotW
        rw [hfix1]
        have h1 := hμ₀_rank s hsSR
        rwa [hfx] at h1
      · rw [unionDisjoint_apply_of_moved hdj hfx]
        exact hμ₀_rank s hsSR

/-- **Theorem 54b (improved linear `fvs` upper bound, no degree cap).** If `S` is a nonempty
feedback vertex set of `G`, then `G` admits a `k`-stable matching for every
`k ≥ max (2 * S.card + 1) ((5 * S.card - 3) / 2)`. -/
theorem graphBound_of_feedbackVertexSet_tight {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hSpos : 1 ≤ S.card)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic)
    {k : ℕ} (hk1 : 2 * S.card + 1 ≤ k) (hk2 : (5 * S.card - 3) / 2 ≤ k) :
    GraphBound G k := by
  classical
  intro p
  obtain ⟨W, μS, hW_notS, hW_card, hW_indep, hμS_acc, hμS_out, hμS_rank⟩ :=
    exists_fvs_top_matching_tight S hacyc p hk2 (by omega)
  let U' : Set α := {v : α | v ∉ S ∧ v ∉ W}
  let H' : SimpleGraph U' := G.induce U'
  let H : SimpleGraph {v : α | v ∉ S} := G.induce {v : α | v ∉ S}
  let emb : H' ↪g H :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun z : {v : α | v ∉ S} ↦ z.1) h)
      map_rel_iff' := Iff.rfl }
  have hH' : H'.IsAcyclic := by
    intro v c hc
    have hmap : (c.map emb.toHom).IsCycle := hc.map emb.injective
    exact hacyc (c.map emb.toHom) hmap
  let D : H'.ConnectedComponent → Finset α := fun c ↦
    Finset.univ.filter (fun x ↦ ∃ hx : x ∈ U', H'.connectedComponentMk ⟨x, hx⟩ = c)
  have hD_mem : ∀ c x, x ∈ D c ↔ ∃ hx : x ∈ U', H'.connectedComponentMk ⟨x, hx⟩ = c := by
    intro c x; simp [D]
  let comps : Finset H'.ConnectedComponent :=
    (Finset.univ : Finset U').image H'.connectedComponentMk
  have hcomp_mem : ∀ (u : U'), H'.connectedComponentMk u ∈ comps := fun u ↦
    Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hD_disj : ∀ c₁ ∈ comps, ∀ c₂ ∈ comps, c₁ ≠ c₂ → Disjoint (D c₁) (D c₂) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, hc₁⟩ := (hD_mem c₁ x).mp hx₁
    obtain ⟨_, hc₂⟩ := (hD_mem c₂ x).mp hx₂
    exact hne (hc₁.symm.trans hc₂)
  have hcomp_matching : ∀ c : H'.ConnectedComponent,
      ∃ μC : Matching α,
        IsAcceptable G μC ∧
        (∀ x, x ∉ D c → μC.val x = x) ∧
        (∀ x ∈ D c, (∃ w ∈ W, G.Adj x w) → p.rank x (μC.val x) ≤ k) ∧
        (∀ x ∈ D c, ∀ y ∈ D c, G.Adj x y →
          p.rank x (μC.val x) ≤ k ∨ p.rank y (μC.val y) ≤ k) := by
    intro c
    let iso : (G.induce (D c : Set α)) ≃g c.toSimpleGraph :=
      { toFun := fun ⟨x, hx⟩ ↦
          let h := (hD_mem c x).mp hx
          ⟨⟨x, h.1⟩, h.2⟩
        invFun := fun ⟨⟨x, hxU⟩, hxc⟩ ↦ ⟨x, (hD_mem c x).mpr ⟨hxU, hxc⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hTc : c.toSimpleGraph.IsTree := hH'.isTree_connectedComponent c
    have hT : (G.induce (D c : Set α)).IsTree := by
      haveI : Nonempty (D c : Set α) := ⟨iso.symm hTc.isConnected.nonempty.some⟩
      refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
      · obtain ⟨w⟩ := hTc.isConnected.preconnected (iso u) (iso v)
        exact ⟨w.map iso.symm.toHom⟩
      · intro v cyc hcyc
        exact hTc.IsAcyclic (cyc.map iso.toHom) (hcyc.map iso.injective)
    have hclosed : ∀ x ∈ D c, ∀ y, G.Adj x y → y ∉ S → y ∉ W → y ∈ D c := by
      intro x hx y hxy hyS hyW
      obtain ⟨hxU, hxc⟩ := (hD_mem c x).mp hx
      have hyU : y ∈ U' := ⟨hyS, hyW⟩
      have hadjH' : H'.Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := hxy
      refine (hD_mem c y).mpr ⟨hyU, ?_⟩
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadjH'.reachable).symm.trans hxc
    have hW_inj : ∀ w ∈ W, ∀ x₁ ∈ D c, ∀ x₂ ∈ D c, G.Adj x₁ w → G.Adj x₂ w → x₁ = x₂ := by
      intro w hwW x₁ hx₁ x₂ hx₂ h₁ h₂
      by_contra hne
      obtain ⟨hx₁U, hc₁⟩ := (hD_mem c x₁).mp hx₁
      obtain ⟨hx₂U, hc₂⟩ := (hD_mem c x₂).mp hx₂
      have hreach : H'.Reachable ⟨x₁, hx₁U⟩ ⟨x₂, hx₂U⟩ :=
        SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)
      obtain ⟨p', hp'⟩ := hreach.exists_isPath
      let p1 : H.Path ⟨x₁, hx₁U.1⟩ ⟨x₂, hx₂U.1⟩ :=
        ⟨p'.map emb.toHom, (SimpleGraph.Walk.isPath_def _).mpr
          (by rw [SimpleGraph.Walk.support_map]; exact hp'.support_nodup.map emb.injective)⟩
      have hwS : w ∉ S := hW_notS w hwW
      have h1H : H.Adj ⟨x₁, hx₁U.1⟩ ⟨w, hwS⟩ := h₁
      have h2H : H.Adj ⟨w, hwS⟩ ⟨x₂, hx₂U.1⟩ := h₂.symm
      have hw_ne_x1 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ≠ ⟨x₁, hx₁U.1⟩ :=
        fun h ↦ hx₁U.2 (by have hv : w = x₁ := congrArg Subtype.val h; exact hv ▸ hwW)
      have hw_ne_x2 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ≠ ⟨x₂, hx₂U.1⟩ :=
        fun h ↦ hx₂U.2 (by have hv : w = x₂ := congrArg Subtype.val h; exact hv ▸ hwW)
      have hx1_ne_x2 : (⟨x₁, hx₁U.1⟩ : {v : α | v ∉ S}) ≠ ⟨x₂, hx₂U.1⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      let p2_walk : H.Walk ⟨x₁, hx₁U.1⟩ ⟨x₂, hx₂U.1⟩ :=
        SimpleGraph.Walk.cons h1H (SimpleGraph.Walk.cons h2H SimpleGraph.Walk.nil)
      have hp2_path : p2_walk.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp [p2_walk, hw_ne_x2, hx1_ne_x2, Ne.symm hw_ne_x1]
      have heq : p1 = ⟨p2_walk, hp2_path⟩ := hacyc.path_unique p1 ⟨p2_walk, hp2_path⟩
      have hw_in_p2 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ∈ p2_walk.support := by simp [p2_walk]
      have hw_in_p1 : (⟨w, hwS⟩ : {v : α | v ∉ S}) ∈ p1.val.support := by
        rw [congrArg Subtype.val heq]; exact hw_in_p2
      dsimp only [p1] at hw_in_p1
      rw [SimpleGraph.Walk.support_map] at hw_in_p1
      obtain ⟨z, _, hz⟩ := List.mem_map.mp hw_in_p1
      have hzw : z.1 = w := congrArg Subtype.val hz
      exact z.2.2 (hzw ▸ hwW)
    exact exists_tree_kStable_matching p S W (D c) hSpos hW_card hk1 hclosed hT hW_inj
  let μc : H'.ConnectedComponent → Matching α := fun c ↦ (hcomp_matching c).choose
  have hμc_spec : ∀ c : H'.ConnectedComponent,
      IsAcceptable G (μc c) ∧
      (∀ x, x ∉ D c → (μc c).val x = x) ∧
      (∀ x ∈ D c, (∃ w ∈ W, G.Adj x w) → p.rank x ((μc c).val x) ≤ k) ∧
      (∀ x ∈ D c, ∀ y ∈ D c, G.Adj x y →
        p.rank x ((μc c).val x) ≤ k ∨ p.rank y ((μc c).val y) ≤ k) :=
    fun c ↦ (hcomp_matching c).choose_spec
  obtain ⟨μF, hμF_acc, hμF_out, hμF_in⟩ :=
    exists_unionDisjointFamily comps D μc hD_disj
      (fun c _ ↦ (hμc_spec c).2.1) (fun c _ ↦ (hμc_spec c).1)
  have hdj : ∀ x, μF.val x ≠ x → μS.val x = x := by
    intro x hxF
    by_contra hxS
    have hnotD : ∀ c ∈ comps, x ∉ D c := by
      intro c _ hxD
      obtain ⟨hxU, _⟩ := (hD_mem c x).mp hxD
      exact hxS (hμS_out x hxU.1 hxU.2)
    exact hxF (hμF_out x hnotD)
  let μ : Matching α := unionDisjoint μS μF hdj
  have hμ_S : ∀ s ∈ S, p.rank s (μ.val s) ≤ k := by
    intro s hs
    have hs_notD : ∀ c ∈ comps, s ∉ D c := by
      intro c _ hsD; exact ((hD_mem c s).mp hsD).1.1 hs
    have hsF : μF.val s = s := hμF_out s hs_notD
    by_cases hfx : μS.val s = s
    · have h1 := hμS_rank s hs
      rw [unionDisjoint_apply_of_fixed hdj hfx, hsF]
      rwa [hfx] at h1
    · rw [unionDisjoint_apply_of_moved hdj hfx]; exact hμS_rank s hs
  have hμ_D : ∀ c ∈ comps, ∀ x ∈ D c, μ.val x = (μc c).val x := by
    intro c hc x hxD
    obtain ⟨hxU, _⟩ := (hD_mem c x).mp hxD
    rw [unionDisjoint_apply_of_fixed hdj (hμS_out x hxU.1 hxU.2), hμF_in c hc x hxD]
  refine ⟨μ, isAcceptable_unionDisjoint hdj hμS_acc hμF_acc, ?_⟩
  intro u v hb
  rcases hb with ⟨hadj, _, hu_blk, hv_blk⟩
  have hru := p.rank_pos u v hadj
  have hrv := p.rank_pos v u hadj.symm
  have hcov : p.rank u (μ.val u) ≤ k ∨ p.rank v (μ.val v) ≤ k := by
    by_cases huS : u ∈ S
    · left; exact hμ_S u huS
    by_cases hvS : v ∈ S
    · right; exact hμ_S v hvS
    by_cases huW : u ∈ W
    · by_cases hvW : v ∈ W
      · exact absurd hadj (hW_indep u huW v hvW)
      · right
        let c := H'.connectedComponentMk ⟨v, hvS, hvW⟩
        have hvD : v ∈ D c := (hD_mem c v).mpr ⟨⟨hvS, hvW⟩, rfl⟩
        rw [hμ_D c (hcomp_mem _) v hvD]
        exact (hμc_spec c).2.2.1 v hvD ⟨u, huW, hadj.symm⟩
    · by_cases hvW : v ∈ W
      · left
        let c := H'.connectedComponentMk ⟨u, huS, huW⟩
        have huD : u ∈ D c := (hD_mem c u).mpr ⟨⟨huS, huW⟩, rfl⟩
        rw [hμ_D c (hcomp_mem _) u huD]
        exact (hμc_spec c).2.2.1 u huD ⟨v, hvW, hadj⟩
      · let c := H'.connectedComponentMk ⟨u, huS, huW⟩
        have huD : u ∈ D c := (hD_mem c u).mpr ⟨⟨huS, huW⟩, rfl⟩
        have hadjH' : H'.Adj ⟨u, huS, huW⟩ ⟨v, hvS, hvW⟩ := hadj
        have hvD : v ∈ D c := (hD_mem c v).mpr ⟨⟨hvS, hvW⟩,
          (SimpleGraph.ConnectedComponent.eq.mpr hadjH'.reachable).symm⟩
        rw [hμ_D c (hcomp_mem _) u huD, hμ_D c (hcomp_mem _) v hvD]
        exact (hμc_spec c).2.2.2 u huD v hvD hadj
  rcases hcov with h | h <;> omega

/-- **Theorem 54b (`graphThreshold` form).** For every finite simple graph `G` with a nonempty
feedback vertex set `S`, `graphThreshold G ≤ max (2 * S.card + 1) ((5 * S.card - 3) / 2)` with
no degree cap on `G` (cutting the asymptotic upper slope from `3` to `5 / 2`). -/
theorem graphThreshold_le_of_feedbackVertexSet_tight {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hSpos : 1 ≤ S.card)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic) :
    graphThreshold G ≤ max (2 * S.card + 1) ((5 * S.card - 3) / 2) :=
  graphThreshold_le (by omega)
    (graphBound_of_feedbackVertexSet_tight S hSpos hacyc (le_max_left _ _) (le_max_right _ _))

/-- **Theorem 54c (`F(t) ≤ 2t + 1` for all `1 ≤ t ≤ 6`, no degree cap).** Every finite simple
graph `G` with a feedback vertex set `S` of size `1 ≤ |S| ≤ 6` satisfies
`graphThreshold G ≤ 2 * |S| + 1`. -/
theorem graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    (S : Finset α) (hSpos : 1 ≤ S.card) (hS6 : S.card ≤ 6)
    (hacyc : (G.induce {v : α | v ∉ S}).IsAcyclic) :
    graphThreshold G ≤ 2 * S.card + 1 :=
  graphThreshold_le (by omega)
    (graphBound_of_feedbackVertexSet_tight S hSpos hacyc le_rfl (by omega))

end FeedbackVertexTightUpper

section FeedbackVertexLower

/-! ### Part 4: Sharp connected lower bound `F(t) ≥ t + 2` and strict `F(t) > V(t)` separation -/

/-- General acyclicity criterion: if every edge `{u, v}` of `H` is oriented toward a unique
parent (`parent u = some v` with strictly smaller `lvl v < lvl u`, or symmetrically), then
`H` is acyclic. -/
lemma isAcyclic_of_parent_lvl {W : Type*} (H : SimpleGraph W)
    (parent : W → Option W) (lvl : W → ℕ)
    (horient : ∀ u v, H.Adj u v →
      (parent u = some v ∧ lvl v < lvl u) ∨ (parent v = some u ∧ lvl u < lvl v)) :
    H.IsAcyclic := by
  classical
  intro v c hc
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  have hLpos : 0 < L := by omega
  -- `fun i : Fin L ↦ c.getVert i.1` is injective on `Fin L` because `c.support.tail.Nodup`.
  have hnodup_tail : c.support.tail.Nodup := hc.support_nodup
  have hget_inj : Function.Injective (fun i : Fin L ↦ c.getVert i.1) := by
    intro a b hab
    -- Map `i : Fin L` to index `(i.1 + L - 1) % L` in `c.support.tail` (whose `k`-th entry is `c.getVert (k + 1)`).
    have hshift : ∀ x : Fin L, c.getVert x.1 =
        c.support.tail.get ⟨(x.1 + L - 1) % L, by
          rw [List.length_tail, SimpleGraph.Walk.length_support]; exact Nat.mod_lt _ hLpos⟩ := by
      intro x
      have hlen_supp : c.support.length = L + 1 := SimpleGraph.Walk.length_support c
      have hget_tail : ∀ k (hk : k < c.support.tail.length),
          c.support.tail.get ⟨k, hk⟩ = c.getVert (k + 1) := by
        intro k hk
        have hk1 : k + 1 ≤ L := by rw [List.length_tail, hlen_supp] at hk; omega
        rw [SimpleGraph.Walk.getVert_eq_support_getElem c hk1]
        rw [List.get_eq_getElem, List.getElem_tail]
      rw [hget_tail]
      by_cases hx0 : x.1 = 0
      · have hmod : (x.1 + L - 1) % L = L - 1 := by
          rw [hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.sub_add_cancel (by omega), c.getVert_length, hx0, c.getVert_zero]
      · have hmod : (x.1 + L - 1) % L = x.1 - 1 := by
          have h1 : x.1 + L - 1 = L + (x.1 - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.sub_add_cancel (by omega)]
    dsimp only at hab
    have h1 := hshift a
    have h2 := hshift b
    rw [hab] at h1
    have heq_idx := (List.nodup_iff_injective_get.mp hnodup_tail) (h1.symm.trans h2)
    have hmod_eq : (a.1 + L - 1) % L = (b.1 + L - 1) % L := Fin.mk.inj heq_idx
    have ha := a.2
    have hb := b.2
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · have hma : (a.1 + L - 1) % L = L - 1 := by rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hmb : (b.1 + L - 1) % L = b.1 - 1 := by
        have : b.1 + L - 1 = L + (b.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hma : (a.1 + L - 1) % L = a.1 - 1 := by
        have : a.1 + L - 1 = L + (a.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hmb : (b.1 + L - 1) % L = L - 1 := by rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hma : (a.1 + L - 1) % L = a.1 - 1 := by
        have : a.1 + L - 1 = L + (a.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hmb : (b.1 + L - 1) % L = b.1 - 1 := by
        have : b.1 + L - 1 = L + (b.1 - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Fin.ext (by omega)
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L))
    (fun i : Fin L ↦ lvl (c.getVert i.1)) hne
  let iNext : Fin L := ⟨(m.1 + 1) % L, Nat.mod_lt _ hLpos⟩
  let iPrev : Fin L := ⟨(m.1 + L - 1) % L, Nat.mod_lt _ hLpos⟩
  have hadj_next : H.Adj (c.getVert m.1) (c.getVert iNext.1) := by
    have hstep : H.Adj (c.getVert m.1) (c.getVert (m.1 + 1)) := c.adj_getVert_succ m.2
    by_cases hlast : m.1 + 1 = L
    · have hmod : iNext.1 = 0 := by show (m.1 + 1) % L = 0; rw [hlast, Nat.mod_self]
      rw [hmod, c.getVert_zero]
      rwa [hlast, c.getVert_length] at hstep
    · have hmod : iNext.1 = m.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; exact hstep
  have hadj_prev : H.Adj (c.getVert m.1) (c.getVert iPrev.1) := by
    by_cases hm0 : m.1 = 0
    · have hmod : iPrev.1 = L - 1 := by show (m.1 + L - 1) % L = L - 1; rw [hm0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hstep : H.Adj (c.getVert (L - 1)) (c.getVert (L - 1 + 1)) :=
        c.adj_getVert_succ (by omega)
      rw [Nat.sub_add_cancel (by omega), c.getVert_length] at hstep
      rw [hmod, hm0, c.getVert_zero]
      exact hstep.symm
    · have hmod : iPrev.1 = m.1 - 1 := by
        show (m.1 + L - 1) % L = m.1 - 1
        have h1 : m.1 + L - 1 = L + (m.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hstep : H.Adj (c.getVert (m.1 - 1)) (c.getVert (m.1 - 1 + 1)) :=
        c.adj_getVert_succ (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hstep
      rw [hmod]
      exact hstep.symm
  have hne_idx : iNext ≠ iPrev := by
    intro heq
    have hv : (m.1 + 1) % L = (m.1 + L - 1) % L := congrArg Fin.val heq
    have hm := m.2
    by_cases hm0 : m.1 = 0
    · rw [hm0] at hv
      rw [Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · by_cases hlast : m.1 + 1 = L
      · have h1 : (m.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
        have h2 : (m.1 + L - 1) % L = m.1 - 1 := by
          have : m.1 + L - 1 = L + (m.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (m.1 + 1) % L = m.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (m.1 + L - 1) % L = m.1 - 1 := by
          have : m.1 + L - 1 = L + (m.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
  have hne_vert : c.getVert iNext.1 ≠ c.getVert iPrev.1 := fun h ↦ hne_idx (hget_inj h)
  have hle_next : lvl (c.getVert iNext.1) ≤ lvl (c.getVert m.1) := hm_max iNext (Finset.mem_univ _)
  have hle_prev : lvl (c.getVert iPrev.1) ≤ lvl (c.getVert m.1) := hm_max iPrev (Finset.mem_univ _)
  have hp_next : parent (c.getVert m.1) = some (c.getVert iNext.1) := by
    rcases horient _ _ hadj_next with ⟨h, _⟩ | ⟨_, hlt⟩
    · exact h
    · omega
  have hp_prev : parent (c.getVert m.1) = some (c.getVert iPrev.1) := by
    rcases horient _ _ hadj_prev with ⟨h, _⟩ | ⟨_, hlt⟩
    · exact h
    · omega
  exact hne_vert (Option.some.inj (hp_next.symm.trans hp_prev))

namespace FvsLower

/-- Vertex type of the connected `fvs = t` lower-bound family `FvsLower.G t` (`t ≥ 1`),
having `3t(2t² + 4t + 1)` vertices (`21` at `t = 1`, `102` at `t = 2`, `279` at `t = 3`). -/
inductive V (t : ℕ) : Type
  | core (r : Fin t) (c : Fin 3) : V t
  | gadA (r : Fin t) (c : Fin 3) (j : Fin (2 * t)) : V t
  | gadB (r : Fin t) (c : Fin 3) (j : Fin (2 * t)) : V t
  | gadL (r : Fin t) (c : Fin 3) (j : Fin (2 * t)) (ℓ : Fin t) : V t
  deriving DecidableEq

/-- Equivalence between `V t` and a finite sum of products. -/
def equivSum (t : ℕ) :
    V t ≃ (Fin t × Fin 3) ⊕ (Fin t × Fin 3 × Fin (2 * t)) ⊕
          (Fin t × Fin 3 × Fin (2 * t)) ⊕ (Fin t × Fin 3 × Fin (2 * t) × Fin t) where
  toFun
    | .core r c => Sum.inl (r, c)
    | .gadA r c j => Sum.inr (Sum.inl (r, c, j))
    | .gadB r c j => Sum.inr (Sum.inr (Sum.inl (r, c, j)))
    | .gadL r c j ℓ => Sum.inr (Sum.inr (Sum.inr (r, c, j, ℓ)))
  invFun
    | Sum.inl (r, c) => .core r c
    | Sum.inr (Sum.inl (r, c, j)) => .gadA r c j
    | Sum.inr (Sum.inr (Sum.inl (r, c, j))) => .gadB r c j
    | Sum.inr (Sum.inr (Sum.inr (r, c, j, ℓ))) => .gadL r c j ℓ
  left_inv := by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) <;> rfl

instance instFintypeV (t : ℕ) : Fintype (V t) :=
  Fintype.ofEquiv _ (equivSum t).symm

lemma card_V (t : ℕ) : Fintype.card (V t) = 3 * t * (2 * t ^ 2 + 4 * t + 1) := by
  rw [Fintype.card_congr (equivSum t)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Next vertex around a core triangle `(c + 1) mod 3`. -/
def next3 (c : Fin 3) : Fin 3 := ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩

/-- Previous vertex around a core triangle `(c + 2) mod 3`. -/
def prev3 (c : Fin 3) : Fin 3 := ⟨(c.1 + 2) % 3, Nat.mod_lt _ (by omega)⟩

lemma next3_ne (c : Fin 3) : next3 c ≠ c := by
  fin_cases c <;> decide

lemma prev3_ne (c : Fin 3) : prev3 c ≠ c := by
  fin_cases c <;> decide

lemma next3_ne_prev3 (c : Fin 3) : next3 c ≠ prev3 c := by
  fin_cases c <;> decide

lemma next3_prev3 (c : Fin 3) : next3 (prev3 c) = c := by
  fin_cases c <;> decide

lemma prev3_next3 (c : Fin 3) : prev3 (next3 c) = c := by
  fin_cases c <;> decide

lemma next3_next3 (c : Fin 3) : next3 (next3 c) = prev3 c := by
  fin_cases c <;> decide

lemma prev3_prev3 (c : Fin 3) : prev3 (prev3 c) = next3 c := by
  fin_cases c <;> decide

lemma eq_next3_or_prev3 {c c' : Fin 3} (hne : c' ≠ c) : c' = next3 c ∨ c' = prev3 c := by
  fin_cases c <;> fin_cases c' <;> simp_all [next3, prev3]

/-- Adjacency predicate of `FvsLower.G t`. -/
def adjRel (t : ℕ) : V t → V t → Prop
  | .core r c, .core r' c' => r = r' ∧ c ≠ c'
  | .core r c, .gadA r' c' _ => r = r' ∧ c = c'
  | .gadA r' c' _, .core r c => r = r' ∧ c = c'
  | .core _ c, .gadB _ _ _ => c.1 = 0
  | .gadB _ _ _, .core _ c => c.1 = 0
  | .gadA r c j, .gadB r' c' j' => r = r' ∧ c = c' ∧ j = j'
  | .gadB r' c' j', .gadA r c j => r = r' ∧ c = c' ∧ j = j'
  | .gadA r c j, .gadL r' c' j' _ => r = r' ∧ c = c' ∧ j = j'
  | .gadL r' c' j' _, .gadA r c j => r = r' ∧ c = c' ∧ j = j'
  | _, _ => False

instance instDecidableAdjRel (t : ℕ) : DecidableRel (adjRel t) := by
  intro u v
  cases u <;> cases v <;> dsimp only [adjRel] <;> infer_instance

/-- The connected `fvs = t` lower-bound graph `FvsLower.G t`. -/
def G (t : ℕ) : SimpleGraph (V t) where
  Adj := adjRel t
  symm := by
    intro u v h
    cases u <;> cases v <;> simp only [adjRel] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless := by
    intro u h
    cases u <;> simp only [adjRel] at h
    exact h.2 rfl

instance instDecidableGAdj (t : ℕ) : DecidableRel (G t).Adj := instDecidableAdjRel t

/-- The canonical feedback vertex set `S t = {core r 0 | r : Fin t}` of size `t`. -/
def S (t : ℕ) : Finset (V t) :=
  Finset.univ.image (fun r : Fin t ↦ V.core r ⟨0, by omega⟩)

lemma mem_S_iff {t : ℕ} (v : V t) : v ∈ S t ↔ ∃ r : Fin t, v = V.core r ⟨0, by omega⟩ := by
  simp [S, eq_comm]

lemma card_S (t : ℕ) : (S t).card = t := by
  rw [S, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h; cases h; rfl

/-- `G t - S t` is acyclic for every `t : ℕ`. -/
theorem isAcyclic_induce_compl_S (t : ℕ) :
    ((G t).induce {v : V t | v ∉ S t}).IsAcyclic := by
  let U := {v : V t // v ∉ S t}
  have hnotS_core1 : ∀ r : Fin t, V.core r ⟨1, by omega⟩ ∉ S t := by
    intro r h; obtain ⟨_, heq⟩ := (mem_S_iff _).mp h; cases heq
  have hnotS_core2 : ∀ r : Fin t, V.core r ⟨2, by omega⟩ ∉ S t := by
    intro r h; obtain ⟨_, heq⟩ := (mem_S_iff _).mp h; cases heq
  have hnotS_gadA : ∀ r c j, V.gadA r c j ∉ S t := by
    intro r c j h; obtain ⟨_, heq⟩ := (mem_S_iff _).mp h; cases heq
  let parent : U → Option U := fun ⟨v, hv⟩ ↦
    match v with
    | .gadL r c j _ => some ⟨.gadA r c j, hnotS_gadA r c j⟩
    | .gadB r c j => some ⟨.gadA r c j, hnotS_gadA r c j⟩
    | .gadA r c _ =>
      if c.1 = 0 then none
      else if c.1 = 1 then some ⟨.core r ⟨1, by omega⟩, hnotS_core1 r⟩
      else some ⟨.core r ⟨2, by omega⟩, hnotS_core2 r⟩
    | .core r c =>
      if c.1 = 1 then some ⟨.core r ⟨2, by omega⟩, hnotS_core2 r⟩
      else none
  let lvl : U → ℕ := fun ⟨v, _⟩ ↦
    match v with
    | .gadL _ _ _ _ => 3
    | .gadB _ _ _ => 3
    | .gadA _ _ _ => 2
    | .core _ c => if c.1 = 1 then 1 else 0
  refine isAcyclic_of_parent_lvl ((G t).induce {v : V t | v ∉ S t}) parent lvl ?_
  rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
  have hnot0 : ∀ (r : Fin t) (c : Fin 3), V.core r c ∉ S t → c.1 ≠ 0 := by
    intro r c hnot h0
    apply hnot
    refine (mem_S_iff _).mpr ⟨r, ?_⟩
    congr 1; exact Fin.ext h0
  cases u with
  | core r c =>
    have hc0 : c.1 ≠ 0 := hnot0 r c hu
    cases v with
    | core r' c' =>
      have hc'0 : c'.1 ≠ 0 := hnot0 r' c' hv
      rcases hadj with ⟨rfl, hne⟩
      have hcases : (c.1 = 1 ∧ c'.1 = 2) ∨ (c.1 = 2 ∧ c'.1 = 1) := by
        have h1 : c.1 < 3 := c.2
        have h2 : c'.1 < 3 := c'.2
        have hne' : c.1 ≠ c'.1 := fun h ↦ hne (Fin.ext h)
        omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨?_, by simp [lvl, h1, h2]⟩
        simp only [parent, h1, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r) (Fin.ext h2.symm))
      · right
        refine ⟨?_, by simp [lvl, h1, h2]⟩
        simp only [parent, h2, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r) (Fin.ext h1.symm))
    | gadA r' c' j =>
      rcases hadj with ⟨rfl, rfl⟩
      right
      have h12 : c.1 = 1 ∨ c.1 = 2 := by have := c.2; omega
      rcases h12 with h1 | h2
      · refine ⟨?_, by simp [lvl, h1]⟩
        simp only [parent, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r) (Fin.ext h1.symm))
      · refine ⟨?_, by simp [lvl, h2]⟩
        simp only [parent, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r) (Fin.ext h2.symm))
    | gadB _ _ _ => exact absurd hadj hc0
    | gadL _ _ _ _ => exact False.elim hadj
  | gadA r c j =>
    cases v with
    | core r' c' =>
      have hc'0 : c'.1 ≠ 0 := hnot0 r' c' hv
      rcases hadj with ⟨rfl, rfl⟩
      left
      have h12 : c'.1 = 1 ∨ c'.1 = 2 := by have := c'.2; omega
      rcases h12 with h1 | h2
      · refine ⟨?_, by simp [lvl, h1]⟩
        simp only [parent, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r') (Fin.ext h1.symm))
      · refine ⟨?_, by simp [lvl, h2]⟩
        simp only [parent, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, Option.some.injEq]
        exact Subtype.ext (congrArg (V.core r') (Fin.ext h2.symm))
    | gadA _ _ _ => exact False.elim hadj
    | gadB r' c' j' =>
      rcases hadj with ⟨rfl, rfl, rfl⟩
      right; simp [parent, lvl]
    | gadL r' c' j' ℓ =>
      rcases hadj with ⟨rfl, rfl, rfl⟩
      right; simp [parent, lvl]
  | gadB r c j =>
    cases v with
    | core r' c' => exact absurd hadj (hnot0 r' c' hv)
    | gadA r' c' j' =>
      rcases hadj with ⟨rfl, rfl, rfl⟩
      left; simp [parent, lvl]
    | gadB _ _ _ => exact False.elim hadj
    | gadL _ _ _ _ => exact False.elim hadj
  | gadL r c j ℓ =>
    cases v with
    | gadA r' c' j' =>
      rcases hadj with ⟨rfl, rfl, rfl⟩
      left; simp [parent, lvl]
    | core _ _ => exact False.elim hadj
    | gadB _ _ _ => exact False.elim hadj
    | gadL _ _ _ _ => exact False.elim hadj

/-- `FvsLower.G t` is connected for every `t ≥ 1`. -/
theorem connected_G {t : ℕ} (ht : 1 ≤ t) : (G t).Connected := by
  let r₀ : Fin t := ⟨0, by omega⟩
  let c₀ : Fin 3 := ⟨0, by omega⟩
  let j₀ : Fin (2 * t) := ⟨0, by omega⟩
  let root : V t := .core r₀ c₀
  have hreach_core0 : ∀ r : Fin t, (G t).Reachable root (.core r c₀) := by
    intro r
    have h1 : (G t).Adj root (.gadA r₀ c₀ j₀) := ⟨rfl, rfl⟩
    have h2 : (G t).Adj (.gadA r₀ c₀ j₀) (.gadB r₀ c₀ j₀) := ⟨rfl, rfl, rfl⟩
    have h3 : (G t).Adj (.gadB r₀ c₀ j₀) (.core r c₀) := rfl
    exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  have hreach_core : ∀ (r : Fin t) (c : Fin 3), (G t).Reachable root (.core r c) := by
    intro r c
    by_cases hc : c = c₀
    · rw [hc]; exact hreach_core0 r
    · exact (hreach_core0 r).trans (SimpleGraph.Adj.reachable ⟨rfl, Ne.symm hc⟩)
  have hreach_all : ∀ v : V t, (G t).Reachable root v := by
    intro v
    cases v with
    | core r c => exact hreach_core r c
    | gadA r c j =>
      exact (hreach_core r c).trans (SimpleGraph.Adj.reachable ⟨rfl, rfl⟩)
    | gadB r c j =>
      have h1 : (G t).Adj (.core r c) (.gadA r c j) := ⟨rfl, rfl⟩
      have h2 : (G t).Adj (.gadA r c j) (.gadB r c j) := ⟨rfl, rfl, rfl⟩
      exact (hreach_core r c).trans (h1.reachable.trans h2.reachable)
    | gadL r c j ℓ =>
      have h1 : (G t).Adj (.core r c) (.gadA r c j) := ⟨rfl, rfl⟩
      have h2 : (G t).Adj (.gadA r c j) (.gadL r c j ℓ) := ⟨rfl, rfl, rfl⟩
      exact (hreach_core r c).trans (h1.reachable.trans h2.reachable)
  haveI : Nonempty (V t) := ⟨root⟩
  exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-- Linear index in `[0, 6 * t * t)` for the `gadB` vertices. -/
def gadBIdx (t : ℕ) (r : Fin t) (c : Fin 3) (j : Fin (2 * t)) : ℕ :=
  (r.1 * 3 + c.1) * (2 * t) + j.1

lemma gadBIdx_lt (t : ℕ) (r : Fin t) (c : Fin 3) (j : Fin (2 * t)) :
    gadBIdx t r c j < 6 * t * t := by
  have hr : r.1 < t := r.2
  have hc : c.1 < 3 := c.2
  have hj : j.1 < 2 * t := j.2
  have h1 : r.1 * 3 + c.1 + 1 ≤ 3 * t := by omega
  have h2 : (r.1 * 3 + c.1) * (2 * t) + (2 * t) ≤ (3 * t) * (2 * t) := by
    calc (r.1 * 3 + c.1) * (2 * t) + (2 * t)
        = (r.1 * 3 + c.1 + 1) * (2 * t) := by ring
      _ ≤ (3 * t) * (2 * t) := Nat.mul_le_mul_right _ h1
  have h3 : (3 * t) * (2 * t) = 6 * t * t := by ring
  dsimp only [gadBIdx]
  omega

lemma gadBIdx_inj {t : ℕ} {r₁ r₂ : Fin t} {c₁ c₂ : Fin 3} {j₁ j₂ : Fin (2 * t)}
    (h : gadBIdx t r₁ c₁ j₁ = gadBIdx t r₂ c₂ j₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ j₁ = j₂ := by
  have h2t : 0 < 2 * t := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hq : r₁.1 * 3 + c₁.1 = r₂.1 * 3 + c₂.1 := by
    have hdiv := congrArg (· / (2 * t)) h
    dsimp only [gadBIdx] at hdiv
    rw [Nat.mul_comm _ (2 * t), Nat.mul_comm _ (2 * t),
      Nat.mul_add_div h2t, Nat.mul_add_div h2t,
      Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2] at hdiv
    omega
  have hj : j₁.1 = j₂.1 := by
    dsimp only [gadBIdx] at h
    rw [hq] at h
    omega
  have hc1 := c₁.2
  have hc2 := c₂.2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext hj⟩

lemma gadBIdx_surj {t : ℕ} (ht : 1 ≤ t) {n : ℕ} (hn : n < 6 * t * t) :
    ∃ (r : Fin t) (c : Fin 3) (j : Fin (2 * t)), gadBIdx t r c j = n := by
  have h2t : 0 < 2 * t := by omega
  let jv := n % (2 * t)
  let q := n / (2 * t)
  let cv := q % 3
  let rv := q / 3
  have hjlt : jv < 2 * t := Nat.mod_lt n h2t
  have hclt : cv < 3 := Nat.mod_lt q (by omega)
  have hqlt : q < 3 * t := by
    have h6 : 6 * t * t = (3 * t) * (2 * t) := by ring
    exact (Nat.div_lt_iff_lt_mul h2t).mpr (by omega)
  have hrlt : rv < t := by
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by omega)
  refine ⟨⟨rv, hrlt⟩, ⟨cv, hclt⟩, ⟨jv, hjlt⟩, ?_⟩
  dsimp only [gadBIdx, rv, cv, jv, q]
  have h1 : n / (2 * t) / 3 * 3 + n / (2 * t) % 3 = n / (2 * t) := by
    have := Nat.div_add_mod (n / (2 * t)) 3
    omega
  rw [h1]
  have h2 := Nat.div_add_mod n (2 * t)
  linarith

/-- Explicit preference rank function on `FvsLower.G t` witnessing `¬ GraphBound (G t) (t + 1)`. -/
def rankFn (t : ℕ) : V t → V t → ℕ
  | .core r c, .core r' c' =>
    if r' = r ∧ c' = c then
      if c.1 = 0 then 2 * t + 3 + 6 * t * t else 2 * t + 3
    else if r' = r ∧ c' = next3 c then 1
    else if r' = r ∧ c' = prev3 c then t + 2
    else 0
  | .core r c, .gadA r' c' j =>
    if r' = r ∧ c' = c then
      if j.1 < t then j.1 + 2 else j.1 + 3
    else 0
  | .core _ c, .gadB r' c' j' =>
    if c.1 = 0 then 2 * t + 3 + gadBIdx t r' c' j' else 0
  | .core _ _, .gadL _ _ _ _ => 0
  | .gadA r c j, .gadA r' c' j' =>
    if r' = r ∧ c' = c ∧ j' = j then t + 3 else 0
  | .gadA r c j, .gadB r' c' j' =>
    if r' = r ∧ c' = c ∧ j' = j then 1 else 0
  | .gadA r c j, .gadL r' c' j' ℓ =>
    if r' = r ∧ c' = c ∧ j' = j then ℓ.1 + 2 else 0
  | .gadA r c _, .core r' c' =>
    if r' = r ∧ c' = c then t + 2 else 0
  | .gadB r c j, .gadB r' c' j' =>
    if r' = r ∧ c' = c ∧ j' = j then t + 2 else 0
  | .gadB r c j, .gadA r' c' j' =>
    if r' = r ∧ c' = c ∧ j' = j then 1 else 0
  | .gadB _ _ _, .core r' c' =>
    if c'.1 = 0 then r'.1 + 2 else 0
  | .gadB _ _ _, .gadL _ _ _ _ => 0
  | .gadL r c j ℓ, .gadL r' c' j' ℓ' =>
    if r' = r ∧ c' = c ∧ j' = j ∧ ℓ' = ℓ then 2 else 0
  | .gadL r c j _, .gadA r' c' j' =>
    if r' = r ∧ c' = c ∧ j' = j then 1 else 0
  | .gadL _ _ _ _, .core _ _ => 0
  | .gadL _ _ _ _, .gadB _ _ _ => 0

/-- Valid `GraphProfile (G t)` constructed from `rankFn t` via `GraphProfile.ofSurj`. -/
def profile {t : ℕ} (ht : 1 ≤ t) : GraphProfile (G t) :=
  GraphProfile.ofSurj (rankFn t)
    (by
      intro u
      cases u with
      | core r c => simp only [rankFn, true_and, ↓reduceIte]; split_ifs <;> omega
      | gadA r c j => simp only [rankFn, true_and, ↓reduceIte]; omega
      | gadB r c j => simp only [rankFn, true_and, ↓reduceIte]; omega
      | gadL r c j ℓ => simp only [rankFn, true_and, ↓reduceIte]; omega)
    (by
      intro u v hadj
      cases u with
      | core r c =>
        cases v with
        | core r' c' =>
          rcases hadj with ⟨rfl, hne⟩
          have hne' : c' ≠ c := hne.symm
          rcases eq_next3_or_prev3 hne' with rfl | rfl
          · simp [rankFn, next3_ne]
          · simp [rankFn, prev3_ne, (next3_ne_prev3 c).symm]
        | gadA r' c' j =>
          rcases hadj with ⟨rfl, rfl⟩
          simp only [rankFn, true_and, ↓reduceIte]; split_ifs <;> omega
        | gadB r' c' j' =>
          have hc0 : c.1 = 0 := hadj
          simp only [rankFn, hc0, ↓reduceIte]; omega
        | gadL _ _ _ _ => exact False.elim hadj
      | gadA r c j =>
        cases v with
        | core r' c' => rcases hadj with ⟨rfl, rfl⟩; simp [rankFn]
        | gadA _ _ _ => exact False.elim hadj
        | gadB r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
        | gadL r' c' j' ℓ => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
      | gadB r c j =>
        cases v with
        | core r' c' =>
          have hc'0 : c'.1 = 0 := hadj
          simp only [rankFn, hc'0, ↓reduceIte]; omega
        | gadA r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
        | gadB _ _ _ => exact False.elim hadj
        | gadL _ _ _ _ => exact False.elim hadj
      | gadL r c j ℓ =>
        cases v with
        | gadA r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
        | core _ _ => exact False.elim hadj
        | gadB _ _ _ => exact False.elim hadj
        | gadL _ _ _ _ => exact False.elim hadj)
    (by
      intro u v hadj
      cases u with
      | core r c =>
        cases v with
        | core r' c' =>
          rcases hadj with ⟨rfl, hne⟩
          rcases eq_next3_or_prev3 hne.symm with rfl | rfl
          · simp only [rankFn, true_and, ↓reduceIte, next3_ne, and_false]; split_ifs <;> omega
          · simp only [rankFn, true_and, ↓reduceIte, prev3_ne, and_false, (next3_ne_prev3 c).symm]
            split_ifs <;> omega
        | gadA r' c' j =>
          rcases hadj with ⟨rfl, rfl⟩
          have hj : j.1 < 2 * t := j.2
          simp only [rankFn, true_and, ↓reduceIte]; split_ifs <;> omega
        | gadB r' c' j' =>
          have hc0 : c.1 = 0 := hadj
          have hlt := gadBIdx_lt t r' c' j'
          simp only [rankFn, true_and, ↓reduceIte, hc0]; omega
        | gadL _ _ _ _ => exact False.elim hadj
      | gadA r c j =>
        cases v with
        | core r' c' => rcases hadj with ⟨rfl, rfl⟩; simp [rankFn]
        | gadA _ _ _ => exact False.elim hadj
        | gadB r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
        | gadL r' c' j' ℓ =>
          rcases hadj with ⟨rfl, rfl, rfl⟩
          have hℓ : ℓ.1 < t := ℓ.2
          simp only [rankFn, true_and, ↓reduceIte]; omega
      | gadB r c j =>
        cases v with
        | core r' c' =>
          have hc'0 : c'.1 = 0 := hadj
          have hr' : r'.1 < t := r'.2
          simp only [rankFn, true_and, ↓reduceIte, hc'0]; omega
        | gadA r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp only [rankFn, true_and, ↓reduceIte]; omega
        | gadB _ _ _ => exact False.elim hadj
        | gadL _ _ _ _ => exact False.elim hadj
      | gadL r c j ℓ =>
        cases v with
        | gadA r' c' j' => rcases hadj with ⟨rfl, rfl, rfl⟩; simp [rankFn]
        | core _ _ => exact False.elim hadj
        | gadB _ _ _ => exact False.elim hadj
        | gadL _ _ _ _ => exact False.elim hadj)
    (by
      intro u v₁ v₂ h1 h2 heq
      cases u with
      | core r c =>
        cases v₁ with
        | core r₁ c₁ =>
          rcases h1 with ⟨rfl, hne1⟩
          cases v₂ with
          | core r₂ c₂ =>
            rcases h2 with ⟨rfl, hne2⟩
            rcases eq_next3_or_prev3 hne1.symm with rfl | rfl <;>
            rcases eq_next3_or_prev3 hne2.symm with rfl | rfl
            · rfl
            · simp only [rankFn, next3_ne, prev3_ne, (next3_ne_prev3 c).symm, true_and,
                and_false, ↓reduceIte] at heq; omega
            · simp only [rankFn, next3_ne, prev3_ne, (next3_ne_prev3 c).symm, true_and,
                and_false, ↓reduceIte] at heq; omega
            · rfl
          | gadA r₂ c₂ j₂ =>
            rcases h2 with ⟨rfl, rfl⟩
            rcases eq_next3_or_prev3 hne1.symm with rfl | rfl
            · simp only [rankFn, next3_ne, true_and, and_false, ↓reduceIte] at heq
              split_ifs at heq <;> omega
            · simp only [rankFn, prev3_ne, (next3_ne_prev3 c).symm, true_and, and_false,
                ↓reduceIte] at heq
              split_ifs at heq <;> omega
          | gadB r₂ c₂ j₂ =>
            have hc0 : c.1 = 0 := h2
            rcases eq_next3_or_prev3 hne1.symm with rfl | rfl
            · simp only [rankFn, next3_ne, hc0, true_and, and_false, ↓reduceIte] at heq; omega
            · simp only [rankFn, prev3_ne, (next3_ne_prev3 c).symm, hc0, true_and, and_false,
                ↓reduceIte] at heq; omega
          | gadL _ _ _ _ => exact False.elim h2
        | gadA r₁ c₁ j₁ =>
          rcases h1 with ⟨rfl, rfl⟩
          cases v₂ with
          | core r₂ c₂ =>
            rcases h2 with ⟨rfl, hne2⟩
            rcases eq_next3_or_prev3 hne2.symm with rfl | rfl
            · simp only [rankFn, next3_ne, true_and, and_false, ↓reduceIte] at heq
              split_ifs at heq <;> omega
            · simp only [rankFn, prev3_ne, (next3_ne_prev3 c).symm, true_and, and_false,
                ↓reduceIte] at heq
              split_ifs at heq <;> omega
          | gadA r₂ c₂ j₂ =>
            rcases h2 with ⟨rfl, rfl⟩
            simp only [rankFn, true_and, ↓reduceIte] at heq
            congr 1; apply Fin.ext; split_ifs at heq <;> omega
          | gadB r₂ c₂ j₂ =>
            have hc0 : c.1 = 0 := h2
            have hj1 := j₁.2
            simp only [rankFn, hc0, true_and, ↓reduceIte] at heq
            split_ifs at heq <;> omega
          | gadL _ _ _ _ => exact False.elim h2
        | gadB r₁ c₁ j₁ =>
          have hc0 : c.1 = 0 := h1
          cases v₂ with
          | core r₂ c₂ =>
            rcases h2 with ⟨rfl, hne2⟩
            rcases eq_next3_or_prev3 hne2.symm with rfl | rfl
            · simp only [rankFn, next3_ne, hc0, true_and, and_false, ↓reduceIte] at heq; omega
            · simp only [rankFn, prev3_ne, (next3_ne_prev3 c).symm, hc0, true_and, and_false,
                ↓reduceIte] at heq; omega
          | gadA r₂ c₂ j₂ =>
            rcases h2 with ⟨rfl, rfl⟩
            have hj2 := j₂.2
            simp only [rankFn, hc0, true_and, ↓reduceIte] at heq
            split_ifs at heq <;> omega
          | gadB r₂ c₂ j₂ =>
            simp only [rankFn, hc0, ↓reduceIte] at heq
            have hidx : gadBIdx t r₁ c₁ j₁ = gadBIdx t r₂ c₂ j₂ := by omega
            obtain ⟨rfl, rfl, rfl⟩ := gadBIdx_inj hidx
            rfl
          | gadL _ _ _ _ => exact False.elim h2
        | gadL _ _ _ _ => exact False.elim h1
      | gadA r c j =>
        cases v₁ with
        | core r₁ c₁ =>
          rcases h1 with ⟨rfl, rfl⟩
          cases v₂ with
          | core r₂ c₂ => rcases h2 with ⟨rfl, rfl⟩; rfl
          | gadA _ _ _ => exact False.elim h2
          | gadB r₂ c₂ j₂ => rcases h2 with ⟨rfl, rfl, rfl⟩; simp only [rankFn, true_and, ↓reduceIte] at heq; omega
          | gadL r₂ c₂ j₂ ℓ₂ =>
            rcases h2 with ⟨rfl, rfl, rfl⟩
            have := ℓ₂.2
            simp only [rankFn, true_and, ↓reduceIte] at heq; omega
        | gadA _ _ _ => exact False.elim h1
        | gadB r₁ c₁ j₁ =>
          rcases h1 with ⟨rfl, rfl, rfl⟩
          cases v₂ with
          | core r₂ c₂ => rcases h2 with ⟨rfl, rfl⟩; simp only [rankFn, true_and, ↓reduceIte] at heq; omega
          | gadA _ _ _ => exact False.elim h2
          | gadB r₂ c₂ j₂ => rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
          | gadL r₂ c₂ j₂ ℓ₂ =>
            rcases h2 with ⟨rfl, rfl, rfl⟩
            simp only [rankFn, true_and, ↓reduceIte] at heq; omega
        | gadL r₁ c₁ j₁ ℓ₁ =>
          rcases h1 with ⟨rfl, rfl, rfl⟩
          cases v₂ with
          | core r₂ c₂ =>
            rcases h2 with ⟨rfl, rfl⟩
            have := ℓ₁.2
            simp only [rankFn, true_and, ↓reduceIte] at heq; omega
          | gadA _ _ _ => exact False.elim h2
          | gadB r₂ c₂ j₂ =>
            rcases h2 with ⟨rfl, rfl, rfl⟩
            simp only [rankFn, true_and, ↓reduceIte] at heq; omega
          | gadL r₂ c₂ j₂ ℓ₂ =>
            rcases h2 with ⟨rfl, rfl, rfl⟩
            simp only [rankFn, true_and, ↓reduceIte] at heq
            congr 1; exact Fin.ext (by omega)
      | gadB r c j =>
        cases v₁ with
        | core r₁ c₁ =>
          have hc1 : c₁.1 = 0 := h1
          cases v₂ with
          | core r₂ c₂ =>
            have hc2 : c₂.1 = 0 := h2
            simp only [rankFn, hc1, hc2, ↓reduceIte] at heq
            congr 1
            · exact Fin.ext (by omega)
            · exact Fin.ext (by omega)
          | gadA r₂ c₂ j₂ =>
            rcases h2 with ⟨rfl, rfl, rfl⟩
            simp only [rankFn, hc1, true_and, ↓reduceIte] at heq; omega
          | gadB _ _ _ => exact False.elim h2
          | gadL _ _ _ _ => exact False.elim h2
        | gadA r₁ c₁ j₁ =>
          rcases h1 with ⟨rfl, rfl, rfl⟩
          cases v₂ with
          | core r₂ c₂ =>
            have hc2 : c₂.1 = 0 := h2
            simp only [rankFn, hc2, true_and, ↓reduceIte] at heq; omega
          | gadA r₂ c₂ j₂ => rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
          | gadB _ _ _ => exact False.elim h2
          | gadL _ _ _ _ => exact False.elim h2
        | gadB _ _ _ => exact False.elim h1
        | gadL _ _ _ _ => exact False.elim h1
      | gadL r c j ℓ =>
        cases v₁ with
        | gadA r₁ c₁ j₁ =>
          rcases h1 with ⟨rfl, rfl, rfl⟩
          cases v₂ with
          | gadA r₂ c₂ j₂ => rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
          | core _ _ => exact False.elim h2
          | gadB _ _ _ => exact False.elim h2
          | gadL _ _ _ _ => exact False.elim h2
        | core _ _ => exact False.elim h1
        | gadB _ _ _ => exact False.elim h1
        | gadL _ _ _ _ => exact False.elim h1)
    (by
      intro u q hq1 hqlt
      cases u with
      | core r c =>
        simp only [rankFn, true_and, ↓reduceIte] at hqlt
        by_cases h1 : q = 1
        · refine ⟨.core r (next3 c), ⟨rfl, (next3_ne c).symm⟩, ?_⟩
          simp [rankFn, next3_ne, h1]
        · by_cases h2 : q ≤ t + 1
          · refine ⟨.gadA r c ⟨q - 2, by omega⟩, ⟨rfl, rfl⟩, ?_⟩
            simp only [rankFn, true_and, ↓reduceIte]
            split_ifs <;> omega
          · by_cases h3 : q = t + 2
            · refine ⟨.core r (prev3 c), ⟨rfl, (prev3_ne c).symm⟩, ?_⟩
              simp [rankFn, prev3_ne, (next3_ne_prev3 c).symm, h3]
            · by_cases h4 : q ≤ 2 * t + 2
              · refine ⟨.gadA r c ⟨q - 3, by omega⟩, ⟨rfl, rfl⟩, ?_⟩
                simp only [rankFn, true_and, ↓reduceIte]
                split_ifs <;> omega
              · have hc0 : c.1 = 0 := by
                  by_contra hne
                  simp only [hne, ↓reduceIte] at hqlt
                  omega
                simp only [hc0, ↓reduceIte] at hqlt
                obtain ⟨r', c', j', hidx⟩ := gadBIdx_surj ht (n := q - (2 * t + 3)) (by omega)
                refine ⟨.gadB r' c' j', hc0, ?_⟩
                simp only [rankFn, hc0, ↓reduceIte, hidx]
                omega
      | gadA r c j =>
        simp only [rankFn, true_and, ↓reduceIte] at hqlt
        by_cases h1 : q = 1
        · exact ⟨.gadB r c j, ⟨rfl, rfl, rfl⟩, by simp [rankFn, h1]⟩
        · by_cases h2 : q ≤ t + 1
          · exact ⟨.gadL r c j ⟨q - 2, by omega⟩, ⟨rfl, rfl, rfl⟩, by simp [rankFn]; omega⟩
          · exact ⟨.core r c, ⟨rfl, rfl⟩, by simp [rankFn]; omega⟩
      | gadB r c j =>
        simp only [rankFn, true_and, ↓reduceIte] at hqlt
        by_cases h1 : q = 1
        · exact ⟨.gadA r c j, ⟨rfl, rfl, rfl⟩, by simp [rankFn, h1]⟩
        · exact ⟨.core ⟨q - 2, by omega⟩ ⟨0, by omega⟩, rfl, by simp [rankFn]; omega⟩
      | gadL r c j ℓ =>
        simp only [rankFn, true_and, ↓reduceIte] at hqlt
        exact ⟨.gadA r c j, ⟨rfl, rfl, rfl⟩, by simp [rankFn]; omega⟩)

/-- **Theorem 54d (`FvsLower.G t` has no `(t + 1)`-stable matching).**
For every `t ≥ 1`, `¬ GraphBound (FvsLower.G t) (t + 1)`. -/
theorem not_graphBound {t : ℕ} (ht : 1 ≤ t) : ¬ GraphBound (G t) (t + 1) := by
  intro hgb
  obtain ⟨μ, hacc, hstab⟩ := hgb (profile ht)
  have hrank : ∀ u v, (profile ht).rank u v = rankFn t u v := fun _ _ ↦ rfl
  -- Helper: if `μ (gadA r c j) = core r c`, then `μ (gadB r c j) = core r' 0` for some `r'`.
  have hA_imp_B : ∀ (r : Fin t) (c : Fin 3) (j : Fin (2 * t)),
      μ.val (.gadA r c j) = .core r c →
      ∃ r' : Fin t, μ.val (.gadB r c j) = .core r' ⟨0, by omega⟩ := by
    intro r c j hμA
    have hnotblk := hstab (.gadA r c j) (.gadB r c j)
    have hadj : (G t).Adj (.gadA r c j) (.gadB r c j) := ⟨rfl, rfl, rfl⟩
    have hne : μ.val (.gadA r c j) ≠ .gadB r c j := by rw [hμA]; intro h; cases h
    have hrA : (profile ht).rank (.gadA r c j) (.gadB r c j) + (t + 1) ≤
        (profile ht).rank (.gadA r c j) (μ.val (.gadA r c j)) := by
      rw [hμA, hrank, hrank]; simp [rankFn]; omega
    have hrB_lt : (profile ht).rank (.gadB r c j) (μ.val (.gadB r c j)) < t + 2 := by
      by_contra hge
      push_neg at hge
      apply hnotblk
      refine ⟨hadj, hne, hrA, ?_⟩
      rw [hrank]
      have : rankFn t (.gadB r c j) (.gadA r c j) = 1 := by simp [rankFn]
      rw [this]; omega
    rcases hacc (.gadB r c j) with hfix | hBadj
    · rw [hfix, hrank] at hrB_lt
      simp only [rankFn, true_and, ↓reduceIte] at hrB_lt
      omega
    · cases hmv : μ.val (.gadB r c j) with
      | core r' c' =>
        rw [hmv] at hBadj
        have hc'0 : c'.1 = 0 := hBadj
        exact ⟨r', by congr 1; exact Fin.ext hc'0⟩
      | gadA r' c' j' =>
        rw [hmv] at hBadj
        rcases hBadj with ⟨hr, hc, hj⟩
        subst hr hc hj
        have hinv := μ.prop (.gadB r' c' j')
        rw [hmv, hμA] at hinv
        cases hinv
      | gadB _ _ _ => rw [hmv] at hBadj; exact False.elim hBadj
      | gadL _ _ _ _ => rw [hmv] at hBadj; exact False.elim hBadj
  let c0 : Fin 3 := (0 : Fin 3)
  let c1 : Fin 3 := (1 : Fin 3)
  let c2 : Fin 3 := (2 : Fin 3)
  -- Define `Q := {r' : Fin t | ∃ r c j, μ (core r' 0) = gadB r c j}` and
  -- `Acore := {(r, c, j) | μ (gadA r c j) = core r c}`.
  let Q : Finset (Fin t) :=
    Finset.univ.filter (fun r' : Fin t ↦ ∃ r c j, μ.val (.core r' c0) = .gadB r c j)
  let Acore : Finset (Fin t × Fin 3 × Fin (2 * t)) :=
    Finset.univ.filter (fun q ↦ μ.val (.gadA q.1 q.2.1 q.2.2) = .core q.1 q.2.1)
  -- Step 1: `Acore.card ≤ Q.card` via `(r, c, j) ↦ r'` where `μ (gadB r c j) = core r' 0`.
  have hA_le_Q : Acore.card ≤ Q.card := by
    have hmap : ∀ q ∈ Acore, ∃ r' ∈ Q, μ.val (.gadB q.1 q.2.1 q.2.2) = .core r' c0 := by
      intro ⟨r, c, j⟩ hq
      have hμA : μ.val (.gadA r c j) = .core r c := (Finset.mem_filter.mp hq).2
      obtain ⟨r', hr'⟩ := hA_imp_B r c j hμA
      have hr'Q : r' ∈ Q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, c, j, ?_⟩
        have hinv := μ.prop (.gadB r c j)
        rwa [hr'] at hinv
      exact ⟨r', hr'Q, hr'⟩
    let phi : Fin t × Fin 3 × Fin (2 * t) → Fin t := fun q ↦
      if hq : q ∈ Acore then (hmap q hq).choose else ⟨0, by omega⟩
    have hphi_mem : ∀ q ∈ Acore, phi q ∈ Q := fun q hq ↦ by
      dsimp only [phi]; rw [dif_pos hq]; exact (hmap q hq).choose_spec.1
    have hphi_eq : ∀ q ∈ Acore,
        μ.val (.gadB q.1 q.2.1 q.2.2) = .core (phi q) c0 := fun q hq ↦ by
      dsimp only [phi]; rw [dif_pos hq]; exact (hmap q hq).choose_spec.2
    have hphi_inj : Set.InjOn phi (Acore : Set _) := by
      rintro ⟨r₁, c₁, j₁⟩ hq₁ ⟨r₂, c₂, j₂⟩ hq₂ heq
      have h1 := hphi_eq (r₁, c₁, j₁) hq₁
      have h2 := hphi_eq (r₂, c₂, j₂) hq₂
      rw [heq] at h1
      have hB : V.gadB r₁ c₁ j₁ = V.gadB r₂ c₂ j₂ :=
        μ.val.injective (h1.trans h2.symm)
      cases hB
      rfl
    calc Acore.card = (Acore.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ ≤ Q.card := Finset.card_le_card (Finset.image_subset_iff.mpr hphi_mem)
  -- Step 2: For every `r' ∈ Q`, BOTH `core r' 1` and `core r' 2` match a `gadA` vertex!
  have hQ_imp_2 : ∀ r' ∈ Q,
      (∃ j₂ : Fin (2 * t), μ.val (.core r' c2) = .gadA r' c2 j₂) ∧
      (∃ j₁ : Fin (2 * t), μ.val (.core r' c1) = .gadA r' c1 j₁) := by
    intro r' hr'Q
    obtain ⟨rb, cb, jb, hμ0⟩ := (Finset.mem_filter.mp hr'Q).2
    have hr0_ge : 2 * t + 3 ≤ (profile ht).rank (.core r' c0) (μ.val (.core r' c0)) := by
      rw [hμ0, hrank]; simp [rankFn, c0]
    -- First show `core r' 2` must match some `gadA r' 2 j₂`.
    have h2 : ∃ j₂ : Fin (2 * t), μ.val (.core r' c2) = .gadA r' c2 j₂ := by
      have hnotblk := hstab (.core r' c0) (.core r' c2)
      have hadj : (G t).Adj (.core r' c0) (.core r' c2) := ⟨rfl, by decide⟩
      have hne : μ.val (.core r' c0) ≠ .core r' c2 := by rw [hμ0]; intro h; cases h
      have hr0_want : (profile ht).rank (.core r' c0) (.core r' c2) + (t + 1) ≤
          (profile ht).rank (.core r' c0) (μ.val (.core r' c0)) := by
        have hval : (profile ht).rank (.core r' c0) (.core r' c2) = t + 2 := by
          rw [hrank]; simp [rankFn, c0, c2, next3, prev3]
        omega
      have hr2_lt : (profile ht).rank (.core r' c2) (μ.val (.core r' c2)) < t + 2 := by
        by_contra hge
        push_neg at hge
        apply hnotblk
        refine ⟨hadj, hne, hr0_want, ?_⟩
        have hval : (profile ht).rank (.core r' c2) (.core r' c0) = 1 := by
          rw [hrank]; simp [rankFn, c0, c2, next3]
        omega
      rcases hacc (.core r' c2) with hfix | h2adj
      · rw [hfix, hrank] at hr2_lt
        simp [rankFn, c2] at hr2_lt
        omega
      · cases hmv : μ.val (.core r' c2) with
        | core r'' c'' =>
          rw [hmv] at h2adj hr2_lt
          rcases h2adj with ⟨rfl, hne'⟩
          rcases eq_next3_or_prev3 hne'.symm with rfl | rfl
          · have hinv := μ.prop (.core r' c2)
            have hnext_eq : next3 c2 = c0 := by decide
            rw [hmv, hnext_eq, hμ0] at hinv
            cases hinv
          · rw [hrank] at hr2_lt
            simp only [rankFn, prev3_ne, (next3_ne_prev3 _).symm, true_and, and_false,
              ↓reduceIte] at hr2_lt
            omega
        | gadA r'' c'' j₂ =>
          rw [hmv] at h2adj
          rcases h2adj with ⟨rfl, rfl⟩
          exact ⟨j₂, rfl⟩
        | gadB _ _ _ => rw [hmv] at h2adj; change c2.1 = 0 at h2adj; exact absurd h2adj (by decide)
        | gadL _ _ _ _ => rw [hmv] at h2adj; exact False.elim h2adj
    -- Next show `core r' 1` must match some `gadA r' 1 j₁`.
    obtain ⟨j₂, hμ2⟩ := h2
    refine ⟨⟨j₂, hμ2⟩, ?_⟩
    rcases hacc (.core r' c1) with hfix | h1adj
    · exfalso
      apply hstab (.core r' c0) (.core r' c1)
      have hadj01 : (G t).Adj (.core r' c0) (.core r' c1) := ⟨rfl, by decide⟩
      have hne01 : μ.val (.core r' c0) ≠ .core r' c1 := by rw [hμ0]; intro h; cases h
      have hw0 : (profile ht).rank (.core r' c0) (.core r' c1) + (t + 1) ≤
          (profile ht).rank (.core r' c0) (μ.val (.core r' c0)) := by
        have hval : (profile ht).rank (.core r' c0) (.core r' c1) = 1 := by
          rw [hrank]; simp [rankFn, c0, c1, next3]
        omega
      have hw1 : (profile ht).rank (.core r' c1) (.core r' c0) + (t + 1) ≤
          (profile ht).rank (.core r' c1) (μ.val (.core r' c1)) := by
        have hval : (profile ht).rank (.core r' c1) (.core r' c0) = t + 2 := by
          rw [hrank]; simp [rankFn, c0, c1, next3, prev3]
        have hself1 : (profile ht).rank (.core r' c1) (μ.val (.core r' c1)) = 2 * t + 3 := by
          rw [hfix, hrank]; simp [rankFn, c1]
        omega
      exact ⟨hadj01, hne01, hw0, hw1⟩
    · cases hmv : μ.val (.core r' c1) with
      | core r'' c'' =>
        rw [hmv] at h1adj
        rcases h1adj with ⟨rfl, hne'⟩
        have hc02 : c'' = c0 ∨ c'' = c2 := by
          fin_cases c'' <;> simp_all [c0, c1, c2]
        rcases hc02 with rfl | rfl
        · have hinv := μ.prop (.core r' c1)
          rw [hmv, hμ0] at hinv; cases hinv
        · have hinv := μ.prop (.core r' c1)
          rw [hmv, hμ2] at hinv; cases hinv
      | gadA r'' c'' j₁ =>
        rw [hmv] at h1adj
        rcases h1adj with ⟨rfl, rfl⟩
        exact ⟨j₁, rfl⟩
      | gadB _ _ _ => rw [hmv] at h1adj; change c1.1 = 0 at h1adj; exact absurd h1adj (by decide)
      | gadL _ _ _ _ => rw [hmv] at h1adj; exact False.elim h1adj
  -- Step 3: `2 * Q.card ≤ Acore.card`, hence `Q = ∅` and `Acore = ∅`!
  have h2Q_le_A : 2 * Q.card ≤ Acore.card := by
    let s1 : Finset (Fin t × Fin 3 × Fin (2 * t)) := Acore.filter (fun q ↦ q.2.1 = c1)
    let s2 : Finset (Fin t × Fin 3 × Fin (2 * t)) := Acore.filter (fun q ↦ q.2.1 = c2)
    have hdisj : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (Finset.mem_filter.mp hq2).2
      have : c1 = c2 := h1.symm.trans h2
      exact absurd this (by decide)
    have hsub : s1 ∪ s2 ⊆ Acore :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hQ_le_s1 : Q.card ≤ s1.card := by
      have hsubQ : Q ⊆ s1.image Prod.fst := by
        intro r' hr'Q
        obtain ⟨_, ⟨j₁, hμ1⟩⟩ := hQ_imp_2 r' hr'Q
        refine Finset.mem_image.mpr ⟨(r', c1, j₁), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hinv := μ.prop (.core r' c1)
        rwa [hμ1] at hinv
      exact le_trans (Finset.card_le_card hsubQ) Finset.card_image_le
    have hQ_le_s2 : Q.card ≤ s2.card := by
      have hsubQ : Q ⊆ s2.image Prod.fst := by
        intro r' hr'Q
        obtain ⟨⟨j₂, hμ2⟩, _⟩ := hQ_imp_2 r' hr'Q
        refine Finset.mem_image.mpr ⟨(r', c2, j₂), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hinv := μ.prop (.core r' c2)
        rwa [hμ2] at hinv
      exact le_trans (Finset.card_le_card hsubQ) Finset.card_image_le
    have hu := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hu
    omega
  have hQ_zero : Q.card = 0 := by omega
  have hA_zero : Acore.card = 0 := by omega
  have hQ_empty : Q = ∅ := Finset.card_eq_zero.mp hQ_zero
  have hA_empty : Acore = ∅ := Finset.card_eq_zero.mp hA_zero
  -- Step 4: Analyze triangle `r₀ = ⟨0, ht⟩`: none of its 3 vertices matches outside the triangle!
  let r₀ : Fin t := ⟨0, by omega⟩
  have htri_closed : ∀ c : Fin 3,
      μ.val (.core r₀ c) = .core r₀ c ∨
      μ.val (.core r₀ c) = .core r₀ (next3 c) ∨
      μ.val (.core r₀ c) = .core r₀ (prev3 c) := by
    intro c
    rcases hacc (.core r₀ c) with hfix | hadj
    · left; exact hfix
    · cases hmv : μ.val (.core r₀ c) with
      | core r' c' =>
        rw [hmv] at hadj
        rcases hadj with ⟨rfl, hne⟩
        right; rcases eq_next3_or_prev3 hne.symm with rfl | rfl
        · left; rfl
        · right; rfl
      | gadA r' c' j =>
        exfalso
        rw [hmv] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        have hmem : (r₀, c, j) ∈ Acore := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hinv := μ.prop (.core r₀ c)
          rwa [hmv] at hinv
        rw [hA_empty] at hmem
        exact Finset.notMem_empty _ hmem
      | gadB r' c' j =>
        exfalso
        rw [hmv] at hadj
        have hc0 : c = c0 := Fin.ext hadj
        subst hc0
        have hmem : r₀ ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r', c', j, hmv⟩
        rw [hQ_empty] at hmem
        exact Finset.notMem_empty _ hmem
      | gadL _ _ _ _ => rw [hmv] at hadj; exact False.elim hadj
  -- On a 3-vertex triangle, at least one vertex `core r₀ c` is fixed by `μ`!
  have hex_fix : ∃ c : Fin 3, μ.val (.core r₀ c) = .core r₀ c := by
    by_contra hnofix
    push_neg at hnofix
    have h0 := htri_closed c0
    have h1 := htri_closed c1
    have h2 := htri_closed c2
    have hn0 : next3 c0 = c1 := by decide
    have hp0 : prev3 c0 = c2 := by decide
    have hn1 : next3 c1 = c2 := by decide
    have hp1 : prev3 c1 = c0 := by decide
    have hn2 : next3 c2 = c0 := by decide
    have hp2 : prev3 c2 = c1 := by decide
    rw [hn0, hp0] at h0
    rw [hn1, hp1] at h1
    rw [hn2, hp2] at h2
    rcases h0 with h00 | h01 | h02
    · exact hnofix c0 h00
    · have h10 : μ.val (.core r₀ c1) = .core r₀ c0 := by
        have := μ.prop (.core r₀ c0); rwa [h01] at this
      rcases h2 with h22 | h20 | h21
      · exact hnofix c2 h22
      · have h := μ.prop (.core r₀ c2); rw [h20, h01] at h
        exact absurd (V.core.inj h).2 (by decide)
      · have h := μ.prop (.core r₀ c2); rw [h21, h10] at h
        exact absurd (V.core.inj h).2 (by decide)
    · have h20 : μ.val (.core r₀ c2) = .core r₀ c0 := by
        have := μ.prop (.core r₀ c0); rwa [h02] at this
      rcases h1 with h11 | h12 | h10
      · exact hnofix c1 h11
      · have h := μ.prop (.core r₀ c1); rw [h12, h20] at h
        exact absurd (V.core.inj h).2 (by decide)
      · have h := μ.prop (.core r₀ c1); rw [h10, h02] at h
        exact absurd (V.core.inj h).2 (by decide)
  -- If `core r₀ c` is fixed, then `(core r₀ c, core r₀ (prev3 c))` `(t + 1)`-blocks!
  obtain ⟨c, hfix⟩ := hex_fix
  apply hstab (.core r₀ c) (.core r₀ (prev3 c))
  refine ⟨⟨rfl, (prev3_ne c).symm⟩, ?_, ?_, ?_⟩
  · rw [hfix]; intro h; exact (prev3_ne c).symm (V.core.inj h).2
  · rw [hfix, hrank, hrank]
    simp only [rankFn, true_and, prev3_ne, (next3_ne_prev3 c).symm, ↓reduceIte]
    split_ifs <;> omega
  · have hzx : (profile ht).rank (.core r₀ (prev3 c)) (.core r₀ c) = 1 := by
      rw [hrank]
      have hne : c ≠ prev3 c := (prev3_ne c).symm
      have hnx : c = next3 (prev3 c) := (next3_prev3 c).symm
      simp only [rankFn, true_and, hne, ↓reduceIte]
      rw [if_pos hnx]
    rw [hzx]
    rcases htri_closed (prev3 c) with hz_fix | hz_nx | hz_pr
    · rw [hz_fix, hrank]
      simp only [rankFn, true_and, ↓reduceIte]
      split_ifs <;> omega
    · exfalso
      have hinv := μ.prop (.core r₀ (prev3 c))
      rw [hz_nx, next3_prev3 c, hfix] at hinv
      exact (prev3_ne c).symm (V.core.inj hinv).2
    · rw [hz_pr, hrank]
      simp only [rankFn, true_and, prev3_ne, (next3_ne_prev3 _).symm, ↓reduceIte]
      omega

/-- **Theorem 54d (`graphThreshold` form).** For every `t ≥ 1`, `t + 2 ≤ graphThreshold (FvsLower.G t)`. -/
theorem graphThreshold_ge {t : ℕ} (ht : 1 ≤ t) : t + 2 ≤ graphThreshold (G t) :=
  le_graphThreshold fun k _ hgb ↦ by
    by_contra hlt
    exact not_graphBound ht (hgb.of_le (by omega))

/-- At `t = 1`, `FvsLower.G 1` recovers exact threshold `K(FvsLower.G 1) = 3` on `21` vertices. -/
theorem graphThreshold_one : graphThreshold (G 1) = 3 := by
  have hlb : 3 ≤ graphThreshold (G 1) := graphThreshold_ge (by omega)
  have hub : graphThreshold (G 1) ≤ 3 :=
    graphThreshold_le_three_of_feedbackVertexSet_le_one (S 1) (by rw [card_S])
      (isAcyclic_induce_compl_S 1)
  omega

end FvsLower

/-- **Theorem 54e (connected linear `fvs` lower bound `F(t) ≥ t + 2` for all `t ≥ 1`).**
For every `t ≥ 1`, there exists a connected finite simple graph `G` with a feedback vertex set
`S` of size `t` and `t + 2 ≤ graphThreshold G`, raising the asymptotic lower slope of `F(t) / t`
from `3 / 4` to `1`. -/
theorem exists_connected_feedbackVertexSet_graphThreshold_ge_add_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (S : Finset (Fin n)),
      G.Connected ∧ S.card = t ∧
      (G.induce {v : Fin n | v ∉ S}).IsAcyclic ∧
      t + 2 ≤ graphThreshold G := by
  classical
  let e : FvsLower.V t ≃ Fin (Fintype.card (FvsLower.V t)) := Fintype.equivFin (FvsLower.V t)
  let G' : SimpleGraph (Fin (Fintype.card (FvsLower.V t))) := SimpleGraph.map e.toEmbedding (FvsLower.G t)
  let iso : FvsLower.G t ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [G', SimpleGraph.map_adj, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]; exact hab
        · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  let S' : Finset (Fin (Fintype.card (FvsLower.V t))) := (FvsLower.S t).image e
  have hS'_card : S'.card = t := by
    rw [Finset.card_image_of_injective _ e.injective, FvsLower.card_S]
  have hconn' : G'.Connected := by
    haveI : Nonempty (Fin (Fintype.card (FvsLower.V t))) := ⟨e (.core ⟨0, by omega⟩ ⟨0, by omega⟩)⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := (FvsLower.connected_G ht).preconnected (e.symm u) (e.symm v)
    have hw := w.map iso.toHom
    simpa [iso] using hw.reachable
  have hacyc' : (G'.induce {v | v ∉ S'}).IsAcyclic := by
    let emb : G'.induce {v | v ∉ S'} ↪g (FvsLower.G t).induce {v | v ∉ FvsLower.S t} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, fun h ↦ hx (Finset.mem_image.mpr ⟨e.symm x, h, e.apply_symm_apply x⟩)⟩
        inj' := fun ⟨x, _⟩ ⟨y, _⟩ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))
        map_rel_iff' := by
          intro ⟨x, _⟩ ⟨y, _⟩
          change (FvsLower.G t).Adj (e.symm x) (e.symm y) ↔ G'.Adj x y
          have h := iso.map_rel_iff (a := e.symm x) (b := e.symm y)
          simpa [iso] using h.symm }
    intro v c hc
    exact FvsLower.isAcyclic_induce_compl_S t (c.map emb.toHom) (hc.map emb.injective)
  have hthr : t + 2 ≤ graphThreshold G' :=
    le_graphThreshold fun k _ hgb ↦ by
      by_contra hlt
      exact FvsLower.not_graphBound ht ((hgb.of_equiv e (fun a b ↦ iso.map_rel_iff.symm)).of_le (by omega))
  exact ⟨_, G', inferInstance, S', hconn', hS'_card, hacyc', hthr⟩

/-- **Theorem 54f (`F(2) ∈ {4, 5}`).** There exists a connected `102`-vertex graph `G` with
a `2`-vertex feedback vertex set `S` (hence `fvs(G) = 2`, since `K(G) ≥ 4 > 3 = F(1)`) and
`4 ≤ graphThreshold G ≤ 5`, narrowing `F(2)` to `{4, 5}`. -/
theorem exists_connected_feedbackVertexSet_two_graphThreshold_in_four_five :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (S : Finset (Fin n)),
      n = 102 ∧ G.Connected ∧ S.card = 2 ∧
      (G.induce {v : Fin n | v ∉ S}).IsAcyclic ∧
      4 ≤ graphThreshold G ∧ graphThreshold G ≤ 5 := by
  classical
  let e : FvsLower.V 2 ≃ Fin (Fintype.card (FvsLower.V 2)) := Fintype.equivFin (FvsLower.V 2)
  let G' : SimpleGraph (Fin (Fintype.card (FvsLower.V 2))) := SimpleGraph.map e.toEmbedding (FvsLower.G 2)
  let iso : FvsLower.G 2 ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [G', SimpleGraph.map_adj, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          rw [← e.injective ha, ← e.injective hb]; exact hab
        · intro huv; exact ⟨u, v, huv, rfl, rfl⟩ }
  let S' : Finset (Fin (Fintype.card (FvsLower.V 2))) := (FvsLower.S 2).image e
  have hS'_card : S'.card = 2 := by
    rw [Finset.card_image_of_injective _ e.injective, FvsLower.card_S]
  have hconn' : G'.Connected := by
    haveI : Nonempty (Fin (Fintype.card (FvsLower.V 2))) := ⟨e (.core ⟨0, by omega⟩ ⟨0, by omega⟩)⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := (FvsLower.connected_G (by omega)).preconnected (e.symm u) (e.symm v)
    simpa [iso] using (w.map iso.toHom).reachable
  have hacyc' : (G'.induce {v | v ∉ S'}).IsAcyclic := by
    let emb : G'.induce {v | v ∉ S'} ↪g (FvsLower.G 2).induce {v | v ∉ FvsLower.S 2} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e.symm x, fun h ↦ hx (Finset.mem_image.mpr ⟨e.symm x, h, e.apply_symm_apply x⟩)⟩
        inj' := fun ⟨x, _⟩ ⟨y, _⟩ h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))
        map_rel_iff' := by
          intro ⟨x, _⟩ ⟨y, _⟩
          change (FvsLower.G 2).Adj (e.symm x) (e.symm y) ↔ G'.Adj x y
          have h := iso.map_rel_iff (a := e.symm x) (b := e.symm y)
          simpa [iso] using h.symm }
    intro v c hc
    exact FvsLower.isAcyclic_induce_compl_S 2 (c.map emb.toHom) (hc.map emb.injective)
  have hlb : 4 ≤ graphThreshold G' :=
    le_graphThreshold fun k _ hgb ↦ by
      by_contra hlt
      exact FvsLower.not_graphBound (t := 2) (by omega)
        ((hgb.of_equiv e (fun a b ↦ iso.map_rel_iff.symm)).of_le (by omega))
  have hub : graphThreshold G' ≤ 5 := by
    have := graphThreshold_le_two_mul_add_one_of_feedbackVertexSet_le_six S'
      (by omega) (by omega) hacyc'
    omega
  have hcard : Fintype.card (FvsLower.V 2) = 102 := by
    rw [FvsLower.card_V]; norm_num
  exact ⟨_, G', inferInstance, S', hcard, hconn', hS'_card, hacyc', hlb, hub⟩

/-- **Theorem 54g (universal strict separation `V(t) + 2 ≤ F(t)` for every `t ≥ 1`).**
For every `t ≥ 1` and every finite simple graph `G` with a vertex cover `C` of size `|C| ≤ t`,
`graphThreshold G + 2 ≤ graphThreshold (FvsLower.G t)` (where `FvsLower.G t` is connected with
feedback vertex set `FvsLower.S t` of size `t`). -/
theorem graphThreshold_vertexCover_add_two_le_fvsLower {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (C : Finset α) (hI : ∀ u ∉ C, ∀ v ∉ C, ¬ G.Adj u v) (hC : C.card ≤ t) :
    graphThreshold G + 2 ≤ graphThreshold (FvsLower.G t) := by
  have hV : graphThreshold G ≤ t := graphThreshold_le_of_vertexCover_le ht C hI hC
  have hF : t + 2 ≤ graphThreshold (FvsLower.G t) := FvsLower.graphThreshold_ge ht
  omega

/-- **Theorem 54g (gap-`4` separation `V(t) + 4 ≤ F(t)` for every `t ≥ 5`).**
For every `t ≥ 5` and every finite simple graph `G` with a vertex cover `C` of size `|C| ≤ t`,
`graphThreshold G + 4 ≤ graphThreshold (FvsLower.G t)`. -/
theorem graphThreshold_vertexCover_add_four_le_fvsLower {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {t : ℕ} (ht : 5 ≤ t)
    (C : Finset α) (hI : ∀ u ∉ C, ∀ v ∉ C, ¬ G.Adj u v) (hC : C.card ≤ t) :
    graphThreshold G + 4 ≤ graphThreshold (FvsLower.G t) := by
  have hV : graphThreshold G ≤ t - 2 := by
    by_cases h5 : 5 ≤ C.card
    · exact le_trans (graphThreshold_le_vertexCover_sub_two C hI h5) (by omega)
    · have hle5 : C.card ≤ 5 := by omega
      exact le_trans (graphThreshold_le_three_of_vertexCover_le_five C hI hle5) (by omega)
  have hF : t + 2 ≤ graphThreshold (FvsLower.G t) := FvsLower.graphThreshold_ge (by omega)
  omega

end FeedbackVertexLower

end Roommates
