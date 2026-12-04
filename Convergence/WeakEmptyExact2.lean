import Convergence.WeakEmptyExact

/-!
# Active-Matching Characterization and Alternating-Chain Obstruction for `WeakEmptyConvBound`

This module studies `VecWeakEmptyConvBound G k` (and `WeakEmptyConvBound G k`), narrowing the gap
between `VecCutCoverEmptyOddCycle` (Theorem 11, whose negation is unconditionally necessary under
`∀ x, 1 ≤ k x`) and `VecCutCoverHeavyM` (Theorem 15, whose negation is sufficient under
`∀ v, G.degree v < 3 * k v`). It proves one-way sufficient obstructions (`→ ¬ VecWeakEmptyConvBound`),
not an exact characterization on general `deg < 3k` graphs (non-exactness at `n = 30, Δ = 5` is
witnessed computationally outside Lean).

Continuing the theorem numbering from `Convergence.WeakEmptyExact` / `Convergence.WeakEmptyHardnessK`:

1. **Lemma (`vecKReachable_empty_iff_all_active`, `vecWeakConvergesFromEmpty_iff_exists_active_stable`)**:
   For every finite simple graph `G`, vector `k : α → ℕ`, strict profile `p : GraphProfile G`, and
   matching `μ : Matching α`, `VecKReachable G p.rank k (emptyMatching α) μ` holds if and only if
   every matched edge `{x, μ x}` of `μ` is active (`IsActiveEdge G p.rank k s(x, μ x)`).
   (Generalizes `WeakChar.kReachable_from_empty_of_all_active` to vector `k` and packages the
   forward invariant already used inside `WeakChar`.)
2. **Theorem 21a (`VecCutCoverEmptyChain` — General-`k` Alternating-Chain Cut-Cover Obstruction)**:
   With NO degree upper bound, `VecCutCoverEmptyChain G k → ¬ VecWeakEmptyConvBound G k`
   (for every `k : α → ℕ` with `∀ x, 1 ≤ k x`), with Lean-proved implications
   `VecCutCoverEmptyOddCycle → VecCutCoverEmptyChain` (under `∀ v, G.degree v < 3 * k v`) and
   `VecCutCoverEmptyChain → VecCutCoverHeavyM` (unconditionally). Strictness of both inclusions
   (`K_5` and `K_6` / 11 `n = 8` graphs at `k = 2`) and non-exactness for large `n` are verified
   computationally outside Lean; decision complexity of `VecCutCoverEmptyChain` is not formalized here.
-/

namespace Roommates.Convergence.WeakEmptyExact2

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteWeak
open Roommates.Convergence.WeakThresholds
open Roommates.Convergence.WeakGeneral
open Roommates.Convergence.WeakChar
open Roommates.Convergence.WeakExact
open Roommates.Convergence.WeakEmptyExact
open Roommates.Convergence.SingleInstance

section ActiveEmptyChar

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unmatching a single matched pair `{u, μ.val u}` yields a valid `Matching α`. -/
private def unmatchPair (μ : Matching α) (u : α) : Matching α :=
  let v := μ.val u
  let f : α → α := fun x => if x = u ∨ x = v then x else μ.val x
  have hinv : Function.Involutive f := by
    intro x
    dsimp only [f]
    by_cases hx : x = u ∨ x = v
    · simp [hx]
    · push_neg at hx
      have hmx : ¬ (μ.val x = u ∨ μ.val x = v) := by
        rintro (h1 | h2)
        · have : x = v := by rw [← μ.2 x, h1]
          exact hx.2 this
        · have : x = u := by
            have := congrArg μ.val h2
            rw [μ.2 x, μ.2 u] at this
            exact this
          exact hx.1 this
      simp [hx, hmx, μ.2 x]
  ⟨hinv.toPerm _, hinv⟩

/-- Every matching `μ` whose matched edges are all active is `VecKReachable` from `emptyMatching α`,
and conversely every matching `VecKReachable` from `emptyMatching α` has all matched edges active. -/
theorem vecKReachable_empty_iff_all_active
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ} {μ : Matching α} :
    VecKReachable G p.rank k (emptyMatching α) μ ↔
      ∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x) := by
  classical
  constructor
  · intro hreach
    induction hreach with
    | refl =>
      intro x hx
      exact absurd rfl hx
    | @tail μ₁ μ₂ _ hstep ih =>
      rcases hstep with ⟨hacc, i, j, hb, rfl⟩
      have hact_ij : IsActiveEdge G p.rank k s(i, j) :=
        isActiveEdge_of_vecKBlockingPair p hacc hb
      intro x hx
      by_cases hxi : x = i
      · subst hxi
        rw [blockingMove_apply_left]
        exact hact_ij
      by_cases hxj : x = j
      · subst hxj
        rw [blockingMove_apply_right]
        rwa [Sym2.eq_swap]
      by_cases hmi : x = μ₁.val i
      · rw [hmi] at hx
        have hfx : (blockingMove μ₁ (G.ne_of_adj hb.1) hb.2.1).val (μ₁.val i) = μ₁.val i := by
          change blockingMoveFun μ₁ i j (μ₁.val i) = μ₁.val i
          simp [blockingMoveFun, hmi ▸ hxi, hmi ▸ hxj]
        exact absurd hfx hx
      by_cases hmj : x = μ₁.val j
      · rw [hmj] at hx
        have hfx : (blockingMove μ₁ (G.ne_of_adj hb.1) hb.2.1).val (μ₁.val j) = μ₁.val j := by
          change blockingMoveFun μ₁ i j (μ₁.val j) = μ₁.val j
          simp [blockingMoveFun, hmj ▸ hxi, hmj ▸ hxj]
        exact absurd hfx hx
      rw [blockingMove_apply_other μ₁ (G.ne_of_adj hb.1) hb.2.1 hxi hxj hmi hmj] at hx ⊢
      exact ih x hx
  · suffices hmain : ∀ (m : ℕ) (μ : Matching α),
        (Finset.univ.filter fun x => μ.val x ≠ x).card = m →
        (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)) →
        VecKReachable G p.rank k (emptyMatching α) μ from
      fun hall => hmain _ μ rfl hall
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro μ hm hall
      by_cases hempty : (Finset.univ.filter fun x => μ.val x ≠ x) = ∅
      · have hμeq : μ = emptyMatching α := by
          ext x
          change μ.val x = x
          by_contra hne
          have hmem : x ∈ Finset.univ.filter (fun z => μ.val z ≠ z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty x hmem
        rw [hμeq]
        exact Relation.ReflTransGen.refl
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hune : μ.val u ≠ u := (Finset.mem_filter.mp hu).2
        let v := μ.val u
        have hact_uv : IsActiveEdge G p.rank k s(u, v) := hall u hune
        obtain ⟨hadj, hru, hrv⟩ := isActiveEdge_symm hact_uv
        let μ₀ := unmatchPair μ u
        have hμ₀_u : μ₀.val u = u := by
          change (if u = u ∨ u = v then u else μ.val u) = u
          simp
        have hμ₀_v : μ₀.val v = v := by
          change (if v = u ∨ v = v then v else μ.val v) = v
          simp
        have hμ₀_other : ∀ x, x ≠ u → x ≠ v → μ₀.val x = μ.val x := by
          intro x hxu hxv
          change (if x = u ∨ x = v then x else μ.val x) = μ.val x
          simp [hxu, hxv]
        have hall₀ : ∀ x : α, μ₀.val x ≠ x → IsActiveEdge G p.rank k s(x, μ₀.val x) := by
          intro x hx
          have hxu : x ≠ u := fun h => hx (h ▸ hμ₀_u)
          have hxv : x ≠ v := fun h => hx (h ▸ hμ₀_v)
          rw [hμ₀_other x hxu hxv] at hx ⊢
          exact hall x hx
        have hcard_lt : (Finset.univ.filter fun x => μ₀.val x ≠ x).card < m := by
          rw [← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hxu : x ≠ u := fun h => hx (h ▸ hμ₀_u)
            have hxv : x ≠ v := fun h => hx (h ▸ hμ₀_v)
            rwa [hμ₀_other x hxu hxv] at hx
          · rw [← heq] at hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu hμ₀_u
        have hreach₀ : VecKReachable G p.rank k (emptyMatching α) μ₀ :=
          ih _ hcard_lt μ₀ rfl hall₀
        have hacc₀ : IsAcceptable G μ₀ := by
          intro x
          by_cases hfix : μ₀.val x = x
          · exact Or.inl hfix
          · right
            exact (isActiveEdge_symm (hall₀ x hfix)).1
        have hneq₀ : μ₀.val u ≠ v := by
          rw [hμ₀_u]
          exact hune.symm
        have hbp : IsVecKBlockingPair G p.rank k μ₀ u v := by
          refine ⟨hadj, hneq₀, ?_, ?_⟩
          · rw [hμ₀_u, p.rank_self]; exact hru
          · rw [hμ₀_v, p.rank_self]; exact hrv
        have hbm_eq : blockingMove μ₀ (G.ne_of_adj hadj) hneq₀ = μ := by
          ext x
          by_cases hxu : x = u
          · subst hxu
            rw [blockingMove_apply_left]
          by_cases hxv : x = v
          · subst hxv
            rw [blockingMove_apply_right]
            exact (μ.2 u).symm
          have h1 : x ≠ μ₀.val u := by rwa [hμ₀_u]
          have h2 : x ≠ μ₀.val v := by rwa [hμ₀_v]
          rw [blockingMove_apply_other μ₀ (G.ne_of_adj hadj) hneq₀ hxu hxv h1 h2]
          exact hμ₀_other x hxu hxv
        have hstep : VecKBlockingStep G p.rank k μ₀ μ :=
          ⟨hacc₀, u, v, hbp, hbm_eq.symm⟩
        exact Relation.ReflTransGen.tail hreach₀ hstep

/-- **Active-Matching Characterization of `VecWeakConvergesFromEmpty`** (packaging the vector-`k`
generalization of `WeakChar.kReachable_from_empty_of_all_active` with the forward active-edge
invariant): a strict profile `p` weakly converges from `emptyMatching α` if and only if there
exists an all-active `k`-stable matching. -/
theorem vecWeakConvergesFromEmpty_iff_exists_active_stable
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ} :
    VecWeakConvergesFromEmpty G p.rank k ↔
      ∃ μ : Matching α,
        (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)) ∧
        IsVecKStable G p.rank k μ := by
  constructor
  · rintro ⟨μ, hreach, hstab⟩
    exact ⟨μ, (vecKReachable_empty_iff_all_active p).mp hreach, hstab⟩
  · rintro ⟨μ, hall, hstab⟩
    exact ⟨μ, (vecKReachable_empty_iff_all_active p).mpr hall, hstab⟩

/-- Scalar specialization of `vecWeakConvergesFromEmpty_iff_exists_active_stable`. -/
theorem weakConvergesFromEmpty_iff_exists_active_stable
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} :
    WeakConvergesFromEmpty G p.rank k ↔
      ∃ μ : Matching α,
        (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank (fun _ => k) s(x, μ.val x)) ∧
        IsKStable G p.rank k μ :=
  vecWeakConvergesFromEmpty_iff_exists_active_stable p

end ActiveEmptyChar

section BijectionHelpers

variable {α : Type*} [DecidableEq α]

/-- Place a disjoint tail subset `B ⊆ N` at indices `≥ N.card - B.card`. -/
private theorem exists_equiv_tail' (N B : Finset α) (hBN : B ⊆ N) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card,
      ∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val := by
  classical
  let A := N \ B
  have hdisj : Disjoint A B := Finset.sdiff_disjoint
  have hunion : A ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard : A.card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let eA : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ A} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      | Sum.inr u => ⟨u.val, hBN u.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u => simp [(Finset.mem_sdiff.mp u.property).2]
      | inr u => simp [u.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard)
  refine ⟨e, fun y hy hyB => ?_⟩
  have hval : (e ⟨y, hy⟩).val = A.card + (eB ⟨y, hyB⟩).val := by
    simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
  omega

/-- Place `a ∈ N \ B` at index `0` and every element of `B ⊆ N` at index `≥ N.card - B.card`. -/
private theorem exists_equiv_top_and_tail (N B : Finset α) (hBN : B ⊆ N)
    {a : α} (ha : a ∈ N) (haB : a ∉ B) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card,
      (e ⟨a, ha⟩).val = 0 ∧
      ∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val := by
  classical
  let A := N \ B
  have hdisj : Disjoint A B := Finset.sdiff_disjoint
  have hunion : A ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard : A.card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨ha, haB⟩
  have h0A : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
  let eA0 : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let i0 : Fin A.card := ⟨0, h0A⟩
  let eA : {y // y ∈ A} ≃ Fin A.card := eA0.trans (Equiv.swap (eA0 ⟨a, haA⟩) i0)
  have heA_a : eA ⟨a, haA⟩ = i0 := by simp [eA]
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ A} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      | Sum.inr u => ⟨u.val, hBN u.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u => simp [(Finset.mem_sdiff.mp u.property).2]
      | inr u => simp [u.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard)
  refine ⟨e, ?_, fun y hy hyB => ?_⟩
  · simp [e, eSplit, haB, finSumFinEquiv_apply_left, heA_a, i0]
  · have hval : (e ⟨y, hy⟩).val = A.card + (eB ⟨y, hyB⟩).val := by
      simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
    omega

/-- Place `a ∈ N` at index `0`, a disjoint filler set `F ⊆ N` at indices `1 .. F.card`,
and a disjoint tail set `B ⊆ N` at indices `≥ N.card - B.card`. -/
private theorem exists_equiv_top_fillers_and_tail (N F B : Finset α)
    (hFN : F ⊆ N) (hBN : B ⊆ N)
    {a : α} (ha : a ∈ N) (haF : a ∉ F) (haB : a ∉ B) (hFB : Disjoint F B) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card,
      (e ⟨a, ha⟩).val = 0 ∧
      (∀ y (hy : y ∈ N), (e ⟨y, hy⟩).val ≤ F.card → y = a ∨ y ∈ F) ∧
      (∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val) := by
  classical
  let P : Finset α := insert a F
  have hPN : P ⊆ N := Finset.insert_subset ha hFN
  have hPB : Disjoint P B := Finset.disjoint_insert_left.mpr ⟨haB, hFB⟩
  have hPcard : P.card = F.card + 1 := by
    rw [Finset.card_insert_of_notMem haF]
  let M := (N \ B) \ P
  have hsub_PB : P ⊆ N \ B := Finset.subset_sdiff.mpr ⟨hPN, hPB⟩
  have hdisj_PM : Disjoint P M := Finset.disjoint_sdiff
  have hunion_PM : P ∪ M = N \ B := Finset.union_sdiff_of_subset hsub_PB
  have hdisj_AB : Disjoint (N \ B) B := Finset.sdiff_disjoint
  have hunion_AB : (N \ B) ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard_AB : (N \ B).card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_AB]
  have hcard_PM : P.card + M.card = (N \ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj_PM, hunion_PM]
  -- Bijection on `P` placing `a` at `0`
  have haP : a ∈ P := Finset.mem_insert_self a F
  have h0P : 0 < P.card := Finset.card_pos.mpr ⟨a, haP⟩
  let eP0 : {y // y ∈ P} ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let i0 : Fin P.card := ⟨0, h0P⟩
  let eP : {y // y ∈ P} ≃ Fin P.card := eP0.trans (Equiv.swap (eP0 ⟨a, haP⟩) i0)
  have heP_a : eP ⟨a, haP⟩ = i0 := by simp [eP]
  let eM : {y // y ∈ M} ≃ Fin M.card := Fintype.equivFinOfCardEq (Fintype.card_coe M)
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  -- Bijection on `N \ B` placing `P` before `M`
  let eSplitA : {y // y ∈ N \ B} ≃ {y // y ∈ P} ⊕ {y // y ∈ M} := {
    toFun := fun x =>
      if h : x.val ∈ P then Sum.inl ⟨x.val, h⟩
      else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, hsub_PB u.property⟩
      | Sum.inr u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ P <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u => simp [u.property]
      | inr u => simp [(Finset.mem_sdiff.mp u.property).2]
  }
  let eA : {y // y ∈ N \ B} ≃ Fin (N \ B).card :=
    ((eSplitA.trans (eP.sumCongr eM)).trans finSumFinEquiv).trans (finCongr hcard_PM)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ N \ B} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      | Sum.inr u => ⟨u.val, hBN u.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u => simp [(Finset.mem_sdiff.mp u.property).2]
      | inr u => simp [u.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard_AB)
  refine ⟨e, ?_, fun y hy hle => ?_, fun y hy hyB => ?_⟩
  · simp [e, eSplit, eA, eSplitA, haB, haP, finSumFinEquiv_apply_left, heP_a, i0]
  · by_cases hyB : y ∈ B
    · have hval : (e ⟨y, hy⟩).val = (N \ B).card + (eB ⟨y, hyB⟩).val := by
        simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
      omega
    · by_cases hyP : y ∈ P
      · exact Finset.mem_insert.mp hyP
      · have hval : (e ⟨y, hy⟩).val = P.card + (eM ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, hyB⟩, hyP⟩⟩).val := by
          simp [e, eSplit, eA, eSplitA, hyB, hyP, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        omega
  · have hval : (e ⟨y, hy⟩).val = (N \ B).card + (eB ⟨y, hyB⟩).val := by
      simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
    omega

/-- Place distinct `a, b ∈ N \ B` at indices `0` and `k`, and `B ⊆ N` at indices `≥ N.card - B.card`
(when `1 ≤ k` and `k < N.card - B.card`). -/
private theorem exists_equiv_two_and_tail' (N B : Finset α) (hBN : B ⊆ N)
    {a b : α} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) (haB : a ∉ B) (hbB : b ∉ B)
    {k : ℕ} (hk : 1 ≤ k) (hkA : k < N.card - B.card) :
    ∃ e : {y // y ∈ N} ≃ Fin N.card,
      (e ⟨a, ha⟩).val = 0 ∧ (e ⟨b, hb⟩).val = k ∧
      ∀ y (hy : y ∈ N), y ∈ B → N.card - B.card ≤ (e ⟨y, hy⟩).val := by
  classical
  let A := N \ B
  have hdisj : Disjoint A B := Finset.sdiff_disjoint
  have hunion : A ∪ B = N := Finset.sdiff_union_of_subset hBN
  have hcard : A.card + B.card = N.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have haA : a ∈ A := Finset.mem_sdiff.mpr ⟨ha, haB⟩
  have hbA : b ∈ A := Finset.mem_sdiff.mpr ⟨hb, hbB⟩
  let eA0 : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  have h0A : 0 < A.card := by omega
  have hkA' : k < A.card := by omega
  let i0 : Fin A.card := ⟨0, h0A⟩
  let ik : Fin A.card := ⟨k, hkA'⟩
  have hi0k : i0 ≠ ik := fun h => by have := congrArg Fin.val h; simp [i0, ik] at this; omega
  let p1 : Equiv.Perm (Fin A.card) := Equiv.swap (eA0 ⟨a, haA⟩) i0
  let x1 : Fin A.card := p1 (eA0 ⟨b, hbA⟩)
  have hx1_ne_i0 : x1 ≠ i0 := by
    intro h
    have h1 : p1 (eA0 ⟨b, hbA⟩) = p1 (eA0 ⟨a, haA⟩) := by
      change x1 = p1 (eA0 ⟨a, haA⟩); rw [h]; simp [p1]
    have h2 := eA0.injective (p1.injective h1)
    exact hab (congrArg Subtype.val h2).symm
  let p2 : Equiv.Perm (Fin A.card) := Equiv.swap x1 ik
  let eA : {y // y ∈ A} ≃ Fin A.card := (eA0.trans p1).trans p2
  have heA_a : eA ⟨a, haA⟩ = i0 := by
    change p2 (p1 (eA0 ⟨a, haA⟩)) = i0
    have h1 : p1 (eA0 ⟨a, haA⟩) = i0 := by simp [p1]
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hx1_ne_i0.symm hi0k
  have heA_b : eA ⟨b, hbA⟩ = ik := by
    change p2 x1 = ik; simp [p2]
  let eB : {y // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eSplit : {y // y ∈ N} ≃ {y // y ∈ A} ⊕ {y // y ∈ B} := {
    toFun := fun x =>
      if h : x.val ∈ B then Sum.inr ⟨x.val, h⟩
      else Sum.inl ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, h⟩⟩
    invFun := fun s => match s with
      | Sum.inl u => ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      | Sum.inr u => ⟨u.val, hBN u.property⟩
    left_inv := fun ⟨x, hx⟩ => by by_cases h : x ∈ B <;> simp [h]
    right_inv := fun s => by
      cases s with
      | inl u => simp [(Finset.mem_sdiff.mp u.property).2]
      | inr u => simp [u.property]
  }
  let e : {y // y ∈ N} ≃ Fin N.card :=
    ((eSplit.trans (eA.sumCongr eB)).trans finSumFinEquiv).trans (finCongr hcard)
  refine ⟨e, ?_, ?_, fun y hy hyB => ?_⟩
  · simp [e, eSplit, haB, finSumFinEquiv_apply_left, heA_a, i0]
  · simp [e, eSplit, hbB, finSumFinEquiv_apply_left, heA_b, ik]
  · have hval : (e ⟨y, hy⟩).val = A.card + (eB ⟨y, hyB⟩).val := by
      simp [e, eSplit, hyB, finSumFinEquiv_apply_right]
    omega

end BijectionHelpers

section EmptyChainObstruction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Alternating-Chain Cut-Cover Obstruction (vector form)**:
`G` has an induced odd cycle `C = range v ⊆ H_k(G)` (`3 ≤ m`, `Odd m`), an acceptable
heavy-touched matching `M` disjoint from `C` with alive endpoints, and a directed `kill` relation
satisfying:
- (K1) kill capacity `≤ k u - 1` at every alive vertex `u`;
- (K2) no internal kills on `C` or `M`;
- (K3) every edge of `E(C, R_alive)` is killed from at least one side;
- (K4) every edge from `V_L(M)` to `V_alive \ V_H(M)` is killed from at least one side;
- (K5) every heavy matching vertex `h ∈ V_H(M)` has at least `k h - 1` unkilled safe rank-`2..k`
  fillers (`deg w < k w`, or `kill w h`, or `h`'s partner is light and `w ∉ C ∪ V_L(M)`). -/
def VecCutCoverEmptyChain (G : SimpleGraph α) [DecidableRel G.Adj] (k : α → ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 3 ≤ m) (_ : Odd m) (v : Fin m → α),
    Function.Injective v ∧
    (∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) ∧
    (∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
    (∀ i : Fin m, 2 * k (v i) ≤ G.degree (v i)) ∧
    ∃ (M : Matching α) (kill : α → α → Prop),
      IsAcceptable G M ∧
      (∀ i : Fin m, M.val (v i) = v i) ∧
      (∀ a : α, M.val a ≠ a → k a ≤ G.degree a) ∧
      (∀ a : α, M.val a ≠ a → 2 * k a ≤ G.degree a ∨ 2 * k (M.val a) ≤ G.degree (M.val a)) ∧
      (∀ u : α, k u ≤ G.degree u →
        (open Classical in
          ((G.neighborFinset u).filter fun w => kill u w).card) ≤ k u - 1) ∧
      (∀ i j : Fin m, ¬ kill (v i) (v j)) ∧
      (∀ a : α, M.val a ≠ a → ¬ kill a (M.val a)) ∧
      (∀ (i : Fin m) (w : α), G.Adj (v i) w →
        (∀ j : Fin m, v j ≠ w) → M.val w = w → k w ≤ G.degree w →
        kill (v i) w ∨ kill w (v i)) ∧
      (∀ b w : α, G.Adj b w →
        M.val b ≠ b → G.degree b < 2 * k b →
        k w ≤ G.degree w → ¬ (M.val w ≠ w ∧ 2 * k w ≤ G.degree w) →
        kill b w ∨ kill w b) ∧
      (∀ h : α, M.val h ≠ h → 2 * k h ≤ G.degree h →
        k h - 1 ≤ (open Classical in
          ((G.neighborFinset h).filter fun w =>
            w ≠ M.val h ∧ ¬ kill h w ∧
            (G.degree w < k w ∨ kill w h ∨
              (G.degree (M.val h) < 2 * k (M.val h) ∧
                (∀ j : Fin m, v j ≠ w) ∧
                ¬ (M.val w ≠ w ∧ G.degree w < 2 * k w)))).card))

/-- Scalar specialization (`k : ℕ`) of `VecCutCoverEmptyChain`. -/
def CutCoverEmptyChain (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  VecCutCoverEmptyChain G (fun _ => k)

/-- Hierarchy (lower inclusion): under `∀ v, G.degree v < 3 * k v`,
`VecCutCoverEmptyOddCycle G k` implies `VecCutCoverEmptyChain G k` (with `M = emptyMatching α`). -/
theorem vecCutCoverEmptyChain_of_vecCutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k v)
    (h : VecCutCoverEmptyOddCycle G k) : VecCutCoverEmptyChain G k := by
  classical
  rcases h with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, cutToC, hcapC, hcapR⟩
  let kill : α → α → Prop := fun u w =>
    ((∃ i : Fin m, v i = u) ∧ (∀ j : Fin m, v j ≠ w) ∧ k w ≤ G.degree w ∧ cutToC u w) ∨
    ((∀ j : Fin m, v j ≠ u) ∧ k u ≤ G.degree u ∧ (∃ j : Fin m, v j = w) ∧ ¬ cutToC w u)
  refine ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, emptyMatching α, kill,
    fun _ => Or.inl rfl, fun _ => rfl, fun _ hne => absurd rfl hne,
    fun _ hne => absurd rfl hne, ?_, ?_, fun _ hne => absurd rfl hne, ?_,
    fun _ _ _ hne => absurd rfl hne, fun _ hne => absurd rfl hne⟩
  · intro u hku
    by_cases hC : ∃ i : Fin m, v i = u
    · obtain ⟨i, rfl⟩ := hC
      have hsub : (G.neighborFinset (v i)).filter (fun w => kill (v i) w) ⊆
          (G.neighborFinset (v i)).filter (fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ k w ≤ G.degree w ∧ cutToC (v i) w) := by
        intro w hw
        simp only [Finset.mem_filter, kill] at hw ⊢
        rcases hw.2 with ⟨_, hnotw, hkw, hcut⟩ | ⟨hnotu, _⟩
        · exact ⟨hw.1, hnotw, hkw, hcut⟩
        · exact absurd rfl (hnotu i)
      have h1 : ((G.neighborFinset (v i)).filter fun w => kill (v i) w).card ≤
          ((G.neighborFinset (v i)).filter fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card :=
        Finset.card_le_card hsub
      have h2 := hcapC i
      have h3 := hdeg (v i)
      have h4 := hv_heavy i
      have h2' : ((G.neighborFinset (v i)).filter fun w =>
            (∀ j : Fin m, v j ≠ w) ∧ k w ≤ G.degree w ∧ cutToC (v i) w).card ≤
          max (k (v i) - 1) (G.degree (v i) - 2 * k (v i)) := by
        convert h2
      have hres : ((G.neighborFinset (v i)).filter fun w => kill (v i) w).card ≤ k (v i) - 1 := by
        omega
      convert hres
    · push_neg at hC
      have hsub : (G.neighborFinset u).filter (fun w => kill u w) ⊆
          (G.neighborFinset u).filter (fun w => (∃ j : Fin m, v j = w) ∧ ¬ cutToC w u) := by
        intro w hw
        simp only [Finset.mem_filter, kill] at hw ⊢
        rcases hw.2 with ⟨⟨i, hi⟩, _⟩ | ⟨_, _, hwC, hncut⟩
        · exact absurd hi (hC i)
        · exact ⟨hw.1, hwC, hncut⟩
      have hres : ((G.neighborFinset u).filter fun w => kill u w).card ≤ k u - 1 :=
        (Finset.card_le_card hsub).trans (by convert hcapR u hC hku)
      convert hres
  · intro i j hk
    rcases hk with ⟨_, hnot, _⟩ | ⟨hnot, _⟩
    · exact hnot j rfl
    · exact hnot i rfl
  · intro i w _ hnotw _ hkw
    by_cases hcut : cutToC (v i) w
    · exact Or.inl (Or.inl ⟨⟨i, rfl⟩, hnotw, hkw, hcut⟩)
    · exact Or.inr (Or.inr ⟨hnotw, hkw, ⟨i, rfl⟩, hcut⟩)

/-- Hierarchy (upper inclusion, unconditional): `VecCutCoverEmptyChain G k` implies
`VecCutCoverHeavyM G k`. -/
theorem vecCutCoverHeavyM_of_vecCutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (h : VecCutCoverEmptyChain G k) : VecCutCoverHeavyM G k := by
  classical
  rcases h with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, kill,
    hM_acc, hM_disj, _, hM_heavy, hK1, _, _, hK3, _, _⟩
  refine ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, fun u w => kill u w,
    hM_acc, hM_disj, hM_heavy, ?_, ?_⟩
  · intro i
    have hsub : (G.neighborFinset (v i)).filter (fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k w ≤ G.degree w ∧ kill (v i) w) ⊆
        (G.neighborFinset (v i)).filter (fun w => kill (v i) w) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.2.2.2⟩
    have hku : k (v i) ≤ G.degree (v i) := by have := hv_heavy i; omega
    have h1 := (Finset.card_le_card hsub).trans (hK1 (v i) hku)
    exact le_trans h1 (le_max_left _ _)
  · intro w hnotw hMw hkw
    have hsub : (G.neighborFinset w).filter (fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ kill u w) ⊆
        (G.neighborFinset w).filter (fun u => kill w u) := by
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      obtain ⟨j, rfl⟩ := hu.2.1
      have hadj : G.Adj (v j) w := ((SimpleGraph.mem_neighborFinset G _ _).mp hu.1).symm
      exact ⟨hu.1, (hK3 j w hadj hnotw hMw hkw).resolve_left hu.2.2⟩
    exact (Finset.card_le_card hsub).trans (hK1 w hkw)

/-- Any finite set `S` closed under a fixed-point-free involution `f` has even cardinality. -/
private theorem even_card_of_closed_fpf_involution {β : Type*} [DecidableEq β]
    (S : Finset β) (f : β → β)
    (hf_inv : ∀ x ∈ S, f (f x) = x) (hf_ne : ∀ x ∈ S, f x ≠ x) (hf_cl : ∀ x ∈ S, f x ∈ S) :
    Even S.card := by
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · subst hcard; exact ⟨0, by simp⟩
    · let S' := (S.erase a).erase (f a)
      have hfa : f a ∈ S := hf_cl a ha
      have hne : f a ≠ a := hf_ne a ha
      have hfa_er : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa_er
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        omega
      have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hcl' : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := hsub hx
        refine Finset.mem_erase.mpr ⟨fun heq => hx2 ?_,
          Finset.mem_erase.mpr ⟨fun heq => hx1 ?_, hf_cl x hxS⟩⟩
        · calc x = f (f x) := (hf_inv x hxS).symm
            _ = f (f a) := by rw [heq]
            _ = a := hf_inv a ha
        · calc x = f (f x) := (hf_inv x hxS).symm
            _ = f a := by rw [heq]
      obtain ⟨r, hr⟩ := ih S'.card (by omega) S' (fun x hx => hf_inv x (hsub hx))
        (fun x hx => hf_ne x (hsub hx)) hcl' rfl
      exact ⟨r + 1, by omega⟩

omit [DecidableEq α] in
/-- Reusable alternating-path contradiction: given two matchings `M, μ` on a finite type `α` and a
seed `(y₀, h₀)` with `M.val y₀ = y₀`, `μ.val y₀ = h₀`, and `M.val h₀ ≠ y₀`, if every step `(y, h)`
with `P y h`, `μ.val y = h`, and `M.val h ≠ y` yields `M.val (M.val h) ≠ M.val h`,
`M.val (μ.val (M.val h)) ≠ M.val h`, and `P (M.val h) (μ.val (M.val h))`, then `False`. -/
private theorem alternating_chain_contradiction {M μ : Matching α}
    (P : α → α → Prop)
    (y₀ h₀ : α) (hy₀M : M.val y₀ = y₀) (hμ₀ : μ.val y₀ = h₀) (hM₀ : M.val h₀ ≠ y₀)
    (hP₀ : P y₀ h₀)
    (hstep : ∀ y h : α, P y h → μ.val y = h → M.val h ≠ y →
      M.val (M.val h) ≠ M.val h ∧ M.val (μ.val (M.val h)) ≠ M.val h ∧
      P (M.val h) (μ.val (M.val h))) :
    False := by
  classical
  let yh : ℕ → α × α := Nat.rec (y₀, h₀) (fun _ p => (M.val p.2, μ.val (M.val p.2)))
  have hinv : ∀ n : ℕ,
      μ.val (yh n).1 = (yh n).2 ∧
      (n = 0 → M.val (yh n).1 = (yh n).1) ∧
      (0 < n → M.val (yh n).1 ≠ (yh n).1) ∧
      M.val (yh n).2 ≠ (yh n).1 ∧
      P (yh n).1 (yh n).2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨hμ₀, fun _ => hy₀M, fun h => absurd h (Nat.lt_irrefl 0), hM₀, hP₀⟩
    | succ n ih =>
      obtain ⟨hμn, _, _, hMn, hPn⟩ := ih
      obtain ⟨h1, h2, h3⟩ := hstep (yh n).1 (yh n).2 hPn hμn hMn
      exact ⟨rfl, fun h => absurd h (Nat.succ_ne_zero n), fun _ => h1, h2, h3⟩
  let h : ℕ → α := fun n => (yh n).2
  have h_inj : Function.Injective h := by
    by_contra hninj
    unfold Function.Injective at hninj
    push_neg at hninj
    have hex : ∃ i : ℕ, ∃ j : ℕ, i < j ∧ h i = h j := by
      obtain ⟨a, b, hab, hne⟩ := hninj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hab⟩
      · exact ⟨b, a, hgt, hab.symm⟩
    set i := Nat.find hex with hi_def
    obtain ⟨j, hij, heq⟩ := Nat.find_spec hex
    have hy_eq : (yh i).1 = (yh j).1 := by
      have hi1 := (hinv i).1
      have hj1 := (hinv j).1
      calc (yh i).1 = μ.val (μ.val (yh i).1) := (μ.2 _).symm
        _ = μ.val (h i) := by rw [hi1]
        _ = μ.val (h j) := by rw [heq]
        _ = μ.val (μ.val (yh j).1) := by rw [hj1]
        _ = (yh j).1 := μ.2 _
    cases hi_eq : i with
    | zero =>
      rw [← hi_def, hi_eq] at hij
      rw [hi_eq] at hy_eq
      have h0 : M.val (yh 0).1 = (yh 0).1 := (hinv 0).2.1 rfl
      have hjne : M.val (yh j).1 ≠ (yh j).1 := (hinv j).2.2.1 hij
      rw [← hy_eq] at hjne
      exact hjne h0
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [← hi_def, hi_eq] at hij
        rw [hi_eq] at hy_eq
        have hpred : h i' = h j' := by
          have hyi : (yh (i' + 1)).1 = M.val (h i') := rfl
          have hyj : (yh (j' + 1)).1 = M.val (h j') := rfl
          rw [hyi, hyj] at hy_eq
          calc h i' = M.val (M.val (h i')) := (M.2 _).symm
            _ = M.val (M.val (h j')) := by rw [hy_eq]
            _ = h j' := M.2 _
        have hlt_find : i' < Nat.find hex := by rw [← hi_def, hi_eq]; exact Nat.lt_succ_self i'
        exact Nat.find_min hex hlt_find ⟨j', by omega, hpred⟩
  haveI : Infinite α := Infinite.of_injective h h_inj
  exact not_finite α

/-- **Theorem 21a (profile form)**: If `VecCutCoverEmptyChain G k` holds (for any `k : α → ℕ` with
`∀ x, 1 ≤ k x`, with NO degree upper bound), then there exists a strict profile `p : GraphProfile G`
failing `VecWeakConvergesFromEmpty G p.rank k`. -/
theorem exists_profile_not_weakConvergesFromEmpty_of_vecCutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    (hcc : VecCutCoverEmptyChain G k) :
    ∃ p : GraphProfile G, ¬ VecWeakConvergesFromEmpty G p.rank k := by
  classical
  rcases hcc with ⟨m, hm, hodd, v, hv_inj, hv_adj, hv_ind, hv_heavy, M, kill,
    hM_acc, hM_disj, hM_alive, hM_heavy, hK1, hK2C, hK2M, hK3, hK4, hK5⟩
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prv : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have h_nxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
    intro i; ext; dsimp [nxt, prv]
    have hi := i.isLt
    have h1 : (i.val + m - 1) % m + 1 ≡ i.val + m [MOD m] := by
      have : (i.val + m - 1) % m ≡ i.val + m - 1 [MOD m] := Nat.mod_modEq _ _
      have := this.add_right 1
      rwa [show i.val + m - 1 + 1 = i.val + m by omega] at this
    calc ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := h1
      _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have h_prv_adj : ∀ i : Fin m, G.Adj (v i) (v (prv i)) := by
    intro i
    have h : G.Adj (v (prv i)) (v (nxt (prv i))) := hv_adj (prv i)
    rw [h_nxt_prv i] at h
    exact h.symm
  have h_nxt_ne_prv : ∀ i : Fin m, nxt i ≠ prv i := by
    intro i heq
    have hv : (i.val + 1) % m = (i.val + m - 1) % m := congrArg Fin.val heq
    have hi := i.isLt
    have h1 : (i.val + 1) % m = if i.val + 1 < m then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [show i.val + 1 = m by omega, Nat.mod_self]
    have h2 : (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 := by
      split_ifs with h0
      · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]
      · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hv; split_ifs at hv <;> omega
  let Kset : α → Finset α := fun x => (G.neighborFinset x).filter (fun w => kill x w)
  let SafeF : α → Finset α := fun h =>
    (G.neighborFinset h).filter fun w =>
      w ≠ M.val h ∧ ¬ kill h w ∧
      (G.degree w < k w ∨ kill w h ∨
        (G.degree (M.val h) < 2 * k (M.val h) ∧
          (∀ j : Fin m, v j ≠ w) ∧
          ¬ (M.val w ≠ w ∧ G.degree w < 2 * k w)))
  -- Construct neighbor bijection at every vertex `x`
  have hexAt : ∀ x : α, ∃ e : {y // y ∈ G.neighborFinset x} ≃ Fin (G.degree x),
      (k x ≤ G.degree x → ∀ w (hw : w ∈ G.neighborFinset x), kill x w →
        G.degree x + 1 - k x ≤ (e ⟨w, hw⟩).val) ∧
      (∀ i : Fin m, v i = x →
        (∀ ha : v (nxt i) ∈ G.neighborFinset x, (e ⟨v (nxt i), ha⟩).val = 0) ∧
        (∀ hb : v (prv i) ∈ G.neighborFinset x, (e ⟨v (prv i), hb⟩).val = k x)) ∧
      (M.val x ≠ x →
        (∀ hm : M.val x ∈ G.neighborFinset x, (e ⟨M.val x, hm⟩).val = 0) ∧
        (2 * k x ≤ G.degree x → ∀ w (hw : w ∈ G.neighborFinset x),
          (e ⟨w, hw⟩).val < k x → w = M.val x ∨ w ∈ SafeF x)) := by
    intro x
    have hcardN : (G.neighborFinset x).card = G.degree x :=
      SimpleGraph.card_neighborFinset_eq_degree G x
    have hKN : Kset x ⊆ G.neighborFinset x := Finset.filter_subset _ _
    by_cases hC : ∃ i : Fin m, v i = x
    · obtain ⟨i, rfl⟩ := hC
      have ha : v (nxt i) ∈ G.neighborFinset (v i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hv_adj i)
      have hb : v (prv i) ∈ G.neighborFinset (v i) :=
        (SimpleGraph.mem_neighborFinset G _ _).mpr (h_prv_adj i)
      have hab : v (nxt i) ≠ v (prv i) := fun h => h_nxt_ne_prv i (hv_inj h)
      have haK : v (nxt i) ∉ Kset (v i) := fun h => hK2C i (nxt i) (Finset.mem_filter.mp h).2
      have hbK : v (prv i) ∉ Kset (v i) := fun h => hK2C i (prv i) (Finset.mem_filter.mp h).2
      have hdeg := hv_heavy i
      have hki := hk (v i)
      have hcap : (Kset (v i)).card ≤ k (v i) - 1 := by convert hK1 (v i) (by omega)
      have hkA : k (v i) < (G.neighborFinset (v i)).card - (Kset (v i)).card := by omega
      obtain ⟨e0, he_a, he_b, he_tail⟩ :=
        exists_equiv_two_and_tail' (G.neighborFinset (v i)) (Kset (v i)) hKN
          ha hb hab haK hbK hki hkA
      let e := e0.trans (finCongr hcardN)
      refine ⟨e, fun _ w hw hkw => ?_, fun j hj => ?_, fun hne => absurd (hM_disj i) hne⟩
      · have h1 := he_tail w hw (Finset.mem_filter.mpr ⟨hw, hkw⟩)
        change G.degree (v i) + 1 - k (v i) ≤ (e0 ⟨w, hw⟩).val
        omega
      · have hji : j = i := hv_inj hj; subst hji
        exact ⟨fun _ => by simpa [e] using he_a, fun _ => by simpa [e] using he_b⟩
    · push_neg at hC
      by_cases hM : M.val x ≠ x
      · have hm_adj : G.Adj x (M.val x) := (hM_acc x).resolve_left hM
        have hm_mem : M.val x ∈ G.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset G _ _).mpr hm_adj
        have hmK : M.val x ∉ Kset x := fun h => hK2M x hM (Finset.mem_filter.mp h).2
        have hkx : k x ≤ G.degree x := hM_alive x hM
        have hcap : (Kset x).card ≤ k x - 1 := by convert hK1 x hkx
        by_cases hH : 2 * k x ≤ G.degree x
        · have hSFcard : k x - 1 ≤ (SafeF x).card := by convert hK5 x hM hH
          obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hSFcard
          have hFN : F ⊆ G.neighborFinset x := hFsub.trans (Finset.filter_subset _ _)
          have hmF : M.val x ∉ F := fun h => (Finset.mem_filter.mp (hFsub h)).2.1 rfl
          have hFK : Disjoint F (Kset x) := Finset.disjoint_left.mpr fun w hwF hwK =>
            (Finset.mem_filter.mp (hFsub hwF)).2.2.1 (Finset.mem_filter.mp hwK).2
          obtain ⟨e0, he_a, he_pre, he_tail⟩ :=
            exists_equiv_top_fillers_and_tail (G.neighborFinset x) F (Kset x)
              hFN hKN hm_mem hmF hmK hFK
          let e := e0.trans (finCongr hcardN)
          refine ⟨e, fun _ w hw hkw => ?_, fun i hi => absurd hi (hC i), fun _ => ⟨?_, fun _ w hw hlt => ?_⟩⟩
          · have h1 := he_tail w hw (Finset.mem_filter.mpr ⟨hw, hkw⟩)
            change G.degree x + 1 - k x ≤ (e0 ⟨w, hw⟩).val
            omega
          · intro _; simpa [e] using he_a
          · have hle : (e0 ⟨w, hw⟩).val ≤ F.card := by
              have hval : (e0 ⟨w, hw⟩).val < k x := by simpa [e] using hlt
              have := hk x; omega
            rcases he_pre w hw hle with rfl | hwF
            · exact Or.inl rfl
            · exact Or.inr (hFsub hwF)
        · obtain ⟨e0, he_a, he_tail⟩ :=
            exists_equiv_top_and_tail (G.neighborFinset x) (Kset x) hKN hm_mem hmK
          let e := e0.trans (finCongr hcardN)
          refine ⟨e, fun _ w hw hkw => ?_, fun i hi => absurd hi (hC i),
            fun _ => ⟨fun _ => by simpa [e] using he_a, fun hge => absurd hge hH⟩⟩
          have h1 := he_tail w hw (Finset.mem_filter.mpr ⟨hw, hkw⟩)
          change G.degree x + 1 - k x ≤ (e0 ⟨w, hw⟩).val
          omega
      · push_neg at hM
        by_cases hkl : k x ≤ G.degree x
        · have hcap : (Kset x).card ≤ k x - 1 := by convert hK1 x hkl
          obtain ⟨e0, he_tail⟩ := exists_equiv_tail' (G.neighborFinset x) (Kset x) hKN
          let e := e0.trans (finCongr hcardN)
          refine ⟨e, fun _ w hw hkw => ?_, fun i hi => absurd hi (hC i), fun hne => absurd hM hne⟩
          have h1 := he_tail w hw (Finset.mem_filter.mpr ⟨hw, hkw⟩)
          change G.degree x + 1 - k x ≤ (e0 ⟨w, hw⟩).val
          omega
        · let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (G.neighborFinset x))).trans
            (finCongr hcardN)
          exact ⟨e, fun hle => absurd hle hkl, fun i hi => absurd hi (hC i), fun hne => absurd hM hne⟩
  let eAt : ∀ x : α, {y // y ∈ G.neighborFinset x} ≃ Fin (G.degree x) :=
    fun x => Classical.choose (hexAt x)
  have heAt : ∀ x : α, _ := fun x => Classical.choose_spec (hexAt x)
  let rk : α → α → ℕ := fun x y =>
    if h : G.Adj x y then (eAt x ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr h⟩).val + 1
    else G.degree x + 1
  let p : GraphProfile G := {
    rank := rk
    rank_pos := fun x y h => by simp [rk, h]
    rank_le := fun x y h => by
      simp only [rk, dif_pos h]
      exact (eAt x ⟨y, (SimpleGraph.mem_neighborFinset G _ _).mpr h⟩).isLt
    rank_inj := fun x y y' hy hy' heq => by
      simp only [rk, dif_pos hy, dif_pos hy'] at heq
      have hfin : eAt x ⟨y, _⟩ = eAt x ⟨y', _⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val ((eAt x).injective hfin)
    rank_self := fun x => by simp [rk, SimpleGraph.irrefl]
  }
  have hkill_dead : ∀ {u w : α}, kill u w → ¬ IsActiveEdge G p.rank k s(u, w) := by
    intro u w hkuw hact
    obtain ⟨hadj, hru, _⟩ := isActiveEdge_symm hact
    have hku : k u ≤ G.degree u := by have := p.rank_pos u w hadj; omega
    have hval : G.degree u + 1 - k u ≤ (eAt u ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val :=
      (heAt u).1 hku w ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj) hkuw
    have hrk : p.rank u w = (eAt u ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val + 1 := by
      change rk u w = _; simp [rk, hadj]
    omega
  have hrk_nxt : ∀ i : Fin m, p.rank (v i) (v (nxt i)) = 1 := by
    intro i
    have hadj : G.Adj (v i) (v (nxt i)) := hv_adj i
    change rk (v i) (v (nxt i)) = 1
    simp only [rk, dif_pos hadj]
    have h0 : (eAt (v i) ⟨v (nxt i), (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = 0 :=
      ((heAt (v i)).2.1 i rfl).1 ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
    omega
  have hrk_prv : ∀ i : Fin m, p.rank (v i) (v (prv i)) = k (v i) + 1 := by
    intro i
    have hadj : G.Adj (v i) (v (prv i)) := h_prv_adj i
    change rk (v i) (v (prv i)) = k (v i) + 1
    simp only [rk, dif_pos hadj]
    have h0 : (eAt (v i) ⟨v (prv i), (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = k (v i) :=
      ((heAt (v i)).2.1 i rfl).2 ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
    omega
  have hrk_M : ∀ x : α, M.val x ≠ x → p.rank x (M.val x) = 1 := by
    intro x hne
    have hadj : G.Adj x (M.val x) := (hM_acc x).resolve_left hne
    change rk x (M.val x) = 1
    simp only [rk, dif_pos hadj]
    have h0 : (eAt x ⟨M.val x, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val = 0 :=
      ((heAt x).2.2 hne).1 ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj)
    omega
  have hrk_VH_le : ∀ {h w : α}, M.val h ≠ h → 2 * k h ≤ G.degree h →
      G.Adj h w → p.rank h w ≤ k h → w = M.val h ∨ w ∈ SafeF h := by
    intro h w hM hH hadj hle
    have hrk : p.rank h w = (eAt h ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val + 1 := by
      change rk h w = _; simp [rk, hadj]
    have hlt : (eAt h ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩).val < k h := by omega
    exact ((heAt h).2.2 hM).2 hH w ((SimpleGraph.mem_neighborFinset G _ _).mpr hadj) hlt
  -- Refute `VecWeakConvergesFromEmpty G p.rank k`
  refine ⟨p, fun hconv => ?_⟩
  obtain ⟨μ, hall, hstab⟩ := (vecWeakConvergesFromEmpty_iff_exists_active_stable p).mp hconv
  have hact_props : ∀ {x y : α}, IsActiveEdge G p.rank k s(x, y) →
      G.Adj x y ∧ k x ≤ G.degree x ∧ k y ≤ G.degree y ∧ ¬ kill x y ∧ ¬ kill y x := by
    intro x y hact
    obtain ⟨hadj, hrx, hry⟩ := isActiveEdge_symm hact
    have hpx := p.rank_pos x y hadj
    have hpy := p.rank_pos y x hadj.symm
    exact ⟨hadj, by omega, by omega, fun h => hkill_dead h hact,
      fun h => hkill_dead h (by rwa [Sym2.eq_swap])⟩
  let P : α → α → Prop := fun y h =>
    ((∃ i : Fin m, v i = y) ∨ (M.val y ≠ y ∧ G.degree y < 2 * k y)) ∧
    M.val h ≠ h ∧ 2 * k h ≤ G.degree h
  have hstep_P : ∀ y h : α, P y h → μ.val y = h → M.val h ≠ y →
      M.val (M.val h) ≠ M.val h ∧ M.val (μ.val (M.val h)) ≠ M.val h ∧
      P (M.val h) (μ.val (M.val h)) := by
    intro y h ⟨hy_in, hMh, hHh⟩ hμy hMhy
    have hμh : μ.val h = y := by rw [← hμy, μ.2 y]
    have hhy_ne : h ≠ y := by
      rintro rfl
      rcases hy_in with ⟨i, rfl⟩ | ⟨_, hlt⟩
      · exact hMh (hM_disj i)
      · omega
    have hact_hy : IsActiveEdge G p.rank k s(h, y) := by
      have hne : μ.val h ≠ h := by rw [hμh]; exact hhy_ne.symm
      simpa [hμh] using hall h hne
    obtain ⟨hadj_hy, _, hky, _, hnkyh⟩ := hact_props hact_hy
    have hy_notSafe : y ∉ SafeF h := by
      intro hmem
      have hspec := (Finset.mem_filter.mp hmem).2.2.2
      rcases hspec with hdead | hkyh | ⟨_, hnotC, hnotVL⟩
      · omega
      · exact hnkyh hkyh
      · rcases hy_in with ⟨i, hi⟩ | hVL
        · exact hnotC i hi
        · exact hnotVL hVL
    have hrk_hy : k h + 1 ≤ p.rank h y := by
      by_contra hlt; push_neg at hlt
      rcases hrk_VH_le hMh hHh hadj_hy (by omega) with rfl | hsf
      · exact hMhy rfl
      · exact hy_notSafe hsf
    let y' := M.val h
    have hMy' : M.val y' = h := M.2 h
    have hMy'_ne : M.val y' ≠ y' := by rw [hMy']; exact hMh.symm
    have hadj_hy' : G.Adj h y' := (hM_acc h).resolve_left hMh
    have hμh_ne_y' : μ.val h ≠ y' := by rw [hμh]; exact hMhy.symm
    have hbp_h : p.rank h y' + k h ≤ p.rank h (μ.val h) := by
      rw [hrk_M h hMh, hμh]; omega
    have hrk_y' : p.rank y' (μ.val y') ≤ k y' := by
      by_contra hgt; push_neg at hgt
      have hbp_y' : p.rank y' h + k y' ≤ p.rank y' (μ.val y') := by
        have h1 : p.rank y' h = 1 := by simpa [hMy'] using hrk_M y' hMy'_ne
        omega
      exact hstab.2 h y' ⟨hadj_hy', hμh_ne_y', hbp_h, hbp_y'⟩
    have hky' : k y' ≤ G.degree y' := hM_alive y' hMy'_ne
    have hμy'_ne : μ.val y' ≠ y' := by
      intro hfix; rw [hfix, p.rank_self] at hrk_y'; omega
    have hμy'_ne_h : μ.val y' ≠ h := by
      intro heq
      have h1 : μ.val h = y' := by rw [← heq, μ.2 y']
      exact hμh_ne_y' h1
    have hact_y' : IsActiveEdge G p.rank k s(y', μ.val y') := hall y' hμy'_ne
    obtain ⟨hadj_y', _, hkh', hnky'h', hnkh'y'⟩ := hact_props hact_y'
    have hy'_light : G.degree y' < 2 * k y' := by
      by_contra hHy'; push_neg at hHy'
      rcases hrk_VH_le hMy'_ne hHy' hadj_y' hrk_y' with heq | hsf
      · rw [hMy'] at heq; exact hμy'_ne_h heq
      · have hspec := (Finset.mem_filter.mp hsf).2.2.2
        rcases hspec with hdead | hkh'y' | ⟨hMlight, _, _⟩
        · omega
        · exact hnkh'y' hkh'y'
        · rw [hMy'] at hMlight; omega
    let h' := μ.val y'
    have hh'_VH : M.val h' ≠ h' ∧ 2 * k h' ≤ G.degree h' := by
      by_contra hnotVH
      rcases hK4 y' h' hadj_y' hMy'_ne hy'_light hkh' hnotVH with h1 | h2
      · exact hnky'h' h1
      · exact hnkh'y' h2
    have hMh'_ne_y' : M.val h' ≠ y' := by
      intro heq
      have h1 : M.val y' = h' := by rw [← heq, M.2 h']
      rw [hMy'] at h1
      exact hμy'_ne_h h1.symm
    exact ⟨hMy'_ne, hMh'_ne_y', Or.inr ⟨hMy'_ne, hy'_light⟩, hh'_VH.1, hh'_VH.2⟩
  -- Parity on the odd cycle `C`: some `v i₀` is NOT matched inside `C`
  have hex_out : ∃ i : Fin m, ∀ j : Fin m, j ≠ i → μ.val (v i) ≠ v j := by
    by_contra hallC
    push_neg at hallC
    let f : Fin m → Fin m := fun i => Classical.choose (hallC i)
    have hf_spec : ∀ i : Fin m, f i ≠ i ∧ μ.val (v i) = v (f i) :=
      fun i => Classical.choose_spec (hallC i)
    have hf_inv : Function.Involutive f := by
      intro i; apply hv_inj
      rw [← (hf_spec (f i)).2, ← (hf_spec i).2, μ.2 (v i)]
    have heven : Even (Finset.univ : Finset (Fin m)).card :=
      even_card_of_closed_fpf_involution Finset.univ f
        (fun i _ => hf_inv i) (fun i _ => (hf_spec i).1) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  obtain ⟨i₀, hi₀⟩ := hex_out
  have hnotC_to_VH : ∀ i : Fin m, (∀ j : Fin m, j ≠ i → μ.val (v i) ≠ v j) →
      μ.val (v i) ≠ v i →
      M.val (μ.val (v i)) ≠ μ.val (v i) ∧ 2 * k (μ.val (v i)) ≤ G.degree (μ.val (v i)) := by
    intro i hi hfix
    let x := μ.val (v i)
    have hnotC : ∀ j : Fin m, v j ≠ x := by
      intro j hj
      by_cases hji : j = i
      · exact hfix (hj.symm.trans (congrArg v hji))
      · exact hi j hji hj.symm
    have hact : IsActiveEdge G p.rank k s(v i, x) := hall (v i) hfix
    obtain ⟨hadj, _, hkx, hnk1, hnk2⟩ := hact_props hact
    have hMx : M.val x ≠ x := by
      intro hMeq
      rcases hK3 i x hadj hnotC hMeq hkx with hk1 | hk2
      · exact hnk1 hk1
      · exact hnk2 hk2
    have hHx : 2 * k x ≤ G.degree x := by
      by_contra hlt; push_neg at hlt
      have hku : k (v i) ≤ G.degree (v i) := by have := hv_heavy i; omega
      have hnotVH : ¬ (M.val (v i) ≠ v i ∧ 2 * k (v i) ≤ G.degree (v i)) :=
        fun h => h.1 (hM_disj i)
      rcases hK4 x (v i) hadj.symm hMx hlt hku hnotVH with hk1 | hk2
      · exact hnk2 hk1
      · exact hnk1 hk2
    exact ⟨hMx, hHx⟩
  -- Obtain a seed `(i_s, h₀)` with `v i_s ∈ C` matched to `h₀ ∈ V_H(M)`
  have hseed : ∃ (i_s : Fin m) (h₀ : α), μ.val (v i_s) = h₀ ∧ M.val h₀ ≠ h₀ ∧ 2 * k h₀ ≤ G.degree h₀ := by
    by_cases hfix : μ.val (v i₀) = v i₀
    · have hadj_uw : G.Adj (v (prv i₀)) (v i₀) := by
        have h : G.Adj (v (prv i₀)) (v (nxt (prv i₀))) := hv_adj (prv i₀)
        rwa [h_nxt_prv i₀] at h
      have hneq_uw : μ.val (v (prv i₀)) ≠ v i₀ := by
        intro heq
        have h1 : μ.val (v i₀) = v (prv i₀) := by rw [← heq, μ.2 (v (prv i₀))]
        exact G.ne_of_adj hadj_uw (h1.symm.trans hfix)
      have hbw : p.rank (v i₀) (v (prv i₀)) + k (v i₀) ≤ p.rank (v i₀) (μ.val (v i₀)) := by
        rw [hfix, p.rank_self, hrk_prv i₀]; have := hv_heavy i₀; omega
      have hru_le : p.rank (v (prv i₀)) (μ.val (v (prv i₀))) ≤ k (v (prv i₀)) := by
        by_contra hgt; push_neg at hgt
        have hr1 : p.rank (v (prv i₀)) (v i₀) = 1 := by
          have h := hrk_nxt (prv i₀); rwa [h_nxt_prv i₀] at h
        exact hstab.2 (v (prv i₀)) (v i₀) ⟨hadj_uw, hneq_uw, by omega, hbw⟩
      have hu_not_single : μ.val (v (prv i₀)) ≠ v (prv i₀) := by
        intro hu_fix; rw [hu_fix, p.rank_self] at hru_le; have := hv_heavy (prv i₀); omega
      have hu_notC : ∀ j : Fin m, j ≠ prv i₀ → μ.val (v (prv i₀)) ≠ v j := by
        intro j hji hμu
        have hadj_uj : G.Adj (v (prv i₀)) (v j) := by
          simpa [hμu] using (hstab.1 (v (prv i₀))).resolve_left hu_not_single
        have hind : j = nxt (prv i₀) ∨ j = prv (prv i₀) := hv_ind (prv i₀) j hadj_uj
        rcases hind with hj_nxt | hj_prv
        · rw [h_nxt_prv i₀] at hj_nxt; exact hneq_uw (hj_nxt ▸ hμu)
        · rw [hμu, hj_prv, hrk_prv (prv i₀)] at hru_le; omega
      obtain ⟨hMh, hHh⟩ := hnotC_to_VH (prv i₀) hu_notC hu_not_single
      exact ⟨prv i₀, μ.val (v (prv i₀)), rfl, hMh, hHh⟩
    · obtain ⟨hMh, hHh⟩ := hnotC_to_VH i₀ hi₀ hfix
      exact ⟨i₀, μ.val (v i₀), rfl, hMh, hHh⟩
  obtain ⟨i_s, h₀, hμ₀, hMh₀, hHh₀⟩ := hseed
  have hM₀ : M.val h₀ ≠ v i_s := by
    intro heq
    have h1 : M.val (v i_s) = h₀ := by rw [← heq, M.2 h₀]
    rw [hM_disj i_s] at h1
    exact hMh₀ (heq.trans h1)
  exact alternating_chain_contradiction P (v i_s) h₀ (hM_disj i_s) hμ₀ hM₀
    ⟨Or.inl ⟨i_s, rfl⟩, hMh₀, hHh₀⟩ hstep_P

/-- **Theorem 21a (vector form)**: `VecCutCoverEmptyChain G k → ¬ VecWeakEmptyConvBound G k`
for every finite simple graph `G` and every `k : α → ℕ` with `∀ x, 1 ≤ k x` (NO degree upper bound). -/
theorem not_vecWeakEmptyConvBound_of_vecCutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    (hcc : VecCutCoverEmptyChain G k) : ¬ VecWeakEmptyConvBound G k := by
  intro hweak
  obtain ⟨p, hno⟩ := exists_profile_not_weakConvergesFromEmpty_of_vecCutCoverEmptyChain hk hcc
  exact hno (hweak p)

/-- **Theorem 21a (scalar form)**: `CutCoverEmptyChain G k → ¬ WeakEmptyConvBound G k`
for every finite simple graph `G` and every `k ≥ 1` (NO degree upper bound). -/
theorem not_weakEmptyConvBound_of_cutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcc : CutCoverEmptyChain G k) : ¬ WeakEmptyConvBound G k := by
  rw [← vecWeakEmptyConvBound_const_iff]
  exact not_vecWeakEmptyConvBound_of_vecCutCoverEmptyChain (fun _ => hk) hcc

end EmptyChainObstruction

end Roommates.Convergence.WeakEmptyExact2
