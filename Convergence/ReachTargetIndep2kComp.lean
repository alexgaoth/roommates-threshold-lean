import Convergence.ReachTargetIndep2kCore

/-!
# Completeness for Bipartite Degree-`2k` Independent-High-Set Target Reachability: `φ.Satisfiable → KReachable μ₀ μ*`

Given a satisfying assignment `α` with clause witnesses `win c : Fin 3`, we build a 4-phase
`k`-blocking sequence from `indepStart φ k` to `indepTarget φ k`:
- Phase 1: lock every false literal `(v, !α v)`, leaving true literals `(v, α v)` single.
- Phase 2: move every false-literal splitter directly from `S0` to `S3`.
- Phase 3: for each variable `v`, propagate the true literal `(v, α v)` down `litOccs φ v (α v)`,
  moving every true-literal splitter to `S3` and unmatching `(clX c (win c), clY c (win c))`.
- Phase 4: rotate every clause `c` in 3 moves into `indepTarget`.
-/

namespace Roommates.Convergence.ReachTargetIndep2k

open Roommates.Complexity

private theorem kReachable_of_pair {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    {a b : IndepV φ k}
    (hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ a b) :
    KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1) :=
  Relation.ReflTransGen.single ⟨hacc, a, b, hb, rfl⟩

private theorem kReachable_isAcceptable {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ₁ μ₂ : Matching (IndepV φ k)}
    (hacc : IsAcceptable (indepGraph φ hk) μ₁)
    (hr : KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ₁ μ₂) :
    IsAcceptable (indepGraph φ hk) μ₂ := by
  induction hr with
  | refl => exact hacc
  | tail _ hstep _ => exact hstep.isAcceptable_right

private theorem rank_self_len {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepProfile φ hk).rank u u = (indepList φ k u).length + 1 := by
  rw [(indepProfile φ hk).rank_self u, indepGraph_degree_eq]

private theorem next3_next3 (j : Fin 3) : next3 (next3 j) = prev3 j := by
  fin_cases j <;> rfl

private theorem prev3_prev3 (j : Fin 3) : prev3 (prev3 j) = next3 j := by
  fin_cases j <;> rfl

/-- Phase 1 local gadget: lock `(v, pol)` from crossed `VarInit`, leaving `(v, !pol)` single. -/
private theorem var_phase1_step {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (v : Fin φ.numVars) (pol : Bool)
    (hF : μ.val (vVar v pol false) = vVar v (!pol) true)
    (hT : μ.val (vVar v pol true) = vVar v (!pol) false) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vVar v pol false) = vVar v pol true ∧
      μ'.val (vVar v (!pol) false) = vVar v (!pol) false ∧
      μ'.val (vVar v (!pol) true) = vVar v (!pol) true ∧
      ∀ x, (∀ p s, x ≠ vVar v p s) → μ'.val x = μ.val x := by
  have hadj : (indepGraph φ hk).Adj (vVar v pol false) (vVar v pol true) := by
    change vVar v pol true ∈ indepList φ k (vVar v pol false)
    simp only [vVar, indepList]; cases firstOcc φ v pol <;> simp
  have hneq : μ.val (vVar v pol false) ≠ vVar v pol true := by
    rw [hF]; intro h
    have h1 : (!pol) = pol := by
      injection h with h; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).2).1
    cases pol <;> simp at h1
  have hrF : (indepProfile φ hk).rank (vVar v pol false) (vVar v pol true) = 1 :=
    rank_var_own φ hk v pol false
  have hrT : (indepProfile φ hk).rank (vVar v pol true) (vVar v pol false) = 1 :=
    rank_var_own φ hk v pol true
  have hgain1 : (indepProfile φ hk).rank (vVar v pol false) (vVar v pol true) + k ≤
      (indepProfile φ hk).rank (vVar v pol false) (μ.val (vVar v pol false)) := by
    rw [hF, hrF, rank_varF_opp φ hk v pol]
    cases firstOcc φ v pol
    · change 1 + k ≤ k + 1; omega
    · change 1 + k ≤ 2 * k; omega
  have hgain2 : (indepProfile φ hk).rank (vVar v pol true) (vVar v pol false) + k ≤
      (indepProfile φ hk).rank (vVar v pol true) (μ.val (vVar v pol true)) := by
    rw [hT, hrT, rank_varT_opp φ hk v pol]; omega
  have hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vVar v pol false) (vVar v pol true) := ⟨hadj, hneq, hgain1, hgain2⟩
  refine ⟨blockingMove μ ((indepGraph φ hk).ne_of_adj hadj) hneq,
    kReachable_of_pair hacc hb, blockingMove_apply_left μ _ _, ?_, ?_, ?_⟩
  · change blockingMoveFun μ (vVar v pol false) (vVar v pol true) (vVar v (!pol) false) = _
    simp [blockingMoveFun, hT, vVar]
  · change blockingMoveFun μ (vVar v pol false) (vVar v pol true) (vVar v (!pol) true) = _
    simp [blockingMoveFun, hF, vVar]
  · intro x hx
    exact blockingMove_apply_other μ _ _ (hx pol false) (hx pol true)
      (by rw [hF]; exact hx (!pol) true) (by rw [hT]; exact hx (!pol) false)

/-- Phase 2 local gadget: move a splitter `(c, j)` from `S0` to `S3` in 3 moves,
leaving all vertices outside `sp c j` unchanged. -/
private theorem sp_passive_steps {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c : Fin φ.clauses.length) (j : Fin 3)
    (h0 : μ.val (vSp c j .v0) = vSp c j .v1)
    (h2 : μ.val (vSp c j .v2) = vSp c j .v3)
    (h4 : μ.val (vSp c j .v4) = vSp c j .v5) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vSp c j .v0) = vSp c j .v5 ∧
      μ'.val (vSp c j .v1) = vSp c j .v2 ∧
      μ'.val (vSp c j .v3) = vSp c j .v4 ∧
      ∀ x, (∀ r : SpRole, x ≠ vSp c j r) → μ'.val x = μ.val x := by
  have h3 : μ.val (vSp c j .v3) = vSp c j .v2 := by rw [← h2, μ.2]
  -- Move 1: (v3, v4)
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v3) (vSp c j .v4) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList], by rw [h3]; simp [vSp], ?_, ?_⟩
    · rw [h3, rank_sp_v3_v4 φ hk, rank_sp_v3_v2 φ hk]; omega
    · rw [h4, rank_sp_v4_v3 φ hk, rank_sp_v4_v5 φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 : KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ1 :=
    kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_0 : μ1.val (vSp c j .v0) = vSp c j .v1 := by
    rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h3]; simp [vSp]) (by rw [h4]; simp [vSp])]; exact h0
  have h1_1 : μ1.val (vSp c j .v1) = vSp c j .v0 := by rw [← h1_0, μ1.2]
  have h1_3 : μ1.val (vSp c j .v3) = vSp c j .v4 := blockingMove_apply_left μ _ _
  have h1_2 : μ1.val (vSp c j .v2) = vSp c j .v2 := by
    change blockingMoveFun μ _ _ _ = _; simp [blockingMoveFun, h3, vSp]
  have h1_5 : μ1.val (vSp c j .v5) = vSp c j .v5 := by
    change blockingMoveFun μ _ _ _ = _; simp [blockingMoveFun, h4, vSp]
  -- Move 2: (v1, v2)
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vSp c j .v1) (vSp c j .v2) := by
    refine ⟨by change _ ∈ indepList φ k _; simp only [vSp, indepList]; cases nextInChain φ (c, j) <;> simp,
      by rw [h1_1]; simp [vSp], ?_, ?_⟩
    · rw [h1_1, rank_sp_v1_v2 φ hk, rank_sp_v1_v0 φ hk]
      cases nextInChain φ (c, j)
      · change 1 + k ≤ k + 1; omega
      · change 1 + k ≤ 2 * k; omega
    · rw [h1_2, rank_sp_v2_v1 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  have hr2 : KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ1 μ2 :=
    kReachable_of_pair hacc1 hb2
  have hacc2 := kReachable_isAcceptable hacc1 hr2
  have h2_0 : μ2.val (vSp c j .v0) = vSp c j .v0 := by
    change blockingMoveFun μ1 _ _ _ = _; simp [blockingMoveFun, h1_1, vSp]
  have h2_1 : μ2.val (vSp c j .v1) = vSp c j .v2 := blockingMove_apply_left μ1 _ _
  have h2_3 : μ2.val (vSp c j .v3) = vSp c j .v4 := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1_1]; simp [vSp]) (by rw [h1_2]; simp [vSp])]; exact h1_3
  have h2_5 : μ2.val (vSp c j .v5) = vSp c j .v5 := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1_1]; simp [vSp]) (by rw [h1_2]; simp [vSp])]; exact h1_5
  -- Move 3: (v0, v5)
  have hb3 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ2
      (vSp c j .v0) (vSp c j .v5) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList], by rw [h2_0]; simp [vSp], ?_, ?_⟩
    · rw [h2_0, rank_sp_v0_v5 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h2_5, rank_sp_v5_v0 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ3 := blockingMove μ2 ((indepGraph φ hk).ne_of_adj hb3.1) hb3.2.1
  refine ⟨μ3, (hr1.trans hr2).trans (kReachable_of_pair hacc2 hb3),
    blockingMove_apply_left μ2 _ _, ?_, ?_, ?_⟩
  · rw [blockingMove_apply_other μ2 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h2_0]; simp [vSp]) (by rw [h2_5]; simp [vSp])]; exact h2_1
  · rw [blockingMove_apply_other μ2 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h2_0]; simp [vSp]) (by rw [h2_5]; simp [vSp])]; exact h2_3
  · intro x hx
    have e3 : μ3.val x = μ2.val x := blockingMove_apply_other μ2 _ _ (hx .v0) (hx .v5)
      (by rw [h2_0]; exact hx .v0) (by rw [h2_5]; exact hx .v5)
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ (hx .v1) (hx .v2)
      (by rw [h1_1]; exact hx .v0) (by rw [h1_2]; exact hx .v2)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ (hx .v3) (hx .v4)
      (by rw [h3]; exact hx .v2) (by rw [h4]; exact hx .v5)
    rw [e3, e2, e1]


/-- Phase 3 head when `firstOcc φ v pol = none`: match single `(v, pol, F)` and `(v, pol, T)`. -/
private theorem var_chain_start_none {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (v : Fin φ.numVars) (pol : Bool)
    (hF : μ.val (vVar v pol false) = vVar v pol false)
    (hT : μ.val (vVar v pol true) = vVar v pol true) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vVar v pol false) = vVar v pol true ∧
      ∀ x, x ≠ vVar v pol false → x ≠ vVar v pol true → μ'.val x = μ.val x := by
  have hadj : (indepGraph φ hk).Adj (vVar v pol false) (vVar v pol true) := by
    change vVar v pol true ∈ indepList φ k (vVar v pol false)
    simp only [vVar, indepList]; cases firstOcc φ v pol <;> simp
  have hrF : (indepProfile φ hk).rank (vVar v pol false) (vVar v pol true) = 1 :=
    rank_var_own φ hk v pol false
  have hrT : (indepProfile φ hk).rank (vVar v pol true) (vVar v pol false) = 1 :=
    rank_var_own φ hk v pol true
  have hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vVar v pol false) (vVar v pol true) := by
    refine ⟨hadj, by rw [hF]; simp [vVar], ?_, ?_⟩
    · rw [hF, hrF, rank_self_len hk, indepList_length_eq φ hk]; dsimp only
      cases firstOcc φ v pol
      · change 1 + k ≤ k + 1 + 1; omega
      · change 1 + k ≤ 2 * k + 1; omega
    · rw [hT, hrT, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  refine ⟨blockingMove μ ((indepGraph φ hk).ne_of_adj hadj) hb.2.1,
    kReachable_of_pair hacc hb, blockingMove_apply_left μ _ _, ?_⟩
  intro x hxF hxT
  exact blockingMove_apply_other μ _ _ hxF hxT (by rw [hF]; exact hxF) (by rw [hT]; exact hxT)

/-- Phase 3 head when `firstOcc φ v pol = some (c, j)`: fire `(varF, sp_v0)` then `(varF, varT)`,
locking `(v, pol)` and leaving `sp c j v0` and `sp c j v1` single. -/
private theorem var_chain_start_some {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (v : Fin φ.numVars) (pol : Bool) (c : Fin φ.clauses.length) (j : Fin 3)
    (hfo : firstOcc φ v pol = some (c, j))
    (hF : μ.val (vVar v pol false) = vVar v pol false)
    (hT : μ.val (vVar v pol true) = vVar v pol true)
    (h0 : μ.val (vSp c j .v0) = vSp c j .v1) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vVar v pol false) = vVar v pol true ∧
      μ'.val (vSp c j .v0) = vSp c j .v0 ∧
      μ'.val (vSp c j .v1) = vSp c j .v1 ∧
      ∀ x, x ≠ vVar v pol false → x ≠ vVar v pol true →
        x ≠ vSp c j .v0 → x ≠ vSp c j .v1 → μ'.val x = μ.val x := by
  have ⟨hlit, hprev⟩ := (firstOcc_iff_prevInChain_none φ v pol (c, j)).1 hfo
  have hinp : spInput φ k c j = vVar v pol false := by
    simp [spInput, hprev, hlit]
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vVar v pol false) (vSp c j .v0) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vVar, indepList, hfo],
      by rw [hF]; simp [vVar, vSp], ?_, ?_⟩
    · rw [hF, rank_varF_sp φ hk hfo, rank_self_len hk, indepList_length_eq φ hk]; dsimp only
      rw [hfo]; change k + 1 + k ≤ 2 * k + 1; omega
    · rw [h0, ← hinp, rank_sp_v0_inp φ hk, rank_sp_v0_v1 φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 := kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_F : μ1.val (vVar v pol false) = vSp c j .v0 := blockingMove_apply_left μ _ _
  have h1_T : μ1.val (vVar v pol true) = vVar v pol true := by
    rw [blockingMove_apply_other μ _ _ (by simp [vVar]) (by simp [vVar, vSp])
      (by rw [hF]; simp [vVar]) (by rw [h0]; simp [vVar, vSp])]; exact hT
  have h1_1 : μ1.val (vSp c j .v1) = vSp c j .v1 := by
    change blockingMoveFun μ (vVar v pol false) (vSp c j .v0) (vSp c j .v1) = _
    simp [blockingMoveFun, h0, vVar, vSp]
  have hrF : (indepProfile φ hk).rank (vVar v pol false) (vVar v pol true) = 1 :=
    rank_var_own φ hk v pol false
  have hrT : (indepProfile φ hk).rank (vVar v pol true) (vVar v pol false) = 1 :=
    rank_var_own φ hk v pol true
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vVar v pol false) (vVar v pol true) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vVar, indepList, hfo],
      by rw [h1_F]; simp [vVar, vSp], ?_, ?_⟩
    · rw [h1_F, hrF, rank_varF_sp φ hk hfo]; omega
    · rw [h1_T, hrT, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  refine ⟨μ2, hr1.trans (kReachable_of_pair hacc1 hb2), blockingMove_apply_left μ1 _ _, ?_, ?_, ?_⟩
  · change blockingMoveFun μ1 (vVar v pol false) (vVar v pol true) (vSp c j .v0) = _
    simp [blockingMoveFun, h1_F, vVar, vSp]
  · rw [blockingMove_apply_other μ1 _ _ (by simp [vVar, vSp]) (by simp [vVar, vSp])
      (by rw [h1_F]; simp [vSp]) (by rw [h1_T]; simp [vVar, vSp])]; exact h1_1
  · intro x hxF hxT hx0 hx1
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ hxF hxT
      (by rw [h1_F]; exact hx0) (by rw [h1_T]; exact hxT)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ hxF hx0
      (by rw [hF]; exact hxF) (by rw [h0]; exact hx1)
    rw [e2, e1]

/-- Phase 4 local gadget: rotate clause `c` from single `(clX j₀, clY j₀)` into `indepTarget`
in 3 moves, leaving all other vertices unchanged. -/
private theorem cl_phase4_steps {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c : Fin φ.clauses.length) (j₀ : Fin 3)
    (hX0 : μ.val (vCl c false j₀) = vCl c false j₀)
    (hY0 : μ.val (vCl c true j₀) = vCl c true j₀)
    (hX1 : μ.val (vCl c false (next3 j₀)) = vCl c true (next3 j₀))
    (hX2 : μ.val (vCl c false (prev3 j₀)) = vCl c true (prev3 j₀)) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      (∀ j : Fin 3, μ'.val (vCl c false j) = vCl c true (next3 j)) ∧
      ∀ x, (∀ isY j, x ≠ vCl c isY j) → μ'.val x = μ.val x := by
  set j1 := next3 j₀
  set j2 := prev3 j₀
  have hj01 : j₀ ≠ j1 := (next3_ne j₀).symm
  have hj02 : j₀ ≠ j2 := (prev3_ne j₀).symm
  have hj12 : j1 ≠ j2 := by fin_cases j₀ <;> decide
  have hY1 : μ.val (vCl c true j1) = vCl c false j1 := by rw [← hX1, μ.2]
  have hY2 : μ.val (vCl c true j2) = vCl c false j2 := by rw [← hX2, μ.2]
  -- Move 1: (clX j0, clY j1)
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vCl c false j₀) (vCl c true j1) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vCl, indepList, j1],
      by rw [hX0]; simp [vCl], ?_, ?_⟩
    · rw [hX0, rank_clX_next φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [hY1]
      have hp1 : prev3 j1 = j₀ := prev3_next3 j₀
      rw [← hp1, rank_clY_prev φ hk, rank_clY_own φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 := kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_X0 : μ1.val (vCl c false j₀) = vCl c true j1 := blockingMove_apply_left μ _ _
  have h1_X1 : μ1.val (vCl c false j1) = vCl c false j1 := by
    change blockingMoveFun μ _ _ _ = _; simp [blockingMoveFun, hY1, vCl, hj01.symm]
  have h1_Y0 : μ1.val (vCl c true j₀) = vCl c true j₀ := by
    rw [blockingMove_apply_other μ _ _ (by simp [vCl]) (by simp [vCl, hj01])
      (by rw [hX0]; simp [vCl]) (by rw [hY1]; simp [vCl])]; exact hY0
  have h1_X2 : μ1.val (vCl c false j2) = vCl c true j2 := by
    rw [blockingMove_apply_other μ _ _ (by simp [vCl, hj02.symm]) (by simp [vCl])
      (by rw [hX0]; simp [vCl, hj02.symm]) (by rw [hY1]; simp [vCl, hj12.symm])]; exact hX2
  have h1_Y2 : μ1.val (vCl c true j2) = vCl c false j2 := by rw [← h1_X2, μ1.2]
  -- Move 2: (clX j1, clY j2)
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vCl c false j1) (vCl c true j2) := by
    have hn1 : next3 j1 = j2 := next3_next3 j₀
    have hp2 : prev3 j2 = j1 := prev3_prev3 j₀
    refine ⟨by change _ ∈ indepList φ k _; rw [← hn1]; simp [vCl, indepList],
      by rw [h1_X1]; simp [vCl], ?_, ?_⟩
    · rw [h1_X1, ← hn1, rank_clX_next φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h1_Y2, ← hp2, rank_clY_prev φ hk, rank_clY_own φ hk]; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  have hr2 := kReachable_of_pair hacc1 hb2
  have hacc2 := kReachable_isAcceptable hacc1 hr2
  have h2_X0 : μ2.val (vCl c false j₀) = vCl c true j1 := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vCl, hj01]) (by simp [vCl])
      (by rw [h1_X1]; simp [vCl, hj01]) (by rw [h1_Y2]; simp [vCl, hj02])]; exact h1_X0
  have h2_X1 : μ2.val (vCl c false j1) = vCl c true j2 := blockingMove_apply_left μ1 _ _
  have h2_X2 : μ2.val (vCl c false j2) = vCl c false j2 := by
    change blockingMoveFun μ1 _ _ _ = _; simp [blockingMoveFun, h1_Y2, vCl, hj12.symm]
  have h2_Y0 : μ2.val (vCl c true j₀) = vCl c true j₀ := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vCl]) (by simp [vCl, hj02])
      (by rw [h1_X1]; simp [vCl]) (by rw [h1_Y2]; simp [vCl])]; exact h1_Y0
  -- Move 3: (clX j2, clY j0)
  have hb3 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ2
      (vCl c false j2) (vCl c true j₀) := by
    have hn2 : next3 j2 = j₀ := next3_prev3 j₀
    refine ⟨by change _ ∈ indepList φ k _; rw [← hn2]; simp [vCl, indepList],
      by rw [h2_X2]; simp [vCl], ?_, ?_⟩
    · rw [h2_X2, ← hn2, rank_clX_next φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h2_Y0, rank_clY_prev φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ3 := blockingMove μ2 ((indepGraph φ hk).ne_of_adj hb3.1) hb3.2.1
  refine ⟨μ3, (hr1.trans hr2).trans (kReachable_of_pair hacc2 hb3), ?_, ?_⟩
  · intro j
    have h3_X0 : μ3.val (vCl c false j₀) = vCl c true j1 := by
      rw [blockingMove_apply_other μ2 _ _ (by simp [vCl, hj02]) (by simp [vCl])
        (by rw [h2_X2]; simp [vCl, hj02]) (by rw [h2_Y0]; simp [vCl])]; exact h2_X0
    have h3_X1 : μ3.val (vCl c false j1) = vCl c true j2 := by
      rw [blockingMove_apply_other μ2 _ _ (by simp [vCl, hj12]) (by simp [vCl])
        (by rw [h2_X2]; simp [vCl, hj12]) (by rw [h2_Y0]; simp [vCl])]; exact h2_X1
    have h3_X2 : μ3.val (vCl c false j2) = vCl c true j₀ := blockingMove_apply_left μ2 _ _
    have hcases : j = j₀ ∨ j = j1 ∨ j = j2 := by fin_cases j₀ <;> fin_cases j <;> decide
    rcases hcases with rfl | rfl | rfl
    · exact h3_X0
    · rw [next3_next3]; exact h3_X1
    · rw [next3_prev3]; exact h3_X2
  · intro x hx
    have e3 : μ3.val x = μ2.val x := blockingMove_apply_other μ2 _ _ (hx false j2) (hx true j₀)
      (by rw [h2_X2]; exact hx false j2) (by rw [h2_Y0]; exact hx true j₀)
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ (hx false j1) (hx true j2)
      (by rw [h1_X1]; exact hx false j1) (by rw [h1_Y2]; exact hx false j2)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ (hx false j₀) (hx true j1)
      (by rw [hX0]; exact hx false j₀) (by rw [hY1]; exact hx false j1)
    rw [e3, e2, e1]


/-- Active splitter first half (non-witness): from `v0, v1` single and `v2↔v3, v4↔v5`,
fire `(v0, v5)` then `(v4, v3)` to get `v0↔v5, v3↔v4, v1 single, v2 single`. -/
private theorem sp_active_v4_noClause {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c : Fin φ.clauses.length) (j : Fin 3)
    (h0 : μ.val (vSp c j .v0) = vSp c j .v0)
    (h2 : μ.val (vSp c j .v2) = vSp c j .v3)
    (h4 : μ.val (vSp c j .v4) = vSp c j .v5) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vSp c j .v0) = vSp c j .v5 ∧
      μ'.val (vSp c j .v3) = vSp c j .v4 ∧
      μ'.val (vSp c j .v2) = vSp c j .v2 ∧
      ∀ x, x ≠ vSp c j .v0 → x ≠ vSp c j .v2 → x ≠ vSp c j .v3 →
        x ≠ vSp c j .v4 → x ≠ vSp c j .v5 → μ'.val x = μ.val x := by
  have h3 : μ.val (vSp c j .v3) = vSp c j .v2 := by rw [← h2, μ.2]
  have h5 : μ.val (vSp c j .v5) = vSp c j .v4 := by rw [← h4, μ.2]
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v0) (vSp c j .v5) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList], by rw [h0]; simp [vSp], ?_, ?_⟩
    · rw [h0, rank_sp_v0_v5 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h5, rank_sp_v5_v0 φ hk, rank_sp_v5_v4 φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 := kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_0 : μ1.val (vSp c j .v0) = vSp c j .v5 := blockingMove_apply_left μ _ _
  have h1_4 : μ1.val (vSp c j .v4) = vSp c j .v4 := by
    change blockingMoveFun μ (vSp c j .v0) (vSp c j .v5) (vSp c j .v4) = _
    simp [blockingMoveFun, h5, vSp]
  have h1_3 : μ1.val (vSp c j .v3) = vSp c j .v2 := by
    rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h0]; simp [vSp]) (by rw [h5]; simp [vSp])]; exact h3
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vSp c j .v3) (vSp c j .v4) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList], by rw [h1_3]; simp [vSp], ?_, ?_⟩
    · rw [h1_3, rank_sp_v3_v4 φ hk, rank_sp_v3_v2 φ hk]; omega
    · rw [h1_4, rank_sp_v4_v3 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  refine ⟨μ2, hr1.trans (kReachable_of_pair hacc1 hb2), ?_, blockingMove_apply_left μ1 _ _, ?_, ?_⟩
  · rw [blockingMove_apply_other μ1 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1_3]; simp [vSp]) (by rw [h1_4]; simp [vSp])]; exact h1_0
  · change blockingMoveFun μ1 (vSp c j .v3) (vSp c j .v4) (vSp c j .v2) = _
    simp [blockingMoveFun, h1_3, vSp]
  · intro x hx0 hx2 hx3 hx4 hx5
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ hx3 hx4
      (by rw [h1_3]; exact hx2) (by rw [h1_4]; exact hx4)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ hx0 hx5
      (by rw [h0]; exact hx0) (by rw [h5]; exact hx4)
    rw [e2, e1]

/-- Active splitter first half (clause witness): fire `(v0, v5)`, `(v4, clX)`, `(v4, v3)` to get
`v0↔v5, v3↔v4, v2 single, clX single, clY single`. -/
private theorem sp_active_v4_clause {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c : Fin φ.clauses.length) (j : Fin 3)
    (h0 : μ.val (vSp c j .v0) = vSp c j .v0)
    (h2 : μ.val (vSp c j .v2) = vSp c j .v3)
    (h4 : μ.val (vSp c j .v4) = vSp c j .v5)
    (hX : μ.val (vCl c false j) = vCl c true j) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vSp c j .v0) = vSp c j .v5 ∧
      μ'.val (vSp c j .v3) = vSp c j .v4 ∧
      μ'.val (vSp c j .v2) = vSp c j .v2 ∧
      μ'.val (vCl c false j) = vCl c false j ∧
      μ'.val (vCl c true j) = vCl c true j ∧
      ∀ x, x ≠ vSp c j .v0 → x ≠ vSp c j .v2 → x ≠ vSp c j .v3 →
        x ≠ vSp c j .v4 → x ≠ vSp c j .v5 →
        x ≠ vCl c false j → x ≠ vCl c true j → μ'.val x = μ.val x := by
  have h3 : μ.val (vSp c j .v3) = vSp c j .v2 := by rw [← h2, μ.2]
  have h5 : μ.val (vSp c j .v5) = vSp c j .v4 := by rw [← h4, μ.2]
  -- Move 1: (v0, v5)
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v0) (vSp c j .v5) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList], by rw [h0]; simp [vSp], ?_, ?_⟩
    · rw [h0, rank_sp_v0_v5 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h5, rank_sp_v5_v0 φ hk, rank_sp_v5_v4 φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 := kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_0 : μ1.val (vSp c j .v0) = vSp c j .v5 := blockingMove_apply_left μ _ _
  have h1_4 : μ1.val (vSp c j .v4) = vSp c j .v4 := by
    change blockingMoveFun μ (vSp c j .v0) (vSp c j .v5) (vSp c j .v4) = _
    simp [blockingMoveFun, h5, vSp]
  have h1_3 : μ1.val (vSp c j .v3) = vSp c j .v2 := by
    rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h0]; simp [vSp]) (by rw [h5]; simp [vSp])]; exact h3
  have h1_X : μ1.val (vCl c false j) = vCl c true j := by
    rw [blockingMove_apply_other μ _ _ (by simp [vCl, vSp]) (by simp [vCl, vSp])
      (by rw [h0]; simp [vCl, vSp]) (by rw [h5]; simp [vCl, vSp])]; exact hX
  -- Move 2: (v4, clX)
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vSp c j .v4) (vCl c false j) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, vCl, indepList],
      by rw [h1_4]; simp [vSp, vCl], ?_, ?_⟩
    · rw [h1_4, rank_sp_v4_clX φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
    · rw [h1_X, rank_clX_v4 φ hk, rank_clX_own φ hk]; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  have hr2 := kReachable_of_pair hacc1 hb2
  have hacc2 := kReachable_isAcceptable hacc1 hr2
  have h2_0 : μ2.val (vSp c j .v0) = vSp c j .v5 := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vSp]) (by simp [vSp, vCl])
      (by rw [h1_4]; simp [vSp]) (by rw [h1_X]; simp [vSp, vCl])]; exact h1_0
  have h2_4 : μ2.val (vSp c j .v4) = vCl c false j := blockingMove_apply_left μ1 _ _
  have h2_3 : μ2.val (vSp c j .v3) = vSp c j .v2 := by
    rw [blockingMove_apply_other μ1 _ _ (by simp [vSp]) (by simp [vSp, vCl])
      (by rw [h1_4]; simp [vSp]) (by rw [h1_X]; simp [vSp, vCl])]; exact h1_3
  have h2_Y : μ2.val (vCl c true j) = vCl c true j := by
    change blockingMoveFun μ1 (vSp c j .v4) (vCl c false j) (vCl c true j) = _
    simp [blockingMoveFun, h1_X, vSp, vCl]
  -- Move 3: (v3, v4)
  have hb3 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ2
      (vSp c j .v3) (vSp c j .v4) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList],
      by rw [h2_3]; simp [vSp], ?_, ?_⟩
    · rw [h2_3, rank_sp_v3_v4 φ hk, rank_sp_v3_v2 φ hk]; omega
    · rw [h2_4, rank_sp_v4_v3 φ hk, rank_sp_v4_clX φ hk]; omega
  set μ3 := blockingMove μ2 ((indepGraph φ hk).ne_of_adj hb3.1) hb3.2.1
  refine ⟨μ3, (hr1.trans hr2).trans (kReachable_of_pair hacc2 hb3), ?_,
    blockingMove_apply_left μ2 _ _, ?_, ?_, ?_, ?_⟩
  · rw [blockingMove_apply_other μ2 _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h2_3]; simp [vSp]) (by rw [h2_4]; simp [vSp, vCl])]; exact h2_0
  · change blockingMoveFun μ2 (vSp c j .v3) (vSp c j .v4) (vSp c j .v2) = _
    simp [blockingMoveFun, h2_3, vSp]
  · change blockingMoveFun μ2 (vSp c j .v3) (vSp c j .v4) (vCl c false j) = _
    simp [blockingMoveFun, h2_4, vSp, vCl]
  · rw [blockingMove_apply_other μ2 _ _ (by simp [vSp, vCl]) (by simp [vSp, vCl])
      (by rw [h2_3]; simp [vSp, vCl]) (by rw [h2_4]; simp [vCl])]; exact h2_Y
  · intro x hx0 hx2 hx3 hx4 hx5 hxX hxY
    have e3 : μ3.val x = μ2.val x := blockingMove_apply_other μ2 _ _ hx3 hx4
      (by rw [h2_3]; exact hx2) (by rw [h2_4]; exact hxX)
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ hx4 hxX
      (by rw [h1_4]; exact hx4) (by rw [h1_X]; exact hxY)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ hx0 hx5
      (by rw [h0]; exact hx0) (by rw [h5]; exact hx4)
    rw [e3, e2, e1]

/-- Active splitter second half (chain end): match single `v1` and single `v2`. -/
private theorem sp_active_v1_none {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c : Fin φ.clauses.length) (j : Fin 3)
    (h1 : μ.val (vSp c j .v1) = vSp c j .v1)
    (h2 : μ.val (vSp c j .v2) = vSp c j .v2) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vSp c j .v1) = vSp c j .v2 ∧
      ∀ x, x ≠ vSp c j .v1 → x ≠ vSp c j .v2 → μ'.val x = μ.val x := by
  have hb : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v1) (vSp c j .v2) := by
    refine ⟨by change _ ∈ indepList φ k _; simp only [vSp, indepList]; cases nextInChain φ (c, j) <;> simp,
      by rw [h1]; simp [vSp], ?_, ?_⟩
    · rw [h1, rank_sp_v1_v2 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only
      cases nextInChain φ (c, j)
      · change 1 + k ≤ k + 1 + 1; omega
      · change 1 + k ≤ 2 * k + 1; omega
    · rw [h2, rank_sp_v2_v1 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  refine ⟨blockingMove μ ((indepGraph φ hk).ne_of_adj hb.1) hb.2.1,
    kReachable_of_pair hacc hb, blockingMove_apply_left μ _ _, ?_⟩
  intro x hx1 hx2
  exact blockingMove_apply_other μ _ _ hx1 hx2 (by rw [h1]; exact hx1) (by rw [h2]; exact hx2)

/-- Active splitter second half (chain link): fire `(v1, next_v0)` then `(v1, v2)`, leaving
`v1↔v2` and both `next_v0` and `next_v1` single. -/
private theorem sp_active_v1_some {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    {μ : Matching (IndepV φ k)} (hacc : IsAcceptable (indepGraph φ hk) μ)
    (c c' : Fin φ.clauses.length) (j j' : Fin 3)
    (hnx : nextInChain φ (c, j) = some (c', j'))
    (h1 : μ.val (vSp c j .v1) = vSp c j .v1)
    (h2 : μ.val (vSp c j .v2) = vSp c j .v2)
    (h0' : μ.val (vSp c' j' .v0) = vSp c' j' .v1) :
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      μ'.val (vSp c j .v1) = vSp c j .v2 ∧
      μ'.val (vSp c' j' .v0) = vSp c' j' .v0 ∧
      μ'.val (vSp c' j' .v1) = vSp c' j' .v1 ∧
      ∀ x, x ≠ vSp c j .v1 → x ≠ vSp c j .v2 →
        x ≠ vSp c' j' .v0 → x ≠ vSp c' j' .v1 → μ'.val x = μ.val x := by
  have hprev : prevInChain φ (c', j') = some (c, j) :=
    (nextInChain_iff_prevInChain φ (c, j) (c', j')).1 hnx
  have hinp : spInput φ k c' j' = vSp c j .v1 := by simp [spInput, hprev]
  have hne : (c', j') ≠ (c, j) := nextInChain_ne φ hnx
  have hne11 : (vSp c' j' .v1 : IndepV φ k) ≠ vSp c j .v1 := by
    intro h; apply hne
    injection h with h; injection h with h; injection h with h
    exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  -- Move 1: (v1, v0')
  have hb1 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ
      (vSp c j .v1) (vSp c' j' .v0) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList, hnx],
      by rw [h1]; simp [vSp], ?_, ?_⟩
    · rw [h1, rank_sp_v1_next φ hk hnx, rank_self_len hk, indepList_length_eq φ hk]; dsimp only
      rw [hnx]; change k + 1 + k ≤ 2 * k + 1; omega
    · rw [h0', ← hinp, rank_sp_v0_inp φ hk, rank_sp_v0_v1 φ hk]; omega
  set μ1 := blockingMove μ ((indepGraph φ hk).ne_of_adj hb1.1) hb1.2.1
  have hr1 := kReachable_of_pair hacc hb1
  have hacc1 := kReachable_isAcceptable hacc hr1
  have h1_1 : μ1.val (vSp c j .v1) = vSp c' j' .v0 := blockingMove_apply_left μ _ _
  have h1_2 : μ1.val (vSp c j .v2) = vSp c j .v2 := by
    rw [blockingMove_apply_other μ _ _ (by simp [vSp]) (by simp [vSp])
      (by rw [h1]; simp [vSp]) (by rw [h0']; simp [vSp])]; exact h2
  have h1_1' : μ1.val (vSp c' j' .v1) = vSp c' j' .v1 := by
    change blockingMoveFun μ (vSp c j .v1) (vSp c' j' .v0) (vSp c' j' .v1) = _
    simp [blockingMoveFun, h0', hne11, vSp]
  -- Move 2: (v1, v2)
  have hb2 : IsKBlockingPair (indepGraph φ hk) (indepProfile φ hk).rank k μ1
      (vSp c j .v1) (vSp c j .v2) := by
    refine ⟨by change _ ∈ indepList φ k _; simp [vSp, indepList, hnx],
      by rw [h1_1]; simp [vSp], ?_, ?_⟩
    · rw [h1_1, rank_sp_v1_v2 φ hk, rank_sp_v1_next φ hk hnx]; omega
    · rw [h1_2, rank_sp_v2_v1 φ hk, rank_self_len hk, indepList_length_eq φ hk]; dsimp only; omega
  set μ2 := blockingMove μ1 ((indepGraph φ hk).ne_of_adj hb2.1) hb2.2.1
  refine ⟨μ2, hr1.trans (kReachable_of_pair hacc1 hb2), blockingMove_apply_left μ1 _ _, ?_, ?_, ?_⟩
  · change blockingMoveFun μ1 (vSp c j .v1) (vSp c j .v2) (vSp c' j' .v0) = _
    simp [blockingMoveFun, h1_1, vSp]
  · rw [blockingMove_apply_other μ1 _ _ hne11 (by simp [vSp])
      (by rw [h1_1]; simp [vSp]) (by rw [h1_2]; simp [vSp])]; exact h1_1'
  · intro x hx1 hx2 hx0' hx1'
    have e2 : μ2.val x = μ1.val x := blockingMove_apply_other μ1 _ _ hx1 hx2
      (by rw [h1_1]; exact hx0') (by rw [h1_2]; exact hx2)
    have e1 : μ1.val x = μ.val x := blockingMove_apply_other μ _ _ hx1 hx0'
      (by rw [h1]; exact hx1) (by rw [h0']; exact hx1')
    rw [e2, e1]


private def PadsOK (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k)) : Prop :=
  ∀ (u : CoreV φ) (i : Fin (2 * k - 3)), μ.val (vPadA u i) = vPadB u i

private def VarInitAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (v : Fin φ.numVars) : Prop :=
  ∀ pol : Bool, μ.val (vVar v pol false) = vVar v (!pol) true

private def VarP1At (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (α : Fin φ.numVars → Bool) (v : Fin φ.numVars) : Prop :=
  μ.val (vVar v (!α v) false) = vVar v (!α v) true ∧
  μ.val (vVar v (α v) false) = vVar v (α v) false ∧
  μ.val (vVar v (α v) true) = vVar v (α v) true

private def VarTgtAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (v : Fin φ.numVars) : Prop :=
  ∀ pol : Bool, μ.val (vVar v pol false) = vVar v pol true

private def SpInitAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v0) = vSp c j .v1 ∧
  μ.val (vSp c j .v2) = vSp c j .v3 ∧
  μ.val (vSp c j .v4) = vSp c j .v5

private def SpTgtAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j : Fin 3) : Prop :=
  μ.val (vSp c j .v0) = vSp c j .v5 ∧
  μ.val (vSp c j .v1) = vSp c j .v2 ∧
  μ.val (vSp c j .v3) = vSp c j .v4

private def ClInitAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) : Prop :=
  ∀ j : Fin 3, μ.val (vCl c false j) = vCl c true j

private def ClTrigAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) (j₀ : Fin 3) : Prop :=
  μ.val (vCl c false j₀) = vCl c false j₀ ∧
  μ.val (vCl c true j₀) = vCl c true j₀ ∧
  ∀ j : Fin 3, j ≠ j₀ → μ.val (vCl c false j) = vCl c true j

private def ClTgtAt (φ : Formula) (k : ℕ) (μ : Matching (IndepV φ k))
    (c : Fin φ.clauses.length) : Prop :=
  ∀ j : Fin 3, μ.val (vCl c false j) = vCl c true (next3 j)

private theorem fold_nodup {β : Type*} {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    (P : List β → Matching (IndepV φ k) → Prop)
    (hstep : ∀ x done μ, x ∉ done → IsAcceptable (indepGraph φ hk) μ → P done μ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧ P (x :: done) μ') :
    ∀ {l : List β}, l.Nodup → ∀ {μ₀}, IsAcceptable (indepGraph φ hk) μ₀ → P [] μ₀ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ₀ μ' ∧ P l μ'
  | [], _, μ₀, _, h0 => ⟨μ₀, Relation.ReflTransGen.refl, h0⟩
  | x :: xs, hnd, μ₀, hacc0, h0 => by
      rw [List.nodup_cons] at hnd
      obtain ⟨μ₁, hr₁, h₁⟩ := fold_nodup P hstep hnd.2 hacc0 h0
      obtain ⟨μ₂, hr₂, h₂⟩ := hstep x xs μ₁ hnd.1 (kReachable_isAcceptable hacc0 hr₁) h₁
      exact ⟨μ₂, hr₁.trans hr₂, h₂⟩

private theorem phase1_reach (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (α : Fin φ.numVars → Bool) :
    ∃ μ₁, KReachable (indepGraph φ hk) (indepProfile φ hk).rank k (indepStart φ k) μ₁ ∧
      PadsOK φ k μ₁ ∧ (∀ v, VarP1At φ k μ₁ α v) ∧
      (∀ c j, SpInitAt φ k μ₁ c j) ∧ (∀ c, ClInitAt φ k μ₁ c) := by
  let P : List (Fin φ.numVars) → Matching (IndepV φ k) → Prop := fun done μ =>
    PadsOK φ k μ ∧ (∀ v, if v ∈ done then VarP1At φ k μ α v else VarInitAt φ k μ v) ∧
    (∀ c j, SpInitAt φ k μ c j) ∧ (∀ c, ClInitAt φ k μ c)
  have hstep : ∀ x done μ, x ∉ done → IsAcceptable (indepGraph φ hk) μ → P done μ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧ P (x :: done) μ' := by
    intro v done μ hnot hacc ⟨hpad, hvar, hsp, hcl⟩
    have hvi : VarInitAt φ k μ v := by simpa [hnot] using hvar v
    have hF : μ.val (vVar v (!α v) false) = vVar v (!(!α v)) true := hvi (!α v)
    have hT : μ.val (vVar v (!α v) true) = vVar v (!(!α v)) false := by
      simp only [Bool.not_not]; rw [← hvi (α v), μ.2]
    obtain ⟨μ', hr, hlk, hAF, hAT, hoth⟩ := var_phase1_step hacc v (!α v) hF hT
    have hAF' : μ'.val (vVar v (α v) false) = vVar v (α v) false := by simpa using hAF
    have hAT' : μ'.val (vVar v (α v) true) = vVar v (α v) true := by simpa using hAT
    refine ⟨μ', hr, ?_, ?_, ?_, ?_⟩
    · intro u i; rw [hoth _ (fun _ _ h => by cases h)]; exact hpad u i
    · intro w
      by_cases hw : w = v
      · subst hw; simp only [List.mem_cons, true_or, ite_true]; exact ⟨hlk, hAF', hAT'⟩
      · simp only [List.mem_cons, hw, false_or]
        have heq : ∀ p s, μ'.val (vVar w p s) = μ.val (vVar w p s) :=
          fun p s => hoth _ (fun p' s' h => hw (by injection h with h; injection h with h; exact (Prod.mk.inj h).1))
        split_ifs with hmem
        · have hv := hvar w; simp only [hmem, ite_true] at hv
          exact ⟨by rw [heq]; exact hv.1, by rw [heq]; exact hv.2.1, by rw [heq]; exact hv.2.2⟩
        · have hv := hvar w; simp only [hmem, ite_false] at hv
          intro pol; rw [heq]; exact hv pol
    · intro c j
      have heq : ∀ r, μ'.val (vSp c j r) = μ.val (vSp c j r) := fun r => hoth _ (fun _ _ h => by cases h)
      rcases hsp c j with ⟨h0, h2, h4⟩
      exact ⟨by rw [heq]; exact h0, by rw [heq]; exact h2, by rw [heq]; exact h4⟩
    · intro c j; rw [hoth _ (fun _ _ h => by cases h)]; exact hcl c j
  have h0 : P [] (indepStart φ k) :=
    ⟨fun _ _ => rfl, fun _ => by simp [VarInitAt, indepStartFun], fun _ _ => ⟨rfl, rfl, rfl⟩,
     fun _ _ => rfl⟩
  obtain ⟨μ₁, hr, hpad, hvar, hsp, hcl⟩ :=
    fold_nodup P hstep (List.nodup_finRange φ.numVars) (indepStart_isAcceptable φ hk) h0
  refine ⟨μ₁, hr, hpad, fun v => ?_, hsp, hcl⟩
  have := hvar v; simpa [List.mem_finRange] using this

private theorem phase2_reach {φ : Formula} {k : ℕ} {hk : 2 ≤ k} (α : Fin φ.numVars → Bool)
    {μ₁ : Matching (IndepV φ k)} (hacc₁ : IsAcceptable (indepGraph φ hk) μ₁)
    (hpad₁ : PadsOK φ k μ₁) (hvar₁ : ∀ v, VarP1At φ k μ₁ α v)
    (hsp₁ : ∀ c j, SpInitAt φ k μ₁ c j) (hcl₁ : ∀ c, ClInitAt φ k μ₁ c) :
    ∃ μ₂, KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ₁ μ₂ ∧
      PadsOK φ k μ₂ ∧ (∀ v, VarP1At φ k μ₂ α v) ∧
      (∀ c j, if α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2
        then SpTgtAt φ k μ₂ c j else SpInitAt φ k μ₂ c j) ∧
      (∀ c, ClInitAt φ k μ₂ c) := by
  let falseOccs := (allOccs φ).filter (fun o => decide (α (φ.clauses[o.1] o.2).1 ≠ (φ.clauses[o.1] o.2).2))
  let P : List (Fin φ.clauses.length × Fin 3) → Matching (IndepV φ k) → Prop := fun done μ =>
    PadsOK φ k μ ∧ (∀ v, VarP1At φ k μ α v) ∧
    (∀ c j, if (c, j) ∈ done then SpTgtAt φ k μ c j else SpInitAt φ k μ c j) ∧
    (∀ c, ClInitAt φ k μ c)
  have hstep : ∀ o done μ, o ∉ done → IsAcceptable (indepGraph φ hk) μ → P done μ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧ P (o :: done) μ' := by
    intro ⟨c, j⟩ done μ hnot hacc ⟨hpad, hvar, hsp, hcl⟩
    have hi : SpInitAt φ k μ c j := by simpa [hnot] using hsp c j
    obtain ⟨μ', hr, h0, h1, h3, hoth⟩ := sp_passive_steps hacc c j hi.1 hi.2.1 hi.2.2
    refine ⟨μ', hr, ?_, ?_, ?_, ?_⟩
    · intro u i; rw [hoth _ (fun _ h => by cases h)]; exact hpad u i
    · intro v
      have heq : ∀ p s, μ'.val (vVar v p s) = μ.val (vVar v p s) :=
        fun p s => hoth _ (fun _ h => by cases h)
      rcases hvar v with ⟨a1, a2, a3⟩
      exact ⟨by rw [heq]; exact a1, by rw [heq]; exact a2, by rw [heq]; exact a3⟩
    · intro c' j'
      by_cases hcj : (c', j') = (c, j)
      · rcases Prod.mk.inj hcj with ⟨rfl, rfl⟩
        simp only [List.mem_cons, true_or, ite_true]; exact ⟨h0, h1, h3⟩
      · simp only [List.mem_cons, hcj, false_or]
        have heq : ∀ r, μ'.val (vSp c' j' r) = μ.val (vSp c' j' r) := fun r => hoth _ (fun r' h => by
          apply hcj; injection h with h; injection h with h; injection h with h
          exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        split_ifs with hmem
        · have hs := hsp c' j'; simp only [hmem, ite_true] at hs
          exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
        · have hs := hsp c' j'; simp only [hmem, ite_false] at hs
          exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
    · intro c' j'; rw [hoth _ (fun _ h => by cases h)]; exact hcl c' j'
  have h0 : P [] μ₁ := ⟨hpad₁, hvar₁, fun c j => by simpa using hsp₁ c j, hcl₁⟩
  have hndF : falseOccs.Nodup := (nodup_allOccs φ).filter _
  obtain ⟨μ₂, hr, hpad, hvar, hsp, hcl⟩ :=
    fold_nodup P hstep hndF hacc₁ h0
  refine ⟨μ₂, hr, hpad, hvar, fun c j => ?_, hcl⟩
  have hmem : (c, j) ∈ falseOccs ↔ α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := by
    dsimp only [falseOccs]; rw [List.mem_filter]; simp [mem_allOccs]
  have hs := hsp c j
  split_ifs with hne
  · have hm : (c, j) ∈ falseOccs := hmem.2 hne
    simpa [hm] using hs
  · have hnot : (c, j) ∉ falseOccs := fun h => hne (hmem.1 h)
    simpa [hnot] using hs

private theorem phase4_reach {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    (win : Fin φ.clauses.length → Fin 3)
    {μ₃ : Matching (IndepV φ k)} (hacc₃ : IsAcceptable (indepGraph φ hk) μ₃)
    (hpad₃ : PadsOK φ k μ₃) (hvar₃ : ∀ v, VarTgtAt φ k μ₃ v)
    (hsp₃ : ∀ c j, SpTgtAt φ k μ₃ c j) (hcl₃ : ∀ c, ClTrigAt φ k μ₃ c (win c)) :
    KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ₃ (indepTarget φ k) := by
  let P : List (Fin φ.clauses.length) → Matching (IndepV φ k) → Prop := fun done μ =>
    PadsOK φ k μ ∧ (∀ v, VarTgtAt φ k μ v) ∧ (∀ c j, SpTgtAt φ k μ c j) ∧
    (∀ c, if c ∈ done then ClTgtAt φ k μ c else ClTrigAt φ k μ c (win c))
  have hstep : ∀ c done μ, c ∉ done → IsAcceptable (indepGraph φ hk) μ → P done μ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧ P (c :: done) μ' := by
    intro c done μ hnot hacc ⟨hpad, hvar, hsp, hcl⟩
    have ht : ClTrigAt φ k μ c (win c) := by simpa [hnot] using hcl c
    obtain ⟨μ', hr, hcl', hoth⟩ := cl_phase4_steps hacc c (win c) ht.1 ht.2.1
      (ht.2.2 _ (next3_ne (win c))) (ht.2.2 _ (prev3_ne (win c)))
    refine ⟨μ', hr, ?_, ?_, ?_, ?_⟩
    · intro u i; rw [hoth _ (fun _ _ h => by cases h)]; exact hpad u i
    · intro v pol; rw [hoth _ (fun _ _ h => by cases h)]; exact hvar v pol
    · intro c' j
      have heq : ∀ r, μ'.val (vSp c' j r) = μ.val (vSp c' j r) :=
        fun r => hoth _ (fun _ _ h => by cases h)
      rcases hsp c' j with ⟨h0, h1, h3⟩
      exact ⟨by rw [heq]; exact h0, by rw [heq]; exact h1, by rw [heq]; exact h3⟩
    · intro c'
      by_cases hc : c' = c
      · subst hc; simp only [List.mem_cons, true_or, ite_true]; exact hcl'
      · simp only [List.mem_cons, hc, false_or]
        have heq : ∀ isY j, μ'.val (vCl c' isY j) = μ.val (vCl c' isY j) :=
          fun isY j => hoth _ (fun isY' j' h => hc (by
            injection h with h; injection h with h; injection h with h; exact (Prod.mk.inj h).1))
        split_ifs with hmem
        · have hc0 := hcl c'; simp only [hmem, ite_true] at hc0
          intro j; rw [heq]; exact hc0 j
        · have hc0 := hcl c'; simp only [hmem, ite_false] at hc0
          exact ⟨by rw [heq]; exact hc0.1, by rw [heq]; exact hc0.2.1,
            fun j hj => by rw [heq]; exact hc0.2.2 j hj⟩
  have h0 : P [] μ₃ := ⟨hpad₃, hvar₃, hsp₃, fun c => by simpa using hcl₃ c⟩
  obtain ⟨μ₄, hr, hpad, hvar, hsp, hcl⟩ :=
    fold_nodup P hstep (List.nodup_finRange φ.clauses.length) hacc₃ h0
  have heq : μ₄ = indepTarget φ k := by
    apply Subtype.ext; ext x
    rcases x with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
    · cases s
      · exact hvar v pol
      · change μ₄.val (vVar v pol true) = vVar v pol false
        rw [← hvar v pol, μ₄.2]
    · rcases hsp c j with ⟨h0, h1, h3⟩
      cases r
      · exact h0
      · exact h1
      · change μ₄.val (vSp c j .v2) = vSp c j .v1; rw [← h1, μ₄.2]
      · exact h3
      · change μ₄.val (vSp c j .v4) = vSp c j .v3; rw [← h3, μ₄.2]
      · change μ₄.val (vSp c j .v5) = vSp c j .v0; rw [← h0, μ₄.2]
    · have hct : ClTgtAt φ k μ₄ c := by have := hcl c; simpa [List.mem_finRange] using this
      cases isY
      · exact hct j
      · change μ₄.val (vCl c true j) = vCl c false (prev3 j)
        have h1 := hct (prev3 j); rw [next3_prev3] at h1; rw [← h1, μ₄.2]
    · cases f
      · exact hpad u i
      · change μ₄.val (vPadB u i) = vPadA u i; rw [← hpad u i, μ₄.2]
  rwa [← heq]


private theorem nextInList_of_append_cons_cons {α : Type*} [DecidableEq α] {a b : α} :
    ∀ {p s : List α}, (p ++ a :: b :: s).Nodup → nextInList a (p ++ a :: b :: s) = some b
  | [], _, _ => by simp [nextInList]
  | [x], s, hnd => by
      simp only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or] at hnd
      simp [nextInList, hnd.1.1]
  | x :: y :: rest, s, hnd => by
      rw [List.cons_append, List.nodup_cons] at hnd
      have hxa : x ≠ a := fun h => hnd.1 (by simp [h])
      simp only [List.cons_append, nextInList, if_neg hxa]
      exact nextInList_of_append_cons_cons (p := y :: rest) hnd.2

private theorem phase3_chain_suf {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    (win : Fin φ.clauses.length → Fin 3) (v : Fin φ.numVars) (pol : Bool) :
    ∀ (suf pref : List (Fin φ.clauses.length × Fin 3)) (o : Fin φ.clauses.length × Fin 3)
      (_hsplit : pref ++ o :: suf = litOccs φ v pol)
      {μ : Matching (IndepV φ k)} (_hacc : IsAcceptable (indepGraph φ hk) μ)
      (_h0 : μ.val (vSp o.1 o.2 .v0) = vSp o.1 o.2 .v0)
      (_h1 : μ.val (vSp o.1 o.2 .v1) = vSp o.1 o.2 .v1)
      (_h2 : μ.val (vSp o.1 o.2 .v2) = vSp o.1 o.2 .v3)
      (_h4 : μ.val (vSp o.1 o.2 .v4) = vSp o.1 o.2 .v5)
      (_hrest : ∀ u ∈ suf, SpInitAt φ k μ u.1 u.2)
      (_hcl : ∀ c, (c, win c) ∈ o :: suf → ClInitAt φ k μ c),
    ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧
      (∀ u ∈ o :: suf, SpTgtAt φ k μ' u.1 u.2) ∧
      (∀ c, (c, win c) ∈ o :: suf → ClTrigAt φ k μ' c (win c)) ∧
      ∀ x, (∀ u ∈ o :: suf, ∀ r : SpRole, x ≠ vSp u.1 u.2 r) →
        (∀ c, (c, win c) ∈ o :: suf → ∀ isY j, x ≠ vCl c isY j) →
        μ'.val x = μ.val x
  | suf, pref, o, hsplit, μ, hacc, h0, h1, h2, h4, hrest, hcl => by
      have hndL : (pref ++ o :: suf).Nodup := hsplit ▸ nodup_litOccs φ v pol
      have hndS : (o :: suf).Nodup := (List.nodup_append.mp hndL).2.1
      rw [List.nodup_cons] at hndS
      rcases hndS with ⟨ho_not, _⟩
      -- Step 1: handle (v0, v5), optional (v4, clX), and (v3, v4)
      have hstep1 : ∃ μ₁, KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ₁ ∧
          μ₁.val (vSp o.1 o.2 .v0) = vSp o.1 o.2 .v5 ∧
          μ₁.val (vSp o.1 o.2 .v3) = vSp o.1 o.2 .v4 ∧
          μ₁.val (vSp o.1 o.2 .v1) = vSp o.1 o.2 .v1 ∧
          μ₁.val (vSp o.1 o.2 .v2) = vSp o.1 o.2 .v2 ∧
          (o.2 = win o.1 → ClTrigAt φ k μ₁ o.1 (win o.1)) ∧
          ∀ x, (∀ r : SpRole, x ≠ vSp o.1 o.2 r) →
            (o.2 = win o.1 → ∀ isY, x ≠ vCl o.1 isY o.2) → μ₁.val x = μ.val x := by
        by_cases hw : o.2 = win o.1
        · have hci : ClInitAt φ k μ o.1 := hcl o.1 (by simp [← hw])
          obtain ⟨μ₁, hr₁, h1_0, h1_3, h1_2, h1_X, h1_Y, hoth₁⟩ :=
            sp_active_v4_clause hacc o.1 o.2 h0 h2 h4 (hci o.2)
          refine ⟨μ₁, hr₁, h1_0, h1_3, ?_, h1_2, ?_, ?_⟩
          · rw [hoth₁ _ (by simp [vSp]) (by simp [vSp]) (by simp [vSp]) (by simp [vSp])
              (by simp [vSp]) (by simp [vSp, vCl]) (by simp [vSp, vCl])]; exact h1
          · intro _; rw [← hw]
            refine ⟨h1_X, h1_Y, fun j hj => ?_⟩
            rw [hoth₁ _ (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, vSp])
              (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, hj]) (by simp [vCl])]
            exact hci j
          · intro x hxs hxc
            exact hoth₁ x (hxs .v0) (hxs .v2) (hxs .v3) (hxs .v4) (hxs .v5)
              (hxc hw false) (hxc hw true)
        · obtain ⟨μ₁, hr₁, h1_0, h1_3, h1_2, hoth₁⟩ :=
            sp_active_v4_noClause hacc o.1 o.2 h0 h2 h4
          refine ⟨μ₁, hr₁, h1_0, h1_3, ?_, h1_2, fun h => absurd h hw, ?_⟩
          · rw [hoth₁ _ (by simp [vSp]) (by simp [vSp]) (by simp [vSp]) (by simp [vSp])
              (by simp [vSp])]; exact h1
          · intro x hxs _
            exact hoth₁ x (hxs .v0) (hxs .v2) (hxs .v3) (hxs .v4) (hxs .v5)
      obtain ⟨μ₁, hr₁, h1_0, h1_3, h1_1, h1_2, h1_cl, hoth₁⟩ := hstep1
      have hacc₁ := kReachable_isAcceptable hacc hr₁
      cases suf with
      | nil =>
          obtain ⟨μ₂, hr₂, h2_1, hoth₂⟩ := sp_active_v1_none hacc₁ o.1 o.2 h1_1 h1_2
          refine ⟨μ₂, hr₁.trans hr₂, ?_, ?_, ?_⟩
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            exact ⟨by rw [hoth₂ _ (by simp [vSp]) (by simp [vSp])]; exact h1_0, h2_1,
              by rw [hoth₂ _ (by simp [vSp]) (by simp [vSp])]; exact h1_3⟩
          · intro c hc; simp only [List.mem_singleton] at hc
            have h1c := congrArg Prod.fst hc; have h2c := congrArg Prod.snd hc
            dsimp only at h1c h2c; subst h1c
            have htr := h1_cl h2c.symm
            exact ⟨by rw [hoth₂ _ (by simp [vCl, vSp]) (by simp [vCl, vSp])]; exact htr.1,
              by rw [hoth₂ _ (by simp [vCl, vSp]) (by simp [vCl, vSp])]; exact htr.2.1,
              fun j hj => by rw [hoth₂ _ (by simp [vCl, vSp]) (by simp [vCl, vSp])]; exact htr.2.2 j hj⟩
          · intro x hxs hxc
            rw [hoth₂ x (hxs o (by simp) .v1) (hxs o (by simp) .v2)]
            exact hoth₁ x (hxs o (by simp)) (fun hw isY => hxc o.1 (by simp [← hw]) isY o.2)
      | cons o' rest =>
          have ho_mem : o ∈ litOccs φ v pol := by rw [← hsplit]; simp
          have ho_lit : φ.clauses[o.1] o.2 = (v, pol) := (mem_litOccs φ v pol o).1 ho_mem
          have hnx : nextInChain φ o = some o' := by
            unfold nextInChain; dsimp only; rw [ho_lit]; dsimp only; rw [← hsplit]
            exact nextInList_of_append_cons_cons hndL
          have hne_oo' : o' ≠ o := fun h => ho_not (by simp [h])
          have h1_o' : SpInitAt φ k μ₁ o'.1 o'.2 := by
            have h0' := hrest o' (by simp)
            have heq : ∀ r, μ₁.val (vSp o'.1 o'.2 r) = μ.val (vSp o'.1 o'.2 r) := fun r =>
              hoth₁ _ (fun r' h => by
                apply hne_oo'; injection h with h; injection h with h; injection h with h
                exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
                (fun _ _ h => by cases h)
            exact ⟨by rw [heq]; exact h0'.1, by rw [heq]; exact h0'.2.1, by rw [heq]; exact h0'.2.2⟩
          obtain ⟨μ₂, hr₂, h2_1, h2_0', h2_1', hoth₂⟩ :=
            sp_active_v1_some hacc₁ o.1 o'.1 o.2 o'.2 hnx h1_1 h1_2 h1_o'.1
          have hacc₂ := kReachable_isAcceptable hacc₁ hr₂
          have hsplit' : (pref ++ [o]) ++ o' :: rest = litOccs φ v pol := by
            simpa [List.append_assoc] using hsplit
          have h2_2' : μ₂.val (vSp o'.1 o'.2 .v2) = vSp o'.1 o'.2 .v3 := by
            rw [hoth₂ _ (by simp [vSp]) (fun h => hne_oo' (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)) (by simp [vSp]) (by simp [vSp])]; exact h1_o'.2.1
          have h2_4' : μ₂.val (vSp o'.1 o'.2 .v4) = vSp o'.1 o'.2 .v5 := by
            rw [hoth₂ _ (by simp [vSp]) (by simp [vSp]) (by simp [vSp]) (by simp [vSp])]; exact h1_o'.2.2
          have h2_rest : ∀ u ∈ rest, SpInitAt φ k μ₂ u.1 u.2 := by
            intro u hu
            have hne_uo : u ≠ o := fun h => ho_not (List.mem_cons_of_mem o' (h ▸ hu))
            have hne_uo' : u ≠ o' := by
              have hnd' := (List.nodup_cons.mp (List.nodup_append.mp hndL).2.1).2
              exact fun h => (List.nodup_cons.mp hnd').1 (h ▸ hu)
            have heq : ∀ r, μ₂.val (vSp u.1 u.2 r) = μ.val (vSp u.1 u.2 r) := fun r => by
              rw [hoth₂ _
                (fun h => hne_uo (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
                (fun h => hne_uo (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
                (fun h => hne_uo' (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
                (fun h => hne_uo' (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))]
              exact hoth₁ _ (fun _ h => hne_uo (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
                (fun _ _ h => by cases h)
            have hr0 := hrest u (by simp [hu])
            exact ⟨by rw [heq]; exact hr0.1, by rw [heq]; exact hr0.2.1, by rw [heq]; exact hr0.2.2⟩
          have h2_cl : ∀ c, (c, win c) ∈ o' :: rest → ClInitAt φ k μ₂ c := by
            intro c hc j
            have hne_co : (c, win c) ≠ o := fun h => ho_not (h ▸ hc)
            rw [hoth₂ _ (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, vSp])]
            rw [hoth₁ _ (fun _ h => by cases h) (fun hw isY h => by
              injection h with h; injection h with h; injection h with h
              have hc1 : c = o.1 := (Prod.mk.inj h).1
              exact hne_co (Prod.ext hc1 (by rw [hc1, ← hw])))]
            exact hcl c (List.mem_cons_of_mem o hc) j
          obtain ⟨μ₃, hr₃, h3_sp, h3_cl, hoth₃⟩ :=
            phase3_chain_suf win v pol rest (pref ++ [o]) o' hsplit' hacc₂ h2_0' h2_1' h2_2' h2_4' h2_rest h2_cl
          refine ⟨μ₃, (hr₁.trans hr₂).trans hr₃, ?_, ?_, ?_⟩
          · intro u hu
            rcases List.mem_cons.mp hu with huo | hu'
            · rw [huo]
              have heq : ∀ r, μ₃.val (vSp o.1 o.2 r) = μ₂.val (vSp o.1 o.2 r) := fun r =>
                hoth₃ _ (fun u' hu' _ h => ho_not (by
                  have : o = u' := by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
                  rwa [this])) (fun _ _ _ _ h => by cases h)
              exact ⟨by rw [heq, hoth₂ _ (by simp [vSp]) (by simp [vSp]) (fun h => hne_oo'.symm (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)) (by simp [vSp])]; exact h1_0,
                by rw [heq]; exact h2_1,
                by rw [heq, hoth₂ _ (by simp [vSp]) (by simp [vSp]) (by simp [vSp]) (by simp [vSp])]; exact h1_3⟩
            · exact h3_sp u hu'
          · intro c hc
            rcases List.mem_cons.mp hc with heq_co | hc'
            · have h1c := congrArg Prod.fst heq_co; have h2c := congrArg Prod.snd heq_co
              dsimp only at h1c h2c; subst h1c
              have htr := h1_cl h2c.symm
              have heq : ∀ isY j, μ₃.val (vCl o.1 isY j) = μ₁.val (vCl o.1 isY j) := fun isY j => by
                rw [hoth₃ _ (fun _ _ _ h => by cases h) (fun c' hc' _ _ h => by
                  injection h with h; injection h with h; injection h with h
                  have : o.1 = c' := (Prod.mk.inj h).1
                  exact ho_not (by rw [← heq_co, this]; exact hc'))]
                exact hoth₂ _ (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, vSp]) (by simp [vCl, vSp])
              exact ⟨by rw [heq]; exact htr.1, by rw [heq]; exact htr.2.1,
                fun j hj => by rw [heq]; exact htr.2.2 j hj⟩
            · exact h3_cl c hc'
          · intro x hxs hxc
            rw [hoth₃ x (fun u hu => hxs u (List.mem_cons_of_mem o hu))
              (fun c hc => hxc c (List.mem_cons_of_mem o hc))]
            rw [hoth₂ x (hxs o (by simp) .v1) (hxs o (by simp) .v2)
              (hxs o' (by simp) .v0) (hxs o' (by simp) .v1)]
            exact hoth₁ x (hxs o (by simp)) (fun hw isY => hxc o.1 (by simp [← hw]) isY o.2)

private theorem phase3_reach {φ : Formula} {k : ℕ} {hk : 2 ≤ k}
    (α : Fin φ.numVars → Bool) (win : Fin φ.clauses.length → Fin 3)
    (hwin : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (win c)).1 = (φ.clauses[c] (win c)).2)
    {μ₂ : Matching (IndepV φ k)} (hacc₂ : IsAcceptable (indepGraph φ hk) μ₂)
    (hpad₂ : PadsOK φ k μ₂) (hvar₂ : ∀ v, VarP1At φ k μ₂ α v)
    (hsp₂ : ∀ c j, if α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2
      then SpTgtAt φ k μ₂ c j else SpInitAt φ k μ₂ c j)
    (hcl₂ : ∀ c, ClInitAt φ k μ₂ c) :
    ∃ μ₃, KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ₂ μ₃ ∧
      PadsOK φ k μ₃ ∧ (∀ v, VarTgtAt φ k μ₃ v) ∧
      (∀ c j, SpTgtAt φ k μ₃ c j) ∧ (∀ c, ClTrigAt φ k μ₃ c (win c)) := by
  let P : List (Fin φ.numVars) → Matching (IndepV φ k) → Prop := fun done μ =>
    PadsOK φ k μ ∧
    (∀ v, if v ∈ done then VarTgtAt φ k μ v else VarP1At φ k μ α v) ∧
    (∀ c j, if α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ done
      then SpTgtAt φ k μ c j else SpInitAt φ k μ c j) ∧
    (∀ c, if (φ.clauses[c] (win c)).1 ∈ done then ClTrigAt φ k μ c (win c) else ClInitAt φ k μ c)
  have hstep : ∀ v done μ, v ∉ done → IsAcceptable (indepGraph φ hk) μ → P done μ →
      ∃ μ', KReachable (indepGraph φ hk) (indepProfile φ hk).rank k μ μ' ∧ P (v :: done) μ' := by
    intro v done μ hnot hacc ⟨hpad, hvar, hsp, hcl⟩
    have hv1 : VarP1At φ k μ α v := by simpa [hnot] using hvar v
    cases hL : litOccs φ v (α v) with
    | nil =>
        obtain ⟨μ', hr, hlkT, hoth⟩ := var_chain_start_none hacc v (α v) hv1.2.1 hv1.2.2
        have hno_occ : ∀ (c : Fin φ.clauses.length) (j : Fin 3), φ.clauses[c] j ≠ (v, α v) := fun c j heq => by
          have : (c, j) ∈ litOccs φ v (α v) := (mem_litOccs φ v (α v) (c, j)).2 heq
          rw [hL] at this; simp at this
        refine ⟨μ', hr, ?_, ?_, ?_, ?_⟩
        · intro u i; rw [hoth _ (by simp [vPadA, vVar]) (by simp [vPadA, vVar])]; exact hpad u i
        · intro w
          by_cases hw : w = v
          · rw [hw]; simp only [List.mem_cons, true_or, ite_true]; intro pol
            by_cases hp : pol = α v
            · subst hp; exact hlkT
            · have hne : pol = !α v := by revert hp; cases pol <;> cases α v <;> decide
              rw [hne, hoth _ (by simp [vVar]) (by simp [vVar])]; exact hv1.1
          · simp only [List.mem_cons, hw, false_or]
            have heq : ∀ p s, μ'.val (vVar w p s) = μ.val (vVar w p s) := fun p s =>
              hoth _ (by simp [vVar, hw]) (by simp [vVar, hw])
            split_ifs with hmem
            · have h0 := hvar w; simp only [hmem, ite_true] at h0; intro pol; rw [heq]; exact h0 pol
            · have h0 := hvar w; simp only [hmem, ite_false] at h0
              exact ⟨by rw [heq]; exact h0.1, by rw [heq]; exact h0.2.1, by rw [heq]; exact h0.2.2⟩
        · intro c j
          have hne_v : (φ.clauses[c] j).1 = v → α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := by
            intro h1 h2; apply hno_occ c j
            exact Prod.ext h1 (by rw [← h2, h1])
          have hiff : (α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ v :: done) ↔
              (α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ done) := by
            simp only [List.mem_cons]; constructor
            · rintro (h | rfl | h); exact Or.inl h; exact Or.inl (hne_v rfl); exact Or.inr h
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
          have heq : ∀ r, μ'.val (vSp c j r) = μ.val (vSp c j r) :=
            fun r => hoth _ (by simp [vSp, vVar]) (by simp [vSp, vVar])
          have hs := hsp c j
          simp only [hiff]
          split_ifs with hc <;> simp only [hc, ite_true, ite_false] at hs
          · exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
          · exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
        · intro c
          have hne_cv : (φ.clauses[c] (win c)).1 ≠ v := fun h1 =>
            hno_occ c (win c) (Prod.ext h1 (by rw [← hwin c, h1]))
          simp only [List.mem_cons, hne_cv, false_or]
          have heq : ∀ isY j, μ'.val (vCl c isY j) = μ.val (vCl c isY j) :=
            fun isY j => hoth _ (by simp [vCl, vVar]) (by simp [vCl, vVar])
          have hc0 := hcl c
          split_ifs with hmem <;> simp only [hmem, ite_true, ite_false] at hc0
          · exact ⟨by rw [heq]; exact hc0.1, by rw [heq]; exact hc0.2.1,
              fun j hj => by rw [heq]; exact hc0.2.2 j hj⟩
          · intro j; rw [heq]; exact hc0 j
    | cons o₀ rest =>
        have hfo : firstOcc φ v (α v) = some o₀ := by simp [firstOcc, hL]
        have hmem_lit : ∀ u ∈ o₀ :: rest, φ.clauses[u.1] u.2 = (v, α v) :=
          fun u hu => (mem_litOccs φ v (α v) u).1 (hL ▸ hu)
        have hsp_init : ∀ u ∈ o₀ :: rest, SpInitAt φ k μ u.1 u.2 := by
          intro u hu
          have hlit := hmem_lit u hu
          have hs := hsp u.1 u.2
          have hcond : ¬ (α (φ.clauses[u.1] u.2).1 ≠ (φ.clauses[u.1] u.2).2 ∨
              (φ.clauses[u.1] u.2).1 ∈ done) := by
            rw [hlit]; simp [hnot]
          simp only [hcond, ite_false] at hs; exact hs
        have ho0_init := hsp_init o₀ (by simp)
        obtain ⟨μ₁, hr₁, h1_lkT, h1_0, h1_1, hoth₁⟩ :=
          var_chain_start_some hacc v (α v) o₀.1 o₀.2 hfo hv1.2.1 hv1.2.2 ho0_init.1
        have hacc₁ := kReachable_isAcceptable hacc hr₁
        have hndL : (o₀ :: rest).Nodup := hL ▸ nodup_litOccs φ v (α v)
        have ho0_not : o₀ ∉ rest := (List.nodup_cons.mp hndL).1
        have h1_2 : μ₁.val (vSp o₀.1 o₀.2 .v2) = vSp o₀.1 o₀.2 .v3 := by
          rw [hoth₁ _ (by simp [vSp, vVar]) (by simp [vSp, vVar]) (by simp [vSp]) (by simp [vSp])]
          exact ho0_init.2.1
        have h1_4 : μ₁.val (vSp o₀.1 o₀.2 .v4) = vSp o₀.1 o₀.2 .v5 := by
          rw [hoth₁ _ (by simp [vSp, vVar]) (by simp [vSp, vVar]) (by simp [vSp]) (by simp [vSp])]
          exact ho0_init.2.2
        have h1_rest : ∀ u ∈ rest, SpInitAt φ k μ₁ u.1 u.2 := by
          intro u hu
          have hne : u ≠ o₀ := fun h => ho0_not (h ▸ hu)
          have heq : ∀ r, μ₁.val (vSp u.1 u.2 r) = μ.val (vSp u.1 u.2 r) := fun r =>
            hoth₁ _ (by simp [vSp, vVar]) (by simp [vSp, vVar])
              (fun h => hne (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
              (fun h => hne (by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
          have hi := hsp_init u (List.mem_cons_of_mem o₀ hu)
          exact ⟨by rw [heq]; exact hi.1, by rw [heq]; exact hi.2.1, by rw [heq]; exact hi.2.2⟩
        have h1_cl : ∀ c, (c, win c) ∈ o₀ :: rest → ClInitAt φ k μ₁ c := by
          intro c hc j
          have hlit := hmem_lit (c, win c) hc
          have hci : ClInitAt φ k μ c := by
            have := hcl c; rw [hlit] at this; simpa [hnot] using this
          rw [hoth₁ _ (by simp [vCl, vVar]) (by simp [vCl, vVar]) (by simp [vCl, vSp]) (by simp [vCl, vSp])]
          exact hci j
        obtain ⟨μ₂, hr₂, h2_sp, h2_cl, hoth₂⟩ :=
          phase3_chain_suf win v (α v) rest [] o₀ (by simp [hL]) hacc₁ h1_0 h1_1 h1_2 h1_4 h1_rest h1_cl
        refine ⟨μ₂, hr₁.trans hr₂, ?_, ?_, ?_, ?_⟩
        · intro u i
          rw [hoth₂ _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)]
          rw [hoth₁ _ (by simp [vPadA, vVar]) (by simp [vPadA, vVar]) (by simp [vPadA, vSp]) (by simp [vPadA, vSp])]
          exact hpad u i
        · intro w
          have h2_var : ∀ p s, μ₂.val (vVar w p s) = μ₁.val (vVar w p s) := fun p s =>
            hoth₂ _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
          by_cases hw : w = v
          · rw [hw]; simp only [List.mem_cons, true_or, ite_true]; intro pol
            rw [← hw, h2_var, hw]
            by_cases hp : pol = α v
            · subst hp; exact h1_lkT
            · have hne : pol = !α v := by revert hp; cases pol <;> cases α v <;> decide
              rw [hne, hoth₁ _ (by simp [vVar]) (by simp [vVar]) (by simp [vVar, vSp]) (by simp [vVar, vSp])]
              exact hv1.1
          · simp only [List.mem_cons, hw, false_or]
            have heq : ∀ p s, μ₂.val (vVar w p s) = μ.val (vVar w p s) := fun p s => by
              rw [h2_var, hoth₁ _ (by simp [vVar, hw]) (by simp [vVar, hw]) (by simp [vVar, vSp]) (by simp [vVar, vSp])]
            split_ifs with hmem
            · have h0 := hvar w; simp only [hmem, ite_true] at h0; intro pol; rw [heq]; exact h0 pol
            · have h0 := hvar w; simp only [hmem, ite_false] at h0
              exact ⟨by rw [heq]; exact h0.1, by rw [heq]; exact h0.2.1, by rw [heq]; exact h0.2.2⟩
        · intro c j
          by_cases hmem : (c, j) ∈ o₀ :: rest
          · have hlit := hmem_lit (c, j) hmem
            have hcond : α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ v :: done := by
              rw [hlit]; right; simp
            simp only [hcond, ite_true]
            exact h2_sp (c, j) hmem
          · have hne_lit : φ.clauses[c] j ≠ (v, α v) := fun heq =>
              hmem (by rw [← hL]; exact (mem_litOccs φ v (α v) (c, j)).2 heq)
            have hne_v : (φ.clauses[c] j).1 = v → α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 := by
              intro h1 h2; exact hne_lit (Prod.ext h1 (by rw [← h2, h1]))
            have hiff : (α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ v :: done) ↔
                (α (φ.clauses[c] j).1 ≠ (φ.clauses[c] j).2 ∨ (φ.clauses[c] j).1 ∈ done) := by
              simp only [List.mem_cons]; constructor
              · rintro (h | rfl | h); exact Or.inl h; exact Or.inl (hne_v rfl); exact Or.inr h
              · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            have heq : ∀ r, μ₂.val (vSp c j r) = μ.val (vSp c j r) := fun r => by
              rw [hoth₂ _ (fun u hu _ h => hmem (by
                have : (c, j) = u := by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
                rwa [this])) (fun _ _ _ _ h => by cases h)]
              exact hoth₁ _ (by simp [vSp, vVar]) (by simp [vSp, vVar])
                (fun h => hmem (by
                  have : (c, j) = o₀ := by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
                  simp [this]))
                (fun h => hmem (by
                  have : (c, j) = o₀ := by injection h with h; injection h with h; injection h with h; exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
                  simp [this]))
            have hs := hsp c j
            simp only [hiff]
            split_ifs with hc <;> simp only [hc, ite_true, ite_false] at hs
            · exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
            · exact ⟨by rw [heq]; exact hs.1, by rw [heq]; exact hs.2.1, by rw [heq]; exact hs.2.2⟩
        · intro c
          by_cases hc : (φ.clauses[c] (win c)).1 = v
          · have hmem : (c, win c) ∈ o₀ :: rest := by
              rw [← hL]; exact (mem_litOccs φ v (α v) (c, win c)).2 (Prod.ext hc (by rw [← hwin c, hc]))
            simp only [List.mem_cons, hc, true_or, ite_true]
            exact h2_cl c hmem
          · simp only [List.mem_cons, hc, false_or]
            have hnot_c : (c, win c) ∉ o₀ :: rest := fun hm =>
              hc (congrArg Prod.fst (hmem_lit (c, win c) hm))
            have heq : ∀ isY j, μ₂.val (vCl c isY j) = μ.val (vCl c isY j) := fun isY j => by
              rw [hoth₂ _ (fun _ _ _ h => by cases h) (fun c' hc' _ _ h => by
                injection h with h; injection h with h; injection h with h
                have : c = c' := (Prod.mk.inj h).1
                exact hnot_c (this ▸ hc'))]
              exact hoth₁ _ (by simp [vCl, vVar]) (by simp [vCl, vVar]) (by simp [vCl, vSp]) (by simp [vCl, vSp])
            have hc0 := hcl c
            split_ifs with hmem <;> simp only [hmem, ite_true, ite_false] at hc0
            · exact ⟨by rw [heq]; exact hc0.1, by rw [heq]; exact hc0.2.1,
                fun j hj => by rw [heq]; exact hc0.2.2 j hj⟩
            · intro j; rw [heq]; exact hc0 j
  have h0 : P [] μ₂ := ⟨hpad₂, fun v => by simpa using hvar₂ v,
    fun c j => by simpa using hsp₂ c j, fun c => by simpa using hcl₂ c⟩
  obtain ⟨μ₃, hr, hpad, hvar, hsp, hcl⟩ :=
    fold_nodup P hstep (List.nodup_finRange φ.numVars) hacc₂ h0
  refine ⟨μ₃, hr, hpad, fun v => ?_, fun c j => ?_, fun c => ?_⟩
  · have := hvar v; simpa [List.mem_finRange] using this
  · have := hsp c j; simpa [List.mem_finRange] using this
  · have := hcl c; simpa [List.mem_finRange] using this

/-- Completeness: if `φ` is satisfiable, then `μ*` is `k`-reachable from `μ₀` in
`indepProfile φ hk`. -/
theorem indep2k_complete (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (hsat : φ.Satisfiable) :
    KReachable (indepGraph φ hk) (indepProfile φ hk).rank k
      (indepStart φ k) (indepTarget φ k) := by
  classical
  rcases hsat with ⟨α, hα⟩
  choose win hwin using hα
  obtain ⟨μ₁, hr₁, hpad₁, hvar₁, hsp₁, hcl₁⟩ := phase1_reach φ hk α
  have hacc₁ := kReachable_isAcceptable (indepStart_isAcceptable φ hk) hr₁
  obtain ⟨μ₂, hr₂, hpad₂, hvar₂, hsp₂, hcl₂⟩ := phase2_reach α hacc₁ hpad₁ hvar₁ hsp₁ hcl₁
  have hacc₂ := kReachable_isAcceptable hacc₁ hr₂
  obtain ⟨μ₃, hr₃, hpad₃, hvar₃, hsp₃, hcl₃⟩ :=
    phase3_reach α win hwin hacc₂ hpad₂ hvar₂ hsp₂ hcl₂
  have hacc₃ := kReachable_isAcceptable hacc₂ hr₃
  have hr₄ := phase4_reach win hacc₃ hpad₃ hvar₃ hsp₃ hcl₃
  exact ((hr₁.trans hr₂).trans hr₃).trans hr₄

end Roommates.Convergence.ReachTargetIndep2k
