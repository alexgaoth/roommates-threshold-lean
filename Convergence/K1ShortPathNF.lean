import Convergence.BipartiteK1TargetCore

/-!
# Submatching preservation and length-non-increasing normal form for `k = 1` dynamics

Provides `submatching_preservation_skip`, `submatching_preservation_exec`, and `k1_normal_form`:
every `k = 1` blocking-pair sequence of length `L` between acceptable matchings on any finite graph
(bipartite or non-bipartite, with any acceptable target `μ`, stable or not) can be reorganized into
at most `L` steps (`h₁ + h₂ ≤ L`) with no two-single moves in Phase 1 (ending at a submatching `S`
of `μ`) and only two-single moves in Phase 2.

Limits:
- Specific to `k = 1`: `phase2_twoSingle_of_isSubmatching` fails for `k ≥ 2` (for example on `K₂`
  with `S = empty` and `μ = {(0, 1)}`).
- Independent of the bipartite one-sided degree-2 theorems in `Convergence.K1ShortPathDeg2LCore`,
  `Convergence.K1ShortPathDeg2LStep`, and `Convergence.K1ShortPath`.
-/

namespace Roommates.Convergence.K1ShortPath

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section NormalForm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Matched vertices of a matching `M`. -/
def matchedVerts (M : Matching α) : Finset α :=
  Finset.univ.filter (fun x => M.val x ≠ x)

/-- Matched-vertex count identity under `blockingMove M hij hneq`. -/
theorem matchedVerts_blockingMove_card (M : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : M.val i ≠ j) :
    (matchedVerts (blockingMove M hij hneq)).card +
      (if M.val i ≠ i then 2 else 0) + (if M.val j ≠ j then 2 else 0) =
    (matchedVerts M).card + 2 := by
  set M' := blockingMove M hij hneq
  have hinv := M.2
  have hneq' : M.val j ≠ i := fun h => hneq (by rw [← h, hinv])
  have hmi_ne_j : M.val i ≠ j := hneq
  have hmj_ne_i : M.val j ≠ i := hneq'
  have hmi_ne_mj : M.val i ≠ M.val j := fun h => hij (M.val.injective h)
  have hpair : ∀ x : α,
      (if M'.val x ≠ x then 1 else 0) +
        (if x = i ∧ M.val i ≠ i then 1 else 0) +
        (if x = M.val i ∧ M.val i ≠ i then 1 else 0) +
        (if x = j ∧ M.val j ≠ j then 1 else 0) +
        (if x = M.val j ∧ M.val j ≠ j then 1 else 0) =
      (if M.val x ≠ x then 1 else 0) +
        (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      have hM'i : M'.val x ≠ x := by rw [blockingMove_apply_left]; exact hij.symm
      by_cases hmi : M.val x = x
      · simp [hM'i, hij, hmi, hmj_ne_i.symm]
      · have hne : x ≠ M.val x := fun h => hmi h.symm
        simp [hM'i, hij, hmi, hne, hmj_ne_i.symm]
    by_cases hxj : x = j
    · subst hxj
      have hM'j : M'.val x ≠ x := by rw [blockingMove_apply_right]; exact hij
      by_cases hmj : M.val x = x
      · simp [hM'j, hij.symm, hmj, hmi_ne_j.symm]
      · have hne : x ≠ M.val x := fun h => hmj h.symm
        simp [hM'j, hij.symm, hmj, hne, hmi_ne_j.symm]
    by_cases hxmi : x = M.val i
    · subst hxmi
      have hmi : M.val i ≠ i := hxi
      have hM'x : M'.val (M.val i) = M.val i := by
        simp [M', blockingMove, blockingMoveFun, hxi, hxj]
      have hMx : M.val (M.val i) ≠ M.val i := by rw [hinv]; exact hmi.symm
      simp [hM'x, hxi, hxj, hMx, hmi_ne_mj]
    by_cases hxmj : x = M.val j
    · subst hxmj
      have hmj : M.val j ≠ j := hxj
      have hM'x : M'.val (M.val j) = M.val j := by
        simp [M', blockingMove, blockingMoveFun, hxi, hxj]
      have hMx : M.val (M.val j) ≠ M.val j := by rw [hinv]; exact hmj.symm
      simp [hM'x, hxi, hxj, hMx, hmi_ne_mj.symm]
    · have hM'x : M'.val x = M.val x :=
        blockingMove_apply_other M hij hneq hxi hxj hxmi hxmj
      simp [hM'x, hxi, hxj, hxmi, hxmj]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset α)) rfl (fun x _ => hpair x)
  simp only [Finset.sum_add_distrib] at hsum
  have hcard_f : ∀ (P : α → Prop) [DecidablePred P],
      (∑ x : α, if P x then (1 : ℕ) else 0) = (Finset.univ.filter P).card := fun P _ => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsing : ∀ a : α, (∑ x : α, if x = a then (1 : ℕ) else 0) = 1 := fun a => by
    rw [hcard_f, Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.card_singleton]
  have hsingc : ∀ (a : α) (q : Prop) [Decidable q],
      (∑ x : α, if x = a ∧ q then (1 : ℕ) else 0) = if q then 1 else 0 := fun a q _ => by
    by_cases hq : q
    · simp only [hq, and_true, ↓reduceIte]; exact hsing a
    · simp [hq]
  rw [hsingc, hsingc, hsingc, hsingc, hsing, hsing, hcard_f, hcard_f] at hsum
  change (matchedVerts M').card + _ + _ + _ + _ = (matchedVerts M).card + 1 + 1 at hsum
  split_ifs at hsum ⊢ <;> omega

/-- Submatching preservation, skip branch: if both endpoints of the move are single in `S`,
then `S` remains a submatching of `M'` and `|matched M'| - |matched S|` rises by at most `2`. -/
theorem submatching_preservation_skip {S M : Matching α} (hsub : IsSubmatching S M)
    {i j : α} (hij : i ≠ j) (hneq : M.val i ≠ j)
    (hsi : S.val i = i) (hsj : S.val j = j) :
    IsSubmatching S (blockingMove M hij hneq) ∧
      (matchedVerts (blockingMove M hij hneq)).card ≤ (matchedVerts M).card + 2 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxM : S.val x = M.val x := hsub x hx
    have hxi : x ≠ i := fun h => hx (by rw [h, hsi])
    have hxj : x ≠ j := fun h => hx (by rw [h, hsj])
    have hxmi : x ≠ M.val i := by
      intro h
      have : M.val x = i := by rw [h, M.2]
      have : S.val x = i := hxM.trans this
      have : x = S.val i := by rw [← this, S.2]
      exact hxi (this.trans hsi)
    have hxmj : x ≠ M.val j := by
      intro h
      have : M.val x = j := by rw [h, M.2]
      have : S.val x = j := hxM.trans this
      have : x = S.val j := by rw [← this, S.2]
      exact hxj (this.trans hsj)
    rw [blockingMove_apply_other M hij hneq hxi hxj hxmi hxmj]
    exact hxM
  · have hcard := matchedVerts_blockingMove_card M hij hneq
    omega

/-- Submatching preservation, execute branch: for any submatching `S` of `M`, the same pair
`1`-blocks `S`, preserves `IsSubmatching`, and does not increase the matched-vertex gap
`|matched M| - |matched S|`. -/
theorem submatching_preservation_exec {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {S M : Matching α} (hM : IsAcceptable G M) (hsub : IsSubmatching S M)
    {i j : α} (hb : IsKBlockingPair G p.rank 1 M i j) :
    ∃ (hbS : IsKBlockingPair G p.rank 1 S i j),
      IsSubmatching (blockingMove S (G.ne_of_adj hbS.1) hbS.2.1)
        (blockingMove M (G.ne_of_adj hb.1) hb.2.1) ∧
      (matchedVerts (blockingMove M (G.ne_of_adj hb.1) hb.2.1)).card + (matchedVerts S).card ≤
      (matchedVerts M).card + (matchedVerts (blockingMove S (G.ne_of_adj hbS.1) hbS.2.1)).card := by
  have hij : i ≠ j := G.ne_of_adj hb.1
  have hSneq : S.val i ≠ j := by
    intro h
    have hne : S.val i ≠ i := by rw [h]; exact hij.symm
    exact hb.2.1 ((hsub i hne).symm.trans h)
  have hrank : ∀ x, p.rank x (M.val x) ≤ p.rank x (S.val x) := by
    intro x
    by_cases hx : S.val x = x
    · rw [hx]; exact rank_le_self_of_acc p hM x
    · rw [hsub x hx]
  have hbS : IsKBlockingPair G p.rank 1 S i j :=
    ⟨hb.1, hSneq, le_trans hb.2.2.1 (hrank i), le_trans hb.2.2.2 (hrank j)⟩
  refine ⟨hbS, ?_, ?_⟩
  · intro x hx
    by_cases hxi : x = i
    · subst hxi; simp
    by_cases hxj : x = j
    · subst hxj; simp
    by_cases hxsi : x = S.val i
    · subst hxsi
      exfalso; apply hx
      simp [blockingMove, blockingMoveFun, hxi, hxj]
    by_cases hxsj : x = S.val j
    · subst hxsj
      exfalso; apply hx
      simp [blockingMove, blockingMoveFun, hxi, hxj]
    · have hSx : (blockingMove S hij hSneq).val x = S.val x :=
        blockingMove_apply_other S hij hSneq hxi hxj hxsi hxsj
      rw [hSx] at hx ⊢
      have hxM : S.val x = M.val x := hsub x hx
      have hxmi : x ≠ M.val i := by
        intro h
        have h1 : S.val x = i := hxM.trans (by rw [h, M.2])
        exact hxsi (by rw [← h1, S.2])
      have hxmj : x ≠ M.val j := by
        intro h
        have h1 : S.val x = j := hxM.trans (by rw [h, M.2])
        exact hxsj (by rw [← h1, S.2])
      rw [blockingMove_apply_other M hij hb.2.1 hxi hxj hxmi hxmj]
      exact hxM
  · have hMcard := matchedVerts_blockingMove_card M hij hb.2.1
    have hScard := matchedVerts_blockingMove_card S hij hSneq
    have hi_imp : S.val i ≠ i → M.val i ≠ i := fun h => by rw [← hsub i h]; exact h
    have hj_imp : S.val j ≠ j → M.val j ≠ j := fun h => by rw [← hsub j h]; exact h
    split_ifs at hMcard hScard <;> first | omega | (exfalso; tauto)

/-- One non-two-single `k = 1` blocking step: at least one endpoint of the blocking pair is matched. -/
def NonTwoSingleStep (G : SimpleGraph α) (rank : α → α → ℕ) (M M' : Matching α) : Prop :=
  IsAcceptable G M ∧ ∃ (i j : α) (hb : IsKBlockingPair G rank 1 M i j),
    (M.val i ≠ i ∨ M.val j ≠ j) ∧ M' = blockingMove M (G.ne_of_adj hb.1) hb.2.1

/-- One two-single `k = 1` blocking step: both endpoints of the blocking pair are single. -/
def TwoSingleStep (G : SimpleGraph α) (rank : α → α → ℕ) (M M' : Matching α) : Prop :=
  IsAcceptable G M ∧ ∃ (i j : α) (hb : IsKBlockingPair G rank 1 M i j),
    (M.val i = i ∧ M.val j = j) ∧ M' = blockingMove M (G.ne_of_adj hb.1) hb.2.1

/-- Fixed-length reachability along a step relation `R`. -/
def ReachableInStep (R : Matching α → Matching α → Prop) (h : ℕ) (M M' : Matching α) : Prop :=
  ∃ σ : Fin (h + 1) → Matching α,
    (∀ t : Fin h, R (σ t.castSucc) (σ t.succ)) ∧ σ 0 = M ∧ σ (Fin.last h) = M'

omit [DecidableEq α] [Fintype α] in
theorem reachableInStep_refl {R : Matching α → Matching α → Prop} (M : Matching α) :
    ReachableInStep R 0 M M :=
  ⟨fun _ => M, fun t => Fin.elim0 t, rfl, rfl⟩

omit [DecidableEq α] [Fintype α] in
theorem reachableInStep_tail {R : Matching α → Matching α → Prop} {h : ℕ}
    {M₁ M₂ M₃ : Matching α} (hr : ReachableInStep R h M₁ M₂) (hs : R M₂ M₃) :
    ReachableInStep R (h + 1) M₁ M₃ := by
  rcases hr with ⟨σ, hstep, h0, hlast⟩
  refine ⟨Fin.snoc σ M₃, ?_, ?_, ?_⟩
  · intro t
    refine Fin.lastCases ?_ ?_ t
    · simpa [Fin.snoc_last, Fin.snoc_castSucc, hlast] using hs
    · intro i
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hstep i
  · simpa [Fin.snoc_castSucc] using h0
  · simp

omit [DecidableEq α] [Fintype α] in
theorem reachableInStep_head {R : Matching α → Matching α → Prop} {h : ℕ}
    {M₁ M₂ M₃ : Matching α} (hs : R M₁ M₂) (hr : ReachableInStep R h M₂ M₃) :
    ReachableInStep R (h + 1) M₁ M₃ := by
  rcases hr with ⟨σ, hstep, h0, hlast⟩
  refine ⟨Fin.cons M₁ σ, ?_, rfl, by simpa using hlast⟩
  intro t
  refine Fin.cases ?_ ?_ t
  · simpa [h0] using hs
  · intro i; simpa using hstep i

/-- Phase 2: any acceptable submatching `S` of an acceptable matching `μ` reaches `μ` by
exactly `((matchedVerts μ).card - (matchedVerts S).card) / 2` two-single `1`-blocking steps. -/
theorem phase2_twoSingle_of_isSubmatching {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {S μ : Matching α} (hS : IsAcceptable G S) (hμ : IsAcceptable G μ)
    (hsub : IsSubmatching S μ) :
    ∃ h₂ : ℕ, 2 * h₂ = (matchedVerts μ).card - (matchedVerts S).card ∧
      ReachableInStep (TwoSingleStep G p.rank) h₂ S μ := by
  have hle_sub : ∀ (M : Matching α), IsSubmatching M μ →
      (matchedVerts M).card ≤ (matchedVerts μ).card := by
    intro M hMsub
    apply Finset.card_le_card
    intro x hx
    simp only [matchedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← hMsub x hx]
  have hgen : ∀ (d : ℕ) (M : Matching α),
      (matchedVerts μ).card - (matchedVerts M).card = d →
      IsAcceptable G M → IsSubmatching M μ →
      ∃ h₂ : ℕ, 2 * h₂ = d ∧ ReachableInStep (TwoSingleStep G p.rank) h₂ M μ := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro M hd hM hMsub
      by_cases hEq : M = μ
      · subst hEq
        have hd0 : d = 0 := by omega
        exact ⟨0, by omega, reachableInStep_refl M⟩
      · have hex : ∃ i, M.val i ≠ μ.val i := by
          by_contra hall; push_neg at hall
          exact hEq (Subtype.ext (Equiv.ext hall))
        obtain ⟨i, hi⟩ := hex
        have hMi : M.val i = i := by
          by_contra hne; exact hi (hMsub i hne)
        set j := μ.val i
        have hij : i ≠ j := by
          intro h; exact hi (hMi.trans h)
        have hMj : M.val j = j := by
          by_contra hne
          have h1 : M.val j = μ.val j := hMsub j hne
          have h2 : μ.val j = i := μ.2 i
          have h3 : M.val i = j := by rw [← h1.trans h2, M.2]
          exact hij (hMi.symm.trans h3)
        have hadj : G.Adj i j := by
          rcases hμ i with h | h
          · exact False.elim (hij h.symm)
          · exact h
        have hMneq : M.val i ≠ j := by rw [hMi]; exact hij
        have hb : IsKBlockingPair G p.rank 1 M i j := by
          refine ⟨hadj, hMneq, ?_, ?_⟩
          · rw [hMi]; have := p.rank_lt_self hadj; omega
          · rw [hMj]; have := p.rank_lt_self hadj.symm; omega
        set M' := blockingMove M (G.ne_of_adj hb.1) hb.2.1
        have hstep : TwoSingleStep G p.rank M M' := ⟨hM, i, j, hb, ⟨hMi, hMj⟩, rfl⟩
        have hM'acc : IsAcceptable G M' := blockingMove_isAcceptable hM hb.1 hb.2.1
        have hM'sub : IsSubmatching M' μ := by
          intro x hx
          by_cases hxi : x = i
          · subst hxi; simp [M', j]
          by_cases hxj : x = j
          · subst hxj; simp [M', j, μ.2 i]
          · have h1 : M'.val x = M.val x :=
              blockingMove_apply_other M (G.ne_of_adj hb.1) hb.2.1 hxi hxj
                (by rwa [hMi]) (by rwa [hMj])
            rw [h1] at hx ⊢
            exact hMsub x hx
        have hcard := matchedVerts_blockingMove_card M (G.ne_of_adj hb.1) hb.2.1
        have hcard' : (matchedVerts M').card = (matchedVerts M).card + 2 := by
          rw [if_neg (not_not.mpr hMi), if_neg (not_not.mpr hMj)] at hcard
          change (matchedVerts M').card + 0 + 0 = (matchedVerts M).card + 2 at hcard
          omega
        have hle := hle_sub M hMsub
        have hle' := hle_sub M' hM'sub
        have hd2 : (matchedVerts μ).card - (matchedVerts M').card = d - 2 := by omega
        obtain ⟨h₂', hh₂', hreach'⟩ := ih (d - 2) (by omega) M' hd2 hM'acc hM'sub
        exact ⟨h₂' + 1, by omega, reachableInStep_head hstep hreach'⟩
  exact hgen ((matchedVerts μ).card - (matchedVerts S).card) S rfl hS hsub

/-- Length-non-increasing normal form for `k = 1` blocking dynamics on any finite graph and any acceptable
target `μ`: every `L`-step path splits into `h₁` non-two-single steps to a submatching `S` of `μ`
followed by `h₂` two-single steps from `S` to `μ`, with `h₁ + h₂ ≤ L`. -/
theorem k1_normal_form {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {L : ℕ} {μ₀ μ : Matching α}
    (hreach : KReachableIn G p.rank 1 L μ₀ μ) :
    ∃ (S : Matching α) (h₁ h₂ : ℕ),
      IsAcceptable G S ∧ IsSubmatching S μ ∧ h₁ + h₂ ≤ L ∧
      ReachableInStep (NonTwoSingleStep G p.rank) h₁ μ₀ S ∧
      ReachableInStep (TwoSingleStep G p.rank) h₂ S μ := by
  rcases hreach with ⟨σ, hdyn, h0, hlast⟩
  have hacc : ∀ r : Fin (L + 1), IsAcceptable G (σ r) := by
    intro r
    refine Fin.induction hdyn.1 (fun i _ => (hdyn.2 i).isAcceptable_right) r
  have hsub_le : ∀ (S M : Matching α), IsSubmatching S M →
      (matchedVerts S).card ≤ (matchedVerts M).card := by
    intro S M hsub
    apply Finset.card_le_card
    intro x hx
    simp only [matchedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [← hsub x hx]
  have hp1 : ∀ r : Fin (L + 1),
      ∃ (S : Matching α) (h₁ : ℕ),
        IsAcceptable G S ∧ IsSubmatching S (σ r) ∧
        2 * h₁ + ((matchedVerts (σ r)).card - (matchedVerts S).card) ≤ 2 * r.val ∧
        ReachableInStep (NonTwoSingleStep G p.rank) h₁ μ₀ S := by
    intro r
    refine Fin.induction ?_ ?_ r
    · refine ⟨μ₀, 0, h0 ▸ hdyn.1, fun _ _ => h0.symm ▸ rfl, ?_, reachableInStep_refl μ₀⟩
      rw [h0]; simp
    · intro t ih
      rcases ih with ⟨S, h₁, hSacc, hSsub, hbd, hpath⟩
      have hstep := hdyn.2 t
      rcases hstep with ⟨hMt, i, j, hb, hEq⟩
      by_cases hboth : S.val i = i ∧ S.val j = j
      · obtain ⟨hSsub', hMcard⟩ := submatching_preservation_skip hSsub (G.ne_of_adj hb.1) hb.2.1 hboth.1 hboth.2
        have hle1 := hsub_le S (σ t.castSucc) hSsub
        have hle2 := hsub_le S (σ t.succ) (hEq ▸ hSsub')
        refine ⟨S, h₁, hSacc, hEq ▸ hSsub', ?_, hpath⟩
        rw [hEq] at hle2 ⊢; simp only [Fin.val_succ, Fin.coe_castSucc] at hbd ⊢; omega
      · have hnotboth : S.val i ≠ i ∨ S.val j ≠ j := by tauto
        obtain ⟨hbS, hSsub', hgap⟩ := submatching_preservation_exec p hMt hSsub hb
        set S' := blockingMove S (G.ne_of_adj hbS.1) hbS.2.1
        have hS'acc : IsAcceptable G S' := blockingMove_isAcceptable hSacc hbS.1 hbS.2.1
        have hns : NonTwoSingleStep G p.rank S S' := ⟨hSacc, i, j, hbS, hnotboth, rfl⟩
        have hle1 := hsub_le S (σ t.castSucc) hSsub
        have hle2 := hsub_le S' (σ t.succ) (hEq ▸ hSsub')
        refine ⟨S', h₁ + 1, hS'acc, hEq ▸ hSsub', ?_, reachableInStep_tail hpath hns⟩
        rw [hEq] at hle2 ⊢; simp only [Fin.val_succ, Fin.coe_castSucc] at hbd ⊢; omega
  obtain ⟨S, h₁, hSacc, hSsub, hbd, hpath1⟩ := hp1 (Fin.last L)
  rw [hlast] at hSsub hbd
  have hμacc : IsAcceptable G μ := hlast ▸ hacc (Fin.last L)
  obtain ⟨h₂, hh₂, hpath2⟩ := phase2_twoSingle_of_isSubmatching p hSacc hμacc hSsub
  refine ⟨S, h₁, h₂, hSacc, hSsub, ?_, hpath1, hpath2⟩
  simp only [Fin.val_last] at hbd
  omega

end NormalForm

end Roommates.Convergence.K1ShortPath
