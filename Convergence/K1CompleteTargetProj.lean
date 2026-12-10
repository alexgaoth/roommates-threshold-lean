import Convergence.ReachTargetBipCompleteCore

/-!
# General `k = 1` Tail-Completion Projection for Bipartite Blocking-Pair Dynamics

For any finite bipartite strict preference-list system `pref` (`bipListGraph`, `bipListProfile`)
and any completion order `master` (`completeBipGraph`, `bipCompleteProfile`), the projection
`projInc` deleting all non-`pref` edges maps every complete `1`-blocking step to `0` or `1`
incomplete `1`-blocking steps, while every incomplete `1`-blocking step lifts directly.
Consequently, for all `bipListGraph`-acceptable matchings `μ₀, μ'`:
- `KReachable (completeBipGraph color) (bipCompleteProfile ...).rank 1 μ₀ μ' ↔`
  `KReachable (bipListGraph ...) (bipListProfile ...).rank 1 μ₀ μ'`;
- for any perfect `bipListGraph`-acceptable matching `μ`, `1`-stability is equivalent as well.
-/

namespace Roommates.Convergence.K1CompleteTarget

open Roommates
open Roommates.Convergence
open Roommates.Convergence.ReachTargetBip
open Roommates.Convergence.ReachTargetBipComplete

section RankHelpers

variable {α : Type*} [DecidableEq α]

private theorem rk_of_mem {pref : α → List α} {u v : α} (hv : v ∈ pref u) :
    bipListRank pref u v = idxOfDec v (pref u) + 1 := by
  unfold bipListRank; rw [if_pos hv]

private theorem rk_of_notMem {pref : α → List α} {u v : α} (hv : v ∉ pref u) :
    bipListRank pref u v = (pref u).length + 1 := by
  unfold bipListRank; rw [if_neg hv]

private theorem rk_le_len {pref : α → List α} {u v : α} (hv : v ∈ pref u) :
    bipListRank pref u v ≤ (pref u).length := by
  rw [rk_of_mem hv]; exact idxOfDec_lt_length_of_mem hv

private theorem rk_comp_of_mem {pref : α → List α} {color : α → Bool} {master : List α}
    {u v : α} (hv : v ∈ pref u) :
    bipListRank (bipCompletePref pref color master) u v = bipListRank pref u v := by
  have hmc : v ∈ bipCompletePref pref color master u := List.mem_append_left _ hv
  rw [rk_of_mem hmc, rk_of_mem hv]
  unfold bipCompletePref
  rw [idxOfDec_append_of_mem hv]

private theorem rk_comp_ge_of_notMem {pref : α → List α} {color : α → Bool}
    {master : List α} {u v : α} (hnv : v ∉ pref u) :
    (pref u).length + 1 ≤ bipListRank (bipCompletePref pref color master) u v := by
  unfold bipListRank
  split_ifs with hmc
  · unfold bipCompletePref; rw [idxOfDec_append_of_notMem hnv]; omega
  · unfold bipCompletePref; rw [List.length_append]; omega

private theorem rk_inc_le_comp {pref : α → List α} {color : α → Bool} {master : List α}
    (u v : α) :
    bipListRank pref u v ≤ bipListRank (bipCompletePref pref color master) u v := by
  by_cases hv : v ∈ pref u
  · rw [rk_comp_of_mem hv]
  · rw [rk_of_notMem hv]; exact rk_comp_ge_of_notMem hv

end RankHelpers

section Projection

variable {α : Type*} [DecidableEq α]

/-- Projection deleting every edge not listed in `pref`. -/
def projIncFun (pref : α → List α) (μ : Matching α) (x : α) : α :=
  if μ.val x ∈ pref x then μ.val x else x

theorem projIncFun_involutive {pref : α → List α}
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) (μ : Matching α) :
    Function.Involutive (projIncFun pref μ) := by
  intro x
  unfold projIncFun
  by_cases hx : μ.val x ∈ pref x
  · have hmx : x ∈ pref (μ.val x) := hsymm x (μ.val x) hx
    rw [if_pos hx, μ.2 x, if_pos hmx]
  · rw [if_neg hx, if_neg hx]

/-- Matching obtained from `μ` by keeping only edges in `pref`. -/
def projInc (pref : α → List α) (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (μ : Matching α) : Matching α :=
  ⟨(projIncFun_involutive hsymm μ).toPerm _, projIncFun_involutive hsymm μ⟩

theorem projInc_apply {pref : α → List α} (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (μ : Matching α) (x : α) :
    (projInc pref hsymm μ).val x = if μ.val x ∈ pref x then μ.val x else x := rfl

theorem projInc_isAcceptable {pref : α → List α} {color : α → Bool}
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) (μ : Matching α) :
    IsAcceptable (bipListGraph pref color hcol hsymm) (projInc pref hsymm μ) := by
  intro x
  rw [projInc_apply]
  split_ifs with hx
  · exact Or.inr hx
  · exact Or.inl rfl

theorem projInc_eq_of_isAcceptable {pref : α → List α} {color : α → Bool}
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) {μ : Matching α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ) :
    projInc pref hsymm μ = μ := by
  ext x
  rw [projInc_apply]
  rcases hacc x with hs | hadj
  · split_ifs
    · rfl
    · exact hs.symm
  · have hadj' : μ.val x ∈ pref x := hadj
    rw [if_pos hadj']

private theorem projInc_blockingMove_notMem {pref : α → List α}
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hnm : μ.val u ≠ v)
    (huv_n : v ∉ pref u) (hmu_n : μ.val u ∉ pref u) (hmv_n : μ.val v ∉ pref v) :
    projInc pref hsymm (blockingMove μ huv hnm) = projInc pref hsymm μ := by
  have hvu_n : u ∉ pref v := fun h => huv_n (hsymm v u h)
  ext x
  simp only [projInc_apply]
  by_cases hxu : x = u
  · subst hxu; simp [blockingMove_apply_left, huv_n, hmu_n]
  by_cases hxv : x = v
  · subst hxv; simp [blockingMove_apply_right, hvu_n, hmv_n]
  by_cases hxmu : x = μ.val u
  · subst hxmu
    have hx_n : μ.val (μ.val u) ∉ pref (μ.val u) := by
      rw [μ.2 u]; intro h; exact hmu_n (hsymm _ _ h)
    have hbm : (blockingMove μ huv hnm).val (μ.val u) = μ.val u := by
      simp [blockingMove, blockingMoveFun, hxu, hxv]
    rw [hbm, if_neg hx_n]
    split_ifs with h1 <;> rfl
  by_cases hxmv : x = μ.val v
  · subst hxmv
    have hx_n : μ.val (μ.val v) ∉ pref (μ.val v) := by
      rw [μ.2 v]; intro h; exact hmv_n (hsymm _ _ h)
    have hbm : (blockingMove μ huv hnm).val (μ.val v) = μ.val v := by
      simp [blockingMove, blockingMoveFun, hxu, hxv]
    rw [hbm, if_neg hx_n]
    split_ifs with h1 <;> rfl
  · rw [blockingMove_apply_other μ huv hnm hxu hxv hxmu hxmv]

private theorem projInc_blockingMove_mem {pref : α → List α} {color : α → Bool}
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hnm : μ.val u ≠ v)
    (huv_m : v ∈ pref u) (hnm_p : (projInc pref hsymm μ).val u ≠ v) :
    projInc pref hsymm (blockingMove μ huv hnm) =
      blockingMove (projInc pref hsymm μ) huv hnm_p := by
  have hvu_m : u ∈ pref v := hsymm u v huv_m
  have hself : ∀ z : α, z ∉ pref z := fun z hz => hcol z z hz rfl
  ext x
  simp only [projInc_apply]
  by_cases hxu : x = u
  · subst hxu; simp [blockingMove_apply_left, huv_m]
  by_cases hxv : x = v
  · subst hxv; simp [blockingMove_apply_right, hvu_m]
  by_cases hxmu : x = μ.val u
  · subst hxmu
    have hbm : (blockingMove μ huv hnm).val (μ.val u) = μ.val u := by
      simp [blockingMove, blockingMoveFun, hxu, hxv]
    rw [hbm, if_neg (hself _)]
    by_cases hmu : μ.val u ∈ pref u
    · have hpu : (projInc pref hsymm μ).val u = μ.val u := by simp [projInc_apply, hmu]
      simp [blockingMove, blockingMoveFun, hxu, hxv, hpu]
    · have hpu : (projInc pref hsymm μ).val u = u := by simp [projInc_apply, hmu]
      have hmx_n : μ.val (μ.val u) ∉ pref (μ.val u) := by
        rw [μ.2 u]; intro h; exact hmu (hsymm _ _ h)
      have hpx : (projInc pref hsymm μ).val (μ.val u) = μ.val u := by
        simp [projInc_apply, hmx_n]
      simp [blockingMove, blockingMoveFun, hxu, hxv, hpu, hpx]
  by_cases hxmv : x = μ.val v
  · subst hxmv
    have hbm : (blockingMove μ huv hnm).val (μ.val v) = μ.val v := by
      simp [blockingMove, blockingMoveFun, hxu, hxv]
    rw [hbm, if_neg (hself _)]
    by_cases hmv : μ.val v ∈ pref v
    · have hpv : (projInc pref hsymm μ).val v = μ.val v := by simp [projInc_apply, hmv]
      simp [blockingMove, blockingMoveFun, hxu, hxv, hpv]
    · have hpv : (projInc pref hsymm μ).val v = v := by simp [projInc_apply, hmv]
      have hmx_n : μ.val (μ.val v) ∉ pref (μ.val v) := by
        rw [μ.2 v]; intro h; exact hmv (hsymm _ _ h)
      have hpx : (projInc pref hsymm μ).val (μ.val v) = μ.val v := by
        simp [projInc_apply, hmx_n]
      simp [blockingMove, blockingMoveFun, hxu, hxv, hpv, hpx]
  · rw [blockingMove_apply_other μ huv hnm hxu hxv hxmu hxmv]
    have hpu_ne : x ≠ (projInc pref hsymm μ).val u := by
      rw [projInc_apply]; split_ifs <;> [exact hxmu; exact hxu]
    have hpv_ne : x ≠ (projInc pref hsymm μ).val v := by
      rw [projInc_apply]; split_ifs <;> [exact hxmv; exact hxv]
    rw [blockingMove_apply_other (projInc pref hsymm μ) huv hnm_p hxu hxv hpu_ne hpv_ne]
    rfl

/-- Every complete `1`-blocking step projects under `projInc` to either no change (when the
blocking pair is not in `pref`) or an incomplete `1`-blocking step (when it is in `pref`). -/
theorem projInc_step [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ μ' : Matching α}
    (hstep : KBlockingStep (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ μ') :
    projInc pref hsymm μ' = projInc pref hsymm μ ∨
    KBlockingStep (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1
      (projInc pref hsymm μ) (projInc pref hsymm μ') := by
  rcases hstep with ⟨_, u, v, ⟨hcab, hnm, hu, hv⟩, rfl⟩
  have huv : u ≠ v := (completeBipGraph color).ne_of_adj hcab
  change bipListRank (bipCompletePref pref color master) u v + 1 ≤
      bipListRank (bipCompletePref pref color master) u (μ.val u) at hu
  change bipListRank (bipCompletePref pref color master) v u + 1 ≤
      bipListRank (bipCompletePref pref color master) v (μ.val v) at hv
  by_cases huv_m : v ∈ pref u
  · right
    have hvu_m : u ∈ pref v := hsymm u v huv_m
    have hnm_p : (projInc pref hsymm μ).val u ≠ v := by
      rw [projInc_apply]; split_ifs
      · exact hnm
      · exact huv
    have hu_i : bipListRank pref u v + 1 ≤ bipListRank pref u ((projInc pref hsymm μ).val u) := by
      rw [projInc_apply]
      by_cases hmu : μ.val u ∈ pref u
      · rw [if_pos hmu]
        rwa [rk_comp_of_mem huv_m, rk_comp_of_mem hmu] at hu
      · rw [if_neg hmu, rk_of_notMem (fun h => hcol u u h rfl)]
        have := rk_le_len huv_m; omega
    have hv_i : bipListRank pref v u + 1 ≤ bipListRank pref v ((projInc pref hsymm μ).val v) := by
      rw [projInc_apply]
      by_cases hmv : μ.val v ∈ pref v
      · rw [if_pos hmv]
        rwa [rk_comp_of_mem hvu_m, rk_comp_of_mem hmv] at hv
      · rw [if_neg hmv, rk_of_notMem (fun h => hcol v v h rfl)]
        have := rk_le_len hvu_m; omega
    refine ⟨projInc_isAcceptable hcol hsymm μ, u, v, ⟨huv_m, hnm_p, hu_i, hv_i⟩, ?_⟩
    exact projInc_blockingMove_mem hcol hsymm μ huv hnm huv_m hnm_p
  · left
    have hvu_n : u ∉ pref v := fun h => huv_m (hsymm v u h)
    have hmu_n : μ.val u ∉ pref u := by
      intro hmu
      have h1 := rk_le_len hmu
      have h2 := rk_comp_ge_of_notMem (color := color) (master := master) huv_m
      rw [rk_comp_of_mem hmu] at hu; omega
    have hmv_n : μ.val v ∉ pref v := by
      intro hmv
      have h1 := rk_le_len hmv
      have h2 := rk_comp_ge_of_notMem (color := color) (master := master) hvu_n
      rw [rk_comp_of_mem hmv] at hv; omega
    exact projInc_blockingMove_notMem hsymm μ huv hnm huv_m hmu_n hmv_n

/-- Every incomplete `1`-blocking step lifts directly to the tail-completed complete bipartite profile. -/
theorem kBlockingStep_inc_to_bipComplete [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ μ' : Matching α}
    (hstep : KBlockingStep (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1 μ μ') :
    KBlockingStep (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ μ' := by
  rcases hstep with ⟨hacc, u, v, ⟨huv, hnm, hu, hv⟩, rfl⟩
  have hacc_c : IsAcceptable (completeBipGraph color) μ := fun x =>
    (hacc x).elim Or.inl (fun h => Or.inr (hcol x _ h))
  have hvu : u ∈ pref v := hsymm u v huv
  refine ⟨hacc_c, u, v, ⟨hcol u v huv, hnm, ?_, ?_⟩, rfl⟩
  · change bipListRank (bipCompletePref pref color master) u v + 1 ≤
      bipListRank (bipCompletePref pref color master) u (μ.val u)
    rw [rk_comp_of_mem huv]; exact le_trans hu (rk_inc_le_comp u _)
  · change bipListRank (bipCompletePref pref color master) v u + 1 ≤
      bipListRank (bipCompletePref pref color master) v (μ.val v)
    rw [rk_comp_of_mem hvu]; exact le_trans hv (rk_inc_le_comp v _)

/-- Tail-completion equivalence at `k = 1`: for any bipartite strict lists `pref` and
any completion order `master`, reachability between any two `bipListGraph`-acceptable matchings
`μ₀, μ'` is identical in `bipCompleteProfile` and `bipListProfile`. -/
theorem kReachable_k1_bipComplete_iff [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ₀ μ' : Matching α}
    (hacc0 : IsAcceptable (bipListGraph pref color hcol hsymm) μ₀)
    (hacc' : IsAcceptable (bipListGraph pref color hcol hsymm) μ') :
    KReachable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ₀ μ' ↔
    KReachable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1 μ₀ μ' := by
  constructor
  · intro hr
    have htr : ∀ {ν : Matching α},
        KReachable (completeBipGraph color)
          (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ₀ ν →
        KReachable (bipListGraph pref color hcol hsymm)
          (bipListProfile pref color hnodup_p hcol hsymm).rank 1
          (projInc pref hsymm μ₀) (projInc pref hsymm ν) := by
      intro ν hrv
      induction hrv with
      | refl => exact .refl
      | tail _ hs ih =>
        rcases projInc_step hnodup_p hcol hsymm hnodup_m hmem hs with heq | hst
        · rwa [heq]
        · exact ih.tail hst
    have hres := htr hr
    rwa [projInc_eq_of_isAcceptable hcol hsymm hacc0,
      projInc_eq_of_isAcceptable hcol hsymm hacc'] at hres
  · intro hr
    clear hacc'
    induction hr with
    | refl => exact .refl
    | tail _ hs ih =>
      exact ih.tail (kBlockingStep_inc_to_bipComplete hnodup_p hcol hsymm hnodup_m hmem hs)

/-- A perfect `bipListGraph`-acceptable matching is `1`-stable in `bipCompleteProfile` if and
only if it is `1`-stable in `bipListProfile`. -/
theorem isKStable_k1_bipComplete_iff_of_perfect [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ : Matching α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ)
    (hperf : ∀ u : α, μ.val u ≠ u) :
    IsKStable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ ↔
    IsKStable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1 μ := by
  have hacc_c : IsAcceptable (completeBipGraph color) μ := fun x =>
    (hacc x).elim Or.inl (fun h => Or.inr (hcol x _ h))
  constructor
  · intro ⟨_, hno⟩
    refine ⟨hacc, fun u v hb => hno u v ?_⟩
    have hvu : u ∈ pref v := hsymm u v hb.1
    refine ⟨hcol u v hb.1, hb.2.1, ?_, ?_⟩
    · change bipListRank (bipCompletePref pref color master) u v + 1 ≤
        bipListRank (bipCompletePref pref color master) u (μ.val u)
      rw [rk_comp_of_mem hb.1]; exact le_trans hb.2.2.1 (rk_inc_le_comp u _)
    · change bipListRank (bipCompletePref pref color master) v u + 1 ≤
        bipListRank (bipCompletePref pref color master) v (μ.val v)
      rw [rk_comp_of_mem hvu]; exact le_trans hb.2.2.2 (rk_inc_le_comp v _)
  · intro ⟨_, hno⟩
    refine ⟨hacc_c, fun u v ⟨hcab, hnm, hu, hv⟩ => ?_⟩
    have hmu : μ.val u ∈ pref u := (hacc u).resolve_left (hperf u)
    have hmv : μ.val v ∈ pref v := (hacc v).resolve_left (hperf v)
    change bipListRank (bipCompletePref pref color master) u v + 1 ≤
      bipListRank (bipCompletePref pref color master) u (μ.val u) at hu
    change bipListRank (bipCompletePref pref color master) v u + 1 ≤
      bipListRank (bipCompletePref pref color master) v (μ.val v) at hv
    have huv : v ∈ pref u := by
      by_contra hnu
      have h1 := rk_le_len hmu
      have h2 := rk_comp_ge_of_notMem (color := color) (master := master) hnu
      rw [rk_comp_of_mem hmu] at hu; omega
    have hvu : u ∈ pref v := hsymm u v huv
    rw [rk_comp_of_mem huv, rk_comp_of_mem hmu] at hu
    rw [rk_comp_of_mem hvu, rk_comp_of_mem hmv] at hv
    exact hno u v ⟨huv, hnm, hu, hv⟩

end Projection

end Roommates.Convergence.K1CompleteTarget
