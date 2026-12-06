import Convergence.ReachQBFIff
import Convergence.WeakProfileCoNPComp

/-
Reachability to a `k`-Stable Matching from a Given Start on Complete Lists
(PSPACE-Hardness for Fixed `k ≥ 2`)

This module is a corollary of `Convergence.ReachQBFDefs`, `Convergence.ReachQBF`,
`Convergence.ReachQBFSoundInv`, `Convergence.ReachQBFSound`, `Convergence.ReachQBFSoundAct`,
`Convergence.ReachQBFSoundEnd`, `Convergence.ReachQBFIff`, and
`Convergence.WeakProfileCoNPComp`. For every integer `k ≥ 2` and every quantified Boolean
formula `Φ : QBF` in prenex CNF, it extends the incomplete preference lists `qbfPref Φ k`
on `QBFV Φ k` (with `Fintype.card (QBFV Φ k) ≤ 104 * Φ.size + 4 * k`) to complete strict
preference lists `qbfCompPref Φ k` via master-list completion (`masterCompleteProfile` on
`⊤ : SimpleGraph (QBFV Φ k)`), and also transports the profile to
`CompleteProfile (Fintype.card (QBFV Φ k))`. From the single given start matching
`qbfStart Φ k` (respectively `qbfCompleteStart Φ k`), we prove:

  `(∃ μ', KReachable ⊤ (qbfCompProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
          IsKStable ⊤ (qbfCompProfile Φ hk).rank k μ') ↔ Φ.eval = true`

(`reach_qbfComp_iff`, `reach_qbfComp_2_iff`, `reach_qbfCompleteProfile_iff`,
`reach_qbfCompleteProfile_2_iff`, and `exists_completeProfile_start_reach_kStable_iff_qbf`).

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula with a CNF matrix (`QBF.eval Φ = true`)
   is PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the complete-list instance
   `(qbfCompPref Φ k, qbfStart Φ k)` (and its numbering on `Fin N` via `allQBFV Φ k`)
   is constructed in polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search
   using polynomial space (Savitch 1970); together with this upper bound (not formalized
   in Lean), the problem is PSPACE-complete.

Scope and limits:
- One fixed start matching `qbfStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered
  (`card_QBFV_le` is linear in `k`), and no statement is made for `k = 1`, where
  reachability to a `1`-stable matching is polynomial-time solvable
  (Irving 1985; Diamantoudi, Miyagawa and Xue 2004).
- Complete lists on `⊤` (so every agent has degree `N - 1`); this file does not
  give a bounded-degree reduction.
-/

namespace Roommates.Convergence.ReachQBFComplete

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileCoNPComp
open Roommates.Convergence.ReachQBF

section GeneralCompletion

variable {α : Type*} [DecidableEq α]

private theorem listRank_masterComplete_of_mem' {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) {x y : α} (hy : y ∈ pref x) :
    listRank (masterCompletePref pref master) x y = listRank pref x y := by
  have hmem : y ∈ masterCompletePref pref master x := List.mem_append_left _ hy
  rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hmem,
      listRank_of_mem _ hirrefl hy]
  unfold masterCompletePref
  rw [idxOf_append_left hy]

private theorem listRank_inc_self_le_masterComplete' {pref : α → List α} {master : List α}
    (hirrefl : ∀ x, x ∉ pref x) (hmem : ∀ z, z ∈ master) {x y : α} (hnot : y ∉ pref x) :
    listRank pref x x ≤ listRank (masterCompletePref pref master) x y := by
  rw [listRank_self]
  by_cases hyx : y = x
  · subst hyx
    rw [listRank_self]
    unfold masterCompletePref
    rw [List.length_append]
    omega
  · have hm : y ∈ masterCompletePref pref master x :=
      masterCompletePref_complete pref hmem x y hyx
    rw [listRank_of_mem _ (masterCompletePref_irrefl pref master hirrefl) hm]
    unfold masterCompletePref
    rw [idxOf_append_right hnot]
    omega

/-- Under acceptability for the incomplete list graph, at most one single agent, and the tail
condition that any neighbor in the last `k - 1` positions of a single agent's list currently has
rank at most `k`, the `k`-blocking pairs in `masterCompleteProfile` on `⊤` coincide with those in
`listProfile` on `listGraph`. -/
theorem isKBlockingPair_masterComplete_iff [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable (listGraph pref hirrefl hsymm) μ)
    (hsingle : ∀ x y : α, μ.val x = x → μ.val y = y → x = y)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < listRank pref x y + k → listRank pref y (μ.val y) ≤ k)
    (u v : α) :
    IsKBlockingPair (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ u v ↔
    IsKBlockingPair (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup_p hirrefl hsymm).rank k μ u v := by
  have hr_comp : (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank =
      listRank (masterCompletePref pref master) := rfl
  have hr_inc : (listProfile pref hnodup_p hirrefl hsymm).rank = listRank pref := rfl
  have hmatch_mem : ∀ x : α, μ.val x ≠ x → μ.val x ∈ pref x := fun x hx =>
    (hacc x).resolve_left hx
  have hsingle_of_notMem : ∀ x y : α, y ∉ pref x →
      listRank (masterCompletePref pref master) x y + k ≤
        listRank (masterCompletePref pref master) x (μ.val x) → μ.val x = x := by
    intro x y hny hle
    by_contra hmx
    have hmem_m : μ.val x ∈ pref x := hmatch_mem x hmx
    have h1 : listRank (masterCompletePref pref master) x (μ.val x) ≤ (pref x).length := by
      rw [listRank_masterComplete_of_mem' hirrefl hmem_m, listRank_of_mem pref hirrefl hmem_m]
      have hlt : (pref x).idxOf (μ.val x) < (pref x).length := List.idxOf_lt_length_iff.mpr hmem_m
      omega
    have h2 : (pref x).length + 1 ≤ listRank (masterCompletePref pref master) x y := by
      simpa [listRank_self] using listRank_inc_self_le_masterComplete' hirrefl hmem hny
    omega
  have himp_of_comp : ∀ x y : α, y ∈ pref x →
      listRank (masterCompletePref pref master) x y + k ≤
        listRank (masterCompletePref pref master) x (μ.val x) →
      listRank (masterCompletePref pref master) y x + k ≤
        listRank (masterCompletePref pref master) y (μ.val y) →
      listRank pref x y + k ≤ listRank pref x (μ.val x) := by
    intro x y hxy hxle hyle
    by_cases hmx : μ.val x = x
    · rw [hmx, listRank_self]
      by_contra hlt; push_neg at hlt
      have hy_rk : listRank pref y (μ.val y) ≤ k := htail x y hmx hxy hlt
      have hne : x ≠ y := fun h => hirrefl x (h ▸ hxy)
      have hmy : μ.val y ≠ y := fun h => hne (hsingle x y hmx h)
      have hmy_mem : μ.val y ∈ pref y := hmatch_mem y hmy
      have hyx : x ∈ pref y := hsymm x y hxy
      rw [listRank_masterComplete_of_mem' hirrefl hyx,
          listRank_masterComplete_of_mem' hirrefl hmy_mem] at hyle
      have hpos : 1 ≤ listRank pref y x := by
        rw [listRank_of_mem pref hirrefl hyx]; omega
      omega
    · have hmx_mem : μ.val x ∈ pref x := hmatch_mem x hmx
      rwa [listRank_masterComplete_of_mem' hirrefl hxy,
           listRank_masterComplete_of_mem' hirrefl hmx_mem] at hxle
  constructor
  · rintro ⟨huv, hnm, hu, hv⟩
    rw [hr_comp] at hu hv
    have huv_mem : v ∈ pref u := by
      by_contra hnu
      have hnv : u ∉ pref v := fun h => hnu (hsymm v u h)
      exact huv (hsingle u v (hsingle_of_notMem u v hnu hu) (hsingle_of_notMem v u hnv hv))
    have hvu_mem : u ∈ pref v := hsymm u v huv_mem
    refine ⟨huv_mem, hnm, ?_, ?_⟩
    · rw [hr_inc]; exact himp_of_comp u v huv_mem hu hv
    · rw [hr_inc]; exact himp_of_comp v u hvu_mem hv hu
  · rintro ⟨huv_mem, hnm, hu, hv⟩
    rw [hr_inc] at hu hv
    have hvu_mem : u ∈ pref v := hsymm u v huv_mem
    have hne : u ≠ v := fun h => hirrefl u (h ▸ huv_mem)
    have hmono : ∀ x : α, listRank pref x (μ.val x) ≤
        listRank (masterCompletePref pref master) x (μ.val x) := fun x => by
      by_cases hmx : μ.val x = x
      · rw [hmx]; exact listRank_inc_self_le_masterComplete' hirrefl hmem (hirrefl x)
      · rw [listRank_masterComplete_of_mem' hirrefl (hmatch_mem x hmx)]
    refine ⟨hne, hnm, ?_, ?_⟩
    · rw [hr_comp, listRank_masterComplete_of_mem' hirrefl huv_mem]
      exact le_trans hu (hmono u)
    · rw [hr_comp, listRank_masterComplete_of_mem' hirrefl hvu_mem]
      exact le_trans hv (hmono v)

/-- Every matching is acceptable on the complete graph `⊤`. -/
theorem isAcceptable_top {γ : Type*} (μ : Matching γ) :
    IsAcceptable (⊤ : SimpleGraph γ) μ :=
  fun x => by by_cases h : μ.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h)

/-- Under the single-agent and tail conditions, one `k`-blocking step in `masterCompleteProfile`
on `⊤` is equivalent to one `k`-blocking step in `listProfile` on `listGraph`. -/
theorem kBlockingStep_masterComplete_iff [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ μ' : Matching α}
    (hacc : IsAcceptable (listGraph pref hirrefl hsymm) μ)
    (hsingle : ∀ x y : α, μ.val x = x → μ.val y = y → x = y)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < listRank pref x y + k → listRank pref y (μ.val y) ≤ k) :
    KBlockingStep (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ μ' ↔
    KBlockingStep (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup_p hirrefl hsymm).rank k μ μ' := by
  have hbp := isKBlockingPair_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem hacc
    hsingle htail
  constructor
  · rintro ⟨_, u, v, hb, rfl⟩
    exact ⟨hacc, u, v, (hbp u v).mp hb, rfl⟩
  · rintro ⟨_, u, v, hb, rfl⟩
    exact ⟨isAcceptable_top μ, u, v, (hbp u v).mpr hb, rfl⟩

/-- Under the single-agent and tail conditions, `k`-stability in `masterCompleteProfile` on `⊤`
is equivalent to `k`-stability in `listProfile` on `listGraph`. -/
theorem isKStable_masterComplete_iff [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable (listGraph pref hirrefl hsymm) μ)
    (hsingle : ∀ x y : α, μ.val x = x → μ.val y = y → x = y)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < listRank pref x y + k → listRank pref y (μ.val y) ≤ k) :
    IsKStable (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ ↔
    IsKStable (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup_p hirrefl hsymm).rank k μ := by
  have hbp := isKBlockingPair_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem hacc
    hsingle htail
  constructor
  · rintro ⟨_, hno⟩
    exact ⟨hacc, fun u v hb => hno u v ((hbp u v).mpr hb)⟩
  · rintro ⟨_, hno⟩
    exact ⟨isAcceptable_top μ, fun u v hb => hno u v ((hbp u v).mp hb)⟩

/-- Under an invariant `P` holding at `μ₀`, preserved by incomplete `k`-blocking steps, and
guaranteeing the single-agent and tail conditions, the matchings `k`-reachable from `μ₀` in
`masterCompleteProfile` on `⊤` coincide with those `k`-reachable in `listProfile` on `listGraph`. -/
theorem kReachable_masterComplete_iff_of_inv [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {P : Matching α → Prop} {μ₀ μ' : Matching α}
    (hP0 : P μ₀) (hacc0 : IsAcceptable (listGraph pref hirrefl hsymm) μ₀)
    (hsingle : ∀ μ, P μ → ∀ x y : α, μ.val x = x → μ.val y = y → x = y)
    (htail : ∀ μ, P μ → ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < listRank pref x y + k → listRank pref y (μ.val y) ≤ k)
    (hstep : ∀ μ ν, P μ →
      KBlockingStep (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ ν → P ν) :
    KReachable (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ₀ μ' ↔
    KReachable (listGraph pref hirrefl hsymm)
      (listProfile pref hnodup_p hirrefl hsymm).rank k μ₀ μ' := by
  have hstep_acc : ∀ μ ν,
      KBlockingStep (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ ν →
      IsAcceptable (listGraph pref hirrefl hsymm) ν := by
    rintro μ ν ⟨hacc, u, v, hb, rfl⟩
    exact blockingMove_isAcceptable hacc hb.1 hb.2.1
  constructor
  · intro hr
    suffices h : KReachable (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ₀ μ' ∧
        P μ' ∧ IsAcceptable (listGraph pref hirrefl hsymm) μ' from h.1
    induction hr with
    | refl => exact ⟨.refl, hP0, hacc0⟩
    | tail _ hs ih =>
      have hs' := (kBlockingStep_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem
        ih.2.2 (hsingle _ ih.2.1) (htail _ ih.2.1)).mp hs
      exact ⟨ih.1.tail hs', hstep _ _ ih.2.1 hs', hstep_acc _ _ hs'⟩
  · intro hr
    suffices h : KReachable (⊤ : SimpleGraph α)
        (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ₀ μ' ∧
        P μ' ∧ IsAcceptable (listGraph pref hirrefl hsymm) μ' from h.1
    induction hr with
    | refl => exact ⟨.refl, hP0, hacc0⟩
    | tail _ hs ih =>
      have hs' := (kBlockingStep_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem
        ih.2.2 (hsingle _ ih.2.1) (htail _ ih.2.1)).mpr hs
      exact ⟨ih.1.tail hs', hstep _ _ ih.2.1 hs, hstep_acc _ _ hs⟩

/-- Reachability from `μ₀` to a `k`-stable matching is equivalent between `masterCompleteProfile`
on `⊤` and `listProfile` on `listGraph` under an invariant `P` satisfying the single-agent and
tail conditions. -/
theorem reach_kStable_masterComplete_iff_of_inv [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {P : Matching α → Prop} {μ₀ : Matching α}
    (hP0 : P μ₀) (hacc0 : IsAcceptable (listGraph pref hirrefl hsymm) μ₀)
    (hsingle : ∀ μ, P μ → ∀ x y : α, μ.val x = x → μ.val y = y → x = y)
    (htail : ∀ μ, P μ → ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < listRank pref x y + k → listRank pref y (μ.val y) ≤ k)
    (hstep : ∀ μ ν, P μ →
      KBlockingStep (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ ν → P ν) :
    (∃ μ', KReachable (⊤ : SimpleGraph α)
        (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ₀ μ' ∧
      IsKStable (⊤ : SimpleGraph α)
        (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k μ') ↔
    (∃ μ', KReachable (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ₀ μ' ∧
      IsKStable (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ') := by
  have hinv_of_reach : ∀ μ',
      KReachable (listGraph pref hirrefl hsymm)
        (listProfile pref hnodup_p hirrefl hsymm).rank k μ₀ μ' →
      P μ' ∧ IsAcceptable (listGraph pref hirrefl hsymm) μ' := by
    intro μ' hr
    induction hr with
    | refl => exact ⟨hP0, hacc0⟩
    | tail _ hs ih =>
      rcases hs with ⟨hacc, u, v, hb, rfl⟩
      exact ⟨hstep _ _ ih.1 ⟨hacc, u, v, hb, rfl⟩, blockingMove_isAcceptable hacc hb.1 hb.2.1⟩
  constructor
  · rintro ⟨μ', hr, hst⟩
    have hr' := (kReachable_masterComplete_iff_of_inv hnodup_p hirrefl hsymm hnodup_m hmem
      hP0 hacc0 hsingle htail hstep).mp hr
    obtain ⟨hP', hacc'⟩ := hinv_of_reach μ' hr'
    exact ⟨μ', hr', (isKStable_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem
      hacc' (hsingle _ hP') (htail _ hP')).mp hst⟩
  · rintro ⟨μ', hr, hst⟩
    obtain ⟨hP', hacc'⟩ := hinv_of_reach μ' hr
    have hr' := (kReachable_masterComplete_iff_of_inv hnodup_p hirrefl hsymm hnodup_m hmem
      hP0 hacc0 hsingle htail hstep).mpr hr
    exact ⟨μ', hr', (isKStable_masterComplete_iff hnodup_p hirrefl hsymm hnodup_m hmem
      hacc' (hsingle _ hP') (htail _ hP')).mpr hst⟩

end GeneralCompletion

section CompleteInstance

/-- Exhaustive duplicate-free master list of all vertices in `QBFV Φ k`. -/
def allQBFV (Φ : QBF) (k : ℕ) : List (QBFV Φ k) :=
  (allCoreVerts Φ).map Sum.inl ++
    (List.finRange 4).flatMap fun b => padBlock Φ k b

private theorem allQBFV_nodup (Φ : QBF) (k : ℕ) : (allQBFV Φ k).Nodup := by
  unfold allQBFV
  rw [List.nodup_append]
  refine ⟨(allCoreVerts_nodup Φ).map Sum.inl_injective, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => padBlock_nodup Φ k b, ?_⟩
    exact (List.nodup_finRange 4).imp fun hne => padBlock_disjoint hne
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_flatMap, padBlock] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, _, _, h⟩
    cases h

private theorem mem_allQBFV (Φ : QBF) (k : ℕ) (x : QBFV Φ k) : x ∈ allQBFV Φ k := by
  unfold allQBFV
  rw [List.mem_append]
  rcases x with u | ⟨b, j⟩
  · exact Or.inl (List.mem_map.mpr ⟨u, mem_allCoreVerts Φ u, rfl⟩)
  · exact Or.inr (List.mem_flatMap.mpr
      ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)

/-- Complete strict preference list of every vertex in `QBFV Φ k` via master-list completion
of `qbfPref Φ k`. -/
def qbfCompPref (Φ : QBF) (k : ℕ) : QBFV Φ k → List (QBFV Φ k) :=
  masterCompletePref (qbfPref Φ k) (allQBFV Φ k)

/-- Complete strict graph profile on `⊤ : SimpleGraph (QBFV Φ k)`. -/
def qbfCompProfile (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    GraphProfile (⊤ : SimpleGraph (QBFV Φ k)) :=
  masterCompleteProfile (qbfPref Φ k) (allQBFV Φ k)
    (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk) (allQBFV_nodup Φ k) (mem_allQBFV Φ k)

private theorem sinkPref_ends_pad (Φ : QBF) (k : ℕ) (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k)
    (s : SinkV) : ∃ l b, sinkPref Φ k entry lift s = l ++ padBlock Φ k b := by
  cases s <;> exact ⟨_, _, rfl⟩

private theorem portPref_ends_pad (Φ : QBF) (k : ℕ) (caller ret tv tu : QBFV Φ k)
    (lift : PortV → QBFV Φ k) (pv : PortV) :
    ∃ l b, portPref Φ k caller ret tv tu lift pv = l ++ padBlock Φ k b := by
  cases pv with
  | tin t => dsimp only [portPref]; exact sinkPref_ends_pad Φ k _ _ t
  | tq t => dsimp only [portPref]; exact sinkPref_ends_pad Φ k _ _ t
  | _ => exact ⟨_, _, rfl⟩

private theorem modPref_ends_pad (Φ : QBF) (k : ℕ) :
    ∀ (M : Prog Φ.qprefix.length) (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
      (u : ModV M), ∃ l b, modPref Φ k M caller ret lift u = l ++ padBlock Φ k b
  | .noop, _, _, _, u => by cases u <;> exact ⟨_, _, rfl⟩
  | .fail, _, _, _, u => by
    cases u with
    | sink t => dsimp only [modPref]; exact sinkPref_ends_pad Φ k _ _ t
    | _ => exact ⟨_, _, rfl⟩
  | .port _ _ _, _, _, lift, u => portPref_ends_pad Φ k _ _ _ _ lift u
  | .seq2 m0 m1, _, _, lift, u => by
    rcases u with s | (z | z)
    · cases s <;> exact ⟨_, _, rfl⟩
    · exact modPref_ends_pad Φ k m0 _ _ _ z
    · exact modPref_ends_pad Φ k m1 _ _ _ z
  | .choice m0 m1, _, _, lift, u => by
    rcases u with c | (z | z)
    · cases c <;> exact ⟨_, _, rfl⟩
    · exact modPref_ends_pad Φ k m0 _ _ _ z
    · exact modPref_ends_pad Φ k m1 _ _ _ z
  | .forallVar _ _ _ body, _, _, lift, u => by
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j => fin_cases j <;> exact ⟨_, _, rfl⟩
      | _ => exact ⟨_, _, rfl⟩
    · exact modPref_ends_pad Φ k body _ _ _ z
    · fin_cases i <;> (dsimp only [modPref]; exact portPref_ends_pad Φ k _ _ _ _ _ pv)

private theorem rootPref_ends_pad (Φ : QBF) (k : ℕ) (r : RootV) :
    ∃ l b, rootPref Φ k r = l ++ padBlock Φ k b := by
  cases r <;> exact ⟨_, _, rfl⟩

private theorem bitPref_ends_pad (Φ : QBF) (k : ℕ) (b : BitV Φ) :
    ∃ l c, bitPref Φ k b = l ++ padBlock Φ k c := by
  unfold bitPref
  dsimp only
  split_ifs <;> exact ⟨_, _, rfl⟩

private theorem corePref_ends_pad (Φ : QBF) (k : ℕ) (u : CoreV Φ) :
    ∃ l b, corePref Φ k u = l ++ padBlock Φ k b := by
  cases u with
  | root r => exact rootPref_ends_pad Φ k r
  | mod m => exact modPref_ends_pad Φ k _ _ _ _ m
  | bit b => exact bitPref_ends_pad Φ k b

private theorem inv_single_unique (Φ : QBF) {k : ℕ} {μ : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) : ∀ x y : QBFV Φ k, μ.val x = x → μ.val y = y → x = y := by
  rcases hinv with ⟨a, br, div, τ, hinvAt⟩
  obtain ⟨_, huniq⟩ := inv_unique_single Φ hinvAt
  intro x y hx hy
  have hxt : x = τ := by by_contra hne; exact huniq x hne hx
  have hyt : y = τ := by by_contra hne; exact huniq y hne hy
  rw [hxt, hyt]

private theorem inv_tail_pad (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) {μ : Matching (QBFV Φ k)}
    (hinv : Inv Φ k μ) :
    ∀ x y : QBFV Φ k, μ.val x = x → y ∈ qbfPref Φ k x →
      (qbfPref Φ k x).length + 1 < listRank (qbfPref Φ k) x y + k →
      listRank (qbfPref Φ k) y (μ.val y) ≤ k := by
  rcases hinv with ⟨a, br, div, τ, hinvAt⟩
  have hpads : PadsPaired Φ k μ := hinvAt.1
  intro x y hx hy hlt
  rcases x with u | p
  · obtain ⟨l, b, heq⟩ := corePref_ends_pad Φ k u
    have hq : qbfPref Φ k (.inl u) = l ++ padBlock Φ k b := heq
    rw [listRank_of_mem (qbfPref Φ k) (qbfPref_irrefl Φ hk) hy, hq,
        List.length_append, padBlock_length Φ k b] at hlt
    have hnotl : y ∉ l := fun hyl => by
      have hidx := idxOf_lt_of_mem_left (l₂ := padBlock Φ k b) hyl
      omega
    have hypad : y ∈ padBlock Φ k b := by
      rw [hq, List.mem_append] at hy
      exact hy.resolve_left hnotl
    obtain ⟨j, rfl⟩ := (mem_padBlock).mp hypad
    rw [hpads (b, j), ← qbfRank_eq_listRank Φ hk, qbfRank_pad_mate hk (b, j)]
    omega
  · exfalso
    have hm := hpads p
    rw [hx] at hm
    exact padMate_ne p (Sum.inr.inj hm).symm

/-- The start matching `qbfStart Φ k` is acceptable on the complete graph `⊤`. -/
theorem qbfStart_isAcceptable_top (Φ : QBF) (k : ℕ) :
    IsAcceptable (⊤ : SimpleGraph (QBFV Φ k)) (qbfStart Φ k) :=
  isAcceptable_top (qbfStart Φ k)

/-- Exact equality of reachable matching sets from `qbfStart Φ k` between the complete-list
profile `qbfCompProfile Φ hk` on `⊤` and the incomplete-list profile `qbfProfile Φ hk` on
`qbfGraph Φ hk`. -/
theorem kReachable_qbfComp_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (μ' : Matching (QBFV Φ k)) :
    KReachable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k (qbfStart Φ k) μ' ↔
    KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' :=
  kReachable_masterComplete_iff_of_inv
    (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)
    (allQBFV_nodup Φ k) (mem_allQBFV Φ k)
    (inv_start Φ k) (qbfStart_isAcceptable Φ hk)
    (fun _ hinv => inv_single_unique Φ hinv)
    (fun _ hinv => inv_tail_pad Φ hk hinv)
    (fun _ _ hinv hs => inv_step Φ hk hinv hs)

/-- Complete-list equivalence on `⊤ : SimpleGraph (QBFV Φ k)` for every `k ≥ 2`: a `k`-stable
matching is reachable from `qbfStart Φ k` in `(⊤, (qbfCompProfile Φ hk).rank)` if and only if
`Φ.eval = true`. -/
theorem reach_qbfComp_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k
             (qbfStart Φ k) μ' ∧
           IsKStable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k μ') ↔
      Φ.eval = true := by
  rw [qbfCompProfile, reach_kStable_masterComplete_iff_of_inv
    (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)
    (allQBFV_nodup Φ k) (mem_allQBFV Φ k)
    (inv_start Φ k) (qbfStart_isAcceptable Φ hk)
    (fun _ hinv => inv_single_unique Φ hinv)
    (fun _ hinv => inv_tail_pad Φ hk hinv)
    (fun _ _ hinv hs => inv_step Φ hk hinv hs)]
  exact reach_qbf_iff Φ hk

/-- Specialization of `reach_qbfComp_iff` to `k = 2`. -/
theorem reach_qbfComp_2_iff (Φ : QBF) :
    (∃ μ', KReachable (⊤ : SimpleGraph (QBFV Φ 2))
             (qbfCompProfile Φ (by omega : 2 ≤ 2)).rank 2 (qbfStart Φ 2) μ' ∧
           IsKStable (⊤ : SimpleGraph (QBFV Φ 2))
             (qbfCompProfile Φ (by omega : 2 ≤ 2)).rank 2 μ') ↔
      Φ.eval = true :=
  reach_qbfComp_iff Φ (by omega)

end CompleteInstance

section CompleteProfileTransport

private def conjMatching' {α β : Type*} (e : β ≃ α) (μ : Matching α) : Matching β :=
  ⟨e.trans (μ.val.trans e.symm), fun x => by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [μ.property, Equiv.symm_apply_apply]⟩

private theorem conjMatching'_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (μ : Matching α) {a b : α} (hne : a ≠ b) (hnm : μ.val a ≠ b) :
    conjMatching' e (blockingMove μ hne hnm) =
      blockingMove (conjMatching' e μ) (fun h => hne (e.symm.injective h))
        (fun h => hnm (by have := congrArg e h; simp [conjMatching'] at this; exact this)) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change e.symm (blockingMoveFun μ a b (e x)) =
    blockingMoveFun (conjMatching' e μ) (e.symm a) (e.symm b) x
  unfold blockingMoveFun
  by_cases hxa : e x = a
  · have hxa' : x = e.symm a := by rw [← hxa, e.symm_apply_apply]
    rw [if_pos hxa, if_pos hxa']
  · have hxa' : x ≠ e.symm a := fun h => hxa (by rw [h, e.apply_symm_apply])
    rw [if_neg hxa, if_neg hxa']
    by_cases hxb : e x = b
    · have hxb' : x = e.symm b := by rw [← hxb, e.symm_apply_apply]
      rw [if_pos hxb, if_pos hxb']
    · have hxb' : x ≠ e.symm b := fun h => hxb (by rw [h, e.apply_symm_apply])
      rw [if_neg hxb, if_neg hxb']
      have hcond : (e x = μ.val a ∨ e x = μ.val b) ↔
          (x = (conjMatching' e μ).val (e.symm a) ∨ x = (conjMatching' e μ).val (e.symm b)) := by
        simp only [conjMatching', Equiv.trans_apply, Equiv.apply_symm_apply]
        constructor
        · rintro (h | h)
          · exact Or.inl (e.injective (by simpa using h))
          · exact Or.inr (e.injective (by simpa using h))
        · rintro (h | h)
          · exact Or.inl (by simpa using congrArg e h)
          · exact Or.inr (by simpa using congrArg e h)
      by_cases h : e x = μ.val a ∨ e x = μ.val b
      · rw [if_pos h, if_pos (hcond.mp h), e.symm_apply_apply]
      · rw [if_neg h, if_neg (mt hcond.mpr h)]; rfl

private theorem kReachable_conj_complete_to {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    {μ₁ μ₂ : Matching α}
    (hr : KReachable (⊤ : SimpleGraph α) p.rank k μ₁ μ₂) :
    KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k
      (conjMatching' e μ₁) (conjMatching' e μ₂) := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, a, b, hbp, rfl⟩
    refine ih.tail ⟨isAcceptable_top _, e.symm a, e.symm b, ?_,
      conjMatching'_blockingMove e _ hbp.1 hbp.2.1⟩
    refine ⟨fun h => hbp.1 (e.symm.injective h),
      fun h => hbp.2.1 (by have := congrArg e h; simp [conjMatching'] at this; exact this),
      ?_, ?_⟩
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching', hbp.2.2.1]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching', hbp.2.2.2]

private theorem kReachable_conj_complete_from {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    {μ₁ μ₂ : Matching (Fin (Fintype.card α))}
    (hr : KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k μ₁ μ₂) :
    KReachable (⊤ : SimpleGraph α) p.rank k
      (conjMatching' e.symm μ₁) (conjMatching' e.symm μ₂) := by
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨_, i, j, hbp, rfl⟩
    refine ih.tail ⟨isAcceptable_top _, e i, e j, ?_,
      conjMatching'_blockingMove e.symm _ hbp.1 hbp.2.1⟩
    refine ⟨fun h => hbp.1 (e.injective h),
      fun h => hbp.2.1 (by apply e.injective; simpa [conjMatching'] using h), ?_, ?_⟩
    · have h1 := hbp.2.2.1
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
      simpa [conjMatching'] using h1
    · have h2 := hbp.2.2.2
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
      simpa [conjMatching'] using h2

private theorem isKStable_conj_complete_iff' {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    (μ : Matching α) :
    IsKStable (⊤ : SimpleGraph (Fin (Fintype.card α)))
      (graphProfileTopToComplete p e).partnerRank k (conjMatching' e μ) ↔
    IsKStable (⊤ : SimpleGraph α) p.rank k μ := by
  constructor
  · intro hst
    refine ⟨isAcceptable_top μ, fun a b hbp => hst.2 (e.symm a) (e.symm b) ?_⟩
    refine ⟨fun h => hbp.1 (e.symm.injective h),
      fun h => hbp.2.1 (by have := congrArg e h; simp [conjMatching'] at this; exact this),
      ?_, ?_⟩
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching', hbp.2.2.1]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank]
      simp [conjMatching', hbp.2.2.2]
  · intro hst
    refine ⟨isAcceptable_top _, fun i j hbp => hst.2 (e i) (e j) ?_⟩
    refine ⟨fun h => hbp.1 (e.injective h),
      fun h => hbp.2.1 (by apply e.injective; simpa [conjMatching'] using h), ?_, ?_⟩
    · have h1 := hbp.2.2.1
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
      simpa [conjMatching'] using h1
    · have h2 := hbp.2.2.2
      rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
      simpa [conjMatching'] using h2

private theorem reach_kStable_graphProfileTopToComplete_iff {α : Type*} [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α)) (e : Fin (Fintype.card α) ≃ α) {k : ℕ}
    (μ₀ : Matching α) :
    (∃ μ', KReachable (⊤ : SimpleGraph (Fin (Fintype.card α)))
             (graphProfileTopToComplete p e).partnerRank k (conjMatching' e μ₀) μ' ∧
           IsKStable (⊤ : SimpleGraph (Fin (Fintype.card α)))
             (graphProfileTopToComplete p e).partnerRank k μ') ↔
    (∃ μ', KReachable (⊤ : SimpleGraph α) p.rank k μ₀ μ' ∧
           IsKStable (⊤ : SimpleGraph α) p.rank k μ') := by
  have hcancel1 : ∀ μ : Matching α, conjMatching' e.symm (conjMatching' e μ) = μ := fun μ => by
    apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching']
  have hcancel2 : ∀ ν : Matching (Fin (Fintype.card α)),
      conjMatching' e (conjMatching' e.symm ν) = ν := fun ν => by
    apply Subtype.ext; apply Equiv.ext; intro x; simp [conjMatching']
  constructor
  · rintro ⟨ν, hr, hst⟩
    exact ⟨conjMatching' e.symm ν,
      hcancel1 μ₀ ▸ kReachable_conj_complete_from p e hr,
      (isKStable_conj_complete_iff' p e (conjMatching' e.symm ν)).mp ((hcancel2 ν).symm ▸ hst)⟩
  · rintro ⟨μ', hr, hst⟩
    exact ⟨conjMatching' e μ',
      kReachable_conj_complete_to p e hr,
      (isKStable_conj_complete_iff' p e μ').mpr hst⟩

/-- Complete strict preference profile on `Fin (Fintype.card (QBFV Φ k))`. -/
noncomputable def qbfCompleteProfile (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    CompleteProfile (Fintype.card (QBFV Φ k)) :=
  graphProfileTopToComplete (qbfCompProfile Φ hk) (Fintype.equivFin (QBFV Φ k)).symm

/-- Start matching on `Fin (Fintype.card (QBFV Φ k))` corresponding to `qbfStart Φ k`. -/
noncomputable def qbfCompleteStart (Φ : QBF) (k : ℕ) :
    Matching (Fin (Fintype.card (QBFV Φ k))) :=
  conjMatching' (Fintype.equivFin (QBFV Φ k)).symm (qbfStart Φ k)

/-- Complete-list equivalence on `CompleteProfile` for every `k ≥ 2`. -/
theorem reach_qbfCompleteProfile_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (⊤ : SimpleGraph (Fin (Fintype.card (QBFV Φ k))))
             (qbfCompleteProfile Φ hk).partnerRank k (qbfCompleteStart Φ k) μ' ∧
           IsKStable (⊤ : SimpleGraph (Fin (Fintype.card (QBFV Φ k))))
             (qbfCompleteProfile Φ hk).partnerRank k μ') ↔
      Φ.eval = true := by
  rw [qbfCompleteProfile, qbfCompleteStart, reach_kStable_graphProfileTopToComplete_iff]
  exact reach_qbfComp_iff Φ hk

/-- Specialization of `reach_qbfCompleteProfile_iff` to `k = 2`. -/
theorem reach_qbfCompleteProfile_2_iff (Φ : QBF) :
    (∃ μ', KReachable (⊤ : SimpleGraph (Fin (Fintype.card (QBFV Φ 2))))
             (qbfCompleteProfile Φ (by omega : 2 ≤ 2)).partnerRank 2 (qbfCompleteStart Φ 2) μ' ∧
           IsKStable (⊤ : SimpleGraph (Fin (Fintype.card (QBFV Φ 2))))
             (qbfCompleteProfile Φ (by omega : 2 ≤ 2)).partnerRank 2 μ') ↔
      Φ.eval = true :=
  reach_qbfCompleteProfile_iff Φ (by omega)

/-- Existential summary on `CompleteProfile N` for every `k ≥ 2`: there exist `N ≤ 104 * Φ.size + 4 * k`,
a strict complete preference profile `p : CompleteProfile N`, and an acceptable start matching
`μ₀ : Matching (Fin N)` on `⊤` such that reachability from `μ₀` to a `k`-stable matching holds
if and only if `Φ.eval = true`. -/
theorem exists_completeProfile_start_reach_kStable_iff_qbf (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (p : CompleteProfile N) (μ₀ : Matching (Fin N)),
      N ≤ 104 * Φ.size + 4 * k ∧
      IsAcceptable (⊤ : SimpleGraph (Fin N)) μ₀ ∧
      ((∃ μ', KReachable (⊤ : SimpleGraph (Fin N)) p.partnerRank k μ₀ μ' ∧
              IsKStable (⊤ : SimpleGraph (Fin N)) p.partnerRank k μ') ↔ Φ.eval = true) :=
  ⟨Fintype.card (QBFV Φ k), qbfCompleteProfile Φ hk, qbfCompleteStart Φ k,
    card_QBFV_le Φ k, isAcceptable_top (qbfCompleteStart Φ k), reach_qbfCompleteProfile_iff Φ hk⟩

end CompleteProfileTransport

end Roommates.Convergence.ReachQBFComplete
