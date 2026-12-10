import Convergence.ReachTargetBip2kCore

/-!
# Reachability Dynamics for Bipartite Degree-`2k` Target Reachability (`k ≥ 2`)

Proves `core_reach_iff`: for every `I : Inst2P2N` and `k ≥ 2`, the matching
`targetMatching I k` (which is `k`-stable for every `I` and `k ≥ 2`) is reachable from
`startMatching I k` via `k`-blocking pairs in `(liftGraph I hk, liftProfile I hk)` if and
only if `I.Satisfiable`.

- Soundness (`core_sound`): the closed global invariant `SoundInv` tracks that all pad pairs
  stay frozen (`PadsFrozen`), every variable gadget is either in its initial or locked-choice
  configuration (`VarInit ∨ VarLocked`), and every clause gadget not yet satisfied by a locked
  variable stays in its initial matching (`ClInit`).
- Completeness (`core_complete`): given a satisfying assignment `α`, a 4-phase sequence of
  `k`-blocking moves unlocks variable gadgets (`phase1_reach`), couples satisfying literals to
  clauses (`phase2_reach`), flips variable gadgets to `targetMatching` (`phase3_reach`), and
  finishes each clause 4-cycle (`phase4_reach`).
-/

namespace Roommates.Convergence.ReachTargetBip2k

open Roommates
open Roommates.Convergence

section Ranks

variable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)

theorem rank_padA_padB (u : CoreV I) (j : Fin (2 * k - 2)) :
    (liftProfile I hk).rank (.inr (u, j, false)) (.inr (u, j, true)) = 1 := by
  have hmem : Sum.inr (u, j, true) ∈ liftList I k (.inr (u, j, false)) := by
    simp only [liftList]; split_ifs <;> simp
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp only [liftList]; split_ifs <;> simp [idxOfDec]

theorem rank_padB_padA (u : CoreV I) (j : Fin (2 * k - 2)) :
    (liftProfile I hk).rank (.inr (u, j, true)) (.inr (u, j, false)) = 1 := by
  have hmem : Sum.inr (u, j, false) ∈ liftList I k (.inr (u, j, true)) := by
    simp [liftList]
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp [liftList, idxOfDec]

theorem rank_var_mate (v : I.Var) (pol s : Bool) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, pol, !s))) = 1 := by
  have hmem : Sum.inl (Sum.inl (v, pol, !s)) ∈ liftList I k (.inl (.inl (v, pol, s))) := by
    rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp only [liftList]
  cases I.portTo (v, pol, s) <;> simp [idxOfDec]

theorem rank_var_port {v : I.Var} {pol s : Bool} {c : I.Cl} {pt : ClPort}
    (hpt : I.portTo (v, pol, s) = some (c, pt)) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inr (c, pt.role))) = k + 1 := by
  have hmem : Sum.inl (Sum.inr (c, pt.role)) ∈ liftList I k (.inl (.inl (v, pol, s))) := by
    rw [mem_liftList_cl_of_var]; exact ⟨pt, rfl, hpt⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp only [liftList, hpt]
  have hnot1 : Sum.inl (Sum.inr (c, pt.role)) ∉
      ([Sum.inl (Sum.inl (v, pol, !s))] ++ padRange k (Sum.inl (v, pol, s)) 0 (k - 1) :
        List (LiftV I k)) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_mem (by simp), idxOfDec_append_of_mem (by simp),
      idxOfDec_append_of_notMem hnot1]
  simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]
  omega

theorem rank_var_opp_some {v : I.Var} {pol s : Bool} {cr : I.Cl × ClPort}
    (hpt : I.portTo (v, pol, s) = some cr) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, !pol, !s))) = 2 * k := by
  have hmem : Sum.inl (Sum.inl (v, !pol, !s)) ∈ liftList I k (.inl (.inl (v, pol, s))) := by
    rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp only [liftList, hpt]
  have hne : (!pol) ≠ pol := by cases pol <;> decide
  have hnot : Sum.inl (Sum.inl (v, !pol, !s)) ∉
      ([Sum.inl (Sum.inl (v, pol, !s))] ++ padRange k (Sum.inl (v, pol, s)) 0 (k - 1) ++
        [Sum.inl (Sum.inr (cr.1, cr.2.role))] ++
        padRange k (Sum.inl (v, pol, s)) (k - 1) (2 * k - 3) : List (LiftV I k)) := by
    simp [mem_padRange, hne]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]
  omega

theorem rank_var_opp_none {v : I.Var} {pol s : Bool}
    (hpt : I.portTo (v, pol, s) = none) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, !pol, !s))) = k + 1 := by
  have hmem : Sum.inl (Sum.inl (v, !pol, !s)) ∈ liftList I k (.inl (.inl (v, pol, s))) := by
    rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  simp only [liftList, hpt]
  have hne : (!pol) ≠ pol := by cases pol <;> decide
  have hnot : Sum.inl (Sum.inl (v, !pol, !s)) ∉
      ([Sum.inl (Sum.inl (v, pol, !s))] ++ padRange k (Sum.inl (v, pol, s)) 0 (k - 1) :
        List (LiftV I k)) := by
    simp [mem_padRange, hne]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]
  omega

theorem rank_var_opp_ge (v : I.Var) (pol s : Bool) :
    k + 1 ≤ (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, !pol, !s))) := by
  cases h : I.portTo (v, pol, s)
  · rw [rank_var_opp_none I hk h]
  · rw [rank_var_opp_some I hk h]; omega

theorem rank_var_opp_le (v : I.Var) (pol s : Bool) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, !pol, !s))) ≤ 2 * k := by
  cases h : I.portTo (v, pol, s)
  · rw [rank_var_opp_none I hk h]; omega
  · rw [rank_var_opp_some I hk h]

theorem rank_cl_ext_le {p : I.Var × Bool × Bool} {c : I.Cl} {pt : ClPort}
    (hpt : I.portTo p = some (c, pt)) :
    (liftProfile I hk).rank (.inl (.inr (c, pt.role))) (.inl (.inl p)) ≤ 2 := by
  have hmem : Sum.inl (Sum.inl p) ∈ liftList I k (.inl (.inr (c, pt.role))) := by
    rw [mem_liftList_var_of_cl]; exact ⟨pt, rfl, hpt⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hmem_ext : Sum.inl (Sum.inl p) ∈
      (extVars I c pt.role).map (fun q => (Sum.inl (Sum.inl q) : LiftV I k)) := by
    rw [List.mem_map]; exact ⟨p, (mem_extVars_iff I c pt.role p).2 ⟨pt, rfl, hpt⟩, rfl⟩
  have hidx := idxOfDec_lt_length_of_mem hmem_ext
  have hlen := extVars_len_le I c pt.role
  cases hr : pt.role <;> simp only [hr] at hmem_ext hidx hlen ⊢ <;> simp only [liftList]
  · rw [idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem (by simp [hmem_ext]),
        idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem hmem_ext]
    rw [List.length_map] at hidx; omega
  · rw [idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem (by simp [hmem_ext]),
        idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem hmem_ext]
    rw [List.length_map] at hidx; omega
  · rw [idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem (by simp [hmem_ext]),
        idxOfDec_append_of_notMem (by simp)]
    rw [List.length_map] at hidx; simp only [List.length_singleton]; omega
  · rw [idxOfDec_append_of_mem (by simp [hmem_ext]), idxOfDec_append_of_mem (by simp [hmem_ext]),
        idxOfDec_append_of_notMem (by simp)]
    rw [List.length_map] at hidx; simp only [List.length_singleton]; omega

theorem rank_x1_y2 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .x1))) (.inl (.inr (c, .y2))) = k + 1 := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.y2)) ∈ liftList I k (.inl (.inr (c, .x1))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .x1).length ≤ 2 := extVars_len_le I c .x1
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.y2)) ∉
      ((extVars I c .x1).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .x1)) 0 (k - (extVars I c .x1).length)) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_mem (by simp), idxOfDec_append_of_mem (by simp),
      idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]; omega

theorem rank_x2_y1 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .x2))) (.inl (.inr (c, .y1))) = k + 1 := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.y1)) ∈ liftList I k (.inl (.inr (c, .x2))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .x2).length ≤ 2 := extVars_len_le I c .x2
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.y1)) ∉
      ((extVars I c .x2).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .x2)) 0 (k - (extVars I c .x2).length)) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_mem (by simp), idxOfDec_append_of_mem (by simp),
      idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]; omega

theorem rank_x1_y1 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .x1))) (.inl (.inr (c, .y1))) = 2 * k := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.y1)) ∈ liftList I k (.inl (.inr (c, .x1))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .x1).length ≤ 2 := extVars_len_le I c .x1
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.y1)) ∉
      ((extVars I c .x1).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .x1)) 0 (k - (extVars I c .x1).length) ++
        [Sum.inl (Sum.inr (c, .y2))] ++
        padRange k (Sum.inr (c, .x1)) (k - (extVars I c .x1).length)
          (k - (extVars I c .x1).length + (k - 2))) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega

theorem rank_x2_y2 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .x2))) (.inl (.inr (c, .y2))) = 2 * k := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.y2)) ∈ liftList I k (.inl (.inr (c, .x2))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .x2).length ≤ 2 := extVars_len_le I c .x2
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.y2)) ∉
      ((extVars I c .x2).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .x2)) 0 (k - (extVars I c .x2).length) ++
        [Sum.inl (Sum.inr (c, .y1))] ++
        padRange k (Sum.inr (c, .x2)) (k - (extVars I c .x2).length)
          (k - (extVars I c .x2).length + (k - 2))) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega

theorem rank_y1_x2 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .y1))) (.inl (.inr (c, .x2))) = 1 := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.x2)) ∈ liftList I k (.inl (.inr (c, .y1))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]; simp [liftList, idxOfDec]

theorem rank_y2_x1 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .y2))) (.inl (.inr (c, .x1))) = 1 := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.x1)) ∈ liftList I k (.inl (.inr (c, .y2))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]; simp [liftList, idxOfDec]

theorem rank_y1_x1 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .y1))) (.inl (.inr (c, .x1))) = 2 * k := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.x1)) ∈ liftList I k (.inl (.inr (c, .y1))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .y1).length ≤ 1 := extVars_len_le I c .y1
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.x1)) ∉
      ([Sum.inl (Sum.inr (c, .x2))] ++
        (extVars I c .y1).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .y1)) 0 (2 * k - 2 - (extVars I c .y1).length)) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]; omega

theorem rank_y2_x2 (c : I.Cl) :
    (liftProfile I hk).rank (.inl (.inr (c, .y2))) (.inl (.inr (c, .x2))) = 2 * k := by
  have hmem : Sum.inl (Sum.inr (c, ClRole.x2)) ∈ liftList I k (.inl (.inr (c, .y2))) := by
    rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  have hlen : (extVars I c .y2).length ≤ 1 := extVars_len_le I c .y2
  simp only [liftList, List.length_map]
  have hnot : Sum.inl (Sum.inr (c, ClRole.x2)) ∉
      ([Sum.inl (Sum.inr (c, .x1))] ++
        (extVars I c .y2).map (fun p => (Sum.inl (Sum.inl p) : LiftV I k)) ++
        padRange k (Sum.inr (c, .y2)) 0 (2 * k - 2 - (extVars I c .y2).length)) := by
    simp [mem_padRange]
  rw [idxOfDec_append_of_notMem hnot]
  simp only [List.length_append, List.length_map, List.length_singleton, idxOfDec, ite_true]
  rw [padRange_length k _ (by omega) (by omega)]; omega

theorem rank_self_var_some {v : I.Var} {pol s : Bool} {cr : I.Cl × ClPort}
    (hpt : I.portTo (v, pol, s) = some cr) :
    (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, pol, s))) = 2 * k + 1 := by
  rw [(liftProfile I hk).rank_self, liftGraph_degree_eq]
  simp only [liftList, hpt, List.length_append, List.length_singleton]
  rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega

theorem rank_self_var_ge (v : I.Var) (pol s : Bool) :
    k + 2 ≤ (liftProfile I hk).rank (.inl (.inl (v, pol, s))) (.inl (.inl (v, pol, s))) := by
  rw [(liftProfile I hk).rank_self, liftGraph_degree_eq]
  simp only [liftList]
  cases I.portTo (v, pol, s)
  · simp only [List.length_append, List.length_singleton]
    rw [padRange_length k _ (by omega) (by omega)]; omega
  · simp only [List.length_append, List.length_singleton]
    rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega

theorem rank_self_cl (c : I.Cl) (r : ClRole) :
    (liftProfile I hk).rank (.inl (.inr (c, r))) (.inl (.inr (c, r))) = 2 * k + 1 := by
  rw [(liftProfile I hk).rank_self, liftGraph_degree_eq]
  have hlen := extVars_len_le I c r
  cases r <;> simp only [liftList, List.length_append, List.length_map, List.length_singleton] at hlen ⊢
  · rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
  · rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
  · rw [padRange_length k _ (by omega) (by omega)]; omega
  · rw [padRange_length k _ (by omega) (by omega)]; omega

end Ranks

section Soundness

variable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)

/-- All pad chains `pA(u, j) - pB(u, j)` are matched to each other. -/
def PadsFrozen (μ : Matching (LiftV I k)) : Prop :=
  ∀ (u : CoreV I) (j : Fin (2 * k - 2)), μ.val (.inr (u, j, false)) = .inr (u, j, true)

/-- Variable `v` is in its initial cross-matched configuration. -/
def VarInit (μ : Matching (LiftV I k)) (v : I.Var) : Prop :=
  ∀ pol s : Bool, μ.val (.inl (.inl (v, pol, s))) = .inl (.inl (v, !pol, !s))

/-- Literal `(v, pol)` is locked to its parallel mate `(v, pol, F) - (v, pol, T)`. -/
def VarLocked (μ : Matching (LiftV I k)) (v : I.Var) (pol : Bool) : Prop :=
  ∀ s : Bool, μ.val (.inl (.inl (v, pol, s))) = .inl (.inl (v, pol, !s))

/-- Clause `c` is in its initial `x1-y1, x2-y2` configuration. -/
def ClInit (μ : Matching (LiftV I k)) (c : I.Cl) : Prop :=
  μ.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .y1)) ∧
  μ.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .y2))

/-- Soundness invariant preserved by every `k`-blocking step from `startMatching`. -/
def SoundInv (μ : Matching (LiftV I k)) : Prop :=
  PadsFrozen I μ ∧
  ∃ α : I.Var → Bool,
    (∀ v, VarInit I μ v ∨ VarLocked I μ v (!α v)) ∧
    (∀ c, ClInit I μ c ∨ ∃ v pol, I.LitIn c v pol ∧ ¬ VarInit I μ v ∧ α v = pol)

private theorem PadsFrozen.apply_padB {μ : Matching (LiftV I k)} (hp : PadsFrozen I μ)
    (u : CoreV I) (j : Fin (2 * k - 2)) :
    μ.val (.inr (u, j, true)) = .inr (u, j, false) := by
  rw [← hp u j, μ.2]

private theorem ClInit.apply_y1 {μ : Matching (LiftV I k)} {c : I.Cl} (hc : ClInit I μ c) :
    μ.val (.inl (.inr (c, .y1))) = .inl (.inr (c, .x1)) := by
  rw [← hc.1, μ.2]

private theorem ClInit.apply_y2 {μ : Matching (LiftV I k)} {c : I.Cl} (hc : ClInit I μ c) :
    μ.val (.inl (.inr (c, .y2))) = .inl (.inr (c, .x2)) := by
  rw [← hc.2, μ.2]

private theorem VarLocked.not_varInit {μ : Matching (LiftV I k)} {v : I.Var} {pol : Bool}
    (hl : VarLocked I μ v pol) : ¬ VarInit I μ v := by
  intro hi
  have h1 := hl false; have h2 := hi pol false
  rw [h1] at h2; cases pol <;> simp at h2

private theorem not_endpoint_of_rank_one {μ : Matching (LiftV I k)} {i j u : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j)
    (hu : (liftProfile I hk).rank u (μ.val u) = 1) : u ≠ i ∧ u ≠ j := by
  rcases hb with ⟨_, _, hi, hj⟩
  constructor
  · rintro rfl; have hpos := (liftProfile I hk).rank_pos u j; omega
  · rintro rfl; have hpos := (liftProfile I hk).rank_pos u i; omega

private theorem blockingMove_apply_of_rank_one {μ : Matching (LiftV I k)} {i j u : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j)
    (hu : (liftProfile I hk).rank u (μ.val u) = 1)
    (hmu : (liftProfile I hk).rank (μ.val u) u = 1) :
    (blockingMove μ ((liftGraph I hk).ne_of_adj hb.1) hb.2.1).val u = μ.val u := by
  have h1 := not_endpoint_of_rank_one I hk hb hu
  have h2 := not_endpoint_of_rank_one I hk hb (u := μ.val u) (by rw [μ.2 u]; exact hmu)
  have hmi : u ≠ μ.val i := fun h => h2.1 (by rw [h, μ.2])
  have hmj : u ≠ μ.val j := fun h => h2.2 (by rw [h, μ.2])
  exact blockingMove_apply_other μ _ _ h1.1 h1.2 hmi hmj

private theorem padsFrozen_not_endpoint {μ : Matching (LiftV I k)} (hp : PadsFrozen I μ)
    {i j : LiftV I k} (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j)
    (u : CoreV I) (idx : Fin (2 * k - 2)) (b : Bool) :
    Sum.inr (u, idx, b) ≠ i ∧ Sum.inr (u, idx, b) ≠ j := by
  refine not_endpoint_of_rank_one I hk hb ?_
  cases b
  · rw [hp u idx]; exact rank_padA_padB I hk u idx
  · rw [hp.apply_padB I u idx]; exact rank_padB_padA I hk u idx

private theorem padsFrozen_step {μ : Matching (LiftV I k)} (hp : PadsFrozen I μ)
    {i j : LiftV I k} (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j) :
    PadsFrozen I (blockingMove μ ((liftGraph I hk).ne_of_adj hb.1) hb.2.1) := by
  intro u idx
  rw [blockingMove_apply_of_rank_one I hk hb]
  · exact hp u idx
  · rw [hp u idx]; exact rank_padA_padB I hk u idx
  · rw [hp u idx]; exact rank_padB_padA I hk u idx

private theorem varLocked_step {μ : Matching (LiftV I k)} {v : I.Var} {pol : Bool}
    (hl : VarLocked I μ v pol) {i j : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j) :
    VarLocked I (blockingMove μ ((liftGraph I hk).ne_of_adj hb.1) hb.2.1) v pol := by
  intro s
  rw [blockingMove_apply_of_rank_one I hk hb]
  · exact hl s
  · rw [hl s]; exact rank_var_mate I hk v pol s
  · rw [hl s]; simpa using rank_var_mate I hk v pol (!s)

private theorem not_block_var_cl_of_varInit {μ : Matching (LiftV I k)} {v : I.Var}
    (hv : VarInit I μ v) {pol s : Bool} {c : I.Cl} {r : ClRole}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
      (.inl (.inl (v, pol, s))) (.inl (.inr (c, r)))) : False := by
  have hadj : Sum.inl (Sum.inr (c, r)) ∈ liftList I k (.inl (.inl (v, pol, s))) := hb.1
  rw [mem_liftList_cl_of_var] at hadj
  rcases hadj with ⟨pt, rfl, hpt⟩
  have h1 := rank_var_port I hk hpt
  have h2 := rank_var_opp_le I hk v pol s
  have hle := hb.2.2.1
  rw [hv pol s] at hle
  omega

private theorem not_block_cl_cl_of_clInit {μ : Matching (LiftV I k)} {c : I.Cl}
    (hc : ClInit I μ c) {r₁ r₂ : ClRole}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
      (.inl (.inr (c, r₁))) (.inl (.inr (c, r₂)))) : False := by
  have hadj : Sum.inl (Sum.inr (c, r₂)) ∈ liftList I k (.inl (.inr (c, r₁))) := hb.1
  rw [mem_liftList_cl_of_cl] at hadj
  rcases hb with ⟨_, hne, h1, h2⟩
  cases r₁ <;> cases r₂ <;> simp [clRoleSide] at hadj
  · exact hne hc.1
  · rw [hc.1, rank_x1_y2 I hk c, rank_x1_y1 I hk c] at h1; omega
  · rw [hc.2, rank_x2_y1 I hk c, rank_x2_y2 I hk c] at h1; omega
  · exact hne hc.2
  · exact hne (hc.apply_y1 I)
  · rw [hc.2, rank_x2_y1 I hk c, rank_x2_y2 I hk c] at h2; omega
  · rw [hc.1, rank_x1_y2 I hk c, rank_x1_y1 I hk c] at h2; omega
  · exact hne (hc.apply_y2 I)

private theorem isKBlockingPair_symm {μ : Matching (LiftV I k)} {i j : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ i j) :
    IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ j i := by
  rcases hb with ⟨hadj, hne, h1, h2⟩
  refine ⟨hadj.symm, fun h => hne (by rw [← h, μ.2]), h2, h1⟩

private theorem block_of_varInit_endpoint {μ : Matching (LiftV I k)} (hp : PadsFrozen I μ)
    {v : I.Var} (hv : VarInit I μ v) {pol s : Bool} {b : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
      (.inl (.inl (v, pol, s))) b) : b = .inl (.inl (v, pol, !s)) := by
  rcases b with (⟨v', pol', s'⟩ | ⟨c, r⟩) | ⟨u, idx, fb⟩
  · have hadj : Sum.inl (Sum.inl (v', pol', s')) ∈ liftList I k (.inl (.inl (v, pol, s))) := hb.1
    rw [mem_liftList_var_of_var] at hadj
    rcases hadj with ⟨rfl, rfl⟩
    have hne := hb.2.1; rw [hv pol s] at hne
    cases pol <;> cases pol' <;> simp_all
  · exact absurd hb (not_block_var_cl_of_varInit I hk hv)
  · exact absurd rfl (padsFrozen_not_endpoint I hk hp hb u idx fb).2

private theorem clInit_broken_witness {μ : Matching (LiftV I k)} (hp : PadsFrozen I μ)
    {c : I.Cl} (hc : ClInit I μ c) {r : ClRole} {b : LiftV I k}
    (hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
      (.inl (.inr (c, r))) b) :
    ∃ v pol s, b = .inl (.inl (v, pol, s)) ∧ I.LitIn c v pol ∧ ¬ VarInit I μ v := by
  rcases b with (⟨v, pol, s⟩ | ⟨c', r'⟩) | ⟨u, idx, fb⟩
  · have hadj : Sum.inl (Sum.inl (v, pol, s)) ∈ liftList I k (.inl (.inr (c, r))) := hb.1
    rw [mem_liftList_var_of_cl] at hadj
    rcases hadj with ⟨pt, _, hpt⟩
    refine ⟨v, pol, s, rfl, ⟨s, pt, hpt⟩, fun hv => ?_⟩
    exact not_block_var_cl_of_varInit I hk hv (isKBlockingPair_symm I hk hb)
  · have hadj : Sum.inl (Sum.inr (c', r')) ∈ liftList I k (.inl (.inr (c, r))) := hb.1
    rw [mem_liftList_cl_of_cl] at hadj
    rcases hadj with ⟨rfl, _⟩
    exact absurd hb (not_block_cl_cl_of_clInit I hk hc)
  · exact absurd rfl (padsFrozen_not_endpoint I hk hp hb u idx fb).2

theorem soundInv_start : SoundInv I (startMatching I k) := by
  refine ⟨fun u j => rfl, fun _ => false, ?_, ?_⟩
  · intro v; left; intro pol s; rfl
  · intro c; left; exact ⟨rfl, rfl⟩

theorem soundInv_step {μ μ' : Matching (LiftV I k)}
    (hinv : SoundInv I μ) (hstep : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ') :
    SoundInv I μ' := by
  rcases hinv with ⟨hp, α, hvar, hcl⟩
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  set μ' := blockingMove μ ((liftGraph I hk).ne_of_adj hb.1) hb.2.1
  refine ⟨padsFrozen_step I hk hp hb, ?_⟩
  by_cases hcaseA : ∃ v₀ pol₀ s₀, VarInit I μ v₀ ∧
      (i = .inl (.inl (v₀, pol₀, s₀)) ∨ j = .inl (.inl (v₀, pol₀, s₀)))
  · rcases hcaseA with ⟨v₀, pol₀, s₀, hv₀, hij⟩
    have hpair : (i = .inl (.inl (v₀, pol₀, s₀)) ∧ j = .inl (.inl (v₀, pol₀, !s₀))) ∨
        (j = .inl (.inl (v₀, pol₀, s₀)) ∧ i = .inl (.inl (v₀, pol₀, !s₀))) := by
      rcases hij with rfl | rfl
      · left; exact ⟨rfl, block_of_varInit_endpoint I hk hp hv₀ hb⟩
      · right; exact ⟨rfl, block_of_varInit_endpoint I hk hp hv₀ (isKBlockingPair_symm I hk hb)⟩
    have hother : ∀ x : LiftV I k, (∀ pol s, x ≠ .inl (.inl (v₀, pol, s))) → μ'.val x = μ.val x := by
      intro x hx
      apply blockingMove_apply_other
      · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hx _ _
      · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> exact hx _ _
      · rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> (rw [hv₀]; exact hx _ _)
      · rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> (rw [hv₀]; exact hx _ _)
    refine ⟨Function.update α v₀ (!pol₀), ?_, ?_⟩
    · intro v
      by_cases hv : v = v₀
      · subst hv; right
        simp only [Function.update_self, Bool.not_not]
        intro s
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hs : s = s₀
          · subst hs; exact blockingMove_apply_left μ _ _
          · have hne : s = !s₀ := by cases s <;> cases s₀ <;> first | rfl | exact absurd rfl hs
            subst hne; rw [Bool.not_not]; exact blockingMove_apply_right μ _ _
        · by_cases hs : s = s₀
          · subst hs; exact blockingMove_apply_right μ _ _
          · have hne : s = !s₀ := by cases s <;> cases s₀ <;> first | rfl | exact absurd rfl hs
            subst hne; rw [Bool.not_not]; exact blockingMove_apply_left μ _ _
      · rw [Function.update_of_ne hv]
        rcases hvar v with hvi | hvl
        · left; intro pol s; rw [hother _ (fun _ _ h => by cases h; exact hv rfl)]; exact hvi pol s
        · right; exact varLocked_step I hk hvl hb
    · intro c
      rcases hcl c with hci | ⟨v, pol, hlit, hnvi, hα⟩
      · left; exact ⟨by rw [hother _ (fun _ _ h => by cases h)]; exact hci.1,
                     by rw [hother _ (fun _ _ h => by cases h)]; exact hci.2⟩
      · right
        have hne : v ≠ v₀ := fun h => hnvi (h ▸ hv₀)
        refine ⟨v, pol, hlit, ?_, by rw [Function.update_of_ne hne]; exact hα⟩
        intro hvi'; apply hnvi; intro p s
        rw [← hother _ (fun _ _ h => by cases h; exact hne rfl)]; exact hvi' p s
  · push_neg at hcaseA
    have hvar_init_stay : ∀ v, VarInit I μ v → VarInit I μ' v := by
      intro v hv pol s
      rw [← hv pol s]
      apply blockingMove_apply_other
      · exact (hcaseA v pol s hv).1.symm
      · exact (hcaseA v pol s hv).2.symm
      · intro h; apply (hcaseA v (!pol) (!s) hv).1
        have h' := congrArg μ.val h; rw [μ.2, hv pol s] at h'; exact h'.symm
      · intro h; apply (hcaseA v (!pol) (!s) hv).2
        have h' := congrArg μ.val h; rw [μ.2, hv pol s] at h'; exact h'.symm
    have hnot_init_stay : ∀ v, ¬ VarInit I μ v → ¬ VarInit I μ' v := by
      intro v hnv
      rcases hvar v with hvi | hvl
      · exact absurd hvi hnv
      · exact (varLocked_step I hk hvl hb).not_varInit I
    refine ⟨α, ?_, ?_⟩
    · intro v
      rcases hvar v with hvi | hvl
      · left; exact hvar_init_stay v hvi
      · right; exact varLocked_step I hk hvl hb
    · intro c
      rcases hcl c with hci | ⟨v, pol, hlit, hnvi, hα⟩
      · by_cases hci' : ClInit I μ' c
        · left; exact hci'
        · right
          have htouch : ∃ r : ClRole, i = .inl (.inr (c, r)) ∨ j = .inl (.inr (c, r)) := by
            by_contra hno; push_neg at hno
            have hstay : ∀ r : ClRole, μ'.val (.inl (.inr (c, r))) = μ.val (.inl (.inr (c, r))) := by
              intro r
              have hm : ∃ r', μ.val (.inl (.inr (c, r))) = .inl (.inr (c, r')) := by
                cases r
                · exact ⟨.y1, hci.1⟩
                · exact ⟨.y2, hci.2⟩
                · exact ⟨.x1, hci.apply_y1 I⟩
                · exact ⟨.x2, hci.apply_y2 I⟩
              rcases hm with ⟨r', hr'⟩
              apply blockingMove_apply_other
              · exact (hno r).1.symm
              · exact (hno r).2.symm
              · intro h; apply (hno r').1
                have h2 := congrArg μ.val h; rw [μ.2, hr'] at h2; exact h2.symm
              · intro h; apply (hno r').2
                have h2 := congrArg μ.val h; rw [μ.2, hr'] at h2; exact h2.symm
            exact hci' ⟨by rw [hstay .x1]; exact hci.1, by rw [hstay .x2]; exact hci.2⟩
          rcases htouch with ⟨r, rfl | rfl⟩
          · rcases clInit_broken_witness I hk hp hci hb with ⟨v, pol, s, rfl, hlit, hnvi⟩
            rcases hvar v with hvi | hvl
            · exact absurd hvi hnvi
            · have hne_pol : pol ≠ !α v := by
                rintro rfl
                exact (not_endpoint_of_rank_one I hk hb (by rw [hvl s]; exact rank_var_mate I hk v (!α v) s)).2 rfl
              refine ⟨v, pol, hlit, hnot_init_stay v hnvi, by cases h1 : α v <;> cases pol <;> first | rfl | (rw [h1] at hne_pol; exact absurd rfl hne_pol)⟩
          · rcases clInit_broken_witness I hk hp hci (isKBlockingPair_symm I hk hb) with
              ⟨v, pol, s, rfl, hlit, hnvi⟩
            rcases hvar v with hvi | hvl
            · exact absurd hvi hnvi
            · have hne_pol : pol ≠ !α v := by
                rintro rfl
                exact (not_endpoint_of_rank_one I hk hb (by rw [hvl s]; exact rank_var_mate I hk v (!α v) s)).1 rfl
              refine ⟨v, pol, hlit, hnot_init_stay v hnvi, by cases h1 : α v <;> cases pol <;> first | rfl | (rw [h1] at hne_pol; exact absurd rfl hne_pol)⟩
      · right; exact ⟨v, pol, hlit, hnot_init_stay v hnvi, hα⟩

theorem core_sound (hreach : KReachable (liftGraph I hk) (liftProfile I hk).rank k
    (startMatching I k) (targetMatching I k)) : I.Satisfiable := by
  have hinv_all : ∀ μ, KReachable (liftGraph I hk) (liftProfile I hk).rank k
      (startMatching I k) μ → SoundInv I μ := by
    intro μ h
    induction h with
    | refl => exact soundInv_start I
    | tail _ hstep ih => exact soundInv_step I hk ih hstep
  have hinv : SoundInv I (targetMatching I k) := hinv_all _ hreach
  rcases hinv with ⟨_, α, _, hcl⟩
  refine ⟨α, fun c => ?_⟩
  rcases hcl c with hci | ⟨v, pol, hlit, _, hα⟩
  · exfalso; have h1 := hci.1; simp [targetFun] at h1
  · exact ⟨v, pol, hlit, hα⟩

end Soundness
section Completeness

variable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)

private theorem blockingMove_apply_abandoned_left {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) (hmi : μ.val i ≠ i) :
    (blockingMove μ hij hneq).val (μ.val i) = μ.val i := by
  simp [blockingMove, blockingMoveFun, hmi, hneq]

private theorem blockingMove_apply_abandoned_right {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j) (hmj : μ.val j ≠ j) :
    (blockingMove μ hij hneq).val (μ.val j) = μ.val j := by
  have hneq' : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.2])
  simp [blockingMove, blockingMoveFun, hneq', hmj]

private def clMate : ClRole → ClRole
  | .x1 => .y1
  | .y1 => .x1
  | .x2 => .y2
  | .y2 => .x2

private theorem clMate_ne (r : ClRole) : clMate r ≠ r := by cases r <;> decide

private theorem rank_cl_clMate (c : I.Cl) (r : ClRole) :
    (liftProfile I hk).rank (.inl (.inr (c, r))) (.inl (.inr (c, clMate r))) = 2 * k := by
  cases r
  · exact rank_x1_y1 I hk c
  · exact rank_x2_y2 I hk c
  · exact rank_y1_x1 I hk c
  · exact rank_y2_x2 I hk c

private def Phase1Spec (α : I.Var → Bool) (S : Finset I.Var) (μ : Matching (LiftV I k)) : Prop :=
  PadsFrozen I μ ∧
  (∀ c, ClInit I μ c) ∧
  (∀ v ∈ S, ∀ s : Bool,
    μ.val (.inl (.inl (v, !α v, s))) = .inl (.inl (v, !α v, !s)) ∧
    μ.val (.inl (.inl (v, α v, s))) = .inl (.inl (v, α v, s))) ∧
  (∀ v ∉ S, VarInit I μ v)

private theorem phase1_reach (α : I.Var → Bool) (S : Finset I.Var) :
    ∃ μ, KReachable (liftGraph I hk) (liftProfile I hk).rank k (startMatching I k) μ ∧
      IsAcceptable (liftGraph I hk) μ ∧ Phase1Spec I α S μ := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨startMatching I k, Relation.ReflTransGen.refl, startMatching_isAcceptable I hk, ?_⟩
    exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ _ _ => rfl⟩
  | @insert v₀ S hv₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hcl, hS, hnotS⟩
    have hvinit : VarInit I μ v₀ := hnotS v₀ hv₀
    have hadj : (liftGraph I hk).Adj (.inl (.inl (v₀, !α v₀, false))) (.inl (.inl (v₀, !α v₀, true))) := by
      change _ ∈ liftList I k _; rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
    have hneq : μ.val (.inl (.inl (v₀, !α v₀, false))) ≠ .inl (.inl (v₀, !α v₀, true)) := by
      rw [hvinit (!α v₀) false]
      intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      cases hα : α v₀ <;> simp [hα] at h
    have hbi : (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, false))) (.inl (.inl (v₀, !α v₀, true))) + k ≤
        (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, false))) (μ.val (.inl (.inl (v₀, !α v₀, false)))) := by
      rw [hvinit (!α v₀) false]
      have h1 : (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, false))) (.inl (.inl (v₀, !α v₀, true))) = 1 :=
        rank_var_mate I hk v₀ (!α v₀) false
      have h2 := rank_var_opp_ge I hk v₀ (!α v₀) false
      omega
    have hbj : (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, true))) (.inl (.inl (v₀, !α v₀, false))) + k ≤
        (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, true))) (μ.val (.inl (.inl (v₀, !α v₀, true)))) := by
      rw [hvinit (!α v₀) true]
      have h1 : (liftProfile I hk).rank (.inl (.inl (v₀, !α v₀, true))) (.inl (.inl (v₀, !α v₀, false))) = 1 :=
        rank_var_mate I hk v₀ (!α v₀) true
      have h2 := rank_var_opp_ge I hk v₀ (!α v₀) true
      omega
    have hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
        (.inl (.inl (v₀, !α v₀, false))) (.inl (.inl (v₀, !α v₀, true))) :=
      ⟨hadj, hneq, hbi, hbj⟩
    let μ' := blockingMove μ ((liftGraph I hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ' :=
      ⟨hacc, _, _, hb, rfl⟩
    have hother : ∀ x : LiftV I k, (∀ pol s, x ≠ .inl (.inl (v₀, pol, s))) → μ'.val x = μ.val x := by
      intro x hx
      refine blockingMove_apply_other μ _ _ (hx _ _) (hx _ _) ?_ ?_
      · rw [hvinit]; exact hx _ _
      · rw [hvinit]; exact hx _ _
    refine ⟨μ', hreach.tail hstep, hstep.isAcceptable_right, padsFrozen_step I hk hp hb, ?_, ?_, ?_⟩
    · intro c; exact ⟨by rw [hother _ (fun _ _ h => by cases h)]; exact (hcl c).1,
                      by rw [hother _ (fun _ _ h => by cases h)]; exact (hcl c).2⟩
    · intro v hv s
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · constructor
        · cases s
          · exact blockingMove_apply_left μ _ _
          · exact blockingMove_apply_right μ _ _
        · cases s
          · have hm : μ.val (.inl (.inl (v, !α v, true))) = .inl (.inl (v, α v, false)) := by
              simpa using hvinit (!α v) true
            rw [← hm]; exact blockingMove_apply_abandoned_right μ _ _ (by
              rw [hm]; intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
              cases hα : α v <;> simp [hα] at h)
          · have hm : μ.val (.inl (.inl (v, !α v, false))) = .inl (.inl (v, α v, true)) := by
              simpa using hvinit (!α v) false
            rw [← hm]; exact blockingMove_apply_abandoned_left μ _ _ (by
              rw [hm]; intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
              cases hα : α v <;> simp [hα] at h)
      · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hvS)
        exact ⟨by rw [hother _ (fun _ _ h => by cases h; exact hne rfl)]; exact (hS v hvS s).1,
               by rw [hother _ (fun _ _ h => by cases h; exact hne rfl)]; exact (hS v hvS s).2⟩
    · intro v hv pol s
      have hne : v ≠ v₀ := fun h => hv (h ▸ Finset.mem_insert_self v₀ S)
      have hv' : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
      rw [hother _ (fun _ _ h => by cases h; exact hne rfl)]
      exact hnotS v hv' pol s

private def Phase2Spec (α : I.Var → Bool) (pick : I.Cl → (I.Var × Bool × Bool) × ClPort)
    (T : Finset I.Cl) (μ : Matching (LiftV I k)) : Prop :=
  PadsFrozen I μ ∧
  (∀ (v : I.Var) (s : Bool), μ.val (.inl (.inl (v, !α v, s))) = .inl (.inl (v, !α v, !s))) ∧
  (∀ (v : I.Var) (s : Bool), (∀ c ∈ T, (pick c).1 ≠ (v, α v, s)) →
    μ.val (.inl (.inl (v, α v, s))) = .inl (.inl (v, α v, s))) ∧
  (∀ c ∈ T,
    μ.val (.inl (.inl (pick c).1)) = .inl (.inr (c, (pick c).2.role)) ∧
    μ.val (.inl (.inr (c, clMate (pick c).2.role))) = .inl (.inr (c, clMate (pick c).2.role)) ∧
    (∀ r : ClRole, r ≠ (pick c).2.role → r ≠ clMate (pick c).2.role →
      μ.val (.inl (.inr (c, r))) = .inl (.inr (c, clMate r)))) ∧
  (∀ c ∉ T, ClInit I μ c)

private theorem phase2_reach (α : I.Var → Bool) (pick : I.Cl → (I.Var × Bool × Bool) × ClPort)
    (hpick_port : ∀ c, I.portTo (pick c).1 = some (c, (pick c).2))
    (hpick_pol : ∀ c, (pick c).1.2.1 = α (pick c).1.1)
    {μ₁ : Matching (LiftV I k)} (hacc₁ : IsAcceptable (liftGraph I hk) μ₁)
    (hp1 : Phase1Spec I α Finset.univ μ₁) (T : Finset I.Cl) :
    ∃ μ, KReachable (liftGraph I hk) (liftProfile I hk).rank k μ₁ μ ∧
      IsAcceptable (liftGraph I hk) μ ∧ Phase2Spec I α pick T μ := by
  have hpick_inj : ∀ c₁ c₂, (pick c₁).1 = (pick c₂).1 → c₁ = c₂ := by
    intro c₁ c₂ h
    have h1 := hpick_port c₁; rw [h, hpick_port c₂] at h1; cases h1; rfl
  induction T using Finset.induction_on with
  | empty =>
    rcases hp1 with ⟨hp, hcl, hS, _⟩
    refine ⟨μ₁, Relation.ReflTransGen.refl, hacc₁, hp,
      fun v s => (hS v (Finset.mem_univ v) s).1,
      fun v s _ => (hS v (Finset.mem_univ v) s).2,
      fun _ h => absurd h (Finset.notMem_empty _), fun c _ => hcl c⟩
  | @insert c₀ T hc₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hlocked, hfree, hT, hnotT⟩
    have hcinit : ClInit I μ c₀ := hnotT c₀ hc₀
    have hp0_eq : (pick c₀).1 = ((pick c₀).1.1, α (pick c₀).1.1, (pick c₀).1.2.2) := by
      rcases h : (pick c₀).1 with ⟨v, pol, s⟩
      have hpol := hpick_pol c₀; rw [h] at hpol; exact Prod.ext rfl (Prod.ext hpol rfl)
    have hi_self : μ.val (.inl (.inl (pick c₀).1)) = .inl (.inl (pick c₀).1) := by
      rw [hp0_eq]
      exact hfree (pick c₀).1.1 (pick c₀).1.2.2 (fun c hc hEq =>
        hc₀ (hpick_inj c c₀ (by rw [hEq, ← hp0_eq]) ▸ hc))
    have hj_mate : μ.val (.inl (.inr (c₀, (pick c₀).2.role))) =
        .inl (.inr (c₀, clMate (pick c₀).2.role)) := by
      cases hr : (pick c₀).2.role <;> simp only [clMate]
      · exact hcinit.1
      · exact hcinit.2
      · exact hcinit.apply_y1 I
      · exact hcinit.apply_y2 I
    have hadj : (liftGraph I hk).Adj (.inl (.inl (pick c₀).1)) (.inl (.inr (c₀, (pick c₀).2.role))) := by
      change _ ∈ liftList I k _; rw [mem_liftList_cl_of_var]
      exact ⟨(pick c₀).2, rfl, hpick_port c₀⟩
    have hneq : μ.val (.inl (.inl (pick c₀).1)) ≠ .inl (.inr (c₀, (pick c₀).2.role)) := by
      rw [hi_self]; intro h; cases h
    have hbi : (liftProfile I hk).rank (.inl (.inl (pick c₀).1)) (.inl (.inr (c₀, (pick c₀).2.role))) + k ≤
        (liftProfile I hk).rank (.inl (.inl (pick c₀).1)) (μ.val (.inl (.inl (pick c₀).1))) := by
      rw [hi_self]
      have h1 : (liftProfile I hk).rank (.inl (.inl (pick c₀).1)) (.inl (.inr (c₀, (pick c₀).2.role))) = k + 1 :=
        rank_var_port I hk (hpick_port c₀)
      have h2 : (liftProfile I hk).rank (.inl (.inl (pick c₀).1)) (.inl (.inl (pick c₀).1)) = 2 * k + 1 :=
        rank_self_var_some I hk (hpick_port c₀)
      omega
    have hbj : (liftProfile I hk).rank (.inl (.inr (c₀, (pick c₀).2.role))) (.inl (.inl (pick c₀).1)) + k ≤
        (liftProfile I hk).rank (.inl (.inr (c₀, (pick c₀).2.role))) (μ.val (.inl (.inr (c₀, (pick c₀).2.role)))) := by
      rw [hj_mate, rank_cl_clMate I hk c₀ (pick c₀).2.role]
      have h1 := rank_cl_ext_le I hk (hpick_port c₀)
      omega
    have hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
        (.inl (.inl (pick c₀).1)) (.inl (.inr (c₀, (pick c₀).2.role))) :=
      ⟨hadj, hneq, hbi, hbj⟩
    let μ' := blockingMove μ ((liftGraph I hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ' :=
      ⟨hacc, _, _, hb, rfl⟩
    have hother : ∀ x : LiftV I k, x ≠ .inl (.inl (pick c₀).1) →
        x ≠ .inl (.inr (c₀, (pick c₀).2.role)) →
        x ≠ .inl (.inr (c₀, clMate (pick c₀).2.role)) → μ'.val x = μ.val x := by
      intro x hxi hxj hxm
      exact blockingMove_apply_other μ _ _ hxi hxj (by rw [hi_self]; exact hxi) (by rw [hj_mate]; exact hxm)
    refine ⟨μ', hreach.tail hstep, hstep.isAcceptable_right, padsFrozen_step I hk hp hb, ?_, ?_, ?_, ?_⟩
    · intro v s
      exact varLocked_step I hk (fun s' => hlocked v s') hb s
    · intro v s hnot
      have hxi : (Sum.inl (Sum.inl (v, α v, s)) : LiftV I k) ≠ .inl (.inl (pick c₀).1) := fun h => by
        simp only [Sum.inl.injEq] at h; exact hnot c₀ (Finset.mem_insert_self c₀ T) h.symm
      rw [hother _ hxi (by simp) (by simp)]
      exact hfree v s (fun c hc => hnot c (Finset.mem_insert_of_mem hc))
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcT
      · refine ⟨blockingMove_apply_left μ _ _, ?_, ?_⟩
        · rw [← hj_mate]
          exact blockingMove_apply_abandoned_right μ _ _ (by
            rw [hj_mate]; intro h; simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
            exact clMate_ne (pick c).2.role h.2)
        · intro r hr1 hr2
          rw [hother _ (by simp) (by simp [hr1]) (by simp [hr2])]
          cases r
          · exact hcinit.1
          · exact hcinit.2
          · exact hcinit.apply_y1 I
          · exact hcinit.apply_y2 I
      · have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hcT)
        have hpne : (pick c).1 ≠ (pick c₀).1 := fun h => hne (hpick_inj c c₀ h)
        rcases hT c hcT with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hother _ (by simp [hpne]) (by simp) (by simp)]; exact h1
        · rw [hother _ (by simp) (by simp [hne]) (by simp [hne])]; exact h2
        · intro r hr1 hr2
          rw [hother _ (by simp) (by simp [hne]) (by simp [hne])]; exact h3 r hr1 hr2
    · intro c hc
      have hne : c ≠ c₀ := fun h => hc (h ▸ Finset.mem_insert_self c₀ T)
      have hc' : c ∉ T := fun h => hc (Finset.mem_insert_of_mem h)
      exact ⟨by rw [hother _ (by simp) (by simp [hne]) (by simp [hne])]; exact (hnotT c hc').1,
             by rw [hother _ (by simp) (by simp [hne]) (by simp [hne])]; exact (hnotT c hc').2⟩

private def Phase3Spec (α : I.Var → Bool) (pick : I.Cl → (I.Var × Bool × Bool) × ClPort)
    (S : Finset I.Var) (μ : Matching (LiftV I k)) : Prop :=
  PadsFrozen I μ ∧
  (∀ (v : I.Var) (s : Bool), μ.val (.inl (.inl (v, !α v, s))) = .inl (.inl (v, !α v, !s))) ∧
  (∀ v ∈ S, ∀ s : Bool, μ.val (.inl (.inl (v, α v, s))) = .inl (.inl (v, α v, !s))) ∧
  (∀ v ∉ S, ∀ s : Bool,
    μ.val (.inl (.inl (v, α v, s))) = .inl (.inl (v, α v, s)) ∨
    ∃ c : I.Cl, (pick c).1 = (v, α v, s) ∧
      μ.val (.inl (.inl (v, α v, s))) = .inl (.inr (c, (pick c).2.role))) ∧
  (∀ c : I.Cl,
    ((pick c).1.1 ∈ S →
      μ.val (.inl (.inr (c, (pick c).2.role))) = .inl (.inr (c, (pick c).2.role))) ∧
    ((pick c).1.1 ∉ S →
      μ.val (.inl (.inr (c, (pick c).2.role))) = .inl (.inl (pick c).1)) ∧
    μ.val (.inl (.inr (c, clMate (pick c).2.role))) = .inl (.inr (c, clMate (pick c).2.role)) ∧
    (∀ r : ClRole, r ≠ (pick c).2.role → r ≠ clMate (pick c).2.role →
      μ.val (.inl (.inr (c, r))) = .inl (.inr (c, clMate r))))

private theorem phase3_reach (α : I.Var → Bool) (pick : I.Cl → (I.Var × Bool × Bool) × ClPort)
    (hpick_port : ∀ c, I.portTo (pick c).1 = some (c, (pick c).2))
    (hpick_pol : ∀ c, (pick c).1.2.1 = α (pick c).1.1)
    {μ₂ : Matching (LiftV I k)} (hacc₂ : IsAcceptable (liftGraph I hk) μ₂)
    (hp2 : Phase2Spec I α pick Finset.univ μ₂) (S : Finset I.Var) :
    ∃ μ, KReachable (liftGraph I hk) (liftProfile I hk).rank k μ₂ μ ∧
      IsAcceptable (liftGraph I hk) μ ∧ Phase3Spec I α pick S μ := by
  induction S using Finset.induction_on with
  | empty =>
    rcases hp2 with ⟨hp, hlocked, hfree, hT, _⟩
    refine ⟨μ₂, Relation.ReflTransGen.refl, hacc₂, hp, hlocked,
      fun _ h => absurd h (Finset.notMem_empty _), ?_, ?_⟩
    · intro v _ s
      by_cases hex : ∃ c : I.Cl, (pick c).1 = (v, α v, s)
      · rcases hex with ⟨c, hc⟩
        right; refine ⟨c, hc, ?_⟩
        rw [← hc]; exact (hT c (Finset.mem_univ c)).1
      · push_neg at hex
        left; exact hfree v s (fun c _ => hex c)
    · intro c
      rcases hT c (Finset.mem_univ c) with ⟨h1, h2, h3⟩
      refine ⟨fun h => absurd h (Finset.notMem_empty _), fun _ => ?_, h2, h3⟩
      rw [← h1, μ₂.2]
  | @insert v₀ S hv₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hlocked, hS, hnotS, hcl⟩
    have hrank_ge : ∀ s : Bool, k + 1 ≤ (liftProfile I hk).rank
        (.inl (.inl (v₀, α v₀, s))) (μ.val (.inl (.inl (v₀, α v₀, s)))) := by
      intro s
      rcases hnotS v₀ hv₀ s with hself | ⟨c, hpc, hmc⟩
      · rw [hself]; have := rank_self_var_ge I hk v₀ (α v₀) s; omega
      · rw [hmc]
        have hpt : I.portTo (v₀, α v₀, s) = some (c, (pick c).2) := by rw [← hpc]; exact hpick_port c
        rw [rank_var_port I hk hpt]
    have hadj : (liftGraph I hk).Adj (.inl (.inl (v₀, α v₀, false))) (.inl (.inl (v₀, α v₀, true))) := by
      change _ ∈ liftList I k _; rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
    have hneq : μ.val (.inl (.inl (v₀, α v₀, false))) ≠ .inl (.inl (v₀, α v₀, true)) := by
      rcases hnotS v₀ hv₀ false with hself | ⟨c, _, hmc⟩
      · rw [hself]; intro h; simp at h
      · rw [hmc]; intro h; cases h
    have hbi : (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, false))) (.inl (.inl (v₀, α v₀, true))) + k ≤
        (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, false))) (μ.val (.inl (.inl (v₀, α v₀, false)))) := by
      have h1 : (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, false))) (.inl (.inl (v₀, α v₀, true))) = 1 :=
        rank_var_mate I hk v₀ (α v₀) false
      have h2 := hrank_ge false; omega
    have hbj : (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, true))) (.inl (.inl (v₀, α v₀, false))) + k ≤
        (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, true))) (μ.val (.inl (.inl (v₀, α v₀, true)))) := by
      have h1 : (liftProfile I hk).rank (.inl (.inl (v₀, α v₀, true))) (.inl (.inl (v₀, α v₀, false))) = 1 :=
        rank_var_mate I hk v₀ (α v₀) true
      have h2 := hrank_ge true; omega
    have hb : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
        (.inl (.inl (v₀, α v₀, false))) (.inl (.inl (v₀, α v₀, true))) :=
      ⟨hadj, hneq, hbi, hbj⟩
    let μ' := blockingMove μ ((liftGraph I hk).ne_of_adj hadj) hneq
    have hstep : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ' :=
      ⟨hacc, _, _, hb, rfl⟩
    have hstay : ∀ x : LiftV I k,
        x ≠ .inl (.inl (v₀, α v₀, false)) → x ≠ .inl (.inl (v₀, α v₀, true)) →
        μ.val x ≠ .inl (.inl (v₀, α v₀, false)) → μ.val x ≠ .inl (.inl (v₀, α v₀, true)) →
        μ'.val x = μ.val x := by
      intro x hx1 hx2 hm1 hm2
      exact blockingMove_apply_other μ _ _ hx1 hx2
        (fun h => hm1 (by rw [h, μ.2])) (fun h => hm2 (by rw [h, μ.2]))
    refine ⟨μ', hreach.tail hstep, hstep.isAcceptable_right, padsFrozen_step I hk hp hb, ?_, ?_, ?_, ?_⟩
    · intro v s; exact varLocked_step I hk (fun s' => hlocked v s') hb s
    · intro v hv s
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · cases s
        · exact blockingMove_apply_left μ _ _
        · exact blockingMove_apply_right μ _ _
      · exact varLocked_step I hk (fun s' => hS v hvS s') hb s
    · intro v hv s
      have hne : v ≠ v₀ := fun h => hv (h ▸ Finset.mem_insert_self v₀ S)
      have hv' : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
      rcases hnotS v hv' s with hself | ⟨c, hpc, hmc⟩
      · left; rw [hstay _ (by simp [hne]) (by simp [hne]) (by rw [hself]; simp [hne]) (by rw [hself]; simp [hne])]
        exact hself
      · right; refine ⟨c, hpc, ?_⟩
        rw [hstay _ (by simp [hne]) (by simp [hne]) (by rw [hmc]; simp) (by rw [hmc]; simp)]
        exact hmc
    · intro c
      rcases hcl c with ⟨hcIn, hcNot, hcMate, hcRest⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hSmem
        · have hpc : (pick c).1 = (v₀, α v₀, (pick c).1.2.2) := by
            rcases h : (pick c).1 with ⟨v, pol, s⟩
            have hpol := hpick_pol c; rw [h] at hpol heq; dsimp only at heq
            subst heq; exact Prod.ext rfl (Prod.ext hpol rfl)
          have hm : μ.val (.inl (.inr (c, (pick c).2.role))) = .inl (.inl (v₀, α v₀, (pick c).1.2.2)) := by
            rw [← hpc]; exact hcNot (by rw [heq]; exact hv₀)
          cases hs : (pick c).1.2.2
          · rw [hs] at hm
            have hm' : μ.val (.inl (.inl (v₀, α v₀, false))) = .inl (.inr (c, (pick c).2.role)) := by
              rw [← hm, μ.2]
            rw [← hm']; exact blockingMove_apply_abandoned_left μ _ _ (by rw [hm']; simp)
          · rw [hs] at hm
            have hm' : μ.val (.inl (.inl (v₀, α v₀, true))) = .inl (.inr (c, (pick c).2.role)) := by
              rw [← hm, μ.2]
            rw [← hm']; exact blockingMove_apply_abandoned_right μ _ _ (by rw [hm']; simp)
        · rw [hstay _ (by simp) (by simp) (by rw [hcIn hSmem]; simp) (by rw [hcIn hSmem]; simp)]
          exact hcIn hSmem
      · intro hnotmem
        have hne : (pick c).1.1 ≠ v₀ := fun h => hnotmem (h ▸ Finset.mem_insert_self v₀ S)
        have hnotS' : (pick c).1.1 ∉ S := fun h => hnotmem (Finset.mem_insert_of_mem h)
        have hne_p : ∀ s : Bool, (pick c).1 ≠ (v₀, α v₀, s) := fun s h => hne (congrArg Prod.fst h)
        rw [hstay _ (by simp) (by simp)
            (by rw [hcNot hnotS']; simp [hne_p false])
            (by rw [hcNot hnotS']; simp [hne_p true])]
        exact hcNot hnotS'
      · rw [hstay _ (by simp) (by simp) (by rw [hcMate]; simp) (by rw [hcMate]; simp)]
        exact hcMate
      · intro r hr1 hr2
        rw [hstay _ (by simp) (by simp) (by rw [hcRest r hr1 hr2]; simp) (by rw [hcRest r hr1 hr2]; simp)]
        exact hcRest r hr1 hr2

private def ClHalfFree (μ : Matching (LiftV I k)) (c : I.Cl) : Prop :=
  (μ.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .x1)) ∧
   μ.val (.inl (.inr (c, .y1))) = .inl (.inr (c, .y1)) ∧
   μ.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .y2))) ∨
  (μ.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .x2)) ∧
   μ.val (.inl (.inr (c, .y2))) = .inl (.inr (c, .y2)) ∧
   μ.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .y1)))

private theorem finish_clause_reach {μ : Matching (LiftV I k)}
    (hacc : IsAcceptable (liftGraph I hk) μ) {c : I.Cl} (hhalf : ClHalfFree I μ c) :
    ∃ μ', KReachable (liftGraph I hk) (liftProfile I hk).rank k μ μ' ∧
      IsAcceptable (liftGraph I hk) μ' ∧
      μ'.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .y2)) ∧
      μ'.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .y1)) ∧
      (∀ x : LiftV I k, (∀ r : ClRole, x ≠ .inl (.inr (c, r))) → μ'.val x = μ.val x) := by
  have hadj12 : (liftGraph I hk).Adj (.inl (.inr (c, .x1))) (.inl (.inr (c, .y2))) := by
    change _ ∈ liftList I k _; rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  have hadj21 : (liftGraph I hk).Adj (.inl (.inr (c, .x2))) (.inl (.inr (c, .y1))) := by
    change _ ∈ liftList I k _; rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩
  rcases hhalf with ⟨hx1, hy1, hx2⟩ | ⟨hx2, hy2, hx1⟩
  · have hy2 : μ.val (.inl (.inr (c, .y2))) = .inl (.inr (c, .x2)) := by rw [← hx2, μ.2]
    have hneq1 : μ.val (.inl (.inr (c, .x1))) ≠ .inl (.inr (c, .y2)) := by rw [hx1]; simp
    have hb1 : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
        (.inl (.inr (c, .x1))) (.inl (.inr (c, .y2))) := by
      refine ⟨hadj12, hneq1, ?_, ?_⟩
      · rw [hx1, rank_x1_y2 I hk c, rank_self_cl I hk c .x1]; omega
      · rw [hy2, rank_y2_x1 I hk c, rank_y2_x2 I hk c]; omega
    let μ₁ := blockingMove μ ((liftGraph I hk).ne_of_adj hadj12) hneq1
    have hs1 : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ₁ := ⟨hacc, _, _, hb1, rfl⟩
    have h1_x1 : μ₁.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .y2)) := blockingMove_apply_left μ _ _
    have h1_x2 : μ₁.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .x2)) := by
      rw [← hy2]; exact blockingMove_apply_abandoned_right μ _ _ (by rw [hy2]; simp)
    have h1_y1 : μ₁.val (.inl (.inr (c, .y1))) = .inl (.inr (c, .y1)) := by
      rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hx1]; simp) (by rw [hy2]; simp)]
      exact hy1
    have hneq2 : μ₁.val (.inl (.inr (c, .x2))) ≠ .inl (.inr (c, .y1)) := by rw [h1_x2]; simp
    have hb2 : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ₁
        (.inl (.inr (c, .x2))) (.inl (.inr (c, .y1))) := by
      refine ⟨hadj21, hneq2, ?_, ?_⟩
      · rw [h1_x2, rank_x2_y1 I hk c, rank_self_cl I hk c .x2]; omega
      · rw [h1_y1, rank_y1_x2 I hk c, rank_self_cl I hk c .y1]; omega
    let μ₂ := blockingMove μ₁ ((liftGraph I hk).ne_of_adj hadj21) hneq2
    have hs2 : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ₁ μ₂ :=
      ⟨hs1.isAcceptable_right, _, _, hb2, rfl⟩
    refine ⟨μ₂, (Relation.ReflTransGen.single hs1).tail hs2, hs2.isAcceptable_right, ?_, ?_, ?_⟩
    · rw [blockingMove_apply_other μ₁ _ _ (by simp) (by simp) (by rw [h1_x2]; simp) (by rw [h1_y1]; simp)]
      exact h1_x1
    · exact blockingMove_apply_left μ₁ _ _
    · intro x hx
      rw [blockingMove_apply_other μ₁ _ _ (hx .x2) (hx .y1) (by rw [h1_x2]; exact hx .x2) (by rw [h1_y1]; exact hx .y1)]
      exact blockingMove_apply_other μ _ _ (hx .x1) (hx .y2) (by rw [hx1]; exact hx .x1) (by rw [hy2]; exact hx .x2)
  · have hy1 : μ.val (.inl (.inr (c, .y1))) = .inl (.inr (c, .x1)) := by rw [← hx1, μ.2]
    have hneq1 : μ.val (.inl (.inr (c, .x2))) ≠ .inl (.inr (c, .y1)) := by rw [hx2]; simp
    have hb1 : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ
        (.inl (.inr (c, .x2))) (.inl (.inr (c, .y1))) := by
      refine ⟨hadj21, hneq1, ?_, ?_⟩
      · rw [hx2, rank_x2_y1 I hk c, rank_self_cl I hk c .x2]; omega
      · rw [hy1, rank_y1_x2 I hk c, rank_y1_x1 I hk c]; omega
    let μ₁ := blockingMove μ ((liftGraph I hk).ne_of_adj hadj21) hneq1
    have hs1 : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ μ₁ := ⟨hacc, _, _, hb1, rfl⟩
    have h1_x2 : μ₁.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .y1)) := blockingMove_apply_left μ _ _
    have h1_x1 : μ₁.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .x1)) := by
      rw [← hy1]; exact blockingMove_apply_abandoned_right μ _ _ (by rw [hy1]; simp)
    have h1_y2 : μ₁.val (.inl (.inr (c, .y2))) = .inl (.inr (c, .y2)) := by
      rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hx2]; simp) (by rw [hy1]; simp)]
      exact hy2
    have hneq2 : μ₁.val (.inl (.inr (c, .x1))) ≠ .inl (.inr (c, .y2)) := by rw [h1_x1]; simp
    have hb2 : IsKBlockingPair (liftGraph I hk) (liftProfile I hk).rank k μ₁
        (.inl (.inr (c, .x1))) (.inl (.inr (c, .y2))) := by
      refine ⟨hadj12, hneq2, ?_, ?_⟩
      · rw [h1_x1, rank_x1_y2 I hk c, rank_self_cl I hk c .x1]; omega
      · rw [h1_y2, rank_y2_x1 I hk c, rank_self_cl I hk c .y2]; omega
    let μ₂ := blockingMove μ₁ ((liftGraph I hk).ne_of_adj hadj12) hneq2
    have hs2 : KBlockingStep (liftGraph I hk) (liftProfile I hk).rank k μ₁ μ₂ :=
      ⟨hs1.isAcceptable_right, _, _, hb2, rfl⟩
    refine ⟨μ₂, (Relation.ReflTransGen.single hs1).tail hs2, hs2.isAcceptable_right, ?_, ?_, ?_⟩
    · exact blockingMove_apply_left μ₁ _ _
    · rw [blockingMove_apply_other μ₁ _ _ (by simp) (by simp) (by rw [h1_x1]; simp) (by rw [h1_y2]; simp)]
      exact h1_x2
    · intro x hx
      rw [blockingMove_apply_other μ₁ _ _ (hx .x1) (hx .y2) (by rw [h1_x1]; exact hx .x1) (by rw [h1_y2]; exact hx .y2)]
      exact blockingMove_apply_other μ _ _ (hx .x2) (hx .y1) (by rw [hx2]; exact hx .x2) (by rw [hy1]; exact hx .x1)

private def Phase4Spec (T : Finset I.Cl) (μ : Matching (LiftV I k)) : Prop :=
  PadsFrozen I μ ∧
  (∀ (v : I.Var) (pol s : Bool), μ.val (.inl (.inl (v, pol, s))) = .inl (.inl (v, pol, !s))) ∧
  (∀ c ∈ T, μ.val (.inl (.inr (c, .x1))) = .inl (.inr (c, .y2)) ∧
            μ.val (.inl (.inr (c, .x2))) = .inl (.inr (c, .y1))) ∧
  (∀ c ∉ T, ClHalfFree I μ c)

private theorem phase4_reach {μ₃ : Matching (LiftV I k)} (hacc₃ : IsAcceptable (liftGraph I hk) μ₃)
    (hp4_0 : Phase4Spec I ∅ μ₃) (T : Finset I.Cl) :
    ∃ μ, KReachable (liftGraph I hk) (liftProfile I hk).rank k μ₃ μ ∧
      IsAcceptable (liftGraph I hk) μ ∧ Phase4Spec I T μ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨μ₃, Relation.ReflTransGen.refl, hacc₃, hp4_0⟩
  | @insert c₀ T hc₀ ih =>
    rcases ih with ⟨μ, hreach, hacc, hp, hvars, hT, hnotT⟩
    rcases finish_clause_reach I hk hacc (hnotT c₀ hc₀) with ⟨μ', hstep, hacc', hx1, hx2, hother⟩
    refine ⟨μ', hreach.trans hstep, hacc', ?_, ?_, ?_, ?_⟩
    · intro u j; rw [hother _ (fun _ h => by cases h)]; exact hp u j
    · intro v pol s; rw [hother _ (fun _ h => by cases h)]; exact hvars v pol s
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcT
      · exact ⟨hx1, hx2⟩
      · have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hcT)
        exact ⟨by rw [hother _ (fun _ h => by simp [hne] at h)]; exact (hT c hcT).1,
               by rw [hother _ (fun _ h => by simp [hne] at h)]; exact (hT c hcT).2⟩
    · intro c hc
      have hne : c ≠ c₀ := fun h => hc (h ▸ Finset.mem_insert_self c₀ T)
      have hc' : c ∉ T := fun h => hc (Finset.mem_insert_of_mem h)
      have hsame : ∀ r : ClRole, μ'.val (.inl (.inr (c, r))) = μ.val (.inl (.inr (c, r))) :=
        fun r => hother _ (fun _ h => by simp [hne] at h)
      rcases hnotT c hc' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨by rw [hsame]; exact h1, by rw [hsame]; exact h2, by rw [hsame]; exact h3⟩
      · right; exact ⟨by rw [hsame]; exact h1, by rw [hsame]; exact h2, by rw [hsame]; exact h3⟩

theorem core_complete (hsat : I.Satisfiable) :
    KReachable (liftGraph I hk) (liftProfile I hk).rank k
      (startMatching I k) (targetMatching I k) := by
  classical
  rcases hsat with ⟨α, hα⟩
  have hpick_ex : ∀ c : I.Cl, ∃ p : (I.Var × Bool × Bool) × ClPort,
      I.portTo p.1 = some (c, p.2) ∧ p.1.2.1 = α p.1.1 := by
    intro c
    rcases hα c with ⟨v, pol, ⟨s, pt, hpt⟩, hval⟩
    exact ⟨((v, pol, s), pt), hpt, hval.symm⟩
  let pick : I.Cl → (I.Var × Bool × Bool) × ClPort := fun c => Classical.choose (hpick_ex c)
  have hpick_port : ∀ c, I.portTo (pick c).1 = some (c, (pick c).2) :=
    fun c => (Classical.choose_spec (hpick_ex c)).1
  have hpick_pol : ∀ c, (pick c).1.2.1 = α (pick c).1.1 :=
    fun c => (Classical.choose_spec (hpick_ex c)).2
  rcases phase1_reach I hk α Finset.univ with ⟨μ₁, hr1, ha1, hp1⟩
  rcases phase2_reach I hk α pick hpick_port hpick_pol ha1 hp1 Finset.univ with ⟨μ₂, hr2, ha2, hp2⟩
  rcases phase3_reach I hk α pick hpick_port hpick_pol ha2 hp2 Finset.univ with ⟨μ₃, hr3, ha3, hp3⟩
  have hp4_0 : Phase4Spec I ∅ μ₃ := by
    rcases hp3 with ⟨hp, hlocked, hS, _, hcl⟩
    refine ⟨hp, ?_, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    · intro v pol s
      by_cases hpv : pol = α v
      · subst hpv; exact hS v (Finset.mem_univ v) s
      · have hne : pol = !α v := by
          cases pol <;> cases h : α v <;> first | rfl | (rw [h] at hpv; exact absurd rfl hpv)
        subst hne; exact hlocked v s
    · intro c _
      rcases hcl c with ⟨hcIn, _, hcMate, hcRest⟩
      have h1 := hcIn (Finset.mem_univ _)
      cases hr : (pick c).2.role <;> rw [hr] at h1 hcMate hcRest <;> simp only [clMate] at hcMate hcRest
      · left; exact ⟨h1, hcMate, hcRest .x2 (by decide) (by decide)⟩
      · right; exact ⟨h1, hcMate, hcRest .x1 (by decide) (by decide)⟩
      · left; exact ⟨hcMate, h1, hcRest .x2 (by decide) (by decide)⟩
      · right; exact ⟨hcMate, h1, hcRest .x1 (by decide) (by decide)⟩
  rcases phase4_reach I hk ha3 hp4_0 Finset.univ with ⟨μ₄, hr4, _, hp, hvars, hT, _⟩
  have heq : μ₄ = targetMatching I k := by
    apply Subtype.ext; apply Equiv.ext
    rintro ((⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩)
    · exact hvars v pol s
    · rcases hT c (Finset.mem_univ c) with ⟨hx1, hx2⟩
      cases r
      · exact hx1
      · exact hx2
      · change μ₄.val (.inl (.inr (c, .y1))) = .inl (.inr (c, .x2)); rw [← hx2, μ₄.2]
      · change μ₄.val (.inl (.inr (c, .y2))) = .inl (.inr (c, .x1)); rw [← hx1, μ₄.2]
    · cases b
      · exact hp u j
      · exact hp.apply_padB I u j
  rw [← heq]
  exact ((hr1.trans hr2).trans hr3).trans hr4

end Completeness

/-- Exact characterization of reachability from `startMatching` to `targetMatching` on `LiftV I k`. -/
theorem core_reach_iff (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (liftGraph I hk) (liftProfile I hk).rank k
      (startMatching I k) (targetMatching I k) ↔ I.Satisfiable :=
  ⟨core_sound I hk, core_complete I hk⟩

end Roommates.Convergence.ReachTargetBip2k
