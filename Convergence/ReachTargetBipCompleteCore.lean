import Convergence.ReachTargetBipCore

/-
General bipartite master-list completion framework for `k`-blocking dynamics.
Provides `completeBipGraph`, `completeBipSumGraph`, `bipCompletePref`, `bipCompleteProfile`,
the bridged-state reachability equivalence `kReachable_bipComplete_iff_of_inv`,
the stability lemma `isKStable_bipComplete_of_last`, and graph-equivalence transport.
-/

namespace Roommates.Convergence.ReachTargetBipComplete

open Roommates
open Roommates.Convergence
open Roommates.Convergence.ReachTargetBip

section CompleteBipDefs

/-- Complete bipartite graph induced by a 2-coloring `color : α → Bool`. -/
def completeBipGraph {α : Type*} (color : α → Bool) : SimpleGraph α where
  Adj u v := color u ≠ color v
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance completeBipGraph_decidableRel {α : Type*} (color : α → Bool) :
    DecidableRel (completeBipGraph color).Adj :=
  fun u v => inferInstanceAs (Decidable (color u ≠ color v))

/-- Complete bipartite graph on the disjoint union `A ⊕ B` of two types. -/
def completeBipSumGraph (A B : Type*) : SimpleGraph (A ⊕ B) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm _ _ h := h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
  loopless u h := by cases u <;> simp at h

instance completeBipSumGraph_decidableRel (A B : Type*) :
    DecidableRel (completeBipSumGraph A B).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

/-- Rank function from explicit preference lists using `decListMem` and `idxOfDec`. -/
def bipListRank {α : Type*} [DecidableEq α] (pref : α → List α) (u v : α) : ℕ :=
  haveI : Decidable (v ∈ pref u) := decListMem v (pref u)
  if v ∈ pref u then idxOfDec v (pref u) + 1 else (pref u).length + 1

/-- Acceptability graph from explicit bipartite preference lists. -/
def bipListGraph {α : Type*} (pref : α → List α) (color : α → Bool)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) : SimpleGraph α where
  Adj u v := v ∈ pref u
  symm u v h := hsymm u v h
  loopless u h := hcol u u h rfl

instance bipListGraph_decidableRel {α : Type*} [DecidableEq α] (pref : α → List α)
    (color : α → Bool) (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) :
    DecidableRel (bipListGraph pref color hcol hsymm).Adj :=
  fun u v => decListMem v (pref u)

/-- Strict preference profile from explicit nodup bipartite preference lists. -/
def bipListProfile {α : Type*} [Fintype α] [DecidableEq α]
    (pref : α → List α) (color : α → Bool)
    (hnodup : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v) :
    GraphProfile (bipListGraph pref color hcol hsymm) where
  rank := bipListRank pref
  rank_pos u v _ := by unfold bipListRank; split_ifs <;> omega
  rank_le u v h := by
    have h' : v ∈ pref u := h
    have hdeg : (bipListGraph pref color hcol hsymm).degree u = (pref u).length := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← List.toFinset_card_of_nodup (hnodup u)]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, bipListGraph]
    rw [hdeg]; unfold bipListRank; rw [if_pos h']
    exact idxOfDec_lt_length_of_mem h'
  rank_inj u v v' hv hv' heq := by
    have hv1 : v ∈ pref u := hv
    have hv2 : v' ∈ pref u := hv'
    unfold bipListRank at heq; rw [if_pos hv1, if_pos hv2] at heq
    have hidx : idxOfDec v (pref u) = idxOfDec v' (pref u) := by omega
    rw [← getElem_idxOfDec hv1, ← getElem_idxOfDec hv2]; congr 1
  rank_self u := by
    have hdeg : (bipListGraph pref color hcol hsymm).degree u = (pref u).length := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← List.toFinset_card_of_nodup (hnodup u)]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, bipListGraph]
    have hnot : u ∉ pref u := fun h => hcol u u h rfl
    rw [hdeg]; unfold bipListRank; rw [if_neg hnot]

/-- Master-list completion of bipartite preference lists `pref` on `completeBipGraph color`. -/
def bipCompletePref {α : Type*} [DecidableEq α] (pref : α → List α)
    (color : α → Bool) (master : List α) (u : α) : List α :=
  pref u ++ master.filter (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u))

private theorem mem_bipCompletePref {α : Type*} [DecidableEq α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hmem : ∀ z, z ∈ master) (u v : α) :
    v ∈ bipCompletePref pref color master u ↔ color u ≠ color v := by
  unfold bipCompletePref
  by_cases hv : v ∈ pref u
  · simp [hv, hcol u v hv]
  · simp [hv, hmem v]

private theorem bipCompletePref_nodup {α : Type*} [DecidableEq α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup) (hnodup_m : master.Nodup) (u : α) :
    (bipCompletePref pref color master u).Nodup := by
  unfold bipCompletePref
  refine List.nodup_append.mpr ⟨hnodup_p u, hnodup_m.filter _, ?_⟩
  intro x hx y hy hxy
  subst hxy
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hy
  exact hy.2.2 hx

/-- Complete bipartite strict preference profile built from `bipCompletePref`. -/
def bipCompleteProfile {α : Type*} [Fintype α] [DecidableEq α]
    (pref : α → List α) (color : α → Bool) (master : List α)
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master) :
    GraphProfile (completeBipGraph color) where
  rank := bipListRank (bipCompletePref pref color master)
  rank_pos u v _ := by unfold bipListRank; split_ifs <;> omega
  rank_le u v h := by
    have hdeg : (completeBipGraph color).degree u = (bipCompletePref pref color master u).length := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← List.toFinset_card_of_nodup (bipCompletePref_nodup hnodup_p hnodup_m u)]
      congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset, completeBipGraph, mem_bipCompletePref hcol hmem]
    have hmv : v ∈ bipCompletePref pref color master u := (mem_bipCompletePref hcol hmem u v).2 h
    rw [hdeg]; unfold bipListRank; rw [if_pos hmv]
    exact idxOfDec_lt_length_of_mem hmv
  rank_inj u v v' hv hv' heq := by
    have hv1 : v ∈ bipCompletePref pref color master u := (mem_bipCompletePref hcol hmem u v).2 hv
    have hv2 : v' ∈ bipCompletePref pref color master u := (mem_bipCompletePref hcol hmem u v').2 hv'
    unfold bipListRank at heq; rw [if_pos hv1, if_pos hv2] at heq
    have hidx : idxOfDec v (bipCompletePref pref color master u) =
        idxOfDec v' (bipCompletePref pref color master u) := by omega
    rw [← getElem_idxOfDec hv1, ← getElem_idxOfDec hv2]; congr 1
  rank_self u := by
    have hdeg : (completeBipGraph color).degree u = (bipCompletePref pref color master u).length := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← List.toFinset_card_of_nodup (bipCompletePref_nodup hnodup_p hnodup_m u)]
      congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset, completeBipGraph, mem_bipCompletePref hcol hmem]
    have hnot : u ∉ bipCompletePref pref color master u := by
      rw [mem_bipCompletePref hcol hmem]; exact fun h => h rfl
    rw [hdeg]; unfold bipListRank; rw [if_neg hnot]

end CompleteBipDefs

section RankLemmas

variable {α : Type*} [DecidableEq α]

private theorem bipListRank_of_mem {pref : α → List α} {u v : α} (hv : v ∈ pref u) :
    bipListRank pref u v = idxOfDec v (pref u) + 1 := by
  unfold bipListRank; rw [if_pos hv]

private theorem bipListRank_of_notMem {pref : α → List α} {u v : α} (hv : v ∉ pref u) :
    bipListRank pref u v = (pref u).length + 1 := by
  unfold bipListRank; rw [if_neg hv]

private theorem bipListRank_pos {pref : α → List α} (u v : α) :
    1 ≤ bipListRank pref u v := by
  unfold bipListRank; split_ifs <;> omega

private theorem bipListRank_le_length_of_mem {pref : α → List α} {u v : α} (hv : v ∈ pref u) :
    bipListRank pref u v ≤ (pref u).length := by
  rw [bipListRank_of_mem hv]; exact idxOfDec_lt_length_of_mem hv

private theorem bipListRank_comp_of_mem {pref : α → List α} {color : α → Bool} {master : List α}
    {u v : α} (hv : v ∈ pref u) :
    bipListRank (bipCompletePref pref color master) u v = bipListRank pref u v := by
  have hmc : v ∈ bipCompletePref pref color master u := List.mem_append_left _ hv
  rw [bipListRank_of_mem hmc, bipListRank_of_mem hv]
  unfold bipCompletePref
  rw [idxOfDec_append_of_mem hv]

private theorem bipListRank_comp_ge_of_notMem {pref : α → List α} {color : α → Bool}
    {master : List α} {u v : α} (hnv : v ∉ pref u) :
    (pref u).length + 1 ≤ bipListRank (bipCompletePref pref color master) u v := by
  unfold bipListRank
  split_ifs with hmc
  · unfold bipCompletePref; rw [idxOfDec_append_of_notMem hnv]; omega
  · unfold bipCompletePref; rw [List.length_append]; omega

private theorem bipListRank_inc_le_comp {pref : α → List α} {color : α → Bool} {master : List α}
    (u v : α) :
    bipListRank pref u v ≤ bipListRank (bipCompletePref pref color master) u v := by
  by_cases hv : v ∈ pref u
  · rw [bipListRank_comp_of_mem hv]
  · rw [bipListRank_of_notMem hv]; exact bipListRank_comp_ge_of_notMem hv

private theorem idxOfDec_append_singleton_notMem {β : Type*} [DecidableEq β]
    {l : List β} {a : β} (ha : a ∉ l) :
    idxOfDec a (l ++ [a]) = l.length := by
  rw [idxOfDec_append_of_notMem ha]; simp [idxOfDec]

private theorem bipListRank_comp_last {pref : α → List α} {color : α → Bool}
    {rest : List α} {u z : α}
    (hcol_ne : color u ≠ color z) (hnz : z ∉ pref u) (hnr : z ∉ rest) :
    bipListRank (bipCompletePref pref color (rest ++ [z])) u z =
      (bipCompletePref pref color (rest ++ [z]) u).length := by
  have hf : (rest ++ [z]).filter
      (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u)) =
      rest.filter (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u)) ++ [z] := by
    simp [List.filter_append, hcol_ne, hnz]
  have hcomp : bipCompletePref pref color (rest ++ [z]) u =
      (pref u ++ rest.filter (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u))) ++ [z] := by
    unfold bipCompletePref; rw [hf, List.append_assoc]
  have hnot_pre : z ∉ pref u ++ rest.filter
      (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u)) := by
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnz h1
    · exact hnr (List.mem_filter.mp h2).1
  have hmz : z ∈ bipCompletePref pref color (rest ++ [z]) u := by rw [hcomp]; simp
  rw [bipListRank_of_mem hmz, hcomp, idxOfDec_append_singleton_notMem hnot_pre]
  simp [List.length_append]; omega

end RankLemmas

section BridgedCompletion

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem isKBlockingPair_inc_imp_bipComplete
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ : Matching α} {u v : α}
    (hb : IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v) :
    IsKBlockingPair (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k μ u v := by
  rcases hb with ⟨huv, hnm, hu, hv⟩
  have hvu : u ∈ pref v := hsymm u v huv
  refine ⟨hcol u v huv, hnm, ?_, ?_⟩
  · change bipListRank (bipCompletePref pref color master) u v + k ≤
      bipListRank (bipCompletePref pref color master) u (μ.val u)
    rw [bipListRank_comp_of_mem huv]
    exact le_trans hu (bipListRank_inc_le_comp u (μ.val u))
  · change bipListRank (bipCompletePref pref color master) v u + k ≤
      bipListRank (bipCompletePref pref color master) v (μ.val v)
    rw [bipListRank_comp_of_mem hvu]
    exact le_trans hv (bipListRank_inc_le_comp v (μ.val v))

private theorem isKBlockingPair_bipComplete_clean
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    {u v : α}
    (hb : IsKBlockingPair (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k μ u v) :
    IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v ∨
      (v ∉ pref u ∧ μ.val u = u ∧ μ.val v = v ∧ color u ≠ color v) := by
  rcases hb with ⟨hcol_uv, hnm, hu, hv⟩
  change bipListRank (bipCompletePref pref color master) u v + k ≤
    bipListRank (bipCompletePref pref color master) u (μ.val u) at hu
  change bipListRank (bipCompletePref pref color master) v u + k ≤
    bipListRank (bipCompletePref pref color master) v (μ.val v) at hv
  have hsingle_of_notMem : ∀ x y : α, y ∉ pref x →
      bipListRank (bipCompletePref pref color master) x y + k ≤
        bipListRank (bipCompletePref pref color master) x (μ.val x) → μ.val x = x := by
    intro x y hny hle
    by_contra hmx
    have hmx_mem : μ.val x ∈ pref x := (hacc x).resolve_left hmx
    have h1 : bipListRank (bipCompletePref pref color master) x (μ.val x) ≤ (pref x).length := by
      rw [bipListRank_comp_of_mem hmx_mem]; exact bipListRank_le_length_of_mem hmx_mem
    have h2 : (pref x).length + 1 ≤ bipListRank (bipCompletePref pref color master) x y :=
      bipListRank_comp_ge_of_notMem hny
    omega
  by_cases huv : v ∈ pref u
  · left
    have hvu : u ∈ pref v := hsymm u v huv
    have himp : ∀ x y : α, y ∈ pref x →
        bipListRank (bipCompletePref pref color master) x y + k ≤
          bipListRank (bipCompletePref pref color master) x (μ.val x) →
        bipListRank (bipCompletePref pref color master) y x + k ≤
          bipListRank (bipCompletePref pref color master) y (μ.val y) →
        bipListRank pref x y + k ≤ bipListRank pref x (μ.val x) := by
      intro x y hxy hxle hyle
      by_cases hmx : μ.val x = x
      · rw [hmx, bipListRank_of_notMem (fun h => hcol x x h rfl)]
        by_contra hlt; push_neg at hlt
        obtain ⟨hmy, hy_rk⟩ := htail x y hmx hxy hlt
        have hmy_mem : μ.val y ∈ pref y := (hacc y).resolve_left hmy
        have hyx : x ∈ pref y := hsymm x y hxy
        rw [bipListRank_comp_of_mem hyx, bipListRank_comp_of_mem hmy_mem] at hyle
        have hpos : 1 ≤ bipListRank pref y x := bipListRank_pos y x
        omega
      · have hmx_mem : μ.val x ∈ pref x := (hacc x).resolve_left hmx
        rwa [bipListRank_comp_of_mem hxy, bipListRank_comp_of_mem hmx_mem] at hxle
    exact ⟨huv, hnm, himp u v huv hu hv, himp v u hvu hv hu⟩
  · right
    have hvu : u ∉ pref v := fun h => huv (hsymm v u h)
    exact ⟨huv, hsingle_of_notMem u v huv hu, hsingle_of_notMem v u hvu hv, hcol_uv⟩

private theorem isKBlockingPair_bipComplete_bridged_dir
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ : Matching α} {a b : α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ)
    (hside : ∀ x y : α, μ.val x = x → μ.val y = y → color x = color y → x = y)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    (ha : μ.val a = a) (hb : μ.val b = b) (hcab : color a ≠ color b)
    (hab_ne : a ≠ b) (hnm_ab : μ.val a ≠ b)
    {v : α} (hva : v ≠ a) (hvb : v ≠ b)
    (hbp : IsKBlockingPair (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k
      (blockingMove μ hab_ne hnm_ab) a v) :
    IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ a v ∧
    ∀ (h1 : a ≠ v) (h2 : (blockingMove μ hab_ne hnm_ab).val a ≠ v) (h3 : μ.val a ≠ v),
      blockingMove (blockingMove μ hab_ne hnm_ab) h1 h2 = blockingMove μ h1 h3 := by
  set ν := blockingMove μ hab_ne hnm_ab
  have hmv_ne : μ.val v ≠ v := by
    intro hv_s
    by_cases hcv : color v = color a
    · exact hva (hside v a hv_s ha hcv)
    · exact hvb (hside v b hv_s hb (by cases hca : color a <;> cases hcb : color b <;> cases hcv' : color v <;> simp_all))
  have hmv_mem : μ.val v ∈ pref v := (hacc v).resolve_left hmv_ne
  have hνv : ν.val v = μ.val v :=
    blockingMove_apply_other μ hab_ne hnm_ab hva hvb (by rw [ha]; exact hva) (by rw [hb]; exact hvb)
  have hv_gain : bipListRank (bipCompletePref pref color master) v a + k ≤
      bipListRank (bipCompletePref pref color master) v (μ.val v) := by
    simpa [ν, hνv] using hbp.2.2.2
  have hav_mem : a ∈ pref v := by
    by_contra hna
    have h1 : bipListRank (bipCompletePref pref color master) v (μ.val v) ≤ (pref v).length := by
      rw [bipListRank_comp_of_mem hmv_mem]; exact bipListRank_le_length_of_mem hmv_mem
    have h2 : (pref v).length + 1 ≤ bipListRank (bipCompletePref pref color master) v a :=
      bipListRank_comp_ge_of_notMem hna
    omega
  have hva_mem : v ∈ pref a := hsymm v a hav_mem
  have hv_inc : bipListRank pref v a + k ≤ bipListRank pref v (μ.val v) := by
    rwa [bipListRank_comp_of_mem hav_mem, bipListRank_comp_of_mem hmv_mem] at hv_gain
  have ha_inc : bipListRank pref a v + k ≤ bipListRank pref a (μ.val a) := by
    rw [ha, bipListRank_of_notMem (fun h => hcol a a h rfl)]
    by_contra hlt; push_neg at hlt
    have hy_rk := (htail a v ha hva_mem hlt).2
    have hpos := bipListRank_pos (pref := pref) v a
    omega
  refine ⟨⟨hva_mem, by rw [ha]; exact hva.symm, ha_inc, hv_inc⟩, ?_⟩
  intro h1 h2 h3
  ext z
  have hνa : ν.val a = b := blockingMove_apply_left μ hab_ne hnm_ab
  have hmv_ne_b : μ.val v ≠ b := fun h => hvb (by rw [← μ.2 v, h, hb])
  have hmv_ne_a : μ.val v ≠ a := fun h => hva (by rw [← μ.2 v, h, ha])
  change blockingMoveFun ν a v z = blockingMoveFun μ a v z
  unfold blockingMoveFun
  rw [hνa, hνv, ha]
  by_cases hza : z = a
  · subst hza; simp
  by_cases hzv : z = v
  · subst hzv; simp [hva]
  by_cases hzb : z = b
  · subst hzb; simp [hza, hzv, hb, hmv_ne_b.symm]
  by_cases hzm : z = μ.val v
  · subst hzm; simp [hza, hzv, hzb]
  · have hνz : ν.val z = μ.val z :=
      blockingMove_apply_other μ hab_ne hnm_ab hza hzb (by rw [ha]; exact hza) (by rw [hb]; exact hzb)
    simp [hza, hzv, hzb, hzm, hνz]

private theorem blockingMove_symm_eq {γ : Type*} [DecidableEq γ] (μ : Matching γ)
    {u v : γ} (huv : u ≠ v) (hnm : μ.val u ≠ v) :
    blockingMove μ huv hnm = blockingMove μ huv.symm (fun h => hnm (by rw [← h, μ.2])) := by
  ext z
  change blockingMoveFun μ u v z = blockingMoveFun μ v u z
  unfold blockingMoveFun
  by_cases hzu : z = u
  · subst hzu; simp [huv]
  by_cases hzv : z = v
  · subst hzv; simp [huv.symm]
  · simp [hzu, hzv, or_comm]

private theorem bool_eq_other {c1 c2 c3 : Bool} (h12 : c1 ≠ c2) (h31 : c3 ≠ c1) : c3 = c2 := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp_all

private theorem kBlockingStep_bipComplete_bridged
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {μ ν' : Matching α} {a b : α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ)
    (hside : ∀ x y : α, μ.val x = x → μ.val y = y → color x = color y → x = y)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    (hnoMM : ∀ u v : α, IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v → μ.val u = u ∨ μ.val v = v)
    (ha : μ.val a = a) (hb : μ.val b = b) (hcab : color a ≠ color b)
    (hab_ne : a ≠ b) (hnm_ab : μ.val a ≠ b)
    (hstep : KBlockingStep (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k
      (blockingMove μ hab_ne hnm_ab) ν') :
    KBlockingStep (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ ν' := by
  set ν := blockingMove μ hab_ne hnm_ab
  rcases hstep with ⟨_, u, v, hbp, rfl⟩
  have hbp_symm : ∀ {x y : α},
      IsKBlockingPair (completeBipGraph color)
        (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k ν x y →
      IsKBlockingPair (completeBipGraph color)
        (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k ν y x :=
    fun h => ⟨h.1.symm, fun heq => h.2.1 (by rw [← heq, ν.2]), h.2.2.2, h.2.2.1⟩
  have hν_eq_symm : ν = blockingMove μ hab_ne.symm (by rw [hb]; exact hab_ne.symm) :=
    blockingMove_symm_eq μ hab_ne hnm_ab
  by_cases hua : u = a
  · subst u
    have hvb : v ≠ b := by
      intro h; subst v; exact hbp.2.1 (blockingMove_apply_left μ hab_ne hnm_ab)
    have hva : v ≠ a := ((completeBipGraph color).ne_of_adj hbp.1).symm
    obtain ⟨hinc, hmv⟩ := isKBlockingPair_bipComplete_bridged_dir hnodup_p hcol hsymm hnodup_m hmem
      hacc hside htail ha hb hcab hab_ne hnm_ab hva hvb hbp
    exact ⟨hacc, a, v, hinc, hmv _ _ _⟩
  by_cases hub : u = b
  · subst u
    have hva : v ≠ a := by
      intro h; subst v; exact hbp.2.1 (blockingMove_apply_right μ hab_ne hnm_ab)
    have hvb : v ≠ b := ((completeBipGraph color).ne_of_adj hbp.1).symm
    have hbp' : IsKBlockingPair (completeBipGraph color)
        (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k
        (blockingMove μ hab_ne.symm (by rw [hb]; exact hab_ne.symm)) b v := by
      rwa [← hν_eq_symm]
    obtain ⟨hinc, hmv⟩ := isKBlockingPair_bipComplete_bridged_dir hnodup_p hcol hsymm hnodup_m hmem
      hacc hside htail hb ha hcab.symm hab_ne.symm (by rw [hb]; exact hab_ne.symm) hvb hva hbp'
    refine ⟨hacc, b, v, hinc, ?_⟩
    have h1 := hmv ((completeBipGraph color).ne_of_adj hbp.1) hbp'.2.1 hinc.2.1
    simpa [ν, hν_eq_symm] using h1
  by_cases hva : v = a
  · subst v
    have hbp' := hbp_symm hbp
    obtain ⟨hinc, hmv⟩ := isKBlockingPair_bipComplete_bridged_dir hnodup_p hcol hsymm hnodup_m hmem
      hacc hside htail ha hb hcab hab_ne hnm_ab hua hub hbp'
    refine ⟨hacc, a, u, hinc, ?_⟩
    rw [blockingMove_symm_eq ν ((completeBipGraph color).ne_of_adj hbp.1) hbp.2.1]
    exact hmv _ _ hinc.2.1
  by_cases hvb : v = b
  · subst v
    have hbp' : IsKBlockingPair (completeBipGraph color)
        (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k
        (blockingMove μ hab_ne.symm (by rw [hb]; exact hab_ne.symm)) b u := by
      rw [← hν_eq_symm]; exact hbp_symm hbp
    obtain ⟨hinc, hmv⟩ := isKBlockingPair_bipComplete_bridged_dir hnodup_p hcol hsymm hnodup_m hmem
      hacc hside htail hb ha hcab.symm hab_ne.symm (by rw [hb]; exact hab_ne.symm) hub hua hbp'
    refine ⟨hacc, b, u, hinc, ?_⟩
    rw [blockingMove_symm_eq ν ((completeBipGraph color).ne_of_adj hbp.1) hbp.2.1]
    have h1 := hmv ((completeBipGraph color).ne_of_adj hbp'.1) hbp'.2.1 hinc.2.1
    simpa [ν, hν_eq_symm] using h1
  · exfalso
    have hnot_s : ∀ z : α, z ≠ a → z ≠ b → μ.val z ≠ z := by
      intro z hza hzb hzs
      by_cases hcz : color z = color a
      · exact hza (hside z a hzs ha hcz)
      · exact hzb (hside z b hzs hb (bool_eq_other hcab hcz))
    have hmu : μ.val u ≠ u := hnot_s u hua hub
    have hmv : μ.val v ≠ v := hnot_s v hva hvb
    have hmu_mem : μ.val u ∈ pref u := (hacc u).resolve_left hmu
    have hmv_mem : μ.val v ∈ pref v := (hacc v).resolve_left hmv
    have hνu : ν.val u = μ.val u :=
      blockingMove_apply_other μ hab_ne hnm_ab hua hub (by rw [ha]; exact hua) (by rw [hb]; exact hub)
    have hνv : ν.val v = μ.val v :=
      blockingMove_apply_other μ hab_ne hnm_ab hva hvb (by rw [ha]; exact hva) (by rw [hb]; exact hvb)
    have hu_g : bipListRank (bipCompletePref pref color master) u v + k ≤
        bipListRank (bipCompletePref pref color master) u (μ.val u) := by
      simpa [ν, hνu] using hbp.2.2.1
    have hv_g : bipListRank (bipCompletePref pref color master) v u + k ≤
        bipListRank (bipCompletePref pref color master) v (μ.val v) := by
      simpa [ν, hνv] using hbp.2.2.2
    have huv_mem : v ∈ pref u := by
      by_contra hnu
      have h1 : bipListRank (bipCompletePref pref color master) u (μ.val u) ≤ (pref u).length := by
        rw [bipListRank_comp_of_mem hmu_mem]; exact bipListRank_le_length_of_mem hmu_mem
      have h2 := bipListRank_comp_ge_of_notMem (color := color) (master := master) hnu
      omega
    have hvu_mem : u ∈ pref v := hsymm u v huv_mem
    have hinc : IsKBlockingPair (bipListGraph pref color hcol hsymm)
        (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v := by
      refine ⟨huv_mem, by simpa [ν, hνu] using hbp.2.1, ?_, ?_⟩
      · rwa [bipListRank_comp_of_mem huv_mem, bipListRank_comp_of_mem hmu_mem] at hu_g
      · rwa [bipListRank_comp_of_mem hvu_mem, bipListRank_comp_of_mem hmv_mem] at hv_g
    exact (hnoMM u v hinc).elim hmu hmv

/-- Under an invariant `P` holding at `μ₀`, preserved by incomplete `k`-blocking steps, and
implying at most one single per side, the tail condition, and no matched-matched blocking pairs,
reachability to any incomplete-acceptable target `μ'` is identical in `bipCompleteProfile` on
`completeBipGraph color` and in `bipListProfile` on `bipListGraph`. -/
theorem kReachable_bipComplete_iff_of_inv
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {P : Matching α → Prop} {μ₀ μ' : Matching α}
    (hP0 : P μ₀) (hacc0 : IsAcceptable (bipListGraph pref color hcol hsymm) μ₀)
    (hacc' : IsAcceptable (bipListGraph pref color hcol hsymm) μ')
    (hside : ∀ μ, P μ → ∀ x y : α, μ.val x = x → μ.val y = y → color x = color y → x = y)
    (htail : ∀ μ, P μ → ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    (hnoMM : ∀ μ, P μ → ∀ u v : α, IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v → μ.val u = u ∨ μ.val v = v)
    (hstep : ∀ μ ν, P μ →
      KBlockingStep (bipListGraph pref color hcol hsymm)
        (bipListProfile pref color hnodup_p hcol hsymm).rank k μ ν → P ν) :
    KReachable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k μ₀ μ' ↔
    KReachable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ₀ μ' := by
  let incG := bipListGraph pref color hcol hsymm
  let incP := bipListProfile pref color hnodup_p hcol hsymm
  let compG := completeBipGraph color
  let compP := bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem
  have hacc_inc_comp : ∀ μ : Matching α, IsAcceptable incG μ → IsAcceptable compG μ := by
    intro μ hμ x
    rcases hμ x with hs | hadj
    · exact Or.inl hs
    · exact Or.inr (hcol x (μ.val x) hadj)
  constructor
  · intro hr
    have hmain : ∀ {ν : Matching α}, KReachable compG compP.rank k μ₀ ν →
        (KReachable incG incP.rank k μ₀ ν ∧ P ν ∧ IsAcceptable incG ν) ∨
        (∃ μ a b : _, KReachable incG incP.rank k μ₀ μ ∧ P μ ∧ IsAcceptable incG μ ∧
          μ.val a = a ∧ μ.val b = b ∧ color a ≠ color b ∧ b ∉ pref a ∧
          ∃ (hab : a ≠ b) (hnm : μ.val a ≠ b), ν = blockingMove μ hab hnm) := by
      intro ν hrv
      induction hrv with
      | refl => exact Or.inl ⟨.refl, hP0, hacc0⟩
      | tail _ hs ih =>
        rcases ih with ⟨hr_i, hPi, hacci⟩ | ⟨μ, a, b, hr_i, hPi, hacci, ha, hb, hcab, hnab, hab, hnm, rfl⟩
        · rcases hs with ⟨_, u, v, hbp, rfl⟩
          rcases isKBlockingPair_bipComplete_clean hnodup_p hcol hsymm hnodup_m hmem
            hacci (htail _ hPi) hbp with hinc | ⟨hnuv, hu, hv, hcuv⟩
          · have hst : KBlockingStep incG incP.rank k _ _ := ⟨hacci, u, v, hinc, rfl⟩
            exact Or.inl ⟨hr_i.tail hst, hstep _ _ hPi hst, hst.isAcceptable_right⟩
          · exact Or.inr ⟨_, u, v, hr_i, hPi, hacci, hu, hv, hcuv, hnuv,
              compG.ne_of_adj hbp.1, hbp.2.1, rfl⟩
        · have hst : KBlockingStep incG incP.rank k μ _ :=
            kBlockingStep_bipComplete_bridged hnodup_p hcol hsymm hnodup_m hmem
              hacci (hside _ hPi) (htail _ hPi) (hnoMM _ hPi) ha hb hcab hab hnm hs
          exact Or.inl ⟨hr_i.tail hst, hstep _ _ hPi hst, hst.isAcceptable_right⟩
    rcases hmain hr with ⟨hr_i, _, _⟩ | ⟨μ, a, b, _, _, _, _, _, _, hnab, hab, hnm, rfl⟩
    · exact hr_i
    · exfalso
      rcases hacc' a with h1 | h2
      · rw [blockingMove_apply_left μ hab hnm] at h1; exact hab h1.symm
      · rw [blockingMove_apply_left μ hab hnm] at h2; exact hnab h2
  · intro hr
    clear hacc'
    suffices h : KReachable compG compP.rank k μ₀ μ' ∧ IsAcceptable incG μ' from h.1
    induction hr with
    | refl => exact ⟨.refl, hacc0⟩
    | tail _ hs ih =>
      rcases hs with ⟨hacci, u, v, hinc, rfl⟩
      have hbp := isKBlockingPair_inc_imp_bipComplete hnodup_p hcol hsymm hnodup_m hmem hinc
      have hst : KBlockingStep compG compP.rank k _ _ := ⟨hacc_inc_comp _ hacci, u, v, hbp, rfl⟩
      exact ⟨ih.1.tail hst, blockingMove_isAcceptable hacci hinc.1 hinc.2.1⟩

/-- If `μ` is `k`-stable in `bipListProfile`, satisfies the tail condition, has unique singles
`(a, b)` with `color a ≠ color b` and `b ∉ pref a`, and `master = rest ++ [b]` with `2 ≤ k`,
then `μ` is `k`-stable in `bipCompleteProfile` on `completeBipGraph color`. -/
theorem isKStable_bipComplete_of_last
    {pref : α → List α} {color : α → Bool} {rest : List α} {a b : α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : (rest ++ [b]).Nodup) (hmem : ∀ z, z ∈ rest ++ [b])
    {k : ℕ} (hk : 2 ≤ k) {μ : Matching α}
    (hstab : IsKStable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ)
    (htail : ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    (hcab : color a ≠ color b) (hnab : b ∉ pref a)
    (hsing : ∀ x : α, μ.val x = x → x = a ∨ x = b) :
    IsKStable (completeBipGraph color)
      (bipCompleteProfile pref color (rest ++ [b]) hnodup_p hcol hnodup_m hmem).rank k μ := by
  have hacc_c : IsAcceptable (completeBipGraph color) μ := by
    intro x
    rcases hstab.1 x with hs | hadj
    · exact Or.inl hs
    · exact Or.inr (hcol x (μ.val x) hadj)
  refine ⟨hacc_c, fun u v hbp => ?_⟩
  rcases isKBlockingPair_bipComplete_clean hnodup_p hcol hsymm hnodup_m hmem
    hstab.1 htail hbp with hinc | ⟨_, hu, hv, hcuv⟩
  · exact hstab.2 u v hinc
  · have hnr : b ∉ rest := by
      have hnd := List.nodup_append.mp hnodup_m
      intro hbr; exact hnd.2.2 b hbr b (List.mem_singleton.mpr rfl) rfl
    have hab_gain : bipListRank (bipCompletePref pref color (rest ++ [b])) a b + k ≤
        bipListRank (bipCompletePref pref color (rest ++ [b])) a a := by
      rcases hsing u hu with rfl | rfl <;> rcases hsing v hv with rfl | rfl
      · exact absurd rfl hcuv
      · simpa [hu] using hbp.2.2.1
      · simpa [hv] using hbp.2.2.2
      · exact absurd rfl hcuv
    have hrk_ab := bipListRank_comp_last hcab hnab hnr
    have hnaa : a ∉ bipCompletePref pref color (rest ++ [b]) a := by
      rw [mem_bipCompletePref hcol hmem]; exact fun h => h rfl
    have hrk_aa := bipListRank_of_notMem hnaa
    omega

end BridgedCompletion

section EquivTransport

/-- Transport a matching along an equivalence `e : β ≃ α`. -/
def conjMatching {α β : Type*} (e : β ≃ α) (μ : Matching α) : Matching β :=
  ⟨e.trans (μ.val.trans e.symm), fun x => by
    simp only [Equiv.trans_apply]
    rw [e.apply_symm_apply, μ.2, e.symm_apply_apply]⟩

private theorem graphIso_degree_eq {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G' ≃g G) (x : β) :
    G'.degree x = G.degree (e x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => e y)
    (fun y hy => by
      simp only [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact (e.map_rel_iff).2 hy)
    (fun _ _ _ _ h => e.injective h)
    (fun z hz => ⟨e.symm z, by
      simp only [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact (e.map_rel_iff).1 (by simpa using hz), by simp⟩)

/-- Transport a `GraphProfile G` to a graph `G'` along a graph isomorphism `e : G' ≃g G`. -/
def conjGraphProfile {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G' ≃g G) (p : GraphProfile G) : GraphProfile G' where
  rank x y := p.rank (e x) (e y)
  rank_pos x y h := p.rank_pos (e x) (e y) ((e.map_rel_iff).2 h)
  rank_le x y h := by
    rw [graphIso_degree_eq e x]; exact p.rank_le (e x) (e y) ((e.map_rel_iff).2 h)
  rank_inj x y y' hy hy' heq :=
    e.injective (p.rank_inj (e x) (e y) (e y') ((e.map_rel_iff).2 hy) ((e.map_rel_iff).2 hy') heq)
  rank_self x := by
    rw [graphIso_degree_eq e x]; exact p.rank_self (e x)

private theorem conjMatching_relIso_apply {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (e : G' ≃g G) (μ : Matching α) (y : β) :
    e ((conjMatching e.toEquiv μ).val y) = μ.val (e y) :=
  e.toEquiv.apply_symm_apply (μ.val (e y))

theorem isAcceptable_conj_iff {α β : Type*} {G : SimpleGraph α} {G' : SimpleGraph β}
    (e : G' ≃g G) (μ : Matching α) :
    IsAcceptable G' (conjMatching e.toEquiv μ) ↔ IsAcceptable G μ := by
  constructor
  · intro h x
    rcases h (e.symm x) with hs | ha
    · left
      have hs' := congrArg e hs
      rw [conjMatching_relIso_apply, e.apply_symm_apply] at hs'
      exact hs'
    · right
      have ha' := (e.map_rel_iff).2 ha
      rw [conjMatching_relIso_apply, e.apply_symm_apply] at ha'
      exact ha'
  · intro h x
    rcases h (e x) with hs | ha
    · left
      apply e.injective
      rw [conjMatching_relIso_apply]
      exact hs
    · right
      refine (e.map_rel_iff).1 ?_
      rw [conjMatching_relIso_apply]
      exact ha

theorem isKBlockingPair_conj_iff {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G' ≃g G) (p : GraphProfile G) (k : ℕ) (μ : Matching α) (u v : β) :
    IsKBlockingPair G' (conjGraphProfile e p).rank k (conjMatching e.toEquiv μ) u v ↔
    IsKBlockingPair G p.rank k μ (e u) (e v) := by
  simp only [IsKBlockingPair, conjGraphProfile, e.map_rel_iff, conjMatching_relIso_apply]
  have hneq : (conjMatching e.toEquiv μ).val u ≠ v ↔ μ.val (e u) ≠ e v := by
    constructor
    · intro h heq; apply h; apply e.injective; rw [conjMatching_relIso_apply]; exact heq
    · intro h heq; apply h; rw [← conjMatching_relIso_apply, heq]
  rw [hneq]

theorem isKStable_conj_iff {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G' ≃g G) (p : GraphProfile G) (k : ℕ) (μ : Matching α) :
    IsKStable G' (conjGraphProfile e p).rank k (conjMatching e.toEquiv μ) ↔
    IsKStable G p.rank k μ := by
  constructor
  · rintro ⟨hacc, hno⟩
    refine ⟨(isAcceptable_conj_iff e μ).1 hacc, fun u v hb => hno (e.symm u) (e.symm v) ?_⟩
    exact (isKBlockingPair_conj_iff e p k μ (e.symm u) (e.symm v)).2 (by simpa using hb)
  · rintro ⟨hacc, hno⟩
    exact ⟨(isAcceptable_conj_iff e μ).2 hacc, fun u v hb =>
      hno (e u) (e v) ((isKBlockingPair_conj_iff e p k μ u v).1 hb)⟩

private theorem conjMatching_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (μ : Matching α) {u v : β} (huv : u ≠ v)
    (hnm : (conjMatching e μ).val u ≠ v) :
    blockingMove (conjMatching e μ) huv hnm =
      conjMatching e (blockingMove μ (fun h => huv (e.injective h))
        (fun h => hnm (by simp [conjMatching, h]))) := by
  ext x
  change blockingMoveFun (conjMatching e μ) u v x =
    e.symm (blockingMoveFun μ (e u) (e v) (e x))
  unfold blockingMoveFun
  by_cases hxu : x = u
  · subst hxu; simp
  by_cases hxv : x = v
  · subst hxv; simp [huv.symm, e.injective.ne]
  · have h1 : e x ≠ e u := e.injective.ne hxu
    have h2 : e x ≠ e v := e.injective.ne hxv
    by_cases hp : x = (conjMatching e μ).val u ∨ x = (conjMatching e μ).val v
    · have hp' : e x = μ.val (e u) ∨ e x = μ.val (e v) := by
        rcases hp with h | h <;> [left; right] <;> simpa [conjMatching] using congrArg e h
      simp [hxu, hxv, hp, h1, h2, hp']
    · have hp' : ¬(e x = μ.val (e u) ∨ e x = μ.val (e v)) := by
        rintro (h | h)
        · exact hp (Or.inl (by simp [conjMatching, ← h]))
        · exact hp (Or.inr (by simp [conjMatching, ← h]))
      rw [if_neg hxu, if_neg hxv, if_neg hp, if_neg h1, if_neg h2, if_neg hp']
      rfl

private theorem conjMatching_symm_cancel {α β : Type*} (e : β ≃ α) (ν : Matching β) :
    conjMatching e (conjMatching e.symm ν) = ν := by
  ext x; simp [conjMatching]

theorem kReachable_conj_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {G' : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G' ≃g G) (p : GraphProfile G) (k : ℕ) (μ₀ μ₁ : Matching α) :
    KReachable G' (conjGraphProfile e p).rank k
      (conjMatching e.toEquiv μ₀) (conjMatching e.toEquiv μ₁) ↔
    KReachable G p.rank k μ₀ μ₁ := by
  constructor
  · intro hr
    have hstep : ∀ ν₁ ν₂ : Matching β,
        KBlockingStep G' (conjGraphProfile e p).rank k ν₁ ν₂ →
        KBlockingStep G p.rank k (conjMatching e.toEquiv.symm ν₁)
          (conjMatching e.toEquiv.symm ν₂) := by
      rintro ν₁ ν₂ ⟨hacc, u, v, hb, rfl⟩
      have hν₁ : ν₁ = conjMatching e.toEquiv (conjMatching e.toEquiv.symm ν₁) :=
        (conjMatching_symm_cancel e.toEquiv ν₁).symm
      have haccG : IsAcceptable G (conjMatching e.toEquiv.symm ν₁) := by
        rw [hν₁] at hacc; exact (isAcceptable_conj_iff e _).1 hacc
      have hbG : IsKBlockingPair G p.rank k (conjMatching e.toEquiv.symm ν₁) (e u) (e v) := by
        rw [hν₁] at hb; exact (isKBlockingPair_conj_iff e p k _ u v).1 hb
      refine ⟨haccG, e u, e v, hbG, ?_⟩
      ext x
      have hbm := conjMatching_blockingMove e.toEquiv.symm ν₁ (G.ne_of_adj hbG.1) hbG.2.1
      have hbm' := congrArg (fun m : Matching α => m.val x) hbm
      have hu' : e.toEquiv.symm (e u) = u := e.symm_apply_apply u
      have hv' : e.toEquiv.symm (e v) = v := e.symm_apply_apply v
      simpa [conjMatching, blockingMove, blockingMoveFun, hu', hv'] using hbm'.symm
    have htr : ∀ {ν : Matching β},
        KReachable G' (conjGraphProfile e p).rank k (conjMatching e.toEquiv μ₀) ν →
        KReachable G p.rank k μ₀ (conjMatching e.toEquiv.symm ν) := by
      intro ν hrv
      induction hrv with
      | refl =>
        have h0 : conjMatching e.toEquiv.symm (conjMatching e.toEquiv μ₀) = μ₀ :=
          conjMatching_symm_cancel e.toEquiv.symm μ₀
        rw [h0]; exact .refl
      | tail _ hs ih => exact ih.tail (hstep _ _ hs)
    have h1 := htr hr
    have h2 : conjMatching e.toEquiv.symm (conjMatching e.toEquiv μ₁) = μ₁ :=
      conjMatching_symm_cancel e.toEquiv.symm μ₁
    rwa [h2] at h1
  · intro hr
    induction hr with
    | refl => exact .refl
    | tail _ hs ih =>
      rcases hs with ⟨hacc, u, v, hb, rfl⟩
      have hacc' := (isAcceptable_conj_iff e _).2 hacc
      have hb' := (isKBlockingPair_conj_iff e p k _ (e.symm u) (e.symm v)).2 (by simpa using hb)
      refine ih.tail ⟨hacc', e.symm u, e.symm v, hb', ?_⟩
      rw [conjMatching_blockingMove e.toEquiv _ (G'.ne_of_adj hb'.1) hb'.2.1]
      congr 1; ext x; simp [blockingMove, blockingMoveFun]

end EquivTransport

end Roommates.Convergence.ReachTargetBipComplete
