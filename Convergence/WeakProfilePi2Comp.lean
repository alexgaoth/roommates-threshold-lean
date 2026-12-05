import Convergence.WeakProfilePi2
import Convergence.WeakProfileCoNPComp

/-
Complete-List Weak `k`-Convergence from Every Start (`Π₂ᵖ`-Hardness)

This module is a corollary of `Convergence.WeakProfilePi2` and
`Convergence.WeakProfileCoNPComp`. For every `k ≥ 2` and every quantified 3-CNF formula `φ`
over universal variables `x` (`Fin φ.numX`) and existential variables `y` (`Fin φ.numY`), it
builds a complete strict preference profile `pi2CompleteProfile φ _ : CompleteProfile N` on
`N = 3 * φ.numX + 4 * φ.numY + 6 * φ.clauses.length + 2 * occY φ + 4 * k + 2` agents
(at most `3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2`, `card_Pi2V_le`)
by applying master-list completion to `pi2Profile φ _`, such that:

  `WeakConverges ⊤ (pi2CompleteProfile φ _).partnerRank k ↔ φ.ForallExists`

(`weakConverges_pi2CompleteProfile_iff`, specialized to `k = 2` in
`weakConverges_pi2CompleteProfile_2_iff`, and summarized existentially with the agent-count
bound in `exists_completeProfile_weakConverges_iff_forallExists`). In addition, a `k`-stable
matching exists (and is reachable from the empty matching) on `pi2CompleteProfile φ _`
exactly when `φ.Satisfiable` (`exists_isKStable_pi2CompleteProfile_iff`,
`weakConvergesFromEmpty_pi2CompleteProfile_iff`).

Imported components:
- From `Convergence.WeakProfilePi2`: `QFormula`, `Pi2V`, `pi2Pref`, `pi2Graph`, `pi2Profile`,
  `card_Pi2V_le`, `kReachable_preserves_top_k_edge`, `pi2_isKStable_sound`,
  `weakConverges_pi2_iff`, `weakConvergesFromEmpty_pi2_iff`, `exists_isKStable_pi2_iff`.
- From `Convergence.WeakProfileCoNPComp`: `masterCompletePref`, `masterCompleteProfile`,
  `restrG`, `isKStable_restrG_of_top`, `weakConverges_masterComplete_of_inc`,
  `weakConvergesFromEmpty_masterComplete_of_inc`, `exists_isKStable_masterComplete_iff_inc`,
  `weakConverges_graphProfileTopToComplete_iff`,
  `weakConvergesFromEmpty_graphProfileTopToComplete_iff`.

Facts not formalized in Lean:
1. Deciding `∀ x, ∃ y, φ(x, y)` for 3-CNF formulas is complete for `Π₂ᵖ`
   (Stockmeyer 1976; Wrathall 1976).
2. For each fixed (or unary) `k ≥ 2`, the complete strict profile `pi2CompleteProfile φ _`
   is computed in polynomial time in the size of `φ`.

Limits and related work:
- No complexity upper bound is proved, so this establishes `Π₂ᵖ`-hardness rather than
  `Π₂ᵖ`-completeness.
- Preference lists are complete (`Δ = N - 1`); there is no degree bound.
- Related work in another model: Mirrokni and Skopalik (2009) prove PSPACE-completeness of
  weak acyclicity (absence of non-singleton sink equilibria) for classes of succinctly
  represented games (weighted/player-specific congestion, anonymous, and many-to-one
  cardinal-utility two-sided market games under unilateral Nash dynamics).
-/

namespace Roommates.Convergence.WeakProfilePi2Comp

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileEachStart
open Roommates.Convergence.WeakProfilePi2
open Roommates.Convergence.WeakProfileCoNPComp

-- Section 1: Master vertex order and complete-list profile

/-- Fixed master list enumerating all vertices of `Pi2V φ k` without duplicates. -/
def allPi2V (φ : QFormula) (k : ℕ) : List (Pi2V φ k) :=
  pAllR ++ pPads φ k ++ pAllPins φ k ++ pReals φ k

private theorem embedEmptyV_inj {φ : QFormula} {k : ℕ} :
    Function.Injective (embedEmptyV (φ := φ) (k := k)) := by
  intro x y h
  rcases x with p₁ | ⟨v₁, _⟩ | ⟨c₁, _⟩ <;> rcases y with p₂ | ⟨v₂, _⟩ | ⟨c₂, _⟩
  · exact congrArg mkPad (Sum.inl.inj (Sum.inr.inj h))
  · exact Fin.elim0 v₂
  · exact Fin.elim0 c₂
  · exact Fin.elim0 v₁
  · exact Fin.elim0 v₁
  · exact Fin.elim0 v₁
  · exact Fin.elim0 c₁
  · exact Fin.elim0 c₁
  · exact Fin.elim0 c₁

private theorem mem_pPads_isPad {φ : QFormula} {k : ℕ} {l : List (V emptyF k)} {z : Pi2V φ k}
    (h : z ∈ l.map (embedEmptyV (φ := φ) (k := k))) : ∃ p : PadV k, z = mkP p := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  rcases u with p | ⟨v, _⟩ | ⟨c, _⟩
  · exact ⟨p, rfl⟩
  · exact Fin.elim0 v
  · exact Fin.elim0 c

theorem allPi2V_nodup (φ : QFormula) (k : ℕ) : (allPi2V φ k).Nodup := by
  have hR : (pAllR (φ := φ) (k := k)).Nodup := by simp [pAllR, mkR]
  have hP : (pPads φ k).Nodup := (padList_nodup emptyF k).map embedEmptyV_inj
  have hPin : (pAllPins φ k).Nodup := by
    unfold pAllPins; rw [List.nodup_flatMap]
    refine ⟨fun v _ => by simp [mkPp, mkPt, mkPf, mkPin],
      (List.nodup_finRange φ.numX).pairwise_of_forall_ne fun v₁ _ v₂ _ hne z h₁ h₂ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;>
      simp [mkPp, mkPt, mkPf, mkPin] at h <;> exact hne h
  have hY : (pAllYVars φ k).Nodup := by
    unfold pAllYVars; rw [List.nodup_flatMap]
    refine ⟨fun v _ => ?_,
      (List.nodup_finRange _).pairwise_of_forall_ne fun v₁ _ v₂ _ hne z h₁ h₂ => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => by simp [mkYU, mkYV, mkReal],
        (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne z h₁ h₂ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
        simp [mkYU, mkYV, mkReal] at h <;> exact hne h
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at h₁ h₂
      rcases h₁ with ⟨i₁, rfl | rfl⟩ <;> rcases h₂ with ⟨i₂, h | h⟩ <;>
        simp [mkYU, mkYV, mkReal] at h <;> exact hne h.1
  have hC : (pAllClauses φ k).Nodup := by
    unfold pAllClauses; rw [List.nodup_flatMap]
    refine ⟨fun c _ => allClauseNodes_nodup.map fun _ _ h =>
      (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2,
      (List.nodup_finRange _).pairwise_of_forall_ne fun c₁ _ c₂ _ hne z h₁ h₂ => ?_⟩
    rcases List.mem_map.mp h₁ with ⟨nd₁, _, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨nd₂, _, h⟩
    exact hne (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).1.symm
  have hReals : (pReals φ k).Nodup := by
    unfold pReals; rw [List.nodup_append]
    refine ⟨hY, hC, fun x hx y hy heq => ?_⟩
    subst heq
    simp only [pAllYVars, pAllClauses, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx hy
    rcases hx with ⟨v, i, rfl | rfl⟩ <;> rcases hy with ⟨c, nd, _, h⟩ <;>
      simp [mkYU, mkYV, mkCl, mkReal] at h
  unfold allPi2V; rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hR, hP, fun x hx y hy heq => ?_⟩, hPin, fun x hx y hy heq => ?_⟩,
    hReals, fun x hx y hy heq => ?_⟩
  · subst heq; obtain ⟨p, hp⟩ := mem_pPads_isPad hy
    simp only [pAllR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [mkR, mkP] at hp
  · subst heq
    simp only [pAllPins, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases List.mem_append.mp hx with hx | hx
    · simp only [pAllR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hy with ⟨v, rfl | rfl | rfl⟩ <;> rcases hx with h | h | h | h <;>
        simp [mkR, mkPp, mkPt, mkPf, mkPin] at h
    · obtain ⟨p, hp⟩ := mem_pPads_isPad hx
      rcases hy with ⟨v, rfl | rfl | rfl⟩ <;> simp [mkP, mkPp, mkPt, mkPf, mkPin] at hp
  · subst heq
    have hyR : ∃ r : QRealV φ, x = mkReal r := by
      rcases List.mem_append.mp hy with hy | hy
      · simp only [pAllYVars, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        rcases hy with ⟨v, i, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
      · simp only [pAllClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hy
        rcases hy with ⟨c, nd, _, rfl⟩; exact ⟨_, rfl⟩
    obtain ⟨r, rfl⟩ := hyR
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · simp only [pAllR, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | h <;> simp [mkR, mkReal] at h
      · obtain ⟨p, hp⟩ := mem_pPads_isPad hx; simp [mkP, mkReal] at hp
    · simp only [pAllPins, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨v, h | h | h⟩ <;> simp [mkPp, mkPt, mkPf, mkPin, mkReal] at h

theorem mem_allPi2V (φ : QFormula) (k : ℕ) (x : Pi2V φ k) : x ∈ allPi2V φ k := by
  unfold allPi2V; simp only [List.mem_append]
  rcases x with i | p | ⟨v, nd⟩ | (⟨v, i, b⟩ | ⟨c, nd⟩)
  · left; left; left; fin_cases i <;> simp [pAllR, mkR]
  · left; left; right; exact List.mem_map.mpr ⟨mkPad p, (mem_padList_iff emptyF k _).mpr ⟨p, rfl⟩, rfl⟩
  · left; right; simp only [pAllPins, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false]
    cases nd <;> exact ⟨v, by simp [mkPp, mkPt, mkPf, mkPin]⟩
  · right; simp only [pReals, List.mem_append]; left
    simp only [pAllYVars, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    cases b <;> exact ⟨v, i, by simp [mkYU, mkYV, mkReal]⟩
  · right; simp only [pReals, List.mem_append]; right
    simp only [pAllClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨c, nd, mem_allClauseNodes nd, rfl⟩

/-- Complete strict preference list on `Pi2V φ k` via master-list completion of `pi2Pref`. -/
def pi2CompPref (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : Pi2V φ k → List (Pi2V φ k) :=
  masterCompletePref (pi2Pref φ hk) (allPi2V φ k)

/-- Complete strict graph profile on `⊤ : SimpleGraph (Pi2V φ k)`. -/
def pi2CompProfile (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (⊤ : SimpleGraph (Pi2V φ k)) :=
  masterCompleteProfile (pi2Pref φ hk) (allPi2V φ k)
    (pi2Pref_nodup φ hk) (pi2Pref_irrefl φ hk) (allPi2V_nodup φ k) (mem_allPi2V φ k)

/-- Complete strict profile on `Fin (Fintype.card (Pi2V φ k))`. -/
noncomputable def pi2CompleteProfile (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    CompleteProfile (Fintype.card (Pi2V φ k)) :=
  graphProfileTopToComplete (pi2CompProfile φ hk)
    (Fintype.equivFin (Pi2V φ k)).symm

-- Section 2: Pad containment, single-vertex conditions on `pi2Profile`, and complete-list lifting

private theorem idxOf_map_inj' {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    @List.idxOf β instBEqOfDecidableEq (f a) (l.map f) =
      @List.idxOf α instBEqOfDecidableEq a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp [BEq.beq]
    · have hfxa : f x ≠ f a := fun h => hxa (hf h)
      simp [BEq.beq, hxa, hfxa, ih]

private theorem padOnlyPref_emptyF_eq' {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    padOnlyPref emptyF hk p = basePref emptyF hk (mkPad p) := by
  have hreals : allReals emptyF k = [] := by simp [allReals, allVars, allClauses, emptyF]
  rw [basePref_pad_eq emptyF hk p, hreals, List.append_nil]

private theorem mem_pi2Pref_pad_of_ne (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : Pi2V φ k} (hne : y ≠ mkP p) : y ∈ pi2Pref φ hk (mkP p) := by
  simp only [pi2Pref, List.mem_append, padOnlyPref_emptyF_eq' hk p, List.mem_map]
  have hm := mem_allPi2V φ k y
  simp only [allPi2V, List.mem_append] at hm
  rcases hm with ((hR | hP) | hPin) | hReals
  · exact Or.inl (Or.inl (Or.inr hR))
  · obtain ⟨q, rfl⟩ := mem_pPads_isPad hP
    left; left; left
    exact ⟨mkPad q, (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr
      fun h => hne (congrArg mkP (Sum.inl.inj h)), rfl⟩
  · exact Or.inr hPin
  · exact Or.inl (Or.inr hReals)

private theorem pi2_pad_len_padOnly' {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (padOnlyPref emptyF hk p).length = 4 * k - 3 := by
  rw [padOnlyPref_emptyF_eq' hk p]
  have hnod := basePref_nodup emptyF hk (mkPad p)
  have hcard : (basePref emptyF hk (mkPad p)).length =
      (Finset.univ.erase (mkPad (φ := emptyF) p)).card := by
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext z
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact mem_basePref_pad_iff emptyF hk p z
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V_eq emptyF k hk]
  simp [emptyF]; omega

private theorem pi2_pad_rank_eq' (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k} (hne : q ≠ p) :
    listRank (pi2Pref φ hk) (mkP p) (mkP q) = (profileInc emptyF hk).rank (mkPad p) (mkPad q) := by
  have hm1 : mkP (φ := φ) q ∈ pi2Pref φ hk (mkP p) :=
    mem_pi2Pref_pad_of_ne φ hk p fun h => hne (Sum.inl.inj (Sum.inr.inj h))
  have hm2 : mkPad (φ := emptyF) q ∈ basePref emptyF hk (mkPad p) :=
    (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne (Sum.inl.inj h)
  have hmpo : mkP (φ := φ) q ∈ (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)) := by
    rw [padOnlyPref_emptyF_eq' hk p]; exact List.mem_map.mpr ⟨mkPad q, hm2, rfl⟩
  rw [listRank_of_mem _ (pi2Pref_irrefl φ hk) hm1]
  have hr2 : (profileInc emptyF hk).rank (mkPad p) (mkPad q) =
      listRank (basePref emptyF hk) (mkPad p) (mkPad q) := by simp [profileInc]
  rw [hr2, listRank_of_mem _ (not_mem_basePref_self emptyF hk) hm2]
  have hsplit : pi2Pref φ hk (mkP p) =
      (padOnlyPref emptyF hk p).map embedEmptyV ++ (pAllR ++ pReals φ k ++ pAllPins φ k) := by
    simp [pi2Pref, List.append_assoc]
  rw [hsplit, idxOf_append_left hmpo, padOnlyPref_emptyF_eq' hk p]
  exact congrArg (· + 1) (idxOf_map_inj' embedEmptyV_inj (basePref emptyF hk (mkPad p)) (mkPad q))

private theorem pi2_pad_rank_le' (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k} (hne : q ≠ p) :
    listRank (pi2Pref φ hk) (mkP p) (mkP q) ≤ 4 * k - 3 := by
  letI : BEq (V emptyF k) := instBEqOfDecidableEq
  have hm2 : mkPad (φ := emptyF) q ∈ basePref emptyF hk (mkPad p) :=
    (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne (Sum.inl.inj h)
  rw [pi2_pad_rank_eq' φ hk hne]
  have hr2 : (profileInc emptyF hk).rank (mkPad p) (mkPad q) =
      listRank (basePref emptyF hk) (mkPad p) (mkPad q) := by simp [profileInc]
  rw [hr2, listRank_of_mem _ (not_mem_basePref_self emptyF hk) hm2]
  have hlt : List.idxOf (mkPad q) (basePref emptyF hk (mkPad p)) <
      (basePref emptyF hk (mkPad p)).length := List.idxOf_lt_length_iff.mpr hm2
  have hlen := pi2_pad_len_padOnly' hk p; rw [padOnlyPref_emptyF_eq' hk p] at hlen; omega

private theorem pi2_pad_nonpad_ge' (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : Pi2V φ k} (hy : ∀ q : PadV k, y ≠ mkP q) :
    4 * k - 2 ≤ listRank (pi2Pref φ hk) (mkP p) y := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  have hm : y ∈ pi2Pref φ hk (mkP p) := mem_pi2Pref_pad_of_ne φ hk p (hy p)
  have hnot : y ∉ (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)) := fun h => by
    obtain ⟨q, hq⟩ := mem_pPads_isPad h; exact hy q hq
  rw [listRank_of_mem _ (pi2Pref_irrefl φ hk) hm]
  have hsplit : pi2Pref φ hk (mkP p) =
      (padOnlyPref emptyF hk p).map embedEmptyV ++ (pAllR ++ pReals φ k ++ pAllPins φ k) := by
    simp [pi2Pref, List.append_assoc]
  rw [hsplit, List.idxOf_append_of_notMem hnot, List.length_map, pi2_pad_len_padOnly' hk p]
  omega

private theorem pi2_pad_containment' (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)}
    (hμ : IsKStable (pi2Graph φ hk) (listRank (pi2Pref φ hk)) k μ) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkP p) = mkP q := by
  classical
  have hmate_rk : ∀ p : PadV k, listRank (pi2Pref φ hk) (mkP p) (mkP (padMate p)) = 1 := fun p => by
    rw [pi2_pad_rank_eq' φ hk (padMate_ne p)]; exact (validRank_profileInc emptyF hk).pad_mate_rank p
  have hself_gt : ∀ p : PadV k, k < listRank (pi2Pref φ hk) (mkP p) (mkP p) := fun p => by
    rw [listRank_self]
    have : 4 * k - 3 ≤ (pi2Pref φ hk (mkP p)).length := by
      simp only [pi2Pref, List.length_append, List.length_map, pi2_pad_len_padOnly' hk p]; omega
    omega
  let D : Finset (PadV k) := Finset.univ.filter fun p => μ.val (mkP p) ≠ mkP (padMate p)
  let Good : Finset (PadV k) := D.filter fun p => listRank (pi2Pref φ hk) (mkP p) (μ.val (mkP p)) ≤ k
  have hD_mate : ∀ p ∈ D, padMate p ∈ D := fun p hp => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h; apply hp; have := congrArg μ.val h; rw [μ.property, padMate_padMate] at this; exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ padMate p ∈ Good := fun p hp => by
    by_contra h; push_neg at h; rcases h with ⟨hp1, hp2⟩
    have hgt1 : k < listRank (pi2Pref φ hk) (mkP p) (μ.val (mkP p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : k < listRank (pi2Pref φ hk) (mkP (padMate p)) (μ.val (mkP (padMate p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    apply hμ.2 (mkP p) (mkP (padMate p))
    refine ⟨mem_pi2Pref_pad_of_ne φ hk p (fun h => padMate_ne p (Sum.inl.inj (Sum.inr.inj h))),
      (Finset.mem_filter.mp hp).2, by rw [hmate_rk p]; omega, ?_⟩
    have hm : listRank (pi2Pref φ hk) (mkP (padMate p)) (mkP p) = 1 := by
      simpa [padMate_padMate] using hmate_rk (padMate p)
    rw [hm]; omega
  have hle1 : D.card ≤ 2 * Good.card := by
    calc D.card ≤ (Good ∪ Good.image padMate).card := Finset.card_le_card fun x hx =>
          (hcover x hx).elim (Finset.mem_union_left _) fun h =>
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨padMate x, h, padMate_padMate x⟩)
      _ ≤ Good.card + (Good.image padMate).card := Finset.card_union_le _ _
      _ ≤ Good.card + Good.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Good.card := (Nat.two_mul _).symm
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, μ.val (mkP p) = mkP q := fun p hp => by
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : listRank (pi2Pref φ hk) (mkP p) (μ.val (mkP p)) ≤ k := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (mkP p) ≠ mkP (padMate p) := (Finset.mem_filter.mp hpD).2
    have hne_self : μ.val (mkP p) ≠ mkP p := fun heq => by rw [heq] at hple; have := hself_gt p; omega
    have hadj : (pi2Graph φ hk).Adj (mkP p) (μ.val (mkP p)) := (hμ.1 (mkP p)).resolve_left hne_self
    have hisp : ∃ q : PadV k, μ.val (mkP p) = mkP q := by
      by_contra hnot; push_neg at hnot; have := pi2_pad_nonpad_ge' φ hk p hnot; omega
    obtain ⟨q, hq_eq⟩ := hisp
    have hne : q ≠ p := fun h => hne_self (hq_eq.trans (congrArg mkP h))
    have hadj0 : (graphInc emptyF hk).Adj (mkPad p) (mkPad q) :=
      (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne (Sum.inl.inj h)
    obtain ⟨q', hq'eq, hq'gt⟩ := (validRank_profileInc emptyF hk).pad_top_k p (mkPad q) hadj0
      (fun h => hne_mate (hq_eq.trans (congrArg mkP (Sum.inl.inj h))))
      (by rw [← pi2_pad_rank_eq' φ hk hne, ← hq_eq]; exact hple)
    have hq_gt : k < listRank (pi2Pref φ hk) (mkP q) (mkP p) := by
      rw [pi2_pad_rank_eq' φ hk hne.symm, Sum.inl.inj hq'eq]; exact hq'gt
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm; have h1 : μ.val (mkP q) = mkP p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm; have hr := hmate_rk q; rw [← hqm] at hr; omega
    · intro hqG; have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (mkP q) = mkP p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q; omega
  let f : PadV k → Pi2V φ k := fun p => μ.val (mkP p)
  have hsub : Good.image f ⊆ (D \ Good).image (mkP (φ := φ)) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hfeq⟩ := hgood_img p hp; exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcG : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj (μ.val.injective heq))
  have hcS : ((D \ Good).image (mkP (φ := φ))).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj heq)
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub; rw [hcG, hcS] at this; exact this
  have hsd : (D \ Good).card + Good.card = D.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image (mkP (φ := φ)) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcG, hcS]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, hqDG, hq⟩ := hgood_img p hpG
      exact ⟨q, fun h => (Finset.mem_sdiff.mp hqDG).2 (h ▸ hpG), hq⟩
    · have hmem : mkP (φ := φ) p ∈ (D \ Good).image (mkP (φ := φ)) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem; obtain ⟨q, hqG, hq⟩ := Finset.mem_image.mp hmem
      refine ⟨q, fun h => hpG (h ▸ hqG), ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, padMate_ne p, hpD⟩

private theorem pi2_rk_nonpad_add_k_le_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {a b : Pi2V φ k} (ha : ∀ p : PadV k, a ≠ mkP p) (hb : ∀ p : PadV k, b ≠ mkP p)
    (hadj : b ∈ pi2Pref φ hk a) :
    listRank (pi2Pref φ hk) a b + k ≤ listRank (pi2Pref φ hk) a a := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  have hsplit : ∃ pre suf : List (Pi2V φ k),
      pi2Pref φ hk a = pre ++ suf ∧ k ≤ suf.length ∧ ∀ z ∈ suf, ∃ p : PadV k, z = mkP p := by
    rcases a with i | p | ⟨v, nd⟩ | r
    · fin_cases i
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
    · exact absurd rfl (ha p)
    · cases nd
      · exact ⟨_, pPads φ k, rfl, by simp [pPads, padList_length]; omega, fun _ => mem_pPads_isPad⟩
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
      · exact ⟨_, pP2 φ k, rfl, by simp [pP2, padP2_length emptyF hk]; omega, fun _ => mem_pPads_isPad⟩
    · exact ⟨_, pP2' φ k, rfl, by simp [pP2', padP2'_length emptyF hk], fun _ => mem_pPads_isPad⟩
  rcases hsplit with ⟨pre, suf, heq, hsuf_len, hsuf_pad⟩
  rw [listRank_of_mem _ (pi2Pref_irrefl φ hk) hadj, listRank_self, heq]
  rw [heq] at hadj
  have hb_pre : b ∈ pre := by
    rcases List.mem_append.mp hadj with h1 | h2
    · exact h1
    · rcases hsuf_pad b h2 with ⟨p, hp⟩; exact absurd hp (hb p)
  rw [idxOf_append_left hb_pre, List.length_append]
  have hlt : List.idxOf b pre < pre.length := List.idxOf_lt_length_iff.mpr hb_pre
  omega

private theorem kStable_pi2_hno_single (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (ν : Matching (Pi2V φ k))
    (hν : IsKStable (pi2Graph φ hk) (listRank (pi2Pref φ hk)) k ν) :
    ∀ a b, (pi2Graph φ hk).Adj a b → ν.val b = b →
      listRank (pi2Pref φ hk) a (ν.val a) < listRank (pi2Pref φ hk) a b + k := by
  intro a b hadj hb_s
  have hpad := pi2_pad_containment' φ hk hν
  have hb_np : ∀ p : PadV k, b ≠ mkP p := fun p hp => by
    subst hp; rcases hpad p with ⟨q, hqp, hq⟩; rw [hb_s] at hq
    exact hqp (Sum.inl.inj (Sum.inr.inj hq)).symm
  by_cases ha : ∃ p : PadV k, a = mkP p
  · rcases ha with ⟨p, rfl⟩
    rcases hpad p with ⟨q, hqp, hq⟩
    rw [hq]
    have h1 := pi2_pad_rank_le' φ hk hqp
    have h2 := pi2_pad_nonpad_ge' φ hk p hb_np
    omega
  · push_neg at ha
    have hba : listRank (pi2Pref φ hk) b a + k ≤ listRank (pi2Pref φ hk) b (ν.val b) := by
      rw [hb_s]; exact pi2_rk_nonpad_add_k_le_self φ hk hb_np ha (pi2Pref_symm φ hk hadj)
    by_contra hge; push_neg at hge
    apply hν.2 a b
    refine ⟨hadj, fun h => ?_, hge, hba⟩
    have := congrArg ν.val h; rw [ν.property, hb_s] at this
    exact (pi2Graph φ hk).ne_of_adj hadj this

private theorem kStable_pi2_hindep (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (ν : Matching (Pi2V φ k))
    (hν : IsKStable (pi2Graph φ hk) (listRank (pi2Pref φ hk)) k ν) :
    ∀ a b, (pi2Graph φ hk).Adj a b → ν.val a = a → ν.val b = b → False := by
  intro a b hadj ha_s hb_s
  have hpad := pi2_pad_containment' φ hk hν
  have ha_np : ∀ p : PadV k, a ≠ mkP p := fun p hp => by
    subst hp; rcases hpad p with ⟨q, hqp, hq⟩; rw [ha_s] at hq
    exact hqp (Sum.inl.inj (Sum.inr.inj hq)).symm
  have hb_np : ∀ p : PadV k, b ≠ mkP p := fun p hp => by
    subst hp; rcases hpad p with ⟨q, hqp, hq⟩; rw [hb_s] at hq
    exact hqp (Sum.inl.inj (Sum.inr.inj hq)).symm
  apply hν.2 a b
  refine ⟨hadj, fun h => (pi2Graph φ hk).ne_of_adj hadj (ha_s.symm.trans h), ?_, ?_⟩
  · rw [ha_s]; exact pi2_rk_nonpad_add_k_le_self φ hk ha_np hb_np hadj
  · rw [hb_s]; exact pi2_rk_nonpad_add_k_le_self φ hk hb_np ha_np (pi2Pref_symm φ hk hadj)

/-- If `φ.ForallExists`, then `pi2CompProfile φ _` weakly `k`-converges from every start (`k ≥ 2`). -/
theorem weakConverges_pi2Comp_of_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    (hfe : φ.ForallExists) :
    WeakConverges (⊤ : SimpleGraph (Pi2V φ k))
      (pi2CompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact weakConverges_masterComplete_of_inc
    (pi2Pref_nodup φ hk1) (pi2Pref_irrefl φ hk1) (fun _ _ => pi2Pref_symm φ hk1)
    (allPi2V_nodup φ k) (mem_allPi2V φ k) hk1
    ((weakConverges_pi2_iff φ hk).mpr hfe)
    (kStable_pi2_hno_single φ hk1) (kStable_pi2_hindep φ hk1)

/-- A `k`-stable matching exists on `pi2CompProfile φ _` iff `φ.Satisfiable` (`k ≥ 2`). -/
theorem exists_isKStable_pi2Comp_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Pi2V φ k),
      IsKStable (⊤ : SimpleGraph (Pi2V φ k))
        (pi2CompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k μ) ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  rw [pi2CompProfile, exists_isKStable_masterComplete_iff_inc
    (pi2Pref_nodup φ hk1) (pi2Pref_irrefl φ hk1) (fun _ _ => pi2Pref_symm φ hk1)
    (allPi2V_nodup φ k) (mem_allPi2V φ k) hk1
    (kStable_pi2_hno_single φ hk1) (kStable_pi2_hindep φ hk1)]
  exact exists_isKStable_pi2_iff φ hk

/-- Weak `k`-convergence from the empty matching on `pi2CompProfile φ _` holds iff `φ.Satisfiable` (`k ≥ 2`). -/
theorem weakConvergesFromEmpty_pi2Comp_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Pi2V φ k))
      (pi2CompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  constructor
  · rintro ⟨μ, _, hst⟩
    exact (exists_isKStable_pi2Comp_iff φ hk).mp ⟨μ, hst⟩
  · intro hsat
    exact weakConvergesFromEmpty_masterComplete_of_inc
      (pi2Pref_nodup φ hk1) (pi2Pref_irrefl φ hk1) (fun _ _ => pi2Pref_symm φ hk1)
      (allPi2V_nodup φ k) (mem_allPi2V φ k) hk1
      ((weakConvergesFromEmpty_pi2_iff φ hk).mpr hsat)
      (kStable_pi2_hno_single φ hk1) (kStable_pi2_hindep φ hk1)

-- Section 3: Non-convergence on `⊤` when `¬ φ.ForallExists`

/-- Starting matching on `⊤` pairing each `mkPp v` with `mkLit v (a v)` and leaving all other vertices single. -/
private def pi2CompPinFun (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) : Pi2V φ k → Pi2V φ k
  | Sum.inr (Sum.inr (Sum.inl (v, .p))) => mkLit v (a v)
  | Sum.inr (Sum.inr (Sum.inl (v, .t))) => if a v then mkPp v else mkPt v
  | Sum.inr (Sum.inr (Sum.inl (v, .f))) => if a v then mkPf v else mkPp v
  | x => x

private theorem pi2CompPinFun_involutive (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) :
    Function.Involutive (pi2CompPinFun φ k a) := by
  intro z
  rcases z with i | p | ⟨v, nd⟩ | r
  · rfl
  · rfl
  · cases nd <;> cases h : a v <;> simp [pi2CompPinFun, mkLit, mkPp, mkPt, mkPf, mkPin, h]
  · rfl

private def pi2CompPinStart (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) : Matching (Pi2V φ k) :=
  ⟨⟨pi2CompPinFun φ k a, pi2CompPinFun φ k a,
    pi2CompPinFun_involutive φ k a, pi2CompPinFun_involutive φ k a⟩,
   pi2CompPinFun_involutive φ k a⟩

/-- If `¬ φ.ForallExists`, then `pi2CompProfile φ _` does not weakly `k`-converge from every start (`k ≥ 2`). -/
theorem not_weakConverges_pi2Comp_of_not_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    (hnot : ¬ φ.ForallExists) :
    ¬ WeakConverges (⊤ : SimpleGraph (Pi2V φ k))
        (pi2CompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  simp only [QFormula.ForallExists, not_forall, not_exists] at hnot
  obtain ⟨a, ha⟩ := hnot
  intro hwc
  have hacc : IsAcceptable (⊤ : SimpleGraph (Pi2V φ k)) (pi2CompPinStart φ k a) := fun x => by
    by_cases h : (pi2CompPinStart φ k a).val x = x
    · exact Or.inl h
    · exact Or.inr (Ne.symm h)
  obtain ⟨μ', hr, hst⟩ := hwc (pi2CompPinStart φ k a) hacc
  have hpos : ∀ x y : Pi2V φ k, (⊤ : SimpleGraph (Pi2V φ k)).Adj x y →
      1 ≤ (pi2CompProfile φ hk1).rank x y := fun x y hxy => by
    change 1 ≤ listRank (masterCompletePref (pi2Pref φ hk1) (allPi2V φ k)) x y
    have hm : y ∈ masterCompletePref (pi2Pref φ hk1) (allPi2V φ k) x :=
      masterCompletePref_complete _ (mem_allPi2V φ k) x y hxy.symm
    rw [listRank_of_mem _ (masterCompletePref_irrefl _ _ (pi2Pref_irrefl φ hk1)) hm]
    omega
  have hpin_eq : ∀ v : Fin φ.numX, μ'.val (mkPp v) = mkLit v (a v) := fun v => by
    have hru : (pi2CompProfile φ hk1).rank (mkPp v) (mkLit v (a v)) ≤ k := by
      change listRank (masterCompletePref (pi2Pref φ hk1) (allPi2V φ k)) (mkPp v) (mkLit v (a v)) ≤ k
      have hm : mkLit (φ := φ) (k := k) v (a v) ∈ masterCompletePref (pi2Pref φ hk1) (allPi2V φ k) (mkPp v) := by
        cases a v <;> simp [masterCompletePref, pi2Pref, mkLit, mkPt, mkPf, mkPp, mkPin]
      rw [listRank_of_mem _ (masterCompletePref_irrefl _ _ (pi2Pref_irrefl φ hk1)) hm]
      cases a v <;> simp [masterCompletePref, pi2Pref, mkLit, mkPt, mkPf, mkPp, mkPin] <;> omega
    have hrv : (pi2CompProfile φ hk1).rank (mkLit v (a v)) (mkPp v) ≤ k := by
      change listRank (masterCompletePref (pi2Pref φ hk1) (allPi2V φ k)) (mkLit v (a v)) (mkPp v) ≤ k
      have hm : mkPp (φ := φ) (k := k) v ∈ masterCompletePref (pi2Pref φ hk1) (allPi2V φ k) (mkLit v (a v)) := by
        cases a v <;> simp [masterCompletePref, pi2Pref, mkLit, mkPt, mkPf, mkPp, mkPin]
      rw [listRank_of_mem _ (masterCompletePref_irrefl _ _ (pi2Pref_irrefl φ hk1)) hm]
      cases a v <;> simp [masterCompletePref, pi2Pref, mkLit, mkPt, mkPf, mkPp, mkPin] <;> omega
    exact kReachable_preserves_top_k_edge hpos hru hrv hr rfl
  let ν : Matching (Pi2V φ k) := restrG (pi2Graph φ hk1) μ'
  have hν : IsKStable (pi2Graph φ hk1) (pi2Profile φ hk1).rank k ν :=
    isKStable_restrG_of_top (pi2Pref_irrefl φ hk1) (fun _ _ => pi2Pref_symm φ hk1)
      (mem_allPi2V φ k) hst
  have hν_pin : ∀ v : Fin φ.numX, ν.val (mkPp v) = mkLit v (a v) := fun v => by
    have hadj : (pi2Graph φ hk1).Adj (mkPp v) (mkLit v (a v)) := by
      cases a v <;> simp [pi2Graph, listGraph, pi2Pref, mkLit, mkPt, mkPf, mkPp, mkPin]
    change (if (pi2Graph φ hk1).Adj (mkPp v) (μ'.val (mkPp v)) then μ'.val (mkPp v) else mkPp v) = _
    rw [hpin_eq v, if_pos hadj]
  obtain ⟨_, y, hy⟩ := pi2_isKStable_sound φ hk hν
  have hax : (fun v => decide (ν.val (mkPp v) = mkPt v)) = a := by
    funext v; rw [hν_pin v]; cases a v <;> simp [mkLit, mkPt, mkPf, mkPin]
  rw [hax] at hy
  exact ha y hy

-- Section 4: Complete-list equivalences on `Pi2V` and `CompleteProfile N`

/-- Complete-list all-start weak `k`-convergence equivalence on `⊤ : SimpleGraph (Pi2V φ k)` (`k ≥ 2`). -/
theorem weakConverges_pi2Comp_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Pi2V φ k))
      (pi2CompProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.ForallExists :=
  ⟨fun hwc => by by_contra hnot; exact not_weakConverges_pi2Comp_of_not_forallExists φ hk hnot hwc,
   weakConverges_pi2Comp_of_forallExists φ hk⟩

/-- Complete-list all-start weak `k`-convergence equivalence on `CompleteProfile N` (`k ≥ 2`). -/
theorem weakConverges_pi2CompleteProfile_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V φ k))))
      (pi2CompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ↔
      φ.ForallExists := by
  rw [pi2CompleteProfile, weakConverges_graphProfileTopToComplete_iff]
  exact weakConverges_pi2Comp_iff φ hk

/-- Specialization of `weakConverges_pi2CompleteProfile_iff` to `k = 2`. -/
theorem weakConverges_pi2CompleteProfile_2_iff (φ : QFormula) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V φ 2))))
      (pi2CompleteProfile φ (by decide : 1 ≤ 2)).partnerRank 2 ↔
      φ.ForallExists :=
  weakConverges_pi2CompleteProfile_iff φ (le_refl 2)

/-- Weak `k`-convergence from the empty matching on `pi2CompleteProfile φ _` holds iff `φ.Satisfiable` (`k ≥ 2`). -/
theorem weakConvergesFromEmpty_pi2CompleteProfile_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V φ k))))
      (pi2CompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ↔
      φ.Satisfiable := by
  rw [pi2CompleteProfile, weakConvergesFromEmpty_graphProfileTopToComplete_iff]
  exact weakConvergesFromEmpty_pi2Comp_iff φ hk

/-- Existence of a `k`-stable matching on `pi2CompleteProfile φ _` holds iff `φ.Satisfiable` (`k ≥ 2`). -/
theorem exists_isKStable_pi2CompleteProfile_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Fin (Fintype.card (Pi2V φ k))),
      IsKStable (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V φ k))))
        (pi2CompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k μ) ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  constructor
  · rintro ⟨μ, hst⟩
    let e := (Fintype.equivFin (Pi2V φ k)).symm
    let μ' : Matching (Pi2V φ k) :=
      ⟨(e.symm.trans μ.val).trans e, fun x => by
        change e (μ.val (e.symm (e (μ.val (e.symm x))))) = x
        rw [Equiv.symm_apply_apply, μ.property, Equiv.apply_symm_apply]⟩
    have hst' : IsKStable (⊤ : SimpleGraph (Pi2V φ k)) (pi2CompProfile φ hk1).rank k μ' := by
      refine ⟨fun x => by by_cases h : μ'.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h),
        fun u v hbp => hst.2 (e.symm u) (e.symm v) ?_⟩
      rcases hbp with ⟨huv, hne, h1, h2⟩
      refine ⟨fun h => huv (e.symm.injective h),
        fun h => hne (by change e (μ.val (e.symm u)) = v; rw [h]; exact e.apply_symm_apply v), ?_, ?_⟩
      · rw [pi2CompleteProfile, graphProfileTopToComplete_partnerRank,
            graphProfileTopToComplete_partnerRank]
        simpa [μ', e] using h1
      · rw [pi2CompleteProfile, graphProfileTopToComplete_partnerRank,
            graphProfileTopToComplete_partnerRank]
        simpa [μ', e] using h2
    exact (exists_isKStable_pi2Comp_iff φ hk).mp ⟨μ', hst'⟩
  · intro hsat
    obtain ⟨μ, _, hst⟩ := (weakConvergesFromEmpty_pi2CompleteProfile_iff φ hk).mpr hsat
    exact ⟨μ, hst⟩

/-- Existential summary on `CompleteProfile N` with the linear agent-count bound (`k ≥ 2`). -/
theorem exists_completeProfile_weakConverges_iff_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (p : CompleteProfile N),
      N ≤ 3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2 ∧
      (WeakConverges (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ φ.ForallExists) ∧
      (WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ φ.Satisfiable) ∧
      ((∃ μ : Matching (Fin N), IsKStable (⊤ : SimpleGraph (Fin N)) p.partnerRank k μ) ↔ φ.Satisfiable) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact ⟨Fintype.card (Pi2V φ k), pi2CompleteProfile φ hk1,
    card_Pi2V_le φ k hk1,
    weakConverges_pi2CompleteProfile_iff φ hk,
    weakConvergesFromEmpty_pi2CompleteProfile_iff φ hk,
    exists_isKStable_pi2CompleteProfile_iff φ hk⟩

/-- Concrete complete-list separation for every `k ≥ 2`: on `qFormulaFalseEx`, `pi2CompleteProfile`
has a `k`-stable matching reachable from the empty matching, yet fails weak `k`-convergence from
every start. -/
theorem qFormulaFalseEx_complete_separates_convergence {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V qFormulaFalseEx k))))
      (pi2CompleteProfile qFormulaFalseEx (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ∧
    ¬ WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V qFormulaFalseEx k))))
        (pi2CompleteProfile qFormulaFalseEx (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k :=
  ⟨(weakConvergesFromEmpty_pi2CompleteProfile_iff qFormulaFalseEx hk).mpr qFormula_false_example_satisfiable,
   fun h => qFormula_false_example ((weakConverges_pi2CompleteProfile_iff qFormulaFalseEx hk).mp h)⟩
end Roommates.Convergence.WeakProfilePi2Comp
