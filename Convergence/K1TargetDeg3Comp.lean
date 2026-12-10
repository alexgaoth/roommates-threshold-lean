import Convergence.K1TargetDeg3Core
import Convergence.K1TargetDeg3Sound

/-!
# Completeness of the Bipartite Degree-at-Most-3 `k = 1` Target Reachability Reduction

Proves `deg3_complete`: if `φ.Satisfiable`, then `deg3Target φ` is reachable from `deg3Start φ`
via `1`-blocking pairs in `(deg3Graph φ, deg3Profile φ)`.
-/

namespace Roommates.Convergence.K1TargetDeg3

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ReachTargetIndep2k

lemma idxOfDec_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : ℕ} (hi : i < l.length), idxOfDec (l[i]'hi) l = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, hnd, 0, _ => by simp [idxOfDec]
  | a :: t, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hmem : t[i]'(Nat.lt_of_succ_lt_succ hi) ∈ t := List.getElem_mem _
    have hne : a ≠ t[i]'(Nat.lt_of_succ_lt_succ hi) := fun e => hnd.1 (e ▸ hmem)
    simp only [List.getElem_cons_succ, idxOfDec, hne, ↓reduceIte]
    rw [idxOfDec_getElem_of_nodup hnd.2]

lemma prevInList_getElem_succ {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : ℕ} (hi : i + 1 < l.length),
      prevInList (l[i + 1]'hi) l = some (l[i]'(Nat.lt_of_succ_lt hi))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [_], _, _, hi => by simp at hi
  | a :: b :: t, hnd, 0, _ => by simp [prevInList]
  | a :: b :: t, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hnd2 := List.nodup_cons.mp hnd.2
    have hmem : t[i]'(by simpa using hi) ∈ t := List.getElem_mem _
    have hne : b ≠ t[i]'(by simpa using hi) := fun e => hnd2.1 (e ▸ hmem)
    simp only [List.getElem_cons_succ, prevInList, hne, ↓reduceIte]
    exact prevInList_getElem_succ hnd.2 (by simpa using hi)

lemma prevInList_getElem_zero {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → (h0 : 0 < l.length) → prevInList (l[0]'h0) l = none
  | [], _, h0 => absurd h0 (Nat.not_lt_zero _)
  | [_], _, _ => by simp [prevInList]
  | a :: b :: t, hnd, _ => by
    rw [List.nodup_cons] at hnd
    have hne : b ≠ a := fun e => hnd.1 (e ▸ List.mem_cons_self)
    simp only [List.getElem_cons_zero, prevInList, hne, ↓reduceIte]
    cases hp : prevInList a (b :: t) with
    | none => rfl
    | some u => exact absurd (prevInList_mem_both hp).2 hnd.1

lemma nextInList_getElem_last {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : ℕ} (hi : i < l.length), i + 1 = l.length →
      nextInList (l[i]'hi) l = none
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, 0, _, _ => by simp [nextInList]
  | [_], _, i + 1, hi, _ => by simp at hi
  | a :: b :: t, hnd, 0, _, hlen => by simp at hlen
  | a :: b :: t, hnd, i + 1, hi, hlen => by
    rw [List.nodup_cons] at hnd
    have hmem : (b :: t)[i]'(by simpa using hi) ∈ b :: t := List.getElem_mem _
    have hne : a ≠ (b :: t)[i]'(by simpa using hi) := fun e => hnd.1 (e ▸ hmem)
    simp only [List.getElem_cons_succ, nextInList, hne, ↓reduceIte]
    exact nextInList_getElem_last hnd.2 (by simpa using hi) (by simp only [List.length_cons] at hlen ⊢; omega)

lemma rank_lt_self_of_adj {φ : Formula} {x y : Deg3V φ} (hadj : (deg3Graph φ).Adj x y) :
    (deg3Profile φ).rank x y + 1 ≤ (deg3Profile φ).rank x x := by
  have h1 := (deg3Profile φ).rank_le x y hadj
  have h2 := (deg3Profile φ).rank_self x
  omega

lemma rank_sp1_a (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    (deg3Profile φ).rank (dSp c j true) (dCl c j false) = 2 := by
  have hne : (dSp c j false : Deg3V φ) ≠ dCl c j false := by simp [dSp, dCl]
  rw [deg3Profile, listProfile_rank]
  cases h : nextInChain φ (c, j) with
  | none =>
    have hp : deg3Pref φ (dSp c j true) = [dSp c j false, dCl c j false] := by simp [deg3Pref, h]
    exact listRank_second (deg3Pref_irrefl φ) hp hne
  | some p =>
    rcases p with ⟨c', j'⟩
    have hp : deg3Pref φ (dSp c j true) = [dSp c j false, dCl c j false, dSp c' j' false] := by
      simp [deg3Pref, h]
    exact listRank_second (deg3Pref_irrefl φ) hp hne

lemma rank_sp1_next (φ : Formula) {c c' : Fin φ.clauses.length} {j j' : Fin 3}
    (h : nextInChain φ (c, j) = some (c', j')) :
    (deg3Profile φ).rank (dSp c j true) (dSp c' j' false) = 3 := by
  have hp : deg3Pref φ (dSp c j true) = [dSp c j false, dCl c j false, dSp c' j' false] := by
    simp [deg3Pref, h]
  have h13 : (dSp c j false : Deg3V φ) ≠ dSp c' j' false := by
    intro e; exact nextInChain_ne φ h (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))).1.symm
  have h23 : (dCl c j false : Deg3V φ) ≠ dSp c' j' false := by simp [dCl, dSp]
  rw [deg3Profile, listProfile_rank]
  exact listRank_third (deg3Pref_irrefl φ) hp h13 h23

lemma rank_varW_first (φ : Formula) {v : Fin φ.numVars} {pol : Bool}
    {c : Fin φ.clauses.length} {j : Fin 3} (h : firstOcc φ v pol = some (c, j)) :
    (deg3Profile φ).rank (dVar v pol true) (dSp c j false) = 3 := by
  have hp : deg3Pref φ (dVar v pol true) = [dVar v pol false, dVar v (!pol) false, dSp c j false] := by
    simp [deg3Pref, h]
  rw [deg3Profile, listProfile_rank]
  exact listRank_third (deg3Pref_irrefl φ) hp (by simp [dVar, dSp]) (by simp [dVar, dSp])

lemma firstOcc_eq_getElem_zero (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (h0 : 0 < (litOccs φ v pol).length) :
    firstOcc φ v pol = some ((litOccs φ v pol)[0]'h0) := by
  unfold firstOcc; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]

lemma prevInChain_getElem_zero (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (h0 : 0 < (litOccs φ v pol).length) :
    prevInChain φ ((litOccs φ v pol)[0]'h0) = none := by
  have hlit : φ.clauses[((litOccs φ v pol)[0]'h0).1] ((litOccs φ v pol)[0]'h0).2 = (v, pol) :=
    (mem_litOccs φ v pol _).1 (List.getElem_mem h0)
  unfold prevInChain; rw [hlit]
  exact prevInList_getElem_zero (nodup_litOccs φ v pol) h0

lemma prevInChain_getElem_succ (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    {i : ℕ} (hi : i + 1 < (litOccs φ v pol).length) :
    prevInChain φ ((litOccs φ v pol)[i + 1]'hi) =
      some ((litOccs φ v pol)[i]'(Nat.lt_of_succ_lt hi)) := by
  have hlit : φ.clauses[((litOccs φ v pol)[i + 1]'hi).1] ((litOccs φ v pol)[i + 1]'hi).2 = (v, pol) :=
    (mem_litOccs φ v pol _).1 (List.getElem_mem hi)
  unfold prevInChain; rw [hlit]
  exact prevInList_getElem_succ (nodup_litOccs φ v pol) hi

lemma nextInChain_getElem_of_lt (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    {i : ℕ} (hi : i + 1 < (litOccs φ v pol).length) :
    nextInChain φ ((litOccs φ v pol)[i]'(Nat.lt_of_succ_lt hi)) =
      some ((litOccs φ v pol)[i + 1]'hi) :=
  (nextInChain_iff_prevInChain φ _ _).2 (prevInChain_getElem_succ φ v pol hi)

lemma nextInChain_getElem_last (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    {i : ℕ} (hi : i < (litOccs φ v pol).length) (hlast : i + 1 = (litOccs φ v pol).length) :
    nextInChain φ ((litOccs φ v pol)[i]'hi) = none := by
  have hlit : φ.clauses[((litOccs φ v pol)[i]'hi).1] ((litOccs φ v pol)[i]'hi).2 = (v, pol) :=
    (mem_litOccs φ v pol _).1 (List.getElem_mem hi)
  unfold nextInChain; rw [hlit]
  exact nextInList_getElem_last (nodup_litOccs φ v pol) hi hlast

lemma dSpIn_getElem_zero (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (h0 : 0 < (litOccs φ v pol).length) :
    dSpIn φ ((litOccs φ v pol)[0]'h0).1 ((litOccs φ v pol)[0]'h0).2 = dVar v pol true := by
  have hlit : φ.clauses[((litOccs φ v pol)[0]'h0).1] ((litOccs φ v pol)[0]'h0).2 = (v, pol) :=
    (mem_litOccs φ v pol _).1 (List.getElem_mem h0)
  simp [dSpIn, prevInChain_getElem_zero φ v pol h0, hlit]

lemma dSpIn_getElem_succ (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    {i : ℕ} (hi : i + 1 < (litOccs φ v pol).length) :
    dSpIn φ ((litOccs φ v pol)[i + 1]'hi).1 ((litOccs φ v pol)[i + 1]'hi).2 =
      dSp ((litOccs φ v pol)[i]'(Nat.lt_of_succ_lt hi)).1
          ((litOccs φ v pol)[i]'(Nat.lt_of_succ_lt hi)).2 true := by
  simp [dSpIn, prevInChain_getElem_succ φ v pol hi]

/-- Single `1`-blocking step lifted to `KReachable`. -/
lemma kReachable_step {φ : Formula} {μ : Matching (Deg3V φ)} {x y : Deg3V φ}
    (hacc : IsAcceptable (deg3Graph φ) μ)
    (hb : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ x y) :
    KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ
      (blockingMove μ (SimpleGraph.ne_of_adj _ hb.1) hb.2.1) :=
  Relation.ReflTransGen.single ⟨hacc, x, y, hb, rfl⟩

/-- Outer invariant after processing variables `done`: vars in `done` are in target,
vars outside `done` are in start, all splitters are in `sp0 ↔ sp1`, and clause `c` is in
target iff its witness variable lies in `done`. -/
def DoneState (φ : Formula) (wit : Fin φ.clauses.length → Fin 3)
    (done : List (Fin φ.numVars)) (μ : Matching (Deg3V φ)) : Prop :=
  IsAcceptable (deg3Graph φ) μ ∧
  (∀ v' b, μ.val (dVar v' b false) = if v' ∈ done then dVar v' b true else dVar v' (!b) true) ∧
  (∀ c j, μ.val (dSp c j false) = dSp c j true) ∧
  (∀ c j, μ.val (dCl c j false) =
    if (φ.clauses[c] (wit c)).1 ∈ done then dCl c (next3 j) true else dCl c j true)

/-- Cascade-down invariant after advancing `m` steps along `ch := litOccs φ v (α v)`. -/
def CascState (φ : Formula) (α : Fin φ.numVars → Bool) (wit : Fin φ.clauses.length → Fin 3)
    (done : List (Fin φ.numVars)) (v : Fin φ.numVars) (m : ℕ) (μ : Matching (Deg3V φ)) : Prop :=
  let ch := litOccs φ v (α v)
  IsAcceptable (deg3Graph φ) μ ∧
  (∀ v' b, v' ≠ v → μ.val (dVar v' b false) = if v' ∈ done then dVar v' b true else dVar v' (!b) true) ∧
  μ.val (dVar v (!(α v)) false) = dVar v (!(α v)) true ∧
  μ.val (dVar v (α v) false) = dVar v (α v) false ∧
  (m = 0 → μ.val (dVar v (α v) true) = dVar v (α v) true) ∧
  (∀ (h0 : 0 < ch.length), 0 < m →
    μ.val (dVar v (α v) true) = dSp (ch[0]'h0).1 (ch[0]'h0).2 false) ∧
  (∀ c j, ((c, j) ∉ ch ∨ m ≤ idxOfDec (c, j) ch) → μ.val (dSp c j false) = dSp c j true) ∧
  (∀ i (hi : i < ch.length), i < m →
    μ.val (dSp (ch[i]'hi).1 (ch[i]'hi).2 false) = dSpIn φ (ch[i]'hi).1 (ch[i]'hi).2) ∧
  (∀ i (hi : i + 1 < ch.length), i + 1 < m →
    μ.val (dSp (ch[i]'(Nat.lt_of_succ_lt hi)).1 (ch[i]'(Nat.lt_of_succ_lt hi)).2 true) =
      dSp (ch[i + 1]'hi).1 (ch[i + 1]'hi).2 false) ∧
  (∀ i (hi : i < ch.length), i + 1 = m →
    μ.val (dSp (ch[i]'hi).1 (ch[i]'hi).2 true) = dSp (ch[i]'hi).1 (ch[i]'hi).2 true) ∧
  (∀ c j, μ.val (dCl c j false) =
    if (φ.clauses[c] (wit c)).1 ∈ done then dCl c (next3 j) true else dCl c j true)

lemma dSp_inj_occ {φ : Formula} {c₁ c₂ : Fin φ.clauses.length} {j₁ j₂ : Fin 3} {b₁ b₂ : Bool}
    (h : (dSp c₁ j₁ b₁ : Deg3V φ) = dSp c₂ j₂ b₂) : (c₁, j₁) = (c₂, j₂) :=
  (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1

lemma litOccs_getElem_ne {φ : Formula} {v : Fin φ.numVars} {pol : Bool}
    {i k : ℕ} (hi : i < (litOccs φ v pol).length) (hk : k < (litOccs φ v pol).length) (hne : i ≠ k) :
    (litOccs φ v pol)[i]'hi ≠ (litOccs φ v pol)[k]'hk :=
  fun e => hne ((List.Nodup.getElem_inj_iff (nodup_litOccs φ v pol)).1 e)

lemma deg3Color_dSpIn (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    deg3Color (dSpIn φ c j) = true := by
  unfold dSpIn; cases prevInChain φ (c, j) <;> rfl

lemma blockingMove_abandoned_left {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j a : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hai : a ≠ i) (haj : a ≠ j) (ha : μ.val i = a) :
    (blockingMove μ hij hneq).val a = a := by
  change blockingMoveFun μ i j a = a; simp [blockingMoveFun, hai, haj, ha]

lemma blockingMove_abandoned_right {α : Type*} [DecidableEq α] (μ : Matching α)
    {i j a : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hai : a ≠ i) (haj : a ≠ j) (ha : μ.val j = a) :
    (blockingMove μ hij hneq).val a = a := by
  change blockingMoveFun μ i j a = a; simp [blockingMoveFun, hai, haj, ha]

/-- Step 1 of variable `v`: fire `{u(v, !α v), w(v, !α v)}` to enter `CascState … v 0`. -/
lemma step_var_init {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} (hv : v ∉ done) {μ : Matching (Deg3V φ)}
    (hd : DoneState φ wit done μ) :
    ∃ μ₁, KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ₁ ∧
      CascState φ α wit done v 0 μ₁ := by
  rcases hd with ⟨hacc, hvar, hsp, hcl⟩
  have hu_npol : μ.val (dVar v (!(α v)) false) = dVar v (α v) true := by simpa [hv] using hvar v (!(α v))
  have hu_pol : μ.val (dVar v (α v) false) = dVar v (!(α v)) true := by simpa [hv] using hvar v (α v)
  have hw_npol : μ.val (dVar v (!(α v)) true) = dVar v (α v) false := by rw [← hu_pol, μ.2]
  have hadj : (deg3Graph φ).Adj (dVar v (!(α v)) false) (dVar v (!(α v)) true) := by
    change dVar v (!(α v)) true ∈ deg3Pref φ (dVar v (!(α v)) false); simp [deg3Pref]
  have hbp : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ
      (dVar v (!(α v)) false) (dVar v (!(α v)) true) := by
    refine ⟨hadj, ?_, ?_, ?_⟩
    · rw [hu_npol]; simp [dVar]
    · have h2 := (rank_varU_w φ v (!(α v))).2; simp only [Bool.not_not] at h2
      rw [hu_npol, (rank_varU_w φ v (!(α v))).1, h2]
    · have h2 := (rank_varW_u φ v (!(α v))).2; simp only [Bool.not_not] at h2
      rw [hw_npol, (rank_varW_u φ v (!(α v))).1, h2]
  refine ⟨blockingMove μ (SimpleGraph.ne_of_adj _ hadj) hbp.2.1, kReachable_step hacc hbp, ?_⟩
  refine ⟨blockingMove_isAcceptable hacc hadj hbp.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' b hne
    refine blockingMove_preserves_pair _ _ (hvar v' b)
      (by simp [dVar, hne]) (by simp [dVar, hne]) ?_ ?_ <;> split_ifs <;> simp [dVar, hne]
  · exact blockingMove_apply_left μ _ _
  · exact blockingMove_abandoned_right μ _ _ (by simp [dVar]) (by simp [dVar]) hw_npol
  · intro _
    exact blockingMove_abandoned_left μ _ _ (by simp [dVar]) (by simp [dVar]) hu_npol
  · intro _ h0; omega
  · intro c j _
    exact blockingMove_preserves_pair _ _ (hsp c j)
      (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar])
  · intro i _ hi; omega
  · intro i _ hi; omega
  · intro i _ hi; omega
  · intro c j
    refine blockingMove_preserves_pair _ _ (hcl c j)
      (by simp [dCl, dVar]) (by simp [dCl, dVar]) ?_ ?_ <;> split_ifs <;> simp [dCl, dVar]

/-- One cascade step: match `sp0(ch[m])` with `dSpIn(ch[m])` (which is currently single). -/
lemma step_cascade {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {m : ℕ}
    (hm : m < (litOccs φ v (α v)).length) {μ : Matching (Deg3V φ)}
    (hc : CascState φ α wit done v m μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      CascState φ α wit done v (m + 1) μ' := by
  rcases hc with ⟨hacc, hvar, hvn, hvu, hvw0, hvw, hsp_hi, hsp_lo, hsp_nxt, hsp_last, hcl⟩
  let o := (litOccs φ v (α v))[m]'hm
  have ho_idx : idxOfDec o (litOccs φ v (α v)) = m := idxOfDec_getElem_of_nodup (nodup_litOccs φ v (α v)) hm
  have hsp0 : μ.val (dSp o.1 o.2 false) = dSp o.1 o.2 true :=
    hsp_hi o.1 o.2 (Or.inr (by simpa [Prod.mk.eta] using Nat.le_of_eq ho_idx.symm))
  have hsrc_single : μ.val (dSpIn φ o.1 o.2) = dSpIn φ o.1 o.2 := by
    cases m with
    | zero => rw [dSpIn_getElem_zero φ v (α v) hm]; exact hvw0 rfl
    | succ m' => rw [dSpIn_getElem_succ φ v (α v) hm]; exact hsp_last m' (Nat.lt_of_succ_lt hm) rfl
  have hadj : (deg3Graph φ).Adj (dSp o.1 o.2 false) (dSpIn φ o.1 o.2) := by
    change dSpIn φ o.1 o.2 ∈ deg3Pref φ (dSp o.1 o.2 false); simp [deg3Pref]
  have hbp : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ
      (dSp o.1 o.2 false) (dSpIn φ o.1 o.2) := by
    refine ⟨hadj, ?_, ?_, ?_⟩
    · rw [hsp0]; intro e
      have hnd := deg3Pref_nodup φ (dSp o.1 o.2 false)
      simp only [deg3Pref, List.nodup_cons] at hnd; exact hnd.1 (by simp [e])
    · rw [hsp0, (rank_sp0 φ o.1 o.2).1, (rank_sp0 φ o.1 o.2).2]
    · rw [hsrc_single]; exact rank_lt_self_of_adj hadj.symm
  have hsrc_ne_L : ∀ x : Deg3V φ, deg3Color x = false → x ≠ dSpIn φ o.1 o.2 := fun x hx e => by
    rw [e, deg3Color_dSpIn] at hx; exact Bool.false_ne_true hx.symm
  have ho_ne_R : ∀ x : Deg3V φ, deg3Color x = true → x ≠ dSp o.1 o.2 false := fun x hx e => by
    rw [e] at hx; exact Bool.false_ne_true hx
  refine ⟨blockingMove μ (SimpleGraph.ne_of_adj _ hadj) hbp.2.1, kReachable_step hacc hbp, ?_⟩
  refine ⟨blockingMove_isAcceptable hacc hadj hbp.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' b hne
    refine blockingMove_preserves_pair _ _ (hvar v' b hne)
      (by simp [dVar, dSp]) (hsrc_ne_L _ rfl) (ho_ne_R _ (by split_ifs <;> rfl)) ?_
    cases m with
    | zero => rw [dSpIn_getElem_zero φ v (α v) hm]; split_ifs <;> simp [dVar, hne]
    | succ m' => rw [dSpIn_getElem_succ φ v (α v) hm]; split_ifs <;> simp [dVar, dSp]
  · refine blockingMove_preserves_pair _ _ hvn (by simp [dVar, dSp]) (hsrc_ne_L _ rfl)
      (ho_ne_R _ rfl) ?_
    cases m with
    | zero => rw [dSpIn_getElem_zero φ v (α v) hm]; simp [dVar]
    | succ m' => rw [dSpIn_getElem_succ φ v (α v) hm]; simp [dVar, dSp]
  · exact blockingMove_preserves_pair _ _ hvu (by simp [dVar, dSp]) (hsrc_ne_L _ rfl)
      (by simp [dVar, dSp]) (hsrc_ne_L _ rfl)
  · intro h; omega
  · intro h0 _
    cases m with
    | zero => rw [← dSpIn_getElem_zero φ v (α v) h0]; exact blockingMove_apply_right μ _ _
    | succ m' =>
      refine blockingMove_preserves_pair _ _ (hvw h0 (Nat.succ_pos m')) (ho_ne_R _ rfl) ?_
        (fun e => litOccs_getElem_ne h0 hm (Nat.zero_ne_add_one m') (dSp_inj_occ e)) (hsrc_ne_L _ rfl)
      rw [dSpIn_getElem_succ φ v (α v) hm]; simp [dVar, dSp]
  · intro c j hcj
    have hne : (c, j) ≠ o := by
      intro e; rcases hcj with hnot | hge
      · exact hnot (e ▸ List.getElem_mem hm)
      · rw [e, ho_idx] at hge; omega
    have hne_sp1 : dSp c j true ≠ dSpIn φ o.1 o.2 := by
      cases m with
      | zero => rw [dSpIn_getElem_zero φ v (α v) hm]; simp [dSp, dVar]
      | succ m' =>
        rw [dSpIn_getElem_succ φ v (α v) hm]; intro e
        have heq := dSp_inj_occ e
        rcases hcj with hnot | hge
        · exact hnot (heq ▸ List.getElem_mem _)
        · rw [heq, idxOfDec_getElem_of_nodup (nodup_litOccs φ v (α v))] at hge; omega
    exact blockingMove_preserves_pair _ _
      (hsp_hi c j (hcj.imp id (fun h => by omega)))
      (fun e => hne (dSp_inj_occ e)) (hsrc_ne_L _ rfl) (ho_ne_R _ rfl) hne_sp1
  · intro i hi hlt
    by_cases him : i = m
    · subst him; exact blockingMove_apply_left μ _ _
    · have hne_in : dSpIn φ ((litOccs φ v (α v))[i]'hi).1 ((litOccs φ v (α v))[i]'hi).2 ≠ dSpIn φ o.1 o.2 := by
        cases m with
        | zero => omega
        | succ m' =>
          rw [dSpIn_getElem_succ φ v (α v) hm]
          cases i with
          | zero => rw [dSpIn_getElem_zero φ v (α v) hi]; simp [dVar, dSp]
          | succ i' =>
            rw [dSpIn_getElem_succ φ v (α v) hi]; intro e
            exact litOccs_getElem_ne (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hm) (by omega) (dSp_inj_occ e)
      exact blockingMove_preserves_pair _ _ (hsp_lo i hi (by omega))
        (fun e => litOccs_getElem_ne hi hm him (dSp_inj_occ e))
        (hsrc_ne_L _ rfl) (ho_ne_R _ (deg3Color_dSpIn φ _ _)) hne_in
  · intro i hi hlt
    by_cases him : i + 1 = m
    · subst him
      have heq_src : dSp ((litOccs φ v (α v))[i]'(Nat.lt_of_succ_lt hi)).1
          ((litOccs φ v (α v))[i]'(Nat.lt_of_succ_lt hi)).2 true = dSpIn φ o.1 o.2 :=
        (dSpIn_getElem_succ φ v (α v) hi).symm
      rw [heq_src]; exact blockingMove_apply_right μ _ _
    · have hne1 : dSp ((litOccs φ v (α v))[i]'(Nat.lt_of_succ_lt hi)).1
          ((litOccs φ v (α v))[i]'(Nat.lt_of_succ_lt hi)).2 true ≠ dSpIn φ o.1 o.2 := by
        cases m with
        | zero => omega
        | succ m' =>
          rw [dSpIn_getElem_succ φ v (α v) hm]; intro e
          exact litOccs_getElem_ne (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hm) (by omega) (dSp_inj_occ e)
      exact blockingMove_preserves_pair _ _ (hsp_nxt i hi (by omega)) (ho_ne_R _ rfl) hne1
        (fun e => litOccs_getElem_ne hi hm him (dSp_inj_occ e)) (hsrc_ne_L _ rfl)
  · intro i hi heq_m
    have him : i = m := by omega
    subst him
    exact blockingMove_abandoned_left μ _ _ (ho_ne_R _ rfl)
      (fun e => hbp.2.1 (by rw [hsp0, e])) hsp0
  · intro c j
    refine blockingMove_preserves_pair _ _ (hcl c j)
      (by simp [dCl, dSp]) (hsrc_ne_L _ rfl) (ho_ne_R _ (by split_ifs <;> rfl)) ?_
    cases m with
    | zero => rw [dSpIn_getElem_zero φ v (α v) hm]; split_ifs <;> simp [dCl, dVar]
    | succ m' => rw [dSpIn_getElem_succ φ v (α v) hm]; split_ifs <;> simp [dCl, dSp]

lemma cascade_down {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} :
    ∀ m ≤ (litOccs φ v (α v)).length, ∀ {μ : Matching (Deg3V φ)},
      CascState φ α wit done v 0 μ →
      ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
        CascState φ α wit done v m μ'
  | 0, _, μ, hc => ⟨μ, Relation.ReflTransGen.refl, hc⟩
  | m + 1, hm, μ, hc => by
    obtain ⟨μ₁, hr₁, hc₁⟩ := cascade_down m (Nat.le_of_succ_le hm) hc
    obtain ⟨μ₂, hr₂, hc₂⟩ := step_cascade (Nat.lt_of_succ_le hm) hc₁
    exact ⟨μ₂, hr₁.trans hr₂, hc₂⟩

/-- Unwind invariant after restoring the first `m` splitters of `ch := litOccs φ v (α v)`. -/
def UnwindState (φ : Formula) (α : Fin φ.numVars → Bool) (wit : Fin φ.clauses.length → Fin 3)
    (done : List (Fin φ.numVars)) (v : Fin φ.numVars) (m : ℕ) (μ : Matching (Deg3V φ)) : Prop :=
  let ch := litOccs φ v (α v)
  IsAcceptable (deg3Graph φ) μ ∧
  (∀ v' b, μ.val (dVar v' b false) = if v' ∈ v :: done then dVar v' b true else dVar v' (!b) true) ∧
  (∀ c j, ((c, j) ∉ ch ∨ idxOfDec (c, j) ch < m) → μ.val (dSp c j false) = dSp c j true) ∧
  (∀ (hm : m < ch.length), μ.val (dSp (ch[m]'hm).1 (ch[m]'hm).2 false) = dSp (ch[m]'hm).1 (ch[m]'hm).2 false) ∧
  (∀ i (hi : i + 1 < ch.length), m ≤ i →
    μ.val (dSp (ch[i]'(Nat.lt_of_succ_lt hi)).1 (ch[i]'(Nat.lt_of_succ_lt hi)).2 true) =
      dSp (ch[i + 1]'hi).1 (ch[i + 1]'hi).2 false) ∧
  (∀ i (hi : i < ch.length), m ≤ i → i + 1 = ch.length →
    μ.val (dSp (ch[i]'hi).1 (ch[i]'hi).2 true) = dSp (ch[i]'hi).1 (ch[i]'hi).2 true) ∧
  (∀ c j, μ.val (dCl c j false) =
    if (φ.clauses[c] (wit c)).1 ∈ done ∨
        ((φ.clauses[c] (wit c)).1 = v ∧ idxOfDec (c, wit c) ch < m)
    then dCl c (next3 j) true else dCl c j true)

/-- Step 3 of variable `v`: close `{u(v, α v), w(v, α v)}` to enter `UnwindState … v 0`. -/
lemma step_var_close {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {μ : Matching (Deg3V φ)}
    (hc : CascState φ α wit done v (litOccs φ v (α v)).length μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      UnwindState φ α wit done v 0 μ' := by
  rcases hc with ⟨hacc, hvar, hvn, hvu, hvw0, hvw, hsp_hi, _, hsp_nxt, hsp_last, hcl⟩
  have hadj : (deg3Graph φ).Adj (dVar v (α v) false) (dVar v (α v) true) := by
    change dVar v (α v) true ∈ deg3Pref φ (dVar v (α v) false); simp [deg3Pref]
  have hbp : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ
      (dVar v (α v) false) (dVar v (α v) true) := by
    refine ⟨hadj, ?_, ?_, ?_⟩
    · rw [hvu]; simp [dVar]
    · rw [hvu]; exact rank_lt_self_of_adj hadj
    · cases hlen : (litOccs φ v (α v)).length with
      | zero => rw [hvw0 hlen]; exact rank_lt_self_of_adj hadj.symm
      | succ k =>
        have h0 : 0 < (litOccs φ v (α v)).length := by omega
        have hfo := firstOcc_eq_getElem_zero φ v (α v) h0
        have hr3 := rank_varW_first φ (c := ((litOccs φ v (α v))[0]'h0).1)
          (j := ((litOccs φ v (α v))[0]'h0).2) (by simpa [Prod.mk.eta] using hfo)
        rw [hvw h0 h0, (rank_varW_u φ v (α v)).1, hr3]; omega
  refine ⟨blockingMove μ (SimpleGraph.ne_of_adj _ hadj) hbp.2.1, kReachable_step hacc hbp, ?_⟩
  refine ⟨blockingMove_isAcceptable hacc hadj hbp.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' b
    by_cases hv' : v' = v
    · subst hv'
      simp only [List.mem_cons, true_or, ↓reduceIte]
      by_cases hb : b = α v'
      · subst hb; exact blockingMove_apply_left μ _ _
      · have hbn : b = !(α v') := by cases b <;> cases hα : α v' <;> simp_all
        subst hbn
        exact blockingMove_preserves_pair _ _ hvn (by simp [dVar]) (by simp [dVar])
          (by simp [dVar]) (by simp [dVar])
    · simp only [List.mem_cons, hv', false_or]
      exact blockingMove_preserves_pair _ _ (hvar v' b hv')
        (by simp [dVar, hv']) (by simp [dVar, hv'])
        (by split_ifs <;> simp [dVar, hv']) (by split_ifs <;> simp [dVar, hv'])
  · intro c j hcj
    have hnot : (c, j) ∉ litOccs φ v (α v) := by rcases hcj with h | h; exact h; omega
    exact blockingMove_preserves_pair _ _ (hsp_hi c j (Or.inl hnot))
      (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar])
  · intro h0
    exact blockingMove_abandoned_right μ _ _ (by simp [dSp, dVar]) (by simp [dSp, dVar]) (hvw h0 h0)
  · intro i hi _
    exact blockingMove_preserves_pair _ _ (hsp_nxt i hi hi)
      (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar])
  · intro i hi _ hlast
    exact blockingMove_preserves_pair _ _ (hsp_last i hi hlast)
      (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar]) (by simp [dSp, dVar])
  · intro c j
    simp only [Nat.not_lt_zero, and_false, or_false]
    exact blockingMove_preserves_pair _ _ (hcl c j)
      (by simp [dCl, dVar]) (by simp [dCl, dVar])
      (by split_ifs <;> simp [dCl, dVar]) (by split_ifs <;> simp [dCl, dVar])

/-- Three-step unraveling of clause `c` starting from `a(c, j)` and `b(c, j)` both single
and the other two edges of clause `c` in start state. Leaves all vertices outside clause `c` unchanged. -/
lemma unravel_clause {φ : Formula} {c : Fin φ.clauses.length} {j : Fin 3}
    {μ : Matching (Deg3V φ)} (hacc : IsAcceptable (deg3Graph φ) μ)
    (ha_s : μ.val (dCl c j false) = dCl c j false)
    (hb_s : μ.val (dCl c j true) = dCl c j true)
    (h1 : μ.val (dCl c (next3 j) false) = dCl c (next3 j) true)
    (h2 : μ.val (dCl c (prev3 j) false) = dCl c (prev3 j) true) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      IsAcceptable (deg3Graph φ) μ' ∧
      (∀ k : Fin 3, μ'.val (dCl c k false) = dCl c (next3 k) true) ∧
      (∀ z : Deg3V φ, (∀ k isB, z ≠ dCl c k isB) → μ'.val z = μ.val z) := by
  have hnp : next3 (next3 j) = prev3 j := by fin_cases j <;> rfl
  have hpn : prev3 (prev3 j) = next3 j := by fin_cases j <;> rfl
  have hne_jn : j ≠ next3 j := (next3_ne j).symm
  have hne_jp : j ≠ prev3 j := (prev3_ne j).symm
  have hne_np : next3 j ≠ prev3 j := by fin_cases j <;> decide
  have hadj1 : (deg3Graph φ).Adj (dCl c j false) (dCl c (next3 j) true) := by
    change dCl c (next3 j) true ∈ deg3Pref φ (dCl c j false); simp [deg3Pref]
  have hb1_cur : μ.val (dCl c (next3 j) true) = dCl c (next3 j) false := by rw [← h1, μ.2]
  have hbp1 : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ
      (dCl c j false) (dCl c (next3 j) true) := by
    refine ⟨hadj1, by rw [ha_s]; simp [dCl], by rw [ha_s]; exact rank_lt_self_of_adj hadj1, ?_⟩
    rw [hb1_cur, (rank_clB φ c (next3 j)).2]
    have hr := (rank_clB φ c (next3 j)).1; rw [prev3_next3] at hr; rw [hr]
  let μ₁ := blockingMove μ (SimpleGraph.ne_of_adj _ hadj1) hbp1.2.1
  have hacc₁ : IsAcceptable (deg3Graph φ) μ₁ := blockingMove_isAcceptable hacc hadj1 hbp1.2.1
  have h1_aj : μ₁.val (dCl c j false) = dCl c (next3 j) true := blockingMove_apply_left μ _ _
  have h1_an : μ₁.val (dCl c (next3 j) false) = dCl c (next3 j) false :=
    blockingMove_abandoned_right μ _ _ (by simp [dCl, hne_jn.symm]) (by simp [dCl]) hb1_cur
  have h1_bj : μ₁.val (dCl c j true) = dCl c j true :=
    blockingMove_preserves_pair _ _ hb_s (by simp [dCl]) (by simp [dCl, hne_jn]) (by simp [dCl]) (by simp [dCl, hne_jn])
  have h1_ap : μ₁.val (dCl c (prev3 j) false) = dCl c (prev3 j) true :=
    blockingMove_preserves_pair _ _ h2 (by simp [dCl, hne_jp.symm]) (by simp [dCl]) (by simp [dCl]) (by simp [dCl, hne_np.symm])
  have hadj2 : (deg3Graph φ).Adj (dCl c (next3 j) false) (dCl c (prev3 j) true) := by
    change dCl c (prev3 j) true ∈ deg3Pref φ (dCl c (next3 j) false); simp [deg3Pref, hnp]
  have hb2_cur : μ₁.val (dCl c (prev3 j) true) = dCl c (prev3 j) false := by rw [← h1_ap, μ₁.2]
  have hbp2 : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ₁
      (dCl c (next3 j) false) (dCl c (prev3 j) true) := by
    refine ⟨hadj2, by rw [h1_an]; simp [dCl], by rw [h1_an]; exact rank_lt_self_of_adj hadj2, ?_⟩
    rw [hb2_cur, (rank_clB φ c (prev3 j)).2]
    have hr := (rank_clB φ c (prev3 j)).1; rw [hpn] at hr; rw [hr]
  let μ₂ := blockingMove μ₁ (SimpleGraph.ne_of_adj _ hadj2) hbp2.2.1
  have hacc₂ : IsAcceptable (deg3Graph φ) μ₂ := blockingMove_isAcceptable hacc₁ hadj2 hbp2.2.1
  have h2_aj : μ₂.val (dCl c j false) = dCl c (next3 j) true :=
    blockingMove_preserves_pair _ _ h1_aj (by simp [dCl, hne_jn]) (by simp [dCl]) (by simp [dCl]) (by simp [dCl, hne_np])
  have h2_an : μ₂.val (dCl c (next3 j) false) = dCl c (prev3 j) true := blockingMove_apply_left μ₁ _ _
  have h2_ap : μ₂.val (dCl c (prev3 j) false) = dCl c (prev3 j) false :=
    blockingMove_abandoned_right μ₁ _ _ (by simp [dCl, hne_np.symm]) (by simp [dCl]) hb2_cur
  have h2_bj : μ₂.val (dCl c j true) = dCl c j true :=
    blockingMove_preserves_pair _ _ h1_bj (by simp [dCl]) (by simp [dCl, hne_jp]) (by simp [dCl]) (by simp [dCl, hne_jp])
  have hadj3 : (deg3Graph φ).Adj (dCl c (prev3 j) false) (dCl c j true) := by
    change dCl c j true ∈ deg3Pref φ (dCl c (prev3 j) false); simp [deg3Pref, next3_prev3]
  have hbp3 : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ₂
      (dCl c (prev3 j) false) (dCl c j true) :=
    ⟨hadj3, by rw [h2_ap]; simp [dCl], by rw [h2_ap]; exact rank_lt_self_of_adj hadj3,
      by rw [h2_bj]; exact rank_lt_self_of_adj hadj3.symm⟩
  let μ₃ := blockingMove μ₂ (SimpleGraph.ne_of_adj _ hadj3) hbp3.2.1
  refine ⟨μ₃, ((kReachable_step hacc hbp1).trans (kReachable_step hacc₁ hbp2)).trans (kReachable_step hacc₂ hbp3),
    blockingMove_isAcceptable hacc₂ hadj3 hbp3.2.1, ?_, ?_⟩
  · intro k
    have hk : k = j ∨ k = next3 j ∨ k = prev3 j := by fin_cases j <;> fin_cases k <;> decide
    rcases hk with rfl | rfl | rfl
    · exact blockingMove_preserves_pair _ _ h2_aj (by simp [dCl, hne_jp]) (by simp [dCl]) (by simp [dCl]) (by simp [dCl, hne_jn.symm])
    · rw [hnp]; exact blockingMove_preserves_pair _ _ h2_an (by simp [dCl, hne_np]) (by simp [dCl]) (by simp [dCl]) (by simp [dCl, hne_jp.symm])
    · rw [next3_prev3]; exact blockingMove_apply_left μ₂ _ _
  · intro z hz
    have hstep1 : μ₁.val z = μ.val z := blockingMove_apply_other μ _ _ (hz _ _) (hz _ _)
      (by rw [ha_s]; exact hz _ _) (by rw [hb1_cur]; exact hz _ _)
    have hstep2 : μ₂.val z = μ₁.val z := blockingMove_apply_other μ₁ _ _ (hz _ _) (hz _ _)
      (by rw [h1_an]; exact hz _ _) (by rw [hb2_cur]; exact hz _ _)
    have hstep3 : μ₃.val z = μ₂.val z := blockingMove_apply_other μ₂ _ _ (hz _ _) (hz _ _)
      (by rw [h2_ap]; exact hz _ _) (by rw [h2_bj]; exact hz _ _)
    rw [hstep3, hstep2, hstep1]

lemma eq_getElem_of_idxOfDec_eq {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {x : α} {m : ℕ} (hm : m < L.length), idxOfDec x L = m → x = L[m]'hm
  | [], _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | a :: L, x, 0, _, h => by
    simp only [idxOfDec] at h; split_ifs at h with hxa; exact hxa.symm
  | a :: L, x, m + 1, hm, h => by
    simp only [idxOfDec] at h; split_ifs at h with hxa
    exact eq_getElem_of_idxOfDec_eq (Nat.lt_of_succ_lt_succ hm) (by omega)

/-- Unwind step (non-witness): restore `{sp0, sp1}` at index `m` when `(ch[m])` is not a witness. -/
lemma step_unwind_skip {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {m : ℕ} {μ : Matching (Deg3V φ)}
    (hm : m < (litOccs φ v (α v)).length)
    (hskip : ((litOccs φ v (α v))[m]'hm).2 ≠ wit ((litOccs φ v (α v))[m]'hm).1)
    (hu : UnwindState φ α wit done v m μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      UnwindState φ α wit done v (m + 1) μ' := by
  obtain ⟨hacc, hvar, hsp_lo, hsp_m, hsp_nxt, hsp_last, hcl⟩ := hu
  set ch := litOccs φ v (α v)
  set c := (ch[m]'hm).1; set j := (ch[m]'hm).2
  have hadj : (deg3Graph φ).Adj (dSp c j false) (dSp c j true) := by
    change dSp c j true ∈ deg3Pref φ (dSp c j false); simp [deg3Pref]
  have hbp : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ (dSp c j false) (dSp c j true) := by
    refine ⟨hadj, by rw [hsp_m hm]; simp [dSp], by rw [hsp_m hm]; exact rank_lt_self_of_adj hadj, ?_⟩
    by_cases hlt : m + 1 < ch.length
    · have hcur := hsp_nxt m hlt (le_refl m)
      have hnc := nextInChain_getElem_of_lt φ v (α v) hlt
      have hr3 := rank_sp1_next φ (c := c) (j := j) (c' := (ch[m + 1]'hlt).1) (j' := (ch[m + 1]'hlt).2)
        (by simpa [Prod.mk.eta, c, j] using hnc)
      rw [hcur, rank_sp1_sp0 φ c j, hr3]; omega
    · have heq : m + 1 = ch.length := by omega
      rw [hsp_last m hm (le_refl m) heq]; exact rank_lt_self_of_adj hadj.symm
  refine ⟨blockingMove μ (SimpleGraph.ne_of_adj _ hadj) hbp.2.1, kReachable_step hacc hbp, ?_⟩
  refine ⟨blockingMove_isAcceptable hacc hadj hbp.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' b
    exact blockingMove_preserves_pair _ _ (hvar v' b)
      (by simp [dVar, dSp]) (by simp [dVar, dSp]) (by split_ifs <;> simp [dVar, dSp]) (by split_ifs <;> simp [dVar, dSp])
  · intro c' j' hcj'
    by_cases heq : (c', j') = (c, j)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact blockingMove_apply_left μ _ _
    · have hlt_m : (c', j') ∉ ch ∨ idxOfDec (c', j') ch < m := by
        rcases hcj' with h | h
        · exact Or.inl h
        · by_cases hEq : idxOfDec (c', j') ch = m
          · exact absurd (eq_getElem_of_idxOfDec_eq hm hEq) heq
          · exact Or.inr (by change idxOfDec (c', j') ch < m + 1 at h; omega)
      have hneL : dSp c' j' false ≠ dSp c j false := fun e => heq (dSp_inj_occ e)
      have hneR : dSp c' j' true ≠ dSp c j true := fun e => heq (dSp_inj_occ e)
      exact blockingMove_preserves_pair _ _ (hsp_lo c' j' hlt_m)
        hneL (by simp [dSp]) (by simp [dSp]) hneR
  · intro hm1
    have hne : (ch[m + 1]'hm1) ≠ (ch[m]'hm) := litOccs_getElem_ne hm1 hm (by omega)
    exact blockingMove_abandoned_right μ _ _ (fun e => hne (dSp_inj_occ e)) (by simp [dSp]) (hsp_nxt m hm1 (le_refl m))
  · intro i hi hle
    have hne1 : (ch[i]'(Nat.lt_of_succ_lt hi)) ≠ (ch[m]'hm) := litOccs_getElem_ne _ hm (by omega)
    have hne2 : (ch[i + 1]'hi) ≠ (ch[m]'hm) := litOccs_getElem_ne hi hm (by omega)
    exact blockingMove_preserves_pair _ _ (hsp_nxt i hi (by omega))
      (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e)) (fun e => hne2 (dSp_inj_occ e)) (by simp [dSp])
  · intro i hi hle hlast
    have hne1 : (ch[i]'hi) ≠ (ch[m]'hm) := litOccs_getElem_ne hi hm (by omega)
    exact blockingMove_preserves_pair _ _ (hsp_last i hi (by omega) hlast)
      (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e)) (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e))
  · intro c' j'
    have hiff : (idxOfDec (c', wit c') ch < m + 1) ↔ (idxOfDec (c', wit c') ch < m) := by
      constructor
      · intro h
        by_cases hEq : idxOfDec (c', wit c') ch = m
        · have heq := eq_getElem_of_idxOfDec_eq hm hEq
          have hc' : c' = c := congrArg Prod.fst heq
          have hj' : wit c' = j := congrArg Prod.snd heq
          subst hc'; exact absurd hj'.symm hskip
        · omega
      · intro h; omega
    have hcur := hcl c' j'
    have hcond : ((φ.clauses[c'] (wit c')).1 ∈ done ∨ ((φ.clauses[c'] (wit c')).1 = v ∧ idxOfDec (c', wit c') ch < m + 1)) ↔
        ((φ.clauses[c'] (wit c')).1 ∈ done ∨ ((φ.clauses[c'] (wit c')).1 = v ∧ idxOfDec (c', wit c') ch < m)) := by
      simp only [hiff]
    rw [if_congr hcond rfl rfl]
    exact blockingMove_preserves_pair _ _ hcur
      (by simp [dCl, dSp]) (by simp [dCl, dSp]) (by split_ifs <;> simp [dCl, dSp]) (by split_ifs <;> simp [dCl, dSp])

/-- Unwind step (witness): restore `{sp0, sp1}` and unravel clause `c` when `ch[m]` is `wit c`. -/
lemma step_unwind_wit {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {m : ℕ} {μ : Matching (Deg3V φ)}
    (hv_nd : v ∉ done) (hm : m < (litOccs φ v (α v)).length)
    (hwit : ((litOccs φ v (α v))[m]'hm).2 = wit ((litOccs φ v (α v))[m]'hm).1)
    (hu : UnwindState φ α wit done v m μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      UnwindState φ α wit done v (m + 1) μ' := by
  obtain ⟨hacc, hvar, hsp_lo, hsp_m, hsp_nxt, hsp_last, hcl⟩ := hu
  set ch := litOccs φ v (α v)
  set c := (ch[m]'hm).1; set j := (ch[m]'hm).2
  have hmem_cj : (c, j) ∈ ch := List.getElem_mem hm
  have hlit_cj : φ.clauses[c] j = (v, α v) := (mem_litOccs φ v (α v) (c, j)).1 hmem_cj
  have hidx_cj : idxOfDec (c, j) ch = m := by
    simpa [c, j] using idxOfDec_getElem_of_nodup (nodup_litOccs φ v (α v)) hm
  have hcl_c : ∀ k, μ.val (dCl c k false) = dCl c k true := by
    intro k; have h := hcl c k
    have hnot : ¬ ((φ.clauses[c] (wit c)).1 ∈ done ∨
        ((φ.clauses[c] (wit c)).1 = v ∧ idxOfDec (c, wit c) ch < m)) := by
      rw [← hwit, hlit_cj]; push_neg; exact ⟨hv_nd, fun _ => by omega⟩
    rw [if_neg hnot] at h; exact h
  have hsp1_ne_sp0 : μ.val (dSp c j true) ≠ dSp c j false := by
    by_cases hlt : m + 1 < ch.length
    · rw [hsp_nxt m hlt (le_refl m)]
      exact fun e => litOccs_getElem_ne hlt hm (by omega) (dSp_inj_occ e)
    · rw [hsp_last m hm (le_refl m) (by omega)]; simp [dSp]
  have hadj1 : (deg3Graph φ).Adj (dCl c j false) (dSp c j true) := by
    change dSp c j true ∈ deg3Pref φ (dCl c j false); simp [deg3Pref]
  have hbp1 : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ (dCl c j false) (dSp c j true) := by
    refine ⟨hadj1, by rw [hcl_c j]; simp [dCl, dSp],
      by rw [hcl_c j, (rank_clA φ c j).1, (rank_clA φ c j).2.1], ?_⟩
    by_cases hlt : m + 1 < ch.length
    · have hnc := nextInChain_getElem_of_lt φ v (α v) hlt
      have hr3 := rank_sp1_next φ (c := c) (j := j) (c' := (ch[m + 1]'hlt).1) (j' := (ch[m + 1]'hlt).2)
        (by simpa [Prod.mk.eta, c, j] using hnc)
      rw [hsp_nxt m hlt (le_refl m), rank_sp1_a φ c j, hr3]
    · rw [hsp_last m hm (le_refl m) (by omega)]; exact rank_lt_self_of_adj hadj1.symm
  let μ₁ := blockingMove μ (SimpleGraph.ne_of_adj _ hadj1) hbp1.2.1
  have hacc₁ : IsAcceptable (deg3Graph φ) μ₁ := blockingMove_isAcceptable hacc hadj1 hbp1.2.1
  have h1_sp1 : μ₁.val (dSp c j true) = dCl c j false := blockingMove_apply_right μ _ _
  have h1_bj : μ₁.val (dCl c j true) = dCl c j true :=
    blockingMove_abandoned_left μ _ _ (by simp [dCl]) (by simp [dCl, dSp]) (hcl_c j)
  have h1_sp0 : μ₁.val (dSp c j false) = dSp c j false := by
    have h0 : μ.val (dSp c j false) = dSp c j false := hsp_m hm
    exact (blockingMove_apply_other μ (SimpleGraph.ne_of_adj _ hadj1) hbp1.2.1
      (by simp [dSp, dCl]) (by simp [dSp])
      (by rw [hcl_c j]; simp [dSp, dCl]) hsp1_ne_sp0.symm).trans h0
  -- Move 2: fire {sp0(c, j), sp1(c, j)}
  have hadj2 : (deg3Graph φ).Adj (dSp c j false) (dSp c j true) := by
    change dSp c j true ∈ deg3Pref φ (dSp c j false); simp [deg3Pref]
  have hbp2 : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ₁ (dSp c j false) (dSp c j true) :=
    ⟨hadj2, by rw [h1_sp0]; simp [dSp], by rw [h1_sp0]; exact rank_lt_self_of_adj hadj2,
      by rw [h1_sp1, rank_sp1_sp0 φ c j, rank_sp1_a φ c j]⟩
  let μ₂ := blockingMove μ₁ (SimpleGraph.ne_of_adj _ hadj2) hbp2.2.1
  have hacc₂ : IsAcceptable (deg3Graph φ) μ₂ := blockingMove_isAcceptable hacc₁ hadj2 hbp2.2.1
  have h2_sp0 : μ₂.val (dSp c j false) = dSp c j true := blockingMove_apply_left μ₁ _ _
  have h2_aj : μ₂.val (dCl c j false) = dCl c j false :=
    blockingMove_abandoned_right μ₁ _ _ (by simp [dCl, dSp]) (by simp [dCl, dSp]) h1_sp1
  have h2_bj : μ₂.val (dCl c j true) = dCl c j true :=
    blockingMove_preserves_pair _ _ h1_bj (by simp [dCl, dSp]) (by simp [dCl, dSp]) (by simp [dCl, dSp]) (by simp [dCl, dSp])
  have h2_cl_other : ∀ c' k, (c' ≠ c ∨ k ≠ j) → μ₂.val (dCl c' k false) = μ.val (dCl c' k false) := by
    intro c' k hne
    have hneA : dCl c' k false ≠ dCl c j false := by
      intro e; simp only [dCl, Sum.inr.injEq, Prod.mk.injEq] at e
      rcases hne with h | h
      · exact h e.1.1
      · exact h e.1.2
    have h1_eq : μ₁.val (dCl c' k false) = μ.val (dCl c' k false) :=
      blockingMove_apply_other μ _ _ hneA (by simp [dCl, dSp]) (by rw [hcl_c j]; simp [dCl])
        (by by_cases hlt : m + 1 < ch.length
            · rw [hsp_nxt m hlt (le_refl m)]; simp [dCl, dSp]
            · rw [hsp_last m hm (le_refl m) (by omega)]; simp [dCl, dSp])
    rw [← h1_eq]
    exact blockingMove_apply_other μ₁ _ _ (by simp [dCl, dSp]) (by simp [dCl, dSp])
      (by rw [h1_sp0]; simp [dCl, dSp]) (by rw [h1_sp1]; exact hneA)
  -- Moves 3–5: unravel clause c
  obtain ⟨μ₃, hr₃, hacc₃, h3_cl_c, h3_out⟩ := unravel_clause hacc₂ h2_aj h2_bj
    (by rw [h2_cl_other c (next3 j) (Or.inr (next3_ne j)), hcl_c])
    (by rw [h2_cl_other c (prev3 j) (Or.inr (prev3_ne j)), hcl_c])
  refine ⟨μ₃, ((kReachable_step hacc hbp1).trans (kReachable_step hacc₁ hbp2)).trans hr₃, ?_⟩
  have h2_pres : ∀ {x y : Deg3V φ}, μ.val x = y →
      x ≠ dCl c j false → x ≠ dSp c j false → x ≠ dSp c j true →
      y ≠ dCl c j false → y ≠ dSp c j false → y ≠ dSp c j true →
      μ₂.val x = y := by
    intro x y hxy hx1 hx2 hx3 hy1 hy2 hy3
    have h1 : μ₁.val x = y := blockingMove_preserves_pair (SimpleGraph.ne_of_adj _ hadj1) hbp1.2.1 hxy hx1 hx3 hy1 hy3
    exact blockingMove_preserves_pair (SimpleGraph.ne_of_adj _ hadj2) hbp2.2.1 h1 hx2 hx3 hy2 hy3
  refine ⟨hacc₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' b
    rw [h3_out _ (by simp [dVar, dCl])]
    exact h2_pres (hvar v' b) (by simp [dVar, dCl]) (by simp [dVar, dSp]) (by simp [dVar, dSp])
      (by split_ifs <;> simp [dVar, dCl]) (by split_ifs <;> simp [dVar, dSp]) (by split_ifs <;> simp [dVar, dSp])
  · intro c' j' hcj'
    rw [h3_out _ (by simp [dSp, dCl])]
    by_cases heq : (c', j') = (c, j)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h2_sp0
    · have hlt_m : (c', j') ∉ ch ∨ idxOfDec (c', j') ch < m := by
        rcases hcj' with h | h
        · exact Or.inl h
        · by_cases hEq : idxOfDec (c', j') ch = m
          · exact absurd (eq_getElem_of_idxOfDec_eq hm hEq) heq
          · exact Or.inr (by change idxOfDec (c', j') ch < m + 1 at h; omega)
      have hneL : dSp c' j' false ≠ dSp c j false := fun e => heq (dSp_inj_occ e)
      have hneR : dSp c' j' true ≠ dSp c j true := fun e => heq (dSp_inj_occ e)
      exact h2_pres (hsp_lo c' j' hlt_m) (by simp [dSp, dCl]) hneL (by simp [dSp])
        (by simp [dSp, dCl]) (by simp [dSp]) hneR
  · intro hm1
    rw [h3_out _ (by simp [dSp, dCl])]
    have hne : (ch[m + 1]'hm1) ≠ (ch[m]'hm) := litOccs_getElem_ne hm1 hm (by omega)
    have h1_s := blockingMove_abandoned_right μ (SimpleGraph.ne_of_adj _ hadj1) hbp1.2.1
      (by simp [dSp, dCl]) (by simp [dSp]) (hsp_nxt m hm1 (le_refl m))
    exact blockingMove_preserves_pair _ _ h1_s (fun e => hne (dSp_inj_occ e)) (by simp [dSp])
      (fun e => hne (dSp_inj_occ e)) (by simp [dSp])
  · intro i hi hle
    rw [h3_out _ (by simp [dSp, dCl])]
    have hne1 : (ch[i]'(Nat.lt_of_succ_lt hi)) ≠ (ch[m]'hm) := litOccs_getElem_ne _ hm (by omega)
    have hne2 : (ch[i + 1]'hi) ≠ (ch[m]'hm) := litOccs_getElem_ne hi hm (by omega)
    exact h2_pres (hsp_nxt i hi (by omega)) (by simp [dSp, dCl]) (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e))
      (by simp [dSp, dCl]) (fun e => hne2 (dSp_inj_occ e)) (by simp [dSp])
  · intro i hi hle hlast
    rw [h3_out _ (by simp [dSp, dCl])]
    have hne1 : (ch[i]'hi) ≠ (ch[m]'hm) := litOccs_getElem_ne hi hm (by omega)
    exact h2_pres (hsp_last i hi (by omega) hlast) (by simp [dSp, dCl]) (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e))
      (by simp [dSp, dCl]) (by simp [dSp]) (fun e => hne1 (dSp_inj_occ e))
  · intro c' j'
    by_cases hc' : c' = c
    · subst hc'
      have hcond : (φ.clauses[c] (wit c)).1 ∈ done ∨
          ((φ.clauses[c] (wit c)).1 = v ∧ idxOfDec (c, wit c) (litOccs φ v (α v)) < m + 1) :=
        Or.inr ⟨by rw [← hwit, hlit_cj], by rw [← hwit]; exact Nat.lt_succ_of_le (le_of_eq hidx_cj)⟩
      rw [if_pos hcond]; exact h3_cl_c j'
    · rw [h3_out _ (by intro k isB e; exact hc' (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1).1)]
      rw [h2_cl_other c' j' (Or.inl hc')]
      have hiff : (idxOfDec (c', wit c') ch < m + 1) ↔ (idxOfDec (c', wit c') ch < m) := by
        constructor
        · intro h
          by_cases hEq : idxOfDec (c', wit c') ch = m
          · exact absurd (congrArg Prod.fst (eq_getElem_of_idxOfDec_eq hm hEq)) hc'
          · omega
        · intro h; omega
      have hcond : ((φ.clauses[c'] (wit c')).1 ∈ done ∨ ((φ.clauses[c'] (wit c')).1 = v ∧ idxOfDec (c', wit c') ch < m + 1)) ↔
          ((φ.clauses[c'] (wit c')).1 ∈ done ∨ ((φ.clauses[c'] (wit c')).1 = v ∧ idxOfDec (c', wit c') ch < m)) := by
        simp only [hiff]
      rw [if_congr hcond rfl rfl]; exact hcl c' j'

lemma idxOfDec_lt_length_of_mem {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {x : α}, x ∈ L → idxOfDec x L < L.length
  | [], _, h => nomatch h
  | a :: L, x, h => by
    simp only [idxOfDec, List.length_cons]
    split_ifs with hax
    · exact Nat.zero_lt_succ _
    · rcases List.mem_cons.1 h with rfl | hmem
      · exact absurd rfl hax
      · exact Nat.succ_lt_succ (idxOfDec_lt_length_of_mem hmem)

lemma step_unwind {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {m : ℕ} {μ : Matching (Deg3V φ)}
    (hv_nd : v ∉ done) (hm : m < (litOccs φ v (α v)).length)
    (hu : UnwindState φ α wit done v m μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      UnwindState φ α wit done v (m + 1) μ' := by
  by_cases hwit : ((litOccs φ v (α v))[m]'hm).2 = wit ((litOccs φ v (α v))[m]'hm).1
  · exact step_unwind_wit hv_nd hm hwit hu
  · exact step_unwind_skip hm hwit hu

lemma unwind_up {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} (hv_nd : v ∉ done) :
    ∀ m ≤ (litOccs φ v (α v)).length, ∀ {μ : Matching (Deg3V φ)},
      UnwindState φ α wit done v 0 μ →
      ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
        UnwindState φ α wit done v m μ'
  | 0, _, μ, hu => ⟨μ, Relation.ReflTransGen.refl, hu⟩
  | m + 1, hm, μ, hu => by
    obtain ⟨μ₁, hr₁, hu₁⟩ := unwind_up hv_nd m (Nat.le_of_succ_le hm) hu
    obtain ⟨μ₂, hr₂, hu₂⟩ := step_unwind hv_nd (Nat.lt_of_succ_le hm) hu₁
    exact ⟨μ₂, hr₁.trans hr₂, hu₂⟩

lemma unwind_to_done {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    (hwit_sat : ∀ c : Fin φ.clauses.length, (φ.clauses[c] (wit c)).2 = α (φ.clauses[c] (wit c)).1)
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {μ : Matching (Deg3V φ)}
    (hu : UnwindState φ α wit done v (litOccs φ v (α v)).length μ) :
    DoneState φ wit (v :: done) μ := by
  obtain ⟨hacc, hvar, hsp_lo, _, _, _, hcl⟩ := hu
  refine ⟨hacc, hvar, ?_, ?_⟩
  · intro c j
    by_cases hm : (c, j) ∈ litOccs φ v (α v)
    · exact hsp_lo c j (Or.inr (idxOfDec_lt_length_of_mem hm))
    · exact hsp_lo c j (Or.inl hm)
  · intro c j
    have hiff : ((φ.clauses[c] (wit c)).1 ∈ v :: done) ↔
        ((φ.clauses[c] (wit c)).1 ∈ done ∨
          ((φ.clauses[c] (wit c)).1 = v ∧ idxOfDec (c, wit c) (litOccs φ v (α v)) < (litOccs φ v (α v)).length)) := by
      simp only [List.mem_cons]
      constructor
      · rintro (heq | hmem)
        · refine Or.inr ⟨heq, idxOfDec_lt_length_of_mem ((mem_litOccs φ v (α v) (c, wit c)).2 ?_)⟩
          exact Prod.ext heq (by rw [hwit_sat c, heq])
        · exact Or.inl hmem
      · rintro (hmem | ⟨heq, _⟩)
        · exact Or.inr hmem
        · exact Or.inl heq
    rw [if_congr hiff rfl rfl]; exact hcl c j

lemma process_var {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    (hwit_sat : ∀ c : Fin φ.clauses.length, (φ.clauses[c] (wit c)).2 = α (φ.clauses[c] (wit c)).1)
    {done : List (Fin φ.numVars)} {v : Fin φ.numVars} {μ : Matching (Deg3V φ)}
    (hv_nd : v ∉ done) (hd : DoneState φ wit done μ) :
    ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
      DoneState φ wit (v :: done) μ' := by
  obtain ⟨μ₁, hr₁, hc₀⟩ := step_var_init (α := α) hv_nd hd
  obtain ⟨μ₂, hr₂, hcN⟩ := cascade_down _ (le_refl _) hc₀
  obtain ⟨μ₃, hr₃, hu₀⟩ := step_var_close hcN
  obtain ⟨μ₄, hr₄, huN⟩ := unwind_up hv_nd _ (le_refl _) hu₀
  exact ⟨μ₄, ((hr₁.trans hr₂).trans hr₃).trans hr₄, unwind_to_done hwit_sat huN⟩

lemma process_vars {φ : Formula} {α : Fin φ.numVars → Bool} {wit : Fin φ.clauses.length → Fin 3}
    (hwit_sat : ∀ c : Fin φ.clauses.length, (φ.clauses[c] (wit c)).2 = α (φ.clauses[c] (wit c)).1) :
    ∀ (vs done : List (Fin φ.numVars)), vs.Nodup → (∀ v ∈ vs, v ∉ done) →
      ∀ {μ : Matching (Deg3V φ)}, DoneState φ wit done μ →
      ∃ μ', KReachable (deg3Graph φ) (deg3Profile φ).rank 1 μ μ' ∧
        DoneState φ wit (vs.reverse ++ done) μ'
  | [], done, _, _, μ, hd => ⟨μ, Relation.ReflTransGen.refl, by simpa using hd⟩
  | v :: vs, done, hnd, hdisj, μ, hd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨μ₁, hr₁, hd₁⟩ := process_var hwit_sat (hdisj v (List.mem_cons_self ..)) hd
    obtain ⟨μ₂, hr₂, hd₂⟩ := process_vars hwit_sat vs (v :: done) hnd.2
      (fun u hu => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd.1 (e ▸ hu), hdisj u (List.mem_cons_of_mem _ hu)⟩) hd₁
    refine ⟨μ₂, hr₁.trans hr₂, ?_⟩
    simpa [List.reverse_cons, List.append_assoc] using hd₂

/-- Completeness: if `φ` is satisfiable, `deg3Target φ` is 1-reachable from `deg3Start φ`. -/
theorem deg3_complete (φ : Formula) (hsat : φ.Satisfiable) :
    KReachable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Start φ) (deg3Target φ) := by
  obtain ⟨α, hα⟩ := hsat
  have hwit_ex : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, (φ.clauses[c] j).2 = α (φ.clauses[c] j).1 := by
    intro c
    obtain ⟨j, hj⟩ := hα c
    exact ⟨j, hj.symm⟩
  let wit : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hwit_ex c)
  have hwit_sat : ∀ c : Fin φ.clauses.length, (φ.clauses[c] (wit c)).2 = α (φ.clauses[c] (wit c)).1 :=
    fun c => Classical.choose_spec (hwit_ex c)
  have hd0 : DoneState φ wit [] (deg3Start φ) :=
    ⟨deg3Start_isAcceptable φ, by intro v b; rfl, by intro c j; rfl, by intro c j; rfl⟩
  obtain ⟨μ', hr, hacc', hvar', hsp', hcl'⟩ :=
    process_vars hwit_sat (List.finRange φ.numVars) [] (List.nodup_finRange _) (by simp) hd0
  suffices hEq : μ' = deg3Target φ by rwa [← hEq]
  apply Subtype.ext; ext x
  have hmem : ∀ v : Fin φ.numVars, v ∈ (List.finRange φ.numVars).reverse ++ [] := by
    intro v; simp
  rcases x with ⟨v, b, isR⟩ | ⟨⟨c, j⟩, isR⟩ | ⟨⟨c, j⟩, isR⟩
  · cases isR
    · simpa [dVar, deg3Target, hmem v] using hvar' v b
    · have h := hvar' v b; simp only [hmem v, ↓reduceIte] at h
      have hi := congrArg μ'.val h; rw [μ'.2] at hi; exact hi.symm
  · cases isR
    · exact hsp' c j
    · have hi := congrArg μ'.val (hsp' c j); rw [μ'.2] at hi; exact hi.symm
  · cases isR
    · simpa [dCl, deg3Target, hmem] using hcl' c j
    · have h := hcl' c (prev3 j); simp only [hmem, ↓reduceIte, next3_prev3] at h
      have hi := congrArg μ'.val h; rw [μ'.2] at hi; exact hi.symm

end Roommates.Convergence.K1TargetDeg3
