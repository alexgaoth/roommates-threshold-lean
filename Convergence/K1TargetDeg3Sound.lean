import Convergence.K1TargetDeg3Core

/-!
# Soundness of the Bipartite Degree-at-Most-3 `k = 1` Target Reachability Reduction

Proves `deg3_sound`: if `deg3Target φ` is reachable from `deg3Start φ` via `1`-blocking pairs
in `(deg3Graph φ, deg3Profile φ)`, then `φ.Satisfiable`.
-/

namespace Roommates.Convergence.K1TargetDeg3

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ReachTargetIndep2k

/-- Extract a finite `IsKDynamics` trajectory from `KReachable`. -/
theorem exists_isKDynamics_of_kReachable {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ₀ μ : Matching α}
    (hacc : IsAcceptable G μ₀) (hr : KReachable G rank k μ₀ μ) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsKDynamics G rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ := by
  induction hr with
  | refl =>
    exact ⟨0, fun _ => μ₀, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩
  | @tail μ₁ μ₂ _ hstep ih =>
    rcases ih with ⟨h, σ, hdyn, h0, hlast⟩
    refine ⟨h + 1, fun i => if hi : i.1 ≤ h then σ ⟨i.1, Nat.lt_succ_of_le hi⟩ else μ₂,
      ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa [h0] using hdyn.1
    · intro t
      by_cases ht : t.1 < h
      · have h1 : t.1 ≤ h := Nat.le_of_lt ht
        have h2 : t.1 + 1 ≤ h := ht
        simpa [h1, h2] using hdyn.2 ⟨t.1, ht⟩
      · have hteq : t.1 = h := by omega
        have h1 : t.1 ≤ h := by omega
        have h2 : ¬ t.1 + 1 ≤ h := by omega
        have hfin : (⟨t.1, Nat.lt_succ_of_le h1⟩ : Fin (h + 1)) = Fin.last h := Fin.ext hteq
        simpa [h1, h2, hfin, hlast] using hstep
    · simp [h0]
    · simp [Fin.last]

/-- An edge `{a, b}` of `μ` survives a blocking move `{x, y}` if `{a, b}` is disjoint from `{x, y}`. -/
lemma blockingMove_preserves_pair {α : Type*} [DecidableEq α]
    {μ : Matching α} {x y a b : α} (hxy : x ≠ y) (hneq : μ.val x ≠ y)
    (hab : μ.val a = b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    (blockingMove μ hxy hneq).val a = b := by
  have h1 : a ≠ μ.val x := fun h => hbx (by rw [← hab, h, μ.2])
  have h2 : a ≠ μ.val y := fun h => hby (by rw [← hab, h, μ.2])
  rw [blockingMove_apply_other μ hxy hneq hax hay h1 h2, hab]

/-- No vertex currently matched at rank `1` can participate in a `1`-blocking pair. -/
lemma not_bp_of_rank_one {α : Type*} [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ : Matching α} {x y : α} (hr : p.rank x (μ.val x) = 1)
    (hb : IsKBlockingPair G p.rank 1 μ x y) : False := by
  have hpos : 1 ≤ p.rank x y := p.rank_pos x y hb.1
  have hlt := hb.2.2.1; rw [hr] at hlt; omega

/-- Symmetry of `IsKBlockingPair`. -/
lemma isKBlockingPair_symm {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ : Matching α} {x y : α}
    (hb : IsKBlockingPair G rank k μ x y) : IsKBlockingPair G rank k μ y x :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩

/-- A mutual rank-1 pair, once formed along a `1`-dynamics, remains matched forever after. -/
lemma mutual_rank_one_forever {α : Type*} [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {h : ℕ} {σ : Fin (h + 1) → Matching α} (hdyn : IsKDynamics G p.rank 1 σ)
    {x y : α} (hrx : p.rank x y = 1) (hry : p.rank y x = 1)
    {t₀ : Fin (h + 1)} (ht₀ : (σ t₀).val x = y) :
    ∀ t : Fin (h + 1), t₀.1 ≤ t.1 → (σ t).val x = y := by
  intro t hle
  obtain ⟨d, hd⟩ : ∃ d, t.1 = t₀.1 + d := ⟨t.1 - t₀.1, by omega⟩
  induction d generalizing t with
  | zero => exact (Fin.ext (by omega) : t = t₀) ▸ ht₀
  | succ d ih =>
    have hlt : t₀.1 + d < h := by omega
    let step : Fin h := ⟨t₀.1 + d, hlt⟩
    have hprev : (σ step.castSucc).val x = y := ih step.castSucc (by simp [step]) (by simp [step])
    have hprev' : (σ step.castSucc).val y = x := by rw [← hprev, (σ step.castSucc).2]
    rcases hdyn.2 step with ⟨_, u, v, hb, heq⟩
    have hux : x ≠ u := fun e => not_bp_of_rank_one p (by rw [hprev, hrx]) (e ▸ hb)
    have hvx : x ≠ v := fun e => not_bp_of_rank_one p (by rw [hprev, hrx]) (e ▸ isKBlockingPair_symm hb)
    have huy : y ≠ u := fun e => not_bp_of_rank_one p (by rw [hprev', hry]) (e ▸ hb)
    have hvy : y ≠ v := fun e => not_bp_of_rank_one p (by rw [hprev', hry]) (e ▸ isKBlockingPair_symm hb)
    have htsucc : step.succ = t := Fin.ext (by simp [step]; omega)
    rw [← htsucc, heq]
    exact blockingMove_preserves_pair _ _ hprev hux hvx huy hvy

lemma listRank_head {α : Type*} [DecidableEq α] {pref : α → List α}
    (hirr : ∀ x, x ∉ pref x) {x a : α} {l : List α} (h : pref x = a :: l) :
    listRank pref x a = 1 := by
  have hm : a ∈ pref x := by rw [h]; simp
  rw [listRank_of_mem pref hirr hm, h, List.idxOf_cons_self]

lemma listRank_second {α : Type*} [DecidableEq α] {pref : α → List α}
    (hirr : ∀ x, x ∉ pref x) {x a b : α} {l : List α} (h : pref x = a :: b :: l) (hab : a ≠ b) :
    listRank pref x b = 2 := by
  have hm : b ∈ pref x := by rw [h]; simp
  rw [listRank_of_mem pref hirr hm, h, List.idxOf_cons_ne _ hab, List.idxOf_cons_self]

lemma listRank_third {α : Type*} [DecidableEq α] {pref : α → List α}
    (hirr : ∀ x, x ∉ pref x) {x a b c : α} {l : List α} (h : pref x = a :: b :: c :: l)
    (hac : a ≠ c) (hbc : b ≠ c) : listRank pref x c = 3 := by
  have hm : c ∈ pref x := by rw [h]; simp
  rw [listRank_of_mem pref hirr hm, h, List.idxOf_cons_ne _ hac,
      List.idxOf_cons_ne _ hbc, List.idxOf_cons_self]

/-- If `x` is currently at rank 2 and `a` has rank 1 for `x`, any `1`-blocking partner `y` of `x` must be `a`. -/
lemma eq_of_bp_at_rank_two {α : Type*} [DecidableEq α] [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {μ : Matching α} {x y a : α} (hadj : G.Adj x a) (ha : p.rank x a = 1)
    (hcur : p.rank x (μ.val x) = 2) (hb : IsKBlockingPair G p.rank 1 μ x y) : y = a := by
  have hpos : 1 ≤ p.rank x y := p.rank_pos x y hb.1
  have hlt := hb.2.2.1; rw [hcur] at hlt
  exact p.rank_inj x y a hb.1 hadj (by omega)

lemma rank_varW_u (φ : Formula) (v : Fin φ.numVars) (pol : Bool) :
    (deg3Profile φ).rank (dVar v pol true) (dVar v pol false) = 1 ∧
    (deg3Profile φ).rank (dVar v pol true) (dVar v (!pol) false) = 2 := by
  have hne : (dVar v pol false : Deg3V φ) ≠ dVar v (!pol) false := by simp [dVar]
  rw [deg3Profile, listProfile_rank]
  cases h : firstOcc φ v pol with
  | none =>
    have hp : deg3Pref φ (dVar v pol true) = [dVar v pol false, dVar v (!pol) false] := by simp [deg3Pref, h]
    exact ⟨listRank_head (deg3Pref_irrefl φ) hp, listRank_second (deg3Pref_irrefl φ) hp hne⟩
  | some p =>
    rcases p with ⟨c, j⟩
    have hp : deg3Pref φ (dVar v pol true) = [dVar v pol false, dVar v (!pol) false, dSp c j false] := by
      simp [deg3Pref, h]
    exact ⟨listRank_head (deg3Pref_irrefl φ) hp, listRank_second (deg3Pref_irrefl φ) hp hne⟩

lemma rank_varU_w (φ : Formula) (v : Fin φ.numVars) (pol : Bool) :
    (deg3Profile φ).rank (dVar v pol false) (dVar v pol true) = 1 ∧
    (deg3Profile φ).rank (dVar v pol false) (dVar v (!pol) true) = 2 := by
  have hne : (dVar v pol true : Deg3V φ) ≠ dVar v (!pol) true := by simp [dVar]
  rw [deg3Profile, listProfile_rank]
  have hp : deg3Pref φ (dVar v pol false) = [dVar v pol true, dVar v (!pol) true] := rfl
  exact ⟨listRank_head (deg3Pref_irrefl φ) hp, listRank_second (deg3Pref_irrefl φ) hp hne⟩

/-- A literal `(v, pol)` is locked along `σ` if `w(v, pol)` only ever matches `u(v, !pol)` or `u(v, pol)`. -/
def VarLockedOn {φ : Formula} {h : ℕ} (σ : Fin (h + 1) → Matching (Deg3V φ))
    (v : Fin φ.numVars) (pol : Bool) : Prop :=
  ∀ t : Fin (h + 1), (σ t).val (dVar v pol true) = dVar v (!pol) false ∨
    (σ t).val (dVar v pol true) = dVar v pol false

/-- At step `t → t+1`, if variable `v` starts in start state and leaves it, then `{u(v,b), w(v,b)}` fires for some `b`. -/
lemma var_exit_match {φ : Formula} {μ : Matching (Deg3V φ)} {v : Fin φ.numVars}
    (hF : μ.val (dVar v false true) = dVar v true false)
    (hT : μ.val (dVar v true true) = dVar v false false)
    {x y : Deg3V φ} (hb : IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ x y)
    (hchg : (blockingMove μ (SimpleGraph.ne_of_adj _ hb.1) hb.2.1).val (dVar v false true) ≠ dVar v true false ∨
            (blockingMove μ (SimpleGraph.ne_of_adj _ hb.1) hb.2.1).val (dVar v true true) ≠ dVar v false false) :
    ∃ b : Bool, (blockingMove μ (SimpleGraph.ne_of_adj _ hb.1) hb.2.1).val (dVar v b true) = dVar v b false := by
  have hU : ∀ b : Bool, μ.val (dVar v b false) = dVar v (!b) true := by
    intro b; cases b
    · simpa using congrArg μ.val hT |>.symm.trans (μ.2 _)
    · simpa using congrArg μ.val hF |>.symm.trans (μ.2 _)
  have hW : ∀ b : Bool, μ.val (dVar v b true) = dVar v (!b) false := by
    intro b; cases b <;> assumption
  have hW_bp : ∀ (b : Bool) (u z : Deg3V φ),
      IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ u z →
      u = dVar v b true → z = dVar v b false := by
    intro b u z hbu hu; subst hu
    have hadj : (deg3Graph φ).Adj (dVar v b true) (dVar v b false) := by
      change dVar v b false ∈ deg3Pref φ (dVar v b true)
      simp only [deg3Pref]; cases firstOcc φ v b <;> simp
    exact eq_of_bp_at_rank_two (deg3Profile φ) hadj (rank_varW_u φ v b).1
      (by rw [hW b, (rank_varW_u φ v b).2]) hbu
  have hU_bp : ∀ (b : Bool) (u z : Deg3V φ),
      IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 μ u z →
      u = dVar v b false → z = dVar v b true := by
    intro b u z hbu hu; subst hu
    have hadj : (deg3Graph φ).Adj (dVar v b false) (dVar v b true) := by
      change dVar v b true ∈ deg3Pref φ (dVar v b false); simp [deg3Pref]
    exact eq_of_bp_at_rank_two (deg3Profile φ) hadj (rank_varU_w φ v b).1
      (by rw [hU b, (rank_varU_w φ v b).2]) hbu
  have htouch : ∃ b : Bool, x = dVar v b true ∨ y = dVar v b true ∨ x = dVar v b false ∨ y = dVar v b false := by
    by_contra hnone; push_neg at hnone
    rcases hchg with hne | hne
    · exact hne (blockingMove_preserves_pair _ _ hF (hnone false).1.symm (hnone false).2.1.symm
        (hnone true).2.2.1.symm (hnone true).2.2.2.symm)
    · exact hne (blockingMove_preserves_pair _ _ hT (hnone true).1.symm (hnone true).2.1.symm
        (hnone false).2.2.1.symm (hnone false).2.2.2.symm)
  rcases htouch with ⟨b, hxW | hyW | hxU | hyU⟩
  · refine ⟨b, ?_⟩
    have hy := hW_bp b x y hb hxW; subst hxW; subst hy; simp
  · refine ⟨b, ?_⟩
    have hx := hW_bp b y x (isKBlockingPair_symm hb) hyW; subst hyW; subst hx; simp
  · refine ⟨b, ?_⟩
    have hy := hU_bp b x y hb hxU; subst hxU; subst hy; simp
  · refine ⟨b, ?_⟩
    have hx := hU_bp b y x (isKBlockingPair_symm hb) hyU; subst hyU; subst hx; simp

/-- Every variable `v` has one polarity `(!pol)` whose `w`-vertex is locked for the entire dynamics. -/
lemma exists_varLockedOn {φ : Formula} {h : ℕ} {σ : Fin (h + 1) → Matching (Deg3V φ)}
    (hdyn : IsKDynamics (deg3Graph φ) (deg3Profile φ).rank 1 σ)
    (h0 : σ 0 = deg3Start φ) (hlast : σ (Fin.last h) = deg3Target φ)
    (v : Fin φ.numVars) : ∃ pol : Bool, VarLockedOn σ v (!pol) := by
  classical
  let P : ℕ → Prop := fun n => ∃ hn : n ≤ h,
    (σ ⟨n, Nat.lt_succ_of_le hn⟩).val (dVar v false true) ≠ dVar v true false ∨
    (σ ⟨n, Nat.lt_succ_of_le hn⟩).val (dVar v true true) ≠ dVar v false false
  have hex : ∃ n, P n := by
    refine ⟨h, le_rfl, Or.inl ?_⟩
    have hl : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) = Fin.last h := rfl
    rw [hl, hlast]; simp [deg3TargetFun, dVar]
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hchg₀⟩ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra hz
    have h0eq : n₀ = 0 := by omega
    have h0fin : (⟨n₀, Nat.lt_succ_of_le hn₀⟩ : Fin (h + 1)) = 0 := Fin.ext h0eq
    rw [h0fin, h0] at hchg₀
    simp [deg3StartFun] at hchg₀
  let step : Fin h := ⟨n₀ - 1, by omega⟩
  have hbef : ∀ t : Fin (h + 1), t.1 < n₀ →
      (σ t).val (dVar v false true) = dVar v true false ∧
      (σ t).val (dVar v true true) = dVar v false false := by
    intro t ht
    have hnot : ¬ P t.1 := Nat.find_min hex ht
    have hle : t.1 ≤ h := by omega
    by_contra hbad
    apply hnot; refine ⟨hle, ?_⟩
    have htf : (⟨t.1, Nat.lt_succ_of_le hle⟩ : Fin (h + 1)) = t := Fin.ext rfl
    rw [htf]; tauto
  have hstart : (σ step.castSucc).val (dVar v false true) = dVar v true false ∧
      (σ step.castSucc).val (dVar v true true) = dVar v false false :=
    hbef step.castSucc (by simp [step]; omega)
  rcases hdyn.2 step with ⟨_, x, y, hb, heq⟩
  have hsucc : step.succ = ⟨n₀, Nat.lt_succ_of_le hn₀⟩ := Fin.ext (by simp [step]; omega)
  rw [← hsucc, heq] at hchg₀
  obtain ⟨b, hb_eq⟩ := var_exit_match hstart.1 hstart.2 hb hchg₀
  have hlock : VarLockedOn σ v b := by
    intro t
    by_cases ht : t.1 < n₀
    · left; cases b
      · exact (hbef t ht).1
      · exact (hbef t ht).2
    · right
      have hge : step.succ.1 ≤ t.1 := by simp [step]; omega
      exact mutual_rank_one_forever (deg3Profile φ) hdyn
        (rank_varW_u φ v b).1 (rank_varU_w φ v b).1 (by rw [heq]; exact hb_eq) t hge
  exact ⟨!b, by simpa using hlock⟩

lemma prevInList_mem_both {α : Type*} [DecidableEq α] {x a : α} :
    ∀ {l : List α}, prevInList x l = some a → a ∈ l ∧ x ∈ l
  | [], h => by simp [prevInList] at h
  | [_], h => by simp [prevInList] at h
  | u :: v :: t, h => by
    simp only [prevInList] at h
    split_ifs at h with hxv
    · subst hxv; cases Option.some.inj h; simp
    · have ih := prevInList_mem_both h
      exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

lemma prevInList_idxOfDec_lt {α : Type*} [DecidableEq α] {x a : α} :
    ∀ {l : List α}, l.Nodup → prevInList x l = some a → idxOfDec a l < idxOfDec x l
  | [], _, h => by simp [prevInList] at h
  | [_], _, h => by simp [prevInList] at h
  | u :: v :: t, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [prevInList] at h
    split_ifs at h with hxv
    · subst hxv
      cases Option.some.inj h
      have hav : a ≠ v := fun e => hnd.1 (e ▸ List.mem_cons_self)
      simp [idxOfDec, hav]
    · have ih := prevInList_idxOfDec_lt hnd.2 h
      have hmem := prevInList_mem_both h
      have hau : u ≠ a := fun e => hnd.1 (e ▸ hmem.1)
      have hxu : u ≠ x := fun e => hnd.1 (e ▸ hmem.2)
      change (if u = a then 0 else idxOfDec a (v :: t) + 1) < (if u = x then 0 else idxOfDec x (v :: t) + 1)
      simp [hau, hxu]; omega

lemma rank_sp1_sp0 (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    (deg3Profile φ).rank (dSp c j true) (dSp c j false) = 1 := by
  rw [deg3Profile, listProfile_rank]
  cases h : nextInChain φ (c, j) with
  | none =>
    have hp : deg3Pref φ (dSp c j true) = [dSp c j false, dCl c j false] := by simp [deg3Pref, h]
    exact listRank_head (deg3Pref_irrefl φ) hp
  | some p =>
    rcases p with ⟨c', j'⟩
    have hp : deg3Pref φ (dSp c j true) = [dSp c j false, dCl c j false, dSp c' j' false] := by
      simp [deg3Pref, h]
    exact listRank_head (deg3Pref_irrefl φ) hp

lemma rank_sp0 (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    (deg3Profile φ).rank (dSp c j false) (dSpIn φ c j) = 1 ∧
    (deg3Profile φ).rank (dSp c j false) (dSp c j true) = 2 := by
  have hp : deg3Pref φ (dSp c j false) = [dSpIn φ c j, dSp c j true] := rfl
  have hne : dSpIn φ c j ≠ dSp c j true := by
    have hnd := deg3Pref_nodup φ (dSp c j false); rw [hp, List.nodup_cons] at hnd
    intro h; exact hnd.1 (by simp [h])
  rw [deg3Profile, listProfile_rank]
  exact ⟨listRank_head (deg3Pref_irrefl φ) hp, listRank_second (deg3Pref_irrefl φ) hp hne⟩

/-- If `w(v, pol)` is locked along `σ`, every splitter in `litOccs φ v pol` stays matched `sp0 ↔ sp1`. -/
lemma sp_frozen_of_varLocked {φ : Formula} {h : ℕ} {σ : Fin (h + 1) → Matching (Deg3V φ)}
    (hdyn : IsKDynamics (deg3Graph φ) (deg3Profile φ).rank 1 σ)
    (h0 : σ 0 = deg3Start φ) {v : Fin φ.numVars} {pol : Bool}
    (hlock : VarLockedOn σ v pol) :
    ∀ o ∈ litOccs φ v pol, ∀ t : Fin (h + 1), (σ t).val (dSp o.1 o.2 false) = dSp o.1 o.2 true := by
  have hgen : ∀ n : ℕ, ∀ o ∈ litOccs φ v pol, idxOfDec o (litOccs φ v pol) = n →
      ∀ t : Fin (h + 1), (σ t).val (dSp o.1 o.2 false) = dSp o.1 o.2 true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro o ho hidx t
      rcases t with ⟨k, hk⟩
      induction k with
      | zero =>
        change (σ 0).val (dSp o.1 o.2 false) = dSp o.1 o.2 true
        rw [h0]; rfl
      | succ k ihk =>
        let step : Fin h := ⟨k, by omega⟩
        have hprev : (σ step.castSucc).val (dSp o.1 o.2 false) = dSp o.1 o.2 true := ihk (by omega)
        have hprev' : (σ step.castSucc).val (dSp o.1 o.2 true) = dSp o.1 o.2 false := by
          rw [← hprev, (σ step.castSucc).2]
        rcases hdyn.2 step with ⟨_, x, y, hb, heq⟩
        have hno_sp1 : ∀ z, IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 (σ step.castSucc) (dSp o.1 o.2 true) z → False :=
          fun z hbz => not_bp_of_rank_one (deg3Profile φ) (by rw [hprev', rank_sp1_sp0]) hbz
        have hno_sp0 : ∀ z, IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 (σ step.castSucc) (dSp o.1 o.2 false) z → False := by
          intro z hbz
          have hadjIn : (deg3Graph φ).Adj (dSp o.1 o.2 false) (dSpIn φ o.1 o.2) := by
            change dSpIn φ o.1 o.2 ∈ deg3Pref φ (dSp o.1 o.2 false); simp [deg3Pref]
          have hz : z = dSpIn φ o.1 o.2 := eq_of_bp_at_rank_two (deg3Profile φ) hadjIn
            (rank_sp0 φ o.1 o.2).1 (by rw [hprev, (rank_sp0 φ o.1 o.2).2]) hbz
          subst hz
          have hlit : φ.clauses[o.1] o.2 = (v, pol) := (mem_litOccs φ v pol o).1 ho
          cases hp : prevInChain φ o with
          | none =>
            have hin : dSpIn φ o.1 o.2 = dVar v pol true := by simp [dSpIn, hp, hlit]
            have hfo : firstOcc φ v pol = some o := (firstOcc_iff_prevInChain_none φ v pol o).2 ⟨hlit, hp⟩
            have hprefW : deg3Pref φ (dVar v pol true) = [dVar v pol false, dVar v (!pol) false, dSp o.1 o.2 false] := by
              simp [deg3Pref, hfo]
            have hr3 : (deg3Profile φ).rank (dVar v pol true) (dSp o.1 o.2 false) = 3 := by
              rw [deg3Profile, listProfile_rank]
              exact listRank_third (deg3Pref_irrefl φ) hprefW (by simp [dVar, dSp]) (by simp [dVar, dSp])
            have hlt := hbz.2.2.2; rw [hin, hr3] at hlt
            rcases hlock step.castSucc with hw | hw
            · rw [hw, (rank_varW_u φ v pol).2] at hlt; omega
            · rw [hw, (rank_varW_u φ v pol).1] at hlt; omega
          | some o' =>
            have hin : dSpIn φ o.1 o.2 = dSp o'.1 o'.2 true := by simp [dSpIn, hp]
            have hp' : prevInList o (litOccs φ v pol) = some o' := by
              unfold prevInChain at hp; rw [hlit] at hp; exact hp
            have hlt_idx : idxOfDec o' (litOccs φ v pol) < n := by
              rw [← hidx]; exact prevInList_idxOfDec_lt (nodup_litOccs φ v pol) hp'
            have ho' : o' ∈ litOccs φ v pol := (mem_litOccs φ v pol o').2 (by rw [prevInChain_lit φ hp, hlit])
            have hfr' := ih _ hlt_idx o' ho' rfl step.castSucc
            have hfr'' : (σ step.castSucc).val (dSp o'.1 o'.2 true) = dSp o'.1 o'.2 false := by
              rw [← hfr', (σ step.castSucc).2]
            exact not_bp_of_rank_one (deg3Profile φ) (by rw [hfr'', rank_sp1_sp0])
              (by rw [← hin]; exact isKBlockingPair_symm hbz)
        have h1 : dSp o.1 o.2 false ≠ x := fun e => hno_sp0 y (e ▸ hb)
        have h2 : dSp o.1 o.2 false ≠ y := fun e => hno_sp0 x (e ▸ isKBlockingPair_symm hb)
        have h3 : dSp o.1 o.2 true ≠ x := fun e => hno_sp1 y (e ▸ hb)
        have h4 : dSp o.1 o.2 true ≠ y := fun e => hno_sp1 x (e ▸ isKBlockingPair_symm hb)
        change (σ step.succ).val (dSp o.1 o.2 false) = dSp o.1 o.2 true
        rw [heq]; exact blockingMove_preserves_pair _ _ hprev h1 h2 h3 h4
  intro o ho t; exact hgen _ o ho rfl t

lemma rank_clA (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    (deg3Profile φ).rank (dCl c j false) (dSp c j true) = 1 ∧
    (deg3Profile φ).rank (dCl c j false) (dCl c j true) = 2 ∧
    (deg3Profile φ).rank (dCl c j false) (dCl c (next3 j) true) = 3 := by
  have hp : deg3Pref φ (dCl c j false) = [dSp c j true, dCl c j true, dCl c (next3 j) true] := rfl
  have h12 : (dSp c j true : Deg3V φ) ≠ dCl c j true := by simp [dSp, dCl]
  have h13 : (dSp c j true : Deg3V φ) ≠ dCl c (next3 j) true := by simp [dSp, dCl]
  have h23 : (dCl c j true : Deg3V φ) ≠ dCl c (next3 j) true := by
    intro h; exact next3_ne j (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1).2.symm
  rw [deg3Profile, listProfile_rank]
  exact ⟨listRank_head (deg3Pref_irrefl φ) hp,
         listRank_second (deg3Pref_irrefl φ) hp h12,
         listRank_third (deg3Pref_irrefl φ) hp h13 h23⟩

lemma rank_clB (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    (deg3Profile φ).rank (dCl c j true) (dCl c (prev3 j) false) = 1 ∧
    (deg3Profile φ).rank (dCl c j true) (dCl c j false) = 2 := by
  have hp : deg3Pref φ (dCl c j true) = [dCl c (prev3 j) false, dCl c j false] := rfl
  have h12 : (dCl c (prev3 j) false : Deg3V φ) ≠ dCl c j false := by
    intro h; exact prev3_ne j (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1).2
  rw [deg3Profile, listProfile_rank]
  exact ⟨listRank_head (deg3Pref_irrefl φ) hp, listRank_second (deg3Pref_irrefl φ) hp h12⟩

/-- If all three splitters of clause `c` remain frozen along `σ`, clause `c` remains in start state. -/
lemma clause_frozen_of_all_sp_frozen {φ : Formula} {h : ℕ} {σ : Fin (h + 1) → Matching (Deg3V φ)}
    (hdyn : IsKDynamics (deg3Graph φ) (deg3Profile φ).rank 1 σ)
    (h0 : σ 0 = deg3Start φ) (c : Fin φ.clauses.length)
    (hsp : ∀ j : Fin 3, ∀ t : Fin (h + 1), (σ t).val (dSp c j false) = dSp c j true) :
    ∀ t : Fin (h + 1), ∀ j : Fin 3, (σ t).val (dCl c j false) = dCl c j true := by
  intro t
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => intro j; change (σ 0).val (dCl c j false) = dCl c j true; rw [h0]; rfl
  | succ k ih =>
    let step : Fin h := ⟨k, by omega⟩
    have hprev : ∀ j : Fin 3, (σ step.castSucc).val (dCl c j false) = dCl c j true := ih (by omega)
    have hprevB : ∀ j : Fin 3, (σ step.castSucc).val (dCl c j true) = dCl c j false := fun j => by
      rw [← hprev j, (σ step.castSucc).2]
    rcases hdyn.2 step with ⟨_, x, y, hb, heq⟩
    have hnoA : ∀ j : Fin 3, ∀ z,
        IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 (σ step.castSucc) (dCl c j false) z → False := by
      intro j z hbz
      have hadj : (deg3Graph φ).Adj (dCl c j false) (dSp c j true) := by
        change dSp c j true ∈ deg3Pref φ (dCl c j false); simp [deg3Pref]
      have hz : z = dSp c j true := eq_of_bp_at_rank_two (deg3Profile φ) hadj
        (rank_clA φ c j).1 (by rw [hprev j, (rank_clA φ c j).2.1]) hbz
      subst hz
      have hsp1 : (σ step.castSucc).val (dSp c j true) = dSp c j false := by
        rw [← hsp j step.castSucc, (σ step.castSucc).2]
      exact not_bp_of_rank_one (deg3Profile φ) (by rw [hsp1, rank_sp1_sp0]) (isKBlockingPair_symm hbz)
    have hnoB : ∀ j : Fin 3, ∀ z,
        IsKBlockingPair (deg3Graph φ) (deg3Profile φ).rank 1 (σ step.castSucc) (dCl c j true) z → False := by
      intro j z hbz
      have hadj : (deg3Graph φ).Adj (dCl c j true) (dCl c (prev3 j) false) := by
        change dCl c (prev3 j) false ∈ deg3Pref φ (dCl c j true); simp [deg3Pref]
      have hz : z = dCl c (prev3 j) false := eq_of_bp_at_rank_two (deg3Profile φ) hadj
        (rank_clB φ c j).1 (by rw [hprevB j, (rank_clB φ c j).2]) hbz
      subst hz
      have hlt := hbz.2.2.2
      rw [hprev (prev3 j), (rank_clA φ c (prev3 j)).2.1] at hlt
      have hr3 : (deg3Profile φ).rank (dCl c (prev3 j) false) (dCl c j true) = 3 := by
        have := (rank_clA φ c (prev3 j)).2.2; rwa [next3_prev3] at this
      rw [hr3] at hlt; omega
    intro j
    have h1 : dCl c j false ≠ x := fun e => hnoA j y (e ▸ hb)
    have h2 : dCl c j false ≠ y := fun e => hnoA j x (e ▸ isKBlockingPair_symm hb)
    have h3 : dCl c j true ≠ x := fun e => hnoB j y (e ▸ hb)
    have h4 : dCl c j true ≠ y := fun e => hnoB j x (e ▸ isKBlockingPair_symm hb)
    change (σ step.succ).val (dCl c j false) = dCl c j true
    rw [heq]; exact blockingMove_preserves_pair _ _ (hprev j) h1 h2 h3 h4

/-- Soundness: if `deg3Target φ` is `1`-reachable from `deg3Start φ`, then `φ` is satisfiable. -/
theorem deg3_sound (φ : Formula)
    (hr : KReachable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Start φ) (deg3Target φ)) :
    φ.Satisfiable := by
  obtain ⟨h, σ, hdyn, h0, hlast⟩ := exists_isKDynamics_of_kReachable (deg3Start_isAcceptable φ) hr
  choose α hα using exists_varLockedOn hdyn h0 hlast
  refine ⟨α, fun c => ?_⟩
  by_contra hnone; push_neg at hnone
  have hsp : ∀ j : Fin 3, ∀ t : Fin (h + 1), (σ t).val (dSp c j false) = dSp c j true := by
    intro j
    have hfl : (φ.clauses[c] j).2 = !(α (φ.clauses[c] j).1) := by
      cases ha : α (φ.clauses[c] j).1 <;> cases hb : (φ.clauses[c] j).2
      · exact absurd (ha.trans hb.symm) (hnone j)
      · rfl
      · rfl
      · exact absurd (ha.trans hb.symm) (hnone j)
    have hlock : VarLockedOn σ (φ.clauses[c] j).1 (φ.clauses[c] j).2 := by
      rw [hfl]; exact hα (φ.clauses[c] j).1
    have hmem : (c, j) ∈ litOccs φ (φ.clauses[c] j).1 (φ.clauses[c] j).2 :=
      (mem_litOccs φ _ _ (c, j)).2 rfl
    exact sp_frozen_of_varLocked hdyn h0 hlock (c, j) hmem
  have hcl := clause_frozen_of_all_sp_frozen hdyn h0 c hsp (Fin.last h) 0
  rw [hlast] at hcl
  simp [deg3TargetFun, dCl, next3] at hcl

end Roommates.Convergence.K1TargetDeg3
