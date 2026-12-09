import Convergence.ShortestPathExpBipCore

/-
Target matching `bipTarget`, its `k`-stability (`bipTarget_isKStable`), and closed dead-end
invariants (`IsDead`, `ClosedLock0`, `FrozenB`, and local pair locks) used by
`Convergence.ShortestPathExpBip` to certify off-path branches that cannot reach `bipTarget`.
-/

namespace Roommates.Convergence.BipExp

/-- Local idle partner inside a bit in state `0` (`false`). -/
def bitIdle0 : BitV → BitV
  | .goA => .goB   | .goB => .goA
  | .retA => .retB | .retB => .retA
  | .bsw => .a0    | .a0 => .bsw
  | .b0 => .e0     | .e0 => .b0
  | .a1 => .b1     | .b1 => .a1
  | .e1 => .bm0    | .bm0 => .e1
  | .ao0 => .bm1   | .bm1 => .ao0
  | .am => .bo0    | .bo0 => .am
  | .bo1 => .ao1   | .ao1 => .bo1

theorem bitIdle0_involutive : Function.Involutive bitIdle0 := by
  intro x; cases x <;> rfl

/-- Local idle partner inside a bit in state `b` (`false = 0`, `true = 1`), symmetric under `0 ↔ 1`. -/
def bitIdle (b : Bool) (x : BitV) : BitV :=
  BitV.sym b (bitIdle0 (BitV.sym b x))

theorem bitIdle_involutive (b : Bool) : Function.Involutive (bitIdle b) := by
  intro x; unfold bitIdle; rw [BitV.sym_sym, bitIdle0_involutive, BitV.sym_sym]

/-- Core partner function for the idle top gadget. -/
def topIdle : TopV → TopV
  | .goA => .goB   | .goB => .goA
  | .midB => .finA | .finA => .midB
  | .midA => .finB | .finB => .midA

theorem topIdle_involutive : Function.Involutive topIdle := by
  intro t; cases t <;> rfl

/-- Core partner function for the target top gadget (`finA, finB` single). -/
def topTerm : TopV → TopV
  | .goA => .midB | .midB => .goA
  | .goB => .midA | .midA => .goB
  | .finA => .finA | .finB => .finB

theorem topTerm_involutive : Function.Involutive topTerm := by
  intro t; cases t <;> rfl

/-- Core partner function for the target matching `bipTarget`. -/
def targetCore {m : ℕ} : Core m → Core m
  | .inl (i, x) => bitC i (bitIdle false x)
  | .inr t => topC (topTerm t)

theorem targetCore_involutive {m : ℕ} : Function.Involutive (targetCore (m := m)) := by
  intro c; rcases c with ⟨i, x⟩ | t
  · exact congrArg (bitC i) (bitIdle_involutive false x)
  · exact congrArg topC (topTerm_involutive t)

/-- The target `k`-stable matching `μ_target` on `BipV m k`. -/
def bipTarget (m k : ℕ) : Matching (BipV m k) :=
  mkCoreMatching targetCore targetCore_involutive

theorem bitIdle_in_HL {m : ℕ} (hm : 1 ≤ m) (b : Bool) (i : Fin m) (x : BitV) :
    bitC i (bitIdle b x) ∈ coreH m hm (bitC i x) ∨
      bitC i (bitIdle b x) ∈ coreL m hm (bitC i x) := by
  cases b <;> cases x <;>
    simp [bitIdle, bitIdle0, BitV.sym, BitV.swap, coreH, coreL]

theorem bipTarget_padsMatched (m k : ℕ) : PadsMatched (bipTarget m k) :=
  mkCoreMatching_padsMatched _ _

theorem bipTarget_isAcceptable {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    IsAcceptable (bipGraph m hm k) (bipTarget m k) := by
  refine mkCoreMatching_isAcceptable hm k _ _ fun c => ?_
  rcases c with ⟨i, x⟩ | t
  · right; exact bitIdle_in_HL hm false i x
  · cases t <;> simp [targetCore, topTerm, coreH, coreL]

theorem bipTarget_isKStable {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bipGraph m hm k) (bipProfile m hm k).rank k (bipTarget m k) := by
  rw [isKStable_iff_no_canFire hm hk (bipTarget_isAcceptable hm k) (bipTarget_padsMatched m k)]
  intro u v hf
  rcases hf with ⟨hvL, huS, _⟩
  rcases u with ⟨i, x⟩ | t
  · cases x <;> simp [bipTarget, targetCore, bitIdle, bitIdle0] at huS
  · cases t <;> simp [bipTarget, targetCore, topTerm, coreL] at huS hvL

/-- A matching is dead if `bipTarget` is not `k`-reachable from it. -/
def IsDead (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (μ : Matching (BipV m k)) : Prop :=
  ¬ KReachable (bipGraph m hm k) (bipProfile m hm k).rank k μ (bipTarget m k)

theorem isDead_of_step {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {μ : Matching (BipV m k)}
    (hne : μ ≠ bipTarget m k)
    (hstep : ∀ μ', KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k μ μ' →
      IsDead m hm k μ') :
    IsDead m hm k μ := by
  intro hreach
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨μ', hs, hr⟩
  · exact hne rfl
  · exact hstep μ' hs hr

theorem isDead_of_closed {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (P : Matching (BipV m k) → Prop)
    (hnot : ¬ P (bipTarget m k))
    (hclosed : ∀ μ μ', IsAcceptable (bipGraph m hm k) μ → PadsMatched μ → P μ →
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k μ μ' → P μ')
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hP : P μ) : IsDead m hm k μ := by
  intro hreach
  have hinv : ∀ {ν : Matching (BipV m k)},
      KReachable (bipGraph m hm k) (bipProfile m hm k).rank k μ ν →
      IsAcceptable (bipGraph m hm k) ν ∧ PadsMatched ν ∧ P ν := by
    intro ν hr
    induction hr with
    | refl => exact ⟨hacc, hp, hP⟩
    | tail _ hst ih =>
        exact ⟨hst.isAcceptable_right, padsMatched_preserved hm hk ih.2.1 hst,
          hclosed _ _ ih.1 ih.2.1 ih.2.2 hst⟩
  exact hnot (hinv hreach).2.2

/-- No single core vertex implies `k`-stable, hence dead (`bipTarget` has `finA` single). -/
theorem isDead_of_noSingle {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hno : ∀ c : Core m, μ.val (Sum.inl c) ≠ Sum.inl c) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · have hfin : (bipTarget m k).val (Sum.inl (topC .finA)) = Sum.inl (topC .finA) := rfl
    rw [← h] at hfin; exact hno (topC .finA) hfin
  · rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, _, hf, _⟩
    exact False.elim (hno u hf.2.1)

/-- Helper: `μ (inl a) = inl b` implies `μ (inl b) = inl a`. -/
theorem match_symm {m k : ℕ} {μ : Matching (BipV m k)} {a b : Core m}
    (h : μ.val (Sum.inl a) = Sum.inl b) : μ.val (Sum.inl b) = Sum.inl a := by
  rw [← h, μ.2]

/-- Helper: if `μ (inl v) = inl h` with `h ∈ coreH v`, then no `CanFire u v` is possible. -/
theorem not_canFire_of_mem_coreH {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {μ : Matching (BipV m k)}
    {u v h : Core m} (hh : h ∈ coreH m hm v) (hμ : μ.val (Sum.inl v) = Sum.inl h) :
    ¬ CanFire m hm μ u v := by
  rintro ⟨_, _, hvS | ⟨w, hwL, hvw, _⟩⟩
  · rw [hμ] at hvS; cases hvS
    exact coreH_side_ne hm hh rfl
  · rw [hμ] at hvw; cases hvw
    exact coreH_disjoint_coreL hm v h hh hwL

/-- The 8-edge closed lock on bit `0`:
`ao0↔retB, retA↔goB, goA↔bsw, a0↔b0, e0↔bm1, am↔bo0, e1↔bm0, a1↔b1`. -/
def ClosedLock0 (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (μ : Matching (BipV m k)) : Prop :=
  let z : Fin m := ⟨0, hm⟩
  μ.val (Sum.inl (bitC z .ao0))  = Sum.inl (bitC z .retB) ∧
  μ.val (Sum.inl (bitC z .retA)) = Sum.inl (bitC z .goB) ∧
  μ.val (Sum.inl (bitC z .goA))  = Sum.inl (bitC z .bsw) ∧
  μ.val (Sum.inl (bitC z .a0))   = Sum.inl (bitC z .b0) ∧
  μ.val (Sum.inl (bitC z .e0))   = Sum.inl (bitC z .bm1) ∧
  μ.val (Sum.inl (bitC z .am))   = Sum.inl (bitC z .bo0) ∧
  μ.val (Sum.inl (bitC z .e1))   = Sum.inl (bitC z .bm0) ∧
  μ.val (Sum.inl (bitC z .a1))   = Sum.inl (bitC z .b1)

private def isLock0V {m : ℕ} (hm : 1 ≤ m) : Core m → Prop
  | .inl (i, x) => i = ⟨0, hm⟩ ∧ x ≠ .ao1 ∧ x ≠ .bo1
  | .inr _ => False

private theorem closedLock0_not_single {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {μ : Matching (BipV m k)}
    (hl : ClosedLock0 m hm μ) {c : Core m} (hc : isLock0V hm c) :
    μ.val (Sum.inl c) ≠ Sum.inl c := by
  rcases hl with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases c with ⟨i, x⟩ | t
  · rcases hc with ⟨rfl, hne1, hne2⟩
    cases x <;> try exact False.elim (hne1 rfl)
    all_goals try exact False.elim (hne2 rfl)
    · rw [h3]; simp
    · rw [h2]; simp
    · rw [h4]; simp
    · rw [h8]; simp
    · rw [h5]; simp
    · rw [h7]; simp
    · rw [h6]; simp
    · rw [h1]; simp
    · rw [match_symm h2]; simp
    · rw [match_symm h1]; simp
    · rw [match_symm h3]; simp
    · rw [match_symm h4]; simp
    · rw [match_symm h8]; simp
    · rw [match_symm h7]; simp
    · rw [match_symm h5]; simp
    · rw [match_symm h6]; simp
  · cases hc

theorem closedLock0_preserved {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ μ' : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hl : ClosedLock0 m hm μ)
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k μ μ') :
    ClosedLock0 m hm μ' := by
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  have huNot : ¬ isLock0V hm u := fun h => closedLock0_not_single hm hl h hf.2.1
  have hvNot : ¬ isLock0V hm v := by
    intro hv
    have huH : u ∈ coreH m hm v := (mem_coreL_iff_mem_coreH hm u v).1 hf.1
    rcases hl with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases v with ⟨i, x⟩ | t
    · rcases hv with ⟨rfl, hne1, hne2⟩
      cases x
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; subst huH; simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; rcases huH with rfl | rfl <;> simp [isLock0V])
      · exact huNot (by simp [coreH] at huH; rcases huH with rfl | rfl <;> simp [isLock0V])
      · exact hne1 rfl
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h2) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]; split_ifs <;> simp) (match_symm h1) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h3) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h4) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h8) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h7) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h5) hf
      · exact not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm h6) hf
      · exact hne2 rfl
    · cases hv
  have hkeep : ∀ a b : Core m, isLock0V hm a → isLock0V hm b →
      μ.val (Sum.inl a) = Sum.inl b →
      (blockingMove μ ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1).val (Sum.inl a) = Sum.inl b := by
    intro a b ha hb hab
    have hau : Sum.inl a ≠ (Sum.inl u : BipV m k) := fun h => huNot (by cases h; exact ha)
    have hav : Sum.inl a ≠ (Sum.inl v : BipV m k) := fun h => hvNot (by cases h; exact ha)
    have hmu : Sum.inl a ≠ μ.val (Sum.inl u) := by rw [hf.2.1]; exact hau
    have hmv : Sum.inl a ≠ μ.val (Sum.inl v) := by
      intro h; have := match_symm h.symm
      rw [hab] at this; exact hvNot (by cases this; exact hb)
    rw [blockingMove_apply_other μ _ _ hau hav hmu hmv, hab]
  rcases hl with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h1,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h2,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h3,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h4,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h5,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h6,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h7,
          hkeep _ _ ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ h8⟩

theorem isDead_of_closedLock0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hl : ClosedLock0 m hm μ) : IsDead m hm k μ :=
  isDead_of_closed hm hk (ClosedLock0 m hm)
    (fun h => by have := h.1; simp [bipTarget, targetCore, bitIdle, bitIdle0] at this)
    (fun _ _ ha hp' hl' hst => closedLock0_preserved hm hk ha hp' hl' hst)
    hacc hp hl

/-- `a` and `b` are the only single core vertices in `μ`. -/
def OnlySingles {m k : ℕ} (μ : Matching (BipV m k)) (a b : Core m) : Prop :=
  ∀ c : Core m, μ.val (Sum.inl c) = Sum.inl c → c = a ∨ c = b

/-- After matching the two singles `a` and `b` with each other, no core vertex is single. -/
theorem noSingle_after_pair {m k : ℕ} {μ : Matching (BipV m k)} {a b : Core m}
    (hos : OnlySingles μ a b) (hab : (Sum.inl a : BipV m k) ≠ Sum.inl b)
    (hneq : μ.val (Sum.inl a) ≠ Sum.inl b)
    (haS : μ.val (Sum.inl a) = Sum.inl a) (hbS : μ.val (Sum.inl b) = Sum.inl b) :
    ∀ c : Core m, (blockingMove μ hab hneq).val (Sum.inl c) ≠ Sum.inl c := by
  intro c hc
  by_cases hca : c = a
  · subst hca; rw [blockingMove_apply_left] at hc; exact hab hc.symm
  by_cases hcb : c = b
  · subst hcb; rw [blockingMove_apply_right] at hc; exact hab hc
  have h1 : (Sum.inl c : BipV m k) ≠ Sum.inl a := fun h => hca (Sum.inl.inj h)
  have h2 : (Sum.inl c : BipV m k) ≠ Sum.inl b := fun h => hcb (Sum.inl.inj h)
  rw [blockingMove_apply_other μ hab hneq h1 h2 (by rw [haS]; exact h1) (by rw [hbS]; exact h2)] at hc
  rcases hos c hc with rfl | rfl
  · exact hca rfl
  · exact hcb rfl

/-- After `u` (single, `u = a`) steals `v` from `w` (`μ v = w`), the only singles are `w` and `b`. -/
theorem onlySingles_after_fire {m k : ℕ} {μ : Matching (BipV m k)} {a b v w : Core m}
    (hos : OnlySingles μ a b) (hav : (Sum.inl a : BipV m k) ≠ Sum.inl v)
    (hneq : μ.val (Sum.inl a) ≠ Sum.inl v)
    (haS : μ.val (Sum.inl a) = Sum.inl a) (hvw : μ.val (Sum.inl v) = Sum.inl w) :
    OnlySingles (blockingMove μ hav hneq) w b := by
  intro c hc
  by_cases hca : c = a
  · subst hca; rw [blockingMove_apply_left] at hc; exact False.elim (hav hc.symm)
  by_cases hcv : c = v
  · subst hcv; rw [blockingMove_apply_right] at hc; exact False.elim (hav hc)
  by_cases hcw : c = w
  · exact Or.inl hcw
  have h1 : (Sum.inl c : BipV m k) ≠ Sum.inl a := fun h => hca (Sum.inl.inj h)
  have h2 : (Sum.inl c : BipV m k) ≠ Sum.inl v := fun h => hcv (Sum.inl.inj h)
  have h3 : (Sum.inl c : BipV m k) ≠ μ.val (Sum.inl a) := by rw [haS]; exact h1
  have h4 : (Sum.inl c : BipV m k) ≠ μ.val (Sum.inl v) := by
    rw [hvw]; intro h; exact hcw (Sum.inl.inj h)
  rw [blockingMove_apply_other μ hav hneq h1 h2 h3 h4] at hc
  rcases hos c hc with rfl | rfl
  · exact False.elim (hca rfl)
  · exact Or.inr rfl

/-- Helper: `blockingMove` matching `u` (single) with `v` (`μ v = w`) preserves any `x ∉ {u, v, w}`. -/
theorem blockingMove_keep_core {m k : ℕ} {μ : Matching (BipV m k)} {u v w x : Core m}
    (huv : (Sum.inl u : BipV m k) ≠ Sum.inl v) (hneq : μ.val (Sum.inl u) ≠ Sum.inl v)
    (huS : μ.val (Sum.inl u) = Sum.inl u) (hvw : μ.val (Sum.inl v) = Sum.inl w)
    (h1 : x ≠ u) (h2 : x ≠ v) (h3 : x ≠ w) :
    (blockingMove μ huv hneq).val (Sum.inl x) = μ.val (Sum.inl x) :=
  blockingMove_apply_other μ huv hneq
    (fun h => h1 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
    (by rw [huS]; intro h; exact h1 (Sum.inl.inj h))
    (by rw [hvw]; intro h; exact h3 (Sum.inl.inj h))

/-- Dead pair `(b0, e0)` with `ao0 ↔ bm1` → 1 step to `NoSingle`. -/
theorem isDead_pair0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (i : Fin m) (hos : OnlySingles μ (bitC i .b0) (bitC i .e0))
    (hb0 : μ.val (Sum.inl (bitC i .b0)) = Sum.inl (bitC i .b0))
    (he0 : μ.val (Sum.inl (bitC i .e0)) = Sum.inl (bitC i .e0))
    (hbm1 : μ.val (Sum.inl (bitC i .bm1)) = Sum.inl (bitC i .ao0)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · rw [h] at hb0; simp [bipTarget, targetCore, bitIdle, bitIdle0] at hb0
  · have hacc' := hst.isAcceptable_right
    have hp' := padsMatched_preserved hm hk hp hst
    rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, v, hf, rfl⟩
    rcases hos u hf.2.1 with rfl | rfl
    · have hv : v = bitC i .e0 := by simpa [coreL] using hf.1
      subst hv
      exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos _ _ hb0 he0)
    · have hv : v = bitC i .bm1 := by simpa [coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_of_mem_coreH hm (by simp [coreH]) hbm1 hf)

/-- Dead pair `(b1, e1)` with `ao1 ↔ bm0` → 1 step to `NoSingle`. -/
theorem isDead_pair1 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (i : Fin m) (hos : OnlySingles μ (bitC i .b1) (bitC i .e1))
    (hb1 : μ.val (Sum.inl (bitC i .b1)) = Sum.inl (bitC i .b1))
    (he1 : μ.val (Sum.inl (bitC i .e1)) = Sum.inl (bitC i .e1))
    (hbm0 : μ.val (Sum.inl (bitC i .bm0)) = Sum.inl (bitC i .ao1)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · rw [h] at hb1; simp [bipTarget, targetCore, bitIdle, bitIdle0] at hb1
  · have hacc' := hst.isAcceptable_right
    have hp' := padsMatched_preserved hm hk hp hst
    rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, v, hf, rfl⟩
    rcases hos u hf.2.1 with rfl | rfl
    · have hv : v = bitC i .e1 := by simpa [coreL] using hf.1
      subst hv
      exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos _ _ hb1 he1)
    · have hv : v = bitC i .bm0 := by simpa [coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_of_mem_coreH hm (by simp [coreH]) hbm0 hf)

/-- Dead top state `(finA, midB)` with `top.goA ↔ top.goB` → 1 step to `NoSingle`. -/
theorem isDead_top {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hos : OnlySingles μ (topC .midB) (topC .finA))
    (hmidB : μ.val (Sum.inl (topC .midB)) = Sum.inl (topC .midB))
    (hfinA : μ.val (Sum.inl (topC .finA)) = Sum.inl (topC .finA)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · rw [h] at hmidB; simp [bipTarget, targetCore, topTerm] at hmidB
  · have hacc' := hst.isAcceptable_right
    have hp' := padsMatched_preserved hm hk hp hst
    rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, v, hf, rfl⟩
    rcases hos u hf.2.1 with rfl | rfl
    · have hv : v = topC .finA := by simpa [coreL] using hf.1
      subst hv
      exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos _ _ hmidB hfinA)
    · have := hf.1; simp [coreL] at this

/-- Helper: `bo1` cannot fire on `ao1` when `ao1 ↔ bm0` (due to `gap0(ao1) = k - 2`). -/
theorem not_canFire_bo1_ao1_bm0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {μ : Matching (BipV m k)}
    (i : Fin m) (hao1 : μ.val (Sum.inl (bitC i .ao1)) = Sum.inl (bitC i .bm0)) :
    ¬ CanFire m hm μ (bitC i .bo1) (bitC i .ao1) := by
  rintro ⟨_, _, hS | ⟨w, _, hw, hnot⟩⟩
  · rw [hao1] at hS; simp at hS
  · rw [hao1] at hw; cases hw
    apply hnot
    refine ⟨by simp [coreH], by simp [coreL], ?_, ?_⟩
    · simp [coreH]
    · simp [coreL]

/-- Dead branch `am ↔ bm1`, `ao1 ↔ bm0`, `bo1` single, `A`-single at `e1` (`k`-stable). -/
theorem isDead_bo1_am_e1 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (i : Fin m) (hos : OnlySingles μ (bitC i .e1) (bitC i .bo1))
    (hbo1 : μ.val (Sum.inl (bitC i .bo1)) = Sum.inl (bitC i .bo1))
    (hao1 : μ.val (Sum.inl (bitC i .ao1)) = Sum.inl (bitC i .bm0)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · rw [h] at hbo1; simp [bipTarget, targetCore, bitIdle, bitIdle0] at hbo1
  · rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, v, hf, _⟩
    rcases hos u hf.2.1 with rfl | rfl
    · have hv : v = bitC i .bm0 := by simpa [coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_of_mem_coreH hm (by simp [coreH]) (match_symm hao1) hf)
    · have hv : v = bitC i .ao1 := by simpa [coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_bo1_ao1_bm0 hm i hao1 hf)

/-- Dead branch `am ↔ bm1`, `ao1 ↔ bm0`, `bo1` single, `A`-single at `a1` → 1 step to `e1`. -/
theorem isDead_bo1_am_a1 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (i : Fin m) (hos : OnlySingles μ (bitC i .a1) (bitC i .bo1))
    (ha1 : μ.val (Sum.inl (bitC i .a1)) = Sum.inl (bitC i .a1))
    (hbo1 : μ.val (Sum.inl (bitC i .bo1)) = Sum.inl (bitC i .bo1))
    (hb1 : μ.val (Sum.inl (bitC i .b1)) = Sum.inl (bitC i .e1))
    (hao1 : μ.val (Sum.inl (bitC i .ao1)) = Sum.inl (bitC i .bm0)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k (fun h => ?_) (fun μ' hst => ?_)
  · rw [h] at hbo1; simp [bipTarget, targetCore, bitIdle, bitIdle0] at hbo1
  · have hacc' := hst.isAcceptable_right
    have hp' := padsMatched_preserved hm hk hp hst
    rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
    rcases hst with ⟨u, v, hf, rfl⟩
    rcases hos u hf.2.1 with rfl | rfl
    · have hv : v = bitC i .b1 := by simpa [coreL] using hf.1
      subst hv
      refine isDead_bo1_am_e1 hm hk hacc' hp' i
        (onlySingles_after_fire hos _ _ ha1 hb1) ?_ ?_
      · rw [blockingMove_keep_core _ _ ha1 hb1 (by simp) (by simp) (by simp), hbo1]
      · rw [blockingMove_keep_core _ _ ha1 hb1 (by simp) (by simp) (by simp), hao1]
    · have hv : v = bitC i .ao1 := by simpa [coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_bo1_ao1_bm0 hm i hao1 hf)

/-- Helper: when `u` steals `v` from `w`, `w` becomes single. -/
theorem blockingMove_freed_core {m k : ℕ} {μ : Matching (BipV m k)} {u v w : Core m}
    (huv : (Sum.inl u : BipV m k) ≠ Sum.inl v) (hneq : μ.val (Sum.inl u) ≠ Sum.inl v)
    (hvw : μ.val (Sum.inl v) = Sum.inl w) (hwu : w ≠ u) (hwv : w ≠ v) :
    (blockingMove μ huv hneq).val (Sum.inl w) = Sum.inl w := by
  change blockingMoveFun μ (Sum.inl u) (Sum.inl v) (Sum.inl w) = Sum.inl w
  unfold blockingMoveFun
  have h1 : (Sum.inl w : BipV m k) ≠ Sum.inl u := fun h => hwu (Sum.inl.inj h)
  have h2 : (Sum.inl w : BipV m k) ≠ Sum.inl v := fun h => hwv (Sum.inl.inj h)
  simp [h1, h2, hvw]

/-- Helper: frozen `B`-single `bStuck` (`bStuck = bitC i .bo0` with `ao0↔bm0`, OR
`bStuck = bitC i .bo1` with `ao1↔bm1`) can never fire. -/
def FrozenB (m : ℕ) {k : ℕ} (μ : Matching (BipV m k)) (bStuck : Core m) : Prop :=
  ∃ (i : Fin m) (b : Bool),
    bStuck = bitC i (BitV.sym b .bo0) ∧
    μ.val (Sum.inl bStuck) = Sum.inl bStuck ∧
    μ.val (Sum.inl (bitC i (BitV.sym b .ao0))) = Sum.inl (bitC i (BitV.sym b .bm0))

theorem FrozenB.ne_target {m k : ℕ} {μ : Matching (BipV m k)} {bStuck : Core m}
    (hfB : FrozenB m μ bStuck) : μ ≠ bipTarget m k := by
  rcases hfB with ⟨i, b, rfl, hS, _⟩
  intro h; rw [h] at hS
  cases b <;> simp [bipTarget, targetCore, bitIdle, bitIdle0, BitV.sym, BitV.swap] at hS

theorem FrozenB.not_canFire {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {μ : Matching (BipV m k)} {bStuck v : Core m}
    (hfB : FrozenB m μ bStuck) : ¬ CanFire m hm μ bStuck v := by
  rcases hfB with ⟨i, b, rfl, _, hao⟩
  intro hf
  cases b
  · have hv : v = bitC i .ao0 := by simpa [BitV.sym, coreL] using hf.1
    subst hv
    exact not_canFire_of_mem_coreH hm (h := bitC i .bm0) (by simp [coreH]) (by simpa [BitV.sym] using hao) hf
  · have hv : v = bitC i .ao1 := by simpa [BitV.sym, BitV.swap, coreL] using hf.1
    subst hv
    exact not_canFire_of_mem_coreH hm (h := bitC i .bm1) (by simp [coreH]) (by simpa [BitV.sym, BitV.swap] using hao) hf

theorem FrozenB.preserve {m k : ℕ} {μ : Matching (BipV m k)} {bStuck u v w : Core m}
    (hfB : FrozenB m μ bStuck) (huv : (Sum.inl u : BipV m k) ≠ Sum.inl v)
    (hneq : μ.val (Sum.inl u) ≠ Sum.inl v) (huS : μ.val (Sum.inl u) = Sum.inl u)
    (hvw : μ.val (Sum.inl v) = Sum.inl w)
    (hnot : ∀ (i : Fin m) (b : Bool), bStuck = bitC i (BitV.sym b .bo0) →
      bitC i (BitV.sym b .bo0) ≠ u ∧ bitC i (BitV.sym b .bo0) ≠ v ∧ bitC i (BitV.sym b .bo0) ≠ w ∧
      bitC i (BitV.sym b .ao0) ≠ u ∧ bitC i (BitV.sym b .ao0) ≠ v ∧ bitC i (BitV.sym b .ao0) ≠ w) :
    FrozenB m (blockingMove μ huv hneq) bStuck := by
  rcases hfB with ⟨i, b, rfl, hS, hao⟩
  rcases hnot i b rfl with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨i, b, rfl, ?_, ?_⟩
  · rw [blockingMove_keep_core huv hneq huS hvw h1 h2 h3, hS]
  · rw [blockingMove_keep_core huv hneq huS hvw h4 h5 h6, hao]

/-- Frozen `B`-single + `A`-single at `(j, e_b)` with `bm_{not b} ↔ ao_b` → 0 moves (`IsDead`). -/
theorem isDead_frozenB_at_e {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    {bStuck : Core m} (hfB : FrozenB m μ bStuck) (j : Fin m) (b : Bool)
    (hos : OnlySingles μ (bitC j (BitV.sym b .e0)) bStuck)
    (hbm : μ.val (Sum.inl (bitC j (BitV.sym b .bm1))) = Sum.inl (bitC j (BitV.sym b .ao0))) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
  rcases hst with ⟨u, v, hf, _⟩
  rcases hos u hf.2.1 with rfl | rfl
  · cases b
    · have hv : v = bitC j .bm1 := by simpa [BitV.sym, coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_of_mem_coreH hm (h := bitC j .ao0) (by simp [coreH])
        (by simpa [BitV.sym] using hbm) hf)
    · have hv : v = bitC j .bm0 := by simpa [BitV.sym, BitV.swap, coreL] using hf.1
      subst hv
      exact False.elim (not_canFire_of_mem_coreH hm (h := bitC j .ao1) (by simp [coreH])
        (by simpa [BitV.sym, BitV.swap] using hbm) hf)
  · exact False.elim (hfB.not_canFire hm hf)

/-- Frozen `B`-single + `A`-single at `(j, a_b)` → 1 step to `isDead_frozenB_at_e`. -/
theorem isDead_frozenB_at_a {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    {bStuck : Core m} (hfB : FrozenB m μ bStuck) (j : Fin m) (b : Bool)
    (hos : OnlySingles μ (bitC j (BitV.sym b .a0)) bStuck)
    (ha : μ.val (Sum.inl (bitC j (BitV.sym b .a0))) = Sum.inl (bitC j (BitV.sym b .a0)))
    (hb : μ.val (Sum.inl (bitC j (BitV.sym b .b0))) = Sum.inl (bitC j (BitV.sym b .e0)))
    (hbm : μ.val (Sum.inl (bitC j (BitV.sym b .bm1))) = Sum.inl (bitC j (BitV.sym b .ao0))) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk hp hst
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · have hv : v = bitC j (BitV.sym b .b0) := by
      cases b <;> simpa [BitV.sym, BitV.swap, coreL] using hf.1
    subst hv
    refine isDead_frozenB_at_e hm hk hacc' hp' (hfB.preserve _ _ ha hb ?_) j b
      (onlySingles_after_fire hos _ _ ha hb) ?_
    · intro i' b' _; cases b <;> cases b' <;> simp [BitV.sym, BitV.swap]
    · rw [blockingMove_keep_core _ _ ha hb (by cases b <;> simp [BitV.sym, BitV.swap])
            (by cases b <;> simp [BitV.sym, BitV.swap]) (by cases b <;> simp [BitV.sym, BitV.swap]), hbm]
  · exact False.elim (hfB.not_canFire hm hf)

/-- Frozen `B`-single + `A`-single at `(j, goA)` → 1 step to `isDead_frozenB_at_a`. -/
theorem isDead_frozenB_at_goA {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    {bStuck : Core m} (hfB : FrozenB m μ bStuck) (j : Fin m) (b : Bool)
    (hos : OnlySingles μ (bitC j .goA) bStuck)
    (hgoA : μ.val (Sum.inl (bitC j .goA)) = Sum.inl (bitC j .goA))
    (hbsw : μ.val (Sum.inl (bitC j .bsw)) = Sum.inl (bitC j (BitV.sym b .a0)))
    (hb : μ.val (Sum.inl (bitC j (BitV.sym b .b0))) = Sum.inl (bitC j (BitV.sym b .e0)))
    (hbm : μ.val (Sum.inl (bitC j (BitV.sym b .bm1))) = Sum.inl (bitC j (BitV.sym b .ao0))) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk hp hst
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · have hv : v = bitC j .bsw := by simpa [coreL] using hf.1
    subst hv
    refine isDead_frozenB_at_a hm hk hacc' hp' (hfB.preserve _ _ hgoA hbsw ?_) j b
      (onlySingles_after_fire hos _ _ hgoA hbsw)
      (blockingMove_freed_core _ _ hbsw (by cases b <;> simp [BitV.sym, BitV.swap])
        (by cases b <;> simp [BitV.sym, BitV.swap])) ?_ ?_
    · intro i' b' _; cases b <;> cases b' <;> simp [BitV.sym, BitV.swap]
    · rw [blockingMove_keep_core _ _ hgoA hbsw (by cases b <;> simp [BitV.sym, BitV.swap])
            (by cases b <;> simp [BitV.sym, BitV.swap]) (by cases b <;> simp [BitV.sym, BitV.swap]), hb]
    · rw [blockingMove_keep_core _ _ hgoA hbsw (by cases b <;> simp [BitV.sym, BitV.swap])
            (by cases b <;> simp [BitV.sym, BitV.swap]) (by cases b <;> simp [BitV.sym, BitV.swap]), hbm]
  · exact False.elim (hfB.not_canFire hm hf)

/-- Frozen `B`-single + `A`-single at `(top, goA)` → 1 step to `(top, finA)` (`k`-stable). -/
theorem isDead_frozenB_at_topGoA {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    {bStuck : Core m} (hfB : FrozenB m μ bStuck)
    (hos : OnlySingles μ (topC .goA) bStuck)
    (hgoA : μ.val (Sum.inl (topC .goA)) = Sum.inl (topC .goA))
    (hmidB : μ.val (Sum.inl (topC .midB)) = Sum.inl (topC .finA)) :
    IsDead m hm k μ := by
  refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk hp hst
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · have hv : v = topC .midB := by simpa [coreL] using hf.1
    subst hv
    have hfB' := hfB.preserve
      ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
      (canFire_imp_blocking hm hk hf).2.1 hgoA hmidB
      (fun _ b' _ => by cases b' <;> simp [BitV.sym, BitV.swap])
    have hos' := onlySingles_after_fire hos
      ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
      (canFire_imp_blocking hm hk hf).2.1 hgoA hmidB
    refine isDead_of_step hm k hfB'.ne_target (fun μ'' hst' => ?_)
    rw [kBlockingStep_iff_canFire hm hk hacc' hp'] at hst'
    rcases hst' with ⟨u', v', hf', _⟩
    rcases hos' u' hf'.2.1 with rfl | rfl
    · have := hf'.1; simp [coreL] at this
    · exact False.elim (hfB'.not_canFire hm hf')
  · exact False.elim (hfB.not_canFire hm hf)

/-- Dead branch `ao0 ↔ retB` at bit `i > 0`: `retA` walks down to `bit 0` and stops at `(0, e0)`. -/
theorem isDead_ao0_retB_pos {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (i : Fin m) (hi : 0 < i.1) (r : ℕ) :
    ∀ (hr : r ≤ i.1) (μ : Matching (BipV m k)),
      IsAcceptable (bipGraph m hm k) μ → PadsMatched μ →
      FrozenB m μ (bitC i .bo1) →
      OnlySingles μ (bitC ⟨r, by omega⟩ .retA) (bitC i .bo1) →
      μ.val (Sum.inl (bitC ⟨r, by omega⟩ .retA)) = Sum.inl (bitC ⟨r, by omega⟩ .retA) →
      (∀ j : Fin m, j.1 < r → μ.val (Sum.inl (bitC j .retB)) = Sum.inl (bitC j .retA)) →
      μ.val (Sum.inl (bitC ⟨0, hm⟩ .goB)) = Sum.inl (bitC ⟨0, hm⟩ .goA) →
      μ.val (Sum.inl (bitC ⟨0, hm⟩ .bsw)) = Sum.inl (bitC ⟨0, hm⟩ .a0) →
      μ.val (Sum.inl (bitC ⟨0, hm⟩ .b0))  = Sum.inl (bitC ⟨0, hm⟩ .e0) →
      μ.val (Sum.inl (bitC ⟨0, hm⟩ .bm1)) = Sum.inl (bitC ⟨0, hm⟩ .ao0) →
      IsDead m hm k μ := by
  induction r with
  | zero =>
      intro _ μ hacc hp hfB hos hretA _ hgoB hbsw hb0 hbm1
      refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
      have hacc' := hst.isAcceptable_right
      have hp' := padsMatched_preserved hm hk hp hst
      rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
      rcases hst with ⟨u, v, hf, rfl⟩
      rcases hos u hf.2.1 with rfl | rfl
      · have hv : v = bitC ⟨0, hm⟩ .goB := by simpa [coreL] using hf.1
        subst hv
        refine isDead_frozenB_at_goA hm hk hacc' hp' (hfB.preserve _ _ hretA hgoB ?_) ⟨0, hm⟩ false
          (onlySingles_after_fire hos _ _ hretA hgoB)
          (blockingMove_freed_core _ _ hgoB (by simp) (by simp)) ?_ ?_ ?_
        · intro i' b' hEq
          have hbi : i' = i ∧ b' = true := by
            cases b' <;> simp [BitV.sym, BitV.swap] at hEq; exact ⟨hEq.symm, rfl⟩
          rcases hbi with ⟨rfl, rfl⟩; simp [BitV.sym, BitV.swap]
        · change _ = Sum.inl (bitC ⟨0, hm⟩ .a0); rw [blockingMove_keep_core _ _ hretA hgoB (by simp) (by simp) (by simp), hbsw]
        · change (blockingMove _ _ _).val (Sum.inl (bitC ⟨0, hm⟩ .b0)) = Sum.inl (bitC ⟨0, hm⟩ .e0); rw [blockingMove_keep_core _ _ hretA hgoB (by simp) (by simp) (by simp), hb0]
        · change (blockingMove _ _ _).val (Sum.inl (bitC ⟨0, hm⟩ .bm1)) = Sum.inl (bitC ⟨0, hm⟩ .ao0); rw [blockingMove_keep_core _ _ hretA hgoB (by simp) (by simp) (by simp), hbm1]
      · exact False.elim (hfB.not_canFire hm hf)
  | succ r ih =>
      intro hr μ hacc hp hfB hos hretA hretChain hgoB hbsw hb0 hbm1
      refine isDead_of_step hm k hfB.ne_target (fun μ' hst => ?_)
      have hacc' := hst.isAcceptable_right
      have hp' := padsMatched_preserved hm hk hp hst
      rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst
      rcases hst with ⟨u, v, hf, rfl⟩
      rcases hos u hf.2.1 with rfl | rfl
      · have hv : v = bitC ⟨r, by omega⟩ .retB := by simpa [coreL] using hf.1
        subst hv
        have hretB : μ.val (Sum.inl (bitC ⟨r, by omega⟩ .retB)) = Sum.inl (bitC ⟨r, by omega⟩ .retA) :=
          hretChain ⟨r, by omega⟩ (Nat.lt_succ_self r)
        refine ih (by omega) _ hacc' hp' (hfB.preserve _ _ hretA hretB ?_)
          (onlySingles_after_fire hos _ _ hretA hretB)
          (blockingMove_freed_core _ _ hretB (by simp [Fin.ext_iff]) (by simp)) ?_ ?_ ?_ ?_ ?_
        · intro i' b' hEq
          have hbi : i' = i ∧ b' = true := by
            cases b' <;> simp [BitV.sym, BitV.swap] at hEq; exact ⟨hEq.symm, rfl⟩
          rcases hbi with ⟨rfl, rfl⟩; simp [BitV.sym, BitV.swap]
        · intro j hj
          rw [blockingMove_keep_core _ _ hretA hretB (by simp) (by simp [Fin.ext_iff]; omega) (by simp)]
          exact hretChain j (by omega)
        · rw [blockingMove_keep_core _ _ hretA hretB (by simp) (by simp) (by simp), hgoB]
        · rw [blockingMove_keep_core _ _ hretA hretB (by simp) (by simp) (by simp), hbsw]
        · rw [blockingMove_keep_core _ _ hretA hretB (by simp) (by simp) (by simp), hb0]
        · rw [blockingMove_keep_core _ _ hretA hretB (by simp) (by simp) (by simp), hbm1]
      · exact False.elim (hfB.not_canFire hm hf)

/-- Dead branch `ao0 ↔ retB` at bit `0`: 4 deterministic `A`-steps seal `ClosedLock0`. -/
theorem isDead_ao0_retB_zero {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (BipV m k)} (hacc : IsAcceptable (bipGraph m hm k) μ) (hp : PadsMatched μ)
    (hos : OnlySingles μ (bitC ⟨0, hm⟩ .retA) (bitC ⟨0, hm⟩ .bo1))
    (hretA : μ.val (Sum.inl (bitC ⟨0, hm⟩ .retA)) = Sum.inl (bitC ⟨0, hm⟩ .retA))
    (hbo1 : μ.val (Sum.inl (bitC ⟨0, hm⟩ .bo1)) = Sum.inl (bitC ⟨0, hm⟩ .bo1))
    (hao1 : μ.val (Sum.inl (bitC ⟨0, hm⟩ .ao1)) = Sum.inl (bitC ⟨0, hm⟩ .bm1))
    (hao0 : μ.val (Sum.inl (bitC ⟨0, hm⟩ .ao0)) = Sum.inl (bitC ⟨0, hm⟩ .retB))
    (ham  : μ.val (Sum.inl (bitC ⟨0, hm⟩ .am))  = Sum.inl (bitC ⟨0, hm⟩ .bo0))
    (he1  : μ.val (Sum.inl (bitC ⟨0, hm⟩ .e1))  = Sum.inl (bitC ⟨0, hm⟩ .bm0))
    (ha1  : μ.val (Sum.inl (bitC ⟨0, hm⟩ .a1))  = Sum.inl (bitC ⟨0, hm⟩ .b1))
    (hgoB : μ.val (Sum.inl (bitC ⟨0, hm⟩ .goB)) = Sum.inl (bitC ⟨0, hm⟩ .goA))
    (hbsw : μ.val (Sum.inl (bitC ⟨0, hm⟩ .bsw)) = Sum.inl (bitC ⟨0, hm⟩ .a0))
    (hb0  : μ.val (Sum.inl (bitC ⟨0, hm⟩ .b0))  = Sum.inl (bitC ⟨0, hm⟩ .e0)) :
    IsDead m hm k μ := by
  let z : Fin m := ⟨0, hm⟩
  have hfB0 : FrozenB m μ (bitC z .bo1) := ⟨z, true, rfl, hbo1, hao1⟩
  -- Step 1: retA → goB (frees goA)
  refine isDead_of_step hm k hfB0.ne_target (fun μ1 hst1 => ?_)
  have hacc1 := hst1.isAcceptable_right; have hp1 := padsMatched_preserved hm hk hp hst1
  rw [kBlockingStep_iff_canFire hm hk hacc hp] at hst1
  rcases hst1 with ⟨u1, v1, hf1, rfl⟩
  rcases hos u1 hf1.2.1 with rfl | rfl
  · have hv1 : v1 = bitC z .goB := by simpa [coreL, z] using hf1.1
    subst hv1
    have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf1).1
    have h1b := (canFire_imp_blocking hm hk hf1).2.1
    have hfB1 := hfB0.preserve h1a h1b hretA hgoB (fun i' b' hEq => by
      cases b' <;> simp [BitV.sym, BitV.swap] at hEq ⊢)
    have hos1 := onlySingles_after_fire hos h1a h1b hretA hgoB
    have hgoA1 := blockingMove_freed_core h1a h1b hgoB (by simp) (by simp)
    have hretA1 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .retA)) = Sum.inl (bitC z .goB) :=
      blockingMove_apply_left μ h1a h1b
    have hbsw1 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .bsw)) = Sum.inl (bitC z .a0) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), hbsw]
    have hb01 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .b0)) = Sum.inl (bitC z .e0) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), hb0]
    have hao01 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .ao0)) = Sum.inl (bitC z .retB) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), hao0]
    have ham1 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .am)) = Sum.inl (bitC z .bo0) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), ham]
    have he11 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .e1)) = Sum.inl (bitC z .bm0) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), he1]
    have ha11 : (blockingMove μ h1a h1b).val (Sum.inl (bitC z .a1)) = Sum.inl (bitC z .b1) := by
      rw [blockingMove_keep_core h1a h1b hretA hgoB (by simp) (by simp) (by simp), ha1]
    -- Step 2: goA → bsw (frees a0)
    refine isDead_of_step hm k hfB1.ne_target (fun μ2 hst2 => ?_)
    have hacc2 := hst2.isAcceptable_right; have hp2 := padsMatched_preserved hm hk hp1 hst2
    rw [kBlockingStep_iff_canFire hm hk hacc1 hp1] at hst2
    rcases hst2 with ⟨u2, v2, hf2, rfl⟩
    rcases hos1 u2 hf2.2.1 with rfl | rfl
    · have hv2 : v2 = bitC z .bsw := by simpa [coreL, z] using hf2.1
      subst hv2
      have h2a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf2).1
      have h2b := (canFire_imp_blocking hm hk hf2).2.1
      have hfB2 := hfB1.preserve h2a h2b hgoA1 hbsw1 (fun i' b' hEq => by
        cases b' <;> simp [BitV.sym, BitV.swap] at hEq ⊢)
      have hos2 := onlySingles_after_fire hos1 h2a h2b hgoA1 hbsw1
      have ha02 := blockingMove_freed_core h2a h2b hbsw1 (by simp) (by simp)
      have hgoA2 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .goA)) = Sum.inl (bitC z .bsw) :=
        blockingMove_apply_left _ h2a h2b
      have hb02 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .b0)) = Sum.inl (bitC z .e0) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), hb01]
      have hretA2 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .retA)) = Sum.inl (bitC z .goB) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), hretA1]
      have hao02 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .ao0)) = Sum.inl (bitC z .retB) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), hao01]
      have ham2 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .am)) = Sum.inl (bitC z .bo0) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), ham1]
      have he12 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .e1)) = Sum.inl (bitC z .bm0) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), he11]
      have ha12 : (blockingMove _ h2a h2b).val (Sum.inl (bitC z .a1)) = Sum.inl (bitC z .b1) := by
        rw [blockingMove_keep_core h2a h2b hgoA1 hbsw1 (by simp) (by simp) (by simp), ha11]
      -- Step 3: a0 → b0 (frees e0)
      refine isDead_of_step hm k hfB2.ne_target (fun μ3 hst3 => ?_)
      have hacc3 := hst3.isAcceptable_right; have hp3 := padsMatched_preserved hm hk hp2 hst3
      rw [kBlockingStep_iff_canFire hm hk hacc2 hp2] at hst3
      rcases hst3 with ⟨u3, v3, hf3, rfl⟩
      rcases hos2 u3 hf3.2.1 with rfl | rfl
      · have hv3 : v3 = bitC z .b0 := by simpa [coreL, z] using hf3.1
        subst hv3
        have h3a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf3).1
        have h3b := (canFire_imp_blocking hm hk hf3).2.1
        have hfB3 := hfB2.preserve h3a h3b ha02 hb02 (fun i' b' hEq => by
          cases b' <;> simp [BitV.sym, BitV.swap] at hEq ⊢)
        have hos3 := onlySingles_after_fire hos2 h3a h3b ha02 hb02
        have he03 := blockingMove_freed_core h3a h3b hb02 (by simp) (by simp)
        have ha03 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .a0)) = Sum.inl (bitC z .b0) :=
          blockingMove_apply_left _ h3a h3b
        have hgoA3 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .goA)) = Sum.inl (bitC z .bsw) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), hgoA2]
        have hretA3 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .retA)) = Sum.inl (bitC z .goB) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), hretA2]
        have hao03 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .ao0)) = Sum.inl (bitC z .retB) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), hao02]
        have ham3 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .am)) = Sum.inl (bitC z .bo0) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), ham2]
        have he13 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .e1)) = Sum.inl (bitC z .bm0) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), he12]
        have ha13 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .a1)) = Sum.inl (bitC z .b1) := by
          rw [blockingMove_keep_core h3a h3b ha02 hb02 (by simp) (by simp) (by simp), ha12]
        have hbm13 : (blockingMove _ h3a h3b).val (Sum.inl (bitC z .bm1)) = Sum.inl (bitC z .ao1) := by
          rcases hfB3 with ⟨i', b', hEq, _, hao'⟩
          have : i' = z ∧ b' = true := by
            cases b' <;> simp [BitV.sym, BitV.swap] at hEq; exact ⟨hEq.symm, rfl⟩
          rcases this with ⟨rfl, rfl⟩
          exact match_symm (by simpa [BitV.sym, BitV.swap] using hao')
        -- Step 4: e0 → bm1 enters ClosedLock0.
        refine isDead_of_step hm k hfB3.ne_target (fun μ4 hst4 => ?_)
        have hacc4 := hst4.isAcceptable_right; have hp4 := padsMatched_preserved hm hk hp3 hst4
        rw [kBlockingStep_iff_canFire hm hk hacc3 hp3] at hst4
        rcases hst4 with ⟨u4, v4, hf4, rfl⟩
        rcases hos3 u4 hf4.2.1 with rfl | rfl
        · have hv4 : v4 = bitC z .bm1 := by simpa [coreL, z] using hf4.1
          subst hv4
          have h4a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf4).1
          have h4b := (canFire_imp_blocking hm hk hf4).2.1
          refine isDead_of_closedLock0 hm hk hacc4 hp4 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), hao03]
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), hretA3]
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), hgoA3]
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), ha03]
          · exact blockingMove_apply_left _ h4a h4b
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), ham3]
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), he13]
          · rw [blockingMove_keep_core h4a h4b he03 hbm13 (by simp) (by simp) (by simp), ha13]
        · exact False.elim (hfB3.not_canFire hm hf4)
      · exact False.elim (hfB2.not_canFire hm hf3)
    · exact False.elim (hfB1.not_canFire hm hf2)
  · exact False.elim (hfB0.not_canFire hm hf1)

end Roommates.Convergence.BipExp
