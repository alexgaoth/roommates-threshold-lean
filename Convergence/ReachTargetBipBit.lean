import Convergence.ReachTargetBipDefs

/-!
# Bipartite `k`-Stability Target Reachability: Bit & Gadget Macros

This module defines the parameterized base matching `baseMatch Φ env` (all wires paired,
`top` idle, each bit `b` in state `env b`, each lock slot internal on the active chain and
shifted on the inactive chain), the generic two-step `pair_hop` lemma, and the completeness
macros `bit_flip_from_bsw`, `bit_flip_go`, `lock_read`, `bar_pass`, and `top_finish`.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates.Convergence.ReachQBF

-- Section 1: Core Step Helpers & Generic Two-Step `pair_hop`

local instance decMemOfDecEq {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    Decidable (a ∈ l) := decListMem a l

@[simp] theorem qBipCore_H (Φ : QBF) (u : QCore Φ) : (qBipCore Φ).H u = qH Φ u := rfl
@[simp] theorem qBipCore_L (Φ : QBF) (u : QCore Φ) : (qBipCore Φ).L u = qL Φ u := rfl

/-- Directed core firing on `qBipCore Φ`. -/
abbrev qFire (Φ : QBF) (f : QCore Φ → QCore Φ) (u v : QCore Φ) : Prop :=
  CoreCanFire (qBipCore Φ) f u v

/-- One core step on `qBipCore Φ`. -/
abbrev QStep (Φ : QBF) (f f' : QCore Φ → QCore Φ) : Prop :=
  CoreStep (qBipCore Φ) f f'

/-- Reflexive-transitive core reachability on `qBipCore Φ`. -/
abbrev QReach (Φ : QBF) (f₀ f₁ : QCore Φ → QCore Φ) : Prop :=
  CoreReachable (qBipCore Φ) f₀ f₁

theorem qReach_refl (Φ : QBF) (f : QCore Φ → QCore Φ) : QReach Φ f f :=
  Relation.ReflTransGen.refl

theorem qReach_trans {Φ : QBF} {f₀ f₁ f₂ : QCore Φ → QCore Φ}
    (h1 : QReach Φ f₀ f₁) (h2 : QReach Φ f₁ f₂) : QReach Φ f₀ f₂ :=
  Relation.ReflTransGen.trans h1 h2

theorem qReach_step {Φ : QBF} {f : QCore Φ → QCore Φ} {u v : QCore Φ}
    (hf : qFire Φ f u v) : QReach Φ f (coreMoveFun f u v) :=
  Relation.ReflTransGen.single ⟨u, v, hf, rfl⟩

theorem qReach_step_of_eq {Φ : QBF} {f f' : QCore Φ → QCore Φ} {u v : QCore Φ}
    (hf : qFire Φ f u v) (heq : coreMoveFun f u v = f') : QReach Φ f f' :=
  heq ▸ qReach_step hf

/-- Unpair two vertices `u, v` from an involution `f`, leaving all other vertices unchanged. -/
def unpair {Φ : QBF} (f : QCore Φ → QCore Φ) (u v x : QCore Φ) : QCore Φ :=
  if x = u ∨ x = v then x else f x

@[simp] theorem unpair_left {Φ : QBF} (f : QCore Φ → QCore Φ) (u v : QCore Φ) :
    unpair f u v u = u := by simp [unpair]

@[simp] theorem unpair_right {Φ : QBF} (f : QCore Φ → QCore Φ) (u v : QCore Φ) :
    unpair f u v v = v := by simp [unpair]

theorem unpair_of_ne {Φ : QBF} (f : QCore Φ → QCore Φ) {u v x : QCore Φ}
    (hu : x ≠ u) (hv : x ≠ v) : unpair f u v x = f x := by
  simp [unpair, hu, hv]

theorem unpair_involutive {Φ : QBF} {f : QCore Φ → QCore Φ} (hinv : Function.Involutive f)
    {u v : QCore Φ} (huv : f u = v) : Function.Involutive (unpair f u v) := by
  have hvu : f v = u := by rw [← huv, hinv]
  intro x
  by_cases hx : x = u ∨ x = v
  · simp [unpair, hx]
  · push_neg at hx
    have h1 : f x ≠ u := fun h => hx.2 (by have := congrArg f h; rw [hinv] at this; exact this.trans huv)
    have h2 : f x ≠ v := fun h => hx.1 (by have := congrArg f h; rw [hinv] at this; exact this.trans hvu)
    simp [unpair, hx.1, hx.2, h1, h2, hinv x]

/-- Generic two-step pair hop: from `unpair f uB uA` across `uA → vB` to `unpair f vB vA`. -/
theorem pair_hop {Φ : QBF} {f : QCore Φ → QCore Φ} (hinv : Function.Involutive f)
    {uB uA vB vA : QCore Φ}
    (huL : uA ∈ qL Φ uB) (hvL : vA ∈ qL Φ vB) (he : vB ∈ qL Φ uA)
    (hfu : f uB = uA) (hfv : f vB = vA) (hne : uB ≠ vB)
    (hnotV : ¬ ((qH Φ vB).length = 2 ∧ (qL Φ vB).length = 2 ∧
      idxOfDec uA (qH Φ vB) = 1 ∧ idxOfDec vA (qL Φ vB) = 0))
    (hnotU : ¬ ((qH Φ uA).length = 2 ∧ (qL Φ uA).length = 2 ∧
      idxOfDec uB (qH Φ uA) = 1 ∧ idxOfDec vB (qL Φ uA) = 0)) :
    QReach Φ (unpair f uB uA) (unpair f vB vA) := by
  have hs1 : qSide Φ uB ≠ qSide Φ uA := qL_side_ne Φ huL
  have hs2 : qSide Φ uA ≠ qSide Φ vB := qL_side_ne Φ he
  have hs3 : qSide Φ vB ≠ qSide Φ vA := qL_side_ne Φ hvL
  have hs_uB_vB : qSide Φ uB = qSide Φ vB := by
    cases h1 : qSide Φ uB <;> cases h2 : qSide Φ uA <;> cases h3 : qSide Φ vB <;> simp_all
  have hs_uA_vA : qSide Φ uA = qSide Φ vA := by
    cases h1 : qSide Φ uA <;> cases h2 : qSide Φ vB <;> cases h3 : qSide Φ vA <;> simp_all
  have h_uB_uA : uB ≠ uA := fun h => hs1 (congrArg (qSide Φ) h)
  have h_vB_vA : vB ≠ vA := fun h => hs3 (congrArg (qSide Φ) h)
  have h_uA_vB : uA ≠ vB := fun h => hs2 (congrArg (qSide Φ) h)
  have h_uB_vA : uB ≠ vA := fun h => hs1 (by rw [congrArg (qSide Φ) h, ← hs_uA_vA])
  have h_uA_vA : uA ≠ vA := fun h => hne (hinv.injective (by rw [hfu, hfv, h]))
  have hfu' : f uA = uB := by rw [← hfu, hinv]
  have hfv' : f vA = vB := by rw [← hfv, hinv]
  set g0 := unpair f uB uA
  have hg0_vB : g0 vB = vA := by simp [g0, unpair, hne.symm, h_uA_vB.symm, hfv]
  have hf1 : qFire Φ g0 uA vB := ⟨he, unpair_right f uB uA, Or.inr ⟨vA, hvL, hg0_vB, hnotV⟩⟩
  set g1 := coreMoveFun g0 uA vB
  have hg1_uB : g1 uB = uB := by
    simp [g1, coreMoveFun, h_uB_uA, hne, g0, unpair_right, hg0_vB, h_uB_vA]
  have hg1_uA : g1 uA = vB := by simp [g1, coreMoveFun]
  have hf2 : qFire Φ g1 uB uA := ⟨huL, hg1_uB, Or.inr ⟨vB, he, hg1_uA, hnotU⟩⟩
  refine qReach_trans (qReach_step hf1) (qReach_step_of_eq hf2 ?_)
  funext x
  simp only [g0, coreMoveFun, unpair, hg0_vB, unpair_right, unpair_left]
  by_cases hx1 : x = uB
  · subst hx1; simp [hne, h_uB_vA, hfu]
  by_cases hx2 : x = uA
  · subst hx2; simp [h_uB_uA.symm, h_uA_vB, h_uA_vA, hfu']
  by_cases hx3 : x = vB
  · subst hx3; simp [hne.symm, h_uA_vB.symm, h_vB_vA]
  by_cases hx4 : x = vA
  · subst hx4; simp [h_uB_vA.symm, h_uA_vA.symm, h_vB_vA.symm]
  simp [hx1, hx2, hx3, hx4, h_uB_uA, hne]

-- Section 2: `ListNav` Split Lemmas & Parameterized `baseMatch Φ env`

theorem prevIn_append_cons {α : Type*} [DecidableEq α] {pre suf : List α} {x : α}
    (hnd : (pre ++ x :: suf).Nodup) : prevIn x (pre ++ x :: suf) = pre.getLast? := by
  induction pre with
  | nil =>
      exact ((head?_eq_some_iff_mem_prevIn_none hnd).mp rfl).2
  | cons a tl ih =>
      have hnd_tl : (tl ++ x :: suf).Nodup := (List.nodup_cons.mp hnd).2
      cases tl with
      | nil => simp [prevIn]
      | cons b tl' =>
          have hbx : b ≠ x := fun h => (List.nodup_cons.mp hnd_tl).1 (by simp [h])
          have ih' := ih hnd_tl
          simp only [List.cons_append, prevIn, hbx, ↓reduceIte] at ih' ⊢
          exact ih'

theorem nextIn_append_cons {α : Type*} [DecidableEq α] {pre suf : List α} {x : α}
    (hnd : (pre ++ x :: suf).Nodup) : nextIn x (pre ++ x :: suf) = suf.head? := by
  induction pre with
  | nil =>
      cases suf <;> simp [nextIn]
  | cons a tl ih =>
      have hnd_tl : (tl ++ x :: suf).Nodup := (List.nodup_cons.mp hnd).2
      have hne : a ≠ x := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      cases tl with
      | nil =>
          simp only [List.cons_append, List.nil_append, nextIn, hne, ↓reduceIte]
          cases suf <;> simp [nextIn]
      | cons b tl' =>
          simp only [List.cons_append, nextIn, hne, ↓reduceIte]
          exact ih hnd_tl

/-- Matching on bit `b`'s internal vertices in state `val : Bool`. -/
def bitVal (Φ : QBF) (b : BitId Φ) (val : Bool) : BitV → QCore Φ
  | .goB  => .bit b .goA
  | .goA  => .bit b .goB
  | .retB => .bit b .retA
  | .retA => .bit b .retB
  | .bsw  => .bit b (if val then .a1 else .a0)
  | .a0   => if val then chainHead Φ b false else .bit b .bsw
  | .a1   => if val then .bit b .bsw else chainHead Φ b true
  | .b0   => if val then chainTail Φ b false else .bit b .e0
  | .b1   => if val then .bit b .e1 else chainTail Φ b true
  | .e0   => if val then .bit b .bm1 else .bit b .b0
  | .e1   => if val then .bit b .b1 else .bit b .bm0
  | .bm0  => if val then .bit b .ao1 else .bit b .e1
  | .bm1  => if val then .bit b .e0 else .bit b .ao0
  | .am   => .bit b (if val then .bo1 else .bo0)
  | .bo0  => .bit b (if val then .ao0 else .am)
  | .bo1  => .bit b (if val then .am else .ao1)
  | .ao0  => .bit b (if val then .bo0 else .bm1)
  | .ao1  => .bit b (if val then .bm0 else .bo1)

/-- Matching on lock slot `lk` under bit assignment `env : BitId Φ → Bool`.
Active slots on the inactive chain (`lockPol lk ≠ env (var (lockVar lk))`) are shifted;
active slots on the active chain and inactive slots are paired internally. -/
def slotVal (Φ : QBF) (env : BitId Φ → Bool) (lk : LockId Φ) (s : Bool) : QCore Φ :=
  if lockActive Φ lk && (lockPol Φ lk != env (.var (lockVar Φ lk))) then
    if s then slotNext Φ lk else slotPrev Φ lk
  else
    .slot lk (!s)

/-- Full base matching `baseMatch Φ env`: all wires paired, `top` idle, bits by `bitVal`,
slots by `slotVal`. -/
def baseMatch (Φ : QBF) (env : BitId Φ → Bool) : QCore Φ → QCore Φ
  | .wire w s  => .wire w (!s)
  | .bit b x   => bitVal Φ b (env b) x
  | .slot lk s => slotVal Φ env lk s
  | .top .goB  => .top .goA
  | .top .goA  => .top .goB
  | .top .midA => .top .finB
  | .top .finB => .top .midA
  | .top .midB => .top .finA
  | .top .finA => .top .midB

theorem bitVal_false (Φ : QBF) (b : BitId Φ) (x : BitV) :
    bitVal Φ b false x = bitS0 Φ b x := by
  cases x <;> rfl

theorem slotVal_allFalse (Φ : QBF) (lk : LockId Φ) (s : Bool) :
    slotVal Φ (fun _ => false) lk s = slotS0 Φ lk s := by
  unfold slotVal slotS0; cases lockPol Φ lk <;> rfl

theorem startCore_eq_unpair_baseMatch (Φ : QBF) :
    startCore Φ = unpair (baseMatch Φ (fun _ => false)) (.wire (.ent 0) false) (.wire (.ent 0) true) := by
  funext u
  cases u with
  | wire w s =>
      simp only [startCore, unpair, baseMatch]
      by_cases hw : w = .ent 0
      · subst hw; cases s <;> simp
      · simp [hw]
  | bit b x => simp [startCore, unpair, baseMatch, bitVal_false]
  | slot lk s => simp [startCore, unpair, baseMatch, slotVal_allFalse]
  | top t => cases t <;> rfl

theorem baseMatch_involutive (Φ : QBF) (env : BitId Φ → Bool) :
    Function.Involutive (baseMatch Φ env) := by
  intro u
  cases u with
  | wire w s => simp [baseMatch]
  | top t => cases t <;> rfl
  | bit b x =>
      simp only [baseMatch]
      cases hval : env b
      · cases x with
        | a1 =>
            simp only [bitVal, Bool.false_eq_true, ↓reduceIte]
            cases b with
            | var v =>
                simp only [chainHead]
                cases hh : (slotList Φ v true).head? with
                | none =>
                    have hnil : slotList Φ v true = [] := List.head?_eq_none_iff.mp hh
                    simp [hval, chainTail, hnil]
                | some lk =>
                    have ⟨hmem, hprev⟩ :=
                      (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ v true)).mp hh
                    have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v true lk).mp hmem
                    simp [slotVal, ha, hp, hv, hval, slotPrev, hprev]
            | lkE _ | lkC _ | bar => simp [chainHead, hval, chainTail]
        | b1 =>
            simp only [bitVal, Bool.false_eq_true, ↓reduceIte]
            cases b with
            | var v =>
                simp only [chainTail]
                cases hl : (slotList Φ v true).getLast? with
                | none =>
                    have hnil : slotList Φ v true = [] := List.getLast?_eq_none_iff.mp hl
                    simp [hval, chainHead, hnil]
                | some lk =>
                    have ⟨hmem, hnext⟩ :=
                      (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ v true)).mp hl
                    have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v true lk).mp hmem
                    simp [slotVal, ha, hp, hv, hval, slotNext, hnext]
            | lkE _ | lkC _ | bar => simp [chainTail, hval, chainHead]
        | _ => simp [bitVal, hval]
      · cases x with
        | a0 =>
            simp only [bitVal, ↓reduceIte]
            cases b with
            | var v =>
                simp only [chainHead]
                cases hh : (slotList Φ v false).head? with
                | none =>
                    have hnil : slotList Φ v false = [] := List.head?_eq_none_iff.mp hh
                    simp [hval, chainTail, hnil]
                | some lk =>
                    have ⟨hmem, hprev⟩ :=
                      (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ v false)).mp hh
                    have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v false lk).mp hmem
                    simp [slotVal, ha, hp, hv, hval, slotPrev, hprev]
            | lkE _ | lkC _ | bar => simp [chainHead, hval, chainTail]
        | b0 =>
            simp only [bitVal, ↓reduceIte]
            cases b with
            | var v =>
                simp only [chainTail]
                cases hl : (slotList Φ v false).getLast? with
                | none =>
                    have hnil : slotList Φ v false = [] := List.getLast?_eq_none_iff.mp hl
                    simp [hval, chainHead, hnil]
                | some lk =>
                    have ⟨hmem, hnext⟩ :=
                      (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ v false)).mp hl
                    have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v false lk).mp hmem
                    simp [slotVal, ha, hp, hv, hval, slotNext, hnext]
            | lkE _ | lkC _ | bar => simp [chainTail, hval, chainHead]
        | _ => simp [bitVal, hval]
  | slot lk s =>
      simp only [baseMatch]; unfold slotVal
      by_cases hap : (lockActive Φ lk && (lockPol Φ lk != env (.var (lockVar Φ lk)))) = true
      · simp only [hap, ↓reduceIte]
        have ha : lockActive Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.1
        have hne : (lockPol Φ lk != env (.var (lockVar Φ lk))) = true :=
          (Bool.and_eq_true _ _).mp hap |>.2
        have hmem : lk ∈ slotList Φ (lockVar Φ lk) (lockPol Φ lk) :=
          (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk).mpr ⟨ha, rfl, rfl⟩
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, slotPrev]
          cases hpr : prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
          | none =>
              have hh := (head?_eq_some_iff_mem_prevIn_none
                (slotList_nodup Φ (lockVar Φ lk) (lockPol Φ lk))).mpr ⟨hmem, hpr⟩
              cases hp : lockPol Φ lk <;> simp_all [bitVal, chainHead]
          | some lk' =>
              have hmem' := prevIn_mem_left hpr
              have ⟨ha', hv', hp'⟩ :=
                (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
              have hn' := (nextIn_eq_some_iff_prevIn_eq_some
                (slotList_nodup Φ (lockVar Φ lk) (lockPol Φ lk))).mpr hpr
              simp [ha', hv', hp', hne, slotNext, hn']
        · simp only [↓reduceIte, slotNext]
          cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
          | none =>
              have hl := (getLast?_eq_some_iff_mem_nextIn_none
                (slotList_nodup Φ (lockVar Φ lk) (lockPol Φ lk))).mpr ⟨hmem, hn⟩
              cases hp : lockPol Φ lk <;> simp_all [bitVal, chainTail]
          | some lk' =>
              have hmem' := nextIn_mem_right hn
              have ⟨ha', hv', hp'⟩ :=
                (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
              have hpr' := (nextIn_eq_some_iff_prevIn_eq_some
                (slotList_nodup Φ (lockVar Φ lk) (lockPol Φ lk))).mp hn
              simp [ha', hv', hp', hne, slotPrev, hpr']
      · simp [hap]


-- Section 3: Chain Shift and Unshift Macros (Uniform for All `BitId` and `pol`)

/-- Slot list on chain `pol` of bit `b` (`slotList Φ v pol` for `var v`, empty otherwise). -/
def bitSlotList (Φ : QBF) : BitId Φ → Bool → List (LockId Φ)
  | .var v, pol => slotList Φ v pol
  | _, _ => []

theorem bitSlotList_nodup (Φ : QBF) (b : BitId Φ) (pol : Bool) : (bitSlotList Φ b pol).Nodup := by
  cases b <;> simp [bitSlotList, slotList_nodup]

theorem mem_bitSlotList_iff (Φ : QBF) (b : BitId Φ) (pol : Bool) (lk : LockId Φ) :
    lk ∈ bitSlotList Φ b pol ↔
      lockActive Φ lk = true ∧ b = .var (lockVar Φ lk) ∧ lockPol Φ lk = pol := by
  cases b with
  | var v =>
      simp only [bitSlotList, mem_slotList_iff, BitId.var.injEq]
      exact ⟨fun ⟨a, b, c⟩ => ⟨a, b.symm, c⟩, fun ⟨a, b, c⟩ => ⟨a, b.symm, c⟩⟩
  | lkE _ | lkC _ | bar => simp [bitSlotList]

theorem chainHead_eq_bitSlotList (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    chainHead Φ b pol = match (bitSlotList Φ b pol).head? with
      | some lk => .slot lk false
      | none => .bit b (if pol then .b1 else .b0) := by
  cases b <;> rfl

theorem chainTail_eq_bitSlotList (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    chainTail Φ b pol = match (bitSlotList Φ b pol).getLast? with
      | some lk => .slot lk true
      | none => .bit b (if pol then .a1 else .a0) := by
  cases b <;> rfl

/-- Current frontier vertex during forward chain shift after prefix `pre`. -/
def fwdCur {Φ : QBF} (b : BitId Φ) (pol : Bool) (pre : List (LockId Φ)) : QCore Φ :=
  match pre.getLast? with
  | some t => .slot t true
  | none => .bit b (if pol then .a1 else .a0)

/-- Intermediate matching during forward shift of chain `(b, pol)` after shifting prefix `pre`. -/
def fwdState {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (pre : List (LockId Φ)) (x : QCore Φ) : QCore Φ :=
  match pre.head?, pre.getLast? with
  | none, _ => f₀ x
  | some h, some t =>
      if x = .bit b (if pol then .a1 else .a0) then .slot h false
      else match x with
        | .slot lk false => if lk ∈ pre then slotPrev Φ lk else f₀ x
        | .slot lk true  => if lk ∈ pre then (if lk = t then .slot lk true else slotNext Φ lk) else f₀ x
        | _ => f₀ x
  | some _, none => f₀ x

theorem fwdState_nil {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool) :
    fwdState f₀ b pol [] = f₀ := by
  funext x; rfl

/-- Forward-shift the remaining suffix `suf` of `bitSlotList Φ b pol = pre ++ suf`. -/
theorem fwdShift_suf {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (haS : f₀ (.bit b (if pol then .a1 else .a0)) = .bit b (if pol then .a1 else .a0))
    (hslot : ∀ lk ∈ bitSlotList Φ b pol, f₀ (.slot lk false) = .slot lk true) :
    ∀ (pre suf : List (LockId Φ)), bitSlotList Φ b pol = pre ++ suf →
      QReach Φ (fwdState f₀ b pol pre) (fwdState f₀ b pol (pre ++ suf)) := by
  intro pre suf
  induction suf generalizing pre with
  | nil => intro _; simp [qReach_refl]
  | cons lk suf' ih =>
      intro hsplit
      have hnd : (pre ++ lk :: suf').Nodup := hsplit ▸ bitSlotList_nodup Φ b pol
      have hlk_mem : lk ∈ bitSlotList Φ b pol := by rw [hsplit]; simp
      have ⟨hlk_act, hb_eq, hlk_pol⟩ := (mem_bitSlotList_iff Φ b pol lk).mp hlk_mem
      have hlk_not_pre : lk ∉ pre := by
        intro hmem
        have hdisj := (List.nodup_append.mp hnd).2.2 lk hmem lk (by simp)
        exact hdisj rfl
      have hprev_lk : slotPrev Φ lk = fwdCur b pol pre := by
        unfold slotPrev fwdCur
        have hls : slotList Φ (lockVar Φ lk) (lockPol Φ lk) = pre ++ lk :: suf' := by
          rw [hlk_pol, ← hsplit]; subst hb_eq; rfl
        rw [hls, prevIn_append_cons (hls ▸ hnd)]
        cases pre.getLast? with
        | none => subst hb_eq; simp [hlk_pol]
        | some t => rfl
      have hmemL : .slot lk false ∈ qL Φ (fwdCur b pol pre) := by
        cases hlast : pre.getLast? with
        | none =>
            have hpre_nil : pre = [] := List.getLast?_eq_none_iff.mp hlast
            subst hpre_nil
            simp only [fwdCur, hlast]
            have hch : chainHead Φ b pol = .slot lk false := by
              rw [chainHead_eq_bitSlotList, hsplit]; rfl
            cases pol <;> simp [qL, hch]
        | some t =>
            simp only [fwdCur, hlast]
            have ⟨pre', hpre_eq⟩ := List.getLast?_eq_some_iff.mp hlast
            have ht_mem : t ∈ bitSlotList Φ b pol := by rw [hsplit, hpre_eq]; simp
            have ⟨ht_act, _, ht_pol⟩ := (mem_bitSlotList_iff Φ b pol t).mp ht_mem
            have hnext_t : slotNext Φ t = .slot lk false := by
              unfold slotNext
              have hls : slotList Φ (lockVar Φ t) (lockPol Φ t) = pre' ++ t :: (lk :: suf') := by
                have hv_eq : lockVar Φ t = lockVar Φ lk := by
                  have h1 := ((mem_bitSlotList_iff Φ b pol t).mp ht_mem).2.1
                  rw [hb_eq] at h1; exact BitId.var.inj h1.symm
                rw [hv_eq, ht_pol]
                change bitSlotList Φ (.var (lockVar Φ lk)) pol = _
                rw [← hb_eq, hsplit, hpre_eq]; simp
              have hnd' : (pre' ++ t :: (lk :: suf')).Nodup := by
                rw [hpre_eq] at hnd; simpa [List.append_assoc] using hnd
              rw [hls, nextIn_append_cons hnd']; rfl
            simp [qL, ht_act, hnext_t]
      have hf_cur : fwdState f₀ b pol pre (fwdCur b pol pre) = fwdCur b pol pre := by
        cases hpre : pre with
        | nil => simp [fwdState, fwdCur, haS]
        | cons h tl =>
            have hne_nil : (h :: tl) ≠ [] := by simp
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
            have ht_mem : t ∈ h :: tl := List.mem_of_getLast? ht
            simp [fwdState, fwdCur, ht, ht_mem]
      have hf_lk : fwdState f₀ b pol pre (.slot lk false) = .slot lk true := by
        have h0 := hslot lk hlk_mem
        cases hpre : pre with
        | nil => simp [fwdState, h0]
        | cons h tl =>
            have hne_nil : (h :: tl) ≠ [] := by simp
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
            have hlk_not : lk ∉ h :: tl := hpre ▸ hlk_not_pre
            simp [fwdState, ht, hlk_not, h0]
      have hfire : qFire Φ (fwdState f₀ b pol pre) (fwdCur b pol pre) (.slot lk false) := by
        refine ⟨hmemL, hf_cur, Or.inr ⟨.slot lk true, by simp [qL], hf_lk, ?_⟩⟩
        simp [qL]
      have hstep_eq : coreMoveFun (fwdState f₀ b pol pre) (fwdCur b pol pre) (.slot lk false) =
          fwdState f₀ b pol (pre ++ [lk]) := by
        funext x
        have hcur_ne_lkF : fwdCur b pol pre ≠ .slot lk false := by
          unfold fwdCur; cases pre.getLast? <;> simp
        have hcur_ne_lkT : fwdCur b pol pre ≠ .slot lk true := by
          unfold fwdCur
          cases hlast : pre.getLast? with
          | none => simp
          | some t =>
              simp only [ne_eq, QCore.slot.injEq, and_true]
              intro hEq; subst hEq; exact hlk_not_pre (List.mem_of_getLast? hlast)
        simp only [coreMoveFun, hf_cur, hf_lk]
        cases hpre : pre with
        | nil =>
            have hcur_eq : fwdCur b pol [] = .bit b (if pol then .a1 else .a0) := rfl
            simp only [hcur_eq, List.nil_append, fwdState, List.head?_cons, List.getLast?_singleton,
              List.mem_singleton]
            by_cases hx1 : x = .bit b (if pol then .a1 else .a0)
            · subst hx1; simp
            by_cases hx2 : x = .slot lk false
            · subst hx2; simp [hprev_lk, hpre, fwdCur]
            by_cases hx3 : x = .slot lk true
            · subst hx3; simp
            cases x with
            | slot lk' s =>
                cases s
                · have hne' : lk' ≠ lk := fun h => hx2 (by simp [h])
                  simp [hx1, hx2, hx3, hne']
                · have hne' : lk' ≠ lk := fun h => hx3 (by simp [h])
                  simp [hx1, hx2, hx3, hne']
            | _ => simp [hx1, hx2, hx3]
        | cons h tl =>
            have hne_nil : (h :: tl) ≠ [] := by simp
            obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
            have ht_mem : t ∈ h :: tl := List.mem_of_getLast? ht
            have hlk_not : lk ∉ h :: tl := hpre ▸ hlk_not_pre
            have ht_ne_lk : t ≠ lk := fun hEq => hlk_not (hEq ▸ ht_mem)
            have hcur_eq : fwdCur b pol (h :: tl) = .slot t true := by simp [fwdCur, ht]
            have hnext_t : slotNext Φ t = .slot lk false := by
              have ⟨pre', hpre_eq⟩ := List.getLast?_eq_some_iff.mp ht
              have ht_bmem : t ∈ bitSlotList Φ b pol := by rw [hsplit, hpre, hpre_eq]; simp
              have ⟨_, _, ht_pol⟩ := (mem_bitSlotList_iff Φ b pol t).mp ht_bmem
              unfold slotNext
              have hv_eq : lockVar Φ t = lockVar Φ lk := by
                have h1 := ((mem_bitSlotList_iff Φ b pol t).mp ht_bmem).2.1
                rw [hb_eq] at h1; exact BitId.var.inj h1.symm
              have hls : slotList Φ (lockVar Φ t) (lockPol Φ t) = pre' ++ t :: (lk :: suf') := by
                rw [hv_eq, ht_pol]
                change bitSlotList Φ (.var (lockVar Φ lk)) pol = _
                rw [← hb_eq, hsplit, hpre, hpre_eq]; simp
              have hnd' : (pre' ++ t :: (lk :: suf')).Nodup := by
                rw [hpre, hpre_eq] at hnd; simpa [List.append_assoc] using hnd
              rw [hls, nextIn_append_cons hnd']; rfl
            have hgl_app : (h :: (tl ++ [lk])).getLast? = some lk := by
              rw [← List.cons_append]; exact List.getLast?_concat
            have ht_mem_app : t ∈ h :: (tl ++ [lk]) := by
              rcases List.mem_cons.mp ht_mem with rfl | htl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem h (List.mem_append_left [lk] htl)
            simp only [hcur_eq, List.cons_append, fwdState, List.head?_cons, ht, hgl_app]
            by_cases hx1 : x = .slot t true
            · subst hx1
              have hne_a : QCore.slot t true ≠ .bit b (if pol then .a1 else .a0) := by simp
              simp [hne_a, ht_mem_app, ht_ne_lk, hnext_t]
            by_cases hx2 : x = .slot lk false
            · subst hx2
              have hne_a : QCore.slot lk false ≠ .bit b (if pol then .a1 else .a0) := by simp
              have hprev' : slotPrev Φ lk = .slot t true := by rw [hprev_lk, hpre, hcur_eq]
              simp [hne_a, hprev']
            by_cases hx3 : x = .slot lk true
            · subst hx3
              have hne_a : QCore.slot lk true ≠ .bit b (if pol then .a1 else .a0) := by simp
              simp [hne_a, ht_ne_lk.symm]
            by_cases hxA : x = .bit b (if pol then .a1 else .a0)
            · subst hxA; simp
            cases x with
            | slot lk' s =>
                cases s
                · have hne' : lk' ≠ lk := fun h => hx2 (by simp [h])
                  simp [hx1, hx2, hx3, hxA, hne']
                · have hne1 : lk' ≠ t := fun h => hx1 (by simp [h])
                  have hne2 : lk' ≠ lk := fun h => hx3 (by simp [h])
                  simp [hx1, hx2, hx3, hxA, hne1, hne2]
            | _ => simp [hx1, hx2, hx3, hxA]
      have ih' := ih (pre ++ [lk]) (by simpa [List.append_assoc] using hsplit)
      simpa [List.append_assoc] using qReach_trans (qReach_step_of_eq hfire hstep_eq) ih'

/-- Complete forward shift of chain `(b, pol)` from internal (`a_pol` single, `b_pol ↔ e_pol`)
to shifted (`a_pol ↔ chainHead`, slots shifted, `b_pol ↔ chainTail`, `e_pol` single). -/
theorem shift_chain {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (haS : f₀ (.bit b (if pol then .a1 else .a0)) = .bit b (if pol then .a1 else .a0))
    (hbE : f₀ (.bit b (if pol then .b1 else .b0)) = .bit b (if pol then .e1 else .e0))
    (hslot : ∀ lk ∈ bitSlotList Φ b pol, f₀ (.slot lk false) = .slot lk true) :
    QReach Φ f₀ (fun x =>
      if x = .bit b (if pol then .a1 else .a0) then chainHead Φ b pol
      else if x = .bit b (if pol then .b1 else .b0) then chainTail Φ b pol
      else if x = .bit b (if pol then .e1 else .e0) then .bit b (if pol then .e1 else .e0)
      else match x with
        | .slot lk false => if lk ∈ bitSlotList Φ b pol then slotPrev Φ lk else f₀ x
        | .slot lk true  => if lk ∈ bitSlotList Φ b pol then slotNext Φ lk else f₀ x
        | _ => f₀ x) := by
  set L := bitSlotList Φ b pol
  have h1 : QReach Φ f₀ (fwdState f₀ b pol L) := by
    have := fwdShift_suf f₀ b pol haS hslot [] L (by simp [L])
    simpa [fwdState_nil] using this
  have hcur_eq : fwdCur b pol L = chainTail Φ b pol := by
    simp [fwdCur, chainTail_eq_bitSlotList, L]
  have hf_cur : fwdState f₀ b pol L (chainTail Φ b pol) = chainTail Φ b pol := by
    rw [← hcur_eq]
    cases hL : L with
    | nil => simp [fwdState, fwdCur, haS]
    | cons h tl =>
        have hne_nil : (h :: tl) ≠ [] := by simp
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
        have ht_mem : t ∈ h :: tl := List.mem_of_getLast? ht
        simp [fwdState, fwdCur, ht, ht_mem]
  have hf_b : fwdState f₀ b pol L (.bit b (if pol then .b1 else .b0)) =
      .bit b (if pol then .e1 else .e0) := by
    cases hL : L with
    | nil => simp [fwdState, hbE]
    | cons h tl =>
        have hne_nil : (h :: tl) ≠ [] := by simp
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
        cases pol <;> (simp only [fwdState, List.head?_cons, ht, QCore.bit.injEq,
          reduceCtorEq, and_false, ↓reduceIte]; exact hbE)
  have hmemL : .bit b (if pol then .b1 else .b0) ∈ qL Φ (chainTail Φ b pol) := by
    cases hlast : L.getLast? with
    | none =>
        have hnil : L = [] := List.getLast?_eq_none_iff.mp hlast
        have hnil' : bitSlotList Φ b pol = [] := hnil
        have hch : chainHead Φ b pol = .bit b (if pol then .b1 else .b0) := by
          rw [chainHead_eq_bitSlotList, hnil']; rfl
        have hct : chainTail Φ b pol = .bit b (if pol then .a1 else .a0) := by
          rw [chainTail_eq_bitSlotList, hnil']; rfl
        rw [hct]; cases pol <;> simp [qL, hch]
    | some t =>
        have hlast' : (bitSlotList Φ b pol).getLast? = some t := hlast
        have hct : chainTail Φ b pol = .slot t true := by
          rw [chainTail_eq_bitSlotList, hlast']
        have ⟨hmem, hnext⟩ := (getLast?_eq_some_iff_mem_nextIn_none (bitSlotList_nodup Φ b pol)).mp hlast
        have ⟨ht_act, hb_eq, ht_pol⟩ := (mem_bitSlotList_iff Φ b pol t).mp hmem
        have hsn : slotNext Φ t = .bit b (if pol then .b1 else .b0) := by
          unfold slotNext
          have hls : slotList Φ (lockVar Φ t) (lockPol Φ t) = L := by
            rw [ht_pol]; subst hb_eq; rfl
          rw [hls, hnext]; subst hb_eq; simp [ht_pol]
        rw [hct]; simp [qL, ht_act, hsn]
  have hfire : qFire Φ (fwdState f₀ b pol L) (chainTail Φ b pol)
      (.bit b (if pol then .b1 else .b0)) := by
    refine ⟨hmemL, hf_cur, Or.inr ⟨.bit b (if pol then .e1 else .e0),
      by cases pol <;> simp [qL], hf_b, by cases pol <;> simp [qL]⟩⟩
  refine qReach_trans h1 (qReach_step_of_eq hfire ?_)
  funext x
  simp only [coreMoveFun, hf_cur, hf_b]
  cases hL : L with
  | nil =>
      have hL' : bitSlotList Φ b pol = [] := hL
      have hch : chainHead Φ b pol = .bit b (if pol then .b1 else .b0) := by
        rw [chainHead_eq_bitSlotList, hL']; rfl
      have hct : chainTail Φ b pol = .bit b (if pol then .a1 else .a0) := by
        rw [chainTail_eq_bitSlotList, hL']; rfl
      simp only [hch, hct, fwdState, List.head?_nil, List.getLast?_nil, List.not_mem_nil, ↓reduceIte]
      by_cases hx1 : x = .bit b (if pol then .a1 else .a0)
      · subst hx1; cases pol <;> simp
      by_cases hx2 : x = .bit b (if pol then .b1 else .b0)
      · subst hx2; cases pol <;> simp
      by_cases hx3 : x = .bit b (if pol then .e1 else .e0)
      · subst hx3; cases pol <;> simp
      cases x with
      | slot lk s => cases s <;> simp [hx1, hx2, hx3]
      | _ => simp [hx1, hx2, hx3]
  | cons h tl =>
      have hL' : bitSlotList Φ b pol = h :: tl := hL
      have hne_nil : (h :: tl) ≠ [] := by simp
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_nil)
      have hch : chainHead Φ b pol = .slot h false := by
        rw [chainHead_eq_bitSlotList, hL']; rfl
      have hct : chainTail Φ b pol = .slot t true := by
        rw [chainTail_eq_bitSlotList, hL', ht]
      have ht_mem : t ∈ h :: tl := List.mem_of_getLast? ht
      have hsn_t : slotNext Φ t = .bit b (if pol then .b1 else .b0) := by
        have hlast : L.getLast? = some t := by rw [hL]; exact ht
        have ⟨hmem, hnext⟩ := (getLast?_eq_some_iff_mem_nextIn_none (bitSlotList_nodup Φ b pol)).mp hlast
        have ⟨_, hb_eq, ht_pol⟩ := (mem_bitSlotList_iff Φ b pol t).mp hmem
        unfold slotNext
        have hls : slotList Φ (lockVar Φ t) (lockPol Φ t) = L := by
          rw [ht_pol]; subst hb_eq; rfl
        rw [hls, hnext]; subst hb_eq; simp [ht_pol]
      simp only [hch, hct, fwdState, List.head?_cons, ht]
      by_cases hx1 : x = .slot t true
      · subst hx1; cases pol <;> simp [ht_mem, hsn_t]
      by_cases hx2 : x = .bit b (if pol then .b1 else .b0)
      · subst hx2; cases pol <;> simp
      by_cases hx3 : x = .bit b (if pol then .e1 else .e0)
      · subst hx3; cases pol <;> simp
      by_cases hxA : x = .bit b (if pol then .a1 else .a0)
      · subst hxA; cases pol <;> simp
      cases x with
      | slot lk s =>
          cases s
          · simp [hx1, hx2, hx3, hxA]
          · have hne_t : lk ≠ t := fun hEq => hx1 (by simp [hEq])
            simp [hx1, hx2, hx3, hxA, hne_t]
      | _ => simp [hx1, hx2, hx3, hxA]

/-- Current frontier vertex during chain unshift with remaining shifted suffix `suf`. -/
def unshCur {Φ : QBF} (b : BitId Φ) (pol : Bool) (suf : List (LockId Φ)) : QCore Φ :=
  match suf.head? with
  | some lk => .slot lk false
  | none => .bit b (if pol then .b1 else .b0)

/-- Intermediate matching during chain unshift (`bsw ↔ a_pol`, `pre` internal, `unshCur` single). -/
def unshState {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (pre suf : List (LockId Φ)) (x : QCore Φ) : QCore Φ :=
  if x = .bit b .bsw then .bit b (if pol then .a1 else .a0)
  else if x = .bit b (if pol then .a1 else .a0) then .bit b .bsw
  else if x = unshCur b pol suf then x
  else match x with
    | .slot lk s => if lk ∈ pre then .slot lk (!s) else f₀ x
    | _ => f₀ x

/-- Unshift remaining suffix `suf` of `bitSlotList Φ b pol = pre ++ suf`. -/
theorem unshift_suf {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (hslot : ∀ lk ∈ bitSlotList Φ b pol, f₀ (.slot lk true) = slotNext Φ lk) :
    ∀ (pre suf : List (LockId Φ)), bitSlotList Φ b pol = pre ++ suf →
      QReach Φ (unshState f₀ b pol pre suf) (unshState f₀ b pol (pre ++ suf) []) := by
  intro pre suf
  induction suf generalizing pre with
  | nil => intro _; simp [qReach_refl]
  | cons lk suf' ih =>
      intro hsplit
      have hnd : (pre ++ lk :: suf').Nodup := hsplit ▸ bitSlotList_nodup Φ b pol
      have hlk_mem : lk ∈ bitSlotList Φ b pol := by rw [hsplit]; simp
      have ⟨_, hb_eq, hlk_pol⟩ := (mem_bitSlotList_iff Φ b pol lk).mp hlk_mem
      have hlk_not_pre : lk ∉ pre := by
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 lk hmem lk (by simp) rfl
      have hnext_lk : slotNext Φ lk = unshCur b pol suf' := by
        unfold slotNext unshCur
        have hls : slotList Φ (lockVar Φ lk) (lockPol Φ lk) = pre ++ lk :: suf' := by
          rw [hlk_pol, ← hsplit]; subst hb_eq; rfl
        rw [hls, nextIn_append_cons (hls ▸ hnd)]
        cases suf'.head? with
        | none => subst hb_eq; simp [hlk_pol]
        | some lk' => rfl
      have hf_F : unshState f₀ b pol pre (lk :: suf') (.slot lk false) = .slot lk false := by
        simp [unshState, unshCur]
      have hf_T : unshState f₀ b pol pre (lk :: suf') (.slot lk true) = unshCur b pol suf' := by
        simp [unshState, unshCur, hlk_not_pre, hslot lk hlk_mem, hnext_lk]
      have hmemL_T : unshCur b pol suf' ∈ qL Φ (.slot lk true) := by
        have ⟨hlk_act, _, _⟩ := (mem_bitSlotList_iff Φ b pol lk).mp hlk_mem
        rw [← hnext_lk]; simp [qL, hlk_act]
      have hfire : qFire Φ (unshState f₀ b pol pre (lk :: suf')) (.slot lk false) (.slot lk true) := by
        refine ⟨by simp [qL], hf_F, Or.inr ⟨unshCur b pol suf', hmemL_T, hf_T, ?_⟩⟩
        simp [qH]
      have hstep_eq : coreMoveFun (unshState f₀ b pol pre (lk :: suf')) (.slot lk false) (.slot lk true) =
          unshState f₀ b pol (pre ++ [lk]) suf' := by
        funext x
        simp only [coreMoveFun, hf_F, hf_T]
        have hcur'_ne_bsw : unshCur b pol suf' ≠ .bit b .bsw := by
          unfold unshCur; cases suf'.head? <;> cases pol <;> simp
        have hcur'_ne_a : unshCur b pol suf' ≠ .bit b (if pol then .a1 else .a0) := by
          unfold unshCur; cases suf'.head? <;> cases pol <;> simp
        have hcur'_ne_lkF : unshCur b pol suf' ≠ .slot lk false := by
          unfold unshCur
          cases hhd : suf'.head? with
          | none => simp
          | some lk' =>
              simp only [ne_eq, QCore.slot.injEq, and_true]
              intro hEq
              have hmem' : lk ∈ suf' := hEq ▸ List.mem_of_head? hhd
              have hnd2 := (List.nodup_append.mp hnd).2.1
              exact (List.nodup_cons.mp hnd2).1 hmem'
        have hcur'_ne_lkT : unshCur b pol suf' ≠ .slot lk true := by
          unfold unshCur; cases suf'.head? <;> simp
        by_cases hx1 : x = .slot lk false
        · subst hx1; simp [unshState, hcur'_ne_lkF.symm]
        by_cases hx2 : x = .slot lk true
        · subst hx2; simp [unshState, hcur'_ne_lkT.symm]
        by_cases hx3 : x = unshCur b pol suf'
        · subst hx3; simp [unshState, hcur'_ne_bsw, hcur'_ne_a, hcur'_ne_lkF, hcur'_ne_lkT]
        by_cases hxBsw : x = .bit b .bsw
        · subst hxBsw; simp [unshState, hcur'_ne_bsw.symm]
        by_cases hxA : x = .bit b (if pol then .a1 else .a0)
        · subst hxA; simp [unshState, hx3]
        cases x with
        | slot lk' s =>
            have hne' : lk' ≠ lk := by
              intro hEq; subst hEq; cases s
              · exact hx1 rfl
              · exact hx2 rfl
            simp [unshState, unshCur, hx1, hx2, hxBsw, hxA, hne']
        | _ => simp [unshState, unshCur, hx1, hx2, hxBsw, hxA]
      have ih' := ih (pre ++ [lk]) (by simpa [List.append_assoc] using hsplit)
      simpa [List.append_assoc] using qReach_trans (qReach_step_of_eq hfire hstep_eq) ih'

/-- Complete unshift of chain `(b, pol)` from shifted (`bsw` single, `a_pol ↔ chainHead`,
slots shifted) to internal (`bsw ↔ a_pol`, slots internal, `b_pol` single). -/
theorem unshift_chain {Φ : QBF} (f₀ : QCore Φ → QCore Φ) (b : BitId Φ) (pol : Bool)
    (hbswS : f₀ (.bit b .bsw) = .bit b .bsw)
    (haH : f₀ (.bit b (if pol then .a1 else .a0)) = chainHead Φ b pol)
    (hslot : ∀ lk ∈ bitSlotList Φ b pol, f₀ (.slot lk true) = slotNext Φ lk) :
    QReach Φ f₀ (fun x =>
      if x = .bit b .bsw then .bit b (if pol then .a1 else .a0)
      else if x = .bit b (if pol then .a1 else .a0) then .bit b .bsw
      else if x = .bit b (if pol then .b1 else .b0) then .bit b (if pol then .b1 else .b0)
      else match x with
        | .slot lk s => if lk ∈ bitSlotList Φ b pol then .slot lk (!s) else f₀ x
        | _ => f₀ x) := by
  set L := bitSlotList Φ b pol
  have hcur0 : unshCur b pol L = chainHead Φ b pol := by
    simp [unshCur, chainHead_eq_bitSlotList, L]
  have hfire0 : qFire Φ f₀ (.bit b .bsw) (.bit b (if pol then .a1 else .a0)) := by
    refine ⟨by cases pol <;> simp [qL], hbswS,
      Or.inr ⟨chainHead Φ b pol, by cases pol <;> simp [qL], haH, by cases pol <;> simp [qL]⟩⟩
  have hstep0 : coreMoveFun f₀ (.bit b .bsw) (.bit b (if pol then .a1 else .a0)) =
      unshState f₀ b pol [] L := by
    funext x
    simp only [coreMoveFun, hbswS, haH, unshState, hcur0, List.not_mem_nil, ↓reduceIte]
    have hch_ne_bsw : chainHead Φ b pol ≠ .bit b .bsw := by
      rw [chainHead_eq_bitSlotList]; cases L.head? <;> cases pol <;> simp
    have hch_ne_a : chainHead Φ b pol ≠ .bit b (if pol then .a1 else .a0) := by
      rw [chainHead_eq_bitSlotList]; cases L.head? <;> cases pol <;> simp
    by_cases hx1 : x = .bit b .bsw
    · subst hx1; simp
    by_cases hx2 : x = .bit b (if pol then .a1 else .a0)
    · subst hx2; cases pol <;> simp
    by_cases hx3 : x = chainHead Φ b pol
    · subst hx3; simp [hch_ne_bsw, hch_ne_a]
    cases x <;> simp [hx1, hx2, hx3]
  have h2 := unshift_suf f₀ b pol hslot [] L (by simp [L])
  have hfinal : unshState f₀ b pol ([] ++ L) [] =
      (fun x =>
        if x = .bit b .bsw then .bit b (if pol then .a1 else .a0)
        else if x = .bit b (if pol then .a1 else .a0) then .bit b .bsw
        else if x = .bit b (if pol then .b1 else .b0) then .bit b (if pol then .b1 else .b0)
        else match x with
          | .slot lk s => if lk ∈ L then .slot lk (!s) else f₀ x
          | _ => f₀ x) := by
    funext x
    simp only [unshState, unshCur, List.nil_append, List.head?_nil]
    by_cases h1 : x = .bit b .bsw
    · simp [h1]
    by_cases h2 : x = .bit b (if pol then .a1 else .a0)
    · simp [h2]
    by_cases h3 : x = .bit b (if pol then .b1 else .b0)
    · simp [h3]
    simp [h1, h2, h3]
  exact qReach_trans (qReach_step_of_eq hfire0 hstep0) (hfinal ▸ h2)


-- Section 4: Completeness Macros (`bit_flip_from_bsw`, `bit_flip_go`, `bar_pass`, `lock_read`, `top_finish`)

/-- Override the internal partner of selected vertices inside bit `b`. -/
def bitPatch {Φ : QBF} (f : QCore Φ → QCore Φ) (b : BitId Φ) (m : BitV → Option BitV)
    (x : QCore Φ) : QCore Φ :=
  match x with
  | .bit b' v => if b' = b then match m v with | some w => .bit b w | none => f x else f x
  | _ => f x

/-- One core step inside bit `b` on `bitPatch f b m`. -/
theorem bitPatch_step {Φ : QBF} (f : QCore Φ → QCore Φ) (b : BitId Φ)
    (m m' : BitV → Option BitV) (u v w : BitV)
    (hL : .bit b v ∈ qL Φ (.bit b u))
    (hwL : .bit b w ∈ qL Φ (.bit b v))
    (hmu : m u = some u) (hmv : m v = some w)
    (hnot22 : ¬ ((qH Φ (.bit b v)).length = 2 ∧ (qL Φ (.bit b v)).length = 2 ∧
      idxOfDec (.bit b u) (qH Φ (.bit b v)) = 1 ∧ idxOfDec (.bit b w) (qL Φ (.bit b v)) = 0))
    (hupd : ∀ z : BitV, m' z =
      if z = u then some v
      else if z = v then some u
      else if z = w then some w
      else m z) :
    QReach Φ (bitPatch f b m) (bitPatch f b m') := by
  have hfu : bitPatch f b m (.bit b u) = .bit b u := by simp [bitPatch, hmu]
  have hfv : bitPatch f b m (.bit b v) = .bit b w := by simp [bitPatch, hmv]
  have hfire : qFire Φ (bitPatch f b m) (.bit b u) (.bit b v) :=
    ⟨hL, hfu, Or.inr ⟨.bit b w, hwL, hfv, hnot22⟩⟩
  refine qReach_step_of_eq hfire ?_
  funext x
  simp only [coreMoveFun, hfu, hfv]
  cases x with
  | bit b' z =>
      by_cases hb : b' = b
      · subst hb
        simp only [bitPatch, ↓reduceIte, QCore.bit.injEq, true_and, hupd z]
        by_cases h1 : z = u
        · subst h1; simp
        by_cases h2 : z = v
        · subst h2; simp [h1]
        by_cases h3 : z = w
        · subst h3; simp [h1, h2]
        simp [h1, h2, h3]
      · simp [bitPatch, hb]
  | _ => simp [bitPatch]

/-- Internal 6-step map for `0 → 1` flip inside bit `b` after chains are shifted/unshifted. -/
private def mid01 (s : Fin 7) : BitV → Option BitV
  | .b1  => some (if s.val = 0 then .b1 else .e1)
  | .e1  => some (if s.val = 0 then .bm0 else .b1)
  | .e0  => some (if s.val ≤ 3 then .e0 else .bm1)
  | .bm0 => some (if s.val = 0 then .e1 else if s.val = 1 then .bm0 else if s.val ≤ 5 then .ao0 else .ao1)
  | .bm1 => some (if s.val ≤ 1 then .ao0 else if s.val = 2 then .bm1 else if s.val = 3 then .am else .e0)
  | .am  => some (if s.val ≤ 2 then .bo0 else if s.val = 3 then .bm1 else if s.val = 4 then .am else .bo1)
  | .bo0 => some (if s.val ≤ 2 then .am else .bo0)
  | .bo1 => some (if s.val ≤ 4 then .ao1 else .am)
  | .ao0 => some (if s.val ≤ 1 then .bm1 else if s.val ≤ 5 then .bm0 else .ao0)
  | .ao1 => some (if s.val ≤ 4 then .bo1 else if s.val = 5 then .ao1 else .bm0)
  | _    => none

/-- Internal 6-step map for `1 → 0` flip inside bit `b` after chains are shifted/unshifted. -/
private def mid10 (s : Fin 7) : BitV → Option BitV
  | .b0  => some (if s.val = 0 then .b0 else .e0)
  | .e0  => some (if s.val = 0 then .bm1 else .b0)
  | .e1  => some (if s.val ≤ 3 then .e1 else .bm0)
  | .bm1 => some (if s.val = 0 then .e0 else if s.val = 1 then .bm1 else if s.val ≤ 5 then .ao1 else .ao0)
  | .bm0 => some (if s.val ≤ 1 then .ao1 else if s.val = 2 then .bm0 else if s.val = 3 then .am else .e1)
  | .am  => some (if s.val ≤ 2 then .bo1 else if s.val = 3 then .bm0 else if s.val = 4 then .am else .bo0)
  | .bo1 => some (if s.val ≤ 2 then .am else .bo1)
  | .bo0 => some (if s.val ≤ 4 then .ao0 else .am)
  | .ao1 => some (if s.val ≤ 1 then .bm0 else if s.val ≤ 5 then .bm1 else .ao1)
  | .ao0 => some (if s.val ≤ 4 then .bo0 else if s.val = 5 then .ao0 else .bm1)
  | _    => none

private theorem mid01_reach {Φ : QBF} (f : QCore Φ → QCore Φ) (b : BitId Φ) :
    QReach Φ (bitPatch f b (mid01 0)) (bitPatch f b (mid01 6)) := by
  have h01 := bitPatch_step f b (mid01 0) (mid01 1) .b1 .e1 .bm0
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL]) (by intro z; cases z <;> rfl)
  have h12 := bitPatch_step f b (mid01 1) (mid01 2) .bm0 .ao0 .bm1
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h23 := bitPatch_step f b (mid01 2) (mid01 3) .bm1 .am .bo0
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h34 := bitPatch_step f b (mid01 3) (mid01 4) .e0 .bm1 .am
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h45 := bitPatch_step f b (mid01 4) (mid01 5) .am .bo1 .ao1
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL]) (by intro z; cases z <;> rfl)
  have h56 := bitPatch_step f b (mid01 5) (mid01 6) .ao1 .bm0 .ao0
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  exact qReach_trans h01 (qReach_trans h12 (qReach_trans h23 (qReach_trans h34 (qReach_trans h45 h56))))

private theorem mid10_reach {Φ : QBF} (f : QCore Φ → QCore Φ) (b : BitId Φ) :
    QReach Φ (bitPatch f b (mid10 0)) (bitPatch f b (mid10 6)) := by
  have h01 := bitPatch_step f b (mid10 0) (mid10 1) .b0 .e0 .bm1
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL]) (by intro z; cases z <;> rfl)
  have h12 := bitPatch_step f b (mid10 1) (mid10 2) .bm1 .ao1 .bm0
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h23 := bitPatch_step f b (mid10 2) (mid10 3) .bm0 .am .bo1
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h34 := bitPatch_step f b (mid10 3) (mid10 4) .e1 .bm0 .am
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  have h45 := bitPatch_step f b (mid10 4) (mid10 5) .am .bo0 .ao0
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL]) (by intro z; cases z <;> rfl)
  have h56 := bitPatch_step f b (mid10 5) (mid10 6) .ao0 .bm1 .ao1
    (by simp [qL]) (by simp [qL]) rfl rfl (by simp [qH, qL, idxOfDec]) (by intro z; cases z <;> rfl)
  exact qReach_trans h01 (qReach_trans h12 (qReach_trans h23 (qReach_trans h34 (qReach_trans h45 h56))))

/-- Helper matching after shifting chain `old` and unshifting chain `!old` on bit `b`. -/
private def afterChains {Φ : QBF} (f0 : QCore Φ → QCore Φ) (b : BitId Φ) (old : Bool)
    (x : QCore Φ) : QCore Φ :=
  let f1 : QCore Φ → QCore Φ := fun y =>
    if y = .bit b (if old then .a1 else .a0) then chainHead Φ b old
    else if y = .bit b (if old then .b1 else .b0) then chainTail Φ b old
    else if y = .bit b (if old then .e1 else .e0) then .bit b (if old then .e1 else .e0)
    else match y with
      | .slot lk false => if lk ∈ bitSlotList Φ b old then slotPrev Φ lk else f0 y
      | .slot lk true  => if lk ∈ bitSlotList Φ b old then slotNext Φ lk else f0 y
      | _ => f0 y
  if x = .bit b .bsw then .bit b (if !old then .a1 else .a0)
  else if x = .bit b (if !old then .a1 else .a0) then .bit b .bsw
  else if x = .bit b (if !old then .b1 else .b0) then .bit b (if !old then .b1 else .b0)
  else match x with
    | .slot lk s => if lk ∈ bitSlotList Φ b (!old) then .slot lk (!s) else f1 x
    | _ => f1 x

private theorem afterChains_eq_mid {Φ : QBF} (env : BitId Φ → Bool) (b : BitId Φ) (old : Bool)
    (henv : env b = old) :
    afterChains (unpair (baseMatch Φ env) (.bit b .bsw) (.bit b (if old then .a1 else .a0))) b old =
      bitPatch (baseMatch Φ (Function.update env b (!old))) b
        (if old then mid10 0 else mid01 0) := by
  funext x
  cases old
  · cases x with
    | wire w s => rfl
    | top t => cases t <;> rfl
    | bit b' v =>
        by_cases hb : b' = b
        · subst hb
          cases v <;>
            simp [afterChains, unpair, bitPatch, mid01, baseMatch, Function.update_self, henv, bitVal]
        · simp [afterChains, unpair, bitPatch, baseMatch, hb]
    | slot lk s =>
        dsimp only [afterChains, bitPatch, baseMatch]
        simp only [reduceCtorEq, ↓reduceIte, Bool.not_false]
        by_cases hact : lockActive Φ lk = true
        · by_cases hvar : b = .var (lockVar Φ lk)
          · subst hvar
            cases hpol : lockPol Φ lk
            · have hmem0 : lk ∈ bitSlotList Φ (.var (lockVar Φ lk)) false :=
                (mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) false lk).mpr ⟨hact, rfl, hpol⟩
              have hnot1 : lk ∉ bitSlotList Φ (.var (lockVar Φ lk)) true := by
                intro h; have := ((mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) true lk).mp h).2.2
                rw [hpol] at this; cases this
              cases s <;> simp [hnot1, hmem0, slotVal, hact, hpol]
            · have hmem1 : lk ∈ bitSlotList Φ (.var (lockVar Φ lk)) true :=
                (mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) true lk).mpr ⟨hact, rfl, hpol⟩
              simp [hmem1, slotVal, hact, hpol]
          · have hnot0 : lk ∉ bitSlotList Φ b false := fun h =>
              hvar ((mem_bitSlotList_iff Φ b false lk).mp h).2.1
            have hnot1 : lk ∉ bitSlotList Φ b true := fun h =>
              hvar ((mem_bitSlotList_iff Φ b true lk).mp h).2.1
            cases s <;> simp [hnot0, hnot1, unpair, baseMatch, slotVal, Function.update_of_ne (Ne.symm hvar)]
        · have hnot0 : lk ∉ bitSlotList Φ b false := fun h =>
            hact ((mem_bitSlotList_iff Φ b false lk).mp h).1
          have hnot1 : lk ∉ bitSlotList Φ b true := fun h =>
            hact ((mem_bitSlotList_iff Φ b true lk).mp h).1
          cases s <;> simp [hnot0, hnot1, unpair, baseMatch, slotVal, hact]
  · cases x with
    | wire w s => rfl
    | top t => cases t <;> rfl
    | bit b' v =>
        by_cases hb : b' = b
        · subst hb
          cases v <;>
            simp [afterChains, unpair, bitPatch, mid10, baseMatch, Function.update_self, henv, bitVal]
        · simp [afterChains, unpair, bitPatch, baseMatch, hb]
    | slot lk s =>
        dsimp only [afterChains, bitPatch, baseMatch]
        simp only [reduceCtorEq, ↓reduceIte, Bool.not_true]
        by_cases hact : lockActive Φ lk = true
        · by_cases hvar : b = .var (lockVar Φ lk)
          · subst hvar
            cases hpol : lockPol Φ lk
            · have hmem0 : lk ∈ bitSlotList Φ (.var (lockVar Φ lk)) false :=
                (mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) false lk).mpr ⟨hact, rfl, hpol⟩
              simp [hmem0, slotVal, hact, hpol]
            · have hmem1 : lk ∈ bitSlotList Φ (.var (lockVar Φ lk)) true :=
                (mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) true lk).mpr ⟨hact, rfl, hpol⟩
              have hnot0 : lk ∉ bitSlotList Φ (.var (lockVar Φ lk)) false := by
                intro h; have := ((mem_bitSlotList_iff Φ (.var (lockVar Φ lk)) false lk).mp h).2.2
                rw [hpol] at this; cases this
              cases s <;> simp [hnot0, hmem1, slotVal, hact, hpol]
          · have hnot0 : lk ∉ bitSlotList Φ b false := fun h =>
              hvar ((mem_bitSlotList_iff Φ b false lk).mp h).2.1
            have hnot1 : lk ∉ bitSlotList Φ b true := fun h =>
              hvar ((mem_bitSlotList_iff Φ b true lk).mp h).2.1
            cases s <;> simp [hnot0, hnot1, unpair, baseMatch, slotVal, Function.update_of_ne (Ne.symm hvar)]
        · have hnot0 : lk ∉ bitSlotList Φ b false := fun h =>
            hact ((mem_bitSlotList_iff Φ b false lk).mp h).1
          have hnot1 : lk ∉ bitSlotList Φ b true := fun h =>
            hact ((mem_bitSlotList_iff Φ b true lk).mp h).1
          cases s <;> simp [hnot0, hnot1, unpair, baseMatch, slotVal, hact]

/-- Flip bit `b` from `old` to `!old`, starting with `(bsw, a_old)` unpaired
and ending with `(bo_old, ao_old)` unpaired. -/
theorem bit_flip_from_bsw {Φ : QBF} (env : BitId Φ → Bool) (b : BitId Φ) (old : Bool)
    (henv : env b = old) :
    QReach Φ
      (unpair (baseMatch Φ env) (.bit b .bsw) (.bit b (if old then .a1 else .a0)))
      (unpair (baseMatch Φ (Function.update env b (!old)))
        (.bit b (if old then .bo1 else .bo0))
        (.bit b (if old then .ao1 else .ao0))) := by
  let f0 := unpair (baseMatch Φ env) (.bit b .bsw) (.bit b (if old then .a1 else .a0))
  have hslot_old : ∀ lk ∈ bitSlotList Φ b old, f0 (.slot lk false) = .slot lk true := by
    intro lk hmem
    have ⟨ha, hb_eq, hpol⟩ := (mem_bitSlotList_iff Φ b old lk).mp hmem
    simp [f0, unpair, baseMatch, slotVal, ha, hpol, ← hb_eq, henv]
  have h1 := shift_chain f0 b old (by simp [f0])
    (by cases old <;> simp [f0, unpair, baseMatch, henv, bitVal]) hslot_old
  let f1 : QCore Φ → QCore Φ := fun y =>
    if y = .bit b (if old then .a1 else .a0) then chainHead Φ b old
    else if y = .bit b (if old then .b1 else .b0) then chainTail Φ b old
    else if y = .bit b (if old then .e1 else .e0) then .bit b (if old then .e1 else .e0)
    else match y with
      | .slot lk false => if lk ∈ bitSlotList Φ b old then slotPrev Φ lk else f0 y
      | .slot lk true  => if lk ∈ bitSlotList Φ b old then slotNext Φ lk else f0 y
      | _ => f0 y
  have hslot_not : ∀ lk ∈ bitSlotList Φ b (!old), f1 (.slot lk true) = slotNext Φ lk := by
    intro lk hmem
    have ⟨ha, hb_eq, hpol⟩ := (mem_bitSlotList_iff Φ b (!old) lk).mp hmem
    have hnot : lk ∉ bitSlotList Φ b old := by
      intro hmem'; have := ((mem_bitSlotList_iff Φ b old lk).mp hmem').2.2
      rw [hpol] at this; cases old <;> cases this
    simp [f1, hnot, f0, unpair, baseMatch, slotVal, ha, hpol, ← hb_eq, henv]
  have h2 : QReach Φ f1 (afterChains f0 b old) :=
    unshift_chain f1 b (!old) (by cases old <;> simp [f1, f0])
      (by cases old <;> simp [f1, f0, unpair, baseMatch, henv, bitVal]) hslot_not
  have h3 : QReach Φ (afterChains f0 b old)
      (unpair (baseMatch Φ (Function.update env b (!old)))
        (.bit b (if old then .bo1 else .bo0)) (.bit b (if old then .ao1 else .ao0))) := by
    rw [afterChains_eq_mid env b old henv]
    cases old
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hfin : bitPatch (baseMatch Φ (Function.update env b true)) b (mid01 6) =
          unpair (baseMatch Φ (Function.update env b true)) (.bit b .bo0) (.bit b .ao0) := by
        funext x
        cases x with
        | bit b' v =>
            by_cases hb : b' = b
            · subst hb; cases v <;> simp [bitPatch, mid01, unpair, baseMatch, Function.update_self, bitVal]
            · simp [bitPatch, unpair, hb]
        | _ => simp [bitPatch, unpair]
      rw [← hfin]; exact mid01_reach _ b
    · simp only [Bool.not_true, ↓reduceIte]
      have hfin : bitPatch (baseMatch Φ (Function.update env b false)) b (mid10 6) =
          unpair (baseMatch Φ (Function.update env b false)) (.bit b .bo1) (.bit b .ao1) := by
        funext x
        cases x with
        | bit b' v =>
            by_cases hb : b' = b
            · subst hb; cases v <;> simp [bitPatch, mid10, unpair, baseMatch, Function.update_self, bitVal]
            · simp [bitPatch, unpair, hb]
        | _ => simp [bitPatch, unpair]
      rw [← hfin]; exact mid10_reach _ b
  exact qReach_trans h1 (qReach_trans h2 h3)

/-- Flip bit `b` from `old` to `!old`, entering at `(goB, goA)` and exiting at `(bo_old, ao_old)`. -/
theorem bit_flip_go {Φ : QBF} (env : BitId Φ → Bool) (b : BitId Φ) (old : Bool)
    (henv : env b = old) :
    QReach Φ
      (unpair (baseMatch Φ env) (.bit b .goB) (.bit b .goA))
      (unpair (baseMatch Φ (Function.update env b (!old)))
        (.bit b (if old then .bo1 else .bo0))
        (.bit b (if old then .ao1 else .ao0))) := by
  have hhop : QReach Φ
      (unpair (baseMatch Φ env) (.bit b .goB) (.bit b .goA))
      (unpair (baseMatch Φ env) (.bit b .bsw) (.bit b (if old then .a1 else .a0))) := by
    refine pair_hop (baseMatch_involutive Φ env)
      (by simp [qL]) (by cases old <;> simp [qL]) (by simp [qL])
      (by simp [baseMatch, bitVal]) (by simp [baseMatch, henv, bitVal]) (by simp)
      (by simp [qH, idxOfDec]) (by simp [qH])
  exact qReach_trans hhop (bit_flip_from_bsw env b old henv)

/-- `bar` pass macro: from `(bar.goB, bar.goA)` single with `env .bar = false`,
flips `bar` to `true`, crosses `retA → bsw`, flips `bar` back to `false`, and exits at `(bar.bo1, bar.ao1)`. -/
theorem bar_pass {Φ : QBF} (env : BitId Φ → Bool) (hbar : env .bar = false) :
    QReach Φ
      (unpair (baseMatch Φ env) (.bit .bar .goB) (.bit .bar .goA))
      (unpair (baseMatch Φ env) (.bit .bar .bo1) (.bit .bar .ao1)) := by
  set env1 := Function.update env .bar true
  have h1 : QReach Φ
      (unpair (baseMatch Φ env) (.bit .bar .goB) (.bit .bar .goA))
      (unpair (baseMatch Φ env1) (.bit .bar .bo0) (.bit .bar .ao0)) :=
    bit_flip_go env .bar false hbar
  have h2 : QReach Φ
      (unpair (baseMatch Φ env1) (.bit .bar .bo0) (.bit .bar .ao0))
      (unpair (baseMatch Φ env1) (.bit .bar .retB) (.bit .bar .retA)) := by
    refine pair_hop (baseMatch_involutive Φ env1)
      (by simp [qL]) (by simp [qL]) (by simp [qL])
      (by simp [baseMatch, env1, Function.update_self, bitVal])
      (by simp [baseMatch, bitVal]) (by simp)
      (by simp [qH]) (by simp [qL, idxOfDec])
  have h3 : QReach Φ
      (unpair (baseMatch Φ env1) (.bit .bar .retB) (.bit .bar .retA))
      (unpair (baseMatch Φ env1) (.bit .bar .bsw) (.bit .bar .a1)) := by
    refine pair_hop (baseMatch_involutive Φ env1)
      (by simp [qL]) (by simp [qL]) (by simp [qL, bitRetOut])
      (by simp [baseMatch, bitVal])
      (by simp [baseMatch, env1, Function.update_self, bitVal]) (by simp)
      (by simp [qL, idxOfDec]) (by simp [qH])
  have h4 := bit_flip_from_bsw env1 .bar true (by simp [env1])
  have henv2 : Function.update env1 .bar false = env := by
    funext b; by_cases hb : b = .bar
    · subst hb; simp [hbar]
    · simp [env1, Function.update_of_ne hb]
  rw [show (!true) = false from rfl, henv2] at h4
  exact qReach_trans h1 (qReach_trans h2 (qReach_trans h3 h4))

/-- Lock read macro: when `lk` is active, `env (lockBit lk) = false`, and `env (.var (lockVar lk)) = lockPol lk`,
entering `(lockBit lk).goB/goA` flips the lock to `true`, reads `slot lk`, flips the lock back to `false`,
and exits at `(lockBit lk).bo1/ao1`. -/
theorem lock_read {Φ : QBF} (env : BitId Φ → Bool) (lk : LockId Φ)
    (hact : lockActive Φ lk = true)
    (hlk : env (lockBit lk) = false)
    (hvar : env (.var (lockVar Φ lk)) = lockPol Φ lk) :
    QReach Φ
      (unpair (baseMatch Φ env) (.bit (lockBit lk) .goB) (.bit (lockBit lk) .goA))
      (unpair (baseMatch Φ env) (.bit (lockBit lk) .bo1) (.bit (lockBit lk) .ao1)) := by
  set b := lockBit lk
  set env1 := Function.update env b true
  have hb_ne_var : b ≠ .var (lockVar Φ lk) := by cases lk <;> simp [b, lockBit]
  have hvar1 : env1 (.var (lockVar Φ lk)) = lockPol Φ lk := by
    simp [env1, Function.update_of_ne hb_ne_var.symm, hvar]
  have hretOut : .slot lk false ∈ bitRetOut Φ b := by
    cases lk with
    | inl v => simp [b, lockBit, bitRetOut, lockActive] at hact ⊢; exact hact
    | inr q => simp [b, lockBit, bitRetOut]
  have h1 : QReach Φ
      (unpair (baseMatch Φ env) (.bit b .goB) (.bit b .goA))
      (unpair (baseMatch Φ env1) (.bit b .bo0) (.bit b .ao0)) :=
    bit_flip_go env b false hlk
  have h2 : QReach Φ
      (unpair (baseMatch Φ env1) (.bit b .bo0) (.bit b .ao0))
      (unpair (baseMatch Φ env1) (.bit b .retB) (.bit b .retA)) := by
    refine pair_hop (baseMatch_involutive Φ env1)
      (by simp [qL]) (by simp [qL]) (by simp [qL])
      (by simp [baseMatch, env1, Function.update_self, bitVal])
      (by simp [baseMatch, bitVal]) (by simp)
      (by simp [qH]) (by simp [qL, idxOfDec])
  have h3 : QReach Φ
      (unpair (baseMatch Φ env1) (.bit b .retB) (.bit b .retA))
      (unpair (baseMatch Φ env1) (.slot lk false) (.slot lk true)) := by
    refine pair_hop (baseMatch_involutive Φ env1)
      (by simp [qL]) (by simp [qL]) (by simp [qL, hretOut])
      (by simp [baseMatch, bitVal])
      (by simp [baseMatch, slotVal, hvar1]) (by simp)
      (by simp [qL]) (by simp [qH])
  have h4 : QReach Φ
      (unpair (baseMatch Φ env1) (.slot lk false) (.slot lk true))
      (unpair (baseMatch Φ env1) (.bit b .bsw) (.bit b .a1)) := by
    refine pair_hop (baseMatch_involutive Φ env1)
      (by simp [qL]) (by simp [qL]) (by simp [qL, hact, b])
      (by simp [baseMatch, slotVal, hvar1])
      (by simp [baseMatch, env1, Function.update_self, bitVal]) (by simp)
      (by simp [qL, idxOfDec]) (by simp [qH])
  have h5 := bit_flip_from_bsw env1 b true (by simp [env1])
  have henv2 : Function.update env1 b false = env := by
    funext b'; by_cases hEq : b' = b
    · subst hEq; simp [hlk]
    · simp [env1, Function.update_of_ne hEq]
  rw [show (!true) = false from rfl, henv2] at h5
  exact qReach_trans h1 (qReach_trans h2 (qReach_trans h3 (qReach_trans h4 h5)))

/-- Top finish macro: from `(pas 0 B, pas 0 A)` single with all bits `false`, reaches `targetCore Φ`. -/
theorem top_finish (Φ : QBF) :
    QReach Φ
      (unpair (baseMatch Φ (fun _ => false)) (.wire (.pas 0) false) (.wire (.pas 0) true))
      (targetCore Φ) := by
  set f0 := baseMatch Φ (fun _ => false)
  have h1 : QReach Φ
      (unpair f0 (.wire (.pas 0) false) (.wire (.pas 0) true))
      (unpair f0 (.top .goB) (.top .goA)) := by
    refine pair_hop (baseMatch_involutive Φ (fun _ => false))
      (by simp [qL]) (by simp [qL]) (by simp [qL, wireOut])
      (by simp [baseMatch]) (by simp [baseMatch]) (by simp)
      (by simp [qH]) (by simp [qH])
  set g1 := unpair f0 (.top .goB) (.top .goA)
  have hfire2 : qFire Φ g1 (.top .goB) (.top .midA) :=
    ⟨by simp [qL], by simp [g1], Or.inr ⟨.top .finB, by simp [qL],
      by simp [g1, unpair, f0, baseMatch], by simp [qH]⟩⟩
  set g2 := coreMoveFun g1 (.top .goB) (.top .midA)
  have hg2_goA : g2 (.top .goA) = .top .goA := by
    simp [g2, coreMoveFun, g1, unpair, f0, baseMatch]
  have hg2_midB : g2 (.top .midB) = .top .finA := by
    simp [g2, coreMoveFun, g1, unpair, f0, baseMatch]
  have hfire3 : qFire Φ g2 (.top .goA) (.top .midB) :=
    ⟨by simp [qL], hg2_goA, Or.inr ⟨.top .finA, by simp [qL], hg2_midB, by simp [qH]⟩⟩
  refine qReach_trans h1 (qReach_trans (qReach_step hfire2) (qReach_step_of_eq hfire3 ?_))
  funext x
  cases x with
  | wire w s => simp [g1, coreMoveFun, unpair, f0, baseMatch, targetCore]
  | bit b v => simp [g1, coreMoveFun, unpair, f0, baseMatch, targetCore, bitVal_false]
  | slot lk s => simp [g1, coreMoveFun, unpair, f0, baseMatch, targetCore, slotVal_allFalse]
  | top t => cases t <;> simp [g1, coreMoveFun, unpair, f0, baseMatch, targetCore]

end Roommates.Convergence.ReachTargetBip
