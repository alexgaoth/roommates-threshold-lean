import Convergence.ShortestPathExpBipSteps1

/-
Single-vertex characterization (`flip_onlySingles`), local bit-flip move helpers,
step classification (`cfg_step_flip`), and live-successor witness (`cfg_exists_next_flip`)
for `flip` configurations in `Convergence.ShortestPathExpBip`.
-/

namespace Roommates.Convergence.BipExp

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by cases b <;> simp

/-- The `A`-single in `flipBit0 st`. -/
def flipASingle0 : FlipSt → BitV
  | .entry => .goA
  | .race pa _ => if pa.1 = 0 then .a0 else .e0
  | .mid => .am
  | .postAm => .ao1
  | .postAo => .ao0

/-- The `B`-single in `flipBit0 st`. -/
def flipBSingle0 : FlipSt → BitV
  | .entry => .goB
  | .race _ pb =>
      match pb.1 with
      | 0 => .goB | 1 => .bsw | 2 => .b1 | 3 => .bm0 | 4 => .bm1 | _ => .bo0
  | .mid | .postAm | .postAo => .bo0

theorem flipBit0_fixed (st : FlipSt) (x : BitV) (hx : flipBit0 st x = x) :
    x = flipASingle0 st ∨ x = flipBSingle0 st := by
  cases st with
  | entry => cases x <;> simp [flipBit0, bitIdle0, flipASingle0, flipBSingle0] at hx ⊢
  | mid => cases x <;> simp [flipBit0, flipASingle0, flipBSingle0] at hx ⊢
  | postAm => cases x <;> simp [flipBit0, flipASingle0, flipBSingle0] at hx ⊢
  | postAo => cases x <;> simp [flipBit0, flipASingle0, flipBSingle0] at hx ⊢
  | race pa pb =>
      rcases pa with ⟨pa, hpa⟩; rcases pb with ⟨pb, hpb⟩
      match pa, pb with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 =>
          cases x <;> simp [flipBit0, flipASingle0, flipBSingle0] at hx ⊢
      | _ + 2, _ | _, _ + 6 => omega

theorem flipBit_fixed (b : Bool) (st : FlipSt) (x : BitV) (hx : flipBit b st x = x) :
    x = BitV.sym b (flipASingle0 st) ∨ x = BitV.sym b (flipBSingle0 st) := by
  have hx' : flipBit0 st (BitV.sym b x) = BitV.sym b x := by
    have := congrArg (BitV.sym b) hx
    simpa [flipBit] using this
  rcases flipBit0_fixed st (BitV.sym b x) hx' with h | h
  · left; have := congrArg (BitV.sym b) h; simpa using this
  · right; have := congrArg (BitV.sym b) h; simpa using this

theorem flip_onlySingles {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (s : Fin m → Bool) (i : Fin m) (st : FlipSt) (hv : CfgValid (Cfg.flip s i st)) :
    OnlySingles (cfgMatch hm k hv)
      (bitC i (BitV.sym (s i) (flipASingle0 st)))
      (bitC i (BitV.sym (s i) (flipBSingle0 st))) := by
  refine onlySingles_cfgMatch hm k hv fun x hx => ?_
  rcases x with ⟨j, w⟩ | t
  · by_cases hji : j = i
    · subst hji
      simp only [cfgCore, bitC, ↓reduceIte] at hx
      rcases flipBit_fixed (s j) st w (Prod.mk.inj (Sum.inl.inj hx)).2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [cfgCore, bitC, hji, ↓reduceIte] at hx
      exact False.elim (bitIdle_ne_self (s j) w (Prod.mk.inj (Sum.inl.inj hx)).2)
  · simp only [cfgCore, topC] at hx
    exact False.elim (topIdle_ne_self t (Sum.inr.inj hx))

/-- Lift an intra-bit local transition on bit `i` from `flipBit0` to `cfgCore`. -/
theorem flip_local_core {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (st st' : FlipSt) (u0 v0 : BitV)
    (hloc : ∀ x : BitV,
      (if x = u0 then v0 else if x = v0 then u0
       else if x = flipBit0 st u0 ∨ x = flipBit0 st v0 then x
       else flipBit0 st x) = flipBit0 st' x) :
    ∀ x : Core m,
      (if x = bitC i (BitV.sym (s i) u0) then bitC i (BitV.sym (s i) v0)
       else if x = bitC i (BitV.sym (s i) v0) then bitC i (BitV.sym (s i) u0)
       else if x = cfgCore hm (.flip s i st) (bitC i (BitV.sym (s i) u0)) ∨
               x = cfgCore hm (.flip s i st) (bitC i (BitV.sym (s i) v0)) then x
       else cfgCore hm (.flip s i st) x) = cfgCore hm (.flip s i st') x := by
  intro x
  rcases x with ⟨j, w⟩ | t
  · by_cases hji : j = i
    · subst hji
      have hloc' := congrArg (BitV.sym (s j)) (hloc (BitV.sym (s j) w))
      have h1 : (w = BitV.sym (s j) u0) ↔ (BitV.sym (s j) w = u0) := by
        constructor <;> (intro h; have := congrArg (BitV.sym (s j)) h; simpa using this)
      have h2 : (w = BitV.sym (s j) v0) ↔ (BitV.sym (s j) w = v0) := by
        constructor <;> (intro h; have := congrArg (BitV.sym (s j)) h; simpa using this)
      have h3 : (w = flipBit (s j) st (BitV.sym (s j) u0)) ↔ (BitV.sym (s j) w = flipBit0 st u0) := by
        simp only [flipBit, BitV.sym_sym]
        constructor <;> (intro h; have := congrArg (BitV.sym (s j)) h; simpa using this)
      have h4 : (w = flipBit (s j) st (BitV.sym (s j) v0)) ↔ (BitV.sym (s j) w = flipBit0 st v0) := by
        simp only [flipBit, BitV.sym_sym]
        constructor <;> (intro h; have := congrArg (BitV.sym (s j)) h; simpa using this)
      simp only [cfgCore, bitC, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, true_and]
      by_cases c1 : BitV.sym (s j) w = u0
      · rw [if_pos (h1.mpr c1)]; rw [if_pos c1] at hloc'; exact congrArg (fun z => Sum.inl (j, z)) hloc'
      · rw [if_neg (mt h1.mp c1)]; rw [if_neg c1] at hloc'
        by_cases c2 : BitV.sym (s j) w = v0
        · rw [if_pos (h2.mpr c2)]; rw [if_pos c2] at hloc'; exact congrArg (fun z => Sum.inl (j, z)) hloc'
        · rw [if_neg (mt h2.mp c2)]; rw [if_neg c2] at hloc'
          by_cases c3 : BitV.sym (s j) w = flipBit0 st u0 ∨ BitV.sym (s j) w = flipBit0 st v0
          · have c3' : w = flipBit (s j) st (BitV.sym (s j) u0) ∨
                w = flipBit (s j) st (BitV.sym (s j) v0) := c3.imp h3.mpr h4.mpr
            rw [if_pos c3']; rw [if_pos c3, BitV.sym_sym] at hloc'
            exact congrArg (fun z => Sum.inl (j, z)) hloc'
          · have c3' : ¬ (w = flipBit (s j) st (BitV.sym (s j) u0) ∨
                w = flipBit (s j) st (BitV.sym (s j) v0)) := fun h => c3 (h.imp h3.mp h4.mp)
            rw [if_neg c3']; rw [if_neg c3] at hloc'
            exact congrArg (fun z => Sum.inl (j, z)) hloc'
    · simp [cfgCore, bitC, hji]
  · simp [cfgCore, bitC, topC]

/-- Helper: construct a `KBlockingStep` for an intra-bit local flip move. -/
theorem flip_local_step {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (st st' : FlipSt)
    (hv : CfgValid (Cfg.flip s i st)) (u0 v0 w0 : BitV)
    (huv : ∀ b : Bool, bitC i (BitV.sym b v0) ∈ coreL m hm (bitC i (BitV.sym b u0)))
    (huS : flipBit0 st u0 = u0)
    (hvwL : ∀ b : Bool, bitC i (BitV.sym b w0) ∈ coreL m hm (bitC i (BitV.sym b v0)))
    (hvwM : flipBit0 st v0 = w0)
    (hnot : ∀ b : Bool, ¬ ((coreH m hm (bitC i (BitV.sym b v0))).length = 2 ∧
        (coreL m hm (bitC i (BitV.sym b v0))).length = 2 ∧
        List.idxOf (bitC i (BitV.sym b u0)) (coreH m hm (bitC i (BitV.sym b v0))) = 1 ∧
        List.idxOf (bitC i (BitV.sym b w0)) (coreL m hm (bitC i (BitV.sym b v0))) = 0))
    (hloc : ∀ x : BitV,
      (if x = u0 then v0 else if x = v0 then u0
       else if x = flipBit0 st u0 ∨ x = flipBit0 st v0 then x
       else flipBit0 st x) = flipBit0 st' x) :
    KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) (cfgMatch hm k (c := .flip s i st') hv) := by
  have hv' : CfgValid (Cfg.flip s i st') := hv
  refine kBlockingStep_of_canFire hm hk hv hv'
    (u := bitC i (BitV.sym (s i) u0)) (v := bitC i (BitV.sym (s i) v0)) ?_
    (flip_local_core hm s i st st' u0 v0 hloc)
  refine ⟨huv (s i), ?_, Or.inr ⟨bitC i (BitV.sym (s i) w0), hvwL (s i), ?_, hnot (s i)⟩⟩
  · simp [cfgMatch, mkCoreMatching, cfgCore, bitC, flipBit, huS]
  · simp [cfgMatch, mkCoreMatching, cfgCore, bitC, flipBit, hvwM]

/-- Helper: `not_canFire` when `bm0` tries to steal `am` from `bo0` (`gap0(am) = k - 2`). -/
theorem not_canFire_bm0_am_bo0 {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {μ : Matching (BipV m k)}
    (i : Fin m) (ham : μ.val (Sum.inl (bitC i .am)) = Sum.inl (bitC i .bo0)) :
    ¬ CanFire m hm μ (bitC i .bm0) (bitC i .am) := by
  rintro ⟨_, _, hS | ⟨w, _, hw, hnot⟩⟩
  · rw [ham] at hS; simp at hS
  · rw [ham] at hw; cases hw
    apply hnot
    refine ⟨by simp [coreH], by simp [coreL], by simp [coreH], by simp [coreL]⟩

/-- Helper: postAo step when `s i = false` (`ao0 → retB`, transitions to `.ret s' i 1 0`). -/
theorem flip_postAo_false_core {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (hv : CfgValid (Cfg.flip s i .postAo))
    (hsf : s i = false) :
    let s' := Function.update s i true
    ∃ (_ : CfgValid (Cfg.ret s' i 1 0)),
      (∀ k, CanFire m hm (cfgMatch hm k hv) (bitC i .ao0) (bitC i .retB)) ∧
      (∀ x : Core m,
        (if x = bitC i .ao0 then bitC i .retB
         else if x = bitC i .retB then bitC i .ao0
         else if x = cfgCore hm (.flip s i .postAo) (bitC i .ao0) ∨
                 x = cfgCore hm (.flip s i .postAo) (bitC i .retB) then x
         else cfgCore hm (.flip s i .postAo) x) = cfgCore hm (.ret s' i 1 0) x) ∧
      cfgPhi (Cfg.ret s' i 1 0) = cfgPhi (Cfg.flip s i .postAo) + 1 := by
  intro s'
  have hv' : CfgValid (Cfg.ret s' i 1 0) := by
    refine ⟨by simp [s'], fun j hj => ?_, le_rfl, by omega, by omega, by omega⟩
    have hne : j ≠ i := fun h => by subst h; omega
    simp [s', hne, hv j hj]
  refine ⟨hv', fun k => ?_, fun x => ?_, ?_⟩
  · refine ⟨by simp [coreL],
      by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsf, flipBit, flipBit0, BitV.sym],
      Or.inr ⟨bitC i .retA, by simp [coreL],
        by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsf, flipBit, flipBit0, BitV.sym],
        by simp [coreL]⟩⟩
  · have hcu : cfgCore hm (.flip s i .postAo) (bitC i .ao0) = bitC i .ao0 := by
      simp [cfgCore, bitC, hsf, flipBit, flipBit0, BitV.sym]
    have hcv : cfgCore hm (.flip s i .postAo) (bitC i .retB) = bitC i .retA := by
      simp [cfgCore, bitC, hsf, flipBit, flipBit0, BitV.sym]
    rw [hcu, hcv]
    rcases x with ⟨j, w⟩ | t
    · by_cases hji : j = i
      · subst hji
        cases w <;> simp [cfgCore, bitC, hsf, s', flipBit, flipBit0, bitIdle, bitIdle0, BitV.sym, BitV.swap]
      · have hsj : s' j = s j := by simp [s', hji]
        by_cases hgt : i.1 < j.1
        · simp [cfgCore, bitC, hji, hgt, hsj]
        · have hlt : j.1 < i.1 := by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
          have h1 : ¬ i.1 + 1 < j.1 + 1 := by omega
          have h3 : ¬ i.1 + 1 < j.1 := by omega
          have h4 : j.1 ≠ i.1 + 1 := by omega
          have h5 : j.1 + 1 < i.1 + 1 := by omega
          have h6 : j.1 ≠ i.1 := by omega
          cases w <;> simp [cfgCore, bitC, hji, hgt, h1, h3, h4, h5, h6, hsj,
            bitIdle, bitIdle0, BitV.sym, BitV.swap]
    · simp [cfgCore, bitC, topC]
  · have hval : bitVal s' = bitVal s + 2 ^ i.1 := bitVal_update_true s i hsf
    have hcnt : bitCount s' = bitCount s + 1 := bitCount_update_true s i hsf
    have hp : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    simp only [cfgPhi, flipOff, hval, hcnt]
    have h1 : bitVal s + 2 ^ i.1 - 1 = bitVal s + (2 ^ i.1 - 1) := by omega
    have h2 : bitCount s + 1 + i.1 - 1 = bitCount s + i.1 := by omega
    rw [h1, h2]

/-- Helper: postAo step when `s i = true` (`ao1 → nextGoB i`, transitions to `.carry s' i 0`). -/
theorem flip_postAo_true_core {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (hv : CfgValid (Cfg.flip s i .postAo))
    (hst : s i = true) :
    let s' := Function.update s i false
    ∃ (_ : CfgValid (Cfg.carry s' i 0)),
      (∀ k, CanFire m hm (cfgMatch hm k hv) (bitC i .ao1) (nextGoB i)) ∧
      (∀ x : Core m,
        (if x = bitC i .ao1 then nextGoB i
         else if x = nextGoB i then bitC i .ao1
         else if x = cfgCore hm (.flip s i .postAo) (bitC i .ao1) ∨
                 x = cfgCore hm (.flip s i .postAo) (nextGoB i) then x
         else cfgCore hm (.flip s i .postAo) x) = cfgCore hm (.carry s' i 0) x) ∧
      cfgPhi (Cfg.carry s' i 0) = cfgPhi (Cfg.flip s i .postAo) + 1 := by
  intro s'
  have hv' : CfgValid (Cfg.carry s' i 0) := by
    refine ⟨fun j hj => ?_, fun _ => by decide⟩
    by_cases hji : j = i
    · subst hji; simp [s']
    · have hlt : j.1 < i.1 := by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
      simp [s', hji, hv j hlt]
  have hcu : cfgCore hm (.flip s i .postAo) (bitC i .ao1) = bitC i .ao1 := by
    simp [cfgCore, bitC, hst, flipBit, flipBit0, BitV.sym, BitV.swap]
  refine ⟨hv', fun k => ?_, fun x => ?_, ?_⟩
  · by_cases hlt : i.1 + 1 < m
    · let i1 : Fin m := ⟨i.1 + 1, hlt⟩
      have hne : i1 ≠ i := by simp [i1, Fin.ext_iff]
      refine ⟨by simp [coreL],
        by simp [cfgMatch, mkCoreMatching, hcu],
        Or.inr ⟨bitC i1 .goA, by simp [nextGoB, hlt, coreL, i1],
          by cases hb : s i1 <;>
               simp [nextGoB, hlt, cfgMatch, mkCoreMatching, cfgCore, bitC, i1, hne, hb,
                 bitIdle, bitIdle0, BitV.sym, BitV.swap],
          by simp [nextGoB, hlt, coreH, i1]⟩⟩
    · refine ⟨by simp [coreL],
        by simp [cfgMatch, mkCoreMatching, hcu],
        Or.inr ⟨topC .goA, by simp [nextGoB, hlt, coreL],
          by simp [nextGoB, hlt, cfgMatch, mkCoreMatching, cfgCore, topC, topIdle],
          by simp [nextGoB, hlt, coreH]⟩⟩
  · by_cases hlt : i.1 + 1 < m
    · let i1 : Fin m := ⟨i.1 + 1, hlt⟩
      have hne : i1 ≠ i := by simp [i1, Fin.ext_iff]
      have hcv : cfgCore hm (.flip s i .postAo) (nextGoB i) = bitC i1 .goA := by
        cases hb : s i1 <;>
          simp [nextGoB, hlt, cfgCore, bitC, i1, hne, hb, bitIdle, bitIdle0, BitV.sym, BitV.swap]
      rw [hcu, hcv]
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : j = i
        · subst hji
          cases w <;> simp [cfgCore, bitC, hst, nextGoB, hlt, i1, hne.symm,
            flipBit, flipBit0, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        · by_cases hj1 : j.1 = i.1 + 1
          · have hjeq : j = i1 := Fin.ext hj1
            subst hjeq
            have hs1 : s' i1 = s i1 := by simp [s', hne]
            cases hb : s i1 <;> cases w <;>
              simp [cfgCore, bitC, nextGoB, hlt, hne, hs1, hb, i1,
                carryNextBit, carryNextBit0, bitIdle, bitIdle0, BitV.sym, BitV.swap]
          · have hsj : s' j = s j := by simp [s', hji]
            have hne1 : j ≠ ⟨i.1 + 1, hlt⟩ := fun h => hj1 (congrArg Fin.val h)
            simp [cfgCore, bitC, nextGoB, hlt, hji, hj1, hne1, i1, hsj]
      · simp [cfgCore, bitC, topC, nextGoB, hlt]
    · have hcv : cfgCore hm (.flip s i .postAo) (nextGoB i) = topC .goA := by
        simp [nextGoB, hlt, cfgCore, topC, topIdle]
      rw [hcu, hcv]
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : j = i
        · subst hji
          cases w <;> simp [cfgCore, bitC, topC, hst, nextGoB, hlt,
            flipBit, flipBit0, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        · have hj1 : j.1 ≠ i.1 + 1 := by omega
          have hsj : s' j = s j := by simp [s', hji]
          simp [cfgCore, bitC, topC, nextGoB, hlt, hji, hj1, hsj]
      · cases t <;> simp [cfgCore, bitC, topC, nextGoB, hlt, topIdle]
  · have hval : bitVal s = bitVal s' + 2 ^ i.1 := bitVal_update_false s i hst
    have hcnt : bitCount s = bitCount s' + 1 := bitCount_update_false s i hst
    have hp : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
    have hp2 : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by ring
    simp only [cfgPhi, flipOff]
    have h1 : bitVal s' + (2 ^ (i.1 + 1) - 1) = bitVal s + (2 ^ i.1 - 1) := by omega
    have h2 : bitCount s' + (i.1 + 1) = bitCount s + i.1 := by omega
    rw [h1, h2]; omega

/-- Canonical next step from any `flip s i st` configuration. -/
theorem cfg_exists_next_flip {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (st : FlipSt) (hv : CfgValid (Cfg.flip s i st)) :
    ∃ (c' : Cfg m) (hv' : CfgValid c'),
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k hv) (cfgMatch hm k hv') ∧
      cfgPhi c' = cfgPhi (Cfg.flip s i st) + 1 := by
  cases st with
  | entry =>
      refine ⟨.flip s i (.race 0 0), hv,
        flip_local_step hm hk s i .entry (.race 0 0) hv .goA .bsw .a0
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
          (fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
  | race pa pb =>
      rcases pa with ⟨pa, hpa⟩
      match pa with
      | 0 =>
          refine ⟨.flip s i (.race ⟨1, by omega⟩ pb), hv,
            flip_local_step hm hk s i (.race ⟨0, hpa⟩ pb) (.race ⟨1, by omega⟩ pb) hv .a0 .b0 .e0
              (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
              (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
              (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
              (fun x => by
                rcases pb with ⟨pb, hpb⟩
                match pb with
                | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl
                | _ + 6 => omega),
            by simp [cfgPhi, flipOff]; omega⟩
      | 1 =>
          rcases pb with ⟨pb, hpb⟩
          match pb with
          | 0 =>
              refine ⟨.flip s i (.race ⟨1, hpa⟩ ⟨1, by omega⟩), hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨0, hpb⟩) (.race ⟨1, hpa⟩ ⟨1, by omega⟩) hv .goB .goA .bsw
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | 1 =>
              refine ⟨.flip s i (.race ⟨1, hpa⟩ ⟨2, by omega⟩), hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨1, hpb⟩) (.race ⟨1, hpa⟩ ⟨2, by omega⟩) hv .bsw .a1 .b1
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | 2 =>
              refine ⟨.flip s i (.race ⟨1, hpa⟩ ⟨3, by omega⟩), hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨2, hpb⟩) (.race ⟨1, hpa⟩ ⟨3, by omega⟩) hv .b1 .e1 .bm0
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | 3 =>
              refine ⟨.flip s i (.race ⟨1, hpa⟩ ⟨4, by omega⟩), hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨3, hpb⟩) (.race ⟨1, hpa⟩ ⟨4, by omega⟩) hv .bm0 .ao0 .bm1
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | 4 =>
              refine ⟨.flip s i (.race ⟨1, hpa⟩ ⟨5, by omega⟩), hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨4, hpb⟩) (.race ⟨1, hpa⟩ ⟨5, by omega⟩) hv .bm1 .am .bo0
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH, coreL])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | 5 =>
              refine ⟨.flip s i .mid, hv,
                flip_local_step hm hk s i (.race ⟨1, hpa⟩ ⟨5, hpb⟩) .mid hv .e0 .bm1 .am
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
                  (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
                  (fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | _ + 6 => omega
      | _ + 2 => omega
  | mid =>
      refine ⟨.flip s i .postAm, hv,
        flip_local_step hm hk s i .mid .postAm hv .am .bo1 .ao1
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreH])
          (fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
  | postAm =>
      refine ⟨.flip s i .postAo, hv,
        flip_local_step hm hk s i .postAm .postAo hv .ao1 .bm0 .ao0
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL]) rfl
          (fun b => by cases b <;> simp [BitV.sym, BitV.swap, coreL])
          (fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
  | postAo =>
      rcases bool_cases (s i) with hsi | hsi
      · rcases flip_postAo_false_core hm s i hv hsi with ⟨hv', hcf, hcore, hphi⟩
        exact ⟨_, hv', kBlockingStep_of_canFire hm hk hv hv' (hcf k) hcore, hphi⟩
      · rcases flip_postAo_true_core hm s i hv hsi with ⟨hv', hcf, hcore, hphi⟩
        exact ⟨_, hv', kBlockingStep_of_canFire hm hk hv hv' (hcf k) hcore, hphi⟩

/-- Helper: `postAm` when `A`-single fires (`ao1` / `ao0`). -/
private theorem cfg_step_flip_postAm_A {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (hv : CfgValid (Cfg.flip s i .postAm))
    {v : Core m}
    (hf : CanFire m hm (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipASingle0 .postAm))) v)
    (hacc' : IsAcceptable (bipGraph m hm k)
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1))
    (hp' : PadsMatched
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1)) :
    (∃ (c' : Cfg m) (hv' : CfgValid c'),
        blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1 = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.flip s i .postAm) + 1) ∨
      IsDead m hm k
        (blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1) := by
  have hos := flip_onlySingles hm k s i .postAm hv
  have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
  have h1b := (canFire_imp_blocking hm hk hf).2.1
  rcases bool_cases (s i) with hsi | hsi
  · have hvOr : v = bitC i .bm0 ∨ v = nextGoB i := by
      simpa [flipASingle0, hsi, BitV.sym, coreL] using hf.1
    rcases hvOr with rfl | rfl
    · have hv' : CfgValid (Cfg.flip s i .postAo) := hv
      left; refine ⟨.flip s i .postAo, hv',
        blockingMove_eq_cfgMatch hm hv hv' _ _
          (by simpa [flipASingle0, hsi, BitV.sym] using
            flip_local_core hm s i .postAm .postAo .ao1 .bm0 fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
    · right
      have hfB0 : FrozenB m (cfgMatch hm k hv) (bitC i .bo0) :=
        ⟨i, false, rfl,
         by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym],
         by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]⟩
      have hao1S := hf.2.1
      have huEq : bitC i (BitV.sym (s i) (flipASingle0 .postAm)) = bitC i .ao1 := by
        simp [flipASingle0, hsi, BitV.sym]
      by_cases hlt : i.1 + 1 < m
      · let i1 : Fin m := ⟨i.1 + 1, hlt⟩
        have hne : i1 ≠ i := by simp [i1, Fin.ext_iff]
        have hng : nextGoB i = bitC i1 .goB := by simp [nextGoB, hlt, i1]
        have hgoB : (cfgMatch hm k hv).val (Sum.inl (nextGoB i)) = Sum.inl (bitC i1 .goA) := by
          rcases bool_cases (s i1) with hb | hb <;>
            simp [hng, cfgMatch, mkCoreMatching, cfgCore, bitC, hne, hb, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        have hos1 : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i1 .goA) (bitC i .bo0) := by
          have hos0 : OnlySingles (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipASingle0 .postAm))) (bitC i .bo0) := by
            simpa [flipBSingle0, hsi, BitV.sym] using hos
          exact onlySingles_after_fire hos0 h1a h1b hao1S hgoB
        have hfB1 : FrozenB m (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .bo0) :=
          hfB0.preserve h1a h1b hao1S hgoB (fun i' b' hEq => by
            have hbi : i' = i ∧ b' = false := by
              cases b' <;> simp [BitV.sym, BitV.swap] at hEq; exact ⟨hEq.symm, rfl⟩
            rcases hbi with ⟨rfl, rfl⟩; simp [hsi, flipASingle0, hng, hne.symm, BitV.sym])
        refine isDead_frozenB_at_goA hm hk hacc' hp' hfB1 i1 (s i1) hos1
          (blockingMove_freed_core h1a h1b hgoB (by simp [huEq, hne]) (by simp [hng])) ?_ ?_ ?_
        · rw [blockingMove_keep_core h1a h1b hao1S hgoB (by simp [huEq, hne]) (by simp [hng]) (by simp)]
          rcases bool_cases (s i1) with hb | hb <;>
            simp [hb, cfgMatch, mkCoreMatching, cfgCore, bitC, hne, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        · rw [blockingMove_keep_core h1a h1b hao1S hgoB (by simp [huEq, hne])
                (by rw [hng]; cases s i1 <;> simp [BitV.sym, BitV.swap])
                (by cases s i1 <;> simp [BitV.sym, BitV.swap])]
          rcases bool_cases (s i1) with hb | hb <;>
            simp [hb, cfgMatch, mkCoreMatching, cfgCore, bitC, hne, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        · rw [blockingMove_keep_core h1a h1b hao1S hgoB (by simp [huEq, hne])
                (by rw [hng]; cases s i1 <;> simp [BitV.sym, BitV.swap])
                (by cases s i1 <;> simp [BitV.sym, BitV.swap])]
          rcases bool_cases (s i1) with hb | hb <;>
            simp [hb, cfgMatch, mkCoreMatching, cfgCore, bitC, hne, bitIdle, bitIdle0, BitV.sym, BitV.swap]
      · have hng : nextGoB i = topC .goB := by simp [nextGoB, hlt]
        have hgoB : (cfgMatch hm k hv).val (Sum.inl (nextGoB i)) = Sum.inl (topC .goA) := by
          simp [hng, cfgMatch, mkCoreMatching, cfgCore, topC, topIdle]
        have hos1 : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (topC .goA) (bitC i .bo0) := by
          have hos0 : OnlySingles (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipASingle0 .postAm))) (bitC i .bo0) := by
            simpa [flipBSingle0, hsi, BitV.sym] using hos
          exact onlySingles_after_fire hos0 h1a h1b hao1S hgoB
        have hfB1 : FrozenB m (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .bo0) :=
          hfB0.preserve h1a h1b hao1S hgoB (fun i' b' hEq => by
            have hbi : i' = i ∧ b' = false := by
              cases b' <;> simp [BitV.sym, BitV.swap] at hEq; exact ⟨hEq.symm, rfl⟩
            rcases hbi with ⟨rfl, rfl⟩; simp [hsi, flipASingle0, hng, BitV.sym])
        refine isDead_frozenB_at_topGoA hm hk hacc' hp' hfB1 hos1
          (blockingMove_freed_core h1a h1b hgoB (by simp [huEq]) (by simp [hng])) ?_
        rw [blockingMove_keep_core h1a h1b hao1S hgoB (by simp [huEq]) (by simp [hng]) (by simp)]
        simp [cfgMatch, mkCoreMatching, cfgCore, topC, topIdle]
  · have hvOr : v = bitC i .bm1 ∨ v = bitC i .retB := by
      simpa [flipASingle0, hsi, BitV.sym, BitV.swap, coreL] using hf.1
    rcases hvOr with rfl | rfl
    · have hv' : CfgValid (Cfg.flip s i .postAo) := hv
      left; refine ⟨.flip s i .postAo, hv',
        blockingMove_eq_cfgMatch hm hv hv' _ _
          (by simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using
            flip_local_core hm s i .postAm .postAo .ao1 .bm0 fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
    · right
      have hao0S := hf.2.1
      have huEq : bitC i (BitV.sym (s i) (flipASingle0 .postAm)) = bitC i .ao0 := by
        simp [flipASingle0, hsi, BitV.sym, BitV.swap]
      have hretB : (cfgMatch hm k hv).val (Sum.inl (bitC i .retB)) = Sum.inl (bitC i .retA) := by
        simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
      have hos1 : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .retA) (bitC i .bo1) := by
        have hos0 : OnlySingles (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipASingle0 .postAm))) (bitC i .bo1) := by
          simpa [flipBSingle0, hsi, BitV.sym, BitV.swap] using hos
        exact onlySingles_after_fire hos0 h1a h1b hao0S hretB
      have hretA1 := blockingMove_freed_core h1a h1b hretB (by simp [huEq]) (by simp)
      have hbo1_1 : (blockingMove (cfgMatch hm k hv) h1a h1b).val (Sum.inl (bitC i .bo1)) =
          Sum.inl (bitC i .bo1) := by
        rw [blockingMove_keep_core h1a h1b hao0S hretB (by simp [huEq]) (by simp) (by simp)]
        simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
      have hao1_1 : (blockingMove (cfgMatch hm k hv) h1a h1b).val (Sum.inl (bitC i .ao1)) =
          Sum.inl (bitC i .bm1) := by
        rw [blockingMove_keep_core h1a h1b hao0S hretB (by simp [huEq]) (by simp) (by simp)]
        simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
      by_cases hi0 : i.1 = 0
      · have hiEq : i = ⟨0, hm⟩ := Fin.ext hi0
        subst hiEq
        have hao0_1 : (blockingMove (cfgMatch hm k hv) h1a h1b).val (Sum.inl (bitC ⟨0, hm⟩ .ao0)) =
            Sum.inl (bitC ⟨0, hm⟩ .retB) := by
          rw [← huEq]; exact blockingMove_apply_left _ h1a h1b
        refine isDead_ao0_retB_zero hm hk hacc' hp' hos1 hretA1 hbo1_1 hao1_1 hao0_1 ?_ ?_ ?_ ?_ ?_ ?_
        all_goals
          rw [blockingMove_keep_core h1a h1b hao0S hretB (by simp [huEq]) (by simp) (by simp)]
          simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
      · have hiPos : 0 < i.1 := by omega
        have h0ne : (⟨0, hm⟩ : Fin m) ≠ i := by intro h; apply hi0; exact congrArg Fin.val h.symm
        have hs0 : s ⟨0, hm⟩ = false := hv ⟨0, hm⟩ hiPos
        refine isDead_ao0_retB_pos hm hk i hiPos i.1 le_rfl _ hacc' hp'
          ⟨i, true, rfl, hbo1_1, hao1_1⟩ hos1 hretA1 ?_ ?_ ?_ ?_ ?_
        · intro j hj
          have hjne : j ≠ i := fun h => by subst h; omega
          rw [blockingMove_keep_core h1a h1b hao0S hretB (by simp [huEq, hjne]) (by simp [hjne]) (by simp [hjne])]
          have hsj := hv j hj
          simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hjne, hsj, bitIdle, bitIdle0, BitV.sym]
        all_goals
          rw [blockingMove_keep_core h1a h1b hao0S hretB (by simp [huEq, h0ne]) (by simp [h0ne]) (by simp [h0ne])]
          simp [cfgMatch, mkCoreMatching, cfgCore, bitC, h0ne, hs0, bitIdle, bitIdle0, BitV.sym]

/-- Helper: `cfg_step_flip` when the `A`-single fires. -/
private theorem cfg_step_flip_A {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (st : FlipSt) (hv : CfgValid (Cfg.flip s i st))
    {v : Core m}
    (hf : CanFire m hm (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipASingle0 st))) v)
    (hacc' : IsAcceptable (bipGraph m hm k)
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1))
    (hp' : PadsMatched
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1)) :
    (∃ (c' : Cfg m) (hv' : CfgValid c'),
        blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1 = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.flip s i st) + 1) ∨
      IsDead m hm k
        (blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1) := by
  have hos := flip_onlySingles hm k s i st hv
  have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
  have h1b := (canFire_imp_blocking hm hk hf).2.1
  cases st with
  | entry =>
      have hvEq : v = bitC i (BitV.sym (s i) .bsw) := by
        rcases bool_cases (s i) with hb | hb <;>
          simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
      subst hvEq
      have hv' : CfgValid (Cfg.flip s i (.race 0 0)) := hv
      left; refine ⟨.flip s i (.race 0 0), hv',
        blockingMove_eq_cfgMatch hm hv hv' _ _
          (flip_local_core hm s i .entry (.race 0 0) .goA .bsw fun x => by cases x <;> rfl),
        by simp [cfgPhi, flipOff]⟩
  | race pa pb =>
      rcases pa with ⟨pa, hpa⟩
      match pa with
      | 0 =>
          have hvEq : v = bitC i (BitV.sym (s i) .b0) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          subst hvEq
          have hv' : CfgValid (Cfg.flip s i (.race ⟨1, by omega⟩ pb)) := hv
          left; refine ⟨.flip s i (.race ⟨1, by omega⟩ pb), hv',
            blockingMove_eq_cfgMatch hm hv hv' _ _
              (flip_local_core hm s i (.race ⟨0, hpa⟩ pb) (.race ⟨1, by omega⟩ pb)
                .a0 .b0 fun x => by
                  rcases pb with ⟨pb, hpb⟩
                  match pb with
                  | 0 | 1 | 2 | 3 | 4 | 5 => cases x <;> rfl
                  | _ + 6 => omega),
            by simp [cfgPhi, flipOff]; omega⟩
      | 1 =>
          rcases pb with ⟨pb, hpb⟩
          match pb with
          | 0 | 1 | 2 | 3 =>
              have hvEq : v = bitC i (BitV.sym (s i) .bm1) := by
                rcases bool_cases (s i) with hb | hb <;>
                  simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
              subst hvEq
              rcases bool_cases (s i) with hb | hb
              · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .e0) (bitC i .bm1) := by
                  simpa [flipASingle0, hb, BitV.sym] using hf
                exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .ao0) (by simp [coreH])
                  (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym]) hf')
              · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .e1) (bitC i .bm0) := by
                  simpa [flipASingle0, hb, BitV.sym, BitV.swap] using hf
                exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .ao1) (by simp [coreH])
                  (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]) hf')
          | 4 =>
              have hvEq : v = bitC i (BitV.sym (s i) .bm1) := by
                rcases bool_cases (s i) with hb | hb <;>
                  simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
              subst hvEq
              right
              have hBS : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .bm1))) =
                  Sum.inl (bitC i (BitV.sym (s i) .bm1)) := by
                rcases bool_cases (s i) with hb | hb <;>
                  simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]
              exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos h1a h1b hf.2.1 hBS)
          | 5 =>
              have hvEq : v = bitC i (BitV.sym (s i) .bm1) := by
                rcases bool_cases (s i) with hb | hb <;>
                  simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
              subst hvEq
              have hv' : CfgValid (Cfg.flip s i .mid) := hv
              left; refine ⟨.flip s i .mid, hv',
                blockingMove_eq_cfgMatch hm hv hv' _ _
                  (flip_local_core hm s i (.race ⟨1, hpa⟩ ⟨5, hpb⟩) .mid .e0 .bm1 fun x => by cases x <;> rfl),
                by simp [cfgPhi, flipOff]⟩
          | _ + 6 => omega
      | _ + 2 => omega
  | mid =>
      have hvOr : v = bitC i (BitV.sym (s i) .bo0) ∨ v = bitC i (BitV.sym (s i) .bo1) := by
        rcases bool_cases (s i) with hb | hb
        · simpa [flipASingle0, hb, BitV.sym, coreL] using hf.1
        · have h' : v = bitC i .bo0 ∨ v = bitC i .bo1 := by
            simpa [flipASingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          simpa [hb, BitV.sym, BitV.swap] using h'.symm
      rcases hvOr with rfl | rfl
      · right
        have hBS : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .bo0))) =
            Sum.inl (bitC i (BitV.sym (s i) .bo0)) := by
          rcases bool_cases (s i) with hb | hb <;>
            simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]
        exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos h1a h1b hf.2.1 hBS)
      · have hv' : CfgValid (Cfg.flip s i .postAm) := hv
        left; refine ⟨.flip s i .postAm, hv',
          blockingMove_eq_cfgMatch hm hv hv' _ _
            (flip_local_core hm s i .mid .postAm .am .bo1 fun x => by cases x <;> rfl),
          by simp [cfgPhi, flipOff]⟩
  | postAm => exact cfg_step_flip_postAm_A hm hk s i hv hf hacc' hp'
  | postAo =>
      rcases bool_cases (s i) with hsi | hsi
      · have hvOr : v = bitC i .bm1 ∨ v = bitC i .retB := by
          simpa [flipASingle0, hsi, BitV.sym, coreL] using hf.1
        rcases hvOr with rfl | rfl
        · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .ao0) (bitC i .bm1) := by
            simpa [flipASingle0, hsi, BitV.sym] using hf
          exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .e0) (by simp [coreH])
            (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]) hf')
        · rcases flip_postAo_false_core hm s i hv hsi with ⟨hv', _, hcore, hphi⟩
          left; refine ⟨_, hv', blockingMove_eq_cfgMatch hm hv hv' _ _
            (by simpa [flipASingle0, hsi, BitV.sym] using hcore), hphi⟩
      · have hvOr : v = bitC i .bm0 ∨ v = nextGoB i := by
          simpa [flipASingle0, hsi, BitV.sym, BitV.swap, coreL] using hf.1
        rcases hvOr with rfl | rfl
        · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .ao1) (bitC i .bm0) := by
            simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using hf
          exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .e1) (by simp [coreH])
            (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]) hf')
        · rcases flip_postAo_true_core hm s i hv hsi with ⟨hv', _, hcore, hphi⟩
          left; refine ⟨_, hv', blockingMove_eq_cfgMatch hm hv hv' _ _
            (by simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using hcore), hphi⟩

/-- Helper: `cfg_step_flip` when the `B`-single fires. -/
private theorem cfg_step_flip_B {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (st : FlipSt) (hv : CfgValid (Cfg.flip s i st))
    {v : Core m}
    (hf : CanFire m hm (cfgMatch hm k hv) (bitC i (BitV.sym (s i) (flipBSingle0 st))) v)
    (hacc' : IsAcceptable (bipGraph m hm k)
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1))
    (hp' : PadsMatched
      (blockingMove (cfgMatch hm k hv)
        ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
        (canFire_imp_blocking hm hk hf).2.1)) :
    (∃ (c' : Cfg m) (hv' : CfgValid c'),
        blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1 = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.flip s i st) + 1) ∨
      IsDead m hm k
        (blockingMove (cfgMatch hm k hv)
          ((bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1)
          (canFire_imp_blocking hm hk hf).2.1) := by
  have hos := flip_onlySingles hm k s i st hv
  have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
  have h1b := (canFire_imp_blocking hm hk hf).2.1
  cases st with
  | entry =>
      have hvEq : v = bitC i (BitV.sym (s i) .goA) := by
        rcases bool_cases (s i) with hb | hb <;>
          simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
      subst hvEq
      right
      have hAS : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .goA))) =
          Sum.inl (bitC i (BitV.sym (s i) .goA)) := by
        rcases bool_cases (s i) with hb | hb <;>
          simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]
      exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos.symm h1a h1b hf.2.1 hAS)
  | race pa pb =>
      rcases pb with ⟨pb, hpb⟩
      match pb with
      | 0 =>
          have hvEq : v = bitC i (BitV.sym (s i) .goA) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          subst hvEq
          have hv' : CfgValid (Cfg.flip s i (.race pa ⟨1, by omega⟩)) := hv
          left; refine ⟨.flip s i (.race pa ⟨1, by omega⟩), hv',
            blockingMove_eq_cfgMatch hm hv hv' _ _
              (flip_local_core hm s i (.race pa ⟨0, hpb⟩) (.race pa ⟨1, by omega⟩) .goB .goA fun x => by
                rcases pa with ⟨pa, hpa⟩
                match pa with
                | 0 | 1 => cases x <;> rfl
                | _ + 2 => omega),
            by simp [cfgPhi, flipOff]; omega⟩
      | 1 =>
          have hvOr : v = bitC i (BitV.sym (s i) .a0) ∨ v = bitC i (BitV.sym (s i) .a1) := by
            rcases bool_cases (s i) with hb | hb
            · simpa [flipBSingle0, hb, BitV.sym, coreL] using hf.1
            · have h' : v = bitC i .a0 ∨ v = bitC i .a1 := by
                simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
              simpa [hb, BitV.sym, BitV.swap] using h'.symm
          rcases hvOr with rfl | rfl
          · rcases pa with ⟨pa, hpa⟩
            match pa with
            | 0 =>
                right
                have hAS : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .a0))) =
                    Sum.inl (bitC i (BitV.sym (s i) .a0)) := by
                  rcases bool_cases (s i) with hb | hb <;>
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]
                exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos.symm h1a h1b hf.2.1 hAS)
            | 1 =>
                right
                rcases bool_cases (s i) with hsi | hsi
                · have hbswS := hf.2.1
                  have ha0 : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .a0))) = Sum.inl (bitC i .b0) := by
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]
                  have hos' : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .b0) (bitC i .e0) := by
                    have hos0 : OnlySingles (cfgMatch hm k hv)
                        (bitC i (BitV.sym (s i) (flipBSingle0 (.race ⟨1, hpa⟩ ⟨1, hpb⟩)))) (bitC i .e0) := by
                      simpa [flipASingle0, hsi, BitV.sym] using hos.symm
                    exact onlySingles_after_fire hos0 h1a h1b hbswS ha0
                  refine isDead_pair0 hm hk hacc' hp' i hos'
                    (blockingMove_freed_core h1a h1b ha0 (by simp [hsi, flipBSingle0, BitV.sym]) (by simp [hsi, BitV.sym])) ?_ ?_
                  · rw [blockingMove_keep_core h1a h1b hbswS ha0 (by simp [hsi, flipBSingle0, BitV.sym]) (by simp [hsi, BitV.sym]) (by simp)]
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]
                  · rw [blockingMove_keep_core h1a h1b hbswS ha0 (by simp [hsi, flipBSingle0, BitV.sym]) (by simp [hsi, BitV.sym]) (by simp)]
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]
                · have hbswS := hf.2.1
                  have ha1 : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .a0))) = Sum.inl (bitC i .b1) := by
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
                  have hos' : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .b1) (bitC i .e1) := by
                    have hos0 : OnlySingles (cfgMatch hm k hv)
                        (bitC i (BitV.sym (s i) (flipBSingle0 (.race ⟨1, hpa⟩ ⟨1, hpb⟩)))) (bitC i .e1) := by
                      simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using hos.symm
                    exact onlySingles_after_fire hos0 h1a h1b hbswS ha1
                  refine isDead_pair1 hm hk hacc' hp' i hos'
                    (blockingMove_freed_core h1a h1b ha1 (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap])) ?_ ?_
                  · rw [blockingMove_keep_core h1a h1b hbswS ha1 (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap]) (by simp)]
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
                  · rw [blockingMove_keep_core h1a h1b hbswS ha1 (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap]) (by simp)]
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
            | _ + 2 => omega
          · have hv' : CfgValid (Cfg.flip s i (.race pa ⟨2, by omega⟩)) := hv
            left; refine ⟨.flip s i (.race pa ⟨2, by omega⟩), hv',
              blockingMove_eq_cfgMatch hm hv hv' _ _
                (flip_local_core hm s i (.race pa ⟨1, hpb⟩) (.race pa ⟨2, by omega⟩) .bsw .a1 fun x => by
                  rcases pa with ⟨pa, hpa⟩
                  match pa with
                  | 0 | 1 => cases x <;> rfl
                  | _ + 2 => omega),
              by simp [cfgPhi, flipOff]; omega⟩
      | 2 =>
          have hvEq : v = bitC i (BitV.sym (s i) .e1) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          subst hvEq
          have hv' : CfgValid (Cfg.flip s i (.race pa ⟨3, by omega⟩)) := hv
          left; refine ⟨.flip s i (.race pa ⟨3, by omega⟩), hv',
            blockingMove_eq_cfgMatch hm hv hv' _ _
              (flip_local_core hm s i (.race pa ⟨2, hpb⟩) (.race pa ⟨3, by omega⟩) .b1 .e1 fun x => by
                rcases pa with ⟨pa, hpa⟩
                match pa with
                | 0 | 1 => cases x <;> rfl
                | _ + 2 => omega),
            by simp [cfgPhi, flipOff]; omega⟩
      | 3 =>
          have hvOr : v = bitC i (BitV.sym (s i) .am) ∨ v = bitC i (BitV.sym (s i) .ao0) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          rcases hvOr with rfl | rfl
          · rcases bool_cases (s i) with hsi | hsi
            · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bm0) (bitC i .am) := by
                simpa [flipBSingle0, hsi, BitV.sym] using hf
              exact False.elim (not_canFire_bm0_am_bo0 hm i
                (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym]) hf')
            · right
              have hbm1S := hf.2.1
              have ham : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .am))) = Sum.inl (bitC i .bo1) := by
                simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
              rcases pa with ⟨pa, hpa⟩
              match pa with
              | 0 =>
                  have hos' : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .a1) (bitC i .bo1) := by
                    have hos0 : OnlySingles (cfgMatch hm k hv)
                        (bitC i (BitV.sym (s i) (flipBSingle0 (.race ⟨0, hpa⟩ ⟨3, hpb⟩)))) (bitC i .a1) := by
                      simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using hos.symm
                    exact (onlySingles_after_fire hos0 h1a h1b hbm1S ham).symm
                  refine isDead_bo1_am_a1 hm hk hacc' hp' i hos' ?_
                    (blockingMove_freed_core h1a h1b ham (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap])) ?_ ?_
                  all_goals
                    rw [blockingMove_keep_core h1a h1b hbm1S ham (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap]) (by simp)]
                    simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
              | 1 =>
                  have hos' : OnlySingles (blockingMove (cfgMatch hm k hv) h1a h1b) (bitC i .e1) (bitC i .bo1) := by
                    have hos0 : OnlySingles (cfgMatch hm k hv)
                        (bitC i (BitV.sym (s i) (flipBSingle0 (.race ⟨1, hpa⟩ ⟨3, hpb⟩)))) (bitC i .e1) := by
                      simpa [flipASingle0, hsi, BitV.sym, BitV.swap] using hos.symm
                    exact (onlySingles_after_fire hos0 h1a h1b hbm1S ham).symm
                  refine isDead_bo1_am_e1 hm hk hacc' hp' i hos'
                    (blockingMove_freed_core h1a h1b ham (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap])) ?_
                  rw [blockingMove_keep_core h1a h1b hbm1S ham (by simp [hsi, flipBSingle0, BitV.sym, BitV.swap]) (by simp [hsi, BitV.sym, BitV.swap]) (by simp)]
                  simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hsi, flipBit, flipBit0, BitV.sym, BitV.swap]
              | _ + 2 => omega
          · have hv' : CfgValid (Cfg.flip s i (.race pa ⟨4, by omega⟩)) := hv
            left; refine ⟨.flip s i (.race pa ⟨4, by omega⟩), hv',
              blockingMove_eq_cfgMatch hm hv hv' _ _
                (flip_local_core hm s i (.race pa ⟨3, hpb⟩) (.race pa ⟨4, by omega⟩) .bm0 .ao0 fun x => by
                  rcases pa with ⟨pa, hpa⟩
                  match pa with
                  | 0 | 1 => cases x <;> rfl
                  | _ + 2 => omega),
              by simp [cfgPhi, flipOff]; omega⟩
      | 4 =>
          have hvOr : v = bitC i (BitV.sym (s i) .am) ∨ v = bitC i (BitV.sym (s i) .ao1) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          rcases hvOr with rfl | rfl
          · have hv' : CfgValid (Cfg.flip s i (.race pa ⟨5, by omega⟩)) := hv
            left; refine ⟨.flip s i (.race pa ⟨5, by omega⟩), hv',
              blockingMove_eq_cfgMatch hm hv hv' _ _
                (flip_local_core hm s i (.race pa ⟨4, hpb⟩) (.race pa ⟨5, by omega⟩) .bm1 .am fun x => by
                  rcases pa with ⟨pa, hpa⟩
                  match pa with
                  | 0 | 1 => cases x <;> rfl
                  | _ + 2 => omega),
              by simp [cfgPhi, flipOff]; omega⟩
          · rcases bool_cases (s i) with hb | hb
            · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bm1) (bitC i .ao1) := by
                simpa [flipBSingle0, hb, BitV.sym] using hf
              exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bo1) (by simp [coreH])
                (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym]) hf')
            · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bm0) (bitC i .ao0) := by
                simpa [flipBSingle0, hb, BitV.sym, BitV.swap] using hf
              exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bo0) (by simp [coreH])
                (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]) hf')
      | 5 =>
          have hvEq : v = bitC i (BitV.sym (s i) .ao0) := by
            rcases bool_cases (s i) with hb | hb <;>
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
          subst hvEq
          rcases bool_cases (s i) with hb | hb
          · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bo0) (bitC i .ao0) := by
              simpa [flipBSingle0, hb, BitV.sym] using hf
            exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bm0) (by simp [coreH])
              (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym]) hf')
          · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bo1) (bitC i .ao1) := by
              simpa [flipBSingle0, hb, BitV.sym, BitV.swap] using hf
            exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bm1) (by simp [coreH])
              (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]) hf')
      | _ + 6 => omega
  | mid | postAm =>
      have hvEq : v = bitC i (BitV.sym (s i) .ao0) := by
        rcases bool_cases (s i) with hb | hb <;>
          simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
      subst hvEq
      rcases bool_cases (s i) with hb | hb
      · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bo0) (bitC i .ao0) := by
          simpa [flipBSingle0, hb, BitV.sym] using hf
        exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bm0) (by simp [coreH])
          (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym]) hf')
      · have hf' : CanFire m hm (cfgMatch hm k hv) (bitC i .bo1) (bitC i .ao1) := by
          simpa [flipBSingle0, hb, BitV.sym, BitV.swap] using hf
        exact False.elim (not_canFire_of_mem_coreH hm (h := bitC i .bm1) (by simp [coreH])
          (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]) hf')
  | postAo =>
      have hvEq : v = bitC i (BitV.sym (s i) .ao0) := by
        rcases bool_cases (s i) with hb | hb <;>
          simpa [flipBSingle0, hb, BitV.sym, BitV.swap, coreL] using hf.1
      subst hvEq
      right
      have hAS : (cfgMatch hm k hv).val (Sum.inl (bitC i (BitV.sym (s i) .ao0))) =
          Sum.inl (bitC i (BitV.sym (s i) .ao0)) := by
        rcases bool_cases (s i) with hb | hb <;>
          simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hb, flipBit, flipBit0, BitV.sym, BitV.swap]
      exact isDead_of_noSingle hm hk hacc' hp' (noSingle_after_pair hos.symm h1a h1b hf.2.1 hAS)

/-- Full step classification from any `flip s i st` configuration. -/
theorem cfg_step_flip {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (st : FlipSt) (hv : CfgValid (Cfg.flip s i st))
    {μ' : Matching (BipV m k)}
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) μ') :
    (∃ (c' : Cfg m) (hv' : CfgValid c'), μ' = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.flip s i st) + 1) ∨
      IsDead m hm k μ' := by
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk (cfgMatch_padsMatched hm k hv) hst
  have hos := flip_onlySingles hm k s i st hv
  rw [kBlockingStep_iff_canFire hm hk (cfgMatch_isAcceptable hm k hv)
    (cfgMatch_padsMatched hm k hv)] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · exact cfg_step_flip_A hm hk s i st hv hf hacc' hp'
  · exact cfg_step_flip_B hm hk s i st hv hf hacc' hp'

end Roommates.Convergence.BipExp
