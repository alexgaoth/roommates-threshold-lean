import Convergence.ShortestPathExpBipDead

/-
Live configuration space `Cfg m`, validity invariant `CfgValid`, matching map `cfgMatch`,
initial matching `bipStart`, and exact distance potential `cfgPhi` for
`Convergence.ShortestPathExpBip`, including `cfgPhi_init`, `cfgPhi_term`, and `exp_le_cfgPhi_term`.
-/

namespace Roommates.Convergence.BipExp

/-- Local state of the active bit during a `flip` configuration. -/
inductive FlipSt
  | entry
  | race (pa : Fin 2) (pb : Fin 6)
  | mid
  | postAm
  | postAo
  deriving DecidableEq, Repr

/-- Exact live configuration space of the bipartite exponential counter. -/
inductive Cfg (m : ℕ)
  | flip (s : Fin m → Bool) (i : Fin m) (st : FlipSt)
  | carry (s : Fin m → Bool) (i : Fin m) (pa : Fin 3)
  | ret (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ)
  | top (aDone bDone : Bool)

/-- Validity invariant on a configuration `c : Cfg m`. -/
def CfgValid {m : ℕ} : Cfg m → Prop
  | .flip s i _ => ∀ j : Fin m, j.1 < i.1 → s j = false
  | .carry s i pa => (∀ j : Fin m, j.1 ≤ i.1 → s j = false) ∧ (i.1 + 1 = m → pa.1 < 2)
  | .ret s i pa pb =>
      s i = true ∧ (∀ j : Fin m, j.1 < i.1 → s j = false) ∧
      1 ≤ pa ∧ pa ≤ i.1 + 4 ∧ pb ≤ pa ∧ pb ≤ i.1 + 1
  | .top _ _ => True

/-- Local partner map on the active bit in `flip` when `b = false`. -/
def flipBit0 : FlipSt → BitV → BitV
  | .entry, x =>
      match x with
      | .goA => .goA | .goB => .goB
      | _ => bitIdle0 x
  | .race pa pb, x =>
      match x with
      | .retA => .retB | .retB => .retA
      | .bo1 => .ao1 | .ao1 => .bo1
      | .a0 => if pa.1 = 0 then .a0 else .b0
      | .b0 => if pa.1 = 0 then .e0 else .a0
      | .e0 => if pa.1 = 0 then .b0 else .e0
      | .goB => if pb.1 = 0 then .goB else .goA
      | .goA => if pb.1 = 0 then .bsw else .goB
      | .bsw => if pb.1 = 0 then .goA else if pb.1 = 1 then .bsw else .a1
      | .a1 => if pb.1 ≤ 1 then .b1 else .bsw
      | .b1 => if pb.1 ≤ 1 then .a1 else if pb.1 = 2 then .b1 else .e1
      | .e1 => if pb.1 ≤ 2 then .bm0 else .b1
      | .bm0 => if pb.1 ≤ 2 then .e1 else if pb.1 = 3 then .bm0 else .ao0
      | .ao0 => if pb.1 ≤ 3 then .bm1 else .bm0
      | .bm1 => if pb.1 ≤ 3 then .ao0 else if pb.1 = 4 then .bm1 else .am
      | .am => if pb.1 ≤ 4 then .bo0 else .bm1
      | .bo0 => if pb.1 ≤ 4 then .am else .bo0
  | .mid, x =>
      match x with
      | .goA => .goB | .goB => .goA | .retA => .retB | .retB => .retA
      | .bsw => .a1 | .a1 => .bsw | .b1 => .e1 | .e1 => .b1
      | .a0 => .b0 | .b0 => .a0 | .e0 => .bm1 | .bm1 => .e0
      | .bm0 => .ao0 | .ao0 => .bm0 | .bo1 => .ao1 | .ao1 => .bo1
      | .am => .am | .bo0 => .bo0
  | .postAm, x =>
      match x with
      | .goA => .goB | .goB => .goA | .retA => .retB | .retB => .retA
      | .bsw => .a1 | .a1 => .bsw | .b1 => .e1 | .e1 => .b1
      | .a0 => .b0 | .b0 => .a0 | .e0 => .bm1 | .bm1 => .e0
      | .bm0 => .ao0 | .ao0 => .bm0 | .am => .bo1 | .bo1 => .am
      | .ao1 => .ao1 | .bo0 => .bo0
  | .postAo, x =>
      match x with
      | .goA => .goB | .goB => .goA | .retA => .retB | .retB => .retA
      | .bsw => .a1 | .a1 => .bsw | .b1 => .e1 | .e1 => .b1
      | .a0 => .b0 | .b0 => .a0 | .e0 => .bm1 | .bm1 => .e0
      | .ao1 => .bm0 | .bm0 => .ao1 | .am => .bo1 | .bo1 => .am
      | .ao0 => .ao0 | .bo0 => .bo0

theorem flipBit0_involutive (st : FlipSt) : Function.Involutive (flipBit0 st) := by
  intro x
  cases st with
  | entry => cases x <;> rfl
  | race pa pb =>
      rcases pa with ⟨pa, hpa⟩; rcases pb with ⟨pb, hpb⟩
      match pa, pb with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 => cases x <;> rfl
      | _ + 2, _ | _, _ + 6 => omega
  | mid => cases x <;> rfl
  | postAm => cases x <;> rfl
  | postAo => cases x <;> rfl

/-- Symmetric local partner map on the active bit in `flip` for value `b`. -/
def flipBit (b : Bool) (st : FlipSt) (x : BitV) : BitV :=
  BitV.sym b (flipBit0 st (BitV.sym b x))

theorem flipBit_involutive (b : Bool) (st : FlipSt) : Function.Involutive (flipBit b st) := by
  intro x; unfold flipBit; rw [BitV.sym_sym, flipBit0_involutive, BitV.sym_sym]

/-- Local partner map on the receiver bit `i + 1` during `carry` (for `x ≠ .goB`, when `b = false`). -/
def carryNextBit0 (pa : Fin 3) : BitV → BitV
  | .goB => .goB
  | .goA => if pa.1 = 0 then .goA else .bsw
  | .bsw => if pa.1 = 0 then .a0 else .goA
  | .a0 => if pa.1 = 0 then .bsw else if pa.1 = 1 then .a0 else .b0
  | .b0 => if pa.1 ≤ 1 then .e0 else .a0
  | .e0 => if pa.1 ≤ 1 then .b0 else .e0
  | x => bitIdle0 x

theorem carryNextBit0_involutive (pa : Fin 3) : Function.Involutive (carryNextBit0 pa) := by
  intro x; rcases pa with ⟨pa, hpa⟩
  match pa with
  | 0 | 1 | 2 => cases x <;> rfl
  | _ + 3 => omega

def carryNextBit (b : Bool) (pa : Fin 3) (x : BitV) : BitV :=
  BitV.sym b (carryNextBit0 pa (BitV.sym b x))

theorem carryNextBit_involutive (b : Bool) (pa : Fin 3) : Function.Involutive (carryNextBit b pa) := by
  intro x; unfold carryNextBit; rw [BitV.sym_sym, carryNextBit0_involutive, BitV.sym_sym]

theorem carryNextBit_goB (b : Bool) (pa : Fin 3) : carryNextBit b pa .goB = .goB := by
  cases b <;> rfl

theorem carryNextBit_ne_goB (b : Bool) (pa : Fin 3) {x : BitV} (hx : x ≠ .goB) :
    carryNextBit b pa x ≠ .goB := by
  intro h; have := congrArg (carryNextBit b pa) h
  rw [carryNextBit_involutive, carryNextBit_goB] at this; exact hx this

theorem bitIdle_closed_ret (b : Bool) {v : BitV}
    (h1 : v ≠ .retA) (h2 : v ≠ .retB) (h3 : b = true → v ≠ .ao0 ∧ v ≠ .bo0) :
    bitIdle b v ≠ .retA ∧ bitIdle b v ≠ .retB ∧
      (b = true → bitIdle b v ≠ .ao0 ∧ bitIdle b v ≠ .bo0) := by
  cases b <;> cases v <;> simp_all [bitIdle, bitIdle0, BitV.sym, BitV.swap]

theorem carryNextBit_closed_ret (b : Bool) (d : Fin 3) {v : BitV}
    (h0 : v ≠ .goB) (h1 : v ≠ .retA) (h2 : v ≠ .retB) (h3 : b = true → v ≠ .ao0 ∧ v ≠ .bo0) :
    carryNextBit b d v ≠ .goB ∧ carryNextBit b d v ≠ .retA ∧ carryNextBit b d v ≠ .retB ∧
      (b = true → carryNextBit b d v ≠ .ao0 ∧ carryNextBit b d v ≠ .bo0) := by
  rcases d with ⟨d, hd⟩
  match d with
  | 0 | 1 | 2 => cases b <;> cases v <;> simp_all [carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
  | _ + 3 => omega

theorem bitIdle_false_closed_carry {v : BitV} (h1 : v ≠ .ao1) (h2 : v ≠ .bo1) :
    bitIdle false v ≠ .ao1 ∧ bitIdle false v ≠ .bo1 := by
  cases v <;> simp_all [bitIdle, bitIdle0, BitV.sym]

/-- Core partner map for `cfgMatch c`. -/
def cfgCore {m : ℕ} (hm : 1 ≤ m) : Cfg m → Core m → Core m
  | .flip s i st, .inl (j, x) =>
      if j = i then bitC j (flipBit (s i) st x) else bitC j (bitIdle (s j) x)
  | .flip _ _ _, .inr t => topC (topIdle t)
  | .carry s i pa, .inl (j, x) =>
      if j = i then
        if x = .ao1 then nextGoB i
        else if x = .bo1 then bitC i .bo1
        else bitC i (bitIdle false x)
      else if j.1 = i.1 + 1 then
        if x = .goB then bitC i .ao1
        else bitC j (carryNextBit (s j) pa x)
      else
        bitC j (bitIdle (s j) x)
  | .carry _ i pa, .inr t =>
      if i.1 + 1 < m then topC (topIdle t)
      else
        match t with
        | .goB => bitC i .ao1
        | .midA => topC .finB | .finB => topC .midA
        | .goA => if pa.1 = 0 then topC .goA else topC .midB
        | .midB => if pa.1 = 0 then topC .finA else topC .goA
        | .finA => if pa.1 = 0 then topC .midB else topC .finA
  | .ret _ _ _ _, .inr t => topC (topIdle t)
  | .ret s i pa pb, .inl (j, x) =>
      if i.1 < j.1 then bitC j (bitIdle (s j) x)
      else if x = .retA then
        if i.1 + 1 < j.1 + pa then
          if i.1 + 1 < j.1 + pb then bitC j .retB
          else if h0 : 0 < j.1 then bitC ⟨j.1 - 1, by omega⟩ .retB
          else bitC ⟨0, hm⟩ .goB
        else if j.1 + pa = i.1 + 1 then bitC j .retA
        else bitC j .retB
      else if x = .retB then
        if i.1 + 1 < j.1 + pb then bitC j .retA
        else if j.1 + pb = i.1 + 1 then bitC j .retB
        else if j.1 + pa < i.1 + 1 then bitC j .retA
        else if hj : j.1 < i.1 then bitC ⟨j.1 + 1, by omega⟩ .retA
        else bitC i .ao0
      else if j = i ∧ x = .ao0 then
        if pb = 0 then bitC i .retB else bitC i .bo0
      else if j = i ∧ x = .bo0 then
        if pb = 0 then bitC i .bo0 else bitC i .ao0
      else if j.1 = 0 ∧ ¬ pa ≤ i.1 + 1 then
        if x = .goB then bitC ⟨0, hm⟩ .retA
        else
          let d : Fin 3 := if pa = i.1 + 2 then 0 else if pa = i.1 + 3 then 1 else 2
          bitC j (carryNextBit (s j) d x)
      else bitC j (bitIdle (s j) x)
  | .top _ _, .inl (j, x) => bitC j (bitIdle false x)
  | .top aDone bDone, .inr t =>
      match t with
      | .goA => if aDone then topC .midB else topC .goA
      | .midB => if aDone then topC .goA else topC .finA
      | .finA => if aDone then topC .finA else topC .midB
      | .goB => if bDone then topC .midA else topC .goB
      | .midA => if bDone then topC .goB else topC .finB
      | .finB => if bDone then topC .finB else topC .midA

theorem cfgCore_involutive {m : ℕ} (hm : 1 ≤ m) {c : Cfg m} (hv : CfgValid c) :
    Function.Involutive (cfgCore hm c) := by
  intro x
  cases c with
  | flip s i st =>
      rcases x with ⟨j, v⟩ | t
      · by_cases h : j = i
        · subst h; simp only [cfgCore, bitC, ↓reduceIte]; rw [flipBit_involutive]
        · simp only [cfgCore, bitC, h, ↓reduceIte]; rw [bitIdle_involutive]
      · simp only [cfgCore, topC]; rw [topIdle_involutive]
  | top aDone bDone =>
      rcases x with ⟨j, v⟩ | t
      · simp only [cfgCore, bitC]; rw [bitIdle_involutive]
      · cases aDone <;> cases bDone <;> cases t <;> rfl
  | carry s i pa =>
      rcases hv with ⟨_, hpaM⟩
      rcases x with ⟨j, v⟩ | t
      · by_cases hji : j = i
        · subst hji
          by_cases hao : v = .ao1
          · subst hao
            simp only [cfgCore, ↓reduceIte]
            unfold nextGoB
            split_ifs with hlt
            · have hne : (⟨j.1 + 1, hlt⟩ : Fin m) ≠ j := by simp [Fin.ext_iff]
              simp [bitC, hne]
            · simp [hlt]
          · by_cases hbo : v = .bo1
            · subst hbo; simp [cfgCore, bitC]
            · have hcl := bitIdle_false_closed_carry hao hbo
              simp only [cfgCore, bitC, ↓reduceIte, hao, hbo, hcl.1, hcl.2]
              rw [bitIdle_involutive]
        · by_cases h1 : j.1 = i.1 + 1
          · by_cases hgb : v = .goB
            · subst hgb
              have hlt : i.1 + 1 < m := by omega
              have hjEq : (⟨i.1 + 1, hlt⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              simp [cfgCore, bitC, hji, h1, nextGoB, hlt, hjEq]
            · have hcl := carryNextBit_ne_goB (s j) pa hgb
              simp only [cfgCore, bitC, hji, h1, hgb, hcl, ↓reduceIte]
              rw [carryNextBit_involutive]
          · simp only [cfgCore, bitC, hji, h1, ↓reduceIte]
            rw [bitIdle_involutive]
      · by_cases hlt : i.1 + 1 < m
        · simp only [cfgCore, topC, hlt, ↓reduceIte]; rw [topIdle_involutive]
        · rcases pa with ⟨pa, hpa⟩
          have hpa2 : pa < 2 := hpaM (by omega)
          match pa with
          | 0 => cases t <;> simp [cfgCore, bitC, topC, nextGoB, hlt]
          | 1 => cases t <;> simp [cfgCore, bitC, topC, nextGoB, hlt]
          | _ + 2 => omega
  | ret s i pa pb =>
      rcases hv with ⟨hsi, hslow, hpa1, hpa4, hpbpa, hpb1⟩
      rcases x with ⟨j, v⟩ | t
      · by_cases hji : i.1 < j.1
        · simp only [cfgCore, bitC, hji, ↓reduceIte]; rw [bitIdle_involutive]
        · by_cases hrA : v = .retA
          · subst hrA
            change cfgCore hm (.ret s i pa pb) (if i.1 < j.1 then _ else if BitV.retA = .retA then
              if i.1 + 1 < j.1 + pa then
                if i.1 + 1 < j.1 + pb then bitC j .retB
                else if h0 : 0 < j.1 then bitC ⟨j.1 - 1, by omega⟩ .retB
                else bitC ⟨0, hm⟩ .goB
              else if j.1 + pa = i.1 + 1 then bitC j .retA
              else bitC j .retB
            else _) = _
            simp only [hji, ↓reduceIte]
            split_ifs with h1 h2 h3 h4
            · simp [cfgCore, bitC, hji, h2]
            · have hle : ¬ i.1 < j.1 - 1 := by omega
              have ha1 : ¬ i.1 + 1 < j.1 - 1 + pb := by omega
              have ha2 : j.1 - 1 + pb ≠ i.1 + 1 := by omega
              have ha3 : ¬ j.1 - 1 + pa < i.1 + 1 := by omega
              have ha4 : j.1 - 1 < i.1 := by omega
              have hEq : (⟨j.1 - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              simp [cfgCore, bitC, hle, ha1, ha2, ha3, ha4, hEq]
            · have hz : j.1 = 0 := by omega
              have hj0 : j = ⟨0, hm⟩ := Fin.ext hz
              have hle0 : ¬ i.1 < 0 := by omega
              have hnpa : ¬ pa ≤ i.1 + 1 := by omega
              simp [cfgCore, bitC, hle0, hnpa, hj0]
            · simp [cfgCore, bitC, hji, h4]
            · have ha1 : ¬ i.1 + 1 < j.1 + pb := by omega
              have ha2 : j.1 + pb ≠ i.1 + 1 := by omega
              have ha3 : j.1 + pa < i.1 + 1 := by omega
              simp [cfgCore, bitC, hji, ha1, ha2, ha3]
          · by_cases hrB : v = .retB
            · subst hrB
              change cfgCore hm (.ret s i pa pb) (if i.1 < j.1 then _ else if BitV.retB = .retA then _ else if BitV.retB = .retB then
                if i.1 + 1 < j.1 + pb then bitC j .retA
                else if j.1 + pb = i.1 + 1 then bitC j .retB
                else if j.1 + pa < i.1 + 1 then bitC j .retA
                else if hj : j.1 < i.1 then bitC ⟨j.1 + 1, by omega⟩ .retA
                else bitC i .ao0
              else _) = _
              simp only [hji, reduceCtorEq, ↓reduceIte]
              split_ifs with h1 h2 h3 h4
              · have hpaGt : i.1 + 1 < j.1 + pa := by omega
                simp [cfgCore, bitC, hji, hpaGt, h1]
              · simp [cfgCore, bitC, hji, h2]
              · have hpaGt : ¬ i.1 + 1 < j.1 + pa := by omega
                have hpaNe : j.1 + pa ≠ i.1 + 1 := by omega
                simp [cfgCore, bitC, hji, hpaGt, hpaNe]
              · have hle : ¬ i.1 < j.1 + 1 := by omega
                have hpaGt : i.1 + 1 < j.1 + 1 + pa := by omega
                have hpbLe : ¬ i.1 + 1 < j.1 + 1 + pb := by omega
                have hpos : 0 < j.1 + 1 := by omega
                simp [cfgCore, bitC, hle, hpaGt, hpbLe, hpos]
              · have hjeq : j = i := Fin.ext (by omega)
                have hpb0 : pb = 0 := by omega
                simp [cfgCore, bitC, hjeq, hpb0]
            · by_cases hao : j = i ∧ v = .ao0
              · rcases hao with ⟨rfl, rfl⟩
                by_cases hpb0 : pb = 0
                · have hpa0 : pa ≠ 0 := by omega
                  simp [cfgCore, bitC, hpb0, hpa0]
                · simp [cfgCore, bitC, hpb0]
              · by_cases hbo : j = i ∧ v = .bo0
                · rcases hbo with ⟨rfl, rfl⟩
                  by_cases hpb0 : pb = 0 <;> simp [cfgCore, bitC, hpb0]
                · by_cases hz : j.1 = 0 ∧ ¬ pa ≤ i.1 + 1
                  · by_cases hgb : v = .goB
                    · subst hgb
                      have hle0 : ¬ i.1 < 0 := by omega
                      have ha1 : i.1 + 1 < pa := by omega
                      have ha2 : ¬ i.1 + 1 < pb := by omega
                      have hjEq : (⟨0, hm⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                      simp [cfgCore, bitC, hz, hle0, ha1, ha2, hjEq]
                    · let d : Fin 3 := if pa = i.1 + 2 then 0 else if pa = i.1 + 3 then 1 else 2
                      have h3 : s j = true → v ≠ .ao0 ∧ v ≠ .bo0 := by
                        intro hsj
                        have hjEq : j = i := by
                          by_contra hne
                          have hlt : j.1 < i.1 := by
                            have : j.1 ≠ i.1 := fun h => hne (Fin.ext h); omega
                          rw [hslow j hlt] at hsj; cases hsj
                        exact ⟨fun h => hao ⟨hjEq, h⟩, fun h => hbo ⟨hjEq, h⟩⟩
                      have hcl := carryNextBit_closed_ret (s j) d hgb hrA hrB h3
                      have hneAo : ¬ (j = i ∧ carryNextBit (s j) d v = .ao0) := by
                        rintro ⟨rfl, h⟩; exact (hcl.2.2.2 hsi).1 h
                      have hneBo : ¬ (j = i ∧ carryNextBit (s j) d v = .bo0) := by
                        rintro ⟨rfl, h⟩; exact (hcl.2.2.2 hsi).2 h
                      have hle0 : ¬ i.1 < 0 := by omega
                      have hstep : cfgCore hm (.ret s i pa pb) (Sum.inl (j, v)) =
                          Sum.inl (j, carryNextBit (s j) d v) := by
                        simp [cfgCore, bitC, hle0, hrA, hrB, hao, hbo, hz, hgb, d]
                      rw [hstep]
                      simp only [cfgCore, bitC, hle0, hcl.1, hcl.2.1, hcl.2.2.1, hneAo, hneBo, hz,
                        not_false_eq_true, and_self, ↓reduceIte]
                      exact congrArg (fun w => Sum.inl (j, w)) (carryNextBit_involutive (s j) d v)
                  · have h3 : s j = true → v ≠ .ao0 ∧ v ≠ .bo0 := by
                      intro hsj
                      have hjEq : j = i := by
                        by_contra hne
                        have hlt : j.1 < i.1 := by
                          have : j.1 ≠ i.1 := fun h => hne (Fin.ext h); omega
                        rw [hslow j hlt] at hsj; cases hsj
                      exact ⟨fun h => hao ⟨hjEq, h⟩, fun h => hbo ⟨hjEq, h⟩⟩
                    have hcl := bitIdle_closed_ret (s j) hrA hrB h3
                    have hneAo : ¬ (j = i ∧ bitIdle (s j) v = .ao0) := by
                      rintro ⟨rfl, h⟩; exact (hcl.2.2 hsi).1 h
                    have hneBo : ¬ (j = i ∧ bitIdle (s j) v = .bo0) := by
                      rintro ⟨rfl, h⟩; exact (hcl.2.2 hsi).2 h
                    have hstep : cfgCore hm (.ret s i pa pb) (Sum.inl (j, v)) =
                        Sum.inl (j, bitIdle (s j) v) := by
                      simp only [cfgCore, bitC, hji, hrA, hrB, hao, hbo, hz, ↓reduceIte]
                    rw [hstep]
                    simp only [cfgCore, bitC, hji, hcl.1, hcl.2.1, hneAo, hneBo, hz, ↓reduceIte]
                    exact congrArg (fun w => Sum.inl (j, w)) (bitIdle_involutive (s j) v)
      · simp only [cfgCore, topC]; rw [topIdle_involutive]

/-- The matching `cfgMatch c` on `BipV m k` for a valid configuration `c : Cfg m`. -/
def cfgMatch {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {c : Cfg m} (hv : CfgValid c) : Matching (BipV m k) :=
  mkCoreMatching (cfgCore hm c) (cfgCore_involutive hm hv)

theorem cfgMatch_padsMatched {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {c : Cfg m} (hv : CfgValid c) :
    PadsMatched (cfgMatch hm k hv) :=
  mkCoreMatching_padsMatched _ _

theorem flipBit_in_HL {m : ℕ} (hm : 1 ≤ m) (b : Bool) (st : FlipSt) (i : Fin m) (x : BitV) :
    bitC i (flipBit b st x) = bitC i x ∨
      bitC i (flipBit b st x) ∈ coreH m hm (bitC i x) ∨
      bitC i (flipBit b st x) ∈ coreL m hm (bitC i x) := by
  cases st with
  | entry => cases b <;> cases x <;> simp [flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap, coreH, coreL]
  | race pa pb =>
      rcases pa with ⟨pa, hpa⟩; rcases pb with ⟨pb, hpb⟩
      match pa, pb with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 =>
          cases b <;> cases x <;> simp [flipBit, flipBit0, BitV.sym, BitV.swap, coreH, coreL]
      | _ + 2, _ | _, _ + 6 => omega
  | mid => cases b <;> cases x <;> simp [flipBit, flipBit0, BitV.sym, BitV.swap, coreH, coreL]
  | postAm => cases b <;> cases x <;> simp [flipBit, flipBit0, BitV.sym, BitV.swap, coreH, coreL]
  | postAo => cases b <;> cases x <;> simp [flipBit, flipBit0, BitV.sym, BitV.swap, coreH, coreL]

theorem carryNextBit_in_HL {m : ℕ} (hm : 1 ≤ m) (b : Bool) (pa : Fin 3) (i : Fin m) (x : BitV) :
    bitC i (carryNextBit b pa x) = bitC i x ∨
      bitC i (carryNextBit b pa x) ∈ coreH m hm (bitC i x) ∨
      bitC i (carryNextBit b pa x) ∈ coreL m hm (bitC i x) := by
  rcases pa with ⟨pa, hpa⟩
  match pa with
  | 0 | 1 | 2 => cases b <;> cases x <;> simp [carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap, coreH, coreL]
  | _ + 3 => omega

theorem cfgMatch_isAcceptable {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {c : Cfg m} (hv : CfgValid c) :
    IsAcceptable (bipGraph m hm k) (cfgMatch hm k hv) := by
  refine mkCoreMatching_isAcceptable hm k _ _ fun x => ?_
  cases c with
  | flip s i st =>
      rcases x with ⟨j, v⟩ | t
      · dsimp only [cfgCore]
        by_cases h : j = i
        · subst h; rw [if_pos rfl]; exact flipBit_in_HL hm (s j) st j v
        · rw [if_neg h]; right; exact bitIdle_in_HL hm (s j) j v
      · cases t <;> simp [cfgCore, topIdle, coreH, coreL]
  | top aDone bDone =>
      rcases x with ⟨j, v⟩ | t
      · right; exact bitIdle_in_HL hm false j v
      · cases aDone <;> cases bDone <;> cases t <;> simp [cfgCore, coreH, coreL]
  | carry s i pa =>
      rcases x with ⟨j, v⟩ | t
      · dsimp only [cfgCore]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl]
          by_cases hao : v = .ao1
          · subst hao; right; right; simp [coreL]
          · by_cases hbo : v = .bo1
            · subst hbo; left; simp [bitC]
            · rw [if_neg hao, if_neg hbo]; right; exact bitIdle_in_HL hm false j v
        · rw [if_neg hji]
          by_cases h1 : j.1 = i.1 + 1
          · rw [if_pos h1]
            by_cases hgb : v = .goB
            · subst hgb; right; left
              have hj0 : ¬ j.1 = 0 := by omega
              have hEq : (⟨j.1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
              simp [coreH, hj0, hEq]
            · rw [if_neg hgb]; exact carryNextBit_in_HL hm (s j) pa j v
          · rw [if_neg h1]; right; exact bitIdle_in_HL hm (s j) j v
      · dsimp only [cfgCore]
        by_cases hlt : i.1 + 1 < m
        · rw [if_pos hlt]; cases t <;> simp [topIdle, coreH, coreL]
        · rw [if_neg hlt]
          cases t with
          | goB =>
              right; left
              have hEq : (⟨m - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
              simp [coreH, hEq]
          | _ =>
              rcases pa with ⟨pa, hpa⟩
              match pa with
              | 0 | 1 | 2 => simp [coreH, coreL]
              | _ + 3 => omega
  | ret s i pa pb =>
      rcases x with ⟨j, v⟩ | t
      · dsimp only [cfgCore]
        by_cases hji : i.1 < j.1
        · rw [if_pos hji]; right; exact bitIdle_in_HL hm (s j) j v
        · rw [if_neg hji]
          by_cases hrA : v = .retA
          · subst hrA; rw [if_pos rfl]
            split_ifs with h1 h2 h3 h4
            · right; left; simp [coreH]
            · right; right; have hjz : j.1 ≠ 0 := by omega
              simp [coreL, hjz]
            · right; right; have hz : j.1 = 0 := by omega
              simp [coreL, hz]
            · left; rfl
            · right; left; simp [coreH]
          · rw [if_neg hrA]
            by_cases hrB : v = .retB
            · subst hrB; rw [if_pos rfl]
              split_ifs with h1 h2 h3 h4
              · right; right; simp [coreL]
              · left; rfl
              · right; right; simp [coreL]
              · right; left; have hlt : j.1 + 1 < m := by omega
                simp [coreH, hlt]
              · right; left; have hjeq : j = i := Fin.ext (by omega)
                subst hjeq; by_cases hlt : j.1 + 1 < m <;> simp [coreH, hlt]
            · rw [if_neg hrB]
              by_cases hao : j = i ∧ v = .ao0
              · rcases hao with ⟨rfl, rfl⟩
                rw [if_pos ⟨rfl, rfl⟩]
                by_cases hpb0 : pb = 0 <;> simp [hpb0, coreH, coreL]
              · rw [if_neg hao]
                by_cases hbo : j = i ∧ v = .bo0
                · rcases hbo with ⟨rfl, rfl⟩
                  rw [if_pos ⟨rfl, rfl⟩]
                  by_cases hpb0 : pb = 0 <;> simp [hpb0, coreH, coreL]
                · rw [if_neg hbo]
                  by_cases hz : j.1 = 0 ∧ ¬ pa ≤ i.1 + 1
                  · rw [if_pos hz]
                    by_cases hgb : v = .goB
                    · subst hgb; right; left; simp [coreH, hz.1]
                    · rw [if_neg hgb]; exact carryNextBit_in_HL hm (s j) _ j v
                  · rw [if_neg hz]; right; exact bitIdle_in_HL hm (s j) j v
      · cases t <;> simp [cfgCore, topIdle, coreH, coreL]

/-- Helper: `bitVal s` and `bitCount s` for the potential `cfgPhi`. -/
def bitVal {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if s j then 2 ^ j.1 else 0

def bitCount {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if s j then 1 else 0

def entryPhi (v c : ℕ) : ℕ := 14 * (2 * v - c)

def flipOff : FlipSt → ℕ
  | .entry => 0
  | .race pa pb => 1 + pa.1 + pb.1
  | .mid => 8
  | .postAm => 9
  | .postAo => 10

/-- Exact distance potential `cfgPhi c` from `μ₀` to `c`. -/
def cfgPhi {m : ℕ} : Cfg m → ℕ
  | .flip s i st =>
      entryPhi (bitVal s + (2 ^ i.1 - 1)) (bitCount s + i.1) + 12 * i.1 + flipOff st
  | .carry s i pa =>
      entryPhi (bitVal s + (2 ^ (i.1 + 1) - 1)) (bitCount s + (i.1 + 1)) + 12 * i.1 + 11 + pa.1
  | .ret s i pa pb =>
      entryPhi (bitVal s - 1) (bitCount s + i.1 - 1) + 12 * i.1 + 10 + pa + pb
  | .top aDone bDone =>
      entryPhi (2 ^ m - 1) m + 12 * m + (if aDone then 1 else 0) + (if bDone then 1 else 0)

theorem bitVal_false (m : ℕ) : bitVal (fun _ : Fin m => false) = 0 := by
  simp [bitVal]

theorem bitCount_false (m : ℕ) : bitCount (fun _ : Fin m => false) = 0 := by
  simp [bitCount]

theorem bitCount_le_bitVal {m : ℕ} (s : Fin m → Bool) : bitCount s ≤ bitVal s := by
  unfold bitCount bitVal
  suffices ∀ (A : Finset (Fin m)), (∑ j ∈ A, if s j then 1 else 0) ≤ ∑ j ∈ A, if s j then 2 ^ j.1 else 0 from this _
  intro A
  refine Finset.induction_on A (by simp) fun a B ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  cases s a
  · simp [ih]
  · have h1 : 1 ≤ 2 ^ a.1 := Nat.one_le_two_pow; simp only [↓reduceIte]; omega

theorem nat_le_two_pow_sub_one (n : ℕ) : n ≤ 2 ^ n - 1 := by
  have := Nat.lt_two_pow_self (n := n); omega

theorem sum_ite_eq_val {m : ℕ} (i : Fin m) (c : ℕ) :
    (∑ j : Fin m, if j = i then c else 0) = c := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact False.elim (h (Finset.mem_univ i))

theorem bitVal_update_true {m : ℕ} (s : Fin m → Bool) (i : Fin m) (h : s i = false) :
    bitVal (Function.update s i true) = bitVal s + 2 ^ i.1 := by
  unfold bitVal
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (if Function.update s i true j then 2 ^ j.1 else 0) =
      (if s j then 2 ^ j.1 else 0) + (if j = i then 2 ^ i.1 else 0) := by
    intro j _
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_ite_eq_val]

theorem bitCount_update_true {m : ℕ} (s : Fin m → Bool) (i : Fin m) (h : s i = false) :
    bitCount (Function.update s i true) = bitCount s + 1 := by
  unfold bitCount
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (if Function.update s i true j then 1 else 0) =
      (if s j then 1 else 0) + (if j = i then 1 else 0) := by
    intro j _
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_ite_eq_val]

theorem bitVal_update_false {m : ℕ} (s : Fin m → Bool) (i : Fin m) (h : s i = true) :
    bitVal s = bitVal (Function.update s i false) + 2 ^ i.1 := by
  have h0 : Function.update (Function.update s i false) i true = s := by
    ext j; by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  have := bitVal_update_true (Function.update s i false) i (by simp)
  rwa [h0] at this

theorem bitCount_update_false {m : ℕ} (s : Fin m → Bool) (i : Fin m) (h : s i = true) :
    bitCount s = bitCount (Function.update s i false) + 1 := by
  have h0 : Function.update (Function.update s i false) i true = s := by
    ext j; by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  have := bitCount_update_true (Function.update s i false) i (by simp)
  rwa [h0] at this

theorem bitVal_ge_of_true {m : ℕ} {s : Fin m → Bool} {i : Fin m} (h : s i = true) :
    2 ^ i.1 ≤ bitVal s := by
  have := bitVal_update_false s i h; omega

theorem bitCount_ge_one_of_true {m : ℕ} {s : Fin m → Bool} {i : Fin m} (h : s i = true) :
    1 ≤ bitCount s := by
  have := bitCount_update_false s i h; omega

theorem bitCount_add_le_bitVal_of_true {m : ℕ} {s : Fin m → Bool} {i : Fin m} (h : s i = true) :
    bitCount s + i.1 ≤ bitVal s := by
  have hv := bitVal_update_false s i h
  have hc := bitCount_update_false s i h
  have hle := bitCount_le_bitVal (Function.update s i false)
  have hp := nat_le_two_pow_sub_one i.1
  have hpos : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
  omega

/-- Initial configuration `c₀` and matching `bipStart`. -/
def initCfg (m : ℕ) (hm : 1 ≤ m) : Cfg m :=
  .flip (fun _ => false) ⟨0, hm⟩ .entry

theorem initCfg_valid (m : ℕ) (hm : 1 ≤ m) : CfgValid (initCfg m hm) := by
  intro j hj; simp at hj

def bipStart (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Matching (BipV m k) :=
  cfgMatch hm k (initCfg_valid m hm)

theorem cfgPhi_init (m : ℕ) (hm : 1 ≤ m) : cfgPhi (initCfg m hm) = 0 := by
  simp [initCfg, cfgPhi, entryPhi, flipOff, bitVal_false, bitCount_false]

theorem cfgPhi_term (m : ℕ) :
    cfgPhi (Cfg.top (m := m) true true) = 28 * 2 ^ m - 2 * m - 26 := by
  simp only [cfgPhi, entryPhi, ↓reduceIte]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : m ≤ 2 ^ m - 1 := nat_le_two_pow_sub_one m
  omega

theorem exp_le_cfgPhi_term (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m ≤ cfgPhi (Cfg.top (m := m) true true) := by
  rw [cfgPhi_term m]
  have h2 : m ≤ 2 ^ m - 1 := nat_le_two_pow_sub_one m
  have h1 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

theorem cfgMatch_top_true_true {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    cfgMatch hm k (c := Cfg.top true true) trivial = bipTarget m k := by
  apply Subtype.ext; ext x
  rcases x with c | p
  · rcases c with ⟨i, v⟩ | t
    · rfl
    · cases t <;> rfl
  · rfl

end Roommates.Convergence.BipExp
