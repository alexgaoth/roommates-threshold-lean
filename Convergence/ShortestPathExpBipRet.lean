import Convergence.ShortestPathExpBipSteps1

/-
Single-vertex characterization (`ret_onlySingles`), step classification (`cfg_step_ret`),
and live-successor witness (`cfg_exists_next_ret`) for `ret` configurations in
`Convergence.ShortestPathExpBip`.
-/

namespace Roommates.Convergence.BipExp

/-- Exact `A`-single of `cfgMatch (.ret s i pa pb)`. -/
def retASingle {m : ℕ} (hm : 1 ≤ m) (s : Fin m → Bool) (i : Fin m) (pa : ℕ) : Core m :=
  if hpa : 1 ≤ pa ∧ pa ≤ i.1 + 1 then bitC ⟨i.1 + 1 - pa, by omega⟩ .retA
  else if pa = i.1 + 2 then bitC ⟨0, hm⟩ .goA
  else if pa = i.1 + 3 then bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0)
  else bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .e0)

/-- Exact `B`-single of `cfgMatch (.ret s i pa pb)`. -/
def retBSingle {m : ℕ} (i : Fin m) (pb : ℕ) : Core m :=
  if hpb : pb = 0 then bitC i .bo0
  else bitC ⟨i.1 + 1 - pb, by omega⟩ .retB

theorem ret_onlySingles {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ) (hv : CfgValid (Cfg.ret s i pa pb)) :
    OnlySingles (cfgMatch hm k hv) (retASingle hm s i pa) (retBSingle i pb) := by
  have hv0 := hv
  rcases hv with ⟨hsi, hlow, hpa1, hpa4, hpbpa, hpb1⟩
  refine onlySingles_cfgMatch hm k hv0 fun x hx => ?_
  rcases x with ⟨j, w⟩ | t
  · by_cases hji : i.1 < j.1
    · simp only [cfgCore, bitC, hji, ↓reduceIte] at hx
      exact False.elim (bitIdle_ne_self (s j) w (Prod.mk.inj (Sum.inl.inj hx)).2)
    · by_cases hrA : w = .retA
      · subst hrA
        simp only [cfgCore, bitC, hji, ↓reduceIte] at hx
        split_ifs at hx with h1 h2 h3 h4
        · simp at hx
        · simp at hx
        · simp at hx
        · left
          have hpaLe : 1 ≤ pa ∧ pa ≤ i.1 + 1 := ⟨hpa1, by omega⟩
          have hjEq : j = ⟨i.1 + 1 - pa, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [retASingle, hpaLe, hjEq]
        · simp at hx
      · by_cases hrB : w = .retB
        · subst hrB
          simp only [cfgCore, bitC, hji, hrA, ↓reduceIte] at hx
          split_ifs at hx with h1 h2 h3 h4
          · simp at hx
          · right
            have hpbPos : pb ≠ 0 := by omega
            have hjEq : j = ⟨i.1 + 1 - pb, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [retBSingle, hpbPos, hjEq]
          · simp at hx
          · simp at hx
          · simp at hx
        · by_cases hao : j = i ∧ w = .ao0
          · rcases hao with ⟨rfl, rfl⟩
            simp only [cfgCore, bitC, hji, hrA, hrB, ↓reduceIte] at hx
            by_cases hpb0 : pb = 0 <;> simp [hpb0] at hx
          · by_cases hbo : j = i ∧ w = .bo0
            · rcases hbo with ⟨rfl, rfl⟩
              simp only [cfgCore, bitC, hji, hrA, hrB, ↓reduceIte] at hx
              by_cases hpb0 : pb = 0
              · right; simp [retBSingle, hpb0]
              · simp [hpb0] at hx
            · by_cases hz : j.1 = 0 ∧ ¬ pa ≤ i.1 + 1
              · by_cases hgb : w = .goB
                · subst hgb
                  simp only [cfgCore, bitC, hrA, hrB, hao, hbo, hz, ↓reduceIte] at hx
                  simp at hx
                · simp only [cfgCore, bitC, hrA, hrB, hao, hbo, hz, hgb, ↓reduceIte] at hx
                  have hwEq := carryNextBit_singles (s j) _ w hgb (Prod.mk.inj (Sum.inl.inj hx)).2
                  have hj0 : j = ⟨0, hm⟩ := Fin.ext hz.1
                  subst hj0; left
                  unfold retASingle; rw [dif_neg (fun h => hz.2 h.2)]
                  split_ifs at hwEq ⊢ <;> simp_all [bitC]
              · simp only [cfgCore, bitC, hji, hrA, hrB, hao, hbo, hz, ↓reduceIte] at hx
                exact False.elim (bitIdle_ne_self (s j) w (Prod.mk.inj (Sum.inl.inj hx)).2)
  · simp only [cfgCore, topC] at hx
    exact False.elim (topIdle_ne_self t (Sum.inr.inj hx))

/-- Target of the `A`-single in `ret s i pa pb` when `pa < i.1 + 4`. -/
def retATarget {m : ℕ} (hm : 1 ≤ m) (s : Fin m → Bool) (i : Fin m) (pa : ℕ) : Core m :=
  if hpa : pa < i.1 + 1 then bitC ⟨i.1 - pa, by omega⟩ .retB
  else if pa = i.1 + 1 then bitC ⟨0, hm⟩ .goB
  else if pa = i.1 + 2 then bitC ⟨0, hm⟩ .bsw
  else bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .b0)

theorem ret_step_a_core {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ) (hv : CfgValid (Cfg.ret s i pa pb))
    (hpaLt : pa < i.1 + 4) :
    (∀ k, CanFire m hm (cfgMatch hm k hv) (retASingle hm s i pa) (retATarget hm s i pa)) ∧
    (∀ x : Core m,
      (if x = retASingle hm s i pa then retATarget hm s i pa
       else if x = retATarget hm s i pa then retASingle hm s i pa
       else if x = cfgCore hm (.ret s i pa pb) (retASingle hm s i pa) ∨
               x = cfgCore hm (.ret s i pa pb) (retATarget hm s i pa) then x
       else cfgCore hm (.ret s i pa pb) x) = cfgCore hm (.ret s i (pa + 1) pb) x) := by
  have hv0 := hv
  rcases hv with ⟨hsi, hlow, hpa1, hpa4, hpbpa, hpb1⟩
  have hcf : ∀ k, CanFire m hm (cfgMatch hm k hv0)
      (retASingle hm s i pa) (retATarget hm s i pa) := by
    intro k
    by_cases h1 : pa < i.1 + 1
    · have hle : 1 ≤ pa ∧ pa ≤ i.1 + 1 := ⟨hpa1, by omega⟩
      have hpos : (⟨i.1 + 1 - pa, by omega⟩ : Fin m).1 ≠ 0 := by dsimp; omega
      have hsub : (⟨(⟨i.1 + 1 - pa, by omega⟩ : Fin m).1 - 1, by dsimp; omega⟩ : Fin m) =
          ⟨i.1 - pa, by omega⟩ := Fin.ext (by dsimp; omega)
      have hle1 : ¬ i < ⟨i.1 + 1 - pa, by omega⟩ := by simp [Fin.lt_def]; omega
      have hle2 : ¬ i < ⟨i.1 - pa, by omega⟩ := by simp [Fin.lt_def]
      have ha2 : i.1 + 1 - pa + pa = i.1 + 1 := by omega
      have hb1 : ¬ i.1 + 1 < i.1 - pa + pb := by omega
      have hb2 : i.1 - pa + pb ≠ i.1 + 1 := by omega
      have hb3 : i.1 - pa + pa < i.1 + 1 := by omega
      refine ⟨?_, ?_, Or.inr ⟨bitC ⟨i.1 - pa, by omega⟩ .retA, ?_, ?_, ?_⟩⟩
      · simp [retASingle, retATarget, h1, hle, coreL, hpos, hsub]
      · simp [retASingle, hle, cfgMatch, mkCoreMatching, cfgCore, bitC, hle1, ha2]
      · simp [retATarget, h1, coreL]
      · simp [retATarget, h1, cfgMatch, mkCoreMatching, cfgCore, bitC, hle2, hb1, hb2, hb3]
      · simp [retATarget, h1, coreL]
    · by_cases h2 : pa = i.1 + 1
      · subst h2
        have hle0 : ¬ i < ⟨0, hm⟩ := by simp [Fin.lt_def]
        refine ⟨?_, ?_, Or.inr ⟨bitC ⟨0, hm⟩ .goA, ?_, ?_, ?_⟩⟩
        · simp [retASingle, retATarget, coreL]
        · simp [retASingle, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0]
        · simp [retATarget, coreL]
        · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
            simp [retATarget, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0, hb, bitIdle, bitIdle0, BitV.sym, BitV.swap]
        · simp [retATarget, coreL]
      · by_cases h3 : pa = i.1 + 2
        · subst h3
          have hle0 : ¬ i < ⟨0, hm⟩ := by simp [Fin.lt_def]
          have hnle : ¬ i.1 + 2 ≤ i.1 + 1 := by omega
          refine ⟨?_, ?_, Or.inr ⟨bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0), ?_, ?_, ?_⟩⟩
          · simp [retASingle, retATarget, hnle, coreL]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retASingle, hnle, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0, hb,
                carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retATarget, hb, BitV.sym, BitV.swap, coreL]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retATarget, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0, hb,
                carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
          · simp [retATarget, coreH]
        · have h4 : pa = i.1 + 3 := by omega
          subst h4
          have hle0 : ¬ i < ⟨0, hm⟩ := by simp [Fin.lt_def]
          have hnle : ¬ i.1 + 3 ≤ i.1 + 1 := by omega
          refine ⟨?_, ?_, Or.inr ⟨bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .e0), ?_, ?_, ?_⟩⟩
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retASingle, retATarget, hnle, hb, BitV.sym, BitV.swap, coreL]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retASingle, hnle, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0, hb,
                carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retATarget, hb, BitV.sym, BitV.swap, coreL]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retATarget, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0, hb,
                carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
              simp [retATarget, hb, BitV.sym, BitV.swap, coreL]
  refine ⟨hcf, fun x => ?_⟩
  by_cases h1 : pa < i.1 + 1
  · have hle : pa ≤ i.1 + 1 := by omega
    have hleA : 1 ≤ pa ∧ pa ≤ i.1 + 1 := ⟨hpa1, hle⟩
    have hle' : pa + 1 ≤ i.1 + 1 := by omega
    let rA : Fin m := ⟨i.1 + 1 - pa, by omega⟩
    let rB : Fin m := ⟨i.1 - pa, by omega⟩
    have huEq : retASingle hm s i pa = bitC rA .retA := by simp [retASingle, hleA, rA]
    have hvEq : retATarget hm s i pa = bitC rB .retB := by simp [retATarget, h1, rB]
    have hcu : cfgCore hm (.ret s i pa pb) (bitC rA .retA) = bitC rA .retA := by
      have h1' : ¬ i.1 < rA.1 := by dsimp [rA]; omega
      have h2' : ¬ i.1 + 1 < rA.1 + pa := by dsimp [rA]; omega
      have h3' : rA.1 + pa = i.1 + 1 := by dsimp [rA]; omega
      simp [cfgCore, bitC, h1', h3']
    have hcv : cfgCore hm (.ret s i pa pb) (bitC rB .retB) = bitC rB .retA := by
      have h1' : ¬ i.1 < rB.1 := by dsimp [rB]; omega
      have h2' : ¬ i.1 + 1 < rB.1 + pb := by dsimp [rB]; omega
      have h3' : rB.1 + pb ≠ i.1 + 1 := by dsimp [rB]; omega
      have h4' : rB.1 + pa < i.1 + 1 := by dsimp [rB]; omega
      simp [cfgCore, bitC, h1', h2', h3', h4']
    rw [huEq, hvEq, hcu, hcv]
    rcases x with ⟨j, w⟩ | t
    · by_cases hji : i.1 < j.1
      · have hne1 : j ≠ rA := by intro h; subst h; dsimp [rA] at hji; omega
        have hne2 : j ≠ rB := by intro h; subst h; dsimp [rB] at hji; omega
        simp [cfgCore, bitC, hji, hne1, hne2]
      · by_cases hrA : w = .retA
        · subst hrA
          by_cases hj1 : j = rA
          · subst hj1
            have ha1 : i.1 + 1 < rA.1 + (pa + 1) := by dsimp [rA]; omega
            have ha2 : ¬ i.1 + 1 < rA.1 + pb := by dsimp [rA]; omega
            have hpos : 0 < rA.1 := by dsimp [rA]; omega
            have hEq : (⟨rA.1 - 1, by omega⟩ : Fin m) = rB := Fin.ext (by dsimp [rA, rB]; omega)
            simp [cfgCore, bitC, hji, ha1, ha2, hpos, hEq]
          · by_cases hj2 : j = rB
            · subst hj2
              have ha1 : ¬ i.1 + 1 < rB.1 + (pa + 1) := by dsimp [rB]; omega
              have ha2 : rB.1 + (pa + 1) = i.1 + 1 := by dsimp [rB]; omega
              simp [cfgCore, bitC, hji, hj1, ha2]
            · have hne1 : j.1 + pa ≠ i.1 + 1 := fun h => hj1 (Fin.ext (by dsimp [rA]; omega))
              have hne2 : j.1 + (pa + 1) ≠ i.1 + 1 := fun h => hj2 (Fin.ext (by dsimp [rB]; omega))
              have hiff : (i.1 + 1 < j.1 + pa) ↔ (i.1 + 1 < j.1 + (pa + 1)) := by omega
              simp [cfgCore, bitC, hji, hj1, hj2, hne1, hne2, hiff]
        · by_cases hrB : w = .retB
          · subst hrB
            by_cases hj2 : j = rB
            · subst hj2
              have hb1 : ¬ i.1 + 1 < rB.1 + pb := by dsimp [rB]; omega
              have hb2 : rB.1 + pb ≠ i.1 + 1 := by dsimp [rB]; omega
              have hb3 : ¬ rB.1 + (pa + 1) < i.1 + 1 := by dsimp [rB]; omega
              have hlt : rB.1 < i.1 := by dsimp [rB]; omega
              have hEq : (⟨rB.1 + 1, by omega⟩ : Fin m) = rA := Fin.ext (by dsimp [rA, rB]; omega)
              simp [cfgCore, bitC, hji, hb1, hb2, hb3, hlt, hEq]
            · have hne2 : j.1 + (pa + 1) ≠ i.1 + 1 := fun h => hj2 (Fin.ext (by dsimp [rB]; omega))
              have hiff : (j.1 + pa < i.1 + 1) ↔ (j.1 + (pa + 1) < i.1 + 1) := by omega
              simp [cfgCore, bitC, hji, hj2, hiff]
          · simp [cfgCore, bitC, hji, hrA, hrB, hle, hle']
    · simp [cfgCore, bitC, topC]
  · by_cases h2 : pa = i.1 + 1
    · subst h2
      have huEq : retASingle hm s i (i.1 + 1) = bitC ⟨0, hm⟩ .retA := by simp [retASingle]
      have hvEq : retATarget hm s i (i.1 + 1) = bitC ⟨0, hm⟩ .goB := by simp [retATarget]
      have hle0 : ¬ i.1 < 0 := by omega
      have hcu : cfgCore hm (.ret s i (i.1 + 1) pb) (bitC ⟨0, hm⟩ .retA) = bitC ⟨0, hm⟩ .retA := by
        simp [cfgCore, bitC, hle0]
      have hcv : cfgCore hm (.ret s i (i.1 + 1) pb) (bitC ⟨0, hm⟩ .goB) = bitC ⟨0, hm⟩ .goA := by
        rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
          simp [cfgCore, bitC, hle0, hb, bitIdle, bitIdle0, BitV.sym, BitV.swap]
      rw [huEq, hvEq, hcu, hcv]
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : i.1 < j.1
        · have hjne : j ≠ ⟨0, hm⟩ := by intro h; subst h; simp at hji
          simp [cfgCore, bitC, hji, hjne]
        · by_cases hj0 : j = ⟨0, hm⟩
          · subst hj0
            have hnle' : ¬ i.1 + 1 + 1 ≤ i.1 + 1 := by omega
            rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
              simp [cfgCore, bitC, hle0, hpb1, hnle', hb,
                bitIdle, bitIdle0, carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
          · have hjpos : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            have h1' : i.1 + 1 < j.1 + (i.1 + 1) := by omega
            have h2' : i.1 + 1 < j.1 + (i.1 + 1 + 1) := by omega
            have h3' : ¬ j.1 + (i.1 + 1) < i.1 + 1 := by omega
            have h4' : ¬ j.1 + (i.1 + 1 + 1) < i.1 + 1 := by omega
            simp [cfgCore, bitC, hji, hj0, hjpos, h1', h2', h3', h4']
      · simp [cfgCore, bitC, topC]
    · by_cases h3 : pa = i.1 + 2
      · subst h3
        have hnle1 : ¬ i.1 + 2 ≤ i.1 + 1 := by omega
        have hnle2 : ¬ i.1 + 2 + 1 ≤ i.1 + 1 := by omega
        have huEq : retASingle hm s i (i.1 + 2) = bitC ⟨0, hm⟩ .goA := by simp [retASingle, hnle1]
        have hvEq : retATarget hm s i (i.1 + 2) = bitC ⟨0, hm⟩ .bsw := by simp [retATarget]
        have hle0 : ¬ i.1 < 0 := by omega
        have hcu : cfgCore hm (.ret s i (i.1 + 2) pb) (bitC ⟨0, hm⟩ .goA) = bitC ⟨0, hm⟩ .goA := by
          rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
            simp [cfgCore, bitC, hle0, hnle1, hb, carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
        have hcv : cfgCore hm (.ret s i (i.1 + 2) pb) (bitC ⟨0, hm⟩ .bsw) =
            bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0) := by
          rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
            simp [cfgCore, bitC, hle0, hnle1, hb, carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
        rw [huEq, hvEq, hcu, hcv]
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : i.1 < j.1
          · have hjne : j ≠ ⟨0, hm⟩ := by intro h; subst h; simp at hji
            simp [cfgCore, bitC, hji, hjne]
          · by_cases hj0 : j = ⟨0, hm⟩
            · subst hj0
              rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
                simp [cfgCore, bitC, hle0, hnle1, hnle2, hb,
                  carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
            · have hjpos : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have ha1 : i.1 + 1 < j.1 + (i.1 + 2) := by omega
              have ha2 : i.1 + 1 < j.1 + (i.1 + 2 + 1) := by omega
              have ha3 : ¬ j.1 + (i.1 + 2) < i.1 + 1 := by omega
              have ha4 : ¬ j.1 + (i.1 + 2 + 1) < i.1 + 1 := by omega
              simp [cfgCore, bitC, hji, hj0, hjpos, ha1, ha2, ha3, ha4]
        · simp [cfgCore, bitC, topC]
      · have h4 : pa = i.1 + 3 := by omega
        subst h4
        have hnle1 : ¬ i.1 + 3 ≤ i.1 + 1 := by omega
        have hnle2 : ¬ i.1 + 3 + 1 ≤ i.1 + 1 := by omega
        have huEq : retASingle hm s i (i.1 + 3) = bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0) := by
          simp [retASingle, hnle1]
        have hvEq : retATarget hm s i (i.1 + 3) = bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .b0) := by
          simp [retATarget]
        have hle0 : ¬ i.1 < 0 := by omega
        have hcu : cfgCore hm (.ret s i (i.1 + 3) pb) (bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0)) =
            bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .a0) := by
          rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
            simp [cfgCore, bitC, hle0, hnle1, hb, carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
        have hcv : cfgCore hm (.ret s i (i.1 + 3) pb) (bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .b0)) =
            bitC ⟨0, hm⟩ (BitV.sym (s ⟨0, hm⟩) .e0) := by
          rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
            simp [cfgCore, bitC, hle0, hnle1, hb, carryNextBit, carryNextBit0, BitV.sym, BitV.swap]
        rw [huEq, hvEq, hcu, hcv]
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : i.1 < j.1
          · have hjne : j ≠ ⟨0, hm⟩ := by intro h; subst h; simp at hji
            simp [cfgCore, bitC, hji, hjne]
          · by_cases hj0 : j = ⟨0, hm⟩
            · subst hj0
              rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
                simp [cfgCore, bitC, hle0, hnle1, hnle2, hb,
                  carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
            · have hjpos : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have ha1 : i.1 + 1 < j.1 + (i.1 + 3) := by omega
              have ha2 : i.1 + 1 < j.1 + (i.1 + 3 + 1) := by omega
              have ha3 : ¬ j.1 + (i.1 + 3) < i.1 + 1 := by omega
              have ha4 : ¬ j.1 + (i.1 + 3 + 1) < i.1 + 1 := by omega
              simp [cfgCore, bitC, hji, hj0, hjpos, ha1, ha2, ha3, ha4]
        · simp [cfgCore, bitC, topC]

/-- Target of the `B`-single in `ret s i pa pb`. -/
def retBTarget {m : ℕ} (i : Fin m) (pb : ℕ) : Core m :=
  if hpb : pb = 0 then bitC i .ao0
  else bitC ⟨i.1 + 1 - pb, by omega⟩ .retA

theorem ret_step_b_core {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ) (hv : CfgValid (Cfg.ret s i pa pb))
    (hpbLt : pb < pa) :
    ∃ (c' : Cfg m) (_ : CfgValid c'),
      (∀ k, CanFire m hm (cfgMatch hm k hv) (retBSingle i pb) (retBTarget i pb)) ∧
      (∀ x : Core m,
        (if x = retBSingle i pb then retBTarget i pb
         else if x = retBTarget i pb then retBSingle i pb
         else if x = cfgCore hm (.ret s i pa pb) (retBSingle i pb) ∨
                 x = cfgCore hm (.ret s i pa pb) (retBTarget i pb) then x
         else cfgCore hm (.ret s i pa pb) x) = cfgCore hm c' x) ∧
      cfgPhi c' = cfgPhi (Cfg.ret s i pa pb) + 1 := by
  rcases hv with ⟨hsi, hlow, hpa1, hpa4, hpbpa, hpb1⟩
  have hv0 : CfgValid (Cfg.ret s i pa pb) := ⟨hsi, hlow, hpa1, hpa4, hpbpa, hpb1⟩
  by_cases hpb0 : pb = 0
  · subst hpb0
    have hv' : CfgValid (Cfg.ret s i pa 1) := ⟨hsi, hlow, hpa1, hpa4, by omega, by omega⟩
    refine ⟨.ret s i pa 1, hv', ?_, fun x => ?_, by simp [cfgPhi]⟩
    · intro k
      refine ⟨by simp [retBSingle, retBTarget, coreL],
        by simp [retBSingle, cfgMatch, mkCoreMatching, cfgCore, bitC],
        Or.inr ⟨bitC i .retB, by simp [retBTarget, coreL],
          by simp [retBTarget, cfgMatch, mkCoreMatching, cfgCore, bitC],
          by simp [retBSingle, retBTarget, coreH, coreL]⟩⟩
    · have huEq : retBSingle i 0 = bitC i .bo0 := by simp [retBSingle]
      have hvEq : retBTarget i 0 = bitC i .ao0 := by simp [retBTarget]
      have hcu : cfgCore hm (.ret s i pa 0) (bitC i .bo0) = bitC i .bo0 := by
        simp [cfgCore, bitC]
      have hcv : cfgCore hm (.ret s i pa 0) (bitC i .ao0) = bitC i .retB := by
        simp [cfgCore, bitC]
      rw [huEq, hvEq, hcu, hcv]
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : i.1 < j.1
        · have hne : j ≠ i := by intro h; subst h; omega
          simp [cfgCore, bitC, hji, hne]
        · by_cases hjeq : j = i
          · subst hjeq
            cases w <;> simp [cfgCore, bitC]
          · have hlt : j.1 < i.1 := by have : j.1 ≠ i.1 := fun h => hjeq (Fin.ext h); omega
            have hb1 : ¬ i.1 + 1 < j.1 := by omega
            have hb2 : ¬ i.1 + 1 < j.1 + 1 := by omega
            have hb3 : j.1 ≠ i.1 + 1 := by omega
            have hb6 : j.1 ≠ i.1 := by omega
            cases w <;> simp [cfgCore, bitC, hji, hjeq, hb1, hb2, hb3, hb6]
      · simp [cfgCore, bitC, topC]
  · by_cases hpbM : pb < i.1 + 1
    · have hv' : CfgValid (Cfg.ret s i pa (pb + 1)) :=
        ⟨hsi, hlow, hpa1, hpa4, by omega, by omega⟩
      let rB : Fin m := ⟨i.1 + 1 - pb, by omega⟩
      let rB' : Fin m := ⟨i.1 - pb, by omega⟩
      have hpos : 0 < rB.1 := by dsimp [rB]; omega
      have hEqSub : (⟨rB.1 - 1, by omega⟩ : Fin m) = rB' := Fin.ext (by dsimp [rB, rB']; omega)
      have hleB : ¬ i.1 < rB.1 := by dsimp [rB]; omega
      have hpaGt : i.1 + 1 < rB.1 + pa := by dsimp [rB]; omega
      have hpbLe : ¬ i.1 + 1 < rB.1 + pb := by dsimp [rB]; omega
      have hpbEq : rB.1 + pb = i.1 + 1 := by dsimp [rB]; omega
      refine ⟨.ret s i pa (pb + 1), hv', ?_, fun x => ?_, by simp [cfgPhi]; omega⟩
      · intro k
        have hnz : rB.1 ≠ 0 := by omega
        have hleB' : ¬ i < rB := by simp [Fin.lt_def, hleB]
        refine ⟨by simp [retBSingle, retBTarget, hpb0, coreL],
          by simp [retBSingle, hpb0, cfgMatch, mkCoreMatching, cfgCore, bitC, rB, hleB', hpbEq],
          Or.inr ⟨bitC rB' .retB, by simp [retBTarget, hpb0, coreL, rB, hnz, hEqSub],
            by simp [retBTarget, hpb0, cfgMatch, mkCoreMatching, cfgCore, bitC, rB, hleB', hpaGt, hpbLe, hpos, hEqSub],
            by simp [retBSingle, retBTarget, hpb0, coreH, coreL]⟩⟩
      · have huEq : retBSingle i pb = bitC rB .retB := by simp [retBSingle, hpb0, rB]
        have hvEq : retBTarget i pb = bitC rB .retA := by simp [retBTarget, hpb0, rB]
        have hcu : cfgCore hm (.ret s i pa pb) (bitC rB .retB) = bitC rB .retB := by
          simp [cfgCore, bitC, hleB, hpbEq]
        have hcv : cfgCore hm (.ret s i pa pb) (bitC rB .retA) = bitC rB' .retB := by
          simp [cfgCore, bitC, hleB, hpaGt, hpbLe, hpos, hEqSub]
        rw [huEq, hvEq, hcu, hcv]
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : i.1 < j.1
          · have hne1 : j ≠ rB := by intro h; subst h; dsimp [rB] at hji; omega
            have hne2 : j ≠ rB' := by intro h; subst h; dsimp [rB'] at hji; omega
            simp [cfgCore, bitC, hji, hne1, hne2]
          · by_cases hrA : w = .retA
            · subst hrA
              by_cases hj1 : j = rB
              · subst hj1
                have ha1 : i.1 + 1 < rB.1 + (pb + 1) := by dsimp [rB]; omega
                simp [cfgCore, bitC, hji, hpaGt, ha1]
              · have hne1 : j.1 + pb ≠ i.1 + 1 := fun h => hj1 (Fin.ext (by dsimp [rB]; omega))
                have hiff : (i.1 + 1 < j.1 + pb) ↔ (i.1 + 1 < j.1 + (pb + 1)) := by omega
                simp [cfgCore, bitC, hji, hj1, hiff]
            · by_cases hrB : w = .retB
              · subst hrB
                by_cases hj1 : j = rB
                · subst hj1
                  have hb1 : i.1 + 1 < rB.1 + (pb + 1) := by dsimp [rB]; omega
                  simp [cfgCore, bitC, hji, hb1]
                · by_cases hj2 : j = rB'
                  · subst hj2
                    have hb1 : ¬ i.1 + 1 < rB'.1 + (pb + 1) := by dsimp [rB']; omega
                    have hb2 : rB'.1 + (pb + 1) = i.1 + 1 := by dsimp [rB']; omega
                    simp [cfgCore, bitC, hji, hj1, hb2]
                  · have hne1 : j.1 + pb ≠ i.1 + 1 := fun h => hj1 (Fin.ext (by dsimp [rB]; omega))
                    have hne2 : j.1 + (pb + 1) ≠ i.1 + 1 := fun h => hj2 (Fin.ext (by dsimp [rB']; omega))
                    have hiff : (i.1 + 1 < j.1 + pb) ↔ (i.1 + 1 < j.1 + (pb + 1)) := by omega
                    simp [cfgCore, bitC, hji, hj1, hj2, hne1, hne2, hiff]
              · have hpb1' : pb + 1 ≠ 0 := by omega
                simp [cfgCore, bitC, hji, hrA, hrB, hpb0]
        · simp [cfgCore, bitC, topC]
    · -- pb = i.1 + 1, so pa ∈ {i.1 + 2, i.1 + 3, i.1 + 4} → flip s ⟨0, hm⟩ st'.
      have hpbEq : pb = i.1 + 1 := by omega
      subst hpbEq
      have hnle : ¬ pa ≤ i.1 + 1 := by omega
      have hle0 : ¬ i.1 < 0 := by omega
      have h0Eq : (⟨i.1 + 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
      have hcf0 : ∀ k, CanFire m hm (cfgMatch hm k hv0) (retBSingle i (i.1 + 1)) (retBTarget i (i.1 + 1)) := by
        intro k
        have hle0' : ¬ i < ⟨0, hm⟩ := by simp [Fin.lt_def]
        refine ⟨by simp [retBSingle, retBTarget, coreL],
          by simp [retBSingle, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0'],
          Or.inr ⟨bitC ⟨0, hm⟩ .goB, by simp [retBTarget, coreL],
            by simp [retBTarget, cfgMatch, mkCoreMatching, cfgCore, bitC, hle0', hpbLt],
            by simp [retBSingle, retBTarget, coreH, coreL]⟩⟩
      have hphiBase :
          entryPhi (bitVal s) (bitCount s) =
          entryPhi (bitVal s - 1) (bitCount s + i.1 - 1) + 14 * i.1 + 14 := by
        have h1 : 1 ≤ bitVal s := by have := bitVal_ge_of_true hsi; have : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow; omega
        have h2 : 1 ≤ bitCount s := bitCount_ge_one_of_true hsi
        have h3 : bitCount s + i.1 ≤ bitVal s := bitCount_add_le_bitVal_of_true hsi
        unfold entryPhi; omega
      have hstepBase : ∀ (st' : FlipSt),
          (∀ w : BitV,
            (if w = .retB then .retA else if w = .retA then .retB else if w = .goB then .goB
             else carryNextBit (s ⟨0, hm⟩) (if pa = i.1 + 2 then 0 else if pa = i.1 + 3 then 1 else 2) w) =
            flipBit (s ⟨0, hm⟩) st' w) →
          ∀ x : Core m,
            (if x = retBSingle i (i.1 + 1) then retBTarget i (i.1 + 1)
             else if x = retBTarget i (i.1 + 1) then retBSingle i (i.1 + 1)
             else if x = cfgCore hm (.ret s i pa (i.1 + 1)) (retBSingle i (i.1 + 1)) ∨
                     x = cfgCore hm (.ret s i pa (i.1 + 1)) (retBTarget i (i.1 + 1)) then x
             else cfgCore hm (.ret s i pa (i.1 + 1)) x) = cfgCore hm (.flip s ⟨0, hm⟩ st') x := by
        intro st' hbit0 x
        have huEq : retBSingle i (i.1 + 1) = bitC ⟨0, hm⟩ .retB := by simp [retBSingle]
        have hvEq : retBTarget i (i.1 + 1) = bitC ⟨0, hm⟩ .retA := by simp [retBTarget]
        have hcu : cfgCore hm (.ret s i pa (i.1 + 1)) (bitC ⟨0, hm⟩ .retB) = bitC ⟨0, hm⟩ .retB := by
          simp [cfgCore, bitC, hle0]
        have hcv : cfgCore hm (.ret s i pa (i.1 + 1)) (bitC ⟨0, hm⟩ .retA) = bitC ⟨0, hm⟩ .goB := by
          simp [cfgCore, bitC, hle0, hpbLt]
        rw [huEq, hvEq, hcu, hcv]
        rcases x with ⟨j, w⟩ | t
        · by_cases hj0 : j = ⟨0, hm⟩
          · subst hj0
            have h0 : cfgCore hm (.flip s ⟨0, hm⟩ st') (bitC ⟨0, hm⟩ w) = bitC ⟨0, hm⟩ (flipBit (s ⟨0, hm⟩) st' w) := by
              simp [cfgCore, bitC]
            rw [h0, ← hbit0 w]
            by_cases h1 : w = .retB
            · subst h1; simp [bitC]
            · by_cases h2 : w = .retA
              · subst h2; simp [bitC]
              · by_cases h3 : w = .goB
                · subst h3; simp [bitC]
                · by_cases hao : (⟨0, hm⟩ : Fin m) = i ∧ w = .ao0
                  · rcases hao with ⟨h0i, rfl⟩
                    have hs0 : s ⟨0, hm⟩ = true := by rw [h0i]; exact hsi
                    have hcb : carryNextBit true (if pa = i.1 + 2 then 0 else if pa = i.1 + 3 then 1 else 2) .ao0 = .bo0 := by
                      split_ifs <;> rfl
                    simp [cfgCore, bitC, hle0, h0i, hsi, hcb]
                  · by_cases hbo : (⟨0, hm⟩ : Fin m) = i ∧ w = .bo0
                    · rcases hbo with ⟨h0i, rfl⟩
                      have hs0 : s ⟨0, hm⟩ = true := by rw [h0i]; exact hsi
                      have hcb : carryNextBit true (if pa = i.1 + 2 then 0 else if pa = i.1 + 3 then 1 else 2) .bo0 = .ao0 := by
                        split_ifs <;> rfl
                      simp [cfgCore, bitC, hle0, h0i, hsi, hcb]
                    · simp [cfgCore, bitC, hle0, h1, h2, h3, hao, hbo, hnle]
          · have hjpos : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            by_cases hji : i.1 < j.1
            · simp [cfgCore, bitC, hji, hj0]
            · have ha1 : i.1 + 1 < j.1 + (i.1 + 1) := by omega
              have ha2 : i.1 + 1 < j.1 + pa := by omega
              by_cases hjeq : j = i
              · subst hjeq
                cases w <;> simp [cfgCore, bitC, hj0, hjpos, ha1, ha2, hsi, bitIdle, bitIdle0, BitV.sym, BitV.swap]
              · have hsj : s j = false := hlow j (by have : j.1 ≠ i.1 := fun h => hjeq (Fin.ext h); omega)
                cases w <;> simp [cfgCore, bitC, hji, hj0, hjpos, ha1, ha2, hjeq, hsj, bitIdle, bitIdle0, BitV.sym]
        · simp [cfgCore, bitC, topC]
      have hvFlip : ∀ st', CfgValid (Cfg.flip s ⟨0, hm⟩ st') := fun _ j hj => by simp at hj
      by_cases hp2 : pa = i.1 + 2
      · subst hp2
        refine ⟨.flip s ⟨0, hm⟩ .entry, hvFlip _, hcf0, hstepBase .entry fun w => ?_, ?_⟩
        · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
            simp [hb, carryNextBit, carryNextBit0, flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
        · simp only [cfgPhi, flipOff, pow_zero, Nat.sub_self, add_zero, mul_zero]; omega
      · by_cases hp3 : pa = i.1 + 3
        · subst hp3
          refine ⟨.flip s ⟨0, hm⟩ (.race 0 0), hvFlip _, hcf0, hstepBase (.race 0 0) fun w => ?_, ?_⟩
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
              simp [hb, carryNextBit, carryNextBit0, flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
          · simp only [cfgPhi, flipOff, pow_zero, Nat.sub_self, add_zero, mul_zero]; omega
        · have hp4 : pa = i.1 + 4 := by omega
          subst hp4
          refine ⟨.flip s ⟨0, hm⟩ (.race 1 0), hvFlip _, hcf0, hstepBase (.race 1 0) fun w => ?_, ?_⟩
          · rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;> cases w <;>
              simp [hb, carryNextBit, carryNextBit0, flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
          · simp only [cfgPhi, flipOff, pow_zero, Nat.sub_self, add_zero, mul_zero]; omega

theorem cfg_exists_next_ret {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ) (hv : CfgValid (Cfg.ret s i pa pb)) :
    ∃ (c' : Cfg m) (hv' : CfgValid c'),
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k hv) (cfgMatch hm k hv') ∧
      cfgPhi c' = cfgPhi (Cfg.ret s i pa pb) + 1 := by
  by_cases hpaLt : pa < i.1 + 4
  · have hstep := ret_step_a_core hm s i pa pb hv hpaLt
    have hpbpa : pb ≤ pa := hv.2.2.2.2.1
    have hv' : CfgValid (Cfg.ret s i (pa + 1) pb) :=
      ⟨hv.1, hv.2.1, by omega, by omega, by omega, hv.2.2.2.2.2⟩
    refine ⟨.ret s i (pa + 1) pb, hv',
      kBlockingStep_of_canFire hm hk hv hv' (hstep.1 k) hstep.2, by simp [cfgPhi]; omega⟩
  · have hpbLt : pb < pa := by have := hv.2.2.2.2.2; omega
    rcases ret_step_b_core hm s i pa pb hv hpbLt with ⟨c', hv', hcf, hcore, hphi⟩
    exact ⟨c', hv', kBlockingStep_of_canFire hm hk hv hv' (hcf k) hcore, hphi⟩

theorem cfg_step_ret {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (pa pb : ℕ) (hv : CfgValid (Cfg.ret s i pa pb))
    {μ' : Matching (BipV m k)}
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) μ') :
    (∃ (c' : Cfg m) (hv' : CfgValid c'), μ' = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.ret s i pa pb) + 1) ∨
      IsDead m hm k μ' := by
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk (cfgMatch_padsMatched hm k hv) hst
  have hos := ret_onlySingles hm k s i pa pb hv
  rw [kBlockingStep_iff_canFire hm hk (cfgMatch_isAcceptable hm k hv)
    (cfgMatch_padsMatched hm k hv)] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · by_cases hpaLt : pa < i.1 + 4
    · have hvEq : v = retATarget hm s i pa := by
        by_cases h1 : pa < i.1 + 1
        · have hle : 1 ≤ pa ∧ pa ≤ i.1 + 1 := ⟨hv.2.2.1, by omega⟩
          have hpos : (⟨i.1 + 1 - pa, by omega⟩ : Fin m).1 ≠ 0 := by dsimp; omega
          have hsub : (⟨(⟨i.1 + 1 - pa, by omega⟩ : Fin m).1 - 1, by dsimp; omega⟩ : Fin m) =
              ⟨i.1 - pa, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [retASingle, retATarget, h1, hle, coreL, hpos, hsub] using hf.1
        · by_cases h2 : pa = i.1 + 1
          · subst h2
            have h0Eq : (⟨i.1 + 1 - (i.1 + 1), by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
            simpa [retASingle, retATarget, h0Eq, coreL] using hf.1
          · by_cases h3 : pa = i.1 + 2
            · subst h3
              have hnle : ¬ i.1 + 2 ≤ i.1 + 1 := by omega
              simpa [retASingle, retATarget, hnle, coreL] using hf.1
            · have h4 : pa = i.1 + 3 := by omega
              subst h4
              have hnle : ¬ i.1 + 3 ≤ i.1 + 1 := by omega
              rcases Bool.eq_false_or_eq_true (s ⟨0, hm⟩) with hb | hb <;>
                simpa [retASingle, retATarget, hnle, hb, BitV.sym, BitV.swap, coreL] using hf.1
      subst hvEq
      have hstep := ret_step_a_core hm s i pa pb hv hpaLt
      have hpbpa : pb ≤ pa := hv.2.2.2.2.1
      have hv' : CfgValid (Cfg.ret s i (pa + 1) pb) :=
        ⟨hv.1, hv.2.1, by omega, by omega, by omega, hv.2.2.2.2.2⟩
      left; exact ⟨.ret s i (pa + 1) pb, hv', blockingMove_eq_cfgMatch hm hv hv' _ _ hstep.2,
        by simp [cfgPhi]; omega⟩
    · have hpaEq : pa = i.1 + 4 := by have := hv.2.2.2.1; omega
      subst hpaEq
      have hnle : ¬ i.1 + 4 ≤ i.1 + 1 := by omega
      have hle0' : ¬ i < ⟨0, hm⟩ := by simp [Fin.lt_def]
      by_cases hb : s ⟨0, hm⟩ = false
      · have hvEq : v = bitC ⟨0, hm⟩ .bm1 := by
          simpa [retASingle, hnle, hb, BitV.sym, coreL] using hf.1
        subst hvEq
        exact False.elim (not_canFire_of_mem_coreH hm (h := bitC ⟨0, hm⟩ .ao0) (by simp [coreH])
          (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hle0', hb,
                carryNextBit, carryNextBit0, bitIdle0, BitV.sym]) hf)
      · have hbt : s ⟨0, hm⟩ = true := by cases h : s ⟨0, hm⟩ <;> simp_all
        have hvEq : v = bitC ⟨0, hm⟩ .bm0 := by
          simpa [retASingle, hnle, hbt, BitV.sym, BitV.swap, coreL] using hf.1
        subst hvEq
        exact False.elim (not_canFire_of_mem_coreH hm (h := bitC ⟨0, hm⟩ .ao1) (by simp [coreH])
          (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hle0', hbt,
                carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]) hf)
  · have hvEq : v = retBTarget i pb := by
      by_cases hpb0 : pb = 0 <;> simpa [retBSingle, retBTarget, hpb0, coreL] using hf.1
    subst hvEq
    by_cases hpbLt : pb < pa
    · rcases ret_step_b_core hm s i pa pb hv hpbLt with ⟨c', hv', _, hcore, hphi⟩
      left; exact ⟨c', hv', blockingMove_eq_cfgMatch hm hv hv' _ _ hcore, hphi⟩
    · -- pb = pa (so 1 ≤ pb ≤ i + 1 and retBTarget i pb = retASingle hm s i pa) → NoSingle → Dead.
      have hpeq : pb = pa := by have := hv.2.2.2.2.1; omega
      have hpa1 : 1 ≤ pa := hv.2.2.1
      have hpa0 : pa ≠ 0 := by omega
      have hpaLe : pa ≤ i.1 + 1 := by have := hv.2.2.2.2.2; omega
      have hEqT : retBTarget i pb = retASingle hm s i pa := by
        simp [retBTarget, retASingle, hpeq, hpa0, hpa1, hpaLe]
      right
      have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
      have h1b := (canFire_imp_blocking hm hk hf).2.1
      have hos' : OnlySingles (cfgMatch hm k hv) (retBSingle i pb) (retBTarget i pb) := by
        rw [hEqT]; exact hos.symm
      have hT_single : (cfgMatch hm k hv).val (Sum.inl (retBTarget i pb)) =
          Sum.inl (retBTarget i pb) := by
        rw [hEqT]
        have h1' : ¬ i < ⟨i.1 + 1 - pa, by omega⟩ := by simp [Fin.lt_def]; omega
        have h3 : i.1 + 1 - pa + pa = i.1 + 1 := by omega
        simp [retASingle, hpa1, hpaLe, cfgMatch, mkCoreMatching, cfgCore, bitC, h1', h3]
      exact isDead_of_noSingle hm hk hacc' hp'
        (noSingle_after_pair hos' h1a h1b hf.2.1 hT_single)

end Roommates.Convergence.BipExp
