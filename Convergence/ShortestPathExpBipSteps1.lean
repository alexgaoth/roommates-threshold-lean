import Convergence.ShortestPathExpBipCfg

/-
Core-level move extensionality (`blockingMove_eq_cfgMatch`), potential bound `cfgPhi_lt_term`,
and step classification plus live-successor witnesses for `top` and `carry` configurations in
`Convergence.ShortestPathExpBip`.
-/

namespace Roommates.Convergence.BipExp

/-- Core-level extensionality for `blockingMove (cfgMatch hm k hv) = cfgMatch hm k hv'`. -/
theorem blockingMove_eq_cfgMatch {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    {c c' : Cfg m} (hv : CfgValid c) (hv' : CfgValid c')
    {u v : Core m} (huv : (Sum.inl u : BipV m k) ≠ Sum.inl v)
    (hneq : (cfgMatch hm k hv).val (Sum.inl u) ≠ Sum.inl v)
    (hcore : ∀ x : Core m,
      (if x = u then v else if x = v then u
       else if x = cfgCore hm c u ∨ x = cfgCore hm c v then x
       else cfgCore hm c x) = cfgCore hm c' x) :
    blockingMove (cfgMatch hm k hv) huv hneq = cfgMatch hm k hv' := by
  apply Subtype.ext; ext y
  rcases y with x | p
  · change blockingMoveFun (cfgMatch hm k hv) (Sum.inl u) (Sum.inl v) (Sum.inl x) =
      Sum.inl (cfgCore hm c' x)
    unfold blockingMoveFun
    have h1 : ((Sum.inl x : BipV m k) = Sum.inl u) ↔ x = u := ⟨Sum.inl.inj, congrArg Sum.inl⟩
    have h2 : ((Sum.inl x : BipV m k) = Sum.inl v) ↔ x = v := ⟨Sum.inl.inj, congrArg Sum.inl⟩
    have hu : (cfgMatch hm k hv).val (Sum.inl u) = Sum.inl (cfgCore hm c u) := rfl
    have hvM : (cfgMatch hm k hv).val (Sum.inl v) = Sum.inl (cfgCore hm c v) := rfl
    have h3 : ((Sum.inl x : BipV m k) = (cfgMatch hm k hv).val (Sum.inl u) ∨
        (Sum.inl x : BipV m k) = (cfgMatch hm k hv).val (Sum.inl v)) ↔
        (x = cfgCore hm c u ∨ x = cfgCore hm c v) := by
      rw [hu, hvM]; exact ⟨fun h => h.imp Sum.inl.inj Sum.inl.inj, fun h => h.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    have hcx := hcore x
    by_cases hxu : x = u
    · rw [if_pos (h1.mpr hxu)]; rw [if_pos hxu] at hcx; exact congrArg Sum.inl hcx
    · rw [if_neg (mt h1.mp hxu)]; rw [if_neg hxu] at hcx
      by_cases hxv : x = v
      · rw [if_pos (h2.mpr hxv)]; rw [if_pos hxv] at hcx; exact congrArg Sum.inl hcx
      · rw [if_neg (mt h2.mp hxv)]; rw [if_neg hxv] at hcx
        by_cases hxp : x = cfgCore hm c u ∨ x = cfgCore hm c v
        · rw [if_pos (h3.mpr hxp)]; rw [if_pos hxp] at hcx; exact congrArg Sum.inl hcx
        · rw [if_neg (mt h3.mp hxp)]; rw [if_neg hxp] at hcx; exact congrArg Sum.inl hcx
  · change blockingMoveFun (cfgMatch hm k hv) (Sum.inl u) (Sum.inl v) (Sum.inr p) =
      (cfgMatch hm k hv').val (Sum.inr p)
    unfold blockingMoveFun
    have hu : (cfgMatch hm k hv).val (Sum.inl u) = Sum.inl (cfgCore hm c u) := rfl
    have hvM : (cfgMatch hm k hv).val (Sum.inl v) = Sum.inl (cfgCore hm c v) := rfl
    rw [hu, hvM]; simp [cfgMatch, mkCoreMatching]

theorem OnlySingles.symm {m k : ℕ} {μ : Matching (BipV m k)} {a b : Core m}
    (hos : OnlySingles μ a b) : OnlySingles μ b a :=
  fun x hx => (hos x hx).symm

/-- Helper to derive `OnlySingles (cfgMatch hm k hv) a b` from `cfgCore`. -/
theorem onlySingles_cfgMatch {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {c : Cfg m} (hv : CfgValid c)
    {a b : Core m} (h : ∀ x : Core m, cfgCore hm c x = x → x = a ∨ x = b) :
    OnlySingles (cfgMatch hm k hv) a b := by
  intro x hx; exact h x (Sum.inl.inj hx)

/-- Helper to construct a `KBlockingStep` from `CanFire` + `hcore`. -/
theorem kBlockingStep_of_canFire {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {c c' : Cfg m} (hv : CfgValid c) (hv' : CfgValid c')
    {u v : Core m} (hf : CanFire m hm (cfgMatch hm k hv) u v)
    (hcore : ∀ x : Core m,
      (if x = u then v else if x = v then u
       else if x = cfgCore hm c u ∨ x = cfgCore hm c v then x
       else cfgCore hm c x) = cfgCore hm c' x) :
    KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) (cfgMatch hm k hv') := by
  rw [kBlockingStep_iff_canFire hm hk (cfgMatch_isAcceptable hm k hv) (cfgMatch_padsMatched hm k hv)]
  refine ⟨u, v, hf, (blockingMove_eq_cfgMatch hm hv hv' _ _ hcore).symm⟩

theorem bitIdle_ne_self (b : Bool) (x : BitV) : bitIdle b x ≠ x := by
  cases b <;> cases x <;> decide

theorem topIdle_ne_self (t : TopV) : topIdle t ≠ t := by
  cases t <;> decide

/-- Helper: `2 * bitVal s - bitCount s` summed over a prefix. -/
theorem finset_two_mul_sum {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ) :
    2 * (∑ j ∈ A, f j) = ∑ j ∈ A, 2 * f j := by
  refine Finset.induction_on A (by simp) fun a B ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]; omega

theorem two_mul_bitVal_sub_bitCount_eq {m : ℕ} (s : Fin m → Bool) :
    2 * bitVal s - bitCount s = ∑ j : Fin m, if s j then 2 * 2 ^ j.1 - 1 else 0 := by
  have hle : bitCount s ≤ 2 * bitVal s := by have := bitCount_le_bitVal s; omega
  have hsum : (∑ j : Fin m, if s j then 2 * 2 ^ j.1 - 1 else 0) + bitCount s = 2 * bitVal s := by
    unfold bitCount bitVal
    rw [finset_two_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases s j
    · simp
    · have h1 : 1 ≤ 2 ^ j.1 := Nat.one_le_two_pow; simp only [↓reduceIte]; omega
  omega

theorem sum_range_two_pow_sub_one (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 * 2 ^ j - 1)) = 2 * (2 ^ n - 1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : n ≤ 2 ^ n - 1 := nat_le_two_pow_sub_one n
      have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega

theorem sum_fin_lt_eq_range {m : ℕ} (r : ℕ) (hr : r ≤ m) (f : ℕ → ℕ) :
    (∑ j : Fin m, if j.1 < r then f j.1 else 0) = ∑ k ∈ Finset.range r, f k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin m) _ => j.1) ?_ ?_ ?_ ?_
  · intro j hj; simp at hj ⊢; exact hj
  · intro j₁ _ j₂ _ h; exact Fin.ext h
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  · intro j _; rfl

theorem bitVal_prefix_bound {m : ℕ} (s : Fin m → Bool) (r : ℕ) (hr : r ≤ m)
    (hlow : ∀ j : Fin m, j.1 < r → s j = false) :
    (2 * bitVal s - bitCount s) + (2 * (2 ^ r - 1) - r) ≤ 2 * (2 ^ m - 1) - m := by
  rw [two_mul_bitVal_sub_bitCount_eq, ← sum_range_two_pow_sub_one r, ← sum_range_two_pow_sub_one m,
    ← sum_fin_lt_eq_range r hr, ← sum_fin_lt_eq_range m (le_refl m)]
  rw [← Finset.sum_add_distrib]
  simp only [Fin.is_lt, ↓reduceIte]
  suffices ∀ (A : Finset (Fin m)),
      (∑ j ∈ A, ((if s j then 2 * 2 ^ j.1 - 1 else 0) + (if j.1 < r then 2 * 2 ^ j.1 - 1 else 0))) ≤
      ∑ j ∈ A, (2 * 2 ^ j.1 - 1) from this _
  intro A
  refine Finset.induction_on A (by simp) fun a B ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  by_cases hlt : a.1 < r
  · simp [hlt, hlow a hlt]; omega
  · cases s a <;> simp [hlt] <;> omega

/-- Every valid non-terminal configuration has strictly smaller `cfgPhi` than `.top true true`. -/
theorem cfgPhi_lt_term {m : ℕ} {c : Cfg m} (hv : CfgValid c) (hne : c ≠ .top true true) :
    cfgPhi c < cfgPhi (Cfg.top (m := m) true true) := by
  cases c with
  | flip s i st =>
      have hb := bitVal_prefix_bound s i.1 (by omega) hv
      have h1 : bitCount s ≤ bitVal s := bitCount_le_bitVal s
      have h2 : i.1 ≤ 2 ^ i.1 - 1 := nat_le_two_pow_sub_one i.1
      have h3 : flipOff st ≤ 10 := by
        cases st with
        | entry => simp [flipOff]
        | race pa pb => simp [flipOff]; omega
        | mid => simp [flipOff]
        | postAm => simp [flipOff]
        | postAo => simp [flipOff]
      have h4 : i.1 + 1 ≤ m := i.2
      simp only [cfgPhi, entryPhi, ↓reduceIte]
      omega
  | carry s i pa =>
      rcases hv with ⟨hlow, hpaM⟩
      have hb := bitVal_prefix_bound s (i.1 + 1) i.2 (fun j hj => hlow j (by omega))
      have h1 : bitCount s ≤ bitVal s := bitCount_le_bitVal s
      have h2 : i.1 + 1 ≤ 2 ^ (i.1 + 1) - 1 := nat_le_two_pow_sub_one (i.1 + 1)
      have hpaB : 12 * i.1 + 11 + pa.1 < 12 * m + 2 := by
        by_cases htop : i.1 + 1 = m
        · have := hpaM htop; omega
        · have : i.1 + 1 < m := by omega
          have : pa.1 < 3 := pa.2
          omega
      simp only [cfgPhi, entryPhi, ↓reduceIte]
      omega
  | ret s i pa pb =>
      rcases hv with ⟨hsi, hlow, hpa1, hpa4, hpbpa, hpb1⟩
      let s' := Function.update s i false
      have hlow' : ∀ j : Fin m, j.1 < i.1 + 1 → s' j = false := by
        intro j hj
        by_cases hjeq : j = i
        · subst hjeq; simp [s']
        · have : j.1 < i.1 := by have : j.1 ≠ i.1 := fun h => hjeq (Fin.ext h); omega
          simp [s', hjeq, hlow j this]
      have hb := bitVal_prefix_bound s' (i.1 + 1) i.2 hlow'
      have hvs : bitVal s = bitVal s' + 2 ^ i.1 := bitVal_update_false s i hsi
      have hcs : bitCount s = bitCount s' + 1 := bitCount_update_false s i hsi
      have h1 : bitCount s' ≤ bitVal s' := bitCount_le_bitVal s'
      have hp1 : 1 ≤ 2 ^ i.1 := Nat.one_le_two_pow
      have hp2 : i.1 + 1 ≤ 2 ^ i.1 := Nat.lt_two_pow_self
      have h2p : 2 ^ (i.1 + 1) = 2 * 2 ^ i.1 := by ring
      have h4 : i.1 + 1 ≤ m := i.2
      simp only [cfgPhi, entryPhi, ↓reduceIte]
      omega
  | top aDone bDone =>
      cases aDone <;> cases bDone
      · simp [cfgPhi]; omega
      · simp [cfgPhi]
      · simp [cfgPhi]
      · exact False.elim (hne rfl)

/- ### Step classification & canonical witness for `top` -/

theorem cfg_step_top {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (aDone bDone : Bool) {μ' : Matching (BipV m k)}
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k (c := Cfg.top (m := m) aDone bDone) trivial) μ') :
    (∃ (c' : Cfg m) (hv' : CfgValid c'), μ' = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.top (m := m) aDone bDone) + 1) ∨
      IsDead m hm k μ' := by
  have hv0 : CfgValid (Cfg.top (m := m) aDone bDone) := trivial
  have hacc' := hst.isAcceptable_right
  have hp' := padsMatched_preserved hm hk (cfgMatch_padsMatched hm k hv0) hst
  have hos : OnlySingles (cfgMatch hm k hv0)
      (if aDone then topC .finA else topC .goA) (if bDone then topC .finB else topC .goB) := by
    refine onlySingles_cfgMatch hm k hv0 fun x hx => ?_
    rcases x with ⟨j, v⟩ | t
    · exact False.elim (bitIdle_ne_self false v (Prod.mk.inj (Sum.inl.inj hx)).2)
    · cases aDone <;> cases bDone <;> cases t <;> simp [cfgCore, topC] at hx ⊢
  rw [kBlockingStep_iff_canFire hm hk (cfgMatch_isAcceptable hm k hv0)
    (cfgMatch_padsMatched hm k hv0)] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  rcases hos u hf.2.1 with rfl | rfl
  · cases aDone
    · have hv : v = topC .midB := by simpa [coreL] using hf.1
      subst hv
      have hv1 : CfgValid (Cfg.top (m := m) true bDone) := trivial
      left; refine ⟨.top true bDone, hv1, ?_, by cases bDone <;> simp [cfgPhi]⟩
      refine blockingMove_eq_cfgMatch hm hv0 hv1 _ _ fun x => ?_
      rcases x with ⟨j, w⟩ | t
      · simp [cfgCore, bitC, topC]
      · cases bDone <;> cases t <;> simp [cfgCore, topC]
    · have := hf.1; simp [coreL] at this
  · cases bDone
    · have hv : v = topC .goA ∨ v = topC .midA := by simpa [coreL] using hf.1
      rcases hv with rfl | rfl
      · cases aDone
        · right
          have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
          have h1b := (canFire_imp_blocking hm hk hf).2.1
          exact isDead_of_noSingle hm hk hacc' hp'
            (noSingle_after_pair hos.symm h1a h1b (by rfl) (by rfl))
        · right
          have h1a := (bipGraph m hm k).ne_of_adj (canFire_imp_blocking hm hk hf).1
          have h1b := (canFire_imp_blocking hm hk hf).2.1
          have hgoB : (cfgMatch hm k hv0).val (Sum.inl (topC .goB)) = Sum.inl (topC .goB) := rfl
          have hgoA : (cfgMatch hm k hv0).val (Sum.inl (topC .goA)) = Sum.inl (topC .midB) := rfl
          have hos' := onlySingles_after_fire hos.symm h1a h1b hgoB hgoA
          refine isDead_top hm hk hacc' hp' (by simpa [topC] using hos')
            (blockingMove_freed_core h1a h1b hgoA (by simp) (by simp)) ?_
          rw [blockingMove_keep_core h1a h1b hgoB hgoA (by simp) (by simp) (by simp)]
          rfl
      · have hv1 : CfgValid (Cfg.top (m := m) aDone true) := trivial
        left; refine ⟨.top aDone true, hv1, ?_, by cases aDone <;> simp [cfgPhi]⟩
        refine blockingMove_eq_cfgMatch hm hv0 hv1 _ _ fun x => ?_
        rcases x with ⟨j, w⟩ | t
        · simp [cfgCore, bitC, topC]
        · cases aDone <;> cases t <;> simp [cfgCore, topC]
    · have := hf.1; simp [coreL] at this

theorem cfg_exists_next_top {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (aDone bDone : Bool) (hne : Cfg.top (m := m) aDone bDone ≠ .top true true) :
    ∃ (c' : Cfg m) (hv' : CfgValid c'),
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k (c := Cfg.top (m := m) aDone bDone) trivial) (cfgMatch hm k hv') ∧
      cfgPhi c' = cfgPhi (Cfg.top (m := m) aDone bDone) + 1 := by
  have hv0 : CfgValid (Cfg.top (m := m) aDone bDone) := trivial
  cases aDone
  · have hv1 : CfgValid (Cfg.top (m := m) true bDone) := trivial
    refine ⟨.top true bDone, hv1, ?_, by cases bDone <;> simp [cfgPhi]⟩
    refine kBlockingStep_of_canFire hm hk hv0 hv1 (u := topC .goA) (v := topC .midB)
      ⟨by simp [coreL], rfl, Or.inr ⟨topC .finA, by simp [coreL], rfl, by simp [coreH, coreL]⟩⟩ fun x => ?_
    rcases x with ⟨j, w⟩ | t
    · simp [cfgCore, bitC, topC]
    · cases bDone <;> cases t <;> simp [cfgCore, topC]
  · cases bDone
    · have hv1 : CfgValid (Cfg.top (m := m) true true) := trivial
      refine ⟨.top true true, hv1, ?_, by simp [cfgPhi]⟩
      refine kBlockingStep_of_canFire hm hk hv0 hv1 (u := topC .goB) (v := topC .midA)
        ⟨by simp [coreL], rfl, Or.inr ⟨topC .finB, by simp [coreL], rfl, by simp [coreH, coreL]⟩⟩ fun x => ?_
      rcases x with ⟨j, w⟩ | t
      · simp [cfgCore, bitC, topC]
      · cases t <;> simp [cfgCore, topC]
    · exact False.elim (hne rfl)

/- ### Step classification & canonical witness for `carry` -/

theorem carryNextBit_singles (b : Bool) (pa : Fin 3) (x : BitV) (hx : x ≠ .goB)
    (hfix : carryNextBit b pa x = x) :
    x = (if pa.1 = 0 then .goA else if pa.1 = 1 then BitV.sym b .a0 else BitV.sym b .e0) := by
  rcases pa with ⟨pa, hpa⟩
  match pa with
  | 0 | 1 | 2 =>
      cases b <;> cases x <;> simp_all [carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
  | _ + 3 => omega

theorem cfg_carry_step_bo1 {m : ℕ} (hm : 1 ≤ m)
    (s : Fin m → Bool) (i : Fin m) (pa : Fin 3) (hv : CfgValid (Cfg.carry s i pa)) :
    ∃ (c' : Cfg m) (_ : CfgValid c'),
      (∀ x : Core m,
        (if x = bitC i .bo1 then bitC i .ao1 else if x = bitC i .ao1 then bitC i .bo1
         else if x = cfgCore hm (.carry s i pa) (bitC i .bo1) ∨
                 x = cfgCore hm (.carry s i pa) (bitC i .ao1) then x
         else cfgCore hm (.carry s i pa) x) = cfgCore hm c' x) ∧
      cfgPhi c' = cfgPhi (Cfg.carry s i pa) + 1 := by
  rcases hv with ⟨hlow, hpaM⟩
  by_cases hlt : i.1 + 1 < m
  · let j1 : Fin m := ⟨i.1 + 1, hlt⟩
    rcases pa with ⟨pa, hpa⟩
    match pa with
    | 0 =>
        have hv' : CfgValid (Cfg.flip s j1 .entry) := fun j hj => hlow j (by dsimp [j1] at hj; omega)
        refine ⟨.flip s j1 .entry, hv', fun x => ?_, by simp [cfgPhi, flipOff, j1]; omega⟩
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : j = i
          · subst hji
            have hne1 : j ≠ j1 := by simp [j1, Fin.ext_iff]
            have hng : nextGoB j = bitC j1 .goB := by simp [nextGoB, hlt, j1]
            have hsj : s j = false := hlow j (le_refl _)
            cases w <;> simp [cfgCore, bitC, hne1, hng, hsj, bitIdle, bitIdle0, BitV.sym]
          · by_cases hj1 : j = j1
            · subst hj1
              have h1 : j1.1 = i.1 + 1 := rfl
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;> cases w <;>
                simp [cfgCore, bitC, hji, h1, hng, hb, carryNextBit, carryNextBit0,
                  flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
            · have h1 : j.1 ≠ i.1 + 1 := fun h => hj1 (Fin.ext h)
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              simp [cfgCore, bitC, hji, hj1, h1, hng]
        · have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
          simp [cfgCore, bitC, topC, hlt, hng]
    | 1 =>
        have hv' : CfgValid (Cfg.flip s j1 (.race 0 0)) := fun j hj => hlow j (by dsimp [j1] at hj; omega)
        refine ⟨.flip s j1 (.race 0 0), hv', fun x => ?_, by simp [cfgPhi, flipOff, j1]; omega⟩
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : j = i
          · subst hji
            have hne1 : j ≠ j1 := by simp [j1, Fin.ext_iff]
            have hng : nextGoB j = bitC j1 .goB := by simp [nextGoB, hlt, j1]
            have hsj : s j = false := hlow j (le_refl _)
            cases w <;> simp [cfgCore, bitC, hne1, hng, hsj, bitIdle, bitIdle0, BitV.sym]
          · by_cases hj1 : j = j1
            · subst hj1
              have h1 : j1.1 = i.1 + 1 := rfl
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;> cases w <;>
                simp [cfgCore, bitC, hji, h1, hng, hb, carryNextBit, carryNextBit0,
                  flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
            · have h1 : j.1 ≠ i.1 + 1 := fun h => hj1 (Fin.ext h)
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              simp [cfgCore, bitC, hji, hj1, h1, hng]
        · have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
          simp [cfgCore, bitC, topC, hlt, hng]
    | 2 =>
        have hv' : CfgValid (Cfg.flip s j1 (.race 1 0)) := fun j hj => hlow j (by dsimp [j1] at hj; omega)
        refine ⟨.flip s j1 (.race 1 0), hv', fun x => ?_, by simp [cfgPhi, flipOff, j1]; omega⟩
        rcases x with ⟨j, w⟩ | t
        · by_cases hji : j = i
          · subst hji
            have hne1 : j ≠ j1 := by simp [j1, Fin.ext_iff]
            have hng : nextGoB j = bitC j1 .goB := by simp [nextGoB, hlt, j1]
            have hsj : s j = false := hlow j (le_refl _)
            cases w <;> simp [cfgCore, bitC, hne1, hng, hsj, bitIdle, bitIdle0, BitV.sym]
          · by_cases hj1 : j = j1
            · subst hj1
              have h1 : j1.1 = i.1 + 1 := rfl
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;> cases w <;>
                simp [cfgCore, bitC, hji, h1, hng, hb, carryNextBit, carryNextBit0,
                  flipBit, flipBit0, bitIdle0, BitV.sym, BitV.swap]
            · have h1 : j.1 ≠ i.1 + 1 := fun h => hj1 (Fin.ext h)
              have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
              simp [cfgCore, bitC, hji, hj1, h1, hng]
        · have hng : nextGoB i = bitC j1 .goB := by simp [nextGoB, hlt, j1]
          simp [cfgCore, bitC, topC, hlt, hng]
    | _ + 3 => omega
  · have hEqm : i.1 + 1 = m := by omega
    have hpa2 : pa.1 < 2 := hpaM hEqm
    have hall : ∀ j : Fin m, s j = false := fun j => hlow j (by omega)
    have hbv : bitVal s = 0 := by unfold bitVal; simp [hall]
    have hbc : bitCount s = 0 := by unfold bitCount; simp [hall]
    rcases pa with ⟨pa, hpa⟩
    match pa with
    | 0 =>
        refine ⟨.top false false, trivial, fun x => ?_, ?_⟩
        · rcases x with ⟨j, w⟩ | t
          · by_cases hji : j = i
            · subst hji
              have hng : nextGoB j = topC .goB := by simp [nextGoB, hlt]
              cases w <;> simp [cfgCore, bitC, topC, hng, bitIdle, bitIdle0, BitV.sym]
            · have h1 : j.1 ≠ i.1 + 1 := by omega
              have hng : nextGoB i = topC .goB := by simp [nextGoB, hlt]
              simp [cfgCore, bitC, topC, hji, h1, hng, hall j]
          · have hng : nextGoB i = topC .goB := by simp [nextGoB, hlt]
            cases t <;> simp [cfgCore, bitC, topC, hlt, hng]
        · simp only [cfgPhi, hbv, hbc, zero_add, hEqm, Bool.false_eq_true, ↓reduceIte]; omega
    | 1 =>
        refine ⟨.top true false, trivial, fun x => ?_, ?_⟩
        · rcases x with ⟨j, w⟩ | t
          · by_cases hji : j = i
            · subst hji
              have hng : nextGoB j = topC .goB := by simp [nextGoB, hlt]
              cases w <;> simp [cfgCore, bitC, topC, hng, bitIdle, bitIdle0, BitV.sym]
            · have h1 : j.1 ≠ i.1 + 1 := by omega
              have hng : nextGoB i = topC .goB := by simp [nextGoB, hlt]
              simp [cfgCore, bitC, topC, hji, h1, hng, hall j]
          · have hng : nextGoB i = topC .goB := by simp [nextGoB, hlt]
            cases t <;> simp [cfgCore, bitC, topC, hlt, hng]
        · simp only [cfgPhi, hbv, hbc, zero_add, hEqm, Bool.false_eq_true, ↓reduceIte]; omega
    | _ + 2 => dsimp at hpa2; omega

theorem cfg_exists_next_carry {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (pa : Fin 3) (hv : CfgValid (Cfg.carry s i pa)) :
    ∃ (c' : Cfg m) (hv' : CfgValid c'),
      KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
        (cfgMatch hm k hv) (cfgMatch hm k hv') ∧
      cfgPhi c' = cfgPhi (Cfg.carry s i pa) + 1 := by
  rcases cfg_carry_step_bo1 hm s i pa hv with ⟨c', hv', hcore, hphi⟩
  refine ⟨c', hv', kBlockingStep_of_canFire hm hk hv hv' (u := bitC i .bo1) (v := bitC i .ao1) ?_ hcore, hphi⟩
  refine ⟨by simp [coreL], by simp [cfgMatch, mkCoreMatching, cfgCore, bitC], Or.inr ⟨nextGoB i, ?_, ?_, ?_⟩⟩
  · simp [coreL]
  · simp [cfgMatch, mkCoreMatching, cfgCore, bitC]
  · have hne : bitC i .bm0 ≠ nextGoB i := by
      intro h; unfold nextGoB at h; split_ifs at h; simp [bitC] at h
    intro h; simp [coreH, coreL, hne] at h

theorem cfg_step_carry {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin m → Bool) (i : Fin m) (pa : Fin 3) (hv : CfgValid (Cfg.carry s i pa))
    {μ' : Matching (BipV m k)}
    (hst : KBlockingStep (bipGraph m hm k) (bipProfile m hm k).rank k
      (cfgMatch hm k hv) μ') :
    (∃ (c' : Cfg m) (hv' : CfgValid c'), μ' = cfgMatch hm k hv' ∧
        cfgPhi c' = cfgPhi (Cfg.carry s i pa) + 1) ∨
      IsDead m hm k μ' := by
  rcases hv with ⟨hlow, hpaM⟩
  have hv0 : CfgValid (Cfg.carry s i pa) := ⟨hlow, hpaM⟩
  rw [kBlockingStep_iff_canFire hm hk (cfgMatch_isAcceptable hm k hv0)
    (cfgMatch_padsMatched hm k hv0)] at hst
  rcases hst with ⟨u, v, hf, rfl⟩
  by_cases hlt : i.1 + 1 < m
  · let j1 : Fin m := ⟨i.1 + 1, hlt⟩
    have hos : OnlySingles (cfgMatch hm k hv0)
        (bitC j1 (if pa.1 = 0 then .goA else if pa.1 = 1 then BitV.sym (s j1) .a0 else BitV.sym (s j1) .e0))
        (bitC i .bo1) := by
      refine onlySingles_cfgMatch hm k hv0 fun x hx => ?_
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : j = i
        · subst hji
          by_cases hao : w = .ao1
          · subst hao; simp [cfgCore] at hx
            unfold nextGoB at hx; split_ifs at hx
            · have := (Prod.mk.inj (Sum.inl.inj hx)).1; simp [Fin.ext_iff] at this
          · by_cases hbo : w = .bo1
            · subst hbo; right; rfl
            · simp [cfgCore, bitC, hao, hbo] at hx
              exact False.elim (bitIdle_ne_self false w hx)
        · by_cases h1 : j.1 = i.1 + 1
          · have hjeq : j = j1 := Fin.ext h1; subst hjeq
            by_cases hgb : w = .goB
            · subst hgb; simp [cfgCore, bitC, hji, h1] at hx
            · simp [cfgCore, bitC, hji, h1, hgb] at hx
              left; exact congrArg (bitC j1) (carryNextBit_singles (s j1) pa w hgb hx)
          · simp [cfgCore, bitC, hji, h1] at hx
            exact False.elim (bitIdle_ne_self (s j) w hx)
      · simp [cfgCore, topC, hlt] at hx
        exact False.elim (topIdle_ne_self t hx)
    rcases hos u hf.2.1 with rfl | rfl
    · rcases pa with ⟨pa, hpa⟩
      match pa with
      | 0 =>
          simp only [↓reduceIte] at hf ⊢
          have hvEq : v = bitC j1 .bsw := by simpa [coreL] using hf.1
          subst hvEq
          have hv1 : CfgValid (Cfg.carry s i 1) := ⟨hlow, fun h => by omega⟩
          left; refine ⟨.carry s i 1, hv1, ?_, by simp [cfgPhi]⟩
          refine blockingMove_eq_cfgMatch hm hv0 hv1 _ _ fun x => ?_
          rcases x with ⟨j, w⟩ | t
          · by_cases hji : j = i
            · subst hji; have hne : j ≠ j1 := by simp [j1, Fin.ext_iff]
              have hne' : j1 ≠ j := hne.symm
              have h1 : j1.1 = j.1 + 1 := rfl
              simp [cfgCore, bitC, hne, hne', h1]
            · by_cases hj1 : j = j1
              · subst hj1
                have h1 : j1.1 = i.1 + 1 := rfl
                rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;> cases w <;>
                  simp [cfgCore, bitC, hji, h1, hb, carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
              · have h1 : j.1 ≠ i.1 + 1 := fun h => hj1 (Fin.ext h)
                have hne' : j1 ≠ i := by simp [j1, Fin.ext_iff]
                have h1' : j1.1 = i.1 + 1 := rfl
                simp [cfgCore, bitC, hji, hj1, h1, hne', h1']
          · have hne' : j1 ≠ i := by simp [j1, Fin.ext_iff]
            have h1' : j1.1 = i.1 + 1 := rfl
            simp [cfgCore, bitC, topC, hlt, hne', h1']
      | 1 =>
          simp only [Nat.one_ne_zero, ↓reduceIte] at hf ⊢
          have hvEq : v = bitC j1 (BitV.sym (s j1) .b0) := by
            rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;>
              simpa [hb, BitV.sym, BitV.swap, coreL] using hf.1
          subst hvEq
          have hv2 : CfgValid (Cfg.carry s i 2) := ⟨hlow, fun h => by omega⟩
          left; refine ⟨.carry s i 2, hv2, ?_, by simp [cfgPhi]⟩
          refine blockingMove_eq_cfgMatch hm hv0 hv2 _ _ fun x => ?_
          rcases x with ⟨j, w⟩ | t
          · by_cases hji : j = i
            · subst hji; have hne : j ≠ j1 := by simp [j1, Fin.ext_iff]
              have hne' : j1 ≠ j := hne.symm
              have h1 : j1.1 = j.1 + 1 := rfl
              cases s j1 <;> simp [cfgCore, bitC, hne, hne', h1, BitV.sym, BitV.swap]
            · by_cases hj1 : j = j1
              · subst hj1
                have h1 : j1.1 = i.1 + 1 := rfl
                rcases Bool.eq_false_or_eq_true (s j1) with hb | hb <;> cases w <;>
                  simp [cfgCore, bitC, hji, h1, hb, carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]
              · have h1 : j.1 ≠ i.1 + 1 := fun h => hj1 (Fin.ext h)
                have hne' : j1 ≠ i := by simp [j1, Fin.ext_iff]
                have h1' : j1.1 = i.1 + 1 := rfl
                cases s j1 <;> simp [cfgCore, bitC, hji, hj1, h1, hne', h1', BitV.sym, BitV.swap]
          · have hne' : j1 ≠ i := by simp [j1, Fin.ext_iff]
            have h1' : j1.1 = i.1 + 1 := rfl
            cases s j1 <;> simp [cfgCore, bitC, topC, hlt, hne', h1', BitV.sym, BitV.swap]
      | 2 =>
          simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hf
          have hne' : j1 ≠ i := by simp [j1, Fin.ext_iff]
          have h1 : j1.1 = i.1 + 1 := rfl
          by_cases hb : s j1 = false
          · have hvEq : v = bitC j1 .bm1 := by simpa [hb, BitV.sym, coreL] using hf.1
            subst hvEq
            exact False.elim (not_canFire_of_mem_coreH hm (h := bitC j1 .ao0) (by simp [coreH])
              (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hne', h1, hb, carryNextBit, carryNextBit0, bitIdle0, BitV.sym]) hf)
          · have hbt : s j1 = true := by cases h : s j1 <;> simp_all
            have hvEq : v = bitC j1 .bm0 := by simpa [hbt, BitV.sym, BitV.swap, coreL] using hf.1
            subst hvEq
            exact False.elim (not_canFire_of_mem_coreH hm (h := bitC j1 .ao1) (by simp [coreH])
              (by simp [cfgMatch, mkCoreMatching, cfgCore, bitC, hne', h1, hbt, carryNextBit, carryNextBit0, bitIdle0, BitV.sym, BitV.swap]) hf)
      | _ + 3 => omega
    · have hvEq : v = bitC i .ao1 := by simpa [coreL] using hf.1
      subst hvEq
      rcases cfg_carry_step_bo1 hm s i pa hv0 with ⟨c', hv', hcore, hphi⟩
      left; exact ⟨c', hv', blockingMove_eq_cfgMatch hm hv0 hv' _ _ hcore, hphi⟩
  · have hEqm : i.1 + 1 = m := by omega
    have hpa2 : pa.1 < 2 := hpaM hEqm
    have hos : OnlySingles (cfgMatch hm k hv0)
        (if pa.1 = 0 then topC .goA else topC .finA) (bitC i .bo1) := by
      refine onlySingles_cfgMatch hm k hv0 fun x hx => ?_
      rcases x with ⟨j, w⟩ | t
      · by_cases hji : j = i
        · subst hji
          by_cases hao : w = .ao1
          · subst hao; simp [cfgCore, nextGoB, hlt, topC] at hx
          · by_cases hbo : w = .bo1
            · subst hbo; right; rfl
            · simp [cfgCore, bitC, hao, hbo] at hx
              exact False.elim (bitIdle_ne_self false w hx)
        · have h1 : j.1 ≠ i.1 + 1 := by omega
          simp [cfgCore, bitC, hji, h1] at hx
          exact False.elim (bitIdle_ne_self (s j) w hx)
      · rcases pa with ⟨pa, hpa⟩
        match pa with
        | 0 | 1 => cases t <;> simp [cfgCore, bitC, topC, hlt] at hx ⊢
        | _ + 2 => dsimp at hpa2; omega
    rcases hos u hf.2.1 with rfl | rfl
    · rcases pa with ⟨pa, hpa⟩
      match pa with
      | 0 =>
          simp only [↓reduceIte] at hf ⊢
          have hvEq : v = topC .midB := by simpa [coreL] using hf.1
          subst hvEq
          have hv1 : CfgValid (Cfg.carry s i 1) := ⟨hlow, fun _ => by omega⟩
          left; refine ⟨.carry s i 1, hv1, ?_, by simp [cfgPhi]⟩
          refine blockingMove_eq_cfgMatch hm hv0 hv1 _ _ fun x => ?_
          rcases x with ⟨j, w⟩ | t
          · simp [cfgCore, bitC, topC, hlt]
            by_cases hji : j = i
            · subst hji; simp
            · have h1 : j.1 ≠ i.1 + 1 := by omega
              simp [hji, h1]
          · cases t <;> simp [cfgCore, bitC, topC, hlt]
      | 1 =>
          simp only [Nat.one_ne_zero, ↓reduceIte] at hf
          have := hf.1; simp [coreL] at this
      | _ + 2 => dsimp at hpa2; omega
    · have hvEq : v = bitC i .ao1 := by simpa [coreL] using hf.1
      subst hvEq
      rcases cfg_carry_step_bo1 hm s i pa hv0 with ⟨c', hv', hcore, hphi⟩
      left; exact ⟨c', hv', blockingMove_eq_cfgMatch hm hv0 hv' _ _ hcore, hphi⟩

end Roommates.Convergence.BipExp
