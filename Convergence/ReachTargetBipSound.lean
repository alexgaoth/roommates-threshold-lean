import Convergence.ReachTargetBipFlip

/-!
# Bipartite `k`-Stability Target Reachability: Global Soundness (`CoreReachable → Φ.eval = true`)

Defines the generic `B → A` trail matching `trailFun`, semantic invariants `GoodEnv`, `CanFlip`,
`NodeSem`, `TrailInv`, `FlipInv`, and the global step-closed invariant `SoundInv`, and proves
`core_sound : QReach Φ (startCore Φ) (targetCore Φ) → Φ.eval = true`.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates.Convergence.ReachQBF

local instance decQCoreMem {Φ : QBF} (a : QCore Φ) (l : List (QCore Φ)) :
    Decidable (a ∈ l) := decListMem a l

-- Section 1: Generic Trail Matching (`trailFun`) and Algebraic Step Equalities

/-- Trail matching obtained from an involution `base` by unpairing a nonempty simple list `P`
of B-side vertices and pairing each `base P[j]` with `P[j+1]`. -/
def trailFun {Φ : QBF} (base : QCore Φ → QCore Φ) (P : List (QCore Φ)) (x : QCore Φ) : QCore Φ :=
  if x ∈ P then
    match prevIn x P with
    | some p => base p
    | none   => x
  else if base x ∈ P then
    match nextIn (base x) P with
    | some q => q
    | none   => x
  else base x

theorem trailFun_singleton {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hinv : Function.Involutive base) (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x)
    (b : QCore Φ) :
    trailFun base [b] = unpair base b (base b) := by
  have hinv' : ∀ y, base (base y) = y := hinv
  funext x
  by_cases h1 : x = b
  · subst x; simp [trailFun, prevIn, unpair]
  by_cases h2 : x = base b
  · subst x
    have hne : base b ≠ b := fun h => hsr b (congrArg (qSide Φ) h)
    simp [trailFun, hne, hinv', nextIn, unpair]
  · have h3 : base x ≠ b := fun h => h2 (by rw [← h, hinv'])
    simp [trailFun, h1, h2, h3, unpair]

private theorem mem_P_not_base_mem {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x) {P : List (QCore Φ)}
    (hB : ∀ b ∈ P, qSide Φ b = false) {x : QCore Φ} (hx : x ∈ P) :
    base x ∉ P := fun hbx =>
  hsr x ((hB _ hbx).trans (hB _ hx).symm)

theorem trailFun_involutive {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hinv : Function.Involutive base) (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x)
    {P : List (QCore Φ)} (hnd : P.Nodup) (hB : ∀ b ∈ P, qSide Φ b = false) :
    Function.Involutive (trailFun base P) := by
  have hinv' : ∀ y, base (base y) = y := hinv
  intro x
  by_cases hx : x ∈ P
  · simp only [trailFun, hx, ↓reduceIte]
    cases hp : prevIn x P with
    | none => simp [hx, hp]
    | some p =>
        have hp_mem : p ∈ P := prevIn_mem_left hp
        have hbp_not : base p ∉ P := mem_P_not_base_mem hsr hB hp_mem
        have hnext : nextIn p P = some x := (nextIn_eq_some_iff_prevIn_eq_some hnd).mpr hp
        simp [hbp_not, hinv', hp_mem, hnext]
  · by_cases hbx : base x ∈ P
    · simp only [trailFun, hx, hbx, ↓reduceIte]
      cases hn : nextIn (base x) P with
      | none => simp [hx, hbx, hn]
      | some q =>
          have hq_mem : q ∈ P := nextIn_mem_right hn
          have hprev : prevIn q P = some (base x) := (nextIn_eq_some_iff_prevIn_eq_some hnd).mp hn
          simp [hq_mem, hprev, hinv']
    · simp only [trailFun, hx, hbx, ↓reduceIte]
      simp [hinv', hx]

theorem trailFun_sideRespect {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x) {P : List (QCore Φ)}
    (hB : ∀ b ∈ P, qSide Φ b = false) :
    SideRespect Φ (trailFun base P) := by
  intro x hne
  by_cases hx : x ∈ P
  · simp only [trailFun, hx, ↓reduceIte] at hne ⊢
    cases hp : prevIn x P with
    | none => simp [hp] at hne
    | some p =>
        have hp_mem : p ∈ P := prevIn_mem_left hp
        rw [hB x hx]; intro hEq; exact hsr p (hEq.trans (hB p hp_mem).symm)
  · by_cases hbx : base x ∈ P
    · simp only [trailFun, hx, hbx, ↓reduceIte] at hne ⊢
      cases hn : nextIn (base x) P with
      | none => simp [hn] at hne
      | some q =>
          have hq_mem : q ∈ P := nextIn_mem_right hn
          rw [hB q hq_mem]; intro hEq; exact hsr x ((hB _ hbx).trans hEq)
    · simp only [trailFun, hx, hbx, ↓reduceIte]
      exact hsr x

theorem trailFun_fixed_iff {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hinv : Function.Involutive base) (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x)
    {P : List (QCore Φ)} (hnd : P.Nodup) (hB : ∀ b ∈ P, qSide Φ b = false) (x : QCore Φ) :
    trailFun base P x = x ↔ P.head? = some x ∨ ∃ t, P.getLast? = some t ∧ x = base t := by
  have hinv' : ∀ y, base (base y) = y := hinv
  by_cases hx : x ∈ P
  · simp only [trailFun, hx, ↓reduceIte]
    cases hp : prevIn x P with
    | none =>
        have hhd := (head?_eq_some_iff_mem_prevIn_none hnd).mpr ⟨hx, hp⟩
        simp [hhd]
    | some p =>
        have hp_mem : p ∈ P := prevIn_mem_left hp
        have hne : base p ≠ x := fun h => mem_P_not_base_mem hsr hB hp_mem (h ▸ hx)
        have hne_hd : P.head? ≠ some x := fun h => by
          have := ((head?_eq_some_iff_mem_prevIn_none hnd).mp h).2; rw [hp] at this; cases this
        have hne_last : ¬ ∃ t, P.getLast? = some t ∧ x = base t := by
          rintro ⟨t, ht, rfl⟩
          exact mem_P_not_base_mem hsr hB (List.mem_of_getLast? ht) hx
        simp [hne, hne_hd, hne_last]
  · by_cases hbx : base x ∈ P
    · simp only [trailFun, hx, hbx, ↓reduceIte]
      have hne_hd : P.head? ≠ some x := fun h => hx (List.mem_of_head? h)
      cases hn : nextIn (base x) P with
      | none =>
          have hgl := (getLast?_eq_some_iff_mem_nextIn_none hnd).mpr ⟨hbx, hn⟩
          simp only [true_iff]; right; exact ⟨base x, hgl, (hinv' x).symm⟩
      | some q =>
          have hq_mem : q ∈ P := nextIn_mem_right hn
          have hne : q ≠ x := fun h => hx (h ▸ hq_mem)
          have hne_last : ¬ ∃ t, P.getLast? = some t ∧ x = base t := by
            rintro ⟨t, ht, rfl⟩
            rw [hinv'] at hn
            have := ((getLast?_eq_some_iff_mem_nextIn_none hnd).mp ht).2
            rw [hn] at this; cases this
          simp [hne, hne_hd, hne_last]
    · simp only [trailFun, hx, hbx, ↓reduceIte]
      have hne : base x ≠ x := fun h => hsr x (congrArg (qSide Φ) h)
      have hne_hd : P.head? ≠ some x := fun h => hx (List.mem_of_head? h)
      have hne_last : ¬ ∃ t, P.getLast? = some t ∧ x = base t := by
        rintro ⟨t, ht, rfl⟩
        rw [hinv'] at hbx; exact hbx (List.mem_of_getLast? ht)
      simp [hne, hne_hd, hne_last]

theorem coreMoveFun_trail_shrink {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hinv : Function.Involutive base) (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x)
    {b₀ b₁ : QCore Φ} {rest : List (QCore Φ)}
    (hnd : (b₀ :: b₁ :: rest).Nodup) (hB : ∀ b ∈ b₀ :: b₁ :: rest, qSide Φ b = false) :
    coreMoveFun (trailFun base (b₀ :: b₁ :: rest)) b₀ (base b₀) = trailFun base (b₁ :: rest) := by
  have hinv' : ∀ y, base (base y) = y := hinv
  have hb0_mem : b₀ ∈ b₀ :: b₁ :: rest := by simp
  have hbb0_not : base b₀ ∉ b₀ :: b₁ :: rest := mem_P_not_base_mem hsr hB hb0_mem
  have hb0_not_tl : b₀ ∉ b₁ :: rest := (List.nodup_cons.mp hnd).1
  have hnd_tl : (b₁ :: rest).Nodup := (List.nodup_cons.mp hnd).2
  have hb0_ne_b1 : b₀ ≠ b₁ := fun h => hb0_not_tl (by simp [h])
  have hbb0_not_tl : base b₀ ∉ b₁ :: rest := fun h => hbb0_not (List.mem_cons_of_mem _ h)
  have hf_b0 : trailFun base (b₀ :: b₁ :: rest) b₀ = b₀ :=
    (trailFun_fixed_iff hinv hsr hnd hB b₀).mpr (Or.inl rfl)
  have hf_bb0 : trailFun base (b₀ :: b₁ :: rest) (base b₀) = b₁ := by
    simp [trailFun, hbb0_not, hinv', nextIn]
  funext x
  simp only [coreMoveFun, hf_b0, hf_bb0]
  by_cases hx0 : x = b₀
  · subst x; simp [trailFun, hb0_not_tl, hbb0_not_tl]
  by_cases hxb0 : x = base b₀
  · subst x
    have hne : base b₀ ≠ b₀ := fun h => hsr b₀ (congrArg (qSide Φ) h)
    simp [hne, trailFun, hb0_not_tl, hbb0_not_tl, hinv']
  by_cases hx1 : x = b₁
  · subst x
    have hne1 : b₁ ≠ base b₀ := fun h => hbb0_not (by simp [← h])
    have hp1 : prevIn b₁ (b₁ :: rest) = none :=
      ((head?_eq_some_iff_mem_prevIn_none hnd_tl).mp rfl).2
    simp [hb0_ne_b1.symm, hne1, trailFun, hp1]
  · simp only [hx0, hxb0, hx1, or_self, ↓reduceIte]
    have hbx_ne_b0 : base x ≠ b₀ := fun h => hxb0 (by rw [← h, hinv'])
    have hmem_iff : x ∈ b₀ :: b₁ :: rest ↔ x ∈ b₁ :: rest := by simp [hx0]
    have hbx_iff : base x ∈ b₀ :: b₁ :: rest ↔ base x ∈ b₁ :: rest := by simp [hbx_ne_b0]
    by_cases hxm : x ∈ b₁ :: rest
    · have hp_eq : prevIn x (b₀ :: b₁ :: rest) = prevIn x (b₁ :: rest) := by
        simp [prevIn, Ne.symm hx1]
      simp [trailFun, hmem_iff, hxm, hp_eq]
    · by_cases hbxm : base x ∈ b₁ :: rest
      · have hn_eq : nextIn (base x) (b₀ :: b₁ :: rest) = nextIn (base x) (b₁ :: rest) := by
          simp [nextIn, Ne.symm hbx_ne_b0]
        simp [trailFun, hmem_iff, hxm, hbx_iff, hbxm, hn_eq]
      · simp [trailFun, hmem_iff, hxm, hbx_iff, hbxm]

theorem coreMoveFun_trail_extend {Φ : QBF} {base : QCore Φ → QCore Φ}
    (hinv : Function.Involutive base) (hsr : ∀ x, qSide Φ (base x) ≠ qSide Φ x)
    {P : List (QCore Φ)} {t vB : QCore Φ}
    (hnd : P.Nodup) (hB : ∀ b ∈ P, qSide Φ b = false)
    (hlast : P.getLast? = some t)
    (hvB_side : qSide Φ vB = false) (hvB_not : vB ∉ P) :
    coreMoveFun (trailFun base P) (base t) vB = trailFun base (P ++ [vB]) := by
  have hinv' : ∀ y, base (base y) = y := hinv
  have ht_mem : t ∈ P := List.mem_of_getLast? hlast
  have hbt_not : base t ∉ P := mem_P_not_base_mem hsr hB ht_mem
  have hne_v_t : vB ≠ t := fun h => hvB_not (h ▸ ht_mem)
  have hne_v_bt : vB ≠ base t := fun h =>
    hsr t ((hB t ht_mem).trans (hvB_side.symm.trans (congrArg (qSide Φ) h))).symm
  have hbv_not : base vB ∉ P := fun h => hsr vB ((hB _ h).trans hvB_side.symm)
  have hbv_ne_v : base vB ≠ vB := fun h => hsr vB (congrArg (qSide Φ) h)
  have hbv_ne_bt : base vB ≠ base t := fun h =>
    hne_v_t (by have := congrArg base h; simpa [hinv'] using this)
  have hnd' : (P ++ [vB]).Nodup :=
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton vB, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun heq => hvB_not (heq ▸ ha)⟩
  have hP_ne : P ≠ [] := fun h => by subst h; simp at hlast
  have hP_eq : P = P.dropLast ++ [t] := by
    have hgl' : P.getLast hP_ne = t := by
      rw [List.getLast?_eq_some_getLast hP_ne] at hlast; exact Option.some.inj hlast
    rw [← hgl', List.dropLast_append_getLast hP_ne]
  have hsplit : P ++ [vB] = P.dropLast ++ t :: [vB] := by
    conv => lhs; rw [hP_eq, List.append_assoc]
    rfl
  have hf_bt : trailFun base P (base t) = base t :=
    (trailFun_fixed_iff hinv hsr hnd hB (base t)).mpr (Or.inr ⟨t, hlast, rfl⟩)
  have hf_v : trailFun base P vB = base vB := by simp [trailFun, hvB_not, hbv_not]
  funext x
  simp only [coreMoveFun, hf_bt, hf_v]
  by_cases hx1 : x = base t
  · subst x
    have hnext : nextIn t (P ++ [vB]) = some vB := by
      rw [hsplit]; rw [nextIn_append_cons (hsplit ▸ hnd')]; rfl
    simp [trailFun, hbt_not, hne_v_bt.symm, hinv', ht_mem, hnext]
  by_cases hx2 : x = vB
  · subst x
    have hprev : prevIn vB (P ++ [vB]) = some t := by
      have hnext : nextIn t (P ++ [vB]) = some vB := by
        rw [hsplit]; rw [nextIn_append_cons (hsplit ▸ hnd')]; rfl
      exact (nextIn_eq_some_iff_prevIn_eq_some hnd').mp hnext
    simp [hne_v_bt, trailFun, hprev]
  by_cases hx3 : x = base vB
  · subst x
    have hnext : nextIn vB (P ++ [vB]) = none := by
      have hgl : (P ++ [vB]).getLast? = some vB := by simp
      exact ((getLast?_eq_some_iff_mem_nextIn_none hnd').mp hgl).2
    simp [hbv_ne_bt, hbv_ne_v, trailFun, hbv_not, hinv', hnext]
  · simp only [hx1, hx2, hx3, or_self, ↓reduceIte]
    have hbx_ne_v : base x ≠ vB := fun h => hx3 (by rw [← h, hinv'])
    have hbx_ne_t : base x ≠ t := fun h => hx1 (by rw [← h, hinv'])
    by_cases hxm : x ∈ P
    · have hp_eq : prevIn x (P ++ [vB]) = prevIn x P :=
        prevIn_append_of_mem_left hnd' hxm
      simp [trailFun, hxm, hp_eq]
    · by_cases hbxm : base x ∈ P
      · have hn_eq : nextIn (base x) (P ++ [vB]) = nextIn (base x) P :=
          (nextIn_append_of_mem_left_ne_last hnd' hbxm (by rw [hlast]; simp [Ne.symm hbx_ne_t])).1
        simp [trailFun, hxm, hx2, hbxm, hn_eq]
      · simp [trailFun, hxm, hx2, hbxm, hbx_ne_v]

private theorem trailFun_bsw_prefix {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ)
    (pre : List (LockId Φ)) :
    ∀ (suf : List (LockId Φ)) (hsplit : bitSlotList Φ bp (env bp) = pre ++ suf),
      trailFun (baseMatch Φ env) (.bit bp .bsw :: pre.map (fun lk => QCore.slot lk false)) =
        flipMidFun Φ env bp (env bp) (.shiftPre pre suf hsplit) .atBsw := by
  refine List.reverseRecOn pre ?_ ?_
  · intro suf hsplit
    simp only [List.map_nil]
    rw [trailFun_singleton (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)]
    have hbase : baseMatch Φ env (.bit bp .bsw) = .bit bp (bitA (env bp)) := by
      cases h : env bp <;> simp [baseMatch, bitVal, h, bitA]
    rw [hbase]
    exact (flipMidFun_eq_unpair_bsw env bp (env bp) rfl).symm.trans (by
      have hs : suf = bitSlotList Φ bp (env bp) := by simpa using hsplit.symm
      subst hs; rfl)
  · intro pre' lk ih suf hsplit
    have hsplit' : bitSlotList Φ bp (env bp) = pre' ++ lk :: suf := by
      simpa [List.append_assoc] using hsplit
    have hndL : (pre' ++ lk :: suf).Nodup := hsplit' ▸ bitSlotList_nodup Φ bp (env bp)
    have hnd_pre' : pre'.Nodup := (List.nodup_append.mp hndL).1
    have hlk_not_pre' : lk ∉ pre' := fun h =>
      (List.nodup_append.mp hndL).2.2 lk h lk (by simp) rfl
    set P' : List (QCore Φ) := .bit bp .bsw :: pre'.map (fun x => QCore.slot x false)
    have hndP' : P'.Nodup := by
      rw [List.nodup_cons]
      exact ⟨by simp, hnd_pre'.map (fun _ _ h => by cases h; rfl)⟩
    have hBP' : ∀ b ∈ P', qSide Φ b = false := by
      intro b hb; simp only [P', List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hlast_eq : ∃ t, P'.getLast? = some t ∧
        baseMatch Φ env t = flipMidUA bp (env bp) (.shiftPre pre' (lk :: suf) hsplit') := by
      cases hgl : pre'.getLast? with
      | none =>
          have hnil := List.getLast?_eq_none_iff.mp hgl
          subst hnil
          refine ⟨.bit bp .bsw, by simp [P'], ?_⟩
          simp only [flipMidUA, List.getLast?_nil]
          cases h : env bp <;> simp [baseMatch, bitVal, h, bitA]
      | some lk0 =>
          have hmem0 : lk0 ∈ bitSlotList Φ bp (env bp) := by
            rw [hsplit']; exact List.mem_append_left _ (List.mem_of_getLast? hgl)
          have ⟨ha0, hvar0, hpol0⟩ := (mem_bitSlotList_iff Φ bp (env bp) lk0).mp hmem0
          refine ⟨.slot lk0 false, ?_, ?_⟩
          · cases hpre' : pre' with
            | nil => simp [hpre'] at hgl
            | cons a as =>
                simp only [P', hpre', List.map_cons, List.getLast?_cons_cons]
                change ((a :: as).map (fun x => QCore.slot x false)).getLast? = _
                rw [List.getLast?_map, ← hpre', hgl]; rfl
          · simp only [flipMidUA, hgl, baseMatch, slotVal, ha0, hpol0, ← hvar0]
            simp
    rcases hlast_eq with ⟨t, hlast, hbt⟩
    have hnot : QCore.slot lk false ∉ P' := by simp [P', hlk_not_pre']
    have hext := coreMoveFun_trail_extend (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
      hndP' hBP' hlast rfl hnot
    have hP'_app : P' ++ [.slot lk false] =
        .bit bp .bsw :: (pre' ++ [lk]).map (fun x => QCore.slot x false) := by
      simp [P']
    rw [← hP'_app, ← hext, ih (lk :: suf) hsplit', hbt]
    exact coreMoveFun_flipMid_shift_cons env bp (env bp) pre' lk suf hsplit' .atBsw

private theorem trailFun_bsw_atE {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) :
    trailFun (baseMatch Φ env)
      (.bit bp .bsw :: (bitSlotList Φ bp (env bp)).map (fun lk => QCore.slot lk false) ++
        [.bit bp (bitB (env bp))]) =
      flipMidFun Φ env bp (env bp) .atE .atBsw := by
  set L := bitSlotList Φ bp (env bp)
  set P' : List (QCore Φ) := .bit bp .bsw :: L.map (fun lk => QCore.slot lk false)
  have hsplit : bitSlotList Φ bp (env bp) = L ++ [] := by simp [L]
  have hndP' : P'.Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, (bitSlotList_nodup Φ bp (env bp)).map (fun _ _ h => by cases h; rfl)⟩
  have hBP' : ∀ b ∈ P', qSide Φ b = false := by
    intro b hb; simp only [P', List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨_, _, rfl⟩ <;> rfl
  have hlast_eq : ∃ t, P'.getLast? = some t ∧
      baseMatch Φ env t = flipMidUA bp (env bp) (.shiftPre L [] hsplit) := by
    cases hgl : L.getLast? with
    | none =>
        have hnil := List.getLast?_eq_none_iff.mp hgl
        refine ⟨.bit bp .bsw, by simp [P', hnil], ?_⟩
        simp only [flipMidUA, hgl]
        cases h : env bp <;> simp [baseMatch, bitVal, h, bitA]
    | some lk0 =>
        have hmem0 : lk0 ∈ bitSlotList Φ bp (env bp) := List.mem_of_getLast? hgl
        have ⟨ha0, hvar0, hpol0⟩ := (mem_bitSlotList_iff Φ bp (env bp) lk0).mp hmem0
        refine ⟨.slot lk0 false, ?_, ?_⟩
        · cases hL : L with
          | nil => simp [hL] at hgl
          | cons a as =>
              simp only [P', hL, List.map_cons, List.getLast?_cons_cons]
              change ((a :: as).map (fun lk => QCore.slot lk false)).getLast? = _
              rw [List.getLast?_map, ← hL, hgl]; rfl
        · simp only [flipMidUA, hgl, baseMatch, slotVal, ha0, hpol0, ← hvar0]
          simp
  rcases hlast_eq with ⟨t, hlast, hbt⟩
  have hsideB : qSide Φ (.bit bp (bitB (env bp))) = false := by cases env bp <;> rfl
  have hnotB : QCore.bit bp (bitB (env bp)) ∉ P' := by
    cases env bp <;> simp [P', bitB]
  have hext := coreMoveFun_trail_extend (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
    hndP' hBP' hlast hsideB hnotB
  have hP'_app : P' ++ [.bit bp (bitB (env bp))] =
      .bit bp .bsw :: L.map (fun lk => QCore.slot lk false) ++ [.bit bp (bitB (env bp))] := by
    simp [P']
  rw [← hP'_app, ← hext, trailFun_bsw_prefix env bp L [] hsplit, hbt]
  exact coreMoveFun_flipMid_shift_nil env bp (env bp) L hsplit .atBsw

/-- Any valid trail starting with `.bit bp .bsw` (where all locks on `bp`'s active chain are `false`)
is equal to `flipMidFun Φ env bp (env bp) stA .atBsw` for some `stA`. -/
theorem trailFun_bsw_eq_flipMid {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ)
    (tail : List (QCore Φ))
    (hnd : (QCore.bit bp .bsw :: tail).Nodup)
    (hLockZero : ∀ lk ∈ bitSlotList Φ bp (env bp), env (lockBit lk) = false)
    (hBaseL : ∀ b ∈ QCore.bit bp .bsw :: tail, baseMatch Φ env b ∈ qL Φ b)
    (hAdj : ∀ b ∈ QCore.bit bp .bsw :: tail, ∀ p, prevIn b (.bit bp .bsw :: tail) = some p →
      b ∈ qL Φ (baseMatch Φ env p) ∧
      (∀ lk, p = .slot lk false → b = .bit (lockBit lk) .bsw → env (lockBit lk) = true)) :
    ∃ stA : FlipAStage Φ bp (env bp),
      trailFun (baseMatch Φ env) (.bit bp .bsw :: tail) =
        flipMidFun Φ env bp (env bp) stA .atBsw := by
  have htail_shape :
      (∃ pre suf, bitSlotList Φ bp (env bp) = pre ++ suf ∧
        tail = pre.map (fun lk => QCore.slot lk false)) ∨
      tail = (bitSlotList Φ bp (env bp)).map (fun lk => QCore.slot lk false) ++
        [.bit bp (bitB (env bp))] := by
    have hstep : ∀ (xs : List (QCore Φ)) (prev : QCore Φ) (pre suf : List (LockId Φ)),
        bitSlotList Φ bp (env bp) = pre ++ suf →
        (pre = [] ∧ prev = .bit bp .bsw ∨ ∃ lk, pre.getLast? = some lk ∧ prev = .slot lk false) →
        (prev :: xs).Nodup →
        (∀ b ∈ prev :: xs, baseMatch Φ env b ∈ qL Φ b) →
        (∀ b ∈ prev :: xs, ∀ p, prevIn b (prev :: xs) = some p →
          b ∈ qL Φ (baseMatch Φ env p) ∧
          (∀ lk, p = .slot lk false → b = .bit (lockBit lk) .bsw → env (lockBit lk) = true)) →
        (∃ pre' suf', suf = pre' ++ suf' ∧ xs = pre'.map (fun lk => QCore.slot lk false)) ∨
        xs = suf.map (fun lk => QCore.slot lk false) ++ [.bit bp (bitB (env bp))] := by
      intro xs
      induction xs with
      | nil =>
          intro prev pre suf _ _ _ _ _
          left; exact ⟨[], suf, rfl, rfl⟩
      | cons y ys ih =>
          intro prev pre suf hsplit hprev hnd_px hBL hA
          have hyA := hA y (by simp) prev (by simp [prevIn])
          have hy_eq : y = match suf with
              | [] => .bit bp (bitB (env bp))
              | lk :: _ => .slot lk false := by
            rcases hprev with ⟨rfl, rfl⟩ | ⟨lk, hgl, rfl⟩
            · have hbase : baseMatch Φ env (.bit bp .bsw) = .bit bp (bitA (env bp)) := by
                cases h : env bp <;> simp [baseMatch, bitVal, h, bitA]
              have hyL : y ∈ qL Φ (.bit bp (bitA (env bp))) := hbase ▸ hyA.1
              have hy_ch : y = chainHead Φ bp (env bp) := by
                cases h : env bp <;> simp [h, bitA, qL] at hyL ⊢ <;> exact hyL
              rw [hy_ch, chainHead_eq_bitSlotList]
              have hsuf_eq : bitSlotList Φ bp (env bp) = suf := by simpa using hsplit
              conv => lhs; rw [hsuf_eq]
              cases suf <;> simp [bitB]
            · have hmem : lk ∈ bitSlotList Φ bp (env bp) := by
                rw [hsplit]; exact List.mem_append_left _ (List.mem_of_getLast? hgl)
              have ⟨ha, hvar, hpol⟩ := (mem_bitSlotList_iff Φ bp (env bp) lk).mp hmem
              have hbase : baseMatch Φ env (.slot lk false) = .slot lk true := by
                simp [baseMatch, slotVal, ha, hpol, ← hvar]
              have hyL : y ∈ qL Φ (.slot lk true) := hbase ▸ hyA.1
              simp only [qL, ha, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hyL
              rcases hyL with rfl | rfl
              · cases suf with
                | nil =>
                    have hlast : (bitSlotList Φ bp (env bp)).getLast? = some lk := by
                      simpa [hsplit] using hgl
                    simpa [bitB] using slotNext_of_last hlast
                | cons lk2 suf' =>
                    have hpre_ne : pre ≠ [] := fun h => by subst h; simp at hgl
                    have hgl' : pre.getLast hpre_ne = lk := by
                      rw [List.getLast?_eq_some_getLast hpre_ne] at hgl; exact Option.some.inj hgl
                    have hpre_eq : pre = pre.dropLast ++ [lk] := by
                      rw [← hgl', List.dropLast_append_getLast hpre_ne]
                    have hsplit' : bitSlotList Φ bp (env bp) = pre.dropLast ++ lk :: lk2 :: suf' := by
                      rw [hsplit]; conv => rhs; rw [← List.singleton_append, ← List.append_assoc, ← hpre_eq]
                    have ⟨hsl, _, _⟩ := slotList_eq_bitSlotList_of_mem hmem
                    have hsn : slotNext Φ lk = .slot lk2 false := by
                      unfold slotNext; rw [hsl, hsplit']
                      rw [nextIn_append_cons (hsplit' ▸ bitSlotList_nodup Φ bp (env bp))]; rfl
                    exact hsn
              · exfalso
                have htrue := hyA.2 lk rfl rfl
                rw [hLockZero lk hmem] at htrue; cases htrue
          cases suf with
          | nil =>
              simp only at hy_eq; subst hy_eq
              cases ys with
              | nil => right; simp
              | cons z zs =>
                  exfalso
                  have hz_ne : z ≠ QCore.bit bp (bitB (env bp)) := by
                    have hnd_y := (List.nodup_cons.mp hnd_px).2
                    exact fun h => (List.nodup_cons.mp hnd_y).1 (by simp [h])
                  have hzA := hA z (by simp) (.bit bp (bitB (env bp))) (by
                    simp [prevIn, Ne.symm hz_ne])
                  have hbaseB : baseMatch Φ env (.bit bp (bitB (env bp))) = .bit bp (bitE (env bp)) := by
                    cases h : env bp <;> simp [baseMatch, bitVal, h, bitB, bitE]
                  have hzL : z ∈ qL Φ (.bit bp (bitE (env bp))) := hbaseB ▸ hzA.1
                  have hz_eq : z = .bit bp (bitBm (!(env bp))) := by
                    cases h : env bp <;> simp [h, bitE, bitBm, qL] at hzL ⊢ <;> exact hzL
                  subst hz_eq
                  have hbad := hBL (.bit bp (bitBm (!(env bp)))) (by simp)
                  cases h : env bp <;> simp [h, bitBm, baseMatch, bitVal, qL] at hbad
          | cons lk suf' =>
              simp only at hy_eq; subst hy_eq
              have hA' : ∀ b ∈ QCore.slot lk false :: ys, ∀ p,
                  prevIn b (QCore.slot lk false :: ys) = some p →
                  b ∈ qL Φ (baseMatch Φ env p) ∧
                  (∀ lk', p = .slot lk' false → b = .bit (lockBit lk') .bsw → env (lockBit lk') = true) := by
                intro b hb p hp
                refine hA b (List.mem_cons_of_mem _ hb) p ?_
                have hb_ne : b ≠ QCore.slot lk false := fun h => by
                  subst h
                  have hnd_y : (QCore.slot lk false :: ys).Nodup := (List.nodup_cons.mp hnd_px).2
                  have hnone := ((head?_eq_some_iff_mem_prevIn_none hnd_y).mp rfl).2
                  rw [hnone] at hp; cases hp
                simpa [prevIn, Ne.symm hb_ne] using hp
              have ih_res := ih (.slot lk false) (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)
                (Or.inr ⟨lk, by simp, rfl⟩) (List.nodup_cons.mp hnd_px).2
                (fun b hb => hBL b (List.mem_cons_of_mem _ hb)) hA'
              rcases ih_res with ⟨pre', suf'', hsuf', hys⟩ | hys
              · left; exact ⟨lk :: pre', suf'', by simp [hsuf'], by simp [hys]⟩
              · right; simp [hys]
    rcases hstep tail (.bit bp .bsw) [] (bitSlotList Φ bp (env bp)) rfl (Or.inl ⟨rfl, rfl⟩)
        hnd hBaseL hAdj with ⟨pre, suf, hsplit, rfl⟩ | rfl
    · left; exact ⟨pre, suf, hsplit, rfl⟩
    · right; rfl
  rcases htail_shape with ⟨pre, suf, hsplit, rfl⟩ | rfl
  · exact ⟨.shiftPre pre suf hsplit, trailFun_bsw_prefix env bp pre suf hsplit⟩
  · exact ⟨.atE, trailFun_bsw_atE env bp⟩

-- Section 2: Semantic Predicates & Local Transition Lemmas

private theorem idxOfDec_lt_of_nextIn {α : Type*} [DecidableEq α] :
    ∀ {L : List α} {a b : α}, L.Nodup → nextIn a L = some b → idxOfDec a L < idxOfDec b L
  | [], _, _, _, h => by simp [nextIn] at h
  | [_], _, _, _, h => by simp [nextIn] at h
  | x :: y :: rest, a, b, hnd, h => by
      simp only [nextIn] at h
      have hx_not : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      have hnd_tl : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      split_ifs at h with hxa
      · subst hxa; cases h
        have hxy : x ≠ y := fun heq => hx_not (by simp [heq])
        simp [idxOfDec, hxy]
      · have hb_mem : b ∈ y :: rest := nextIn_mem_right h
        have hxb : x ≠ b := fun heq => hx_not (heq ▸ hb_mem)
        simp only [idxOfDec, hxa, hxb, ↓reduceIte]
        exact Nat.succ_lt_succ (idxOfDec_lt_of_nextIn hnd_tl h)

private theorem lockBit_inj {Φ : QBF} {lk₁ lk₂ : LockId Φ} (h : lockBit lk₁ = lockBit lk₂) :
    lk₁ = lk₂ := by
  cases lk₁ <;> cases lk₂ <;> simp [lockBit] at h <;> exact congrArg _ h

/-- Projection of a full bit environment to variable assignments. -/
def varEnv {Φ : QBF} (env : BitId Φ → Bool) : Fin Φ.qprefix.length → Bool :=
  fun j => env (.var j)

/-- All auxiliary bits (`lkE`, `lkC`, `bar`) are `false`. -/
def AllAuxFalse (Φ : QBF) (env : BitId Φ → Bool) : Prop :=
  (∀ i, env (.lkE i) = false) ∧ (∀ q, env (.lkC q) = false) ∧ env .bar = false

/-- Every auxiliary bit other than `b₀` is `false`, and `env b₀ = true`. -/
def AuxOnly (Φ : QBF) (env : BitId Φ → Bool) (b₀ : BitId Φ) : Prop :=
  (∀ i, BitId.lkE i ≠ b₀ → env (.lkE i) = false) ∧
  (∀ q, BitId.lkC q ≠ b₀ → env (.lkC q) = false) ∧
  (BitId.bar ≠ b₀ → env .bar = false) ∧
  env b₀ = true

/-- Global universal-quantifier witness invariant: whenever a `∀`-variable `i` is `true`,
its `false`-branch suffix already evaluates to `true`. -/
def GoodEnv (Φ : QBF) (env : BitId Φ → Bool) : Prop :=
  ∀ i : Fin Φ.qprefix.length, Φ.qprefix[i] = .all → env (.var i) = true →
    evalSuffix Φ (i.val + 1) (Function.update (varEnv env) i false) = true

/-- All variable bits at index `≥ k` are `false`. -/
def SuffixFalse (Φ : QBF) (env : BitId Φ → Bool) (k : ℕ) : Prop :=
  ∀ j : Fin Φ.qprefix.length, k ≤ j.val → env (.var j) = false

/-- All clauses at index `< c` evaluate to `true` under `varEnv env`. -/
def ClausesBefore (Φ : QBF) (env : BitId Φ → Bool) (c : ℕ) : Prop :=
  ∀ j : Fin Φ.clauses.length, j.val < c → evalClause (varEnv env) Φ.clauses[j] = true

/-- Semantic precondition allowing bit `bp` to flip `env bp → !(env bp)`. -/
def CanFlip (Φ : QBF) (env : BitId Φ → Bool) : BitId Φ → Prop
  | .var i =>
      AllAuxFalse Φ env ∧ SuffixFalse Φ env (i.val + 1) ∧
      (env (.var i) = true → evalSuffix Φ (i.val + 1) (varEnv env) = true) ∧
      (env (.var i) = false → Φ.qprefix[i] = .all → evalSuffix Φ (i.val + 1) (varEnv env) = true)
  | .lkE i =>
      Φ.qprefix[i] = .ex ∧ SuffixFalse Φ env (i.val + 1) ∧
      evalSuffix Φ (i.val + 1) (varEnv env) = true ∧
      (env (.lkE i) = false → AllAuxFalse Φ env) ∧
      (env (.lkE i) = true → AuxOnly Φ env (.lkE i) ∧ env (.var i) = false)
  | .lkC q =>
      ClausesBefore Φ env q.1.val ∧
      (env (.lkC q) = false → AllAuxFalse Φ env) ∧
      (env (.lkC q) = true → AuxOnly Φ env (.lkC q) ∧
        env (.var (lockVar Φ (.inr q))) = lockPol Φ (.inr q))
  | .bar =>
      ClausesBefore Φ env Φ.clauses.length ∧
      (env .bar = false → AllAuxFalse Φ env) ∧
      (env .bar = true → AuxOnly Φ env .bar)

/-- Semantic invariant after bit `bp` exits a `0 → 1` flip (`env bp = true`). -/
def Post0Sem (Φ : QBF) (env : BitId Φ → Bool) : BitId Φ → Prop
  | .var i => AllAuxFalse Φ env ∧ SuffixFalse Φ env (i.val + 1)
  | .lkE i => AuxOnly Φ env (.lkE i) ∧ Φ.qprefix[i] = .ex ∧
      SuffixFalse Φ env (i.val + 1) ∧ evalSuffix Φ (i.val + 1) (varEnv env) = true
  | .lkC q => AuxOnly Φ env (.lkC q) ∧ ClausesBefore Φ env q.1.val
  | .bar   => AuxOnly Φ env .bar ∧ ClausesBefore Φ env Φ.clauses.length

/-- Semantic invariant after bit `bp` exits a `1 → 0` flip (`env bp = false`). -/
def Post1Sem (Φ : QBF) (env : BitId Φ → Bool) : BitId Φ → Prop
  | .var i => SuffixFalse Φ env i.val ∧ evalSuffix Φ i.val (varEnv env) = true
  | .lkE i => Φ.qprefix[i] = .ex ∧ SuffixFalse Φ env i.val ∧ evalSuffix Φ i.val (varEnv env) = true
  | .lkC q => ClausesBefore Φ env (q.1.val + 1)
  | .bar   => evalSuffix Φ Φ.qprefix.length (varEnv env) = true

/-- Semantic invariant carried by every B-side vertex `b` in a valid trail `P`. -/
def NodeSem (Φ : QBF) (env : BitId Φ → Bool) : QCore Φ → Prop
  | .wire (.ent k) false => AllAuxFalse Φ env ∧ SuffixFalse Φ env k.val
  | .wire (.pas k) false => AllAuxFalse Φ env ∧ SuffixFalse Φ env k.val ∧
      evalSuffix Φ k.val (varEnv env) = true
  | .wire (.cl c) false  => AllAuxFalse Φ env ∧ ClausesBefore Φ env c.val
  | .wire (.sp q) false  => AllAuxFalse Φ env ∧ ClausesBefore Φ env q.1.val
  | .wire (.mg q) false  => AllAuxFalse Φ env ∧ ClausesBefore Φ env (q.1.val + 1)
  | .bit bp .goB         => CanFlip Φ env bp
  | .bit bp .bsw         => CanFlip Φ env bp
  | .bit bp .bo0         => env bp = true ∧ Post0Sem Φ env bp
  | .bit bp .retB        => env bp = true ∧ Post0Sem Φ env bp
  | .bit bp .bo1         => env bp = false ∧ AllAuxFalse Φ env ∧ Post1Sem Φ env bp
  | .bit bp .b0          => env bp = false
  | .bit bp .b1          => env bp = true
  | .slot lk false       =>
      lockActive Φ lk = true ∧
      env (.var (lockVar Φ lk)) = lockPol Φ lk ∧
      (env (lockBit lk) = true → CanFlip Φ env (lockBit lk)) ∧
      (∀ lk0, env (lockBit lk0) = true → lk0 ∈ slotList Φ (lockVar Φ lk) (lockPol Φ lk) →
        idxOfDec lk0 (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) ≤
          idxOfDec lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)))
  | _ => False

theorem canFlip_active {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ}
    (h : CanFlip Φ env bp) : (bitAo1Out Φ bp).length = 1 := by
  cases bp with
  | var i => simp [bitAo1Out]
  | lkE i => simp [bitAo1Out, h.1]
  | lkC q => simp [bitAo1Out]
  | bar   => simp [bitAo1Out]

theorem canFlip_lockZero {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ}
    (h : CanFlip Φ env bp) :
    ∀ lk ∈ bitSlotList Φ bp (env bp), env (lockBit lk) = false := by
  cases bp with
  | var i =>
      intro lk _
      rcases h.1 with ⟨hE, hC, _⟩
      cases lk with
      | inl v => exact hE v
      | inr q => exact hC q
  | lkE i | lkC q | bar => intro lk hmem; simp [bitSlotList] at hmem

private theorem varEnv_update_aux {Φ : QBF} (env : BitId Φ → Bool) {bp : BitId Φ}
    (haux : ∀ i, bp ≠ .var i) (val : Bool) :
    varEnv (Function.update env bp val) = varEnv env := by
  funext j; simp [varEnv, Function.update_of_ne (Ne.symm (haux j))]

private theorem varEnv_update_var {Φ : QBF} (env : BitId Φ → Bool) (i : Fin Φ.qprefix.length)
    (val : Bool) :
    varEnv (Function.update env (.var i) val) = Function.update (varEnv env) i val := by
  funext j
  by_cases h : j = i
  · subst h; simp [varEnv]
  · have hne : BitId.var j ≠ BitId.var i := fun heq => h (by cases heq; rfl)
    simp [varEnv, Function.update_of_ne hne, Function.update_of_ne h]

private theorem clausesBefore_all_iff_evalMatrix {Φ : QBF} (env : BitId Φ → Bool) :
    ClausesBefore Φ env Φ.clauses.length ↔ evalMatrix (varEnv env) Φ.clauses = true := by
  simp only [ClausesBefore, evalMatrix, List.all_eq_true]
  constructor
  · intro h cl hcl
    rcases List.mem_iff_getElem.mp hcl with ⟨j, hj, rfl⟩
    exact h ⟨j, hj⟩ hj
  · intro h j _
    exact h Φ.clauses[j] (List.getElem_mem j.isLt)

private theorem evalClause_of_lit {Φ : QBF} (env : BitId Φ → Bool) (q : LitId Φ)
    (hval : env (.var (lockVar Φ (.inr q))) = lockPol Φ (.inr q)) :
    evalClause (varEnv env) Φ.clauses[q.1] = true := by
  simp only [evalClause, List.any_eq_true]
  refine ⟨Φ.clauses[q.1][q.2], List.getElem_mem q.2.isLt, ?_⟩
  simp only [varEnv]
  simp only [lockVar, lockPol] at hval
  rw [hval]; simp

/-- Flipping any bit `bp` under `GoodEnv Φ env` and `CanFlip Φ env bp` preserves `GoodEnv`
and produces `NodeSem` at the exit vertex `bp.bo_old`. -/
theorem canFlip_exit_nodeSem {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ}
    (hgood : GoodEnv Φ env) (hcf : CanFlip Φ env bp) :
    GoodEnv Φ (Function.update env bp (!(env bp))) ∧
    NodeSem Φ (Function.update env bp (!(env bp))) (.bit bp (bitBo (env bp))) := by
  set old := env bp
  set env' := Function.update env bp (!old)
  cases bp with
  | var i =>
      rcases hcf with ⟨haux, hsuf, htrue, hfalse⟩
      have haux' : AllAuxFalse Φ env' := by
        rcases haux with ⟨hE, hC, hB⟩
        exact ⟨fun j => by simp [env', hE], fun q => by simp [env', hC], by simp [env', hB]⟩
      have hsuf' : SuffixFalse Φ env' (i.val + 1) := fun j hj => by
        have hne : j ≠ i := fun h => by subst h; omega
        simp [env', hne, hsuf j hj]
      have hgood' : GoodEnv Φ env' := by
        intro j hq hjtrue
        by_cases hji : j = i
        · subst hji
          have holdF : env (.var j) = false := by
            cases h : env (.var j)
            · rfl
            · simp [env', old, h] at hjtrue
          have heval := hfalse holdF hq
          have hve : Function.update (varEnv env') j false = varEnv env := by
            rw [varEnv_update_var]; funext k
            by_cases hk : k = j
            · subst hk; simp [varEnv, holdF]
            · simp [Function.update_of_ne hk]
          rw [hve]; exact heval
        · have hjlt : j.val < i.val := by
            by_contra hge
            have hgt : i.val + 1 ≤ j.val := by
              have : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            rw [hsuf' j hgt] at hjtrue; cases hjtrue
          have hjtrue0 : env (.var j) = true := by simpa [env', hji] using hjtrue
          have heval0 := hgood j hq hjtrue0
          rw [← heval0]
          refine evalSuffix_congr Φ (Φ.qprefix.length - (j.val + 1)) (j.val + 1) rfl _ _ ?_
          intro k hk
          have hki : k ≠ i := fun h => by subst h; omega
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [varEnv, env', Function.update_of_ne hkj, hki]
      refine ⟨hgood', ?_⟩
      cases hold : env (.var i) with
      | false =>
          have hfold : old = false := hold
          simp only [hfold, bitBo, Bool.false_eq_true, ↓reduceIte, NodeSem, Post0Sem]
          exact ⟨by simp [env', hfold], haux', hsuf'⟩
      | true =>
          have hfold : old = true := hold
          simp only [hfold, bitBo, ↓reduceIte, NodeSem, Post1Sem]
          have hsuf_i : SuffixFalse Φ env' i.val := by
            intro j hj
            by_cases hji : j = i
            · subst hji; simp [env', hfold]
            · exact hsuf' j (by have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega)
          have heval_t : evalSuffix Φ (i.val + 1) (Function.update (varEnv env') i true) = true := by
            have hve : Function.update (varEnv env') i true = varEnv env := by
              rw [varEnv_update_var]; funext k
              by_cases hk : k = i
              · subst hk; simp [varEnv, hold]
              · simp [Function.update_of_ne hk]
            rw [hve]; exact htrue hold
          have heval_i : evalSuffix Φ i.val (varEnv env') = true := by
            rw [evalSuffix_step Φ i.isLt]
            cases hq : Φ.qprefix[i] with
            | ex => simp [heval_t]
            | all =>
                have heval_f : evalSuffix Φ (i.val + 1) (Function.update (varEnv env') i false) = true := by
                  have hve : Function.update (varEnv env') i false = Function.update (varEnv env) i false := by
                    rw [varEnv_update_var]; funext k
                    by_cases hk : k = i
                    · subst hk; simp
                    · simp [Function.update_of_ne hk]
                  rw [hve]; exact hgood i hq hold
                simp [heval_f, heval_t]
          exact ⟨by simp [env', hfold], haux', hsuf_i, heval_i⟩
  | lkE i =>
      rcases hcf with ⟨hq, hsuf, heval, h0, h1⟩
      have hve : varEnv env' = varEnv env := varEnv_update_aux env (fun _ => by simp) (!old)
      have hgood' : GoodEnv Φ env' := by
        intro j hqj hj
        have hj0 : env (.var j) = true := by simpa [env'] using hj
        rw [hve]; exact hgood j hqj hj0
      refine ⟨hgood', ?_⟩
      cases hold : env (.lkE i) with
      | false =>
          have hfold : old = false := hold
          rcases h0 hold with ⟨hE, hC, hB⟩
          simp only [hfold, bitBo, Bool.false_eq_true, ↓reduceIte, NodeSem, Post0Sem]
          refine ⟨by simp [env', hfold], ⟨?_, ?_, ?_, by simp [env', hfold]⟩, hq,
            fun j hj => by simpa [env'] using hsuf j hj, by rw [hve]; exact heval⟩
          · intro j hne; simp [env', hne, hE j]
          · intro q _; simp [env', hC q]
          · intro _; simp [env', hB]
      | true =>
          have hfold : old = true := hold
          rcases h1 hold with ⟨⟨hE, hC, hB, _⟩, hvi⟩
          simp only [hfold, bitBo, ↓reduceIte, NodeSem, Post1Sem]
          have haux' : AllAuxFalse Φ env' := by
            refine ⟨fun j => ?_, fun q => by simp [env', hC q (by simp)], by simp [env', hB (by simp)]⟩
            by_cases hji : j = i
            · subst hji; simp [env', hfold]
            · simp [env', hji, hE j (by simp [hji])]
          have hsuf_i : SuffixFalse Φ env' i.val := by
            intro j hj
            by_cases hji : j = i
            · subst hji; simp [env', hvi]
            · have : i.val + 1 ≤ j.val := by have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega
              simpa [env'] using hsuf j this
          have heval_i : evalSuffix Φ i.val (varEnv env') = true := by
            have hq' : Φ.qprefix[i.val] = .ex := hq
            rw [hve, evalSuffix_step Φ i.isLt, hq']
            have hupd : Function.update (varEnv env) i false = varEnv env := by
              funext k; by_cases hk : k = i
              · subst hk; simp [varEnv, hvi]
              · simp [Function.update_of_ne hk]
            simp [hupd, heval]
          exact ⟨by simp [env', hfold], haux', hq, hsuf_i, heval_i⟩
  | lkC q =>
      rcases hcf with ⟨hcl, h0, h1⟩
      have hve : varEnv env' = varEnv env := varEnv_update_aux env (fun _ => by simp) (!old)
      have hgood' : GoodEnv Φ env' := by
        intro j hqj hj
        have hj0 : env (.var j) = true := by simpa [env'] using hj
        rw [hve]; exact hgood j hqj hj0
      refine ⟨hgood', ?_⟩
      cases hold : env (.lkC q) with
      | false =>
          have hfold : old = false := hold
          rcases h0 hold with ⟨hE, hC, hB⟩
          simp only [hfold, bitBo, Bool.false_eq_true, ↓reduceIte, NodeSem, Post0Sem]
          refine ⟨by simp [env', hfold], ⟨?_, ?_, ?_, by simp [env', hfold]⟩,
            fun j hj => by rw [hve]; exact hcl j hj⟩
          · intro j _; simp [env', hE j]
          · intro q' hne; simp [env', hne, hC q']
          · intro _; simp [env', hB]
      | true =>
          have hfold : old = true := hold
          rcases h1 hold with ⟨⟨hE, hC, hB, _⟩, hlit⟩
          simp only [hfold, bitBo, ↓reduceIte, NodeSem, Post1Sem]
          have haux' : AllAuxFalse Φ env' := by
            refine ⟨fun j => by simp [env', hE j (by simp)], fun q' => ?_, by simp [env', hB (by simp)]⟩
            by_cases hqq : q' = q
            · subst hqq; simp [env', hfold]
            · simp [env', hqq, hC q' (by simp [hqq])]
          have hcl' : ClausesBefore Φ env' (q.1.val + 1) := by
            intro j hj; rw [hve]
            by_cases hlt : j.val < q.1.val
            · exact hcl j hlt
            · have heq : j = q.1 := Fin.ext (by omega)
              subst heq; exact evalClause_of_lit env q hlit
          exact ⟨by simp [env', hfold], haux', hcl'⟩
  | bar =>
      rcases hcf with ⟨hcl, h0, h1⟩
      have hve : varEnv env' = varEnv env := varEnv_update_aux env (fun _ => by simp) (!old)
      have hgood' : GoodEnv Φ env' := by
        intro j hqj hj
        have hj0 : env (.var j) = true := by simpa [env'] using hj
        rw [hve]; exact hgood j hqj hj0
      refine ⟨hgood', ?_⟩
      cases hold : env .bar with
      | false =>
          have hfold : old = false := hold
          rcases h0 hold with ⟨hE, hC, _⟩
          simp only [hfold, bitBo, Bool.false_eq_true, ↓reduceIte, NodeSem, Post0Sem]
          refine ⟨by simp [env', hfold], ⟨?_, ?_, ?_, by simp [env', hfold]⟩,
            fun j hj => by rw [hve]; exact hcl j hj⟩
          · intro j _; simp [env', hE j]
          · intro q _; simp [env', hC q]
          · intro hne; exact absurd rfl hne
      | true =>
          have hfold : old = true := hold
          rcases h1 hold with ⟨hE, hC, _, _⟩
          simp only [hfold, bitBo, ↓reduceIte, NodeSem, Post1Sem]
          have haux' : AllAuxFalse Φ env' :=
            ⟨fun j => by simp [env', hE j (by simp)],
             fun q => by simp [env', hC q (by simp)], by simp [env', hfold]⟩
          have heval : evalSuffix Φ Φ.qprefix.length (varEnv env') = true := by
            rw [hve, evalSuffix_end Φ le_rfl]
            exact (clausesBefore_all_iff_evalMatrix env).mp hcl
          exact ⟨by simp [env', hfold], haux', heval⟩

/-- Single local transition lemma for `NodeSem`: any unblocked outgoing edge from `baseMatch Φ env b`
either already witnesses `Φ.eval = true` (at `pas 0 → top.goB`) or lands at a B-side vertex `vB`
with `baseMatch Φ env vB ∈ qL Φ vB`, `NodeSem Φ env vB`, and `env (lockBit lk) = true` whenever
crossing `slot lk true → (lockBit lk).bsw`. -/
theorem nodeSem_step {Φ : QBF} {env : BitId Φ → Bool} {b vB : QCore Φ}
    (hsem : NodeSem Φ env b)
    (hvL : vB ∈ qL Φ (baseMatch Φ env b))
    (hnblk : ¬ EdgeBlocked Φ (baseMatch Φ env) (baseMatch Φ env b) vB) :
    Φ.eval = true ∨
      (qSide Φ vB = false ∧ baseMatch Φ env vB ∈ qL Φ vB ∧ NodeSem Φ env vB ∧
       (∀ lk, b = .slot lk false → vB = .bit (lockBit lk) .bsw → env (lockBit lk) = true)) := by
  cases b with
  | wire w s =>
      cases s
      · simp only [baseMatch, Bool.not_false, qL] at hvL
        cases w with
        | ent k =>
            rcases hsem with ⟨haux, hsuf⟩
            simp only [wireOut] at hvL
            split_ifs at hvL with hlt hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvL
              rcases hvL with rfl | rfl
              · right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, fun j hj => hsuf j (by simp at hj; omega)⟩, by simp⟩
              · right; refine ⟨rfl, by simp [baseMatch, bitVal, qL], ?_, by simp⟩
                have hzero : env (.var ⟨k.val, hlt⟩) = false := hsuf ⟨k.val, hlt⟩ le_rfl
                refine ⟨haux, fun j hj => hsuf j (by simp at hj; omega),
                  (fun ht => by rw [hzero] at ht; cases ht),
                  (fun _ hall => by rw [hq] at hall; cases hall)⟩
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, fun j hj => hsuf j (by simp at hj; omega)⟩, by simp⟩
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, fun j hj => by simp at hj⟩, by simp⟩
        | pas k =>
            rcases hsem with ⟨haux, hsuf, heval⟩
            simp only [wireOut] at hvL
            split_ifs at hvL with hpos hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvL
              have hsuf' : SuffixFalse Φ env ((⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1) := by
                intro j hj; exact hsuf j (by simp at hj; omega)
              have heval' : evalSuffix Φ ((⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1) (varEnv env) = true := by
                have hk_eq : (⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1 = k.val := by simp; omega
                rw [hk_eq]; exact heval
              rcases hvL with rfl | rfl
              · right; refine ⟨rfl, by simp [baseMatch, bitVal, qL], ?_, by simp⟩
                refine ⟨hq, hsuf', heval', fun _ => haux, (fun ht => by rw [haux.1 _] at ht; cases ht)⟩
              · right; refine ⟨rfl, by simp [baseMatch, bitVal, qL], ?_, by simp⟩
                exact ⟨haux, hsuf', fun _ => heval', fun _ _ => heval'⟩
            · simp only [List.mem_singleton] at hvL; subst hvL
              have hsuf' : SuffixFalse Φ env ((⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1) := by
                intro j hj; exact hsuf j (by simp at hj; omega)
              have heval' : evalSuffix Φ ((⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1) (varEnv env) = true := by
                have hk_eq : (⟨k.val - 1, by omega⟩ : Fin Φ.qprefix.length).val + 1 = k.val := by simp; omega
                rw [hk_eq]; exact heval
              right; refine ⟨rfl, by simp [baseMatch, bitVal, qL],
                ⟨haux, hsuf', fun _ => heval', fun _ _ => heval'⟩, by simp⟩
            · left
              have hk0 : k.val = 0 := by omega
              rw [hk0, evalSuffix_zero] at heval; exact heval
        | cl c =>
            rcases hsem with ⟨haux, hcl⟩
            simp only [wireOut] at hvL
            split_ifs at hvL with hlt hpos
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, hcl⟩, by simp⟩
            · simp at hvL
            · simp only [List.mem_singleton] at hvL; subst hvL
              have hcm : c.val = Φ.clauses.length := by omega
              rw [hcm] at hcl
              right; refine ⟨rfl, by simp [baseMatch, bitVal, qL],
                ⟨hcl, fun _ => haux, (fun ht => by rw [haux.2.2] at ht; cases ht)⟩, by simp⟩
        | sp q =>
            rcases hsem with ⟨haux, hcl⟩
            rcases q with ⟨c, l⟩
            simp only [wireOut] at hvL
            split_ifs at hvL with hlt
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvL
              rcases hvL with rfl | rfl
              · right; refine ⟨rfl, by simp [baseMatch, bitVal, qL],
                  ⟨hcl, fun _ => haux, (fun ht => by rw [haux.2.1 _] at ht; cases ht)⟩, by simp⟩
              · right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, hcl⟩, by simp⟩
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, bitVal, qL],
                ⟨hcl, fun _ => haux, (fun ht => by rw [haux.2.1 _] at ht; cases ht)⟩, by simp⟩
        | mg q =>
            rcases hsem with ⟨haux, hcl⟩
            rcases q with ⟨c, l⟩
            simp only [wireOut] at hvL
            split_ifs at hvL with hpos
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, hcl⟩, by simp⟩
            · simp only [List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], ⟨haux, by simpa using hcl⟩, by simp⟩
      · exact False.elim (by simp [NodeSem] at hsem)
  | top t => exact False.elim (by simp [NodeSem] at hsem)
  | bit bp x =>
      cases x with
      | goB =>
          simp only [baseMatch, bitVal, qL, List.mem_singleton] at hvL; subst hvL
          right; refine ⟨rfl, ?_, hsem, by simp⟩
          cases h : env bp <;> simp [baseMatch, bitVal, h, qL]
      | bsw =>
          have hbase : baseMatch Φ env (.bit bp .bsw) = .bit bp (bitA (env bp)) := by
            cases h : env bp <;> simp [baseMatch, bitVal, h, bitA]
          rw [hbase] at hvL
          have hv_eq : vB = chainHead Φ bp (env bp) := by
            cases h : env bp <;> simp [h, bitA, qL] at hvL ⊢ <;> exact hvL
          subst hv_eq
          rw [chainHead_eq_bitSlotList]
          cases hh : (bitSlotList Φ bp (env bp)).head? with
          | none =>
              right
              cases h : env bp with
              | false =>
                  refine ⟨rfl, by simp [baseMatch, bitVal, h, qL], h, by simp⟩
              | true =>
                  refine ⟨rfl, by simp [baseMatch, bitVal, h, qL], h, by simp⟩
          | some lk =>
              have hmem : lk ∈ bitSlotList Φ bp (env bp) := List.mem_of_head? hh
              have ⟨ha, hvar, hpol⟩ := (mem_bitSlotList_iff Φ bp (env bp) lk).mp hmem
              have hzero_all : AllAuxFalse Φ env := by
                cases bp with
                | var i => exact hsem.1
                | lkE _ | lkC _ | bar => simp [bitSlotList] at hmem
              have hlk_f : ∀ lk0, env (lockBit lk0) = false := fun lk0 => by
                cases lk0 with
                | inl v => exact hzero_all.1 v
                | inr q => exact hzero_all.2.1 q
              right; refine ⟨rfl, by simp [baseMatch, slotVal, ha, hpol, ← hvar, qL], ?_, by simp⟩
              refine ⟨ha, by rw [hpol, ← hvar], (fun ht => by rw [hlk_f lk] at ht; cases ht),
                (fun lk0 ht _ => by rw [hlk_f lk0] at ht; cases ht)⟩
      | bo0 =>
          rcases hsem with ⟨htrue, hp0⟩
          have hbase : baseMatch Φ env (.bit bp .bo0) = .bit bp .ao0 := by
            simp [baseMatch, bitVal, htrue]
          rw [hbase] at hvL hnblk
          simp only [qL, List.mem_cons, List.not_mem_nil, or_false] at hvL
          rcases hvL with rfl | rfl
          · exfalso; apply hnblk; left; simp [baseMatch, bitVal, htrue, qH]
          · right; refine ⟨rfl, by simp [baseMatch, bitVal, qL], ⟨htrue, hp0⟩, by simp⟩
      | retB =>
          rcases hsem with ⟨htrue, hp0⟩
          simp only [baseMatch, bitVal, qL] at hvL hnblk
          cases bp with
          | var i =>
              simp only [bitRetOut, List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, qL], hp0, by simp⟩
          | lkE i =>
              rcases hp0 with ⟨haux, hq, hsuf, heval⟩
              simp only [bitRetOut, hq, ↓reduceIte, List.mem_singleton] at hvL; subst hvL
              have ha : lockActive Φ (.inl i) = true := by simp [lockActive, hq]
              cases hvi : env (.var i) with
              | true =>
                  exfalso; apply hnblk; left
                  simp [baseMatch, slotVal, lockVar, lockPol, ha, hvi, qH]
              | false =>
                  right; refine ⟨rfl, by simp [baseMatch, slotVal, lockVar, lockPol, ha, hvi, qL], ?_, by simp⟩
                  refine ⟨ha, by simp [lockVar, lockPol, hvi],
                    (fun _ => ⟨hq, hsuf, heval, (fun hf => by rw [htrue] at hf; cases hf), fun _ => ⟨haux, hvi⟩⟩),
                    fun lk0 hlk0 _ => ?_⟩
                  have heq : lk0 = .inl i := by
                    by_contra hne
                    have hne_b : lockBit lk0 ≠ BitId.lkE i := fun h => hne (lockBit_inj h)
                    cases lk0 with
                    | inl j => simp only [lockBit] at hlk0 hne_b; rw [haux.1 j hne_b] at hlk0; cases hlk0
                    | inr q => simp only [lockBit] at hlk0 hne_b; rw [haux.2.1 q hne_b] at hlk0; cases hlk0
                  subst heq; exact le_rfl
          | lkC q =>
              rcases hp0 with ⟨haux, hcl⟩
              simp only [bitRetOut, List.mem_singleton] at hvL; subst hvL
              have ha : lockActive Φ (.inr q) = true := rfl
              by_cases hmatch : env (.var (lockVar Φ (.inr q))) = lockPol Φ (.inr q)
              · right; refine ⟨rfl, by simp [baseMatch, slotVal, ha, hmatch, qL], ?_, by simp⟩
                refine ⟨ha, hmatch,
                  (fun _ => ⟨hcl, (fun hf => by rw [htrue] at hf; cases hf), fun _ => ⟨haux, hmatch⟩⟩),
                  fun lk0 hlk0 _ => ?_⟩
                have heq : lk0 = .inr q := by
                  by_contra hne
                  have hne_b : lockBit lk0 ≠ BitId.lkC q := fun h => hne (lockBit_inj h)
                  cases lk0 with
                  | inl j => simp only [lockBit] at hlk0 hne_b; rw [haux.1 j hne_b] at hlk0; cases hlk0
                  | inr q' => simp only [lockBit] at hlk0 hne_b; rw [haux.2.1 q' hne_b] at hlk0; cases hlk0
                subst heq; exact le_rfl
              · exfalso; apply hnblk; left
                have hne : (lockPol Φ (.inr q) != env (.var (lockVar Φ (.inr q)))) = true := by
                  cases h1 : lockPol Φ (.inr q) <;> cases h2 : env (.var (lockVar Φ (.inr q))) <;> simp_all
                simp [baseMatch, slotVal, ha, hne, qH]
          | bar =>
              rcases hp0 with ⟨haux, hcl⟩
              simp only [bitRetOut, List.mem_singleton] at hvL; subst hvL
              right; refine ⟨rfl, by simp [baseMatch, bitVal, htrue, qL],
                ⟨hcl, (fun hf => by rw [htrue] at hf; cases hf), fun _ => haux⟩, by simp⟩
      | bo1 =>
          rcases hsem with ⟨hfalse, haux, hp1⟩
          have hbase : baseMatch Φ env (.bit bp .bo1) = .bit bp .ao1 := by
            simp [baseMatch, bitVal, hfalse]
          rw [hbase] at hvL hnblk
          simp only [qL, List.mem_cons] at hvL
          rcases hvL with rfl | hvOut
          · exfalso; apply hnblk; left; simp [baseMatch, bitVal, hfalse, qH]
          · cases bp with
            | var i =>
                simp only [bitAo1Out, List.mem_singleton] at hvOut; subst hvOut
                right; exact ⟨rfl, by simp [baseMatch, qL], ⟨haux, hp1.1, hp1.2⟩, by simp⟩
            | lkE i =>
                simp only [bitAo1Out, hp1.1, ↓reduceIte, List.mem_singleton] at hvOut; subst hvOut
                right; exact ⟨rfl, by simp [baseMatch, qL], ⟨haux, hp1.2.1, hp1.2.2⟩, by simp⟩
            | lkC q =>
                simp only [bitAo1Out, List.mem_singleton] at hvOut; subst hvOut
                right; exact ⟨rfl, by simp [baseMatch, qL], ⟨haux, hp1⟩, by simp⟩
            | bar =>
                simp only [bitAo1Out, List.mem_singleton] at hvOut; subst hvOut
                right; exact ⟨rfl, by simp [baseMatch, qL],
                  ⟨haux, fun j hj => by simp at hj; omega, hp1⟩, by simp⟩
      | b0 =>
          have h0 : env bp = false := hsem
          have hbase : baseMatch Φ env (.bit bp .b0) = .bit bp .e0 := by
            simp [baseMatch, bitVal, h0]
          rw [hbase] at hvL hnblk
          simp only [qL, List.mem_singleton] at hvL; subst hvL
          exfalso; apply hnblk; left; simp [baseMatch, bitVal, h0, qH]
      | b1 =>
          have h1 : env bp = true := hsem
          have hbase : baseMatch Φ env (.bit bp .b1) = .bit bp .e1 := by
            simp [baseMatch, bitVal, h1]
          rw [hbase] at hvL hnblk
          simp only [qL, List.mem_singleton] at hvL; subst hvL
          exfalso; apply hnblk; left; simp [baseMatch, bitVal, h1, qH]
      | _ => exact False.elim (by simp [NodeSem] at hsem)
  | slot lk s =>
      cases s
      · rcases hsem with ⟨ha, hmatch, hcf_lk, hidx⟩
        have hbase : baseMatch Φ env (.slot lk false) = .slot lk true := by
          simp [baseMatch, slotVal, ha, hmatch]
        rw [hbase] at hvL hnblk
        simp only [qL, ha, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvL
        rcases hvL with rfl | rfl
        · unfold slotNext
          cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
          | none =>
              right
              cases hp : lockPol Φ lk with
              | false =>
                  have hv0 : env (.var (lockVar Φ lk)) = false := hp ▸ hmatch
                  exact ⟨rfl, by simp [baseMatch, bitVal, hv0, qL], hv0, by simp⟩
              | true =>
                  have hv1 : env (.var (lockVar Φ lk)) = true := hp ▸ hmatch
                  exact ⟨rfl, by simp [baseMatch, bitVal, hv1, qL], hv1, by simp⟩
          | some lk' =>
              have hmem' : lk' ∈ slotList Φ (lockVar Φ lk) (lockPol Φ lk) := nextIn_mem_right hn
              have ⟨ha', hv', hp'⟩ := (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
              have hmatch' : env (.var (lockVar Φ lk')) = lockPol Φ lk' := by rw [hv', hp']; exact hmatch
              have hlt : idxOfDec lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) <
                  idxOfDec lk' (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) :=
                idxOfDec_lt_of_nextIn (slotList_nodup Φ (lockVar Φ lk) (lockPol Φ lk)) hn
              have hlk'_f : env (lockBit lk') = false := by
                cases h : env (lockBit lk')
                · rfl
                · have hle := hidx lk' h hmem'
                  omega
              right; refine ⟨rfl, by simp [baseMatch, slotVal, ha', hmatch', qL], ?_, by simp⟩
              refine ⟨ha', hmatch', (fun ht => by rw [hlk'_f] at ht; cases ht), ?_⟩
              intro lk0 hlk0 hmem0
              rw [hv', hp'] at hmem0 ⊢
              exact le_trans (hidx lk0 hlk0 hmem0) (Nat.le_of_lt hlt)
        · cases hlk : env (lockBit lk) with
          | false =>
              exfalso; apply hnblk; right
              have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
                cases lk with
                | inl v => simp [lockBit, bitBswIn, lockActive] at ha ⊢; exact ha
                | inr q => simp [lockBit, bitBswIn]
              simp [baseMatch, bitVal, hlk, qH, qL, hbsw, idxOfDec]
          | true =>
              right; refine ⟨rfl, by simp [baseMatch, bitVal, hlk, qL], hcf_lk hlk, ?_⟩
              intro lk' heq _; cases heq; exact hlk
      · exact False.elim (by simp [NodeSem] at hsem)

-- Section 3: Global Soundness Invariant & `core_sound`

/-- Active-trail invariant: `f = trailFun (baseMatch Φ env) B` for a nonempty nodup list `B`
of B-side vertices satisfying `NodeSem`, `baseMatch ∈ qL`, and valid trail adjacency. -/
def TrailInv (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  ∃ (env : BitId Φ → Bool) (B : List (QCore Φ)),
    B ≠ [] ∧
    f = trailFun (baseMatch Φ env) B ∧
    GoodEnv Φ env ∧
    B.Nodup ∧
    (∀ b ∈ B, qSide Φ b = false) ∧
    (∀ b ∈ B, baseMatch Φ env b ∈ qL Φ b) ∧
    (∀ b ∈ B, NodeSem Φ env b) ∧
    (∀ b ∈ B, ∀ p, prevIn b B = some p →
      b ∈ qL Φ (baseMatch Φ env p) ∧
      (∀ lk, p = .slot lk false → b = .bit (lockBit lk) .bsw → env (lockBit lk) = true))

/-- Active bit-flip invariant: `FlipInvRaw` under a `GoodEnv` and valid `CanFlip`. -/
def FlipInv (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  ∃ (env : BitId Φ → Bool) (bp : BitId Φ),
    GoodEnv Φ env ∧ CanFlip Φ env bp ∧ FlipInvRaw Φ env bp (env bp) f

/-- Global soundness invariant for `QReach Φ (startCore Φ)`. -/
def SoundInv (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  Φ.eval = true ∨
  TrailInv Φ f ∨
  FlipInv Φ f ∨
  (∃ bp old, ChainTrap Φ bp old f) ∨
  FrozenBInv Φ f ∨
  NoSingleB Φ f

theorem flipInv_step {Φ : QBF} {f f' : QCore Φ → QCore Φ}
    (h : FlipInv Φ f) (hstep : QStep Φ f f') :
    TrailInv Φ f' ∨ FlipInv Φ f' ∨ (∃ bp old, ChainTrap Φ bp old f') ∨
    FrozenBInv Φ f' ∨ NoSingleB Φ f' := by
  rcases h with ⟨env, bp, hgood, hcf, hraw⟩
  rcases flipInvRaw_step (canFlip_active hcf) (canFlip_lockZero hcf) hraw hstep with
    h1 | h2 | h3 | h4 | h5
  · exact Or.inr (Or.inl ⟨env, bp, hgood, hcf, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨bp, env bp, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
  · left
    let env' := Function.update env bp (!(env bp))
    have ⟨hgood', hsem'⟩ := canFlip_exit_nodeSem hgood hcf
    have hbase : baseMatch Φ env' (.bit bp (bitBo (env bp))) = .bit bp (bitAo (env bp)) := by
      cases h : env bp <;> simp [env', baseMatch, bitVal, h, bitBo, bitAo]
    refine ⟨env', [.bit bp (bitBo (env bp))], by simp, ?_, hgood', List.nodup_singleton _, ?_, ?_, ?_, ?_⟩
    · rw [h5, trailFun_singleton (baseMatch_involutive Φ env') (qSide_baseMatch Φ env'), hbase]
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb; cases env bp <;> rfl
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      rw [hbase]; cases env bp <;> simp [bitBo, bitAo, qL]
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact hsem'
    · intro b hb p hp; simp only [List.mem_singleton] at hb; subst hb; simp [prevIn] at hp

theorem trailInv_not_target (Φ : QBF) : ¬ TrailInv Φ (targetCore Φ) := by
  rintro ⟨env, B, _, heq, _, hnd, hB, _, hsem, _⟩
  have hfin : trailFun (baseMatch Φ env) B (.top .finB) = .top .finB :=
    congrFun heq.symm (.top .finB)
  rcases (trailFun_fixed_iff (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
      hnd hB (.top .finB)).mp hfin with hhd | ⟨t, htl, ht_eq⟩
  · have hmem : QCore.top .finB ∈ B := List.mem_of_head? hhd
    exact hsem (.top .finB) hmem
  · have ht_side : qSide Φ t = false := hB t (List.mem_of_getLast? htl)
    have hside := qSide_baseMatch Φ env t
    rw [← ht_eq, ht_side] at hside; exact hside rfl

theorem soundInv_start (Φ : QBF) : SoundInv Φ (startCore Φ) := by
  right; left
  let env0 : BitId Φ → Bool := fun _ => false
  refine ⟨env0, [.wire (.ent 0) false], by simp, ?_, ?_, List.nodup_singleton _, ?_, ?_, ?_, ?_⟩
  · rw [startCore_eq_unpair_baseMatch,
      trailFun_singleton (baseMatch_involutive Φ env0) (qSide_baseMatch Φ env0)]
    rfl
  · intro i _ h; cases h
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; rfl
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp [baseMatch, qL]
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact ⟨⟨fun _ => rfl, fun _ => rfl, rfl⟩, fun _ _ => rfl⟩
  · intro b hb p hp; simp only [List.mem_singleton] at hb; subst hb; simp [prevIn] at hp

theorem soundInv_not_target {Φ : QBF} (h : SoundInv Φ (targetCore Φ)) : Φ.eval = true := by
  rcases h with h1 | h2 | h3 | ⟨_, _, h4⟩ | h5 | h6
  · exact h1
  · exact absurd h2 (trailInv_not_target Φ)
  · rcases h3 with ⟨_, _, _, _, hraw⟩; exact absurd rfl (flipInvRaw_not_target hraw)
  · exact absurd rfl (chainTrap_not_target h4)
  · exact absurd h5 (frozenBInv_not_target Φ)
  · exact absurd h6 (noSingleB_not_target Φ)

private theorem qL_eq_singleton_baseMatch {Φ : QBF} {env : BitId Φ → Bool} {b : QCore Φ}
    (hsem : NodeSem Φ env b) (hnot_bsw : ∀ bp, b ≠ .bit bp .bsw) :
    qL Φ b = [baseMatch Φ env b] := by
  cases b with
  | wire w s =>
      cases s
      · simp [baseMatch, qL]
      · exact False.elim (by simp [NodeSem] at hsem)
  | top t => exact False.elim (by simp [NodeSem] at hsem)
  | bit bp x =>
      cases x with
      | goB => simp [baseMatch, bitVal, qL]
      | bsw => exact absurd rfl (hnot_bsw bp)
      | bo0 =>
          have h1 : env bp = true := hsem.1
          simp [baseMatch, bitVal, h1, qL]
      | retB =>
          simp [baseMatch, bitVal, qL]
      | bo1 =>
          have h0 : env bp = false := hsem.1
          simp [baseMatch, bitVal, h0, qL]
      | b0 =>
          have h0 : env bp = false := hsem
          simp [baseMatch, bitVal, h0, qL]
      | b1 =>
          have h1 : env bp = true := hsem
          simp [baseMatch, bitVal, h1, qL]
      | _ => exact False.elim (by simp [NodeSem] at hsem)
  | slot lk s =>
      cases s
      · rcases hsem with ⟨ha, hmatch, _, _⟩
        simp [baseMatch, slotVal, ha, hmatch, qL]
      · exact False.elim (by simp [NodeSem] at hsem)

theorem trailInv_step {Φ : QBF} {f f' : QCore Φ → QCore Φ}
    (h : TrailInv Φ f) (hstep : QStep Φ f f') :
    SoundInv Φ f' := by
  rcases h with ⟨env, B, hne, rfl, hgood, hnd, hB, hBaseL, hsem, hAdj⟩
  cases B with
  | nil => exact absurd rfl hne
  | cons b0 tail =>
      by_cases hbsw : ∃ bp, b0 = .bit bp .bsw
      · rcases hbsw with ⟨bp, rfl⟩
        have hcf : CanFlip Φ env bp := hsem (.bit bp .bsw) (by simp)
        obtain ⟨stA, hfun⟩ :=
          trailFun_bsw_eq_flipMid env bp tail hnd (canFlip_lockZero hcf) hBaseL hAdj
        rw [hfun] at hstep
        rcases flipInv_step ⟨env, bp, hgood, hcf, .mid stA .atBsw⟩ hstep with
          h1 | h2 | h3 | h4 | h5
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
      · push_neg at hbsw
        have hinv := trailFun_involutive (baseMatch_involutive Φ env) (qSide_baseMatch Φ env) hnd hB
        have hsr := trailFun_sideRespect (qSide_baseMatch Φ env) hB
        rcases hstep with ⟨u, v, hfire, rfl⟩
        have hvL : v ∈ qL Φ u := hfire.1
        have huS : trailFun (baseMatch Φ env) (b0 :: tail) u = u := hfire.2.1
        have hside_uv : qSide Φ u ≠ qSide Φ v := qL_side_ne Φ hvL
        rcases (trailFun_fixed_iff (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
            hnd hB u).mp huS with hhd | ⟨t, htl, rfl⟩
        · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          have hv_eq : v = baseMatch Φ env b0 := by
            rw [qL_eq_singleton_baseMatch (hsem b0 (by simp)) hbsw, List.mem_singleton] at hvL
            exact hvL
          subst hv_eq
          cases tail with
          | nil =>
              right; right; right; right; right
              refine noSingleB_of_pair_singles hinv hsr hside_uv huS
                ((trailFun_fixed_iff (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
                  hnd hB _).mpr (Or.inr ⟨b0, rfl, rfl⟩)) ?_
              intro x hxs hfx
              rcases (trailFun_fixed_iff (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
                  hnd hB x).mp hfx with hx1 | ⟨t', ht', rfl⟩
              · left; simpa using hx1.symm
              · exfalso
                have ht's := hB t' (List.mem_of_getLast? ht')
                exact qSide_baseMatch Φ env t' (hxs.trans ht's.symm)
          | cons b1 rest =>
              right; left
              have hnd_tl : (b1 :: rest).Nodup := (List.nodup_cons.mp hnd).2
              refine ⟨env, b1 :: rest, by simp,
                coreMoveFun_trail_shrink (baseMatch_involutive Φ env) (qSide_baseMatch Φ env) hnd hB,
                hgood, hnd_tl,
                fun b hb => hB b (List.mem_cons_of_mem _ hb),
                fun b hb => hBaseL b (List.mem_cons_of_mem _ hb),
                fun b hb => hsem b (List.mem_cons_of_mem _ hb), ?_⟩
              intro b hb p hp
              have hb_ne_b1 : b ≠ b1 := fun h => by
                subst h
                have hnone := ((head?_eq_some_iff_mem_prevIn_none hnd_tl).mp rfl).2
                rw [hnone] at hp; cases hp
              exact hAdj b (List.mem_cons_of_mem _ hb) p (by simpa [prevIn, Ne.symm hb_ne_b1] using hp)
        · have ht_mem : t ∈ b0 :: tail := List.mem_of_getLast? htl
          have ht_side : qSide Φ t = false := hB t ht_mem
          have hbt_side : qSide Φ (baseMatch Φ env t) = true := by
            have := qSide_baseMatch Φ env t; rw [ht_side] at this
            cases h : qSide Φ (baseMatch Φ env t) <;> simp_all
          have hv_side : qSide Φ v = false := by
            cases h : qSide Φ v
            · rfl
            · rw [hbt_side, h] at hside_uv; exact absurd rfl hside_uv
          by_cases hv_mem : v ∈ b0 :: tail
          · cases hp : prevIn v (b0 :: tail) with
            | none =>
                have hfv : trailFun (baseMatch Φ env) (b0 :: tail) v = v := by
                  simp [trailFun, hv_mem, hp]
                right; right; right; right; right
                refine noSingleB_of_pair_singles hinv hsr hside_uv huS hfv ?_
                intro x hxs hfx
                rcases (trailFun_fixed_iff (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
                    hnd hB x).mp hfx with hx1 | ⟨t', ht', rfl⟩
                · right
                  have hv_hd : (b0 :: tail).head? = some v :=
                    (head?_eq_some_iff_mem_prevIn_none hnd).mpr ⟨hv_mem, hp⟩
                  rw [hv_hd] at hx1; exact Option.some.inj hx1.symm
                · exfalso
                  have ht's := hB t' (List.mem_of_getLast? ht')
                  exact qSide_baseMatch Φ env t' (hxs.trans ht's.symm)
            | some p =>
                exfalso
                have hfv : trailFun (baseMatch Φ env) (b0 :: tail) v = baseMatch Φ env p := by
                  simp [trailFun, hv_mem, hp]
                have hp_memH : baseMatch Φ env p ∈ qH Φ v :=
                  ((qBipCore Φ).mem_L_iff_H (baseMatch Φ env p) v).mp (hAdj v hv_mem p hp).1
                exact not_qFire_of_edgeBlocked (Or.inl (by rw [hfv]; exact hp_memH)) hfire
          · have hbv_not : baseMatch Φ env v ∉ b0 :: tail := fun h =>
              qSide_baseMatch Φ env v ((hB _ h).trans hv_side.symm)
            have hfv : trailFun (baseMatch Φ env) (b0 :: tail) v = baseMatch Φ env v := by
              simp [trailFun, hv_mem, hbv_not]
            have hnblk : ¬ EdgeBlocked Φ (baseMatch Φ env) (baseMatch Φ env t) v := by
              intro hblk
              have hblk' : EdgeBlocked Φ (trailFun (baseMatch Φ env) (b0 :: tail))
                  (baseMatch Φ env t) v := by
                rcases hblk with h1 | h2
                · left; rw [hfv]; exact h1
                · right; rw [hfv]; exact h2
              exact not_qFire_of_edgeBlocked hblk' hfire
            rcases nodeSem_step (hsem t ht_mem) hvL hnblk with htrue | ⟨_, hv_baseL, hv_sem, hv_lk⟩
            · exact Or.inl htrue
            · right; left
              have hnd' : ((b0 :: tail) ++ [v]).Nodup :=
                List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
                  simp only [List.mem_singleton] at hb; subst hb; exact fun heq => hv_mem (heq ▸ ha)⟩
              refine ⟨env, (b0 :: tail) ++ [v], by simp,
                coreMoveFun_trail_extend (baseMatch_involutive Φ env) (qSide_baseMatch Φ env)
                  hnd hB htl hv_side hv_mem,
                hgood, hnd', ?_, ?_, ?_, ?_⟩
              · intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with hb | rfl
                · exact hB b hb
                · exact hv_side
              · intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with hb | rfl
                · exact hBaseL b hb
                · exact hv_baseL
              · intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with hb | rfl
                · exact hsem b hb
                · exact hv_sem
              · intro b hb p hp
                simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with hb | rfl
                · rw [prevIn_append_of_mem_left hnd' hb] at hp
                  exact hAdj b hb p hp
                · have hp' : prevIn b ((b0 :: tail) ++ [b]) = (b0 :: tail).getLast? :=
                    prevIn_append_cons hnd'
                  rw [hp', htl] at hp
                  cases hp
                  exact ⟨hvL, hv_lk⟩

theorem soundInv_step {Φ : QBF} {f f' : QCore Φ → QCore Φ}
    (h : SoundInv Φ f) (hstep : QStep Φ f f') : SoundInv Φ f' := by
  rcases h with h1 | h2 | h3 | ⟨bp, old, h4⟩ | h5 | h6
  · exact Or.inl h1
  · exact trailInv_step h2 hstep
  · rcases flipInv_step h3 hstep with h1' | h2' | h3' | h4' | h5'
    · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr (Or.inl h2'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5'))))
  · rcases chainTrap_step h4 hstep with h4' | h6'
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨bp, old, h4'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6'))))
  · rcases frozenBInv_step h5 hstep with h5' | h6'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6'))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (noSingleB_step h6 hstep)))))

/-- Main core soundness theorem: if `targetCore Φ` is reachable from `startCore Φ`,
then `Φ.eval = true`. -/
theorem core_sound (Φ : QBF) (hreach : QReach Φ (startCore Φ) (targetCore Φ)) :
    Φ.eval = true := by
  have hinv : ∀ {f g}, QReach Φ f g → SoundInv Φ f → SoundInv Φ g := by
    intro f g hr
    induction hr with
    | refl => exact id
    | tail _ hstep ih => intro hf; exact soundInv_step (ih hf) hstep
  exact soundInv_not_target (hinv hreach (soundInv_start Φ))

end Roommates.Convergence.ReachTargetBip
