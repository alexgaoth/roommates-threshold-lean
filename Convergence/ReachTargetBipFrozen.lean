import Convergence.ReachTargetBipComp

/-!
# Bipartite `k`-Stability Target Reachability: Dead-End & Frozen-B Invariants

Defines the step-closed invariants `NoSingleB Φ f` (no B-side vertex is single) and
`FrozenBInv Φ f` (unique B-side single `uB ≠ top.finB` is permanently blocked, and every
A-side move stays inside a closed zone `Z` disjoint from `qL uB` that never unblocks `uB`),
proves their step closure and exclusion of `targetCore Φ`, and proves all four entry lemmas
from bit flips (`enter_frozen_ao1`, `enter_frozen_ao0`, `enter_frozen_dead10`,
`enter_frozen_dead01`).
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates.Convergence.ReachQBF

-- Section 1: `NoSingleB` and Generic `FrozenBInv` + Step Closure

/-- Every core matching respects `qSide` on matched pairs. -/
def SideRespect (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  ∀ x, f x ≠ x → qSide Φ (f x) ≠ qSide Φ x

theorem coreMoveFun_sideRespect {Φ : QBF} {f : QCore Φ → QCore Φ}
    (hs : SideRespect Φ f) {u v : QCore Φ} (huv : qSide Φ u ≠ qSide Φ v) :
    SideRespect Φ (coreMoveFun f u v) := by
  intro x hne
  unfold coreMoveFun at hne ⊢
  split_ifs at hne ⊢ with h1 h2 h3
  · subst h1; exact huv.symm
  · subst h2; exact huv
  · exact absurd rfl hne
  · exact hs x hne

theorem qSide_chainHead (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    qSide Φ (chainHead Φ b pol) = false := by
  cases b with
  | var i =>
      simp only [chainHead]
      cases (slotList Φ i pol).head? with
      | none => cases pol <;> rfl
      | some lk => rfl
  | lkE _ | lkC _ | bar => cases pol <;> rfl

theorem qSide_chainTail (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    qSide Φ (chainTail Φ b pol) = true := by
  cases b with
  | var i =>
      simp only [chainTail]
      cases (slotList Φ i pol).getLast? with
      | none => cases pol <;> rfl
      | some lk => rfl
  | lkE _ | lkC _ | bar => cases pol <;> rfl

theorem qSide_slotPrev (Φ : QBF) (lk : LockId Φ) :
    qSide Φ (slotPrev Φ lk) = true := by
  simp only [slotPrev]
  cases prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
  | none => cases lockPol Φ lk <;> rfl
  | some lk' => rfl

theorem qSide_slotNext (Φ : QBF) (lk : LockId Φ) :
    qSide Φ (slotNext Φ lk) = false := by
  simp only [slotNext]
  cases nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
  | none => cases lockPol Φ lk <;> rfl
  | some lk' => rfl

theorem qSide_baseMatch (Φ : QBF) (env : BitId Φ → Bool) (x : QCore Φ) :
    qSide Φ (baseMatch Φ env x) ≠ qSide Φ x := by
  cases x with
  | wire w s => cases s <;> simp [baseMatch, qSide]
  | top t => cases t <;> simp [baseMatch, qSide, topSide]
  | bit b v =>
      cases hval : env b <;> cases v <;>
        simp only [baseMatch, hval, bitVal, Bool.false_eq_true, ↓reduceIte,
          qSide_chainHead, qSide_chainTail] <;> simp [qSide, bitSide]
  | slot lk s =>
      cases s <;>
        simp only [baseMatch, slotVal, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
        split_ifs
      · rw [qSide_slotPrev]; simp [qSide]
      · simp [qSide]
      · rw [qSide_slotNext]; simp [qSide]
      · simp [qSide]

theorem baseMatch_ne_self (Φ : QBF) (env : BitId Φ → Bool) (x : QCore Φ) :
    baseMatch Φ env x ≠ x :=
  fun h => qSide_baseMatch Φ env x (congrArg (qSide Φ) h)

theorem baseMatch_sideRespect (Φ : QBF) (env : BitId Φ → Bool) :
    SideRespect Φ (baseMatch Φ env) :=
  fun x _ => qSide_baseMatch Φ env x

/-- No B-side (`qSide = false`) vertex is single. Closed under `QStep` and excludes `targetCore`. -/
def NoSingleB (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  Function.Involutive f ∧ SideRespect Φ f ∧ ∀ x, qSide Φ x = false → f x ≠ x

theorem noSingleB_not_target (Φ : QBF) : ¬ NoSingleB Φ (targetCore Φ) := by
  intro ⟨_, _, hno⟩
  exact hno (.top .finB) rfl rfl

theorem noSingleB_step {Φ : QBF} {f f' : QCore Φ → QCore Φ}
    (h : NoSingleB Φ f) (hstep : QStep Φ f f') : NoSingleB Φ f' := by
  rcases h with ⟨hinv, hsr, hnoB⟩
  rcases hstep with ⟨u, v, ⟨hvL, huS, hvCond⟩, rfl⟩
  have hs_uv : qSide Φ u ≠ qSide Φ v := qL_side_ne Φ hvL
  have huv : u ≠ v := fun hEq => hs_uv (congrArg (qSide Φ) hEq)
  have hfu_ne_v : f u ≠ v := by rw [huS]; exact huv
  have huA : qSide Φ u = true := by
    cases hsu : qSide Φ u
    · exact absurd huS (hnoB u hsu)
    · rfl
  have hvB : qSide Φ v = false := by
    cases hsv : qSide Φ v
    · rfl
    · rw [huA, hsv] at hs_uv; exact absurd rfl hs_uv
  refine ⟨coreMoveFun_involutive hinv huv hfu_ne_v, coreMoveFun_sideRespect hsr hs_uv, ?_⟩
  intro x hxB
  have hxu : x ≠ u := fun hEq => by rw [hEq, huA] at hxB; cases hxB
  have hxfv : x ≠ f v := by
    intro hEq
    rcases hvCond with hvS | ⟨w, _, hvw, _⟩
    · exact hnoB v hvB hvS
    · have hw_ne : f v ≠ v := by
        rw [hvw]; intro hEq'; exact qL_side_ne Φ ‹w ∈ qL Φ v› (congrArg (qSide Φ) hEq'.symm)
      have hwA : qSide Φ (f v) = true := by
        have := hsr v hw_ne; rw [hvB] at this
        cases hsw : qSide Φ (f v)
        · exact absurd hsw this
        · rfl
      rw [hEq, hwA] at hxB; cases hxB
  unfold coreMoveFun
  by_cases hxv : x = v
  · subst hxv; simp [hxu, huv]
  · simp [hxu, hxv, huS, hxfv, hnoB x hxB]

/-- Blocking condition on edge `a → vB`: either `f vB ∈ qH vB` or `2×2`-blocked. -/
def EdgeBlocked (Φ : QBF) (f : QCore Φ → QCore Φ) (a vB : QCore Φ) : Prop :=
  f vB ∈ qH Φ vB ∨
    ((qH Φ vB).length = 2 ∧ (qL Φ vB).length = 2 ∧
     idxOfDec a (qH Φ vB) = 1 ∧ idxOfDec (f vB) (qL Φ vB) = 0)

theorem not_qFire_of_edgeBlocked {Φ : QBF} {f : QCore Φ → QCore Φ} {a vB : QCore Φ}
    (hb : EdgeBlocked Φ f a vB) (hfire : qFire Φ f a vB) : False := by
  rcases hfire with ⟨_, _, hvS | ⟨w, hwL, hvw, hnot22⟩⟩
  · rcases hb with hH | ⟨_, _, _, h0⟩
    · rw [hvS] at hH; exact qH_side_ne Φ hH rfl
    · rw [hvS] at h0
      have hne : vB ∉ qL Φ vB := fun h => qL_side_ne Φ h rfl
      have hnot_gen : ∀ L : List (QCore Φ), vB ∉ L → idxOfDec vB L = L.length := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hmem
            simp only [List.mem_cons, not_or] at hmem
            have hne' : x ≠ vB := Ne.symm hmem.1
            simp only [idxOfDec, hne', ↓reduceIte, List.length_cons]
            rw [ih hmem.2]
      have hnot := hnot_gen (qL Φ vB) hne
      omega
  · rcases hb with hH | ⟨hh, hl, h1, h0⟩
    · rw [hvw] at hH; exact qH_disj_qL Φ vB w hH hwL
    · rw [hvw] at h0; exact hnot22 ⟨hh, hl, h1, h0⟩

/-- Generic frozen-B invariant: unique B-side single `uB ≠ top.finB` is blocked, and every
A-side single lies in a zone `Z` disjoint from `qL uB` whose outgoing edges are either
blocked, hit `uB` (entering `NoSingleB`), or stay in `Z` without touching `f (qL uB)`. -/
def FrozenBInv (Φ : QBF) (f : QCore Φ → QCore Φ) : Prop :=
  Function.Involutive f ∧
  SideRespect Φ f ∧
  ∃ (uB : QCore Φ) (Z : QCore Φ → Prop),
    qSide Φ uB = false ∧
    uB ≠ .top .finB ∧
    (∀ x, qSide Φ x = false → (f x = x ↔ x = uB)) ∧
    (∀ w ∈ qL Φ uB, EdgeBlocked Φ f uB w) ∧
    (∀ x, qSide Φ x = true → f x = x → Z x) ∧
    (∀ a, Z a → qSide Φ a = true ∧ a ∉ qL Φ uB) ∧
    (∀ a, Z a → ∀ vB ∈ qL Φ a,
      EdgeBlocked Φ f a vB ∨ f vB = vB ∨
      (Z (f vB) ∧ ∀ w ∈ qL Φ uB, f w ≠ vB))

theorem frozenBInv_not_target (Φ : QBF) : ¬ FrozenBInv Φ (targetCore Φ) := by
  rintro ⟨_, _, uB, _, _, hne, huniq, _, _, _, _⟩
  exact hne ((huniq (.top .finB) rfl).mp rfl).symm

theorem frozenBInv_step {Φ : QBF} {f f' : QCore Φ → QCore Φ}
    (h : FrozenBInv Φ f) (hstep : QStep Φ f f') :
    FrozenBInv Φ f' ∨ NoSingleB Φ f' := by
  rcases h with ⟨hinv, hsr, uB, Z, huB_side, huB_ne, huniqB, hblockB, hZ_sing, hZ_prop, hZ_closed⟩
  rcases hstep with ⟨u, v, hfire, rfl⟩
  have ⟨hvL, huS, hvCond⟩ := hfire
  have hs_uv : qSide Φ u ≠ qSide Φ v := qL_side_ne Φ hvL
  have huv : u ≠ v := fun hEq => hs_uv (congrArg (qSide Φ) hEq)
  have hfu_ne_v : f u ≠ v := by rw [huS]; exact huv
  have huA : qSide Φ u = true := by
    cases hsu : qSide Φ u
    · exfalso
      have hu_eq : u = uB := (huniqB u hsu).mp huS
      subst hu_eq
      exact not_qFire_of_edgeBlocked (hblockB v hvL) hfire
    · rfl
  have hvB : qSide Φ v = false := by
    cases hsv : qSide Φ v
    · rfl
    · rw [huA, hsv] at hs_uv; exact absurd rfl hs_uv
  have huZ : Z u := hZ_sing u huA huS
  have hinv' : Function.Involutive (coreMoveFun f u v) := coreMoveFun_involutive hinv huv hfu_ne_v
  have hsr' : SideRespect Φ (coreMoveFun f u v) := coreMoveFun_sideRespect hsr hs_uv
  rcases hvCond with hvS | ⟨wA, hwAL, hvwA, _⟩
  · -- `v` was single, so `v = uB`: now no B-side vertex is single.
    right
    refine ⟨hinv', hsr', ?_⟩
    intro x hxB
    have hxv_eq : v = uB := (huniqB v hvB).mp hvS
    have hxu : x ≠ u := fun hEq => by rw [hEq, huA] at hxB; cases hxB
    unfold coreMoveFun
    by_cases hxv : x = v
    · subst hxv; simp [hxu, huv]
    · have hx_not_s : f x ≠ x := fun hEq => hxv (((huniqB x hxB).mp hEq).trans hxv_eq.symm)
      simp [hxu, hxv, huS, hvS, hx_not_s]
  · -- `v` was matched to `wA ∈ qL v` (A-side)
    have hcl := hZ_closed u huZ v hvL
    rcases hcl with hblk | hvS | ⟨hwZ, hno_touch⟩
    · exact False.elim (not_qFire_of_edgeBlocked hblk hfire)
    · rw [hvwA] at hvS
      exact False.elim (qL_side_ne Φ hwAL (congrArg (qSide Φ) hvS.symm))
    · rw [hvwA] at hwZ
      have hwA_side : qSide Φ wA = true := (hZ_prop wA hwZ).1
      have hw_ne_v : wA ≠ v := fun hEq => by rw [hEq, hvB] at hwA_side; cases hwA_side
      have hfv_eq : f v = wA := hvwA
      have hfw_pres : ∀ w ∈ qL Φ uB, coreMoveFun f u v w = f w := by
        intro w hwL
        have hwu : w ≠ u := fun hEq => (hZ_prop u huZ).2 (hEq ▸ hwL)
        have hwv : w ≠ v := fun hEq => by
          have hs := qL_side_ne Φ hwL; rw [huB_side, hEq, hvB] at hs; exact hs rfl
        have hwwA : w ≠ wA := fun hEq => (hZ_prop wA hwZ).2 (hEq ▸ hwL)
        simp [coreMoveFun, hwu, hwv, huS, hfv_eq, hwwA]
      left
      refine ⟨hinv', hsr', uB, Z, huB_side, huB_ne, ?_, ?_, ?_, hZ_prop, ?_⟩
      · -- Unique B-side single is still `uB`
        intro x hxB
        have hxu : x ≠ u := fun hEq => by rw [hEq, huA] at hxB; cases hxB
        have hxwA : x ≠ wA := fun hEq => by rw [hEq, hwA_side] at hxB; cases hxB
        have hv_ne_uB : v ≠ uB := fun hEq => by
          rw [hEq] at hfv_eq
          exact hw_ne_v (hfv_eq.symm.trans ((huniqB uB huB_side).mpr rfl) |>.trans hEq.symm)
        unfold coreMoveFun
        by_cases hxv : x = v
        · subst hxv; simp [hxu, huv, hv_ne_uB]
        · simp [hxu, hxv, huS, hfv_eq, hxwA, huniqB x hxB]
      · -- `uB` is still blocked on every `w ∈ qL uB`
        intro w hwL
        have heq := hfw_pres w hwL
        unfold EdgeBlocked at hblockB ⊢
        rw [heq]; exact hblockB w hwL
      · -- Every A-side single of `coreMoveFun f u v` lies in `Z`
        intro x hxA hxs
        by_cases hxu : x = u
        · subst hxu; simp [coreMoveFun] at hxs; exact absurd hxs.symm huv
        by_cases hxv : x = v
        · subst hxv; rw [hvB] at hxA; cases hxA
        by_cases hxwA : x = wA
        · subst hxwA; exact hwZ
        · simp [coreMoveFun, hxu, hxv, huS, hfv_eq, hxwA] at hxs
          exact hZ_sing x hxA hxs
      · -- `Z` remains closed and never touches `f' (qL uB)`
        intro a haZ vB' hvB'L
        by_cases hvEq : vB' = v
        · subst hvEq
          left; left
          have hcm : coreMoveFun f u vB' vB' = u := by simp [coreMoveFun, huv.symm]
          rw [hcm]; exact (qH_iff_qL Φ u vB').mp hvL
        · have hvB'_side : qSide Φ vB' = false := by
            have hs := qL_side_ne Φ hvB'L; rw [(hZ_prop a haZ).1] at hs
            cases hsb : qSide Φ vB'
            · rfl
            · rw [hsb] at hs; exact absurd rfl hs
          have hvB'_ne_u : vB' ≠ u := fun hEq => by rw [hEq, huA] at hvB'_side; cases hvB'_side
          have hvB'_ne_wA : vB' ≠ wA := fun hEq => by rw [hEq, hwA_side] at hvB'_side; cases hvB'_side
          have hfv'_eq : coreMoveFun f u v vB' = f vB' := by
            simp [coreMoveFun, hvB'_ne_u, hvEq, huS, hfv_eq, hvB'_ne_wA]
          rcases hZ_closed a haZ vB' hvB'L with hblk | hs' | ⟨hZ', hnt'⟩
          · left; unfold EdgeBlocked at hblk ⊢; rw [hfv'_eq]; exact hblk
          · right; left; rw [hfv'_eq]; exact hs'
          · right; right
            refine ⟨by rw [hfv'_eq]; exact hZ', fun w hwL => ?_⟩
            rw [hfw_pres w hwL]; exact hnt' w hwL

-- Section 2: `postAmMatch` and the Three `FrozenBInv` Entry Lemmas

/-- Matching at `postAm` of a bit `bp` flipping `old → !old`: equals `baseMatch Φ (update env bp (!old))`
except `bo_old` is single, `ao_(!old)` is single, and `ao_old ↔ bm_old`. -/
def postAmMatch {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (x : QCore Φ) : QCore Φ :=
  let base' := baseMatch Φ (Function.update env bp (!old))
  if x = .bit bp (if old then .bo1 else .bo0) then x
  else if x = .bit bp (if old then .ao0 else .ao1) then x
  else if x = .bit bp (if old then .ao1 else .ao0) then .bit bp (if old then .bm1 else .bm0)
  else if x = .bit bp (if old then .bm1 else .bm0) then .bit bp (if old then .ao1 else .ao0)
  else base' x

theorem postAmMatch_involutive {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool) :
    Function.Involutive (postAmMatch env bp old) := by
  intro x
  cases old
  · simp only [postAmMatch, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    by_cases h1 : x = .bit bp .bo0
    · subst h1; simp
    by_cases h2 : x = .bit bp .ao1
    · subst h2; simp
    by_cases h3 : x = .bit bp .ao0
    · subst h3; simp
    by_cases h4 : x = .bit bp .bm0
    · subst h4; simp
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hinv := baseMatch_involutive Φ (Function.update env bp true) x
    have hne1 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .bo0 := fun hEq =>
      h3 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne2 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .ao1 := fun hEq =>
      h4 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne3 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .ao0 := fun hEq =>
      h1 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne4 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .bm0 := fun hEq =>
      h2 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    simp [hne1, hne2, hne3, hne4, hinv]
  · simp only [postAmMatch, ↓reduceIte, Bool.not_true]
    by_cases h1 : x = .bit bp .bo1
    · subst h1; simp
    by_cases h2 : x = .bit bp .ao0
    · subst h2; simp
    by_cases h3 : x = .bit bp .ao1
    · subst h3; simp
    by_cases h4 : x = .bit bp .bm1
    · subst h4; simp
    simp only [h1, h2, h3, h4, ↓reduceIte]
    have hinv := baseMatch_involutive Φ (Function.update env bp false) x
    have hne1 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .bo1 := fun hEq =>
      h3 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne2 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .ao0 := fun hEq =>
      h4 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne3 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .ao1 := fun hEq =>
      h1 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne4 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .bm1 := fun hEq =>
      h2 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    simp [hne1, hne2, hne3, hne4, hinv]

theorem postAmMatch_sideRespect {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool) :
    SideRespect Φ (postAmMatch env bp old) := by
  intro x hne
  cases old <;>
    simp only [postAmMatch, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hne ⊢ <;>
    split_ifs at hne ⊢ with h1 h2 h3 h4
  · exact absurd rfl hne
  · exact absurd rfl hne
  · subst h3; simp [qSide, bitSide]
  · subst h4; simp [qSide, bitSide]
  · exact baseMatch_sideRespect Φ (Function.update env bp true) x hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · subst h3; simp [qSide, bitSide]
  · subst h4; simp [qSide, bitSide]
  · exact baseMatch_sideRespect Φ (Function.update env bp false) x hne

theorem postAmMatch_fixed_iff {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (x : QCore Φ) :
    postAmMatch env bp old x = x ↔
      x = .bit bp (if old then .bo1 else .bo0) ∨ x = .bit bp (if old then .ao0 else .ao1) := by
  cases old <;>
    simp only [postAmMatch, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;>
    split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp [h2]
  · subst h3; simp
  · subst h4; simp
  · simp [h1, h2, baseMatch_ne_self]
  · simp [h1]
  · simp [h2]
  · subst h3; simp
  · subst h4; simp
  · simp [h1, h2, baseMatch_ne_self]

/-- Helper: every bit `b` in `baseMatch Φ env` has `bm0` and `bm1` matched to `qH`-neighbors. -/
theorem baseMatch_bm0_mem_H (Φ : QBF) (env : BitId Φ → Bool) (b : BitId Φ) :
    baseMatch Φ env (.bit b .bm0) ∈ qH Φ (.bit b .bm0) := by
  cases h : env b <;> simp [baseMatch, h, bitVal, qH]

theorem baseMatch_bm1_mem_H (Φ : QBF) (env : BitId Φ → Bool) (b : BitId Φ) :
    baseMatch Φ env (.bit b .bm1) ∈ qH Φ (.bit b .bm1) := by
  cases h : env b <;> simp [baseMatch, h, bitVal, qH]

/-- Bits strictly downstream of `bp.ao1`. -/
def BitDown1 (Φ : QBF) : BitId Φ → BitId Φ → Prop
  | .var i,  .var v => v.val < i.val
  | .var i,  .lkE v => v.val < i.val
  | .var _,  .lkC _ => True
  | .var _,  .bar   => False
  | .lkE i,  .var v => v.val < i.val
  | .lkE i,  .lkE v => v.val < i.val
  | .lkE _,  .lkC _ => True
  | .lkE _,  .bar   => False
  | .lkC q,  .lkC q' => q.1.val < q'.1.val
  | .lkC _,  .bar   => True
  | .lkC _,  _      => False
  | .bar,    .var _ => True
  | .bar,    .lkE _ => True
  | .bar,    .lkC _ => True
  | .bar,    .bar   => False

theorem not_bitDown1_self (Φ : QBF) (bp : BitId Φ) : ¬ BitDown1 Φ bp bp := by
  cases bp <;> simp [BitDown1]

theorem bitDown1_lockBit {Φ : QBF} {bp : BitId Φ} {lk : LockId Φ}
    (h : BitDown1 Φ bp (.var (lockVar Φ lk))) : BitDown1 Φ bp (lockBit lk) := by
  cases bp <;> cases lk <;> simp [BitDown1, lockVar, lockBit] at h ⊢ <;> exact h

/-- Static A-side zone downstream of `bp.ao1` (for `postAm(bp, false)` bad exit). -/
def AfterAo1 (Φ : QBF) (bp : BitId Φ) : QCore Φ → Prop
  | .wire w true =>
      match bp with
      | .var i | .lkE i => ∃ j : Fin (Φ.qprefix.length + 1), w = .pas j ∧ j.val ≤ i.val
      | .lkC q =>
          (∃ l' : Fin Φ.clauses[q.1].length, w = .mg ⟨q.1, l'⟩ ∧ l'.val ≤ q.2.val) ∨
          (∃ c' : Fin (Φ.clauses.length + 1), w = .cl c' ∧ q.1.val < c'.val) ∨
          (∃ q' : LitId Φ, w = .sp q' ∧ q.1.val < q'.1.val)
      | .bar => w = .pas (Fin.last _)
  | .bit b x =>
      BitDown1 Φ bp b ∧ (x = .goA ∨ x = .a0 ∨ x = .a1 ∨ x = .e0 ∨ x = .e1)
  | .slot lk true => BitDown1 Φ bp (.var (lockVar Φ lk))
  | .top .goA => True
  | .top .finA => True
  | _ => False

/-- Entry 1: bad `0 → 1` exit (`bp.ao1 → vB ∈ bitAo1Out bp`) enters `FrozenBInv`. -/
theorem enter_frozen_ao1 {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) {vB : QCore Φ}
    (hvB : vB ∈ bitAo1Out Φ bp) :
    FrozenBInv Φ (coreMoveFun (postAmMatch env bp false) (.bit bp .ao1) vB) := by
  set f0 := postAmMatch env bp false
  set env' := Function.update env bp true
  have hvB_wire : ∃ w₀ : WireId Φ, vB = .wire w₀ false ∧ AfterAo1 Φ bp (.wire w₀ true) := by
    cases bp with
    | var i =>
        simp only [bitAo1Out, List.mem_singleton] at hvB; subst hvB
        exact ⟨.pas i.castSucc, rfl, ⟨i.castSucc, rfl, le_rfl⟩⟩
    | lkE i =>
        simp only [bitAo1Out] at hvB; split_ifs at hvB with hex
        · simp only [List.mem_singleton] at hvB; subst hvB
          exact ⟨.pas i.castSucc, rfl, ⟨i.castSucc, rfl, le_rfl⟩⟩
        · simp at hvB
    | lkC q =>
        simp only [bitAo1Out, List.mem_singleton] at hvB; subst hvB
        exact ⟨.mg q, rfl, Or.inl ⟨q.2, rfl, le_rfl⟩⟩
    | bar =>
        simp only [bitAo1Out, List.mem_singleton] at hvB; subst hvB
        exact ⟨.pas (Fin.last _), rfl, rfl⟩
  rcases hvB_wire with ⟨w₀, rfl, hw₀_Z⟩
  have hf0_ao1 : f0 (.bit bp .ao1) = .bit bp .ao1 := by simp [f0, postAmMatch]
  have hf0_w₀ : f0 (.wire w₀ false) = .wire w₀ true := by simp [f0, postAmMatch, baseMatch]
  have hinv' : Function.Involutive (coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false)) :=
    coreMoveFun_involutive (postAmMatch_involutive env bp false) (by simp) (by change f0 _ ≠ _; rw [hf0_ao1]; simp)
  have hsr' : SideRespect Φ (coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false)) :=
    coreMoveFun_sideRespect (postAmMatch_sideRespect env bp false) (by simp [qSide, bitSide])
  refine ⟨hinv', hsr', .bit bp .bo0, AfterAo1 Φ bp, rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · -- Unique B-side single is `bp.bo0`
    intro x hxB
    unfold coreMoveFun
    rw [hf0_ao1, hf0_w₀]
    split_ifs with h1 h2 h3
    · subst h1; simp [qSide, bitSide] at hxB
    · subst h2; simp
    · rcases h3 with rfl | rfl <;> simp [qSide, bitSide] at hxB
    · rw [postAmMatch_fixed_iff]; simp only [Bool.false_eq_true, ↓reduceIte, h1, or_false]
  · -- `bp.bo0` is blocked at `bp.ao0` (`f' (bp.ao0) = bp.bm0 ∈ qH`)
    intro w hwL
    simp only [qL, List.mem_singleton] at hwL; subst hwL
    left; simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, qH]
  · -- Unique A-side single is `w₀.true ∈ AfterAo1`
    intro x hxA hxs
    unfold coreMoveFun at hxs
    rw [hf0_ao1, hf0_w₀] at hxs
    split_ifs at hxs with h1 h2 h3
    · subst h1; cases hxs
    · subst h2; simp [qSide] at hxA
    · rcases h3 with rfl | rfl
      · exact absurd rfl h1
      · exact hw₀_Z
    · rw [postAmMatch_fixed_iff] at hxs
      simp only [Bool.false_eq_true, ↓reduceIte] at hxs
      rcases hxs with rfl | rfl
      · simp [qSide, bitSide] at hxA
      · exact absurd rfl h1
  · -- Every `a ∈ AfterAo1` is A-side and `∉ qL (bp.bo0) = [bp.ao0]`
    intro a haZ
    cases a with
    | wire w s => cases s <;> [cases haZ; exact ⟨rfl, by simp [qL]⟩]
    | slot lk s => cases s <;> [cases haZ; exact ⟨rfl, by simp [qL]⟩]
    | top t => cases t <;> (try cases haZ) <;> exact ⟨rfl, by simp [qL]⟩
    | bit b x =>
        rcases haZ with ⟨hd, hx⟩
        have hne : b ≠ bp := fun hEq => not_bitDown1_self Φ bp (hEq ▸ hd)
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [qL, hne]⟩
  · -- Closure of `AfterAo1 Φ bp` under outgoing edges `a → vB`
    have hno_bm0 : ∀ vB : QCore Φ, vB ≠ .bit bp .bm0 →
        ∀ w ∈ qL Φ (.bit bp .bo0), coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) w ≠ vB := by
      intro vB hne w hwL
      simp only [qL, List.mem_singleton] at hwL; subst hwL
      simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne.symm]
    have hcheck_bit_chain : ∀ (b : BitId Φ) (pol : Bool), BitDown1 Φ bp b →
        ∀ vB : QCore Φ, vB = chainHead Φ b pol →
        EdgeBlocked Φ (coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false))
          (.bit b (if pol then .a1 else .a0)) vB ∨
        coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) vB = vB ∨
        (AfterAo1 Φ bp (coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) vB) ∧
         ∀ w ∈ qL Φ (.bit bp .bo0), coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) w ≠ vB) := by
      intro b pol hbd vB hvEq
      have hne_bp : b ≠ bp := fun hEq => not_bitDown1_self Φ bp (hEq ▸ hbd)
      rw [chainHead_eq_bitSlotList] at hvEq
      cases hh : (bitSlotList Φ b pol).head? with
      | none =>
          rw [hh] at hvEq; subst hvEq
          cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit b .b0) =
                baseMatch Φ env' (.bit b .b0) := by
              simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
            cases hval : env' b
            · right; right; rw [hcm]; exact ⟨by simp [baseMatch, hval, bitVal, AfterAo1, hbd], hno_bm0 _ (by simp [hne_bp])⟩
            · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
          · have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit b .b1) =
                baseMatch Φ env' (.bit b .b1) := by
              simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
            cases hval : env' b
            · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
            · right; right; rw [hcm]; exact ⟨by simp [baseMatch, hval, bitVal, AfterAo1, hbd], hno_bm0 _ (by simp [hne_bp])⟩
      | some lk =>
          rw [hh] at hvEq; dsimp at hvEq; subst hvEq
          have hmem : lk ∈ bitSlotList Φ b pol := List.mem_of_head? hh
          have ⟨hact, hb_eq, _⟩ := (mem_bitSlotList_iff Φ b pol lk).mp hmem
          have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.slot lk false) =
              slotVal Φ env' lk false := by
            simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, env']
          by_cases hsh : (lockActive Φ lk && (lockPol Φ lk != env' (.var (lockVar Φ lk)))) = true
          · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, hact]
          · right; right; rw [hcm, slotVal, if_neg hsh]
            refine ⟨?_, hno_bm0 _ (by simp)⟩
            simpa [AfterAo1, ← hb_eq] using hbd
    intro a haZ vB hvBL
    cases a with
    | wire w s =>
        cases s
        · cases haZ
        · simp only [qL] at hvBL
          -- Every wire `w` with `AfterAo1 Φ bp (.wire w true)` steps into `AfterAo1` or `BitDown1` or `top.goB`
          cases bp with
          | var i =>
              rcases haZ with ⟨j, rfl, hji⟩
              simp only [wireOut] at hvBL
              split_ifs at hvBL with h0 hq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                rcases hvBL with rfl | rfl
                · have hbd : BitDown1 Φ (.var i) (.lkE ⟨j.val - 1, by omega⟩) := by
                    simp [BitDown1]; omega
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp)⟩
                  simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal,
                    AfterAo1, hbd]
                · have hbd : BitDown1 Φ (.var i) (.var ⟨j.val - 1, by omega⟩) := by
                    simp [BitDown1]; omega
                  have hne : BitId.var ⟨j.val - 1, by omega⟩ ≠ .var i := fun h =>
                    not_bitDown1_self Φ (.var i) (h ▸ hbd)
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp [hne])⟩
                  simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal, hne,
                    AfterAo1, hbd]
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                have hbd : BitDown1 Φ (.var i) (.var ⟨j.val - 1, by omega⟩) := by
                  simp [BitDown1]; omega
                have hne : BitId.var ⟨j.val - 1, by omega⟩ ≠ .var i := fun h =>
                  not_bitDown1_self Φ (.var i) (h ▸ hbd)
                right; right
                refine ⟨?_, hno_bm0 _ (by simp [hne])⟩
                simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal, hne,
                  AfterAo1, hbd]
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                right; right
                exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, AfterAo1],
                  hno_bm0 _ (by simp)⟩
          | lkE i =>
              rcases haZ with ⟨j, rfl, hji⟩
              simp only [wireOut] at hvBL
              split_ifs at hvBL with h0 hq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                rcases hvBL with rfl | rfl
                · have hbd : BitDown1 Φ (.lkE i) (.lkE ⟨j.val - 1, by omega⟩) := by
                    simp [BitDown1]; omega
                  have hne : BitId.lkE ⟨j.val - 1, by omega⟩ ≠ .lkE i := fun h =>
                    not_bitDown1_self Φ (.lkE i) (h ▸ hbd)
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp [hne])⟩
                  simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal, hne,
                    AfterAo1, hbd]
                · have hbd : BitDown1 Φ (.lkE i) (.var ⟨j.val - 1, by omega⟩) := by
                    simp [BitDown1]; omega
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp)⟩
                  simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal,
                    AfterAo1, hbd]
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                have hbd : BitDown1 Φ (.lkE i) (.var ⟨j.val - 1, by omega⟩) := by
                  simp [BitDown1]; omega
                right; right
                refine ⟨?_, hno_bm0 _ (by simp)⟩
                simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal,
                  AfterAo1, hbd]
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                right; right
                exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, AfterAo1],
                  hno_bm0 _ (by simp)⟩
          | bar =>
              subst haZ
              simp only [wireOut] at hvBL
              split_ifs at hvBL with h0 hq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                rcases hvBL with rfl | rfl <;>
                · right; right
                  exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch,
                    bitVal, AfterAo1, BitDown1], hno_bm0 _ (by simp)⟩
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                right; right
                exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch,
                  bitVal, AfterAo1, BitDown1], hno_bm0 _ (by simp)⟩
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                right; right
                exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, AfterAo1],
                  hno_bm0 _ (by simp)⟩
          | lkC q =>
              have hw₀_eq : w₀ = .mg q := by
                simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, and_true] at hvB
                exact hvB
              subst hw₀_eq
              rcases haZ with ⟨l', rfl, hl'⟩ | ⟨c', rfl, hc'⟩ | ⟨q', rfl, hq'⟩
              · simp only [wireOut] at hvBL
                split_ifs at hvBL with h0
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  have hw_ne : WireId.mg ⟨q.1, ⟨l'.val - 1, by omega⟩⟩ ≠ .mg q := by
                    intro hEq
                    have := congrArg (fun | WireId.mg r => r.2.val | _ => 0) hEq
                    simp at this; omega
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao1, hf0_w₀, QCore.wire.injEq, hw_ne, reduceCtorEq,
                    and_true, false_and, or_self, ↓reduceIte, f0, postAmMatch, baseMatch, AfterAo1]
                  left; exact ⟨⟨l'.val - 1, by omega⟩, rfl, by simp; omega⟩
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao1, hf0_w₀, QCore.wire.injEq, reduceCtorEq,
                    and_true, false_and, or_self, ↓reduceIte, f0, postAmMatch, baseMatch, AfterAo1]
                  right; left; exact ⟨q.1.succ, rfl, by simp⟩
              · simp only [wireOut] at hvBL
                split_ifs at hvBL with hlt hpos
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  refine ⟨?_, hno_bm0 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao1, hf0_w₀, QCore.wire.injEq, reduceCtorEq,
                    and_true, false_and, or_self, ↓reduceIte, f0, postAmMatch, baseMatch, AfterAo1]
                  right; right; exact ⟨⟨⟨c'.val, hlt⟩, ⟨0, hpos⟩⟩, rfl, hc'⟩
                · simp at hvBL
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch,
                    bitVal, AfterAo1, BitDown1], hno_bm0 _ (by simp)⟩
              · rcases q' with ⟨c', l'⟩; simp only [wireOut] at hvBL
                split_ifs at hvBL with hlt
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                  rcases hvBL with rfl | rfl
                  · have hne : BitId.lkC ⟨c', l'⟩ ≠ .lkC q := by
                      intro hEq; cases hEq; omega
                    right; right
                    exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch,
                      bitVal, hne, AfterAo1, BitDown1, hq'], hno_bm0 _ (by simp [hne])⟩
                  · right; right
                    refine ⟨?_, hno_bm0 _ (by simp)⟩
                    simp only [coreMoveFun, hf0_ao1, hf0_w₀, QCore.wire.injEq, reduceCtorEq,
                      and_true, false_and, or_self, ↓reduceIte, f0, postAmMatch, baseMatch, AfterAo1]
                    right; right; exact ⟨⟨c', ⟨l'.val + 1, hlt⟩⟩, rfl, hq'⟩
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  have hne : BitId.lkC ⟨c', l'⟩ ≠ .lkC q := by
                    intro hEq; cases hEq; omega
                  right; right
                  exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch,
                    bitVal, hne, AfterAo1, BitDown1, hq'], hno_bm0 _ (by simp [hne])⟩
    | bit b x =>
        rcases haZ with ⟨hbd, hx⟩
        have hne_bp : b ≠ bp := fun hEq => not_bitDown1_self Φ bp (hEq ▸ hbd)
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          right; right
          refine ⟨?_, hno_bm0 _ (by simp [hne_bp])⟩
          have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit b .bsw) =
              .bit b (if env' b then .a1 else .a0) := by
            simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal, hne_bp, env']
          rw [hcm]; cases env' b <;> exact ⟨hbd, by simp⟩
        · simp only [qL, List.mem_singleton] at hvBL
          exact hcheck_bit_chain b false hbd vB hvBL
        · simp only [qL, List.mem_singleton] at hvBL
          exact hcheck_bit_chain b true hbd vB hvBL
        · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          left; left
          have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit b .bm1) =
              baseMatch Φ env' (.bit b .bm1) := by
            simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
          rw [hcm]; exact baseMatch_bm1_mem_H Φ env' b
        · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          left; left
          have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit b .bm0) =
              baseMatch Φ env' (.bit b .bm0) := by
            simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
          rw [hcm]; exact baseMatch_bm0_mem_H Φ env' b
    | slot lk s =>
        cases s
        · cases haZ
        · simp only [qL] at hvBL
          split_ifs at hvBL with hact
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
            rcases hvBL with rfl | rfl
            · simp only [slotNext]
              cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
              | none =>
                  dsimp only
                  have hne_bp : BitId.var (lockVar Φ lk) ≠ bp := fun hEq =>
                    not_bitDown1_self Φ bp (hEq ▸ haZ)
                  cases hpol : lockPol Φ lk <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit (.var (lockVar Φ lk)) .b0) =
                        baseMatch Φ env' (.bit (.var (lockVar Φ lk)) .b0) := by
                      simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
                    cases hval : env' (.var (lockVar Φ lk))
                    · right; right; rw [hcm]; exact ⟨by simpa [baseMatch, hval, bitVal, AfterAo1] using haZ, hno_bm0 _ (by simp [hne_bp])⟩
                    · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
                  · have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit (.var (lockVar Φ lk)) .b1) =
                        baseMatch Φ env' (.bit (.var (lockVar Φ lk)) .b1) := by
                      simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, hne_bp, env']
                    cases hval : env' (.var (lockVar Φ lk))
                    · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
                    · right; right; rw [hcm]; exact ⟨by simpa [baseMatch, hval, bitVal, AfterAo1] using haZ, hno_bm0 _ (by simp [hne_bp])⟩
              | some lk' =>
                  dsimp only
                  have hmem' := nextIn_mem_right hn
                  have ⟨hact', hv', _⟩ :=
                    (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
                  have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.slot lk' false) =
                      slotVal Φ env' lk' false := by
                    simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, env']
                  by_cases hsh : (lockActive Φ lk' && (lockPol Φ lk' != env' (.var (lockVar Φ lk')))) = true
                  · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, hact']
                  · right; right; rw [hcm, slotVal, if_neg hsh]
                    exact ⟨by simpa [AfterAo1, hv'] using haZ, hno_bm0 _ (by simp)⟩
            · have hbd' : BitDown1 Φ bp (lockBit lk) := bitDown1_lockBit haZ
              have hne_bp : lockBit lk ≠ bp := fun hEq => not_bitDown1_self Φ bp (hEq ▸ hbd')
              right; right
              refine ⟨?_, hno_bm0 _ (by simp [hne_bp])⟩
              have hcm : coreMoveFun f0 (.bit bp .ao1) (.wire w₀ false) (.bit (lockBit lk) .bsw) =
                  .bit (lockBit lk) (if env' (lockBit lk) then .a1 else .a0) := by
                simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, bitVal, hne_bp, env']
              rw [hcm]; cases env' (lockBit lk) <;> exact ⟨hbd', by simp⟩
          · cases hvBL
    | top t =>
        cases t <;> (try cases haZ)
        · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          right; right
          exact ⟨by simp [coreMoveFun, hf0_ao1, hf0_w₀, f0, postAmMatch, baseMatch, AfterAo1],
            hno_bm0 _ (by simp)⟩
        · simp [qL] at hvBL

/-- Bits strictly downstream of `bp.retA` (for `postAm(bp, true)` bad exit `ao0 → retB`). -/
def BitDown0 (Φ : QBF) : BitId Φ → BitId Φ → Prop
  | .var i,  .var v => i.val < v.val
  | .var _,  .lkE _ => True
  | .var _,  .lkC _ => True
  | .var _,  .bar   => True
  | .lkE i,  b      => b ≠ .lkE i
  | .lkC q,  b      => b ≠ .lkC q
  | .bar,    _      => False

theorem not_bitDown0_self (Φ : QBF) (bp : BitId Φ) : ¬ BitDown0 Φ bp bp := by
  cases bp <;> simp [BitDown0]

/-- Static A-side zone downstream of `bp.retA` (for `postAm(bp, true)` bad exit). -/
def AfterAo0 (Φ : QBF) (bp : BitId Φ) : QCore Φ → Prop
  | .bit b .retA => b = bp
  | .bit b x =>
      BitDown0 Φ bp b ∧ (x = .goA ∨ x = .a0 ∨ x = .a1 ∨ x = .e0 ∨ x = .e1)
  | .wire w true =>
      match bp with
      | .var i =>
          (∃ j : Fin (Φ.qprefix.length + 1), w = .ent j ∧ i.val < j.val) ∨
          (∃ c : Fin (Φ.clauses.length + 1), w = .cl c) ∨
          (∃ q : LitId Φ, w = .sp q)
      | _ => False
  | .slot lk true => BitDown0 Φ bp (.var (lockVar Φ lk))
  | _ => False

/-- Entry 2: bad `1 → 0` exit (`bp.ao0 → bp.retB`) enters `FrozenBInv`. -/
theorem enter_frozen_ao0 {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) :
    FrozenBInv Φ (coreMoveFun (postAmMatch env bp true) (.bit bp .ao0) (.bit bp .retB)) := by
  set f0 := postAmMatch env bp true
  set env' := Function.update env bp false
  have hf0_ao0 : f0 (.bit bp .ao0) = .bit bp .ao0 := by simp [f0, postAmMatch]
  have hf0_retB : f0 (.bit bp .retB) = .bit bp .retA := by
    simp [f0, postAmMatch, baseMatch, bitVal]
  have hinv' : Function.Involutive (coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB)) :=
    coreMoveFun_involutive (postAmMatch_involutive env bp true) (by simp) (by change f0 _ ≠ _; rw [hf0_ao0]; simp)
  have hsr' : SideRespect Φ (coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB)) :=
    coreMoveFun_sideRespect (postAmMatch_sideRespect env bp true) (by simp [qSide, bitSide])
  refine ⟨hinv', hsr', .bit bp .bo1, AfterAo0 Φ bp, rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · -- Unique B-side single is `bp.bo1`
    intro x hxB
    unfold coreMoveFun
    rw [hf0_ao0, hf0_retB]
    split_ifs with h1 h2 h3
    · subst h1; simp [qSide, bitSide] at hxB
    · subst h2; simp
    · rcases h3 with rfl | rfl <;> simp [qSide, bitSide] at hxB
    · rw [postAmMatch_fixed_iff]; simp only [↓reduceIte, h1, or_false]
  · -- `bp.bo1` is blocked at `bp.ao1` (`f' (bp.ao1) = bp.bm1 ∈ qH`)
    intro w hwL
    simp only [qL, List.mem_singleton] at hwL; subst hwL
    left; simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, qH]
  · -- Unique A-side single is `bp.retA ∈ AfterAo0`
    intro x hxA hxs
    unfold coreMoveFun at hxs
    rw [hf0_ao0, hf0_retB] at hxs
    split_ifs at hxs with h1 h2 h3
    · subst h1; simp at hxs
    · subst h2; simp [qSide, bitSide] at hxA
    · rcases h3 with rfl | rfl
      · exact absurd rfl h1
      · exact rfl
    · rw [postAmMatch_fixed_iff] at hxs
      simp only [↓reduceIte] at hxs
      rcases hxs with rfl | rfl
      · simp [qSide, bitSide] at hxA
      · exact absurd rfl h1
  · -- Every `a ∈ AfterAo0` is A-side and `∉ qL (bp.bo1) = [bp.ao1]`
    intro a haZ
    cases a with
    | wire w s => cases s <;> [cases haZ; exact ⟨rfl, by simp [qL]⟩]
    | slot lk s => cases s <;> [cases haZ; exact ⟨rfl, by simp [qL]⟩]
    | top t => cases haZ
    | bit b x =>
        cases x with
        | retA => exact ⟨rfl, by simp [qL]⟩
        | goA | a0 | a1 | e0 | e1 =>
            rcases haZ with ⟨hd, _⟩
            have hne : b ≠ bp := fun hEq => not_bitDown0_self Φ bp (hEq ▸ hd)
            exact ⟨rfl, by simp [qL, hne]⟩
        | _ => simp [AfterAo0] at haZ
  · -- Closure of `AfterAo0 Φ bp` under outgoing edges `a → vB`
    have hno_bm1 : ∀ vB : QCore Φ, vB ≠ .bit bp .bm1 →
        ∀ w ∈ qL Φ (.bit bp .bo1), coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) w ≠ vB := by
      intro vB hne w hwL
      simp only [qL, List.mem_singleton] at hwL; subst hwL
      simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne.symm]
    have hcheck_bit_chain : ∀ (b : BitId Φ) (pol : Bool), BitDown0 Φ bp b →
        ∀ vB : QCore Φ, vB = chainHead Φ b pol →
        EdgeBlocked Φ (coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB))
          (.bit b (if pol then .a1 else .a0)) vB ∨
        coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) vB = vB ∨
        (AfterAo0 Φ bp (coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) vB) ∧
         ∀ w ∈ qL Φ (.bit bp .bo1), coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) w ≠ vB) := by
      intro b pol hbd vB hvEq
      have hne_bp : b ≠ bp := fun hEq => not_bitDown0_self Φ bp (hEq ▸ hbd)
      rw [chainHead_eq_bitSlotList] at hvEq
      cases hh : (bitSlotList Φ b pol).head? with
      | none =>
          rw [hh] at hvEq; subst hvEq
          cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit b .b0) =
                baseMatch Φ env' (.bit b .b0) := by
              simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
            cases hval : env' b
            · right; right; rw [hcm]; exact ⟨by simp [baseMatch, hval, bitVal, AfterAo0, hbd], hno_bm1 _ (by simp [hne_bp])⟩
            · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
          · have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit b .b1) =
                baseMatch Φ env' (.bit b .b1) := by
              simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
            cases hval : env' b
            · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
            · right; right; rw [hcm]; exact ⟨by simp [baseMatch, hval, bitVal, AfterAo0, hbd], hno_bm1 _ (by simp [hne_bp])⟩
      | some lk =>
          rw [hh] at hvEq; dsimp at hvEq; subst hvEq
          have hmem : lk ∈ bitSlotList Φ b pol := List.mem_of_head? hh
          have ⟨hact, hb_eq, _⟩ := (mem_bitSlotList_iff Φ b pol lk).mp hmem
          have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.slot lk false) =
              slotVal Φ env' lk false := by
            simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, env']
          by_cases hsh : (lockActive Φ lk && (lockPol Φ lk != env' (.var (lockVar Φ lk)))) = true
          · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, hact]
          · right; right; rw [hcm, slotVal, if_neg hsh]
            refine ⟨?_, hno_bm1 _ (by simp)⟩
            simpa [AfterAo0, ← hb_eq] using hbd
    intro a haZ vB hvBL
    cases a with
    | top t => cases haZ
    | wire w s =>
        cases s
        · cases haZ
        · cases bp with
          | lkE _ | lkC _ | bar => cases haZ
          | var i =>
              simp only [qL] at hvBL
              rcases haZ with ⟨j, rfl, hji⟩ | ⟨c, rfl⟩ | ⟨q, rfl⟩
              · simp only [wireOut] at hvBL
                split_ifs at hvBL with hlt hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                  rcases hvBL with rfl | rfl
                  · right; right
                    refine ⟨?_, hno_bm1 _ (by simp)⟩
                    simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                      f0, postAmMatch, baseMatch, AfterAo0]
                    left; exact ⟨⟨j.val + 1, by omega⟩, rfl, by simp; omega⟩
                  · have hne : BitId.var ⟨j.val, hlt⟩ ≠ .var i := by
                      intro h
                      have := congrArg (fun | BitId.var v => v.val | _ => 0) h
                      simp at this; omega
                    right; right
                    exact ⟨by simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch,
                      bitVal, hne, AfterAo0, BitDown0, hji], hno_bm1 _ (by simp [hne])⟩
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  refine ⟨?_, hno_bm1 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                    f0, postAmMatch, baseMatch, AfterAo0]
                  left; exact ⟨⟨j.val + 1, by omega⟩, rfl, by simp; omega⟩
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  refine ⟨?_, hno_bm1 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                    f0, postAmMatch, baseMatch, AfterAo0]
                  right; left; exact ⟨0, rfl⟩
              · simp only [wireOut] at hvBL
                split_ifs at hvBL with hlt hpos
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  refine ⟨?_, hno_bm1 _ (by simp)⟩
                  simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                    f0, postAmMatch, baseMatch, AfterAo0]
                  right; right; exact ⟨⟨⟨c.val, hlt⟩, ⟨0, hpos⟩⟩, rfl⟩
                · simp at hvBL
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  exact ⟨by simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch,
                    bitVal, AfterAo0, BitDown0], hno_bm1 _ (by simp)⟩
              · rcases q with ⟨c, l⟩; simp only [wireOut] at hvBL
                split_ifs at hvBL with hlt
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
                  rcases hvBL with rfl | rfl
                  · right; right
                    exact ⟨by simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch,
                      bitVal, AfterAo0, BitDown0], hno_bm1 _ (by simp)⟩
                  · right; right
                    refine ⟨?_, hno_bm1 _ (by simp)⟩
                    simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                      f0, postAmMatch, baseMatch, AfterAo0]
                    right; right; exact ⟨⟨c, ⟨l.val + 1, hlt⟩⟩, rfl⟩
                · simp only [List.mem_singleton] at hvBL; subst hvBL
                  right; right
                  exact ⟨by simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch,
                    bitVal, AfterAo0, BitDown0], hno_bm1 _ (by simp)⟩
    | bit b x =>
        cases x with
        | retA =>
          cases haZ
          simp only [qL] at hvBL
          cases bp with
          | var i =>
              simp only [bitRetOut, List.mem_singleton] at hvBL; subst hvBL
              right; right
              refine ⟨?_, hno_bm1 _ (by simp)⟩
              simp only [coreMoveFun, hf0_ao0, hf0_retB, reduceCtorEq, or_self, ↓reduceIte,
                f0, postAmMatch, baseMatch, AfterAo0]
              left; exact ⟨i.succ, rfl, by simp⟩
          | lkE i =>
              simp only [bitRetOut] at hvBL; split_ifs at hvBL with hex
              · simp only [List.mem_singleton] at hvBL; subst hvBL
                have hcm : coreMoveFun f0 (.bit (.lkE i) .ao0) (.bit (.lkE i) .retB)
                    (.slot (Sum.inl i) false) = slotVal Φ env' (Sum.inl i) false := by
                  simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, env']
                by_cases hsh : (lockActive Φ (Sum.inl i) &&
                    (lockPol Φ (Sum.inl i) != env' (.var (lockVar Φ (Sum.inl i))))) = true
                · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, lockActive, hex]
                · right; right; rw [hcm, slotVal, if_neg hsh]
                  exact ⟨by simp [AfterAo0, BitDown0], hno_bm1 _ (by simp)⟩
              · simp at hvBL
          | lkC q =>
              simp only [bitRetOut, List.mem_singleton] at hvBL; subst hvBL
              have hcm : coreMoveFun f0 (.bit (.lkC q) .ao0) (.bit (.lkC q) .retB)
                  (.slot (Sum.inr q) false) = slotVal Φ env' (Sum.inr q) false := by
                simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, env']
              by_cases hsh : (lockActive Φ (Sum.inr q) &&
                  (lockPol Φ (Sum.inr q) != env' (.var (lockVar Φ (Sum.inr q))))) = true
              · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, lockActive]
              · right; right; rw [hcm, slotVal, if_neg hsh]
                exact ⟨by simp [AfterAo0, BitDown0], hno_bm1 _ (by simp)⟩
          | bar =>
              simp only [bitRetOut, List.mem_singleton] at hvBL; subst hvBL
              left; right
              simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, bitVal,
                Function.update_self, qH, qL, bitBswIn, idxOfDec]
        | goA =>
          rcases haZ with ⟨hbd, _⟩
          have hne_bp : b ≠ bp := fun hEq => not_bitDown0_self Φ bp (hEq ▸ hbd)
          simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          right; right
          refine ⟨?_, hno_bm1 _ (by simp [hne_bp])⟩
          have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit b .bsw) =
              .bit b (if env' b then .a1 else .a0) := by
            simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, bitVal, hne_bp, env']
          rw [hcm]; cases env' b <;> exact ⟨hbd, by simp⟩
        | a0 =>
          rcases haZ with ⟨hbd, _⟩
          simp only [qL, List.mem_singleton] at hvBL
          exact hcheck_bit_chain b false hbd vB hvBL
        | a1 =>
          rcases haZ with ⟨hbd, _⟩
          simp only [qL, List.mem_singleton] at hvBL
          exact hcheck_bit_chain b true hbd vB hvBL
        | e0 =>
          rcases haZ with ⟨hbd, _⟩
          have hne_bp : b ≠ bp := fun hEq => not_bitDown0_self Φ bp (hEq ▸ hbd)
          simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          left; left
          have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit b .bm1) =
              baseMatch Φ env' (.bit b .bm1) := by
            simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
          rw [hcm]; exact baseMatch_bm1_mem_H Φ env' b
        | e1 =>
          rcases haZ with ⟨hbd, _⟩
          have hne_bp : b ≠ bp := fun hEq => not_bitDown0_self Φ bp (hEq ▸ hbd)
          simp only [qL, List.mem_singleton] at hvBL; subst hvBL
          left; left
          have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit b .bm0) =
              baseMatch Φ env' (.bit b .bm0) := by
            simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
          rw [hcm]; exact baseMatch_bm0_mem_H Φ env' b
        | _ => simp [AfterAo0] at haZ
    | slot lk s =>
        cases s
        · cases haZ
        · simp only [qL] at hvBL
          split_ifs at hvBL with hact
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hvBL
            rcases hvBL with rfl | rfl
            · simp only [slotNext]
              cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
              | none =>
                  dsimp only
                  have hne_bp : BitId.var (lockVar Φ lk) ≠ bp := fun hEq =>
                    not_bitDown0_self Φ bp (hEq ▸ haZ)
                  cases hpol : lockPol Φ lk <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit (.var (lockVar Φ lk)) .b0) =
                        baseMatch Φ env' (.bit (.var (lockVar Φ lk)) .b0) := by
                      simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
                    cases hval : env' (.var (lockVar Φ lk))
                    · right; right; rw [hcm]; exact ⟨by simpa [baseMatch, hval, bitVal, AfterAo0] using haZ, hno_bm1 _ (by simp [hne_bp])⟩
                    · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
                  · have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit (.var (lockVar Φ lk)) .b1) =
                        baseMatch Φ env' (.bit (.var (lockVar Φ lk)) .b1) := by
                      simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, hne_bp, env']
                    cases hval : env' (.var (lockVar Φ lk))
                    · left; left; rw [hcm]; simp [baseMatch, hval, bitVal, qH]
                    · right; right; rw [hcm]; exact ⟨by simpa [baseMatch, hval, bitVal, AfterAo0] using haZ, hno_bm1 _ (by simp [hne_bp])⟩
              | some lk' =>
                  dsimp only
                  have hmem' := nextIn_mem_right hn
                  have ⟨hact', hv', _⟩ :=
                    (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
                  have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.slot lk' false) =
                      slotVal Φ env' lk' false := by
                    simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, env']
                  by_cases hsh : (lockActive Φ lk' && (lockPol Φ lk' != env' (.var (lockVar Φ lk')))) = true
                  · left; left; rw [hcm, slotVal, if_pos hsh]; simp [qH, hact']
                  · right; right; rw [hcm, slotVal, if_neg hsh]
                    exact ⟨by simpa [AfterAo0, hv'] using haZ, hno_bm1 _ (by simp)⟩
            · by_cases hlk_bp : lockBit lk = bp
              · -- `slot lk true → bp.bsw` is `2×2`-blocked because `env' bp = false`, so `bp.bsw ↔ bp.a0`.
                left; right
                have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit (lockBit lk) .bsw) =
                    .bit (lockBit lk) .a0 := by
                  rw [hlk_bp]
                  simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, bitVal,
                    Function.update_self]
                have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
                  cases lk with
                  | inl v => simp [lockBit, bitBswIn, lockActive] at hact ⊢; exact hact
                  | inr q => simp [lockBit, bitBswIn]
                rw [hcm]; simp [qH, qL, hbsw, idxOfDec]
              · have hbd' : BitDown0 Φ bp (lockBit lk) := by
                  cases bp <;> cases lk <;>
                    simp [AfterAo0, BitDown0, lockBit] at haZ hlk_bp ⊢ <;> exact hlk_bp
                right; right
                refine ⟨?_, hno_bm1 _ (by simp [hlk_bp])⟩
                have hcm : coreMoveFun f0 (.bit bp .ao0) (.bit bp .retB) (.bit (lockBit lk) .bsw) =
                    .bit (lockBit lk) (if env' (lockBit lk) then .a1 else .a0) := by
                  simp [coreMoveFun, hf0_ao0, hf0_retB, f0, postAmMatch, baseMatch, bitVal, hlk_bp, env']
                rw [hcm]; cases env' (lockBit lk) <;> exact ⟨hbd', by simp⟩
          · cases hvBL

/-- Entry 3: dead branch `bm1 → am` during a `1 → 0` flip of `bp` (with `uA` anywhere on chain `1`
of `bp`, i.e., `a1`, `slot lk true` on chain `1`, or `e1`) enters `FrozenBInv`. -/
theorem enter_frozen_dead10 {Φ : QBF} {f : QCore Φ → QCore Φ} (bp : BitId Φ)
    (hActive : (bitAo1Out Φ bp).length = 1)
    (hinv : Function.Involutive f) (hsr : SideRespect Φ f)
    (huB : ∀ x, qSide Φ x = false → (f x = x ↔ x = .bit bp .bo1))
    (huA : ∀ x, qSide Φ x = true → f x = x →
      x = .bit bp .a1 ∨ x = .bit bp .e1 ∨ ∃ lk ∈ bitSlotList Φ bp true, x = .slot lk true)
    (hao1 : f (.bit bp .ao1) = .bit bp .bm0)
    (hbm0 : f (.bit bp .bm0) = .bit bp .ao1)
    (hchain1_b1 : f (.bit bp .b1) = .bit bp .e1 ∨ f (.bit bp .b1) = chainTail Φ bp true)
    (hchain1_slot : ∀ lk ∈ bitSlotList Φ bp true,
      (f (.slot lk false) = .slot lk true ∨ f (.slot lk false) = slotPrev Φ lk) ∧
      f (.bit (lockBit lk) .bsw) = .bit (lockBit lk) .a0) :
    FrozenBInv Φ f := by
  let Z : QCore Φ → Prop := fun x =>
    x = .bit bp .a1 ∨ x = .bit bp .e1 ∨ ∃ lk ∈ bitSlotList Φ bp true, x = .slot lk true
  refine ⟨hinv, hsr, .bit bp .bo1, Z, rfl, by simp, huB, ?_, huA, ?_, ?_⟩
  · -- `bp.bo1 → bp.ao1` is `2×2`-blocked because `f (bp.ao1) = bp.bm0` (`idx 0` of `qL ao1`)
    intro w hwL
    simp only [qL, List.mem_singleton] at hwL; subst hwL
    right; rw [hao1]
    simp [qH, qL, hActive, idxOfDec]
  · intro a haZ
    rcases haZ with rfl | rfl | ⟨lk, _, rfl⟩ <;> exact ⟨rfl, by simp [qL]⟩
  · intro a haZ vB hvBL
    have hno_bm0 : ∀ vB : QCore Φ, vB ≠ .bit bp .bm0 →
        ∀ w ∈ qL Φ (.bit bp .bo1), f w ≠ vB := by
      intro vB hne w hwL
      simp only [qL, List.mem_singleton] at hwL; subst hwL
      rw [hao1]; exact hne.symm
    rcases haZ with rfl | rfl | ⟨lk, hlk_mem, rfl⟩
    · simp only [qL, List.mem_singleton] at hvBL
      rw [chainHead_eq_bitSlotList] at hvBL
      cases hh : (bitSlotList Φ bp true).head? with
      | none =>
          rw [hh] at hvBL; simp only [↓reduceIte] at hvBL; subst hvBL
          rcases hchain1_b1 with h1 | h2
          · right; right; exact ⟨Or.inr (Or.inl h1), hno_bm0 _ (by simp)⟩
          · left; left; rw [h2]; simp [qH]
      | some lk =>
          rw [hh] at hvBL; dsimp only at hvBL; subst hvBL
          have hmem : lk ∈ bitSlotList Φ bp true := List.mem_of_head? hh
          have ⟨hact, _, _⟩ := (mem_bitSlotList_iff Φ bp true lk).mp hmem
          rcases (hchain1_slot lk hmem).1 with h1 | h2
          · right; right; exact ⟨Or.inr (Or.inr ⟨lk, hmem, h1⟩), hno_bm0 _ (by simp)⟩
          · left; left; rw [h2]; simp [qH, hact]
    · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
      left; left; rw [hbm0]; simp [qH]
    · have ⟨hact, hb_eq, hpol⟩ := (mem_bitSlotList_iff Φ bp true lk).mp hlk_mem
      simp only [qL, hact, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvBL
      rcases hvBL with rfl | rfl
      · unfold slotNext
        cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
        | none =>
            have hEq : QCore.bit (.var (lockVar Φ lk)) (if lockPol Φ lk then .b1 else .b0) =
                .bit bp .b1 := by rw [← hb_eq, hpol]; rfl
            rw [hEq]
            rcases hchain1_b1 with h1 | h2
            · right; right; exact ⟨Or.inr (Or.inl h1), hno_bm0 _ (by simp)⟩
            · left; left; rw [h2]; simp [qH]
        | some lk' =>
            have hmem' := nextIn_mem_right hn
            have ⟨hact', hv', hp'⟩ :=
              (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
            have hmem_b' : lk' ∈ bitSlotList Φ bp true :=
              (mem_bitSlotList_iff Φ bp true lk').mpr ⟨hact', hb_eq.trans (by rw [hv']), hp'.trans hpol⟩
            rcases (hchain1_slot lk' hmem_b').1 with h1 | h2
            · right; right; exact ⟨Or.inr (Or.inr ⟨lk', hmem_b', h1⟩), hno_bm0 _ (by simp)⟩
            · left; left; rw [h2]; simp [qH, hact']
      · left; right
        rw [(hchain1_slot lk hlk_mem).2]
        have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
          cases lk with
          | inl v => simp [lockBit, bitBswIn, lockActive] at hact ⊢; exact hact
          | inr q => simp [lockBit, bitBswIn]
        simp [qH, qL, hbsw, idxOfDec]

/-- Entry 4: dead branch `bm0 → am` during a `0 → 1` flip of `bp` (with `uA` anywhere on chain `0`
of `bp`, i.e., `a0`, `slot lk true` on chain `0`, or `e0`) enters `FrozenBInv`. -/
theorem enter_frozen_dead01 {Φ : QBF} {f : QCore Φ → QCore Φ} (bp : BitId Φ)
    (hinv : Function.Involutive f) (hsr : SideRespect Φ f)
    (huB : ∀ x, qSide Φ x = false → (f x = x ↔ x = .bit bp .bo0))
    (huA : ∀ x, qSide Φ x = true → f x = x →
      x = .bit bp .a0 ∨ x = .bit bp .e0 ∨ ∃ lk ∈ bitSlotList Φ bp false, x = .slot lk true)
    (hao0 : f (.bit bp .ao0) = .bit bp .bm1)
    (hbm1 : f (.bit bp .bm1) = .bit bp .ao0)
    (hchain0_b0 : f (.bit bp .b0) = .bit bp .e0 ∨ f (.bit bp .b0) = chainTail Φ bp false)
    (hchain0_slot : ∀ lk ∈ bitSlotList Φ bp false,
      (f (.slot lk false) = .slot lk true ∨ f (.slot lk false) = slotPrev Φ lk) ∧
      f (.bit (lockBit lk) .bsw) = .bit (lockBit lk) .a0) :
    FrozenBInv Φ f := by
  let Z : QCore Φ → Prop := fun x =>
    x = .bit bp .a0 ∨ x = .bit bp .e0 ∨ ∃ lk ∈ bitSlotList Φ bp false, x = .slot lk true
  refine ⟨hinv, hsr, .bit bp .bo0, Z, rfl, by simp, huB, ?_, huA, ?_, ?_⟩
  · -- `bp.bo0 → bp.ao0` is `2×2`-blocked because `f (bp.ao0) = bp.bm1` (`idx 0` of `qL ao0`)
    intro w hwL
    simp only [qL, List.mem_singleton] at hwL; subst hwL
    right; rw [hao0]
    simp [qH, qL, idxOfDec]
  · intro a haZ
    rcases haZ with rfl | rfl | ⟨lk, _, rfl⟩ <;> exact ⟨rfl, by simp [qL]⟩
  · intro a haZ vB hvBL
    have hno_bm1 : ∀ vB : QCore Φ, vB ≠ .bit bp .bm1 →
        ∀ w ∈ qL Φ (.bit bp .bo0), f w ≠ vB := by
      intro vB hne w hwL
      simp only [qL, List.mem_singleton] at hwL; subst hwL
      rw [hao0]; exact hne.symm
    rcases haZ with rfl | rfl | ⟨lk, hlk_mem, rfl⟩
    · simp only [qL, List.mem_singleton] at hvBL
      rw [chainHead_eq_bitSlotList] at hvBL
      cases hh : (bitSlotList Φ bp false).head? with
      | none =>
          rw [hh] at hvBL; simp only [Bool.false_eq_true, ↓reduceIte] at hvBL; subst hvBL
          rcases hchain0_b0 with h1 | h2
          · right; right; exact ⟨Or.inr (Or.inl h1), hno_bm1 _ (by simp)⟩
          · left; left; rw [h2]; simp [qH]
      | some lk =>
          rw [hh] at hvBL; dsimp only at hvBL; subst hvBL
          have hmem : lk ∈ bitSlotList Φ bp false := List.mem_of_head? hh
          have ⟨hact, _, _⟩ := (mem_bitSlotList_iff Φ bp false lk).mp hmem
          rcases (hchain0_slot lk hmem).1 with h1 | h2
          · right; right; exact ⟨Or.inr (Or.inr ⟨lk, hmem, h1⟩), hno_bm1 _ (by simp)⟩
          · left; left; rw [h2]; simp [qH, hact]
    · simp only [qL, List.mem_singleton] at hvBL; subst hvBL
      left; left; rw [hbm1]; simp [qH]
    · have ⟨hact, hb_eq, hpol⟩ := (mem_bitSlotList_iff Φ bp false lk).mp hlk_mem
      simp only [qL, hact, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvBL
      rcases hvBL with rfl | rfl
      · unfold slotNext
        cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
        | none =>
            have hEq : QCore.bit (.var (lockVar Φ lk)) (if lockPol Φ lk then .b1 else .b0) =
                .bit bp .b0 := by rw [← hb_eq, hpol]; rfl
            rw [hEq]
            rcases hchain0_b0 with h1 | h2
            · right; right; exact ⟨Or.inr (Or.inl h1), hno_bm1 _ (by simp)⟩
            · left; left; rw [h2]; simp [qH]
        | some lk' =>
            have hmem' := nextIn_mem_right hn
            have ⟨hact', hv', hp'⟩ :=
              (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
            have hmem_b' : lk' ∈ bitSlotList Φ bp false :=
              (mem_bitSlotList_iff Φ bp false lk').mpr ⟨hact', hb_eq.trans (by rw [hv']), hp'.trans hpol⟩
            rcases (hchain0_slot lk' hmem_b').1 with h1 | h2
            · right; right; exact ⟨Or.inr (Or.inr ⟨lk', hmem_b', h1⟩), hno_bm1 _ (by simp)⟩
            · left; left; rw [h2]; simp [qH, hact']
      · left; right
        rw [(hchain0_slot lk hlk_mem).2]
        have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
          cases lk with
          | inl v => simp [lockBit, bitBswIn, lockActive] at hact ⊢; exact hact
          | inr q => simp [lockBit, bitBswIn]
        simp [qH, qL, hbsw, idxOfDec]

end Roommates.Convergence.ReachTargetBip
