import Convergence.ReachTargetBipFrozen

/-!
# Bipartite `k`-Stability Target Reachability: Bit-Flip Invariant (`FlipInvRaw`)

Defines the local bit-flip states (`flipMidFun`, `flipAmFun`, `postAmMatch`) packaged as
`FlipInvRaw` for a single bit `bp` flipping from `old` to `!old`, proves involutivity,
`SideRespect`, unique singles, and step closure (`flipInvRaw_step`) into `FlipInvRaw`,
`ChainTrap`, `FrozenBInv`, `NoSingleB`, or clean exit to the updated `baseMatch` with
`bitBo old` and `bitAo old` unpaired.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates.Convergence.ReachQBF

-- Section 1: `FlipAStage`, `FlipBStage`, `flipMidFun`, `flipAmFun`

private def decLockMem {Φ : QBF} (lk : LockId Φ) : (l : List (LockId Φ)) → Decidable (lk ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : QCore.slot lk false = QCore.slot x false then
        isTrue (by have h' : lk = x := by cases h; rfl
                   simp [h'])
      else match decLockMem lk xs with
        | isTrue hmem => isTrue (by simp [hmem])
        | isFalse hmem =>
            isFalse (by
              intro hm; rcases List.mem_cons.mp hm with rfl | hxs
              · exact h rfl
              · exact hmem hxs)

private instance {Φ : QBF} (lk : LockId Φ) (l : List (LockId Φ)) : Decidable (lk ∈ l) :=
  decLockMem lk l

def bitA (pol : Bool) : BitV := if pol then .a1 else .a0
def bitB (pol : Bool) : BitV := if pol then .b1 else .b0
def bitE (pol : Bool) : BitV := if pol then .e1 else .e0
def bitBm (pol : Bool) : BitV := if pol then .bm1 else .bm0
def bitBo (pol : Bool) : BitV := if pol then .bo1 else .bo0
def bitAo (pol : Bool) : BitV := if pol then .ao1 else .ao0

/-- A-side wave progress along `chain old` of bit `bp`. -/
inductive FlipAStage (Φ : QBF) (bp : BitId Φ) (old : Bool) where
  | shiftPre (pre suf : List (LockId Φ)) (hsplit : bitSlotList Φ bp old = pre ++ suf)
  | atE

/-- B-side wave progress along `chain (!old)` and central core of bit `bp`. -/
inductive FlipBStage (Φ : QBF) (bp : BitId Φ) (old : Bool) where
  | atBsw
  | unshiftPre (pre suf : List (LockId Φ)) (hsplit : bitSlotList Φ bp (!old) = pre ++ suf)
  | atBmOld
  | atBmNew
  | atBoOld

/-- Unique A-side single of `flipMidFun`. -/
def flipMidUA {Φ : QBF} (bp : BitId Φ) (old : Bool) : FlipAStage Φ bp old → QCore Φ
  | .shiftPre pre _ _ =>
      match pre.getLast? with
      | none => .bit bp (bitA old)
      | some t => .slot t true
  | .atE => .bit bp (bitE old)

/-- Unique B-side single of `flipMidFun`. -/
def flipMidUB {Φ : QBF} (bp : BitId Φ) (old : Bool) : FlipBStage Φ bp old → QCore Φ
  | .atBsw => .bit bp .bsw
  | .unshiftPre _ suf _ =>
      match suf.head? with
      | none => .bit bp (bitB (!old))
      | some lk => .slot lk false
  | .atBmOld => .bit bp (bitBm old)
  | .atBmNew => .bit bp (bitBm (!old))
  | .atBoOld => .bit bp (bitBo old)

theorem qSide_flipMidUA {Φ : QBF} (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) :
    qSide Φ (flipMidUA bp old stA) = true := by
  cases stA with
  | shiftPre pre suf _ =>
      simp only [flipMidUA]
      cases pre.getLast? with
      | none => cases old <;> rfl
      | some t => rfl
  | atE => cases old <;> rfl

theorem qSide_flipMidUB {Φ : QBF} (bp : BitId Φ) (old : Bool) (stB : FlipBStage Φ bp old) :
    qSide Φ (flipMidUB bp old stB) = false := by
  cases stB with
  | unshiftPre pre suf _ =>
      simp only [flipMidUB]
      cases suf.head? with
      | none => cases old <;> rfl
      | some lk => rfl
  | atBsw | atBmOld | atBmNew | atBoOld => cases old <;> rfl

/-- Value of `flipMidFun` on internal vertices of bit `bp`. -/
def flipBitVert (Φ : QBF) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) (v : BitV) : QCore Φ :=
  if v = .goB then .bit bp .goA
  else if v = .goA then .bit bp .goB
  else if v = .retB then .bit bp .retA
  else if v = .retA then .bit bp .retB
  else if v = .bsw then
    match stB with
    | .atBsw => .bit bp .bsw
    | _ => .bit bp (bitA (!old))
  else if v = bitA old then
    match stA with
    | .shiftPre pre _ _ =>
        match pre.head? with
        | none => .bit bp (bitA old)
        | some h => .slot h false
    | .atE => chainHead Φ bp old
  else if v = bitB old then
    match stA with
    | .shiftPre _ _ _ => .bit bp (bitE old)
    | .atE => chainTail Φ bp old
  else if v = bitE old then
    match stA with
    | .shiftPre _ _ _ => .bit bp (bitB old)
    | .atE => .bit bp (bitE old)
  else if v = bitA (!old) then
    match stB with
    | .atBsw => chainHead Φ bp (!old)
    | _ => .bit bp .bsw
  else if v = bitB (!old) then
    match stB with
    | .atBsw => chainTail Φ bp (!old)
    | .unshiftPre _ suf _ =>
        match suf.head? with
        | none => .bit bp (bitB (!old))
        | some _ => chainTail Φ bp (!old)
    | _ => .bit bp (bitE (!old))
  else if v = bitE (!old) then
    match stB with
    | .atBsw | .unshiftPre _ _ _ => .bit bp (bitBm old)
    | _ => .bit bp (bitB (!old))
  else if v = bitBm old then
    match stB with
    | .atBsw | .unshiftPre _ _ _ => .bit bp (bitE (!old))
    | .atBmOld => .bit bp (bitBm old)
    | .atBmNew | .atBoOld => .bit bp (bitAo old)
  else if v = bitBm (!old) then
    match stB with
    | .atBsw | .unshiftPre _ _ _ | .atBmOld => .bit bp (bitAo old)
    | .atBmNew => .bit bp (bitBm (!old))
    | .atBoOld => .bit bp .am
  else if v = .am then
    match stB with
    | .atBoOld => .bit bp (bitBm (!old))
    | _ => .bit bp (bitBo old)
  else if v = bitBo old then
    match stB with
    | .atBoOld => .bit bp (bitBo old)
    | _ => .bit bp .am
  else if v = bitBo (!old) then .bit bp (bitAo (!old))
  else if v = bitAo old then
    match stB with
    | .atBsw | .unshiftPre _ _ _ | .atBmOld => .bit bp (bitBm (!old))
    | .atBmNew | .atBoOld => .bit bp (bitBm old)
  else .bit bp (bitBo (!old))

/-- Value of `flipMidFun` on slots `lk ∈ bitSlotList Φ bp old`. -/
def flipSlotOld (Φ : QBF) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (lk : LockId Φ) (s : Bool) : QCore Φ :=
  match stA with
  | .shiftPre pre _ _ =>
      if lk ∈ pre then
        if s then (if pre.getLast? = some lk then .slot lk true else slotNext Φ lk)
        else slotPrev Φ lk
      else .slot lk (!s)
  | .atE => if s then slotNext Φ lk else slotPrev Φ lk

/-- Value of `flipMidFun` on slots `lk ∈ bitSlotList Φ bp (!old)`. -/
def flipSlotNew (Φ : QBF) (bp : BitId Φ) (old : Bool)
    (stB : FlipBStage Φ bp old) (lk : LockId Φ) (s : Bool) : QCore Φ :=
  match stB with
  | .atBsw => if s then slotNext Φ lk else slotPrev Φ lk
  | .unshiftPre pre suf _ =>
      if lk ∈ pre then .slot lk (!s)
      else if s then slotNext Φ lk
      else if suf.head? = some lk then .slot lk false else slotPrev Φ lk
  | _ => .slot lk (!s)

/-- Full matching during the middle phase of flipping bit `bp` from `old` to `!old`. -/
def flipMidFun (Φ : QBF) (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) : QCore Φ → QCore Φ
  | .bit b v => if b = bp then flipBitVert Φ bp old stA stB v else baseMatch Φ env (.bit b v)
  | .slot lk s =>
      if lk ∈ bitSlotList Φ bp old then flipSlotOld Φ bp old stA lk s
      else if lk ∈ bitSlotList Φ bp (!old) then flipSlotNew Φ bp old stB lk s
      else baseMatch Φ env (.slot lk s)
  | x => baseMatch Φ env x

/-- Matching at the `am`-single phase (`e_old ↔ bm_(!old)`, `uB = bo_old`, `uA = am`). -/
def flipAmFun (Φ : QBF) (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (x : QCore Φ) : QCore Φ :=
  let base' := baseMatch Φ (Function.update env bp (!old))
  if x = .bit bp (bitBo old) then x
  else if x = .bit bp .am then x
  else if x = .bit bp (bitAo old) then .bit bp (bitBm old)
  else if x = .bit bp (bitBm old) then .bit bp (bitAo old)
  else if x = .bit bp (bitBo (!old)) then .bit bp (bitAo (!old))
  else if x = .bit bp (bitAo (!old)) then .bit bp (bitBo (!old))
  else base' x

-- Section 2: Fixed Points, `SideRespect`, and Involutivity for `flipMidFun` and `flipAmFun`

theorem bitSlotList_disjoint (Φ : QBF) (bp : BitId Φ) (old : Bool) (lk : LockId Φ) :
    lk ∈ bitSlotList Φ bp old → lk ∉ bitSlotList Φ bp (!old) := by
  intro h1 h2
  have hp1 := ((mem_bitSlotList_iff Φ bp old lk).mp h1).2.2
  have hp2 := ((mem_bitSlotList_iff Φ bp (!old) lk).mp h2).2.2
  rw [hp1] at hp2; cases old <;> cases hp2

theorem flipMidFun_uA {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) :
    flipMidFun Φ env bp old stA stB (flipMidUA bp old stA) = flipMidUA bp old stA := by
  cases stA with
  | shiftPre pre suf hsplit =>
      simp only [flipMidUA]
      cases hgl : pre.getLast? with
      | none =>
          have hnil : pre = [] := List.getLast?_eq_none_iff.mp hgl
          subst hnil
          cases old <;> simp [flipMidFun, flipBitVert, bitA]
      | some t =>
          have ht_pre : t ∈ pre := List.mem_of_getLast? hgl
          have ht_mem : t ∈ bitSlotList Φ bp old := by rw [hsplit]; simp [ht_pre]
          simp [flipMidFun, ht_mem, flipSlotOld, ht_pre, hgl]
  | atE =>
      cases old <;> simp [flipMidUA, flipMidFun, flipBitVert, bitA, bitB, bitE]

theorem flipMidFun_uB {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) :
    flipMidFun Φ env bp old stA stB (flipMidUB bp old stB) = flipMidUB bp old stB := by
  cases stB with
  | unshiftPre pre suf hsplit =>
      simp only [flipMidUB]
      cases hhd : suf.head? with
      | none =>
          cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, hhd]
      | some lk =>
          have hlk_suf : lk ∈ suf := List.mem_of_head? hhd
          have hlk_mem : lk ∈ bitSlotList Φ bp (!old) := by rw [hsplit]; simp [hlk_suf]
          have hlk_not_old : lk ∉ bitSlotList Φ bp old := fun h =>
            bitSlotList_disjoint Φ bp old lk h hlk_mem
          have hnd : (pre ++ suf).Nodup := hsplit ▸ bitSlotList_nodup Φ bp (!old)
          have hlk_not_pre : lk ∉ pre := fun h =>
            (List.nodup_append.mp hnd).2.2 lk h lk hlk_suf rfl
          simp [flipMidFun, hlk_not_old, hlk_mem, flipSlotNew, hlk_not_pre, hhd]
  | atBsw | atBmOld | atBmNew | atBoOld =>
      cases old <;> simp [flipMidUB, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo]

theorem qSide_flipMidFun {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) (x : QCore Φ)
    (hxA : x ≠ flipMidUA bp old stA) (hxB : x ≠ flipMidUB bp old stB) :
    qSide Φ (flipMidFun Φ env bp old stA stB x) ≠ qSide Φ x := by
  cases x with
  | wire w s => exact qSide_baseMatch Φ env (.wire w s)
  | top t => exact qSide_baseMatch Φ env (.top t)
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        simp only [flipMidFun, ↓reduceIte]
        cases old <;> cases v <;>
          simp only [flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo,
            Bool.not_false, Bool.not_true, reduceCtorEq, ↓reduceIte]
        all_goals (first
          | (simp [qSide, bitSide]; done)
          | (cases stA with
              | shiftPre pre suf _ =>
                  cases pre with
                  | nil => simp [flipMidUA, bitA] at hxA
                  | cons h hs => simp [qSide, bitSide]
              | atE => rw [qSide_chainHead]; simp [qSide, bitSide])
          | (cases stA with
              | shiftPre _ _ _ => simp [qSide, bitSide]
              | atE => rw [qSide_chainTail]; simp [qSide, bitSide])
          | (cases stA with
              | shiftPre _ _ _ => simp [qSide, bitSide]
              | atE => simp [flipMidUA, bitE] at hxA)
          | (cases stB with
              | atBsw => simp [flipMidUB] at hxB
              | unshiftPre _ _ _ | atBmOld | atBmNew | atBoOld => simp [qSide, bitSide])
          | (cases stB with
              | atBsw => rw [qSide_chainHead]; simp [qSide, bitSide]
              | unshiftPre _ _ _ | atBmOld | atBmNew | atBoOld => simp [qSide, bitSide])
          | (cases stB with
              | atBsw => rw [qSide_chainTail]; simp [qSide, bitSide]
              | unshiftPre pre suf _ =>
                  cases suf with
                  | nil => simp [flipMidUB, bitB] at hxB
                  | cons _ _ => simp only [List.head?_cons, qSide_chainTail]; simp [qSide, bitSide]
              | atBmOld | atBmNew | atBoOld => simp [qSide, bitSide])
          | (cases stB with
              | atBsw | unshiftPre _ _ _ | atBmNew | atBoOld => simp [qSide, bitSide]
              | atBmOld => simp [flipMidUB, bitBm] at hxB)
          | (cases stB with
              | atBsw | unshiftPre _ _ _ | atBmOld | atBoOld => simp [qSide, bitSide]
              | atBmNew => simp [flipMidUB, bitBm] at hxB)
          | (cases stB with
              | atBsw | unshiftPre _ _ _ | atBmOld | atBmNew => simp [qSide, bitSide]
              | atBoOld => simp [flipMidUB, bitBo] at hxB)
          | (cases stB <;> simp [qSide, bitSide]))
      · simp only [flipMidFun, hb, ↓reduceIte]
        exact qSide_baseMatch Φ env (.bit b v)
  | slot lk s =>
      simp only [flipMidFun]
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · simp only [h1, ↓reduceIte]
        cases stA with
        | shiftPre pre suf _ =>
            simp only [flipSlotOld]
            split_ifs with hpre hs hgl
            · subst hs; simp [flipMidUA, hgl] at hxA
            · subst hs; rw [qSide_slotNext]; simp [qSide]
            · rw [qSide_slotPrev]; cases s <;> [simp [qSide]; exact absurd rfl hs]
            · cases s <;> simp [qSide]
        | atE =>
            cases s
            · simp only [flipSlotOld, Bool.false_eq_true, ↓reduceIte]; rw [qSide_slotPrev]; simp [qSide]
            · simp only [flipSlotOld, ↓reduceIte]; rw [qSide_slotNext]; simp [qSide]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : lk ∈ bitSlotList Φ bp (!old)
        · simp only [h2, ↓reduceIte]
          cases stB with
          | unshiftPre pre suf _ =>
              simp only [flipSlotNew]
              split_ifs with hpre hs hhd
              · cases s <;> simp [qSide]
              · subst hs; rw [qSide_slotNext]; simp [qSide]
              · cases s
                · simp [flipMidUB, hhd] at hxB
                · exact absurd rfl hs
              · rw [qSide_slotPrev]; cases s <;> [simp [qSide]; exact absurd rfl hs]
          | atBsw =>
              cases s
              · simp only [flipSlotNew, Bool.false_eq_true, ↓reduceIte]; rw [qSide_slotPrev]; simp [qSide]
              · simp only [flipSlotNew, ↓reduceIte]; rw [qSide_slotNext]; simp [qSide]
          | atBmOld | atBmNew | atBoOld => cases s <;> simp [flipSlotNew, qSide]
        · simp only [h2, ↓reduceIte]
          exact qSide_baseMatch Φ env (.slot lk s)

theorem flipMidFun_fixed_iff {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) (x : QCore Φ) :
    flipMidFun Φ env bp old stA stB x = x ↔
      x = flipMidUA bp old stA ∨ x = flipMidUB bp old stB := by
  constructor
  · intro hfix
    by_cases hA : x = flipMidUA bp old stA
    · exact Or.inl hA
    by_cases hB : x = flipMidUB bp old stB
    · exact Or.inr hB
    exact absurd (congrArg (qSide Φ) hfix) (qSide_flipMidFun env bp old stA stB x hA hB)
  · rintro (rfl | rfl)
    · exact flipMidFun_uA env bp old stA stB
    · exact flipMidFun_uB env bp old stA stB

theorem flipMidFun_sideRespect {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) :
    SideRespect Φ (flipMidFun Φ env bp old stA stB) := by
  intro x hne
  have hA : x ≠ flipMidUA bp old stA := fun h => hne (h ▸ flipMidFun_uA env bp old stA stB)
  have hB : x ≠ flipMidUB bp old stB := fun h => hne (h ▸ flipMidFun_uB env bp old stA stB)
  exact qSide_flipMidFun env bp old stA stB x hA hB

theorem flipAmFun_involutive {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool) :
    Function.Involutive (flipAmFun Φ env bp old) := by
  intro x
  cases old
  · simp only [flipAmFun, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    by_cases h1 : x = .bit bp .bo0
    · subst h1; simp
    by_cases h2 : x = .bit bp .am
    · subst h2; simp
    by_cases h3 : x = .bit bp .ao0
    · subst h3; simp
    by_cases h4 : x = .bit bp .bm0
    · subst h4; simp
    by_cases h5 : x = .bit bp .bo1
    · subst h5; simp
    by_cases h6 : x = .bit bp .ao1
    · subst h6; simp
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    have hinv := baseMatch_involutive Φ (Function.update env bp true) x
    have hne1 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .bo0 := fun hEq =>
      h3 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne2 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .am := fun hEq =>
      h5 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne3 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .ao0 := fun hEq =>
      h1 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne4 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .bm0 := fun hEq =>
      h6 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne5 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .bo1 := fun hEq =>
      h2 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne6 : baseMatch Φ (Function.update env bp true) x ≠ .bit bp .ao1 := fun hEq =>
      h4 (by have := congrArg (baseMatch Φ (Function.update env bp true)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    simp [hne1, hne2, hne3, hne4, hne5, hne6, hinv]
  · simp only [flipAmFun, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    by_cases h1 : x = .bit bp .bo1
    · subst h1; simp
    by_cases h2 : x = .bit bp .am
    · subst h2; simp
    by_cases h3 : x = .bit bp .ao1
    · subst h3; simp
    by_cases h4 : x = .bit bp .bm1
    · subst h4; simp
    by_cases h5 : x = .bit bp .bo0
    · subst h5; simp
    by_cases h6 : x = .bit bp .ao0
    · subst h6; simp
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
    have hinv := baseMatch_involutive Φ (Function.update env bp false) x
    have hne1 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .bo1 := fun hEq =>
      h3 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne2 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .am := fun hEq =>
      h5 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne3 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .ao1 := fun hEq =>
      h1 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne4 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .bm1 := fun hEq =>
      h6 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne5 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .bo0 := fun hEq =>
      h2 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    have hne6 : baseMatch Φ (Function.update env bp false) x ≠ .bit bp .ao0 := fun hEq =>
      h4 (by have := congrArg (baseMatch Φ (Function.update env bp false)) hEq; rw [hinv] at this; simpa [baseMatch, bitVal, Function.update_self] using this)
    simp [hne1, hne2, hne3, hne4, hne5, hne6, hinv]

theorem flipAmFun_sideRespect {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool) :
    SideRespect Φ (flipAmFun Φ env bp old) := by
  intro x hne
  cases old <;>
    simp only [flipAmFun, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true] at hne ⊢ <;>
    split_ifs at hne ⊢ with h1 h2 h3 h4 h5 h6
  · exact absurd rfl hne
  · exact absurd rfl hne
  · subst h3; simp [qSide, bitSide]
  · subst h4; simp [qSide, bitSide]
  · subst h5; simp [qSide, bitSide]
  · subst h6; simp [qSide, bitSide]
  · exact baseMatch_sideRespect Φ (Function.update env bp true) x hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · subst h3; simp [qSide, bitSide]
  · subst h4; simp [qSide, bitSide]
  · subst h5; simp [qSide, bitSide]
  · subst h6; simp [qSide, bitSide]
  · exact baseMatch_sideRespect Φ (Function.update env bp false) x hne

theorem flipAmFun_fixed_iff {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (x : QCore Φ) :
    flipAmFun Φ env bp old x = x ↔
      x = .bit bp (bitBo old) ∨ x = .bit bp .am := by
  cases old <;>
    simp only [flipAmFun, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true] <;>
    split_ifs with h1 h2 h3 h4 h5 h6
  · simp [h1]
  · simp [h2]
  · subst h3; simp
  · subst h4; simp
  · subst h5; simp
  · subst h6; simp
  · simp [h1, h2, baseMatch_ne_self]
  · simp [h1]
  · simp [h2]
  · subst h3; simp
  · subst h4; simp
  · subst h5; simp
  · subst h6; simp
  · simp [h1, h2, baseMatch_ne_self]

-- Section 3: List Navigation Helpers & `flipMidFun_involutive`

theorem prevIn_append_of_mem_left {α : Type*} [DecidableEq α]
    {pre suf : List α} {x : α} (hnd : (pre ++ suf).Nodup) (hx : x ∈ pre) :
    prevIn x (pre ++ suf) = prevIn x pre := by
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hx
  have hnd1 : (p1 ++ x :: p2).Nodup := (List.nodup_append.mp hnd).1
  rw [List.append_assoc, List.cons_append] at hnd ⊢
  rw [prevIn_append_cons hnd, prevIn_append_cons hnd1]

private theorem nextIn_append_of_mem_right {α : Type*} [DecidableEq α]
    {pre suf : List α} {x : α} (hnd : (pre ++ suf).Nodup) (hx : x ∈ suf) :
    nextIn x (pre ++ suf) = nextIn x suf := by
  obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hx
  have hnd2 : (s1 ++ x :: s2).Nodup := (List.nodup_append.mp hnd).2.1
  rw [← List.append_assoc] at hnd ⊢
  rw [nextIn_append_cons hnd, nextIn_append_cons hnd2]

theorem nextIn_append_of_mem_left_ne_last {α : Type*} [DecidableEq α]
    {pre suf : List α} {x : α} (hnd : (pre ++ suf).Nodup) (hx : x ∈ pre)
    (hlast : pre.getLast? ≠ some x) :
    nextIn x (pre ++ suf) = nextIn x pre ∧ ∃ y ∈ pre, nextIn x pre = some y := by
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hx
  have hnd1 : (p1 ++ x :: p2).Nodup := (List.nodup_append.mp hnd).1
  cases p2 with
  | nil => simp at hlast
  | cons y p3 =>
      have hnd' : (p1 ++ x :: (y :: p3 ++ suf)).Nodup := by
        simpa [List.append_assoc] using hnd
      have h1 : nextIn x ((p1 ++ x :: y :: p3) ++ suf) = some y := by
        simpa [List.append_assoc] using nextIn_append_cons hnd'
      have h2 : nextIn x (p1 ++ x :: y :: p3) = some y := by
        simpa using nextIn_append_cons hnd1
      exact ⟨h1.trans h2.symm, y, by simp, h2⟩

private theorem prevIn_append_of_mem_right_ne_head {α : Type*} [DecidableEq α]
    {pre suf : List α} {x : α} (hnd : (pre ++ suf).Nodup) (hx : x ∈ suf)
    (hhead : suf.head? ≠ some x) :
    prevIn x (pre ++ suf) = prevIn x suf ∧ ∃ y ∈ suf, prevIn x suf = some y := by
  obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hx
  have hnd2 : (s1 ++ x :: s2).Nodup := (List.nodup_append.mp hnd).2.1
  cases hs1 : s1 with
  | nil => simp [hs1] at hhead
  | cons a as =>
      subst hs1
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      obtain ⟨y, hy⟩ : ∃ y, (a :: as).getLast? = some y := by
        cases hgl : (a :: as).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
        | some y => exact ⟨y, rfl⟩
      have hnd' : ((pre ++ a :: as) ++ x :: s2).Nodup := by
        simpa [List.append_assoc] using hnd
      have h1 : prevIn x (pre ++ ((a :: as) ++ x :: s2)) = some y := by
        rw [← List.append_assoc, prevIn_append_cons hnd', List.getLast?_append_of_ne_nil _ hne, hy]
      have h2 : prevIn x ((a :: as) ++ x :: s2) = some y := by
        rw [prevIn_append_cons hnd2, hy]
      have hy_mem : y ∈ (a :: as) ++ x :: s2 := List.mem_append_left _ (List.mem_of_getLast? hy)
      exact ⟨h1.trans h2.symm, y, hy_mem, h2⟩

theorem slotList_eq_bitSlotList_of_mem {Φ : QBF} {bp : BitId Φ} {pol : Bool} {lk : LockId Φ}
    (h : lk ∈ bitSlotList Φ bp pol) :
    slotList Φ (lockVar Φ lk) (lockPol Φ lk) = bitSlotList Φ bp pol ∧
      BitId.var (lockVar Φ lk) = bp ∧ lockPol Φ lk = pol := by
  have ⟨_, hb, hp⟩ := (mem_bitSlotList_iff Φ bp pol lk).mp h
  exact ⟨by rw [hb, hp]; rfl, hb.symm, hp⟩

private theorem flipMidFun_eq_baseMatch_outside {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (x : QCore Φ)
    (hbit : ∀ v, x ≠ .bit bp v)
    (hslot : ∀ lk s, x = .slot lk s → lk ∉ bitSlotList Φ bp old ∧ lk ∉ bitSlotList Φ bp (!old)) :
    flipMidFun Φ env bp old stA stB x = baseMatch Φ env x := by
  cases x with
  | wire _ _ | top _ => rfl
  | bit b v =>
      have hb : b ≠ bp := fun h => hbit v (by rw [h])
      simp [flipMidFun, hb]
  | slot lk s =>
      have ⟨h1, h2⟩ := hslot lk s rfl
      simp [flipMidFun, h1, h2]

private theorem chainHead_bit_eq {Φ : QBF} {b bp : BitId Φ} {pol : Bool} {v' : BitV}
    (h : chainHead Φ b pol = .bit bp v') : b = bp := by
  rw [chainHead_eq_bitSlotList] at h
  cases hh : (bitSlotList Φ b pol).head? <;> simp [hh] at h
  exact h.1

private theorem chainTail_bit_eq {Φ : QBF} {b bp : BitId Φ} {pol : Bool} {v' : BitV}
    (h : chainTail Φ b pol = .bit bp v') : b = bp := by
  rw [chainTail_eq_bitSlotList] at h
  cases hl : (bitSlotList Φ b pol).getLast? <;> simp [hl] at h
  exact h.1

private theorem chainHead_slot_var {Φ : QBF} {b : BitId Φ} {pol : Bool} {lk : LockId Φ} {s' : Bool}
    (h : chainHead Φ b pol = .slot lk s') : b = .var (lockVar Φ lk) := by
  rw [chainHead_eq_bitSlotList] at h
  cases hh : (bitSlotList Φ b pol).head? with
  | none => simp [hh] at h
  | some lk0 =>
      simp [hh] at h; obtain ⟨rfl, _⟩ := h
      exact ((mem_bitSlotList_iff Φ b pol lk0).mp (List.mem_of_head? hh)).2.1

private theorem chainTail_slot_var {Φ : QBF} {b : BitId Φ} {pol : Bool} {lk : LockId Φ} {s' : Bool}
    (h : chainTail Φ b pol = .slot lk s') : b = .var (lockVar Φ lk) := by
  rw [chainTail_eq_bitSlotList] at h
  cases hl : (bitSlotList Φ b pol).getLast? with
  | none => simp [hl] at h
  | some lk0 =>
      simp [hl] at h; obtain ⟨rfl, _⟩ := h
      exact ((mem_bitSlotList_iff Φ b pol lk0).mp (List.mem_of_getLast? hl)).2.1

private theorem flipMidFun_inv_outside {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (x : QCore Φ)
    (hbit : ∀ v, x ≠ .bit bp v)
    (hslot : ∀ lk s, x = .slot lk s → lk ∉ bitSlotList Φ bp old ∧ lk ∉ bitSlotList Φ bp (!old)) :
    flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB x) = x := by
  rw [flipMidFun_eq_baseMatch_outside env bp old stA stB x hbit hslot]
  suffices h' : (∀ v, baseMatch Φ env x ≠ .bit bp v) ∧
      (∀ lk s, baseMatch Φ env x = .slot lk s →
        lk ∉ bitSlotList Φ bp old ∧ lk ∉ bitSlotList Φ bp (!old)) by
    rw [flipMidFun_eq_baseMatch_outside env bp old stA stB (baseMatch Φ env x) h'.1 h'.2]
    exact baseMatch_involutive Φ env x
  cases x with
  | wire w s => exact ⟨fun v => by simp [baseMatch], fun lk s' h => by simp [baseMatch] at h⟩
  | top t => cases t <;> exact ⟨fun v => by simp [baseMatch], fun lk s' h => by simp [baseMatch] at h⟩
  | bit b v =>
      have hb : b ≠ bp := fun h => hbit v (by rw [h])
      have hbm : ∀ v', baseMatch Φ env (.bit b v) ≠ .bit bp v' := by
        intro v' h
        cases hval : env b <;> cases v <;> simp [baseMatch, bitVal, hval] at h
        all_goals (first | exact hb h.1 | exact hb (chainHead_bit_eq h) | exact hb (chainTail_bit_eq h))
      refine ⟨hbm, fun lk s' h => ?_⟩
      have hlk_b : b = .var (lockVar Φ lk) := by
        cases hval : env b <;> cases v <;> simp [baseMatch, bitVal, hval] at h
        all_goals (first | exact chainHead_slot_var h | exact chainTail_slot_var h)
      exact ⟨fun hm => hb (hlk_b.trans ((mem_bitSlotList_iff Φ bp old lk).mp hm).2.1.symm),
             fun hm => hb (hlk_b.trans ((mem_bitSlotList_iff Φ bp (!old) lk).mp hm).2.1.symm)⟩
  | slot lk s =>
      have ⟨h1, h2⟩ := hslot lk s rfl
      have hnot_bp : lockActive Φ lk = true → BitId.var (lockVar Φ lk) ≠ bp := by
        intro ha heq
        by_cases hp : lockPol Φ lk = old
        · exact h1 ((mem_bitSlotList_iff Φ bp old lk).mpr ⟨ha, heq.symm, hp⟩)
        · have hp' : lockPol Φ lk = !old := by cases old <;> cases hpol : lockPol Φ lk <;> simp_all
          exact h2 ((mem_bitSlotList_iff Φ bp (!old) lk).mpr ⟨ha, heq.symm, hp'⟩)
      simp only [baseMatch, slotVal]
      split_ifs with hap hs
      · have ha : lockActive Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.1
        have hne_bp := hnot_bp ha
        simp only [slotNext]
        cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
        | none =>
            exact ⟨fun v h => hne_bp (by cases h; rfl), fun _ _ h => (by cases h)⟩
        | some lk' =>
            have hmem' := nextIn_mem_right hn
            have ⟨_, hv', _⟩ := (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
            refine ⟨fun v h => (by cases h), fun lk'' s'' h => ?_⟩
            cases h
            exact ⟨fun hm => hne_bp (by rw [← hv']; exact ((mem_bitSlotList_iff Φ bp old lk').mp hm).2.1.symm),
                   fun hm => hne_bp (by rw [← hv']; exact ((mem_bitSlotList_iff Φ bp (!old) lk').mp hm).2.1.symm)⟩
      · have ha : lockActive Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.1
        have hne_bp := hnot_bp ha
        simp only [slotPrev]
        cases hp : prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
        | none =>
            exact ⟨fun v h => hne_bp (by cases h; rfl), fun _ _ h => (by cases h)⟩
        | some lk' =>
            have hmem' := prevIn_mem_left hp
            have ⟨_, hv', _⟩ := (mem_slotList_iff Φ (lockVar Φ lk) (lockPol Φ lk) lk').mp hmem'
            refine ⟨fun v h => (by cases h), fun lk'' s'' h => ?_⟩
            cases h
            exact ⟨fun hm => hne_bp (by rw [← hv']; exact ((mem_bitSlotList_iff Φ bp old lk').mp hm).2.1.symm),
                   fun hm => hne_bp (by rw [← hv']; exact ((mem_bitSlotList_iff Φ bp (!old) lk').mp hm).2.1.symm)⟩
      · exact ⟨fun v h => (by cases h), fun lk'' s'' h => by cases h; exact ⟨h1, h2⟩⟩

private theorem slotPrev_of_head {Φ : QBF} {bp : BitId Φ} {pol : Bool} {h : LockId Φ}
    (hhd : (bitSlotList Φ bp pol).head? = some h) :
    slotPrev Φ h = .bit bp (bitA pol) := by
  have hmem : h ∈ bitSlotList Φ bp pol := List.mem_of_head? hhd
  have ⟨hsl, hvar, hpol⟩ := slotList_eq_bitSlotList_of_mem hmem
  have hpr : prevIn h (bitSlotList Φ bp pol) = none :=
    ((head?_eq_some_iff_mem_prevIn_none (bitSlotList_nodup Φ bp pol)).mp hhd).2
  unfold slotPrev; rw [hsl, hpr, hvar, hpol]; rfl

theorem slotNext_of_last {Φ : QBF} {bp : BitId Φ} {pol : Bool} {t : LockId Φ}
    (hgl : (bitSlotList Φ bp pol).getLast? = some t) :
    slotNext Φ t = .bit bp (bitB pol) := by
  have hmem : t ∈ bitSlotList Φ bp pol := List.mem_of_getLast? hgl
  have ⟨hsl, hvar, hpol⟩ := slotList_eq_bitSlotList_of_mem hmem
  have hn : nextIn t (bitSlotList Φ bp pol) = none :=
    ((getLast?_eq_some_iff_mem_nextIn_none (bitSlotList_nodup Φ bp pol)).mp hgl).2
  unfold slotNext; rw [hsl, hn, hvar, hpol]; rfl

private theorem flipMidFun_inv_bit {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (v : BitV) :
    flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.bit bp v)) = .bit bp v := by
  have h_a_old : flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.bit bp (bitA old))) = .bit bp (bitA old) := by
    cases stA with
    | shiftPre pre suf hsplit =>
        cases pre with
        | nil => cases old <;> simp [flipMidFun, flipBitVert, bitA]
        | cons h hs =>
            have hhd : (bitSlotList Φ bp old).head? = some h := by rw [hsplit]; rfl
            have hmem : h ∈ bitSlotList Φ bp old := List.mem_of_head? hhd
            have h1 : flipMidFun Φ env bp old (.shiftPre (h :: hs) suf hsplit) stB (.bit bp (bitA old)) = .slot h false := by
              cases old <;> simp [flipMidFun, flipBitVert, bitA]
            rw [h1]
            simp only [flipMidFun, hmem, ↓reduceIte, flipSlotOld, List.mem_cons, true_or, Bool.false_eq_true]
            exact slotPrev_of_head hhd
    | atE =>
        have h1 : flipMidFun Φ env bp old .atE stB (.bit bp (bitA old)) = chainHead Φ bp old := by
          cases old <;> simp [flipMidFun, flipBitVert, bitA]
        rw [h1, chainHead_eq_bitSlotList]
        cases hhd : (bitSlotList Φ bp old).head? with
        | none =>
            have hnil : bitSlotList Φ bp old = [] := List.head?_eq_none_iff.mp hhd
            cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, chainTail_eq_bitSlotList, hnil]
        | some h =>
            have hmem : h ∈ bitSlotList Φ bp old := List.mem_of_head? hhd
            simp only [flipMidFun, hmem, ↓reduceIte, flipSlotOld, Bool.false_eq_true]
            exact slotPrev_of_head hhd
  have h_b_old : flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.bit bp (bitB old))) = .bit bp (bitB old) := by
    cases stA with
    | shiftPre pre suf hsplit => cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
    | atE =>
        have h1 : flipMidFun Φ env bp old .atE stB (.bit bp (bitB old)) = chainTail Φ bp old := by
          cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB]
        rw [h1, chainTail_eq_bitSlotList]
        cases hgl : (bitSlotList Φ bp old).getLast? with
        | none =>
            have hnil : bitSlotList Φ bp old = [] := List.getLast?_eq_none_iff.mp hgl
            cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, chainHead_eq_bitSlotList, hnil]
        | some t =>
            have hmem : t ∈ bitSlotList Φ bp old := List.mem_of_getLast? hgl
            simp only [flipMidFun, hmem, ↓reduceIte, flipSlotOld]
            exact slotNext_of_last hgl
  have h_a_new : flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.bit bp (bitA (!old)))) = .bit bp (bitA (!old)) := by
    cases stB with
    | atBsw =>
        have h1 : flipMidFun Φ env bp old stA .atBsw (.bit bp (bitA (!old))) = chainHead Φ bp (!old) := by
          cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
        rw [h1, chainHead_eq_bitSlotList]
        cases hhd : (bitSlotList Φ bp (!old)).head? with
        | none =>
            have hnil : bitSlotList Φ bp (!old) = [] := List.head?_eq_none_iff.mp hhd
            cases old <;> simp at hnil <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, chainTail_eq_bitSlotList, hnil]
        | some h =>
            have hmem : h ∈ bitSlotList Φ bp (!old) := List.mem_of_head? hhd
            have hnot_old : h ∉ bitSlotList Φ bp old := fun hm => bitSlotList_disjoint Φ bp old h hm hmem
            simp only [flipMidFun, hnot_old, hmem, ↓reduceIte, flipSlotNew, Bool.false_eq_true]
            exact slotPrev_of_head hhd
    | unshiftPre _ _ _ | atBmOld | atBmNew | atBoOld =>
        cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
  have h_b_new : flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.bit bp (bitB (!old)))) = .bit bp (bitB (!old)) := by
    cases stB with
    | atBsw =>
        have h1 : flipMidFun Φ env bp old stA .atBsw (.bit bp (bitB (!old))) = chainTail Φ bp (!old) := by
          cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
        rw [h1, chainTail_eq_bitSlotList]
        cases hgl : (bitSlotList Φ bp (!old)).getLast? with
        | none =>
            have hnil : bitSlotList Φ bp (!old) = [] := List.getLast?_eq_none_iff.mp hgl
            cases old <;> simp at hnil <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, chainHead_eq_bitSlotList, hnil]
        | some t =>
            have hmem : t ∈ bitSlotList Φ bp (!old) := List.mem_of_getLast? hgl
            have hnot_old : t ∉ bitSlotList Φ bp old := fun hm => bitSlotList_disjoint Φ bp old t hm hmem
            simp only [flipMidFun, hnot_old, hmem, ↓reduceIte, flipSlotNew]
            exact slotNext_of_last hgl
    | unshiftPre pre suf hsplit =>
        cases suf with
        | nil => cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
        | cons a as =>
            have hne : a :: as ≠ [] := List.cons_ne_nil a as
            obtain ⟨t, ht⟩ : ∃ t, (a :: as).getLast? = some t := by
              cases hgl : (a :: as).getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
              | some t => exact ⟨t, rfl⟩
            have hgl : (bitSlotList Φ bp (!old)).getLast? = some t := by
              rw [hsplit, List.getLast?_append_of_ne_nil _ hne, ht]
            have ht_suf : t ∈ a :: as := List.mem_of_getLast? ht
            have hmem : t ∈ bitSlotList Φ bp (!old) := List.mem_of_getLast? hgl
            have hnot_old : t ∉ bitSlotList Φ bp old := fun h =>
              bitSlotList_disjoint Φ bp old t h hmem
            have hnd : (pre ++ a :: as).Nodup := hsplit ▸ bitSlotList_nodup Φ bp (!old)
            have ht_not_pre : t ∉ pre := fun h =>
              (List.nodup_append.mp hnd).2.2 t h t ht_suf rfl
            have h1 : flipMidFun Φ env bp old stA (.unshiftPre pre (a :: as) hsplit) (.bit bp (bitB (!old))) =
                chainTail Φ bp (!old) := by
              cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
            rw [h1, chainTail_eq_bitSlotList, hgl]
            simp only [flipMidFun, hnot_old, hmem, ↓reduceIte, flipSlotNew, ht_not_pre]
            exact slotNext_of_last hgl
    | atBmOld | atBmNew | atBoOld => cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
  cases old with
  | false =>
      cases v with
      | a0 => exact h_a_old
      | b0 => exact h_b_old
      | a1 => exact h_a_new
      | b1 => exact h_b_new
      | e0 => cases stA <;> simp only [flipMidFun, flipBitVert, bitA, bitB, bitE, reduceCtorEq, ↓reduceIte]
      | bsw | e1 | bm0 | bm1 | am | bo0 | bo1 | ao0 | ao1 =>
          cases stB <;> simp only [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo,
            Bool.not_false, reduceCtorEq, ↓reduceIte]
      | goB | goA | retB | retA =>
          simp only [flipMidFun, flipBitVert, reduceCtorEq, ↓reduceIte]
  | true =>
      cases v with
      | a1 => exact h_a_old
      | b1 => exact h_b_old
      | a0 => exact h_a_new
      | b0 => exact h_b_new
      | e1 => cases stA <;> simp only [flipMidFun, flipBitVert, bitA, bitB, bitE, reduceCtorEq, ↓reduceIte]
      | bsw | e0 | bm0 | bm1 | am | bo0 | bo1 | ao0 | ao1 =>
          cases stB <;> simp only [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo,
            Bool.not_true, reduceCtorEq, ↓reduceIte]
      | goB | goA | retB | retA =>
          simp only [flipMidFun, flipBitVert, reduceCtorEq, ↓reduceIte]

private theorem flipMidFun_inv_slotOld {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (lk : LockId Φ) (s : Bool) (hmem : lk ∈ bitSlotList Φ bp old) :
    flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.slot lk s)) = .slot lk s := by
  have ⟨hsl, hvar, hpol⟩ := slotList_eq_bitSlotList_of_mem hmem
  have hndL := bitSlotList_nodup Φ bp old
  cases stA with
  | shiftPre pre suf hsplit =>
      by_cases hpre : lk ∈ pre
      · have hnd : (pre ++ suf).Nodup := hsplit ▸ hndL
        have hnd_pre : pre.Nodup := (List.nodup_append.mp hnd).1
        cases s
        · have h1 : flipMidFun Φ env bp old (.shiftPre pre suf hsplit) stB (.slot lk false) = slotPrev Φ lk := by
            simp [flipMidFun, hmem, flipSlotOld, hpre]
          rw [h1]
          have hpr_eq : prevIn lk (bitSlotList Φ bp old) = prevIn lk pre := by
            rw [hsplit]; exact prevIn_append_of_mem_left hnd hpre
          unfold slotPrev; rw [hsl, hpr_eq]
          cases hpr : prevIn lk pre with
          | none =>
              have hhd : pre.head? = some lk :=
                (head?_eq_some_iff_mem_prevIn_none hnd_pre).mpr ⟨hpre, hpr⟩
              rw [hvar, hpol]
              cases old <;> simp [flipMidFun, flipBitVert, bitA, hhd]
          | some y =>
              have hy_pre : y ∈ pre := prevIn_mem_left hpr
              have hy_mem : y ∈ bitSlotList Φ bp old := by rw [hsplit]; exact List.mem_append_left _ hy_pre
              have hn_pre : nextIn y pre = some lk :=
                (nextIn_eq_some_iff_prevIn_eq_some hnd_pre).mpr hpr
              have hne_last : pre.getLast? ≠ some y := fun hgl => by
                have := ((getLast?_eq_some_iff_mem_nextIn_none hnd_pre).mp hgl).2
                rw [hn_pre] at this; cases this
              have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
              have hn_L : nextIn y (bitSlotList Φ bp old) = some lk :=
                (nextIn_eq_some_iff_prevIn_eq_some hndL).mpr (hpr_eq.trans hpr)
              simp only [flipMidFun, hy_mem, ↓reduceIte, flipSlotOld, hy_pre, hne_last]
              unfold slotNext; rw [hsly, hn_L]
        · by_cases hgl : pre.getLast? = some lk
          · simp [flipMidFun, hmem, flipSlotOld, hpre, hgl]
          · have h1 : flipMidFun Φ env bp old (.shiftPre pre suf hsplit) stB (.slot lk true) = slotNext Φ lk := by
              simp [flipMidFun, hmem, flipSlotOld, hpre, hgl]
            rw [h1]
            have ⟨hn_eq, y, hy_pre, hn_pre⟩ := nextIn_append_of_mem_left_ne_last hnd hpre hgl
            have hn_L : nextIn lk (bitSlotList Φ bp old) = some y := by
              rw [hsplit, hn_eq, hn_pre]
            have hy_mem : y ∈ bitSlotList Φ bp old := by rw [hsplit]; exact List.mem_append_left _ hy_pre
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hpr_L : prevIn y (bitSlotList Φ bp old) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mp hn_L
            unfold slotNext; rw [hsl, hn_L]
            simp only [flipMidFun, hy_mem, ↓reduceIte, flipSlotOld, hy_pre, Bool.false_eq_true]
            unfold slotPrev; rw [hsly, hpr_L]
      · cases s <;> simp [flipMidFun, hmem, flipSlotOld, hpre]
  | atE =>
      cases s
      · have h1 : flipMidFun Φ env bp old .atE stB (.slot lk false) = slotPrev Φ lk := by
          simp [flipMidFun, hmem, flipSlotOld]
        rw [h1]; unfold slotPrev; rw [hsl]
        cases hpr : prevIn lk (bitSlotList Φ bp old) with
        | none =>
            have hhd : (bitSlotList Φ bp old).head? = some lk :=
              (head?_eq_some_iff_mem_prevIn_none hndL).mpr ⟨hmem, hpr⟩
            rw [hvar, hpol]
            cases old <;> simp [flipMidFun, flipBitVert, bitA, chainHead_eq_bitSlotList, hhd]
        | some y =>
            have hy_mem : y ∈ bitSlotList Φ bp old := prevIn_mem_left hpr
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hn_L : nextIn y (bitSlotList Φ bp old) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mpr hpr
            simp only [flipMidFun, hy_mem, ↓reduceIte, flipSlotOld]
            unfold slotNext; rw [hsly, hn_L]
      · have h1 : flipMidFun Φ env bp old .atE stB (.slot lk true) = slotNext Φ lk := by
          simp [flipMidFun, hmem, flipSlotOld]
        rw [h1]; unfold slotNext; rw [hsl]
        cases hn : nextIn lk (bitSlotList Φ bp old) with
        | none =>
            have hgl : (bitSlotList Φ bp old).getLast? = some lk :=
              (getLast?_eq_some_iff_mem_nextIn_none hndL).mpr ⟨hmem, hn⟩
            rw [hvar, hpol]
            cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, chainTail_eq_bitSlotList, hgl]
        | some y =>
            have hy_mem : y ∈ bitSlotList Φ bp old := nextIn_mem_right hn
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hpr_L : prevIn y (bitSlotList Φ bp old) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mp hn
            simp only [flipMidFun, hy_mem, ↓reduceIte, flipSlotOld, Bool.false_eq_true]
            unfold slotPrev; rw [hsly, hpr_L]

private theorem flipMidFun_inv_slotNew {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (lk : LockId Φ) (s : Bool) (hmem : lk ∈ bitSlotList Φ bp (!old)) :
    flipMidFun Φ env bp old stA stB (flipMidFun Φ env bp old stA stB (.slot lk s)) = .slot lk s := by
  have hnot_old : lk ∉ bitSlotList Φ bp old := fun h => bitSlotList_disjoint Φ bp old lk h hmem
  have ⟨hsl, hvar, hpol⟩ := slotList_eq_bitSlotList_of_mem hmem
  have hndL := bitSlotList_nodup Φ bp (!old)
  cases stB with
  | atBsw =>
      cases s
      · have h1 : flipMidFun Φ env bp old stA .atBsw (.slot lk false) = slotPrev Φ lk := by
          simp [flipMidFun, hnot_old, hmem, flipSlotNew]
        rw [h1]; unfold slotPrev; rw [hsl]
        cases hpr : prevIn lk (bitSlotList Φ bp (!old)) with
        | none =>
            have hhd : (bitSlotList Φ bp (!old)).head? = some lk :=
              (head?_eq_some_iff_mem_prevIn_none hndL).mpr ⟨hmem, hpr⟩
            rw [hvar, hpol]
            cases old <;> simp at hhd <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, chainHead_eq_bitSlotList, hhd]
        | some y =>
            have hy_mem : y ∈ bitSlotList Φ bp (!old) := prevIn_mem_left hpr
            have hy_not_old : y ∉ bitSlotList Φ bp old := fun hm => bitSlotList_disjoint Φ bp old y hm hy_mem
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hn_L : nextIn y (bitSlotList Φ bp (!old)) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mpr hpr
            simp only [flipMidFun, hy_not_old, hy_mem, ↓reduceIte, flipSlotNew]
            unfold slotNext; rw [hsly, hn_L]
      · have h1 : flipMidFun Φ env bp old stA .atBsw (.slot lk true) = slotNext Φ lk := by
          simp [flipMidFun, hnot_old, hmem, flipSlotNew]
        rw [h1]; unfold slotNext; rw [hsl]
        cases hn : nextIn lk (bitSlotList Φ bp (!old)) with
        | none =>
            have hgl : (bitSlotList Φ bp (!old)).getLast? = some lk :=
              (getLast?_eq_some_iff_mem_nextIn_none hndL).mpr ⟨hmem, hn⟩
            rw [hvar, hpol]
            cases old <;> simp at hgl <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, chainTail_eq_bitSlotList, hgl]
        | some y =>
            have hy_mem : y ∈ bitSlotList Φ bp (!old) := nextIn_mem_right hn
            have hy_not_old : y ∉ bitSlotList Φ bp old := fun hm => bitSlotList_disjoint Φ bp old y hm hy_mem
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hpr_L : prevIn y (bitSlotList Φ bp (!old)) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mp hn
            simp only [flipMidFun, hy_not_old, hy_mem, ↓reduceIte, flipSlotNew, Bool.false_eq_true]
            unfold slotPrev; rw [hsly, hpr_L]
  | unshiftPre pre suf hsplit =>
      by_cases hpre : lk ∈ pre
      · cases s <;> simp [flipMidFun, hnot_old, hmem, flipSlotNew, hpre]
      · have hnd : (pre ++ suf).Nodup := hsplit ▸ hndL
        have hnd_suf : suf.Nodup := (List.nodup_append.mp hnd).2.1
        have hlk_suf : lk ∈ suf := by
          rw [hsplit] at hmem
          exact (List.mem_append.mp hmem).resolve_left hpre
        cases s
        · by_cases hhd : suf.head? = some lk
          · simp [flipMidFun, hnot_old, hmem, flipSlotNew, hpre, hhd]
          · have h1 : flipMidFun Φ env bp old stA (.unshiftPre pre suf hsplit) (.slot lk false) = slotPrev Φ lk := by
              simp [flipMidFun, hnot_old, hmem, flipSlotNew, hpre, hhd]
            rw [h1]
            have ⟨hpr_eq, y, hy_suf, hpr_suf⟩ := prevIn_append_of_mem_right_ne_head hnd hlk_suf hhd
            have hpr_L : prevIn lk (bitSlotList Φ bp (!old)) = some y := by
              rw [hsplit, hpr_eq, hpr_suf]
            have hy_mem : y ∈ bitSlotList Φ bp (!old) := by rw [hsplit]; exact List.mem_append_right _ hy_suf
            have hy_not_old : y ∉ bitSlotList Φ bp old := fun h => bitSlotList_disjoint Φ bp old y h hy_mem
            have hy_not_pre : y ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 y h y hy_suf rfl
            have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
            have hn_L : nextIn y (bitSlotList Φ bp (!old)) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some hndL).mpr hpr_L
            unfold slotPrev; rw [hsl, hpr_L]
            simp only [flipMidFun, hy_not_old, hy_mem, ↓reduceIte, flipSlotNew, hy_not_pre]
            unfold slotNext; rw [hsly, hn_L]
        · have h1 : flipMidFun Φ env bp old stA (.unshiftPre pre suf hsplit) (.slot lk true) = slotNext Φ lk := by
            simp [flipMidFun, hnot_old, hmem, flipSlotNew, hpre]
          rw [h1]
          have hn_eq : nextIn lk (bitSlotList Φ bp (!old)) = nextIn lk suf := by
            rw [hsplit]; exact nextIn_append_of_mem_right hnd hlk_suf
          unfold slotNext; rw [hsl, hn_eq]
          cases hn : nextIn lk suf with
          | none =>
              have hgl : (bitSlotList Φ bp (!old)).getLast? = some lk :=
                (getLast?_eq_some_iff_mem_nextIn_none hndL).mpr ⟨hmem, hn_eq.trans hn⟩
              have hsuf_ne : suf ≠ [] := List.ne_nil_of_mem hlk_suf
              cases suf with
              | nil => exact absurd rfl hsuf_ne
              | cons a as =>
                  rw [hvar, hpol]
                  cases old <;> simp at hgl <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, chainTail_eq_bitSlotList, hgl]
          | some y =>
              have hy_suf : y ∈ suf := nextIn_mem_right hn
              have hy_mem : y ∈ bitSlotList Φ bp (!old) := by rw [hsplit]; exact List.mem_append_right _ hy_suf
              have hy_not_old : y ∉ bitSlotList Φ bp old := fun h => bitSlotList_disjoint Φ bp old y h hy_mem
              have hy_not_pre : y ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 y h y hy_suf rfl
              have hpr_suf : prevIn y suf = some lk :=
                (nextIn_eq_some_iff_prevIn_eq_some hnd_suf).mp hn
              have hne_head : suf.head? ≠ some y := fun hhd => by
                have := ((head?_eq_some_iff_mem_prevIn_none hnd_suf).mp hhd).2
                rw [hpr_suf] at this; cases this
              have ⟨hsly, _, _⟩ := slotList_eq_bitSlotList_of_mem hy_mem
              have hpr_L : prevIn y (bitSlotList Φ bp (!old)) = some lk :=
                (nextIn_eq_some_iff_prevIn_eq_some hndL).mp (hn_eq.trans hn)
              simp only [flipMidFun, hy_not_old, hy_mem, ↓reduceIte, flipSlotNew, hy_not_pre,
                Bool.false_eq_true, hne_head]
              unfold slotPrev; rw [hsly, hpr_L]
  | atBmOld | atBmNew | atBoOld =>
      cases s <;> simp [flipMidFun, hnot_old, hmem, flipSlotNew]

theorem flipMidFun_involutive {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) :
    Function.Involutive (flipMidFun Φ env bp old stA stB) := by
  intro x
  cases x with
  | wire w s =>
      exact flipMidFun_inv_outside env bp old stA stB (.wire w s) (fun _ => by simp) (fun _ _ h => by cases h)
  | top t =>
      exact flipMidFun_inv_outside env bp old stA stB (.top t) (fun _ => by simp) (fun _ _ h => by cases h)
  | bit b v =>
      by_cases hb : b = bp
      · subst hb; exact flipMidFun_inv_bit env b old stA stB v
      · exact flipMidFun_inv_outside env bp old stA stB (.bit b v) (fun _ h => hb (by cases h; rfl)) (fun _ _ h => by cases h)
  | slot lk s =>
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · exact flipMidFun_inv_slotOld env bp old stA stB lk s h1
      by_cases h2 : lk ∈ bitSlotList Φ bp (!old)
      · exact flipMidFun_inv_slotNew env bp old stA stB lk s h2
      · exact flipMidFun_inv_outside env bp old stA stB (.slot lk s) (fun _ h => by cases h)
          (fun _ _ h => by cases h; exact ⟨h1, h2⟩)

-- Section 4: Entry Equivalence, Single-Collision Lemma, and `ChainTrap`

theorem flipMidFun_eq_unpair_bsw {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (henv : env bp = old) :
    flipMidFun Φ env bp old (.shiftPre [] (bitSlotList Φ bp old) rfl) .atBsw =
      unpair (baseMatch Φ env) (.bit bp .bsw) (.bit bp (bitA old)) := by
  funext x
  cases x with
  | wire w s => simp [flipMidFun, unpair]
  | top t => simp [flipMidFun, unpair]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        cases old <;> cases v <;>
          simp [flipMidFun, flipBitVert, unpair, baseMatch, bitVal, bitA, bitB, bitE,
            bitBm, bitBo, bitAo, henv]
      · simp [flipMidFun, hb, unpair]
  | slot lk s =>
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · have ⟨ha, hb, hp⟩ := (mem_bitSlotList_iff Φ bp old lk).mp h1
        have hval : (lockPol Φ lk != env (.var (lockVar Φ lk))) = false := by
          rw [hp, ← hb, henv]; simp
        simp [flipMidFun, h1, flipSlotOld, unpair, baseMatch, slotVal, ha, hval]
      · by_cases h2 : lk ∈ bitSlotList Φ bp (!old)
        · have ⟨ha, hb, hp⟩ := (mem_bitSlotList_iff Φ bp (!old) lk).mp h2
          have hval : (lockPol Φ lk != env (.var (lockVar Φ lk))) = true := by
            rw [hp, ← hb, henv]; cases old <;> rfl
          cases s <;> simp [flipMidFun, h1, h2, flipSlotNew, unpair, baseMatch, slotVal, ha, hval]
        · simp [flipMidFun, h1, h2, unpair]

theorem noSingleB_of_pair_singles {Φ : QBF} {f : QCore Φ → QCore Φ} {u v : QCore Φ}
    (hinv : Function.Involutive f) (hsr : SideRespect Φ f)
    (hside : qSide Φ u ≠ qSide Φ v)
    (hu : f u = u) (hv : f v = v)
    (huniqB : ∀ x, qSide Φ x = false → f x = x → x = u ∨ x = v) :
    NoSingleB Φ (coreMoveFun f u v) := by
  have hne : u ≠ v := fun h => hside (by rw [h])
  refine ⟨coreMoveFun_involutive hinv hne (by rw [hu]; exact hne),
          coreMoveFun_sideRespect hsr hside, ?_⟩
  intro x hxs hfx
  have hnotu : x ≠ u := fun h => by
    subst h; simp [coreMoveFun] at hfx; exact hne hfx.symm
  have hnotv : x ≠ v := fun h => by
    subst h; simp [coreMoveFun, hne.symm] at hfx; exact hne hfx
  have hfx' : f x = x := by
    simpa [coreMoveFun, hnotu, hnotv, hu, hv] using hfx
  rcases huniqB x hxs hfx' with rfl | rfl
  · exact hnotu rfl
  · exact hnotv rfl

/-- Dead trap inside `chain old` of bit `bp`, entered when `bsw → a_old` fires after `uA` has
already advanced past `a_old`. Every step either stays in `ChainTrap` or enters `NoSingleB`. -/
def ChainTrap (Φ : QBF) (bp : BitId Φ) (old : Bool) (f : QCore Φ → QCore Φ) : Prop :=
  Function.Involutive f ∧
  SideRespect Φ f ∧
  (∃ uB, qSide Φ uB = false ∧
    (uB = .bit bp (bitB old) ∨ ∃ lk ∈ bitSlotList Φ bp old, uB = .slot lk false) ∧
    (∀ x, qSide Φ x = false → (f x = x ↔ x = uB))) ∧
  (∀ x, qSide Φ x = true → f x = x →
    x = .bit bp (bitE old) ∨ ∃ lk ∈ bitSlotList Φ bp old, x = .slot lk true) ∧
  f (.bit bp (bitBm (!old))) = .bit bp (bitAo old) ∧
  (∀ lk ∈ bitSlotList Φ bp old,
    f (.slot lk true) = .slot lk true ∨ f (.slot lk true) = .slot lk false ∨ f (.slot lk true) = slotNext Φ lk) ∧
  (∀ lk ∈ bitSlotList Φ bp old,
    f (.bit (lockBit lk) .bsw) = .bit (lockBit lk) .a0)

theorem chainTrap_not_target {Φ : QBF} {bp : BitId Φ} {old : Bool} {f : QCore Φ → QCore Φ}
    (h : ChainTrap Φ bp old f) : f ≠ targetCore Φ := by
  intro heq; subst heq
  obtain ⟨_, _, ⟨uB, _, huB_loc, huniq⟩, _⟩ := h
  have hfin : QCore.top .finB = uB := (huniq (.top .finB) rfl).mp rfl
  rcases huB_loc with h1 | ⟨_, _, h1⟩ <;> rw [h1] at hfin <;> cases hfin

private theorem slotNext_mem_or_bitB {Φ : QBF} {bp : BitId Φ} {pol : Bool} {lk : LockId Φ}
    (hmem : lk ∈ bitSlotList Φ bp pol) :
    slotNext Φ lk = .bit bp (bitB pol) ∨
      ∃ lk' ∈ bitSlotList Φ bp pol, slotNext Φ lk = .slot lk' false := by
  have ⟨hsl, hvar, hpol⟩ := slotList_eq_bitSlotList_of_mem hmem
  unfold slotNext; rw [hsl]
  cases hn : nextIn lk (bitSlotList Φ bp pol) with
  | none => left; rw [hvar, hpol]; rfl
  | some lk' => right; exact ⟨lk', nextIn_mem_right hn, rfl⟩

theorem chainTrap_step {Φ : QBF} {bp : BitId Φ} {old : Bool} {f f' : QCore Φ → QCore Φ}
    (h : ChainTrap Φ bp old f) (hs : QStep Φ f f') :
    ChainTrap Φ bp old f' ∨ NoSingleB Φ f' := by
  obtain ⟨u, v, hfire, rfl⟩ := hs
  obtain ⟨hvL, hfu, hcases⟩ := hfire
  obtain ⟨hinv, hsr, ⟨uB, huBs, huB_loc, huniqB⟩, huA_loc, hbm, hslotT, hlock⟩ := h
  have hside : qSide Φ u ≠ qSide Φ v := (qBipCore Φ).L_side_ne u v hvL
  have hne : u ≠ v := fun heq => hside (by rw [heq])
  rcases hcases with hfv | ⟨w, hwL, hfv, hnot22⟩
  · right
    exact noSingleB_of_pair_singles hinv hsr hside hfu hfv (fun x hxs hfx => by
      have hx : x = uB := (huniqB x hxs).mp hfx
      subst hx
      cases huS : qSide Φ u
      · left; exact ((huniqB u huS).mp hfu).symm
      · right
        have hvS : qSide Φ v = false := by cases hvs : qSide Φ v <;> simp_all
        exact ((huniqB v hvS).mp hfv).symm)
  · left
    have hinv' := coreMoveFun_involutive hinv hne (by rw [hfu]; exact hne)
    have hsr' := coreMoveFun_sideRespect hsr hside
    have hside_w : qSide Φ w = qSide Φ u := by
      have hwv : qSide Φ v ≠ qSide Φ w := (qBipCore Φ).L_side_ne v w hwL
      cases hu' : qSide Φ u <;> cases hv' : qSide Φ v <;> cases hw' : qSide Φ w <;>
        first | rfl | exact absurd (hu'.trans hv'.symm) hside | exact absurd (hv'.trans hw'.symm) hwv
    have hne_wu : w ≠ u := fun hwu => by
      have : f v = u := hfv.trans hwu
      have := congrArg f this; rw [hinv, hfu] at this; exact hne this.symm
    have hne_wv : w ≠ v := fun hwv => by
      have : qSide Φ v ≠ qSide Φ w := (qBipCore Φ).L_side_ne v w hwL
      exact this (by rw [hwv])
    have hfw : f w = v := by rw [← hfv, hinv]
    cases huS : qSide Φ u with
    | false =>
        have hu_eq : u = uB := (huniqB u huS).mp hfu
        subst hu_eq
        rcases huB_loc with rfl | ⟨lk, hlk_mem, rfl⟩
        · have hv_eq : v = .bit bp (bitE old) := by
            cases old <;> simpa [bitB, bitE, qL] using hvL
          subst hv_eq
          have hw_eq : w = .bit bp (bitBm (!old)) := by
            cases old <;> simpa [bitE, bitBm, qL] using hwL
          subst hw_eq
          have : f (.bit bp (bitBm (!old))) = .bit bp (bitE old) := hfw
          rw [hbm] at this; cases old <;> cases this
        · have hv_eq : v = .slot lk true := by simpa [qL] using hvL
          subst hv_eq
          have hw_eq : w = slotNext Φ lk := by
            rcases hslotT lk hlk_mem with h1 | h2 | h3
            · rw [h1] at hfv; exact absurd hfv.symm hne_wv
            · rw [h2] at hfv; exact absurd hfv.symm hne_wu
            · rw [h3] at hfv; exact hfv.symm
          subst hw_eq
          have hcm_fix : ∀ x, coreMoveFun f (.slot lk false) (.slot lk true) x = x ↔
              (x = slotNext Φ lk ∨ (f x = x ∧ x ≠ .slot lk false ∧ x ≠ .slot lk true)) := by
            intro x
            by_cases hx1 : x = .slot lk false
            · subst hx1; simp [coreMoveFun, hne, hne_wu.symm]
            by_cases hx2 : x = .slot lk true
            · subst hx2; simp [coreMoveFun, hne.symm, hne_wv.symm]
            by_cases hx3 : x = slotNext Φ lk
            · subst hx3; simp [coreMoveFun, hne_wu, hne_wv, hfu, hfv]
            · simp [coreMoveFun, hx1, hx2, hx3, hfu, hfv]
          have hw_loc := slotNext_mem_or_bitB hlk_mem
          have hbm_ne_w : .bit bp (bitBm (!old)) ≠ slotNext Φ lk := by
            rcases hw_loc with h | ⟨_, _, h⟩ <;> rw [h] <;> cases old <;> simp [bitB, bitBm]
          refine ⟨hinv', hsr', ⟨slotNext Φ lk, qSide_slotNext Φ lk, hw_loc, fun x hxs => ?_⟩, ?_, ?_, ?_, ?_⟩
          · rw [hcm_fix]
            constructor
            · rintro (rfl | ⟨hfx, hxu, _⟩)
              · rfl
              · exact absurd ((huniqB x hxs).mp hfx) hxu
            · rintro rfl; left; rfl
          · intro x hxs hfx
            rw [hcm_fix] at hfx
            rcases hfx with rfl | ⟨hfx', _, _⟩
            · rw [qSide_slotNext] at hxs; cases hxs
            · exact huA_loc x hxs hfx'
          · simp only [coreMoveFun, hfu, hfv]
            have h1 : QCore.bit bp (bitBm (!old)) ≠ .slot lk false := by simp
            have h2 : QCore.bit bp (bitBm (!old)) ≠ .slot lk true := by simp
            simp [h1, h2, hbm_ne_w, hbm]
          · intro lk' hlk'
            by_cases heq : lk' = lk
            · subst heq; right; left; simp [coreMoveFun]
            · have h1 : QCore.slot lk' true ≠ .slot lk false := by simp
              have h2 : QCore.slot lk' true ≠ .slot lk true := by simp [heq]
              have h3 : QCore.slot lk' true ≠ slotNext Φ lk := fun h => by
                have := congrArg (qSide Φ) h; rw [qSide_slotNext] at this; cases this
              simp only [coreMoveFun, h1, h2, h3, hfu, hfv, ↓reduceIte]
              exact hslotT lk' hlk'
          · intro lk' hlk'
            have h1 : QCore.bit (lockBit lk') .bsw ≠ .slot lk false := by simp
            have h2 : QCore.bit (lockBit lk') .bsw ≠ .slot lk true := by simp
            have h3 : QCore.bit (lockBit lk') .bsw ≠ slotNext Φ lk := by
              rcases hw_loc with h | ⟨_, _, h⟩ <;> rw [h] <;> cases old <;> simp [bitB]
            simp only [coreMoveFun, h1, h2, h3, hfu, hfv, ↓reduceIte]
            exact hlock lk' hlk'
    | true =>
        rcases huA_loc u huS hfu with rfl | ⟨lk, hlk_mem, rfl⟩
        · have hv_eq : v = .bit bp (bitBm (!old)) := by
            cases old <;> simpa [bitE, bitBm, qL] using hvL
          subst hv_eq
          rw [hbm] at hfv; subst hfv
          cases old <;> simp [bitBm, bitAo, qL] at hwL
        · have hact : lockActive Φ lk = true := ((mem_bitSlotList_iff Φ bp old lk).mp hlk_mem).1
          simp only [qBipCore, qL, hact, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvL
          rcases hvL with rfl | rfl
          · have hv_loc := slotNext_mem_or_bitB hlk_mem
            have hw_loc : w = .bit bp (bitE old) ∨ ∃ lk' ∈ bitSlotList Φ bp old, w = .slot lk' true := by
              rcases hv_loc with hv | ⟨lk', hlk', hv⟩
              · rw [hv] at hwL; left; cases old <;> simpa [bitB, bitE, qL] using hwL
              · rw [hv] at hwL; right; exact ⟨lk', hlk', by simpa [qL] using hwL⟩
            have hcm_fix : ∀ x, coreMoveFun f (.slot lk true) (slotNext Φ lk) x = x ↔
                (x = w ∨ (f x = x ∧ x ≠ .slot lk true ∧ x ≠ slotNext Φ lk)) := by
              intro x
              by_cases hx1 : x = .slot lk true
              · subst hx1; simp [coreMoveFun, hne, hne.symm, hne_wu.symm]
              by_cases hx2 : x = slotNext Φ lk
              · subst hx2; simp [coreMoveFun, hne, hne.symm, hne_wv.symm]
              by_cases hx3 : x = w
              · subst hx3; simp [coreMoveFun, hne_wu, hne_wv, hfu, hfv]
              · simp [coreMoveFun, hx1, hx2, hx3, hfu, hfv]
            have huB_ne_v : uB ≠ slotNext Φ lk := fun heq => by
              have : f (slotNext Φ lk) = slotNext Φ lk := heq ▸ ((huniqB uB huBs).mpr rfl)
              rw [hfv] at this; exact hne_wv this
            have hbm_ne_v : .bit bp (bitBm (!old)) ≠ slotNext Φ lk := by
              rcases hv_loc with hv | ⟨_, _, hv⟩ <;> rw [hv] <;> cases old <;> simp [bitB, bitBm]
            have hbm_ne_w : .bit bp (bitBm (!old)) ≠ w := by
              rcases hw_loc with rfl | ⟨_, _, rfl⟩ <;> cases old <;> simp [bitBm, bitE]
            refine ⟨hinv', hsr', ⟨uB, huBs, huB_loc, fun x hxs => ?_⟩, ?_, ?_, ?_, ?_⟩
            · rw [hcm_fix]
              constructor
              · rintro (rfl | ⟨hfx, _, _⟩)
                · rw [hside_w] at hxs; cases hxs
                · exact (huniqB x hxs).mp hfx
              · intro hx; subst hx; right
                exact ⟨(huniqB x hxs).mpr rfl, (fun h => by rw [h] at hxs; cases hxs), huB_ne_v⟩
            · intro x hxs hfx
              rw [hcm_fix] at hfx
              rcases hfx with rfl | ⟨hfx', _, _⟩
              · exact hw_loc
              · exact huA_loc x hxs hfx'
            · simp only [coreMoveFun, hfu, hfv]
              have h1 : QCore.bit bp (bitBm (!old)) ≠ .slot lk true := by simp
              simp [h1, hbm_ne_v, hbm_ne_w, hbm]
            · intro lk' hlk'
              by_cases heq1 : lk' = lk
              · subst heq1; right; right; simp [coreMoveFun]
              by_cases heq2 : QCore.slot lk' true = w
              · left; simp [coreMoveFun, hne_wu, hne_wv, hfu, hfv, heq2]
              · have h1 : QCore.slot lk' true ≠ .slot lk true := by simp [heq1]
                have h2 : QCore.slot lk' true ≠ slotNext Φ lk := fun h => by
                  have := congrArg (qSide Φ) h; rw [qSide_slotNext] at this; cases this
                simp only [coreMoveFun, h1, h2, heq2, hfu, hfv, ↓reduceIte]
                exact hslotT lk' hlk'
            · intro lk' hlk'
              have h1 : QCore.bit (lockBit lk') .bsw ≠ .slot lk true := by simp
              have h2 : QCore.bit (lockBit lk') .bsw ≠ slotNext Φ lk := by
                rcases hv_loc with hv | ⟨_, _, hv⟩ <;> rw [hv] <;> cases old <;> simp [bitB]
              have h3 : QCore.bit (lockBit lk') .bsw ≠ w := by
                rcases hw_loc with rfl | ⟨_, _, rfl⟩ <;> cases old <;> simp [bitE]
              simp only [coreMoveFun, h1, h2, h3, hfu, hfv, ↓reduceIte]
              exact hlock lk' hlk'
          · exfalso
            rw [hlock lk hlk_mem] at hfv; subst hfv
            have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
              cases lk with
              | inl v => simp [lockBit, bitBswIn, lockActive] at hact ⊢; exact hact
              | inr q => simp [lockBit, bitBswIn]
            exact hnot22 (by simp [qH, qL, hbsw, idxOfDec])

-- Section 5: `FlipInvRaw` and `coreMoveFun` Transition Equalities

/-- Raw structural invariant for an active bit-flip of `bp` from `old` to `!old` on `env`. -/
inductive FlipInvRaw (Φ : QBF) (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool) :
    (QCore Φ → QCore Φ) → Prop where
  | mid (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old) :
      FlipInvRaw Φ env bp old (flipMidFun Φ env bp old stA stB)
  | am :
      FlipInvRaw Φ env bp old (flipAmFun Φ env bp old)
  | postAm :
      FlipInvRaw Φ env bp old (postAmMatch env bp old)

theorem flipInvRaw_not_target {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ} {old : Bool}
    {f : QCore Φ → QCore Φ} (h : FlipInvRaw Φ env bp old f) : f ≠ targetCore Φ := by
  cases h with
  | mid stA stB =>
      intro heq
      have hfin : flipMidFun Φ env bp old stA stB (.top .finB) = .top .finB :=
        congrFun heq (.top .finB)
      rcases (flipMidFun_fixed_iff env bp old stA stB (.top .finB)).mp hfin with hA | hB
      · cases stA with
        | shiftPre pre _ _ => cases hgl : pre.getLast? <;> simp [flipMidUA, hgl] at hA
        | atE => simp [flipMidUA] at hA
      · cases stB with
        | unshiftPre _ suf _ => cases hhd : suf.head? <;> simp [flipMidUB, hhd] at hB
        | atBsw | atBmOld | atBmNew | atBoOld => simp [flipMidUB] at hB
  | am =>
      intro heq
      have hfin : flipAmFun Φ env bp old (.top .finB) = .top .finB := congrFun heq (.top .finB)
      have hfix := (flipAmFun_fixed_iff env bp old (.top .finB)).mp hfin
      simp at hfix
  | postAm =>
      intro heq
      have hfin : postAmMatch env bp old (.top .finB) = .top .finB := congrFun heq (.top .finB)
      have hfix := (postAmMatch_fixed_iff env bp old (.top .finB)).mp hfin
      simp at hfix

theorem coreMoveFun_flipMid_shift_cons {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (pre : List (LockId Φ)) (lk : LockId Φ) (suf' : List (LockId Φ))
    (hsplit : bitSlotList Φ bp old = pre ++ lk :: suf') (stB : FlipBStage Φ bp old) :
    coreMoveFun (flipMidFun Φ env bp old (.shiftPre pre (lk :: suf') hsplit) stB)
      (flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit)) (.slot lk false) =
      flipMidFun Φ env bp old (.shiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) stB := by
  have hnd : (pre ++ lk :: suf').Nodup := hsplit ▸ bitSlotList_nodup Φ bp old
  have hlk_mem : lk ∈ bitSlotList Φ bp old := by rw [hsplit]; simp
  have hlk_not_pre : lk ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 lk h lk (by simp) rfl
  have ⟨hsl_lk, hvar_lk, hpol_lk⟩ := slotList_eq_bitSlotList_of_mem hlk_mem
  have hpr_lk : prevIn lk (bitSlotList Φ bp old) = pre.getLast? := by
    rw [hsplit]; exact prevIn_append_cons hnd
  have hslotPrev_lk : slotPrev Φ lk = flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
    unfold slotPrev flipMidUA; rw [hsl_lk, hpr_lk]
    cases hgl : pre.getLast? <;> simp [hgl, hvar_lk, hpol_lk, bitA]
  have huA_fix := flipMidFun_uA env bp old (.shiftPre pre (lk :: suf') hsplit) stB
  have hflkF : flipMidFun Φ env bp old (.shiftPre pre (lk :: suf') hsplit) stB (.slot lk false) = .slot lk true := by
    simp [flipMidFun, hlk_mem, flipSlotOld, hlk_not_pre]
  funext x
  simp only [coreMoveFun, huA_fix, hflkF]
  cases x with
  | wire w s =>
      have h1 : QCore.wire w s ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
        simp only [flipMidUA]; cases pre.getLast? <;> simp
      simp [h1, flipMidFun]
  | top t =>
      have h1 : QCore.top t ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
        simp only [flipMidUA]; cases pre.getLast? <;> simp
      simp [h1, flipMidFun]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        by_cases hpre : pre = []
        · subst hpre
          cases old <;> cases v <;>
            simp [flipMidFun, flipBitVert, flipMidUA, bitA, bitB, bitE, bitBm, bitBo, bitAo]
        · obtain ⟨h, hhd⟩ : ∃ h, pre.head? = some h := by
            cases h0 : pre.head? with
            | none => exact absurd (List.head?_eq_none_iff.mp h0) hpre
            | some h => exact ⟨h, rfl⟩
          have hhd_app : (pre ++ [lk]).head? = some h := by
            rw [List.head?_append_of_ne_nil _ hpre, hhd]
          have h1 : QCore.bit b v ≠ flipMidUA b old (.shiftPre pre (lk :: suf') hsplit) := by
            simp only [flipMidUA]
            cases hgl : pre.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hpre
            | some t => simp
          cases old <;> cases v <;>
            simp [h1, hhd, hhd_app, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · have h1 : QCore.bit b v ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
          simp only [flipMidUA]; cases pre.getLast? <;> simp [hb]
        simp [h1, flipMidFun, hb]
  | slot lk' s =>
      by_cases h1 : lk' ∈ bitSlotList Φ bp old
      · by_cases heq : lk' = lk
        · subst lk'
          have hneA : QCore.slot lk false ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
            simp only [flipMidUA]; cases pre.getLast? <;> simp
          have hneT : QCore.slot lk true ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
            simp only [flipMidUA]
            cases hgl : pre.getLast? with
            | none => simp
            | some t =>
                intro h; cases h
                exact hlk_not_pre (List.mem_of_getLast? hgl)
          cases s
          · simp [hneA, flipMidFun, h1, flipSlotOld, hslotPrev_lk]
          · simp [hneT, flipMidFun, h1, flipSlotOld]
        · have hmem_app : (lk' ∈ pre ++ [lk]) ↔ lk' ∈ pre := by simp [heq]
          by_cases hgl : pre.getLast? = some lk'
          · have hlk'_pre : lk' ∈ pre := List.mem_of_getLast? hgl
            have ⟨hsl', _, _⟩ := slotList_eq_bitSlotList_of_mem h1
            have hn' : nextIn lk' (bitSlotList Φ bp old) = some lk :=
              (nextIn_eq_some_iff_prevIn_eq_some (bitSlotList_nodup Φ bp old)).mpr (hpr_lk.trans hgl)
            have hsn' : slotNext Φ lk' = .slot lk false := by unfold slotNext; rw [hsl', hn']
            cases s
            · simp [flipMidUA, hgl, heq, flipMidFun, h1, flipSlotOld, hmem_app]
            · simp [flipMidUA, hgl, Ne.symm heq, flipMidFun, h1, flipSlotOld, hmem_app, hlk'_pre, hsn']
          · cases s
            · have hneA : QCore.slot lk' false ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
                simp only [flipMidUA]; cases pre.getLast? <;> simp
              simp [hneA, heq, flipMidFun, h1, flipSlotOld, hmem_app]
            · have hneA : QCore.slot lk' true ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
                simp only [flipMidUA]
                cases hgl' : pre.getLast? with
                | none => simp
                | some t => intro h; cases h; exact hgl hgl'
              simp [hneA, heq, Ne.symm heq, flipMidFun, h1, flipSlotOld, hmem_app, hgl]
      · have hneA : QCore.slot lk' s ≠ flipMidUA bp old (.shiftPre pre (lk :: suf') hsplit) := by
          simp only [flipMidUA]
          cases hgl : pre.getLast? with
          | none => simp
          | some t =>
              intro h; cases h
              exact h1 (by rw [hsplit]; exact List.mem_append_left _ (List.mem_of_getLast? hgl))
        have hneLk : lk' ≠ lk := fun h => h1 (h ▸ hlk_mem)
        simp [hneA, hneLk, flipMidFun, h1]

theorem coreMoveFun_flipMid_shift_nil {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (pre : List (LockId Φ))
    (hsplit : bitSlotList Φ bp old = pre ++ []) (stB : FlipBStage Φ bp old) :
    coreMoveFun (flipMidFun Φ env bp old (.shiftPre pre [] hsplit) stB)
      (flipMidUA bp old (.shiftPre pre [] hsplit)) (.bit bp (bitB old)) =
      flipMidFun Φ env bp old .atE stB := by
  have hpre_eq : pre = bitSlotList Φ bp old := by simpa using hsplit.symm
  subst hpre_eq
  have huA_fix := flipMidFun_uA env bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) stB
  have hfb : flipMidFun Φ env bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) stB (.bit bp (bitB old)) =
      .bit bp (bitE old) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
  have hct : chainTail Φ bp old = flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
    rw [chainTail_eq_bitSlotList]; unfold flipMidUA
    cases hgl : (bitSlotList Φ bp old).getLast? <;> simp [hgl, bitA]
  funext x
  simp only [coreMoveFun, huA_fix, hfb]
  cases x with
  | wire w s =>
      have h1 : QCore.wire w s ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
        simp only [flipMidUA]; cases (bitSlotList Φ bp old).getLast? <;> simp
      simp [h1, flipMidFun]
  | top t =>
      have h1 : QCore.top t ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
        simp only [flipMidUA]; cases (bitSlotList Φ bp old).getLast? <;> simp
      simp [h1, flipMidFun]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        by_cases hL : bitSlotList Φ b old = []
        · cases old <;> cases v <;>
            simp [flipMidFun, flipBitVert, flipMidUA, hL, chainHead_eq_bitSlotList,
              chainTail_eq_bitSlotList, bitA, bitB, bitE, bitBm, bitBo, bitAo]
        · obtain ⟨h, hhd⟩ : ∃ h, (bitSlotList Φ b old).head? = some h := by
            cases h0 : (bitSlotList Φ b old).head? with
            | none => exact absurd (List.head?_eq_none_iff.mp h0) hL
            | some h => exact ⟨h, rfl⟩
          have h1 : QCore.bit b v ≠ flipMidUA b old (.shiftPre (bitSlotList Φ b old) [] hsplit) := by
            simp only [flipMidUA]
            cases hgl : (bitSlotList Φ b old).getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hL
            | some t => simp
          cases old <;> cases v <;>
            simp [h1, hct, hhd, flipMidFun, flipBitVert, chainHead_eq_bitSlotList,
              bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · have h1 : QCore.bit b v ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
          simp only [flipMidUA]; cases (bitSlotList Φ bp old).getLast? <;> simp [hb]
        simp [h1, flipMidFun, hb]
  | slot lk s =>
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · by_cases hgl : (bitSlotList Φ bp old).getLast? = some lk
        · have hsn := slotNext_of_last hgl
          cases s
          · simp [flipMidUA, hgl, flipMidFun, h1, flipSlotOld]
          · simp [flipMidUA, hgl, flipMidFun, h1, flipSlotOld, hsn]
        · cases s
          · have hneA : QCore.slot lk false ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
              simp only [flipMidUA]; cases (bitSlotList Φ bp old).getLast? <;> simp
            simp [hneA, flipMidFun, h1, flipSlotOld]
          · have hneA : QCore.slot lk true ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
              simp only [flipMidUA]
              cases hgl' : (bitSlotList Φ bp old).getLast? with
              | none => simp
              | some t => intro h; cases h; exact hgl hgl'
            simp [hneA, flipMidFun, h1, flipSlotOld, hgl]
      · have hneA : QCore.slot lk s ≠ flipMidUA bp old (.shiftPre (bitSlotList Φ bp old) [] hsplit) := by
          simp only [flipMidUA]
          cases hgl : (bitSlotList Φ bp old).getLast? with
          | none => simp
          | some t => intro h; cases h; exact h1 (List.mem_of_getLast? hgl)
        simp [hneA, flipMidFun, h1]

private theorem coreMoveFun_flipMid_bsw {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) :
    coreMoveFun (flipMidFun Φ env bp old stA .atBsw) (.bit bp .bsw) (.bit bp (bitA (!old))) =
      flipMidFun Φ env bp old stA (.unshiftPre [] (bitSlotList Φ bp (!old)) rfl) := by
  have hub : flipMidFun Φ env bp old stA .atBsw (.bit bp .bsw) = .bit bp .bsw :=
    flipMidFun_uB env bp old stA .atBsw
  have ha : flipMidFun Φ env bp old stA .atBsw (.bit bp (bitA (!old))) = chainHead Φ bp (!old) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
  funext x
  simp only [coreMoveFun, hub, ha]
  cases x with
  | wire w s =>
      have hne : QCore.wire w s ≠ chainHead Φ bp (!old) := by
        rw [chainHead_eq_bitSlotList]; cases (bitSlotList Φ bp (!old)).head? <;> simp
      simp [hne, flipMidFun]
  | top t =>
      have hne : QCore.top t ≠ chainHead Φ bp (!old) := by
        rw [chainHead_eq_bitSlotList]; cases (bitSlotList Φ bp (!old)).head? <;> simp
      simp [hne, flipMidFun]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        cases hhd : (bitSlotList Φ b (!old)).head? with
        | none =>
            have hnil : bitSlotList Φ b (!old) = [] := List.head?_eq_none_iff.mp hhd
            cases old <;> simp at hhd hnil <;> cases v <;>
              simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo,
                chainHead_eq_bitSlotList, chainTail_eq_bitSlotList, hhd]
        | some lk =>
            cases old <;> simp at hhd <;> cases v <;>
              simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo,
                chainHead_eq_bitSlotList, hhd]
      · have hne : QCore.bit b v ≠ chainHead Φ bp (!old) := by
          intro h; exact hb (chainHead_bit_eq h.symm).symm
        simp [hne, flipMidFun, hb]
  | slot lk s =>
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · have hne : QCore.slot lk s ≠ chainHead Φ bp (!old) := by
          rw [chainHead_eq_bitSlotList]
          cases hhd : (bitSlotList Φ bp (!old)).head? with
          | none => simp
          | some lk0 =>
              intro h; cases h
              exact bitSlotList_disjoint Φ bp old lk h1 (List.mem_of_head? hhd)
        simp [hne, flipMidFun, h1]
      · by_cases h2 : lk ∈ bitSlotList Φ bp (!old)
        · cases s
          · rw [chainHead_eq_bitSlotList]
            cases hhd : (bitSlotList Φ bp (!old)).head? with
            | none => simp [flipMidFun, h1, h2, flipSlotNew, hhd]
            | some lk0 =>
                by_cases heq : lk = lk0
                · subst lk; simp [flipMidFun, h1, h2, flipSlotNew, hhd]
                · simp [heq, Ne.symm heq, flipMidFun, h1, h2, flipSlotNew, hhd]
          · have hne : QCore.slot lk true ≠ chainHead Φ bp (!old) := by
              rw [chainHead_eq_bitSlotList]; cases (bitSlotList Φ bp (!old)).head? <;> simp
            simp [hne, flipMidFun, h1, h2, flipSlotNew]
        · have hne : QCore.slot lk s ≠ chainHead Φ bp (!old) := by
            rw [chainHead_eq_bitSlotList]
            cases hhd : (bitSlotList Φ bp (!old)).head? with
            | none => simp
            | some lk0 => intro h; cases h; exact h2 (List.mem_of_head? hhd)
          simp [hne, flipMidFun, h1, h2]

private theorem coreMoveFun_flipMid_unshift_cons {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old)
    (pre : List (LockId Φ)) (lk : LockId Φ) (suf' : List (LockId Φ))
    (hsplit : bitSlotList Φ bp (!old) = pre ++ lk :: suf') :
    coreMoveFun (flipMidFun Φ env bp old stA (.unshiftPre pre (lk :: suf') hsplit))
      (.slot lk false) (.slot lk true) =
      flipMidFun Φ env bp old stA (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
  have hnd : (pre ++ lk :: suf').Nodup := hsplit ▸ bitSlotList_nodup Φ bp (!old)
  have hlk_mem : lk ∈ bitSlotList Φ bp (!old) := by rw [hsplit]; simp
  have hlk_not_old : lk ∉ bitSlotList Φ bp old := fun h => bitSlotList_disjoint Φ bp old lk h hlk_mem
  have hlk_not_pre : lk ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 lk h lk (by simp) rfl
  have ⟨hsl_lk, hvar_lk, hpol_lk⟩ := slotList_eq_bitSlotList_of_mem hlk_mem
  have hn_lk : nextIn lk (bitSlotList Φ bp (!old)) = suf'.head? := by
    rw [hsplit]; exact nextIn_append_cons hnd
  have hsn_lk : slotNext Φ lk = flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
    unfold slotNext flipMidUB; rw [hsl_lk, hn_lk]
    cases hhd : suf'.head? <;> simp [hhd, hvar_lk, hpol_lk, bitB]
  have hfF : flipMidFun Φ env bp old stA (.unshiftPre pre (lk :: suf') hsplit) (.slot lk false) = .slot lk false := by
    simp [flipMidFun, hlk_not_old, hlk_mem, flipSlotNew, hlk_not_pre]
  have hfT : flipMidFun Φ env bp old stA (.unshiftPre pre (lk :: suf') hsplit) (.slot lk true) = slotNext Φ lk := by
    simp [flipMidFun, hlk_not_old, hlk_mem, flipSlotNew, hlk_not_pre]
  funext x
  simp only [coreMoveFun, hfF, hfT, hsn_lk]
  cases x with
  | wire w s =>
      have hne : QCore.wire w s ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
        simp only [flipMidUB]; cases suf'.head? <;> simp
      simp [hne, flipMidFun]
  | top t =>
      have hne : QCore.top t ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
        simp only [flipMidUB]; cases suf'.head? <;> simp
      simp [hne, flipMidFun]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        cases hhd : suf'.head? with
        | none =>
            cases old <;> cases v <;>
              simp [flipMidFun, flipBitVert, flipMidUB, hhd, bitA, bitB, bitE, bitBm, bitBo, bitAo]
        | some lk2 =>
            cases old <;> cases v <;>
              simp [flipMidFun, flipBitVert, flipMidUB, hhd, bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · have hne : QCore.bit b v ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
          simp only [flipMidUB]; cases suf'.head? <;> simp [hb]
        simp [hne, flipMidFun, hb]
  | slot lk' s =>
      by_cases h1 : lk' ∈ bitSlotList Φ bp old
      · have hneLk : lk' ≠ lk := fun h => hlk_not_old (h ▸ h1)
        have hneB : QCore.slot lk' s ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
          simp only [flipMidUB]
          cases hhd : suf'.head? with
          | none => simp
          | some lk2 =>
              intro h; cases h
              exact bitSlotList_disjoint Φ bp old lk' h1 (by rw [hsplit]; simp [List.mem_of_head? hhd])
        simp [hneLk, hneB, flipMidFun, h1]
      · by_cases h2 : lk' ∈ bitSlotList Φ bp (!old)
        · by_cases heq : lk' = lk
          · subst lk'
            have hneB : QCore.slot lk s ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
              simp only [flipMidUB]
              cases hhd : suf'.head? with
              | none => simp
              | some lk2 =>
                  intro h; cases h
                  have hnd_s : (lk :: suf').Nodup := (List.nodup_append.mp hnd).2.1
                  exact (List.nodup_cons.mp hnd_s).1 (List.mem_of_head? hhd)
            cases s <;> simp [flipMidFun, h1, h2, flipSlotNew]
          · have hmem_app : (lk' ∈ pre ++ [lk]) ↔ lk' ∈ pre := by simp [heq]
            cases s
            · cases hhd : suf'.head? with
              | none => simp [heq, Ne.symm heq, flipMidUB, hhd, flipMidFun, h1, h2, flipSlotNew, hmem_app]
              | some lk2 =>
                  by_cases heq2 : lk' = lk2
                  · subst lk'
                    have hlk2_not_pre : lk2 ∉ pre := fun h =>
                      (List.nodup_append.mp hnd).2.2 lk2 h lk2 (by simp [List.mem_of_head? hhd]) rfl
                    simp [heq, flipMidUB, hhd, flipMidFun, h1, h2, flipSlotNew, hmem_app, hlk2_not_pre]
                  · simp [heq, Ne.symm heq, heq2, Ne.symm heq2, flipMidUB, hhd, flipMidFun, h1, h2, flipSlotNew, hmem_app]
            · have hneB : QCore.slot lk' true ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
                simp only [flipMidUB]; cases suf'.head? <;> simp
              simp [heq, hneB, flipMidFun, h1, h2, flipSlotNew, hmem_app]
        · have hneLk : lk' ≠ lk := fun h => h2 (h ▸ hlk_mem)
          have hneB : QCore.slot lk' s ≠ flipMidUB bp old (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit)) := by
            simp only [flipMidUB]
            cases hhd : suf'.head? with
            | none => simp
            | some lk2 => intro h; cases h; exact h2 (by rw [hsplit]; simp [List.mem_of_head? hhd])
          simp [hneLk, hneB, flipMidFun, h1, h2]

private theorem coreMoveFun_flipMid_unshift_nil {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old)
    (pre : List (LockId Φ)) (hsplit : bitSlotList Φ bp (!old) = pre ++ []) :
    coreMoveFun (flipMidFun Φ env bp old stA (.unshiftPre pre [] hsplit))
      (.bit bp (bitB (!old))) (.bit bp (bitE (!old))) =
      flipMidFun Φ env bp old stA .atBmOld := by
  have hpre_eq : pre = bitSlotList Φ bp (!old) := by simpa using hsplit.symm
  subst hpre_eq
  have hfB : flipMidFun Φ env bp old stA (.unshiftPre (bitSlotList Φ bp (!old)) [] hsplit) (.bit bp (bitB (!old))) =
      .bit bp (bitB (!old)) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE]
  have hfE : flipMidFun Φ env bp old stA (.unshiftPre (bitSlotList Φ bp (!old)) [] hsplit) (.bit bp (bitE (!old))) =
      .bit bp (bitBm old) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]
  funext x
  simp only [coreMoveFun, hfB, hfE]
  cases x with
  | wire w s => cases old <;> simp [flipMidFun, bitB, bitE, bitBm]
  | top t => cases old <;> simp [flipMidFun, bitB, bitE, bitBm]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb
        cases old <;> cases v <;>
          simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · cases old <;> simp [flipMidFun, hb, bitB, bitE, bitBm]
  | slot lk s =>
      by_cases h1 : lk ∈ bitSlotList Φ bp old
      · cases old <;> simp [flipMidFun, h1, bitB, bitE, bitBm]
      · by_cases h2 : lk ∈ bitSlotList Φ bp (!old)
        · cases old <;> simp at h2 <;> simp [flipMidFun, h1, h2, flipSlotNew, bitB, bitE, bitBm]
        · cases old <;> simp at h2 <;> simp [flipMidFun, h1, h2, bitB, bitE, bitBm]

private theorem coreMoveFun_flipMid_bmOld {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) :
    coreMoveFun (flipMidFun Φ env bp old stA .atBmOld) (.bit bp (bitBm old)) (.bit bp (bitAo old)) =
      flipMidFun Φ env bp old stA .atBmNew := by
  have h1 : flipMidFun Φ env bp old stA .atBmOld (.bit bp (bitBm old)) = .bit bp (bitBm old) :=
    flipMidFun_uB env bp old stA .atBmOld
  have h2 : flipMidFun Φ env bp old stA .atBmOld (.bit bp (bitAo old)) = .bit bp (bitBm (!old)) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
  funext x; simp only [coreMoveFun, h1, h2]
  cases x with
  | wire _ _ | top _ | slot _ _ => cases old <;> simp [flipMidFun, flipSlotNew, bitBm, bitAo]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb; cases old <;> cases v <;>
          simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · cases old <;> simp [flipMidFun, hb, bitBm, bitAo]

private theorem coreMoveFun_flipMid_bmNew {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) :
    coreMoveFun (flipMidFun Φ env bp old stA .atBmNew) (.bit bp (bitBm (!old))) (.bit bp .am) =
      flipMidFun Φ env bp old stA .atBoOld := by
  have h1 : flipMidFun Φ env bp old stA .atBmNew (.bit bp (bitBm (!old))) = .bit bp (bitBm (!old)) :=
    flipMidFun_uB env bp old stA .atBmNew
  have h2 : flipMidFun Φ env bp old stA .atBmNew (.bit bp .am) = .bit bp (bitBo old) := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo]
  funext x; simp only [coreMoveFun, h1, h2]
  cases x with
  | wire _ _ | top _ | slot _ _ => cases old <;> simp [flipMidFun, flipSlotNew, bitBm, bitBo]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb; cases old <;> cases v <;>
          simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · cases old <;> simp [flipMidFun, hb, bitBm, bitBo]

private theorem coreMoveFun_flipMid_to_am {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) :
    coreMoveFun (flipMidFun Φ env bp old .atE .atBoOld) (.bit bp (bitE old)) (.bit bp (bitBm (!old))) =
      flipAmFun Φ env bp old := by
  have h1 : flipMidFun Φ env bp old .atE .atBoOld (.bit bp (bitE old)) = .bit bp (bitE old) :=
    flipMidFun_uA env bp old .atE .atBoOld
  have h2 : flipMidFun Φ env bp old .atE .atBoOld (.bit bp (bitBm (!old))) = .bit bp .am := by
    cases old <;> simp [flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]
  funext x; simp only [coreMoveFun, h1, h2]
  cases x with
  | wire w s => cases old <;> simp [flipMidFun, flipAmFun, baseMatch, bitE, bitBm, bitBo, bitAo]
  | top t => cases t <;> cases old <;> simp [flipMidFun, flipAmFun, baseMatch, bitE, bitBm, bitBo, bitAo]
  | bit b v =>
      by_cases hb : b = bp
      · subst hb; cases old <;> cases v <;>
          simp [flipMidFun, flipBitVert, flipAmFun, baseMatch, bitVal, Function.update_self,
            bitA, bitB, bitE, bitBm, bitBo, bitAo]
      · cases old <;> simp [flipMidFun, flipAmFun, baseMatch, hb,
          bitE, bitBm, bitBo, bitAo]
  | slot lk s =>
      by_cases h1m : lk ∈ bitSlotList Φ bp old
      · have ⟨ha, hvar, hp⟩ := (mem_bitSlotList_iff Φ bp old lk).mp h1m
        have hupd : Function.update env bp (!old) (.var (lockVar Φ lk)) = !old := by
          rw [← hvar, Function.update_self]
        cases old <;> simp at hupd <;> cases s <;>
          simp [flipMidFun, h1m, flipSlotOld, flipAmFun, baseMatch, slotVal, ha, hp, hupd,
            bitE, bitBm, bitBo, bitAo]
      · by_cases h2m : lk ∈ bitSlotList Φ bp (!old)
        · have ⟨ha, hvar, hp⟩ := (mem_bitSlotList_iff Φ bp (!old) lk).mp h2m
          have hupd : Function.update env bp (!old) (.var (lockVar Φ lk)) = !old := by
            rw [← hvar, Function.update_self]
          cases old <;> simp at h2m hp hupd <;>
            simp [flipMidFun, h1m, h2m, flipSlotNew, flipAmFun, baseMatch, slotVal, ha, hp, hupd,
              bitE, bitBm, bitBo, bitAo]
        · have hnot : lockActive Φ lk = true → BitId.var (lockVar Φ lk) ≠ bp := by
            intro ha heq
            by_cases hp : lockPol Φ lk = old
            · exact h1m ((mem_bitSlotList_iff Φ bp old lk).mpr ⟨ha, heq.symm, hp⟩)
            · have hp' : lockPol Φ lk = !old := by
                cases old <;> cases hlp : lockPol Φ lk <;> simp_all
              exact h2m ((mem_bitSlotList_iff Φ bp (!old) lk).mpr ⟨ha, heq.symm, hp'⟩)
          cases ha : lockActive Φ lk
          · cases old <;> simp at h2m <;>
              simp [flipMidFun, h1m, h2m, flipAmFun, baseMatch, slotVal, ha, bitE, bitBm, bitBo, bitAo]
          · have hne_bp := hnot ha
            cases old <;> simp at h2m <;>
              simp [flipMidFun, h1m, h2m, flipAmFun, baseMatch, slotVal, ha,
                Function.update_of_ne hne_bp, bitE, bitBm, bitBo, bitAo]

private theorem coreMoveFun_flipAm_to_postAm {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) :
    coreMoveFun (flipAmFun Φ env bp old) (.bit bp .am) (.bit bp (bitBo (!old))) =
      postAmMatch env bp old := by
  have h1 : flipAmFun Φ env bp old (.bit bp .am) = .bit bp .am := by
    cases old <;> simp [flipAmFun, bitBo]
  have h2 : flipAmFun Φ env bp old (.bit bp (bitBo (!old))) = .bit bp (bitAo (!old)) := by
    cases old <;> simp [flipAmFun, bitBo, bitAo, bitBm]
  funext x; simp only [coreMoveFun, h1, h2]
  cases old <;>
    simp only [flipAmFun, postAmMatch, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true]
  · by_cases hx1 : x = .bit bp .am
    · subst hx1; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx2 : x = .bit bp .bo1
    · subst hx2; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx3 : x = .bit bp .ao1
    · subst hx3; simp
    · simp [hx1, hx2, hx3]
  · by_cases hx1 : x = .bit bp .am
    · subst hx1; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx2 : x = .bit bp .bo0
    · subst hx2; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx3 : x = .bit bp .ao0
    · subst hx3; simp
    · simp [hx1, hx2, hx3]

private theorem coreMoveFun_postAm_exit {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) :
    coreMoveFun (postAmMatch env bp old) (.bit bp (bitAo (!old))) (.bit bp (bitBm old)) =
      unpair (baseMatch Φ (Function.update env bp (!old))) (.bit bp (bitBo old)) (.bit bp (bitAo old)) := by
  have h1 : postAmMatch env bp old (.bit bp (bitAo (!old))) = .bit bp (bitAo (!old)) := by
    cases old <;> simp [postAmMatch, bitAo]
  have h2 : postAmMatch env bp old (.bit bp (bitBm old)) = .bit bp (bitAo old) := by
    cases old <;> simp [postAmMatch, bitBm, bitAo]
  funext x; simp only [coreMoveFun, h1, h2]
  cases old <;>
    simp only [postAmMatch, unpair, bitBo, bitAo, bitBm, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true]
  · by_cases hx1 : x = .bit bp .ao1
    · subst hx1; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx2 : x = .bit bp .bm0
    · subst hx2; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx3 : x = .bit bp .ao0
    · subst hx3; simp
    · simp [hx1, hx2, hx3]
  · by_cases hx1 : x = .bit bp .ao0
    · subst hx1; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx2 : x = .bit bp .bm1
    · subst hx2; simp [baseMatch, bitVal, Function.update_self]
    by_cases hx3 : x = .bit bp .ao1
    · subst hx3; simp
    · simp [hx1, hx2, hx3]

private theorem lockBit_ne_of_mem_bitSlotList {Φ : QBF} {bp : BitId Φ} {pol : Bool} {lk : LockId Φ}
    (hmem : lk ∈ bitSlotList Φ bp pol) : lockBit lk ≠ bp := by
  have ⟨_, hvar, _⟩ := (mem_bitSlotList_iff Φ bp pol lk).mp hmem
  rw [hvar]; cases lk <;> simp [lockBit]

private theorem flipMidFun_aOld_of_ne {Φ : QBF} (env : BitId Φ → Bool)
    (bp : BitId Φ) (old : Bool) (stA : FlipAStage Φ bp old) (stB : FlipBStage Φ bp old)
    (hne : flipMidUA bp old stA ≠ .bit bp (bitA old)) :
    flipMidFun Φ env bp old stA stB (.bit bp (bitA old)) = chainHead Φ bp old := by
  cases stA with
  | atE =>
      cases old <;> simp [flipMidFun, flipBitVert, bitA]
  | shiftPre pre suf hsplit =>
      cases pre with
      | nil => simp [flipMidUA] at hne
      | cons hd tl =>
          rw [chainHead_eq_bitSlotList, hsplit]
          cases old <;> simp [flipMidFun, flipBitVert, bitA]

private theorem enter_chainTrap {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old)
    (hne : flipMidUA bp old stA ≠ .bit bp (bitA old))
    (hLockZero : ∀ lk ∈ bitSlotList Φ bp old, env (lockBit lk) = false) :
    ChainTrap Φ bp old
      (coreMoveFun (flipMidFun Φ env bp old stA .atBsw) (.bit bp .bsw) (.bit bp (bitA old))) := by
  set f := flipMidFun Φ env bp old stA .atBsw
  have hfu : f (.bit bp .bsw) = .bit bp .bsw := flipMidFun_uB env bp old stA .atBsw
  have hfv : f (.bit bp (bitA old)) = chainHead Φ bp old :=
    flipMidFun_aOld_of_ne env bp old stA .atBsw hne
  have hinv := flipMidFun_involutive env bp old stA .atBsw
  have hsr := flipMidFun_sideRespect env bp old stA .atBsw
  have hside : qSide Φ (.bit bp .bsw) ≠ qSide Φ (.bit bp (bitA old)) := by
    cases old <;> simp [qSide, bitSide, bitA]
  have huv : QCore.bit bp .bsw ≠ .bit bp (bitA old) := by cases old <;> simp [bitA]
  have hch_side : qSide Φ (chainHead Φ bp old) = false := qSide_chainHead Φ bp old
  have hch_ne_v : chainHead Φ bp old ≠ .bit bp (bitA old) := fun h => by
    have := congrArg (qSide Φ) h; rw [hch_side] at this; cases old <;> simp [qSide, bitSide, bitA] at this
  have hch_ne_u : chainHead Φ bp old ≠ .bit bp .bsw := by
    rw [chainHead_eq_bitSlotList]
    cases (bitSlotList Φ bp old).head? <;> cases old <;> simp
  have hch_loc : chainHead Φ bp old = .bit bp (bitB old) ∨
      ∃ lk ∈ bitSlotList Φ bp old, chainHead Φ bp old = .slot lk false := by
    rw [chainHead_eq_bitSlotList]
    cases hh : (bitSlotList Φ bp old).head? with
    | none => left; cases old <;> rfl
    | some lk => right; exact ⟨lk, List.mem_of_head? hh, rfl⟩
  have hcm_fix : ∀ x, coreMoveFun f (.bit bp .bsw) (.bit bp (bitA old)) x = x ↔
      (x = chainHead Φ bp old ∨ (f x = x ∧ x ≠ .bit bp .bsw ∧ x ≠ .bit bp (bitA old))) := by
    intro x
    by_cases hx1 : x = .bit bp .bsw
    · subst hx1; simp [coreMoveFun, huv, huv.symm, hch_ne_u.symm]
    by_cases hx2 : x = .bit bp (bitA old)
    · subst hx2; simp [coreMoveFun, huv, huv.symm, hch_ne_v.symm]
    by_cases hx3 : x = chainHead Φ bp old
    · subst hx3; simp [coreMoveFun, hch_ne_u, hch_ne_v, hfu, hfv]
    · simp [coreMoveFun, hx1, hx2, hx3, hfu, hfv]
  refine ⟨coreMoveFun_involutive hinv huv (by change f _ ≠ _; rw [hfu]; exact huv),
          coreMoveFun_sideRespect hsr hside,
          ⟨chainHead Φ bp old, hch_side, hch_loc, fun x hxs => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcm_fix]
    constructor
    · rintro (rfl | ⟨hfx, hxu, _⟩)
      · rfl
      · rw [flipMidFun_fixed_iff] at hfx
        rcases hfx with rfl | rfl
        · rw [qSide_flipMidUA] at hxs; cases hxs
        · exact absurd rfl hxu
    · rintro rfl; left; rfl
  · intro x hxs hfx
    rw [hcm_fix] at hfx
    rcases hfx with rfl | ⟨hfx', _, _⟩
    · rw [hch_side] at hxs; cases hxs
    · rw [flipMidFun_fixed_iff] at hfx'
      rcases hfx' with rfl | rfl
      · cases stA with
        | atE => left; rfl
        | shiftPre pre suf hsplit =>
            cases hgl : pre.getLast? with
            | none =>
                have hnil := List.getLast?_eq_none_iff.mp hgl
                subst hnil; simp [flipMidUA] at hne
            | some lk =>
                right
                refine ⟨lk, ?_, by simp [flipMidUA, hgl]⟩
                rw [hsplit]; exact List.mem_append_left _ (List.mem_of_getLast? hgl)
      · rw [qSide_flipMidUB] at hxs; cases hxs
  · have h1 : QCore.bit bp (bitBm (!old)) ≠ .bit bp .bsw := by cases old <;> simp [bitBm]
    have h2 : QCore.bit bp (bitBm (!old)) ≠ .bit bp (bitA old) := by cases old <;> simp [bitBm, bitA]
    have h3 : QCore.bit bp (bitBm (!old)) ≠ chainHead Φ bp old := by
      rcases hch_loc with h | ⟨_, _, h⟩ <;> rw [h] <;> cases old <;> simp [bitB, bitBm]
    simp only [coreMoveFun, hfu, hfv, h1, h2, h3, or_self, ↓reduceIte]
    cases old <;> simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitAo]
  · intro lk hmem
    have h1 : QCore.slot lk true ≠ .bit bp .bsw := by simp
    have h2 : QCore.slot lk true ≠ .bit bp (bitA old) := by simp
    have h3 : QCore.slot lk true ≠ chainHead Φ bp old := fun h => by
      have := congrArg (qSide Φ) h; rw [hch_side] at this; cases this
    simp only [coreMoveFun, hfu, hfv, h1, h2, h3, or_self, ↓reduceIte]
    simp only [f, flipMidFun, hmem, ↓reduceIte, flipSlotOld]
    cases stA with
    | atE => right; right; rfl
    | shiftPre pre suf _ =>
        dsimp only
        split_ifs
        · left; rfl
        · right; right; rfl
        · right; left; rfl
  · intro lk hmem
    have hne_bp := lockBit_ne_of_mem_bitSlotList hmem
    have h1 : QCore.bit (lockBit lk) .bsw ≠ .bit bp .bsw := by simp [hne_bp]
    have h2 : QCore.bit (lockBit lk) .bsw ≠ .bit bp (bitA old) := by simp [hne_bp]
    have h3 : QCore.bit (lockBit lk) .bsw ≠ chainHead Φ bp old := by
      rcases hch_loc with h | ⟨_, _, h⟩ <;> rw [h] <;> simp [hne_bp]
    simp only [coreMoveFun, hfu, hfv, h1, h2, h3, or_self, ↓reduceIte]
    simp [f, flipMidFun, hne_bp, baseMatch, bitVal, hLockZero lk hmem]

private theorem enter_frozen_from_bmOld {Φ : QBF} (env : BitId Φ → Bool) (bp : BitId Φ) (old : Bool)
    (stA : FlipAStage Φ bp old)
    (hActive : (bitAo1Out Φ bp).length = 1)
    (hLockZero : ∀ lk ∈ bitSlotList Φ bp old, env (lockBit lk) = false) :
    FrozenBInv Φ
      (coreMoveFun (flipMidFun Φ env bp old stA .atBmOld) (.bit bp (bitBm old)) (.bit bp .am)) := by
  set f := flipMidFun Φ env bp old stA .atBmOld
  have hfu : f (.bit bp (bitBm old)) = .bit bp (bitBm old) := flipMidFun_uB env bp old stA .atBmOld
  have hfv : f (.bit bp .am) = .bit bp (bitBo old) := by
    cases old <;> simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo]
  have hinv := flipMidFun_involutive env bp old stA .atBmOld
  have hsr := flipMidFun_sideRespect env bp old stA .atBmOld
  have huv : QCore.bit bp (bitBm old) ≠ .bit bp .am := by cases old <;> simp [bitBm]
  have hside : qSide Φ (.bit bp (bitBm old)) ≠ qSide Φ (.bit bp .am) := by
    cases old <;> simp [qSide, bitSide, bitBm]
  have hinv' := coreMoveFun_involutive hinv huv (by change f _ ≠ _; rw [hfu]; exact huv)
  have hsr' := coreMoveFun_sideRespect hsr hside
  have hcm_fix : ∀ x, coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) x = x ↔
      (x = .bit bp (bitBo old) ∨ (f x = x ∧ x ≠ .bit bp (bitBm old) ∧ x ≠ .bit bp .am)) := by
    intro x
    have hbo_ne_u : QCore.bit bp (bitBo old) ≠ .bit bp (bitBm old) := by cases old <;> simp [bitBo, bitBm]
    have hbo_ne_v : QCore.bit bp (bitBo old) ≠ .bit bp .am := by cases old <;> simp [bitBo]
    by_cases hx1 : x = .bit bp (bitBm old)
    · subst hx1; simp [coreMoveFun, huv, huv.symm, hbo_ne_u.symm]
    by_cases hx2 : x = .bit bp .am
    · subst hx2; simp [coreMoveFun, huv, huv.symm, hbo_ne_v.symm]
    by_cases hx3 : x = .bit bp (bitBo old)
    · subst hx3; simp [coreMoveFun, hbo_ne_u, hbo_ne_v, hfu, hfv]
    · simp [coreMoveFun, hx1, hx2, hx3, hfu, hfv]
  have huB : ∀ x, qSide Φ x = false →
      (coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) x = x ↔ x = .bit bp (bitBo old)) := by
    intro x hxs; rw [hcm_fix]
    constructor
    · rintro (rfl | ⟨hfx, hxu, _⟩)
      · rfl
      · rw [flipMidFun_fixed_iff] at hfx
        rcases hfx with rfl | rfl
        · rw [qSide_flipMidUA] at hxs; cases hxs
        · exact absurd rfl hxu
    · rintro rfl; left; rfl
  have huA : ∀ x, qSide Φ x = true →
      coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) x = x →
      x = .bit bp (bitA old) ∨ x = .bit bp (bitE old) ∨
        ∃ lk ∈ bitSlotList Φ bp old, x = .slot lk true := by
    intro x hxs hfx; rw [hcm_fix] at hfx
    rcases hfx with rfl | ⟨hfx', _, _⟩
    · cases old <;> simp [qSide, bitSide, bitBo] at hxs
    · rw [flipMidFun_fixed_iff] at hfx'
      rcases hfx' with rfl | rfl
      · cases stA with
        | atE => right; left; rfl
        | shiftPre pre suf hsplit =>
            cases hgl : pre.getLast? with
            | none => left; simp [flipMidUA, hgl]
            | some lk =>
                right; right
                exact ⟨lk, by rw [hsplit]; exact List.mem_append_left _ (List.mem_of_getLast? hgl),
                  by simp [flipMidUA, hgl]⟩
      · rw [qSide_flipMidUB] at hxs; cases hxs
  have hslot : ∀ lk ∈ bitSlotList Φ bp old,
      (coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) (.slot lk false) = .slot lk true ∨
       coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) (.slot lk false) = slotPrev Φ lk) ∧
      coreMoveFun f (.bit bp (bitBm old)) (.bit bp .am) (.bit (lockBit lk) .bsw) = .bit (lockBit lk) .a0 := by
    intro lk hmem
    have hne_bp := lockBit_ne_of_mem_bitSlotList hmem
    constructor
    · simp only [coreMoveFun, hfu, hfv, reduceCtorEq, or_self, ↓reduceIte]
      simp only [f, flipMidFun, hmem, ↓reduceIte, flipSlotOld, Bool.false_eq_true, ↓reduceIte]
      cases stA with
      | atE => right; rfl
      | shiftPre pre suf _ =>
          dsimp only; split_ifs
          · right; rfl
          · left; rfl
    · have h1 : QCore.bit (lockBit lk) .bsw ≠ .bit bp (bitBm old) := by simp [hne_bp]
      have h2 : QCore.bit (lockBit lk) .bsw ≠ .bit bp .am := by simp [hne_bp]
      have h3 : QCore.bit (lockBit lk) .bsw ≠ .bit bp (bitBo old) := by simp [hne_bp]
      simp only [coreMoveFun, hfu, hfv, h1, h2, h3, or_self, ↓reduceIte]
      simp [f, flipMidFun, hne_bp, baseMatch, bitVal, hLockZero lk hmem]
  cases old
  · refine enter_frozen_dead01 bp hinv' hsr' huB huA ?_ ?_ ?_ hslot
    · simp [coreMoveFun, hfv, f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
    · simp [coreMoveFun, hfv, f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
    · simp only [coreMoveFun, hfv, bitBm, bitBo, QCore.bit.injEq, reduceCtorEq, and_false, ↓reduceIte]
      cases stA with
      | atE => right; simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]
      | shiftPre _ _ _ => left; simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]
  · refine enter_frozen_dead10 bp hActive hinv' hsr' huB huA ?_ ?_ ?_ hslot
    · simp [coreMoveFun, hfv, f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
    · simp [coreMoveFun, hfv, f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo]
    · simp only [coreMoveFun, hfv, bitBm, bitBo, QCore.bit.injEq, reduceCtorEq, and_false, ↓reduceIte]
      cases stA with
      | atE => right; simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]
      | shiftPre _ _ _ => left; simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm]

private theorem flipMid_step {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ} {old : Bool}
    {stA : FlipAStage Φ bp old} {stB : FlipBStage Φ bp old} {f' : QCore Φ → QCore Φ}
    (hActive : (bitAo1Out Φ bp).length = 1)
    (hLockZero : ∀ lk ∈ bitSlotList Φ bp old, env (lockBit lk) = false)
    (hstep : QStep Φ (flipMidFun Φ env bp old stA stB) f') :
    FlipInvRaw Φ env bp old f' ∨
    ChainTrap Φ bp old f' ∨
    FrozenBInv Φ f' ∨
    NoSingleB Φ f' := by
  set f := flipMidFun Φ env bp old stA stB
  rcases hstep with ⟨u, v, hfire, rfl⟩
  have hvL : v ∈ qL Φ u := hfire.1
  have hfu : f u = u := hfire.2.1
  have hside : qSide Φ u ≠ qSide Φ v := qL_side_ne Φ hvL
  have hinv := flipMidFun_involutive env bp old stA stB
  have hsr := flipMidFun_sideRespect env bp old stA stB
  have huniqB : ∀ x, qSide Φ x = false → f x = x → x = flipMidUB bp old stB := by
    intro x hxs hfx
    rw [flipMidFun_fixed_iff] at hfx
    rcases hfx with rfl | rfl
    · rw [qSide_flipMidUA] at hxs; cases hxs
    · rfl
  rcases (flipMidFun_fixed_iff env bp old stA stB u).mp hfu with rfl | rfl
  · -- A-side single `flipMidUA bp old stA` fires
    cases stA with
    | shiftPre pre suf hsplit =>
        cases hgl : pre.getLast? with
        | none =>
            have hnil := List.getLast?_eq_none_iff.mp hgl
            subst hnil
            simp only [flipMidUA, hgl] at hvL hfire
            have hv_eq : v = chainHead Φ bp old := by
              cases old <;> simpa [bitA, qL] using hvL
            subst hv_eq
            cases suf with
            | nil =>
                have hch : chainHead Φ bp old = .bit bp (bitB old) := by
                  rw [chainHead_eq_bitSlotList, hsplit]; cases old <;> rfl
                left; dsimp only [f]; rw [hch, coreMoveFun_flipMid_shift_nil]
                exact .mid .atE stB
            | cons lk suf' =>
                have hch : chainHead Φ bp old = .slot lk false := by
                  rw [chainHead_eq_bitSlotList, hsplit]; simp
                left; dsimp only [f]; rw [hch, coreMoveFun_flipMid_shift_cons]
                exact .mid (.shiftPre [lk] suf' (by simpa using hsplit)) stB
        | some lk =>
            simp only [flipMidUA, hgl] at hvL hfire
            have hmem : lk ∈ bitSlotList Φ bp old := by
              rw [hsplit]; exact List.mem_append_left _ (List.mem_of_getLast? hgl)
            have ⟨hact, _, _⟩ := (mem_bitSlotList_iff Φ bp old lk).mp hmem
            simp only [qL, hact, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hvL
            rcases hvL with rfl | rfl
            · cases suf with
              | nil =>
                  have hlast : (bitSlotList Φ bp old).getLast? = some lk := by
                    simpa [hsplit] using hgl
                  have hsn : slotNext Φ lk = .bit bp (bitB old) := by
                    simpa [bitB] using slotNext_of_last hlast
                  left; dsimp only [f]; rw [hsn, coreMoveFun_flipMid_shift_nil]
                  exact .mid .atE stB
              | cons lk2 suf' =>
                  have hpre_ne : pre ≠ [] := fun h => by subst h; simp at hgl
                  have hgl' : pre.getLast hpre_ne = lk := by
                    rw [List.getLast?_eq_some_getLast hpre_ne] at hgl; exact Option.some.inj hgl
                  have hpre_eq : pre = pre.dropLast ++ [lk] := by
                    rw [← hgl', List.dropLast_append_getLast hpre_ne]
                  have hsplit' : bitSlotList Φ bp old = pre.dropLast ++ lk :: lk2 :: suf' := by
                    rw [hsplit]; conv => rhs; rw [← List.singleton_append, ← List.append_assoc, ← hpre_eq]
                  have ⟨hsl, _, _⟩ := slotList_eq_bitSlotList_of_mem hmem
                  have hsn : slotNext Φ lk = .slot lk2 false := by
                    unfold slotNext; rw [hsl, hsplit']
                    have hnd : (pre.dropLast ++ lk :: lk2 :: suf').Nodup :=
                      hsplit' ▸ bitSlotList_nodup Φ bp old
                    rw [nextIn_append_cons hnd]; rfl
                  left; dsimp only [f]; rw [hsn, coreMoveFun_flipMid_shift_cons]
                  exact .mid (.shiftPre (pre ++ [lk2]) suf' (by simpa [List.append_assoc] using hsplit)) stB
            · -- `slot lk true → (lockBit lk).bsw` is `2×2`-blocked because `env (lockBit lk) = false`
              exfalso
              refine not_qFire_of_edgeBlocked (Or.inr ?_) hfire
              have hne_bp := lockBit_ne_of_mem_bitSlotList hmem
              have hfbsw : f (.bit (lockBit lk) .bsw) = .bit (lockBit lk) .a0 := by
                simp [f, flipMidFun, hne_bp, baseMatch, bitVal, hLockZero lk hmem]
              have hbsw : bitBswIn Φ (lockBit lk) = [.slot lk true] := by
                cases lk with
                | inl v => simp [lockBit, bitBswIn, lockActive] at hact ⊢; exact hact
                | inr q => simp [lockBit, bitBswIn]
              rw [hfbsw]; simp [qH, qL, hbsw, idxOfDec]
    | atE =>
        simp only [flipMidUA] at hvL hfire ⊢
        have hv_eq : v = .bit bp (bitBm (!old)) := by
          cases old <;> simpa [bitE, bitBm, qL] using hvL
        subst hv_eq
        cases stB with
        | atBsw | unshiftPre _ _ _ | atBmOld =>
            exfalso
            refine not_qFire_of_edgeBlocked (Or.inl ?_) hfire
            cases old <;> simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitAo, qH]
        | atBmNew =>
            right; right; right
            refine noSingleB_of_pair_singles hinv hsr hside hfu
              (flipMidFun_uB env bp old .atE .atBmNew) ?_
            intro x hxs hfx; right; exact huniqB x hxs hfx
        | atBoOld =>
            left; rw [coreMoveFun_flipMid_to_am]; exact .am
  · -- B-side single `flipMidUB bp old stB` fires
    cases stB with
    | atBsw =>
        simp only [flipMidUB, qL, List.mem_cons, List.not_mem_nil, or_false] at hvL
        have hv_cases : v = .bit bp (bitA old) ∨ v = .bit bp (bitA (!old)) := by
          cases old <;> simp [bitA] at hvL ⊢ <;> tauto
        rcases hv_cases with rfl | rfl
        · by_cases hne : flipMidUA bp old stA = .bit bp (bitA old)
          · right; right; right
            have hfv : f (.bit bp (bitA old)) = .bit bp (bitA old) := by
              rw [← hne]; exact flipMidFun_uA env bp old stA .atBsw
            refine noSingleB_of_pair_singles hinv hsr hside hfu hfv ?_
            intro x hxs hfx; left; exact huniqB x hxs hfx
          · right; left; exact enter_chainTrap env bp old stA hne hLockZero
        · left; dsimp only [f, flipMidUB]; rw [coreMoveFun_flipMid_bsw]
          exact .mid stA (.unshiftPre [] (bitSlotList Φ bp (!old)) rfl)
    | unshiftPre pre suf hsplit =>
        cases suf with
        | nil =>
            simp only [flipMidUB, List.head?_nil] at hvL hfire ⊢
            have hv_eq : v = .bit bp (bitE (!old)) := by
              cases old <;> simpa [bitB, bitE, qL] using hvL
            subst hv_eq
            left; rw [coreMoveFun_flipMid_unshift_nil]
            exact .mid stA .atBmOld
        | cons lk suf' =>
            simp only [flipMidUB, List.head?_cons] at hvL hfire ⊢
            have hv_eq : v = .slot lk true := by simpa [qL] using hvL
            subst hv_eq
            left; rw [coreMoveFun_flipMid_unshift_cons]
            exact .mid stA (.unshiftPre (pre ++ [lk]) suf' (by simpa [List.append_assoc] using hsplit))
    | atBmOld =>
        simp only [flipMidUB] at hvL hfire ⊢
        have hv_cases : v = .bit bp .am ∨ v = .bit bp (bitAo old) := by
          cases old <;> simpa [bitBm, bitAo, qL] using hvL
        rcases hv_cases with rfl | rfl
        · right; right; left; exact enter_frozen_from_bmOld env bp old stA hActive hLockZero
        · left; rw [coreMoveFun_flipMid_bmOld]; exact .mid stA .atBmNew
    | atBmNew =>
        simp only [flipMidUB] at hvL hfire ⊢
        have hv_cases : v = .bit bp .am ∨ v = .bit bp (bitAo (!old)) := by
          cases old <;> simpa [bitBm, bitAo, qL] using hvL
        rcases hv_cases with rfl | rfl
        · left; rw [coreMoveFun_flipMid_bmNew]; exact .mid stA .atBoOld
        · exfalso; refine not_qFire_of_edgeBlocked (Or.inl ?_) hfire
          cases old <;> simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo, qH]
    | atBoOld =>
        simp only [flipMidUB] at hvL hfire ⊢
        have hv_eq : v = .bit bp (bitAo old) := by
          cases old <;> simpa [bitBo, bitAo, qL] using hvL
        subst hv_eq
        exfalso; refine not_qFire_of_edgeBlocked (Or.inl ?_) hfire
        cases old <;> simp [f, flipMidFun, flipBitVert, bitA, bitB, bitE, bitBm, bitBo, bitAo, qH]

/-- Main step-closure theorem for `FlipInvRaw`: every `QStep` from a flip state either
stays in `FlipInvRaw`, enters `ChainTrap` / `FrozenBInv` / `NoSingleB`, or exits cleanly
at `unpair (baseMatch (update env bp (!old))) bp.bo_old bp.ao_old`. -/
theorem flipInvRaw_step {Φ : QBF} {env : BitId Φ → Bool} {bp : BitId Φ} {old : Bool}
    {f f' : QCore Φ → QCore Φ}
    (hActive : (bitAo1Out Φ bp).length = 1)
    (hLockZero : ∀ lk ∈ bitSlotList Φ bp old, env (lockBit lk) = false)
    (h : FlipInvRaw Φ env bp old f) (hstep : QStep Φ f f') :
    FlipInvRaw Φ env bp old f' ∨
    ChainTrap Φ bp old f' ∨
    FrozenBInv Φ f' ∨
    NoSingleB Φ f' ∨
    f' = unpair (baseMatch Φ (Function.update env bp (!old))) (.bit bp (bitBo old)) (.bit bp (bitAo old)) := by
  cases h with
  | mid stA stB =>
      rcases flipMid_step hActive hLockZero hstep with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  | am =>
      rcases hstep with ⟨u, v, hfire, rfl⟩
      have hvL : v ∈ qL Φ u := hfire.1
      have hfu : flipAmFun Φ env bp old u = u := hfire.2.1
      have hside : qSide Φ u ≠ qSide Φ v := qL_side_ne Φ hvL
      rcases (flipAmFun_fixed_iff env bp old u).mp hfu with rfl | rfl
      · have hv_eq : v = .bit bp (bitAo old) := by
          cases old <;> simpa [bitBo, bitAo, qL] using hvL
        subst hv_eq
        exfalso; refine not_qFire_of_edgeBlocked (Or.inl ?_) hfire
        cases old <;> simp [flipAmFun, bitAo, bitBo, bitBm, qH]
      · have hv_cases : v = .bit bp (bitBo old) ∨ v = .bit bp (bitBo (!old)) := by
          cases old <;> simp [bitBo, qL] at hvL ⊢ <;> tauto
        rcases hv_cases with rfl | rfl
        · right; right; right; left
          refine noSingleB_of_pair_singles (flipAmFun_involutive env bp old)
            (flipAmFun_sideRespect env bp old) hside hfu
            ((flipAmFun_fixed_iff env bp old _).mpr (Or.inl rfl)) ?_
          intro x hxs hfx
          rcases (flipAmFun_fixed_iff env bp old x).mp hfx with rfl | rfl
          · right; rfl
          · simp [qSide, bitSide] at hxs
        · left; rw [coreMoveFun_flipAm_to_postAm]; exact .postAm
  | postAm =>
      rcases hstep with ⟨u, v, hfire, rfl⟩
      have hvL : v ∈ qL Φ u := hfire.1
      have hfu : postAmMatch env bp old u = u := hfire.2.1
      have hfix := (postAmMatch_fixed_iff env bp old u).mp hfu
      have hfix' : u = .bit bp (bitBo old) ∨ u = .bit bp (bitAo (!old)) := by
        cases old <;> simpa [bitBo, bitAo] using hfix
      rcases hfix' with rfl | rfl
      · have hv_eq : v = .bit bp (bitAo old) := by
          cases old <;> simpa [bitBo, bitAo, qL] using hvL
        subst hv_eq
        exfalso; refine not_qFire_of_edgeBlocked (Or.inl ?_) hfire
        cases old <;> simp [postAmMatch, bitAo, qH]
      · cases old with
        | false =>
            simp only [bitAo, Bool.not_false, ↓reduceIte, qL, List.mem_cons] at hvL
            rcases hvL with rfl | hvOut
            · right; right; right; right
              exact coreMoveFun_postAm_exit env bp false
            · right; right; left
              exact enter_frozen_ao1 env bp hvOut
        | true =>
            simp only [bitAo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              qL, List.mem_cons, List.not_mem_nil, or_false] at hvL
            rcases hvL with rfl | rfl
            · right; right; right; right
              exact coreMoveFun_postAm_exit env bp true
            · right; right; left
              exact enter_frozen_ao0 env bp

end Roommates.Convergence.ReachTargetBip
