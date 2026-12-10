import Convergence.ReachTargetBipCore
import Convergence.ReachQBFDefs

/-!
# QBF Bipartite 2-Token Circuit Core (`ReachTargetBipDefs`)

Defines the finite bipartite core `qBipCore Φ : BipCore (QCore Φ)` for every `Φ : QBF`,
proves the linear size bound `card_QCore_le : Fintype.card (QCore Φ) ≤ 42 * Φ.size`,
defines `startCore Φ` and `targetCore Φ`, and proves `startCore_acceptable`,
`targetCore_acceptable`, and unconditional stability `targetCore_stable`.
-/

namespace Roommates.Convergence.ReachTargetBip

open Roommates
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

section ListNav

variable {α : Type*} [DecidableEq α]

/-- Next element immediately after `a` in a list. -/
def nextIn (a : α) : List α → Option α
  | [] => none
  | [_] => none
  | x :: y :: rest => if x = a then some y else nextIn a (y :: rest)

/-- Previous element immediately before `a` in a list. -/
def prevIn (a : α) : List α → Option α
  | [] => none
  | [_] => none
  | x :: y :: rest => if y = a then some x else prevIn a (y :: rest)

theorem nextIn_mem_left {a b : α} : ∀ {l : List α}, nextIn a l = some b → a ∈ l
  | [], h => by simp [nextIn] at h
  | [_], h => by simp [nextIn] at h
  | x :: y :: rest, h => by
      simp only [nextIn] at h
      split_ifs at h with hxa
      · subst hxa; simp
      · exact List.mem_cons_of_mem x (nextIn_mem_left h)

theorem nextIn_mem_right {a b : α} : ∀ {l : List α}, nextIn a l = some b → b ∈ l
  | [], h => by simp [nextIn] at h
  | [_], h => by simp [nextIn] at h
  | x :: y :: rest, h => by
      simp only [nextIn] at h
      split_ifs at h with hxa
      · cases h; simp
      · exact List.mem_cons_of_mem x (nextIn_mem_right h)

theorem prevIn_mem_left {a b : α} : ∀ {l : List α}, prevIn b l = some a → a ∈ l
  | [], h => by simp [prevIn] at h
  | [_], h => by simp [prevIn] at h
  | x :: y :: rest, h => by
      simp only [prevIn] at h
      split_ifs at h with hyb
      · cases h; simp
      · exact List.mem_cons_of_mem x (prevIn_mem_left h)

theorem prevIn_mem_right {a b : α} : ∀ {l : List α}, prevIn b l = some a → b ∈ l
  | [], h => by simp [prevIn] at h
  | [_], h => by simp [prevIn] at h
  | x :: y :: rest, h => by
      simp only [prevIn] at h
      split_ifs at h with hyb
      · subst hyb; simp
      · exact List.mem_cons_of_mem x (prevIn_mem_right h)

theorem nextIn_ne_head {a x : α} {xs : List α} (hnd : (x :: xs).Nodup) :
    nextIn a (x :: xs) ≠ some x := by
  cases xs with
  | nil => simp [nextIn]
  | cons y rest =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, _⟩
      simp only [nextIn]
      split_ifs with hxa
      · intro h; cases h; exact hxnot (by simp)
      · intro h; exact hxnot (nextIn_mem_right h)

theorem nextIn_eq_some_iff_prevIn_eq_some {a b : α} :
    ∀ {l : List α}, l.Nodup → (nextIn a l = some b ↔ prevIn b l = some a)
  | [], _ => by simp [nextIn, prevIn]
  | [_], _ => by simp [nextIn, prevIn]
  | x :: y :: rest, hnd => by
      have hnd' : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      simp only [nextIn, prevIn]
      by_cases hxa : x = a <;> by_cases hyb : y = b
      · subst hxa hyb; simp
      · subst hxa; simp only [↓reduceIte, hyb, Option.some.injEq, false_iff]
        intro h; exact hxnot (prevIn_mem_left h)
      · subst hyb; simp only [hxa, ↓reduceIte, Option.some.injEq, iff_false]
        intro h; exact nextIn_ne_head hnd' h
      · simp only [hxa, hyb, ↓reduceIte]
        exact nextIn_eq_some_iff_prevIn_eq_some hnd'

theorem nextIn_ne {a b : α} {l : List α} (hnd : l.Nodup) (h : nextIn a l = some b) : a ≠ b := by
  induction l with
  | nil => simp [nextIn] at h
  | cons x xs ih =>
      cases xs with
      | nil => simp [nextIn] at h
      | cons y rest =>
          simp only [nextIn] at h
          rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
          split_ifs at h with hxa
          · subst hxa; cases h; intro heq; exact hxnot (by simp [heq])
          · exact ih hnd' h

theorem head?_eq_some_iff_mem_prevIn_none {a : α} :
    ∀ {l : List α}, l.Nodup → (l.head? = some a ↔ a ∈ l ∧ prevIn a l = none)
  | [], _ => by simp
  | [x], _ => by simp [prevIn, eq_comm]
  | x :: y :: rest, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
      simp only [List.head?_cons, Option.some.injEq, List.mem_cons, prevIn]
      constructor
      · rintro rfl
        have hyx : y ≠ x := fun h => hxnot (by simp [h])
        refine ⟨Or.inl rfl, ?_⟩
        rw [if_neg hyx]
        cases hp : prevIn x (y :: rest) with
        | none => rfl
        | some z => exact False.elim (hxnot (prevIn_mem_right hp))
      · rintro ⟨rfl | hmem, hp⟩
        · rfl
        · by_cases hya : y = a
          · simp [hya] at hp
          · simp only [hya, ↓reduceIte] at hp
            have hmem' : a ∈ y :: rest := List.mem_cons.mpr hmem
            have hhead := (head?_eq_some_iff_mem_prevIn_none hnd').mpr ⟨hmem', hp⟩
            simp at hhead; exact False.elim (hya hhead)

theorem getLast?_eq_some_iff_mem_nextIn_none {a : α} :
    ∀ {l : List α}, l.Nodup → (l.getLast? = some a ↔ a ∈ l ∧ nextIn a l = none)
  | [], _ => by simp
  | [x], _ => by simp [nextIn, eq_comm]
  | x :: y :: rest, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd'⟩
      simp only [List.getLast?_cons_cons, nextIn]
      constructor
      · intro hlast
        have h' := (getLast?_eq_some_iff_mem_nextIn_none hnd').mp hlast
        have hxa : x ≠ a := fun h => hxnot (h ▸ h'.1)
        exact ⟨List.mem_cons_of_mem x h'.1, by rw [if_neg hxa]; exact h'.2⟩
      · rintro ⟨hmem, hn⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · simp at hn
        · have hxa : x ≠ a := fun h => hxnot (h ▸ hmem')
          rw [if_neg hxa] at hn
          exact (getLast?_eq_some_iff_mem_nextIn_none hnd').mpr ⟨hmem', hn⟩

end ListNav

-- Section 1: Vertex Types of the QBF Bipartite Core

/-- Internal vertices of one 18-vertex bipartite 2-token bit gadget. -/
inductive BitV where
  | goB | goA | retB | retA | bsw
  | a0 | a1 | b0 | b1 | e0 | e1
  | bm0 | bm1 | am | bo0 | bo1 | ao0 | ao1
  deriving DecidableEq, Repr

/-- Explicit 2-coloring of `BitV`: `false` = B-side, `true` = A-side. -/
def bitSide : BitV → Bool
  | .goB | .retB | .bsw | .b0 | .b1 | .bm0 | .bm1 | .bo0 | .bo1 => false
  | .goA | .retA | .a0 | .a1 | .e0 | .e1 | .am | .ao0 | .ao1 => true

instance : Fintype BitV where
  elems := {.goB, .goA, .retB, .retA, .bsw, .a0, .a1, .b0, .b1, .e0, .e1,
            .bm0, .bm1, .am, .bo0, .bo1, .ao0, .ao1}
  complete x := by cases x <;> decide

theorem card_BitV : Fintype.card BitV = 18 := by decide

/-- Internal vertices of the 6-vertex bipartite `TOP` target gadget. -/
inductive TopV where
  | goB | goA | midA | midB | finA | finB
  deriving DecidableEq, Repr

/-- Explicit 2-coloring of `TopV`. -/
def topSide : TopV → Bool
  | .goB | .midB | .finB => false
  | .goA | .midA | .finA => true

instance : Fintype TopV where
  elems := {.goB, .goA, .midA, .midB, .finA, .finB}
  complete x := by cases x <;> decide

theorem card_TopV : Fintype.card TopV = 6 := by decide

/-- Index of a literal occurrence `(clause, literal)` in `Φ`. -/
abbrev LitId (Φ : QBF) := Σ c : Fin Φ.clauses.length, Fin Φ.clauses[c].length

/-- Canonical `Nodup` list of all literal occurrences in `Φ`. -/
def allLitIds (Φ : QBF) : List (LitId Φ) :=
  (List.finRange Φ.clauses.length).flatMap fun c =>
    (List.finRange Φ.clauses[c].length).map fun l => ⟨c, l⟩

theorem mem_allLitIds (Φ : QBF) (q : LitId Φ) : q ∈ allLitIds Φ := by
  rcases q with ⟨c, l⟩
  simp [allLitIds]

theorem allLitIds_nodup (Φ : QBF) : (allLitIds Φ).Nodup := by
  unfold allLitIds
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro c _
    exact (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl)
  · exact (List.nodup_finRange _).pairwise_of_forall_ne fun c₁ _ c₂ _ hne q h₁ h₂ => by
      simp only [List.mem_map, List.mem_finRange, true_and] at h₁ h₂
      rcases h₁ with ⟨l₁, rfl⟩
      rcases h₂ with ⟨l₂, heq⟩
      exact hne (congrArg Sigma.fst heq).symm

/-- Lock identifier: `.inl v` is the existential-zero lock `lkE v`; `.inr q` is clause lock `lkC q`. -/
abbrev LockId (Φ : QBF) := Fin Φ.qprefix.length ⊕ LitId Φ

/-- Bit gadget identifier in `QCore Φ`. -/
inductive BitId (Φ : QBF) where
  | var (v : Fin Φ.qprefix.length)
  | lkE (v : Fin Φ.qprefix.length)
  | lkC (q : LitId Φ)
  | bar
  deriving DecidableEq

/-- Wire gadget identifier in `QCore Φ`. -/
inductive WireId (Φ : QBF) where
  | ent (i : Fin (Φ.qprefix.length + 1))
  | pas (i : Fin (Φ.qprefix.length + 1))
  | cl (c : Fin (Φ.clauses.length + 1))
  | sp (q : LitId Φ)
  | mg (q : LitId Φ)
  deriving DecidableEq

/-- Core vertex type for the bipartite 2-token QBF circuit of `Φ`. -/
inductive QCore (Φ : QBF) where
  | wire (w : WireId Φ) (sideA : Bool)
  | bit (b : BitId Φ) (x : BitV)
  | slot (lk : LockId Φ) (sideA : Bool)
  | top (t : TopV)
  deriving DecidableEq

/-- Explicit 2-coloring of `QCore Φ`: `false` = B-side, `true` = A-side. -/
def qSide (Φ : QBF) : QCore Φ → Bool
  | .wire _ s => s
  | .bit _ x => bitSide x
  | .slot _ s => s
  | .top t => topSide t

/-- Whether a lock identifier is actively connected to a variable chain. -/
def lockActive (Φ : QBF) : LockId Φ → Bool
  | .inl v => Φ.qprefix[v] == .ex
  | .inr _ => true

/-- Variable read by lock `lk`. -/
def lockVar (Φ : QBF) : LockId Φ → Fin Φ.qprefix.length
  | .inl v => v
  | .inr ⟨c, l⟩ => (Φ.clauses[c][l]).1

/-- Polarity read by lock `lk`. -/
def lockPol (Φ : QBF) : LockId Φ → Bool
  | .inl _ => false
  | .inr ⟨c, l⟩ => (Φ.clauses[c][l]).2

/-- The `BitId` corresponding to lock `lk`. -/
def lockBit {Φ : QBF} : LockId Φ → BitId Φ
  | .inl v => .lkE v
  | .inr q => .lkC q

/-- Ordered list of active locks spliced into variable `v`'s `pol`-chain. -/
def slotList (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool) : List (LockId Φ) :=
  (if pol = false ∧ Φ.qprefix[v] = .ex then [Sum.inl v] else []) ++
  (allLitIds Φ).filterMap fun q =>
    if Φ.clauses[q.1][q.2] = (v, pol) then some (Sum.inr q) else none

theorem mem_slotList_iff (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool) (lk : LockId Φ) :
    lk ∈ slotList Φ v pol ↔
      lockActive Φ lk = true ∧ lockVar Φ lk = v ∧ lockPol Φ lk = pol := by
  cases lk with
  | inl v' =>
      simp only [slotList, List.mem_append, List.mem_filterMap, lockActive, lockVar, lockPol,
        beq_iff_eq]
      constructor
      · rintro (h | ⟨q, _, hq⟩)
        · split_ifs at h with hc
          · simp only [List.mem_singleton, Sum.inl.injEq] at h
            subst h; exact ⟨hc.2, rfl, hc.1.symm⟩
          · cases h
        · split_ifs at hq; cases hq
      · rintro ⟨hex, rfl, hpol⟩
        left; rw [if_pos ⟨hpol.symm, hex⟩]; simp
  | inr q =>
      simp only [slotList, List.mem_append, List.mem_filterMap, lockActive, lockVar, lockPol]
      constructor
      · rintro (h | ⟨q', _, hq'⟩)
        · split_ifs at h <;> simp at h
        · split_ifs at hq' with hc
          cases hq'; exact ⟨trivial, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
      · rintro ⟨_, hv, hp⟩
        right; refine ⟨q, mem_allLitIds Φ q, ?_⟩
        rw [if_pos (Prod.ext hv hp)]

theorem slotList_nodup (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool) :
    (slotList Φ v pol).Nodup := by
  unfold slotList
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · split_ifs <;> simp
  · refine (allLitIds_nodup Φ).filterMap ?_
    intro q₁ q₂ x h₁ h₂
    split_ifs at h₁ <;> try cases h₁
    split_ifs at h₂ <;> try cases h₂
    rfl
  · intro x hx₁ y hx₂ heq
    subst heq
    split_ifs at hx₁
    · simp only [List.mem_singleton] at hx₁; subst hx₁
      simp only [List.mem_filterMap] at hx₂
      rcases hx₂ with ⟨q, _, hq⟩
      split_ifs at hq
      cases hq
    · cases hx₁

-- Section 2: Fintype Instances and Linear Core Size Bound

/-- Equivalence identifying `BitId Φ` with a sum of finite types. -/
def bitIdEquiv (Φ : QBF) :
    BitId Φ ≃ Fin Φ.qprefix.length ⊕ Fin Φ.qprefix.length ⊕ LitId Φ ⊕ Unit where
  toFun
    | .var v => .inl v
    | .lkE v => .inr (.inl v)
    | .lkC q => .inr (.inr (.inl q))
    | .bar   => .inr (.inr (.inr ()))
  invFun
    | .inl v => .var v
    | .inr (.inl v) => .lkE v
    | .inr (.inr (.inl q)) => .lkC q
    | .inr (.inr (.inr ())) => .bar
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | v | q | u <;> rfl

/-- Equivalence identifying `WireId Φ` with a sum of finite types. -/
def wireIdEquiv (Φ : QBF) :
    WireId Φ ≃
      Fin (Φ.qprefix.length + 1) ⊕ Fin (Φ.qprefix.length + 1) ⊕
      Fin (Φ.clauses.length + 1) ⊕ LitId Φ ⊕ LitId Φ where
  toFun
    | .ent i => .inl i
    | .pas i => .inr (.inl i)
    | .cl c  => .inr (.inr (.inl c))
    | .sp q  => .inr (.inr (.inr (.inl q)))
    | .mg q  => .inr (.inr (.inr (.inr q)))
  invFun
    | .inl i => .ent i
    | .inr (.inl i) => .pas i
    | .inr (.inr (.inl c)) => .cl c
    | .inr (.inr (.inr (.inl q))) => .sp q
    | .inr (.inr (.inr (.inr q))) => .mg q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | i | c | q | q <;> rfl

/-- Equivalence identifying `QCore Φ` with a sum of products of finite types. -/
def qCoreEquiv (Φ : QBF) :
    QCore Φ ≃ (WireId Φ × Bool) ⊕ (BitId Φ × BitV) ⊕ (LockId Φ × Bool) ⊕ TopV where
  toFun
    | .wire w s => .inl (w, s)
    | .bit b x  => .inr (.inl (b, x))
    | .slot l s => .inr (.inr (.inl (l, s)))
    | .top t    => .inr (.inr (.inr t))
  invFun
    | .inl (w, s) => .wire w s
    | .inr (.inl (b, x)) => .bit b x
    | .inr (.inr (.inl (l, s))) => .slot l s
    | .inr (.inr (.inr t)) => .top t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨w, s⟩ | ⟨b, x⟩ | ⟨l, s⟩ | t <;> rfl

instance (Φ : QBF) : Fintype (BitId Φ) := Fintype.ofEquiv _ (bitIdEquiv Φ).symm
instance (Φ : QBF) : Fintype (WireId Φ) := Fintype.ofEquiv _ (wireIdEquiv Φ).symm
instance (Φ : QBF) : Fintype (QCore Φ) := Fintype.ofEquiv _ (qCoreEquiv Φ).symm

theorem card_LitId (Φ : QBF) : Fintype.card (LitId Φ) = Φ.litCount := by
  rw [Fintype.card_sigma, QBF.litCount]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem card_QCore_le (Φ : QBF) : Fintype.card (QCore Φ) ≤ 42 * Φ.size := by
  have hB : Fintype.card (BitId Φ) = 2 * Φ.qprefix.length + Φ.litCount + 1 := by
    rw [Fintype.card_congr (bitIdEquiv Φ)]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, card_LitId]; omega
  have hW : Fintype.card (WireId Φ) =
      2 * Φ.qprefix.length + Φ.clauses.length + 2 * Φ.litCount + 3 := by
    rw [Fintype.card_congr (wireIdEquiv Φ)]
    simp only [Fintype.card_sum, Fintype.card_fin, card_LitId]; omega
  have hL : Fintype.card (LockId Φ) = Φ.qprefix.length + Φ.litCount := by
    simp only [Fintype.card_sum, Fintype.card_fin, card_LitId]
  rw [Fintype.card_congr (qCoreEquiv Φ)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, card_BitV, card_TopV,
    hB, hW, hL, QBF.size]
  omega

-- Section 3: Core Incidence Lists `qH` and `qL`

/-- Incoming A-side neighbors of `wire w false`. -/
def wireIn (Φ : QBF) : WireId Φ → List (QCore Φ)
  | .ent k =>
      if h : 0 < k.val then
        let i : Fin Φ.qprefix.length := ⟨k.val - 1, by omega⟩
        [.wire (.ent i.castSucc) true, .bit (.var i) .retA]
      else []
  | .pas k =>
      if h : k.val < Φ.qprefix.length then
        let i : Fin Φ.qprefix.length := ⟨k.val, h⟩
        if Φ.qprefix[i] = .ex then [.bit (.lkE i) .ao1, .bit (.var i) .ao1]
        else [.bit (.var i) .ao1]
      else [.bit .bar .ao1]
  | .cl k =>
      if h : 0 < k.val then
        let c : Fin Φ.clauses.length := ⟨k.val - 1, by omega⟩
        if h0 : 0 < Φ.clauses[c].length then [.wire (.mg ⟨c, ⟨0, h0⟩⟩) true]
        else []
      else [.wire (.ent (Fin.last _)) true]
  | .sp ⟨c, l⟩ =>
      if h : 0 < l.val then [.wire (.sp ⟨c, ⟨l.val - 1, by omega⟩⟩) true]
      else [.wire (.cl c.castSucc) true]
  | .mg ⟨c, l⟩ =>
      if h : l.val + 1 < Φ.clauses[c].length then
        [.bit (.lkC ⟨c, l⟩) .ao1, .wire (.mg ⟨c, ⟨l.val + 1, h⟩⟩) true]
      else [.bit (.lkC ⟨c, l⟩) .ao1]

/-- Outgoing B-side neighbors of `wire w true`. -/
def wireOut (Φ : QBF) : WireId Φ → List (QCore Φ)
  | .ent k =>
      if h : k.val < Φ.qprefix.length then
        let i : Fin Φ.qprefix.length := ⟨k.val, h⟩
        if Φ.qprefix[i] = .ex then [.wire (.ent i.succ) false, .bit (.var i) .goB]
        else [.wire (.ent i.succ) false]
      else [.wire (.cl 0) false]
  | .pas k =>
      if h : 0 < k.val then
        let i : Fin Φ.qprefix.length := ⟨k.val - 1, by omega⟩
        if Φ.qprefix[i] = .ex then [.bit (.lkE i) .goB, .bit (.var i) .goB]
        else [.bit (.var i) .goB]
      else [.top .goB]
  | .cl k =>
      if h : k.val < Φ.clauses.length then
        let c : Fin Φ.clauses.length := ⟨k.val, h⟩
        if h0 : 0 < Φ.clauses[c].length then [.wire (.sp ⟨c, ⟨0, h0⟩⟩) false]
        else []
      else [.bit .bar .goB]
  | .sp ⟨c, l⟩ =>
      if h : l.val + 1 < Φ.clauses[c].length then
        [.bit (.lkC ⟨c, l⟩) .goB, .wire (.sp ⟨c, ⟨l.val + 1, h⟩⟩) false]
      else [.bit (.lkC ⟨c, l⟩) .goB]
  | .mg ⟨c, l⟩ =>
      if h : 0 < l.val then [.wire (.mg ⟨c, ⟨l.val - 1, by omega⟩⟩) false]
      else [.wire (.cl c.succ) false]

/-- External A-side inputs to `bit b .goB`. -/
def bitIn (Φ : QBF) : BitId Φ → List (QCore Φ)
  | .var i =>
      if Φ.qprefix[i] = .ex then [.wire (.ent i.castSucc) true, .wire (.pas i.succ) true]
      else [.wire (.pas i.succ) true]
  | .lkE i => if Φ.qprefix[i] = .ex then [.wire (.pas i.succ) true] else []
  | .lkC q => [.wire (.sp q) true]
  | .bar   => [.wire (.cl (Fin.last _)) true]

/-- Optional external A-side input to `bit b .bsw` (always index 1 of `qH (bit b .bsw)`). -/
def bitBswIn (Φ : QBF) : BitId Φ → List (QCore Φ)
  | .var _ => []
  | .lkE i => if Φ.qprefix[i] = .ex then [.slot (.inl i) true] else []
  | .lkC q => [.slot (.inr q) true]
  | .bar   => [.bit .bar .retA]

/-- Optional external B-side output of `bit b .retA`. -/
def bitRetOut (Φ : QBF) : BitId Φ → List (QCore Φ)
  | .var i => [.wire (.ent i.succ) false]
  | .lkE i => if Φ.qprefix[i] = .ex then [.slot (.inl i) false] else []
  | .lkC q => [.slot (.inr q) false]
  | .bar   => [.bit .bar .bsw]

/-- Optional external B-side output of `bit b .ao1` (always index 1 of `qL (bit b .ao1)`). -/
def bitAo1Out (Φ : QBF) : BitId Φ → List (QCore Φ)
  | .var i => [.wire (.pas i.castSucc) false]
  | .lkE i => if Φ.qprefix[i] = .ex then [.wire (.pas i.castSucc) false] else []
  | .lkC q => [.wire (.mg q) false]
  | .bar   => [.wire (.pas (Fin.last _)) false]

/-- Chain head successor of `bit b .a0`/`.a1`. -/
def chainHead (Φ : QBF) (b : BitId Φ) (pol : Bool) : QCore Φ :=
  match b with
  | .var v =>
      match (slotList Φ v pol).head? with
      | some lk => .slot lk false
      | none    => .bit (.var v) (if pol then .b1 else .b0)
  | _ => .bit b (if pol then .b1 else .b0)

/-- Chain tail predecessor of `bit b .b0`/`.b1`. -/
def chainTail (Φ : QBF) (b : BitId Φ) (pol : Bool) : QCore Φ :=
  match b with
  | .var v =>
      match (slotList Φ v pol).getLast? with
      | some lk => .slot lk true
      | none    => .bit (.var v) (if pol then .a1 else .a0)
  | _ => .bit b (if pol then .a1 else .a0)

/-- Predecessor of an active slot `lk` on its variable chain. -/
def slotPrev (Φ : QBF) (lk : LockId Φ) : QCore Φ :=
  match prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
  | some lk' => .slot lk' true
  | none     => .bit (.var (lockVar Φ lk)) (if lockPol Φ lk then .a1 else .a0)

/-- Successor of an active slot `lk` on its variable chain. -/
def slotNext (Φ : QBF) (lk : LockId Φ) : QCore Φ :=
  match nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
  | some lk' => .slot lk' false
  | none     => .bit (.var (lockVar Φ lk)) (if lockPol Φ lk then .b1 else .b0)

/-- High-preference neighbor list `qH Φ u` (incoming edges to `u`). -/
def qH (Φ : QBF) : QCore Φ → List (QCore Φ)
  | .wire w false => wireIn Φ w
  | .wire w true  => [.wire w false]
  | .bit b .goB  => bitIn Φ b
  | .bit b .goA  => [.bit b .goB]
  | .bit b .retB => [.bit b .ao0]
  | .bit b .retA => [.bit b .retB]
  | .bit b .bsw  => .bit b .goA :: bitBswIn Φ b
  | .bit b .a0   => [.bit b .bsw]
  | .bit b .a1   => [.bit b .bsw]
  | .bit b .b0   => [chainTail Φ b false]
  | .bit b .b1   => [chainTail Φ b true]
  | .bit b .e0   => [.bit b .b0]
  | .bit b .e1   => [.bit b .b1]
  | .bit b .bm0  => [.bit b .e1, .bit b .ao1]
  | .bit b .bm1  => [.bit b .e0, .bit b .ao0]
  | .bit b .am   => [.bit b .bm1, .bit b .bm0]
  | .bit b .bo0  => [.bit b .am]
  | .bit b .bo1  => [.bit b .am]
  | .bit b .ao0  => [.bit b .bm0, .bit b .bo0]
  | .bit b .ao1  => [.bit b .bm1, .bit b .bo1]
  | .slot lk false =>
      if lockActive Φ lk then [slotPrev Φ lk, .bit (lockBit lk) .retA] else []
  | .slot lk true => [.slot lk false]
  | .top .goB  => [.wire (.pas 0) true]
  | .top .goA  => [.top .goB]
  | .top .midA => [.top .goB]
  | .top .midB => [.top .goA]
  | .top .finA => [.top .midB]
  | .top .finB => [.top .midA]

/-- Low-preference neighbor list `qL Φ u` (outgoing edges from `u`). -/
def qL (Φ : QBF) : QCore Φ → List (QCore Φ)
  | .wire w false => [.wire w true]
  | .wire w true  => wireOut Φ w
  | .bit b .goB  => [.bit b .goA]
  | .bit b .goA  => [.bit b .bsw]
  | .bit b .retB => [.bit b .retA]
  | .bit b .retA => bitRetOut Φ b
  | .bit b .bsw  => [.bit b .a0, .bit b .a1]
  | .bit b .a0   => [chainHead Φ b false]
  | .bit b .a1   => [chainHead Φ b true]
  | .bit b .b0   => [.bit b .e0]
  | .bit b .b1   => [.bit b .e1]
  | .bit b .e0   => [.bit b .bm1]
  | .bit b .e1   => [.bit b .bm0]
  | .bit b .bm0  => [.bit b .am, .bit b .ao0]
  | .bit b .bm1  => [.bit b .am, .bit b .ao1]
  | .bit b .am   => [.bit b .bo0, .bit b .bo1]
  | .bit b .bo0  => [.bit b .ao0]
  | .bit b .bo1  => [.bit b .ao1]
  | .bit b .ao0  => [.bit b .bm1, .bit b .retB]
  | .bit b .ao1  => .bit b .bm0 :: bitAo1Out Φ b
  | .slot lk false => [.slot lk true]
  | .slot lk true =>
      if lockActive Φ lk then [slotNext Φ lk, .bit (lockBit lk) .bsw] else []
  | .top .goB  => [.top .goA, .top .midA]
  | .top .goA  => [.top .midB]
  | .top .midA => [.top .finB]
  | .top .midB => [.top .finA]
  | .top .finA => []
  | .top .finB => []

-- Section 4: Verification of `qBipCore Φ : BipCore (QCore Φ)`

theorem litId_eq_iff {Φ : QBF} {c₁ c₂ : Fin Φ.clauses.length}
    {l₁ : Fin Φ.clauses[c₁].length} {l₂ : Fin Φ.clauses[c₂].length} :
    (⟨c₁, l₁⟩ : LitId Φ) = ⟨c₂, l₂⟩ ↔ c₁.val = c₂.val ∧ l₁.val = l₂.val := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨hc, hl⟩
    have hc' : c₁ = c₂ := Fin.ext hc
    subst hc'
    exact congrArg (Sigma.mk c₁) (Fin.ext hl)

private theorem slotNext_eq_slot_iff (Φ : QBF) {lk₁ lk₂ : LockId Φ} :
    slotNext Φ lk₁ = .slot lk₂ false ↔ slotPrev Φ lk₂ = .slot lk₁ true := by
  unfold slotNext slotPrev
  set v₁ := lockVar Φ lk₁
  set p₁ := lockPol Φ lk₁
  set v₂ := lockVar Φ lk₂
  set p₂ := lockPol Φ lk₂
  constructor
  · intro h
    cases hn : nextIn lk₁ (slotList Φ v₁ p₁) with
    | none => simp [hn] at h
    | some lk' =>
        simp only [hn, QCore.slot.injEq, and_true] at h; subst lk'
        have hmem := nextIn_mem_right hn
        have ⟨_, hv, hp⟩ := (mem_slotList_iff Φ v₁ p₁ lk₂).mp hmem
        have hprev := (nextIn_eq_some_iff_prevIn_eq_some (slotList_nodup Φ v₁ p₁)).mp hn
        have hv' : v₂ = v₁ := hv
        have hp' : p₂ = p₁ := hp
        change (match prevIn lk₂ (slotList Φ v₂ p₂) with
          | some lk' => QCore.slot lk' true | none => _) = _
        rw [hv', hp', hprev]
  · intro h
    cases hp : prevIn lk₂ (slotList Φ v₂ p₂) with
    | none => simp [hp] at h
    | some lk' =>
        simp only [hp, QCore.slot.injEq, and_true] at h; subst lk'
        have hmem := prevIn_mem_left hp
        have ⟨_, hv, hpol⟩ := (mem_slotList_iff Φ v₂ p₂ lk₁).mp hmem
        have hnext := (nextIn_eq_some_iff_prevIn_eq_some (slotList_nodup Φ v₂ p₂)).mpr hp
        have hv' : v₁ = v₂ := hv
        have hp' : p₁ = p₂ := hpol
        change (match nextIn lk₁ (slotList Φ v₁ p₁) with
          | some lk' => QCore.slot lk' false | none => _) = _
        rw [hv', hp', hnext]

private theorem chainHead_eq_slot_iff (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool)
    (lk : LockId Φ) :
    chainHead Φ (.var v) pol = .slot lk false ↔
      lockActive Φ lk = true ∧ slotPrev Φ lk = .bit (.var v) (if pol then .a1 else .a0) := by
  unfold chainHead slotPrev
  constructor
  · intro h
    cases hh : (slotList Φ v pol).head? with
    | none => simp [hh] at h
    | some lk' =>
        simp only [hh, QCore.slot.injEq, and_true] at h; subst lk'
        have ⟨hmem, hprev⟩ := (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ v pol)).mp hh
        have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v pol lk).mp hmem
        refine ⟨ha, ?_⟩
        rw [hv, hp, hprev]
  · rintro ⟨ha, hprev⟩
    cases hp : prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
    | some _ => simp [hp] at hprev
    | none =>
        simp only [hp, QCore.bit.injEq, BitId.var.injEq] at hprev
        rcases hprev with ⟨hv, hbit⟩
        have hpol : lockPol Φ lk = pol := by
          cases h1 : lockPol Φ lk <;> cases pol <;> simp [h1] at hbit ⊢
        have hmem : lk ∈ slotList Φ v pol :=
          (mem_slotList_iff Φ v pol lk).mpr ⟨ha, hv, hpol⟩
        rw [hv, hpol] at hp
        have hh := (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ v pol)).mpr ⟨hmem, hp⟩
        simp [hh]

private theorem chainTail_eq_slot_iff (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool)
    (lk : LockId Φ) :
    chainTail Φ (.var v) pol = .slot lk true ↔
      lockActive Φ lk = true ∧ slotNext Φ lk = .bit (.var v) (if pol then .b1 else .b0) := by
  unfold chainTail slotNext
  constructor
  · intro h
    cases hl : (slotList Φ v pol).getLast? with
    | none => simp [hl] at h
    | some lk' =>
        simp only [hl, QCore.slot.injEq, and_true] at h; subst lk'
        have ⟨hmem, hnext⟩ := (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ v pol)).mp hl
        have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v pol lk).mp hmem
        refine ⟨ha, ?_⟩
        rw [hv, hp, hnext]
  · rintro ⟨ha, hnext⟩
    cases hn : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
    | some _ => simp [hn] at hnext
    | none =>
        simp only [hn, QCore.bit.injEq, BitId.var.injEq] at hnext
        rcases hnext with ⟨hv, hbit⟩
        have hpol : lockPol Φ lk = pol := by
          cases h1 : lockPol Φ lk <;> cases pol <;> simp [h1] at hbit ⊢
        have hmem : lk ∈ slotList Φ v pol :=
          (mem_slotList_iff Φ v pol lk).mpr ⟨ha, hv, hpol⟩
        rw [hv, hpol] at hn
        have hl := (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ v pol)).mpr ⟨hmem, hn⟩
        simp [hl]

private theorem chainHead_eq_bit_iff (Φ : QBF) (b : BitId Φ) (pol : Bool) (b' : BitId Φ) (x : BitV) :
    chainHead Φ b pol = .bit b' x ↔
      b = b' ∧ x = (if pol then .b1 else .b0) ∧
      chainTail Φ b' pol = .bit b (if pol then .a1 else .a0) := by
  cases b with
  | var v =>
      unfold chainHead chainTail
      cases h : slotList Φ v pol with
      | nil =>
          simp only [h, List.head?_nil, QCore.bit.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, by simp [h]⟩
          · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      | cons hd tl =>
          simp only [h, List.head?_cons, reduceCtorEq, false_iff]
          rintro ⟨rfl, rfl, htail⟩
          dsimp only at htail; rw [h] at htail
          cases hg : (hd :: tl).getLast? with
          | none => exact absurd hg (by simp)
          | some _ => simp [hg] at htail
  | lkE v =>
      constructor
      · intro h; simp only [chainHead, QCore.bit.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp [chainTail]
      · rintro ⟨rfl, rfl, _⟩; rfl
  | lkC q =>
      constructor
      · intro h; simp only [chainHead, QCore.bit.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp [chainTail]
      · rintro ⟨rfl, rfl, _⟩; rfl
  | bar =>
      constructor
      · intro h; simp only [chainHead, QCore.bit.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp [chainTail]
      · rintro ⟨rfl, rfl, _⟩; rfl

private theorem mem_wireOut_wire_iff (Φ : QBF) (w₁ w₂ : WireId Φ) :
    .wire w₂ false ∈ wireOut Φ w₁ ↔ .wire w₁ true ∈ wireIn Φ w₂ := by
  constructor
  · intro h
    cases w₁ with
    | ent k₁ =>
        simp only [wireOut] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, reduceCtorEq,
            or_false, and_true] at h
          subst h; simp only [wireIn, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte,
            List.mem_cons, QCore.wire.injEq, WireId.ent.injEq, and_true]
          left; exact Fin.ext (by simp)
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireIn, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte,
            List.mem_cons, QCore.wire.injEq, WireId.ent.injEq, and_true]
          left; exact Fin.ext (by simp)
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireIn, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
            List.mem_singleton, QCore.wire.injEq, WireId.ent.injEq, and_true]
          exact Fin.ext (by simp; omega)
    | pas k₁ =>
        simp only [wireOut] at h; split_ifs at h <;> simp at h
    | cl k₁ =>
        simp only [wireOut] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireIn, lt_self_iff_false, ↓reduceDIte, List.mem_singleton,
            QCore.wire.injEq, WireId.cl.injEq, and_true]
          exact Fin.ext (by simp)
        · simp at h
        · simp at h
    | sp q₁ =>
        rcases q₁ with ⟨c₁, l₁⟩; simp only [wireOut] at h
        split_ifs at h with h1
        · simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, reduceCtorEq,
            false_or, or_false, and_true] at h
          subst h; simp only [wireIn, Nat.zero_lt_succ, ↓reduceDIte, List.mem_singleton,
            QCore.wire.injEq, WireId.sp.injEq, and_true, litId_eq_iff]
          exact ⟨trivial, by simp⟩
        · simp at h
    | mg q₁ =>
        rcases q₁ with ⟨c₁, l₁⟩; simp only [wireOut] at h
        split_ifs at h with h1
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          have hlt : l₁.val - 1 + 1 < Φ.clauses[c₁].length := by omega
          simp only [wireIn, hlt, ↓reduceDIte, List.mem_cons, List.not_mem_nil,
            QCore.wire.injEq, WireId.mg.injEq, and_true, or_false, litId_eq_iff]
          right; exact ⟨trivial, by omega⟩
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          have hpos : 0 < Φ.clauses[c₁].length := Nat.zero_lt_of_lt l₁.isLt
          simp only [wireIn, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
          have hpos' : 0 < Φ.clauses[(⟨(c₁.val + 1) - 1, by omega⟩ : Fin Φ.clauses.length)].length := by
            simpa using hpos
          rw [dif_pos hpos']
          simp only [List.mem_singleton, QCore.wire.injEq, WireId.mg.injEq, and_true, litId_eq_iff]
          exact ⟨by simp, by omega⟩
  · intro h
    cases w₂ with
    | ent k₂ =>
        simp only [wireIn] at h
        split_ifs at h with h1
        · simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, reduceCtorEq,
            or_false, and_true] at h
          subst h
          have hlt : (⟨k₂.val - 1, by omega⟩ : Fin Φ.qprefix.length).castSucc.val < Φ.qprefix.length := by
            simp; omega
          simp only [wireOut, hlt, ↓reduceDIte]
          split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq,
            WireId.ent.injEq, and_true, or_false]
          · left; exact Fin.ext (by simp; omega)
          · exact Fin.ext (by simp; omega)
        · simp at h
    | pas k₂ =>
        simp only [wireIn] at h; split_ifs at h <;> simp at h
    | cl k₂ =>
        simp only [wireIn] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireOut, lt_self_iff_false, ↓reduceDIte, List.mem_singleton,
            QCore.wire.injEq, WireId.cl.injEq, and_true]
          exact Fin.ext (by simp; omega)
        · simp at h
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireOut, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
            List.mem_singleton, QCore.wire.injEq, WireId.cl.injEq, and_true]
          exact Fin.ext (by simp only [Fin.val_zero]; omega)
    | sp q₂ =>
        rcases q₂ with ⟨c₂, l₂⟩; simp only [wireIn] at h
        split_ifs at h with h1
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          have hlt : l₂.val - 1 + 1 < Φ.clauses[c₂].length := by omega
          simp only [wireOut, hlt, ↓reduceDIte, List.mem_cons, List.not_mem_nil,
            QCore.wire.injEq, WireId.sp.injEq, and_true, or_false, litId_eq_iff]
          right; exact ⟨trivial, by omega⟩
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          have hpos : 0 < Φ.clauses[c₂].length := Nat.zero_lt_of_lt l₂.isLt
          simp only [wireOut, Fin.coe_castSucc, c₂.isLt, ↓reduceDIte]
          have hpos' : 0 < Φ.clauses[(⟨c₂.val, c₂.isLt⟩ : Fin Φ.clauses.length)].length := hpos
          rw [dif_pos hpos']
          simp only [List.mem_singleton, QCore.wire.injEq, WireId.sp.injEq, and_true, litId_eq_iff]
          exact ⟨trivial, by omega⟩
    | mg q₂ =>
        rcases q₂ with ⟨c₂, l₂⟩; simp only [wireIn] at h
        split_ifs at h with h1
        · simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, reduceCtorEq,
            false_or, or_false, and_true] at h
          subst h; simp only [wireOut, Nat.zero_lt_succ, ↓reduceDIte, List.mem_singleton,
            QCore.wire.injEq, WireId.mg.injEq, and_true, litId_eq_iff]
          exact ⟨trivial, by simp⟩
        · simp at h

private theorem mem_wireOut_bit_iff (Φ : QBF) (w : WireId Φ) (b : BitId Φ) (x : BitV) :
    .bit b x ∈ wireOut Φ w ↔ x = .goB ∧ .wire w true ∈ bitIn Φ b := by
  constructor
  · intro h
    cases w with
    | ent k =>
        simp only [wireOut] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, reduceCtorEq,
            false_or, or_false] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          simp only [bitIn, h2, ↓reduceIte, List.mem_cons, QCore.wire.injEq, WireId.ent.injEq, and_true]
          left; exact Fin.ext (by simp)
        · simp at h
        · simp at h
    | pas k =>
        simp only [wireOut] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, or_false] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨rfl, ?_⟩
            simp only [bitIn, h2, ↓reduceIte, List.mem_singleton, QCore.wire.injEq, WireId.pas.injEq, and_true]
            exact Fin.ext (by simp; omega)
          · refine ⟨rfl, ?_⟩
            simp only [bitIn, h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, QCore.wire.injEq,
              WireId.pas.injEq, and_true, or_false]
            right; exact Fin.ext (by simp; omega)
        · simp only [List.mem_singleton, QCore.bit.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          simp only [bitIn, h2, ↓reduceIte, List.mem_singleton, QCore.wire.injEq, WireId.pas.injEq, and_true]
          exact Fin.ext (by simp; omega)
        · simp at h
    | cl k =>
        simp only [wireOut] at h
        split_ifs at h with h1 h2
        · simp at h
        · simp at h
        · simp only [List.mem_singleton, QCore.bit.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          simp only [bitIn, List.mem_singleton, QCore.wire.injEq, WireId.cl.injEq, and_true]
          exact Fin.ext (by simp; omega)
    | sp q =>
        simp only [wireOut] at h
        split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, reduceCtorEq, or_false] at h
          rcases h with ⟨rfl, rfl⟩; simp [bitIn]
        · simp only [List.mem_singleton, QCore.bit.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp [bitIn]
    | mg q =>
        simp only [wireOut] at h; split_ifs at h <;> simp at h
  · rintro ⟨rfl, h⟩
    cases b with
    | var i =>
        simp only [bitIn] at h
        split_ifs at h with hex
        · simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, and_true, or_false] at h
          rcases h with rfl | rfl
          · simp only [wireOut, Fin.coe_castSucc, i.isLt, ↓reduceDIte]
            have hex' : Φ.qprefix[(⟨i.val, i.isLt⟩ : Fin Φ.qprefix.length)] = Quant.ex := hex
            rw [if_pos hex']; simp
          · simp only [wireOut, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
            have hex' : Φ.qprefix[(⟨(i.val + 1) - 1, by omega⟩ : Fin Φ.qprefix.length)] = Quant.ex := by
              simpa using hex
            rw [if_pos hex']; simp
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          simp only [wireOut, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
          have hne' : Φ.qprefix[(⟨(i.val + 1) - 1, by omega⟩ : Fin Φ.qprefix.length)] ≠ Quant.ex := by
            simpa using hex
          rw [if_neg hne']; simp
    | lkE i =>
        simp only [bitIn] at h
        split_ifs at h with hex
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h
          simp only [wireOut, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
          have hex' : Φ.qprefix[(⟨(i.val + 1) - 1, by omega⟩ : Fin Φ.qprefix.length)] = Quant.ex := by
            simpa using hex
          rw [if_pos hex']; simp
        · simp at h
    | lkC q =>
        simp only [bitIn, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp only [wireOut]; split_ifs <;> simp
    | bar =>
        simp only [bitIn, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp [wireOut]

private theorem mem_bitRetOut_wire_iff (Φ : QBF) (b : BitId Φ) (w : WireId Φ) :
    .wire w false ∈ bitRetOut Φ b ↔ .bit b .retA ∈ wireIn Φ w := by
  constructor
  · intro h
    cases b with
    | var i =>
        simp only [bitRetOut, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp only [wireIn, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, List.mem_cons,
          List.not_mem_nil, QCore.bit.injEq, BitId.var.injEq, and_true, or_false]
        right; exact Fin.ext (by simp)
    | lkE i => simp only [bitRetOut] at h; split_ifs at h <;> simp at h
    | lkC q => simp [bitRetOut] at h
    | bar   => simp [bitRetOut] at h
  · intro h
    cases w with
    | ent k =>
        simp only [wireIn] at h
        split_ifs at h with h1
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, reduceCtorEq,
            false_or, or_false, and_true] at h
          subst h; simp only [bitRetOut, List.mem_singleton, QCore.wire.injEq, WireId.ent.injEq, and_true]
          exact Fin.ext (by simp; omega)
        · simp at h
    | pas k => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | cl k  => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | sp q  => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | mg q  => simp only [wireIn] at h; split_ifs at h <;> simp at h

private theorem mem_bitAo1Out_wire_iff (Φ : QBF) (b : BitId Φ) (w : WireId Φ) :
    .wire w false ∈ bitAo1Out Φ b ↔ .bit b .ao1 ∈ wireIn Φ w := by
  constructor
  · intro h
    cases b with
    | var i =>
        simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp only [wireIn, Fin.coe_castSucc, i.isLt, ↓reduceDIte]
        split_ifs <;> simp
    | lkE i =>
        simp only [bitAo1Out] at h
        split_ifs at h with hex
        · simp only [List.mem_singleton, QCore.wire.injEq, and_true] at h
          subst h; simp only [wireIn, Fin.coe_castSucc, i.isLt, ↓reduceDIte]
          have hex' : Φ.qprefix[(⟨i.val, i.isLt⟩ : Fin Φ.qprefix.length)] = Quant.ex := hex
          rw [if_pos hex']; simp
        · simp at h
    | lkC q =>
        simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp only [wireIn]; split_ifs <;> simp
    | bar =>
        simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, and_true] at h
        subst h; simp [wireIn]
  · intro h
    cases w with
    | ent k => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | pas k =>
        simp only [wireIn] at h
        split_ifs at h with h1 h2
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, and_true, or_false] at h
          rcases h with rfl | rfl
          · simp only [bitAo1Out, h2, ↓reduceIte, List.mem_singleton, QCore.wire.injEq,
              WireId.pas.injEq, and_true]
            exact Fin.ext (by simp)
          · simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, WireId.pas.injEq, and_true]
            exact Fin.ext (by simp)
        · simp only [List.mem_singleton, QCore.bit.injEq, and_true] at h
          subst h; simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, WireId.pas.injEq, and_true]
          exact Fin.ext (by simp)
        · simp only [List.mem_singleton, QCore.bit.injEq, and_true] at h
          subst h; simp only [bitAo1Out, List.mem_singleton, QCore.wire.injEq, WireId.pas.injEq, and_true]
          exact Fin.ext (by simp; omega)
    | cl k => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | sp q => simp only [wireIn] at h; split_ifs at h <;> simp at h
    | mg q =>
        simp only [wireIn] at h
        split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, QCore.bit.injEq, reduceCtorEq, or_false, and_true] at h
          subst h; simp [bitAo1Out]
        · simp only [List.mem_singleton, QCore.bit.injEq, and_true] at h
          subst h; simp [bitAo1Out]

private theorem mem_bitRetOut_slot_iff (Φ : QBF) (b : BitId Φ) (lk : LockId Φ) :
    .slot lk false ∈ bitRetOut Φ b ↔ lockActive Φ lk = true ∧ b = lockBit lk := by
  cases b <;> cases lk <;>
    simp only [bitRetOut, lockActive, lockBit, beq_iff_eq] <;>
    (try split_ifs) <;> simp_all [eq_comm]
  intro h1 h2; subst h2; contradiction

private theorem mem_bitBswIn_slot_iff (Φ : QBF) (b : BitId Φ) (lk : LockId Φ) :
    .slot lk true ∈ bitBswIn Φ b ↔ lockActive Φ lk = true ∧ b = lockBit lk := by
  cases b <;> cases lk <;>
    simp only [bitBswIn, lockActive, lockBit, beq_iff_eq] <;>
    (try split_ifs) <;> simp_all [eq_comm]
  intro h1 h2; subst h2; contradiction

private theorem qSide_of_mem_wireIn {Φ : QBF} {w : WireId Φ} {u : QCore Φ}
    (h : u ∈ wireIn Φ w) : qSide Φ u = true := by
  cases w <;> simp only [wireIn] at h <;> (try split_ifs at h) <;> simp at h <;>
    rcases h with rfl | rfl <;> rfl

private theorem qSide_of_mem_wireOut {Φ : QBF} {w : WireId Φ} {u : QCore Φ}
    (h : u ∈ wireOut Φ w) : qSide Φ u = false := by
  cases w <;> simp only [wireOut] at h <;> (try split_ifs at h) <;> simp at h <;>
    rcases h with rfl | rfl <;> rfl

private theorem qSide_of_mem_bitIn {Φ : QBF} {b : BitId Φ} {u : QCore Φ}
    (h : u ∈ bitIn Φ b) : qSide Φ u = true := by
  cases b <;> simp only [bitIn] at h <;> (try split_ifs at h) <;> simp at h <;>
    rcases h with rfl | rfl <;> rfl

private theorem qSide_of_mem_bitBswIn {Φ : QBF} {b : BitId Φ} {u : QCore Φ}
    (h : u ∈ bitBswIn Φ b) : qSide Φ u = true := by
  cases b <;> simp only [bitBswIn] at h <;> (try split_ifs at h) <;> simp at h <;>
    subst h <;> rfl

private theorem qSide_of_mem_bitRetOut {Φ : QBF} {b : BitId Φ} {u : QCore Φ}
    (h : u ∈ bitRetOut Φ b) : qSide Φ u = false := by
  cases b <;> simp only [bitRetOut] at h <;> (try split_ifs at h) <;> simp at h <;>
    subst h <;> rfl

private theorem qSide_of_mem_bitAo1Out {Φ : QBF} {b : BitId Φ} {u : QCore Φ}
    (h : u ∈ bitAo1Out Φ b) : qSide Φ u = false := by
  cases b <;> simp only [bitAo1Out] at h <;> (try split_ifs at h) <;> simp at h <;>
    subst h <;> rfl

private theorem qSide_chainHead (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    qSide Φ (chainHead Φ b pol) = false := by
  cases b with
  | var v => simp only [chainHead]; cases (slotList Φ v pol).head? <;> cases pol <;> rfl
  | _ => simp only [chainHead]; cases pol <;> rfl

private theorem qSide_chainTail (Φ : QBF) (b : BitId Φ) (pol : Bool) :
    qSide Φ (chainTail Φ b pol) = true := by
  cases b with
  | var v => simp only [chainTail]; cases (slotList Φ v pol).getLast? <;> cases pol <;> rfl
  | _ => simp only [chainTail]; cases pol <;> rfl

private theorem qSide_slotPrev (Φ : QBF) (lk : LockId Φ) : qSide Φ (slotPrev Φ lk) = true := by
  unfold slotPrev; cases prevIn lk _ <;> cases lockPol Φ lk <;> rfl

private theorem qSide_slotNext (Φ : QBF) (lk : LockId Φ) : qSide Φ (slotNext Φ lk) = false := by
  unfold slotNext; cases nextIn lk _ <;> cases lockPol Φ lk <;> rfl

theorem qL_side_ne (Φ : QBF) {u v : QCore Φ} (h : v ∈ qL Φ u) : qSide Φ u ≠ qSide Φ v := by
  cases u with
  | wire w s =>
      cases s
      · simp only [qL, List.mem_singleton] at h; subst h; simp [qSide]
      · rw [qSide, qSide_of_mem_wireOut h]; simp
  | bit b x =>
      cases x <;> simp only [qL, List.mem_cons, List.not_mem_nil, or_false] at h
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rw [qSide, bitSide, qSide_of_mem_bitRetOut h]; simp
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · subst h; rw [qSide, bitSide, qSide_chainHead]; simp
      · subst h; rw [qSide, bitSide, qSide_chainHead]; simp
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | h
        · simp [qSide, bitSide]
        · rw [qSide, bitSide, qSide_of_mem_bitAo1Out h]; simp
  | slot lk s =>
      cases s
      · simp only [qL, List.mem_singleton] at h; subst h; simp [qSide]
      · simp only [qL] at h; split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [qSide, qSide_slotNext]; simp
          · simp [qSide, bitSide]
        · cases h
  | top t =>
      cases t <;> simp only [qL, List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with rfl | rfl <;> simp [qSide, topSide]
      · subst h; simp [qSide, topSide]
      · subst h; simp [qSide, topSide]
      · subst h; simp [qSide, topSide]

theorem qH_side_ne (Φ : QBF) {u v : QCore Φ} (h : u ∈ qH Φ v) : qSide Φ u ≠ qSide Φ v := by
  cases v with
  | wire w s =>
      cases s
      · rw [qSide_of_mem_wireIn h, qSide]; simp
      · simp only [qH, List.mem_singleton] at h; subst h; simp [qSide]
  | bit b x =>
      cases x <;> simp only [qH, List.mem_cons, List.not_mem_nil, or_false] at h
      · rw [qSide_of_mem_bitIn h, qSide, bitSide]; simp
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rcases h with rfl | h
        · simp [qSide, bitSide]
        · rw [qSide_of_mem_bitBswIn h, qSide, bitSide]; simp
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; rw [qSide_chainTail, qSide, bitSide]; simp
      · subst h; rw [qSide_chainTail, qSide, bitSide]; simp
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · subst h; simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
      · rcases h with rfl | rfl <;> simp [qSide, bitSide]
  | slot lk s =>
      cases s
      · simp only [qH] at h; split_ifs at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [qSide_slotPrev, qSide]; simp
          · simp [qSide, bitSide]
        · cases h
      · simp only [qH, List.mem_singleton] at h; subst h; simp [qSide]
  | top t =>
      cases t <;> simp only [qH, List.mem_singleton] at h <;> subst h <;> simp [qSide, topSide]

private theorem chainHead_ne_wire (Φ : QBF) (b : BitId Φ) (pol : Bool) (w : WireId Φ) (s : Bool) :
    chainHead Φ b pol ≠ .wire w s := by
  cases b with
  | var v => simp only [chainHead]; cases (slotList Φ v pol).head? <;> simp
  | _ => simp [chainHead]

private theorem chainTail_ne_wire (Φ : QBF) (b : BitId Φ) (pol : Bool) (w : WireId Φ) (s : Bool) :
    chainTail Φ b pol ≠ .wire w s := by
  cases b with
  | var v => simp only [chainTail]; cases (slotList Φ v pol).getLast? <;> simp
  | _ => simp [chainTail]

private theorem chainHead_ne_top (Φ : QBF) (b : BitId Φ) (pol : Bool) (t : TopV) :
    chainHead Φ b pol ≠ .top t := by
  cases b with
  | var v => simp only [chainHead]; cases (slotList Φ v pol).head? <;> simp
  | _ => simp [chainHead]

private theorem chainTail_ne_top (Φ : QBF) (b : BitId Φ) (pol : Bool) (t : TopV) :
    chainTail Φ b pol ≠ .top t := by
  cases b with
  | var v => simp only [chainTail]; cases (slotList Φ v pol).getLast? <;> simp
  | _ => simp [chainTail]

private theorem slotPrev_ne_wire (Φ : QBF) (lk : LockId Φ) (w : WireId Φ) (s : Bool) :
    slotPrev Φ lk ≠ .wire w s := by
  simp only [slotPrev]; cases prevIn lk _ <;> simp

private theorem slotNext_ne_wire (Φ : QBF) (lk : LockId Φ) (w : WireId Φ) (s : Bool) :
    slotNext Φ lk ≠ .wire w s := by
  simp only [slotNext]; cases nextIn lk _ <;> simp

private theorem slotPrev_ne_top (Φ : QBF) (lk : LockId Φ) (t : TopV) :
    slotPrev Φ lk ≠ .top t := by
  simp only [slotPrev]; cases prevIn lk _ <;> simp

private theorem slotNext_ne_top (Φ : QBF) (lk : LockId Φ) (t : TopV) :
    slotNext Φ lk ≠ .top t := by
  simp only [slotNext]; cases nextIn lk _ <;> simp

private theorem chainHead_ne_bit_of_ne {Φ : QBF} {b₁ b₂ : BitId Φ} {pol : Bool} {x : BitV}
    (hx : x ≠ (if pol then .b1 else .b0)) : chainHead Φ b₁ pol ≠ .bit b₂ x := by
  intro h; have := (chainHead_eq_bit_iff Φ b₁ pol b₂ x).mp h; exact hx this.2.1

private theorem chainTail_ne_bit_of_ne {Φ : QBF} {b₁ b₂ : BitId Φ} {pol : Bool} {x : BitV}
    (hx : x ≠ (if pol then .a1 else .a0)) : chainTail Φ b₂ pol ≠ .bit b₁ x := by
  cases b₂ with
  | var v =>
      simp only [chainTail]
      cases (slotList Φ v pol).getLast? with
      | some _ => simp
      | none => simp [hx.symm]
  | _ => simp [chainTail, hx.symm]

private theorem not_mem_bitIn_bit (Φ : QBF) (b₁ b₂ : BitId Φ) (x : BitV) :
    .bit b₁ x ∉ bitIn Φ b₂ := by
  cases b₂ <;> simp [bitIn]; split_ifs <;> simp

private theorem not_mem_bitAo1Out_bit (Φ : QBF) (b₁ b₂ : BitId Φ) (x : BitV) :
    .bit b₂ x ∉ bitAo1Out Φ b₁ := by
  cases b₁ <;> simp [bitAo1Out]

private theorem mem_bitRetOut_bit_iff (Φ : QBF) (b₁ b₂ : BitId Φ) (x : BitV) :
    .bit b₂ x ∈ bitRetOut Φ b₁ ↔ b₁ = .bar ∧ b₂ = .bar ∧ x = .bsw := by
  cases b₁ <;> simp [bitRetOut, eq_comm]

private theorem mem_bitBswIn_bit_iff (Φ : QBF) (b₁ b₂ : BitId Φ) (x : BitV) :
    .bit b₁ x ∈ bitBswIn Φ b₂ ↔ b₁ = .bar ∧ b₂ = .bar ∧ x = .retA := by
  cases b₂ <;> simp [bitBswIn, eq_comm]

private theorem not_mem_wireOut_slot (Φ : QBF) (w : WireId Φ) (lk : LockId Φ) (s : Bool) :
    .slot lk s ∉ wireOut Φ w := by
  cases w <;> simp [wireOut] <;> (try split_ifs) <;> simp

private theorem not_mem_wireIn_slot (Φ : QBF) (w : WireId Φ) (lk : LockId Φ) (s : Bool) :
    .slot lk s ∉ wireIn Φ w := by
  cases w <;> simp [wireIn] <;> (try split_ifs) <;> simp

private theorem not_mem_wireIn_top (Φ : QBF) (w : WireId Φ) (t : TopV) :
    .top t ∉ wireIn Φ w := by
  cases w <;> simp [wireIn] <;> (try split_ifs) <;> simp

private theorem not_mem_bitIn_slot (Φ : QBF) (b : BitId Φ) (lk : LockId Φ) (s : Bool) :
    .slot lk s ∉ bitIn Φ b := by
  cases b <;> simp [bitIn]; split_ifs <;> simp

private theorem not_mem_bitIn_top (Φ : QBF) (b : BitId Φ) (t : TopV) :
    .top t ∉ bitIn Φ b := by
  cases b <;> simp [bitIn]; split_ifs <;> simp

private theorem not_mem_bitBswIn_top (Φ : QBF) (b : BitId Φ) (t : TopV) :
    .top t ∉ bitBswIn Φ b := by
  cases b <;> simp [bitBswIn]

private theorem not_mem_bitBswIn_wire (Φ : QBF) (b : BitId Φ) (w : WireId Φ) (s : Bool) :
    .wire w s ∉ bitBswIn Φ b := by
  cases b <;> simp [bitBswIn]

private theorem not_mem_bitRetOut_top (Φ : QBF) (b : BitId Φ) (t : TopV) :
    .top t ∉ bitRetOut Φ b := by
  cases b <;> simp [bitRetOut]

private theorem not_mem_bitAo1Out_slot (Φ : QBF) (b : BitId Φ) (lk : LockId Φ) (s : Bool) :
    .slot lk s ∉ bitAo1Out Φ b := by
  cases b <;> simp [bitAo1Out]

private theorem not_mem_bitAo1Out_top (Φ : QBF) (b : BitId Φ) (t : TopV) :
    .top t ∉ bitAo1Out Φ b := by
  cases b <;> simp [bitAo1Out]

private theorem slotPrev_ne_bit_of_ne {Φ : QBF} {lk : LockId Φ} {b : BitId Φ} {x : BitV}
    (hx0 : x ≠ .a0) (hx1 : x ≠ .a1) : slotPrev Φ lk ≠ .bit b x := by
  simp only [slotPrev]
  cases prevIn lk _ with
  | some _ => simp
  | none => cases lockPol Φ lk <;> simp [hx0.symm, hx1.symm]

private theorem slotNext_ne_bit_of_ne {Φ : QBF} {lk : LockId Φ} {b : BitId Φ} {x : BitV}
    (hx0 : x ≠ .b0) (hx1 : x ≠ .b1) : slotNext Φ lk ≠ .bit b x := by
  simp only [slotNext]
  cases nextIn lk _ with
  | some _ => simp
  | none => cases lockPol Φ lk <;> simp [hx0.symm, hx1.symm]

private theorem not_mem_wireIn_bit_of_ne {Φ : QBF} {w : WireId Φ} {b : BitId Φ} {x : BitV}
    (h1 : x ≠ .retA) (h2 : x ≠ .ao1) : .bit b x ∉ wireIn Φ w := by
  cases w <;> simp [wireIn] <;> (try split_ifs) <;> simp [h1, h2]

private theorem bit_eq_chainHead_ne {Φ : QBF} {b₁ b₂ : BitId Φ} {pol : Bool} {x : BitV}
    (hx : x ≠ (if pol then .b1 else .b0)) : .bit b₂ x ≠ chainHead Φ b₁ pol :=
  (chainHead_ne_bit_of_ne hx).symm

private theorem bit_eq_chainTail_ne {Φ : QBF} {b₁ b₂ : BitId Φ} {pol : Bool} {x : BitV}
    (hx : x ≠ (if pol then .a1 else .a0)) : .bit b₁ x ≠ chainTail Φ b₂ pol :=
  (chainTail_ne_bit_of_ne hx).symm

private theorem bit_eq_slotPrev_ne {Φ : QBF} {lk : LockId Φ} {b : BitId Φ} {x : BitV}
    (hx0 : x ≠ .a0) (hx1 : x ≠ .a1) : .bit b x ≠ slotPrev Φ lk :=
  (slotPrev_ne_bit_of_ne hx0 hx1).symm

private theorem bit_eq_slotNext_ne {Φ : QBF} {lk : LockId Φ} {b : BitId Φ} {x : BitV}
    (hx0 : x ≠ .b0) (hx1 : x ≠ .b1) : .bit b x ≠ slotNext Φ lk :=
  (slotNext_ne_bit_of_ne hx0 hx1).symm

theorem qH_iff_qL (Φ : QBF) (u v : QCore Φ) : v ∈ qL Φ u ↔ u ∈ qH Φ v := by
  by_cases hside : qSide Φ u = qSide Φ v
  · exact ⟨fun h => absurd hside (qL_side_ne Φ h), fun h => absurd hside (qH_side_ne Φ h)⟩
  cases u with
  | wire w₁ s₁ =>
      cases s₁
      · cases v with
        | wire w₂ s₂ => cases s₂ <;> first | exact absurd rfl hside | simp [qL, qH, eq_comm]
        | bit b x => cases x <;> first | exact absurd rfl hside | simp [qL, qH]
        | slot lk s => cases s <;> first | exact absurd rfl hside | simp [qL, qH]
        | top t => cases t <;> first | exact absurd rfl hside | simp [qL, qH]
      · cases v with
        | wire w₂ s₂ =>
            cases s₂
            · exact mem_wireOut_wire_iff Φ w₁ w₂
            · exact absurd rfl hside
        | bit b x =>
            simp only [qL]; rw [mem_wireOut_bit_iff]
            cases x <;> first
              | exact absurd rfl hside
              | simp [qH, not_mem_bitBswIn_wire, (chainTail_ne_wire Φ b false w₁ true).symm,
                  (chainTail_ne_wire Φ b true w₁ true).symm]
        | slot lk s =>
            cases s
            · simp only [qL, qH, not_mem_wireOut_slot, false_iff]
              split_ifs <;> simp [(slotPrev_ne_wire Φ lk w₁ true).symm]
            · exact absurd rfl hside
        | top t =>
            cases t with
            | goB =>
                simp only [qL, qH, List.mem_singleton]
                cases w₁ with
                | pas k =>
                    simp only [wireOut]; split_ifs with h1 h2
                    · simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false,
                        QCore.wire.injEq, WireId.pas.injEq, and_true, false_iff, Fin.ext_iff]
                      simp only [Fin.val_zero]; omega
                    · simp only [List.mem_singleton, reduceCtorEq, QCore.wire.injEq,
                        WireId.pas.injEq, and_true, false_iff, Fin.ext_iff]
                      simp only [Fin.val_zero]; omega
                    · simp only [List.mem_singleton, true_iff, QCore.wire.injEq,
                        WireId.pas.injEq, and_true]
                      exact Fin.ext (by simp only [Fin.val_zero]; omega)
                | _ =>
                    simp only [wireOut, QCore.wire.injEq, reduceCtorEq, false_and, iff_false]
                    try split_ifs <;> simp
            | midB | finB =>
                simp only [qL, qH, List.mem_singleton, reduceCtorEq, iff_false]
                cases w₁ <;> simp [wireOut] <;> (try split_ifs) <;> simp
            | _ => exact absurd rfl hside
  | bit b₁ x₁ =>
      cases v with
      | wire w₂ s₂ =>
          cases s₂
          · cases x₁ with
            | retA => exact mem_bitRetOut_wire_iff Φ b₁ w₂
            | ao1 =>
                simp only [qL, qH, List.mem_cons, reduceCtorEq, false_or]
                exact mem_bitAo1Out_wire_iff Φ b₁ w₂
            | a0 =>
                simp [qL, qH, (chainHead_ne_wire Φ b₁ false w₂ false).symm,
                  not_mem_wireIn_bit_of_ne]
            | a1 =>
                simp [qL, qH, (chainHead_ne_wire Φ b₁ true w₂ false).symm,
                  not_mem_wireIn_bit_of_ne]
            | goA | e0 | e1 | am | ao0 =>
                simp [qL, qH, not_mem_wireIn_bit_of_ne]
            | _ => exact absurd rfl hside
          · cases x₁ <;> first | exact absurd rfl hside | simp [qL, qH]
      | bit b₂ x₂ =>
          cases x₁ <;> cases x₂ <;> first
            | exact absurd rfl hside
            | (simp [qL, qH, eq_comm, not_mem_bitIn_bit, not_mem_bitAo1Out_bit,
                mem_bitRetOut_bit_iff, mem_bitBswIn_bit_iff,
                chainHead_ne_bit_of_ne, chainTail_ne_bit_of_ne]; done)
            | (simp only [qL, qH, List.mem_singleton, eq_comm (a := QCore.bit b₂ _), chainHead_eq_bit_iff];
               constructor
               · rintro ⟨rfl, _, ht⟩; exact ht.symm
               · intro ht
                 have hb : b₁ = b₂ := by
                   cases b₂ with
                   | var v =>
                       simp only [chainTail] at ht
                       split at ht <;> simp at ht
                       exact ht
                   | _ => simp [chainTail] at ht; exact ht
                 exact ⟨hb, rfl, ht.symm⟩)
      | slot lk s =>
          cases s
          · cases x₁ with
            | retA =>
                simp only [qL, qH, mem_bitRetOut_slot_iff]
                split_ifs with ha
                · simp [ha, bit_eq_slotPrev_ne]
                · simp [ha]
            | a0 =>
                simp only [qL, qH, List.mem_singleton]
                cases b₁ with
                | var v =>
                    rw [eq_comm (a := QCore.slot lk false), chainHead_eq_slot_iff]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    split_ifs with ha
                    · simp [ha, eq_comm]
                    · simp [ha]
                | _ =>
                    simp only [chainHead, reduceCtorEq, false_iff]
                    split_ifs with ha
                    · simp only [List.mem_cons, List.not_mem_nil, not_or, or_false]
                      refine ⟨?_, by simp⟩
                      simp only [slotPrev]; cases prevIn lk _ <;> simp
                    · simp
            | a1 =>
                simp only [qL, qH, List.mem_singleton]
                cases b₁ with
                | var v =>
                    rw [eq_comm (a := QCore.slot lk false), chainHead_eq_slot_iff]
                    simp only [↓reduceIte]
                    split_ifs with ha
                    · simp [ha, eq_comm]
                    · simp [ha]
                | _ =>
                    simp only [chainHead, reduceCtorEq, false_iff]
                    split_ifs with ha
                    · simp only [List.mem_cons, List.not_mem_nil, not_or, or_false]
                      refine ⟨?_, by simp⟩
                      simp only [slotPrev]; cases prevIn lk _ <;> simp
                    · simp
            | goA | e0 | e1 | am | ao0 | ao1 =>
                simp only [qL, qH]
                split_ifs <;> simp [bit_eq_slotPrev_ne, not_mem_bitAo1Out_slot]
            | _ => exact absurd rfl hside
          · cases x₁ <;> first | exact absurd rfl hside | simp [qL, qH]
      | top t =>
          cases t <;> cases x₁ <;> first
            | exact absurd rfl hside
            | simp [qL, qH, not_mem_bitRetOut_top, not_mem_bitAo1Out_top,
                (chainHead_ne_top Φ b₁ false _).symm, (chainHead_ne_top Φ b₁ true _).symm]
  | slot lk₁ s₁ =>
      cases s₁
      · cases v with
        | slot lk₂ s₂ => cases s₂ <;> first | exact absurd rfl hside | simp [qL, qH, eq_comm]
        | wire w₂ s₂ => cases s₂ <;> first | exact absurd rfl hside | simp [qL, qH]
        | bit b₂ x₂ => cases x₂ <;> first | exact absurd rfl hside | simp [qL, qH]
        | top t => cases t <;> first | exact absurd rfl hside | simp [qL, qH]
      · cases v with
        | wire w₂ s₂ =>
            cases s₂
            · simp only [qL, qH, not_mem_wireIn_slot, iff_false]
              split_ifs <;> simp [(slotNext_ne_wire Φ lk₁ w₂ false).symm]
            · exact absurd rfl hside
        | bit b₂ x₂ =>
            cases x₂ with
            | bsw =>
                simp only [qL, qH, List.mem_cons, reduceCtorEq, false_or, mem_bitBswIn_slot_iff]
                split_ifs with ha
                · simp [ha, (slotNext_ne_bit_of_ne (x := .bsw) (by decide) (by decide)).symm]
                · simp [ha]
            | b0 =>
                simp only [qL, qH, List.mem_singleton]
                cases b₂ with
                | var v =>
                    rw [eq_comm (a := QCore.slot lk₁ true), chainTail_eq_slot_iff]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    split_ifs with ha
                    · simp [ha, eq_comm]
                    · simp [ha]
                | _ =>
                    simp only [chainTail, reduceCtorEq, iff_false]
                    split_ifs with ha
                    · simp only [List.mem_cons, List.not_mem_nil, not_or, or_false]
                      refine ⟨?_, by simp⟩
                      simp only [slotNext]; cases nextIn lk₁ _ <;> simp
                    · simp
            | b1 =>
                simp only [qL, qH, List.mem_singleton]
                cases b₂ with
                | var v =>
                    rw [eq_comm (a := QCore.slot lk₁ true), chainTail_eq_slot_iff]
                    simp only [↓reduceIte]
                    split_ifs with ha
                    · simp [ha, eq_comm]
                    · simp [ha]
                | _ =>
                    simp only [chainTail, reduceCtorEq, iff_false]
                    split_ifs with ha
                    · simp only [List.mem_cons, List.not_mem_nil, not_or, or_false]
                      refine ⟨?_, by simp⟩
                      simp only [slotNext]; cases nextIn lk₁ _ <;> simp
                    · simp
            | goB | retB | bm0 | bm1 | bo0 | bo1 =>
                simp only [qL, qH, not_mem_bitIn_slot]
                split_ifs <;> simp [bit_eq_slotNext_ne]
            | _ => exact absurd rfl hside
        | slot lk₂ s₂ =>
            cases s₂
            · simp only [qL, qH]
              split_ifs with ha₁ ha₂ ha₂
              · simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false,
                  eq_comm (a := QCore.slot lk₂ false), eq_comm (a := QCore.slot lk₁ true)]
                exact slotNext_eq_slot_iff Φ
              · simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, iff_false]
                intro h; unfold slotNext at h
                cases hn : nextIn lk₁ (slotList Φ (lockVar Φ lk₁) (lockPol Φ lk₁)) with
                | none => simp [hn] at h
                | some lk' =>
                    simp only [hn, QCore.slot.injEq, and_true] at h; subst lk'
                    exact ha₂ ((mem_slotList_iff Φ _ _ lk₂).mp (nextIn_mem_right hn)).1
              · simp only [List.not_mem_nil, List.mem_cons, reduceCtorEq, or_false, false_iff]
                intro h; unfold slotPrev at h
                cases hp : prevIn lk₂ (slotList Φ (lockVar Φ lk₂) (lockPol Φ lk₂)) with
                | none => simp [hp] at h
                | some lk' =>
                    simp only [hp, QCore.slot.injEq, and_true] at h; subst lk'
                    exact ha₁ ((mem_slotList_iff Φ _ _ lk₁).mp (prevIn_mem_left hp)).1
              · simp
            · exact absurd rfl hside
        | top t =>
            cases t <;> first
              | exact absurd rfl hside
              | (simp only [qL, qH]; split_ifs <;> simp [(slotNext_ne_top Φ lk₁ _).symm])
  | top t₁ =>
      cases t₁ <;> cases v with
      | top t₂ => cases t₂ <;> first | exact absurd rfl hside | simp [qL, qH]
      | wire w₂ s₂ =>
          cases s₂ <;> first | exact absurd rfl hside | simp [qL, qH, not_mem_wireIn_top]
      | bit b₂ x₂ =>
          cases x₂ <;> first
            | exact absurd rfl hside
            | simp [qL, qH, not_mem_bitIn_top, not_mem_bitBswIn_top,
                (chainTail_ne_top Φ b₂ false _).symm, (chainTail_ne_top Φ b₂ true _).symm]
      | slot lk s =>
          cases s <;> first
            | exact absurd rfl hside
            | (simp only [qL, qH]; (try split_ifs) <;> simp [(slotPrev_ne_top Φ lk _).symm])

theorem qH_nodup (Φ : QBF) (u : QCore Φ) : (qH Φ u).Nodup := by
  cases u with
  | wire w s =>
      cases s
      · cases w <;> simp [qH, wireIn] <;> (try split_ifs) <;> simp
      · simp [qH]
  | bit b x =>
      cases x <;> simp [qH]
      · cases b <;> (simp [bitIn]; try (split_ifs <;> simp))
      · cases b <;> (simp [bitBswIn]; try (split_ifs <;> simp))
  | slot lk s =>
      cases s
      · simp only [qH]; split_ifs
        · simp [slotPrev_ne_bit_of_ne]
        · simp
      · simp [qH]
  | top t => cases t <;> simp [qH]

theorem qL_nodup (Φ : QBF) (u : QCore Φ) : (qL Φ u).Nodup := by
  cases u with
  | wire w s =>
      cases s
      · simp [qL]
      · cases w <;> simp [qL, wireOut] <;> (try split_ifs) <;> simp
  | bit b x =>
      cases x <;> simp [qL]
      · cases b <;> simp [bitRetOut]; split_ifs <;> simp
      · cases b <;> simp [bitAo1Out]; split_ifs <;> simp
  | slot lk s =>
      cases s
      · simp [qL]
      · simp only [qL]; split_ifs
        · simp [slotNext_ne_bit_of_ne]
        · simp
  | top t => cases t <;> simp [qL]

theorem qH_len_le (Φ : QBF) (u : QCore Φ) : (qH Φ u).length ≤ 2 := by
  cases u with
  | wire w s =>
      cases s
      · cases w <;> simp [qH, wireIn] <;> (try split_ifs) <;> simp
      · simp [qH]
  | bit b x =>
      cases x <;> simp [qH]
      · cases b <;> (simp [bitIn]; try (split_ifs <;> simp))
      · cases b <;> (simp [bitBswIn]; try (split_ifs <;> simp))
  | slot lk s =>
      cases s
      · simp only [qH]; split_ifs <;> simp
      · simp [qH]
  | top t => cases t <;> simp [qH]

theorem qL_len_le (Φ : QBF) (u : QCore Φ) : (qL Φ u).length ≤ 2 := by
  cases u with
  | wire w s =>
      cases s
      · simp [qL]
      · cases w <;> simp [qL, wireOut] <;> (try split_ifs) <;> simp
  | bit b x =>
      cases x <;> simp [qL]
      · cases b <;> simp [bitRetOut]; split_ifs <;> simp
      · cases b <;> simp [bitAo1Out]; split_ifs <;> simp
  | slot lk s =>
      cases s
      · simp [qL]
      · simp only [qL]; split_ifs <;> simp
  | top t => cases t <;> simp [qL]

theorem qH_disj_qL (Φ : QBF) (u v : QCore Φ) (hH : v ∈ qH Φ u) (hL : v ∈ qL Φ u) : False := by
  cases u with
  | wire w s =>
      cases s
      · simp only [qL, List.mem_singleton] at hL; subst hL
        cases w with
        | sp q | mg q =>
            rcases q with ⟨c, l⟩
            simp only [qH, wireIn] at hH
            split_ifs at hH <;>
              simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, WireId.sp.injEq,
                WireId.mg.injEq, reduceCtorEq, false_or, or_false, and_true, litId_eq_iff] at hH;
              omega
        | _ =>
            simp only [qH, wireIn] at hH; (try split_ifs at hH) <;> simp [Fin.ext_iff] at hH <;> omega
      · simp only [qH, List.mem_singleton] at hH; subst hH
        cases w with
        | sp q | mg q =>
            rcases q with ⟨c, l⟩
            simp only [qL, wireOut] at hL
            split_ifs at hL <;>
              simp only [List.mem_cons, List.not_mem_nil, QCore.wire.injEq, WireId.sp.injEq,
                WireId.mg.injEq, reduceCtorEq, false_or, or_false, and_true, litId_eq_iff] at hL;
              omega
        | _ =>
            simp only [qL, wireOut] at hL; (try split_ifs at hL) <;> simp [Fin.ext_iff] at hL
  | bit b x =>
      cases x <;> simp only [qH, qL, List.mem_cons, List.not_mem_nil, or_false] at hH hL
      · subst hL; exact not_mem_bitIn_bit Φ b b .goA hH
      · subst hH; cases hL
      · subst hH; cases hL
      · subst hH; have := (mem_bitRetOut_bit_iff Φ b b .retB).mp hL; exact absurd this.2.2 (by decide)
      · rcases hH with rfl | hH <;> rcases hL with hL | hL
        · cases hL
        · cases hL
        · subst hL; have := (mem_bitBswIn_bit_iff Φ b b .a0).mp hH; exact absurd this.2.2 (by decide)
        · subst hL; have := (mem_bitBswIn_bit_iff Φ b b .a1).mp hH; exact absurd this.2.2 (by decide)
      · subst hH; exact chainHead_ne_bit_of_ne (by decide) hL.symm
      · subst hH; exact chainHead_ne_bit_of_ne (by decide) hL.symm
      · subst hL; exact chainTail_ne_bit_of_ne (by decide) hH.symm
      · subst hL; exact chainTail_ne_bit_of_ne (by decide) hH.symm
      · subst hH; cases hL
      · subst hH; cases hL
      · rcases hH with rfl | rfl <;> rcases hL with hL | hL <;> cases hL
      · rcases hH with rfl | rfl <;> rcases hL with hL | hL <;> cases hL
      · rcases hH with rfl | rfl <;> rcases hL with hL | hL <;> cases hL
      · subst hH; cases hL
      · subst hH; cases hL
      · rcases hH with rfl | rfl <;> rcases hL with hL | hL <;> cases hL
      · rcases hH with rfl | rfl <;> rcases hL with hL | hL
        · cases hL
        · exact not_mem_bitAo1Out_bit Φ b b .bm1 hL
        · cases hL
        · exact not_mem_bitAo1Out_bit Φ b b .bo1 hL
  | slot lk s =>
      cases s
      · simp only [qL, List.mem_singleton] at hL; subst hL
        simp only [qH] at hH; split_ifs at hH
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
          rcases hH with hp | hb
          · simp only [slotPrev] at hp
            cases hprev : prevIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
            | none => simp [hprev] at hp
            | some lk' =>
                simp only [hprev, QCore.slot.injEq, and_true] at hp; subst lk'
                have hnext := (nextIn_eq_some_iff_prevIn_eq_some (slotList_nodup Φ _ _)).mpr hprev
                exact nextIn_ne (slotList_nodup Φ _ _) hnext rfl
          · cases hb
        · cases hH
      · simp only [qH, List.mem_singleton] at hH; subst hH
        simp only [qL] at hL; split_ifs at hL
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with hn | hb
          · simp only [slotNext] at hn
            cases hnext : nextIn lk (slotList Φ (lockVar Φ lk) (lockPol Φ lk)) with
            | none => simp [hnext] at hn
            | some lk' =>
                simp only [hnext, QCore.slot.injEq, and_true] at hn; subst lk'
                exact nextIn_ne (slotList_nodup Φ _ _) hnext rfl
          · cases hb
        · cases hL
  | top t =>
      cases t <;> simp only [qH, qL, List.mem_cons, List.not_mem_nil, or_false] at hH hL
      · rcases hL with rfl | rfl <;> cases hH
      · subst hH; cases hL
      · subst hH; cases hL
      · subst hH; cases hL

/-- The QBF bipartite core `qBipCore Φ : BipCore (QCore Φ)`. -/
def qBipCore (Φ : QBF) : BipCore (QCore Φ) where
  side := qSide Φ
  H := qH Φ
  L := qL Φ
  mem_L_iff_H := qH_iff_qL Φ
  L_side_ne _ _ h := qL_side_ne Φ h
  H_nodup := qH_nodup Φ
  L_nodup := qL_nodup Φ
  H_disj_L := qH_disj_qL Φ
  H_len_le := qH_len_le Φ
  L_len_le := qL_len_le Φ

-- Section 5: Start and Target Core Matchings + Unconditional Target Stability

/-- `S0` (state `false`) matching on bit `b`'s internal vertices. -/
def bitS0 (Φ : QBF) (b : BitId Φ) : BitV → QCore Φ
  | .goB  => .bit b .goA
  | .goA  => .bit b .goB
  | .retB => .bit b .retA
  | .retA => .bit b .retB
  | .bsw  => .bit b .a0
  | .a0   => .bit b .bsw
  | .b0   => .bit b .e0
  | .e0   => .bit b .b0
  | .a1   => chainHead Φ b true
  | .b1   => chainTail Φ b true
  | .e1   => .bit b .bm0
  | .bm0  => .bit b .e1
  | .ao0  => .bit b .bm1
  | .bm1  => .bit b .ao0
  | .am   => .bit b .bo0
  | .bo0  => .bit b .am
  | .bo1  => .bit b .ao1
  | .ao1  => .bit b .bo1

/-- `S0` matching on slot `lk` (internal on `0`-chains and inactive locks; shifted on `1`-chains). -/
def slotS0 (Φ : QBF) (lk : LockId Φ) (s : Bool) : QCore Φ :=
  if lockActive Φ lk && lockPol Φ lk then
    if s then slotNext Φ lk else slotPrev Φ lk
  else
    .slot lk (!s)

/-- Start core matching: all bits in `S0`, all wires paired except `ent 0` single, `top` idle. -/
def startCore (Φ : QBF) : QCore Φ → QCore Φ
  | .wire w s  => if w = .ent 0 then .wire w s else .wire w (!s)
  | .bit b x   => bitS0 Φ b x
  | .slot lk s => slotS0 Φ lk s
  | .top .goB  => .top .goA
  | .top .goA  => .top .goB
  | .top .midA => .top .finB
  | .top .finB => .top .midA
  | .top .midB => .top .finA
  | .top .finA => .top .midB

/-- Target core matching: all bits in `S0`, all wires paired, `top` terminal (`finA`, `finB` single). -/
def targetCore (Φ : QBF) : QCore Φ → QCore Φ
  | .wire w s  => .wire w (!s)
  | .bit b x   => bitS0 Φ b x
  | .slot lk s => slotS0 Φ lk s
  | .top .goB  => .top .midA
  | .top .midA => .top .goB
  | .top .goA  => .top .midB
  | .top .midB => .top .goA
  | .top .finA => .top .finA
  | .top .finB => .top .finB

private theorem bitS0_slotS0_involutive (Φ : QBF) (f : QCore Φ → QCore Φ)
    (hbit : ∀ b x, f (.bit b x) = bitS0 Φ b x)
    (hslot : ∀ lk s, f (.slot lk s) = slotS0 Φ lk s) :
    (∀ b x, f (f (.bit b x)) = .bit b x) ∧
    (∀ lk s, f (f (.slot lk s)) = .slot lk s) := by
  constructor
  · intro b x
    rw [hbit]
    cases x with
    | a1 =>
        simp only [bitS0]
        cases b with
        | var v =>
            simp only [chainHead]
            cases hh : (slotList Φ v true).head? with
            | none =>
                have hnil : slotList Φ v true = [] := List.head?_eq_none_iff.mp hh
                rw [hbit]; simp [bitS0, chainTail, hnil]
            | some lk =>
                have ⟨hmem, hprev⟩ :=
                  (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ v true)).mp hh
                have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v true lk).mp hmem
                rw [hslot]; simp [slotS0, ha, hp, slotPrev, hv, hprev]
        | lkE _ | lkC _ | bar => simp only [chainHead]; rw [hbit]; simp [bitS0, chainTail]
    | b1 =>
        simp only [bitS0]
        cases b with
        | var v =>
            simp only [chainTail]
            cases hl : (slotList Φ v true).getLast? with
            | none =>
                have hnil : slotList Φ v true = [] := List.getLast?_eq_none_iff.mp hl
                rw [hbit]; simp [bitS0, chainHead, hnil]
            | some lk =>
                have ⟨hmem, hnext⟩ :=
                  (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ v true)).mp hl
                have ⟨ha, hv, hp⟩ := (mem_slotList_iff Φ v true lk).mp hmem
                rw [hslot]; simp [slotS0, ha, hp, slotNext, hv, hnext]
        | lkE _ | lkC _ | bar => simp only [chainTail]; rw [hbit]; simp [bitS0, chainHead]
    | _ => simp only [bitS0]; rw [hbit]; rfl
  · intro lk s
    rw [hslot]; unfold slotS0
    by_cases hap : (lockActive Φ lk && lockPol Φ lk) = true
    · simp only [hap, ↓reduceIte]
      have ha : lockActive Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.1
      have hp : lockPol Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.2
      have hmem : lk ∈ slotList Φ (lockVar Φ lk) true :=
        (mem_slotList_iff Φ (lockVar Φ lk) true lk).mpr ⟨ha, rfl, hp⟩
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, slotPrev, hp]
        cases hpr : prevIn lk (slotList Φ (lockVar Φ lk) true) with
        | none =>
            have hh := (head?_eq_some_iff_mem_prevIn_none (slotList_nodup Φ (lockVar Φ lk) true)).mpr
              ⟨hmem, hpr⟩
            rw [hbit]; simp [bitS0, chainHead, hh]
        | some lk' =>
            have hmem' := prevIn_mem_left hpr
            have ⟨ha', hv', hp'⟩ := (mem_slotList_iff Φ (lockVar Φ lk) true lk').mp hmem'
            have hn' := (nextIn_eq_some_iff_prevIn_eq_some (slotList_nodup Φ (lockVar Φ lk) true)).mpr hpr
            rw [hslot]; simp [slotS0, ha', hp', slotNext, hv', hn']
      · simp only [↓reduceIte, slotNext, hp]
        cases hn : nextIn lk (slotList Φ (lockVar Φ lk) true) with
        | none =>
            have hl := (getLast?_eq_some_iff_mem_nextIn_none (slotList_nodup Φ (lockVar Φ lk) true)).mpr
              ⟨hmem, hn⟩
            rw [hbit]; simp [bitS0, chainTail, hl]
        | some lk' =>
            have hmem' := nextIn_mem_right hn
            have ⟨ha', hv', hp'⟩ := (mem_slotList_iff Φ (lockVar Φ lk) true lk').mp hmem'
            have hpr' := (nextIn_eq_some_iff_prevIn_eq_some (slotList_nodup Φ (lockVar Φ lk) true)).mp hn
            rw [hslot]; simp [slotS0, ha', hp', slotPrev, hv', hpr']
    · simp only [hap, Bool.false_eq_true, ↓reduceIte]
      rw [hslot]; simp [slotS0, hap]

private theorem bitS0_slotS0_adj (Φ : QBF) :
    (∀ b x, bitS0 Φ b x ∈ qH Φ (.bit b x) ∨ bitS0 Φ b x ∈ qL Φ (.bit b x)) ∧
    (∀ lk s, slotS0 Φ lk s ∈ qH Φ (.slot lk s) ∨ slotS0 Φ lk s ∈ qL Φ (.slot lk s)) := by
  constructor
  · intro b x; cases x <;> simp [bitS0, qH, qL]
  · intro lk s
    unfold slotS0
    by_cases hap : (lockActive Φ lk && lockPol Φ lk) = true
    · have ha : lockActive Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.1
      have hp : lockPol Φ lk = true := (Bool.and_eq_true _ _).mp hap |>.2
      cases s <;> simp [ha, hp, qH, qL]
    · cases s <;> simp [hap, qH, qL]

theorem startCore_involutive (Φ : QBF) : Function.Involutive (startCore Φ) := by
  have ⟨hbit, hslot⟩ := bitS0_slotS0_involutive Φ (startCore Φ) (fun _ _ => rfl) (fun _ _ => rfl)
  intro u; cases u with
  | wire w s =>
      simp only [startCore]
      by_cases hw : w = .ent 0
      · simp [hw]
      · simp [hw]
  | bit b x => exact hbit b x
  | slot lk s => exact hslot lk s
  | top t => cases t <;> rfl

theorem targetCore_involutive (Φ : QBF) : Function.Involutive (targetCore Φ) := by
  have ⟨hbit, hslot⟩ := bitS0_slotS0_involutive Φ (targetCore Φ) (fun _ _ => rfl) (fun _ _ => rfl)
  intro u; cases u with
  | wire w s => simp [targetCore]
  | bit b x => exact hbit b x
  | slot lk s => exact hslot lk s
  | top t => cases t <;> rfl

theorem startCore_acceptable (Φ : QBF) : CoreAcceptable (qBipCore Φ) (startCore Φ) := by
  have ⟨hbit, hslot⟩ := bitS0_slotS0_adj Φ
  intro u; cases u with
  | wire w s =>
      by_cases hw : w = .ent 0
      · left; simp [startCore, hw]
      · right; cases s <;> simp [startCore, hw, qBipCore, qH, qL]
  | bit b x => right; exact hbit b x
  | slot lk s => right; exact hslot lk s
  | top t => right; cases t <;> simp [startCore, qBipCore, qH, qL]

theorem targetCore_acceptable (Φ : QBF) : CoreAcceptable (qBipCore Φ) (targetCore Φ) := by
  have ⟨hbit, hslot⟩ := bitS0_slotS0_adj Φ
  intro u; cases u with
  | wire w s => right; cases s <;> simp [targetCore, qBipCore, qH, qL]
  | bit b x => right; exact hbit b x
  | slot lk s => right; exact hslot lk s
  | top t => cases t <;> simp [targetCore, qBipCore, qH, qL]

/-- `targetCore Φ` has no firing core edge for ANY `Φ : QBF` (hence is unconditionally `k`-stable). -/
theorem targetCore_stable (Φ : QBF) (u v : QCore Φ) :
    ¬ CoreCanFire (qBipCore Φ) (targetCore Φ) u v := by
  rintro ⟨hvL, huS, _⟩
  cases u with
  | wire w s => cases s <;> simp [targetCore] at huS
  | bit b x =>
      have hne : qSide Φ (.bit b x) ≠ qSide Φ (bitS0 Φ b x) := by
        rcases (bitS0_slotS0_adj Φ).1 b x with hH | hL
        · exact (qH_side_ne Φ hH).symm
        · exact qL_side_ne Φ hL
      exact hne (congrArg (qSide Φ) huS.symm)
  | slot lk s =>
      have hne : qSide Φ (.slot lk s) ≠ qSide Φ (slotS0 Φ lk s) := by
        rcases (bitS0_slotS0_adj Φ).2 lk s with hH | hL
        · exact (qH_side_ne Φ hH).symm
        · exact qL_side_ne Φ hL
      exact hne (congrArg (qSide Φ) huS.symm)
  | top t =>
      cases t <;> simp [targetCore, qBipCore, qL] at huS hvL
