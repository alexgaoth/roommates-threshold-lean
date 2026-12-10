import Convergence.Defs
import Complexity.NPComplete
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Core Construction for Bipartite Degree-`2k` Independent-High-Set Target Reachability (`k ≥ 2`)

Defines the 6-vertex fanout-2 splitter spine reduction from 3-SAT (`Formula.Satisfiable`) to
`k`-blocking target reachability on a bipartite graph of maximum degree at most `2 * k` in which
no two vertices of degree `2 * k` are adjacent.
-/

namespace Roommates.Convergence.ReachTargetIndep2k

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-- Six vertex roles of each fanout-2 splitter gadget. -/
inductive SpRole where
  | v0 | v1 | v2 | v3 | v4 | v5
  deriving DecidableEq, Repr

instance : Fintype SpRole where
  elems := {.v0, .v1, .v2, .v3, .v4, .v5}
  complete r := by cases r <;> decide

private theorem card_spRole : Fintype.card SpRole = 6 := by decide

/-- Cyclic successor on `Fin 3`. -/
def next3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

/-- Cyclic predecessor on `Fin 3`. -/
def prev3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

theorem prev3_next3 (j : Fin 3) : prev3 (next3 j) = j := by fin_cases j <;> rfl
theorem next3_prev3 (j : Fin 3) : next3 (prev3 j) = j := by fin_cases j <;> rfl
theorem next3_ne (j : Fin 3) : next3 j ≠ j := by fin_cases j <;> decide
theorem prev3_ne (j : Fin 3) : prev3 j ≠ j := by fin_cases j <;> decide

/-- Element immediately preceding `x` in a list `l`, if any. -/
def prevInList {α : Type*} [DecidableEq α] (x : α) : List α → Option α
  | [] => none
  | [_] => none
  | a :: b :: rest => if b = x then some a else prevInList x (b :: rest)

/-- Element immediately following `x` in a list `l`, if any. -/
def nextInList {α : Type*} [DecidableEq α] (x : α) : List α → Option α
  | [] => none
  | [_] => none
  | a :: b :: rest => if a = x then some b else nextInList x (b :: rest)

/-- First occurrence of literal `(v, pol)` in `φ`. -/
def firstOcc (φ : Formula) (v : Fin φ.numVars) (pol : Bool) :
    Option (Fin φ.clauses.length × Fin 3) :=
  (litOccs φ v pol).head?

/-- Preceding occurrence of the same literal along `litOccs`. -/
def prevInChain (φ : Formula) (o : Fin φ.clauses.length × Fin 3) :
    Option (Fin φ.clauses.length × Fin 3) :=
  let lit := φ.clauses[o.1] o.2
  prevInList o (litOccs φ lit.1 lit.2)

/-- Following occurrence of the same literal along `litOccs`. -/
def nextInChain (φ : Formula) (o : Fin φ.clauses.length × Fin 3) :
    Option (Fin φ.clauses.length × Fin 3) :=
  let lit := φ.clauses[o.1] o.2
  nextInList o (litOccs φ lit.1 lit.2)

private theorem prevInList_mem_left {α : Type*} [DecidableEq α] {x a : α} :
    ∀ {l : List α}, prevInList x l = some a → a ∈ l
  | [], h => by simp [prevInList] at h
  | [_], h => by simp [prevInList] at h
  | y :: z :: rest, h => by
      simp only [prevInList] at h
      split_ifs at h with hz
      · cases h; simp
      · exact List.mem_cons_of_mem y (prevInList_mem_left h)

private theorem nextInList_mem_right {α : Type*} [DecidableEq α] {x b : α} :
    ∀ {l : List α}, nextInList x l = some b → b ∈ l
  | [], h => by simp [nextInList] at h
  | [_], h => by simp [nextInList] at h
  | y :: z :: rest, h => by
      simp only [nextInList] at h
      split_ifs at h with hy
      · cases h; simp
      · exact List.mem_cons_of_mem y (nextInList_mem_right h)

private theorem prevInList_eq_none_of_notMem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∉ l → prevInList x l = none
  | [], _ => rfl
  | [_], _ => rfl
  | y :: z :: rest, hx => by
      have hz : z ≠ x := fun h => hx (by simp [h])
      simp only [prevInList, if_neg hz]
      exact prevInList_eq_none_of_notMem (fun h => hx (List.mem_cons_of_mem y h))

private theorem nextInList_eq_none_of_notMem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∉ l → nextInList x l = none
  | [], _ => rfl
  | [_], _ => rfl
  | y :: z :: rest, hx => by
      have hy : y ≠ x := fun h => hx (by simp [h])
      simp only [nextInList, if_neg hy]
      exact nextInList_eq_none_of_notMem (fun h => hx (List.mem_cons_of_mem y h))

private theorem prevInList_iff_nextInList {α : Type*} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, l.Nodup → (prevInList b l = some a ↔ nextInList a l = some b)
  | [], _ => by simp [prevInList, nextInList]
  | [_], _ => by simp [prevInList, nextInList]
  | y :: z :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hynot, hnd'⟩
      simp only [prevInList, nextInList]
      by_cases hzb : z = b
      · subst hzb
        by_cases hya : y = a
        · subst hya; simp
        · simp only [ite_true, if_neg hya, Option.some.injEq]
          constructor
          · intro h; exact absurd h hya
          · intro h
            have hb : z ∉ rest := (List.nodup_cons.mp hnd').1
            have : z ∈ z :: rest := by simp
            cases rest with
            | nil => simp [nextInList] at h
            | cons w ws =>
                simp only [nextInList] at h
                split_ifs at h with hza
                · cases h; exact absurd (by simp) hb
                · exact absurd (nextInList_mem_right h) hb
      · by_cases hya : y = a
        · subst hya
          simp only [if_neg hzb, ite_true, Option.some.injEq]
          constructor
          · intro h; exact absurd (prevInList_mem_left h) hynot
          · intro h; exact absurd h hzb
        · simp only [if_neg hzb, if_neg hya]
          exact prevInList_iff_nextInList hnd'

private theorem head?_eq_some_iff_prevInList_none {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List α}, l.Nodup → (l.head? = some x ↔ x ∈ l ∧ prevInList x l = none)
  | [], _ => by simp [prevInList]
  | [y], _ => by simp [prevInList, eq_comm]
  | y :: z :: rest, hnd => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hynot, hnd'⟩
      simp only [List.head?_cons, Option.some.injEq, List.mem_cons, prevInList]
      constructor
      · rintro rfl
        have hzy : z ≠ y := fun h => hynot (by simp [h])
        refine ⟨Or.inl rfl, ?_⟩
        rw [if_neg hzy]
        exact prevInList_eq_none_of_notMem hynot
      · rintro ⟨rfl | hmem, hp⟩
        · rfl
        · by_cases hzx : z = x
          · simp [hzx] at hp
          · rw [if_neg hzx] at hp
            have hhead := (head?_eq_some_iff_prevInList_none hnd').2 ⟨List.mem_cons.mpr hmem, hp⟩
            simp at hhead; exact absurd hhead hzx

theorem prevInChain_lit (φ : Formula) {o a : Fin φ.clauses.length × Fin 3}
    (h : prevInChain φ o = some a) : φ.clauses[a.1] a.2 = φ.clauses[o.1] o.2 := by
  exact (mem_litOccs φ _ _ a).1 (prevInList_mem_left h)

theorem nextInChain_lit (φ : Formula) {o b : Fin φ.clauses.length × Fin 3}
    (h : nextInChain φ o = some b) : φ.clauses[b.1] b.2 = φ.clauses[o.1] o.2 := by
  exact (mem_litOccs φ _ _ b).1 (nextInList_mem_right h)

theorem nextInChain_iff_prevInChain (φ : Formula) (a b : Fin φ.clauses.length × Fin 3) :
    nextInChain φ a = some b ↔ prevInChain φ b = some a := by
  constructor
  · intro h
    have hlit := nextInChain_lit φ h
    unfold prevInChain; rw [hlit]
    exact (prevInList_iff_nextInList (nodup_litOccs φ _ _)).2 h
  · intro h
    have hlit := prevInChain_lit φ h
    unfold nextInChain; rw [hlit]
    exact (prevInList_iff_nextInList (nodup_litOccs φ _ _)).1 h

theorem firstOcc_iff_prevInChain_none (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (o : Fin φ.clauses.length × Fin 3) :
    firstOcc φ v pol = some o ↔ φ.clauses[o.1] o.2 = (v, pol) ∧ prevInChain φ o = none := by
  unfold firstOcc prevInChain
  rw [head?_eq_some_iff_prevInList_none (nodup_litOccs φ v pol), mem_litOccs]
  constructor
  · rintro ⟨hlit, hp⟩; refine ⟨hlit, ?_⟩; rw [hlit]; exact hp
  · rintro ⟨hlit, hp⟩; refine ⟨hlit, ?_⟩; rw [hlit] at hp; exact hp

/-- Core vertex type (`4 * N + 24 * M` vertices): variables, splitters, clauses. -/
abbrev CoreV (φ : Formula) :=
  (Fin φ.numVars × Bool × Bool) ⊕
  ((Fin φ.clauses.length × Fin 3 × SpRole) ⊕ (Fin φ.clauses.length × Bool × Fin 3))

/-- Lifted vertex type with `2k - 3` private 2-vertex pad pairs per core vertex. -/
abbrev IndepV (φ : Formula) (k : ℕ) :=
  CoreV φ ⊕ (CoreV φ × Fin (2 * k - 3) × Bool)

instance (φ : Formula) : DecidableEq (CoreV φ) :=
  inferInstanceAs (DecidableEq ((Fin φ.numVars × Bool × Bool) ⊕
    ((Fin φ.clauses.length × Fin 3 × SpRole) ⊕ (Fin φ.clauses.length × Bool × Fin 3))))

instance (φ : Formula) (k : ℕ) : DecidableEq (IndepV φ k) :=
  inferInstanceAs (DecidableEq (CoreV φ ⊕ (CoreV φ × Fin (2 * k - 3) × Bool)))

/-- Shorthand constructors for core vertices inside `IndepV φ k`. -/
abbrev vVar {φ : Formula} {k : ℕ} (v : Fin φ.numVars) (pol s : Bool) : IndepV φ k :=
  .inl (.inl (v, pol, s))

abbrev vSp {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (j : Fin 3) (r : SpRole) : IndepV φ k :=
  .inl (.inr (.inl (c, j, r)))

abbrev vCl {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (isY : Bool) (j : Fin 3) : IndepV φ k :=
  .inl (.inr (.inr (c, isY, j)))

abbrev vPadA {φ : Formula} {k : ℕ} (u : CoreV φ) (i : Fin (2 * k - 3)) : IndepV φ k :=
  .inr (u, i, false)

abbrev vPadB {φ : Formula} {k : ℕ} (u : CoreV φ) (i : Fin (2 * k - 3)) : IndepV φ k :=
  .inr (u, i, true)

theorem card_coreV (φ : Formula) :
    Fintype.card (CoreV φ) = 4 * φ.numVars + 24 * φ.clauses.length := by
  simp [CoreV, card_spRole]; ring

theorem card_IndepV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (IndepV φ k) = (4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length) := by
  have hk' : 4 * k - 5 = 1 + (2 * k - 3) * 2 := by omega
  rw [hk', ← card_coreV φ]
  simp [IndepV, Fintype.card_sum, Fintype.card_prod]; ring

/-- Bipartition color of a core vertex. -/
def coreColor {φ : Formula} : CoreV φ → Bool
  | .inl (_, _, s) => s
  | .inr (.inl (_, _, .v0)) | .inr (.inl (_, _, .v2)) | .inr (.inl (_, _, .v4)) => true
  | .inr (.inl (_, _, .v1)) | .inr (.inl (_, _, .v3)) | .inr (.inl (_, _, .v5)) => false
  | .inr (.inr (_, isY, _)) => isY

/-- Bipartition color of every vertex in `IndepV φ k`. -/
def indepColor (φ : Formula) (k : ℕ) : IndepV φ k → Bool
  | .inl u => coreColor u
  | .inr (u, _, false) => !coreColor u
  | .inr (u, _, true) => coreColor u

/-- Ordered list of `vPadA u i` for `lo ≤ i < hi`. -/
def padRange {φ : Formula} (k : ℕ) (u : CoreV φ) (lo hi : ℕ) : List (IndepV φ k) :=
  ((List.finRange (2 * k - 3)).filter (fun i => decide (lo ≤ i.1 ∧ i.1 < hi))).map
    (fun i => vPadA u i)

/-- Number of active pad pairs attached to core vertex `u`. -/
def numPads (φ : Formula) (k : ℕ) : CoreV φ → ℕ
  | .inl (v, pol, false) => match firstOcc φ v pol with | some _ => 2 * k - 3 | none => k - 1
  | .inl (_, _, true) => k - 1
  | .inr (.inl (_, _, .v0)) => k - 2
  | .inr (.inl (c, j, .v1)) => match nextInChain φ (c, j) with | some _ => 2 * k - 3 | none => k - 1
  | .inr (.inl (_, _, .v2)) => k - 1
  | .inr (.inl (_, _, .v3)) => k - 1
  | .inr (.inl (_, _, .v4)) => 2 * k - 3
  | .inr (.inl (_, _, .v5)) => k - 1
  | .inr (.inr (_, false, _)) => k - 2
  | .inr (.inr (_, true, _)) => k - 1

/-- Input neighbor of `sp c j v0`. -/
def spInput (φ : Formula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3) : IndepV φ k :=
  match prevInChain φ (c, j) with
  | some (c', j') => vSp c' j' .v1
  | none => vVar (φ.clauses[c] j).1 (φ.clauses[c] j).2 false

theorem mem_padRange {φ : Formula} (k : ℕ) (u : CoreV φ) (lo hi : ℕ) (x : IndepV φ k) :
    x ∈ padRange k u lo hi ↔
      ∃ i : Fin (2 * k - 3), lo ≤ i.1 ∧ i.1 < hi ∧ x = vPadA u i := by
  simp only [padRange, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, he⟩ => ⟨i, h1, h2, he.symm⟩, fun ⟨i, h1, h2, he⟩ => ⟨i, ⟨h1, h2⟩, he.symm⟩⟩

private theorem padRange_nodup {φ : Formula} (k : ℕ) (u : CoreV φ) (lo hi : ℕ) :
    (padRange k u lo hi).Nodup := by
  unfold padRange
  refine ((List.nodup_finRange (2 * k - 3)).filter _).map ?_
  intro i₁ i₂ h; simpa using h

theorem padRange_length {φ : Formula} (k : ℕ) (u : CoreV φ) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ 2 * k - 3) :
    (padRange k u lo hi).length = hi - lo := by
  unfold padRange
  rw [List.length_map]
  have hsub : ((List.finRange (2 * k - 3)).filter (fun i : Fin (2 * k - 3) =>
      decide (lo ≤ i.1 ∧ i.1 < hi))).length =
      (Finset.univ.filter (fun i : Fin (2 * k - 3) => lo ≤ i.1 ∧ i.1 < hi)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * k - 3)).filter _)]
    congr 1; ext i; simp
  rw [hsub]
  have hbij : (Finset.univ.filter (fun i : Fin (2 * k - 3) => lo ≤ i.1 ∧ i.1 < hi)).card =
      (Finset.range (hi - lo)).card := by
    refine Finset.card_bij (fun i _ => i.1 - lo) ?_ ?_ ?_
    · intro i hi'; simp at hi' ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at h; exact Fin.ext (by omega)
    · intro a ha; simp only [Finset.mem_range] at ha
      refine ⟨⟨lo + a, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
  rw [hbij, Finset.card_range]

/-- Strict preference list of every vertex in `IndepV φ k`. -/
def indepList (φ : Formula) (k : ℕ) : IndepV φ k → List (IndepV φ k)
  | .inl (.inl (v, pol, false)) =>
      let u : CoreV φ := .inl (v, pol, false)
      match firstOcc φ v pol with
      | some (c, j) =>
          [vVar v pol true] ++ padRange k u 0 (k - 1) ++ [vSp c j .v0] ++
          padRange k u (k - 1) (2 * k - 3) ++ [vVar v (!pol) true]
      | none =>
          [vVar v pol true] ++ padRange k u 0 (k - 1) ++ [vVar v (!pol) true]
  | .inl (.inl (v, pol, true)) =>
      let u : CoreV φ := .inl (v, pol, true)
      [vVar v pol false] ++ padRange k u 0 (k - 1) ++ [vVar v (!pol) false]
  | .inl (.inr (.inl (c, j, .v0))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v0))
      [spInput φ k c j, vSp c j .v5] ++ padRange k u 0 (k - 2) ++ [vSp c j .v1]
  | .inl (.inr (.inl (c, j, .v1))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v1))
      match nextInChain φ (c, j) with
      | some (c', j') =>
          [vSp c j .v2] ++ padRange k u 0 (k - 1) ++ [vSp c' j' .v0] ++
          padRange k u (k - 1) (2 * k - 3) ++ [vSp c j .v0]
      | none =>
          [vSp c j .v2] ++ padRange k u 0 (k - 1) ++ [vSp c j .v0]
  | .inl (.inr (.inl (c, j, .v2))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v2))
      padRange k u 0 1 ++ [vSp c j .v1] ++ padRange k u 1 (k - 1) ++ [vSp c j .v3]
  | .inl (.inr (.inl (c, j, .v3))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v3))
      [vSp c j .v4] ++ padRange k u 0 (k - 1) ++ [vSp c j .v2]
  | .inl (.inr (.inl (c, j, .v4))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v4))
      [vSp c j .v3] ++ padRange k u 0 (k - 1) ++ [vCl c false j] ++
      padRange k u (k - 1) (2 * k - 3) ++ [vSp c j .v5]
  | .inl (.inr (.inl (c, j, .v5))) =>
      let u : CoreV φ := .inr (.inl (c, j, .v5))
      [vSp c j .v0] ++ padRange k u 0 (k - 1) ++ [vSp c j .v4]
  | .inl (.inr (.inr (c, false, j))) =>
      let u : CoreV φ := .inr (.inr (c, false, j))
      [vSp c j .v4, vCl c true (next3 j)] ++ padRange k u 0 (k - 2) ++ [vCl c true j]
  | .inl (.inr (.inr (c, true, j))) =>
      let u : CoreV φ := .inr (.inr (c, true, j))
      [vCl c false (prev3 j)] ++ padRange k u 0 (k - 1) ++ [vCl c false j]
  | .inr (u, i, false) =>
      if i.1 < numPads φ k u then [vPadB u i, .inl u] else [vPadB u i]
  | .inr (u, i, true) => [vPadA u i]

private theorem prevInList_ne {α : Type*} [DecidableEq α] {x a : α} :
    ∀ {l : List α}, l.Nodup → prevInList x l = some a → a ≠ x
  | [], _, h => by simp [prevInList] at h
  | [_], _, h => by simp [prevInList] at h
  | y :: z :: rest, hnd, h => by
      rw [List.nodup_cons] at hnd
      simp only [prevInList] at h
      split_ifs at h with hz
      · cases h; subst hz; exact fun heq => hnd.1 (by simp [heq])
      · exact prevInList_ne hnd.2 h

theorem prevInChain_ne (φ : Formula) {o a : Fin φ.clauses.length × Fin 3}
    (h : prevInChain φ o = some a) : a ≠ o :=
  prevInList_ne (nodup_litOccs φ _ _) h

theorem nextInChain_ne (φ : Formula) {o b : Fin φ.clauses.length × Fin 3}
    (h : nextInChain φ o = some b) : b ≠ o :=
  Ne.symm (prevInChain_ne φ ((nextInChain_iff_prevInChain φ o b).1 h))

private theorem nodup_shape3 {φ : Formula} {k : ℕ} (u : CoreV φ) (hi : ℕ)
    {a b : CoreV φ} (hab : a ≠ b) :
    ([Sum.inl a] ++ padRange k u 0 hi ++ [Sum.inl b] : List (IndepV φ k)).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, padRange_nodup k u 0 hi, ?_⟩, by simp, ?_⟩
  · intro x hx y hy; simp only [List.mem_singleton] at hx; rw [mem_padRange] at hy
    rcases hy with ⟨_, _, _, rfl⟩; subst hx; simp
  · intro x hx y hy; simp only [List.mem_append, List.mem_singleton, mem_padRange] at hx hy
    subst hy; rcases hx with rfl | ⟨_, _, _, rfl⟩
    · exact fun h => hab (Sum.inl.inj h)
    · simp

private theorem nodup_shape5 {φ : Formula} {k : ℕ} (u : CoreV φ) (m hi : ℕ)
    {a b c : CoreV φ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([Sum.inl a] ++ padRange k u 0 m ++ [Sum.inl b] ++ padRange k u m hi ++ [Sum.inl c] :
      List (IndepV φ k)).Nodup := by
  have h1 : ([Sum.inl a] ++ padRange k u 0 m ++ [Sum.inl b] : List (IndepV φ k)).Nodup :=
    nodup_shape3 u m hab
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, padRange_nodup k u m hi, ?_⟩, by simp, ?_⟩
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton, mem_padRange] at hx hy
    rcases hy with ⟨j, hjm, _, rfl⟩
    rcases hx with (rfl | ⟨i, _, him, rfl⟩) | rfl
    · simp
    · intro h; injection h with h'; injection h' with _ h''; injection h'' with hij _
      have : i.1 = j.1 := congrArg Fin.val hij; omega
    · simp
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton, mem_padRange] at hx hy
    subst hy
    rcases hx with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩)
    · exact fun h => hac (Sum.inl.inj h)
    · simp
    · exact fun h => hbc (Sum.inl.inj h)
    · simp

private theorem nodup_shape21 {φ : Formula} {k : ℕ} (u : CoreV φ) (hi : ℕ)
    {a b c : CoreV φ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([Sum.inl a, Sum.inl b] ++ padRange k u 0 hi ++ [Sum.inl c] : List (IndepV φ k)).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp [hab], padRange_nodup k u 0 hi, ?_⟩, by simp, ?_⟩
  · intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [mem_padRange] at hy; rcases hy with ⟨_, _, _, rfl⟩; rcases hx with rfl | rfl <;> simp
  · intro x hx y hy; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_padRange] at hx hy
    subst hy; rcases hx with (rfl | rfl) | ⟨_, _, _, rfl⟩
    · exact fun h => hac (Sum.inl.inj h)
    · exact fun h => hbc (Sum.inl.inj h)
    · simp

theorem indepList_nodup (φ : Formula) (k : ℕ) (u : IndepV φ k) :
    (indepList φ k u).Nodup := by
  rcases u with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · have hne : pol ≠ !pol := by cases pol <;> decide
    cases s
    · simp only [indepList]
      cases firstOcc φ v pol with
      | none => exact nodup_shape3 _ _ (by simp [hne])
      | some o => exact nodup_shape5 _ _ _ (by simp) (by simp [hne]) (by simp)
    · exact nodup_shape3 _ _ (by simp [hne])
  · cases r
    · simp only [indepList, spInput]
      cases hpr : prevInChain φ (c, j) with
      | none => exact nodup_shape21 _ _ (by simp) (by simp) (by simp)
      | some o' =>
          have hne : o' ≠ (c, j) := prevInChain_ne φ hpr
          exact nodup_shape21 _ _ (by simp) (fun h => by simp at h; exact hne (Prod.ext h.1 h.2)) (by simp)
    · simp only [indepList]
      cases hnx : nextInChain φ (c, j) with
      | none => exact nodup_shape3 _ _ (by simp)
      | some o' =>
          have hne : o' ≠ (c, j) := nextInChain_ne φ hnx
          exact nodup_shape5 _ _ _ (by simp) (by simp) (fun h => by simp at h; exact hne (Prod.ext h.1 h.2))
    · simp only [indepList, List.nodup_append]
      refine ⟨⟨⟨padRange_nodup k _ 0 1, by simp, ?_⟩, padRange_nodup k _ 1 (k - 1), ?_⟩, by simp, ?_⟩
      · intro x hx y hy; rw [mem_padRange] at hx; simp at hy; rcases hx with ⟨_, _, _, rfl⟩; subst hy; simp
      · intro x hx y hy; simp only [List.mem_append, List.mem_singleton, mem_padRange] at hx hy
        rcases hy with ⟨j', hj', _, rfl⟩
        rcases hx with ⟨i', _, hi', rfl⟩ | rfl
        · intro h; injection h with h'; injection h' with _ h''; injection h'' with hij _
          have : i'.1 = j'.1 := congrArg Fin.val hij; omega
        · simp
      · intro x hx y hy; simp only [List.mem_append, List.mem_singleton, mem_padRange] at hx hy
        subst hy; rcases hx with ((⟨_, _, _, rfl⟩ | rfl) | ⟨_, _, _, rfl⟩) <;> simp
    · exact nodup_shape3 _ _ (by simp)
    · exact nodup_shape5 _ _ _ (by simp) (by simp) (by simp)
    · exact nodup_shape3 _ _ (by simp)
  · cases isY
    · exact nodup_shape21 _ _ (by simp) (by simp) (by simp [next3_ne j])
    · exact nodup_shape3 _ _ (by simp [prev3_ne j])
  · cases f
    · simp only [indepList]; split_ifs <;> simp
    · simp [indepList]

theorem indepList_color_ne (φ : Formula) {k : ℕ} {a b : IndepV φ k}
    (h : b ∈ indepList φ k a) : indepColor φ k a ≠ indepColor φ k b := by
  rcases a with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · cases s
    · simp only [indepList] at h
      cases hfo : firstOcc φ v pol <;> rw [hfo] at h <;>
        simp only [List.mem_append, List.mem_singleton, mem_padRange] at h <;>
        rcases h with ((((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;>
        simp [indepColor, coreColor]
    · simp only [indepList, List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with ((rfl | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
  · cases r <;> simp only [indepList] at h
    · simp only [spInput] at h
      cases hpr : prevInChain φ (c, j) <;> rw [hpr] at h <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_padRange] at h <;>
        rcases h with (((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
    · cases hnx : nextInChain φ (c, j) <;> rw [hnx] at h <;>
        simp only [List.mem_append, List.mem_singleton, mem_padRange] at h <;>
        rcases h with ((((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;>
        simp [indepColor, coreColor]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with (((⟨_, _, _, rfl⟩ | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with ((rfl | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with ((((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with ((rfl | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
  · cases isY <;> simp only [indepList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_padRange] at h
    · rcases h with (((rfl | rfl) | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
    · rcases h with ((rfl | ⟨_, _, _, rfl⟩) | rfl) <;> simp [indepColor, coreColor]
  · cases f <;> simp only [indepList] at h
    · split_ifs at h <;> simp at h <;> rcases h with rfl | rfl <;> simp [indepColor]
    · simp at h; rcases h with rfl; simp [indepColor]

private theorem mem_indepList_padA_of_core (φ : Formula) {k : ℕ}
    (u : CoreV φ) (i : Fin (2 * k - 3)) (hi : i.1 < numPads φ k u) :
    vPadA u i ∈ indepList φ k (.inl u) := by
  rcases u with ⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)
  · cases s
    · simp only [numPads, indepList] at hi ⊢
      cases hfo : firstOcc φ v pol
      · simp [hfo] at hi; simp [mem_padRange]; exact hi
      · simp [hfo] at hi; simp only [List.mem_append, List.mem_singleton, mem_padRange]
        by_cases h1 : i.1 < k - 1
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Nat.zero_le _, h1, rfl⟩)))
        · exact Or.inl (Or.inr ⟨i, by omega, i.isLt, rfl⟩)
    · simp [numPads, indepList, mem_padRange] at hi ⊢; exact hi
  · cases r <;> simp only [numPads, indepList] at hi ⊢
    · simp [mem_padRange]; exact Or.inr hi
    · cases hnx : nextInChain φ (c, j)
      · simp [hnx] at hi; simp [mem_padRange]; exact hi
      · simp [hnx] at hi; simp only [List.mem_append, List.mem_singleton, mem_padRange]
        by_cases h1 : i.1 < k - 1
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Nat.zero_le _, h1, rfl⟩)))
        · exact Or.inl (Or.inr ⟨i, by omega, i.isLt, rfl⟩)
    · simp only [List.mem_append, List.mem_singleton, mem_padRange]
      by_cases h1 : i.1 < 1
      · exact Or.inl (Or.inl (Or.inl ⟨i, Nat.zero_le _, h1, rfl⟩))
      · exact Or.inl (Or.inr ⟨i, by omega, hi, rfl⟩)
    · simp [mem_padRange]; exact hi
    · simp only [List.mem_append, List.mem_singleton, mem_padRange]
      by_cases h1 : i.1 < k - 1
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Nat.zero_le _, h1, rfl⟩)))
      · exact Or.inl (Or.inr ⟨i, by omega, i.isLt, rfl⟩)
    · simp [mem_padRange]; exact hi
  · cases isY <;> simp [numPads, indepList, mem_padRange] at hi ⊢ <;> exact hi

theorem indepList_symm (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {a b : IndepV φ k}
    (h : b ∈ indepList φ k a) : a ∈ indepList φ k b := by
  rcases a with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · cases s
    · simp only [indepList] at h
      cases hfo : firstOcc φ v pol <;> rw [hfo] at h <;>
        simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      · rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
        · simp [indepList]
        · simp [indepList, numPads, hfo, hi]
        · simp [indepList]
      · rcases h with (((rfl | ⟨i, _, hi, rfl⟩) | rfl) | ⟨i, _, hi, rfl⟩) | rfl
        · simp [indepList]
        · simp only [indepList, numPads, hfo]; rw [if_pos (by omega)]; simp
        · have ⟨hlit, hpr⟩ := (firstOcc_iff_prevInChain_none φ v pol _).1 hfo
          simp [indepList, spInput, hpr, hlit]
        · simp [indepList, numPads, hfo, hi]
        · simp [indepList]
    · simp only [indepList, List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
      · simp only [indepList]; cases firstOcc φ v pol <;> simp
      · simp [indepList, numPads, hi]
      · simp only [indepList]; cases firstOcc φ v (!pol) <;> simp
  · cases r <;> simp only [indepList] at h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_padRange] at h
      rcases h with ((rfl | rfl) | ⟨i, _, hi, rfl⟩) | rfl
      · simp only [spInput]
        cases hpr : prevInChain φ (c, j) with
        | none =>
            have hfo := (firstOcc_iff_prevInChain_none φ (φ.clauses[c] j).1 (φ.clauses[c] j).2 (c, j)).2 ⟨rfl, hpr⟩
            simp only [indepList]; rw [hfo]; simp
        | some o' =>
            have hnx := (nextInChain_iff_prevInChain φ o' (c, j)).2 hpr
            simp [indepList, hnx]
      · simp [indepList]
      · simp [indepList, numPads, hi]
      · simp only [indepList]; cases nextInChain φ (c, j) <;> simp
    · cases hnx : nextInChain φ (c, j) <;> rw [hnx] at h <;>
        simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      · rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
        · simp [indepList]
        · simp [indepList, numPads, hnx, hi]
        · simp [indepList]
      · rcases h with (((rfl | ⟨i, _, hi, rfl⟩) | rfl) | ⟨i, _, hi, rfl⟩) | rfl
        · simp [indepList]
        · simp only [indepList, numPads, hnx]; rw [if_pos (by omega)]; simp
        · have hpr := (nextInChain_iff_prevInChain φ (c, j) _).1 hnx
          simp [indepList, spInput, hpr]
        · simp [indepList, numPads, hnx, hi]
        · simp [indepList]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with ((⟨i, _, hi, rfl⟩ | rfl) | ⟨i, _, hi, rfl⟩) | rfl
      · simp only [indepList, numPads]; rw [if_pos (by omega)]; simp
      · simp only [indepList]; cases nextInChain φ (c, j) <;> simp
      · simp [indepList, numPads, hi]
      · simp [indepList]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
      · simp [indepList]
      · simp [indepList, numPads, hi]
      · simp [indepList]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with (((rfl | ⟨i, _, hi, rfl⟩) | rfl) | ⟨i, _, hi, rfl⟩) | rfl
      · simp [indepList]
      · simp only [indepList, numPads]; rw [if_pos (by omega)]; simp
      · simp [indepList]
      · simp [indepList, numPads, hi]
      · simp [indepList]
    · simp only [List.mem_append, List.mem_singleton, mem_padRange] at h
      rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
      · simp [indepList]
      · simp [indepList, numPads, hi]
      · simp [indepList]
  · cases isY <;> simp only [indepList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_padRange] at h
    · rcases h with ((rfl | rfl) | ⟨i, _, hi, rfl⟩) | rfl
      · simp [indepList]
      · simp [indepList, prev3_next3]
      · simp [indepList, numPads, hi]
      · simp [indepList]
    · rcases h with (rfl | ⟨i, _, hi, rfl⟩) | rfl
      · simp [indepList, next3_prev3]
      · simp [indepList, numPads, hi]
      · simp [indepList]
  · cases f <;> simp only [indepList] at h
    · split_ifs at h with hi
      · simp at h; rcases h with rfl | rfl
        · simp [indepList]
        · exact mem_indepList_padA_of_core φ u i hi
      · simp at h; subst h; simp [indepList]
    · simp at h; subst h; simp only [indepList]; split_ifs <;> simp

theorem indepList_length_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepList φ k u).length =
      match u with
      | .inl (.inl (v, pol, false)) => match firstOcc φ v pol with | some _ => 2 * k | none => k + 1
      | .inl (.inl (_, _, true)) => k + 1
      | .inl (.inr (.inl (_, _, .v0))) => k + 1
      | .inl (.inr (.inl (c, j, .v1))) => match nextInChain φ (c, j) with | some _ => 2 * k | none => k + 1
      | .inl (.inr (.inl (_, _, .v2))) => k + 1
      | .inl (.inr (.inl (_, _, .v3))) => k + 1
      | .inl (.inr (.inl (_, _, .v4))) => 2 * k
      | .inl (.inr (.inl (_, _, .v5))) => k + 1
      | .inl (.inr (.inr (_, _, _))) => k + 1
      | .inr (w, i, false) => if i.1 < numPads φ k w then 2 else 1
      | .inr (_, _, true) => 1 := by
  rcases u with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨w, i, f⟩)
  · cases s
    · simp only [indepList]
      cases firstOcc φ v pol
      · simp only [List.length_append, List.length_singleton]
        rw [padRange_length k _ (by omega) (by omega)]; omega
      · simp only [List.length_append, List.length_singleton]
        rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega)]; omega
  · cases r
    · simp only [indepList, List.length_append, List.length_cons, List.length_nil]
      rw [padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList]
      cases nextInChain φ (c, j)
      · simp only [List.length_append, List.length_singleton]
        rw [padRange_length k _ (by omega) (by omega)]; omega
      · simp only [List.length_append, List.length_singleton]
        rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega)]; omega
  · cases isY
    · simp only [indepList, List.length_append, List.length_cons, List.length_nil]
      rw [padRange_length k _ (by omega) (by omega)]; omega
    · simp only [indepList, List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega)]; omega
  · cases f
    · simp only [indepList]; split_ifs <;> rfl
    · rfl

/-- Computable 0-based index of `a` in `l`. -/
def idxOfDec {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else idxOfDec a xs + 1

theorem idxOfDec_lt_length_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → idxOfDec a l < l.length
  | [], h => by cases h
  | x :: xs, h => by
      simp only [idxOfDec, List.length_cons]
      split_ifs with hx
      · omega
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · have := idxOfDec_lt_length_of_mem hxs; omega

theorem getElem_idxOfDec {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α} (h : a ∈ l), l[idxOfDec a l]'(idxOfDec_lt_length_of_mem h) = a
  | [], h => by cases h
  | x :: xs, h => by
      simp only [idxOfDec]
      split_ifs with hx
      · simpa using hx
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · exact getElem_idxOfDec hxs

theorem idxOfDec_append_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → idxOfDec a (l₁ ++ l₂) = idxOfDec a l₁
  | [], _, h => by cases h
  | x :: xs, l₂, h => by
      simp only [List.cons_append, idxOfDec]
      split_ifs with hx
      · rfl
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · rw [idxOfDec_append_of_mem hxs]

theorem idxOfDec_append_of_notMem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∉ l₁ → idxOfDec a (l₁ ++ l₂) = l₁.length + idxOfDec a l₂
  | [], _, _ => by simp
  | x :: xs, l₂, h => by
      have hx : x ≠ a := fun he => h (by simp [he])
      simp only [List.cons_append, idxOfDec, if_neg hx, List.length_cons]
      rw [idxOfDec_append_of_notMem (fun h' => h (List.mem_cons_of_mem x h'))]; omega

/-- Computable decidability of list membership. -/
def decListMem {α : Type*} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then isTrue (by simp [h])
      else match decListMem a xs with
        | isTrue hxs => isTrue (List.mem_cons_of_mem x hxs)
        | isFalse hxs => isFalse (by simp [h, hxs])

/-- Bipartite acceptability graph of maximum degree `≤ 2 * k` with independent high-degree set. -/
def indepGraph (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (IndepV φ k) where
  Adj u v := v ∈ indepList φ k u
  symm _ _ h := indepList_symm φ hk h
  loopless _ h := indepList_color_ne φ h rfl

instance (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : DecidableRel (indepGraph φ hk).Adj :=
  fun u v => decListMem v (indepList φ k u)

theorem indepGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : IndepV φ k)
    (h : (indepGraph φ hk).Adj u v) : indepColor φ k u ≠ indepColor φ k v :=
  indepList_color_ne φ h

theorem indepGraph_degree_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepGraph φ hk).degree u = (indepList φ k u).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← List.toFinset_card_of_nodup (indepList_nodup φ k u)]
  congr 1; ext w
  simp only [SimpleGraph.mem_neighborFinset, List.mem_toFinset]; rfl

theorem indepGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepGraph φ hk).degree u ≤ 2 * k := by
  rw [indepGraph_degree_eq, indepList_length_eq φ hk]
  rcases u with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨w, i, f⟩)
  · cases s
    · dsimp only; cases firstOcc φ v pol <;> dsimp only <;> omega
    · dsimp only; omega
  · cases r <;> dsimp only
    · omega
    · cases nextInChain φ (c, j) <;> dsimp only <;> omega
    · omega
    · omega
    · omega
    · omega
  · dsimp only; omega
  · cases f <;> dsimp only
    · split_ifs <;> omega
    · omega

/-- Every neighbor of a vertex of degree `≥ 2 * k` has degree `< 2 * k`, so no two high vertices
are adjacent. -/
theorem indepGraph_high_indep (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {u v : IndepV φ k}
    (hadj : (indepGraph φ hk).Adj u v)
    (hu : 2 * k ≤ (indepGraph φ hk).degree u)
    (hv : 2 * k ≤ (indepGraph φ hk).degree v) : False := by
  rw [indepGraph_degree_eq, indepList_length_eq φ hk] at hu hv
  have hmem : v ∈ indepList φ k u := hadj
  rcases u with ((⟨var, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨w, i, f⟩)
  · cases s <;> dsimp only at hu
    · cases hfo : firstOcc φ var pol
      · simp [hfo] at hu; omega
      · simp only [indepList, hfo, List.mem_append, List.mem_singleton, mem_padRange] at hmem
        rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl <;>
          dsimp only at hv <;> (try split_ifs at hv) <;> omega
    · omega
  · cases r <;> dsimp only at hu
    · omega
    · cases hnx : nextInChain φ (c, j)
      · simp [hnx] at hu; omega
      · simp only [indepList, hnx, List.mem_append, List.mem_singleton, mem_padRange] at hmem
        rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl <;>
          dsimp only at hv <;> (try split_ifs at hv) <;> omega
    · omega
    · omega
    · simp only [indepList, List.mem_append, List.mem_singleton, mem_padRange] at hmem
      rcases hmem with (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) | rfl <;>
        dsimp only at hv <;> (try split_ifs at hv) <;> omega
    · omega
  · dsimp only at hu; omega
  · cases f <;> dsimp only at hu
    · split_ifs at hu <;> omega
    · omega

/-- The induced subgraph on `{v | 2 * k ≤ degree v}` is edgeless, hence acyclic. -/
theorem indepGraph_high_isAcyclic (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ((indepGraph φ hk).induce {v : IndepV φ k | 2 * k ≤ (indepGraph φ hk).degree v}).IsAcyclic := by
  intro ⟨u, hu⟩ p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ v _ hadj _ =>
      exact indepGraph_high_indep φ hk hadj hu v.2

/-- Strict preference profile derived from `indepList`. -/
def indepProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (indepGraph φ hk) where
  rank u v :=
    if (indepGraph φ hk).Adj u v then idxOfDec v (indepList φ k u) + 1
    else (indepList φ k u).length + 1
  rank_pos u v h := by
    simp only [if_pos h]; omega
  rank_le u v h := by
    rw [indepGraph_degree_eq, if_pos h]
    exact idxOfDec_lt_length_of_mem h
  rank_inj u v₁ v₂ h₁ h₂ heq := by
    simp only [if_pos h₁, if_pos h₂] at heq
    have hidx : idxOfDec v₁ (indepList φ k u) = idxOfDec v₂ (indepList φ k u) := by omega
    have hg₁ := getElem_idxOfDec (a := v₁) (l := indepList φ k u) h₁
    have hg₂ := getElem_idxOfDec (a := v₂) (l := indepList φ k u) h₂
    rw [← hg₁, ← hg₂]; congr 1
  rank_self u := by
    have hnot : ¬ (indepGraph φ hk).Adj u u := (indepGraph φ hk).loopless u
    rw [indepGraph_degree_eq, if_neg hnot]

theorem rank_eq_idxOfDec_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {u v : IndepV φ k}
    (h : v ∈ indepList φ k u) :
    (indepProfile φ hk).rank u v = idxOfDec v (indepList φ k u) + 1 := by
  have hadj : (indepGraph φ hk).Adj u v := h
  simp [indepProfile, hadj]


theorem idxOfDec_append_left {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → idxOfDec a (l₁ ++ l₂) = idxOfDec a l₁
  | [], _, h => by simp at h
  | x :: xs, l₂, h => by
      simp only [List.cons_append, idxOfDec]
      split_ifs with hax
      · rfl
      · simp only [List.mem_cons] at h
        rcases h with rfl | hmem
        · exact absurd rfl hax
        · congr 1; exact idxOfDec_append_left hmem

theorem idxOfDec_append_right {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∉ l₁ → idxOfDec a (l₁ ++ l₂) = l₁.length + idxOfDec a l₂
  | [], _, _ => by simp
  | x :: xs, l₂, h => by
      simp only [List.mem_cons, not_or] at h
      simp only [List.cons_append, idxOfDec, if_neg (Ne.symm h.1), List.length_cons]
      rw [idxOfDec_append_right h.2]; omega

theorem not_mem_padRange_inl {φ : Formula} (k : ℕ) (u : CoreV φ) (lo hi : ℕ) (x : CoreV φ) :
    (Sum.inl x : IndepV φ k) ∉ padRange k u lo hi := by
  rw [mem_padRange]; rintro ⟨_, _, _, h⟩; exact Sum.noConfusion h

/-- Start matching `μ₀` as an involution on `IndepV φ k`. -/
def indepStartFun (φ : Formula) (k : ℕ) : IndepV φ k → IndepV φ k
  | .inl (.inl (v, pol, s)) => vVar v (!pol) (!s)
  | .inl (.inr (.inl (c, j, .v0))) => vSp c j .v1
  | .inl (.inr (.inl (c, j, .v1))) => vSp c j .v0
  | .inl (.inr (.inl (c, j, .v2))) => vSp c j .v3
  | .inl (.inr (.inl (c, j, .v3))) => vSp c j .v2
  | .inl (.inr (.inl (c, j, .v4))) => vSp c j .v5
  | .inl (.inr (.inl (c, j, .v5))) => vSp c j .v4
  | .inl (.inr (.inr (c, isY, j))) => vCl c (!isY) j
  | .inr (u, i, f) => .inr (u, i, !f)

theorem indepStartFun_involutive (φ : Formula) (k : ℕ) :
    Function.Involutive (indepStartFun φ k) := by
  rintro ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · simp [indepStartFun, vVar]
  · cases r <;> rfl
  · simp [indepStartFun, vCl]
  · simp [indepStartFun]

/-- Start acceptable matching `μ₀`. -/
def indepStart (φ : Formula) (k : ℕ) : Matching (IndepV φ k) :=
  ⟨(indepStartFun_involutive φ k).toPerm _, indepStartFun_involutive φ k⟩

@[simp] theorem indepStart_apply (φ : Formula) (k : ℕ) (x : IndepV φ k) :
    (indepStart φ k).val x = indepStartFun φ k x := rfl

/-- Target `k`-stable matching `μ*` as an involution on `IndepV φ k`. -/
def indepTargetFun (φ : Formula) (k : ℕ) : IndepV φ k → IndepV φ k
  | .inl (.inl (v, pol, s)) => vVar v pol (!s)
  | .inl (.inr (.inl (c, j, .v0))) => vSp c j .v5
  | .inl (.inr (.inl (c, j, .v1))) => vSp c j .v2
  | .inl (.inr (.inl (c, j, .v2))) => vSp c j .v1
  | .inl (.inr (.inl (c, j, .v3))) => vSp c j .v4
  | .inl (.inr (.inl (c, j, .v4))) => vSp c j .v3
  | .inl (.inr (.inl (c, j, .v5))) => vSp c j .v0
  | .inl (.inr (.inr (c, false, j))) => vCl c true (next3 j)
  | .inl (.inr (.inr (c, true, j))) => vCl c false (prev3 j)
  | .inr (u, i, f) => .inr (u, i, !f)

theorem indepTargetFun_involutive (φ : Formula) (k : ℕ) :
    Function.Involutive (indepTargetFun φ k) := by
  rintro ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · simp [indepTargetFun, vVar]
  · cases r <;> rfl
  · cases isY <;> simp [indepTargetFun, vCl, prev3_next3, next3_prev3]
  · simp [indepTargetFun]

/-- Target `k`-stable matching `μ*`. -/
def indepTarget (φ : Formula) (k : ℕ) : Matching (IndepV φ k) :=
  ⟨(indepTargetFun_involutive φ k).toPerm _, indepTargetFun_involutive φ k⟩

@[simp] theorem indepTarget_apply (φ : Formula) (k : ℕ) (x : IndepV φ k) :
    (indepTarget φ k).val x = indepTargetFun φ k x := rfl

theorem indepStart_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (indepGraph φ hk) (indepStart φ k) := by
  rintro ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · right; change (indepStart φ k).val _ ∈ indepList φ k _
    cases s
    · simp only [indepStart_apply, indepStartFun, indepList]; cases firstOcc φ v pol <;> simp [vVar]
    · simp [indepStart_apply, indepStartFun, indepList, vVar]
  · right; change (indepStart φ k).val _ ∈ indepList φ k _
    cases r <;> simp only [indepStart_apply, indepStartFun, indepList]
    · simp [vSp]
    · cases nextInChain φ (c, j) <;> simp [vSp]
    · simp [vSp]
    · simp [vSp]
    · simp [vSp]
    · simp [vSp]
  · right; change (indepStart φ k).val _ ∈ indepList φ k _
    cases isY <;> simp [indepStart_apply, indepStartFun, indepList, vCl]
  · right; change (indepStart φ k).val _ ∈ indepList φ k _
    cases f
    · simp only [indepStart_apply, indepStartFun, indepList]; split_ifs <;> simp [vPadB]
    · simp [indepStart_apply, indepStartFun, indepList, vPadA]

theorem indepTarget_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (indepGraph φ hk) (indepTarget φ k) := by
  rintro ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨u, i, f⟩)
  · right; change (indepTarget φ k).val _ ∈ indepList φ k _
    cases s
    · simp only [indepTarget_apply, indepTargetFun, indepList]; cases firstOcc φ v pol <;> simp [vVar]
    · simp [indepTarget_apply, indepTargetFun, indepList, vVar]
  · right; change (indepTarget φ k).val _ ∈ indepList φ k _
    cases r <;> simp only [indepTarget_apply, indepTargetFun, indepList]
    · simp [vSp]
    · cases nextInChain φ (c, j) <;> simp [vSp]
    · simp [vSp]
    · simp [vSp]
    · simp [vSp]
    · simp [vSp]
  · right; change (indepTarget φ k).val _ ∈ indepList φ k _
    cases isY <;> simp [indepTarget_apply, indepTargetFun, indepList, vCl]
  · right; change (indepTarget φ k).val _ ∈ indepList φ k _
    cases f
    · simp only [indepTarget_apply, indepTargetFun, indepList]; split_ifs <;> simp [vPadB]
    · simp [indepTarget_apply, indepTargetFun, indepList, vPadA]

theorem indepTarget_rank_le_two (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepProfile φ hk).rank u ((indepTarget φ k).val u) ≤ 2 := by
  have hmem : (indepTarget φ k).val u ∈ indepList φ k u := by
    rcases indepTarget_isAcceptable φ hk u with hself | hadj
    · exfalso; rcases u with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨w, i, f⟩)
      · simp [indepTargetFun, vVar] at hself
      · cases r <;> simp [indepTargetFun, vSp] at hself
      · cases isY <;> simp [indepTargetFun, vCl] at hself
      · simp [indepTargetFun] at hself
    · exact hadj
  rw [rank_eq_idxOfDec_add_one φ hk hmem]
  rcases u with ((⟨v, pol, s⟩ | (⟨c, j, r⟩ | ⟨c, isY, j⟩)) | ⟨w, i, f⟩)
  · cases s
    · simp only [indepTarget_apply, indepTargetFun, indepList]
      cases firstOcc φ v pol <;> simp [idxOfDec]
    · simp [indepTargetFun, indepList, idxOfDec]
  · cases r
    · simp only [indepTarget_apply, indepTargetFun, indepList, List.cons_append, idxOfDec]
      split_ifs <;> omega
    · simp only [indepTarget_apply, indepTargetFun, indepList]
      cases nextInChain φ (c, j) <;> simp [idxOfDec]
    · simp only [indepTarget_apply, indepTargetFun, indepList, List.append_assoc]
      rw [idxOfDec_append_right (not_mem_padRange_inl k _ 0 1 _)]
      have hlen : (padRange k (.inr (.inl (c, j, .v2)) : CoreV φ) 0 1).length = 1 := by
        rw [padRange_length k _ (lo := 0) (hi := 1) (by omega) (by omega)]
      simp [hlen, idxOfDec]
    · simp [indepTargetFun, indepList, idxOfDec]
    · simp [indepTargetFun, indepList, idxOfDec]
    · simp [indepTargetFun, indepList, idxOfDec]
  · cases isY
    · simp only [indepTarget_apply, indepTargetFun, indepList, List.cons_append, idxOfDec]
      split_ifs <;> omega
    · simp [indepTargetFun, indepList, idxOfDec]
  · cases f
    · simp only [indepTarget_apply, indepTargetFun, indepList]
      split_ifs <;> simp [idxOfDec]
    · simp [indepTargetFun, indepList, idxOfDec]

/-- Target matching `μ*` is `k`-stable for every `φ` and `k ≥ 2`. -/
theorem indepTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (indepGraph φ hk) (indepProfile φ hk).rank k (indepTarget φ k) := by
  refine ⟨indepTarget_isAcceptable φ hk, ?_⟩
  intro u v ⟨hadj, _, hu, _⟩
  have hle := indepTarget_rank_le_two φ hk u
  have hpos := (indepProfile φ hk).rank_pos u v hadj
  omega

private theorem idxOfDec_shape3_last {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ)
    {a b : CoreV φ} (hab : b ≠ a) :
    idxOfDec (Sum.inl b : IndepV φ k) ([Sum.inl a] ++ padRange k u 0 (k - 1) ++ [Sum.inl b]) = k := by
  rw [idxOfDec_append_right]
  · simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
    rw [padRange_length k u (lo := 0) (hi := k - 1) (by omega) (by omega)]; omega
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨by intro h; exact hab (Sum.inl.inj h), not_mem_padRange_inl k u 0 (k - 1) b⟩

private theorem idxOfDec_shape5_mid {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ)
    {a b c : CoreV φ} (hba : b ≠ a) :
    idxOfDec (Sum.inl b : IndepV φ k)
      ([Sum.inl a] ++ padRange k u 0 (k - 1) ++ [Sum.inl b] ++
        padRange k u (k - 1) (2 * k - 3) ++ [Sum.inl c]) = k := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [idxOfDec_append_right (by simp [hba])]
  rw [idxOfDec_append_right (not_mem_padRange_inl k u 0 (k - 1) b)]
  simp only [List.length_singleton, List.singleton_append, idxOfDec, ite_true]
  rw [padRange_length k u (lo := 0) (hi := k - 1) (by omega) (by omega)]; omega

private theorem idxOfDec_shape5_last {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ)
    {a b c : CoreV φ} (hca : c ≠ a) (hcb : c ≠ b) :
    idxOfDec (Sum.inl c : IndepV φ k)
      ([Sum.inl a] ++ padRange k u 0 (k - 1) ++ [Sum.inl b] ++
        padRange k u (k - 1) (2 * k - 3) ++ [Sum.inl c]) = 2 * k - 1 := by
  rw [idxOfDec_append_right]
  · simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
    rw [padRange_length k u (lo := 0) (hi := k - 1) (by omega) (by omega),
        padRange_length k u (lo := k - 1) (hi := 2 * k - 3) (by omega) (by omega)]; omega
  · simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨⟨by intro h; exact hca (Sum.inl.inj h),
      not_mem_padRange_inl k u 0 (k - 1) c⟩,
      by intro h; exact hcb (Sum.inl.inj h)⟩,
      not_mem_padRange_inl k u (k - 1) (2 * k - 3) c⟩

private theorem idxOfDec_shapeV0_last {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ)
    {a b c : CoreV φ} (hca : c ≠ a) (hcb : c ≠ b) :
    idxOfDec (Sum.inl c : IndepV φ k)
      ([Sum.inl a, Sum.inl b] ++ padRange k u 0 (k - 2) ++ [Sum.inl c]) = k := by
  rw [idxOfDec_append_right]
  · simp only [List.length_append, List.length_cons, List.length_nil, idxOfDec, ite_true]
    rw [padRange_length k u (lo := 0) (hi := k - 2) (by omega) (by omega)]; omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨by intro h; exact hca (Sum.inl.inj h), by intro h; exact hcb (Sum.inl.inj h)⟩,
      not_mem_padRange_inl k u 0 (k - 2) c⟩

theorem rank_padA_padB (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ) (i : Fin (2 * k - 3)) :
    (indepProfile φ hk).rank (vPadA u i) (vPadB u i) = 1 := by
  have hm : (vPadB u i : IndepV φ k) ∈ indepList φ k (vPadA u i) := by
    simp only [indepList]; split_ifs <;> simp
  rw [rank_eq_idxOfDec_add_one φ hk hm]; simp only [indepList]
  split_ifs <;> simp [idxOfDec]

theorem rank_padB_padA (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : CoreV φ) (i : Fin (2 * k - 3)) :
    (indepProfile φ hk).rank (vPadB u i) (vPadA u i) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [indepList])]
  simp [indepList, idxOfDec]

theorem rank_var_own (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : Fin φ.numVars) (pol s : Bool) :
    (indepProfile φ hk).rank (vVar v pol s) (vVar v pol (!s)) = 1 := by
  have hm : (vVar v pol (!s) : IndepV φ k) ∈ indepList φ k (vVar v pol s) := by
    cases s
    · simp only [vVar, indepList]; cases firstOcc φ v pol <;> simp
    · simp [vVar, indepList]
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  cases s
  · simp only [vVar, indepList]; cases firstOcc φ v pol <;> simp [idxOfDec]
  · simp [vVar, indepList, idxOfDec]

theorem rank_varF_sp (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {v : Fin φ.numVars} {pol : Bool}
    {c : Fin φ.clauses.length} {j : Fin 3} (hfo : firstOcc φ v pol = some (c, j)) :
    (indepProfile φ hk).rank (vVar v pol false) (vSp c j .v0) = k + 1 := by
  have hm : (vSp c j .v0 : IndepV φ k) ∈ indepList φ k (vVar v pol false) := by
    simp [vVar, indepList, hfo]
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vVar, vSp, indepList, hfo]
  rw [idxOfDec_shape5_mid hk _ (by simp)]

theorem rank_varF_opp (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : Fin φ.numVars) (pol : Bool) :
    (indepProfile φ hk).rank (vVar v pol false) (vVar v (!pol) true) =
      match firstOcc φ v pol with | some _ => 2 * k | none => k + 1 := by
  have hm : (vVar v (!pol) true : IndepV φ k) ∈ indepList φ k (vVar v pol false) := by
    simp only [vVar, indepList]; cases firstOcc φ v pol <;> simp
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vVar, indepList]
  cases firstOcc φ v pol with
  | some p =>
      rw [idxOfDec_shape5_last hk _ (by simp) (by simp)]; exact Nat.sub_add_cancel (by omega)
  | none =>
      rw [idxOfDec_shape3_last hk _ (by simp)]

theorem rank_varT_opp (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : Fin φ.numVars) (pol : Bool) :
    (indepProfile φ hk).rank (vVar v pol true) (vVar v (!pol) false) = k + 1 := by
  have hm : (vVar v (!pol) false : IndepV φ k) ∈ indepList φ k (vVar v pol true) := by
    simp [vVar, indepList]
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vVar, indepList]
  rw [idxOfDec_shape3_last hk _ (by simp)]

theorem rank_sp_v0_inp (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v0) (spInput φ k c j) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp [vSp, indepList, idxOfDec]

theorem rank_sp_v0_v5 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v0) (vSp c j .v5) = 2 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  have hne : spInput φ k c j ≠ vSp c j .v5 := by
    unfold spInput; cases prevInChain φ (c, j) <;> simp [vVar, vSp]
  simp [vSp, indepList, idxOfDec, hne]

theorem rank_sp_v0_v1 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v0) (vSp c j .v1) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList]
  unfold spInput
  cases hp : prevInChain φ (c, j) with
  | none =>
      rw [idxOfDec_shapeV0_last hk _ (by simp) (by simp)]
  | some p =>
      have hne : p ≠ (c, j) := prevInChain_ne φ hp
      have hne1 : (Sum.inr (Sum.inl (c, j, SpRole.v1)) : CoreV φ) ≠
          Sum.inr (Sum.inl (p.1, p.2, SpRole.v1)) := by
        intro h; exact hne (Prod.ext (by injection h with h; injection h with h; exact (Prod.mk.inj h).1.symm)
          (by injection h with h; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm))
      rw [idxOfDec_shapeV0_last hk _ hne1 (by simp)]

theorem rank_sp_v1_v2 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v1) (vSp c j .v2) = 1 := by
  have hm : (vSp c j .v2 : IndepV φ k) ∈ indepList φ k (vSp c j .v1) := by
    simp only [vSp, indepList]; cases nextInChain φ (c, j) <;> simp
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vSp, indepList]; cases nextInChain φ (c, j) <;> simp [idxOfDec]

theorem rank_sp_v1_next (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {c c' : Fin φ.clauses.length}
    {j j' : Fin 3} (hnx : nextInChain φ (c, j) = some (c', j')) :
    (indepProfile φ hk).rank (vSp c j .v1) (vSp c' j' .v0) = k + 1 := by
  have hm : (vSp c' j' .v0 : IndepV φ k) ∈ indepList φ k (vSp c j .v1) := by
    simp [vSp, indepList, hnx]
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vSp, indepList, hnx]
  rw [idxOfDec_shape5_mid hk _ (by simp)]

theorem rank_sp_v1_v0 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v1) (vSp c j .v0) =
      match nextInChain φ (c, j) with | some _ => 2 * k | none => k + 1 := by
  have hm : (vSp c j .v0 : IndepV φ k) ∈ indepList φ k (vSp c j .v1) := by
    simp only [vSp, indepList]; cases nextInChain φ (c, j) <;> simp
  rw [rank_eq_idxOfDec_add_one φ hk hm]
  simp only [vSp, indepList]
  cases hnx : nextInChain φ (c, j) with
  | some p =>
      have hne : p ≠ (c, j) := nextInChain_ne φ hnx
      have hcb : (Sum.inr (Sum.inl (c, j, SpRole.v0)) : CoreV φ) ≠
          Sum.inr (Sum.inl (p.1, p.2, SpRole.v0)) := by
        intro h; exact hne (Prod.ext (by injection h with h; injection h with h; exact (Prod.mk.inj h).1.symm)
          (by injection h with h; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm))
      rw [idxOfDec_shape5_last hk _ (by simp) hcb]; exact Nat.sub_add_cancel (by omega)
  | none =>
      rw [idxOfDec_shape3_last hk _ (by simp)]

theorem rank_sp_v2_v1 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v2) (vSp c j .v1) = 2 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList, List.append_assoc]
  rw [idxOfDec_append_right (not_mem_padRange_inl k _ 0 1 _)]
  rw [padRange_length k _ (lo := 0) (hi := 1) (by omega) (by omega)]
  simp [idxOfDec]

theorem rank_sp_v2_v3 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v2) (vSp c j .v3) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList]
  rw [idxOfDec_append_right]
  · simp only [List.length_append, List.length_singleton, idxOfDec, ite_true]
    rw [padRange_length k _ (lo := 0) (hi := 1) (by omega) (by omega),
        padRange_length k _ (lo := 1) (hi := k - 1) (by omega) (by omega)]; omega
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨not_mem_padRange_inl k _ 0 1 _, by simp⟩, not_mem_padRange_inl k _ 1 (k - 1) _⟩

theorem rank_sp_v3_v4 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v3) (vSp c j .v4) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp [vSp, indepList, idxOfDec]

theorem rank_sp_v3_v2 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v3) (vSp c j .v2) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList]
  rw [idxOfDec_shape3_last hk _ (by simp)]

theorem rank_sp_v4_v3 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v4) (vSp c j .v3) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp [vSp, indepList, idxOfDec]

theorem rank_sp_v4_clX (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v4) (vCl c false j) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, vCl, indepList]
  rw [idxOfDec_shape5_mid hk _ (by simp)]

theorem rank_sp_v4_v5 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v4) (vSp c j .v5) = 2 * k := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList]
  rw [idxOfDec_shape5_last hk _ (by simp) (by simp)]; omega

theorem rank_sp_v5_v0 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v5) (vSp c j .v0) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp [vSp, indepList, idxOfDec]

theorem rank_sp_v5_v4 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vSp c j .v5) (vSp c j .v4) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vSp, indepList])]
  simp only [vSp, indepList]
  rw [idxOfDec_shape3_last hk _ (by simp)]

theorem rank_clX_v4 (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vCl c false j) (vSp c j .v4) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vCl, indepList])]
  simp [vCl, indepList, idxOfDec]

theorem rank_clX_next (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vCl c false j) (vCl c true (next3 j)) = 2 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vCl, indepList])]
  simp [vCl, vSp, indepList, idxOfDec]

theorem rank_clX_own (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vCl c false j) (vCl c true j) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vCl, indepList])]
  simp only [vCl, vSp, indepList]
  have hne : (Sum.inr (Sum.inr (c, true, j)) : CoreV φ) ≠
      Sum.inr (Sum.inr (c, true, next3 j)) := by
    intro h; exact next3_ne j (by injection h with h; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
  rw [idxOfDec_shapeV0_last hk _ (by simp) hne]

theorem rank_clY_prev (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vCl c true j) (vCl c false (prev3 j)) = 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vCl, indepList])]
  simp [vCl, indepList, idxOfDec]

theorem rank_clY_own (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (indepProfile φ hk).rank (vCl c true j) (vCl c false j) = k + 1 := by
  rw [rank_eq_idxOfDec_add_one φ hk (by simp [vCl, indepList])]
  simp only [vCl, indepList]
  have hne : (Sum.inr (Sum.inr (c, false, j)) : CoreV φ) ≠
      Sum.inr (Sum.inr (c, false, prev3 j)) := by
    intro h; exact prev3_ne j (by injection h with h; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
  rw [idxOfDec_shape3_last hk _ hne]

end Roommates.Convergence.ReachTargetIndep2k
