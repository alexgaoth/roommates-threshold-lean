import Complexity.NPComplete
import Convergence.ReachTargetBip2kDyn

/-!
# Target Reachability to a Given `k`-Stable Matching in Bipartite Graphs of Degree `≤ 2k`
(NP-Hardness via 3-SAT for Every Fixed `k ≥ 2`)

For every integer `k ≥ 2` and every 3-CNF formula `φ : Roommates.Complexity.Formula`, this module
constructs a bipartite incomplete-list instance `(bip2kGraph φ hk, bip2kProfile φ hk)` on
`Bip2kV φ k = LiftV (formulaToInst φ) k` with:
- an explicit 2-coloring `bip2kColor φ k : Bip2kV φ k → Bool` (`bip2kGraph_bipartite`),
- exact vertex count `(4 * k - 3) * (28 * φ.clauses.length)` (`140 * m` for `k = 2`),
- maximum degree at most `2 * k` (`≤ 4` for `k = 2`),
- an acceptable start matching `bip2kStart φ k` (`bip2kStart_isAcceptable`), and
- an acceptable target matching `bip2kTarget φ k` that is `k`-stable for every `φ` and `k ≥ 2`
  (`bip2kTarget_isKStable`; every vertex outside `{x1, x2}` receives its rank-1 partner),

and proves:

  `KReachable (bip2kGraph φ hk) (bip2kProfile φ hk).rank k (bip2kStart φ k) (bip2kTarget φ k)
    ↔ φ.Satisfiable`

The reduction splits every variable uniformly into one copy per literal occurrence (`3m` variable
gadgets) linked by directed implication 2-clauses (`3m` cycle clauses plus `m` original clauses,
giving `28m` core vertices), and uses the bipartite pad-pair lifting and reachability equivalence
from `Convergence.ReachTargetBip2kCore` and `Convergence.ReachTargetBip2kDyn`.

Facts not formalized in Lean:
1. Deciding satisfiability of a 3-CNF formula (`Formula.Satisfiable`) is NP-complete (Cook 1971;
   Karp 1972).
2. For each fixed (or unary) `k ≥ 2`, the bipartite degree-`2k` graph, strict preference profile,
   start matching `μ₀`, and target matching `μ` are constructed in polynomial time in
   `φ.clauses.length` (linear size `(4k - 3) * 28m`).
3. Because `Convergence.ReachDeg2kShort.kReachable_short_of_degree_le_two_mul` proves that every
   reachable matching at maximum degree at most `2 * k` (`1 ≤ k`) is reached within `n ^ 3` moves
   and move validity is verifiable in polynomial time, bipartite target reachability at maximum
   degree at most `2 * k` belongs to NP; combined with this reduction, it is NP-complete for each
   fixed (or unary) `k ≥ 2`.
4. For `k = 1` (ordinary blocking pairs) the same question, on bipartite graphs with strict
   incomplete lists, is NP-complete (Hoefer and Wagner, WINE 2014, arXiv:1409.4304, Section 2.2,
   Theorem 3, case 5; the HTML form of the preprint numbers it Theorem 2.3; journal form:
   Hoefer, Vaz and Wagner, Artificial Intelligence 262, 2018); the degrees of the instance of
   that proof are not bounded. The two gadgets of this module follow that proof: a variable
   gadget of four vertices (crossed in the start, parallel in the target) and a clause gadget
   on a 4-cycle (its two perfect matchings are the start and the target). The changes are the
   pad vertices (for the gap `k`) and one copy of a variable for each literal place, with
   linking clause gadgets (for the degree bound `2 * k`). So this module does not show that
   `k ≥ 2` is harder than `k = 1`. By contrast, reaching some `1`-stable matching from any
   acceptable start on a bipartite graph takes at most `n ^ 2 / 2` moves (Ackermann et al. 2011;
   `Convergence.BipartiteShort`).

Scope and limits:
- Covers target reachability to a given `k`-stable matching `μ` from a given acceptable start
  `μ₀` (`KReachable G p.rank k μ₀ μ`), not existential reachability to some `k`-stable matching:
  on any bipartite graph (`k ≥ 1`), some `k`-stable matching is reached within `n ^ 2 / 2` moves
  (`Convergence.BipartiteShort`), and from `bip2kStart φ k` another `k`-stable matching (all
  variable gadgets parallel, all clauses left in their initial matching) is reached in `6m` moves
  (`m = φ.clauses.length`; verified computationally on tested instances, not a Lean theorem here).
- Contrasts with `Convergence.ReachTargetBip`, which proves QBF-equivalence (PSPACE-hardness) for
  bipartite target reachability at maximum degree at most `2 * k + 1` (`≤ 5` for `k = 2`).
- Applies to each fixed (or unary) `k ≥ 2`; `k` encoded in binary is not covered.
- Maximum degree below `2 * k` is not treated in this module.
-/

namespace Roommates.Convergence.ReachTargetBip2k

open Roommates
open Roommates.Convergence
open Roommates.Complexity

section CycleHelper

variable {α : Type*} [DecidableEq α]

private theorem idxOfDec_getElem_of_nodup :
    ∀ {l : List α}, l.Nodup → ∀ {i : ℕ} (hi : i < l.length),
      idxOfDec (l[i]'hi) l = i
  | [], _, _, hi => by simp at hi
  | x :: xs, hnd, 0, _ => by simp [idxOfDec]
  | x :: xs, hnd, i + 1, hi => by
      rw [List.nodup_cons] at hnd
      have hne : x ≠ xs[i]'(by simpa using hi) := fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp only [List.getElem_cons_succ, idxOfDec, if_neg hne]
      rw [idxOfDec_getElem_of_nodup hnd.2]

private def listNext (l : List α) (x : α) : α :=
  if h : 0 < l.length then
    l[(idxOfDec x l + 1) % l.length]'(Nat.mod_lt _ h)
  else x

private def listPrev (l : List α) (x : α) : α :=
  if h : 0 < l.length then
    l[(idxOfDec x l + (l.length - 1)) % l.length]'(Nat.mod_lt _ h)
  else x

private theorem listNext_mem {l : List α} {x : α} (hx : x ∈ l) : listNext l x ∈ l := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  simp only [listNext, dif_pos hpos]
  exact List.getElem_mem _

private theorem listPrev_mem {l : List α} {x : α} (hx : x ∈ l) : listPrev l x ∈ l := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  simp only [listPrev, dif_pos hpos]
  exact List.getElem_mem _

private theorem listPrev_listNext {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l) :
    listPrev l (listNext l x) = x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hlt : idxOfDec x l < l.length := idxOfDec_lt_length_of_mem hx
  simp only [listNext, listPrev, dif_pos hpos]
  simp only [idxOfDec_getElem_of_nodup hnd]
  have hidx : ((idxOfDec x l + 1) % l.length + (l.length - 1)) % l.length = idxOfDec x l := by
    rw [Nat.mod_add_mod]
    have heq : idxOfDec x l + 1 + (l.length - 1) = idxOfDec x l + l.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  simp only [hidx]
  exact getElem_idxOfDec hx

private theorem listNext_listPrev {l : List α} (hnd : l.Nodup) {x : α} (hx : x ∈ l) :
    listNext l (listPrev l x) = x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hlt : idxOfDec x l < l.length := idxOfDec_lt_length_of_mem hx
  simp only [listNext, listPrev, dif_pos hpos]
  simp only [idxOfDec_getElem_of_nodup hnd]
  have hidx : ((idxOfDec x l + (l.length - 1)) % l.length + 1) % l.length = idxOfDec x l := by
    rw [Nat.mod_add_mod]
    have heq : idxOfDec x l + (l.length - 1) + 1 = idxOfDec x l + l.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  simp only [hidx]
  exact getElem_idxOfDec hx

private theorem list_cycle_true {l : List α} (hnd : l.Nodup) (f : α → Bool)
    (hstep : ∀ y ∈ l, f y = true → f (listNext l y) = true)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hfx : f x = true) : f y = true := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hwalk : ∀ t : ℕ, f (l[(idxOfDec x l + t) % l.length]'(Nat.mod_lt _ hpos)) = true := by
    intro t
    induction t with
    | zero =>
      have h0 : (idxOfDec x l + 0) % l.length = idxOfDec x l := by
        simpa using Nat.mod_eq_of_lt (idxOfDec_lt_length_of_mem hx)
      simp only [h0, getElem_idxOfDec hx, hfx]
    | succ t ih =>
      have hcur_mem : l[(idxOfDec x l + t) % l.length]'(Nat.mod_lt _ hpos) ∈ l := List.getElem_mem _
      have hnxt := hstep _ hcur_mem ih
      simp only [listNext, dif_pos hpos, idxOfDec_getElem_of_nodup hnd] at hnxt
      have hmod : ((idxOfDec x l + t) % l.length + 1) % l.length =
          (idxOfDec x l + (t + 1)) % l.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa only [hmod] using hnxt
  have hy_lt : idxOfDec y l < l.length := idxOfDec_lt_length_of_mem hy
  have hx_lt : idxOfDec x l < l.length := idxOfDec_lt_length_of_mem hx
  let t := idxOfDec y l + l.length - idxOfDec x l
  have hhit : (idxOfDec x l + t) % l.length = idxOfDec y l := by
    have heq : idxOfDec x l + t = idxOfDec y l + l.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy_lt]
  have hres := hwalk t
  simpa only [hhit, getElem_idxOfDec hy] using hres

end CycleHelper

section FormulaToInst

variable (φ : Formula)

/-- All clause occurrences `(c, j)` of original variable `v`, in deterministic duplicate-free order. -/
def varOccs (v : Fin φ.numVars) : List (Fin φ.clauses.length × Fin 3) :=
  (allOccs φ).filter fun o => decide ((φ.clauses[o.1] o.2).1 = v)

private theorem mem_varOccs (v : Fin φ.numVars) (o : Fin φ.clauses.length × Fin 3) :
    o ∈ varOccs φ v ↔ (φ.clauses[o.1] o.2).1 = v := by
  simp [varOccs, mem_allOccs]

private theorem nodup_varOccs (v : Fin φ.numVars) : (varOccs φ v).Nodup :=
  (nodup_allOccs φ).filter _

/-- Next occurrence of the same original variable in cyclic order. -/
def nextOcc (o : Fin φ.clauses.length × Fin 3) : Fin φ.clauses.length × Fin 3 :=
  listNext (varOccs φ (φ.clauses[o.1] o.2).1) o

/-- Previous occurrence of the same original variable in cyclic order. -/
def prevOcc (o : Fin φ.clauses.length × Fin 3) : Fin φ.clauses.length × Fin 3 :=
  listPrev (varOccs φ (φ.clauses[o.1] o.2).1) o

private theorem nextOcc_var (o : Fin φ.clauses.length × Fin 3) :
    (φ.clauses[(nextOcc φ o).1] (nextOcc φ o).2).1 = (φ.clauses[o.1] o.2).1 := by
  have hmem : nextOcc φ o ∈ varOccs φ (φ.clauses[o.1] o.2).1 :=
    listNext_mem ((mem_varOccs φ _ o).2 rfl)
  exact (mem_varOccs φ _ _).1 hmem

private theorem prevOcc_var (o : Fin φ.clauses.length × Fin 3) :
    (φ.clauses[(prevOcc φ o).1] (prevOcc φ o).2).1 = (φ.clauses[o.1] o.2).1 := by
  have hmem : prevOcc φ o ∈ varOccs φ (φ.clauses[o.1] o.2).1 :=
    listPrev_mem ((mem_varOccs φ _ o).2 rfl)
  exact (mem_varOccs φ _ _).1 hmem

private theorem prevOcc_nextOcc (o : Fin φ.clauses.length × Fin 3) :
    prevOcc φ (nextOcc φ o) = o := by
  unfold prevOcc; rw [nextOcc_var φ o]
  exact listPrev_listNext (nodup_varOccs φ _) ((mem_varOccs φ _ o).2 rfl)

private theorem nextOcc_prevOcc (o : Fin φ.clauses.length × Fin 3) :
    nextOcc φ (prevOcc φ o) = o := by
  unfold nextOcc; rw [prevOcc_var φ o]
  exact listNext_listPrev (nodup_varOccs φ _) ((mem_varOccs φ _ o).2 rfl)

/-- Polarity of the literal at occurrence `o`. -/
def occPol (o : Fin φ.clauses.length × Fin 3) : Bool := (φ.clauses[o.1] o.2).2

/-- Bipartition color of the unused port of occurrence `o` (opposite to `occPol φ o`). -/
def freeSide (o : Fin φ.clauses.length × Fin 3) : Bool := !(occPol φ o)

/-- Majority among the three `freeSide` colors of clause `c`. -/
def majSide (c : Fin φ.clauses.length) : Bool :=
  let s0 := freeSide φ (c, 0)
  let s1 := freeSide φ (c, 1)
  let s2 := freeSide φ (c, 2)
  (s0 && s1) || (s0 && s2) || (s1 && s2)

private theorem minority_unique (c : Fin φ.clauses.length) {j₁ j₂ : Fin 3}
    (h1 : freeSide φ (c, j₁) ≠ majSide φ c) (h2 : freeSide φ (c, j₂) ≠ majSide φ c) :
    j₁ = j₂ := by
  have hm : ∀ b0 b1 b2 : Bool,
      let maj := (b0 && b1) || (b0 && b2) || (b1 && b2)
      (b0 ≠ maj → b1 ≠ maj → False) ∧
      (b0 ≠ maj → b2 ≠ maj → False) ∧
      (b1 ≠ maj → b2 ≠ maj → False) := by decide
  have h := hm (freeSide φ (c, 0)) (freeSide φ (c, 1)) (freeSide φ (c, 2))
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at h1 h2 ⊢
  · exact absurd h2 (h.1 h1)
  · exact absurd h2 (h.2.1 h1)
  · exact absurd h1 (h.1 h2)
  · exact absurd h2 (h.2.2 h1)
  · exact absurd h1 (h.2.1 h2)
  · exact absurd h1 (h.2.2 h2)

/-- Port assigned to literal `j` of original clause `c`. -/
def origPort (c : Fin φ.clauses.length) (j : Fin 3) : ClPort :=
  if freeSide φ (c, j) = majSide φ c then
    match j with
    | ⟨0, _⟩ => .x1a
    | ⟨1, _⟩ => .x1b
    | ⟨2, _⟩ => .x2a
  else .y1

/-- Inverse of `origPort φ c`: recovers `j : Fin 3` from `pt : ClPort`. -/
def origSlot (c : Fin φ.clauses.length) : ClPort → Option (Fin 3)
  | .x1a => if freeSide φ (c, 0) = majSide φ c then some 0 else none
  | .x1b => if freeSide φ (c, 1) = majSide φ c then some 1 else none
  | .x2a => if freeSide φ (c, 2) = majSide φ c then some 2 else none
  | .y1 =>
      if freeSide φ (c, 0) ≠ majSide φ c then some 0
      else if freeSide φ (c, 1) ≠ majSide φ c then some 1
      else if freeSide φ (c, 2) ≠ majSide φ c then some 2
      else none
  | .x2b => none
  | .y2 => none

private theorem origSlot_eq_some_iff (c : Fin φ.clauses.length) (pt : ClPort) (j : Fin 3) :
    origSlot φ c pt = some j ↔ origPort φ c j = pt := by
  fin_cases j <;> cases pt <;> dsimp only [origSlot, origPort]
  all_goals
    split_ifs <;> simp_all
  · exact absurd (minority_unique φ c (j₁ := 0) (j₂ := 1) ‹_› ‹_›) (by decide)
  · exact absurd (minority_unique φ c (j₁ := 0) (j₂ := 2) ‹_› ‹_›) (by decide)
  · exact absurd (minority_unique φ c (j₁ := 1) (j₂ := 2) ‹_› ‹_›) (by decide)

private theorem origPort_side (c : Fin φ.clauses.length) (j : Fin 3) :
    freeSide φ (c, j) ≠ clRoleSide (!(majSide φ c)) (origPort φ c j).role := by
  unfold origPort
  split_ifs with hmaj
  · fin_cases j <;> simp only [ClPort.role, clRoleSide, hmaj] <;> cases majSide φ c <;> decide
  · simp only [ClPort.role, clRoleSide, Bool.not_not]
    exact hmaj

/-- Convert any 3-CNF `Formula` into a bounded-occurrence `Inst2P2N` instance. -/
def formulaToInst : Inst2P2N where
  Var := Fin φ.clauses.length × Fin 3
  Cl := Fin φ.clauses.length ⊕ (Fin φ.clauses.length × Fin 3)
  clFlip
    | .inl c => !(majSide φ c)
    | .inr _ => false
  portTo
    | (o, false, false) => some (.inr o, .y1)
    | (o, true, true) => some (.inr (prevOcc φ o), .x1a)
    | (o, pol, s) =>
        if pol = occPol φ o then some (.inl o.1, origPort φ o.1 o.2) else none
  slotFrom
    | (.inr o, .y1) => some (o, false, false)
    | (.inr o, .x1a) => some (nextOcc φ o, true, true)
    | (.inr _, _) => none
    | (.inl c, pt) =>
        (origSlot φ c pt).map fun j => ((c, j), occPol φ (c, j), freeSide φ (c, j))
  port_bij := by
    rintro ⟨⟨c, j⟩, pol, s⟩ ⟨cl, pt⟩
    cases pol <;> cases s
    · cases cl with
      | inl c' =>
        simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
          false_and, false_iff, not_exists]
        rintro j' ⟨_, ⟨rfl, rfl⟩, hpol, hs⟩
        simp [freeSide, hpol] at hs
      | inr o =>
        cases pt <;> simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq,
          and_false, and_true]
        all_goals first | exact Iff.rfl | exact eq_comm
    · cases cl with
      | inl c' =>
        simp only [Option.map_eq_some_iff, origSlot_eq_some_iff]
        constructor
        · intro h; split_ifs at h with hpol
          · cases h; refine ⟨j, rfl, Prod.ext rfl (Prod.ext hpol.symm ?_)⟩
            simp [freeSide, ← hpol]
        · rintro ⟨j', hpt, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, hpol, _⟩
          simp [hpol, hpt]
      | inr o =>
        cases pt <;> dsimp only <;> (split_ifs <;> simp)
    · cases cl with
      | inl c' =>
        simp only [Option.map_eq_some_iff, origSlot_eq_some_iff]
        constructor
        · intro h; split_ifs at h with hpol
          · cases h; refine ⟨j, rfl, Prod.ext rfl (Prod.ext hpol.symm ?_)⟩
            simp [freeSide, ← hpol]
        · rintro ⟨j', hpt, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, hpol, _⟩
          simp [hpol, hpt]
      | inr o =>
        cases pt <;> dsimp only <;> (split_ifs <;> simp)
    · cases cl with
      | inl c' =>
        simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
          false_and, false_iff, not_exists]
        rintro j' ⟨_, ⟨rfl, rfl⟩, hpol, hs⟩
        simp [freeSide, hpol] at hs
      | inr o =>
        cases pt <;> simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq,
          and_false, and_true]
        all_goals first | exact Iff.rfl |
          exact ⟨fun h => by rw [← h, nextOcc_prevOcc], fun h => by rw [← h, prevOcc_nextOcc]⟩
  port_side := by
    intro ⟨c, j⟩ pol s cl pt hpt
    cases pol <;> cases s
    · simp at hpt; rcases hpt with ⟨rfl, rfl⟩; simp [ClPort.role, clRoleSide]
    · dsimp only at hpt; split_ifs at hpt with hpol
      · cases hpt; simpa [freeSide, ← hpol] using origPort_side φ c j
    · dsimp only at hpt; split_ifs at hpt with hpol
      · cases hpt; simpa [freeSide, ← hpol] using origPort_side φ c j
    · simp at hpt; rcases hpt with ⟨rfl, rfl⟩; simp [ClPort.role, clRoleSide]

theorem formulaToInst_sat_iff : (formulaToInst φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨β, hβ⟩
    have hstep : ∀ o : Fin φ.clauses.length × Fin 3,
        β o = true → β (nextOcc φ o) = true := by
      intro o hbo
      rcases hβ (.inr o) with ⟨o', pol', ⟨s', pt', hpt⟩, hval⟩
      cases pol' <;> cases s'
      · simp [formulaToInst] at hpt
        rcases hpt with ⟨rfl, _⟩; rw [hbo] at hval; cases hval
      · simp only [formulaToInst] at hpt; split_ifs at hpt; simp at hpt
      · simp only [formulaToInst] at hpt; split_ifs at hpt; simp at hpt
      · simp [formulaToInst] at hpt
        rcases hpt with ⟨hprev, _⟩
        have ho' : o' = nextOcc φ o := by rw [← hprev, nextOcc_prevOcc]
        rw [ho'] at hval; exact hval
    have hconst : ∀ o₁ o₂ : Fin φ.clauses.length × Fin 3,
        (φ.clauses[o₁.1] o₁.2).1 = (φ.clauses[o₂.1] o₂.2).1 → β o₁ = β o₂ := by
      intro o₁ o₂ hv
      have h12 : β o₁ = true → β o₂ = true := fun h =>
        list_cycle_true (nodup_varOccs φ (φ.clauses[o₁.1] o₁.2).1) β
          (fun y hy => by
            have hy_v : (φ.clauses[y.1] y.2).1 = (φ.clauses[o₁.1] o₁.2).1 :=
              (mem_varOccs φ _ y).1 hy
            have hs := hstep y; unfold nextOcc at hs; rw [hy_v] at hs; exact hs)
          ((mem_varOccs φ _ o₁).2 rfl) ((mem_varOccs φ _ o₂).2 hv.symm) h
      have h21 : β o₂ = true → β o₁ = true := fun h =>
        list_cycle_true (nodup_varOccs φ (φ.clauses[o₁.1] o₁.2).1) β
          (fun y hy => by
            have hy_v : (φ.clauses[y.1] y.2).1 = (φ.clauses[o₁.1] o₁.2).1 :=
              (mem_varOccs φ _ y).1 hy
            have hs := hstep y; unfold nextOcc at hs; rw [hy_v] at hs; exact hs)
          ((mem_varOccs φ _ o₂).2 hv.symm) ((mem_varOccs φ _ o₁).2 rfl) h
      cases h1 : β o₁ <;> cases h2 : β o₂
      · rfl
      · exact absurd (h21 h2) (by rw [h1]; decide)
      · exact absurd (h12 h1) (by rw [h2]; decide)
      · rfl
    refine ⟨fun v => match varOccs φ v with | [] => false | o :: _ => β o, fun c => ?_⟩
    rcases hβ (.inl c) with ⟨o, pol, ⟨s, pt, hpt⟩, hval⟩
    have ho : o.1 = c ∧ pol = occPol φ o := by
      cases pol <;> cases s
      · simp [formulaToInst] at hpt
      · simp only [formulaToInst] at hpt; split_ifs at hpt with hp
        · simp at hpt; exact ⟨hpt.1, hp⟩
      · simp only [formulaToInst] at hpt; split_ifs at hpt with hp
        · simp at hpt; exact ⟨hpt.1, hp⟩
      · simp [formulaToInst] at hpt
    rcases ho with ⟨rfl, rfl⟩
    refine ⟨o.2, ?_⟩
    have hmem : o ∈ varOccs φ (φ.clauses[o.1] o.2).1 := (mem_varOccs φ _ o).2 rfl
    cases hl : varOccs φ (φ.clauses[o.1] o.2).1 with
    | nil => rw [hl] at hmem; cases hmem
    | cons o₀ os =>
      have ho₀_v : (φ.clauses[o₀.1] o₀.2).1 = (φ.clauses[o.1] o.2).1 :=
        (mem_varOccs φ _ o₀).1 (by rw [hl]; exact List.mem_cons_self)
      dsimp only; rw [hl]; dsimp only; rw [hconst o₀ o ho₀_v]
      exact hval
  · rintro ⟨α, hα⟩
    refine ⟨fun o => α (φ.clauses[o.1] o.2).1, fun cl => ?_⟩
    cases cl with
    | inl c =>
      rcases hα c with ⟨j, hj⟩
      refine ⟨(c, j), occPol φ (c, j), ⟨freeSide φ (c, j), origPort φ c j, ?_⟩, hj⟩
      cases hp : occPol φ (c, j) <;> simp [formulaToInst, freeSide, hp]
    | inr o =>
      cases hv : α (φ.clauses[o.1] o.2).1
      · exact ⟨o, false, ⟨false, .y1, rfl⟩, hv⟩
      · refine ⟨nextOcc φ o, true, ⟨true, .x1a, ?_⟩, ?_⟩
        · simp [formulaToInst, prevOcc_nextOcc]
        · dsimp only; rw [nextOcc_var φ o]; exact hv

end FormulaToInst

/-! ## Public Top-Level Definitions and Theorems -/

/-- Vertex type of the bipartite degree-`≤ 2k` reduction for 3-CNF formula `φ`. -/
abbrev Bip2kV (φ : Formula) (k : ℕ) := LiftV (formulaToInst φ) k

/-- Exact vertex count: `|Bip2kV φ k| = (4 * k - 3) * (28 * φ.clauses.length)`. -/
theorem card_Bip2kV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Bip2kV φ k) = (4 * k - 3) * (28 * φ.clauses.length) := by
  rw [card_liftV (formulaToInst φ) hk]
  have hcl : Fintype.card ClRole = 4 := by decide
  simp only [formulaToInst, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hcl]
  ring

/-- Specialization of `card_Bip2kV_eq` to `k = 2`: exact vertex count `140 * φ.clauses.length`. -/
theorem card_Bip2kV_2_eq (φ : Formula) :
    Fintype.card (Bip2kV φ 2) = 140 * φ.clauses.length := by
  have h := card_Bip2kV_eq φ (k := 2) (by omega)
  omega

/-- The bipartite acceptability graph on `Bip2kV φ k`. -/
def bip2kGraph (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (Bip2kV φ k) :=
  liftGraph (formulaToInst φ) hk

instance bip2kGraph_decidableRel (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    DecidableRel (bip2kGraph φ hk).Adj :=
  liftGraph_decidableRel (formulaToInst φ) hk

/-- Explicit 2-coloring of `bip2kGraph φ hk`. -/
def bip2kColor (φ : Formula) (k : ℕ) : Bip2kV φ k → Bool :=
  liftSide (formulaToInst φ)

theorem bip2kGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : Bip2kV φ k)
    (h : (bip2kGraph φ hk).Adj u v) : bip2kColor φ k u ≠ bip2kColor φ k v :=
  liftGraph_bipartite (formulaToInst φ) hk u v h

theorem bip2kGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : Bip2kV φ k) :
    (bip2kGraph φ hk).degree u ≤ 2 * k :=
  liftGraph_degree_le (formulaToInst φ) hk u

/-- Specialization of `bip2kGraph_degree_le` to `k = 2`: maximum degree at most `4`. -/
theorem bip2kGraph_2_degree_le (φ : Formula) (u : Bip2kV φ 2) :
    (bip2kGraph φ (by omega : 2 ≤ 2)).degree u ≤ 4 :=
  bip2kGraph_degree_le φ (by omega) u

/-- Strict preference profile on `bip2kGraph φ hk`. -/
def bip2kProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (bip2kGraph φ hk) :=
  liftProfile (formulaToInst φ) hk

/-- Acceptable starting matching `μ₀`. -/
def bip2kStart (φ : Formula) (k : ℕ) : Matching (Bip2kV φ k) :=
  startMatching (formulaToInst φ) k

/-- Acceptable `k`-stable target matching `μ*`. -/
def bip2kTarget (φ : Formula) (k : ℕ) : Matching (Bip2kV φ k) :=
  targetMatching (formulaToInst φ) k

theorem bip2kStart_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (bip2kGraph φ hk) (bip2kStart φ k) :=
  startMatching_isAcceptable (formulaToInst φ) hk

theorem bip2kTarget_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (bip2kGraph φ hk) (bip2kTarget φ k) :=
  targetMatching_isAcceptable (formulaToInst φ) hk

theorem bip2kTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bip2kGraph φ hk) (bip2kProfile φ hk).rank k (bip2kTarget φ k) :=
  targetMatching_isKStable (formulaToInst φ) hk

/-- Main theorem (every `k ≥ 2`): on the explicit bipartite graph `bip2kGraph φ hk` of maximum
degree `≤ 2 * k`, the `k`-stable target matching `bip2kTarget φ k` is reachable from
`bip2kStart φ k` via `k`-blocking pairs if and only if `φ` is satisfiable. -/
theorem reach_target_bip2k_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bip2kGraph φ hk) (bip2kProfile φ hk).rank k
      (bip2kStart φ k) (bip2kTarget φ k) ↔ φ.Satisfiable :=
  (core_reach_iff (formulaToInst φ) hk).trans (formulaToInst_sat_iff φ)

/-- Specialization of `reach_target_bip2k_iff` to `k = 2` (bipartite, maximum degree `≤ 4`). -/
theorem reach_target_bip2k_2_iff (φ : Formula) :
    KReachable (bip2kGraph φ (by omega : 2 ≤ 2)) (bip2kProfile φ (by omega : 2 ≤ 2)).rank 2
      (bip2kStart φ 2) (bip2kTarget φ 2) ↔ φ.Satisfiable :=
  reach_target_bip2k_iff φ (by omega)

/-- Existential summary for every `k ≥ 2`: for every 3-CNF formula `φ`, there exist a finite
bipartite graph `G` with explicit 2-coloring `col`, `(4 * k - 3) * (28 * φ.clauses.length)`
vertices, and maximum degree `≤ 2 * k`, a strict preference profile `p` on `G`, an acceptable
start matching `μ₀`, and an acceptable `k`-stable target matching `μ` such that `μ` is reachable
from `μ₀` via `k`-blocking pairs if and only if `φ.Satisfiable`. -/
theorem exists_bipartite_deg2k_reach_target_kStable_iff_3sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = (4 * k - 3) * (28 * φ.clauses.length) ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 2 * k) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank k μ ∧
      (KReachable G p.rank k μ₀ μ ↔ φ.Satisfiable) :=
  ⟨Bip2kV φ k, inferInstance, inferInstance, bip2kGraph φ hk, inferInstance,
    bip2kColor φ k, bip2kProfile φ hk, bip2kStart φ k, bip2kTarget φ k,
    card_Bip2kV_eq φ hk, bip2kGraph_bipartite φ hk, bip2kGraph_degree_le φ hk,
    bip2kStart_isAcceptable φ hk, bip2kTarget_isAcceptable φ hk, bip2kTarget_isKStable φ hk,
    reach_target_bip2k_iff φ hk⟩

/-- Existential summary specialized to `k = 2` (bipartite, maximum degree `≤ 4`, `140 * m` vertices). -/
theorem exists_bipartite_deg4_reach_target_2Stable_iff_3sat (φ : Formula) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = 140 * φ.clauses.length ∧
      (∀ u v : V, G.Adj u v → col u ≠ col v) ∧
      (∀ u : V, G.degree u ≤ 4) ∧
      IsAcceptable G μ₀ ∧
      IsAcceptable G μ ∧
      IsKStable G p.rank 2 μ ∧
      (KReachable G p.rank 2 μ₀ μ ↔ φ.Satisfiable) := by
  have h := exists_bipartite_deg2k_reach_target_kStable_iff_3sat φ (k := 2) (by omega)
  rcases h with ⟨V, hF, hD, G, hR, col, p, μ₀, μ, hcard, hbip, hdeg, ha0, hat, hst, hiff⟩
  exact ⟨V, hF, hD, G, hR, col, p, μ₀, μ, by omega, hbip, hdeg, ha0, hat, hst, hiff⟩

end Roommates.Convergence.ReachTargetBip2k
