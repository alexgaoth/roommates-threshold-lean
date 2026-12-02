import RoommatesEven.Main
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# `(1/4 - ε)N`-Ratio Inapproximability and Linear-Threshold NP-Hardness on `K_N`

For every 3-SAT formula `φ` (with `m = φ.clauses.length`) and every integer `g ≥ 2`,
we construct a complete strict preference profile `inapproxProfile φ hg : CompleteProfile (2 * g + 27 * m)`
on `N = 2g + 27m` agents such that:
* If `φ` is satisfiable, `inapproxProfile φ hg` admits a **2-stable** matching (`K(I) ≤ 2`).
* If `inapproxProfile φ hg` admits a **`g`-stable** matching, then `φ` is satisfiable (so UNSAT implies `K(I) ≥ g + 1`).

Choosing `g = b + 2 + 27 * a * m` for any rational constant `c = a / b ∈ (0, 1/2)` yields
linear-size `N = 2b + 4 + (54a + 27)m` reductions simultaneously establishing:
1. NP-hardness of distinguishing `K(I) ≤ 2` from `K(I) > (a / b) * N` (hence `(1/4 - ε)N`-ratio inapproximability
   under `P ≠ NP`), matching on both sides Irving (1985) / Gusfield & Irving (1989, §4.5) (`K(I) = 1 ∈ P` for all `N`)
   and `stabilityThreshold_le_half` (`K(I) ≤ ⌊(N-1)/2⌋` for `N ≥ 7`, giving a `(N - 1) / 4` value-approximation).
2. NP-hardness of deciding `k`-stability on `K_N` at `k = ⌊(a / b) * N⌋` for every `0 < a / b < 1/2`,
   tight against `always_yes_at_half` (`k = ⌊(N-1)/2⌋` is always YES for `N ≥ 7`).

External facts not formalized in Lean (needed to conclude NP-completeness / NP-hardness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ inapproxProfile φ _` is computable in polynomial time
     (by inspection of the explicit constructive preference lists and linear size `N = 2b + 4 + (54a + 27)m`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(N^2)` time).
-/

namespace Roommates.Complexity.Inapprox

open Roommates
/-! ## Section 1: 3-SAT and Exact `(2, 1)`-CNF Reduction -/

/-- A 3-CNF formula with `numVars` Boolean variables and `clauses.length` 3-literal clauses. -/
structure Formula where
  numVars : ℕ
  clauses : List (Fin 3 → Fin numVars × Bool)

/-- A 3-CNF formula is satisfiable if some truth assignment makes at least one literal true in every clause. -/
def Formula.Satisfiable (φ : Formula) : Prop :=
  ∃ α : Fin φ.numVars → Bool,
    ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2

/-- A literal occurrence `(clause, slot)` of `φ`; these serve as the `3m` variables of the exact `(2, 1)`-CNF. -/
abbrev Occ (φ : Formula) := Fin φ.clauses.length × Fin 3

/-- Source variable referenced at occurrence `y`. -/
def varOf (φ : Formula) (y : Occ φ) : Fin φ.numVars :=
  (φ.clauses[y.1] y.2).1

/-- Source polarity (`true` = positive, `false` = negative) at occurrence `y`. -/
def signOf (φ : Formula) (y : Occ φ) : Bool :=
  (φ.clauses[y.1] y.2).2

/-- All literal occurrences of `φ`, in deterministic duplicate-free order. -/
def allOccs (φ : Formula) : List (Occ φ) :=
  (List.finRange φ.clauses.length).flatMap fun c => (List.finRange 3).map (c, ·)

theorem mem_allOccs (φ : Formula) (y : Occ φ) : y ∈ allOccs φ := by
  unfold allOccs
  rw [List.mem_flatMap]
  exact ⟨y.1, List.mem_finRange _, List.mem_map.mpr ⟨y.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_allOccs (φ : Formula) : (allOccs φ).Nodup := by
  unfold allOccs
  refine List.nodup_flatMap.mpr ⟨fun c _ =>
    (List.nodup_finRange 3).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange φ.clauses.length).imp ?_
  intro c₁ c₂ hne x hx₁ hx₂
  rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
  exact hne (Prod.mk.inj heq).1.symm

/-- Occurrences of source variable `v` in `φ`, in deterministic duplicate-free order. -/
def occList (φ : Formula) (v : Fin φ.numVars) : List (Occ φ) :=
  (allOccs φ).filter fun y => decide (varOf φ y = v)

theorem mem_occList_iff (φ : Formula) (v : Fin φ.numVars) (y : Occ φ) :
    y ∈ occList φ v ↔ varOf φ y = v := by
  simp [occList, mem_allOccs]

theorem nodup_occList (φ : Formula) (v : Fin φ.numVars) : (occList φ v).Nodup :=
  (nodup_allOccs φ).filter _

theorem occList_pos_of_occ (φ : Formula) (y : Occ φ) :
    0 < (occList φ (varOf φ y)).length :=
  List.length_pos_of_mem ((mem_occList_iff φ (varOf φ y) y).mpr rfl)

private theorem getElem_idxOf_beq {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (hlt : l.idxOf a < l.length) : l[l.idxOf a]'hlt = a := by
  induction l with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [List.idxOf_cons] at hlt ⊢
    by_cases h : x == a
    · simp [beq_iff_eq.mp h]
    · simp only [h, cond_false] at hlt ⊢
      exact ih (by simpa using hlt)

private theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hmem : l[i]'hi ∈ l := List.getElem_mem hi
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_iff.mpr hmem
  exact (List.Nodup.getElem_inj_iff hl).mp (getElem_idxOf_beq hlt)

/-- Cyclic successor of occurrence `y` among all occurrences of `varOf φ y`. -/
def nextOcc (φ : Formula) (y : Occ φ) : Occ φ :=
  let L := occList φ (varOf φ y)
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  L[(L.idxOf y + 1) % L.length]'(Nat.mod_lt _ hlen)

/-- Cyclic predecessor of occurrence `y` among all occurrences of `varOf φ y`. -/
def prevOcc (φ : Formula) (y : Occ φ) : Occ φ :=
  let L := occList φ (varOf φ y)
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  L[(L.idxOf y + L.length - 1) % L.length]'(Nat.mod_lt _ hlen)

theorem varOf_nextOcc (φ : Formula) (y : Occ φ) : varOf φ (nextOcc φ y) = varOf φ y :=
  (mem_occList_iff φ (varOf φ y) (nextOcc φ y)).mp (List.getElem_mem _)

theorem varOf_prevOcc (φ : Formula) (y : Occ φ) : varOf φ (prevOcc φ y) = varOf φ y :=
  (mem_occList_iff φ (varOf φ y) (prevOcc φ y)).mp (List.getElem_mem _)

theorem idxOf_nextOcc (φ : Formula) (y : Occ φ) :
    (occList φ (varOf φ y)).idxOf (nextOcc φ y) =
      ((occList φ (varOf φ y)).idxOf y + 1) % (occList φ (varOf φ y)).length := by
  dsimp only [nextOcc]
  exact nodup_idxOf_getElem (nodup_occList φ (varOf φ y)) _ _

theorem prevOcc_nextOcc (φ : Formula) (y : Occ φ) : prevOcc φ (nextOcc φ y) = y := by
  have hv : varOf φ (nextOcc φ y) = varOf φ y := varOf_nextOcc φ y
  dsimp only [prevOcc]
  simp only [hv]
  set L := occList φ (varOf φ y)
  have hmem : y ∈ L := (mem_occList_iff φ (varOf φ y) y).mpr rfl
  have hlt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hmem
  have hidx : L.idxOf (nextOcc φ y) = (L.idxOf y + 1) % L.length := idxOf_nextOcc φ y
  have hmod : (L.idxOf (nextOcc φ y) + L.length - 1) % L.length = L.idxOf y := by
    rw [hidx]
    by_cases hlast : L.idxOf y + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlast]
      have h1 : L.idxOf y + 1 + L.length - 1 = L.idxOf y + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have heq : L.idxOf y + 1 = L.length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hget : L[(L.idxOf (nextOcc φ y) + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
      L[L.idxOf y]'hlt := by simp only [hmod]
  rw [hget]
  exact getElem_idxOf_beq hlt

theorem nextOcc_prevOcc (φ : Formula) (y : Occ φ) : nextOcc φ (prevOcc φ y) = y := by
  have hv : varOf φ (prevOcc φ y) = varOf φ y := varOf_prevOcc φ y
  dsimp only [nextOcc]
  simp only [hv]
  set L := occList φ (varOf φ y)
  have hnodup : L.Nodup := nodup_occList φ (varOf φ y)
  have hmem : y ∈ L := (mem_occList_iff φ (varOf φ y) y).mpr rfl
  have hlt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hmem
  have hidx : L.idxOf (prevOcc φ y) = (L.idxOf y + L.length - 1) % L.length := by
    dsimp only [prevOcc]
    exact nodup_idxOf_getElem hnodup _ _
  have hmod : (L.idxOf (prevOcc φ y) + 1) % L.length = L.idxOf y := by
    rw [hidx]
    by_cases h0 : L.idxOf y = 0
    · rw [h0, Nat.zero_add]
      have hlt1 : L.length - 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      have h1 : L.length - 1 + 1 = L.length := by omega
      rw [h1, Nat.mod_self]
    · have h1 : L.idxOf y + L.length - 1 = (L.idxOf y - 1) + L.length := by omega
      rw [h1, Nat.add_mod_right]
      have hlt1 : L.idxOf y - 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      have h2 : L.idxOf y - 1 + 1 = L.idxOf y := by omega
      rw [h2, Nat.mod_eq_of_lt hlt]
  have hget : L[(L.idxOf (prevOcc φ y) + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
      L[L.idxOf y]'hlt := by simp only [hmod]
  rw [hget]
  exact getElem_idxOf_beq hlt

/-- Clause identifiers of the exact `(2, 1)`-CNF: `m` source 3-clauses plus `3m` implication 2-clauses. -/
abbrev ClauseId (φ : Formula) := Fin φ.clauses.length ⊕ Occ φ

/-- Slot `(c, j)` is active iff it holds a literal (`j = 2` of an implication 2-clause is inactive). -/
def isActiveSlot {φ : Formula} : ClauseId φ → Fin 3 → Bool
  | .inl _, _ => true
  | .inr _, ⟨2, _⟩ => false
  | .inr _, _ => true

/-- The literal `(y, pol)` at an active clause slot, or `none` at an inactive slot. -/
def clauseLit (φ : Formula) : ClauseId φ → Fin 3 → Option (Occ φ × Bool)
  | .inl c, j => some ((c, j), true)
  | .inr y, ⟨0, _⟩ => some (y, !signOf φ y)
  | .inr y, ⟨1, _⟩ => some (nextOcc φ y, signOf φ (nextOcc φ y))
  | .inr _, ⟨2, _⟩ => none

/-- The unique negative clause slot of variable `y`. -/
def negSlot (φ : Formula) (y : Occ φ) : ClauseId φ × Fin 3 :=
  if signOf φ y then (.inr y, ⟨0, by decide⟩) else (.inr (prevOcc φ y), ⟨1, by decide⟩)

/-- The two positive clause slots (`t = 0`: source clause; `t = 1`: implication clause) of variable `y`. -/
def posSlot (φ : Formula) (y : Occ φ) (t : Fin 2) : ClauseId φ × Fin 3 :=
  if t.val = 0 then (.inl y.1, y.2)
  else if signOf φ y then (.inr (prevOcc φ y), ⟨1, by decide⟩) else (.inr y, ⟨0, by decide⟩)

/-- Inverse lookup: for a clause slot `(c, j)`, which `(y, role)` connects to it
(`role = 0` = negative port `varA y`; `role = 1` = `varP y 0`; `role = 2` = `varP y 1`). -/
def portOfSlot (φ : Formula) : ClauseId φ → Fin 3 → Option (Occ φ × Fin 3)
  | .inl c, j => some ((c, j), ⟨1, by decide⟩)
  | .inr y, ⟨0, _⟩ => some (y, if signOf φ y then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  | .inr y, ⟨1, _⟩ =>
      some (nextOcc φ y, if signOf φ (nextOcc φ y) then ⟨2, by decide⟩ else ⟨0, by decide⟩)
  | .inr _, ⟨2, _⟩ => none

theorem portOfSlot_negSlot (φ : Formula) (y : Occ φ) :
    portOfSlot φ (negSlot φ y).1 (negSlot φ y).2 = some (y, ⟨0, by decide⟩) := by
  unfold negSlot
  cases h : signOf φ y <;> simp [portOfSlot, h, nextOcc_prevOcc]

theorem portOfSlot_posSlot_zero (φ : Formula) (y : Occ φ) :
    portOfSlot φ (posSlot φ y ⟨0, by decide⟩).1 (posSlot φ y ⟨0, by decide⟩).2 =
      some (y, ⟨1, by decide⟩) := by
  simp [posSlot, portOfSlot]

theorem portOfSlot_posSlot_one (φ : Formula) (y : Occ φ) :
    portOfSlot φ (posSlot φ y ⟨1, by decide⟩).1 (posSlot φ y ⟨1, by decide⟩).2 =
      some (y, ⟨2, by decide⟩) := by
  unfold posSlot
  cases h : signOf φ y <;> simp [portOfSlot, h, nextOcc_prevOcc]

theorem portOfSlot_eq_some_zero_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portOfSlot φ c j = some (y, ⟨0, by decide⟩) ↔ (c, j) = negSlot φ y := by
  constructor
  · intro h
    rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at h
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ z <;> simp [hs] at hr
      simp [negSlot, hs]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
      simp [negSlot, hs, prevOcc_nextOcc]
    · cases h
  · intro h
    have hc : c = (negSlot φ y).1 := congrArg Prod.fst h
    have hj : j = (negSlot φ y).2 := congrArg Prod.snd h
    rw [hc, hj]
    exact portOfSlot_negSlot φ y

theorem portOfSlot_eq_some_one_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portOfSlot φ c j = some (y, ⟨1, by decide⟩) ↔ (c, j) = posSlot φ y ⟨0, by decide⟩ := by
  constructor
  · intro h
    rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
    · cases hs : signOf φ z <;> simp [hs] at h
    · cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at h
    · cases h
  · intro h
    have hc : c = (posSlot φ y ⟨0, by decide⟩).1 := congrArg Prod.fst h
    have hj : j = (posSlot φ y ⟨0, by decide⟩).2 := congrArg Prod.snd h
    rw [hc, hj]
    exact portOfSlot_posSlot_zero φ y

theorem portOfSlot_eq_some_two_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portOfSlot φ c j = some (y, ⟨2, by decide⟩) ↔ (c, j) = posSlot φ y ⟨1, by decide⟩ := by
  constructor
  · intro h
    rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at h
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ z <;> simp [hs] at hr
      simp [posSlot, hs]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
      simp [posSlot, hs, prevOcc_nextOcc]
    · cases h
  · intro h
    have hc : c = (posSlot φ y ⟨1, by decide⟩).1 := congrArg Prod.fst h
    have hj : j = (posSlot φ y ⟨1, by decide⟩).2 := congrArg Prod.snd h
    rw [hc, hj]
    exact portOfSlot_posSlot_one φ y

/-- Exact `(2, 1)`-CNF satisfiability of `φ`. -/
def Exact21Satisfiable (φ : Formula) : Prop :=
  ∃ β : Occ φ → Bool,
    ∀ c : ClauseId φ, ∃ j : Fin 3, ∃ y : Occ φ, ∃ pol : Bool,
      clauseLit φ c j = some (y, pol) ∧ β y = pol

/-- If `β` satisfies all implication clauses, then `β y == signOf φ y` propagates along `occList φ v`. -/
private theorem imp_chain_const {φ : Formula} {β : Occ φ → Bool}
    (himp : ∀ y : Occ φ, β y = !signOf φ y ∨ β (nextOcc φ y) = signOf φ (nextOcc φ y))
    (v : Fin φ.numVars) :
    ∀ i : ℕ, (hi : i < (occList φ v).length) →
      (β ((occList φ v)[0]'(by omega)) == signOf φ ((occList φ v)[0]'(by omega))) = true →
      (β ((occList φ v)[i]'hi) == signOf φ ((occList φ v)[i]'hi)) = true := by
  intro i
  induction i with
  | zero => intro _ h0; exact h0
  | succ i ih =>
    intro hi h0
    have hi' : i < (occList φ v).length := by omega
    have hcur := ih hi' h0
    set y := (occList φ v)[i]'hi'
    have hvy : varOf φ y = v := (mem_occList_iff φ v y).mp (List.getElem_mem hi')
    have hnext : nextOcc φ y = (occList φ v)[i + 1]'hi := by
      dsimp only [nextOcc]
      simp only [hvy]
      have hidx : (occList φ v).idxOf y = i := nodup_idxOf_getElem (nodup_occList φ v) i hi'
      simp only [hidx, Nat.mod_eq_of_lt hi]
    rcases himp y with hbad | hgood
    · have hcur' : β y = signOf φ y := beq_iff_eq.mp hcur
      rw [hcur'] at hbad
      cases hsy : signOf φ y <;> simp [hsy] at hbad
    · rw [hnext] at hgood
      exact beq_iff_eq.mpr hgood

private theorem imp_chain_all_eq {φ : Formula} {β : Occ φ → Bool}
    (himp : ∀ y : Occ φ, β y = !signOf φ y ∨ β (nextOcc φ y) = signOf φ (nextOcc φ y))
    (v : Fin φ.numVars) {y₁ y₂ : Occ φ} (h₁ : varOf φ y₁ = v) (h₂ : varOf φ y₂ = v) :
    (β y₁ == signOf φ y₁) = (β y₂ == signOf φ y₂) := by
  have hstep : ∀ z : Occ φ, (β z == signOf φ z) = true →
      (β (nextOcc φ z) == signOf φ (nextOcc φ z)) = true := by
    intro z hz
    rcases himp z with hbad | hgood
    · have hz' : β z = signOf φ z := beq_iff_eq.mp hz
      rw [hz'] at hbad
      cases hsz : signOf φ z <;> simp [hsz] at hbad
    · exact beq_iff_eq.mpr hgood
  have hwrap : ∀ z : Occ φ, varOf φ z = v → (β z == signOf φ z) = true →
      ∀ w : Occ φ, varOf φ w = v → (β w == signOf φ w) = true := by
    intro z hzv hz
    set L := occList φ v
    have hmemz : z ∈ L := (mem_occList_iff φ v z).mpr hzv
    have hlen : 0 < L.length := List.length_pos_of_mem hmemz
    have hltz : L.idxOf z < L.length := List.idxOf_lt_length_iff.mpr hmemz
    have htoLast : ∀ d : ℕ, (hd : L.idxOf z + d < L.length) →
        (β (L[L.idxOf z + d]'hd) == signOf φ (L[L.idxOf z + d]'hd)) = true := by
      intro d
      induction d with
      | zero =>
        intro hd
        simp only [Nat.add_zero]
        have hget : L[L.idxOf z]'hltz = z := getElem_idxOf_beq hltz
        simpa [hget] using hz
      | succ d ihd =>
        intro hd
        have hd' : L.idxOf z + d < L.length := by omega
        have hprev := ihd hd'
        set u := L[L.idxOf z + d]'hd'
        have hvu : varOf φ u = v := (mem_occList_iff φ v u).mp (List.getElem_mem hd')
        have hnu : nextOcc φ u = L[L.idxOf z + (d + 1)]'hd := by
          dsimp only [nextOcc]
          simp only [hvu]
          have hidx : (occList φ v).idxOf u = L.idxOf z + d := nodup_idxOf_getElem (nodup_occList φ v) _ hd'
          have hlt : L.idxOf z + d + 1 < L.length := by omega
          have hmod : ((occList φ v).idxOf u + 1) % (occList φ v).length = L.idxOf z + (d + 1) := by
            change ((occList φ v).idxOf u + 1) % L.length = L.idxOf z + (d + 1)
            rw [hidx, Nat.mod_eq_of_lt hlt]; omega
          change L[((occList φ v).idxOf u + 1) % (occList φ v).length]'(Nat.mod_lt _ hlen) = _
          simp only [hmod]
        rw [← hnu]
        exact hstep u hprev
    have hlast : (β (L[L.length - 1]'(by omega)) == signOf φ (L[L.length - 1]'(by omega))) = true := by
      have hd : L.idxOf z + (L.length - 1 - L.idxOf z) < L.length := by omega
      have h := htoLast (L.length - 1 - L.idxOf z) hd
      have heq : L.idxOf z + (L.length - 1 - L.idxOf z) = L.length - 1 := by omega
      have hget : L[L.idxOf z + (L.length - 1 - L.idxOf z)]'hd = L[L.length - 1]'(by omega) := by
        simp only [heq]
      rw [← hget]
      exact h
    have hzero : (β (L[0]'hlen) == signOf φ (L[0]'hlen)) = true := by
      set u := L[L.length - 1]'(by omega)
      have hvu : varOf φ u = v := (mem_occList_iff φ v u).mp (List.getElem_mem _)
      have hnu : nextOcc φ u = L[0]'hlen := by
        dsimp only [nextOcc]
        simp only [hvu]
        have hidx : (occList φ v).idxOf u = L.length - 1 := nodup_idxOf_getElem (nodup_occList φ v) _ _
        have hmod : ((occList φ v).idxOf u + 1) % (occList φ v).length = 0 := by
          change ((occList φ v).idxOf u + 1) % L.length = 0
          rw [hidx]
          have heq : L.length - 1 + 1 = L.length := by omega
          rw [heq, Nat.mod_self]
        change L[((occList φ v).idxOf u + 1) % (occList φ v).length]'(Nat.mod_lt _ hlen) = _
        simp only [hmod]
      rw [← hnu]
      exact hstep u hlast
    intro w hwv
    have hmemw : w ∈ L := (mem_occList_iff φ v w).mpr hwv
    have hltw : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hmemw
    have hgetw : (occList φ v)[L.idxOf w]'hltw = w := getElem_idxOf_beq hltw
    have hres := imp_chain_const himp v (L.idxOf w) hltw hzero
    rw [hgetw] at hres
    exact hres
  cases hb1 : (β y₁ == signOf φ y₁) <;> cases hb2 : (β y₂ == signOf φ y₂)
  · rfl
  · exact absurd (hwrap y₂ h₂ hb2 y₁ h₁) (by simp [hb1])
  · exact absurd (hwrap y₁ h₁ hb1 y₂ h₂) (by simp [hb2])
  · rfl

/-- Exact equisatisfiability between 3-SAT (`φ`) and its `(2, 1)`-CNF encoding. -/
theorem exact21Satisfiable_iff (φ : Formula) :
    Exact21Satisfiable φ ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨β, hβ⟩
    have himp : ∀ y : Occ φ, β y = !signOf φ y ∨ β (nextOcc φ y) = signOf φ (nextOcc φ y) := by
      intro y
      rcases hβ (.inr y) with ⟨j, z, pol, hlit, heq⟩
      fin_cases j
      · simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
        rcases hlit with ⟨rfl, rfl⟩
        exact Or.inl heq
      · simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
        rcases hlit with ⟨rfl, rfl⟩
        exact Or.inr heq
      · simp [clauseLit] at hlit
    refine ⟨fun v => if h : (occList φ v).length > 0 then
        let y0 := (occList φ v)[0]'h
        (β y0 == signOf φ y0)
      else false, fun c => ?_⟩
    rcases hβ (.inl c) with ⟨j, z, pol, hlit, heq⟩
    simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
    rcases hlit with ⟨rfl, rfl⟩
    refine ⟨j, ?_⟩
    dsimp only
    have hlen : (occList φ (φ.clauses[c] j).1).length > 0 := occList_pos_of_occ φ (c, j)
    rw [dif_pos hlen]
    set y0 := (occList φ (φ.clauses[c] j).1)[0]'hlen
    have hvy0 : varOf φ y0 = (φ.clauses[c] j).1 :=
      (mem_occList_iff φ _ y0).mp (List.getElem_mem hlen)
    have hconst := imp_chain_all_eq himp (φ.clauses[c] j).1 hvy0 (show varOf φ (c, j) = _ from rfl)
    rw [hconst, heq]
    simp only [signOf]
    cases (φ.clauses[c] j).2 <;> rfl
  · rintro ⟨α, hα⟩
    refine ⟨fun y => (α (varOf φ y) == signOf φ y), fun c => ?_⟩
    rcases c with c | y
    · rcases hα c with ⟨j, hj⟩
      refine ⟨j, (c, j), true, rfl, ?_⟩
      show (α (varOf φ (c, j)) == signOf φ (c, j)) = true
      exact beq_iff_eq.mpr hj
    · cases hαy : α (varOf φ y)
      · refine ⟨⟨0, by decide⟩, y, !signOf φ y, rfl, ?_⟩
        show (α (varOf φ y) == signOf φ y) = !signOf φ y
        rw [hαy]
        cases signOf φ y <;> rfl
      · refine ⟨⟨1, by decide⟩, nextOcc φ y, signOf φ (nextOcc φ y), rfl, ?_⟩
        show (α (varOf φ (nextOcc φ y)) == signOf φ (nextOcc φ y)) = signOf φ (nextOcc φ y)
        rw [varOf_nextOcc, hαy]
        cases signOf φ (nextOcc φ y) <;> rfl

/-! ## Section 2: The Exact Degree-`2k` Graph and Preference Profile -/

/-- Cyclic successor on `Fin 3`. -/
def fNext (j : Fin 3) : Fin 3 := ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Cyclic predecessor on `Fin 3`. -/
def fPrev (j : Fin 3) : Fin 3 := ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

theorem fPrev_fNext (j : Fin 3) : fPrev (fNext j) = j := by fin_cases j <;> decide
theorem fNext_fPrev (j : Fin 3) : fNext (fPrev j) = j := by fin_cases j <;> decide
theorem fNext_ne (j : Fin 3) : fNext j ≠ j := by fin_cases j <;> decide
theorem fPrev_ne (j : Fin 3) : fPrev j ≠ j := by fin_cases j <;> decide
theorem fNext_ne_fPrev (j : Fin 3) : fNext j ≠ fPrev j := by fin_cases j <;> decide

/-- Real (non-blocker) vertices of the degree-`2k` construction (`27m` vertices total). -/
inductive RealV (φ : Formula) where
  | cl (c : ClauseId φ) (j : Fin 3)
  | varA (y : Occ φ)
  | varB (y : Occ φ) (t : Fin 2)
  | varP (y : Occ φ) (t : Fin 2)
  deriving DecidableEq

/-- Equivalence between `RealV φ` and a finite sum of `Fin`/products. -/
def realVEquiv (φ : Formula) :
    RealV φ ≃ (ClauseId φ × Fin 3) ⊕ Occ φ ⊕ (Occ φ × Fin 2) ⊕ (Occ φ × Fin 2) where
  toFun := fun
    | .cl c j => .inl (c, j)
    | .varA y => .inr (.inl y)
    | .varB y t => .inr (.inr (.inl (y, t)))
    | .varP y t => .inr (.inr (.inr (y, t)))
  invFun := fun
    | .inl (c, j) => .cl c j
    | .inr (.inl y) => .varA y
    | .inr (.inr (.inl (y, t))) => .varB y t
    | .inr (.inr (.inr (y, t))) => .varP y t
  left_inv := by rintro (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) <;> rfl
  right_inv := by rintro (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) <;> rfl

instance (φ : Formula) : Fintype (RealV φ) :=
  Fintype.ofEquiv _ (realVEquiv φ).symm

/-- Variable port vertex attached to clause slot `(c, j)`, or `none` if `(c, j)` is inactive. -/
def portVertex (φ : Formula) (c : ClauseId φ) (j : Fin 3) : Option (RealV φ) :=
  match portOfSlot φ c j with
  | some (y, ⟨0, _⟩) => some (.varA y)
  | some (y, ⟨1, _⟩) => some (.varP y ⟨0, by decide⟩)
  | some (y, ⟨2, _⟩) => some (.varP y ⟨1, by decide⟩)
  | none => none

theorem portVertex_eq_varA_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portVertex φ c j = some (.varA y) ↔ (c, j) = negSlot φ y := by
  unfold portVertex
  rw [← portOfSlot_eq_some_zero_iff]
  cases h : portOfSlot φ c j with
  | none => simp
  | some p =>
    rcases p with ⟨z, r⟩
    fin_cases r <;> simp

theorem portVertex_eq_varP_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) (t : Fin 2) :
    portVertex φ c j = some (.varP y t) ↔ (c, j) = posSlot φ y t := by
  fin_cases t
  · unfold portVertex
    rw [← portOfSlot_eq_some_one_iff]
    cases h : portOfSlot φ c j with
    | none => simp
    | some p =>
      rcases p with ⟨z, r⟩
      fin_cases r <;> simp
  · unfold portVertex
    rw [← portOfSlot_eq_some_two_iff]
    cases h : portOfSlot φ c j with
    | none => simp
    | some p =>
      rcases p with ⟨z, r⟩
      fin_cases r <;> simp

theorem portVertex_ne_cl (φ : Formula) (c : ClauseId φ) (j : Fin 3)
    (c' : ClauseId φ) (j' : Fin 3) :
    portVertex φ c j ≠ some (.cl c' j') := by
  unfold portVertex
  cases h : portOfSlot φ c j with
  | none => simp
  | some p =>
    rcases p with ⟨z, r⟩
    fin_cases r <;> simp

theorem portVertex_ne_varB (φ : Formula) (c : ClauseId φ) (j : Fin 3)
    (y : Occ φ) (t : Fin 2) :
    portVertex φ c j ≠ some (.varB y t) := by
  unfold portVertex
  cases h : portOfSlot φ c j with
  | none => simp
  | some p =>
    rcases p with ⟨z, r⟩
    fin_cases r <;> simp

/-! ## Section 2: Complete Profile on `N = 2g + 27m` Vertices -/

/-- Pad bank of size `2g` (indices `0 .. 2g - 1`). -/
abbrev PadV (g : ℕ) := Fin (2 * g)

/-- Mate involution on the pad bank: `r ↦ (r + g) mod (2g)`. -/
def padMate {g : ℕ} (hg : 1 ≤ g) (p : PadV g) : PadV g :=
  ⟨(p.val + g) % (2 * g), Nat.mod_lt _ (by omega)⟩

@[simp] theorem padMate_padMate {g : ℕ} (hg : 1 ≤ g) (p : PadV g) :
    padMate hg (padMate hg p) = p := by
  apply Fin.ext
  have hp := p.isLt
  simp only [padMate]
  by_cases h : p.val < g
  · have hm : (p.val + g) % (2 * g) = p.val + g := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have h1 : p.val + g + g = p.val + 2 * g := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  · have h1 : (p.val + g) % (2 * g) = p.val - g := by
      have : p.val + g = (p.val - g) + 2 * g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : p.val - g + g = p.val := by omega
    rw [h2, Nat.mod_eq_of_lt hp]

theorem padMate_ne {g : ℕ} (hg : 1 ≤ g) (p : PadV g) : padMate hg p ≠ p := by
  intro heq
  have hval := congrArg Fin.val heq
  have hp := p.isLt
  simp only [padMate] at hval
  by_cases h : p.val < g
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  · have h1 : (p.val + g) % (2 * g) = p.val - g := by
      have : p.val + g = (p.val - g) + 2 * g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hval; omega

/-- Full vertex type of the complete-graph instance: `2g` pads plus `27m` real vertices. -/
abbrev VInap (φ : Formula) (g : ℕ) := PadV g ⊕ RealV φ

instance (φ : Formula) : LawfulBEq (RealV φ) where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

instance (φ : Formula) (g : ℕ) : LawfulBEq (VInap φ g) where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Sum.instBEq.beq] at h ⊢
    · exact h
    · exact h
  rfl {a} := by
    cases a <;> simp [BEq.beq, Sum.instBEq.beq]



/-- Exact cardinality of `RealV φ`: `27 * φ.clauses.length`. -/
theorem card_RealV (φ : Formula) : Fintype.card (RealV φ) = 27 * φ.clauses.length := by
  have h := Fintype.card_congr (realVEquiv φ)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Exact cardinality of `VInap φ g`: `2 * g + 27 * φ.clauses.length`. -/
theorem card_VInap (φ : Formula) (g : ℕ) :
    Fintype.card (VInap φ g) = 2 * g + 27 * φ.clauses.length := by
  rw [Fintype.card_sum, Fintype.card_fin, card_RealV]

/-- Explicit equivalence `Fin (2 * g + 27 * φ.clauses.length) ≃ VInap φ g`. -/
noncomputable def vInapEquiv (φ : Formula) (g : ℕ) :
    Fin (2 * g + 27 * φ.clauses.length) ≃ VInap φ g :=
  (Fintype.equivFin (VInap φ g)).symm.trans (Equiv.refl _) |> fun _ =>
    (finCongr (card_VInap φ g).symm).trans (Fintype.equivFin (VInap φ g)).symm

/-- Deterministic duplicate-free list of all `4m` clause IDs. -/
def allClauseIds (φ : Formula) : List (ClauseId φ) :=
  (List.finRange φ.clauses.length).map Sum.inl ++ (allOccs φ).map Sum.inr

theorem mem_allClauseIds (φ : Formula) (c : ClauseId φ) : c ∈ allClauseIds φ := by
  unfold allClauseIds
  rcases c with c | y
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_allOccs φ y, rfl⟩)

theorem nodup_allClauseIds (φ : Formula) : (allClauseIds φ).Nodup := by
  unfold allClauseIds
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange _).map (fun _ _ h => Sum.inl.inj h),
    (nodup_allOccs φ).map (fun _ _ h => Sum.inr.inj h), ?_⟩
  intro x hx y hy heq
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  cases heq

/-- Deterministic duplicate-free global list of all `27m` real vertices. -/
def allReals (φ : Formula) : List (RealV φ) :=
  (allClauseIds φ).flatMap (fun c => (List.finRange 3).map (RealV.cl c)) ++
  (allOccs φ).map RealV.varA ++
  (allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varB y)) ++
  (allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varP y))

theorem mem_allReals (φ : Formula) (v : RealV φ) : v ∈ allReals φ := by
  unfold allReals
  cases v with
  | cl c j =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨c, mem_allClauseIds φ c, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩
  | varA y =>
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨y, mem_allOccs φ y, rfl⟩
  | varB y t =>
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨y, mem_allOccs φ y, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩
  | varP y t =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨y, mem_allOccs φ y, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩

theorem nodup_allReals (φ : Formula) : (allReals φ).Nodup := by
  have hcl : ((allClauseIds φ).flatMap (fun c => (List.finRange 3).map (RealV.cl c))).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun c _ => (List.nodup_finRange 3).map (fun _ _ h => (RealV.cl.inj h).2), ?_⟩
    refine (nodup_allClauseIds φ).imp ?_
    intro c₁ c₂ hne x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact hne (RealV.cl.inj heq).1.symm
  have ha : ((allOccs φ).map RealV.varA).Nodup :=
    (nodup_allOccs φ).map (fun _ _ h => RealV.varA.inj h)
  have hb : ((allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varB y))).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun y _ => (List.nodup_finRange 2).map (fun _ _ h => (RealV.varB.inj h).2), ?_⟩
    refine (nodup_allOccs φ).imp ?_
    intro y₁ y₂ hne x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact hne (RealV.varB.inj heq).1.symm
  have hp : ((allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varP y))).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun y _ => (List.nodup_finRange 2).map (fun _ _ h => (RealV.varP.inj h).2), ?_⟩
    refine (nodup_allOccs φ).imp ?_
    intro y₁ y₂ hne x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact hne (RealV.varP.inj heq).1.symm
  unfold allReals
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨hcl, ha, ?_⟩, hb, ?_⟩, hp, ?_⟩
  · intro x hx y hy heq
    rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩; rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; cases heq
  · intro x hx y hy heq
    rcases List.mem_flatMap.mp hy with ⟨_, _, hy'⟩; rcases List.mem_map.mp hy' with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩; rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩; cases heq
    · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; cases heq
  · intro x hx y hy heq
    rcases List.mem_flatMap.mp hy with ⟨_, _, hy'⟩; rcases List.mem_map.mp hy' with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩; rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩; cases heq
      · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; cases heq
    · rcases List.mem_flatMap.mp hx with ⟨_, _, hx'⟩; rcases List.mem_map.mp hx' with ⟨_, _, rfl⟩; cases heq

/-- Ordered pad slice `[(r + a) mod 2g, ..., (r + a + len - 1) mod 2g]` mapped into `VInap φ g`. -/
def padCycleSlice (φ : Formula) {g : ℕ} (hg : 1 ≤ g) (r : PadV g) (offset len : ℕ) : List (VInap φ g) :=
  (List.finRange len).map fun t =>
    Sum.inl ⟨(r.val + offset + t.val) % (2 * g), Nat.mod_lt _ (by omega)⟩

/-- Ordered slice of the pad bank `[start, ..., start + len - 1]` mapped into `VInap φ g`. -/
def padRange (φ : Formula) {g : ℕ} (start len : ℕ) (hlen : start + len ≤ 2 * g) : List (VInap φ g) :=
  (List.finRange len).map fun t =>
    Sum.inl ⟨start + t.val, by have := t.isLt; omega⟩

/-- Decidable membership helper avoiding `BEq` ambiguity. -/
def memB {α : Type*} [DecidableEq α] (a : α) (l : List α) : Bool :=
  l.any fun w => decide (w = a)

theorem memB_eq_true_iff {α : Type*} [DecidableEq α] {a : α} {l : List α} :
    memB a l = true ↔ a ∈ l := by
  simp only [memB, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun h => ⟨a, h, rfl⟩⟩

theorem not_memB_eq_true_iff {α : Type*} [DecidableEq α] {a : α} {l : List α} :
    (!memB a l) = true ↔ a ∉ l := by
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr memB_eq_true_iff



/-- Append the remaining real vertices (not self and not already in `pre`) in global `allReals φ` order. -/
def finishReal (φ : Formula) (g : ℕ) (u : RealV φ) (pre : List (VInap φ g)) : List (VInap φ g) :=
  pre ++ ((allReals φ).filter fun w => decide (w ≠ u) && !memB (.inr w) pre).map Sum.inr

/-- Prefix of a real vertex's preference list (containing all `2g` pads plus its incident real neighbors). -/
def realPrefix (φ : Formula) {g : ℕ} (hg : 2 ≤ g) : RealV φ → List (VInap φ g)
  | .cl c j =>
      match portVertex φ c j with
      | some pv =>
          [.inr (.cl c (fNext j)), .inr pv] ++
            padRange φ 0 (g - 2) (by omega) ++
            [.inr (.cl c (fPrev j))] ++
            padRange φ (g - 2) (g + 2) (by omega)
      | none =>
          [.inr (.cl c (fNext j))] ++
            padRange φ 0 (g - 1) (by omega) ++
            [.inr (.cl c (fPrev j))] ++
            padRange φ (g - 1) (g + 1) (by omega)
  | .varA y =>
      [.inr (.varB y ⟨0, by decide⟩), .inr (.varB y ⟨1, by decide⟩)] ++
        padRange φ 0 (g - 1) (by omega) ++
        [.inr (.cl (negSlot φ y).1 (negSlot φ y).2)] ++
        padRange φ (g - 1) (g + 1) (by omega)
  | .varB y t =>
      [.inr (.varA y), .inr (.varP y t)] ++ padRange φ 0 (2 * g) (by omega)
  | .varP y t =>
      [.inr (.varB y t), .inr (.cl (posSlot φ y t).1 (posSlot φ y t).2)] ++
        padRange φ 0 (2 * g) (by omega)

/-- Complete strict preference list (excluding self) for every vertex in `VInap φ g`. -/
def prefList (φ : Formula) {g : ℕ} (hg : 2 ≤ g) : VInap φ g → List (VInap φ g)
  | .inl r =>
      [.inl (padMate (by omega) r)] ++
        padCycleSlice φ (by omega) r 1 (g - 1) ++
        padCycleSlice φ (by omega) r (g + 1) (g - 1) ++
        (allReals φ).map Sum.inr
  | .inr u => finishReal φ g u (realPrefix φ hg u)

/-- Full permutation list (including self at the very end, index `N - 1`). -/
def fullList (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) : List (VInap φ g) :=
  prefList φ hg x ++ [x]

/-- One-based rank of `y` in `x`'s complete preference list (`rankVal x x = N`). -/
def rankVal (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x y : VInap φ g) : ℕ :=
  (fullList φ hg x).idxOf y + 1

/-- Helper: `padCycleSlice` has length `len`. -/
@[simp] theorem padCycleSlice_length (φ : Formula) {g : ℕ} (hg : 1 ≤ g) (r : PadV g) (offset len : ℕ) :
    (padCycleSlice φ hg r offset len).length = len := by
  simp [padCycleSlice]

/-- Helper: `padRange` has length `len`. -/
@[simp] theorem padRange_length (φ : Formula) {g : ℕ} (start len : ℕ) (hlen : start + len ≤ 2 * g) :
    (padRange φ start len hlen).length = len := by
  simp [padRange]

theorem mem_padRange_iff (φ : Formula) {g : ℕ} (start len : ℕ) (hlen : start + len ≤ 2 * g)
    (z : VInap φ g) :
    z ∈ padRange φ start len hlen ↔ ∃ q : PadV g, z = .inl q ∧ start ≤ q.val ∧ q.val < start + len := by
  unfold padRange
  rw [List.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨⟨start + t.val, by have := t.isLt; omega⟩, rfl, by dsimp; omega, by have := t.isLt; dsimp; omega⟩
  · rintro ⟨q, rfl, h1, h2⟩
    refine ⟨⟨q.val - start, by omega⟩, List.mem_finRange _, ?_⟩
    congr 1; apply Fin.ext; dsimp; omega

theorem nodup_padRange (φ : Formula) {g : ℕ} (start len : ℕ) (hlen : start + len ≤ 2 * g) :
    (padRange φ start len hlen).Nodup := by
  unfold padRange
  refine (List.nodup_finRange len).map ?_
  intro t₁ t₂ heq
  have h := congrArg Fin.val (Sum.inl.inj heq)
  dsimp at h
  exact Fin.ext (by omega)

theorem mem_padCycleSlice_iff (φ : Formula) {g : ℕ} (hg : 1 ≤ g) (r : PadV g) (offset len : ℕ)
    (z : VInap φ g) :
    z ∈ padCycleSlice φ hg r offset len ↔
      ∃ t : Fin len, z = .inl ⟨(r.val + offset + t.val) % (2 * g), Nat.mod_lt _ (by omega)⟩ := by
  unfold padCycleSlice
  rw [List.mem_map]
  exact ⟨fun ⟨t, _, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, List.mem_finRange _, h.symm⟩⟩

private theorem mod_sub_of_ge {x M : ℕ} (h1 : M ≤ x) (h2 : x < 2 * M) :
    x % M = x - M := by
  have heq : x = (x - M) + M := by omega
  conv_lhs => rw [heq]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_inj {M a t₁ t₂ : ℕ} (hM : 0 < M) (ht₁ : t₁ < M) (ht₂ : t₂ < M)
    (h : (a + t₁) % M = (a + t₂) % M) : t₁ = t₂ := by
  have h1 : (a % M + t₁) % M = (a % M + t₂) % M := by
    rw [← Nat.add_mod_left, ← Nat.add_mod_left]; simpa [Nat.add_mod] using h
  have ha := Nat.mod_lt a hM
  by_cases c1 : a % M + t₁ < M <;> by_cases c2 : a % M + t₂ < M
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have e2 := mod_sub_of_ge (x := a % M + t₂) (M := M) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt c1, e2] at h1; omega
  · have e1 := mod_sub_of_ge (x := a % M + t₁) (M := M) (by omega) (by omega)
    rw [e1, Nat.mod_eq_of_lt c2] at h1; omega
  · have e1 := mod_sub_of_ge (x := a % M + t₁) (M := M) (by omega) (by omega)
    have e2 := mod_sub_of_ge (x := a % M + t₂) (M := M) (by omega) (by omega)
    rw [e1, e2] at h1; omega

theorem nodup_padCycleSlice (φ : Formula) {g : ℕ} (hg : 1 ≤ g) (r : PadV g) (offset len : ℕ)
    (hlen : len ≤ 2 * g) :
    (padCycleSlice φ hg r offset len).Nodup := by
  unfold padCycleSlice
  refine (List.nodup_finRange len).map ?_
  intro t₁ t₂ heq
  have h := congrArg Fin.val (Sum.inl.inj heq)
  dsimp at h
  exact Fin.ext (mod_add_inj (by omega) (by have := t₁.isLt; omega) (by have := t₂.isLt; omega) h)

/-- Helper: `realPrefix` is duplicate-free, excludes `u`, and contains all `2g` pads. -/
theorem realPrefix_props (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (u : RealV φ) :
    (realPrefix φ hg u).Nodup ∧
    Sum.inr u ∉ realPrefix φ hg u ∧
    ∀ q : PadV g, Sum.inl q ∈ realPrefix φ hg u := by
  have hdisj_pads : ∀ (s₁ l₁ s₂ l₂ : ℕ) (h₁ : s₁ + l₁ ≤ 2 * g) (h₂ : s₂ + l₂ ≤ 2 * g),
      s₁ + l₁ ≤ s₂ →
      ∀ x ∈ padRange φ s₁ l₁ h₁, ∀ y ∈ padRange φ s₂ l₂ h₂, x ≠ y := by
    intro s₁ l₁ s₂ l₂ h₁ h₂ hle x hx y hy heq
    subst heq
    rcases (mem_padRange_iff φ s₁ l₁ h₁ x).mp hx with ⟨q, rfl, _, hlt1⟩
    rcases (mem_padRange_iff φ s₂ l₂ h₂ (.inl q)).mp hy with ⟨q', hq', hge2, _⟩
    have := congrArg Fin.val (Sum.inl.inj hq'); omega
  have hnot_inr_pad : ∀ (s l : ℕ) (hl : s + l ≤ 2 * g) (v : RealV φ),
      Sum.inr v ∉ padRange φ s l hl := by
    intro s l hl v h
    rcases (mem_padRange_iff φ s l hl (.inr v)).mp h with ⟨_, hc, _, _⟩
    cases hc
  cases u with
  | cl c j =>
    dsimp only [realPrefix]
    cases hpv : portVertex φ c j with
    | some pv =>
      have hne1 : pv ≠ .cl c (fNext j) := by
        intro heq; rw [heq] at hpv; exact portVertex_ne_cl φ c j c (fNext j) hpv
      have hne2 : pv ≠ .cl c (fPrev j) := by
        intro heq; rw [heq] at hpv; exact portVertex_ne_cl φ c j c (fPrev j) hpv
      have hne3 : pv ≠ .cl c j := by
        intro heq; rw [heq] at hpv; exact portVertex_ne_cl φ c j c j hpv
      refine ⟨?_, ?_, ?_⟩
      · repeat rw [List.nodup_append]
        refine ⟨⟨⟨?_, nodup_padRange φ 0 (g - 2) (by omega), ?_⟩, List.nodup_singleton _, ?_⟩,
          nodup_padRange φ (g - 2) (g + 2) (by omega), ?_⟩
        · simp [hne1.symm]
        · intro x hx y hy heq; subst heq
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hnot_inr_pad _ _ _ _ hy
          · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hy
        · intro x hx y hy heq; rw [List.mem_singleton.mp hy] at heq; subst heq
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_cons.mp hx with h | h
            · exact fNext_ne_fPrev j (RealV.cl.inj (Sum.inr.inj h)).2.symm
            · exact hne2 (Sum.inr.inj (List.mem_singleton.mp h)).symm
          · exact hnot_inr_pad _ _ _ _ hx
        · intro x hx y hy heq; subst heq
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hnot_inr_pad _ _ _ _ hy
              · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hy
            · exact hdisj_pads 0 (g - 2) (g - 2) (g + 2) (by omega) (by omega) (by omega) _ hx _ hy rfl
          · rw [List.mem_singleton.mp hx] at hy; exact hnot_inr_pad _ _ _ _ hy
      · simp [hnot_inr_pad, (fNext_ne j).symm, (fPrev_ne j).symm, hne3.symm]
      · intro q
        have hq := q.isLt
        by_cases hlt : q.val < g - 2
        · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
          exact (mem_padRange_iff φ 0 (g - 2) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
        · apply List.mem_append_right
          exact (mem_padRange_iff φ (g - 2) (g + 2) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · repeat rw [List.nodup_append]
        refine ⟨⟨⟨List.nodup_singleton _, nodup_padRange φ 0 (g - 1) (by omega), ?_⟩,
          List.nodup_singleton _, ?_⟩, nodup_padRange φ (g - 1) (g + 1) (by omega), ?_⟩
        · intro x hx y hy heq; rw [List.mem_singleton.mp hx] at heq; subst heq; exact hnot_inr_pad _ _ _ _ hy
        · intro x hx y hy heq; rw [List.mem_singleton.mp hy] at heq; subst heq
          rcases List.mem_append.mp hx with hx | hx
          · exact fNext_ne_fPrev j (RealV.cl.inj (Sum.inr.inj (List.mem_singleton.mp hx))).2.symm
          · exact hnot_inr_pad _ _ _ _ hx
        · intro x hx y hy heq; subst heq
          rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_append.mp hx with hx | hx
            · rw [List.mem_singleton.mp hx] at hy; exact hnot_inr_pad _ _ _ _ hy
            · exact hdisj_pads 0 (g - 1) (g - 1) (g + 1) (by omega) (by omega) (by omega) _ hx _ hy rfl
          · rw [List.mem_singleton.mp hx] at hy; exact hnot_inr_pad _ _ _ _ hy
      · simp [hnot_inr_pad, (fNext_ne j).symm, (fPrev_ne j).symm]
      · intro q
        have hq := q.isLt
        by_cases hlt : q.val < g - 1
        · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
          exact (mem_padRange_iff φ 0 (g - 1) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
        · apply List.mem_append_right
          exact (mem_padRange_iff φ (g - 1) (g + 1) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
  | varA y =>
    dsimp only [realPrefix]
    refine ⟨?_, ?_, ?_⟩
    · repeat rw [List.nodup_append]
      refine ⟨⟨⟨?_, nodup_padRange φ 0 (g - 1) (by omega), ?_⟩, List.nodup_singleton _, ?_⟩,
        nodup_padRange φ (g - 1) (g + 1) (by omega), ?_⟩
      · simp
      · intro x hx y hy heq; subst heq
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnot_inr_pad _ _ _ _ hy
        · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hy
      · intro x hx y hy heq; rw [List.mem_singleton.mp hy] at heq; subst heq
        rcases List.mem_append.mp hx with hx | hx
        · simp at hx
        · exact hnot_inr_pad _ _ _ _ hx
      · intro x hx y hy heq; subst heq
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hnot_inr_pad _ _ _ _ hy
            · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hy
          · exact hdisj_pads 0 (g - 1) (g - 1) (g + 1) (by omega) (by omega) (by omega) _ hx _ hy rfl
        · rw [List.mem_singleton.mp hx] at hy; exact hnot_inr_pad _ _ _ _ hy
    · simp [hnot_inr_pad]
    · intro q
      have hq := q.isLt
      by_cases hlt : q.val < g - 1
      · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact (mem_padRange_iff φ 0 (g - 1) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
      · apply List.mem_append_right
        exact (mem_padRange_iff φ (g - 1) (g + 1) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by omega⟩
  | varB y t =>
    dsimp only [realPrefix]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp, nodup_padRange φ 0 (2 * g) (by omega), ?_⟩
      intro x hx z hz heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnot_inr_pad _ _ _ _ hz
      · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hz
    · simp [hnot_inr_pad]
    · intro q
      apply List.mem_append_right
      exact (mem_padRange_iff φ 0 (2 * g) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by have := q.isLt; omega⟩
  | varP y t =>
    dsimp only [realPrefix]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp, nodup_padRange φ 0 (2 * g) (by omega), ?_⟩
      intro x hx z hz heq; subst heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnot_inr_pad _ _ _ _ hz
      · rcases List.mem_singleton.mp hx with rfl; exact hnot_inr_pad _ _ _ _ hz
    · simp [hnot_inr_pad]
    · intro q
      apply List.mem_append_right
      exact (mem_padRange_iff φ 0 (2 * g) (by omega) (.inl q)).mpr ⟨q, rfl, by omega, by have := q.isLt; omega⟩

/-- Every `prefList φ hg x` is duplicate-free, excludes `x`, and contains every `y ≠ x`. -/
theorem prefList_props (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    (prefList φ hg x).Nodup ∧ x ∉ prefList φ hg x ∧ ∀ y : VInap φ g, y ≠ x → y ∈ prefList φ hg x := by
  cases x with
  | inl r =>
    unfold prefList
    have hr := r.isLt
    have h1 : ∀ z ∈ padCycleSlice φ (by omega) r 1 (g - 1),
        z ≠ .inl r ∧ z ≠ .inl (padMate (by omega) r) := by
      intro z hz
      rcases (mem_padCycleSlice_iff φ (by omega) r 1 (g - 1) z).mp hz with ⟨t, rfl⟩
      have ht := t.isLt
      constructor
      · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv
        have := mod_add_inj (M := 2 * g) (a := r.val) (t₁ := 1 + t.val) (t₂ := 0) (by omega) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.mod_eq_of_lt hr] using hv)
        omega
      · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [padMate] at hv
        have := mod_add_inj (M := 2 * g) (a := r.val) (t₁ := 1 + t.val) (t₂ := g) (by omega) (by omega) (by omega)
          (by simpa [Nat.add_assoc] using hv)
        omega
    have h2 : ∀ z ∈ padCycleSlice φ (by omega) r (g + 1) (g - 1),
        z ≠ .inl r ∧ z ≠ .inl (padMate (by omega) r) := by
      intro z hz
      rcases (mem_padCycleSlice_iff φ (by omega) r (g + 1) (g - 1) z).mp hz with ⟨t, rfl⟩
      have ht := t.isLt
      constructor
      · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv
        have := mod_add_inj (M := 2 * g) (a := r.val) (t₁ := g + 1 + t.val) (t₂ := 0) (by omega) (by omega) (by omega)
          (by simpa [Nat.add_assoc, Nat.mod_eq_of_lt hr] using hv)
        omega
      · intro h; have hv := congrArg Fin.val (Sum.inl.inj h); dsimp [padMate] at hv
        have := mod_add_inj (M := 2 * g) (a := r.val) (t₁ := g + 1 + t.val) (t₂ := g) (by omega) (by omega) (by omega)
          (by simpa [Nat.add_assoc] using hv)
        omega
    have h12 : ∀ a ∈ padCycleSlice φ (by omega) r 1 (g - 1),
        ∀ b ∈ padCycleSlice φ (by omega) r (g + 1) (g - 1), a ≠ b := by
      intro a ha b hb heq; subst heq
      rcases (mem_padCycleSlice_iff φ (by omega) r 1 (g - 1) a).mp ha with ⟨t₁, rfl⟩
      rcases (mem_padCycleSlice_iff φ (by omega) r (g + 1) (g - 1) _).mp hb with ⟨t₂, h⟩
      have hv := congrArg Fin.val (Sum.inl.inj h); dsimp at hv
      have := mod_add_inj (M := 2 * g) (a := r.val) (t₁ := 1 + t₁.val) (t₂ := g + 1 + t₂.val)
        (by omega) (by have := t₁.isLt; omega) (by have := t₂.isLt; omega)
        (by simpa [Nat.add_assoc] using hv)
      omega
    have hnot_real : ∀ z ∈ (allReals φ).map (Sum.inr : RealV φ → VInap φ g), ∀ q : PadV g, z ≠ .inl q := by
      intro z hz q heq; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; cases heq
    refine ⟨?_, ?_, ?_⟩
    · repeat rw [List.nodup_append]
      refine ⟨⟨⟨List.nodup_singleton _, nodup_padCycleSlice φ (by omega) r 1 (g - 1) (by omega), ?_⟩,
        nodup_padCycleSlice φ (by omega) r (g + 1) (g - 1) (by omega), ?_⟩,
        (nodup_allReals φ).map (fun _ _ h => Sum.inr.inj h), ?_⟩
      · intro a ha b hb heq; rw [List.mem_singleton.mp ha] at heq; exact (h1 b hb).2 heq.symm
      · intro a ha b hb heq
        rcases List.mem_append.mp ha with ha | ha
        · rw [List.mem_singleton.mp ha] at heq; exact (h2 b hb).2 heq.symm
        · exact h12 a ha b hb heq
      · intro a ha b hb heq; subst heq
        rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_append.mp ha with ha | ha
          · rw [List.mem_singleton.mp ha] at hb; exact hnot_real _ hb _ rfl
          · rcases (mem_padCycleSlice_iff φ (by omega) r 1 (g - 1) _).mp ha with ⟨_, heq⟩
            rw [heq] at hb; exact hnot_real _ hb _ rfl
        · rcases (mem_padCycleSlice_iff φ (by omega) r (g + 1) (g - 1) _).mp ha with ⟨_, heq⟩
          rw [heq] at hb; exact hnot_real _ hb _ rfl
    · simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨⟨(padMate_ne (by omega) r).symm ∘ Sum.inl.inj, ?_⟩, ?_⟩, ?_⟩
      · intro h; exact (h1 _ h).1 rfl
      · intro h; exact (h2 _ h).1 rfl
      · intro h; exact hnot_real _ h r rfl
    · intro y hne
      cases y with
      | inr v =>
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨v, mem_allReals φ v, rfl⟩
      | inl q =>
        have hq := q.isLt
        have hne' : q.val ≠ r.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
        let d := (q.val + 2 * g - r.val) % (2 * g)
        have hd_lt : d < 2 * g := Nat.mod_lt _ (by omega)
        have hd_pos : 0 < d := by
          dsimp only [d]
          by_cases hge : r.val ≤ q.val
          · have : (q.val + 2 * g - r.val) % (2 * g) = q.val - r.val := by
              have e : q.val + 2 * g - r.val = (q.val - r.val) + 2 * g := by omega
              rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hq_eq : (r.val + d) % (2 * g) = q.val := by
          dsimp only [d]
          by_cases hge : r.val ≤ q.val
          · have e1 : (q.val + 2 * g - r.val) % (2 * g) = q.val - r.val := by
              have e : q.val + 2 * g - r.val = (q.val - r.val) + 2 * g := by omega
              rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [e1, show r.val + (q.val - r.val) = q.val by omega, Nat.mod_eq_of_lt hq]
          · have hm : (q.val + 2 * g - r.val) % (2 * g) = q.val + 2 * g - r.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [hm]
            have e : r.val + (q.val + 2 * g - r.val) = q.val + 2 * g := by omega
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
        by_cases hdg : d = g
        · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          rw [List.mem_singleton]; congr 1; apply Fin.ext
          dsimp [padMate]; rw [← hq_eq, hdg]
        · by_cases hlt : d < g
          · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
            rw [mem_padCycleSlice_iff]
            refine ⟨⟨d - 1, by omega⟩, ?_⟩
            congr 1; apply Fin.ext; dsimp
            rw [show r.val + 1 + (d - 1) = r.val + d by omega, hq_eq]
          · apply List.mem_append_left; apply List.mem_append_right
            rw [mem_padCycleSlice_iff]
            refine ⟨⟨d - (g + 1), by omega⟩, ?_⟩
            congr 1; apply Fin.ext; dsimp
            rw [show r.val + (g + 1) + (d - (g + 1)) = r.val + d by omega, hq_eq]
  | inr u =>
    rcases realPrefix_props φ hg u with ⟨hnodup, hnotself, hpads⟩
    unfold prefList finishReal
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, ((nodup_allReals φ).filter _).map (fun _ _ h => Sum.inr.inj h), ?_⟩
      intro a ha b hb heq; subst heq
      rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
      rw [List.mem_filter, Bool.and_eq_true, not_memB_eq_true_iff] at hw
      exact hw.2.2 ha
    · rw [List.mem_append]; push_neg
      refine ⟨hnotself, ?_⟩
      intro h; rcases List.mem_map.mp h with ⟨w, hw, heq⟩
      cases Sum.inr.inj heq
      rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.2.1 rfl
    · intro y hne
      cases y with
      | inl q => exact List.mem_append_left _ (hpads q)
      | inr w =>
        by_cases hm : Sum.inr w ∈ realPrefix φ hg u
        · exact List.mem_append_left _ hm
        · apply List.mem_append_right
          refine List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨mem_allReals φ w, ?_⟩, rfl⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, not_memB_eq_true_iff]
          exact ⟨fun heq => hne (congrArg Sum.inr heq), hm⟩

theorem fullList_nodup (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    (fullList φ hg x).Nodup := by
  rcases prefList_props φ hg x with ⟨hn, hns, _⟩
  unfold fullList
  rw [List.nodup_append]
  exact ⟨hn, List.nodup_singleton x, fun a ha b hb heq => by rw [List.mem_singleton.mp hb] at heq; exact hns (heq ▸ ha)⟩

theorem mem_fullList (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x y : VInap φ g) :
    y ∈ fullList φ hg x := by
  unfold fullList
  by_cases h : y = x
  · subst h; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · exact List.mem_append_left _ ((prefList_props φ hg x).2.2 y h)

theorem fullList_length (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    (fullList φ hg x).length = 2 * g + 27 * φ.clauses.length := by
  have hcard : (fullList φ hg x).toFinset = Finset.univ := by
    ext y; simp [mem_fullList]
  have h1 : (fullList φ hg x).length = (fullList φ hg x).toFinset.card :=
    (List.toFinset_card_of_nodup (fullList_nodup φ hg x)).symm
  rw [h1, hcard, Finset.card_univ, card_VInap]

theorem prefList_length (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    (prefList φ hg x).length = 2 * g + 27 * φ.clauses.length - 1 := by
  have h := fullList_length φ hg x
  unfold fullList at h
  simp only [List.length_append, List.length_singleton] at h
  omega

private theorem idxOf_append_right_of_notMem {α : Type*} [BEq α] [LawfulBEq α]
    {a : α} {l₁ l₂ : List α} (h : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hns : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne, cond_false,
      List.length_cons, ih hns]
    omega

private theorem idxOf_append_left_of_mem {α : Type*} [BEq α] [LawfulBEq α]
    {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hmem : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm hxa)
      simp only [beq_eq_false_iff_ne.mpr hxa, cond_false, ih hmem]

theorem rankVal_self (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    rankVal φ hg x x = 2 * g + 27 * φ.clauses.length := by
  unfold rankVal fullList
  have hns := (prefList_props φ hg x).2.1
  rw [idxOf_append_right_of_notMem hns]
  simp [prefList_length φ hg x]; omega

theorem rankVal_bounds (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x y : VInap φ g) :
    1 ≤ rankVal φ hg x y ∧ rankVal φ hg x y ≤ 2 * g + 27 * φ.clauses.length := by
  unfold rankVal
  have hlt : (fullList φ hg x).idxOf y < (fullList φ hg x).length :=
    List.idxOf_lt_length_iff.mpr (mem_fullList φ hg x y)
  rw [fullList_length φ hg x] at hlt
  omega

theorem rankVal_inj (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    Function.Injective (rankVal φ hg x) := by
  intro y₁ y₂ heq
  unfold rankVal at heq
  have hidx : (fullList φ hg x).idxOf y₁ = (fullList φ hg x).idxOf y₂ := by omega
  have h1 : (fullList φ hg x).idxOf y₁ < (fullList φ hg x).length :=
    List.idxOf_lt_length_iff.mpr (mem_fullList φ hg x y₁)
  have h2 : (fullList φ hg x).idxOf y₂ < (fullList φ hg x).length :=
    List.idxOf_lt_length_iff.mpr (mem_fullList φ hg x y₂)
  have hg1 := getElem_idxOf_beq h1
  have hg2 := getElem_idxOf_beq h2
  rw [← hg1, ← hg2]; simp only [hidx]

/-- The complete strict preference profile `inapproxProfile φ hg : CompleteProfile (2 * g + 27 * φ.clauses.length)`. -/
noncomputable def inapproxProfile (φ : Formula) {g : ℕ} (hg : 2 ≤ g) :
    CompleteProfile (2 * g + 27 * φ.clauses.length) where
  rank i :=
    let e := vInapEquiv φ g
    let f : Fin (2 * g + 27 * φ.clauses.length) → Fin (2 * g + 27 * φ.clauses.length) :=
      fun j => ⟨rankVal φ hg (e i) (e j) - 1, by
        have hb := rankVal_bounds φ hg (e i) (e j); omega⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h; dsimp [f] at hv
      have hb1 := (rankVal_bounds φ hg (e i) (e j₁)).1
      have hb2 := (rankVal_bounds φ hg (e i) (e j₂)).1
      exact e.injective (rankVal_inj φ hg (e i) (by omega))
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  self_last i := by
    dsimp only [Equiv.ofBijective_apply]
    rw [rankVal_self φ hg]
    omega

theorem inapproxProfile_partnerRank (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    (i j : Fin (2 * g + 27 * φ.clauses.length)) :
    (inapproxProfile φ hg).partnerRank i j = rankVal φ hg (vInapEquiv φ g i) (vInapEquiv φ g j) := by
  unfold CompleteProfile.partnerRank inapproxProfile
  dsimp only [Equiv.ofBijective_apply]
  have hb := (rankVal_bounds φ hg (vInapEquiv φ g i) (vInapEquiv φ g j)).1
  omega

/-- Transport `IsKStable` on `⊤` between `CompleteProfile` on `Fin N` and `rankVal` on `VInap φ g`. -/
theorem exists_isKStable_inapproxProfile_iff (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    (∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
        IsKStable ⊤ (inapproxProfile φ hg).partnerRank k μ) ↔
      (∃ μ : Matching (VInap φ g), IsKStable ⊤ (rankVal φ hg) k μ) := by
  let e := vInapEquiv φ g
  constructor
  · rintro ⟨μ, _, hnb⟩
    let μ' : Matching (VInap φ g) := ⟨e.symm.trans (μ.val.trans e), fun x => by
      simp only [Equiv.trans_apply]; rw [e.symm_apply_apply, μ.property, e.apply_symm_apply]⟩
    refine ⟨μ', fun x => by by_cases h : μ'.val x = x; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro x y ⟨hxy, hne, h1, h2⟩
    apply hnb (e.symm x) (e.symm y)
    refine ⟨fun heq => hxy (e.symm.injective heq), ?_, ?_, ?_⟩
    · intro heq; apply hne; show e (μ.val (e.symm x)) = y; rw [heq, e.apply_symm_apply]
    · rw [inapproxProfile_partnerRank, inapproxProfile_partnerRank, e.apply_symm_apply, e.apply_symm_apply]
      simpa [μ', Equiv.trans_apply] using h1
    · rw [inapproxProfile_partnerRank, inapproxProfile_partnerRank, e.apply_symm_apply, e.apply_symm_apply]
      simpa [μ', Equiv.trans_apply] using h2
  · rintro ⟨μ, _, hnb⟩
    let μ' : Matching (Fin (2 * g + 27 * φ.clauses.length)) := ⟨e.trans (μ.val.trans e.symm), fun i => by
      simp only [Equiv.trans_apply]; rw [e.apply_symm_apply, μ.property, e.symm_apply_apply]⟩
    refine ⟨μ', fun i => by by_cases h : μ'.val i = i; exact Or.inl h; exact Or.inr (Ne.symm h), ?_⟩
    intro i j ⟨hij, hne, h1, h2⟩
    apply hnb (e i) (e j)
    refine ⟨fun heq => hij (e.injective heq), ?_, ?_, ?_⟩
    · intro heq; apply hne; show e.symm (μ.val (e i)) = j; rw [heq, e.symm_apply_apply]
    · rw [inapproxProfile_partnerRank, inapproxProfile_partnerRank] at h1
      simpa [μ', e, Equiv.trans_apply] using h1
    · rw [inapproxProfile_partnerRank, inapproxProfile_partnerRank] at h2
      simpa [μ', e, Equiv.trans_apply] using h2


/-! ## Section 3: Exact Ranks and `g`-Soundness (`g`-Stable `→` Satisfiable) -/

private theorem rankVal_eq_of_mem_prefix {φ : Formula} {g : ℕ} (hg : 2 ≤ g)
    {x y : VInap φ g} {pre suf : List (VInap φ g)}
    (hfull : fullList φ hg x = pre ++ suf) (hmem : y ∈ pre) :
    rankVal φ hg x y = pre.idxOf y + 1 := by
  unfold rankVal
  rw [hfull, idxOf_append_left_of_mem hmem]

private theorem rankVal_ge_of_notMem_prefix {φ : Formula} {g : ℕ} (hg : 2 ≤ g)
    {x y : VInap φ g} {pre suf : List (VInap φ g)}
    (hfull : fullList φ hg x = pre ++ suf) (hnot : y ∉ pre) :
    pre.length + 1 ≤ rankVal φ hg x y := by
  unfold rankVal
  rw [hfull, idxOf_append_right_of_notMem hnot]
  omega

private theorem mem_prefix_of_rankVal_le {φ : Formula} {g : ℕ} (hg : 2 ≤ g)
    {x y : VInap φ g} {pre suf : List (VInap φ g)}
    (hfull : fullList φ hg x = pre ++ suf) (hle : rankVal φ hg x y ≤ pre.length) :
    y ∈ pre := by
  by_contra hnot
  have hge := rankVal_ge_of_notMem_prefix hg hfull hnot
  omega

theorem rankVal_pad_mate (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (r : PadV g) :
    rankVal φ hg (.inl r) (.inl (padMate (by omega) r)) = 1 := by
  unfold rankVal fullList prefList
  simp

private theorem idxOf_cons_ne {α : Type*} [BEq α] [LawfulBEq α] {x a : α} {l : List α} (h : x ≠ a) :
    (x :: l).idxOf a = l.idxOf a + 1 := by
  simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr h]

theorem rankVal_pad_top_g (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (r : PadV g) {w : VInap φ g}
    (hne : w ≠ .inl (padMate (by omega) r)) (hle : rankVal φ hg (.inl r) w ≤ g) :
    ∃ q : PadV g, w = .inl q ∧ g < rankVal φ hg (.inl q) (.inl r) := by
  have hfull : fullList φ hg (.inl r) =
      ([Sum.inl (padMate (by omega) r)] ++ padCycleSlice φ (by omega) r 1 (g - 1)) ++
      (padCycleSlice φ (by omega) r (g + 1) (g - 1) ++ (allReals φ).map Sum.inr ++ [.inl r]) := by
    simp only [fullList, prefList, List.append_assoc]
  have hlen : ([Sum.inl (padMate (by omega) r)] ++ padCycleSlice φ (by omega) r 1 (g - 1)).length = g := by
    simp; omega
  have hmem := mem_prefix_of_rankVal_le hg hfull (y := w) (by omega)
  rcases List.mem_append.mp hmem with hm | hm
  · exact absurd (List.mem_singleton.mp hm) hne
  · rcases (mem_padCycleSlice_iff φ (by omega) r 1 (g - 1) w).mp hm with ⟨t, hw⟩
    set q : PadV g := ⟨(r.val + 1 + t.val) % (2 * g), Nat.mod_lt _ (by omega)⟩
    refine ⟨q, hw, ?_⟩
    have hfullq : fullList φ hg (.inl q) =
        ([.inl (padMate (by omega) q)] ++ padCycleSlice φ (by omega) q 1 (g - 1)) ++
        (padCycleSlice φ (by omega) q (g + 1) (g - 1) ++ (allReals φ).map Sum.inr ++ [.inl q]) := by
      simp only [fullList, prefList, List.append_assoc]
    have hlenq : ([Sum.inl (padMate (by omega) q)] ++ padCycleSlice φ (by omega) q 1 (g - 1)).length = g := by
      simp; omega
    have hnot : (Sum.inl r : VInap φ g) ∉
        [Sum.inl (padMate (by omega) q)] ++ padCycleSlice φ (by omega) q 1 (g - 1) := by
      intro hm'
      have hr := r.isLt
      have ht := t.isLt
      rcases List.mem_append.mp hm' with h1 | h2
      · have hv := congrArg Fin.val (Sum.inl.inj (List.mem_singleton.mp h1))
        dsimp [padMate, q] at hv
        have hmod : (r.val + (1 + t.val + g)) % (2 * g) = (r.val + 0) % (2 * g) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hr]
          conv_rhs => rw [hv]
          rw [Nat.add_mod ((r.val + 1 + t.val) % (2 * g)) g, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have := mod_add_inj (by omega) (by omega) (by omega) hmod
        omega
      · rcases (mem_padCycleSlice_iff φ (by omega) q 1 (g - 1) (.inl r)).mp h2 with ⟨s, hs⟩
        have hs' := s.isLt
        have hv := congrArg Fin.val (Sum.inl.inj hs)
        dsimp [q] at hv
        have hmod : (r.val + (1 + t.val + 1 + s.val)) % (2 * g) = (r.val + 0) % (2 * g) := by
          have h1 : ((r.val + 1 + t.val) % (2 * g) + (1 + s.val)) % (2 * g) =
              (r.val + (1 + t.val + 1 + s.val)) % (2 * g) := by
            rw [Nat.add_mod ((r.val + 1 + t.val) % (2 * g)), Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have h2 : ((r.val + 1 + t.val) % (2 * g) + 1 + s.val) % (2 * g) =
              ((r.val + 1 + t.val) % (2 * g) + (1 + s.val)) % (2 * g) := by congr 1; omega
          calc (r.val + (1 + t.val + 1 + s.val)) % (2 * g)
              = ((r.val + 1 + t.val) % (2 * g) + (1 + s.val)) % (2 * g) := h1.symm
            _ = ((r.val + 1 + t.val) % (2 * g) + 1 + s.val) % (2 * g) := h2.symm
            _ = r.val := hv.symm
            _ = (r.val + 0) % (2 * g) := by rw [Nat.add_zero, Nat.mod_eq_of_lt hr]
        have := mod_add_inj (by omega) (by omega) (by omega) hmod
        omega
    have hge := rankVal_ge_of_notMem_prefix hg hfullq hnot
    omega

theorem rankVal_cl_fNext (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) (j : Fin 3) :
    rankVal φ hg (.inr (.cl c j)) (.inr (.cl c (fNext j))) = 1 := by
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  cases portVertex φ c j <;> simp

theorem rankVal_cl_port (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) (j : Fin 3)
    {pv : RealV φ} (hpv : portVertex φ c j = some pv) :
    rankVal φ hg (.inr (.cl c j)) (.inr pv) = 2 := by
  have hne : (Sum.inr (.cl c (fNext j)) : VInap φ g) ≠ .inr pv := by
    intro h; have := Sum.inr.inj h; rw [← this] at hpv; exact portVertex_ne_cl φ c j c (fNext j) hpv
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  rw [hpv]
  simp only [List.cons_append, idxOf_cons_ne hne, List.idxOf_cons_self]

theorem rankVal_cl_fPrev (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) (j : Fin 3) :
    rankVal φ hg (.inr (.cl c j)) (.inr (.cl c (fPrev j))) = g + 1 := by
  have hnot_pad : ∀ (s l : ℕ) (hl : s + l ≤ 2 * g),
      (Sum.inr (.cl c (fPrev j)) : VInap φ g) ∉ padRange φ s l hl := by
    intro s l hl h; rcases (mem_padRange_iff φ s l hl _).mp h with ⟨_, hc, _, _⟩; cases hc
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  cases hpv : portVertex φ c j with
  | some pv =>
    have hne : pv ≠ .cl c (fPrev j) := by
      intro h; rw [h] at hpv; exact portVertex_ne_cl φ c j c (fPrev j) hpv
    have hnot : (Sum.inr (.cl c (fPrev j)) : VInap φ g) ∉
        [Sum.inr (.cl c (fNext j)), Sum.inr pv] ++ padRange φ 0 (g - 2) (by omega) := by
      simp [hnot_pad, (fNext_ne_fPrev j).symm, hne.symm]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        idxOf_append_right_of_notMem hnot]
    simp; omega
  | none =>
    have hnot : (Sum.inr (.cl c (fPrev j)) : VInap φ g) ∉
        [Sum.inr (.cl c (fNext j))] ++ padRange φ 0 (g - 1) (by omega) := by
      simp [hnot_pad, (fNext_ne_fPrev j).symm]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
        idxOf_append_right_of_notMem hnot]
    simp; omega

theorem rankVal_cl_le_g (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) (j : Fin 3)
    {w : VInap φ g} (hle : rankVal φ hg (.inr (.cl c j)) w ≤ g) :
    w = .inr (.cl c (fNext j)) ∨
    (∃ pv, portVertex φ c j = some pv ∧ w = .inr pv) ∨
    (∃ q : PadV g, w = .inl q) := by
  cases hpv : portVertex φ c j with
  | some pv =>
    have hfull : fullList φ hg (.inr (.cl c j)) =
        ([Sum.inr (.cl c (fNext j)), Sum.inr pv] ++ padRange φ 0 (g - 2) (by omega)) ++
        ([Sum.inr (.cl c (fPrev j))] ++ padRange φ (g - 2) (g + 2) (by omega) ++
         ((allReals φ).filter fun z => decide (z ≠ .cl c j) && !memB (.inr z) (realPrefix φ hg (.cl c j))).map Sum.inr ++
         [Sum.inr (.cl c j)]) := by
      simp only [fullList, prefList, finishReal, realPrefix, hpv, List.append_assoc]
    have hlen : ([Sum.inr (RealV.cl c (fNext j)), Sum.inr pv] ++ padRange (g := g) φ 0 (g - 2) (by omega)).length = g := by
      simp; omega
    have hmem := mem_prefix_of_rankVal_le hg hfull (y := w) (by omega)
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1
      · left; rfl
      · right; left; exact ⟨pv, rfl, List.mem_singleton.mp h1⟩
    · rcases (mem_padRange_iff φ 0 (g - 2) (by omega) w).mp h2 with ⟨q, rfl, _, _⟩
      right; right; exact ⟨q, rfl⟩
  | none =>
    have hfull : fullList φ hg (.inr (.cl c j)) =
        ([Sum.inr (RealV.cl c (fNext j))] ++ padRange φ 0 (g - 1) (by omega)) ++
        ([Sum.inr (RealV.cl c (fPrev j))] ++ padRange φ (g - 1) (g + 1) (by omega) ++
         ((allReals φ).filter fun z => decide (z ≠ .cl c j) && !memB (.inr z) (realPrefix φ hg (.cl c j))).map Sum.inr ++
         [Sum.inr (RealV.cl c j)]) := by
      simp only [fullList, prefList, finishReal, realPrefix, hpv, List.append_assoc]
    have hlen : ([Sum.inr (RealV.cl c (fNext j))] ++ padRange (g := g) φ 0 (g - 1) (by omega)).length = g := by
      simp; omega
    have hmem := mem_prefix_of_rankVal_le hg hfull (y := w) (by omega)
    rcases List.mem_append.mp hmem with h1 | h2
    · left; exact List.mem_singleton.mp h1
    · rcases (mem_padRange_iff φ 0 (g - 1) (by omega) w).mp h2 with ⟨q, rfl, _, _⟩
      right; right; exact ⟨q, rfl⟩

theorem rankVal_cl_ge_of_outside (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) (j : Fin 3)
    {w : VInap φ g} (h1 : w ≠ .inr (.cl c (fNext j))) (h2 : w ≠ .inr (.cl c (fPrev j)))
    (h3 : ∀ pv, portVertex φ c j = some pv → w ≠ .inr pv) (h4 : ∀ q : PadV g, w ≠ .inl q) :
    2 * g + 3 ≤ rankVal φ hg (.inr (.cl c j)) w := by
  have hfull : fullList φ hg (.inr (.cl c j)) = realPrefix φ hg (.cl c j) ++
      (((allReals φ).filter fun z => decide (z ≠ .cl c j) && !memB (.inr z) (realPrefix φ hg (.cl c j))).map Sum.inr ++
       [.inr (.cl c j)]) := by
    simp only [fullList, prefList, finishReal, List.append_assoc]
  have hnot_pad : ∀ (s l : ℕ) (hl : s + l ≤ 2 * g), w ∉ padRange φ s l hl := by
    intro s l hl hm; rcases (mem_padRange_iff φ s l hl w).mp hm with ⟨q, rfl, _, _⟩; exact h4 q rfl
  have hnot : w ∉ realPrefix φ hg (.cl c j) := by
    dsimp only [realPrefix]
    cases hpv : portVertex φ c j with
    | some pv => simp [h1, h2, h3 pv hpv, hnot_pad]
    | none => simp [h1, h2, hnot_pad]
  have hlen : 2 * g + 2 ≤ (realPrefix φ hg (.cl c j)).length := by
    dsimp only [realPrefix]
    cases portVertex φ c j <;> simp <;> omega
  have hge := rankVal_ge_of_notMem_prefix hg hfull hnot
  omega

theorem rankVal_varA_varB0 (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) :
    rankVal φ hg (.inr (.varA y)) (.inr (.varB y ⟨0, by decide⟩)) = 1 := by
  unfold rankVal fullList prefList finishReal realPrefix; simp

theorem rankVal_varA_varB1 (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) :
    rankVal φ hg (.inr (.varA y)) (.inr (.varB y ⟨1, by decide⟩)) = 2 := by
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  simp only [List.cons_append]
  rw [idxOf_cons_ne (by intro h; have := congrArg Fin.val (RealV.varB.inj (Sum.inr.inj h)).2; simp at this),
    List.idxOf_cons_self]

theorem rankVal_varA_negSlot (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) :
    rankVal φ hg (.inr (.varA y)) (.inr (.cl (negSlot φ y).1 (negSlot φ y).2)) = g + 2 := by
  have hnot_pad : (Sum.inr (.cl (negSlot φ y).1 (negSlot φ y).2) : VInap φ g) ∉
      padRange φ 0 (g - 1) (by omega) := by
    intro h; rcases (mem_padRange_iff φ 0 (g - 1) (by omega) _).mp h with ⟨_, hc, _, _⟩; cases hc
  have hnot : (Sum.inr (.cl (negSlot φ y).1 (negSlot φ y).2) : VInap φ g) ∉
      [.inr (.varB y ⟨0, by decide⟩), .inr (.varB y ⟨1, by decide⟩)] ++ padRange φ 0 (g - 1) (by omega) := by
    simp [hnot_pad]
  unfold rankVal fullList prefList finishReal realPrefix
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      idxOf_append_right_of_notMem hnot]
  simp; omega

theorem rankVal_varB_varA (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2) :
    rankVal φ hg (.inr (.varB y t)) (.inr (.varA y)) = 1 := by
  unfold rankVal fullList prefList finishReal realPrefix; simp

theorem rankVal_varB_varP (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2) :
    rankVal φ hg (.inr (.varB y t)) (.inr (.varP y t)) = 2 := by
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  simp only [List.cons_append]
  rw [idxOf_cons_ne (by intro h; cases h), List.idxOf_cons_self]

theorem rankVal_varB_ge_of_outside (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2)
    {w : VInap φ g} (h1 : w ≠ .inr (.varA y)) (h2 : w ≠ .inr (.varP y t))
    (h3 : ∀ q : PadV g, w ≠ .inl q) :
    2 * g + 3 ≤ rankVal φ hg (.inr (.varB y t)) w := by
  have hfull : fullList φ hg (.inr (.varB y t)) = realPrefix φ hg (.varB y t) ++
      (((allReals φ).filter fun z => decide (z ≠ .varB y t) && !memB (.inr z) (realPrefix φ hg (.varB y t))).map Sum.inr ++
       [.inr (.varB y t)]) := by
    simp only [fullList, prefList, finishReal, List.append_assoc]
  have hnot_pad : w ∉ padRange φ 0 (2 * g) (by omega) := by
    intro h; rcases (mem_padRange_iff φ 0 (2 * g) (by omega) w).mp h with ⟨q, rfl, _, _⟩; exact h3 q rfl
  have hnot : w ∉ realPrefix φ hg (.varB y t) := by
    dsimp only [realPrefix]; simp [h1, h2, hnot_pad]
  have hlen : (realPrefix φ hg (.varB y t)).length = 2 * g + 2 := by
    dsimp only [realPrefix]; simp
  have hge := rankVal_ge_of_notMem_prefix hg hfull hnot
  omega

theorem rankVal_varP_varB (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2) :
    rankVal φ hg (.inr (.varP y t)) (.inr (.varB y t)) = 1 := by
  unfold rankVal fullList prefList finishReal realPrefix; simp

theorem rankVal_varP_posSlot (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2) :
    rankVal φ hg (.inr (.varP y t)) (.inr (.cl (posSlot φ y t).1 (posSlot φ y t).2)) = 2 := by
  dsimp only [rankVal, fullList, prefList, finishReal, realPrefix]
  simp only [List.cons_append]
  rw [idxOf_cons_ne (by intro h; cases h), List.idxOf_cons_self]

/-- Pair-covering cardinality bound for a fixed-point-free involution `f` on `D`. -/
private theorem card_pair_bound {α : Type*} [DecidableEq α] (D G : Finset α) (f : α → α)
    (hfinv : ∀ x ∈ D, f (f x) = x) (hcover : ∀ x ∈ D, x ∈ G ∨ f x ∈ G) :
    D.card ≤ 2 * G.card := by
  have hsub : D ⊆ G ∪ G.image f := by
    intro x hx
    rcases hcover x hx with hxG | hfxG
    · exact Finset.mem_union_left _ hxG
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f x, hfxG, hfinv x hx⟩)
  calc D.card ≤ (G ∪ G.image f).card := Finset.card_le_card hsub
    _ ≤ G.card + (G.image f).card := Finset.card_union_le _ _
    _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * G.card := by omega

/-- **Lemma 1 (Pad Containment on `Q_g`)**: in every `g`-stable matching of `inapproxProfile φ hg`,
every pad in `Q_g` is matched to a pad in `Q_g`. -/
theorem lemma_pad_containment (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    {μ : Matching (VInap φ g)} (hμ : IsKStable ⊤ (rankVal φ hg) g μ) :
    ∀ r : PadV g, ∃ q : PadV g, μ.val (.inl r) = .inl q := by
  classical
  let m : PadV g → PadV g := padMate (by omega)
  let D : Finset (PadV g) := Finset.univ.filter fun p => μ.val (.inl p) ≠ .inl (m p)
  let Good : Finset (PadV g) := D.filter fun p => rankVal φ hg (.inl p) (μ.val (.inl p)) ≤ g
  have hD_mate : ∀ p ∈ D, m p ∈ D := by
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h; apply hp
    have := congrArg μ.val h
    dsimp only [m] at this
    rw [μ.property, padMate_padMate] at this
    exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ m p ∈ Good := by
    intro p hp
    by_contra h; push_neg at h; rcases h with ⟨hp1, hp2⟩
    have hgt1 : g < rankVal φ hg (.inl p) (μ.val (.inl p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : g < rankVal φ hg (.inl (m p)) (μ.val (.inl (m p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    have hne : μ.val (.inl p) ≠ .inl (m p) := (Finset.mem_filter.mp hp).2
    apply hμ.2 (.inl p) (.inl (m p))
    refine ⟨fun heq => padMate_ne (by omega) p (Sum.inl.inj heq).symm, hne, ?_, ?_⟩
    · rw [rankVal_pad_mate φ hg p]; omega
    · have hm : rankVal φ hg (.inl (m p)) (.inl p) = 1 := by
        simpa [m, padMate_padMate] using rankVal_pad_mate φ hg (m p)
      rw [hm]; omega
  have hle1 : D.card ≤ 2 * Good.card :=
    card_pair_bound D Good m (fun p _ => padMate_padMate (by omega) p) hcover
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, μ.val (.inl p) = .inl q := by
    intro p hp
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : rankVal φ hg (.inl p) (μ.val (.inl p)) ≤ g := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (.inl p) ≠ .inl (m p) := (Finset.mem_filter.mp hpD).2
    obtain ⟨q, hq_eq, hq_gt⟩ := rankVal_pad_top_g φ hg p hne_mate hple
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm
      have h1 : μ.val (.inl q) = .inl p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm
      have hr : rankVal φ hg (.inl q) (.inl p) = 1 := by rw [hqm]; exact rankVal_pad_mate φ hg q
      omega
    · intro hqG
      have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (.inl q) = .inl p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q; omega
  let f : PadV g → VInap φ g := fun p => μ.val (.inl p)
  have hsub_img : Good.image f ⊆ (D \ Good).image Sum.inl := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hfeq⟩ := hgood_img p hp
    exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcard_good : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => Sum.inl.inj (μ.val.injective heq)
  have hcard_sdiff : ((D \ Good).image (Sum.inl : PadV g → VInap φ g)).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun q₁ _ q₂ _ heq => Sum.inl.inj heq
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub_img
    rw [hcard_good, hcard_sdiff] at this; exact this
  have hsdiff_card : (D \ Good).card + Good.card = D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image Sum.inl :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_good, hcard_sdiff]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, _, hq⟩ := hgood_img p hpG; exact ⟨q, hq⟩
    · have hmem : (Sum.inl p : VInap φ g) ∈ (D \ Good).image Sum.inl :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      refine ⟨q, ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨m p, hpD⟩

/-- Corollary: no real vertex is matched to a pad in any `g`-stable matching. -/
theorem real_not_matched_pad (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    {μ : Matching (VInap φ g)} (hμ : IsKStable ⊤ (rankVal φ hg) g μ)
    (v : RealV φ) (q : PadV g) : μ.val (.inr v) ≠ .inl q := by
  intro heq
  obtain ⟨q', hq'⟩ := lemma_pad_containment φ hg hμ q
  have h1 : μ.val (.inl q) = .inr v := by rw [← heq, μ.property]
  rw [h1] at hq'
  cases hq'

/-- **Lemma 2 (Clause Rigidity)**: in every `g`-stable matching, every clause `c` has at least
one active slot `j` matched to its port vertex. -/
theorem lemma_clause_rigidity (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    {μ : Matching (VInap φ g)} (hμ : IsKStable ⊤ (rankVal φ hg) g μ) (c : ClauseId φ) :
    ∃ j : Fin 3, ∃ pv : RealV φ, portVertex φ c j = some pv ∧ μ.val (.inr (.cl c j)) = .inr pv := by
  by_contra hno
  push_neg at hno
  -- Not all three slots of `c` can be matched to other slots of `c` (odd cardinality 3).
  have hex : ∃ j : Fin 3, μ.val (.inr (.cl c j)) ≠ .inr (.cl c (fNext j)) ∧
      μ.val (.inr (.cl c j)) ≠ .inr (.cl c (fPrev j)) := by
    by_contra hall
    push_neg at hall
    have h0 := hall ⟨0, by decide⟩
    have h1 := hall ⟨1, by decide⟩
    have h2 := hall ⟨2, by decide⟩
    by_cases e01 : μ.val (.inr (.cl c ⟨0, by decide⟩)) = .inr (.cl c ⟨1, by decide⟩)
    · have e10 : μ.val (.inr (.cl c ⟨1, by decide⟩)) = .inr (.cl c ⟨0, by decide⟩) := by
        rw [← e01, μ.property]
      have h20 : μ.val (.inr (.cl c ⟨2, by decide⟩)) ≠ .inr (.cl c ⟨0, by decide⟩) := by
        intro h; have := congrArg μ.val h; rw [μ.property, e01] at this; cases this
      have h21 : μ.val (.inr (.cl c ⟨2, by decide⟩)) ≠ .inr (.cl c ⟨1, by decide⟩) := by
        intro h; have := congrArg μ.val h; rw [μ.property, e10] at this; cases this
      exact h21 (h2 h20)
    · have e02 : μ.val (.inr (.cl c ⟨0, by decide⟩)) = .inr (.cl c ⟨2, by decide⟩) := h0 e01
      have e20 : μ.val (.inr (.cl c ⟨2, by decide⟩)) = .inr (.cl c ⟨0, by decide⟩) := by
        rw [← e02, μ.property]
      have h12 : μ.val (.inr (.cl c ⟨1, by decide⟩)) ≠ .inr (.cl c ⟨2, by decide⟩) := by
        intro h; have := congrArg μ.val h; rw [μ.property, e20] at this; cases this
      have h10 : μ.val (.inr (.cl c ⟨1, by decide⟩)) ≠ .inr (.cl c ⟨0, by decide⟩) := by
        intro h; have := congrArg μ.val h; rw [μ.property, e02] at this; cases this
      exact h10 (h1 h12)
  rcases hex with ⟨j, hne_next, hne_prev⟩
  have hge := rankVal_cl_ge_of_outside φ hg c j hne_next hne_prev
    (fun pv hpv => hno j pv hpv) (real_not_matched_pad φ hg hμ (.cl c j))
  -- `(cl c j, cl c (fPrev j))` must `g`-block unless `cl c (fPrev j)` has rank `≤ g`.
  have hle_prev : rankVal φ hg (.inr (.cl c (fPrev j))) (μ.val (.inr (.cl c (fPrev j)))) ≤ g := by
    by_contra hgt
    apply hμ.2 (.inr (.cl c j)) (.inr (.cl c (fPrev j)))
    refine ⟨fun h => (fPrev_ne j).symm (RealV.cl.inj (Sum.inr.inj h)).2, hne_prev, ?_, ?_⟩
    · rw [rankVal_cl_fPrev φ hg c j]; omega
    · have hr : rankVal φ hg (.inr (.cl c (fPrev j))) (.inr (.cl c j)) = 1 := by
        have h := rankVal_cl_fNext φ hg c (fPrev j)
        rw [fNext_fPrev] at h; exact h
      rw [hr]; omega
  rcases rankVal_cl_le_g φ hg c (fPrev j) hle_prev with hm | ⟨pv, hpv, hm⟩ | ⟨q, hm⟩
  · rw [fNext_fPrev] at hm
    have h1 := congrArg μ.val hm; rw [μ.property] at h1
    exact hne_prev h1.symm
  · exact hno (fPrev j) pv hpv hm
  · exact real_not_matched_pad φ hg hμ (.cl c (fPrev j)) q hm

/-- **Lemma 3 (Variable Consistency)**: in every `g`-stable matching, no variable `y` can
simultaneously have its negative port `varA y` and a positive port `varP y t` matched to clauses. -/
theorem lemma_var_consistency (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    {μ : Matching (VInap φ g)} (hμ : IsKStable ⊤ (rankVal φ hg) g μ)
    (y : Occ φ) (t : Fin 2)
    (hA : μ.val (.inr (.varA y)) = .inr (.cl (negSlot φ y).1 (negSlot φ y).2))
    (hP : μ.val (.inr (.varP y t)) = .inr (.cl (posSlot φ y t).1 (posSlot φ y t).2)) :
    False := by
  have hneA : μ.val (.inr (.varB y t)) ≠ .inr (.varA y) := by
    intro h; have := congrArg μ.val h; rw [μ.property, hA] at this; cases this
  have hneP : μ.val (.inr (.varB y t)) ≠ .inr (.varP y t) := by
    intro h; have := congrArg μ.val h; rw [μ.property, hP] at this; cases this
  have hgeB := rankVal_varB_ge_of_outside φ hg y t hneA hneP
    (real_not_matched_pad φ hg hμ (.varB y t))
  apply hμ.2 (.inr (.varA y)) (.inr (.varB y t))
  refine ⟨(by intro h; cases h), (by rw [hA]; intro h; cases h), ?_, ?_⟩
  · rw [hA, rankVal_varA_negSlot φ hg y]
    fin_cases t
    · rw [show (⟨0, by decide⟩ : Fin 2) = ⟨0, by decide⟩ from rfl, rankVal_varA_varB0 φ hg y]; omega
    · rw [rankVal_varA_varB1 φ hg y]; omega
  · rw [rankVal_varB_varA φ hg y t]; omega

/-- **Soundness (`g`-stable `→` SAT)**: if `inapproxProfile φ hg` admits a `g`-stable matching,
then `φ` is satisfiable. -/
theorem isGStable_inapprox_imp_sat (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    (h : ∃ μ : Matching (VInap φ g), IsKStable ⊤ (rankVal φ hg) g μ) :
    φ.Satisfiable := by
  rcases h with ⟨μ, hμ⟩
  rw [← exact21Satisfiable_iff]
  refine ⟨fun y => !decide (μ.val (.inr (.varA y)) = .inr (.cl (negSlot φ y).1 (negSlot φ y).2)), fun c => ?_⟩
  obtain ⟨j, pv, hpv, hmu⟩ := lemma_clause_rigidity φ hg hμ c
  cases pv with
  | cl c' j' => exact absurd hpv (portVertex_ne_cl φ c j c' j')
  | varB y t => exact absurd hpv (portVertex_ne_varB φ c j y t)
  | varA y =>
    have hns := (portVertex_eq_varA_iff φ c j y).mp hpv
    have hA : μ.val (.inr (.varA y)) = .inr (.cl (negSlot φ y).1 (negSlot φ y).2) := by
      have h1 := congrArg μ.val hmu; rw [μ.property] at h1
      have hc : c = (negSlot φ y).1 := congrArg Prod.fst hns
      have hj : j = (negSlot φ y).2 := congrArg Prod.snd hns
      rw [← hc, ← hj]; exact h1.symm
    have hlit : clauseLit φ c j = some (y, false) := by
      have hc : c = (negSlot φ y).1 := congrArg Prod.fst hns
      have hj : j = (negSlot φ y).2 := congrArg Prod.snd hns
      rw [hc, hj]; unfold negSlot
      cases hs : signOf φ y <;> simp [clauseLit, hs, nextOcc_prevOcc]
    refine ⟨j, y, false, hlit, ?_⟩
    simp [hA]
  | varP y t =>
    have hps := (portVertex_eq_varP_iff φ c j y t).mp hpv
    have hP : μ.val (.inr (.varP y t)) = .inr (.cl (posSlot φ y t).1 (posSlot φ y t).2) := by
      have h1 := congrArg μ.val hmu; rw [μ.property] at h1
      have hc : c = (posSlot φ y t).1 := congrArg Prod.fst hps
      have hj : j = (posSlot φ y t).2 := congrArg Prod.snd hps
      rw [← hc, ← hj]; exact h1.symm
    have hneA : μ.val (.inr (.varA y)) ≠ .inr (.cl (negSlot φ y).1 (negSlot φ y).2) :=
      fun hA => lemma_var_consistency φ hg hμ y t hA hP
    have hlit : clauseLit φ c j = some (y, true) := by
      have hc : c = (posSlot φ y t).1 := congrArg Prod.fst hps
      have hj : j = (posSlot φ y t).2 := congrArg Prod.snd hps
      rw [hc, hj]; unfold posSlot
      fin_cases t
      · simp [clauseLit]
      · cases hs : signOf φ y <;> simp [clauseLit, hs, nextOcc_prevOcc]
    refine ⟨j, y, true, hlit, ?_⟩
    simp [hneA]


/-! ## Section 4: Completeness (Satisfiable `→` `2`-Stable Witness) -/

private theorem idxOf_filter_lt {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) (p : α → Bool) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true)
    (hlt : l.idxOf a < l.idxOf b) :
    (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := by
        intro heq; subst heq; simp at hlt
      simp only [List.filter_cons, hpa, ↓reduceIte, List.idxOf_cons_self, idxOf_cons_ne hxb]
      omega
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hxb : x ≠ b := by
        intro heq; subst heq
        rw [idxOf_cons_ne hxa, List.idxOf_cons_self] at hlt; omega
      have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
      rw [idxOf_cons_ne hxa, idxOf_cons_ne hxb] at hlt
      have ih' := ih hnd' ha' hb' (by omega)
      cases hpx : p x with
      | false => simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]; exact ih'
      | true =>
        simp only [List.filter_cons, hpx, ↓reduceIte, idxOf_cons_ne hxa, idxOf_cons_ne hxb]
        omega

private theorem idxOf_flatMap_lt {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {l : List α} {f : α → List β}
    (hdisj : ∀ x₁ x₂, x₁ ≠ x₂ → ∀ b, b ∈ f x₁ → b ∉ f x₂)
    {a₁ a₂ : α} {b₁ b₂ : β}
    (ha₁ : a₁ ∈ l) (ha₂ : a₂ ∈ l) (hlt : l.idxOf a₁ < l.idxOf a₂)
    (hb₁ : b₁ ∈ f a₁) (hb₂ : b₂ ∈ f a₂) :
    (l.flatMap f).idxOf b₁ < (l.flatMap f).idxOf b₂ := by
  induction l with
  | nil => cases ha₁
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    by_cases hxa₁ : x = a₁
    · subst hxa₁
      have hxa₂ : x ≠ a₂ := by intro heq; subst heq; simp at hlt
      have hnot : b₂ ∉ f x := fun h => hdisj x a₂ hxa₂ b₂ h hb₂
      rw [idxOf_append_left_of_mem hb₁, idxOf_append_right_of_notMem hnot]
      have hlt1 : (f x).idxOf b₁ < (f x).length := List.idxOf_lt_length_iff.mpr hb₁
      omega
    · have ha₁' : a₁ ∈ xs := (List.mem_cons.mp ha₁).resolve_left (Ne.symm hxa₁)
      have hxa₂ : x ≠ a₂ := by
        intro heq; subst heq; rw [idxOf_cons_ne hxa₁, List.idxOf_cons_self] at hlt; omega
      have ha₂' : a₂ ∈ xs := (List.mem_cons.mp ha₂).resolve_left (Ne.symm hxa₂)
      rw [idxOf_cons_ne hxa₁, idxOf_cons_ne hxa₂] at hlt
      have hn1 : b₁ ∉ f x := fun h => hdisj x a₁ hxa₁ b₁ h hb₁
      have hn2 : b₂ ∉ f x := fun h => hdisj x a₂ hxa₂ b₂ h hb₂
      rw [idxOf_append_right_of_notMem hn1, idxOf_append_right_of_notMem hn2]
      have := ih ha₁' ha₂' (by omega)
      omega

private theorem idxOf_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons]
    by_cases h : x = a
    · subst h; simp
    · rw [idxOf_cons_ne h, idxOf_cons_ne (fun heq => h (hf heq)), ih]

private theorem idxOf_finRange {n : ℕ} (i : Fin n) : (List.finRange n).idxOf i = i.val := by
  have h1 : (List.finRange n)[i.val]'(by simp) = i := List.getElem_finRange (by simp)
  have h2 := nodup_idxOf_getElem (List.nodup_finRange n) i.val (by simp)
  rw [h1] at h2; exact h2

private theorem allReals_idxOf_varB_lt (φ : Formula)
    {c₁ c₂ : Fin φ.clauses.length} {j₁ j₂ : Fin 3} {t₁ t₂ : Fin 2}
    (hlt : c₁.val < c₂.val) :
    (allReals φ).idxOf (.varB (c₁, j₁) t₁) < (allReals φ).idxOf (.varB (c₂, j₂) t₂) := by
  have hocc : (allOccs φ).idxOf (c₁, j₁) < (allOccs φ).idxOf (c₂, j₂) := by
    unfold allOccs
    apply idxOf_flatMap_lt
    · intro a b hab x hx hy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).1.symm
    · exact List.mem_finRange c₁
    · exact List.mem_finRange c₂
    · rw [idxOf_finRange, idxOf_finRange]; exact hlt
    · exact List.mem_map.mpr ⟨j₁, List.mem_finRange _, rfl⟩
    · exact List.mem_map.mpr ⟨j₂, List.mem_finRange _, rfl⟩
  have hvb : ((allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varB y))).idxOf (.varB (c₁, j₁) t₁) <
      ((allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varB y))).idxOf (.varB (c₂, j₂) t₂) := by
    apply idxOf_flatMap_lt
    · intro a b hab x hx hy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, heq⟩
      exact hab (RealV.varB.inj heq).1.symm
    · exact mem_allOccs φ (c₁, j₁)
    · exact mem_allOccs φ (c₂, j₂)
    · exact hocc
    · exact List.mem_map.mpr ⟨t₁, List.mem_finRange _, rfl⟩
    · exact List.mem_map.mpr ⟨t₂, List.mem_finRange _, rfl⟩
  have hnot_pre : ∀ (y : Occ φ) (t : Fin 2),
      RealV.varB y t ∉
        (allClauseIds φ).flatMap (fun c => (List.finRange 3).map (RealV.cl c)) ++
        (allOccs φ).map RealV.varA := by
    intro y t h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_flatMap.mp h with ⟨_, _, h'⟩
      rcases List.mem_map.mp h' with ⟨_, _, heq⟩; cases heq
    · rcases List.mem_map.mp h with ⟨_, _, heq⟩; cases heq
  have hmem_vb : ∀ (y : Occ φ) (t : Fin 2),
      RealV.varB y t ∈ (allOccs φ).flatMap (fun y => (List.finRange 2).map (RealV.varB y)) := fun y t =>
    List.mem_flatMap.mpr ⟨y, mem_allOccs φ y, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩
  unfold allReals
  rw [idxOf_append_left_of_mem (List.mem_append_right _ (hmem_vb _ _)),
      idxOf_append_left_of_mem (List.mem_append_right _ (hmem_vb _ _)),
      idxOf_append_right_of_notMem (hnot_pre _ _),
      idxOf_append_right_of_notMem (hnot_pre _ _)]
  omega

private theorem rankVal_varB_tail_lt (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    (y : Occ φ) (t : Fin 2)
    {c₁ c₂ : Fin φ.clauses.length} {j₁ j₂ : Fin 3} {t₁ t₂ : Fin 2}
    (hne1 : RealV.varB (c₁, j₁) t₁ ≠ RealV.varB y t)
    (hne2 : RealV.varB (c₂, j₂) t₂ ≠ RealV.varB y t)
    (hlt : c₁.val < c₂.val) :
    rankVal φ hg (.inr (.varB y t)) (.inr (.varB (c₁, j₁) t₁)) <
      rankVal φ hg (.inr (.varB y t)) (.inr (.varB (c₂, j₂) t₂)) := by
  have hnot_pre : ∀ (z : Occ φ) (s : Fin 2),
      (Sum.inr (RealV.varB z s) : VInap φ g) ∉ realPrefix φ hg (.varB y t) := by
    intro z s hm
    dsimp only [realPrefix] at hm
    rcases List.mem_append.mp hm with hm | hm
    · simp at hm
    · rcases (mem_padRange_iff φ 0 (2 * g) (by omega) _).mp hm with ⟨_, hc, _, _⟩; cases hc
  set p : RealV φ → Bool := fun w => decide (w ≠ .varB y t) && !memB (.inr w) (realPrefix φ hg (.varB y t))
  have hp1 : p (.varB (c₁, j₁) t₁) = true := by
    simp [p, hne1, not_memB_eq_true_iff.mpr (hnot_pre _ _)]
  have hp2 : p (.varB (c₂, j₂) t₂) = true := by
    simp [p, hne2, not_memB_eq_true_iff.mpr (hnot_pre _ _)]
  have hmem1 : (Sum.inr (.varB (c₁, j₁) t₁) : VInap φ g) ∈ ((allReals φ).filter p).map Sum.inr :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_allReals φ _, hp1⟩, rfl⟩
  have hmem2 : (Sum.inr (.varB (c₂, j₂) t₂) : VInap φ g) ∈ ((allReals φ).filter p).map Sum.inr :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_allReals φ _, hp2⟩, rfl⟩
  have hltf := idxOf_filter_lt (nodup_allReals φ) p (mem_allReals φ _) (mem_allReals φ _)
    hp1 hp2 (allReals_idxOf_varB_lt φ hlt)
  dsimp only [rankVal, fullList, prefList, finishReal]
  rw [idxOf_append_left_of_mem (List.mem_append_right _ hmem1),
      idxOf_append_left_of_mem (List.mem_append_right _ hmem2),
      idxOf_append_right_of_notMem (hnot_pre _ _),
      idxOf_append_right_of_notMem (hnot_pre _ _),
      idxOf_map_inj (fun _ _ h => Sum.inr.inj h),
      idxOf_map_inj (fun _ _ h => Sum.inr.inj h)]
  omega

theorem rankVal_varA_le_g (φ : Formula) {g : ℕ} (hg : 2 ≤ g) (y : Occ φ)
    {w : VInap φ g} (hle : rankVal φ hg (.inr (.varA y)) w ≤ g) :
    w = .inr (.varB y ⟨0, by decide⟩) ∨
    w = .inr (.varB y ⟨1, by decide⟩) ∨
    (∃ q : PadV g, w = .inl q) := by
  have hfull : fullList φ hg (.inr (.varA y)) =
      ([Sum.inr (RealV.varB y ⟨0, by decide⟩), Sum.inr (RealV.varB y ⟨1, by decide⟩)] ++
        padRange (g := g) φ 0 (g - 1) (by omega)) ++
      ([Sum.inr (RealV.cl (negSlot φ y).1 (negSlot φ y).2)] ++
        padRange (g := g) φ (g - 1) (g + 1) (by omega) ++
        ((allReals φ).filter fun z => decide (z ≠ .varA y) && !memB (.inr z) (realPrefix φ hg (.varA y))).map Sum.inr ++
        [Sum.inr (RealV.varA y)]) := by
    simp only [fullList, prefList, finishReal, realPrefix, List.append_assoc]
  have hlen : ([Sum.inr (RealV.varB y ⟨0, by decide⟩), Sum.inr (RealV.varB y ⟨1, by decide⟩)] ++
      padRange (g := g) φ 0 (g - 1) (by omega)).length = g + 1 := by
    simp; omega
  have hmem := mem_prefix_of_rankVal_le hg hfull (y := w) (by omega)
  rcases List.mem_append.mp hmem with h1 | h2
  · rcases List.mem_cons.mp h1 with rfl | h1
    · left; rfl
    · right; left; exact List.mem_singleton.mp h1
  · rcases (mem_padRange_iff φ 0 (g - 1) (by omega) w).mp h2 with ⟨q, rfl, _, _⟩
    right; right; exact ⟨q, rfl⟩

/-- Truth value of literal occurrence `y` under assignment `α`. -/
def betaVal (φ : Formula) (α : Fin φ.numVars → Bool) (y : Occ φ) : Bool :=
  α (varOf φ y) == signOf φ y

/-- Selected satisfied literal slot in source clause `c`. -/
def jStarOrig (φ : Formula) (α : Fin φ.numVars → Bool) (c : Fin φ.clauses.length) : Fin 3 :=
  if betaVal φ α (c, ⟨0, by decide⟩) then ⟨0, by decide⟩
  else if betaVal φ α (c, ⟨1, by decide⟩) then ⟨1, by decide⟩
  else ⟨2, by decide⟩

theorem betaVal_jStarOrig (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    (c : Fin φ.clauses.length) :
    betaVal φ α (c, jStarOrig φ α c) = true := by
  dsimp only [jStarOrig]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rcases hα c with ⟨j, hj⟩
    have hbj : betaVal φ α (c, j) = true := by
      unfold betaVal varOf signOf; exact beq_iff_eq.mpr hj
    fin_cases j
    · exact absurd hbj h0
    · exact absurd hbj h1
    · exact hbj

/-- Selected active slot in every clause of the exact `(2, 1)`-CNF. -/
def jStar (φ : Formula) (α : Fin φ.numVars → Bool) : ClauseId φ → Fin 3
  | .inl c => jStarOrig φ α c
  | .inr y => if α (varOf φ y) then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Pair leftover indices `{0, ..., m - 1}` in adjacent pairs `(2p, 2p + 1)`, fixing `m - 1` when `m` is odd. -/
def leftoverPartner (m : ℕ) (c : Fin m) : Fin m :=
  if c.val % 2 = 0 then
    if h : c.val + 1 < m then ⟨c.val + 1, h⟩ else c
  else ⟨c.val - 1, by omega⟩

theorem leftoverPartner_invol (m : ℕ) (c : Fin m) :
    leftoverPartner m (leftoverPartner m c) = c := by
  unfold leftoverPartner
  by_cases he : c.val % 2 = 0
  · simp only [he, ↓reduceIte]
    by_cases hlt : c.val + 1 < m
    · simp only [hlt, ↓reduceDIte]
      have ho : ¬ (c.val + 1) % 2 = 0 := by omega
      simp only [ho, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hlt, ↓reduceDIte, he, ↓reduceIte]
  · simp only [he, ↓reduceIte]
    have he2 : (c.val - 1) % 2 = 0 := by omega
    have hlt2 : c.val - 1 + 1 < m := by have := c.isLt; omega
    simp only [he2, ↓reduceIte, hlt2, ↓reduceDIte]
    exact Fin.ext (by dsimp only; omega)

theorem leftoverPartner_lt_of_lt {m : ℕ} {c₁ c₂ : Fin m}
    (hlt : c₁.val < c₂.val) (hne : leftoverPartner m c₁ ≠ c₂) :
    (leftoverPartner m c₁).val < c₂.val := by
  unfold leftoverPartner at hne ⊢
  by_cases he : c₁.val % 2 = 0
  · simp only [he, ↓reduceIte] at hne ⊢
    have hlt1 : c₁.val + 1 < m := by have := c₂.isLt; omega
    simp only [hlt1, ↓reduceDIte] at hne ⊢
    have hne' : c₁.val + 1 ≠ c₂.val := fun e => hne (Fin.ext e)
    omega
  · simp only [he, ↓reduceIte]
    omega

/-- Key `jStar` alignment lemmas linking `betaVal` to the active ports of `negSlot` and `posSlot`. -/
theorem jStar_negSlot_iff (φ : Formula) (α : Fin φ.numVars → Bool) (y : Occ φ) :
    jStar φ α (negSlot φ y).1 = (negSlot φ y).2 ↔ betaVal φ α y = false := by
  unfold negSlot jStar betaVal
  cases hs : signOf φ y
  · simp only [Bool.false_eq_true, ↓reduceIte, varOf_prevOcc]
    cases ha : α (varOf φ y) <;> simp
  · simp only [↓reduceIte]
    cases ha : α (varOf φ y) <;> simp

theorem jStar_posSlot_one_iff (φ : Formula) (α : Fin φ.numVars → Bool) (y : Occ φ) :
    jStar φ α (posSlot φ y ⟨1, by decide⟩).1 = (posSlot φ y ⟨1, by decide⟩).2 ↔
      betaVal φ α y = true := by
  have h1 : posSlot φ y ⟨1, by decide⟩ =
      if signOf φ y then (.inr (prevOcc φ y), ⟨1, by decide⟩) else (.inr y, ⟨0, by decide⟩) := by
    simp [posSlot]
  rw [h1]
  cases hs : signOf φ y
  · simp only [Bool.false_eq_true, ↓reduceIte, jStar, betaVal, hs]
    cases ha : α (varOf φ y) <;> simp
  · simp only [↓reduceIte, jStar, betaVal, hs, varOf_prevOcc]
    cases ha : α (varOf φ y) <;> simp

/-- The `2`-stable matching map on `VInap φ g` built from a satisfying assignment `α`. -/
def witMap (φ : Formula) (α : Fin φ.numVars → Bool) {g : ℕ} (hg : 2 ≤ g) :
    VInap φ g → VInap φ g
  | .inl r => .inl (padMate (by omega) r)
  | .inr (.cl c j) =>
      if j = jStar φ α c then
        match portVertex φ c j with
        | some pv => .inr pv
        | none => .inr (.cl c j)
      else if j = fNext (jStar φ α c) then
        .inr (.cl c (fPrev (jStar φ α c)))
      else
        .inr (.cl c (fNext (jStar φ α c)))
  | .inr (.varA y) =>
      if betaVal φ α y = false then
        .inr (.cl (negSlot φ y).1 (negSlot φ y).2)
      else if jStarOrig φ α y.1 = y.2 then
        .inr (.varB y ⟨0, by decide⟩)
      else
        .inr (.varB y ⟨1, by decide⟩)
  | .inr (.varB y t) =>
      if betaVal φ α y = false then
        .inr (.varP y t)
      else if jStarOrig φ α y.1 = y.2 then
        if t.val = 0 then .inr (.varA y)
        else .inr (.varB (leftoverPartner φ.clauses.length y.1,
            jStarOrig φ α (leftoverPartner φ.clauses.length y.1)) ⟨1, by decide⟩)
      else
        if t.val = 0 then .inr (.varP y ⟨0, by decide⟩)
        else .inr (.varA y)
  | .inr (.varP y t) =>
      if betaVal φ α y = false then
        .inr (.varB y t)
      else if t.val = 1 then
        .inr (.cl (posSlot φ y ⟨1, by decide⟩).1 (posSlot φ y ⟨1, by decide⟩).2)
      else if jStarOrig φ α y.1 = y.2 then
        .inr (.cl (posSlot φ y ⟨0, by decide⟩).1 (posSlot φ y ⟨0, by decide⟩).2)
      else
        .inr (.varB y ⟨0, by decide⟩)

theorem portVertex_jStar (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    (c : ClauseId φ) :
    (∃ y : Occ φ, portVertex φ c (jStar φ α c) = some (.varA y) ∧ betaVal φ α y = false) ∨
    (∃ y : Occ φ, portVertex φ c (jStar φ α c) = some (.varP y ⟨0, by decide⟩) ∧
      betaVal φ α y = true ∧ jStarOrig φ α y.1 = y.2) ∨
    (∃ y : Occ φ, portVertex φ c (jStar φ α c) = some (.varP y ⟨1, by decide⟩) ∧
      betaVal φ α y = true) := by
  cases c with
  | inl c₀ =>
    right; left
    refine ⟨(c₀, jStarOrig φ α c₀), ?_, betaVal_jStarOrig φ α hα c₀, rfl⟩
    rw [portVertex_eq_varP_iff]; rfl
  | inr z =>
    dsimp only [jStar]
    by_cases ha : α (varOf φ z) = true
    · simp only [ha, ↓reduceIte]
      set w := nextOcc φ z
      have haw : α (varOf φ w) = true := by rw [varOf_nextOcc]; exact ha
      cases hs : signOf φ w
      · left
        refine ⟨w, ?_, by unfold betaVal; simp [haw, hs]⟩
        rw [portVertex_eq_varA_iff]; unfold negSlot; simp [hs, w, prevOcc_nextOcc]
      · right; right
        refine ⟨w, ?_, by unfold betaVal; simp [haw, hs]⟩
        rw [portVertex_eq_varP_iff]; unfold posSlot; simp [hs, w, prevOcc_nextOcc]
    · simp only [ha]
      have haf : α (varOf φ z) = false := Bool.eq_false_iff.mpr ha
      cases hs : signOf φ z
      · right; right
        refine ⟨z, ?_, by unfold betaVal; simp [haf, hs]⟩
        rw [portVertex_eq_varP_iff]; unfold posSlot; simp [hs]
      · left
        refine ⟨z, ?_, by unfold betaVal; simp [haf, hs]⟩
        rw [portVertex_eq_varA_iff]; unfold negSlot; simp [hs]

theorem witMap_invol (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    witMap φ α hg (witMap φ α hg x) = x := by
  cases x with
  | inl r => simp [witMap]
  | inr u =>
    cases u with
    | cl c j =>
      dsimp only [witMap]
      by_cases h1 : j = jStar φ α c
      · subst h1; simp only [↓reduceIte]
        rcases portVertex_jStar φ α hα c with ⟨y, hpv, hb⟩ | ⟨y, hpv, hb, hj⟩ | ⟨y, hpv, hb⟩
        · rw [hpv]; dsimp only [witMap]; simp only [hb, ↓reduceIte]
          have hns := (portVertex_eq_varA_iff φ c (jStar φ α c) y).mp hpv
          have hc : c = (negSlot φ y).1 := congrArg Prod.fst hns
          have hj' : jStar φ α c = (negSlot φ y).2 := congrArg Prod.snd hns
          rw [← hc, ← hj']
        · rw [hpv]; dsimp only [witMap]; simp only [hb, Bool.true_eq_false, ↓reduceIte, hj]
          have hps := (portVertex_eq_varP_iff φ c (jStar φ α c) y ⟨0, by decide⟩).mp hpv
          have hc : c = (posSlot φ y ⟨0, by decide⟩).1 := congrArg Prod.fst hps
          have hj' : jStar φ α c = (posSlot φ y ⟨0, by decide⟩).2 := congrArg Prod.snd hps
          rw [← hc, ← hj']; simp
        · rw [hpv]; dsimp only [witMap]; simp only [hb, Bool.true_eq_false, ↓reduceIte]
          have hps := (portVertex_eq_varP_iff φ c (jStar φ α c) y ⟨1, by decide⟩).mp hpv
          have hc : c = (posSlot φ y ⟨1, by decide⟩).1 := congrArg Prod.fst hps
          have hj' : jStar φ α c = (posSlot φ y ⟨1, by decide⟩).2 := congrArg Prod.snd hps
          rw [← hc, ← hj']
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j = fNext (jStar φ α c)
        · subst h2; simp only [↓reduceIte]
          have hne1 : fPrev (jStar φ α c) ≠ jStar φ α c := by
            generalize jStar φ α c = s; fin_cases s <;> decide
          have hne2 : fPrev (jStar φ α c) ≠ fNext (jStar φ α c) := (fNext_ne_fPrev _).symm
          simp only [hne1, hne2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have h3 : j = fPrev (jStar φ α c) := by
            generalize jStar φ α c = s at h1 h2 ⊢
            fin_cases s <;> fin_cases j <;> simp_all [fNext, fPrev]
          subst h3
          have hne1 : fNext (jStar φ α c) ≠ jStar φ α c := by
            generalize jStar φ α c = s; fin_cases s <;> decide
          simp only [hne1, ↓reduceIte]
    | varA y =>
      by_cases hb : betaVal φ α y = false
      · have h1 : witMap φ α hg (.inr (.varA y)) = .inr (.cl (negSlot φ y).1 (negSlot φ y).2) := by
          simp [witMap, hb]
        rw [h1]
        have hj : (negSlot φ y).2 = jStar φ α (negSlot φ y).1 := ((jStar_negSlot_iff φ α y).mpr hb).symm
        have hpv : portVertex φ (negSlot φ y).1 (negSlot φ y).2 = some (.varA y) :=
          (portVertex_eq_varA_iff φ _ _ y).mpr rfl
        dsimp only [witMap]
        rw [if_pos hj, hpv]
      · by_cases hj : jStarOrig φ α y.1 = y.2 <;> simp [witMap, hb, hj]
    | varB y t =>
      by_cases hb : betaVal φ α y = false
      · simp [witMap, hb]
      · by_cases hj : jStarOrig φ α y.1 = y.2
        · fin_cases t
          · simp [witMap, hb, hj]
          · have hbc : betaVal φ α (leftoverPartner φ.clauses.length y.1,
                jStarOrig φ α (leftoverPartner φ.clauses.length y.1)) = true :=
              betaVal_jStarOrig φ α hα _
            have hstep : witMap φ α hg (.inr (.varB y ⟨1, by decide⟩)) =
                .inr (.varB (leftoverPartner φ.clauses.length y.1,
                  jStarOrig φ α (leftoverPartner φ.clauses.length y.1)) ⟨1, by decide⟩) := by
              simp [witMap, hb, hj]
            rw [hstep]
            simp only [witMap, hbc, Bool.true_eq_false, ↓reduceIte,
              show (⟨1, by decide⟩ : Fin 2).val = 0 ↔ False from by decide, leftoverPartner_invol]
            congr 2; exact Prod.ext rfl hj
        · fin_cases t <;> simp [witMap, hb, hj]
    | varP y t =>
      by_cases hb : betaVal φ α y = false
      · simp [witMap, hb]
      · have hbt : betaVal φ α y = true := Bool.eq_true_of_not_eq_false hb
        fin_cases t
        · by_cases hj : jStarOrig φ α y.1 = y.2
          · have hstep : witMap φ α hg (.inr (.varP y ⟨0, by decide⟩)) =
                .inr (.cl (posSlot φ y ⟨0, by decide⟩).1 (posSlot φ y ⟨0, by decide⟩).2) := by
              simp [witMap, hb, hj]
            rw [hstep]
            have hj' : (posSlot φ y ⟨0, by decide⟩).2 = jStar φ α (posSlot φ y ⟨0, by decide⟩).1 := by
              dsimp only [posSlot, jStar]; exact hj.symm
            have hpv : portVertex φ (posSlot φ y ⟨0, by decide⟩).1 (posSlot φ y ⟨0, by decide⟩).2 =
                some (.varP y ⟨0, by decide⟩) := (portVertex_eq_varP_iff φ _ _ y ⟨0, by decide⟩).mpr rfl
            dsimp only [witMap]
            rw [if_pos hj', hpv]
          · simp [witMap, hb, hj]
        · have hstep : witMap φ α hg (.inr (.varP y ⟨1, by decide⟩)) =
              .inr (.cl (posSlot φ y ⟨1, by decide⟩).1 (posSlot φ y ⟨1, by decide⟩).2) := by
            simp [witMap, hb]
          rw [hstep]
          have hj' : (posSlot φ y ⟨1, by decide⟩).2 = jStar φ α (posSlot φ y ⟨1, by decide⟩).1 :=
            ((jStar_posSlot_one_iff φ α y).mpr hbt).symm
          have hpv : portVertex φ (posSlot φ y ⟨1, by decide⟩).1 (posSlot φ y ⟨1, by decide⟩).2 =
              some (.varP y ⟨1, by decide⟩) := (portVertex_eq_varP_iff φ _ _ y ⟨1, by decide⟩).mpr rfl
          dsimp only [witMap]
          rw [if_pos hj', hpv]


private theorem leftoverPartner_ne_of_lt {m : ℕ} {c₁ c₂ : Fin m} (hlt : c₁.val < c₂.val) :
    leftoverPartner m c₁ ≠ c₁ := by
  intro h
  have hv := congrArg Fin.val h
  unfold leftoverPartner at hv
  by_cases he : c₁.val % 2 = 0
  · have hlt1 : c₁.val + 1 < m := by have := c₂.isLt; omega
    simp only [he, ↓reduceIte, hlt1, ↓reduceDIte] at hv
    omega
  · simp only [he, ↓reduceIte] at hv
    omega

private theorem rankVal_witMap_cl_jStar (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) :
    rankVal φ hg (.inr (.cl c (jStar φ α c))) (witMap φ α hg (.inr (.cl c (jStar φ α c)))) ≤ 2 := by
  dsimp only [witMap]
  simp only [↓reduceIte]
  rcases portVertex_jStar φ α hα c with ⟨y, hpv, _⟩ | ⟨y, hpv, _, _⟩ | ⟨y, hpv, _⟩ <;>
    rw [hpv, rankVal_cl_port φ hg c (jStar φ α c) hpv]

private theorem rankVal_witMap_varP (φ : Formula) (α : Fin φ.numVars → Bool)
    {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (t : Fin 2) :
    rankVal φ hg (.inr (.varP y t)) (witMap φ α hg (.inr (.varP y t))) ≤ 2 := by
  dsimp only [witMap]
  by_cases hb : betaVal φ α y = false
  · simp only [hb, ↓reduceIte]; rw [rankVal_varP_varB]; omega
  · simp only [hb, Bool.true_eq_false, ↓reduceIte]
    fin_cases t
    · simp only [show (⟨0, by decide⟩ : Fin 2).val = 1 ↔ False from by decide, ↓reduceIte]
      by_cases hj : jStarOrig φ α y.1 = y.2
      · simp only [hj, ↓reduceIte]; rw [rankVal_varP_posSlot]
      · simp only [hj, ↓reduceIte]; rw [rankVal_varP_varB]; omega
    · simp only [↓reduceIte]; rw [rankVal_varP_posSlot]

private theorem witMap_classify (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    {g : ℕ} (hg : 2 ≤ g) (x : VInap φ g) :
    rankVal φ hg x (witMap φ α hg x) ≤ 2 ∨
    (∃ c : ClauseId φ, x = .inr (.cl c (fPrev (jStar φ α c))) ∧
      rankVal φ hg x (witMap φ α hg x) = g + 1) ∨
    (∃ y : Occ φ, x = .inr (.varA y) ∧ betaVal φ α y = false ∧
      rankVal φ hg x (witMap φ α hg x) = g + 2) ∨
    (∃ c : Fin φ.clauses.length, x = .inr (.varB (c, jStarOrig φ α c) ⟨1, by decide⟩)) := by
  cases x with
  | inl r =>
    left; simp only [witMap]; rw [rankVal_pad_mate]; omega
  | inr u =>
    cases u with
    | cl c j =>
      by_cases h1 : j = jStar φ α c
      · subst h1; left; exact rankVal_witMap_cl_jStar φ α hα hg c
      · by_cases h2 : j = fNext (jStar φ α c)
        · subst h2; left
          have hstep : witMap φ α hg (.inr (.cl c (fNext (jStar φ α c)))) =
              .inr (.cl c (fPrev (jStar φ α c))) := by
            dsimp only [witMap]; simp only [h1, ↓reduceIte]
          rw [hstep]
          have hfn : fNext (fNext (jStar φ α c)) = fPrev (jStar φ α c) := by
            generalize jStar φ α c = s; fin_cases s <;> decide
          rw [← hfn, rankVal_cl_fNext]; omega
        · right; left
          have h3 : j = fPrev (jStar φ α c) := by
            generalize jStar φ α c = s at h1 h2 ⊢
            fin_cases s <;> fin_cases j <;> simp_all [fNext, fPrev]
          subst h3
          refine ⟨c, rfl, ?_⟩
          have hstep : witMap φ α hg (.inr (.cl c (fPrev (jStar φ α c)))) =
              .inr (.cl c (fNext (jStar φ α c))) := by
            dsimp only [witMap]; simp only [h1, h2, ↓reduceIte]
          rw [hstep]
          have hfp : fPrev (fPrev (jStar φ α c)) = fNext (jStar φ α c) := by
            generalize jStar φ α c = s; fin_cases s <;> decide
          rw [← hfp, rankVal_cl_fPrev]
    | varA y =>
      by_cases hb : betaVal φ α y = false
      · right; right; left
        refine ⟨y, rfl, hb, ?_⟩
        simp only [witMap, hb, ↓reduceIte]
        exact rankVal_varA_negSlot φ hg y
      · left
        dsimp only [witMap]; simp only [hb, Bool.true_eq_false, ↓reduceIte]
        by_cases hj : jStarOrig φ α y.1 = y.2
        · simp only [hj, ↓reduceIte]; rw [rankVal_varA_varB0]; omega
        · simp only [hj, ↓reduceIte]; rw [rankVal_varA_varB1]
    | varB y t =>
      by_cases hb : betaVal φ α y = false
      · left; simp only [witMap, hb, ↓reduceIte]; rw [rankVal_varB_varP]
      · by_cases hj : jStarOrig φ α y.1 = y.2
        · fin_cases t
          · left; simp only [witMap, hb, Bool.true_eq_false, hj, ↓reduceIte]; rw [rankVal_varB_varA]; omega
          · right; right; right
            refine ⟨y.1, ?_⟩; congr 2; exact Prod.ext rfl hj.symm
        · left
          fin_cases t
          · simp only [witMap, hb, Bool.true_eq_false, hj, ↓reduceIte]; rw [rankVal_varB_varP]
          · simp only [witMap, hb, Bool.true_eq_false, hj, ↓reduceIte,
              show (⟨1, by decide⟩ : Fin 2).val = 0 ↔ False from by decide]; rw [rankVal_varB_varA]; omega
    | varP y t =>
      left; exact rankVal_witMap_varP φ α hg y t

private theorem no_2block_from_cl (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    {g : ℕ} (hg : 2 ≤ g) (c : ClauseId φ) {v : VInap φ g}
    (hle : rankVal φ hg (.inr (.cl c (fPrev (jStar φ α c)))) v ≤ g)
    (hvgt : ¬ rankVal φ hg v (witMap φ α hg v) ≤ 2) : False := by
  rcases rankVal_cl_le_g φ hg c (fPrev (jStar φ α c)) hle with rfl | ⟨pv, hpv, rfl⟩ | ⟨q, rfl⟩
  · have hfn : fNext (fPrev (jStar φ α c)) = jStar φ α c := by
      generalize jStar φ α c = s; fin_cases s <;> decide
    rw [hfn] at hvgt
    exact hvgt (rankVal_witMap_cl_jStar φ α hα hg c)
  · cases pv with
    | cl c' j' => exact portVertex_ne_cl φ c _ c' j' hpv
    | varB y t => exact portVertex_ne_varB φ c _ y t hpv
    | varP y t => exact hvgt (rankVal_witMap_varP φ α hg y t)
    | varA y =>
      have hns := (portVertex_eq_varA_iff φ c (fPrev (jStar φ α c)) y).mp hpv
      have hb : betaVal φ α y ≠ false := by
        intro hbf
        have hj := (jStar_negSlot_iff φ α y).mpr hbf
        have hc : c = (negSlot φ y).1 := congrArg Prod.fst hns
        have hj2 : fPrev (jStar φ α c) = (negSlot φ y).2 := congrArg Prod.snd hns
        rw [← hc, ← hj2] at hj
        have hne : jStar φ α c ≠ fPrev (jStar φ α c) := by
          generalize jStar φ α c = s; fin_cases s <;> decide
        exact hne hj
      apply hvgt
      dsimp only [witMap]; simp only [hb, Bool.true_eq_false, ↓reduceIte]
      by_cases hj : jStarOrig φ α y.1 = y.2
      · simp only [hj, ↓reduceIte]; rw [rankVal_varA_varB0]; omega
      · simp only [hj, ↓reduceIte]; rw [rankVal_varA_varB1]
  · apply hvgt; simp only [witMap]; rw [rankVal_pad_mate]; omega

private theorem no_2block_from_varA (φ : Formula) (α : Fin φ.numVars → Bool)
    {g : ℕ} (hg : 2 ≤ g) (y : Occ φ) (hb : betaVal φ α y = false) {v : VInap φ g}
    (hle : rankVal φ hg (.inr (.varA y)) v ≤ g)
    (hvgt : ¬ rankVal φ hg v (witMap φ α hg v) ≤ 2) : False := by
  rcases rankVal_varA_le_g φ hg y hle with rfl | rfl | ⟨q, rfl⟩
  · apply hvgt; simp only [witMap, hb, ↓reduceIte]; rw [rankVal_varB_varP]
  · apply hvgt; simp only [witMap, hb, ↓reduceIte]; rw [rankVal_varB_varP]
  · apply hvgt; simp only [witMap]; rw [rankVal_pad_mate]; omega

private theorem no_2block_leftovers (φ : Formula) (α : Fin φ.numVars → Bool)
    (hα : ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2)
    {g : ℕ} (hg : 2 ≤ g) {c₁ c₂ : Fin φ.clauses.length}
    (hlt : c₁.val < c₂.val)
    (hne_match : witMap φ α hg (.inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩)) ≠
      .inr (.varB (c₂, jStarOrig φ α c₂) ⟨1, by decide⟩))
    (himp : rankVal φ hg (.inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩))
        (.inr (.varB (c₂, jStarOrig φ α c₂) ⟨1, by decide⟩)) + 2 ≤
      rankVal φ hg (.inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩))
        (witMap φ α hg (.inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩)))) : False := by
  have hb1 : betaVal φ α (c₁, jStarOrig φ α c₁) = true := betaVal_jStarOrig φ α hα c₁
  set c₁' := leftoverPartner φ.clauses.length c₁
  have hstep : witMap φ α hg (.inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩)) =
      .inr (.varB (c₁', jStarOrig φ α c₁') ⟨1, by decide⟩) := by
    simp [witMap, hb1, c₁']
  rw [hstep] at hne_match himp
  have hne_c1' : c₁' ≠ c₂ := by
    intro h; apply hne_match; rw [h]
  have hlt' : c₁'.val < c₂.val := leftoverPartner_lt_of_lt hlt hne_c1'
  have hne1 : RealV.varB (c₁', jStarOrig φ α c₁') ⟨1, by decide⟩ ≠
      RealV.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩ := by
    intro h
    have := congrArg Prod.fst (RealV.varB.inj h).1
    exact leftoverPartner_ne_of_lt hlt this
  have hne2 : RealV.varB (c₂, jStarOrig φ α c₂) ⟨1, by decide⟩ ≠
      RealV.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩ := by
    intro h
    have := congrArg Fin.val (congrArg Prod.fst (RealV.varB.inj h).1)
    dsimp only at this
    omega
  have hrank := rankVal_varB_tail_lt φ hg (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩ hne1 hne2 hlt'
  omega

/-- **Completeness (SAT `→` `2`-stable)**: if `φ` is satisfiable, then `inapproxProfile φ hg`
admits a `2`-stable matching (for every `g ≥ 2`). -/
theorem sat_imp_is2Stable_inapprox (φ : Formula) {g : ℕ} (hg : 2 ≤ g)
    (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VInap φ g), IsKStable ⊤ (rankVal φ hg) 2 μ := by
  rcases hsat with ⟨α, hα⟩
  have hinvol : Function.Involutive (witMap φ α hg) := witMap_invol φ α hα hg
  let μ : Matching (VInap φ g) := ⟨hinvol.toPerm (witMap φ α hg), hinvol⟩
  refine ⟨μ, fun x => by
    by_cases h : μ.val x = x
    · exact Or.inl h
    · exact Or.inr (Ne.symm h), ?_⟩
  intro x y ⟨hxy, hne_match, hx_imp, hy_imp⟩
  have hμx : μ.val x = witMap φ α hg x := rfl
  have hμy : μ.val y = witMap φ α hg y := rfl
  rw [hμx] at hne_match hx_imp
  rw [hμy] at hy_imp
  have hx_gt : ¬ rankVal φ hg x (witMap φ α hg x) ≤ 2 := by
    intro hle; have := (rankVal_bounds φ hg x y).1; omega
  have hy_gt : ¬ rankVal φ hg y (witMap φ α hg y) ≤ 2 := by
    intro hle; have := (rankVal_bounds φ hg y x).1; omega
  rcases witMap_classify φ α hα hg x with hx1 | ⟨cx, rfl, hx2⟩ | ⟨yx, rfl, hbx, hx3⟩ | ⟨c₁, rfl⟩
  · exact hx_gt hx1
  · exact no_2block_from_cl φ α hα hg cx (by omega) hy_gt
  · exact no_2block_from_varA φ α hg yx hbx (by omega) hy_gt
  · rcases witMap_classify φ α hα hg y with hy1 | ⟨cy, rfl, hy2⟩ | ⟨yy, rfl, hby, hy3⟩ | ⟨c₂, rfl⟩
    · exact hy_gt hy1
    · exact no_2block_from_cl φ α hα hg cy (by omega) hx_gt
    · exact no_2block_from_varA φ α hg yy hby (by omega) hx_gt
    · have hne_c : c₁.val ≠ c₂.val := by
        intro h; apply hxy; have hc : c₁ = c₂ := Fin.ext h; rw [hc]
      rcases Nat.lt_or_gt_of_ne hne_c with hlt | hgt
      · exact no_2block_leftovers φ α hα hg hlt hne_match hx_imp
      · have hne_match_sym : witMap φ α hg (.inr (.varB (c₂, jStarOrig φ α c₂) ⟨1, by decide⟩)) ≠
            .inr (.varB (c₁, jStarOrig φ α c₁) ⟨1, by decide⟩) := by
          intro h; apply hne_match
          have := congrArg (witMap φ α hg) h
          rw [witMap_invol φ α hα hg] at this
          exact this.symm
        exact no_2block_leftovers φ α hα hg hgt hne_match_sym hy_imp

/-! ## Section 5: Main Theorems — Optimal Inapproximability and Linear Thresholds on `K_N` -/

private theorem isKStable_mono {V : Type*} {G : SimpleGraph V} {rank : V → V → ℕ}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {μ : Matching V} (h : IsKStable G rank k₁ μ) :
    IsKStable G rank k₂ μ :=
  ⟨h.1, fun u v ⟨hadj, hne, h1, h2⟩ => h.2 u v ⟨hadj, hne, by omega, by omega⟩⟩

/-- **Core Gap Theorem (`K(I) ≤ 2` vs `K(I) ≥ g + 1`)**:
For every 3-SAT formula `φ` (with `m = φ.clauses.length`) and every `g ≥ 2`, the complete strict
profile `inapproxProfile φ hg : CompleteProfile (2 * g + 27 * m)` satisfies:
* If `φ` is satisfiable, it admits a `2`-stable matching.
* If it admits a `g`-stable matching, then `φ` is satisfiable. -/
theorem inapprox_gap (φ : Formula) {g : ℕ} (hg : 2 ≤ g) :
    (φ.Satisfiable →
      ∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
        IsKStable ⊤ (inapproxProfile φ hg).partnerRank 2 μ) ∧
    ((∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
        IsKStable ⊤ (inapproxProfile φ hg).partnerRank g μ) →
      φ.Satisfiable) := by
  constructor
  · intro hsat
    exact (exists_isKStable_inapproxProfile_iff φ hg 2).mpr (sat_imp_is2Stable_inapprox φ hg hsat)
  · intro h
    exact isGStable_inapprox_imp_sat φ hg ((exists_isKStable_inapproxProfile_iff φ hg g).mp h)

/-- **Uniform `k`-stability equivalence** for every `2 ≤ k ≤ g`. -/
theorem exists_isKStable_inapproxProfile_iff_sat (φ : Formula) {g k : ℕ}
    (hg : 2 ≤ g) (hk2 : 2 ≤ k) (hkg : k ≤ g) :
    (∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
      IsKStable ⊤ (inapproxProfile φ hg).partnerRank k μ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact (inapprox_gap φ hg).2 ⟨μ, isKStable_mono hkg hμ⟩
  · intro hsat
    obtain ⟨μ, hμ⟩ := (inapprox_gap φ hg).1 hsat
    exact ⟨μ, isKStable_mono hk2 hμ⟩

/-- Pad parameter `g = b + 2 + 27 * a * m` giving linear-size `N = 2b + 4 + (54a + 27)m`
for any rational threshold `c = a / b ∈ (0, 1 / 2)`. -/
def linearG (a b m : ℕ) : ℕ := b + 2 + 27 * a * m

theorem linearG_ge_two (a b m : ℕ) : 2 ≤ linearG a b m := by
  unfold linearG; omega

theorem linear_arith {a b m : ℕ} (ha : 0 < a) (hab : 2 * a < b) :
    let g := linearG a b m
    let N := 2 * g + 27 * m
    2 ≤ (a * N) / b ∧ a * N < b * g := by
  intro g N
  have h1 : 2 * b ≤ a * N := by
    have hNb : 2 * b ≤ N := by dsimp only [N, g, linearG]; omega
    calc 2 * b = 1 * (2 * b) := (Nat.one_mul _).symm
      _ ≤ a * N := Nat.mul_le_mul ha hNb
  have h2 : a * N < b * g := by
    have hba : 2 * a + 1 ≤ b := by omega
    have hbm : (2 * a + 1) * (27 * a * m) ≤ b * (27 * a * m) := Nat.mul_le_mul_right _ hba
    have hbb : 2 * a * b + 4 * a < b * b + 2 * b := by
      have : 2 * a * (b + 2) < b * (b + 2) := Nat.mul_lt_mul_of_pos_right hab (by omega)
      linarith
    have hLHS : a * N = 2 * a * b + 4 * a + (2 * a + 1) * (27 * a * m) := by
      dsimp only [N, g, linearG]; ring
    have hRHS : b * g = b * b + 2 * b + b * (27 * a * m) := by
      dsimp only [g, linearG]; ring
    omega
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr h1, h2⟩

/-- **Linear-Threshold NP-Hardness on `K_N` (`k = ⌊(a / b) * N⌋`, `0 < a / b < 1 / 2`)**:
For every fixed rational `0 < a / b < 1 / 2` and every 3-SAT formula `φ`, setting
`g = b + 2 + 27 * a * m` gives a complete strict profile on `N = 2b + 4 + (54a + 27)m` agents
that admits a `⌊(a * N) / b⌋`-stable matching if and only if `φ` is satisfiable. -/
theorem linear_threshold_iff (φ : Formula) {a b : ℕ} (ha : 0 < a) (hab : 2 * a < b) :
    let g := linearG a b φ.clauses.length
    let N := 2 * g + 27 * φ.clauses.length
    (∃ μ : Matching (Fin N),
      IsKStable ⊤ (inapproxProfile φ (linearG_ge_two a b φ.clauses.length)).partnerRank
        ((a * N) / b) μ) ↔
    φ.Satisfiable := by
  intro g N
  have ⟨hge2, hlt⟩ := linear_arith (m := φ.clauses.length) ha hab
  have hle : (a * N) / b ≤ g := by
    have : (a * N) / b < g := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm g b]; exact hlt)
    omega
  exact exists_isKStable_inapproxProfile_iff_sat φ (linearG_ge_two a b φ.clauses.length) hge2 hle

/-- **Optimal Inapproximability Gap (`K(I) ≤ 2` vs `K(I) > (a / b) * N`)**:
For every fixed rational `0 < a / b < 1 / 2` and every 3-SAT formula `φ`, the linear-size complete
strict profile on `N = 2b + 4 + (54a + 27)m` agents satisfies:
* `φ` satisfiable `→` admits a `2`-stable matching (`K(I) ≤ 2`),
* `φ` unsatisfiable `→` admits no `k`-stable matching for any `k ≤ (a / b) * N` (`K(I) > (a / b) * N`),
establishing `(a / (2 * b)) * N = (1 / 4 - ε) * N` NP-hardness of approximating `K(I)`. -/
theorem inapprox_ratio_gap (φ : Formula) {a b : ℕ} (ha : 0 < a) (hab : 2 * a < b) :
    let g := linearG a b φ.clauses.length
    let N := 2 * g + 27 * φ.clauses.length
    let p := inapproxProfile φ (linearG_ge_two a b φ.clauses.length)
    (φ.Satisfiable → ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank 2 μ) ∧
    (¬ φ.Satisfiable → ∀ k : ℕ, b * k ≤ a * N →
      ¬ ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank k μ) := by
  intro g N p
  refine ⟨(inapprox_gap φ (linearG_ge_two a b φ.clauses.length)).1, ?_⟩
  intro hunsat k hk ⟨μ, hμ⟩
  have hlt := (linear_arith (m := φ.clauses.length) ha hab).2
  have hkg : k ≤ g := by
    have : b * k < b * g := lt_of_le_of_lt hk hlt
    have : k < g := Nat.lt_of_mul_lt_mul_left this
    omega
  exact hunsat ((inapprox_gap φ (linearG_ge_two a b φ.clauses.length)).2 ⟨μ, isKStable_mono hkg hμ⟩)

/-- **Upper-side Dichotomy Bound (`c = 1 / 2` is always YES)**:
Every complete strict preference profile on `N ≥ 7` agents admits a `⌊(N - 1) / 2⌋`-stable
matching (from `RoommatesEven.Main`). -/
theorem always_yes_at_half {N : ℕ} (hN : 7 ≤ N) (p : CompleteProfile N) :
    ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank ((N - 1) / 2) μ := by
  obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 2 ∨ N = 2 * m + 1 := ⟨(N - 1) / 2, by omega⟩
  rcases hm with rfl | rfl
  · have h3 : 3 ≤ m := by omega
    have e : (2 * m + 2 - 1) / 2 = m := by omega
    rw [e]
    exact even_case h3 p
  · have h3 : 3 ≤ m := by omega
    have e : (2 * m + 1 - 1) / 2 = m := by omega
    rw [e]
    exact odd_case h3 p

end Roommates.Complexity.Inapprox
