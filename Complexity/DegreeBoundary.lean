import RoommatesGraph.Main
import RoommatesGraph.HighDegSharp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Sharp Degree Dichotomy for `k`-Stable Matching (`Δ ≤ 2k - 1` vs `Δ = 2k`)

For every fixed integer `k ≥ 2`:
* Every graph of maximum degree `Δ ≤ 2k - 1` always admits a `k`-stable matching
  (`degree_dichotomy_below`, from `Roommates.degreeThreshold_eq`).
* Deciding existence of a `k`-stable matching on graphs of maximum degree `Δ ≤ 2k`
  (in particular `Δ ≤ 4` for `k = 2`) reduces from 3-SAT
  (`exists_isKStable_deg2k_iff`, `deg2kGraph_degree_le`, `card_VDeg2k_le`).

External facts not formalized in Lean (needed to conclude NP-completeness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ (deg2kGraph φ k, deg2kProfile φ hk)` is computable in polynomial time
     (by inspection of the explicit constructive preference lists and linear size `card_VDeg2k_le`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time).
-/

namespace Roommates.Complexity.DegreeBoundary

open Roommates
open Roommates.HighDegSharp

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

/-- Number of `H_k` blocker gadgets attached to each real vertex host. -/
def numPads {φ : Formula} (k : ℕ) : RealV φ → ℕ
  | .cl c j => if (portVertex φ c j).isSome then 2 * k - 3 else 2 * k - 2
  | .varA _ => k - 1
  | .varB _ _ => k - 2
  | .varP _ _ => 0

/-- Full vertex set of the exact degree-`2k` instance: real vertices plus attached `H_k` gadgets. -/
abbrev VDeg2k (φ : Formula) (k : ℕ) :=
  RealV φ ⊕ (Σ h : RealV φ, Fin (numPads k h) × GadgetV k)

/-- Real-to-real adjacency on `RealV φ`. -/
def realAdj (φ : Formula) : RealV φ → RealV φ → Prop
  | .cl c j, .cl c' j' => c = c' ∧ (j' = fNext j ∨ j' = fPrev j)
  | .cl c j, v => portVertex φ c j = some v
  | .varA y, .cl c j => (c, j) = negSlot φ y
  | .varA y, .varB y' _ => y = y'
  | .varB y _, .varA y' => y = y'
  | .varB y t, .varP y' t' => y = y' ∧ t = t'
  | .varP y t, .varB y' t' => y = y' ∧ t = t'
  | .varP y t, .cl c j => (c, j) = posSlot φ y t
  | _, _ => False

instance (φ : Formula) : DecidableRel (realAdj φ) := by
  intro a b
  cases a <;> cases b <;> simp only [realAdj] <;> infer_instance

theorem realAdj_symm {φ : Formula} {a b : RealV φ} (h : realAdj φ a b) : realAdj φ b a := by
  cases a <;> cases b <;> simp only [realAdj] at h ⊢
  · rcases h with ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, Or.inr (fPrev_fNext _).symm⟩
    · exact ⟨rfl, Or.inl (fNext_fPrev _).symm⟩
  · exact (portVertex_eq_varA_iff φ _ _ _).mp h
  · exact absurd h (portVertex_ne_varB φ _ _ _ _)
  · exact (portVertex_eq_varP_iff φ _ _ _ _).mp h
  · exact (portVertex_eq_varA_iff φ _ _ _).mpr h
  · exact h.symm
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact (portVertex_eq_varP_iff φ _ _ _ _).mpr h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem realAdj_irrefl {φ : Formula} (a : RealV φ) : ¬ realAdj φ a a := by
  cases a <;> simp only [realAdj, not_false_eq_true]
  rintro ⟨_, h | h⟩
  · exact fNext_ne _ h.symm
  · exact fPrev_ne _ h.symm

/-- Adjacency relation on `VDeg2k φ k`. -/
def deg2kAdj (φ : Formula) (k : ℕ) : VDeg2k φ k → VDeg2k φ k → Prop
  | .inl a, .inl b => realAdj φ a b
  | .inl a, .inr ⟨h, _, .root⟩ => a = h
  | .inr ⟨h, _, .root⟩, .inl a => a = h
  | .inr ⟨h₁, i₁, u₁⟩, .inr ⟨h₂, i₂, u₂⟩ =>
      ∃ (heq : h₁ = h₂), (heq ▸ i₁ : Fin (numPads k h₂)) = i₂ ∧ gadgetAdj u₁ u₂
  | _, _ => False

instance (φ : Formula) (k : ℕ) : DecidableRel (deg2kAdj φ k) := by
  intro a b
  rcases a with a | ⟨h₁, i₁, u₁⟩ <;> rcases b with b | ⟨h₂, i₂, u₂⟩
  · exact inferInstanceAs (Decidable (realAdj φ a b))
  · cases u₂ <;> simp only [deg2kAdj] <;> infer_instance
  · cases u₁ <;> simp only [deg2kAdj] <;> infer_instance
  · simp only [deg2kAdj]
    by_cases hh : h₁ = h₂
    · subst hh
      exact if h : i₁ = i₂ ∧ gadgetAdj u₁ u₂ then
        isTrue ⟨rfl, h.1, h.2⟩
      else
        isFalse (fun ⟨_, hi, hu⟩ => h ⟨hi, hu⟩)
    · exact isFalse (fun ⟨heq, _, _⟩ => hh heq)

/-- The exact degree-`2k` acceptability graph for 3-SAT formula `φ`. -/
def deg2kGraph (φ : Formula) (k : ℕ) : SimpleGraph (VDeg2k φ k) where
  Adj := deg2kAdj φ k
  symm := by
    intro a b h
    rcases a with a | ⟨h₁, i₁, u₁⟩ <;> rcases b with b | ⟨h₂, i₂, u₂⟩ <;>
      simp only [deg2kAdj] at h ⊢
    · exact realAdj_symm h
    · cases u₂ <;> simp_all
    · cases u₁ <;> simp_all
    · rcases h with ⟨rfl, rfl, hu⟩
      exact ⟨rfl, rfl, gadgetAdj_symm hu⟩
  loopless := by
    intro a h
    rcases a with a | ⟨h₁, i₁, u₁⟩ <;> simp only [deg2kAdj] at h
    · exact realAdj_irrefl a h
    · rcases h with ⟨_, _, hu⟩
      exact gadgetAdj_irrefl u₁ hu

instance (φ : Formula) (k : ℕ) : DecidableRel (deg2kGraph φ k).Adj :=
  inferInstanceAs (DecidableRel (deg2kAdj φ k))

/-- Direct integer rank function on `VDeg2k φ k` (`k ≥ 2`). -/
def deg2kRank (φ : Formula) (k : ℕ) : VDeg2k φ k → VDeg2k φ k → ℕ
  | .inl (.cl c j), .inl v =>
      if v = .cl c j then 2 * k + 1
      else if v = .cl c (fNext j) then 1
      else if v = .cl c (fPrev j) then k + 1
      else if portVertex φ c j = some v then 2
      else 0
  | .inl (.cl c j), .inr ⟨h, idx, .root⟩ =>
      if h = .cl c j then
        if (portVertex φ c j).isSome then
          if idx.val < k - 2 then idx.val + 3 else idx.val + 4
        else
          if idx.val < k - 1 then idx.val + 2 else idx.val + 3
      else 0
  | .inl (.varA y), .inl v =>
      if v = .varA y then k + 3
      else if v = .varB y ⟨0, by decide⟩ then 1
      else if v = .varB y ⟨1, by decide⟩ then 2
      else if v = .cl (negSlot φ y).1 (negSlot φ y).2 then k + 2
      else 0
  | .inl (.varA y), .inr ⟨h, idx, .root⟩ =>
      if h = .varA y then idx.val + 3 else 0
  | .inl (.varB y t), .inl v =>
      if v = .varB y t then k + 1
      else if v = .varA y then 1
      else if v = .varP y t then 2
      else 0
  | .inl (.varB y t), .inr ⟨h, idx, .root⟩ =>
      if h = .varB y t then idx.val + 3 else 0
  | .inl (.varP y t), .inl v =>
      if v = .varP y t then 3
      else if v = .varB y t then 1
      else if v = .cl (posSlot φ y t).1 (posSlot φ y t).2 then 2
      else 0
  | .inr ⟨h, _, .root⟩, .inl a =>
      if a = h then 2 * k - 1 else 0
  | .inr ⟨h₁, i₁, u₁⟩, .inr ⟨h₂, i₂, u₂⟩ =>
      if heq : h₁ = h₂ then
        if (heq ▸ i₁ : Fin (numPads k h₂)) = i₂ then
          match u₁, u₂ with
          | .root, .root => 2 * k
          | .root, .x i => i.val + 1
          | .root, .y j => k + j.val
          | .x i, .root => 1
          | .x i, .x i' => if i' = i then k + 2 else 0
          | .x _, .y j => j.val + 2
          | .x _, .yLast => k + 1
          | .y _, .root => k
          | .y _, .x i => k + 1 + i.val
          | .y j, .y j' => if j' = j then 2 * k else if j'.val < j.val then j'.val + 2 else j'.val + 1
          | .y _, .yLast => 1
          | .yLast, .x i => k + i.val
          | .yLast, .y j => j.val + 1
          | .yLast, .yLast => 2 * k - 1
          | _, _ => 0
        else 0
      else 0
  | _, _ => 0

private theorem deg2kRank_self_pos {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (v : VDeg2k φ k) :
    1 ≤ deg2kRank φ k v v := by
  rcases v with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h, idx, u⟩
  · simp only [deg2kRank, ↓reduceIte]; omega
  · simp only [deg2kRank, ↓reduceIte]; omega
  · simp only [deg2kRank, ↓reduceIte]; omega
  · simp only [deg2kRank, ↓reduceIte]; omega
  · cases u <;> simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] <;> omega

/-- Explicit rank computation for every edge of `deg2kGraph`. -/
private theorem deg2kRank_bounds_of_adj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {u v : VDeg2k φ k} (h : (deg2kGraph φ k).Adj u v) :
    1 ≤ deg2kRank φ k u v ∧ deg2kRank φ k u v < deg2kRank φ k u u := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₁, i₁, u₁⟩
  · -- u = cl c j
    rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h₂, i₂, u₂⟩
    · rcases h with ⟨rfl, rfl | rfl⟩
      · simp only [deg2kRank, RealV.cl.injEq, true_and, fNext_ne j, ↓reduceIte]; omega
      · simp only [deg2kRank, RealV.cl.injEq, true_and, fPrev_ne j, (fNext_ne_fPrev j).symm, ↓reduceIte]; omega
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte, h]; omega
    · exact absurd h (portVertex_ne_varB φ c j y' t')
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte, h]; omega
    · cases u₂ <;> simp only [deg2kGraph, deg2kAdj] at h
      subst h
      have hi := i₂.isLt; simp only [numPads] at hi
      simp only [deg2kRank, ↓reduceIte]
      cases hp : (portVertex φ c j).isSome <;>
        simp only [hp, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> split_ifs <;> omega
  · -- u = varA y
    rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h₂, i₂, u₂⟩
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h
      have hc : c' = (negSlot φ y).1 := congrArg Prod.fst h
      have hj : j' = (negSlot φ y).2 := congrArg Prod.snd h
      subst hc; subst hj
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
    · cases h
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h; subst h
      fin_cases t'
      · simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
      · simp only [deg2kRank, reduceCtorEq, RealV.varB.injEq, true_and, ↓reduceIte]
        have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
        simp only [hne, ↓reduceIte]; omega
    · cases h
    · cases u₂ <;> simp only [deg2kGraph, deg2kAdj] at h
      subst h
      have hi := i₂.isLt; simp only [numPads] at hi
      simp only [deg2kRank, ↓reduceIte]; omega
  · -- u = varB y t
    rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h₂, i₂, u₂⟩
    · cases h
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h; subst h
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
    · cases h
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h; rcases h with ⟨rfl, rfl⟩
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
    · cases u₂ <;> simp only [deg2kGraph, deg2kAdj] at h
      subst h
      have hi := i₂.isLt; simp only [numPads] at hi
      simp only [deg2kRank, ↓reduceIte]; omega
  · -- u = varP y t
    rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h₂, i₂, u₂⟩
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h
      have hc : c' = (posSlot φ y t).1 := congrArg Prod.fst h
      have hj : j' = (posSlot φ y t).2 := congrArg Prod.snd h
      subst hc; subst hj
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
    · cases h
    · simp only [deg2kGraph, deg2kAdj, realAdj] at h; rcases h with ⟨rfl, rfl⟩
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
    · cases h
    · cases u₂ <;> simp only [deg2kGraph, deg2kAdj] at h
      subst h; exact i₂.elim0
  · -- u = gad h₁ i₁ u₁
    rcases v with a | ⟨h₂, i₂, u₂⟩
    · cases u₁ <;> simp only [deg2kGraph, deg2kAdj] at h
      subst h; simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
    · simp only [deg2kGraph, deg2kAdj] at h
      rcases h with ⟨rfl, rfl, hu⟩
      cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hu
      all_goals simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]
      all_goals first | omega | (split_ifs <;> omega)

private theorem deg2kRank_inj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u v₁ v₂ : VDeg2k φ k) (h₁ : (deg2kGraph φ k).Adj u v₁)
    (h₂ : (deg2kGraph φ k).Adj u v₂) (heq : deg2kRank φ k u v₁ = deg2kRank φ k u v₂) :
    v₁ = v₂ := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₀, i₀, u₀⟩
  · -- u = cl c j
    have hval : ∀ v, (deg2kGraph φ k).Adj (.inl (.cl c j)) v →
        (v = .inl (.cl c (fNext j)) ∧ deg2kRank φ k (.inl (.cl c j)) v = 1) ∨
        (v = .inl (.cl c (fPrev j)) ∧ deg2kRank φ k (.inl (.cl c j)) v = k + 1) ∨
        (∃ p, portVertex φ c j = some p ∧ v = .inl p ∧ deg2kRank φ k (.inl (.cl c j)) v = 2) ∨
        (∃ idx : Fin (numPads k (.cl c j)), v = .inr ⟨.cl c j, idx, .root⟩ ∧
          deg2kRank φ k (.inl (.cl c j)) v =
            if (portVertex φ c j).isSome then
              if idx.val < k - 2 then idx.val + 3 else idx.val + 4
            else
              if idx.val < k - 1 then idx.val + 2 else idx.val + 3) := by
      intro v hv
      rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h', i', u'⟩
      · rcases hv with ⟨rfl, rfl | rfl⟩
        · left; exact ⟨rfl, by simp [deg2kRank, fNext_ne j]⟩
        · right; left; exact ⟨rfl, by simp [deg2kRank, fPrev_ne j, (fNext_ne_fPrev j).symm]⟩
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv
        right; right; left; exact ⟨.varA y', hv, rfl, by simp [deg2kRank, hv]⟩
      · exact absurd hv (portVertex_ne_varB φ c j y' t')
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv
        right; right; left; exact ⟨.varP y' t', hv, rfl, by simp [deg2kRank, hv]⟩
      · cases u' <;> simp only [deg2kGraph, deg2kAdj] at hv
        subst hv
        right; right; right; exact ⟨i', rfl, by simp [deg2kRank]⟩
    rcases hval v₁ h₁ with ⟨rfl, hr₁⟩ | ⟨rfl, hr₁⟩ | ⟨p₁, hp₁, rfl, hr₁⟩ | ⟨idx₁, rfl, hr₁⟩ <;>
      rcases hval v₂ h₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hr₂⟩ | ⟨p₂, hp₂, rfl, hr₂⟩ | ⟨idx₂, rfl, hr₂⟩
    · rfl
    · omega
    · omega
    · rw [hr₁, hr₂] at heq; split_ifs at heq <;> omega
    · omega
    · rfl
    · omega
    · rw [hr₁, hr₂] at heq; split_ifs at heq <;> omega
    · omega
    · omega
    · rw [hp₁] at hp₂; cases hp₂; rfl
    · rw [hr₁, hr₂] at heq
      have hsome : (portVertex φ c j).isSome = true := by rw [hp₁]; rfl
      simp only [hsome, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [hr₁, hr₂] at heq; split_ifs at heq <;> omega
    · rw [hr₁, hr₂] at heq; split_ifs at heq <;> omega
    · rw [hr₁, hr₂] at heq
      have hsome : (portVertex φ c j).isSome = true := by rw [hp₂]; rfl
      simp only [hsome, ↓reduceIte] at heq; split_ifs at heq <;> omega
    · rw [hr₁, hr₂] at heq
      have hvaleq : idx₁.val = idx₂.val := by
        cases hsome : (portVertex φ c j).isSome <;>
          simp only [hsome, Bool.false_eq_true, ↓reduceIte] at heq <;> split_ifs at heq <;> omega
      have : idx₁ = idx₂ := Fin.ext hvaleq
      subst this; rfl
  · -- u = varA y
    have hval : ∀ v, (deg2kGraph φ k).Adj (.inl (.varA y)) v →
        (v = .inl (.varB y ⟨0, by decide⟩) ∧ deg2kRank φ k (.inl (.varA y)) v = 1) ∨
        (v = .inl (.varB y ⟨1, by decide⟩) ∧ deg2kRank φ k (.inl (.varA y)) v = 2) ∨
        (v = .inl (.cl (negSlot φ y).1 (negSlot φ y).2) ∧ deg2kRank φ k (.inl (.varA y)) v = k + 2) ∨
        (∃ idx : Fin (numPads k (.varA y)), v = .inr ⟨.varA y, idx, .root⟩ ∧
          deg2kRank φ k (.inl (.varA y)) v = idx.val + 3) := by
      intro v hv
      rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h', i', u'⟩
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv
        have hc : c' = (negSlot φ y).1 := congrArg Prod.fst hv
        have hj : j' = (negSlot φ y).2 := congrArg Prod.snd hv
        subst hc; subst hj
        right; right; left; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases hv
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv; subst hv
        fin_cases t'
        · left; exact ⟨rfl, by simp [deg2kRank]⟩
        · right; left; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases hv
      · cases u' <;> simp only [deg2kGraph, deg2kAdj] at hv; subst hv
        right; right; right; exact ⟨i', rfl, by simp [deg2kRank]⟩
    rcases hval v₁ h₁ with ⟨rfl, hr₁⟩ | ⟨rfl, hr₁⟩ | ⟨rfl, hr₁⟩ | ⟨idx₁, rfl, hr₁⟩ <;>
      rcases hval v₂ h₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hr₂⟩ | ⟨rfl, hr₂⟩ | ⟨idx₂, rfl, hr₂⟩
    all_goals first | rfl | (rw [hr₁, hr₂] at heq; first | omega |
      (have hi := idx₁.isLt; simp only [numPads] at hi; omega) |
      (have hi := idx₂.isLt; simp only [numPads] at hi; omega) |
      (have : idx₁ = idx₂ := Fin.ext (by omega); subst this; rfl))
  · -- u = varB y t
    have hval : ∀ v, (deg2kGraph φ k).Adj (.inl (.varB y t)) v →
        (v = .inl (.varA y) ∧ deg2kRank φ k (.inl (.varB y t)) v = 1) ∨
        (v = .inl (.varP y t) ∧ deg2kRank φ k (.inl (.varB y t)) v = 2) ∨
        (∃ idx : Fin (numPads k (.varB y t)), v = .inr ⟨.varB y t, idx, .root⟩ ∧
          deg2kRank φ k (.inl (.varB y t)) v = idx.val + 3) := by
      intro v hv
      rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h', i', u'⟩
      · cases hv
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv; subst hv
        left; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases hv
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv; rcases hv with ⟨rfl, rfl⟩
        right; left; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases u' <;> simp only [deg2kGraph, deg2kAdj] at hv; subst hv
        right; right; exact ⟨i', rfl, by simp [deg2kRank]⟩
    rcases hval v₁ h₁ with ⟨rfl, hr₁⟩ | ⟨rfl, hr₁⟩ | ⟨idx₁, rfl, hr₁⟩ <;>
      rcases hval v₂ h₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hr₂⟩ | ⟨idx₂, rfl, hr₂⟩
    all_goals first | rfl | (rw [hr₁, hr₂] at heq; first | omega |
      (have : idx₁ = idx₂ := Fin.ext (by omega); subst this; rfl))
  · -- u = varP y t
    have hval : ∀ v, (deg2kGraph φ k).Adj (.inl (.varP y t)) v →
        (v = .inl (.varB y t) ∧ deg2kRank φ k (.inl (.varP y t)) v = 1) ∨
        (v = .inl (.cl (posSlot φ y t).1 (posSlot φ y t).2) ∧ deg2kRank φ k (.inl (.varP y t)) v = 2) := by
      intro v hv
      rcases v with (⟨c', j'⟩ | y' | ⟨y', t'⟩ | ⟨y', t'⟩) | ⟨h', i', u'⟩
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv
        have hc : c' = (posSlot φ y t).1 := congrArg Prod.fst hv
        have hj : j' = (posSlot φ y t).2 := congrArg Prod.snd hv
        subst hc; subst hj
        right; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases hv
      · simp only [deg2kGraph, deg2kAdj, realAdj] at hv; rcases hv with ⟨rfl, rfl⟩
        left; exact ⟨rfl, by simp [deg2kRank]⟩
      · cases hv
      · cases u' <;> simp only [deg2kGraph, deg2kAdj] at hv; subst hv; exact i'.elim0
    rcases hval v₁ h₁ with ⟨rfl, hr₁⟩ | ⟨rfl, hr₁⟩ <;>
      rcases hval v₂ h₂ with ⟨rfl, hr₂⟩ | ⟨rfl, hr₂⟩
    all_goals first | rfl | (rw [hr₁, hr₂] at heq; omega)
  · -- u = gad h₀ i₀ u₀
    rcases v₁ with a₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with a₂ | ⟨h₂, i₂, u₂⟩
    · cases u₀ <;> simp only [deg2kGraph, deg2kAdj] at h₁ h₂; subst h₁; subst h₂; rfl
    · cases u₀ <;> simp only [deg2kGraph, deg2kAdj] at h₁ h₂
      subst h₁; rcases h₂ with ⟨rfl, rfl, hu₂⟩
      cases u₂ <;> simp only [gadgetAdj] at hu₂
      all_goals simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq; omega
    · cases u₀ <;> simp only [deg2kGraph, deg2kAdj] at h₁ h₂
      subst h₂; rcases h₁ with ⟨rfl, rfl, hu₁⟩
      cases u₁ <;> simp only [gadgetAdj] at hu₁
      all_goals simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq; omega
    · simp only [deg2kGraph, deg2kAdj] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl, hu₁⟩; rcases h₂ with ⟨rfl, rfl, hu₂⟩
      cases u₀ with
      | root =>
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hu₁ hu₂ <;>
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)
        · omega
        · omega
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)
      | x i =>
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hu₁ hu₂ <;>
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq
        · rfl
        · omega
        · omega
        · omega
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)
        · omega
        · omega
        · omega
        · rfl
      | y j =>
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hu₁ hu₂ <;>
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq
        · rfl
        · omega
        · simp only [hu₂.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · omega
        · omega
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)
        · simp only [hu₂.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · omega
        · simp only [hu₁.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · simp only [hu₁.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · simp only [hu₁.symm, hu₂.symm, ↓reduceIte] at heq
          split_ifs at heq <;> (first | omega | (congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)))
        · simp only [hu₁.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · omega
        · omega
        · simp only [hu₂.symm, ↓reduceIte] at heq; split_ifs at heq <;> omega
        · rfl
      | yLast =>
        cases u₁ <;> cases u₂ <;> simp only [gadgetAdj] at hu₁ hu₂ <;>
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at heq
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)
        · omega
        · omega
        · congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega)

private theorem deg2kRank_surj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u : VDeg2k φ k) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < deg2kRank φ k u u) :
    ∃ v, (deg2kGraph φ k).Adj u v ∧ deg2kRank φ k u v = r := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₀, i₀, u₀⟩
  · -- u = cl c j
    simp only [deg2kRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · refine ⟨.inl (.cl c (fNext j)), ⟨rfl, Or.inl rfl⟩, ?_⟩
      simp only [deg2kRank, RealV.cl.injEq, true_and, fNext_ne j, ↓reduceIte]; omega
    · by_cases hk1 : r = k + 1
      · refine ⟨.inl (.cl c (fPrev j)), ⟨rfl, Or.inr rfl⟩, ?_⟩
        simp only [deg2kRank, RealV.cl.injEq, true_and, fPrev_ne j, (fNext_ne_fPrev j).symm, ↓reduceIte]; omega
      · cases hp : portVertex φ c j with
        | some p =>
          have hsome : (portVertex φ c j).isSome = true := by rw [hp]; rfl
          by_cases h2 : r = 2
          · refine ⟨.inl p, ?_, ?_⟩
            · cases p with
              | cl c' j' => exact absurd hp (portVertex_ne_cl φ c j c' j')
              | varA y' => exact hp
              | varB y' t' => exact absurd hp (portVertex_ne_varB φ c j y' t')
              | varP y' t' => exact hp
            · cases p with
              | cl c' j' => exact absurd hp (portVertex_ne_cl φ c j c' j')
              | varA y' => simp [deg2kRank, hp, h2]
              | varB y' t' => exact absurd hp (portVertex_ne_varB φ c j y' t')
              | varP y' t' => simp [deg2kRank, hp, h2]
          · by_cases hlt : r < k + 1
            · refine ⟨.inr ⟨.cl c j, ⟨r - 3, by simp [numPads, hsome]; omega⟩, .root⟩, rfl, ?_⟩
              simp only [deg2kRank, hsome, ↓reduceIte]; split_ifs <;> omega
            · refine ⟨.inr ⟨.cl c j, ⟨r - 4, by simp [numPads, hsome]; omega⟩, .root⟩, rfl, ?_⟩
              simp only [deg2kRank, hsome, ↓reduceIte]; split_ifs <;> omega
        | none =>
          have hnone : (portVertex φ c j).isSome = false := by rw [hp]; rfl
          by_cases hlt : r < k + 1
          · refine ⟨.inr ⟨.cl c j, ⟨r - 2, by simp [numPads, hnone]; omega⟩, .root⟩, rfl, ?_⟩
            simp only [deg2kRank, hnone, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          · refine ⟨.inr ⟨.cl c j, ⟨r - 3, by simp [numPads, hnone]; omega⟩, .root⟩, rfl, ?_⟩
            simp only [deg2kRank, hnone, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · -- u = varA y
    simp only [deg2kRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · refine ⟨.inl (.varB y ⟨0, by decide⟩), rfl, ?_⟩; simp [deg2kRank, h1]
    · by_cases h2 : r = 2
      · refine ⟨.inl (.varB y ⟨1, by decide⟩), rfl, ?_⟩; simp [deg2kRank, h2]
      · by_cases hlast : r = k + 2
        · refine ⟨.inl (.cl (negSlot φ y).1 (negSlot φ y).2), rfl, ?_⟩
          simp [deg2kRank, hlast]
        · refine ⟨.inr ⟨.varA y, ⟨r - 3, by simp [numPads]; omega⟩, .root⟩, rfl, ?_⟩
          simp only [deg2kRank, ↓reduceIte]; omega
  · -- u = varB y t
    simp only [deg2kRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · refine ⟨.inl (.varA y), rfl, ?_⟩; simp [deg2kRank, h1]
    · by_cases h2 : r = 2
      · refine ⟨.inl (.varP y t), ⟨rfl, rfl⟩, ?_⟩; simp [deg2kRank, h2]
      · refine ⟨.inr ⟨.varB y t, ⟨r - 3, by simp [numPads]; omega⟩, .root⟩, rfl, ?_⟩
        simp only [deg2kRank, ↓reduceIte]; omega
  · -- u = varP y t
    simp only [deg2kRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · refine ⟨.inl (.varB y t), ⟨rfl, rfl⟩, ?_⟩; simp [deg2kRank, h1]
    · refine ⟨.inl (.cl (posSlot φ y t).1 (posSlot φ y t).2), rfl, ?_⟩
      simp only [deg2kRank, reduceCtorEq, ↓reduceIte]; omega
  · -- u = gad h₀ i₀ u₀
    cases u₀ with
    | root =>
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - 1, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
      · by_cases h2 : r ≤ 2 * k - 2
        · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - k, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
        · refine ⟨.inl h₀, rfl, ?_⟩
          simp only [deg2kRank, ↓reduceIte]; omega
    | x i =>
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · refine ⟨.inr ⟨h₀, i₀, .root⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
      · by_cases h2 : r ≤ k
        · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
        · refine ⟨.inr ⟨h₀, i₀, .yLast⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
    | y j =>
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · refine ⟨.inr ⟨h₀, i₀, .yLast⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
      · by_cases h2 : r ≤ j.val + 1
        · have hj' : (⟨r - 2, by omega⟩ : Fin (k - 1)) ≠ j := by
            intro heq; have hval : r - 2 = j.val := congrArg Fin.val heq; omega
          refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, hj'.symm⟩, ?_⟩
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hj']; split_ifs <;> omega
        · by_cases h3 : r ≤ k - 1
          · have hj' : (⟨r - 1, by omega⟩ : Fin (k - 1)) ≠ j := by
              intro heq; have hval : r - 1 = j.val := congrArg Fin.val heq; omega
            refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 1, by omega⟩⟩, ⟨rfl, rfl, hj'.symm⟩, ?_⟩
            simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hj']; split_ifs <;> omega
          · by_cases h4 : r = k
            · refine ⟨.inr ⟨h₀, i₀, .root⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
            · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - (k + 1), by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
              simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
    | yLast =>
      simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r ≤ k - 1
      · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 1, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
      · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - k, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega

/-- The exact degree-`2k` preference profile for 3-SAT formula `φ` (`k ≥ 2`). -/
def deg2kProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (deg2kGraph φ k) :=
  GraphProfile.ofSurj (deg2kRank φ k)
    (deg2kRank_self_pos hk)
    (fun _ _ h => (deg2kRank_bounds_of_adj hk h).1)
    (fun _ _ h => (deg2kRank_bounds_of_adj hk h).2)
    (fun u v₁ v₂ h₁ h₂ heq => deg2kRank_inj hk u v₁ v₂ h₁ h₂ heq)
    (fun u _ hr1 hr2 => deg2kRank_surj hk u hr1 hr2)

@[simp] theorem deg2kProfile_rank (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (deg2kProfile φ hk).rank = deg2kRank φ k := rfl

/-- Every vertex of `deg2kGraph φ k` has degree at most `2k` (`k ≥ 2`). -/
theorem deg2kGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : VDeg2k φ k) :
    (deg2kGraph φ k).degree v ≤ 2 * k := by
  have h := (deg2kProfile φ hk).rank_self v
  simp only [deg2kProfile_rank] at h
  rcases v with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₀, i₀, u₀⟩
  · simp only [deg2kRank, ↓reduceIte] at h; omega
  · simp only [deg2kRank, ↓reduceIte] at h; omega
  · simp only [deg2kRank, ↓reduceIte] at h; omega
  · simp only [deg2kRank, ↓reduceIte] at h; omega
  · cases u₀ <;> simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at h <;> omega

/-- Polynomial (linear in `m = φ.clauses.length`, quadratic in `k`) upper bound on `|VDeg2k φ k|`. -/
theorem card_VDeg2k_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (VDeg2k φ k) ≤ 27 * φ.clauses.length * (1 + (2 * k - 2) * (2 * k)) := by
  have hreal : Fintype.card (RealV φ) = 27 * φ.clauses.length := by
    have h := Fintype.card_congr (realVEquiv φ)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hgad : Fintype.card (Σ h : RealV φ, Fin (numPads k h) × GadgetV k) ≤
      Fintype.card (RealV φ) * ((2 * k - 2) * (2 * k)) := by
    rw [Fintype.card_sigma]
    have hle : ∀ h : RealV φ, Fintype.card (Fin (numPads k h) × GadgetV k) ≤ (2 * k - 2) * (2 * k) := by
      intro h
      rw [Fintype.card_prod, Fintype.card_fin, card_gadgetV (by omega)]
      apply Nat.mul_le_mul_right
      cases h with
      | cl c j => simp only [numPads]; split_ifs <;> omega
      | varA _ => simp only [numPads]; omega
      | varB _ _ => simp only [numPads]; omega
      | varP _ _ => simp only [numPads]; omega
    calc ∑ h : RealV φ, Fintype.card (Fin (numPads k h) × GadgetV k)
        ≤ ∑ _h : RealV φ, (2 * k - 2) * (2 * k) := Finset.sum_le_sum (fun h _ => hle h)
      _ = Fintype.card (RealV φ) * ((2 * k - 2) * (2 * k)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_sum, Nat.mul_add, Nat.mul_one, ← hreal]
  omega

/-! ## Section 3: Soundness (`k`-Stable Matching Implies Satisfiability) -/

/-- Helper: in any `k`-stable matching `μ`, if `u` and `v` are adjacent and `μ u ≠ v`,
then either `u` or `v` fails to improve by `k`. -/
private theorem not_both_improve {φ : Formula} {k : ℕ} {μ : Matching (VDeg2k φ k)}
    (hstab : IsKStable (deg2kGraph φ k) (deg2kRank φ k) k μ)
    {u v : VDeg2k φ k} (hadj : (deg2kGraph φ k).Adj u v) (hne : μ.val u ≠ v) :
    deg2kRank φ k u (μ.val u) < deg2kRank φ k u v + k ∨
      deg2kRank φ k v (μ.val v) < deg2kRank φ k v u + k := by
  by_contra h
  push_neg at h
  exact hstab.2 u v ⟨hadj, hne, h.1, h.2⟩

/-- Blocker soundness: in any `k`-stable matching (`k ≥ 2`), no `H_k` gadget root matches its host. -/
private theorem gad_root_ne_host {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VDeg2k φ k)}
    (hstab : IsKStable (deg2kGraph φ k) (deg2kRank φ k) k μ)
    (h₀ : RealV φ) (i₀ : Fin (numPads k h₀)) :
    μ.val (.inr ⟨h₀, i₀, .root⟩) ≠ .inl h₀ := by
  intro hroot
  have hrankRoot : deg2kRank φ k (.inr ⟨h₀, i₀, .root⟩) (μ.val (.inr ⟨h₀, i₀, .root⟩)) = 2 * k - 1 := by
    rw [hroot]; simp [deg2kRank]
  -- Every `x i` must match some `y j` inside the same gadget copy `(h₀, i₀)`.
  have hx_to_y : ∀ i : Fin (k - 1),
      ∃ j : Fin (k - 1), μ.val (.inr ⟨h₀, i₀, .x i⟩) = .inr ⟨h₀, i₀, .y j⟩ := by
    intro i
    have hne : μ.val (.inr ⟨h₀, i₀, .root⟩) ≠ .inr ⟨h₀, i₀, .x i⟩ := by rw [hroot]; simp
    have hnb := not_both_improve hstab (show (deg2kGraph φ k).Adj
      (.inr ⟨h₀, i₀, .root⟩) (.inr ⟨h₀, i₀, .x i⟩) from ⟨rfl, rfl, trivial⟩) hne
    have hroot_imp : deg2kRank φ k (.inr ⟨h₀, i₀, .root⟩) (.inr ⟨h₀, i₀, .x i⟩) + k ≤
        deg2kRank φ k (.inr ⟨h₀, i₀, .root⟩) (μ.val (.inr ⟨h₀, i₀, .root⟩)) := by
      rw [hrankRoot]; simp only [deg2kRank, ↓reduceDIte, ↓reduceIte]; omega
    have hx_lt : deg2kRank φ k (.inr ⟨h₀, i₀, .x i⟩) (μ.val (.inr ⟨h₀, i₀, .x i⟩)) < k + 1 := by
      rcases hnb with h1 | h2
      · omega
      · have hxr : deg2kRank φ k (.inr ⟨h₀, i₀, .x i⟩) (.inr ⟨h₀, i₀, .root⟩) = 1 := by
          simp [deg2kRank]
        rw [hxr] at h2; omega
    rcases hstab.1 (.inr ⟨h₀, i₀, .x i⟩) with hself | hadj
    · rw [hself] at hx_lt; simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hx_lt; omega
    · cases hmu : μ.val (.inr ⟨h₀, i₀, .x i⟩) with
      | inl a => rw [hmu] at hadj; cases hadj
      | inr p =>
        rcases p with ⟨h', i', u'⟩
        rw [hmu] at hadj hx_lt
        rcases hadj with ⟨rfl, rfl, hu'⟩
        cases u' with
        | root =>
          have hback := congrArg μ.val hmu
          rw [μ.property _, hroot] at hback
          cases hback
        | x i' => cases hu'
        | y j => exact ⟨j, rfl⟩
        | yLast => simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hx_lt; omega
  -- By injectivity on `Fin (k - 1)`, every `y j` is matched to some `x i`.
  choose f hf using hx_to_y
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 := hf i₁
    have h2 := hf i₂
    rw [heq, ← h2] at h1
    have h3 := μ.val.injective h1
    cases h3; rfl
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hy_to_x : ∀ j : Fin (k - 1),
      ∃ i : Fin (k - 1), μ.val (.inr ⟨h₀, i₀, .y j⟩) = .inr ⟨h₀, i₀, .x i⟩ := by
    intro j
    rcases hfsurj j with ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    have hback := congrArg μ.val (hf i)
    rw [μ.property _] at hback
    exact hback.symm
  -- Consequently `yLast` has no available neighbor and must be single.
  have hyLast_self : μ.val (.inr ⟨h₀, i₀, .yLast⟩) = .inr ⟨h₀, i₀, .yLast⟩ := by
    rcases hstab.1 (.inr ⟨h₀, i₀, .yLast⟩) with hself | hadj
    · exact hself
    · cases hmu : μ.val (.inr ⟨h₀, i₀, .yLast⟩) with
      | inl a => rw [hmu] at hadj; cases hadj
      | inr p =>
        rcases p with ⟨h', i', u'⟩
        rw [hmu] at hadj
        rcases hadj with ⟨rfl, rfl, hu'⟩
        cases u' with
        | root => cases hu'
        | x i =>
          have hback := congrArg μ.val hmu
          rw [μ.property _, hf i] at hback
          cases hback
        | y j =>
          rcases hy_to_x j with ⟨i, hi⟩
          have hback := congrArg μ.val hmu
          rw [μ.property _, hi] at hback
          cases hback
        | yLast => cases hu'
  -- Now `{y 0, yLast}` `k`-blocks!
  let j0 : Fin (k - 1) := ⟨0, by omega⟩
  rcases hy_to_x j0 with ⟨i, hi⟩
  have hne : μ.val (.inr ⟨h₀, i₀, .y j0⟩) ≠ .inr ⟨h₀, i₀, .yLast⟩ := by rw [hi]; simp
  have hnb := not_both_improve hstab (show (deg2kGraph φ k).Adj
    (.inr ⟨h₀, i₀, .y j0⟩) (.inr ⟨h₀, i₀, .yLast⟩) from ⟨rfl, rfl, trivial⟩) hne
  rw [hi, hyLast_self] at hnb
  simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at hnb
  omega

/-- Every real vertex in a `k`-stable matching is either single or matched to another real vertex. -/
private theorem real_matched_in_real {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VDeg2k φ k)}
    (hstab : IsKStable (deg2kGraph φ k) (deg2kRank φ k) k μ) (a : RealV φ) :
    ∃ b : RealV φ, μ.val (.inl a) = .inl b := by
  rcases hstab.1 (.inl a) with hself | hadj
  · exact ⟨a, hself⟩
  · cases hmu : μ.val (.inl a) with
    | inl b => exact ⟨b, rfl⟩
    | inr p =>
      rcases p with ⟨h₀, i₀, u₀⟩
      rw [hmu] at hadj
      cases u₀ with
      | root =>
        have hEq : a = h₀ := hadj
        subst hEq
        have hback := congrArg μ.val hmu
        rw [μ.property _] at hback
        exact absurd hback.symm (gad_root_ne_host hk hstab a i₀)
      | x _ => cases hadj
      | y _ => cases hadj
      | yLast => cases hadj

/-- Soundness: if `deg2kProfile φ hk` admits a `k`-stable matching (`k ≥ 2`), then `φ` is satisfiable. -/
theorem isKStable_deg2k_imp_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ μ : Matching (VDeg2k φ k), IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) :
    φ.Satisfiable := by
  rw [← exact21Satisfiable_iff]
  rcases h with ⟨μ, hstab⟩
  simp only [deg2kProfile_rank] at hstab
  -- Extract `(2, 1)`-CNF assignment `β`: `true` iff `varA y` matches `varB y 0` or `varB y 1`.
  let β : Occ φ → Bool := fun y =>
    decide (μ.val (.inl (.varA y)) = .inl (.varB y ⟨0, by decide⟩) ∨
            μ.val (.inl (.varA y)) = .inl (.varB y ⟨1, by decide⟩))
  -- Variable propagation (false): if `β y = false`, then `varB y t` matches `varP y t` for both `t`.
  have hvarFalse : ∀ y : Occ φ, β y = false → ∀ t : Fin 2,
      μ.val (.inl (.varB y t)) = .inl (.varP y t) := by
    intro y hβf t
    have hnotB : μ.val (.inl (.varA y)) ≠ .inl (.varB y ⟨0, by decide⟩) ∧
        μ.val (.inl (.varA y)) ≠ .inl (.varB y ⟨1, by decide⟩) := by
      simp only [β, decide_eq_false_iff_not, not_or] at hβf; exact hβf
    have hrankA : k + 2 ≤ deg2kRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) := by
      rcases real_matched_in_real hk hstab (.varA y) with ⟨b, hb⟩
      rw [hb]
      rcases hstab.1 (.inl (.varA y)) with hself | hadj
      · rw [hb] at hself; cases hself; simp [deg2kRank]
      · rw [hb] at hadj
        cases b with
        | cl c' j' =>
          have hc : c' = (negSlot φ y).1 := congrArg Prod.fst hadj
          have hj : j' = (negSlot φ y).2 := congrArg Prod.snd hadj
          subst hc; subst hj; simp [deg2kRank]
        | varA _ => cases hadj
        | varB y' t' =>
          have hy : y = y' := hadj; subst hy
          fin_cases t'
          · exact absurd hb hnotB.1
          · exact absurd hb hnotB.2
        | varP _ _ => cases hadj
    have hne : μ.val (.inl (.varA y)) ≠ .inl (.varB y t) := by
      fin_cases t; exact hnotB.1; exact hnotB.2
    have hnb := not_both_improve hstab (show (deg2kGraph φ k).Adj
      (.inl (.varA y)) (.inl (.varB y t)) from rfl) hne
    have hA_imp : deg2kRank φ k (.inl (.varA y)) (.inl (.varB y t)) + k ≤
        deg2kRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) := by
      have hr : deg2kRank φ k (.inl (.varA y)) (.inl (.varB y t)) ≤ 2 := by
        fin_cases t
        · simp [deg2kRank]
        · simp [deg2kRank]
      omega
    have hB_lt : deg2kRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t))) < k + 1 := by
      rcases hnb with h1 | h2
      · omega
      · have hbr : deg2kRank φ k (.inl (.varB y t)) (.inl (.varA y)) = 1 := by
          simp [deg2kRank]
        rw [hbr] at h2; omega
    rcases real_matched_in_real hk hstab (.varB y t) with ⟨b, hb⟩
    rw [hb] at hB_lt ⊢
    rcases hstab.1 (.inl (.varB y t)) with hself | hadj
    · rw [hb] at hself; cases hself; simp only [deg2kRank, ↓reduceIte] at hB_lt; omega
    · rw [hb] at hadj
      cases b with
      | cl _ _ => cases hadj
      | varA y' =>
        have hy : y = y' := hadj; subst hy
        have hback := congrArg μ.val hb
        rw [μ.property _] at hback
        exact absurd hback.symm hne
      | varB _ _ => cases hadj
      | varP y' t' => rcases hadj with ⟨rfl, rfl⟩; rfl
  -- Clause satisfaction: in every clause 3-cycle, some slot `j` matches its port.
  refine ⟨β, fun c => ?_⟩
  have hsomePort : ∃ j : Fin 3, ∃ p : RealV φ,
      portVertex φ c j = some p ∧ μ.val (.inl (.cl c j)) = .inl p := by
    by_contra hno
    push_neg at hno
    -- Every `cl c j` matches only inside `{cl c 0, cl c 1, cl c 2}` (or is single).
    have hclosed : ∀ j : Fin 3,
        μ.val (.inl (.cl c j)) = .inl (.cl c j) ∨
        μ.val (.inl (.cl c j)) = .inl (.cl c (fNext j)) ∨
        μ.val (.inl (.cl c j)) = .inl (.cl c (fPrev j)) := by
      intro j
      rcases real_matched_in_real hk hstab (.cl c j) with ⟨b, hb⟩
      rcases hstab.1 (.inl (.cl c j)) with hself | hadj
      · exact Or.inl hself
      · rw [hb] at hadj
        cases b with
        | cl c' j' =>
          rcases hadj with ⟨rfl, rfl | rfl⟩
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr hb)
        | varA y' => exact absurd hb (hno j (.varA y') hadj)
        | varB y' t' => exact absurd hadj (portVertex_ne_varB φ c j y' t')
        | varP y' t' => exact absurd hb (hno j (.varP y' t') hadj)
    -- On a 3-element set, an involution has a fixed point `j₀`.
    have hexFix : ∃ j₀ : Fin 3, μ.val (.inl (.cl c j₀)) = .inl (.cl c j₀) := by
      rcases hclosed ⟨0, by decide⟩ with h0 | h0 | h0
      · exact ⟨⟨0, by decide⟩, h0⟩
      · -- `0 ↔ 1`, so `2` must be fixed!
        refine ⟨⟨2, by decide⟩, ?_⟩
        rcases hclosed ⟨2, by decide⟩ with h2 | h2 | h2
        · exact h2
        · have hback : μ.val (.inl (.cl c ⟨0, by decide⟩)) = .inl (.cl c ⟨2, by decide⟩) := by
            have := congrArg μ.val h2; rw [μ.property _] at this; exact this.symm
          rw [h0] at hback; cases hback
        · have hback0 : μ.val (.inl (.cl c ⟨1, by decide⟩)) = .inl (.cl c ⟨0, by decide⟩) := by
            have := congrArg μ.val h0; rw [μ.property _] at this; exact this.symm
          have hback2 : μ.val (.inl (.cl c ⟨1, by decide⟩)) = .inl (.cl c ⟨2, by decide⟩) := by
            have := congrArg μ.val h2; rw [μ.property _] at this; exact this.symm
          rw [hback0] at hback2; cases hback2
      · -- `0 ↔ 2`, so `1` must be fixed!
        refine ⟨⟨1, by decide⟩, ?_⟩
        rcases hclosed ⟨1, by decide⟩ with h1 | h1 | h1
        · exact h1
        · have hback0 : μ.val (.inl (.cl c ⟨2, by decide⟩)) = .inl (.cl c ⟨0, by decide⟩) := by
            have := congrArg μ.val h0; rw [μ.property _] at this; exact this.symm
          have hback1 : μ.val (.inl (.cl c ⟨2, by decide⟩)) = .inl (.cl c ⟨1, by decide⟩) := by
            have := congrArg μ.val h1; rw [μ.property _] at this; exact this.symm
          rw [hback0] at hback1; cases hback1
        · have hback : μ.val (.inl (.cl c ⟨0, by decide⟩)) = .inl (.cl c ⟨1, by decide⟩) := by
            have := congrArg μ.val h1; rw [μ.property _] at this; exact this.symm
          rw [h0] at hback; cases hback
    -- Now `{cl c j₀, cl c (fPrev j₀)}` `k`-blocks!
    rcases hexFix with ⟨j₀, hj₀⟩
    have hne : μ.val (.inl (.cl c j₀)) ≠ .inl (.cl c (fPrev j₀)) := by
      rw [hj₀]; intro heq
      exact fPrev_ne j₀ (RealV.cl.inj (Sum.inl.inj heq)).2.symm
    have hnb := not_both_improve hstab (show (deg2kGraph φ k).Adj
      (.inl (.cl c j₀)) (.inl (.cl c (fPrev j₀))) from ⟨rfl, Or.inr rfl⟩) hne
    have h1 : deg2kRank φ k (.inl (.cl c j₀)) (.inl (.cl c (fPrev j₀))) + k ≤
        deg2kRank φ k (.inl (.cl c j₀)) (μ.val (.inl (.cl c j₀))) := by
      rw [hj₀]
      simp only [deg2kRank, RealV.cl.injEq, true_and, fPrev_ne j₀, (fNext_ne_fPrev j₀).symm, ↓reduceIte]
      omega
    have h2 : deg2kRank φ k (.inl (.cl c (fPrev j₀))) (.inl (.cl c j₀)) + k ≤
        deg2kRank φ k (.inl (.cl c (fPrev j₀))) (μ.val (.inl (.cl c (fPrev j₀)))) := by
      have hr : deg2kRank φ k (.inl (.cl c (fPrev j₀))) (.inl (.cl c j₀)) = 1 := by
        have hfn : fNext (fPrev j₀) = j₀ := fNext_fPrev j₀
        simp only [deg2kRank, RealV.cl.injEq, true_and, (fPrev_ne j₀).symm, hfn, ↓reduceIte]
      rw [hr]
      rcases hclosed (fPrev j₀) with hp | hp | hp
      · rw [hp]; simp only [deg2kRank, ↓reduceIte]; omega
      · rw [fNext_fPrev] at hp
        have hback := congrArg μ.val hp
        rw [μ.property _, hj₀] at hback
        exact absurd (RealV.cl.inj (Sum.inl.inj hback)).2 (fPrev_ne j₀)
      · rw [hp]
        simp only [deg2kRank, RealV.cl.injEq, true_and, fPrev_ne (fPrev j₀),
          (fNext_ne_fPrev (fPrev j₀)).symm, ↓reduceIte]; omega
    omega
  -- Translate the matched port `p` into a satisfied literal of clause `c`.
  rcases hsomePort with ⟨j, p, hp, hmu⟩
  unfold portVertex at hp
  cases hpo : portOfSlot φ c j with
  | none => rw [hpo] at hp; cases hp
  | some q =>
    rcases q with ⟨y, r⟩
    rw [hpo] at hp
    fin_cases r
    · -- negative literal (`role = 0`, `p = varA y`)
      simp only [Option.some.injEq] at hp; subst hp
      have hlit : clauseLit φ c j = some (y, false) := by
        rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at hpo
        · cases hpo
        · cases hpo
        · cases hpo
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo
          rcases hpo with ⟨rfl, hr⟩
          cases hs : signOf φ z <;> simp [hs] at hr
          simp [clauseLit, hs]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo
          rcases hpo with ⟨rfl, hr⟩
          cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
          simp [clauseLit, hs]
        · cases hpo
      refine ⟨j, y, false, hlit, ?_⟩
      cases hβy : β y
      · rfl
      · simp only [β, decide_eq_true_eq] at hβy
        have hback := congrArg μ.val hmu
        rw [μ.property _] at hback
        rcases hβy with h0 | h1
        · rw [h0] at hback; cases hback
        · rw [h1] at hback; cases hback
    · -- positive literal 0 (`role = 1`, `p = varP y 0`)
      simp only [Option.some.injEq] at hp; subst hp
      have hlit : clauseLit φ c j = some (y, true) := by
        rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at hpo
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo; rcases hpo with ⟨rfl, _⟩; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo; rcases hpo with ⟨rfl, _⟩; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo; rcases hpo with ⟨rfl, _⟩; rfl
        · cases hs : signOf φ z <;> simp [hs] at hpo
        · cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hpo
        · cases hpo
      refine ⟨j, y, true, hlit, ?_⟩
      cases hβy : β y
      · have hB := hvarFalse y hβy ⟨0, by decide⟩
        have hback := congrArg μ.val hB
        rw [μ.property _] at hback
        have hback2 := congrArg μ.val hmu
        rw [μ.property _, ← hback] at hback2
        cases hback2
      · rfl
    · -- positive literal 1 (`role = 2`, `p = varP y 1`)
      simp only [Option.some.injEq] at hp; subst hp
      have hlit : clauseLit φ c j = some (y, true) := by
        rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at hpo
        · cases hpo
        · cases hpo
        · cases hpo
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo
          rcases hpo with ⟨rfl, hr⟩
          cases hs : signOf φ z <;> simp [hs] at hr
          simp [clauseLit, hs]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hpo
          rcases hpo with ⟨rfl, hr⟩
          cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
          simp [clauseLit, hs]
        · cases hpo
      refine ⟨j, y, true, hlit, ?_⟩
      cases hβy : β y
      · have hB := hvarFalse y hβy ⟨1, by decide⟩
        have hback := congrArg μ.val hB
        rw [μ.property _] at hback
        have hback2 := congrArg μ.val hmu
        rw [μ.property _, ← hback] at hback2
        cases hback2
      · rfl

/-! ## Section 4: Completeness (Satisfiability Implies `k`-Stable Matching) and Sharp Dichotomy -/

private theorem fin3_eq_or_next_or_prev (a b : Fin 3) :
    b = a ∨ b = fNext a ∨ b = fPrev a := by
  fin_cases a <;> fin_cases b <;> decide

private theorem fNext_fNext (a : Fin 3) : fNext (fNext a) = fPrev a := by
  fin_cases a <;> decide

private theorem fPrev_fPrev (a : Fin 3) : fPrev (fPrev a) = fNext a := by
  fin_cases a <;> decide

/-- Internal `k`-stable matching on a single blocker gadget `H_k` (`k ≥ 2`):
`root ↔ x 0`, `y 0 ↔ yLast`, remaining `y 1, …, y (k-2)` paired consecutively (with `y (k-2) ↔ x 1`
when `k - 2` is odd), and all remaining `x i` single. -/
private def gadPartner {k : ℕ} (hk : 2 ≤ k) : GadgetV k → GadgetV k
  | .root => .x ⟨0, by omega⟩
  | .x i =>
      if _ : i.val = 0 then .root
      else if _ : i.val = 1 ∧ (k - 2) % 2 = 1 then .y ⟨k - 2, by omega⟩
      else .x i
  | .y j =>
      if _ : j.val = 0 then .yLast
      else if _ : j.val = k - 2 ∧ (k - 2) % 2 = 1 then .x ⟨1, by omega⟩
      else if _ : j.val % 2 = 1 then .y ⟨j.val + 1, by omega⟩
      else .y ⟨j.val - 1, by omega⟩
  | .yLast => .y ⟨0, by omega⟩

private theorem gadPartner_invol {k : ℕ} (hk : 2 ≤ k) : Function.Involutive (gadPartner hk) := by
  intro u
  cases u with
  | root => simp [gadPartner]
  | x i =>
    dsimp only [gadPartner]
    split_ifs with h0 h1
    · dsimp only [gadPartner]; congr 1; exact Fin.ext h0.symm
    · have hk3 : k - 2 ≠ 0 := by omega
      dsimp only [gadPartner]
      simp only [hk3, h1.2, and_self, ↓reduceDIte]
      congr 1; exact Fin.ext h1.1.symm
    · dsimp only [gadPartner]; simp only [h0, h1, ↓reduceDIte]
  | y j =>
    dsimp only [gadPartner]
    split_ifs with h0 h1 h2
    · dsimp only [gadPartner]; congr 1; exact Fin.ext h0.symm
    · have hne0 : (1 : ℕ) ≠ 0 := by decide
      dsimp only [gadPartner]
      simp only [hne0, h1.2, and_self, ↓reduceDIte]
      congr 1; exact Fin.ext h1.1.symm
    · have hne0 : j.val + 1 ≠ 0 := by omega
      have hnotlast : ¬ (j.val + 1 = k - 2 ∧ (k - 2) % 2 = 1) := by omega
      have hneodd : (j.val + 1) % 2 ≠ 1 := by omega
      dsimp only [gadPartner]
      simp only [hne0, hnotlast, hneodd, ↓reduceDIte]
      exact congrArg GadgetV.y (Fin.ext (Nat.add_sub_cancel j.val 1))
    · have hne0 : j.val - 1 ≠ 0 := by omega
      have hnotlast : ¬ (j.val - 1 = k - 2 ∧ (k - 2) % 2 = 1) := by omega
      have hodd : (j.val - 1) % 2 = 1 := by omega
      dsimp only [gadPartner]
      simp only [hne0, hnotlast, hodd, ↓reduceDIte]
      congr 1; exact Fin.ext (by show j.val - 1 + 1 = j.val; omega)
  | yLast => simp [gadPartner]

private theorem gadPartner_adj_or_eq {k : ℕ} (hk : 2 ≤ k) (u : GadgetV k) :
    gadPartner hk u = u ∨ gadgetAdj u (gadPartner hk u) := by
  cases u with
  | root => exact Or.inr trivial
  | x i =>
    dsimp only [gadPartner]
    split_ifs <;> simp [gadgetAdj]
  | y j =>
    dsimp only [gadPartner]
    split_ifs with h0 h1 h2
    · exact Or.inr trivial
    · exact Or.inr trivial
    · right; simp only [gadgetAdj]; intro heq
      have hv : j.val = j.val + 1 := congrArg Fin.val heq; omega
    · right; simp only [gadgetAdj]; intro heq
      have hv : j.val = j.val - 1 := congrArg Fin.val heq; omega
  | yLast => exact Or.inr trivial

/-- Witness matching on real vertices given a satisfying `(2, 1)`-CNF assignment `β` and a chosen
satisfied slot `jStar c` per clause `c`. -/
private def realPartner {φ : Formula} (β : Occ φ → Bool) (jStar : ClauseId φ → Fin 3) :
    RealV φ → RealV φ
  | .cl c j =>
      if j = jStar c then
        match portVertex φ c (jStar c) with
        | some p => p
        | none => .cl c j
      else if j = fNext (jStar c) then .cl c (fPrev (jStar c))
      else .cl c (fNext (jStar c))
  | .varA y =>
      if β y then .varB y ⟨0, by decide⟩
      else if jStar (negSlot φ y).1 = (negSlot φ y).2 then
        .cl (negSlot φ y).1 (negSlot φ y).2
      else .varA y
  | .varB y t =>
      if !β y then .varP y t
      else if t.val = 0 then .varA y
      else if jStar (posSlot φ y ⟨1, by decide⟩).1 = (posSlot φ y ⟨1, by decide⟩).2 then
        .varB y t
      else .varP y t
  | .varP y t =>
      if !β y then .varB y t
      else if jStar (posSlot φ y t).1 = (posSlot φ y t).2 then
        .cl (posSlot φ y t).1 (posSlot φ y t).2
      else if t.val = 1 then .varB y t
      else .varP y t

/-- Link between `clauseLit φ c j = some (y, pol)` and `portVertex φ c j`. -/
private theorem portVertex_of_clauseLit {φ : Formula} {c : ClauseId φ} {j : Fin 3}
    {y : Occ φ} {pol : Bool} (hlit : clauseLit φ c j = some (y, pol)) :
    (pol = false ∧ portVertex φ c j = some (.varA y) ∧ (c, j) = negSlot φ y) ∨
    (pol = true ∧ ∃ t : Fin 2, portVertex φ c j = some (.varP y t) ∧ (c, j) = posSlot φ y t) := by
  rcases c with c | z <;> fin_cases j <;> simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
  · rcases hlit with ⟨rfl, rfl⟩
    right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩
    right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩
    right; exact ⟨rfl, ⟨0, by decide⟩, by simp [portVertex, portOfSlot], rfl⟩
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ z
    · right; exact ⟨by simp, ⟨1, by decide⟩, by simp [portVertex, portOfSlot, hs], by simp [posSlot, hs]⟩
    · left; exact ⟨by simp, by simp [portVertex, portOfSlot, hs], by simp [negSlot, hs]⟩
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ (nextOcc φ z)
    · left; exact ⟨rfl, by simp [portVertex, portOfSlot, hs], by simp [negSlot, hs, prevOcc_nextOcc]⟩
    · right; exact ⟨rfl, ⟨1, by decide⟩, by simp [portVertex, portOfSlot, hs], by simp [posSlot, hs, prevOcc_nextOcc]⟩
  · cases hlit

private theorem realPartner_invol {φ : Formula} {β : Occ φ → Bool} {jStar : ClauseId φ → Fin 3}
    (hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol) :
    Function.Involutive (realPartner β jStar) := by
  intro v
  cases v with
  | cl c j =>
    dsimp only [realPartner]
    by_cases h1 : j = jStar c
    · subst h1
      simp only [↓reduceIte]
      rcases hJ c with ⟨y, pol, hlit, hβy⟩
      rcases portVertex_of_clauseLit hlit with ⟨rfl, hp, hslot⟩ | ⟨rfl, t, hp, hslot⟩
      · rw [hp]
        have hc : c = (negSlot φ y).1 := congrArg Prod.fst hslot
        have hj : jStar c = (negSlot φ y).2 := congrArg Prod.snd hslot
        dsimp only [realPartner]
        simp only [hβy, Bool.false_eq_true, ↓reduceIte]
        have hcond : jStar (negSlot φ y).1 = (negSlot φ y).2 := by rw [← hc, hj]
        rw [if_pos hcond, ← hc, ← hj]
      · rw [hp]
        have hc : c = (posSlot φ y t).1 := congrArg Prod.fst hslot
        have hj : jStar c = (posSlot φ y t).2 := congrArg Prod.snd hslot
        dsimp only [realPartner]
        simp only [hβy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcond : jStar (posSlot φ y t).1 = (posSlot φ y t).2 := by rw [← hc, hj]
        rw [if_pos hcond, ← hc, ← hj]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j = fNext (jStar c)
      · subst h2
        simp only [↓reduceIte]
        simp only [fPrev_ne (jStar c), (fNext_ne_fPrev (jStar c)).symm, ↓reduceIte]
      · have h3 : j = fPrev (jStar c) := by
          rcases fin3_eq_or_next_or_prev (jStar c) j with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        subst h3
        simp only [h2, ↓reduceIte]
        simp only [fNext_ne (jStar c), ↓reduceIte]
  | varA y =>
    dsimp only [realPartner]
    cases hβy : β y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (negSlot φ y).1 = (negSlot φ y).2
      · simp only [hj, ↓reduceIte]
        have hp : portVertex φ (negSlot φ y).1 (negSlot φ y).2 = some (.varA y) :=
          (portVertex_eq_varA_iff φ _ _ y).mpr rfl
        rw [← hj] at hp
        simp [hj.symm, hp]
      · simp [hβy, hj]
    · simp [hβy]
  | varB y t =>
    dsimp only [realPartner]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      fin_cases t
      · simp [hβy]
      · change (match (if jStar (posSlot φ y 1).1 = (posSlot φ y 1).2 then
            RealV.varB y 1 else RealV.varP y 1) with | _ => _) = RealV.varB y 1
        by_cases hj : jStar (posSlot φ y 1).1 = (posSlot φ y 1).2
        · simp [hj, hβy]
        · simp [hj, hβy]
  | varP y t =>
    dsimp only [realPartner]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (posSlot φ y t).1 = (posSlot φ y t).2
      · simp only [hj, ↓reduceIte]
        have hp : portVertex φ (posSlot φ y t).1 (posSlot φ y t).2 = some (.varP y t) :=
          (portVertex_eq_varP_iff φ _ _ y t).mpr rfl
        rw [← hj] at hp
        simp [hj.symm, hp]
      · fin_cases t
        · simp only [Fin.zero_eta] at hj ⊢
          rw [if_neg hj]; simp [hβy, hj]
        · simp only [Fin.mk_one] at hj ⊢
          rw [if_neg hj]; simp [hβy, hj]

/-- Completeness: if `φ` is satisfiable, then `deg2kProfile φ hk` admits a `k`-stable matching (`k ≥ 2`). -/
theorem sat_imp_exists_isKStable_deg2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VDeg2k φ k), IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ := by
  rw [← exact21Satisfiable_iff] at hsat
  rcases hsat with ⟨β, hβ⟩
  choose jStar hjStar using hβ
  let f : VDeg2k φ k → VDeg2k φ k := fun
    | .inl v => .inl (realPartner β jStar v)
    | .inr ⟨h₀, i₀, u₀⟩ => .inr ⟨h₀, i₀, gadPartner hk u₀⟩
  have hfinvol : Function.Involutive f := by
    rintro (v | ⟨h₀, i₀, u₀⟩)
    · exact congrArg Sum.inl (realPartner_invol hjStar v)
    · exact congrArg (fun u : GadgetV k => (Sum.inr ⟨h₀, i₀, u⟩ : VDeg2k φ k)) (gadPartner_invol hk u₀)
  let μ : Matching (VDeg2k φ k) := ⟨hfinvol.toPerm, hfinvol⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    rintro (v | ⟨h₀, i₀, u₀⟩)
    · change Sum.inl (realPartner β jStar v) = Sum.inl v ∨ realAdj φ v (realPartner β jStar v)
      cases v with
      | cl c j =>
        dsimp only [realPartner]
        by_cases h1 : j = jStar c
        · subst h1
          simp only [↓reduceIte]
          rcases hjStar c with ⟨y, pol, hlit, _⟩
          rcases portVertex_of_clauseLit hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩ <;>
            · rw [hp]; right; exact hp
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j = fNext (jStar c)
          · subst h2; simp only [↓reduceIte]; right; exact ⟨rfl, Or.inl (fNext_fNext (jStar c)).symm⟩
          · have h3 : j = fPrev (jStar c) := by
              rcases fin3_eq_or_next_or_prev (jStar c) j with h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact h
            subst h3; simp only [h2, ↓reduceIte]; right; exact ⟨rfl, Or.inr (fPrev_fPrev (jStar c)).symm⟩
      | varA y =>
        dsimp only [realPartner]
        cases β y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · right; rfl
          · left; rfl
        · right; rfl
      | varB y t =>
        dsimp only [realPartner]
        cases β y
        · right; exact ⟨rfl, rfl⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · right; rfl
          · left; rfl
          · right; exact ⟨rfl, rfl⟩
      | varP y t =>
        dsimp only [realPartner]
        cases β y
        · right; exact ⟨rfl, rfl⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · right; rfl
          · right; exact ⟨rfl, rfl⟩
          · left; rfl
    · rcases gadPartner_adj_or_eq hk u₀ with heq | hadj
      · left; exact congrArg (fun u : GadgetV k => (Sum.inr ⟨h₀, i₀, u⟩ : VDeg2k φ k)) heq
      · right
        have hlift : ∀ u₁ u₂ : GadgetV k, gadgetAdj u₁ u₂ →
            deg2kAdj φ k (.inr ⟨h₀, i₀, u₁⟩) (.inr ⟨h₀, i₀, u₂⟩) := by
          intro u₁ u₂ h; cases u₁ <;> cases u₂ <;> exact ⟨rfl, rfl, h⟩
        exact hlift u₀ (gadPartner hk u₀) hadj
  · -- No `k`-blocking pair
    intro u v ⟨hadj, hne, hu, hv⟩
    simp only [deg2kProfile_rank] at hu hv
    -- Any vertex whose partner rank is at most `k` cannot `k`-improve (since every neighbor rank ≥ 1).
    have hlow : ∀ w z, (deg2kGraph φ k).Adj w z →
        deg2kRank φ k w (μ.val w) ≤ k →
        deg2kRank φ k w z + k ≤ deg2kRank φ k w (μ.val w) → False := by
      intro w z hwz hle himp
      have hpos := (deg2kRank_bounds_of_adj hk hwz).1
      omega
    rcases u with a | ⟨h₁, i₁, u₁⟩ <;> rcases v with b | ⟨h₂, i₂, u₂⟩
    · -- Both real: inspect edge `(a, b)` in `realAdj`.
      -- Helper: for any `c`, `cl c (fNext (jStar c))` has partner rank `1`,
      -- `cl c (jStar c)` has partner rank `2`, and `cl c (fPrev (jStar c))` has partner rank `k + 1`.
      have hclRank : ∀ c j,
          (j = jStar c → deg2kRank φ k (.inl (.cl c j)) (μ.val (.inl (.cl c j))) = 2) ∧
          (j = fNext (jStar c) → deg2kRank φ k (.inl (.cl c j)) (μ.val (.inl (.cl c j))) = 1) ∧
          (j = fPrev (jStar c) → deg2kRank φ k (.inl (.cl c j)) (μ.val (.inl (.cl c j))) = k + 1) := by
        intro c j
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl
          change deg2kRank φ k (.inl (.cl c (jStar c))) (.inl (realPartner β jStar (.cl c (jStar c)))) = 2
          dsimp only [realPartner]; simp only [↓reduceIte]
          rcases hjStar c with ⟨y, pol, hlit, _⟩
          rcases portVertex_of_clauseLit hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩ <;>
            · rw [hp]; simp [deg2kRank, hp]
        · rintro rfl
          change deg2kRank φ k (.inl (.cl c (fNext (jStar c))))
            (.inl (realPartner β jStar (.cl c (fNext (jStar c))))) = 1
          dsimp only [realPartner]
          simp only [fNext_ne (jStar c), ↓reduceIte]
          have hfn : fNext (fNext (jStar c)) = fPrev (jStar c) := fNext_fNext (jStar c)
          simp [deg2kRank, (fNext_ne_fPrev (jStar c)).symm, hfn]
        · rintro rfl
          change deg2kRank φ k (.inl (.cl c (fPrev (jStar c))))
            (.inl (realPartner β jStar (.cl c (fPrev (jStar c))))) = k + 1
          dsimp only [realPartner]
          simp only [fPrev_ne (jStar c), (fNext_ne_fPrev (jStar c)).symm, ↓reduceIte]
          have hfp : fPrev (fPrev (jStar c)) = fNext (jStar c) := fPrev_fPrev (jStar c)
          have hfn : fNext (fPrev (jStar c)) = jStar c := fNext_fPrev (jStar c)
          simp [deg2kRank, fNext_ne_fPrev (jStar c), hfp, hfn, fNext_ne (jStar c)]
      have hclCases : ∀ c j, j = jStar c ∨ j = fNext (jStar c) ∨ j = fPrev (jStar c) :=
        fun c j => fin3_eq_or_next_or_prev (jStar c) j
      cases a with
      | cl c j =>
        cases b with
        | cl c' j' =>
          have hadj' := hadj
          rcases hadj' with ⟨rfl, hjj'⟩
          rcases hclCases c j with rfl | rfl | rfl
          · exact hlow _ _ hadj (by rw [(hclRank c _).1 rfl]; omega) hu
          · exact hlow _ _ hadj (by rw [(hclRank c _).2.1 rfl]; omega) hu
          · rcases hjj' with rfl | rfl
            · rw [fNext_fPrev] at hadj hv
              exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by rw [(hclRank c _).1 rfl]; omega) hv
            · rw [fPrev_fPrev] at hadj hv
              exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by rw [(hclRank c _).2.1 rfl]; omega) hv
        | varA y =>
          rcases hclCases c j with rfl | rfl | rfl
          · exact hlow _ _ hadj (by rw [(hclRank c _).1 rfl]; omega) hu
          · exact hlow _ _ hadj (by rw [(hclRank c _).2.1 rfl]; omega) hu
          · have hr : deg2kRank φ k (.inl (.cl c (fPrev (jStar c)))) (.inl (.varA y)) = 2 := by
              simp [deg2kRank, show portVertex φ c (fPrev (jStar c)) = some (.varA y) from hadj]
            rw [(hclRank c _).2.2 rfl, hr] at hu; omega
        | varB y t => exact absurd hadj (portVertex_ne_varB φ c j y t)
        | varP y t =>
          rcases hclCases c j with rfl | rfl | rfl
          · exact hlow _ _ hadj (by rw [(hclRank c _).1 rfl]; omega) hu
          · exact hlow _ _ hadj (by rw [(hclRank c _).2.1 rfl]; omega) hu
          · have hr : deg2kRank φ k (.inl (.cl c (fPrev (jStar c)))) (.inl (.varP y t)) = 2 := by
              simp [deg2kRank, show portVertex φ c (fPrev (jStar c)) = some (.varP y t) from hadj]
            rw [(hclRank c _).2.2 rfl, hr] at hu; omega
      | varA y =>
        cases b with
        | cl c j =>
          have hsym := (deg2kGraph φ k).symm hadj
          rcases hclCases c j with rfl | rfl | rfl
          · exact hlow _ _ hsym (by rw [(hclRank c _).1 rfl]; omega) hv
          · exact hlow _ _ hsym (by rw [(hclRank c _).2.1 rfl]; omega) hv
          · have hr : deg2kRank φ k (.inl (.cl c (fPrev (jStar c)))) (.inl (.varA y)) = 2 := by
              simp [deg2kRank, show portVertex φ c (fPrev (jStar c)) = some (.varA y) from hsym]
            rw [(hclRank c _).2.2 rfl, hr] at hv; omega
        | varA _ => cases hadj
        | varB y' t' =>
          have hy : y = y' := hadj; subst hy
          cases hβy : β y
          · have hmuB : μ.val (.inl (.varB y t')) = .inl (.varP y t') := by
              change Sum.inl (realPartner β jStar (.varB y t')) = _; simp [realPartner, hβy]
            rw [hmuB] at hv
            have hrB : deg2kRank φ k (.inl (.varB y t')) (.inl (.varP y t')) = 2 := by simp [deg2kRank]
            have hrBA : deg2kRank φ k (.inl (.varB y t')) (.inl (.varA y)) = 1 := by simp [deg2kRank]
            rw [hrB, hrBA] at hv; omega
          · have hmuA : μ.val (.inl (.varA y)) = .inl (.varB y ⟨0, by decide⟩) := by
              change Sum.inl (realPartner β jStar (.varA y)) = _; simp [realPartner, hβy]
            exact hlow _ _ hadj (by rw [hmuA]; simp [deg2kRank]; omega) hu
        | varP _ _ => cases hadj
      | varB y t =>
        cases b with
        | cl _ _ => cases hadj
        | varA y' =>
          have hy : y = y' := hadj; subst hy
          cases hβy : β y
          · have hmuB : μ.val (.inl (.varB y t)) = .inl (.varP y t) := by
              change Sum.inl (realPartner β jStar (.varB y t)) = _; simp [realPartner, hβy]
            exact hlow _ _ hadj (by rw [hmuB]; simp [deg2kRank]; omega) hu
          · have hmuA : μ.val (.inl (.varA y)) = .inl (.varB y ⟨0, by decide⟩) := by
              change Sum.inl (realPartner β jStar (.varA y)) = _; simp [realPartner, hβy]
            exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by rw [hmuA]; simp [deg2kRank]; omega) hv
        | varB _ _ => cases hadj
        | varP y' t' =>
          have hadj' := hadj
          rcases hadj' with ⟨rfl, rfl⟩
          cases hβy : β y
          · exact hne (by change Sum.inl (realPartner β jStar (.varB y t)) = _; simp [realPartner, hβy])
          · fin_cases t
            · dsimp only at hadj hne hu hv ⊢
              simp only [Fin.zero_eta] at hadj hne hu hv ⊢
              have hmuB : μ.val (.inl (.varB y 0)) = .inl (.varA y) := by
                change Sum.inl (realPartner β jStar (.varB y 0)) = _
                simp [realPartner, hβy]
              exact hlow _ _ hadj (by rw [hmuB]; simp [deg2kRank]; omega) hu
            · dsimp only at hadj hne hu hv ⊢
              simp only [Fin.mk_one] at hadj hne hu hv ⊢
              by_cases hj : jStar (posSlot φ y 1).1 = (posSlot φ y 1).2
              · have hmuP : μ.val (.inl (.varP y 1)) =
                    .inl (.cl (posSlot φ y 1).1 (posSlot φ y 1).2) := by
                  change Sum.inl (realPartner β jStar (.varP y 1)) = _
                  simp [realPartner, hβy, hj]
                exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by rw [hmuP]; simp [deg2kRank]; omega) hv
              · exact hne (by
                  change Sum.inl (realPartner β jStar (.varB y 1)) = _
                  simp [realPartner, hβy, hj])
      | varP y t =>
        cases b with
        | cl c j =>
          have hsym := (deg2kGraph φ k).symm hadj
          rcases hclCases c j with rfl | rfl | rfl
          · exact hlow _ _ hsym (by rw [(hclRank c _).1 rfl]; omega) hv
          · exact hlow _ _ hsym (by rw [(hclRank c _).2.1 rfl]; omega) hv
          · have hr : deg2kRank φ k (.inl (.cl c (fPrev (jStar c)))) (.inl (.varP y t)) = 2 := by
              simp [deg2kRank, show portVertex φ c (fPrev (jStar c)) = some (.varP y t) from hsym]
            rw [(hclRank c _).2.2 rfl, hr] at hv; omega
        | varA _ => cases hadj
        | varB y' t' =>
          have hadj' := hadj
          rcases hadj' with ⟨rfl, rfl⟩
          cases hβy : β y
          · exact hne (by change Sum.inl (realPartner β jStar (.varP y t)) = _; simp [realPartner, hβy])
          · fin_cases t
            · dsimp only at hadj hne hu hv ⊢
              simp only [Fin.zero_eta] at hadj hne hu hv ⊢
              have hmuB : μ.val (.inl (.varB y 0)) = .inl (.varA y) := by
                change Sum.inl (realPartner β jStar (.varB y 0)) = _
                simp [realPartner, hβy]
              exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by rw [hmuB]; simp [deg2kRank]; omega) hv
            · dsimp only at hadj hne hu hv ⊢
              simp only [Fin.mk_one] at hadj hne hu hv ⊢
              by_cases hj : jStar (posSlot φ y 1).1 = (posSlot φ y 1).2
              · have hmuP : μ.val (.inl (.varP y 1)) =
                    .inl (.cl (posSlot φ y 1).1 (posSlot φ y 1).2) := by
                  change Sum.inl (realPartner β jStar (.varP y 1)) = _
                  simp [realPartner, hβy, hj]
                exact hlow _ _ hadj (by rw [hmuP]; simp [deg2kRank]; omega) hu
              · exact hne (by
                  change Sum.inl (realPartner β jStar (.varP y 1)) = _
                  simp [realPartner, hβy, hj])
        | varP _ _ => cases hadj
    · -- Real `a` to gadget `⟨h₂, i₂, u₂⟩`: `u₂ = root` has partner rank `1`!
      cases u₂ with
      | root =>
        exact hlow _ _ ((deg2kGraph φ k).symm hadj) (by
          change deg2kRank φ k (.inr ⟨h₂, i₂, .root⟩) (.inr ⟨h₂, i₂, .x ⟨0, by omega⟩⟩) ≤ k
          simp [deg2kRank]; omega) hv
      | x _ => cases hadj
      | y _ => cases hadj
      | yLast => cases hadj
    · -- Gadget `⟨h₁, i₁, u₁⟩` to real `b`: `u₁ = root` has partner rank `1`!
      cases u₁ with
      | root =>
        exact hlow _ _ hadj (by
          change deg2kRank φ k (.inr ⟨h₁, i₁, .root⟩) (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩) ≤ k
          simp [deg2kRank]; omega) hu
      | x _ => cases hadj
      | y _ => cases hadj
      | yLast => cases hadj
    · -- Both inside the same `H_k` gadget!
      have hadj' : ∃ (heq : h₁ = h₂), (heq ▸ i₁ : Fin (numPads k h₂)) = i₂ ∧ gadgetAdj u₁ u₂ := by
        cases u₁ <;> cases u₂ <;> exact hadj
      rcases hadj' with ⟨rfl, rfl, hgad⟩
      have hgadRank_le : ∀ w : GadgetV k,
          (w = .root → deg2kRank φ k (.inr ⟨h₁, i₁, w⟩) (μ.val (.inr ⟨h₁, i₁, w⟩)) ≤ k) ∧
          (w = .yLast → deg2kRank φ k (.inr ⟨h₁, i₁, w⟩) (μ.val (.inr ⟨h₁, i₁, w⟩)) ≤ k) := by
        intro w
        refine ⟨?_, ?_⟩
        · rintro rfl
          change deg2kRank φ k (.inr ⟨h₁, i₁, .root⟩) (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩) ≤ k
          simp [deg2kRank]; omega
        · rintro rfl
          change deg2kRank φ k (.inr ⟨h₁, i₁, .yLast⟩) (.inr ⟨h₁, i₁, .y ⟨0, by omega⟩⟩) ≤ k
          simp [deg2kRank]; omega
      have hy_not_imp : ∀ (j : Fin (k - 1)) (z : GadgetV k), gadgetAdj (.y j) z →
          deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, z⟩) + k ≤
            deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (μ.val (.inr ⟨h₁, i₁, .y j⟩)) →
          z = .yLast ∨ z = .y ⟨0, by omega⟩ ∨ z = .x ⟨0, by omega⟩ := by
        intro j z hgz himp
        change deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, z⟩) + k ≤
          deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, gadPartner hk (.y j)⟩) at himp
        have hadj_yz : (deg2kGraph φ k).Adj (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, z⟩) := by
          cases z <;> exact ⟨rfl, rfl, hgz⟩
        dsimp only [gadPartner] at himp
        split_ifs at himp with hj0 hjlast hjodd
        · -- `y 0` matched to `yLast` at rank 1
          simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at himp
          have hpos := (deg2kRank_bounds_of_adj hk hadj_yz).1
          omega
        · -- `y (k - 2)` matched to `x 1` at rank `k + 2`
          have hrp : deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .x ⟨1, by omega⟩⟩) = k + 2 := by
            simp [deg2kRank]
          rw [hrp] at himp
          cases z with
          | root => simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at himp; omega
          | x i =>
            simp only [deg2kRank, ↓reduceDIte, ↓reduceIte] at himp
            by_cases hi0 : i.val = 0
            · right; right; congr 1; exact Fin.ext hi0
            · omega
          | y j' =>
            simp only [gadgetAdj] at hgz
            simp only [deg2kRank, ↓reduceDIte, ↓reduceIte, hgz.symm] at himp
            by_cases hj'0 : j'.val = 0
            · right; left; congr 1; exact Fin.ext hj'0
            · split_ifs at himp <;> omega
          | yLast => left; rfl
        · -- `y j` matched to `y (j + 1)` at rank `≤ k - 1`
          have hjlt : j.val + 1 < k - 1 := by have := j.isLt; omega
          have hne' : (⟨j.val + 1, hjlt⟩ : Fin (k - 1)) ≠ j := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          have hrp : deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .y ⟨j.val + 1, hjlt⟩⟩) ≤ k - 1 := by
            simp [deg2kRank, hne']; omega
          have hpos := (deg2kRank_bounds_of_adj hk hadj_yz).1
          omega
        · -- `y j` matched to `y (j - 1)` at rank `≤ k - 1`
          have hjlt : j.val - 1 < k - 1 := by have := j.isLt; omega
          have hne' : (⟨j.val - 1, hjlt⟩ : Fin (k - 1)) ≠ j := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          have hrp : deg2kRank φ k (.inr ⟨h₁, i₁, .y j⟩) (.inr ⟨h₁, i₁, .y ⟨j.val - 1, hjlt⟩⟩) ≤ k - 1 := by
            simp [deg2kRank, hne']; split_ifs <;> omega
          have hpos := (deg2kRank_bounds_of_adj hk hadj_yz).1
          omega
      have hx0_rank : deg2kRank φ k (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩)
          (μ.val (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩)) ≤ k := by
        change deg2kRank φ k (.inr ⟨h₁, i₁, .x ⟨0, by omega⟩⟩) (.inr ⟨h₁, i₁, .root⟩) ≤ k
        simp [deg2kRank]; omega
      have hy0_rank : deg2kRank φ k (.inr ⟨h₁, i₁, .y ⟨0, by omega⟩⟩)
          (μ.val (.inr ⟨h₁, i₁, .y ⟨0, by omega⟩⟩)) ≤ k := by
        change deg2kRank φ k (.inr ⟨h₁, i₁, .y ⟨0, by omega⟩⟩) (.inr ⟨h₁, i₁, .yLast⟩) ≤ k
        simp [deg2kRank]; omega
      cases u₁ with
      | root => exact hlow _ _ hadj ((hgadRank_le .root).1 rfl) hu
      | yLast => exact hlow _ _ hadj ((hgadRank_le .yLast).2 rfl) hu
      | y j =>
        rcases hy_not_imp j u₂ hgad hu with hu2 | hu2 | hu2
        · rw [hu2] at hadj hv; exact hlow _ _ ((deg2kGraph φ k).symm hadj) ((hgadRank_le .yLast).2 rfl) hv
        · rw [hu2] at hadj hv; exact hlow _ _ ((deg2kGraph φ k).symm hadj) hy0_rank hv
        · rw [hu2] at hadj hv; exact hlow _ _ ((deg2kGraph φ k).symm hadj) hx0_rank hv
      | x i =>
        cases u₂ with
        | root => exact hlow _ _ ((deg2kGraph φ k).symm hadj) ((hgadRank_le .root).1 rfl) hv
        | yLast => exact hlow _ _ ((deg2kGraph φ k).symm hadj) ((hgadRank_le .yLast).2 rfl) hv
        | x _ => cases hgad
        | y j =>
          rcases hy_not_imp j (.x i) (gadgetAdj_symm hgad) hv with h | h | h
          · cases h
          · cases h
          · have hi0 : i = ⟨0, by omega⟩ := GadgetV.x.inj h
            rw [hi0] at hadj hu; exact hlow _ _ hadj hx0_rank hu

/-! ## Section 5: Main Theorems — Exact Sharp Degree Dichotomy (`Δ ≤ 2k - 1` vs `Δ = 2k`) -/

/-- **Upper side of the degree dichotomy (always YES for `Δ ≤ 2k - 1`)**:
Immediate corollary of `Roommates.degreeThreshold_eq`: for every `k ≥ 1`, every strict
preference profile on a finite graph of maximum degree at most `2k - 1` admits a `k`-stable
matching. -/
theorem degree_dichotomy_below {k : ℕ} (hk : 1 ≤ k) {α : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (hΔ : ∀ v, G.degree v ≤ 2 * k - 1) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  have hspec := Roommates.degreeThreshold_spec (2 * k - 1)
  have heq : Roommates.degreeThreshold (2 * k - 1) = k := by
    rw [Roommates.degreeThreshold_eq]; omega
  rw [heq] at hspec
  exact hspec.2 α G p hΔ

/-- **Lower side of the degree dichotomy (NP-hardness reduction at `Δ ≤ 2k` for every `k ≥ 2`)**:
For every integer `k ≥ 2` and every 3-SAT formula `φ`, `deg2kProfile φ hk` has maximum degree
at most `2k`, size polynomial in `|φ|` and `k` (`card_VDeg2k_le`), and admits a `k`-stable
matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_deg2k_iff {k : ℕ} (hk : 2 ≤ k) (φ : Formula) :
    (∃ μ : Matching (VDeg2k φ k), IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) ↔
      φ.Satisfiable :=
  ⟨isKStable_deg2k_imp_sat φ hk, sat_imp_exists_isKStable_deg2k φ hk⟩

/-- Flagship specialization `k = 2, Δ ≤ 4`: deciding 2-stability on graphs of maximum degree
at most 4 reduces in linear size from 3-SAT (whereas `Δ ≤ 3` is always YES). -/
theorem exists_is2Stable_deg4_iff (φ : Formula) :
    (∃ μ : Matching (VDeg2k φ 2), IsKStable (deg2kGraph φ 2) (deg2kProfile φ (by omega)).rank 2 μ) ↔
      φ.Satisfiable :=
  exists_isKStable_deg2k_iff (by omega) φ

/-- Maximum degree bound `Δ ≤ 4` for the `k = 2` reduction. -/
theorem deg4Graph_degree_le (φ : Formula) (v : VDeg2k φ 2) :
    (deg2kGraph φ 2).degree v ≤ 4 :=
  deg2kGraph_degree_le φ (by omega) v

end Roommates.Complexity.DegreeBoundary
