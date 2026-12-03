import RoommatesGraph.Main
import RoommatesGraph.Bipartite
import RoommatesGraph.HighDegBipartite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Sharp Graph-Class Dichotomies at Maximum Degree `Δ = 2k`

For every fixed integer `k ≥ 2`:
* **Bipartite / 2-colorable (no degree cap)**: always admits a `1`-stable (hence `k`-stable)
  matching (`exists_isKStable_of_bipartite`, via `Roommates.graphBound_one_of_bipartite`).
* **Maximum-degree subgraph bipartite (`Δ ≤ 2k`, `G[{v : d(v) = 2k}]` bipartite)**: always admits
  a `k`-stable matching (`exists_isKStable_of_maxDeg_bipartite`, via
  `Roommates.graphBound_of_maxDeg_bipartite`).
* **Triangle-free + 3-colorable + `Δ ≤ 2k`**: deciding existence of a `k`-stable matching reduces
  from 3-SAT (`exists_isKStable_triFree_iff`, `triFreeGraph_degree_le`,
  `triFreeGraph_triangle_free`, `triFreeGraph_three_colorable`, `card_VTriFree_le`).
  The construction replaces the `H_k` clique-containing blocker with a bipartite `(6k - 6)`-vertex
  blocker gadget `B_k` (`BipGadgetV k`) and replaces clause triangles with 5-cycles `C_5`.

External facts not formalized in Lean (needed to conclude NP-completeness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ (triFreeGraph φ k, triFreeProfile φ hk)` is computable in polynomial time
     (by inspection of the explicit constructive preference lists and linear size `card_VTriFree_le`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time).
-/

namespace Roommates.Complexity.DegreeRestrictions

open Roommates

/-! ## Section 1: 3-SAT and Exact `(2, 1)`-CNF Encoding -/

structure Formula where
  numVars : ℕ
  clauses : List (Fin 3 → Fin numVars × Bool)

def Formula.Satisfiable (φ : Formula) : Prop :=
  ∃ α : Fin φ.numVars → Bool,
    ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2

abbrev Occ (φ : Formula) := Fin φ.clauses.length × Fin 3

def varOf (φ : Formula) (y : Occ φ) : Fin φ.numVars := (φ.clauses[y.1] y.2).1
def signOf (φ : Formula) (y : Occ φ) : Bool := (φ.clauses[y.1] y.2).2

def allOccs (φ : Formula) : List (Occ φ) :=
  (List.finRange φ.clauses.length).flatMap fun c => (List.finRange 3).map (c, ·)

theorem mem_allOccs (φ : Formula) (y : Occ φ) : y ∈ allOccs φ := by
  unfold allOccs; rw [List.mem_flatMap]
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
    · simp only [h, cond_false] at hlt ⊢; exact ih (by simpa using hlt)

private theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hl).mp (getElem_idxOf_beq hlt)

def nextOcc (φ : Formula) (y : Occ φ) : Occ φ :=
  let L := occList φ (varOf φ y)
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  L[(L.idxOf y + 1) % L.length]'(Nat.mod_lt _ hlen)

def prevOcc (φ : Formula) (y : Occ φ) : Occ φ :=
  let L := occList φ (varOf φ y)
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  L[(L.idxOf y + L.length - 1) % L.length]'(Nat.mod_lt _ hlen)

theorem varOf_nextOcc (φ : Formula) (y : Occ φ) : varOf φ (nextOcc φ y) = varOf φ y :=
  (mem_occList_iff φ (varOf φ y) (nextOcc φ y)).mp (List.getElem_mem _)

theorem varOf_prevOcc (φ : Formula) (y : Occ φ) : varOf φ (prevOcc φ y) = varOf φ y :=
  (mem_occList_iff φ (varOf φ y) (prevOcc φ y)).mp (List.getElem_mem _)

theorem prevOcc_nextOcc (φ : Formula) (y : Occ φ) : prevOcc φ (nextOcc φ y) = y := by
  set v := varOf φ y
  set L := occList φ v
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  have hnodup : L.Nodup := nodup_occList φ v
  have hmem : y ∈ L := (mem_occList_iff φ v y).mpr rfl
  have hlt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hmem
  have hv : varOf φ (nextOcc φ y) = v := varOf_nextOcc φ y
  have hidx : L.idxOf (nextOcc φ y) = (L.idxOf y + 1) % L.length :=
    nodup_idxOf_getElem hnodup _ _
  dsimp only [prevOcc]; simp only [hv]
  have hmod : (L.idxOf (nextOcc φ y) + L.length - 1) % L.length = L.idxOf y := by
    rw [hidx]
    by_cases hlast : L.idxOf y + 1 = L.length
    · rw [hlast, Nat.mod_self, Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt1 : L.idxOf y + 1 < L.length := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      have h1 : L.idxOf y + 1 + L.length - 1 = L.idxOf y + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hget : L[(L.idxOf (nextOcc φ y) + L.length - 1) % L.length]'(Nat.mod_lt _ hlen) =
      L[L.idxOf y]'hlt := by simp only [hmod]
  rw [hget]; exact getElem_idxOf_beq hlt

theorem nextOcc_prevOcc (φ : Formula) (y : Occ φ) : nextOcc φ (prevOcc φ y) = y := by
  set v := varOf φ y
  set L := occList φ v
  have hlen : 0 < L.length := occList_pos_of_occ φ y
  have hnodup : L.Nodup := nodup_occList φ v
  have hmem : y ∈ L := (mem_occList_iff φ v y).mpr rfl
  have hlt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hmem
  have hv : varOf φ (prevOcc φ y) = v := varOf_prevOcc φ y
  have hidx : L.idxOf (prevOcc φ y) = (L.idxOf y + L.length - 1) % L.length :=
    nodup_idxOf_getElem hnodup _ _
  dsimp only [nextOcc]; simp only [hv]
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
  have hget : L[(L.idxOf (prevOcc φ y) + 1) % L.length]'(Nat.mod_lt _ hlen) =
      L[L.idxOf y]'hlt := by simp only [hmod]
  rw [hget]; exact getElem_idxOf_beq hlt

abbrev ClauseId (φ : Formula) := Fin φ.clauses.length ⊕ Occ φ

def clauseLit (φ : Formula) : ClauseId φ → Fin 3 → Option (Occ φ × Bool)
  | .inl c, j => some ((c, j), true)
  | .inr y, ⟨0, _⟩ => some (y, !signOf φ y)
  | .inr y, ⟨1, _⟩ => some (nextOcc φ y, signOf φ (nextOcc φ y))
  | .inr _, ⟨2, _⟩ => none

def negSlot (φ : Formula) (y : Occ φ) : ClauseId φ × Fin 3 :=
  if signOf φ y then (.inr y, ⟨0, by decide⟩) else (.inr (prevOcc φ y), ⟨1, by decide⟩)

def posSlot (φ : Formula) (y : Occ φ) (t : Fin 2) : ClauseId φ × Fin 3 :=
  if t.val = 0 then (.inl y.1, y.2)
  else if signOf φ y then (.inr (prevOcc φ y), ⟨1, by decide⟩) else (.inr y, ⟨0, by decide⟩)

def portOfSlot (φ : Formula) : ClauseId φ → Fin 3 → Option (Occ φ × Fin 3)
  | .inl c, j => some ((c, j), ⟨1, by decide⟩)
  | .inr y, ⟨0, _⟩ => some (y, if signOf φ y then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  | .inr y, ⟨1, _⟩ =>
      some (nextOcc φ y, if signOf φ (nextOcc φ y) then ⟨2, by decide⟩ else ⟨0, by decide⟩)
  | .inr _, ⟨2, _⟩ => none

theorem portOfSlot_negSlot (φ : Formula) (y : Occ φ) :
    portOfSlot φ (negSlot φ y).1 (negSlot φ y).2 = some (y, ⟨0, by decide⟩) := by
  unfold negSlot; cases h : signOf φ y <;> simp [portOfSlot, h, nextOcc_prevOcc]

theorem portOfSlot_posSlot_zero (φ : Formula) (y : Occ φ) :
    portOfSlot φ (posSlot φ y ⟨0, by decide⟩).1 (posSlot φ y ⟨0, by decide⟩).2 =
      some (y, ⟨1, by decide⟩) := by
  simp [posSlot, portOfSlot]

theorem portOfSlot_posSlot_one (φ : Formula) (y : Occ φ) :
    portOfSlot φ (posSlot φ y ⟨1, by decide⟩).1 (posSlot φ y ⟨1, by decide⟩).2 =
      some (y, ⟨2, by decide⟩) := by
  unfold posSlot; cases h : signOf φ y <;> simp [portOfSlot, h, nextOcc_prevOcc]

theorem portOfSlot_eq_some_zero_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portOfSlot φ c j = some (y, ⟨0, by decide⟩) ↔ (c, j) = negSlot φ y := by
  constructor
  · intro h
    rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at h
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩; cases hs : signOf φ z <;> simp [hs] at hr; simp [negSlot, hs]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
      simp [negSlot, hs, prevOcc_nextOcc]
    · cases h
  · intro h
    have hc : c = (negSlot φ y).1 := congrArg Prod.fst h
    have hj : j = (negSlot φ y).2 := congrArg Prod.snd h
    rw [hc, hj]; exact portOfSlot_negSlot φ y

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
    rw [hc, hj]; exact portOfSlot_posSlot_zero φ y

theorem portOfSlot_eq_some_two_iff (φ : Formula) (c : ClauseId φ) (j : Fin 3) (y : Occ φ) :
    portOfSlot φ c j = some (y, ⟨2, by decide⟩) ↔ (c, j) = posSlot φ y ⟨1, by decide⟩ := by
  constructor
  · intro h
    rcases c with c | z <;> fin_cases j <;> simp only [portOfSlot] at h
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩; cases hs : signOf φ z <;> simp [hs] at hr; simp [posSlot, hs]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hr⟩
      cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
      simp [posSlot, hs, prevOcc_nextOcc]
    · cases h
  · intro h
    have hc : c = (posSlot φ y ⟨1, by decide⟩).1 := congrArg Prod.fst h
    have hj : j = (posSlot φ y ⟨1, by decide⟩).2 := congrArg Prod.snd h
    rw [hc, hj]; exact portOfSlot_posSlot_one φ y

def Exact21Satisfiable (φ : Formula) : Prop :=
  ∃ β : Occ φ → Bool,
    ∀ c : ClauseId φ, ∃ j : Fin 3, ∃ y : Occ φ, ∃ pol : Bool,
      clauseLit φ c j = some (y, pol) ∧ β y = pol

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
      dsimp only [nextOcc]; simp only [hvy]
      have hidx : (occList φ v).idxOf y = i := nodup_idxOf_getElem (nodup_occList φ v) i hi'
      simp only [hidx, Nat.mod_eq_of_lt hi]
    rcases himp y with hbad | hgood
    · have hcur' : β y = signOf φ y := beq_iff_eq.mp hcur
      rw [hcur'] at hbad; cases hsy : signOf φ y <;> simp [hsy] at hbad
    · rw [hnext] at hgood; exact beq_iff_eq.mpr hgood

private theorem imp_chain_all_eq {φ : Formula} {β : Occ φ → Bool}
    (himp : ∀ y : Occ φ, β y = !signOf φ y ∨ β (nextOcc φ y) = signOf φ (nextOcc φ y))
    (v : Fin φ.numVars) {y₁ y₂ : Occ φ} (h₁ : varOf φ y₁ = v) (h₂ : varOf φ y₂ = v) :
    (β y₁ == signOf φ y₁) = (β y₂ == signOf φ y₂) := by
  have hstep : ∀ z : Occ φ, (β z == signOf φ z) = true →
      (β (nextOcc φ z) == signOf φ (nextOcc φ z)) = true := by
    intro z hz
    rcases himp z with hbad | hgood
    · have hz' : β z = signOf φ z := beq_iff_eq.mp hz
      rw [hz'] at hbad; cases hsz : signOf φ z <;> simp [hsz] at hbad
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
        intro hd; simp only [Nat.add_zero]
        have hget : L[L.idxOf z]'hltz = z := getElem_idxOf_beq hltz
        simpa [hget] using hz
      | succ d ihd =>
        intro hd
        have hd' : L.idxOf z + d < L.length := by omega
        have hprev := ihd hd'
        set u := L[L.idxOf z + d]'hd'
        have hvu : varOf φ u = v := (mem_occList_iff φ v u).mp (List.getElem_mem hd')
        have hnu : nextOcc φ u = L[L.idxOf z + (d + 1)]'hd := by
          dsimp only [nextOcc]; simp only [hvu]
          have hidx : (occList φ v).idxOf u = L.idxOf z + d :=
            nodup_idxOf_getElem (nodup_occList φ v) _ hd'
          have hmod : ((occList φ v).idxOf u + 1) % (occList φ v).length = L.idxOf z + (d + 1) := by
            change ((occList φ v).idxOf u + 1) % L.length = L.idxOf z + (d + 1)
            rw [hidx, Nat.mod_eq_of_lt (by omega)]; omega
          change L[((occList φ v).idxOf u + 1) % (occList φ v).length]'(Nat.mod_lt _ hlen) = _
          simp only [hmod]
        rw [← hnu]; exact hstep u hprev
    have hlast : (β (L[L.length - 1]'(by omega)) == signOf φ (L[L.length - 1]'(by omega))) = true := by
      have hd : L.idxOf z + (L.length - 1 - L.idxOf z) < L.length := by omega
      have h := htoLast (L.length - 1 - L.idxOf z) hd
      have heq : L.idxOf z + (L.length - 1 - L.idxOf z) = L.length - 1 := by omega
      have hget : L[L.idxOf z + (L.length - 1 - L.idxOf z)]'hd = L[L.length - 1]'(by omega) := by
        simp only [heq]
      rw [← hget]; exact h
    have hzero : (β (L[0]'hlen) == signOf φ (L[0]'hlen)) = true := by
      set u := L[L.length - 1]'(by omega)
      have hvu : varOf φ u = v := (mem_occList_iff φ v u).mp (List.getElem_mem _)
      have hnu : nextOcc φ u = L[0]'hlen := by
        dsimp only [nextOcc]; simp only [hvu]
        have hidx : (occList φ v).idxOf u = L.length - 1 := nodup_idxOf_getElem (nodup_occList φ v) _ _
        have hmod : ((occList φ v).idxOf u + 1) % (occList φ v).length = 0 := by
          change ((occList φ v).idxOf u + 1) % L.length = 0
          rw [hidx]
          have heq : L.length - 1 + 1 = L.length := by omega
          rw [heq, Nat.mod_self]
        change L[((occList φ v).idxOf u + 1) % (occList φ v).length]'(Nat.mod_lt _ hlen) = _
        simp only [hmod]
      rw [← hnu]; exact hstep u hlast
    intro w hwv
    have hmemw : w ∈ L := (mem_occList_iff φ v w).mpr hwv
    have hltw : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hmemw
    have hgetw : (occList φ v)[L.idxOf w]'hltw = w := getElem_idxOf_beq hltw
    have hres := imp_chain_const himp v (L.idxOf w) hltw hzero
    rw [hgetw] at hres; exact hres
  cases hb1 : (β y₁ == signOf φ y₁) <;> cases hb2 : (β y₂ == signOf φ y₂)
  · rfl
  · exact absurd (hwrap y₂ h₂ hb2 y₁ h₁) (by simp [hb1])
  · exact absurd (hwrap y₁ h₁ hb1 y₂ h₂) (by simp [hb2])
  · rfl

theorem exact21Satisfiable_iff (φ : Formula) :
    Exact21Satisfiable φ ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨β, hβ⟩
    have himp : ∀ y : Occ φ, β y = !signOf φ y ∨ β (nextOcc φ y) = signOf φ (nextOcc φ y) := by
      intro y
      rcases hβ (.inr y) with ⟨j, z, pol, hlit, heq⟩
      fin_cases j
      · simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
        rcases hlit with ⟨rfl, rfl⟩; exact Or.inl heq
      · simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
        rcases hlit with ⟨rfl, rfl⟩; exact Or.inr heq
      · simp [clauseLit] at hlit
    refine ⟨fun v => if h : (occList φ v).length > 0 then
        let y0 := (occList φ v)[0]'h; (β y0 == signOf φ y0) else false, fun c => ?_⟩
    rcases hβ (.inl c) with ⟨j, z, pol, hlit, heq⟩
    simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
    rcases hlit with ⟨rfl, rfl⟩
    refine ⟨j, ?_⟩; dsimp only
    have hlen : (occList φ (φ.clauses[c] j).1).length > 0 := occList_pos_of_occ φ (c, j)
    rw [dif_pos hlen]
    set y0 := (occList φ (φ.clauses[c] j).1)[0]'hlen
    have hvy0 : varOf φ y0 = (φ.clauses[c] j).1 :=
      (mem_occList_iff φ _ y0).mp (List.getElem_mem hlen)
    have hconst := imp_chain_all_eq himp (φ.clauses[c] j).1 hvy0 (show varOf φ (c, j) = _ from rfl)
    rw [hconst, heq]; simp only [signOf]; cases (φ.clauses[c] j).2 <;> rfl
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
        rw [hαy]; cases signOf φ y <;> rfl
      · refine ⟨⟨1, by decide⟩, nextOcc φ y, signOf φ (nextOcc φ y), rfl, ?_⟩
        show (α (varOf φ (nextOcc φ y)) == signOf φ (nextOcc φ y)) = signOf φ (nextOcc φ y)
        rw [varOf_nextOcc, hαy]; cases signOf φ (nextOcc φ y) <;> rfl

/-! ## Section 2: Bipartite `k`-Blocker Gadget `B_k` and Triangle-Free 3-Colorable Graph -/

/-- Vertices of the `(6k - 6)`-vertex bipartite `k`-blocker gadget `B_k` (`k ≥ 2`).
Side A: `root`, `y j`, `z i`, `zp r`.
Side B: `yLast`, `x i`, `wp i`, `w r`. -/
inductive BipGadgetV (k : ℕ) where
  | root
  | yLast
  | x (i : Fin (k - 1))
  | y (j : Fin (k - 1))
  | z (i : Fin (k - 1))
  | wp (i : Fin (k - 1))
  | w (r : Fin (k - 2))
  | zp (r : Fin (k - 2))
  deriving DecidableEq

def bipGadgetVEquiv (k : ℕ) :
    BipGadgetV k ≃ Unit ⊕ Unit ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕ Fin (k - 1) ⊕
      Fin (k - 2) ⊕ Fin (k - 2) where
  toFun := fun
    | .root => .inl ()
    | .yLast => .inr (.inl ())
    | .x i => .inr (.inr (.inl i))
    | .y j => .inr (.inr (.inr (.inl j)))
    | .z i => .inr (.inr (.inr (.inr (.inl i))))
    | .wp i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .w r => .inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))
    | .zp r => .inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))
  invFun := fun
    | .inl () => .root
    | .inr (.inl ()) => .yLast
    | .inr (.inr (.inl i)) => .x i
    | .inr (.inr (.inr (.inl j))) => .y j
    | .inr (.inr (.inr (.inr (.inl i)))) => .z i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .wp i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))) => .w r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))) => .zp r
  left_inv := by rintro (_ | _ | i | j | i | i | r | r) <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩ | i | j | i | i | r | r) <;> rfl

instance (k : ℕ) : Fintype (BipGadgetV k) :=
  Fintype.ofEquiv _ (bipGadgetVEquiv k).symm

theorem card_bipGadgetV {k : ℕ} (hk : 2 ≤ k) : Fintype.card (BipGadgetV k) = 6 * k - 6 := by
  have h := Fintype.card_congr (bipGadgetVEquiv k)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
  omega

/-- Bipartition side of `BipGadgetV k`: `true` = Side A (`root, y, z, zp`), `false` = Side B. -/
def bipSide {k : ℕ} : BipGadgetV k → Bool
  | .root | .y _ | .z _ | .zp _ => true
  | .yLast | .x _ | .wp _ | .w _ => false

/-- Internal adjacency of the bipartite `k`-blocker gadget `B_k`. -/
def bipGadgetAdj {k : ℕ} : BipGadgetV k → BipGadgetV k → Prop
  | .root, .x _ => True
  | .x _, .root => True
  | .root, .yLast => True
  | .yLast, .root => True
  | .root, .w _ => True
  | .w _, .root => True
  | .yLast, .y _ => True
  | .y _, .yLast => True
  | .x _, .y _ => True
  | .y _, .x _ => True
  | .x _, .z _ => True
  | .z _, .x _ => True
  | .y _, .wp _ => True
  | .wp _, .y _ => True
  | .wp i, .z j => i = j
  | .z i, .wp j => i = j
  | .w r, .zp s => r = s
  | .zp r, .w s => r = s
  | _, _ => False

instance (k : ℕ) : DecidableRel (@bipGadgetAdj k) := by
  intro a b; cases a <;> cases b <;> simp only [bipGadgetAdj] <;> infer_instance

theorem bipGadgetAdj_symm {k : ℕ} {a b : BipGadgetV k} (h : bipGadgetAdj a b) :
    bipGadgetAdj b a := by
  cases a <;> cases b <;> simp only [bipGadgetAdj] at h ⊢ <;> exact h.symm

theorem bipGadgetAdj_bipartite {k : ℕ} {a b : BipGadgetV k} (h : bipGadgetAdj a b) :
    bipSide a ≠ bipSide b := by
  cases a <;> cases b <;> simp [bipGadgetAdj, bipSide] at h ⊢

theorem bipGadgetAdj_irrefl {k : ℕ} (a : BipGadgetV k) : ¬ bipGadgetAdj a a :=
  fun h => bipGadgetAdj_bipartite h rfl

/-- Cyclic successor and predecessor on `Fin 5`. -/
def fNext5 (j : Fin 5) : Fin 5 := ⟨(j.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
def fPrev5 (j : Fin 5) : Fin 5 := ⟨(j.val + 4) % 5, Nat.mod_lt _ (by decide)⟩

theorem fPrev5_fNext5 (j : Fin 5) : fPrev5 (fNext5 j) = j := by fin_cases j <;> decide
theorem fNext5_fPrev5 (j : Fin 5) : fNext5 (fPrev5 j) = j := by fin_cases j <;> decide
theorem fNext5_ne (j : Fin 5) : fNext5 j ≠ j := by fin_cases j <;> decide
theorem fPrev5_ne (j : Fin 5) : fPrev5 j ≠ j := by fin_cases j <;> decide
theorem fNext5_ne_fPrev5 (j : Fin 5) : fNext5 j ≠ fPrev5 j := by fin_cases j <;> decide

/-- Embed `Fin 3` into the first three vertices `{0, 1, 2}` of `Fin 5`. -/
def fin3To5 (j : Fin 3) : Fin 5 := ⟨j.val, by omega⟩

theorem fin3To5_inj {a b : Fin 3} (h : fin3To5 a = fin3To5 b) : a = b :=
  Fin.ext (by simpa [fin3To5] using congrArg Fin.val h)

/-- Real (non-blocker) vertices of the triangle-free construction (`35m` vertices total). -/
inductive RealV5 (φ : Formula) where
  | cl (c : ClauseId φ) (j : Fin 5)
  | varA (y : Occ φ)
  | varB (y : Occ φ) (t : Fin 2)
  | varP (y : Occ φ) (t : Fin 2)
  deriving DecidableEq

def realV5Equiv (φ : Formula) :
    RealV5 φ ≃ (ClauseId φ × Fin 5) ⊕ Occ φ ⊕ (Occ φ × Fin 2) ⊕ (Occ φ × Fin 2) where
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

instance (φ : Formula) : Fintype (RealV5 φ) :=
  Fintype.ofEquiv _ (realV5Equiv φ).symm

/-- Variable port vertex attached to 5-cycle clause slot `(c, j)`, or `none` if inactive or `j ≥ 3`. -/
def portVertex5 (φ : Formula) (c : ClauseId φ) (j : Fin 5) : Option (RealV5 φ) :=
  if hj : j.val < 3 then
    match portOfSlot φ c ⟨j.val, hj⟩ with
    | some (y, ⟨0, _⟩) => some (.varA y)
    | some (y, ⟨1, _⟩) => some (.varP y ⟨0, by decide⟩)
    | some (y, ⟨2, _⟩) => some (.varP y ⟨1, by decide⟩)
    | none => none
  else none

theorem portVertex5_eq_varA_iff (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) :
    portVertex5 φ c j = some (.varA y) ↔ c = (negSlot φ y).1 ∧ j = fin3To5 (negSlot φ y).2 := by
  unfold portVertex5
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte]
    have hiff := portOfSlot_eq_some_zero_iff φ c ⟨j.val, hj⟩ y
    constructor
    · intro h
      have h0 : portOfSlot φ c ⟨j.val, hj⟩ = some (y, ⟨0, by decide⟩) := by
        cases hq : portOfSlot φ c ⟨j.val, hj⟩ with
        | none => simp [hq] at h
        | some p =>
          rcases p with ⟨z, r⟩; fin_cases r <;> simp [hq] at h
          rcases h with rfl; rfl
      have hp := hiff.mp h0
      exact ⟨congrArg Prod.fst hp, Fin.ext (congrArg (fun q => q.2.val) hp)⟩
    · rintro ⟨hc, rfl⟩
      have h0 : portOfSlot φ c ⟨(fin3To5 (negSlot φ y).2).val, hj⟩ = some (y, ⟨0, by decide⟩) :=
        hiff.mpr (Prod.ext hc (Fin.ext rfl))
      simp [h0]
  · simp only [hj, ↓reduceDIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, rfl⟩; exact absurd (negSlot φ y).2.isLt hj

theorem portVertex5_eq_varP_iff (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) (t : Fin 2) :
    portVertex5 φ c j = some (.varP y t) ↔ c = (posSlot φ y t).1 ∧ j = fin3To5 (posSlot φ y t).2 := by
  unfold portVertex5
  by_cases hj : j.val < 3
  · simp only [hj, ↓reduceDIte]
    fin_cases t
    · have hiff := portOfSlot_eq_some_one_iff φ c ⟨j.val, hj⟩ y
      constructor
      · intro h
        have h0 : portOfSlot φ c ⟨j.val, hj⟩ = some (y, ⟨1, by decide⟩) := by
          cases hq : portOfSlot φ c ⟨j.val, hj⟩ with
          | none => simp [hq] at h
          | some p =>
            rcases p with ⟨z, r⟩; fin_cases r <;> simp [hq] at h
            rcases h with rfl; rfl
        have hp := hiff.mp h0
        exact ⟨congrArg Prod.fst hp, Fin.ext (congrArg (fun q => q.2.val) hp)⟩
      · rintro ⟨hc, rfl⟩
        have h0 := hiff.mpr (Prod.ext hc (Fin.ext rfl))
        rw [h0]
    · have hiff := portOfSlot_eq_some_two_iff φ c ⟨j.val, hj⟩ y
      constructor
      · intro h
        have h0 : portOfSlot φ c ⟨j.val, hj⟩ = some (y, ⟨2, by decide⟩) := by
          cases hq : portOfSlot φ c ⟨j.val, hj⟩ with
          | none => simp [hq] at h
          | some p =>
            rcases p with ⟨z, r⟩; fin_cases r <;> simp [hq] at h
            rcases h with rfl; rfl
        have hp := hiff.mp h0
        exact ⟨congrArg Prod.fst hp, Fin.ext (congrArg (fun q => q.2.val) hp)⟩
      · rintro ⟨hc, rfl⟩
        have h0 := hiff.mpr (Prod.ext hc (Fin.ext rfl))
        rw [h0]
  · simp only [hj, ↓reduceDIte]
    constructor
    · intro h; cases h
    · rintro ⟨_, rfl⟩; exact absurd (posSlot φ y t).2.isLt hj

theorem portVertex5_ne_cl (φ : Formula) (c : ClauseId φ) (j : Fin 5) (c' : ClauseId φ) (j' : Fin 5) :
    portVertex5 φ c j ≠ some (.cl c' j') := by
  unfold portVertex5; split_ifs with hj
  · cases hq : portOfSlot φ c ⟨j.val, hj⟩ with
    | none => simp
    | some p => rcases p with ⟨z, r⟩; fin_cases r <;> simp
  · simp

theorem portVertex5_ne_varB (φ : Formula) (c : ClauseId φ) (j : Fin 5) (y : Occ φ) (t : Fin 2) :
    portVertex5 φ c j ≠ some (.varB y t) := by
  unfold portVertex5; split_ifs with hj
  · cases hq : portOfSlot φ c ⟨j.val, hj⟩ with
    | none => simp
    | some p => rcases p with ⟨z, r⟩; fin_cases r <;> simp
  · simp

/-- Number of `B_k` blocker gadgets attached to each real vertex host. -/
def numPads5 {φ : Formula} (k : ℕ) : RealV5 φ → ℕ
  | .cl c j => if (portVertex5 φ c j).isSome then 2 * k - 3 else 2 * k - 2
  | .varA _ => k - 1
  | .varB _ _ => k - 2
  | .varP _ _ => 0

abbrev VTriFree (φ : Formula) (k : ℕ) :=
  RealV5 φ ⊕ (Σ h : RealV5 φ, Fin (numPads5 k h) × BipGadgetV k)

def realAdj5 (φ : Formula) : RealV5 φ → RealV5 φ → Prop
  | .cl c j, .cl c' j' => c = c' ∧ (j' = fNext5 j ∨ j' = fPrev5 j)
  | .cl c j, v => portVertex5 φ c j = some v
  | .varA y, .cl c j => c = (negSlot φ y).1 ∧ j = fin3To5 (negSlot φ y).2
  | .varA y, .varB y' _ => y = y'
  | .varB y _, .varA y' => y = y'
  | .varB y t, .varP y' t' => y = y' ∧ t = t'
  | .varP y t, .varB y' t' => y = y' ∧ t = t'
  | .varP y t, .cl c j => c = (posSlot φ y t).1 ∧ j = fin3To5 (posSlot φ y t).2
  | _, _ => False

instance (φ : Formula) : DecidableRel (realAdj5 φ) := by
  intro a b; cases a <;> cases b <;> simp only [realAdj5] <;> infer_instance

theorem realAdj5_symm {φ : Formula} {a b : RealV5 φ} (h : realAdj5 φ a b) : realAdj5 φ b a := by
  cases a <;> cases b <;> simp only [realAdj5] at h ⊢
  · rcases h with ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, Or.inr (fPrev5_fNext5 _).symm⟩
    · exact ⟨rfl, Or.inl (fNext5_fPrev5 _).symm⟩
  · exact (portVertex5_eq_varA_iff φ _ _ _).mp h
  · exact absurd h (portVertex5_ne_varB φ _ _ _ _)
  · exact (portVertex5_eq_varP_iff φ _ _ _ _).mp h
  · exact (portVertex5_eq_varA_iff φ _ _ _).mpr h
  · exact h.symm
  · exact h.symm
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact (portVertex5_eq_varP_iff φ _ _ _ _).mpr h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem realAdj5_irrefl {φ : Formula} (a : RealV5 φ) : ¬ realAdj5 φ a a := by
  cases a <;> simp only [realAdj5, not_false_eq_true]
  rintro ⟨_, h | h⟩
  · exact fNext5_ne _ h.symm
  · exact fPrev5_ne _ h.symm

def triFreeAdj (φ : Formula) (k : ℕ) : VTriFree φ k → VTriFree φ k → Prop
  | .inl a, .inl b => realAdj5 φ a b
  | .inl a, .inr ⟨h, _, .root⟩ => a = h
  | .inr ⟨h, _, .root⟩, .inl a => a = h
  | .inr ⟨h₁, i₁, u₁⟩, .inr ⟨h₂, i₂, u₂⟩ =>
      ∃ (heq : h₁ = h₂), (heq ▸ i₁ : Fin (numPads5 k h₂)) = i₂ ∧ bipGadgetAdj u₁ u₂
  | _, _ => False

instance (φ : Formula) (k : ℕ) : DecidableRel (triFreeAdj φ k) := by
  intro a b
  rcases a with a | ⟨h₁, i₁, u₁⟩ <;> rcases b with b | ⟨h₂, i₂, u₂⟩
  · exact inferInstanceAs (Decidable (realAdj5 φ a b))
  · cases u₂ <;> simp only [triFreeAdj] <;> infer_instance
  · cases u₁ <;> simp only [triFreeAdj] <;> infer_instance
  · simp only [triFreeAdj]
    by_cases hh : h₁ = h₂
    · subst hh
      exact if h : i₁ = i₂ ∧ bipGadgetAdj u₁ u₂ then isTrue ⟨rfl, h.1, h.2⟩
        else isFalse (fun ⟨_, hi, hu⟩ => h ⟨hi, hu⟩)
    · exact isFalse (fun ⟨heq, _, _⟩ => hh heq)

/-- The triangle-free, 3-colorable, max-degree `≤ 2k` acceptability graph for 3-SAT formula `φ`. -/
def triFreeGraph (φ : Formula) (k : ℕ) : SimpleGraph (VTriFree φ k) where
  Adj := triFreeAdj φ k
  symm := by
    intro a b h
    rcases a with a | ⟨h₁, i₁, u₁⟩ <;> rcases b with b | ⟨h₂, i₂, u₂⟩ <;>
      simp only [triFreeAdj] at h ⊢
    · exact realAdj5_symm h
    · cases u₂ <;> simp_all
    · cases u₁ <;> simp_all
    · rcases h with ⟨rfl, rfl, hu⟩; exact ⟨rfl, rfl, bipGadgetAdj_symm hu⟩
  loopless := by
    intro a h
    rcases a with a | ⟨h₁, i₁, u₁⟩ <;> simp only [triFreeAdj] at h
    · exact realAdj5_irrefl a h
    · rcases h with ⟨_, _, hu⟩; exact bipGadgetAdj_irrefl u₁ hu

instance (φ : Formula) (k : ℕ) : DecidableRel (triFreeGraph φ k).Adj :=
  inferInstanceAs (DecidableRel (triFreeAdj φ k))

/-- Explicit proper 3-coloring of `RealV5 φ`. -/
def realColor {φ : Formula} : RealV5 φ → Fin 3
  | .cl _ j => match j.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨0, by decide⟩
      | 3 => ⟨1, by decide⟩
      | _ => ⟨2, by decide⟩
  | .varA _ => ⟨2, by decide⟩
  | .varB _ _ => ⟨0, by decide⟩
  | .varP _ _ => ⟨2, by decide⟩

/-- Explicit proper 3-coloring of `triFreeGraph φ k`. -/
def triFreeColor {φ : Formula} {k : ℕ} : VTriFree φ k → Fin 3
  | .inl a => realColor a
  | .inr ⟨h, _, u⟩ =>
      if bipSide u then ⟨((realColor h).val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      else realColor h

theorem triFreeGraph_three_colorable (φ : Formula) (k : ℕ) :
    ∀ u v : VTriFree φ k, (triFreeGraph φ k).Adj u v → triFreeColor u ≠ triFreeColor v := by
  intro u v hadj
  have hcl_lt2 : ∀ (c : ClauseId φ) (j : Fin 3), (realColor (.cl c (fin3To5 j))).val < 2 := by
    intro c j; fin_cases j <;> simp [realColor, fin3To5]
  rcases u with a | ⟨h₁, i₁, u₁⟩ <;> rcases v with b | ⟨h₂, i₂, u₂⟩
  · change realAdj5 φ a b at hadj
    cases a with
    | cl c j =>
      cases b with
      | cl c' j' =>
        simp only [realAdj5] at hadj
        rcases hadj with ⟨rfl, rfl | rfl⟩ <;> fin_cases j <;> simp [triFreeColor, realColor, fNext5, fPrev5]
      | varA y =>
        simp only [realAdj5] at hadj
        rcases (portVertex5_eq_varA_iff φ c j y).mp hadj with ⟨_, rfl⟩
        have hlt := hcl_lt2 c (negSlot φ y).2
        intro heq; have hv := congrArg Fin.val heq; change (realColor (.cl c (fin3To5 (negSlot φ y).2))).val = 2 at hv; omega
      | varB y t =>
        simp only [realAdj5] at hadj; exact absurd hadj (portVertex5_ne_varB φ c j y t)
      | varP y t =>
        simp only [realAdj5] at hadj
        rcases (portVertex5_eq_varP_iff φ c j y t).mp hadj with ⟨_, rfl⟩
        have hlt := hcl_lt2 c (posSlot φ y t).2
        intro heq; have hv := congrArg Fin.val heq; change (realColor (.cl c (fin3To5 (posSlot φ y t).2))).val = 2 at hv; omega
    | varA y =>
      cases b with
      | cl c j =>
        simp only [realAdj5] at hadj
        rcases hadj with ⟨_, rfl⟩
        have hlt := hcl_lt2 c (negSlot φ y).2
        intro heq; have hv := congrArg Fin.val heq; change 2 = (realColor (.cl c (fin3To5 (negSlot φ y).2))).val at hv; omega
      | varA _ => simp only [realAdj5] at hadj
      | varB _ _ => simp only [triFreeColor, realColor]; decide
      | varP _ _ => simp only [realAdj5] at hadj
    | varB y t =>
      cases b with
      | cl _ _ => simp only [realAdj5] at hadj
      | varA _ => simp only [triFreeColor, realColor]; decide
      | varB _ _ => simp only [realAdj5] at hadj
      | varP _ _ => simp only [triFreeColor, realColor]; decide
    | varP y t =>
      cases b with
      | cl c j =>
        simp only [realAdj5] at hadj
        rcases hadj with ⟨_, rfl⟩
        have hlt := hcl_lt2 c (posSlot φ y t).2
        intro heq; have hv := congrArg Fin.val heq; change 2 = (realColor (.cl c (fin3To5 (posSlot φ y t).2))).val at hv; omega
      | varA _ => simp only [realAdj5] at hadj
      | varB _ _ => simp only [triFreeColor, realColor]; decide
      | varP _ _ => simp only [realAdj5] at hadj
  · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj; simp only [triFreeColor, bipSide, ↓reduceIte]
    have hlt := (realColor a).isLt
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj; simp only [triFreeColor, bipSide, ↓reduceIte]
    have hlt := (realColor b).isLt
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · simp only [triFreeGraph, triFreeAdj] at hadj
    rcases hadj with ⟨rfl, rfl, hgad⟩
    have hside := bipGadgetAdj_bipartite hgad
    have hlt := (realColor h₁).isLt
    simp only [triFreeColor]
    cases hs1 : bipSide u₁ <;> cases hs2 : bipSide u₂ <;> simp [hs1, hs2] at hside ⊢
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

/-- `triFreeGraph φ k` is triangle-free (contains no `K_3`). -/
theorem triFreeGraph_triangle_free (φ : Formula) (k : ℕ) :
    ∀ a b c : VTriFree φ k,
      ¬ ((triFreeGraph φ k).Adj a b ∧ (triFreeGraph φ k).Adj b c ∧ (triFreeGraph φ k).Adj c a) := by
  have hc5 : ∀ j₁ j₂ j₃ : Fin 5,
      (j₂ = fNext5 j₁ ∨ j₂ = fPrev5 j₁) → (j₃ = fNext5 j₂ ∨ j₃ = fPrev5 j₂) →
      (j₁ = fNext5 j₃ ∨ j₁ = fPrev5 j₃) → False := by
    intro j₁ j₂ j₃ h1 h2 h3
    fin_cases j₁ <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [fNext5, fPrev5] at h3
  have hreal : ∀ x y z : RealV5 φ, ¬ (realAdj5 φ x y ∧ realAdj5 φ y z ∧ realAdj5 φ z x) := by
    have hno_cl_cl_noncl : ∀ (c : ClauseId φ) (j₁ j₂ : Fin 5) (w : RealV5 φ),
        (j₂ = fNext5 j₁ ∨ j₂ = fPrev5 j₁) → realAdj5 φ (.cl c j₂) w → realAdj5 φ w (.cl c j₁) →
        (∀ c' j', w ≠ .cl c' j') → False := by
      intro c j₁ j₂ w h12 h2w hw1 hne
      cases w with
      | cl c' j' => exact hne c' j' rfl
      | varA y =>
        simp only [realAdj5] at h2w hw1
        have h2 := (portVertex5_eq_varA_iff φ c j₂ y).mp h2w
        have heq : j₂ = j₁ := h2.2.trans hw1.2.symm
        rcases h12 with h | h <;> rw [h] at heq
        · exact fNext5_ne j₁ heq
        · exact fPrev5_ne j₁ heq
      | varB y t => simp only [realAdj5] at hw1
      | varP y t =>
        simp only [realAdj5] at h2w hw1
        have h2 := (portVertex5_eq_varP_iff φ c j₂ y t).mp h2w
        have heq : j₂ = j₁ := h2.2.trans hw1.2.symm
        rcases h12 with h | h <;> rw [h] at heq
        · exact fNext5_ne j₁ heq
        · exact fPrev5_ne j₁ heq
    intro x y z ⟨h1, h2, h3⟩
    cases x with
    | cl cx jx =>
      cases y with
      | cl cy jy =>
        simp only [realAdj5] at h1; rcases h1 with ⟨rfl, hxy⟩
        cases z with
        | cl cz jz =>
          simp only [realAdj5] at h2 h3
          rcases h2 with ⟨rfl, hyz⟩; rcases h3 with ⟨_, hzx⟩
          exact hc5 jx jy jz hxy hyz hzx
        | varA _ => exact hno_cl_cl_noncl cx jx jy _ hxy h2 h3 (fun _ _ h => by cases h)
        | varB _ _ => exact hno_cl_cl_noncl cx jx jy _ hxy h2 h3 (fun _ _ h => by cases h)
        | varP _ _ => exact hno_cl_cl_noncl cx jx jy _ hxy h2 h3 (fun _ _ h => by cases h)
      | varA _ =>
        cases z with
        | cl cz jz =>
          simp only [realAdj5] at h3; rcases h3 with ⟨rfl, hzx⟩
          exact hno_cl_cl_noncl cz jz jx _ hzx h1 h2 (fun _ _ h => by cases h)
        | varA _ => simp only [realAdj5] at h2
        | varB _ _ => simp only [realAdj5] at h3
        | varP _ _ => simp only [realAdj5] at h2
      | varB _ _ => simp only [realAdj5] at h1; exact portVertex5_ne_varB φ _ _ _ _ h1
      | varP _ _ =>
        cases z with
        | cl cz jz =>
          simp only [realAdj5] at h3; rcases h3 with ⟨rfl, hzx⟩
          exact hno_cl_cl_noncl cz jz jx _ hzx h1 h2 (fun _ _ h => by cases h)
        | varA _ => simp only [realAdj5] at h2
        | varB _ _ => simp only [realAdj5] at h3
        | varP _ _ => simp only [realAdj5] at h2
    | varA _ =>
      cases y with
      | cl cy jy =>
        cases z with
        | cl cz jz =>
          simp only [realAdj5] at h2; rcases h2 with ⟨rfl, hyz⟩
          exact hno_cl_cl_noncl cy jy jz _ hyz h3 h1 (fun _ _ h => by cases h)
        | varA _ => simp only [realAdj5] at h3
        | varB _ _ => simp only [realAdj5] at h2; exact portVertex5_ne_varB φ _ _ _ _ h2
        | varP _ _ => simp only [realAdj5] at h3
      | varA _ => simp only [realAdj5] at h1
      | varB _ _ =>
        cases z <;> simp only [realAdj5] at h2 h3
      | varP _ _ => simp only [realAdj5] at h1
    | varB _ _ =>
      cases y <;> cases z <;> simp only [realAdj5] at h1 h2 h3
      · exact portVertex5_ne_varB φ _ _ _ _ h3
      · exact portVertex5_ne_varB φ _ _ _ _ h3
    | varP _ _ =>
      cases y with
      | cl cy jy =>
        cases z with
        | cl cz jz =>
          simp only [realAdj5] at h2; rcases h2 with ⟨rfl, hyz⟩
          exact hno_cl_cl_noncl cy jy jz _ hyz h3 h1 (fun _ _ h => by cases h)
        | varA _ => simp only [realAdj5] at h3
        | varB _ _ => simp only [realAdj5] at h2; exact portVertex5_ne_varB φ _ _ _ _ h2
        | varP _ _ => simp only [realAdj5] at h3
      | varA _ => simp only [realAdj5] at h1
      | varB _ _ =>
        cases z <;> simp only [realAdj5] at h2 h3
      | varP _ _ => simp only [realAdj5] at h1
  intro a b c ⟨hab, hbc, hca⟩
  rcases a with a | ⟨ha, ia, ua⟩ <;> rcases b with b | ⟨hb, ib, ub⟩ <;> rcases c with c | ⟨hc, ic, uc⟩
  · exact hreal a b c ⟨hab, hbc, hca⟩
  · cases uc <;> simp only [triFreeGraph, triFreeAdj] at hbc hca
    subst hbc; subst hca; exact realAdj5_irrefl _ hab
  · cases ub <;> simp only [triFreeGraph, triFreeAdj] at hab hbc
    subst hab; subst hbc; exact realAdj5_irrefl _ hca
  · cases ub <;> simp only [triFreeGraph, triFreeAdj] at hab
    cases uc <;> simp only [triFreeGraph, triFreeAdj] at hca
    simp only [triFreeGraph, triFreeAdj] at hbc
    rcases hbc with ⟨_, _, hgad⟩; exact bipGadgetAdj_irrefl .root hgad
  · cases ua <;> simp only [triFreeGraph, triFreeAdj] at hab hca
    subst hab; subst hca; exact realAdj5_irrefl _ hbc
  · cases ua <;> simp only [triFreeGraph, triFreeAdj] at hab
    cases uc <;> simp only [triFreeGraph, triFreeAdj] at hbc
    simp only [triFreeGraph, triFreeAdj] at hca
    rcases hca with ⟨_, _, hgad⟩; exact bipGadgetAdj_irrefl .root hgad
  · cases ua <;> simp only [triFreeGraph, triFreeAdj] at hca
    cases ub <;> simp only [triFreeGraph, triFreeAdj] at hbc
    simp only [triFreeGraph, triFreeAdj] at hab
    rcases hab with ⟨_, _, hgad⟩; exact bipGadgetAdj_irrefl .root hgad
  · simp only [triFreeGraph, triFreeAdj] at hab hbc hca
    rcases hab with ⟨rfl, rfl, h1⟩
    rcases hbc with ⟨rfl, rfl, h2⟩
    rcases hca with ⟨_, _, h3⟩
    have s1 := bipGadgetAdj_bipartite h1
    have s2 := bipGadgetAdj_bipartite h2
    have s3 := bipGadgetAdj_bipartite h3
    cases h1s : bipSide ua <;> cases h2s : bipSide ub <;> cases h3s : bipSide uc <;>
      simp [h1s, h2s, h3s] at s1 s2 s3

/-- Polynomial vertex count bound for `VTriFree φ k`: at most `35m * (1 + (2k - 2)(6k - 6))`. -/
theorem card_VTriFree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (VTriFree φ k) ≤
      35 * φ.clauses.length * (1 + (2 * k - 2) * (6 * k - 6)) := by
  have hreal : Fintype.card (RealV5 φ) = 35 * φ.clauses.length := by
    have h := Fintype.card_congr (realV5Equiv φ)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hpad : ∀ h : RealV5 φ, numPads5 k h ≤ 2 * k - 2 := by
    intro h
    cases h with
    | cl c j => simp only [numPads5]; split_ifs <;> omega
    | varA _ => simp only [numPads5]; omega
    | varB _ _ => simp only [numPads5]; omega
    | varP _ _ => simp only [numPads5]; omega
  have hsum : Fintype.card (VTriFree φ k) =
      Fintype.card (RealV5 φ) +
        ∑ h : RealV5 φ, numPads5 k h * Fintype.card (BipGadgetV k) := by
    simp only [VTriFree, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [hsum, card_bipGadgetV hk]
  have hle : ∑ h : RealV5 φ, numPads5 k h * (6 * k - 6) ≤
      ∑ _h : RealV5 φ, (2 * k - 2) * (6 * k - 6) :=
    Finset.sum_le_sum fun h _ => Nat.mul_le_mul_right _ (hpad h)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hreal] at hle
  rw [hreal]
  calc 35 * φ.clauses.length + ∑ h : RealV5 φ, numPads5 k h * (6 * k - 6)
      ≤ 35 * φ.clauses.length + 35 * φ.clauses.length * ((2 * k - 2) * (6 * k - 6)) := by omega
    _ = 35 * φ.clauses.length * (1 + (2 * k - 2) * (6 * k - 6)) := by ring
/-! ## Section 3: Strict Preference Profile `triFreeProfile` and Degree Bound `Δ ≤ 2k` -/

/-- Direct integer rank function on `VTriFree φ k` (`k ≥ 2`). -/
def triFreeRank (φ : Formula) (k : ℕ) : VTriFree φ k → VTriFree φ k → ℕ
  | .inl (.cl c j), .inl v =>
      if v = .cl c j then 2 * k + 1
      else if v = .cl c (fNext5 j) then 1
      else if v = .cl c (fPrev5 j) then k + 1
      else if portVertex5 φ c j = some v then 2
      else 0
  | .inl (.cl c j), .inr ⟨h, idx, .root⟩ =>
      if h = .cl c j then
        if (portVertex5 φ c j).isSome then
          if idx.val < k - 2 then idx.val + 3 else idx.val + 4
        else
          if idx.val < k - 1 then idx.val + 2 else idx.val + 3
      else 0
  | .inl (.varA y), .inl v =>
      if v = .varA y then k + 3
      else if v = .varB y ⟨0, by decide⟩ then 1
      else if v = .varB y ⟨1, by decide⟩ then 2
      else if v = .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2) then k + 2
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
      else if v = .cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2) then 2
      else 0
  | .inr ⟨h, _, .root⟩, .inl a =>
      if a = h then 2 * k - 1 else 0
  | .inr ⟨h₁, i₁, u₁⟩, .inr ⟨h₂, i₂, u₂⟩ =>
      if heq : h₁ = h₂ then
        if (heq ▸ i₁ : Fin (numPads5 k h₂)) = i₂ then
          match u₁, u₂ with
          | .root, .root => 2 * k
          | .root, .x a => a.val + 1
          | .root, .yLast => k
          | .root, .w r => k + 1 + r.val
          | .yLast, .yLast => k + 1
          | .yLast, .y j => j.val + 1
          | .yLast, .root => k
          | .x a, .x a' => if a' = a then 2 * k else 0
          | .x _, .root => 1
          | .x _, .y j => j.val + 2
          | .x _, .z b => k + 1 + b.val
          | .y j, .y j' => if j' = j then 2 * k else 0
          | .y _, .yLast => 1
          | .y _, .wp a => a.val + 2
          | .y _, .x a => k + 1 + a.val
          | .wp a, .wp a' => if a' = a then k + 1 else 0
          | .wp a, .z b => if b = a then 1 else 0
          | .wp _, .y j => j.val + 2
          | .z a, .z a' => if a' = a then k + 1 else 0
          | .z a, .wp b => if b = a then 1 else 0
          | .z _, .x b => b.val + 2
          | .w r, .w r' => if r' = r then 3 else 0
          | .w r, .zp s => if s = r then 1 else 0
          | .w _, .root => 2
          | .zp r, .zp r' => if r' = r then 2 else 0
          | .zp r, .w s => if s = r then 1 else 0
          | _, _ => 0
        else 0
      else 0
  | _, _ => 0

private theorem triFreeRank_self_le {φ : Formula} {k : ℕ} (hk : 2 ≤ k) (v : VTriFree φ k) :
    triFreeRank φ k v v ≤ 2 * k + 1 := by
  rcases v with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h, idx, u⟩
  · simp [triFreeRank]
  · simp [triFreeRank]; omega
  · simp [triFreeRank]; omega
  · simp [triFreeRank]; omega
  · cases u <;> simp [triFreeRank] <;> omega

theorem triFreeRank_bounds_of_adj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {u v : VTriFree φ k} (hadj : (triFreeGraph φ k).Adj u v) :
    1 ≤ triFreeRank φ k u v ∧ triFreeRank φ k u v < triFreeRank φ k u u := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₁, i₁, u₁⟩ <;>
    rcases v with v | ⟨h₂, i₂, u₂⟩
  · change realAdj5 φ (.cl c j) v at hadj
    cases v with
    | cl c' j' =>
      simp only [realAdj5] at hadj
      rcases hadj with ⟨rfl, rfl | rfl⟩
      · simp [triFreeRank, fNext5_ne]; omega
      · simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm]; omega
    | varA y =>
      simp only [realAdj5] at hadj
      simp [triFreeRank, hadj]; omega
    | varB y t =>
      simp only [realAdj5] at hadj; exact absurd hadj (portVertex5_ne_varB φ c j y t)
    | varP y t =>
      simp only [realAdj5] at hadj
      simp [triFreeRank, hadj]; omega
  · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj
    simp only [triFreeRank, ↓reduceIte]
    have hi := i₂.isLt
    simp only [numPads5] at hi
    cases hp : (portVertex5 φ c j).isSome <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hi ⊢ <;>
      split_ifs <;> omega
  · change realAdj5 φ (.varA y) v at hadj
    cases v with
    | cl c' j' =>
      simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
      simp [triFreeRank]
    | varA _ => simp only [realAdj5] at hadj
    | varB y' t =>
      simp only [realAdj5] at hadj; subst hadj
      fin_cases t <;> simp [triFreeRank]
    | varP _ _ => simp only [realAdj5] at hadj
  · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj
    have hi := i₂.isLt; simp only [numPads5] at hi
    simp [triFreeRank]; omega
  · change realAdj5 φ (.varB y t) v at hadj
    cases v with
    | cl _ _ => simp only [realAdj5] at hadj
    | varA y' =>
      simp only [realAdj5] at hadj; subst hadj
      simp [triFreeRank]; omega
    | varB _ _ => simp only [realAdj5] at hadj
    | varP y' t' =>
      simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
      simp [triFreeRank]; omega
  · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj
    have hi := i₂.isLt; simp only [numPads5] at hi
    simp [triFreeRank]; omega
  · change realAdj5 φ (.varP y t) v at hadj
    cases v with
    | cl c' j' =>
      simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
      simp [triFreeRank]
    | varA _ => simp only [realAdj5] at hadj
    | varB y' t' =>
      simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
      simp [triFreeRank]
    | varP _ _ => simp only [realAdj5] at hadj
  · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj; exact Fin.elim0 i₂
  · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at hadj
    subst hadj; simp [triFreeRank]; omega
  · simp only [triFreeGraph, triFreeAdj] at hadj
    rcases hadj with ⟨rfl, rfl, hgad⟩
    cases u₁ <;> cases u₂ <;> simp only [bipGadgetAdj] at hgad
    all_goals try (subst hgad)
    all_goals simp [triFreeRank]
    all_goals omega

private theorem triFreeRank_inj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u v₁ v₂ : VTriFree φ k)
    (h₁ : (triFreeGraph φ k).Adj u v₁) (h₂ : (triFreeGraph φ k).Adj u v₂)
    (heq : triFreeRank φ k u v₁ = triFreeRank φ k u v₂) : v₁ = v₂ := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₀, i₀, u₀⟩
  · -- cl c j
    rcases v₁ with v₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with v₂ | ⟨h₂, i₂, u₂⟩
    · change realAdj5 φ (.cl c j) v₁ at h₁
      change realAdj5 φ (.cl c j) v₂ at h₂
      cases v₁ with
      | cl c₁ j₁ =>
        simp only [realAdj5] at h₁; rcases h₁ with ⟨rfl, rfl | rfl⟩
        · cases v₂ with
          | cl c₂ j₂ =>
            simp only [realAdj5] at h₂; rcases h₂ with ⟨rfl, rfl | rfl⟩
            · rfl
            · simp [triFreeRank, fNext5_ne, fPrev5_ne, (fNext5_ne_fPrev5 j).symm] at heq; omega
          | varA y =>
            simp only [realAdj5] at h₂; simp [triFreeRank, fNext5_ne, h₂] at heq
          | varB y t => exact absurd h₂ (portVertex5_ne_varB φ c j y t)
          | varP y t =>
            simp only [realAdj5] at h₂; simp [triFreeRank, fNext5_ne, h₂] at heq
        · cases v₂ with
          | cl c₂ j₂ =>
            simp only [realAdj5] at h₂; rcases h₂ with ⟨rfl, rfl | rfl⟩
            · simp [triFreeRank, fNext5_ne, fPrev5_ne, (fNext5_ne_fPrev5 j).symm] at heq; omega
            · rfl
          | varA y =>
            simp only [realAdj5] at h₂
            simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm, h₂] at heq; omega
          | varB y t => exact absurd h₂ (portVertex5_ne_varB φ c j y t)
          | varP y t =>
            simp only [realAdj5] at h₂
            simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm, h₂] at heq; omega
      | varA y₁ =>
        simp only [realAdj5] at h₁
        cases v₂ with
        | cl c₂ j₂ =>
          simp only [realAdj5] at h₂; rcases h₂ with ⟨rfl, rfl | rfl⟩
          · simp [triFreeRank, fNext5_ne, h₁] at heq
          · simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm, h₁] at heq; omega
        | varA y₂ =>
          simp only [realAdj5] at h₂; rw [h₁] at h₂; cases h₂; rfl
        | varB y₂ t₂ => exact absurd h₂ (portVertex5_ne_varB φ c j y₂ t₂)
        | varP y₂ t₂ =>
          simp only [realAdj5] at h₂; rw [h₁] at h₂; cases h₂
      | varB y₁ t₁ => exact absurd h₁ (portVertex5_ne_varB φ c j y₁ t₁)
      | varP y₁ t₁ =>
        simp only [realAdj5] at h₁
        cases v₂ with
        | cl c₂ j₂ =>
          simp only [realAdj5] at h₂; rcases h₂ with ⟨rfl, rfl | rfl⟩
          · simp [triFreeRank, fNext5_ne, h₁] at heq
          · simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm, h₁] at heq; omega
        | varA y₂ =>
          simp only [realAdj5] at h₂; rw [h₁] at h₂; cases h₂
        | varB y₂ t₂ => exact absurd h₂ (portVertex5_ne_varB φ c j y₂ t₂)
        | varP y₂ t₂ =>
          simp only [realAdj5] at h₂; rw [h₁] at h₂; cases h₂; rfl
    · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      change realAdj5 φ (.cl c j) v₁ at h₁
      cases v₁ with
      | cl c₁ j₁ =>
        simp only [realAdj5] at h₁; rcases h₁ with ⟨rfl, rfl | rfl⟩
        · simp [triFreeRank, fNext5_ne] at heq; split_ifs at heq <;> omega
        · simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm] at heq
          split_ifs at heq <;> omega
      | varA y =>
        simp only [realAdj5] at h₁
        simp [triFreeRank, h₁] at heq
        split_ifs at heq <;> omega
      | varB y t => exact absurd h₁ (portVertex5_ne_varB φ c j y t)
      | varP y t =>
        simp only [realAdj5] at h₁
        simp [triFreeRank, h₁] at heq
        split_ifs at heq <;> omega
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      change realAdj5 φ (.cl c j) v₂ at h₂
      cases v₂ with
      | cl c₂ j₂ =>
        simp only [realAdj5] at h₂; rcases h₂ with ⟨rfl, rfl | rfl⟩
        · simp [triFreeRank, fNext5_ne] at heq; split_ifs at heq <;> omega
        · simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm] at heq
          split_ifs at heq <;> omega
      | varA y =>
        simp only [realAdj5] at h₂
        simp [triFreeRank, h₂] at heq
        split_ifs at heq <;> omega
      | varB y t => exact absurd h₂ (portVertex5_ne_varB φ c j y t)
      | varP y t =>
        simp only [realAdj5] at h₂
        simp [triFreeRank, h₂] at heq
        split_ifs at heq <;> omega
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      simp only [triFreeRank, ↓reduceIte] at heq
      have hval : i₁ = i₂ := Fin.ext (by split_ifs at heq <;> omega)
      subst hval; rfl
  · -- varA y
    rcases v₁ with v₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with v₂ | ⟨h₂, i₂, u₂⟩
    · change realAdj5 φ (.varA y) v₁ at h₁
      change realAdj5 φ (.varA y) v₂ at h₂
      cases v₁ <;> cases v₂ <;> simp only [realAdj5] at h₁ h₂
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; rfl
      · rcases h₁ with ⟨rfl, rfl⟩; subst h₂
        rename_i t; fin_cases t <;> (simp [triFreeRank] at heq; try omega)
      · subst h₁; rcases h₂ with ⟨rfl, rfl⟩
        rename_i t; fin_cases t <;> (simp [triFreeRank] at heq; try omega)
      · subst h₁; subst h₂
        rename_i t₁ t₂; fin_cases t₁ <;> fin_cases t₂ <;> simp [triFreeRank] at heq ⊢
    · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      change realAdj5 φ (.varA y) v₁ at h₁
      have hi := i₂.isLt; simp only [numPads5] at hi
      cases v₁ <;> simp only [realAdj5] at h₁
      · rcases h₁ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq; omega
      · subst h₁; rename_i t; fin_cases t <;> simp [triFreeRank] at heq
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      change realAdj5 φ (.varA y) v₂ at h₂
      have hi := i₁.isLt; simp only [numPads5] at hi
      cases v₂ <;> simp only [realAdj5] at h₂
      · rcases h₂ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq; omega
      · subst h₂; rename_i t; fin_cases t <;> simp [triFreeRank] at heq
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      simp only [triFreeRank, ↓reduceIte] at heq
      have hval : i₁ = i₂ := Fin.ext (by omega)
      subst hval; rfl
  · -- varB y t
    rcases v₁ with v₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with v₂ | ⟨h₂, i₂, u₂⟩
    · change realAdj5 φ (.varB y t) v₁ at h₁
      change realAdj5 φ (.varB y t) v₂ at h₂
      cases v₁ <;> cases v₂ <;> simp only [realAdj5] at h₁ h₂
      · subst h₁; subst h₂; rfl
      · subst h₁; rcases h₂ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq
      · rcases h₁ with ⟨rfl, rfl⟩; subst h₂; simp [triFreeRank] at heq
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; rfl
    · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      change realAdj5 φ (.varB y t) v₁ at h₁
      cases v₁ <;> simp only [realAdj5] at h₁
      · subst h₁; simp [triFreeRank] at heq
      · rcases h₁ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      change realAdj5 φ (.varB y t) v₂ at h₂
      cases v₂ <;> simp only [realAdj5] at h₂
      · subst h₂; simp [triFreeRank] at heq
      · rcases h₂ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      simp only [triFreeRank, ↓reduceIte] at heq
      have hval : i₁ = i₂ := Fin.ext (by omega)
      subst hval; rfl
  · -- varP y t
    rcases v₁ with v₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with v₂ | ⟨h₂, i₂, u₂⟩
    · change realAdj5 φ (.varP y t) v₁ at h₁
      change realAdj5 φ (.varP y t) v₂ at h₂
      cases v₁ <;> cases v₂ <;> simp only [realAdj5] at h₁ h₂
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; rfl
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; simp [triFreeRank] at heq
      · rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩; rfl
    · cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂; exact Fin.elim0 i₂
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁; exact Fin.elim0 i₁
    · cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁; exact Fin.elim0 i₁
  · -- gadget vertex
    rcases v₁ with v₁ | ⟨h₁, i₁, u₁⟩ <;> rcases v₂ with v₂ | ⟨h₂, i₂, u₂⟩
    · cases u₀ <;> simp only [triFreeGraph, triFreeAdj] at h₁ h₂; subst h₁; subst h₂; rfl
    · cases u₀ <;> simp only [triFreeGraph, triFreeAdj] at h₁; subst h₁
      simp only [triFreeGraph, triFreeAdj] at h₂; rcases h₂ with ⟨rfl, rfl, hgad⟩
      cases u₂ <;> simp only [bipGadgetAdj] at hgad <;> simp [triFreeRank] at heq <;> omega
    · cases u₀ <;> simp only [triFreeGraph, triFreeAdj] at h₂; subst h₂
      simp only [triFreeGraph, triFreeAdj] at h₁; rcases h₁ with ⟨rfl, rfl, hgad⟩
      cases u₁ <;> simp only [bipGadgetAdj] at hgad <;> simp [triFreeRank] at heq <;> omega
    · simp only [triFreeGraph, triFreeAdj] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl, hg1⟩; rcases h₂ with ⟨rfl, rfl, hg2⟩
      cases u₀ <;> cases u₁ <;> cases u₂ <;> simp only [bipGadgetAdj] at hg1 hg2
      all_goals try (subst hg1)
      all_goals try (subst hg2)
      all_goals try rfl
      all_goals simp [triFreeRank] at heq
      all_goals try omega
      all_goals (congr 1; congr 1; congr 1; congr 1; exact Fin.ext (by omega))

private theorem triFreeRank_surj {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u : VTriFree φ k) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < triFreeRank φ k u u) :
    ∃ v : VTriFree φ k, (triFreeGraph φ k).Adj u v ∧ triFreeRank φ k u v = r := by
  rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h₀, i₀, u₀⟩
  · simp only [triFreeRank, ↓reduceIte] at hr2
    by_cases hr_1 : r = 1
    · subst hr_1
      refine ⟨.inl (.cl c (fNext5 j)), ⟨rfl, Or.inl rfl⟩, ?_⟩
      simp [triFreeRank, fNext5_ne]
    · by_cases hr_kp1 : r = k + 1
      · subst hr_kp1
        refine ⟨.inl (.cl c (fPrev5 j)), ⟨rfl, Or.inr rfl⟩, ?_⟩
        simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j).symm]
      · cases hp : portVertex5 φ c j with
        | some pv =>
          by_cases hr_2 : r = 2
          · subst hr_2
            have hp_ne_cl : ∀ c' j', pv ≠ .cl c' j' := fun c' j' heq =>
              portVertex5_ne_cl φ c j c' j' (heq ▸ hp)
            have hadj : (triFreeGraph φ k).Adj (.inl (.cl c j)) (.inl pv) := by
              change realAdj5 φ (.cl c j) pv
              cases pv with
              | cl c' j' => exact absurd rfl (hp_ne_cl c' j')
              | varA _ => exact hp
              | varB _ _ => exact hp
              | varP _ _ => exact hp
            refine ⟨.inl pv, hadj, ?_⟩
            cases pv with
            | cl c' j' => exact absurd rfl (hp_ne_cl c' j')
            | varA _ => simp [triFreeRank, hp]
            | varB _ _ => simp [triFreeRank, hp]
            | varP _ _ => simp [triFreeRank, hp]
          · by_cases hrlt : r < k + 1
            · have hidx : r - 3 < numPads5 k (.cl c j) := by simp [numPads5, hp]; omega
              refine ⟨.inr ⟨.cl c j, ⟨r - 3, hidx⟩, .root⟩, rfl, ?_⟩
              simp only [triFreeRank, hp, Option.isSome_some, ↓reduceIte]
              split_ifs <;> omega
            · have hidx : r - 4 < numPads5 k (.cl c j) := by simp [numPads5, hp]; omega
              refine ⟨.inr ⟨.cl c j, ⟨r - 4, hidx⟩, .root⟩, rfl, ?_⟩
              simp only [triFreeRank, hp, Option.isSome_some, ↓reduceIte]
              split_ifs <;> omega
        | none =>
          by_cases hrlt : r < k + 1
          · have hidx : r - 2 < numPads5 k (.cl c j) := by simp [numPads5, hp]; omega
            refine ⟨.inr ⟨.cl c j, ⟨r - 2, hidx⟩, .root⟩, rfl, ?_⟩
            simp only [triFreeRank, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
          · have hidx : r - 3 < numPads5 k (.cl c j) := by simp [numPads5, hp]; omega
            refine ⟨.inr ⟨.cl c j, ⟨r - 3, hidx⟩, .root⟩, rfl, ?_⟩
            simp only [triFreeRank, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> omega
  · simp only [triFreeRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · subst h1; exact ⟨.inl (.varB y ⟨0, by decide⟩), rfl, by simp [triFreeRank]⟩
    · by_cases h2 : r = 2
      · subst h2; exact ⟨.inl (.varB y ⟨1, by decide⟩), rfl, by simp [triFreeRank]⟩
      · by_cases hlast : r = k + 2
        · subst hlast
          exact ⟨.inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)), ⟨rfl, rfl⟩, by simp [triFreeRank]⟩
        · have hidx : r - 3 < numPads5 k (.varA y) := by simp [numPads5]; omega
          refine ⟨.inr ⟨.varA y, ⟨r - 3, hidx⟩, .root⟩, rfl, ?_⟩
          simp [triFreeRank]; omega
  · simp only [triFreeRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · subst h1; exact ⟨.inl (.varA y), rfl, by simp [triFreeRank]⟩
    · by_cases h2 : r = 2
      · subst h2; exact ⟨.inl (.varP y t), ⟨rfl, rfl⟩, by simp [triFreeRank]⟩
      · have hidx : r - 3 < numPads5 k (.varB y t) := by simp [numPads5]; omega
        refine ⟨.inr ⟨.varB y t, ⟨r - 3, hidx⟩, .root⟩, rfl, ?_⟩
        simp [triFreeRank]; omega
  · simp only [triFreeRank, ↓reduceIte] at hr2
    by_cases h1 : r = 1
    · subst h1; exact ⟨.inl (.varB y t), ⟨rfl, rfl⟩, by simp [triFreeRank]⟩
    · have h2 : r = 2 := by omega
      subst h2
      exact ⟨.inl (.cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2)), ⟨rfl, rfl⟩, by simp [triFreeRank]⟩
  · cases u₀ with
    | root =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r < k
      · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - 1, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp [triFreeRank]; omega
      · by_cases h2 : r = k
        · subst h2; exact ⟨.inr ⟨h₀, i₀, .yLast⟩, ⟨rfl, rfl, trivial⟩, by simp [triFreeRank]⟩
        · by_cases h3 : r = 2 * k - 1
          · subst h3; exact ⟨.inl h₀, rfl, by simp [triFreeRank]⟩
          · refine ⟨.inr ⟨h₀, i₀, .w ⟨r - (k + 1), by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
            simp [triFreeRank]; omega
    | yLast =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r < k
      · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 1, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp [triFreeRank]; omega
      · have hk' : r = k := by omega
        subst hk'; exact ⟨.inr ⟨h₀, i₀, .root⟩, ⟨rfl, rfl, trivial⟩, by simp [triFreeRank]⟩
    | x a =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · subst h1; exact ⟨.inr ⟨h₀, i₀, .root⟩, ⟨rfl, rfl, trivial⟩, by simp [triFreeRank]⟩
      · by_cases h2 : r ≤ k
        · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp [triFreeRank]; omega
        · refine ⟨.inr ⟨h₀, i₀, .z ⟨r - (k + 1), by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp [triFreeRank]; omega
    | y j =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · subst h1; exact ⟨.inr ⟨h₀, i₀, .yLast⟩, ⟨rfl, rfl, trivial⟩, by simp [triFreeRank]⟩
      · by_cases h2 : r ≤ k
        · refine ⟨.inr ⟨h₀, i₀, .wp ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp [triFreeRank]; omega
        · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - (k + 1), by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
          simp [triFreeRank]; omega
    | wp a =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · subst h1; exact ⟨.inr ⟨h₀, i₀, .z a⟩, ⟨rfl, rfl, rfl⟩, by simp [triFreeRank]⟩
      · refine ⟨.inr ⟨h₀, i₀, .y ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp [triFreeRank]; omega
    | z a =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · subst h1; exact ⟨.inr ⟨h₀, i₀, .wp a⟩, ⟨rfl, rfl, rfl⟩, by simp [triFreeRank]⟩
      · refine ⟨.inr ⟨h₀, i₀, .x ⟨r - 2, by omega⟩⟩, ⟨rfl, rfl, trivial⟩, ?_⟩
        simp [triFreeRank]; omega
    | w r' =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      by_cases h1 : r = 1
      · subst h1; exact ⟨.inr ⟨h₀, i₀, .zp r'⟩, ⟨rfl, rfl, rfl⟩, by simp [triFreeRank]⟩
      · have h2 : r = 2 := by omega
        subst h2; exact ⟨.inr ⟨h₀, i₀, .root⟩, ⟨rfl, rfl, trivial⟩, by simp [triFreeRank]⟩
    | zp r' =>
      simp only [triFreeRank, ↓reduceDIte, ↓reduceIte] at hr2
      have h1 : r = 1 := by omega
      subst h1; exact ⟨.inr ⟨h₀, i₀, .w r'⟩, ⟨rfl, rfl, rfl⟩, by simp [triFreeRank]⟩

private theorem triFreeRank_self_eq_deg_add_one {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    (u : VTriFree φ k) :
    triFreeRank φ k u u = (triFreeGraph φ k).degree u + 1 := by
  have hcard : ((triFreeGraph φ k).neighborFinset u).card = triFreeRank φ k u u - 1 := by
    have himg : ((triFreeGraph φ k).neighborFinset u).image (triFreeRank φ k u) =
        Finset.Ico 1 (triFreeRank φ k u u) := by
      ext r
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_Ico]
      constructor
      · rintro ⟨v, hadj, rfl⟩; exact triFreeRank_bounds_of_adj hk hadj
      · rintro ⟨hr1, hr2⟩; exact triFreeRank_surj hk u r hr1 hr2
    have hinj : Set.InjOn (triFreeRank φ k u) ((triFreeGraph φ k).neighborFinset u : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      exact triFreeRank_inj hk u v₁ v₂
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂) heq
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard]
  have hpos : 1 ≤ triFreeRank φ k u u := by
    rcases u with (⟨c, j⟩ | y | ⟨y, t⟩ | ⟨y, t⟩) | ⟨h, idx, u⟩
    · simp [triFreeRank]
    · simp [triFreeRank]
    · simp [triFreeRank]
    · simp [triFreeRank]
    · cases u <;> simp [triFreeRank] <;> omega
  omega

/-- Every vertex of `triFreeGraph φ k` has degree at most `2k`. -/
theorem triFreeGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : VTriFree φ k) :
    (triFreeGraph φ k).degree v ≤ 2 * k := by
  have h1 := triFreeRank_self_eq_deg_add_one hk v
  have h2 := triFreeRank_self_le hk v
  omega

/-- Strict preference profile on `triFreeGraph φ k` (`k ≥ 2`). -/
def triFreeProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (triFreeGraph φ k) where
  rank := triFreeRank φ k
  rank_pos u v hadj := (triFreeRank_bounds_of_adj hk hadj).1
  rank_le u v hadj := by
    have h1 := (triFreeRank_bounds_of_adj hk hadj).2
    have h2 := triFreeRank_self_eq_deg_add_one hk u
    omega
  rank_inj u v₁ v₂ h₁ h₂ heq := triFreeRank_inj hk u v₁ v₂ h₁ h₂ heq
  rank_self u := triFreeRank_self_eq_deg_add_one hk u

/-! ## Section 4: Soundness (`k`-Stable Matching ⇒ 3-SAT Satisfiable) -/

/-- No `B_k` blocker gadget root can match to its host in any `k`-stable matching. -/
private theorem bipGadget_no_host_match {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VTriFree φ k)}
    (hstab : IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ)
    (h : RealV5 φ) (idx : Fin (numPads5 k h)) :
    μ.val (.inr ⟨h, idx, .root⟩) ≠ .inl h := by
  intro hmatch
  have hadj_v := hstab.1
  have hblk := hstab.2
  -- Every `x a` must match to some `y j`, otherwise `{root, x a}` `k`-blocks.
  have hx_to_y : ∀ a : Fin (k - 1), ∃ j : Fin (k - 1),
      μ.val (.inr ⟨h, idx, .x a⟩) = .inr ⟨h, idx, .y j⟩ := by
    intro a
    have hadj_rx : (triFreeGraph φ k).Adj (.inr ⟨h, idx, .root⟩) (.inr ⟨h, idx, .x a⟩) :=
      ⟨rfl, rfl, trivial⟩
    have hroot_imp : triFreeRank φ k (.inr ⟨h, idx, .root⟩) (.inr ⟨h, idx, .x a⟩) + k ≤
        triFreeRank φ k (.inr ⟨h, idx, .root⟩) (μ.val (.inr ⟨h, idx, .root⟩)) := by
      rw [hmatch]; simp [triFreeRank]; omega
    have hne_root : μ.val (.inr ⟨h, idx, .x a⟩) ≠ .inr ⟨h, idx, .root⟩ := by
      intro heq
      have h1 := congrArg μ.val heq
      rw [μ.2, hmatch] at h1
      cases h1
    have hroot_ne_x : μ.val (.inr ⟨h, idx, .root⟩) ≠ .inr ⟨h, idx, .x a⟩ := by
      rw [hmatch]; intro hcontra; cases hcontra
    rcases hadj_v (.inr ⟨h, idx, .x a⟩) with hfix | hxm
    · exfalso
      apply hblk (.inr ⟨h, idx, .root⟩) (.inr ⟨h, idx, .x a⟩)
      refine ⟨hadj_rx, hroot_ne_x, hroot_imp, ?_⟩
      change triFreeRank φ k (.inr ⟨h, idx, .x a⟩) (.inr ⟨h, idx, .root⟩) + k ≤
        triFreeRank φ k (.inr ⟨h, idx, .x a⟩) (μ.val (.inr ⟨h, idx, .x a⟩))
      rw [hfix]; simp [triFreeRank]; omega
    · cases hm : μ.val (.inr ⟨h, idx, .x a⟩) with
      | inl w => rw [hm] at hxm; simp [triFreeGraph, triFreeAdj] at hxm
      | inr p =>
        rcases p with ⟨h', i', u'⟩
        rw [hm] at hxm
        simp only [triFreeGraph, triFreeAdj] at hxm
        rcases hxm with ⟨rfl, rfl, hgad⟩
        cases u' with
        | y j => exact ⟨j, rfl⟩
        | root => exact absurd hm hne_root
        | z b =>
          exfalso
          apply hblk (.inr ⟨h, idx, .root⟩) (.inr ⟨h, idx, .x a⟩)
          refine ⟨hadj_rx, hroot_ne_x, hroot_imp, ?_⟩
          change triFreeRank φ k (.inr ⟨h, idx, .x a⟩) (.inr ⟨h, idx, .root⟩) + k ≤
            triFreeRank φ k (.inr ⟨h, idx, .x a⟩) (μ.val (.inr ⟨h, idx, .x a⟩))
          rw [hm]; simp [triFreeRank]; omega
        | _ => simp [bipGadgetAdj] at hgad
  -- Build an injection `Fin (k - 1) → Fin (k - 1)` from `x a ↦ y j`, hence a surjection.
  let f : Fin (k - 1) → Fin (k - 1) := fun a => Classical.choose (hx_to_y a)
  have hf_spec : ∀ a, μ.val (.inr ⟨h, idx, .x a⟩) = .inr ⟨h, idx, .y (f a)⟩ :=
    fun a => Classical.choose_spec (hx_to_y a)
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    have h1 : μ.val (.inr ⟨h, idx, .x a₁⟩) = μ.val (.inr ⟨h, idx, .x a₂⟩) := by
      rw [hf_spec a₁, hf_spec a₂, heq]
    have h2 := congrArg μ.val h1
    rw [μ.2, μ.2] at h2
    have h3 : (⟨h, idx, .x a₁⟩ : Σ h' : RealV5 φ, Fin (numPads5 k h') × BipGadgetV k) =
        ⟨h, idx, .x a₂⟩ := Sum.inr.inj h2
    have h4 : (BipGadgetV.x a₁ : BipGadgetV k) = .x a₂ := by
      simpa using congrArg (fun q => q.2.2) h3
    exact BipGadgetV.x.inj h4
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  -- Therefore every `y j` is matched to some `x a`.
  have hy_to_x : ∀ j : Fin (k - 1), ∃ a : Fin (k - 1),
      μ.val (.inr ⟨h, idx, .y j⟩) = .inr ⟨h, idx, .x a⟩ := by
    intro j
    rcases hf_surj j with ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [← hf_spec a, μ.2]
  -- Consequently `yLast` must be unmatched (fixed by `μ`), since `root` and all `y j` are taken.
  have hyLast_fix : μ.val (.inr ⟨h, idx, .yLast⟩) = .inr ⟨h, idx, .yLast⟩ := by
    rcases hadj_v (.inr ⟨h, idx, .yLast⟩) with hfix | hyl
    · exact hfix
    · exfalso
      cases hm : μ.val (.inr ⟨h, idx, .yLast⟩) with
      | inl w => rw [hm] at hyl; simp [triFreeGraph, triFreeAdj] at hyl
      | inr p =>
        rcases p with ⟨h', i', u'⟩
        rw [hm] at hyl
        simp only [triFreeGraph, triFreeAdj] at hyl
        rcases hyl with ⟨rfl, rfl, hgad⟩
        cases u' with
        | root =>
          have h1 := congrArg μ.val hm
          rw [μ.2, hmatch] at h1; cases h1
        | y j =>
          rcases hy_to_x j with ⟨a, hya⟩
          have h1 := congrArg μ.val hm
          rw [μ.2, hya] at h1
          have h2 : (⟨h, idx, .yLast⟩ : Σ h' : RealV5 φ, Fin (numPads5 k h') × BipGadgetV k) =
              ⟨h, idx, .x a⟩ := Sum.inr.inj h1
          have h3 : (BipGadgetV.yLast : BipGadgetV k) = .x a := by
            simpa using congrArg (fun q => q.2.2) h2
          cases h3
        | _ => simp [bipGadgetAdj] at hgad
  -- Now `{y 0, yLast}` `k`-blocks.
  let j0 : Fin (k - 1) := ⟨0, by omega⟩
  rcases hy_to_x j0 with ⟨a0, hya0⟩
  have hne_y0_yl : μ.val (.inr ⟨h, idx, .y j0⟩) ≠ .inr ⟨h, idx, .yLast⟩ := by
    rw [hya0]; intro hcontra
    have h2 : (⟨h, idx, .x a0⟩ : Σ h' : RealV5 φ, Fin (numPads5 k h') × BipGadgetV k) =
        ⟨h, idx, .yLast⟩ := Sum.inr.inj hcontra
    have h3 : (BipGadgetV.x a0 : BipGadgetV k) = .yLast := by simpa using congrArg (fun q => q.2.2) h2
    cases h3
  apply hblk (.inr ⟨h, idx, .y j0⟩) (.inr ⟨h, idx, .yLast⟩)
  refine ⟨⟨rfl, rfl, trivial⟩, hne_y0_yl, ?_, ?_⟩
  · change triFreeRank φ k (.inr ⟨h, idx, .y j0⟩) (.inr ⟨h, idx, .yLast⟩) + k ≤
      triFreeRank φ k (.inr ⟨h, idx, .y j0⟩) (μ.val (.inr ⟨h, idx, .y j0⟩))
    rw [hya0]; simp [triFreeRank]; omega
  · change triFreeRank φ k (.inr ⟨h, idx, .yLast⟩) (.inr ⟨h, idx, .y j0⟩) + k ≤
      triFreeRank φ k (.inr ⟨h, idx, .yLast⟩) (μ.val (.inr ⟨h, idx, .yLast⟩))
    rw [hyLast_fix]; simp [triFreeRank, j0]; omega

/-- Every involution on `Fin 5` has a fixed point. -/
theorem fin5_invol_fixed (f : Fin 5 → Fin 5) (hf : Function.Involutive f) :
    ∃ j : Fin 5, f j = j := by
  by_contra h
  push_neg at h
  let S := Finset.univ.filter (fun j : Fin 5 => j < f j)
  let T := Finset.univ.filter (fun j : Fin 5 => f j < j)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [S, T, Finset.mem_filter] at hx hy
    exact lt_asymm hx.2 hy.2
  have hunion : S ∪ T = Finset.univ := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_or_gt_of_ne (h x).symm with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have hcard_eq : S.card = T.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hf x]; exact hx
    · intro x₁ _ x₂ _ heq
      have := congrArg f heq; rwa [hf, hf] at this
    · intro y hy
      refine ⟨f y, ?_, hf y⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hf y]; exact hy
  have hsum : S.card + T.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega
/-- Every real vertex only matches to itself or another real vertex in a `k`-stable matching. -/
private theorem real_matches_real {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VTriFree φ k)}
    (hstab : IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ)
    (a : RealV5 φ) : ∃ b : RealV5 φ, μ.val (.inl a) = .inl b := by
  cases hm : μ.val (.inl a) with
  | inl b => exact ⟨b, rfl⟩
  | inr p =>
    exfalso
    rcases p with ⟨h, idx, u⟩
    rcases hstab.1 (.inl a) with hfix | hadj
    · rw [hm] at hfix; cases hfix
    · rw [hm] at hadj
      cases u <;> simp only [triFreeGraph, triFreeAdj] at hadj
      subst hadj
      have hback := congrArg μ.val hm
      rw [μ.2] at hback
      exact bipGadget_no_host_match hk hstab a idx hback.symm

/-- Every clause `C_5` must have at least one slot matched to its external variable port. -/
private theorem clause5_has_port_match {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (VTriFree φ k)}
    (hstab : IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ)
    (c : ClauseId φ) :
    ∃ (j : Fin 5) (p : RealV5 φ), portVertex5 φ c j = some p ∧ μ.val (.inl (.cl c j)) = .inl p := by
  by_contra hno
  push_neg at hno
  -- Every `.cl c j` matches inside `C_5` (either to itself, `fNext5 j`, or `fPrev5 j`).
  have hin : ∀ j : Fin 5, ∃ j' : Fin 5, μ.val (.inl (.cl c j)) = .inl (.cl c j') := by
    intro j
    rcases real_matches_real hk hstab (.cl c j) with ⟨b, hb⟩
    rcases hstab.1 (.inl (.cl c j)) with hfix | hadj
    · exact ⟨j, hfix⟩
    · rw [hb] at hadj
      change realAdj5 φ (.cl c j) b at hadj
      cases b with
      | cl c' j' =>
        simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, _⟩; exact ⟨j', hb⟩
      | varA y =>
        simp only [realAdj5] at hadj; exact absurd hb (hno j (.varA y) hadj)
      | varB y t =>
        simp only [realAdj5] at hadj; exact absurd hadj (portVertex5_ne_varB φ c j y t)
      | varP y t =>
        simp only [realAdj5] at hadj; exact absurd hb (hno j (.varP y t) hadj)
  let f : Fin 5 → Fin 5 := fun j => Classical.choose (hin j)
  have hf_spec : ∀ j, μ.val (.inl (.cl c j)) = .inl (.cl c (f j)) :=
    fun j => Classical.choose_spec (hin j)
  have hf_invol : Function.Involutive f := by
    intro j
    have h1 := congrArg μ.val (hf_spec j)
    rw [μ.2, hf_spec (f j)] at h1
    exact (RealV5.cl.inj (Sum.inl.inj h1)).2.symm
  rcases fin5_invol_fixed f hf_invol with ⟨j0, hj0⟩
  have hfix0 : μ.val (.inl (.cl c j0)) = .inl (.cl c j0) := by rw [hf_spec j0, hj0]
  let j1 := fPrev5 j0
  have hadj10 : (triFreeGraph φ k).Adj (.inl (.cl c j1)) (.inl (.cl c j0)) :=
    ⟨rfl, Or.inl (fNext5_fPrev5 j0).symm⟩
  -- `j1` cannot match to `j0` (since `j0` is fixed), so `j1` is fixed or matched to `fPrev5 j1`.
  have hrank1 : k + 1 ≤ triFreeRank φ k (.inl (.cl c j1)) (μ.val (.inl (.cl c j1))) := by
    rw [hf_spec j1]
    rcases hstab.1 (.inl (.cl c j1)) with hfix1 | hadj1
    · rw [hf_spec j1] at hfix1
      have hfj : f j1 = j1 := (RealV5.cl.inj (Sum.inl.inj hfix1)).2
      rw [hfj]; simp [triFreeRank]; omega
    · rw [hf_spec j1] at hadj1
      change realAdj5 φ (.cl c j1) (.cl c (f j1)) at hadj1
      simp only [realAdj5] at hadj1
      rcases hadj1.2 with hnext | hprev
      · exfalso
        have hf1 : f j1 = j0 := by rw [hnext]; exact fNext5_fPrev5 j0
        have h1 := congrArg μ.val (hf_spec j1)
        rw [μ.2, hf1, hfix0] at h1
        have heq : j1 = j0 := (RealV5.cl.inj (Sum.inl.inj h1)).2
        exact fPrev5_ne j0 heq
      · rw [hprev]; simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 j1).symm]
  have hne10 : μ.val (.inl (.cl c j1)) ≠ .inl (.cl c j0) := by
    intro heq
    have h1 := congrArg μ.val heq
    rw [μ.2, hfix0] at h1
    exact fPrev5_ne j0 (RealV5.cl.inj (Sum.inl.inj h1)).2
  apply hstab.2 (.inl (.cl c j1)) (.inl (.cl c j0))
  refine ⟨hadj10, hne10, ?_, ?_⟩
  · change triFreeRank φ k (.inl (.cl c j1)) (.inl (.cl c j0)) + k ≤
      triFreeRank φ k (.inl (.cl c j1)) (μ.val (.inl (.cl c j1)))
    have h10 : triFreeRank φ k (.inl (.cl c j1)) (.inl (.cl c j0)) = 1 := by
      have hnx : j0 = fNext5 j1 := (fNext5_fPrev5 j0).symm
      rw [hnx]; simp [triFreeRank, fNext5_ne]
    omega
  · change triFreeRank φ k (.inl (.cl c j0)) (.inl (.cl c j1)) + k ≤
      triFreeRank φ k (.inl (.cl c j0)) (μ.val (.inl (.cl c j0)))
    rw [hfix0]
    simp [triFreeRank, j1, fPrev5_ne, (fNext5_ne_fPrev5 j0).symm]; omega

/-- Soundness: any `k`-stable matching of `triFreeProfile φ hk` yields a satisfying assignment of `φ`. -/
theorem isKStable_triFree_imp_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) :
    φ.Satisfiable := by
  rcases h with ⟨μ, hstab⟩
  rw [← exact21Satisfiable_iff]
  let β : Occ φ → Bool := fun y =>
    decide (∃ t : Fin 2, μ.val (.inl (.varP y t)) =
      .inl (.cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2)))
  -- If `varA y` matches its `negSlot` clause vertex, then `β y = false`.
  have hvarA_imp_false : ∀ y : Occ φ,
      μ.val (.inl (.varA y)) = .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) →
      β y = false := by
    intro y hA
    have hB_to_P : ∀ t : Fin 2, μ.val (.inl (.varB y t)) = .inl (.varP y t) := by
      intro t
      rcases real_matches_real hk hstab (.varB y t) with ⟨b, hb⟩
      have hneA : b ≠ .varA y := by
        intro heq; subst heq
        have h1 := congrArg μ.val hb
        rw [μ.2, hA] at h1; cases h1
      have hAB_adj : (triFreeGraph φ k).Adj (.inl (.varA y)) (.inl (.varB y t)) := rfl
      have hA_imp : triFreeRank φ k (.inl (.varA y)) (.inl (.varB y t)) + k ≤
          triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) := by
        rw [hA]; fin_cases t <;> simp [triFreeRank] <;> omega
      have hAneB : μ.val (.inl (.varA y)) ≠ .inl (.varB y t) := by
        rw [hA]; intro hcontra; cases hcontra
      rcases hstab.1 (.inl (.varB y t)) with hfix | hadj
      · exfalso
        apply hstab.2 (.inl (.varA y)) (.inl (.varB y t))
        refine ⟨hAB_adj, hAneB, hA_imp, ?_⟩
        change triFreeRank φ k (.inl (.varB y t)) (.inl (.varA y)) + k ≤
          triFreeRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t)))
        rw [hfix]; simp [triFreeRank]; omega
      · rw [hb] at hadj
        change realAdj5 φ (.varB y t) b at hadj
        cases b with
        | varA y' =>
          simp only [realAdj5] at hadj; subst hadj; exact absurd rfl hneA
        | varP y' t' =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩; exact hb
        | _ => simp only [realAdj5] at hadj
    -- Thus for both `t : Fin 2`, `varP y t` matches `varB y t`, not its `posSlot`.
    dsimp only [β]
    rw [decide_eq_false_iff_not]
    rintro ⟨t, ht⟩
    have h1 := congrArg μ.val (hB_to_P t)
    rw [μ.2, ht] at h1
    cases h1
  refine ⟨β, fun c => ?_⟩
  rcases clause5_has_port_match hk hstab c with ⟨j, p, hp, hmp⟩
  have hj3 : j.val < 3 := by
    by_contra hge
    simp [portVertex5, hge] at hp
  obtain ⟨j3, hj_eq⟩ : ∃ j3 : Fin 3, j = fin3To5 j3 := ⟨⟨j.val, hj3⟩, Fin.ext rfl⟩
  subst hj_eq
  have hj3' : (fin3To5 j3).val < 3 := j3.isLt
  simp only [portVertex5, hj3', ↓reduceDIte] at hp
  have hj_fin : (⟨(fin3To5 j3).val, hj3'⟩ : Fin 3) = j3 := Fin.ext rfl
  rw [hj_fin] at hp
  cases hq : portOfSlot φ c j3 with
  | none => rw [hq] at hp; cases hp
  | some pr =>
    rcases pr with ⟨y, r⟩
    rw [hq] at hp
    fin_cases r
    · -- negative port: `p = varA y`, `(c, j3) = negSlot φ y`
      simp only [Option.some.injEq] at hp
      subst hp
      have hslot : (c, j3) = negSlot φ y := (portOfSlot_eq_some_zero_iff φ c j3 y).mp hq
      have hlit : clauseLit φ c j3 = some (y, false) := by
        rcases c with c' | z <;> fin_cases j3 <;> simp only [portOfSlot] at hq
        · cases hq
        · cases hq
        · cases hq
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, hr⟩
          cases hs : signOf φ z <;> simp [hs] at hr
          simp [clauseLit, hs]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, hr⟩
          cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
          simp [clauseLit, hs]
        · cases hq
      have hA : μ.val (.inl (.varA y)) = .inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)) := by
        have h1 := congrArg μ.val hmp
        rw [μ.2] at h1
        have hc : c = (negSlot φ y).1 := congrArg Prod.fst hslot
        have hj' : j3 = (negSlot φ y).2 := congrArg Prod.snd hslot
        rw [← h1, hc, hj']
      exact ⟨j3, y, false, hlit, hvarA_imp_false y hA⟩
    · -- positive port `t = 0`: `p = varP y 0`, `(c, j3) = posSlot φ y 0`
      simp only [Option.some.injEq] at hp
      subst hp
      have hslot : (c, j3) = posSlot φ y ⟨0, by decide⟩ :=
        (portOfSlot_eq_some_one_iff φ c j3 y).mp hq
      have hlit : clauseLit φ c j3 = some (y, true) := by
        rcases c with c' | z <;> fin_cases j3 <;> simp only [portOfSlot] at hq
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, _⟩; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, _⟩; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, _⟩; rfl
        · cases hs : signOf φ z <;> simp [hs] at hq
        · cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hq
        · cases hq
      have hP : μ.val (.inl (.varP y ⟨0, by decide⟩)) =
          .inl (.cl (posSlot φ y ⟨0, by decide⟩).1 (fin3To5 (posSlot φ y ⟨0, by decide⟩).2)) := by
        have h1 := congrArg μ.val hmp
        rw [μ.2] at h1
        have hc : c = (posSlot φ y ⟨0, by decide⟩).1 := congrArg Prod.fst hslot
        have hj' : j3 = (posSlot φ y ⟨0, by decide⟩).2 := congrArg Prod.snd hslot
        rw [← h1, hc, hj']
      exact ⟨j3, y, true, hlit, by dsimp only [β]; rw [decide_eq_true_iff]; exact ⟨⟨0, by decide⟩, hP⟩⟩
    · -- positive port `t = 1`: `p = varP y 1`, `(c, j3) = posSlot φ y 1`
      simp only [Option.some.injEq] at hp
      subst hp
      have hslot : (c, j3) = posSlot φ y ⟨1, by decide⟩ :=
        (portOfSlot_eq_some_two_iff φ c j3 y).mp hq
      have hlit : clauseLit φ c j3 = some (y, true) := by
        rcases c with c' | z <;> fin_cases j3 <;> simp only [portOfSlot] at hq
        · cases hq
        · cases hq
        · cases hq
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, hr⟩
          cases hs : signOf φ z <;> simp [hs] at hr
          simp [clauseLit, hs]
        · simp only [Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, hr⟩
          cases hs : signOf φ (nextOcc φ z) <;> simp [hs] at hr
          simp [clauseLit, hs]
        · cases hq
      have hP : μ.val (.inl (.varP y ⟨1, by decide⟩)) =
          .inl (.cl (posSlot φ y ⟨1, by decide⟩).1 (fin3To5 (posSlot φ y ⟨1, by decide⟩).2)) := by
        have h1 := congrArg μ.val hmp
        rw [μ.2] at h1
        have hc : c = (posSlot φ y ⟨1, by decide⟩).1 := congrArg Prod.fst hslot
        have hj' : j3 = (posSlot φ y ⟨1, by decide⟩).2 := congrArg Prod.snd hslot
        rw [← h1, hc, hj']
      exact ⟨j3, y, true, hlit, by dsimp only [β]; rw [decide_eq_true_iff]; exact ⟨⟨1, by decide⟩, hP⟩⟩

/-! ## Section 5: Completeness (`3-SAT Satisfiable ⇒ k`-Stable Matching) and Main Dichotomies -/

/-- Internal witness involution on the bipartite blocker gadget `B_k`. -/
private def bipPartner {k : ℕ} : BipGadgetV k → BipGadgetV k
  | .root => .yLast
  | .yLast => .root
  | .x i => .y i
  | .y i => .x i
  | .wp i => .z i
  | .z i => .wp i
  | .w r => .zp r
  | .zp r => .w r

private theorem bipPartner_invol {k : ℕ} : Function.Involutive (@bipPartner k) := by
  intro u; cases u <;> rfl

private theorem bipPartner_adj {k : ℕ} (u : BipGadgetV k) : bipGadgetAdj u (bipPartner u) := by
  cases u <;> simp [bipPartner, bipGadgetAdj]

/-- Witness involution on `RealV5 φ` from a satisfying `(2, 1)`-CNF assignment `β` and witness slot `jStar`. -/
def realPartner5 {φ : Formula} (β : Occ φ → Bool) (jStar : ClauseId φ → Fin 3) :
    RealV5 φ → RealV5 φ
  | .cl c j =>
      let js := fin3To5 (jStar c)
      if j = js then
        match portVertex5 φ c js with
        | some p => p
        | none => .cl c j
      else if j = fNext5 js then .cl c (fNext5 (fNext5 js))
      else if j = fNext5 (fNext5 js) then .cl c (fNext5 js)
      else if j = fPrev5 js then .cl c (fPrev5 (fPrev5 js))
      else .cl c (fPrev5 js)
  | .varA y =>
      if β y then .varB y ⟨0, by decide⟩
      else if jStar (negSlot φ y).1 = (negSlot φ y).2 then
        .cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2)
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
        .cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2)
      else if t.val = 1 then .varB y t
      else .varP y t

theorem portVertex5_of_clauseLit {φ : Formula} {c : ClauseId φ} {j : Fin 3}
    {y : Occ φ} {pol : Bool} (hlit : clauseLit φ c j = some (y, pol)) :
    (pol = false ∧ portVertex5 φ c (fin3To5 j) = some (.varA y) ∧ (c, j) = negSlot φ y) ∨
    (pol = true ∧ ∃ t : Fin 2, portVertex5 φ c (fin3To5 j) = some (.varP y t) ∧
      (c, j) = posSlot φ y t) := by
  have hj3 : (fin3To5 j).val < 3 := j.isLt
  have hfin : (⟨(fin3To5 j).val, hj3⟩ : Fin 3) = j := Fin.ext rfl
  rcases c with c | z <;> fin_cases j <;> simp only [clauseLit, Option.some.injEq, Prod.mk.injEq] at hlit
  · rcases hlit with ⟨rfl, rfl⟩
    right; refine ⟨rfl, ⟨0, by decide⟩, ?_, rfl⟩
    simp [portVertex5, fin3To5, portOfSlot]
  · rcases hlit with ⟨rfl, rfl⟩
    right; refine ⟨rfl, ⟨0, by decide⟩, ?_, rfl⟩
    simp [portVertex5, fin3To5, portOfSlot]
  · rcases hlit with ⟨rfl, rfl⟩
    right; refine ⟨rfl, ⟨0, by decide⟩, ?_, rfl⟩
    simp [portVertex5, fin3To5, portOfSlot]
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ z
    · right; refine ⟨by simp, ⟨1, by decide⟩, ?_, by simp [posSlot, hs]⟩
      simp [portVertex5, fin3To5, portOfSlot, hs]
    · left; refine ⟨by simp, ?_, by simp [negSlot, hs]⟩
      simp [portVertex5, fin3To5, portOfSlot, hs]
  · rcases hlit with ⟨rfl, rfl⟩
    cases hs : signOf φ (nextOcc φ z)
    · left; refine ⟨rfl, ?_, by simp [negSlot, hs, prevOcc_nextOcc]⟩
      simp [portVertex5, fin3To5, portOfSlot, hs]
    · right; refine ⟨rfl, ⟨1, by decide⟩, ?_, by simp [posSlot, hs, prevOcc_nextOcc]⟩
      simp [portVertex5, fin3To5, portOfSlot, hs]
  · cases hlit

theorem fin5_partition (js j : Fin 5) :
    j = js ∨ j = fNext5 js ∨ j = fNext5 (fNext5 js) ∨ j = fPrev5 js ∨ j = fPrev5 (fPrev5 js) := by
  fin_cases js <;> fin_cases j <;> decide

theorem fin5_c5_distinct (js : Fin 5) :
    fNext5 (fNext5 js) ≠ js ∧ fNext5 (fNext5 js) ≠ fNext5 js ∧
    fPrev5 (fPrev5 js) ≠ js ∧ fPrev5 (fPrev5 js) ≠ fNext5 js ∧
    fPrev5 (fPrev5 js) ≠ fNext5 (fNext5 js) ∧ fPrev5 (fPrev5 js) ≠ fPrev5 js ∧
    fPrev5 js ≠ fNext5 (fNext5 js) ∧ fNext5 (fNext5 (fNext5 js)) = fPrev5 (fPrev5 js) := by
  fin_cases js <;> decide

theorem realPartner5_invol {φ : Formula} {β : Occ φ → Bool} {jStar : ClauseId φ → Fin 3}
    (hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol) :
    Function.Involutive (realPartner5 β jStar) := by
  intro v
  cases v with
  | cl c j =>
    dsimp only [realPartner5]
    set js := fin3To5 (jStar c) with hjs_def
    have hdist := fin5_c5_distinct js
    by_cases h1 : j = js
    · subst h1
      rw [if_pos rfl]
      rcases hJ c with ⟨y, pol, hlit, hβy⟩
      rcases portVertex5_of_clauseLit hlit with ⟨rfl, hp, hslot⟩ | ⟨rfl, t, hp, hslot⟩
      · rw [← hjs_def] at hp
        rw [hp]
        have hc : c = (negSlot φ y).1 := congrArg Prod.fst hslot
        have hj : jStar c = (negSlot φ y).2 := congrArg Prod.snd hslot
        dsimp only [realPartner5]
        simp only [hβy, Bool.false_eq_true, ↓reduceIte]
        have hcond : jStar (negSlot φ y).1 = (negSlot φ y).2 := by rw [← hc, hj]
        rw [if_pos hcond, ← hc, ← hj, ← hjs_def]
      · rw [← hjs_def] at hp
        rw [hp]
        have hc : c = (posSlot φ y t).1 := congrArg Prod.fst hslot
        have hj : jStar c = (posSlot φ y t).2 := congrArg Prod.snd hslot
        dsimp only [realPartner5]
        simp only [hβy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcond : jStar (posSlot φ y t).1 = (posSlot φ y t).2 := by rw [← hc, hj]
        rw [if_pos hcond, ← hc, ← hj, ← hjs_def]
    · rw [if_neg h1]
      by_cases h2 : j = fNext5 js
      · subst h2
        rw [if_pos rfl]
        simp only [← hjs_def, hdist.1, hdist.2.1, ↓reduceIte]
      · rw [if_neg h2]
        by_cases h3 : j = fNext5 (fNext5 js)
        · subst h3
          rw [if_pos rfl]
          simp only [← hjs_def, fNext5_ne js, ↓reduceIte]
        · rw [if_neg h3]
          by_cases h4 : j = fPrev5 js
          · subst h4
            rw [if_pos rfl]
            simp only [← hjs_def, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, ↓reduceIte]
          · have h5 : j = fPrev5 (fPrev5 js) := by
              rcases fin5_partition js j with h | h | h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact absurd h h3
              · exact absurd h h4
              · exact h
            subst h5
            rw [if_neg h4]
            simp only [← hjs_def, fPrev5_ne js, (fNext5_ne_fPrev5 js).symm, hdist.2.2.2.2.2.2.1, ↓reduceIte]
  | varA y =>
    dsimp only [realPartner5]
    cases hβy : β y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (negSlot φ y).1 = (negSlot φ y).2
      · simp only [hj, ↓reduceIte]
        have hpeq : portVertex5 φ (negSlot φ y).1 (fin3To5 (negSlot φ y).2) = some (.varA y) :=
          (portVertex5_eq_varA_iff φ _ _ y).mpr ⟨rfl, rfl⟩
        simp only [hpeq]
      · simp only [hj, ↓reduceIte, hβy, Bool.false_eq_true]
    · simp only [↓reduceIte, hβy, Bool.not_true, Bool.false_eq_true]
  | varB y t =>
    dsimp only [realPartner5]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      fin_cases t
      · simp [hβy]
      · simp only [one_ne_zero, ↓reduceIte]
        by_cases hj : jStar (posSlot φ y 1).1 = (posSlot φ y 1).2
        · change realPartner5 β jStar (if jStar (posSlot φ y 1).1 = (posSlot φ y 1).2 then RealV5.varB y 1 else RealV5.varP y 1) = RealV5.varB y 1
          rw [if_pos hj]
          simp [realPartner5, hβy, hj]
        · change realPartner5 β jStar (if jStar (posSlot φ y 1).1 = (posSlot φ y 1).2 then RealV5.varB y 1 else RealV5.varP y 1) = RealV5.varB y 1
          rw [if_neg hj]
          simp [realPartner5, hβy, hj]
  | varP y t =>
    dsimp only [realPartner5]
    cases hβy : β y
    · simp [hβy]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : jStar (posSlot φ y t).1 = (posSlot φ y t).2
      · rw [if_pos hj]
        have hpeq : portVertex5 φ (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2) = some (.varP y t) :=
          (portVertex5_eq_varP_iff φ _ _ y t).mpr ⟨rfl, rfl⟩
        simp only [hj, hpeq, ↓reduceIte]
      · rw [if_neg hj]
        fin_cases t
        · have hj0 : ¬ jStar (posSlot φ y 0).1 = (posSlot φ y 0).2 := hj
          simp [hβy, hj0]
        · have hj1 : ¬ jStar (posSlot φ y 1).1 = (posSlot φ y 1).2 := hj
          simp [hβy, hj1]

theorem realPartner5_adj_or_eq {φ : Formula} {β : Occ φ → Bool} {jStar : ClauseId φ → Fin 3}
    (hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol)
    (v : RealV5 φ) : realPartner5 β jStar v = v ∨ realAdj5 φ v (realPartner5 β jStar v) := by
  cases v with
  | cl c j =>
    dsimp only [realPartner5]
    set js := fin3To5 (jStar c) with hjs_def
    by_cases h1 : j = js
    · subst h1
      rw [if_pos rfl]
      rcases hJ c with ⟨y, pol, hlit, _⟩
      rcases portVertex5_of_clauseLit hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩
      · rw [← hjs_def] at hp; rw [hp]; exact Or.inr hp
      · rw [← hjs_def] at hp; rw [hp]; exact Or.inr hp
    · rw [if_neg h1]
      by_cases h2 : j = fNext5 js
      · subst h2; rw [if_pos rfl]; exact Or.inr ⟨rfl, Or.inl rfl⟩
      · rw [if_neg h2]
        by_cases h3 : j = fNext5 (fNext5 js)
        · subst h3; rw [if_pos rfl]; exact Or.inr ⟨rfl, Or.inr (fPrev5_fNext5 _).symm⟩
        · rw [if_neg h3]
          by_cases h4 : j = fPrev5 js
          · subst h4; rw [if_pos rfl]; exact Or.inr ⟨rfl, Or.inr rfl⟩
          · have h5 : j = fPrev5 (fPrev5 js) := by
              rcases fin5_partition js j with h | h | h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact absurd h h3
              · exact absurd h h4
              · exact h
            subst h5; rw [if_neg h4]; exact Or.inr ⟨rfl, Or.inl (fNext5_fPrev5 _).symm⟩
  | varA y =>
    dsimp only [realPartner5]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
  | varB y t =>
    dsimp only [realPartner5]
    split_ifs
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  | varP y t =>
    dsimp only [realPartner5]
    split_ifs
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl

/-- Completeness: every satisfiable 3-SAT formula `φ` yields a `k`-stable matching on `triFreeProfile φ hk`. -/
theorem sat_imp_exists_isKStable_triFree (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ := by
  rw [← exact21Satisfiable_iff] at hsat
  rcases hsat with ⟨β, hβ⟩
  let jStar : ClauseId φ → Fin 3 := fun c => Classical.choose (hβ c)
  have hJ : ∀ c, ∃ y pol, clauseLit φ c (jStar c) = some (y, pol) ∧ β y = pol :=
    fun c => Classical.choose_spec (hβ c)
  let fn : VTriFree φ k → VTriFree φ k := fun
    | .inl v => .inl (realPartner5 β jStar v)
    | .inr ⟨h, i, u⟩ => .inr ⟨h, i, bipPartner u⟩
  have hfn_invol : Function.Involutive fn := by
    intro v
    rcases v with v | ⟨h, i, u⟩
    · exact congrArg Sum.inl (realPartner5_invol hJ v)
    · exact congrArg (fun x => (Sum.inr ⟨h, (i, x)⟩ : VTriFree φ k)) (bipPartner_invol u)
  let μ : Matching (VTriFree φ k) := ⟨⟨fn, fn, hfn_invol, hfn_invol⟩, hfn_invol⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    intro v
    rcases v with v | ⟨h, i, u⟩
    · rcases realPartner5_adj_or_eq hJ v with hfix | hadj
      · left; exact congrArg Sum.inl hfix
      · right; exact hadj
    · right
      change triFreeAdj φ k (.inr ⟨h, i, u⟩) (.inr ⟨h, i, bipPartner u⟩)
      simp [triFreeAdj, bipPartner_adj]
  · -- No `k`-blocking pair
    intro u v ⟨hadj, _, hu, hv⟩
    change triFreeRank φ k u v + k ≤ triFreeRank φ k u (μ.val u) at hu
    change triFreeRank φ k v u + k ≤ triFreeRank φ k v (μ.val v) at hv
    -- Helper: any vertex whose partner has rank `≤ k` can never `k`-prefer any neighbor.
    have hlow : ∀ x y : VTriFree φ k, (triFreeGraph φ k).Adj x y →
        triFreeRank φ k x (μ.val x) ≤ k →
        ¬ (triFreeRank φ k x y + k ≤ triFreeRank φ k x (μ.val x)) := by
      intro x y hxy hle himp
      have hpos := (triFreeRank_bounds_of_adj hk hxy).1
      omega
    -- Every non-`y` gadget vertex has partner rank `≤ k`.
    have hgad_low : ∀ (h : RealV5 φ) (i : Fin (numPads5 k h)) (g : BipGadgetV k),
        (∀ j, g ≠ .y j) → triFreeRank φ k (.inr ⟨h, i, g⟩) (μ.val (.inr ⟨h, i, g⟩)) ≤ k := by
      intro h i g hney
      cases g with
      | root => simp [μ, fn, bipPartner, triFreeRank]
      | yLast => simp [μ, fn, bipPartner, triFreeRank]
      | x a => simp [μ, fn, bipPartner, triFreeRank]; omega
      | y j => exact absurd rfl (hney j)
      | wp a => simp [μ, fn, bipPartner, triFreeRank]; omega
      | z a => simp [μ, fn, bipPartner, triFreeRank]; omega
      | w r => simp [μ, fn, bipPartner, triFreeRank]; omega
      | zp r => simp [μ, fn, bipPartner, triFreeRank]; omega
    rcases u with a | ⟨h₁, i₁, u₁⟩ <;> rcases v with b | ⟨h₂, i₂, u₂⟩
    · -- Both endpoints are real vertices.
      have hadj_g : (triFreeGraph φ k).Adj (.inl a) (.inl b) := hadj
      change realAdj5 φ a b at hadj
      have hcl_rank_js : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fin3To5 (jStar c))))
            (μ.val (.inl (.cl c (fin3To5 (jStar c))))) ≤ k := by
        intro c
        rcases hJ c with ⟨y, pol, hlit, _⟩
        change triFreeRank φ k (.inl (.cl c (fin3To5 (jStar c))))
          (.inl (realPartner5 β jStar (.cl c (fin3To5 (jStar c))))) ≤ k
        dsimp only [realPartner5]; simp only [↓reduceIte]
        rcases portVertex5_of_clauseLit hlit with ⟨_, hp, _⟩ | ⟨_, t, hp, _⟩
        · rw [hp]; simp [triFreeRank, hp]; omega
        · rw [hp]; simp [triFreeRank, hp]; omega
      have hcl_rank_next : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fNext5 (fin3To5 (jStar c)))))
            (μ.val (.inl (.cl c (fNext5 (fin3To5 (jStar c)))))) ≤ k := by
        intro c
        set js := fin3To5 (jStar c) with hjs_def
        change triFreeRank φ k (.inl (.cl c (fNext5 js)))
          (.inl (realPartner5 β jStar (.cl c (fNext5 js)))) ≤ k
        dsimp only [realPartner5]
        simp only [← hjs_def, fNext5_ne js, ↓reduceIte]
        simp only [triFreeRank, RealV5.cl.injEq, true_and, fNext5_ne (fNext5 js), ↓reduceIte]
        omega
      have hcl_rank_pprev : ∀ c : ClauseId φ,
          triFreeRank φ k (.inl (.cl c (fPrev5 (fPrev5 (fin3To5 (jStar c))))))
            (μ.val (.inl (.cl c (fPrev5 (fPrev5 (fin3To5 (jStar c))))))) ≤ k := by
        intro c
        set js := fin3To5 (jStar c) with hjs_def
        have hd := fin5_c5_distinct js
        change triFreeRank φ k (.inl (.cl c (fPrev5 (fPrev5 js))))
          (.inl (realPartner5 β jStar (.cl c (fPrev5 (fPrev5 js))))) ≤ k
        dsimp only [realPartner5]
        simp only [← hjs_def, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, ↓reduceIte]
        have hne : RealV5.cl c (fPrev5 js) ≠ RealV5.cl c (fPrev5 (fPrev5 js)) := by
          intro h; exact (fPrev5_ne (fPrev5 js)).symm (RealV5.cl.inj h).2
        have hnx : RealV5.cl c (fPrev5 js) = RealV5.cl c (fNext5 (fPrev5 (fPrev5 js))) :=
          congrArg (RealV5.cl c) (fNext5_fPrev5 (fPrev5 js)).symm
        dsimp only [triFreeRank]; rw [if_neg hne, if_pos hnx]; omega
      have hvarA_true_low : ∀ y : Occ φ, β y = true →
          triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) ≤ k := by
        intro y hby
        change triFreeRank φ k (.inl (.varA y)) (.inl (realPartner5 β jStar (.varA y))) ≤ k
        simp [realPartner5, hby, triFreeRank]; omega
      have hvarB_false_low : ∀ (y : Occ φ) (t : Fin 2), β y = false →
          triFreeRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t))) ≤ k := by
        intro y t hby
        change triFreeRank φ k (.inl (.varB y t)) (.inl (realPartner5 β jStar (.varB y t))) ≤ k
        simp [realPartner5, hby, triFreeRank]; omega
      have hvarB0_true_low : ∀ y : Occ φ, β y = true →
          triFreeRank φ k (.inl (.varB y ⟨0, by decide⟩))
            (μ.val (.inl (.varB y ⟨0, by decide⟩))) ≤ k := by
        intro y hby
        change triFreeRank φ k (.inl (.varB y ⟨0, by decide⟩))
          (.inl (realPartner5 β jStar (.varB y ⟨0, by decide⟩))) ≤ k
        simp [realPartner5, hby, triFreeRank]; omega
      have hvarA_not_imp_cl : ∀ (y : Occ φ) (c : ClauseId φ) (j : Fin 5),
          realAdj5 φ (.varA y) (.cl c j) →
          ¬ (triFreeRank φ k (.inl (.varA y)) (.inl (.cl c j)) + k ≤
            triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y)))) := by
        intro y c j hrel himp
        rcases hrel with ⟨rfl, rfl⟩
        have hle : triFreeRank φ k (.inl (.varA y)) (μ.val (.inl (.varA y))) ≤ k + 3 := by
          change triFreeRank φ k (.inl (.varA y)) (.inl (realPartner5 β jStar (.varA y))) ≤ k + 3
          dsimp only [realPartner5]; split_ifs <;> simp [triFreeRank]
        have hlhs : triFreeRank φ k (.inl (.varA y)) (.inl (.cl (negSlot φ y).1 (fin3To5 (negSlot φ y).2))) = k + 2 := by
          simp [triFreeRank]
        rw [hlhs] at himp; omega
      have hvarP_not_imp_cl : ∀ (y : Occ φ) (t : Fin 2) (c : ClauseId φ) (j : Fin 5),
          realAdj5 φ (.varP y t) (.cl c j) →
          ¬ (triFreeRank φ k (.inl (.varP y t)) (.inl (.cl c j)) + k ≤
            triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t)))) := by
        intro y t c j hrel himp
        rcases hrel with ⟨rfl, rfl⟩
        have hle : triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) ≤ 3 := by
          change triFreeRank φ k (.inl (.varP y t)) (.inl (realPartner5 β jStar (.varP y t))) ≤ 3
          dsimp only [realPartner5]; split_ifs <;> simp [triFreeRank]
        have hlhs : triFreeRank φ k (.inl (.varP y t)) (.inl (.cl (posSlot φ y t).1 (fin3To5 (posSlot φ y t).2))) = 2 := by
          simp [triFreeRank]
        rw [hlhs] at himp; omega
      have hvarP_imp_varB : ∀ (y : Occ φ) (t : Fin 2),
          triFreeRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + k ≤
            triFreeRank φ k (.inl (.varP y t)) (μ.val (.inl (.varP y t))) →
          β y = true ∧ t = ⟨0, by decide⟩ := by
        intro y t himp
        change triFreeRank φ k (.inl (.varP y t)) (.inl (.varB y t)) + k ≤
          triFreeRank φ k (.inl (.varP y t)) (.inl (realPartner5 β jStar (.varP y t))) at himp
        cases hby : β y
        · simp [realPartner5, hby, triFreeRank] at himp; omega
        · refine ⟨rfl, ?_⟩
          fin_cases t
          · rfl
          · exfalso
            dsimp only [realPartner5] at himp
            simp only [hby, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
            split_ifs at himp <;> simp [triFreeRank] at himp <;> omega
      have hvarB_imp_varP : ∀ (y : Occ φ) (t : Fin 2),
          ¬ (triFreeRank φ k (.inl (.varB y t)) (.inl (.varP y t)) + k ≤
            triFreeRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t)))) := by
        intro y t himp
        have hle : triFreeRank φ k (.inl (.varB y t)) (μ.val (.inl (.varB y t))) ≤ k + 1 := by
          change triFreeRank φ k (.inl (.varB y t)) (.inl (realPartner5 β jStar (.varB y t))) ≤ k + 1
          dsimp only [realPartner5]; split_ifs <;> simp [triFreeRank] <;> omega
        have hlhs : triFreeRank φ k (.inl (.varB y t)) (.inl (.varP y t)) = 2 := by
          simp [triFreeRank]
        rw [hlhs] at himp; omega
      have hcl_only_imp_next : ∀ (c : ClauseId φ) (j₁ j₂ : Fin 5),
          (j₂ = fNext5 j₁ ∨ j₂ = fPrev5 j₁) →
          triFreeRank φ k (.inl (.cl c j₁)) (.inl (.cl c j₂)) + k ≤
            triFreeRank φ k (.inl (.cl c j₁)) (μ.val (.inl (.cl c j₁))) →
          (j₁ = fNext5 (fNext5 (fin3To5 (jStar c))) ∧ j₂ = fPrev5 (fPrev5 (fin3To5 (jStar c)))) ∨
          (j₁ = fPrev5 (fin3To5 (jStar c)) ∧ j₂ = fin3To5 (jStar c)) := by
        intro c j₁ j₂ h12 himp
        set js := fin3To5 (jStar c) with hjs_def
        have hd := fin5_c5_distinct js
        rcases fin5_partition js j₁ with rfl | rfl | rfl | rfl | rfl
        · exact absurd himp (hlow _ _ (show (triFreeGraph φ k).Adj (.inl (.cl c js)) (.inl (.cl c j₂)) from ⟨rfl, h12⟩) (hcl_rank_js c))
        · exact absurd himp (hlow _ _ (show (triFreeGraph φ k).Adj (.inl (.cl c (fNext5 js))) (.inl (.cl c j₂)) from ⟨rfl, h12⟩) (hcl_rank_next c))
        · left
          refine ⟨rfl, ?_⟩
          have hrp : triFreeRank φ k (.inl (.cl c (fNext5 (fNext5 js))))
              (μ.val (.inl (.cl c (fNext5 (fNext5 js))))) = k + 1 := by
            change triFreeRank φ k (.inl (.cl c (fNext5 (fNext5 js))))
              (.inl (realPartner5 β jStar (.cl c (fNext5 (fNext5 js))))) = k + 1
            dsimp only [realPartner5]
            simp only [← hjs_def, hd.1, hd.2.1, ↓reduceIte]
            have hne : RealV5.cl c (fNext5 js) ≠ RealV5.cl c (fNext5 (fNext5 js)) := by
              intro h; exact (fNext5_ne (fNext5 js)).symm (RealV5.cl.inj h).2
            have hnn : RealV5.cl c (fNext5 js) ≠ RealV5.cl c (fNext5 (fNext5 (fNext5 js))) := by
              intro h; have h2 := (RealV5.cl.inj h).2
              rw [hd.2.2.2.2.2.2.2] at h2; exact hd.2.2.2.1.symm h2
            have hpr : RealV5.cl c (fNext5 js) = RealV5.cl c (fPrev5 (fNext5 (fNext5 js))) :=
              congrArg (RealV5.cl c) (fPrev5_fNext5 _).symm
            dsimp only [triFreeRank]; rw [if_neg hne, if_neg hnn, if_pos hpr]
          rcases h12 with rfl | rfl
          · exact hd.2.2.2.2.2.2.2
          · exfalso
            rw [hrp] at himp
            simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 _).symm] at himp; omega
        · right
          refine ⟨rfl, ?_⟩
          have hrp : triFreeRank φ k (.inl (.cl c (fPrev5 js)))
              (μ.val (.inl (.cl c (fPrev5 js)))) = k + 1 := by
            change triFreeRank φ k (.inl (.cl c (fPrev5 js)))
              (.inl (realPartner5 β jStar (.cl c (fPrev5 js)))) = k + 1
            dsimp only [realPartner5]
            simp only [← hjs_def, fPrev5_ne js, (fNext5_ne_fPrev5 js).symm, hd.2.2.2.2.2.2.1, ↓reduceIte]
            simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 _).symm]
          rcases h12 with rfl | rfl
          · exact fNext5_fPrev5 js
          · exfalso
            rw [hrp] at himp
            simp [triFreeRank, fPrev5_ne, (fNext5_ne_fPrev5 _).symm] at himp; omega
        · exact absurd himp (hlow _ _ (show (triFreeGraph φ k).Adj (.inl (.cl c (fPrev5 (fPrev5 js)))) (.inl (.cl c j₂)) from ⟨rfl, h12⟩) (hcl_rank_pprev c))
      cases a with
      | cl c₁ j₁ =>
        cases b with
        | cl c₂ j₂ =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, h12⟩
          rcases hcl_only_imp_next c₁ j₁ j₂ h12 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hcl_rank_pprev c₁) hv
          · exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hcl_rank_js c₁) hv
        | varA y => exact hvarA_not_imp_cl y c₁ j₁ (realAdj5_symm hadj) hv
        | varB y t => exact absurd hadj (portVertex5_ne_varB φ c₁ j₁ y t)
        | varP y t => exact hvarP_not_imp_cl y t c₁ j₁ (realAdj5_symm hadj) hv
      | varA y =>
        cases b with
        | cl c₂ j₂ => exact hvarA_not_imp_cl y c₂ j₂ hadj hu
        | varA _ => simp only [realAdj5] at hadj
        | varB y' t =>
          simp only [realAdj5] at hadj; subst hadj
          cases hby : β y
          · exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hvarB_false_low y t hby) hv
          · exact hlow _ _ hadj_g (hvarA_true_low y hby) hu
        | varP _ _ => simp only [realAdj5] at hadj
      | varB y t =>
        cases b with
        | cl _ _ => simp only [realAdj5] at hadj
        | varA y' =>
          simp only [realAdj5] at hadj; subst hadj
          cases hby : β y
          · exact hlow _ _ hadj_g (hvarB_false_low y t hby) hu
          · exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hvarA_true_low y hby) hv
        | varB _ _ => simp only [realAdj5] at hadj
        | varP y' t' =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
          exact hvarB_imp_varP y t hu
      | varP y t =>
        cases b with
        | cl c₂ j₂ => exact hvarP_not_imp_cl y t c₂ j₂ hadj hu
        | varA _ => simp only [realAdj5] at hadj
        | varB y' t' =>
          simp only [realAdj5] at hadj; rcases hadj with ⟨rfl, rfl⟩
          rcases hvarP_imp_varB y t hu with ⟨hby, rfl⟩
          exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hvarB0_true_low y hby) hv
        | varP _ _ => simp only [realAdj5] at hadj
    · -- Real vertex `a` vs gadget root
      have hadj_g : (triFreeGraph φ k).Adj (.inl a) (.inr ⟨h₂, i₂, u₂⟩) := hadj
      cases u₂ <;> simp only [triFreeGraph, triFreeAdj] at hadj
      subst hadj
      exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hgad_low a i₂ .root (fun _ h => by cases h)) hv
    · -- Gadget root vs real vertex `b`
      have hadj_g : (triFreeGraph φ k).Adj (.inr ⟨h₁, i₁, u₁⟩) (.inl b) := hadj
      cases u₁ <;> simp only [triFreeGraph, triFreeAdj] at hadj
      subst hadj
      exact hlow _ _ hadj_g (hgad_low b i₁ .root (fun _ h => by cases h)) hu
    · -- Both endpoints inside the same `B_k` gadget.
      have hadj_g : (triFreeGraph φ k).Adj (.inr ⟨h₁, i₁, u₁⟩) (.inr ⟨h₂, i₂, u₂⟩) := hadj
      simp only [triFreeGraph, triFreeAdj] at hadj
      rcases hadj with ⟨rfl, rfl, hgad⟩
      cases u₁ with
      | y j =>
        have hney₂ : ∀ j', u₂ ≠ .y j' := by
          rintro j' rfl; simp [bipGadgetAdj] at hgad
        exact hlow _ _ ((triFreeGraph φ k).symm hadj_g) (hgad_low h₁ i₁ u₂ hney₂) hv
      | _ =>
        exact hlow _ _ hadj_g (hgad_low h₁ i₁ _ (fun _ h => by cases h)) hu

/-! ## Section 6: Main Theorems — Sharp Graph-Class Dichotomies at `Δ = 2k` -/

/-- **Always-YES upper side (bipartite / 2-colorable, arbitrary degree)**:
Every bipartite graph admits a `1`-stable (hence `k`-stable for all `k ≥ 1`) matching
(`Roommates.graphBound_one_of_bipartite` + `IsKStable.mono`). -/
theorem exists_isKStable_of_bipartite {k : ℕ} (hk : 1 ≤ k) {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    ∃ μ : Matching α, IsKStable G p.rank k μ := by
  rcases Roommates.graphBound_one_of_bipartite col hcol p with ⟨μ, h1⟩
  exact ⟨μ, h1.mono hk⟩

/-- **Always-YES upper side (`Δ ≤ 2k` with bipartite maximum-degree subgraph)**:
If `Δ(G) ≤ 2k` and the induced subgraph `G[{v : d(v) = 2k}]` is bipartite, then every strict
profile on `G` admits a `k`-stable matching (`Roommates.graphBound_of_maxDeg_bipartite`). -/
theorem exists_isKStable_of_maxDeg_bipartite {k : ℕ} (hk : 1 ≤ k) {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → G.degree u = 2 * k → G.degree v = 2 * k → col u ≠ col v) :
    ∃ μ : Matching α, IsKStable G p.rank k μ :=
  Roommates.graphBound_of_maxDeg_bipartite hk hdeg col hbip p

/-- **Lower side (triangle-free, 3-colorable, `Δ ≤ 2k` NP-hardness reduction for every `k ≥ 2`)**:
For every fixed `k ≥ 2` and every 3-SAT formula `φ`, `triFreeProfile φ hk` is triangle-free
(`triFreeGraph_triangle_free`), 3-colorable (`triFreeGraph_three_colorable`), has maximum degree
at most `2k` (`triFreeGraph_degree_le`), has polynomial size (`card_VTriFree_le`), and admits a
`k`-stable matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_triFree_iff {k : ℕ} (hk : 2 ≤ k) (φ : Formula) :
    (∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) ↔ φ.Satisfiable :=
  ⟨isKStable_triFree_imp_sat φ hk, sat_imp_exists_isKStable_triFree φ hk⟩

/-- Specialization `k = 2, Δ ≤ 4`: deciding 2-stability on triangle-free 3-colorable graphs of
maximum degree at most 4 reduces in linear size from 3-SAT. -/
theorem exists_is2Stable_triFree_deg4_iff (φ : Formula) :
    (∃ μ : Matching (VTriFree φ 2),
      IsKStable (triFreeGraph φ 2) (triFreeProfile φ (by omega)).rank 2 μ) ↔ φ.Satisfiable :=
  exists_isKStable_triFree_iff (by omega) φ

end Roommates.Complexity.DegreeRestrictions
