import Convergence.Defs
import Complexity.NPComplete
import Convergence.ReachTargetIndep2kCore

/-!
# Core Construction for Bipartite Degree-at-Most-3 `k = 1` Target Reachability

Defines the uniform, bipartite, degree-at-most-3, strict-incomplete-preference 3-SAT reduction
for ordinary (`k = 1`) blocking-pair target reachability (`4 * N + 12 * M` vertices).
The variable 4-cycle (`dVar`) follows Hoefer and Wagner (`arXiv:1409.4304`, Appendix A.5; see
the header of `Convergence.K1TargetDeg3`); a 6-cycle clause gadget (`dCl`) replaces the degree-5
clause gadget of that instance, and a 2-vertex return-to-start splitter chain (`dSp`) takes
the place of the edges from the agent of a literal to each of its clauses.
-/

namespace Roommates.Convergence.K1TargetDeg3

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ReachTargetIndep2k

/-- Vertex type (`4 * φ.numVars + 12 * φ.clauses.length` vertices):
- `.inl (v, pol, false)` = `u(v, pol) ∈ L`, `.inl (v, pol, true)` = `w(v, pol) ∈ R`;
- `.inr (.inl (c, j, false))` = `sp0(c, j) ∈ L`, `.inr (.inl (c, j, true))` = `sp1(c, j) ∈ R`;
- `.inr (.inr (c, j, false))` = `a(c, j) ∈ L`, `.inr (.inr (c, j, true))` = `b(c, j) ∈ R`. -/
abbrev Deg3V (φ : Formula) :=
  (Fin φ.numVars × Bool × Bool) ⊕
  ((Fin φ.clauses.length × Fin 3) × Bool) ⊕
  ((Fin φ.clauses.length × Fin 3) × Bool)

/-- Variable vertex `u(v, pol)` (`isW = false`) or `w(v, pol)` (`isW = true`). -/
abbrev dVar {φ : Formula} (v : Fin φ.numVars) (pol isW : Bool) : Deg3V φ :=
  .inl (v, pol, isW)

/-- Splitter vertex `sp0(c, j)` (`isOne = false`) or `sp1(c, j)` (`isOne = true`). -/
abbrev dSp {φ : Formula} (c : Fin φ.clauses.length) (j : Fin 3) (isOne : Bool) : Deg3V φ :=
  .inr (.inl ((c, j), isOne))

/-- Clause vertex `a(c, j)` (`isB = false`) or `b(c, j)` (`isB = true`). -/
abbrev dCl {φ : Formula} (c : Fin φ.clauses.length) (j : Fin 3) (isB : Bool) : Deg3V φ :=
  .inr (.inr ((c, j), isB))

/-- Exact vertex count `4 * φ.numVars + 12 * φ.clauses.length`. -/
theorem card_Deg3V_eq (φ : Formula) :
    Fintype.card (Deg3V φ) = 4 * φ.numVars + 12 * φ.clauses.length := by
  simp only [Deg3V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Proper 2-coloring of `Deg3V φ` (`false` = side L, `true` = side R). -/
def deg3Color {φ : Formula} : Deg3V φ → Bool
  | .inl (_, _, isW) => isW
  | .inr (.inl (_, isOne)) => isOne
  | .inr (.inr (_, isB)) => isB

/-- Upstream neighbor (`R`-side) of splitter input vertex `sp0(c, j)`. -/
def dSpIn (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) : Deg3V φ :=
  match prevInChain φ (c, j) with
  | some (c', j') => dSp c' j' true
  | none => dVar (φ.clauses[c] j).1 (φ.clauses[c] j).2 true

/-- Strict incomplete preference list of every vertex in `Deg3V φ`. -/
def deg3Pref (φ : Formula) : Deg3V φ → List (Deg3V φ)
  | .inl (v, pol, false) => [dVar v pol true, dVar v (!pol) true]
  | .inl (v, pol, true) =>
      match firstOcc φ v pol with
      | some (c, j) => [dVar v pol false, dVar v (!pol) false, dSp c j false]
      | none => [dVar v pol false, dVar v (!pol) false]
  | .inr (.inl ((c, j), false)) => [dSpIn φ c j, dSp c j true]
  | .inr (.inl ((c, j), true)) =>
      match nextInChain φ (c, j) with
      | some (c', j') => [dSp c j false, dCl c j false, dSp c' j' false]
      | none => [dSp c j false, dCl c j false]
  | .inr (.inr ((c, j), false)) => [dSp c j true, dCl c j true, dCl c (next3 j) true]
  | .inr (.inr ((c, j), true)) => [dCl c (prev3 j) false, dCl c j false]

theorem deg3Pref_nodup (φ : Formula) (x : Deg3V φ) : (deg3Pref φ x).Nodup := by
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp [deg3Pref, dVar]
    · simp only [deg3Pref]; cases firstOcc φ v pol <;> simp [dVar, dSp]
  · cases isOne
    · simp only [deg3Pref, dSpIn]
      cases h : prevInChain φ (c, j) with
      | none => simp [dVar, dSp]
      | some p =>
        rcases p with ⟨c', j'⟩
        have hne : (c', j') ≠ (c, j) := prevInChain_ne φ h
        simp [dSp, hne]
    · simp only [deg3Pref]
      cases h : nextInChain φ (c, j) with
      | none => simp [dSp, dCl]
      | some p =>
        rcases p with ⟨c', j'⟩
        have hne : (c, j) ≠ (c', j') := (nextInChain_ne φ h).symm
        simp [dSp, dCl, hne]
  · cases isB
    · have hne : j ≠ next3 j := (next3_ne j).symm
      simp [deg3Pref, dSp, dCl, hne]
    · have hne : prev3 j ≠ j := prev3_ne j
      simp [deg3Pref, dCl, hne]

theorem deg3Pref_color (φ : Formula) {x y : Deg3V φ} (hy : y ∈ deg3Pref φ x) :
    deg3Color x ≠ deg3Color y := by
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [deg3Color]
    · simp only [deg3Pref] at hy
      cases h : firstOcc φ v pol with
      | none =>
        rw [h] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [deg3Color]
      | some p =>
        rw [h] at hy; rcases p with ⟨c, j⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [deg3Color]
  · cases isOne
    · simp only [deg3Pref, dSpIn, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · cases prevInChain φ (c, j) <;> simp [deg3Color]
      · simp [deg3Color]
    · simp only [deg3Pref] at hy
      cases h : nextInChain φ (c, j) with
      | none =>
        rw [h] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [deg3Color]
      | some p =>
        rw [h] at hy; rcases p with ⟨c', j'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [deg3Color]
  · cases isB
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> simp [deg3Color]
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [deg3Color]
theorem deg3Pref_irrefl (φ : Formula) (x : Deg3V φ) : x ∉ deg3Pref φ x :=
  fun h => deg3Pref_color φ h rfl

theorem deg3Pref_symm (φ : Formula) (x y : Deg3V φ) (hy : y ∈ deg3Pref φ x) :
    x ∈ deg3Pref φ y := by
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · simp only [deg3Pref]; cases firstOcc φ v pol <;> simp [dVar]
      · simp only [deg3Pref]; cases firstOcc φ v (!pol) <;> simp [dVar]
    · simp only [deg3Pref] at hy
      cases h : firstOcc φ v pol with
      | none =>
        rw [h] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [deg3Pref, dVar]
      | some p =>
        rw [h] at hy; rcases p with ⟨c, j⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simp [deg3Pref, dVar]
        · simp [deg3Pref, dVar]
        · have ⟨hlit, hprev⟩ := (firstOcc_iff_prevInChain_none φ v pol (c, j)).1 h
          simp [deg3Pref, dSpIn, hprev, hlit, dVar]
  · cases isOne
    · simp only [deg3Pref, dSpIn, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · cases h : prevInChain φ (c, j) with
| none =>
          have hfo : firstOcc φ (φ.clauses[c] j).1 (φ.clauses[c] j).2 = some (c, j) :=
            (firstOcc_iff_prevInChain_none φ _ _ (c, j)).2 ⟨rfl, h⟩
          dsimp only [deg3Pref]; rw [hfo]; simp [dSp]
        | some p =>
          rcases p with ⟨c', j'⟩
          have hnxt : nextInChain φ (c', j') = some (c, j) :=
            (nextInChain_iff_prevInChain φ (c', j') (c, j)).2 h
          simp [deg3Pref, hnxt, dSp]
      · simp only [deg3Pref]; cases nextInChain φ (c, j) <;> simp [dSp]
    · simp only [deg3Pref] at hy
      cases h : nextInChain φ (c, j) with
      | none =>
        rw [h] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp [deg3Pref, dSp, dCl]
      | some p =>
        rw [h] at hy; rcases p with ⟨c', j'⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · simp [deg3Pref, dSp]
        · simp [deg3Pref, dSp, dCl]
        · have hprev : prevInChain φ (c', j') = some (c, j) :=
            (nextInChain_iff_prevInChain φ (c, j) (c', j')).1 h
          simp [deg3Pref, dSpIn, hprev, dSp]
  · cases isB
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · simp only [deg3Pref]; cases nextInChain φ (c, j) <;> simp [dCl]
      · simp [deg3Pref, dCl]
      · simp [deg3Pref, dCl, prev3_next3]
    · simp only [deg3Pref, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · simp [deg3Pref, dCl, next3_prev3]
      · simp [deg3Pref, dCl]

theorem deg3Pref_length_le (φ : Formula) (x : Deg3V φ) : (deg3Pref φ x).length ≤ 3 := by
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp [deg3Pref]
    · simp only [deg3Pref]; cases firstOcc φ v pol <;> simp
  · cases isOne
    · simp [deg3Pref]
    · simp only [deg3Pref]; cases nextInChain φ (c, j) <;> simp
  · cases isB <;> simp [deg3Pref]

/-- Acceptability graph of the bipartite degree-at-most-3 `k = 1` reduction. -/
abbrev deg3Graph (φ : Formula) : SimpleGraph (Deg3V φ) :=
  listGraph (deg3Pref φ) (deg3Pref_irrefl φ) (deg3Pref_symm φ)

instance (φ : Formula) : DecidableRel (deg3Graph φ).Adj :=
  listGraphDecidable (deg3Pref φ) (deg3Pref_irrefl φ) (deg3Pref_symm φ)

/-- Strict incomplete preference profile of the bipartite degree-at-most-3 `k = 1` reduction. -/
def deg3Profile (φ : Formula) : GraphProfile (deg3Graph φ) :=
  listProfile (deg3Pref φ) (deg3Pref_nodup φ) (deg3Pref_irrefl φ) (deg3Pref_symm φ)

theorem deg3Graph_color_ne (φ : Formula) {x y : Deg3V φ} (h : (deg3Graph φ).Adj x y) :
    deg3Color x ≠ deg3Color y :=
  deg3Pref_color φ h

theorem deg3Graph_degree_le (φ : Formula) (x : Deg3V φ) : (deg3Graph φ).degree x ≤ 3 := by
  have hcard : (deg3Graph φ).degree x = (deg3Pref φ x).length := by
    rw [SimpleGraph.degree, ← List.toFinset_card_of_nodup (deg3Pref_nodup φ x)]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, listGraph]
  rw [hcard]; exact deg3Pref_length_le φ x

/-- Start matching involution `μ₀`: `u(v, pol) ↔ w(v, !pol)`, `sp0 ↔ sp1`, `a(c, j) ↔ b(c, j)`. -/
def deg3StartFun (φ : Formula) : Deg3V φ → Deg3V φ
  | .inl (v, pol, isW) => dVar v (!pol) (!isW)
  | .inr (.inl ((c, j), isOne)) => dSp c j (!isOne)
  | .inr (.inr ((c, j), isB)) => dCl c j (!isB)

theorem deg3StartFun_involutive (φ : Formula) : Function.Involutive (deg3StartFun φ) := by
  rintro (⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩) <;> simp [deg3StartFun]

/-- Acceptable perfect start matching `μ₀`. -/
def deg3Start (φ : Formula) : Matching (Deg3V φ) :=
  ⟨(deg3StartFun_involutive φ).toPerm _, deg3StartFun_involutive φ⟩

@[simp] theorem deg3Start_apply (φ : Formula) (x : Deg3V φ) :
    (deg3Start φ).val x = deg3StartFun φ x := rfl

/-- Target matching involution `μ*`: `u(v, pol) ↔ w(v, pol)`, `sp0 ↔ sp1`, `a(c, j) ↔ b(c, next3 j)`. -/
def deg3TargetFun (φ : Formula) : Deg3V φ → Deg3V φ
  | .inl (v, pol, isW) => dVar v pol (!isW)
  | .inr (.inl ((c, j), isOne)) => dSp c j (!isOne)
  | .inr (.inr ((c, j), false)) => dCl c (next3 j) true
  | .inr (.inr ((c, j), true)) => dCl c (prev3 j) false

theorem deg3TargetFun_involutive (φ : Formula) : Function.Involutive (deg3TargetFun φ) := by
  rintro (⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩)
  · simp [deg3TargetFun]
  · simp [deg3TargetFun]
  · cases isB <;> simp [deg3TargetFun, prev3_next3, next3_prev3]

/-- Acceptable perfect `1`-stable target matching `μ*`. -/
def deg3Target (φ : Formula) : Matching (Deg3V φ) :=
  ⟨(deg3TargetFun_involutive φ).toPerm _, deg3TargetFun_involutive φ⟩

@[simp] theorem deg3Target_apply (φ : Formula) (x : Deg3V φ) :
    (deg3Target φ).val x = deg3TargetFun φ x := rfl

theorem deg3Start_isAcceptable (φ : Formula) : IsAcceptable (deg3Graph φ) (deg3Start φ) := by
  intro x; right; change deg3StartFun φ x ∈ deg3Pref φ x
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp [deg3StartFun, deg3Pref]
    · simp only [deg3StartFun, deg3Pref]; cases firstOcc φ v pol <;> simp
  · cases isOne
    · simp [deg3StartFun, deg3Pref]
    · simp only [deg3StartFun, deg3Pref]; cases nextInChain φ (c, j) <;> simp
  · cases isB <;> simp [deg3StartFun, deg3Pref]

theorem deg3Target_isAcceptable (φ : Formula) : IsAcceptable (deg3Graph φ) (deg3Target φ) := by
  intro x; right; change deg3TargetFun φ x ∈ deg3Pref φ x
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp [deg3TargetFun, deg3Pref]
    · simp only [deg3TargetFun, deg3Pref]; cases firstOcc φ v pol <;> simp
  · cases isOne
    · simp [deg3TargetFun, deg3Pref]
    · simp only [deg3TargetFun, deg3Pref]; cases nextInChain φ (c, j) <;> simp
  · cases isB <;> simp [deg3TargetFun, deg3Pref]

theorem deg3Target_rank_one_of_R (φ : Formula) {x : Deg3V φ} (hx : deg3Color x = true) :
    (deg3Profile φ).rank x ((deg3Target φ).val x) = 1 := by
  have hadj : (deg3Graph φ).Adj x ((deg3Target φ).val x) := by
    rcases deg3Target_isAcceptable φ x with heq | hadj
    · exfalso
      rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
      · cases isW <;> simp [deg3TargetFun] at heq
      · cases isOne <;> simp [deg3TargetFun] at heq
      · cases isB <;> simp [deg3TargetFun] at heq
    · exact hadj
  rw [deg3Profile, listProfile_rank, listRank_of_mem _ (deg3Pref_irrefl φ) hadj]
  rcases x with ⟨v, pol, isW⟩ | ⟨⟨c, j⟩, isOne⟩ | ⟨⟨c, j⟩, isB⟩
  · cases isW
    · simp [deg3Color] at hx
    · simp only [deg3Target_apply, deg3TargetFun, deg3Pref]; cases firstOcc φ v pol <;> simp
  · cases isOne
    · simp [deg3Color] at hx
    · simp only [deg3Target_apply, deg3TargetFun, deg3Pref]; cases nextInChain φ (c, j) <;> simp
  · cases isB
    · simp [deg3Color] at hx
    · simp [deg3Target_apply, deg3TargetFun, deg3Pref]

theorem deg3Target_isKStable (φ : Formula) :
    IsKStable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Target φ) := by
  refine ⟨deg3Target_isAcceptable φ, fun x y hb => ?_⟩
  have hcol := deg3Graph_color_ne φ hb.1
  cases hx : deg3Color x
  · have hy : deg3Color y = true := by cases hy' : deg3Color y <;> simp_all
    have hr1 := deg3Target_rank_one_of_R φ hy
    have hpos : 1 ≤ (deg3Profile φ).rank y x := (deg3Profile φ).rank_pos y x hb.1.symm
    have hlt := hb.2.2.2; rw [hr1] at hlt; omega
  · have hr1 := deg3Target_rank_one_of_R φ hx
    have hpos : 1 ≤ (deg3Profile φ).rank x y := (deg3Profile φ).rank_pos x y hb.1
    have hlt := hb.2.2.1; rw [hr1] at hlt; omega
