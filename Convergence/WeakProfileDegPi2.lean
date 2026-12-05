import Convergence.Defs
import Convergence.BipartiteWeak
import Convergence.WeakProfileDegNP
import Convergence.WeakProfilePi2

/-!
# Bounded-Degree `Π₂ᵖ`-Hardness Reduction for Weak `k`-Convergence (`Δ ≤ 4k + 3`)

For every quantified 3-CNF formula `φ : QFormula` (universal variables `x : Fin φ.numX`,
existential variables `y : Fin φ.numY`) and every `k ≥ 2`, this file constructs an
incomplete-list graph `degPi2NormGraph φ hk1` and strict preference profile
`degPi2NormProfile φ hk1` of maximum degree at most `4 * k + 3` (`≤ 11` at `k = 2`) such that:

* `weakConverges_degPi2Norm_iff`: `WeakConverges ↔ φ.ForallExists` (for every `k ≥ 2`),
* `weakConverges_degPi2Norm_k2_iff`: specialization to `k = 2` (`Δ ≤ 11`),
* `weakConvergesFromEmpty_degPi2Norm_iff`: weak `k`-convergence from `emptyMatching` is
  equivalent to `φ.Satisfiable` (for every `k ≥ 2`),
* `exists_isKStable_degPi2Norm_iff`: `(∃ μ, IsKStable) ↔ φ.Satisfiable` (for every `k ≥ 2`),
* `degPi2NormGraph_degree_le` and `degPi2NormGraph_k2_degree_le`: every vertex has degree at most
  `4 * k + 3` (`≤ 11` at `k = 2`),
* `card_DegPi2NormV_le`: vertex count bound `(4k - 1)(143 |x| + 20 |y| + 60 |C| + 20)` (linear
  in formula size for fixed `k`),
* `exists_bounded_degree_profile_weakConverges_iff_forallExists`: existential summary with vertex
  count and degree bounds.

## Construction

1. **Bounded-occurrence normal form (`normBddX φ`)**: introduce one fresh existential copy `z_v`
   for each universal variable `x_v` (plus one unused existential variable so the real core has
   ring length at least `4`), replace every universal occurrence `x_v` in original clauses by `z_v`,
   and append two 3-CNF equivalence clauses `(¬x_v ∨ z_v ∨ z_v)` and `(x_v ∨ ¬z_v ∨ ¬z_v)` per
   universal variable. Then `(normBddX φ).ForallExists ↔ φ.ForallExists`,
   `(normBddX φ).Satisfiable ↔ φ.Satisfiable`, and every universal literal `(x_v, true)` and
   `(x_v, false)` occurs at most once (in fact once) in `normBddX φ`.
2. **Bounded-degree graph (`degPi2Graph`)**: combine the universal pin gadgets `(p_v, t_v, f_v)`
   of `Convergence.WeakProfilePi2` with the local `K_{2k-1, 2k-1}` pad pools and chorded-`C₄`
   auxiliary ring of `Convergence.WeakProfileDegNP` on `QRealV`. Every pin `p_v` has degree `k + 1`,
   every pin literal `t_v, f_v` has degree at most `2 * k`, every pad has degree at most `2 * k`,
   and every vertex has degree at most `4 * k + 3`.

## External Complexity Facts and Caveats (outside Lean)

* **`Π₂ᵖ`-hardness (outside Lean)**: deciding `φ.ForallExists` (`∀x ∃y φ(x, y)`) for 3-CNF
  formulas is `Π₂ᵖ`-complete (Stockmeyer 1976; Wrathall 1976). Since `normBddX` is a linear-time
  many-one reduction preserving `ForallExists`, `∀∃`-3-SAT restricted to formulas with one positive
  and one negative occurrence per universal variable is `Π₂ᵖ`-complete. For each fixed (or unary)
  `k ≥ 2`, `degPi2NormProfile φ _` is computable in polynomial time, yielding `Π₂ᵖ`-hardness of
  `WeakConverges` on incomplete-list graphs of maximum degree `Δ ≤ 4 * k + 3`.
* **Caveats**: incomplete lists only (not complete graphs `⊤`); no complexity upper bound
  (`Π₂ᵖ` vs. `PSPACE`) is proved here; the degree threshold between `Δ < 2k`
  (`WeakHardnessDeg4.weakConvBound_of_degree_lt_two_mul`, with `WeakConvBound` defined in
  `Convergence.WeakThresholds`) and `Δ ≤ 4k + 3` is open (`Δ ∈ [2k, 4k + 2]`, and `[4, 10]` at
  `k = 2`); at `k = 1`, `WeakConverges` is solvable in polynomial time (Irving 1985; Gusfield and
  Irving 1989 §4.5.2; Diamantoudi, Miyagawa, and Xue 2004).
* **Related work in another model**: Mirrokni and Skopalik (2009) prove `PSPACE`-completeness of
  weak acyclicity (absence of non-singleton sink equilibria) for classes of succinctly represented
  games (weighted/player-specific congestion, anonymous, and many-to-one cardinal-utility two-sided
  market games under unilateral best-response Nash dynamics); their model is not a 1-to-1 matching
  game with strict ordinal preference lists under pairwise `k`-blocking moves.
* **Imports**: this file depends only on the public modules `Convergence.Defs`,
  `Convergence.BipartiteWeak`, `Convergence.WeakProfileDegNP`, and `Convergence.WeakProfilePi2`.
-/

namespace Roommates.Convergence.WeakProfileDegPi2

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileDegNP
open Roommates.Convergence.WeakProfilePi2

/-! ## Section 1: Bounded-Occurrence Normal Form `normBddX` -/

/-- Lift a clause of `φ` by routing every universal variable `x_v` to its fresh existential
copy `φ.numY + v` (in `Fin (φ.numY + φ.numX + 1)`). -/
private def liftClause (φ : QFormula)
    (cl : Fin 3 → (Fin φ.numX ⊕ Fin φ.numY) × Bool) :
    Fin 3 → (Fin φ.numX ⊕ Fin (φ.numY + φ.numX + 1)) × Bool := fun j =>
  match cl j with
  | (Sum.inl vx, pol) => (Sum.inr ⟨φ.numY + vx.val, by omega⟩, pol)
  | (Sum.inr vy, pol) => (Sum.inr ⟨vy.val, by omega⟩, pol)

/-- Equivalence clause `(¬x_v ∨ z_v ∨ z_v)` forcing `x_v → z_v`. -/
private def eqClausePos (φ : QFormula) (v : Fin φ.numX) :
    Fin 3 → (Fin φ.numX ⊕ Fin (φ.numY + φ.numX + 1)) × Bool
  | ⟨0, _⟩ => (Sum.inl v, false)
  | ⟨1, _⟩ => (Sum.inr ⟨φ.numY + v.val, by omega⟩, true)
  | ⟨2, _⟩ => (Sum.inr ⟨φ.numY + v.val, by omega⟩, true)

/-- Equivalence clause `(x_v ∨ ¬z_v ∨ ¬z_v)` forcing `z_v → x_v`. -/
private def eqClauseNeg (φ : QFormula) (v : Fin φ.numX) :
    Fin 3 → (Fin φ.numX ⊕ Fin (φ.numY + φ.numX + 1)) × Bool
  | ⟨0, _⟩ => (Sum.inl v, true)
  | ⟨1, _⟩ => (Sum.inr ⟨φ.numY + v.val, by omega⟩, false)
  | ⟨2, _⟩ => (Sum.inr ⟨φ.numY + v.val, by omega⟩, false)

/-- Bounded-occurrence normal form of `φ`: every universal literal `(x_v, pol)` occurs
exactly once, and `numY' = φ.numY + φ.numX + 1 ≥ 1` ensures a non-empty real core. -/
def normBddX (φ : QFormula) : QFormula where
  numX := φ.numX
  numY := φ.numY + φ.numX + 1
  clauses :=
    φ.clauses.map (liftClause φ) ++
    (List.finRange φ.numX).flatMap fun v => [eqClausePos φ v, eqClauseNeg φ v]

theorem normBddX_clauses_length (φ : QFormula) :
    (normBddX φ).clauses.length = φ.clauses.length + 2 * φ.numX := by
  simp only [normBddX, List.length_append, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate, List.length_finRange, List.length_cons,
    List.length_nil, smul_eq_mul]
  omega

theorem normBddX_holds_iff (φ : QFormula) (x : Fin φ.numX → Bool) :
    (∃ y' : Fin (normBddX φ).numY → Bool, (normBddX φ).Holds x y') ↔
      ∃ y : Fin φ.numY → Bool, φ.Holds x y := by
  have hny : (normBddX φ).numY = φ.numY + φ.numX + 1 := rfl
  constructor
  · rintro ⟨y', hy'⟩
    have hcopy : ∀ v : Fin φ.numX, y' ⟨φ.numY + v.val, by omega⟩ = x v := by
      intro v
      have hmem_pos : eqClausePos φ v ∈ (normBddX φ).clauses := by
        simp only [normBddX, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr ⟨v, Or.inl rfl⟩
      have hmem_neg : eqClauseNeg φ v ∈ (normBddX φ).clauses := by
        simp only [normBddX, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr ⟨v, Or.inr rfl⟩
      obtain ⟨cp, hcp_lt, hcp_eq⟩ := List.mem_iff_getElem.mp hmem_pos
      obtain ⟨cn, hcn_lt, hcn_eq⟩ := List.mem_iff_getElem.mp hmem_neg
      cases hx : x v
      · obtain ⟨j, hj⟩ := hy' ⟨cn, hcn_lt⟩
        have htr : ∀ a b : Fin 3 → (Fin (normBddX φ).numX ⊕ Fin (normBddX φ).numY) × Bool,
            a = b → Sum.elim x y' (a j).1 = (a j).2 → Sum.elim x y' (b j).1 = (b j).2 := by
          rintro _ _ rfl h; exact h
        have hj' := htr _ _ hcn_eq hj
        fin_cases j
        · simp [eqClauseNeg, hx] at hj'
        · simpa [eqClauseNeg] using hj'
        · simpa [eqClauseNeg] using hj'
      · obtain ⟨j, hj⟩ := hy' ⟨cp, hcp_lt⟩
        have htr : ∀ a b : Fin 3 → (Fin (normBddX φ).numX ⊕ Fin (normBddX φ).numY) × Bool,
            a = b → Sum.elim x y' (a j).1 = (a j).2 → Sum.elim x y' (b j).1 = (b j).2 := by
          rintro _ _ rfl h; exact h
        have hj' := htr _ _ hcp_eq hj
        fin_cases j
        · simp [eqClausePos, hx] at hj'
        · simpa [eqClausePos] using hj'
        · simpa [eqClausePos] using hj'
    refine ⟨fun u => y' ⟨u.val, by omega⟩, fun c => ?_⟩
    have hmem : liftClause φ φ.clauses[c] ∈ (normBddX φ).clauses := by
      simp only [normBddX, List.mem_append, List.mem_map]
      exact Or.inl ⟨φ.clauses[c], List.getElem_mem c.isLt, rfl⟩
    obtain ⟨c', hc'_lt, hc'_eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨j, hj⟩ := hy' ⟨c', hc'_lt⟩
    refine ⟨j, ?_⟩
    have htr : ∀ a b : Fin 3 → (Fin (normBddX φ).numX ⊕ Fin (normBddX φ).numY) × Bool,
        a = b → Sum.elim x y' (a j).1 = (a j).2 → Sum.elim x y' (b j).1 = (b j).2 := by
      rintro _ _ rfl h; exact h
    have hj' := htr _ _ hc'_eq hj
    unfold liftClause at hj'
    rcases hlit : φ.clauses[c] j with ⟨vx | vy, pol⟩
    · simp only [hlit, Sum.elim_inr] at hj'
      rw [hcopy vx] at hj'; simpa [hlit] using hj'
    · simp only [hlit, Sum.elim_inr] at hj'
      simpa [hlit] using hj'
  · rintro ⟨y, hy⟩
    let y' : Fin (φ.numY + φ.numX + 1) → Bool := fun u =>
      if h1 : u.val < φ.numY then y ⟨u.val, h1⟩
      else if h2 : u.val < φ.numY + φ.numX then x ⟨u.val - φ.numY, by omega⟩
      else false
    refine ⟨y', fun c => ?_⟩
    have hmem : (normBddX φ).clauses[c] ∈ (normBddX φ).clauses := List.getElem_mem c.isLt
    change (normBddX φ).clauses[c] ∈ _ at hmem
    simp only [normBddX, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨cl, hcl, heq⟩ | ⟨v, heq | heq⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
      obtain ⟨j, hj⟩ := hy ⟨i, hi⟩
      refine ⟨j, ?_⟩
      change Sum.elim x y' ((normBddX φ).clauses[c] j).1 = ((normBddX φ).clauses[c] j).2
      change liftClause φ φ.clauses[i] = (normBddX φ).clauses[c] at heq
      rw [← heq]; unfold liftClause
      rcases hlit : φ.clauses[i] j with ⟨vx | vy, pol⟩
      · simp only [Sum.elim_inr]
        have : y' ⟨φ.numY + vx.val, by omega⟩ = x vx := by
          simp only [y', show ¬ (φ.numY + vx.val < φ.numY) by omega, ↓reduceDIte,
            show φ.numY + vx.val < φ.numY + φ.numX by omega, Nat.add_sub_cancel_left]
        rw [this]; simpa [hlit] using hj
      · simp only [Sum.elim_inr]
        have : y' ⟨vy.val, by omega⟩ = y vy := by simp only [y', vy.isLt, ↓reduceDIte]
        rw [this]; simpa [hlit] using hj
    · change ∃ j, Sum.elim x y' ((normBddX φ).clauses[c] j).1 = ((normBddX φ).clauses[c] j).2
      change (normBddX φ).clauses[c] = eqClausePos φ v at heq
      rw [heq]
      cases hx : x v
      · exact ⟨0, by simp [eqClausePos, hx]⟩
      · refine ⟨1, ?_⟩
        simp only [eqClausePos, Sum.elim_inr, y', show ¬ (φ.numY + v.val < φ.numY) by omega,
          ↓reduceDIte, show φ.numY + v.val < φ.numY + φ.numX by omega, Nat.add_sub_cancel_left]
        exact hx
    · change ∃ j, Sum.elim x y' ((normBddX φ).clauses[c] j).1 = ((normBddX φ).clauses[c] j).2
      change (normBddX φ).clauses[c] = eqClauseNeg φ v at heq
      rw [heq]
      cases hx : x v
      · refine ⟨1, ?_⟩
        simp only [eqClauseNeg, Sum.elim_inr, y', show ¬ (φ.numY + v.val < φ.numY) by omega,
          ↓reduceDIte, show φ.numY + v.val < φ.numY + φ.numX by omega, Nat.add_sub_cancel_left]
        exact hx
      · exact ⟨0, by simp [eqClauseNeg, hx]⟩

theorem normBddX_forallExists (φ : QFormula) :
    (normBddX φ).ForallExists ↔ φ.ForallExists := by
  constructor <;> intro h x
  · exact (normBddX_holds_iff φ x).mp (h x)
  · exact (normBddX_holds_iff φ x).mpr (h x)

theorem normBddX_satisfiable (φ : QFormula) :
    (normBddX φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨x, y', hy'⟩
    obtain ⟨y, hy⟩ := (normBddX_holds_iff φ x).mp ⟨y', hy'⟩
    exact ⟨x, y, hy⟩
  · rintro ⟨x, y, hy⟩
    obtain ⟨y', hy'⟩ := (normBddX_holds_iff φ x).mpr ⟨y, hy⟩
    exact ⟨x, y', hy'⟩

private theorem flatMap_pair_getElem {α : Type*} :
    ∀ (n k : ℕ) (f g : Fin n → α) (hk : k < 2 * n),
      ((List.finRange n).flatMap fun u => [f u, g u])[k]'(by
        simp [List.length_flatMap, List.map_const']; omega) =
      if k % 2 = 0 then f ⟨k / 2, by omega⟩ else g ⟨k / 2, by omega⟩
  | 0, _, _, _, hk => by omega
  | m + 1, 0, f, g, _ => by simp [List.finRange_succ]
  | m + 1, 1, f, g, _ => by simp [List.finRange_succ]
  | m + 1, k'' + 2, f, g, hk => by
    have hlen : ((List.finRange (m + 1)).flatMap fun u => [f u, g u]).length = 2 * (m + 1) := by
      simp [List.length_flatMap, List.map_const']; omega
    have hstep : ((List.finRange (m + 1)).flatMap fun u => [f u, g u]) =
        f 0 :: g 0 :: ((List.finRange m).flatMap fun u => [f u.succ, g u.succ]) := by
      simp [List.finRange_succ, List.flatMap_map]
    have hget : ((List.finRange (m + 1)).flatMap fun u => [f u, g u])[k'' + 2]'(by omega) =
        ((List.finRange m).flatMap fun u => [f u.succ, g u.succ])[k'']'(by
          simp [List.length_flatMap, List.map_const']; omega) := by
      simp [hstep]
    rw [hget, flatMap_pair_getElem m k'' (fun u => f u.succ) (fun u => g u.succ) (by omega)]
    have hmod : (k'' + 2) % 2 = k'' % 2 := by omega
    have hdiv : (k'' + 2) / 2 = k'' / 2 + 1 := by omega
    simp only [hmod]
    split_ifs <;> congr 1 <;> apply Fin.ext <;> simp [Fin.succ, hdiv]

/-- Every universal literal `(x_v, pol)` occurs at most once (in fact exactly once) in `normBddX φ`. -/
theorem normBddX_xOccs_length_le_one (φ : QFormula) (v : Fin (normBddX φ).numX) (pol : Bool) :
    (qLitOccs (normBddX φ) (Sum.inl v) pol).length ≤ 1 := by
  have hnd : (qLitOccs (normBddX φ) (Sum.inl v) pol).Nodup := nodup_qLitOccs _ _ _
  have hchar : ∀ (c : Fin (normBddX φ).clauses.length) (j : Fin 3),
      (c, j) ∈ qLitOccs (normBddX φ) (Sum.inl v) pol →
      c.val = φ.clauses.length + 2 * v.val + (if pol then 1 else 0) ∧ j = 0 := by
    intro c j hp
    rw [mem_qLitOccs] at hp
    have hlen := normBddX_clauses_length φ
    by_cases hlt : c.val < φ.clauses.length
    · have hcl : (normBddX φ).clauses[c.val] = liftClause φ φ.clauses[c.val] := by
        show (φ.clauses.map (liftClause φ) ++ _)[c.val]'c.isLt = _
        rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      have hp' : (normBddX φ).clauses[c.val] j = (Sum.inl v, pol) := hp
      rw [hcl] at hp'; unfold liftClause at hp'
      rcases hlit : φ.clauses[c.val] j with ⟨vx | vy, b⟩ <;> simp [hlit] at hp'
    · have hge : φ.clauses.length ≤ c.val := Nat.le_of_not_lt hlt
      set idx := c.val - φ.clauses.length with hidx_def
      have hidx_lt : idx < 2 * φ.numX := by omega
      have hget : (normBddX φ).clauses[c.val] =
          ((List.finRange φ.numX).flatMap fun u => [eqClausePos φ u, eqClauseNeg φ u])[idx]'(by
            simp [List.length_flatMap, List.map_const']; omega) := by
        show (φ.clauses.map (liftClause φ) ++ _)[c.val]'c.isLt = _
        rw [List.getElem_append_right (by simp [hge])]
        congr 1; simp [hidx_def]
      have hcl := hget.trans (flatMap_pair_getElem φ.numX idx (eqClausePos φ) (eqClauseNeg φ) hidx_lt)
      have hp' : (normBddX φ).clauses[c.val] j = (Sum.inl v, pol) := hp
      rw [hcl] at hp'
      by_cases heven : idx % 2 = 0
      · simp only [heven, ↓reduceIte] at hp'
        fin_cases j
        · simp only [eqClausePos, Prod.mk.injEq, Sum.inl.injEq] at hp'
          obtain ⟨hv, hpol⟩ := hp'
          subst hpol
          have hv_val : idx / 2 = v.val := congrArg Fin.val hv
          exact ⟨by simp; omega, rfl⟩
        · simp [eqClausePos] at hp'
        · simp [eqClausePos] at hp'
      · simp only [heven, ↓reduceIte] at hp'
        fin_cases j
        · simp only [eqClauseNeg, Prod.mk.injEq, Sum.inl.injEq] at hp'
          obtain ⟨hv, hpol⟩ := hp'
          subst hpol
          have hv_val : idx / 2 = v.val := congrArg Fin.val hv
          exact ⟨by simp; omega, rfl⟩
        · simp [eqClauseNeg] at hp'
        · simp [eqClauseNeg] at hp'
  have huniq : ∀ p q : Fin (normBddX φ).clauses.length × Fin 3,
      p ∈ qLitOccs (normBddX φ) (Sum.inl v) pol →
      q ∈ qLitOccs (normBddX φ) (Sum.inl v) pol → p = q := by
    rintro ⟨cp, jp⟩ ⟨cq, jq⟩ hp hq
    obtain ⟨hp1, hp2⟩ := hchar cp jp hp
    obtain ⟨hq1, hq2⟩ := hchar cq jq hq
    exact Prod.ext (Fin.ext (hp1.trans hq1.symm)) (hp2.trans hq2.symm)
  cases hl : qLitOccs (normBddX φ) (Sum.inl v) pol with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [hl] at hnd
      have ha : a ∈ qLitOccs (normBddX φ) (Sum.inl v) pol := by rw [hl]; simp
      have hb : b ∈ qLitOccs (normBddX φ) (Sum.inl v) pol := by rw [hl]; simp
      have hab : a = b := huniq a b ha hb
      rw [List.nodup_cons] at hnd
      exact absurd (hab ▸ List.mem_cons_self) hnd.1

/-! ## Section 2: Bounded-Degree Graph, Preferences, and Rank Lemmas -/

/-- Computable enumerated list of all real vertices (`YVarV φ ⊕ QClauseV φ`), matching
the exact traversal order `(y, idx, false/true)` then `(c, w0/w1/w2/d/b/c)`. -/
def allQRealList (φ : QFormula) : List (QRealV φ) :=
  ((List.finRange φ.numY).flatMap fun v =>
    (List.finRange (yVarLen φ v)).flatMap fun idx =>
      ([Sum.inl ⟨v, (idx, false)⟩, Sum.inl ⟨v, (idx, true)⟩] : List (QRealV φ))) ++
  ((List.finRange φ.clauses.length).flatMap fun c =>
    ([Sum.inr (c, .w 0), Sum.inr (c, .w 1), Sum.inr (c, .w 2),
      Sum.inr (c, .d), Sum.inr (c, .b), Sum.inr (c, .c)] : List (QRealV φ)))

private theorem allQRealList_nodup (φ : QFormula) : (allQRealList φ).Nodup := by
  unfold allQRealList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun idx _ => by simp, ?_⟩
      exact (List.nodup_finRange _).imp fun {a b} hab x hx hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with h | h <;>
          simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
            Bool.false_eq_true, Bool.true_eq_false, and_false, true_and] at h
        · exact hab h.1
        · exact hab h.1
    · exact (List.nodup_finRange _).imp fun {a b} hab x hx hy => by
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.not_mem_nil, or_false] at hx hy
        obtain ⟨ia, hxa⟩ := hx; obtain ⟨ib, hyb⟩ := hy
        rcases hxa with rfl | rfl <;> rcases hyb with h | h <;>
          simp only [Sum.inl.injEq, Sigma.mk.inj_iff] at h <;>
          exact hab h.1
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp, ?_⟩
    exact (List.nodup_finRange _).imp fun {a b} hab x hx hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with h | h | h | h | h | h <;>
        simp only [Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h <;>
        exact hab h.1
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    obtain ⟨v, idx, h1 | h1⟩ := hx <;>
      obtain ⟨c, h2 | h2 | h2 | h2 | h2 | h2⟩ := hy <;>
      rw [h1] at h2 <;> simp at h2

private theorem mem_allQRealList (φ : QFormula) (r : QRealV φ) : r ∈ allQRealList φ := by
  unfold allQRealList; rw [List.mem_append]
  rcases r with ⟨v, idx, b⟩ | ⟨c, cn⟩
  · left; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    cases b
    · exact ⟨v, idx, Or.inl rfl⟩
    · exact ⟨v, idx, Or.inr rfl⟩
  · right; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨c, ?_⟩
    cases cn with
    | w s => fin_cases s <;> simp
    | d => simp
    | b => simp
    | c => simp

/-- Number of real vertices (and auxiliary ring cells). -/
abbrev qRingLen (φ : QFormula) : ℕ := (allQRealList φ).length

theorem qRingLen_eq_card (φ : QFormula) : qRingLen φ = Fintype.card (QRealV φ) := by
  have h1 : (allQRealList φ).toFinset = Finset.univ := by
    ext r; simp [mem_allQRealList]
  have h2 := List.toFinset_card_of_nodup (allQRealList_nodup φ)
  rw [h1, Finset.card_univ] at h2
  exact h2.symm

theorem four_le_qRingLen_of_numY_pos {φ : QFormula} (hpos : 0 < φ.numY) :
    4 ≤ qRingLen φ := by
  rw [qRingLen_eq_card]
  have h1 : Fintype.card (YVarV φ) ≤ Fintype.card (QRealV φ) := by
    simp [QRealV]
  have h2 : Fintype.card (YVarV φ) = ∑ v : Fin φ.numY, yVarLen φ v * 2 := by
    simp [YVarV, Fintype.card_sigma, Fintype.card_fin]
  have h3 : 4 ≤ ∑ v : Fin φ.numY, yVarLen φ v * 2 := by
    let v0 : Fin φ.numY := ⟨0, hpos⟩
    have hv0 : yVarLen φ v0 * 2 ≤ ∑ v : Fin φ.numY, yVarLen φ v * 2 :=
      Finset.single_le_sum (f := fun v => yVarLen φ v * 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0)
    have hlen : 2 ≤ yVarLen φ v0 := two_le_yVarLen φ v0
    omega
  omega

/-- Ring index of a real vertex. -/
def qRingOfReal (φ : QFormula) (r : QRealV φ) : Fin (qRingLen φ) :=
  letI : BEq (QRealV φ) := instBEqOfDecidableEq
  ⟨(allQRealList φ).idxOf r, List.idxOf_lt_length_iff.mpr (mem_allQRealList φ r)⟩

/-- Real vertex at ring index `j`. -/
def qRealOfRing (φ : QFormula) (j : Fin (qRingLen φ)) : QRealV φ :=
  (allQRealList φ)[j.val]'j.isLt

private theorem qRealOfRing_qRingOfReal (φ : QFormula) (r : QRealV φ) :
    qRealOfRing φ (qRingOfReal φ r) = r := by
  letI : BEq (QRealV φ) := instBEqOfDecidableEq
  simp [qRealOfRing, qRingOfReal]

private theorem qRingOfReal_qRealOfRing (φ : QFormula) (j : Fin (qRingLen φ)) :
    qRingOfReal φ (qRealOfRing φ j) = j := by
  letI : BEq (QRealV φ) := instBEqOfDecidableEq
  apply Fin.ext
  have hnd := allQRealList_nodup φ
  have hget : (allQRealList φ)[((allQRealList φ).idxOf (allQRealList φ)[j.val])]'(
      List.idxOf_lt_length_iff.mpr (List.getElem_mem j.isLt)) = (allQRealList φ)[j.val] :=
    List.getElem_idxOf _
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

private theorem qRingOfReal_inj (φ : QFormula) : Function.Injective (qRingOfReal φ) :=
  Function.LeftInverse.injective (qRealOfRing_qRingOfReal φ)

private theorem qRealOfRing_inj (φ : QFormula) : Function.Injective (qRealOfRing φ) :=
  Function.LeftInverse.injective (qRingOfReal_qRealOfRing φ)

/-- Next ring index `(j + 1) mod qRingLen`. -/
def qRingNext (φ : QFormula) (j : Fin (qRingLen φ)) : Fin (qRingLen φ) :=
  ⟨(j.val + 1) % qRingLen φ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Previous ring index `(j + qRingLen - 1) mod qRingLen`. -/
def qRingPrev (φ : QFormula) (j : Fin (qRingLen φ)) : Fin (qRingLen φ) :=
  ⟨(j.val + qRingLen φ - 1) % qRingLen φ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

private theorem qRingPrev_qRingNext {φ : QFormula} (h4 : 4 ≤ qRingLen φ) (j : Fin (qRingLen φ)) :
    qRingPrev φ (qRingNext φ j) = j := by
  apply Fin.ext; simp only [qRingPrev, qRingNext]
  by_cases hlast : j.val + 1 = qRingLen φ
  · rw [hlast, Nat.mod_self]; simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : j.val + 1 < qRingLen φ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : j.val + 1 + qRingLen φ - 1 = j.val + qRingLen φ := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem qRingNext_qRingPrev {φ : QFormula} (h4 : 4 ≤ qRingLen φ) (j : Fin (qRingLen φ)) :
    qRingNext φ (qRingPrev φ j) = j := by
  apply Fin.ext; simp only [qRingNext, qRingPrev]
  by_cases hz : j.val = 0
  · rw [hz, Nat.zero_add]
    have hlt : qRingLen φ - 1 < qRingLen φ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : qRingLen φ - 1 + 1 = qRingLen φ := by omega
    rw [heq, Nat.mod_self]
  · have heq : j.val + qRingLen φ - 1 = (j.val - 1) + qRingLen φ := by omega
    rw [heq, Nat.add_mod_right]
    have hlt : j.val - 1 < qRingLen φ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq2 : j.val - 1 + 1 = j.val := by omega
    rw [heq2, Nat.mod_eq_of_lt j.isLt]

private theorem qRingNext_ne {φ : QFormula} (h4 : 4 ≤ qRingLen φ) (j : Fin (qRingLen φ)) :
    qRingNext φ j ≠ j := by
  intro heq; have hval := congrArg Fin.val heq
  simp only [qRingNext] at hval
  by_cases hlast : j.val + 1 = qRingLen φ
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

private theorem qRingPrev_ne {φ : QFormula} (h4 : 4 ≤ qRingLen φ) (j : Fin (qRingLen φ)) :
    qRingPrev φ j ≠ j := by
  intro heq
  have h := congrArg (qRingNext φ) heq
  rw [qRingNext_qRingPrev h4] at h
  exact qRingNext_ne h4 j h.symm

/-- Non-pad vertices: universal pins, auxiliary ring cells, and real vertices (`Y ⊕ C`). -/
abbrev NonPadPi2 (φ : QFormula) := PinV φ ⊕ (Fin (qRingLen φ) × Fin 4) ⊕ QRealV φ

/-- Full vertex type of the bounded-degree `Π₂ᵖ` reduction. -/
abbrev DegPi2V (φ : QFormula) (k : ℕ) := NonPadPi2 φ ⊕ (NonPadPi2 φ × LocalPad k)

abbrev mkPi2Pin {φ : QFormula} {k : ℕ} (v : Fin φ.numX) (nd : PinNode) : DegPi2V φ k :=
  Sum.inl (Sum.inl (v, nd))
abbrev mkPi2Cln {φ : QFormula} {k : ℕ} (j : Fin (qRingLen φ)) (i : Fin 4) : DegPi2V φ k :=
  Sum.inl (Sum.inr (Sum.inl (j, i)))
abbrev mkPi2Real {φ : QFormula} {k : ℕ} (r : QRealV φ) : DegPi2V φ k :=
  Sum.inl (Sum.inr (Sum.inr r))
abbrev mkPi2Pad {φ : QFormula} {k : ℕ} (u : NonPadPi2 φ) (p : LocalPad k) : DegPi2V φ k :=
  Sum.inr (u, p)

/-- Pad indices attached to each non-pad vertex `u : NonPadPi2 φ`. -/
def ownerAttachedPi2 (φ : QFormula) (k : ℕ) : NonPadPi2 φ → List (LocalPad k)
  | Sum.inl (_, .p) => p2Idx k
  | Sum.inl (_, .t) => p0Idx k ++ p1Idx k
  | Sum.inl (_, .f) => p0Idx k ++ p1Idx k
  | Sum.inr (Sum.inl (_, 3)) => p0Idx k ++ p2Idx k
  | Sum.inr (Sum.inl (_, _)) => p0Idx k ++ p1Idx k ++ p2Idx k
  | Sum.inr (Sum.inr _) => pbIdx k ++ p0Idx k ++ p1Idx k ++ p2Idx k

/-- Embed a block of pad indices into `u`'s private pad pool. -/
def privPi2 {φ : QFormula} {k : ℕ} (u : NonPadPi2 φ) (ls : List (LocalPad k)) :
    List (DegPi2V φ k) :=
  ls.map (mkPi2Pad u)

/-- Port vertex in `DegPi2V φ k` for clause slot `(c, j)`. -/
def degPi2Port (φ : QFormula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3) : DegPi2V φ k :=
  match h : φ.clauses[c] j with
  | (Sum.inl vx, true) => mkPi2Pin vx .t
  | (Sum.inl vx, false) => mkPi2Pin vx .f
  | (Sum.inr vy, pol) => mkPi2Real (Sum.inl (yPortOf φ c j vy pol h))

/-- Clause vertices `w_{c,j}` where universal literal `(x_v, pol)` occurs. -/
def degPi2XOccW (φ : QFormula) (k : ℕ) (v : Fin φ.numX) (pol : Bool) : List (DegPi2V φ k) :=
  (qLitOccs φ (Sum.inl v) pol).map fun o => mkPi2Real (Sum.inr (o.1, .w o.2))

/-- Optional clause vertex `w_{c,j}` assigned to existential cycle vertex `x : YVarV φ`. -/
def degPi2YOccW (φ : QFormula) (k : ℕ) (x : YVarV φ) : List (DegPi2V φ k) :=
  match yOccOf φ x with
  | none => []
  | some (c, j) => [mkPi2Real (Sum.inr (c, .w j))]

/-- Real-core preference block of `r : QRealV φ` with private `p0Idx`/`p1Idx` spacers. -/
def realCorePi2 (φ : QFormula) (k : ℕ) (r : QRealV φ) : List (DegPi2V φ k) :=
  let u : NonPadPi2 φ := Sum.inr (Sum.inr r)
  match r with
  | Sum.inl ⟨v, i, true⟩ =>
      [mkPi2Real (Sum.inl ⟨v, i, false⟩)] ++ privPi2 u (p0Idx k) ++
      degPi2YOccW φ k ⟨v, i, true⟩ ++ privPi2 u (p1Idx k) ++
      [mkPi2Real (Sum.inl ⟨v, cycPrev (two_le_yVarLen φ v) i, false⟩)]
  | Sum.inl ⟨v, i, false⟩ =>
      [mkPi2Real (Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩)] ++ privPi2 u (p0Idx k) ++
      degPi2YOccW φ k ⟨v, i, false⟩ ++ privPi2 u (p1Idx k) ++
      [mkPi2Real (Sum.inl ⟨v, i, true⟩)]
  | Sum.inr (c, .w j) =>
      [mkPi2Real (Sum.inr (c, .w (j + 1))), mkPi2Real (Sum.inr (c, .w (j + 2)))] ++
      privPi2 u (p0Idx k) ++ [degPi2Port φ k c j] ++ privPi2 u (p1Idx k) ++
      [mkPi2Real (Sum.inr (c, .d))]
  | Sum.inr (c, .d) =>
      [mkPi2Real (Sum.inr (c, .w 0)), mkPi2Real (Sum.inr (c, .w 1)),
       mkPi2Real (Sum.inr (c, .w 2))] ++
      privPi2 u (p0Idx k) ++ [mkPi2Real (Sum.inr (c, .b))] ++ privPi2 u (p1Idx k) ++
      [mkPi2Real (Sum.inr (c, .c))]
  | Sum.inr (c, .b) =>
      [mkPi2Real (Sum.inr (c, .c))] ++ privPi2 u (p0Idx k) ++
      [mkPi2Real (Sum.inr (c, .d))] ++ privPi2 u (p1Idx k)
  | Sum.inr (c, .c) =>
      [mkPi2Real (Sum.inr (c, .d))] ++ privPi2 u (p0Idx k) ++
      [mkPi2Real (Sum.inr (c, .b))] ++ privPi2 u (p1Idx k)

/-- Bounded-degree preference lists for every vertex of `DegPi2V φ k`. -/
def degPi2Pref (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : DegPi2V φ k → List (DegPi2V φ k)
  | Sum.inr (u, p) =>
      (padNeigh k hk p).map (mkPi2Pad u) ++
      (if p ∈ ownerAttachedPi2 φ k u then [Sum.inl u] else [])
  | Sum.inl (Sum.inl (v, .p)) =>
      let u : NonPadPi2 φ := Sum.inl (v, .p)
      [mkPi2Pin v .t, mkPi2Pin v .f] ++ privPi2 u (p2Idx k)
  | Sum.inl (Sum.inl (v, .t)) =>
      let u : NonPadPi2 φ := Sum.inl (v, .t)
      [mkPi2Pin v .p] ++ privPi2 u (p0Idx k) ++ degPi2XOccW φ k v true ++ privPi2 u (p1Idx k)
  | Sum.inl (Sum.inl (v, .f)) =>
      let u : NonPadPi2 φ := Sum.inl (v, .f)
      [mkPi2Pin v .p] ++ privPi2 u (p0Idx k) ++ degPi2XOccW φ k v false ++ privPi2 u (p1Idx k)
  | Sum.inl (Sum.inr (Sum.inl (j, i))) =>
      let u : NonPadPi2 φ := Sum.inr (Sum.inl (j, i))
      match i with
      | 0 => [mkPi2Cln j 1, mkPi2Cln j 2] ++ privPi2 u (p0Idx k) ++ [mkPi2Cln j 3] ++
             privPi2 u (p1Idx k) ++ [mkPi2Real (qRealOfRing φ j), mkPi2Cln (qRingNext φ j) 1] ++
             privPi2 u (p2Idx k)
      | 1 => [mkPi2Cln j 2] ++ privPi2 u (p0Idx k) ++
             [mkPi2Real (qRealOfRing φ j), mkPi2Cln (qRingPrev φ j) 0] ++
             privPi2 u (p1Idx k) ++ [mkPi2Cln j 0] ++ privPi2 u (p2Idx k)
      | 2 => [mkPi2Cln j 3] ++ privPi2 u (p0Idx k) ++ [mkPi2Cln j 0] ++
             privPi2 u (p1Idx k) ++ [mkPi2Cln j 1] ++ privPi2 u (p2Idx k)
      | 3 => [mkPi2Cln j 0] ++ privPi2 u (p0Idx k) ++ [mkPi2Cln j 2] ++ privPi2 u (p2Idx k)
  | Sum.inl (Sum.inr (Sum.inr r)) =>
      let u : NonPadPi2 φ := Sum.inr (Sum.inr r)
      let j := qRingOfReal φ r
      [mkPi2Cln j 0] ++ privPi2 u (pbIdx k) ++ realCorePi2 φ k r ++
      [mkPi2Cln j 1] ++ privPi2 u (p2Idx k)

/-- Exact vertex count of `DegPi2V φ k`. -/
theorem card_DegPi2V_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegPi2V φ k) =
      (4 * k - 1) * (3 * φ.numX + 5 * (Fintype.card (YVarV φ) + Fintype.card (QClauseV φ))) := by
  have hpad : Fintype.card (LocalPad k) = 4 * k - 2 := by
    simp [LocalPad, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hnp : Fintype.card (NonPadPi2 φ) =
      3 * φ.numX + 5 * (Fintype.card (YVarV φ) + Fintype.card (QClauseV φ)) := by
    simp only [NonPadPi2, PinV, QRealV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      card_PinNode, qRingLen_eq_card]
    omega
  have hsum : Fintype.card (DegPi2V φ k) =
      Fintype.card (NonPadPi2 φ) + Fintype.card (NonPadPi2 φ) * Fintype.card (LocalPad k) := by
    simp [DegPi2V, Fintype.card_sum, Fintype.card_prod]
  rw [hsum, hpad, hnp]
  have h1 : ∀ a b : ℕ, 1 ≤ b → a + a * (b - 1) = b * a := by
    intro a b hb
    calc a + a * (b - 1) = a * 1 + a * (b - 1) := by rw [Nat.mul_one]
      _ = a * (1 + (b - 1)) := by rw [← Nat.mul_add]
      _ = a * b := by congr 1; omega
      _ = b * a := Nat.mul_comm _ _
  have h4k : 4 * k - 2 = (4 * k - 1) - 1 := by omega
  rw [h4k]; exact h1 _ (4 * k - 1) (by omega)

private theorem getElem_idxOf_beq {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : l.idxOf a < l.length) : l[l.idxOf a]'h = a := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    by_cases hba : (b == a) = true
    · have h0 : (b :: t).idxOf a = 0 := by simp [List.idxOf_cons, hba]
      simp [beq_iff_eq.mp hba]
    · have hf : (b == a) = false := Bool.eq_false_iff.mpr hba
      have hs : (b :: t).idxOf a = t.idxOf a + 1 := by simp [List.idxOf_cons, hf]
      have h' : t.idxOf a < t.length := by rw [hs, List.length_cons] at h; omega
      simp only [hs, List.getElem_cons_succ]
      exact ih h'

private theorem yOccOf_yPortOf (φ : QFormula) (c : Fin φ.clauses.length) (j : Fin 3)
    (v : Fin φ.numY) (pol : Bool) (h : φ.clauses[c] j = (Sum.inr v, pol)) :
    yOccOf φ (yPortOf φ c j v pol h) = some (c, j) := by
  unfold yOccOf yPortOf; dsimp only
  have hmem : (c, j) ∈ qLitOccs φ (Sum.inr v) pol := (mem_qLitOccs φ (Sum.inr v) pol (c, j)).mpr h
  have hlt : (qLitOccs φ (Sum.inr v) pol).idxOf (c, j) < (qLitOccs φ (Sum.inr v) pol).length :=
    List.idxOf_lt_length_iff.mpr hmem
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some (getElem_idxOf_beq hlt)

private theorem yOccOf_eq_some_iff (φ : QFormula) {x : YVarV φ} {c : Fin φ.clauses.length}
    {j : Fin 3} :
    yOccOf φ x = some (c, j) ↔
      ∃ h : φ.clauses[c] j = (Sum.inr x.1, x.2.2), yPortOf φ c j x.1 x.2.2 h = x := by
  constructor
  · intro h
    unfold yOccOf at h
    rcases hlt : (qLitOccs φ (Sum.inr x.1) x.2.2).length with _ | _
    · rw [List.getElem?_eq_none (by omega)] at h; cases h
    · have hxlt : x.2.1.val < (qLitOccs φ (Sum.inr x.1) x.2.2).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
      rw [List.getElem?_eq_getElem hxlt] at h
      have hget : (qLitOccs φ (Sum.inr x.1) x.2.2)[x.2.1.val]'hxlt = (c, j) := Option.some.inj h
      have hmem : (c, j) ∈ qLitOccs φ (Sum.inr x.1) x.2.2 := hget ▸ List.getElem_mem hxlt
      have hcl : φ.clauses[c] j = (Sum.inr x.1, x.2.2) := (mem_qLitOccs _ _ _ _).mp hmem
      refine ⟨hcl, ?_⟩
      unfold yPortOf; dsimp only
      have hidx : (qLitOccs φ (Sum.inr x.1) x.2.2).idxOf (c, j) = x.2.1.val := by
        rw [← hget]
        have hnd := nodup_qLitOccs φ (Sum.inr x.1) x.2.2
        have hlt2 := List.idxOf_lt_length_iff.mpr (List.getElem_mem hxlt)
        exact (List.Nodup.getElem_inj_iff hnd).mp (getElem_idxOf_beq hlt2)
      rcases x with ⟨v, i, pol⟩
      dsimp only at hidx ⊢
      congr 1; exact Prod.ext (Fin.ext hidx) rfl
  · rintro ⟨hcl, hEq⟩; rw [← hEq]; exact yOccOf_yPortOf φ c j x.1 x.2.2 hcl

private theorem length_privPi2 {φ : QFormula} {k : ℕ} (u : NonPadPi2 φ) (ls : List (LocalPad k)) :
    (privPi2 u ls).length = ls.length := List.length_map _

/-- Degree bound on every preference list when every universal literal occurs at most once. -/
theorem degPi2Pref_length_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (hx1 : ∀ v pol, (qLitOccs φ (Sum.inl v) pol).length ≤ 1) (x : DegPi2V φ k) :
    (degPi2Pref φ hk x).length ≤ 4 * k + 3 := by
  have hpb := length_pbIdx hk; have hp0 := length_p0Idx hk
  have hp1 := length_p1Idx hk; have hp2 := length_p2Idx hk
  have hyLen : ∀ yv : YVarV φ, (degPi2YOccW φ k yv).length ≤ 1 := by
    intro yv; unfold degPi2YOccW; cases yOccOf φ yv <;> simp
  rcases x with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · cases nd <;> simp only [degPi2Pref, degPi2XOccW, List.length_append, List.length_cons,
      List.length_nil, length_privPi2, List.length_map, hp0, hp1, hp2]
    · omega
    · have := hx1 v true; omega
    · have := hx1 v false; omega
  · fin_cases i <;> simp only [degPi2Pref, List.length_append, List.length_cons, List.length_nil,
      length_privPi2, hp0, hp1, hp2] <;> omega
  · rcases r with ⟨v, idx, b⟩ | ⟨c, cn⟩
    · cases b <;>
        simp only [degPi2Pref, realCorePi2, List.length_append, List.length_cons, List.length_nil,
          length_privPi2, hpb, hp0, hp1, hp2]
      · have := hyLen ⟨v, idx, false⟩; omega
      · have := hyLen ⟨v, idx, true⟩; omega
    · cases cn <;> simp only [degPi2Pref, realCorePi2, List.length_append, List.length_cons,
        List.length_nil, length_privPi2, hpb, hp0, hp1, hp2] <;> omega
  · simp only [degPi2Pref, List.length_append, List.length_map, length_padNeigh hk p]
    split_ifs <;> simp <;> omega

private theorem mem_privPi2 {φ : QFormula} {k : ℕ} {u : NonPadPi2 φ} {ls : List (LocalPad k)}
    {x : DegPi2V φ k} : x ∈ privPi2 u ls ↔ ∃ p ∈ ls, x = mkPi2Pad u p := by
  simp only [privPi2, List.mem_map, eq_comm]

private theorem not_inl_mem_privPi2 {φ : QFormula} {k : ℕ} (u v : NonPadPi2 φ)
    (ls : List (LocalPad k)) : (Sum.inl v : DegPi2V φ k) ∉ privPi2 u ls := by
  rw [mem_privPi2]; rintro ⟨_, _, h⟩; cases h

private theorem nodup_privPi2 {φ : QFormula} {k : ℕ} (u : NonPadPi2 φ) {ls : List (LocalPad k)}
    (h : ls.Nodup) : (privPi2 u ls).Nodup :=
  h.map fun _ _ heq => (Prod.mk.inj (Sum.inr.inj heq)).2

private theorem disjoint_privPi2 {φ : QFormula} {k : ℕ} (u : NonPadPi2 φ)
    {l₁ l₂ : List (LocalPad k)} (h : l₁.Disjoint l₂) :
    (privPi2 u l₁).Disjoint (privPi2 u l₂) := by
  intro x hx₁ hx₂
  rw [mem_privPi2] at hx₁ hx₂
  obtain ⟨p₁, hp₁, rfl⟩ := hx₁; obtain ⟨p₂, hp₂, heq⟩ := hx₂
  have := (Prod.mk.inj (Sum.inr.inj heq)).2
  exact h hp₁ (this ▸ hp₂)

private theorem pad_blocks_nodup_disj (k : ℕ) :
    (pbIdx k).Nodup ∧ (p0Idx k).Nodup ∧ (p1Idx k).Nodup ∧ (p2Idx k).Nodup ∧
    (pbIdx k).Disjoint (p0Idx k) ∧ (pbIdx k).Disjoint (p1Idx k) ∧ (pbIdx k).Disjoint (p2Idx k) ∧
    (p0Idx k).Disjoint (p1Idx k) ∧ (p0Idx k).Disjoint (p2Idx k) ∧ (p1Idx k).Disjoint (p2Idx k) := by
  have h := nodup_pb_p0_p1_p2 k
  rw [List.nodup_append, List.nodup_append, List.nodup_append] at h
  obtain ⟨⟨⟨hpb, hp0, d_b0⟩, hp1, d_b0_1⟩, hp2, d_b01_2⟩ := h
  refine ⟨hpb, hp0, hp1, hp2,
    fun x hx hy => d_b0 x hx x hy rfl,
    fun x hx hy => d_b0_1 x (List.mem_append_left _ hx) x hy rfl,
    fun x hx hy => d_b01_2 x (List.mem_append_left _ (List.mem_append_left _ hx)) x hy rfl,
    fun x hx hy => d_b0_1 x (List.mem_append_right _ hx) x hy rfl,
    fun x hx hy => d_b01_2 x (List.mem_append_left _ (List.mem_append_right _ hx)) x hy rfl,
    fun x hx hy => d_b01_2 x (List.mem_append_right _ hx) x hy rfl⟩

private theorem degPi2Port_ne_clause (φ : QFormula) (k : ℕ)
    (c c' : Fin φ.clauses.length) (j : Fin 3) (cn : ClauseNode) :
    degPi2Port φ k c j ≠ mkPi2Real (Sum.inr (c', cn)) := by
  unfold degPi2Port; split <;> simp [mkPi2Pin, mkPi2Real]

private theorem degPi2Pref_irrefl {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    (x : DegPi2V φ k) : x ∉ degPi2Pref φ hk x := by
  rcases x with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · cases nd <;>
      simp [degPi2Pref, degPi2XOccW, not_inl_mem_privPi2, mkPi2Pin, mkPi2Real]
  · fin_cases i <;>
      simp [degPi2Pref, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real]
  · rcases r with ⟨v, idx, b⟩ | ⟨c, cn⟩
    · cases b <;>
        simp [degPi2Pref, realCorePi2, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real] <;>
        (unfold degPi2YOccW; cases yOccOf φ _ <;> simp [mkPi2Real])
    · cases cn with
      | w s =>
        have h1 : s ≠ s + 1 := by fin_cases s <;> decide
        have h2 : s ≠ s + 2 := by fin_cases s <;> decide
        simp [degPi2Pref, realCorePi2, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real, h1, h2,
          Ne.symm (degPi2Port_ne_clause φ k c c s (.w s))]
      | d => simp [degPi2Pref, realCorePi2, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real]
      | b => simp [degPi2Pref, realCorePi2, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real]
      | c => simp [degPi2Pref, realCorePi2, not_inl_mem_privPi2, mkPi2Cln, mkPi2Real]
  · simp only [degPi2Pref, List.mem_append, List.mem_map]
    rintro (⟨q, hq, heq⟩ | h)
    · have hpq : q = p := (Prod.mk.inj (Sum.inr.inj heq)).2
      exact not_mem_padNeigh_self hk p (hpq ▸ hq)
    · split_ifs at h <;> simp at h

private theorem nodup_degPi2XOccW (φ : QFormula) (k : ℕ) (v : Fin φ.numX) (pol : Bool) :
    (degPi2XOccW φ k v pol).Nodup := by
  unfold degPi2XOccW
  refine (nodup_qLitOccs φ (Sum.inl v) pol).map ?_
  rintro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ h
  have h1 := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))
  exact Prod.ext h1.1 (ClauseNode.w.inj h1.2)

private theorem degPi2Pref_nodup {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (x : DegPi2V φ k) : (degPi2Pref φ hk x).Nodup := by
  obtain ⟨hpb, hp0, hp1, hp2, db0, db1, db2, d01, d02, d12⟩ := pad_blocks_nodup_disj k
  have hnp : ∀ (u : NonPadPi2 φ) (l₁ l₂ : List (LocalPad k)),
      l₁.Disjoint l₂ → ∀ a ∈ privPi2 u l₁, ∀ b ∈ privPi2 u l₂, a ≠ b :=
    fun u l₁ l₂ hd a ha b hb h => disjoint_privPi2 u hd ha (h ▸ hb)
  have hpad_ne_inl : ∀ (u v : NonPadPi2 φ) (ls : List (LocalPad k)),
      ∀ a ∈ privPi2 u ls, a ≠ Sum.inl v := by
    intro u v ls a ha h; exact not_inl_mem_privPi2 u v ls (h ▸ ha)
  rcases x with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · cases nd with
    | p =>
      simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true]
      refine ⟨by simp [mkPi2Pin], nodup_privPi2 _ hp2, ?_⟩
      intro a ha b hb; rcases ha with rfl | rfl <;> exact (hpad_ne_inl _ _ _ b hb).symm
    | t =>
      simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.not_mem_nil, List.nodup_nil]
      refine ⟨⟨⟨by simp, nodup_privPi2 _ hp0, fun a ha b hb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
          nodup_degPi2XOccW φ k v true, fun a ha b hb => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases List.mem_map.mp hb with ⟨o, _, rfl⟩
            rcases ha with rfl | ha
            · simp [mkPi2Pin, mkPi2Real]
            · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp1, fun a ha b hb => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (rfl | ha) | ha
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d01 a ha b hb
          · rcases List.mem_map.mp ha with ⟨o, _, rfl⟩
            exact (hpad_ne_inl _ _ _ b hb).symm⟩
    | f =>
      simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.not_mem_nil, List.nodup_nil]
      refine ⟨⟨⟨by simp, nodup_privPi2 _ hp0, fun a ha b hb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
          nodup_degPi2XOccW φ k v false, fun a ha b hb => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases List.mem_map.mp hb with ⟨o, _, rfl⟩
            rcases ha with rfl | ha
            · simp [mkPi2Pin, mkPi2Real]
            · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp1, fun a ha b hb => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (rfl | ha) | ha
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d01 a ha b hb
          · rcases List.mem_map.mp ha with ⟨o, _, rfl⟩
            exact (hpad_ne_inl _ _ _ b hb).symm⟩
  · fin_cases i
    · have hnext : qRingNext φ j ≠ j := qRingNext_ne h4 j
      simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true, true_and, List.mem_append]
      refine ⟨⟨⟨⟨⟨by simp [mkPi2Cln], nodup_privPi2 _ hp0, fun a ha b hb => by
          rcases ha with rfl | rfl <;> exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        fun a ha b hb => by
          subst hb; rcases ha with (rfl | rfl) | ha
          · simp [mkPi2Cln]
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp1, fun a ha b hb => by
          rcases ha with ((rfl | rfl) | ha) | rfl
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d01 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        by simp [mkPi2Real, mkPi2Cln], fun a ha b hb => by
          rcases hb with rfl | rfl
          · rcases ha with (((rfl | rfl) | ha) | rfl) | ha
            · simp [mkPi2Cln, mkPi2Real]
            · simp [mkPi2Cln, mkPi2Real]
            · exact hpad_ne_inl _ _ _ a ha
            · simp [mkPi2Cln, mkPi2Real]
            · exact hpad_ne_inl _ _ _ a ha
          · rcases ha with (((rfl | rfl) | ha) | rfl) | ha
            · simp [mkPi2Cln, hnext.symm]
            · simp [mkPi2Cln]
            · exact hpad_ne_inl _ _ _ a ha
            · simp [mkPi2Cln]
            · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp2, fun a ha b hb => by
          rcases ha with ((((rfl | rfl) | ha) | rfl) | ha) | (rfl | rfl)
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d02 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d12 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩
    · have hprev : qRingPrev φ j ≠ j := qRingPrev_ne h4 j
      simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true, true_and, List.mem_append]
      refine ⟨⟨⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
          subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        by simp [mkPi2Real, mkPi2Cln], fun a ha b hb => by
          rcases hb with rfl | rfl <;> rcases ha with rfl | ha
          · simp [mkPi2Cln, mkPi2Real]
          · exact hpad_ne_inl _ _ _ a ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp1, fun a ha b hb => by
          rcases ha with (rfl | ha) | (rfl | rfl)
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d01 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        fun a ha b hb => by
          subst hb; rcases ha with ((rfl | ha) | (rfl | rfl)) | ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha
          · simp [mkPi2Real, mkPi2Cln]
          · simp [mkPi2Cln, hprev]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp2, fun a ha b hb => by
          rcases ha with (((rfl | ha) | (rfl | rfl)) | ha) | rfl
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d02 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d12 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩
    · simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true, true_and, List.mem_append]
      refine ⟨⟨⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
          subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        fun a ha b hb => by
          subst hb; rcases ha with rfl | ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp1, fun a ha b hb => by
          rcases ha with (rfl | ha) | rfl
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d01 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        fun a ha b hb => by
          subst hb; rcases ha with ((rfl | ha) | rfl) | ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp2, fun a ha b hb => by
          rcases ha with (((rfl | ha) | rfl) | ha) | rfl
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d02 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d12 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩
    · simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, not_false_eq_true, and_true, true_and, List.mem_append]
      refine ⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
          subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
        fun a ha b hb => by
          subst hb; rcases ha with rfl | ha
          · simp [mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha⟩,
        nodup_privPi2 _ hp2, fun a ha b hb => by
          rcases ha with (rfl | ha) | rfl
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d02 a ha b hb
          · exact (hpad_ne_inl _ _ _ b hb).symm⟩
  · -- Real vertices: every core list uses only real/pin vertices + p0/p1, distinct from cln/pb/p2
    have hcore_nd : (realCorePi2 φ k r).Nodup := by
      rcases r with ⟨v, idx, b⟩ | ⟨c, cn⟩
      · have hne_prev : cycPrev (two_le_yVarLen φ v) idx ≠ idx :=
          cycPrev_ne (two_le_yVarLen φ v) idx
        have hne_next : cycNext (two_le_yVarLen φ v) idx ≠ idx :=
          cycNext_ne (two_le_yVarLen φ v) idx
        cases b
        · simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
              subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            by unfold degPi2YOccW; cases yOccOf φ _ <;> simp,
            fun a ha b hb => by
              unfold degPi2YOccW at hb; cases hocc : yOccOf φ _ <;> rw [hocc] at hb <;> simp at hb
              subst hb; rcases ha with rfl | ha
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with (rfl | ha) | ha
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · unfold degPi2YOccW at ha; cases hocc : yOccOf φ _ <;> rw [hocc] at ha <;> simp at ha
                subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with ((rfl | ha) | ha) | ha
              · simp [mkPi2Real, hne_next]
              · exact hpad_ne_inl _ _ _ a ha
              · unfold degPi2YOccW at ha; cases hocc : yOccOf φ _ <;> rw [hocc] at ha <;> simp at ha
                subst ha; simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩
        · simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
              subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            by unfold degPi2YOccW; cases yOccOf φ _ <;> simp,
            fun a ha b hb => by
              unfold degPi2YOccW at hb; cases hocc : yOccOf φ _ <;> rw [hocc] at hb <;> simp at hb
              subst hb; rcases ha with rfl | ha
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with (rfl | ha) | ha
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · unfold degPi2YOccW at ha; cases hocc : yOccOf φ _ <;> rw [hocc] at ha <;> simp at ha
                subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with ((rfl | ha) | ha) | ha
              · simp [mkPi2Real, hne_prev.symm]
              · exact hpad_ne_inl _ _ _ a ha
              · unfold degPi2YOccW at ha; cases hocc : yOccOf φ _ <;> rw [hocc] at ha <;> simp at ha
                subst ha; simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩
      · cases cn with
        | w s =>
          have hs12 : s + 1 ≠ s + 2 := by fin_cases s <;> decide
          simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨⟨by simp [mkPi2Real, hs12], nodup_privPi2 _ hp0, fun a ha b hb => by
              rcases ha with rfl | rfl <;> exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with (rfl | rfl) | ha
              · exact (degPi2Port_ne_clause φ k c c s (.w (s + 1))).symm
              · exact (degPi2Port_ne_clause φ k c c s (.w (s + 2))).symm
              · unfold degPi2Port; split <;> exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with ((rfl | rfl) | ha) | rfl
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · unfold degPi2Port; split <;> exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with (((rfl | rfl) | ha) | rfl) | ha
              · simp [mkPi2Real]
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha
              · exact degPi2Port_ne_clause φ k c c s .d
              · exact hpad_ne_inl _ _ _ a ha⟩
        | d =>
          simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨⟨by simp [mkPi2Real], nodup_privPi2 _ hp0, fun a ha b hb => by
              rcases ha with rfl | rfl | rfl <;> exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with (rfl | rfl | rfl) | ha
              · simp [mkPi2Real]
              · simp [mkPi2Real]
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with ((rfl | rfl | rfl) | ha) | rfl
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with (((rfl | rfl | rfl) | ha) | rfl) | ha
              · simp [mkPi2Real]
              · simp [mkPi2Real]
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩
        | b =>
          simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
              subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with rfl | ha
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with (rfl | ha) | rfl
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · exact (hpad_ne_inl _ _ _ b hb).symm⟩
        | c =>
          simp only [realCorePi2, List.nodup_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, true_and,
            List.mem_append]
          refine ⟨⟨⟨nodup_privPi2 _ hp0, fun a ha b hb => by
              subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
            fun a ha b hb => by
              subst hb; rcases ha with rfl | ha
              · simp [mkPi2Real]
              · exact hpad_ne_inl _ _ _ a ha⟩,
            nodup_privPi2 _ hp1, fun a ha b hb => by
              rcases ha with (rfl | ha) | rfl
              · exact (hpad_ne_inl _ _ _ b hb).symm
              · exact hnp _ _ _ d01 a ha b hb
              · exact (hpad_ne_inl _ _ _ b hb).symm⟩
    have hcore_elem : ∀ a ∈ realCorePi2 φ k r,
        (∃ r' : QRealV φ, a = mkPi2Real r') ∨ (∃ v nd, a = mkPi2Pin v nd) ∨
        a ∈ privPi2 (Sum.inr (Sum.inr r)) (p0Idx k) ∨
        a ∈ privPi2 (Sum.inr (Sum.inr r)) (p1Idx k) := by
      intro a ha
      rcases r with ⟨v, idx, b⟩ | ⟨c, cn⟩
      · cases b <;> simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        · rcases ha with (((rfl | h) | h) | h) | rfl
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · unfold degPi2YOccW at h; cases hocc : yOccOf φ _ <;> rw [hocc] at h <;> simp at h
            subst h; exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl ⟨_, rfl⟩
        · rcases ha with (((rfl | h) | h) | h) | rfl
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · unfold degPi2YOccW at h; cases hocc : yOccOf φ _ <;> rw [hocc] at h <;> simp at h
            subst h; exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl ⟨_, rfl⟩
      · cases cn with
        | w s =>
          simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((((rfl | rfl) | h) | rfl) | h) | rfl
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · unfold degPi2Port; split
            · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
            · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
            · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl ⟨_, rfl⟩
        | d =>
          simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((((rfl | rfl | rfl) | h) | rfl) | h) | rfl
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl ⟨_, rfl⟩
        | b =>
          simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((rfl | h) | rfl) | h
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
        | c =>
          simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((rfl | h) | rfl) | h
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inr (Or.inr h))
    simp only [degPi2Pref, List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, List.nodup_nil, not_false_eq_true, and_true, true_and, List.mem_append]
    refine ⟨⟨⟨⟨nodup_privPi2 _ hpb, fun a ha b hb => by
        subst ha; exact (hpad_ne_inl _ _ _ b hb).symm⟩,
      hcore_nd, fun a ha b hb => by
        rcases ha with rfl | ha <;> rcases hcore_elem b hb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | hb0 | hb1
        · simp [mkPi2Cln, mkPi2Real]
        · simp [mkPi2Cln, mkPi2Pin]
        · exact (hpad_ne_inl _ _ _ b hb0).symm
        · exact (hpad_ne_inl _ _ _ b hb1).symm
        · exact hpad_ne_inl _ _ _ a ha
        · exact hpad_ne_inl _ _ _ a ha
        · exact hnp _ _ _ db0 a ha b hb0
        · exact hnp _ _ _ db1 a ha b hb1⟩,
      fun a ha b hb => by
        subst hb; rcases ha with (rfl | ha) | ha
        · simp [mkPi2Cln]
        · exact hpad_ne_inl _ _ _ a ha
        · rcases hcore_elem a ha with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ha0 | ha1
          · simp [mkPi2Real, mkPi2Cln]
          · simp [mkPi2Pin, mkPi2Cln]
          · exact hpad_ne_inl _ _ _ a ha0
          · exact hpad_ne_inl _ _ _ a ha1⟩,
      nodup_privPi2 _ hp2, fun a ha b hb => by
        rcases ha with ((rfl | ha) | ha) | rfl
        · exact (hpad_ne_inl _ _ _ b hb).symm
        · exact hnp _ _ _ db2 a ha b hb
        · rcases hcore_elem a ha with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ha0 | ha1
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact (hpad_ne_inl _ _ _ b hb).symm
          · exact hnp _ _ _ d02 a ha0 b hb
          · exact hnp _ _ _ d12 a ha1 b hb
        · exact (hpad_ne_inl _ _ _ b hb).symm⟩
  · simp only [degPi2Pref, List.nodup_append]
    refine ⟨(nodup_padNeigh hk p).map fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨q, _, rfl⟩
      split_ifs at hb <;> simp at hb
      subst hb; simp [mkPi2Pad]

private theorem mem_degPi2Pref_pad_iff {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadPi2 φ) (p : LocalPad k) (y : DegPi2V φ k) :
    y ∈ degPi2Pref φ hk (mkPi2Pad u p) ↔
      (∃ q, y = mkPi2Pad u q ∧ q ∈ padNeigh k hk p) ∨
      (y = Sum.inl u ∧ p ∈ ownerAttachedPi2 φ k u) := by
  simp only [degPi2Pref, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, hq, rfl⟩ | h)
    · exact Or.inl ⟨q, rfl, hq⟩
    · split_ifs at h with hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inr ⟨h, hp⟩
      · simp at h
  · rintro (⟨q, rfl, hq⟩ | ⟨rfl, hp⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · right; simp [hp]

private theorem pad_mem_degPi2Pref_inl_iff {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    (u v : NonPadPi2 φ) (p : LocalPad k) :
    mkPi2Pad u p ∈ degPi2Pref φ hk (Sum.inl v) ↔ u = v ∧ p ∈ ownerAttachedPi2 φ k v := by
  have hpriv : ∀ (w : NonPadPi2 φ) (ls : List (LocalPad k)),
      mkPi2Pad u p ∈ privPi2 w ls ↔ u = w ∧ p ∈ ls := by
    intro w ls
    simp only [mem_privPi2, mkPi2Pad, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, hu, hqp⟩; exact ⟨hu, hqp ▸ hq⟩
    · rintro ⟨hu, hp⟩; exact ⟨p, hp, hu, rfl⟩
  have hreal_pad : ∀ (r : QRealV φ),
      mkPi2Pad u p ∈ realCorePi2 φ k r ↔
        u = Sum.inr (Sum.inr r) ∧ p ∈ p0Idx k ++ p1Idx k := by
    intro r
    rcases r with ⟨v', idx, b⟩ | ⟨c, cn⟩
    · have hny : ∀ yv : YVarV φ, mkPi2Pad u p ∉ degPi2YOccW φ k yv := by
        intro yv; unfold degPi2YOccW; cases yOccOf φ yv <;> simp [mkPi2Pad, mkPi2Real]
      cases b <;>
        simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hpriv,
          hny, mkPi2Pad, mkPi2Real, reduceCtorEq, false_or, or_false] <;>
        tauto
    · cases cn with
      | w s =>
        have hnp : mkPi2Pad u p ≠ degPi2Port φ k c s := by
          unfold degPi2Port; split <;> simp [mkPi2Pad, mkPi2Pin, mkPi2Real]
        simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hpriv,
          mkPi2Pad, mkPi2Real, reduceCtorEq, false_or, or_false, hnp]
        tauto
      | d =>
        simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hpriv,
          mkPi2Pad, mkPi2Real, reduceCtorEq, false_or, or_false]
        tauto
      | b =>
        simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hpriv,
          mkPi2Pad, mkPi2Real, reduceCtorEq, false_or, or_false]
        tauto
      | c =>
        simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hpriv,
          mkPi2Pad, mkPi2Real, reduceCtorEq, false_or, or_false]
        tauto
  rcases v with ⟨vx, nd⟩ | ⟨j, i⟩ | r
  · cases nd with
    | p =>
      simp only [degPi2Pref, ownerAttachedPi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, hpriv, mkPi2Pad, mkPi2Pin, reduceCtorEq, false_or]
    | t =>
      have hnx : mkPi2Pad u p ∉ degPi2XOccW φ k vx true := by
        simp [degPi2XOccW, mkPi2Pad, mkPi2Real]
      simp only [degPi2Pref, ownerAttachedPi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, hpriv, hnx, mkPi2Pad, mkPi2Pin, reduceCtorEq, false_or]
      tauto
    | f =>
      have hnx : mkPi2Pad u p ∉ degPi2XOccW φ k vx false := by
        simp [degPi2XOccW, mkPi2Pad, mkPi2Real]
      simp only [degPi2Pref, ownerAttachedPi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, hpriv, hnx, mkPi2Pad, mkPi2Pin, reduceCtorEq, false_or]
      tauto
  · fin_cases i <;>
      simp only [degPi2Pref, ownerAttachedPi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, hpriv, mkPi2Pad, mkPi2Cln, mkPi2Real, reduceCtorEq, false_or, or_false] <;>
      tauto
  · simp only [degPi2Pref, ownerAttachedPi2, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, hpriv, hreal_pad, mkPi2Pad, mkPi2Cln, reduceCtorEq, false_or, or_false]
    tauto

private theorem degPi2Port_eq_pin_t (φ : QFormula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3)
    (vx : Fin φ.numX) (hcl : φ.clauses[c] j = (Sum.inl vx, true)) :
    degPi2Port φ k c j = mkPi2Pin vx .t := by
  unfold degPi2Port; split
  · next vx' h => rw [hcl] at h; cases h; rfl
  · next vx' h => rw [hcl] at h; cases h
  · next vy' pol' h => rw [hcl] at h; cases h

private theorem degPi2Port_eq_pin_f (φ : QFormula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3)
    (vx : Fin φ.numX) (hcl : φ.clauses[c] j = (Sum.inl vx, false)) :
    degPi2Port φ k c j = mkPi2Pin vx .f := by
  unfold degPi2Port; split
  · next vx' h => rw [hcl] at h; cases h
  · next vx' h => rw [hcl] at h; cases h; rfl
  · next vy' pol' h => rw [hcl] at h; cases h

private theorem degPi2Port_eq_y (φ : QFormula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3)
    (vy : Fin φ.numY) (pol : Bool) (hcl : φ.clauses[c] j = (Sum.inr vy, pol)) :
    degPi2Port φ k c j = mkPi2Real (Sum.inl (yPortOf φ c j vy pol hcl)) := by
  unfold degPi2Port; split
  · next vx' h => rw [hcl] at h; cases h
  · next vx' h => rw [hcl] at h; cases h
  · next vy' pol' h =>
    have hEq := h.symm.trans hcl
    rcases Prod.mk.inj hEq with ⟨hv, hp⟩
    have hv' := Sum.inr.inj hv
    subst hv'; subst hp; rfl

private theorem degPi2Pref_symm {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {x y : DegPi2V φ k} (h : y ∈ degPi2Pref φ hk x) : x ∈ degPi2Pref φ hk y := by
  rcases x with u | ⟨u, p⟩
  · cases y with
    | inr wq =>
      obtain ⟨rfl, hq⟩ := (pad_mem_degPi2Pref_inl_iff hk wq.1 u wq.2).mp h
      exact (mem_degPi2Pref_pad_iff hk wq.1 wq.2 (Sum.inl wq.1)).mpr (Or.inr ⟨rfl, hq⟩)
    | inl v =>
      -- Keep `y' = Sum.inl v` as an explicit variable so `rw` works cleanly
      generalize hy : (Sum.inl v : DegPi2V φ k) = y' at h ⊢
      rcases u with ⟨vx, nd⟩ | ⟨j, i⟩ | r
      · cases nd with
        | p =>
          simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (rfl | rfl) | hpad
          · simp [degPi2Pref, mkPi2Pin]
          · simp [degPi2Pref, mkPi2Pin]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        | t =>
          simp only [degPi2Pref, degPi2XOccW, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map] at h
          rcases h with ((rfl | hpad) | ⟨⟨c, s⟩, hocc, rfl⟩) | hpad
          · simp [degPi2Pref, mkPi2Pin]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · have hcl : φ.clauses[c] s = (Sum.inl vx, true) := (mem_qLitOccs _ _ _ _).mp hocc
            simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false]
            left; left; right; left; left; right
            exact (degPi2Port_eq_pin_t φ k c s vx hcl).symm
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        | f =>
          simp only [degPi2Pref, degPi2XOccW, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_map] at h
          rcases h with ((rfl | hpad) | ⟨⟨c, s⟩, hocc, rfl⟩) | hpad
          · simp [degPi2Pref, mkPi2Pin]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · have hcl : φ.clauses[c] s = (Sum.inl vx, false) := (mem_qLitOccs _ _ _ _).mp hocc
            simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false]
            left; left; right; left; left; right
            exact (degPi2Port_eq_pin_f φ k c s vx hcl).symm
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
      · fin_cases i
        · simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (((((rfl | rfl) | hpad) | rfl) | hpad) | (rfl | rfl)) | hpad
          · simp [degPi2Pref, mkPi2Cln]
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, qRingOfReal_qRealOfRing]
          · simp [degPi2Pref, qRingPrev_qRingNext h4]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        · simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((((rfl | hpad) | (rfl | rfl)) | hpad) | rfl) | hpad
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, qRingOfReal_qRealOfRing]
          · simp [degPi2Pref, qRingNext_qRingPrev h4]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        · simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((((rfl | hpad) | rfl) | hpad) | rfl) | hpad
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        · simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((rfl | hpad) | rfl) | hpad
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
          · simp [degPi2Pref, mkPi2Cln]
          · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
      · simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (((rfl | hpad) | hcore) | rfl) | hpad
        · simp [degPi2Pref, qRealOfRing_qRingOfReal]
        · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        · rcases r with ⟨vy, idx, b⟩ | ⟨c, cn⟩
          · cases b
            · simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with (((rfl | hpad) | hocc) | hpad) | rfl
              · simp [degPi2Pref, realCorePi2, cycPrev_cycNext]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · unfold degPi2YOccW at hocc
                cases hyo : yOccOf φ ⟨vy, idx, false⟩ with
                | none => rw [hyo] at hocc; simp at hocc
                | some o =>
                  rw [hyo] at hocc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hocc
                  rcases o with ⟨c, s⟩; subst hocc
                  obtain ⟨hcl, hport⟩ := (yOccOf_eq_some_iff φ).mp hyo
                  simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons,
                    List.not_mem_nil, or_false]
                  left; left; right; left; left; right
                  rw [degPi2Port_eq_y φ k c s _ _ hcl, hport]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2]
            · simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with (((rfl | hpad) | hocc) | hpad) | rfl
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · unfold degPi2YOccW at hocc
                cases hyo : yOccOf φ ⟨vy, idx, true⟩ with
                | none => rw [hyo] at hocc; simp at hocc
                | some o =>
                  rw [hyo] at hocc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hocc
                  rcases o with ⟨c, s⟩; subst hocc
                  obtain ⟨hcl, hport⟩ := (yOccOf_eq_some_iff φ).mp hyo
                  simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons,
                    List.not_mem_nil, or_false]
                  left; left; right; left; left; right
                  rw [degPi2Port_eq_y φ k c s _ _ hcl, hport]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2, cycNext_cycPrev]
          · cases cn with
            | w s =>
              simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with ((((rfl | rfl) | hpad) | hport) | hpad) | rfl
              · simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false]
                left; left; right; left; left; left; left; right
                have : s + 1 + 2 = s := by fin_cases s <;> decide
                simp [this]
              · simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false]
                left; left; right; left; left; left; left; left
                have : s + 2 + 1 = s := by fin_cases s <;> decide
                simp [this]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · subst hport; unfold degPi2Port
                split
                · next vx hcl =>
                  simp only [degPi2Pref, degPi2XOccW, List.mem_append, List.mem_map]
                  left; right; exact ⟨(c, s), (mem_qLitOccs _ _ _ _).mpr hcl, rfl⟩
                · next vx hcl =>
                  simp only [degPi2Pref, degPi2XOccW, List.mem_append, List.mem_map]
                  left; right; exact ⟨(c, s), (mem_qLitOccs _ _ _ _).mpr hcl, rfl⟩
                · next vy pol hcl =>
                  have hyo := yOccOf_yPortOf φ c s vy pol hcl
                  unfold yPortOf at hyo ⊢; dsimp only at hyo ⊢
                  cases pol <;> simp [degPi2Pref, realCorePi2, degPi2YOccW, hyo]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · fin_cases s <;> simp [degPi2Pref, realCorePi2]
            | d =>
              simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with ((((rfl | rfl | rfl) | hpad) | rfl) | hpad) | rfl
              · simp [degPi2Pref, realCorePi2]
              · simp [degPi2Pref, realCorePi2]
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2]
            | b =>
              simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with ((rfl | hpad) | rfl) | hpad
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
            | c =>
              simp only [realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
                or_false] at hcore
              rcases hcore with ((rfl | hpad) | rfl) | hpad
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
              · simp [degPi2Pref, realCorePi2]
              · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
        · simp [degPi2Pref, qRealOfRing_qRingOfReal]
        · rw [← hy] at hpad; exact absurd hpad (not_inl_mem_privPi2 _ _ _)
  · rcases (mem_degPi2Pref_pad_iff hk u p y).mp h with ⟨q, rfl, hq⟩ | ⟨rfl, hp⟩
    · exact (mem_degPi2Pref_pad_iff hk u q (mkPi2Pad u p)).mpr
        (Or.inl ⟨p, rfl, padNeigh_symm hk hq⟩)
    · exact (pad_mem_degPi2Pref_inl_iff hk u u p).mpr ⟨rfl, hp⟩

/-- Computable `DecidableEq` on `NonPadPi2 φ`. -/
instance instDecidableEqNonPadPi2 (φ : QFormula) : DecidableEq (NonPadPi2 φ) :=
  instDecidableEqSum

/-- Computable `DecidableEq` on `DegPi2V φ k`. -/
instance instDecidableEqDegPi2V (φ : QFormula) (k : ℕ) : DecidableEq (DegPi2V φ k) :=
  instDecidableEqSum

/-- The underlying simple graph of the bounded-degree `Π₂ᵖ` reduction. -/
abbrev degPi2Graph (φ : QFormula) (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph (DegPi2V φ k) :=
  listGraph (degPi2Pref φ hk) (degPi2Pref_irrefl hk) (fun _ _ => degPi2Pref_symm h4 hk)

instance instDecidableRelDegPi2Adj (φ : QFormula) (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (degPi2Graph φ h4 hk).Adj :=
  listGraphDecidable (degPi2Pref φ hk) (degPi2Pref_irrefl hk) (fun _ _ => degPi2Pref_symm h4 hk)

/-- Strict preference profile on `degPi2Graph φ h4 hk`. -/
def degPi2Profile (φ : QFormula) (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k) :
    GraphProfile (degPi2Graph φ h4 hk) :=
  listProfile (degPi2Pref φ hk) (degPi2Pref_nodup h4 hk) (degPi2Pref_irrefl hk)
    (fun _ _ => degPi2Pref_symm h4 hk)

/-- Maximum degree bound `≤ 4 * k + 3` for every vertex when universal literals occur at most once. -/
theorem degPi2Graph_degree_le (φ : QFormula) (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (hx1 : ∀ v pol, (qLitOccs φ (Sum.inl v) pol).length ≤ 1) (x : DegPi2V φ k) :
    ((degPi2Graph φ h4 hk).neighborFinset x).card ≤ 4 * k + 3 := by
  classical
  have hsub : (degPi2Graph φ h4 hk).neighborFinset x ⊆ (degPi2Pref φ hk x).toFinset := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact List.mem_toFinset.mpr hy
  calc ((degPi2Graph φ h4 hk).neighborFinset x).card
      ≤ (degPi2Pref φ hk x).toFinset.card := Finset.card_le_card hsub
    _ ≤ (degPi2Pref φ hk x).length := List.toFinset_card_le _
    _ ≤ 4 * k + 3 := degPi2Pref_length_le φ hk hx1 x

/-! ### Exact Rank Lemmas and Pad-Pool Lock -/

private theorem degPi2Rank_of_mem {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {x y : DegPi2V φ k} (h : y ∈ degPi2Pref φ hk x) :
    (degPi2Profile φ h4 hk).rank x y =
      @List.idxOf (DegPi2V φ k) instBEqOfDecidableEq y (degPi2Pref φ hk x) + 1 :=
  listRank_of_mem (degPi2Pref φ hk) (degPi2Pref_irrefl hk) h

private theorem degPi2Rank_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (x : DegPi2V φ k) :
    (degPi2Profile φ h4 hk).rank x x = (degPi2Pref φ hk x).length + 1 :=
  listRank_self (degPi2Pref φ hk) x



private theorem idxOf_append_right_pi2 {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (h : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hbeq : (x == a) = false := beq_false_of_ne hne
    have hnot : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.idxOf_cons, hbeq, cond_false, List.length_cons, ih hnot]
    omega

private theorem idxOf_append_left_pi2 {α : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} {a : α} (h : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases h
  | cons x xs ih =>
    rw [List.cons_append, List.idxOf_cons, List.idxOf_cons]
    cases hxa : (x == a)
    · simp only [cond_false]
      have hm : a ∈ xs := (List.mem_cons.mp h).resolve_left fun heq => by
        rw [heq, beq_self_eq_true] at hxa; cases hxa
      exact congrArg (· + 1) (ih hm)
    · rfl

private theorem degPi2Rank_of_split {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {x y : DegPi2V φ k} {l₁ l₂ : List (DegPi2V φ k)}
    (heq : degPi2Pref φ hk x = l₁ ++ y :: l₂) :
    (degPi2Profile φ h4 hk).rank x y = l₁.length + 1 := by
  have hmem : y ∈ degPi2Pref φ hk x := by rw [heq]; simp
  have hnd : (l₁ ++ y :: l₂).Nodup := heq ▸ degPi2Pref_nodup h4 hk x
  have hnot : y ∉ l₁ := by
    rw [List.nodup_append] at hnd
    intro hm; exact hnd.2.2 y hm y List.mem_cons_self rfl
  rw [degPi2Rank_of_mem h4 hk hmem, heq]
  have hidx := @idxOf_append_right_pi2 (DegPi2V φ k) instBEqOfDecidableEq (by infer_instance)
    l₁ (y :: l₂) y hnot
  have hcons : @List.idxOf (DegPi2V φ k) instBEqOfDecidableEq y (y :: l₂) = 0 := by
    letI : BEq (DegPi2V φ k) := instBEqOfDecidableEq
    exact List.idxOf_cons_self
  rw [hidx, hcons, Nat.add_zero]

private theorem degPi2Rank_pad_opp {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadPi2 φ) (i j : Fin (2 * k - 1)) (b : Bool) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pad u (i, b)) (mkPi2Pad u (j, !b)) =
      padPos k hk i j + 1 := by
  have hmemL : mkPi2Pad (φ := φ) u (j, !b) ∈ (padNeigh k hk (i, b)).map (mkPi2Pad u) :=
    List.mem_map.mpr ⟨(j, !b), (mem_padNeigh_iff hk _ _).mpr rfl, rfl⟩
  have hmem : mkPi2Pad (φ := φ) u (j, !b) ∈ degPi2Pref φ hk (mkPi2Pad u (i, b)) := by
    simp only [degPi2Pref, List.mem_append]; exact Or.inl hmemL
  rw [degPi2Rank_of_mem h4 hk hmem]
  have hlt : padPos k hk i j < ((padNeigh k hk (i, b)).map (mkPi2Pad u)).length := by
    rw [List.length_map, length_padNeigh hk]; exact padPos_lt hk i j
  have hidx_pad := @idxOf_padNeigh k hk instBEqOfDecidableEq (by infer_instance) i j b
  have hidx_map : @List.idxOf (DegPi2V φ k) instBEqOfDecidableEq (mkPi2Pad u (j, !b))
      ((padNeigh k hk (i, b)).map (mkPi2Pad u)) = padPos k hk i j := by
    have hnd : ((padNeigh k hk (i, b)).map (mkPi2Pad u)).Nodup :=
      (nodup_padNeigh hk (i, b)).map fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
    have hget : ((padNeigh k hk (i, b)).map (mkPi2Pad u))[padPos k hk i j]'hlt =
        mkPi2Pad u (j, !b) := by
      rw [List.getElem_map]
      congr 1
      have hlt' : padPos k hk i j < (padNeigh k hk (i, b)).length := by
        rw [length_padNeigh hk]; exact padPos_lt hk i j
      have hlt_idx : @List.idxOf (LocalPad k) instBEqOfDecidableEq (j, !b) (padNeigh k hk (i, b)) <
          (padNeigh k hk (i, b)).length := hidx_pad.symm ▸ hlt'
      have hge := @getElem_idxOf_beq (LocalPad k) instBEqOfDecidableEq (by infer_instance)
        (j, !b) (padNeigh k hk (i, b)) hlt_idx
      simpa [hidx_pad] using hge
    have hlt2 := @List.idxOf_lt_length_iff (DegPi2V φ k) instBEqOfDecidableEq (by infer_instance)
      _ _ |>.mpr hmemL
    exact (List.Nodup.getElem_inj_iff hnd).mp
      ((@getElem_idxOf_beq _ instBEqOfDecidableEq _ _ _ hlt2).trans hget.symm)
  simp only [degPi2Pref]
  have hL := @idxOf_append_left_pi2 (DegPi2V φ k) instBEqOfDecidableEq (by infer_instance)
    ((padNeigh k hk (i, b)).map (mkPi2Pad u))
    (if (i, b) ∈ ownerAttachedPi2 φ k u then [Sum.inl u] else [])
    (mkPi2Pad u (j, !b)) hmemL
  rw [hL, hidx_map]

private theorem degPi2Rank_pad_ext {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (u : NonPadPi2 φ) (p : LocalPad k) (x : DegPi2V φ k)
    (hval : x = mkPi2Pad u p ∨ (degPi2Graph φ h4 hk).Adj (mkPi2Pad u p) x)
    (hnot : ∀ q : LocalPad k, q.2 = !p.2 → x ≠ mkPi2Pad u q) :
    2 * k ≤ (degPi2Profile φ h4 hk).rank (mkPi2Pad u p) x := by
  rcases hval with rfl | hadj
  · rw [degPi2Rank_self h4 hk, degPi2Pref, List.length_append, List.length_map,
      length_padNeigh hk]
    omega
  · rcases (mem_degPi2Pref_pad_iff hk u p x).mp hadj with ⟨q, rfl, hq⟩ | ⟨rfl, hp⟩
    · exact absurd rfl (hnot q ((mem_padNeigh_iff hk p q).mp hq))
    · have hsp : degPi2Pref φ hk (mkPi2Pad u p) =
          (padNeigh k hk p).map (mkPi2Pad u) ++ Sum.inl u :: [] := by
        simp [degPi2Pref, hp]
      rw [degPi2Rank_of_split h4 hk hsp, List.length_map, length_padNeigh hk]
      omega

/-- Every local pad pool locks internally in any `k`-stable matching (direct consequence of
`WeakProfileDegNP.padPool_internal_of_no_internal_bp`). -/
theorem degPi2_pads_locked_of_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (u : NonPadPi2 φ) (p : LocalPad k) :
    ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPi2Pad u p) = mkPi2Pad u q := by
  have hnobp : ∀ p q : LocalPad k,
      ¬ IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ
          (mkPi2Pad u p) (mkPi2Pad u q) :=
    fun p q => hst.2 _ _
  have hgm := fun p' => hst.1 (mkPi2Pad u p')
  exact padPool_internal_of_no_internal_bp hk (mkPi2Pad u)
    (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
    (fun i j b => by
      change mkPi2Pad u (j, !b) ∈ degPi2Pref φ hk (mkPi2Pad u (i, b))
      simp only [degPi2Pref, List.mem_append, List.mem_map]
      exact Or.inl ⟨(j, !b), (mem_padNeigh_iff hk _ _).mpr rfl, rfl⟩)
    (fun i j b => degPi2Rank_pad_opp h4 hk u i j b)
    (fun p' hnot => degPi2Rank_pad_ext h4 hk u p' (μ.val (mkPi2Pad u p')) (hgm p') hnot)
    hnobp p

/-- Every non-pad vertex is matched to a non-pad vertex (or itself) in any `k`-stable matching. -/
theorem degPi2_nonpad_not_pad_of_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (u v : NonPadPi2 φ) (p : LocalPad k) :
    μ.val (Sum.inl u) ≠ mkPi2Pad v p := by
  intro h
  obtain ⟨q, _, hq⟩ := degPi2_pads_locked_of_isKStable h4 hk hst v p
  have h1 := congrArg μ.val h
  rw [μ.property, hq] at h1
  cases h1

/-! ## Section 3: Pin/Ring/Real Rank Lemmas, Soundness, and Negative Direction -/

/-- Exact ranks on pin vertices `(p_v, t_v, f_v)`. -/
private theorem degPi2Rank_pin_p_t {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numX) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v .p) (mkPi2Pin v .t) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := mkPi2Pin v .f :: privPi2 (Sum.inl (v, .p)) (p2Idx k)) rfl

private theorem degPi2Rank_pin_p_f {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numX) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v .p) (mkPi2Pin v .f) = 2 :=
  degPi2Rank_of_split h4 hk (l₁ := [mkPi2Pin v .t]) (l₂ := privPi2 (Sum.inl (v, .p)) (p2Idx k)) rfl

private theorem degPi2Rank_pin_p_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numX) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v .p) (mkPi2Pin v .p) = k + 2 := by
  rw [degPi2Rank_self h4 hk, degPi2Pref, List.length_append, length_privPi2, length_p2Idx hk]
  simp; omega

private theorem degPi2Rank_pin_t_p {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numX) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v .t) (mkPi2Pin v .p) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := [])
    (l₂ := privPi2 (Sum.inl (v, .t)) (p0Idx k) ++ degPi2XOccW φ k v true ++
      privPi2 (Sum.inl (v, .t)) (p1Idx k)) (by simp [degPi2Pref, List.append_assoc])

private theorem degPi2Rank_pin_f_p {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numX) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v .f) (mkPi2Pin v .p) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := [])
    (l₂ := privPi2 (Sum.inl (v, .f)) (p0Idx k) ++ degPi2XOccW φ k v false ++
      privPi2 (Sum.inl (v, .f)) (p1Idx k)) (by simp [degPi2Pref, List.append_assoc])

private theorem degPi2Rank_pin_lit_ge_of_ne_p {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool) (y : DegPi2V φ k)
    (hval : y = mkPi2Pin v (if pol then .t else .f) ∨
      (degPi2Graph φ h4 hk).Adj (mkPi2Pin v (if pol then .t else .f)) y)
    (hne : y ≠ mkPi2Pin v .p) (hnp : ∀ u p, y ≠ mkPi2Pad u p) :
    k + 1 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Pin v (if pol then .t else .f)) y := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rcases hval with rfl | hadj
  · cases pol <;>
      (rw [degPi2Rank_self h4 hk]; simp only [Bool.false_eq_true, ↓reduceIte, degPi2Pref,
        List.length_append, List.length_cons, List.length_nil, length_privPi2, hp0, hp1]; omega)
  · cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte] at hadj ⊢
      change y ∈ degPi2Pref φ hk (mkPi2Pin v .f) at hadj
      simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((rfl | hpad) | hocc) | hpad
      · exact absurd rfl hne
      · rcases mem_privPi2.mp hpad with ⟨p, _, rfl⟩; exact absurd rfl (hnp _ p)
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hocc
        have hsp : degPi2Pref φ hk (mkPi2Pin v .f) =
            ([mkPi2Pin v .p] ++ privPi2 (Sum.inl (v, .f)) (p0Idx k) ++ l₁) ++
              y :: (l₂ ++ privPi2 (Sum.inl (v, .f)) (p1Idx k)) := by
          simp [degPi2Pref, hl, List.append_assoc]
        rw [degPi2Rank_of_split h4 hk hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_privPi2, hp0]
        omega
      · rcases mem_privPi2.mp hpad with ⟨p, _, rfl⟩; exact absurd rfl (hnp _ p)
    · simp only [↓reduceIte] at hadj ⊢
      change y ∈ degPi2Pref φ hk (mkPi2Pin v .t) at hadj
      simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((rfl | hpad) | hocc) | hpad
      · exact absurd rfl hne
      · rcases mem_privPi2.mp hpad with ⟨p, _, rfl⟩; exact absurd rfl (hnp _ p)
      · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hocc
        have hsp : degPi2Pref φ hk (mkPi2Pin v .t) =
            ([mkPi2Pin v .p] ++ privPi2 (Sum.inl (v, .t)) (p0Idx k) ++ l₁) ++
              y :: (l₂ ++ privPi2 (Sum.inl (v, .t)) (p1Idx k)) := by
          simp [degPi2Pref, hl, List.append_assoc]
        rw [degPi2Rank_of_split h4 hk hsp]
        simp only [List.length_append, List.length_cons, List.length_nil, length_privPi2, hp0]
        omega
      · rcases mem_privPi2.mp hpad with ⟨p, _, rfl⟩; exact absurd rfl (hnp _ p)

private theorem degPi2Rank_pin_lit_occ_add_le_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool) (c : Fin φ.clauses.length) (s : Fin 3)
    (hcl : φ.clauses[c] s = (Sum.inl v, pol)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v (if pol then .t else .f))
      (mkPi2Real (Sum.inr (c, .w s))) + k ≤
    (degPi2Profile φ h4 hk).rank (mkPi2Pin v (if pol then .t else .f))
      (mkPi2Pin v (if pol then .t else .f)) := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  have hmem : mkPi2Real (Sum.inr (c, .w s)) ∈ degPi2XOccW φ k v pol :=
    List.mem_map.mpr ⟨(c, s), (mem_qLitOccs _ _ _ _).mpr hcl, rfl⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  cases pol
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsp : degPi2Pref φ hk (mkPi2Pin v .f) =
        ([mkPi2Pin v .p] ++ privPi2 (Sum.inl (v, .f)) (p0Idx k) ++ l₁) ++
          mkPi2Real (Sum.inr (c, .w s)) :: (l₂ ++ privPi2 (Sum.inl (v, .f)) (p1Idx k)) := by
      simp [degPi2Pref, hl, List.append_assoc]
    rw [degPi2Rank_of_split h4 hk hsp, degPi2Rank_self h4 hk]
    simp only [degPi2Pref, hl, List.length_append, List.length_cons, List.length_nil,
      length_privPi2, hp0, hp1]
    omega
  · simp only [↓reduceIte]
    have hsp : degPi2Pref φ hk (mkPi2Pin v .t) =
        ([mkPi2Pin v .p] ++ privPi2 (Sum.inl (v, .t)) (p0Idx k) ++ l₁) ++
          mkPi2Real (Sum.inr (c, .w s)) :: (l₂ ++ privPi2 (Sum.inl (v, .t)) (p1Idx k)) := by
      simp [degPi2Pref, hl, List.append_assoc]
    rw [degPi2Rank_of_split h4 hk hsp, degPi2Rank_self h4 hk]
    simp only [degPi2Pref, hl, List.length_append, List.length_cons, List.length_nil,
      length_privPi2, hp0, hp1]
    omega

/-- In any `k`-stable matching (`k ≥ 1`), every universal pin `p_v` is matched to `t_v` or `f_v`. -/
theorem degPi2_pins_locked_of_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ) (v : Fin φ.numX) :
    μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∨ μ.val (mkPi2Pin v .p) = mkPi2Pin v .f := by
  rcases hst.1 (mkPi2Pin v .p) with hself | hadj
  · exfalso
    have hne : μ.val (mkPi2Pin v .t) ≠ mkPi2Pin v .p := by
      intro h; have h1 := congrArg μ.val h; rw [μ.property, hself] at h1; cases h1
    have hnp : ∀ u p, μ.val (mkPi2Pin v .t) ≠ mkPi2Pad u p :=
      degPi2_nonpad_not_pad_of_isKStable h4 hk hst _
    have hrt : k + 1 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Pin v .t) (μ.val (mkPi2Pin v .t)) :=
      degPi2Rank_pin_lit_ge_of_ne_p h4 hk v true _ (hst.1 _) hne hnp
    have hadj_pt : (degPi2Graph φ h4 hk).Adj (mkPi2Pin v .p) (mkPi2Pin v .t) := by
      change mkPi2Pin v .t ∈ degPi2Pref φ hk (mkPi2Pin v .p); simp [degPi2Pref]
    refine hst.2 (mkPi2Pin v .p) (mkPi2Pin v .t) ⟨hadj_pt, ?_, ?_, ?_⟩
    · intro h; rw [hself] at h; cases h
    · rw [hself, degPi2Rank_pin_p_t h4 hk, degPi2Rank_pin_p_self h4 hk]; omega
    · rw [degPi2Rank_pin_t_p h4 hk]; omega
  · change μ.val (mkPi2Pin v .p) ∈ degPi2Pref φ hk (mkPi2Pin v .p) at hadj
    simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
    rcases hadj with (h | h) | hpad
    · exact Or.inl h
    · exact Or.inr h
    · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩
      exact absurd hp (degPi2_nonpad_not_pad_of_isKStable h4 hk hst _ _ p)

/-! ### Ring-Cell Exact Ranks and Ring Stability Characterization -/

private theorem degPi2Rank_cln0_1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Cln j 1) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_cln0_2 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Cln j 2) = 2 :=
  degPi2Rank_of_split h4 hk (l₁ := [mkPi2Cln j 1]) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_cln0_3 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Cln j 3) = k + 2 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 1, mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 0))) (p0Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_cln0_real {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Real (qRealOfRing φ j)) = 2 * k + 2 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 1, mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 0))) (p0Idx k) ++
      [mkPi2Cln j 3] ++ privPi2 (Sum.inr (Sum.inl (j, 0))) (p1Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_cln0_next1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Cln (qRingNext φ j) 1) = 2 * k + 3 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 1, mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 0))) (p0Idx k) ++
      [mkPi2Cln j 3] ++ privPi2 (Sum.inr (Sum.inl (j, 0))) (p1Idx k) ++
      [mkPi2Real (qRealOfRing φ j)]) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_cln0_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (mkPi2Cln j 0) = 3 * k + 3 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk; have hp2 := length_p2Idx hk
  rw [degPi2Rank_self h4 hk]; simp [degPi2Pref, length_privPi2, hp0, hp1, hp2]; omega

private theorem degPi2Rank_cln1_2 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 1) (mkPi2Cln j 2) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_cln1_real {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 1) (mkPi2Real (qRealOfRing φ j)) = k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 1))) (p0Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_cln1_prev0 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 1) (mkPi2Cln (qRingPrev φ j) 0) = k + 2 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 1))) (p0Idx k) ++
      [mkPi2Real (qRealOfRing φ j)]) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_cln1_0 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 1) (mkPi2Cln j 0) = 2 * k + 2 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 2] ++ privPi2 (Sum.inr (Sum.inl (j, 1))) (p0Idx k) ++
      [mkPi2Real (qRealOfRing φ j), mkPi2Cln (qRingPrev φ j) 0] ++
      privPi2 (Sum.inr (Sum.inl (j, 1))) (p1Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_cln1_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 1) (mkPi2Cln j 1) = 3 * k + 2 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk; have hp2 := length_p2Idx hk
  rw [degPi2Rank_self h4 hk]; simp [degPi2Pref, length_privPi2, hp0, hp1, hp2]; omega

private theorem degPi2Rank_cln2_3 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (mkPi2Cln j 3) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_cln2_0 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (mkPi2Cln j 0) = k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 3] ++ privPi2 (Sum.inr (Sum.inl (j, 2))) (p0Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_cln2_1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (mkPi2Cln j 1) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 3] ++ privPi2 (Sum.inr (Sum.inl (j, 2))) (p0Idx k) ++
      [mkPi2Cln j 0] ++ privPi2 (Sum.inr (Sum.inl (j, 2))) (p1Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_cln2_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (mkPi2Cln j 2) = 3 * k + 1 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk; have hp2 := length_p2Idx hk
  rw [degPi2Rank_self h4 hk]; simp [degPi2Pref, length_privPi2, hp0, hp1, hp2]; omega

private theorem degPi2Rank_cln3_0 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 3) (mkPi2Cln j 0) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_cln3_2 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 3) (mkPi2Cln j 2) = k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln j 0] ++ privPi2 (Sum.inr (Sum.inl (j, 3))) (p0Idx k)) (l₂ := _)
    (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_cln3_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Cln j 3) (mkPi2Cln j 3) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk; have hp2 := length_p2Idx hk
  rw [degPi2Rank_self h4 hk]; simp [degPi2Pref, length_privPi2, hp0, hp2]; omega

/-- In any `k`-stable matching (`k ≥ 1`), every ring cell `j` is internally locked as
`c₀(j) — c₁(j)` and `c₂(j) — c₃(j)`. -/
theorem degPi2_cln_locked_of_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (j : Fin (qRingLen φ)) :
    μ.val (mkPi2Cln j 0) = mkPi2Cln j 1 ∧ μ.val (mkPi2Cln j 2) = mkPi2Cln j 3 := by
  have hnp := degPi2_nonpad_not_pad_of_isKStable h4 hk hst
  -- Step 1: `c₃(j)` must match `c₀(j)` or `c₂(j)`.
  have hc3 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 0 ∨ μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
    rcases hst.1 (mkPi2Cln j 3) with hself | hadj
    · exfalso
      have hc2_ge : k + 1 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (μ.val (mkPi2Cln j 2)) := by
        rcases hst.1 (mkPi2Cln j 2) with h2self | h2adj
        · rw [h2self, degPi2Rank_cln2_self h4 hk]; omega
        · change μ.val (mkPi2Cln j 2) ∈ degPi2Pref φ hk (mkPi2Cln j 2) at h2adj
          simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2adj
          rcases h2adj with ((((h | hpad) | h) | hpad) | h) | hpad
          · exfalso; have := congrArg μ.val h; rw [μ.property, hself] at this; cases this
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
          · rw [h, degPi2Rank_cln2_0 h4 hk]
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
          · rw [h, degPi2Rank_cln2_1 h4 hk]; omega
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      have hadj23 : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 2) (mkPi2Cln j 3) := by
        change mkPi2Cln j 3 ∈ degPi2Pref φ hk (mkPi2Cln j 2); simp [degPi2Pref]
      refine hst.2 (mkPi2Cln j 2) (mkPi2Cln j 3) ⟨hadj23, ?_, ?_, ?_⟩
      · intro h; have := congrArg μ.val h; rw [μ.property, hself] at this; cases this
      · rw [degPi2Rank_cln2_3 h4 hk]; omega
      · rw [hself, degPi2Rank_cln3_2 h4 hk, degPi2Rank_cln3_self h4 hk]; omega
    · change μ.val (mkPi2Cln j 3) ∈ degPi2Pref φ hk (mkPi2Cln j 3) at hadj
      simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((h | hpad) | h) | hpad
      · exact Or.inl h
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr h
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  -- Step 2: `c₃(j)` cannot match `c₀(j)` (else `(c₀(j), c₂(j))` k-blocks).
  have hc32 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
    rcases hc3 with h30 | h32
    · exfalso
      have h03 : μ.val (mkPi2Cln j 0) = mkPi2Cln j 3 := by
        have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm
      have hc2_ge : 2 * k + 1 ≤
          (degPi2Profile φ h4 hk).rank (mkPi2Cln j 2) (μ.val (mkPi2Cln j 2)) := by
        rcases hst.1 (mkPi2Cln j 2) with h2self | h2adj
        · rw [h2self, degPi2Rank_cln2_self h4 hk]; omega
        · change μ.val (mkPi2Cln j 2) ∈ degPi2Pref φ hk (mkPi2Cln j 2) at h2adj
          simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2adj
          rcases h2adj with ((((h | hpad) | h) | hpad) | h) | hpad
          · exfalso; have := congrArg μ.val h; rw [μ.property, h30] at this; cases this
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
          · exfalso; have := congrArg μ.val h; rw [μ.property, h03] at this; cases this
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
          · rw [h, degPi2Rank_cln2_1 h4 hk]
          · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      have hadj02 : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 0) (mkPi2Cln j 2) := by
        change mkPi2Cln j 2 ∈ degPi2Pref φ hk (mkPi2Cln j 0); simp [degPi2Pref]
      refine hst.2 (mkPi2Cln j 0) (mkPi2Cln j 2) ⟨hadj02, ?_, ?_, ?_⟩
      · intro h; rw [h03] at h; cases h
      · rw [h03, degPi2Rank_cln0_2 h4 hk, degPi2Rank_cln0_3 h4 hk]; omega
      · rw [degPi2Rank_cln2_0 h4 hk]; omega
    · exact h32
  have hc23 : μ.val (mkPi2Cln j 2) = mkPi2Cln j 3 := by
    have := congrArg μ.val hc32; rw [μ.property] at this; exact this.symm
  -- Step 3: `c₀(j)` must match `c₁(j)` (else `(c₀(j), c₃(j))` k-blocks).
  have hc01 : μ.val (mkPi2Cln j 0) = mkPi2Cln j 1 := by
    by_contra hne01
    have hc0_ge : 2 * k + 2 ≤
        (degPi2Profile φ h4 hk).rank (mkPi2Cln j 0) (μ.val (mkPi2Cln j 0)) := by
      rcases hst.1 (mkPi2Cln j 0) with h0self | h0adj
      · rw [h0self, degPi2Rank_cln0_self h4 hk]; omega
      · change μ.val (mkPi2Cln j 0) ∈ degPi2Pref φ hk (mkPi2Cln j 0) at h0adj
        simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h0adj
        rcases h0adj with (((((h | h) | hpad) | h) | hpad) | (h | h)) | hpad
        · exact absurd h hne01
        · exfalso; have := congrArg μ.val h; rw [μ.property, hc23] at this; cases this
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
        · exfalso; have := congrArg μ.val h; rw [μ.property, hc32] at this; cases this
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
        · rw [h, degPi2Rank_cln0_real h4 hk]
        · rw [h, degPi2Rank_cln0_next1 h4 hk]; omega
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
    have hadj03 : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 0) (mkPi2Cln j 3) := by
      change mkPi2Cln j 3 ∈ degPi2Pref φ hk (mkPi2Cln j 0); simp [degPi2Pref]
    refine hst.2 (mkPi2Cln j 0) (mkPi2Cln j 3) ⟨hadj03, ?_, ?_, ?_⟩
    · intro h; have := congrArg μ.val h; rw [μ.property, hc32] at this; cases this
    · rw [degPi2Rank_cln0_3 h4 hk]; omega
    · rw [hc32, degPi2Rank_cln3_0 h4 hk, degPi2Rank_cln3_2 h4 hk]; omega
  exact ⟨hc01, hc23⟩

/-- No real vertex is matched to a ring vertex in any `k`-stable matching. -/
theorem degPi2_real_not_cln_of_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (r : QRealV φ) (j : Fin (qRingLen φ)) (i : Fin 4) :
    μ.val (mkPi2Real r) ≠ mkPi2Cln j i := by
  intro h
  obtain ⟨h01, h23⟩ := degPi2_cln_locked_of_isKStable h4 hk hst j
  have h10 : μ.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by
    have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
  have h32 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
    have := congrArg μ.val h23; rw [μ.property] at this; exact this.symm
  have hrev := congrArg μ.val h; rw [μ.property] at hrev
  fin_cases i
  · change mkPi2Real r = μ.val (mkPi2Cln j 0) at hrev; rw [h01] at hrev; cases hrev
  · change mkPi2Real r = μ.val (mkPi2Cln j 1) at hrev; rw [h10] at hrev; cases hrev
  · change mkPi2Real r = μ.val (mkPi2Cln j 2) at hrev; rw [h23] at hrev; cases hrev
  · change mkPi2Real r = μ.val (mkPi2Cln j 3) at hrev; rw [h32] at hrev; cases hrev

/-! ### Real-Vertex Exact Ranks -/

private theorem degPi2Rank_real_cln0 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (r : QRealV φ) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real r) (mkPi2Cln (qRingOfReal φ r) 0) = 1 :=
  degPi2Rank_of_split h4 hk (l₁ := []) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)

private theorem degPi2Rank_real_cln1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (r : QRealV φ) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real r) (mkPi2Cln (qRingOfReal φ r) 1) =
      k + (realCorePi2 φ k r).length + 1 := by
  have hpb := length_pbIdx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k) ++
      realCorePi2 φ k r) (l₂ := _) (by simp [degPi2Pref, List.append_assoc]; rfl)]
  simp [length_privPi2, hpb]; omega

private theorem degPi2Rank_real_self {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (r : QRealV φ) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real r) (mkPi2Real r) =
      2 * k + (realCorePi2 φ k r).length + 1 := by
  have hpb := length_pbIdx hk; have hp2 := length_p2Idx hk
  rw [degPi2Rank_self h4 hk]; simp [degPi2Pref, length_privPi2, hpb, hp2]; omega

private theorem degPi2Rank_real_of_core_split {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {r : QRealV φ} {y : DegPi2V φ k} {l₁ l₂ : List (DegPi2V φ k)}
    (hcore : realCorePi2 φ k r = l₁ ++ y :: l₂) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real r) y = k + l₁.length + 1 := by
  have hpb := length_pbIdx hk
  rw [degPi2Rank_of_split h4 hk
    (l₁ := [mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k) ++ l₁)
    (l₂ := l₂ ++ [mkPi2Cln (qRingOfReal φ r) 1] ++ privPi2 (Sum.inr (Sum.inr r)) (p2Idx k))
    (by simp [degPi2Pref, hcore, List.append_assoc])]
  simp [length_privPi2, hpb]; omega

private theorem degPi2Rank_yU_sameV {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, true⟩))
      (mkPi2Real (Sum.inl ⟨v, i, false⟩)) = k + 1 := by
  rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp

private theorem degPi2Rank_yU_occ {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) (c : Fin φ.clauses.length) (s : Fin 3)
    (hocc : yOccOf φ ⟨v, i, true⟩ = some (c, s)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, true⟩))
      (mkPi2Real (Sum.inr (c, .w s))) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inl ⟨v, i, false⟩)] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, true⟩))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, degPi2YOccW, hocc, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_yU_prevV {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, true⟩))
      (mkPi2Real (Sum.inl ⟨v, cycPrev (two_le_yVarLen φ v) i, false⟩)) =
      3 * k + (degPi2YOccW φ k ⟨v, i, true⟩).length := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inl ⟨v, i, false⟩)] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, true⟩))) (p0Idx k) ++
      degPi2YOccW φ k ⟨v, i, true⟩ ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, true⟩))) (p1Idx k)) (l₂ := [])
    (by simp [realCorePi2, List.append_assoc])]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_yV_nextU {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, false⟩))
      (mkPi2Real (Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩)) = k + 1 := by
  rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp

private theorem degPi2Rank_yV_occ {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) (c : Fin φ.clauses.length) (s : Fin 3)
    (hocc : yOccOf φ ⟨v, i, false⟩ = some (c, s)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, false⟩))
      (mkPi2Real (Sum.inr (c, .w s))) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩)] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, false⟩))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, degPi2YOccW, hocc, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_yV_sameU {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, false⟩))
      (mkPi2Real (Sum.inl ⟨v, i, true⟩)) =
      3 * k + (degPi2YOccW φ k ⟨v, i, false⟩).length := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩)] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, false⟩))) (p0Idx k) ++
      degPi2YOccW φ k ⟨v, i, false⟩ ++
      privPi2 (Sum.inr (Sum.inr (Sum.inl ⟨v, i, false⟩))) (p1Idx k)) (l₂ := [])
    (by simp [realCorePi2, List.append_assoc])]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_w_w1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w s)))
      (mkPi2Real (Sum.inr (c, .w (s + 1)))) = k + 1 := by
  rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]; simp

private theorem degPi2Rank_w_w2 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w s)))
      (mkPi2Real (Sum.inr (c, .w (s + 2)))) = k + 2 := by
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .w (s + 1)))]) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]; simp

private theorem degPi2Rank_w_port {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w s))) (degPi2Port φ k c s) =
      2 * k + 2 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .w (s + 1))), mkPi2Real (Sum.inr (c, .w (s + 2)))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .w s)))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_w_d {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w s)))
      (mkPi2Real (Sum.inr (c, .d))) = 3 * k + 2 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .w (s + 1))), mkPi2Real (Sum.inr (c, .w (s + 2)))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .w s)))) (p0Idx k) ++
      [degPi2Port φ k c s] ++ privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .w s)))) (p1Idx k)) (l₂ := [])
    (by simp [realCorePi2, List.append_assoc])]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_d_w {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .d)))
      (mkPi2Real (Sum.inr (c, .w s))) = k + s.val + 1 := by
  fin_cases s
  · rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
      (by simp [realCorePi2, List.append_assoc]; rfl)]; simp
  · rw [degPi2Rank_real_of_core_split h4 hk
      (l₁ := [mkPi2Real (Sum.inr (c, .w 0))]) (l₂ := _)
      (by simp [realCorePi2, List.append_assoc]; rfl)]; simp
  · rw [degPi2Rank_real_of_core_split h4 hk
      (l₁ := [mkPi2Real (Sum.inr (c, .w 0)), mkPi2Real (Sum.inr (c, .w 1))]) (l₂ := _)
      (by simp [realCorePi2, List.append_assoc]; rfl)]; simp

private theorem degPi2Rank_d_b {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .d)))
      (mkPi2Real (Sum.inr (c, .b))) = 2 * k + 3 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .w 0)), mkPi2Real (Sum.inr (c, .w 1)),
      mkPi2Real (Sum.inr (c, .w 2))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .d)))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_d_c {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .d)))
      (mkPi2Real (Sum.inr (c, .c))) = 3 * k + 3 := by
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .w 0)), mkPi2Real (Sum.inr (c, .w 1)),
      mkPi2Real (Sum.inr (c, .w 2))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .d)))) (p0Idx k) ++
      [mkPi2Real (Sum.inr (c, .b))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .d)))) (p1Idx k)) (l₂ := [])
    (by simp [realCorePi2, List.append_assoc])]
  simp [length_privPi2, hp0, hp1]; omega

private theorem degPi2Rank_b_c {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .b)))
      (mkPi2Real (Sum.inr (c, .c))) = k + 1 := by
  rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]; simp

private theorem degPi2Rank_b_d {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .b)))
      (mkPi2Real (Sum.inr (c, .d))) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .c))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .b)))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

private theorem degPi2Rank_c_d {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .c)))
      (mkPi2Real (Sum.inr (c, .d))) = k + 1 := by
  rw [degPi2Rank_real_of_core_split h4 hk (l₁ := []) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]; simp

private theorem degPi2Rank_c_b {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (c : Fin φ.clauses.length) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .c)))
      (mkPi2Real (Sum.inr (c, .b))) = 2 * k + 1 := by
  have hp0 := length_p0Idx hk
  rw [degPi2Rank_real_of_core_split h4 hk
    (l₁ := [mkPi2Real (Sum.inr (c, .d))] ++
      privPi2 (Sum.inr (Sum.inr (Sum.inr (c, .c)))) (p0Idx k)) (l₂ := _)
    (by simp [realCorePi2, List.append_assoc]; rfl)]
  simp [length_privPi2, hp0]; omega

/-! ### Clause, Pin, and Existential-Cycle Rigidity in `k`-Stable Matchings -/

private theorem degPi2_clause_rigidity {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (c : Fin φ.clauses.length) :
    ∃ jc : Fin 3,
      μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .w jc)) ∧
      μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .c)) ∧
      μ.val (mkPi2Real (Sum.inr (c, .w (jc + 1)))) = mkPi2Real (Sum.inr (c, .w (jc + 2))) := by
  have hnp := degPi2_nonpad_not_pad_of_isKStable h4 hk hst
  have hnc := degPi2_real_not_cln_of_isKStable h4 hk hst
  have hb_opts : μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .b)) ∨
      μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .c)) ∨
      μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .d)) := by
    rcases hst.1 (mkPi2Real (Sum.inr (c, .b))) with h | h
    · exact Or.inl h
    · change _ ∈ degPi2Pref φ hk _ at h
      simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with (((h | hpad) | (((h | hpad) | h) | hpad)) | h) | hpad
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inl h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  have hc_opts : μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .c)) ∨
      μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .d)) ∨
      μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .b)) := by
    rcases hst.1 (mkPi2Real (Sum.inr (c, .c))) with h | h
    · exact Or.inl h
    · change _ ∈ degPi2Pref φ hk _ at h
      simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with (((h | hpad) | (((h | hpad) | h) | hpad)) | h) | hpad
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inl h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  have hd_opts : μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .d)) ∨
      (∃ s : Fin 3, μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .w s))) ∨
      μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .b)) ∨
      μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .c)) := by
    rcases hst.1 (mkPi2Real (Sum.inr (c, .d))) with h | h
    · exact Or.inl h
    · change _ ∈ degPi2Pref φ hk _ at h
      simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with (((h | hpad) | (((((h | h | h) | hpad) | h) | hpad) | h)) | h) | hpad
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inl ⟨0, h⟩)
      · exact Or.inr (Or.inl ⟨1, h⟩)
      · exact Or.inr (Or.inl ⟨2, h⟩)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  have hadj_bc : (degPi2Graph φ h4 hk).Adj
      (mkPi2Real (Sum.inr (c, .b))) (mkPi2Real (Sum.inr (c, .c))) := by
    change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2]
  have hadj_cd : (degPi2Graph φ h4 hk).Adj
      (mkPi2Real (Sum.inr (c, .c))) (mkPi2Real (Sum.inr (c, .d))) := by
    change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2]
  have hadj_db : (degPi2Graph φ h4 hk).Adj
      (mkPi2Real (Sum.inr (c, .d))) (mkPi2Real (Sum.inr (c, .b))) := by
    change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2]
  have hlen_b : (realCorePi2 φ k (Sum.inr (c, .b))).length = 2 * k := by
    have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
    simp [realCorePi2, length_privPi2, hp0, hp1]; omega
  have hlen_c : (realCorePi2 φ k (Sum.inr (c, .c))).length = 2 * k := by
    have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
    simp [realCorePi2, length_privPi2, hp0, hp1]; omega
  have hlen_d : (realCorePi2 φ k (Sum.inr (c, .d))).length = 2 * k + 3 := by
    have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
    simp [realCorePi2, length_privPi2, hp0, hp1]; omega
  -- Rule out `d = b`, `d = c`, `d = d` via the 3-cycle `(d, b, c)`
  have hd_w : ∃ jc : Fin 3, μ.val (mkPi2Real (Sum.inr (c, .d))) = mkPi2Real (Sum.inr (c, .w jc)) := by
    rcases hd_opts with hdd | hw | hdb | hdc
    · -- `d` single: if `b` matches `c` then `(c, d)` blocks; else `(b, c)` or `(d, b)` blocks
      exfalso
      rcases hc_opts with hcc | hcd | hcb
      · refine hst.2 _ _ ⟨hadj_cd, by rw [hcc]; simp [mkPi2Real], ?_, ?_⟩
        · rw [hcc, degPi2Rank_c_d h4 hk, degPi2Rank_real_self h4 hk, hlen_c]; omega
        · rw [hdd, degPi2Rank_d_c h4 hk, degPi2Rank_real_self h4 hk, hlen_d]; omega
      · have := congrArg μ.val hcd; rw [μ.property, hdd] at this; cases this
      · refine hst.2 _ _ ⟨hadj_cd, by rw [hcb]; simp [mkPi2Real], ?_, ?_⟩
        · rw [hcb, degPi2Rank_c_d h4 hk, degPi2Rank_c_b h4 hk]; omega
        · rw [hdd, degPi2Rank_d_c h4 hk, degPi2Rank_real_self h4 hk, hlen_d]; omega
    · exact hw
    · -- `d` matches `b` -> `c` is single -> `(b, c)` blocks.
      exfalso
      have hbd : μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .d)) := by
        have := congrArg μ.val hdb; rw [μ.property] at this; exact this.symm
      have hcc : μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .c)) := by
        rcases hc_opts with h | h | h
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hdb] at this; cases this
        · have := congrArg μ.val h; rw [μ.property, hbd] at this; cases this
      refine hst.2 _ _ ⟨hadj_bc, by rw [hbd]; simp [mkPi2Real], ?_, ?_⟩
      · rw [hbd, degPi2Rank_b_c h4 hk, degPi2Rank_b_d h4 hk]; omega
      · rw [hcc, degPi2Rank_c_b h4 hk, degPi2Rank_real_self h4 hk, hlen_c]; omega
    · -- `d` matches `c` -> `b` is single -> `(d, b)` blocks.
      exfalso
      have hcd : μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .d)) := by
        have := congrArg μ.val hdc; rw [μ.property] at this; exact this.symm
      have hbb : μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .b)) := by
        rcases hb_opts with h | h | h
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hcd] at this; cases this
        · have := congrArg μ.val h; rw [μ.property, hdc] at this; cases this
      refine hst.2 _ _ ⟨hadj_db, by rw [hdc]; simp [mkPi2Real], ?_, ?_⟩
      · rw [hdc, degPi2Rank_d_b h4 hk, degPi2Rank_d_c h4 hk]; omega
      · rw [hbb, degPi2Rank_b_d h4 hk, degPi2Rank_real_self h4 hk, hlen_b]; omega
  obtain ⟨jc, hdjc⟩ := hd_w
  -- `b` must match `c` (else both single and `(b, c)` blocks)
  have hbc : μ.val (mkPi2Real (Sum.inr (c, .b))) = mkPi2Real (Sum.inr (c, .c)) := by
    rcases hb_opts with hbb | hbc | hbd
    · exfalso
      have hcc : μ.val (mkPi2Real (Sum.inr (c, .c))) = mkPi2Real (Sum.inr (c, .c)) := by
        rcases hc_opts with h | h | h
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hdjc] at this; cases this
        · have := congrArg μ.val h; rw [μ.property, hbb] at this; cases this
      refine hst.2 _ _ ⟨hadj_bc, by rw [hbb]; simp [mkPi2Real], ?_, ?_⟩
      · rw [hbb, degPi2Rank_b_c h4 hk, degPi2Rank_real_self h4 hk, hlen_b]; omega
      · rw [hcc, degPi2Rank_c_b h4 hk, degPi2Rank_real_self h4 hk, hlen_c]; omega
    · exact hbc
    · exfalso; have := congrArg μ.val hbd; rw [μ.property, hdjc] at this; cases this
  -- `w_{jc+1}` must match `w_{jc+2}` (else `(w_{jc+1}, w_{jc+2})` blocks)
  have hwjc : μ.val (mkPi2Real (Sum.inr (c, .w jc))) = mkPi2Real (Sum.inr (c, .d)) := by
    have := congrArg μ.val hdjc; rw [μ.property] at this; exact this.symm
  have hw12 : μ.val (mkPi2Real (Sum.inr (c, .w (jc + 1)))) =
      mkPi2Real (Sum.inr (c, .w (jc + 2))) := by
    by_contra hne
    have hrk_w : ∀ s : Fin 3, s ≠ jc →
        μ.val (mkPi2Real (Sum.inr (c, .w s))) ≠ mkPi2Real (Sum.inr (c, .w (s + 1))) →
        μ.val (mkPi2Real (Sum.inr (c, .w s))) ≠ mkPi2Real (Sum.inr (c, .w (s + 2))) →
        2 * k + 2 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w s)))
          (μ.val (mkPi2Real (Sum.inr (c, .w s)))) := by
      intro s hs h1 h2
      rcases hst.1 (mkPi2Real (Sum.inr (c, .w s))) with hself | hadj
      · have hlen_w : (realCorePi2 φ k (Sum.inr (c, .w s))).length = 2 * k + 2 := by
          have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
          simp [realCorePi2, length_privPi2, hp0, hp1]; omega
        rw [hself, degPi2Rank_real_self h4 hk, hlen_w]; omega
      · change _ ∈ degPi2Pref φ hk _ at hadj
        simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj
        rcases hadj with (((h | hpad) | (((((h | h) | hpad) | h) | hpad) | h)) | h) | hpad
        · exact absurd h (hnc _ _ _)
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
        · exact absurd h h1
        · exact absurd h h2
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
        · rw [h, degPi2Rank_w_port h4 hk]
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
        · rw [h, degPi2Rank_w_d h4 hk]; omega
        · exact absurd h (hnc _ _ _)
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
    have h1_not_jc : μ.val (mkPi2Real (Sum.inr (c, .w (jc + 1)))) ≠
        mkPi2Real (Sum.inr (c, .w jc)) := by
      intro h; have := congrArg μ.val h; rw [μ.property, hwjc] at this; cases this
    have h2_not_jc : μ.val (mkPi2Real (Sum.inr (c, .w (jc + 2)))) ≠
        mkPi2Real (Sum.inr (c, .w jc)) := by
      intro h; have := congrArg μ.val h; rw [μ.property, hwjc] at this; cases this
    have h2_not_1 : μ.val (mkPi2Real (Sum.inr (c, .w (jc + 2)))) ≠
        mkPi2Real (Sum.inr (c, .w (jc + 1))) := by
      intro h; have := congrArg μ.val h; rw [μ.property] at this; exact hne this.symm
    have hs11 : jc + 1 + 1 = jc + 2 := by fin_cases jc <;> decide
    have hs12 : jc + 1 + 2 = jc := by fin_cases jc <;> decide
    have hs21 : jc + 2 + 1 = jc := by fin_cases jc <;> decide
    have hs22 : jc + 2 + 2 = jc + 1 := by fin_cases jc <;> decide
    have hr1 : 2 * k + 2 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w (jc + 1))))
        (μ.val (mkPi2Real (Sum.inr (c, .w (jc + 1))))) :=
      hrk_w (jc + 1) (by fin_cases jc <;> decide) (by rw [hs11]; exact hne) (by rw [hs12]; exact h1_not_jc)
    have hr2 : 2 * k + 2 ≤ (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inr (c, .w (jc + 2))))
        (μ.val (mkPi2Real (Sum.inr (c, .w (jc + 2))))) :=
      hrk_w (jc + 2) (by fin_cases jc <;> decide) (by rw [hs21]; exact h2_not_jc) (by rw [hs22]; exact h2_not_1)
    have hadj12 : (degPi2Graph φ h4 hk).Adj
        (mkPi2Real (Sum.inr (c, .w (jc + 1)))) (mkPi2Real (Sum.inr (c, .w (jc + 2)))) := by
      change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2, hs11]
    refine hst.2 _ _ ⟨hadj12, hne, ?_, ?_⟩
    · have := degPi2Rank_w_w1 h4 hk c (jc + 1); rw [hs11] at this; omega
    · have := degPi2Rank_w_w2 h4 hk c (jc + 2); rw [hs22] at this; omega
  exact ⟨jc, hdjc, hbc, hw12⟩

/-- Corollary: no clause vertex `w_{c, s}` is matched outside its own clause gadget in a
`k`-stable matching. -/
private theorem degPi2_w_matched_in_clause {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ)
    (c : Fin φ.clauses.length) (s : Fin 3) :
    ∃ cn : ClauseNode, μ.val (mkPi2Real (Sum.inr (c, .w s))) = mkPi2Real (Sum.inr (c, cn)) := by
  obtain ⟨jc, hdjc, _, hw12⟩ := degPi2_clause_rigidity h4 hk hst c
  have hcase : s = jc ∨ s = jc + 1 ∨ s = jc + 2 := by fin_cases jc <;> fin_cases s <;> decide
  rcases hcase with rfl | rfl | rfl
  · have := congrArg μ.val hdjc; rw [μ.property] at this; exact ⟨.d, this.symm⟩
  · exact ⟨.w (jc + 2), hw12⟩
  · have := congrArg μ.val hw12; rw [μ.property] at this; exact ⟨.w (jc + 1), this.symm⟩

private theorem degPi2_pin_rigidity {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ) (v : Fin φ.numX) :
    (μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∧ μ.val (mkPi2Pin v .f) = mkPi2Pin v .f) ∨
    (μ.val (mkPi2Pin v .p) = mkPi2Pin v .f ∧ μ.val (mkPi2Pin v .t) = mkPi2Pin v .t) := by
  have hnp := degPi2_nonpad_not_pad_of_isKStable h4 hk hst
  have hlit_free : ∀ pol : Bool,
      μ.val (mkPi2Pin v (if pol then .t else .f)) ≠ mkPi2Pin v .p →
      μ.val (mkPi2Pin v (if pol then .t else .f)) = mkPi2Pin v (if pol then .t else .f) := by
    intro pol hnep
    rcases hst.1 (mkPi2Pin v (if pol then .t else .f)) with hself | hadj
    · exact hself
    · exfalso
      cases pol <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at hadj hnep
        change _ ∈ degPi2Pref φ hk _ at hadj
        simp only [degPi2Pref, degPi2XOccW, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map] at hadj
        rcases hadj with ((h | hpad) | ⟨⟨c, s⟩, _, hw⟩) | hpad
        · exact hnep h
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
        · obtain ⟨cn, hcn⟩ := degPi2_w_matched_in_clause h4 hk hst c s
          have h1 := congrArg μ.val hw.symm; rw [μ.property, hcn] at h1; cases h1
        · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp)
  rcases degPi2_pins_locked_of_isKStable h4 hk hst v with ht | hf
  · left; refine ⟨ht, hlit_free false ?_⟩
    intro h; have := congrArg μ.val h; rw [μ.property, ht] at this; cases this
  · right; refine ⟨hf, hlit_free true ?_⟩
    intro h; have := congrArg μ.val h; rw [μ.property, hf] at this; cases this

private theorem degPi2_yvar_rigidity {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ) (v : Fin φ.numY) :
    (∀ i : Fin (yVarLen φ v),
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, i, false⟩)) ∨
    (∀ i : Fin (yVarLen φ v),
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) =
        mkPi2Real (Sum.inl ⟨v, cycPrev (two_le_yVarLen φ v) i, false⟩)) := by
  have hm := two_le_yVarLen φ v
  have hnp := degPi2_nonpad_not_pad_of_isKStable h4 hk hst
  have hnc := degPi2_real_not_cln_of_isKStable h4 hk hst
  have hp0 := length_p0Idx hk; have hp1 := length_p1Idx hk
  have hu_opts : ∀ i : Fin (yVarLen φ v),
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, i, true⟩) ∨
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, i, false⟩) ∨
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, cycPrev hm i, false⟩) := by
    intro i
    rcases hst.1 (mkPi2Real (Sum.inl ⟨v, i, true⟩)) with hself | hadj
    · exact Or.inl hself
    · change _ ∈ degPi2Pref φ hk _ at hadj
      simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hadj
      rcases hadj with (((h | hpad) | ((((h | hpad) | hocc) | hpad) | h)) | h) | hpad
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inl h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · unfold degPi2YOccW at hocc
        cases hyo : yOccOf φ ⟨v, i, true⟩ with
        | none => rw [hyo] at hocc; simp at hocc
        | some o =>
          rw [hyo] at hocc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hocc
          obtain ⟨cn, hcn⟩ := degPi2_w_matched_in_clause h4 hk hst o.1 o.2
          have := congrArg μ.val hocc; rw [μ.property, hcn] at this; cases this
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr h)
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  have hv_opts : ∀ i : Fin (yVarLen φ v),
      μ.val (mkPi2Real (Sum.inl ⟨v, i, false⟩)) = mkPi2Real (Sum.inl ⟨v, i, false⟩) ∨
      μ.val (mkPi2Real (Sum.inl ⟨v, i, false⟩)) = mkPi2Real (Sum.inl ⟨v, cycNext hm i, true⟩) ∨
      μ.val (mkPi2Real (Sum.inl ⟨v, i, false⟩)) = mkPi2Real (Sum.inl ⟨v, i, true⟩) := by
    intro i
    rcases hst.1 (mkPi2Real (Sum.inl ⟨v, i, false⟩)) with hself | hadj
    · exact Or.inl hself
    · change _ ∈ degPi2Pref φ hk _ at hadj
      simp only [degPi2Pref, realCorePi2, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hadj
      rcases hadj with (((h | hpad) | ((((h | hpad) | hocc) | hpad) | h)) | h) | hpad
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inl h)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · unfold degPi2YOccW at hocc
        cases hyo : yOccOf φ ⟨v, i, false⟩ with
        | none => rw [hyo] at hocc; simp at hocc
        | some o =>
          rw [hyo] at hocc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hocc
          obtain ⟨cn, hcn⟩ := degPi2_w_matched_in_clause h4 hk hst o.1 o.2
          have := congrArg μ.val hocc; rw [μ.property, hcn] at this; cases this
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
      · exact Or.inr (Or.inr h)
      · exact absurd h (hnc _ _ _)
      · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact absurd hp (hnp _ _ p)
  have hlen_u : ∀ i, (realCorePi2 φ k (Sum.inl ⟨v, i, true⟩)).length =
      2 * k + (degPi2YOccW φ k ⟨v, i, true⟩).length := by
    intro i; simp [realCorePi2, length_privPi2, hp0, hp1]; omega
  have hlen_v : ∀ i, (realCorePi2 φ k (Sum.inl ⟨v, i, false⟩)).length =
      2 * k + (degPi2YOccW φ k ⟨v, i, false⟩).length := by
    intro i; simp [realCorePi2, length_privPi2, hp0, hp1]; omega
  have h_not_u_self : ∀ i, μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) ≠
      mkPi2Real (Sum.inl ⟨v, i, true⟩) := by
    intro i hself
    set p := cycPrev hm i
    have hnext : cycNext hm p = i := cycNext_cycPrev hm i
    have hvp_ge : 3 * k + (degPi2YOccW φ k ⟨v, p, false⟩).length ≤
        (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, p, false⟩))
          (μ.val (mkPi2Real (Sum.inl ⟨v, p, false⟩))) := by
      rcases hv_opts p with hps | hpn | hpu
      · rw [hps, degPi2Rank_real_self h4 hk, hlen_v]; omega
      · exfalso; rw [hnext] at hpn
        have := congrArg μ.val hpn; rw [μ.property, hself] at this
        have hb := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this))))).2)).2; cases hb
      · rw [hpu, degPi2Rank_yV_sameU h4 hk]
    have hadj : (degPi2Graph φ h4 hk).Adj
        (mkPi2Real (Sum.inl ⟨v, p, false⟩)) (mkPi2Real (Sum.inl ⟨v, i, true⟩)) := by
      change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2, hnext]
    refine hst.2 _ _ ⟨hadj, ?_, ?_, ?_⟩
    · intro h; have := congrArg μ.val h; rw [μ.property, hself] at this
      have hb := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this))))).2)).2; cases hb
    · have := degPi2Rank_yV_nextU h4 hk v p; rw [hnext] at this; omega
    · rw [hself, degPi2Rank_yU_prevV h4 hk, degPi2Rank_real_self h4 hk, hlen_u]; omega
  have h_not_v_self : ∀ i, μ.val (mkPi2Real (Sum.inl ⟨v, i, false⟩)) ≠
      mkPi2Real (Sum.inl ⟨v, i, false⟩) := by
    intro i hself
    have hui_ge : 3 * k + (degPi2YOccW φ k ⟨v, i, true⟩).length ≤
        (degPi2Profile φ h4 hk).rank (mkPi2Real (Sum.inl ⟨v, i, true⟩))
          (μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩))) := by
      rcases hu_opts i with hus | huv | hup
      · exact absurd hus (h_not_u_self i)
      · exfalso; have := congrArg μ.val huv; rw [μ.property, hself] at this; cases this
      · rw [hup, degPi2Rank_yU_prevV h4 hk]
    have hadj : (degPi2Graph φ h4 hk).Adj
        (mkPi2Real (Sum.inl ⟨v, i, true⟩)) (mkPi2Real (Sum.inl ⟨v, i, false⟩)) := by
      change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref, realCorePi2]
    refine hst.2 _ _ ⟨hadj, ?_, ?_, ?_⟩
    · intro h; have := congrArg μ.val h; rw [μ.property, hself] at this
      have hb := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this))))).2)).2; cases hb
    · rw [degPi2Rank_yU_sameV h4 hk]; omega
    · rw [hself, degPi2Rank_yV_sameU h4 hk, degPi2Rank_real_self h4 hk, hlen_v]; omega
  -- Perfect matching on the even cycle: propagate one step.
  have hstep_t : ∀ i, μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, i, false⟩) →
      μ.val (mkPi2Real (Sum.inl ⟨v, cycNext hm i, true⟩)) =
        mkPi2Real (Sum.inl ⟨v, cycNext hm i, false⟩) := by
    intro i hi
    have hvi : μ.val (mkPi2Real (Sum.inl ⟨v, i, false⟩)) = mkPi2Real (Sum.inl ⟨v, i, true⟩) := by
      have := congrArg μ.val hi; rw [μ.property] at this; exact this.symm
    rcases hu_opts (cycNext hm i) with hs | ht | hp
    · exact absurd hs (h_not_u_self _)
    · exact ht
    · exfalso; rw [cycPrev_cycNext hm i] at hp
      have := congrArg μ.val hp; rw [μ.property, hvi] at this
      have heq := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this))))).2)).1
      exact cycNext_ne hm i heq
  have hstep_f : ∀ i,
      μ.val (mkPi2Real (Sum.inl ⟨v, i, true⟩)) = mkPi2Real (Sum.inl ⟨v, cycPrev hm i, false⟩) →
      μ.val (mkPi2Real (Sum.inl ⟨v, cycPrev hm i, true⟩)) =
        mkPi2Real (Sum.inl ⟨v, cycPrev hm (cycPrev hm i), false⟩) := by
    intro i hi
    have hvp : μ.val (mkPi2Real (Sum.inl ⟨v, cycPrev hm i, false⟩)) =
        mkPi2Real (Sum.inl ⟨v, i, true⟩) := by
      have := congrArg μ.val hi; rw [μ.property] at this; exact this.symm
    rcases hu_opts (cycPrev hm i) with hs | ht | hp
    · exact absurd hs (h_not_u_self _)
    · exfalso; have := congrArg μ.val ht; rw [μ.property, hvp] at this
      have heq := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this))))).2)).1
      exact cycPrev_ne hm i heq
    · exact hp
  let i0 : Fin (yVarLen φ v) := ⟨0, by omega⟩
  rcases hu_opts i0 with hs | ht | hf
  · exact absurd hs (h_not_u_self i0)
  · left
    have hwalk : ∀ n : ℕ, (hn : n < yVarLen φ v) →
        μ.val (mkPi2Real (Sum.inl ⟨v, ⟨n, hn⟩, true⟩)) =
          mkPi2Real (Sum.inl ⟨v, ⟨n, hn⟩, false⟩) := by
      intro n; induction n with
      | zero => intro _; exact ht
      | succ m ih =>
        intro hm'
        have hm1 : m < yVarLen φ v := by omega
        have hstep := hstep_t ⟨m, hm1⟩ (ih hm1)
        have hnx : cycNext hm ⟨m, hm1⟩ = ⟨m + 1, hm'⟩ := by
          apply Fin.ext; simp [cycNext, Nat.mod_eq_of_lt hm']
        rwa [hnx] at hstep
    intro i; exact hwalk i.val i.isLt
  · right
    have hwalk : ∀ n : ℕ, (hn : n < yVarLen φ v) →
        μ.val (mkPi2Real (Sum.inl ⟨v, ⟨yVarLen φ v - 1 - n, by omega⟩, true⟩)) =
          mkPi2Real (Sum.inl ⟨v, cycPrev hm ⟨yVarLen φ v - 1 - n, by omega⟩, false⟩) := by
      intro n; induction n with
      | zero =>
        intro _
        have hstep := hstep_f i0 hf
        have hp0' : cycPrev hm i0 = ⟨yVarLen φ v - 1 - 0, by omega⟩ := by
          apply Fin.ext; simp [cycPrev, i0, Nat.mod_eq_of_lt (show yVarLen φ v - 1 < yVarLen φ v by omega)]
        rwa [hp0'] at hstep
      | succ m ih =>
        intro hm'
        have hm1 : m < yVarLen φ v := by omega
        have hstep := hstep_f ⟨yVarLen φ v - 1 - m, by omega⟩ (ih hm1)
        have hp' : cycPrev hm ⟨yVarLen φ v - 1 - m, by omega⟩ =
            ⟨yVarLen φ v - 1 - (m + 1), by omega⟩ := by
          apply Fin.ext; simp only [cycPrev]
          have h1 : yVarLen φ v - 1 - m + yVarLen φ v - 1 =
              (yVarLen φ v - 1 - (m + 1)) + yVarLen φ v := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rwa [hp'] at hstep
    intro i
    have hle : yVarLen φ v - 1 - i.val < yVarLen φ v := by omega
    have hwi := hwalk (yVarLen φ v - 1 - i.val) hle
    have hi_eq : (⟨yVarLen φ v - 1 - (yVarLen φ v - 1 - i.val), by omega⟩ : Fin (yVarLen φ v)) = i := by
      apply Fin.ext; dsimp only; omega
    rwa [hi_eq] at hwi

/-- Soundness (`k ≥ 1`): every `k`-stable matching locks every universal pin `p_v` to `t_v` or
`f_v`, and the induced assignment `x(v) := (μ(p_v) = t_v)` extends to a satisfying `(x, y)`. -/
theorem degPi2_isKStable_sound {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hst : IsKStable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ) :
    (∀ v : Fin φ.numX, μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∨
      μ.val (mkPi2Pin v .p) = mkPi2Pin v .f) ∧
    ∃ y : Fin φ.numY → Bool,
      φ.Holds (fun v => decide (μ.val (mkPi2Pin v .p) = mkPi2Pin v .t)) y := by
  have hpin := degPi2_pin_rigidity h4 hk hst
  refine ⟨fun v => (hpin v).imp And.left And.left, ?_⟩
  let ax : Fin φ.numX → Bool := fun v => decide (μ.val (mkPi2Pin v .p) = mkPi2Pin v .t)
  let ay : Fin φ.numY → Bool := fun v =>
    decide (μ.val (mkPi2Real (Sum.inl ⟨v, ⟨0, by have := two_le_yVarLen φ v; omega⟩, true⟩)) =
      mkPi2Real (Sum.inl ⟨v, ⟨0, by have := two_le_yVarLen φ v; omega⟩, false⟩))
  refine ⟨ay, fun c => ?_⟩
  obtain ⟨jc, hdjc, _, _⟩ := degPi2_clause_rigidity h4 hk hst c
  have hwjc : μ.val (mkPi2Real (Sum.inr (c, .w jc))) = mkPi2Real (Sum.inr (c, .d)) := by
    have := congrArg μ.val hdjc; rw [μ.property] at this; exact this.symm
  refine ⟨jc, ?_⟩
  cases hlit : φ.clauses[c] jc with
  | mk var pol =>
    cases var with
    | inl vx =>
      by_contra hne
      have hsingle : μ.val (mkPi2Pin vx (if pol then .t else .f)) =
          mkPi2Pin vx (if pol then .t else .f) := by
        rcases hpin vx with ⟨ht, hf⟩ | ⟨hf, ht⟩
        · have hpf : pol = false := by cases pol <;> simp_all
          subst hpf; exact hf
        · have hne_tf : μ.val (mkPi2Pin vx .p) ≠ mkPi2Pin vx .t := by
            rw [hf]; simp [mkPi2Pin]
          have hpt : pol = true := by cases pol <;> simp_all
          subst hpt; exact ht
      have hport : degPi2Port φ k c jc = mkPi2Pin vx (if pol then .t else .f) := by
        cases pol
        · exact degPi2Port_eq_pin_f φ k c jc vx hlit
        · exact degPi2Port_eq_pin_t φ k c jc vx hlit
      have hadj : (degPi2Graph φ h4 hk).Adj
          (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Pin vx (if pol then .t else .f)) := by
        change _ ∈ degPi2Pref φ hk _; rw [← hport]; simp [degPi2Pref, realCorePi2]
      have hgap := degPi2Rank_pin_lit_occ_add_le_self h4 hk vx pol c jc hlit
      refine hst.2 (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Pin vx (if pol then .t else .f))
        ⟨hadj, by rw [hwjc]; cases pol <;> simp [mkPi2Real, mkPi2Pin], ?_, ?_⟩
      · rw [hwjc, ← hport, degPi2Rank_w_port h4 hk, degPi2Rank_w_d h4 hk]; omega
      · rw [hsingle]; omega
    | inr vy =>
      by_contra hne
      have hyrig := degPi2_yvar_rigidity h4 hk hst vy
      have hm := two_le_yVarLen φ vy
      let i0 : Fin (yVarLen φ vy) := ⟨0, by omega⟩
      have hne_i0 : mkPi2Real (φ := φ) (k := k) (Sum.inl ⟨vy, cycPrev hm i0, false⟩) ≠
          mkPi2Real (Sum.inl ⟨vy, i0, false⟩) := fun h =>
        cycPrev_ne hm i0
          (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))).2)).1
      have hocc := yOccOf_yPortOf φ c jc vy pol hlit
      let i := (yPortOf φ c jc vy pol hlit).2.1
      have hport_eq : degPi2Port φ k c jc = mkPi2Real (Sum.inl (yPortOf φ c jc vy pol hlit)) :=
        degPi2Port_eq_y φ k c jc vy pol hlit
      cases pol
      · have hay : ay vy = true := by cases h : ay vy <;> simp_all
        have h_all : ∀ i', μ.val (mkPi2Real (Sum.inl ⟨vy, i', true⟩)) =
            mkPi2Real (Sum.inl ⟨vy, i', false⟩) := by
          rcases hyrig with h | h
          · exact h
          · exfalso; have h1 := h i0; simp only [ay] at hay
            exact hne_i0 (h1.symm.trans (of_decide_eq_true hay))
        have hpart : μ.val (mkPi2Real (Sum.inl ⟨vy, i, false⟩)) =
            mkPi2Real (Sum.inl ⟨vy, i, true⟩) := by
          have := congrArg μ.val (h_all i); rw [μ.property] at this; exact this.symm
        have hocc' : yOccOf φ ⟨vy, i, false⟩ = some (c, jc) := by simpa [yPortOf, i] using hocc
        have hport_v : degPi2Port φ k c jc = mkPi2Real (Sum.inl ⟨vy, i, false⟩) := by
          rw [hport_eq]; simp [yPortOf, i]
        have hadj : (degPi2Graph φ h4 hk).Adj
            (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Real (Sum.inl ⟨vy, i, false⟩)) := by
          change _ ∈ degPi2Pref φ hk _; rw [← hport_v]; simp [degPi2Pref, realCorePi2]
        refine hst.2 (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Real (Sum.inl ⟨vy, i, false⟩))
          ⟨hadj, by rw [hwjc]; simp [mkPi2Real], ?_, ?_⟩
        · rw [hwjc, ← hport_v, degPi2Rank_w_port h4 hk, degPi2Rank_w_d h4 hk]; omega
        · rw [hpart, degPi2Rank_yV_occ h4 hk vy i c jc hocc', degPi2Rank_yV_sameU h4 hk vy i]
          simp [degPi2YOccW, hocc']; omega
      · have hay : ay vy = false := by cases h : ay vy <;> simp_all
        have h_all : ∀ i', μ.val (mkPi2Real (Sum.inl ⟨vy, i', true⟩)) =
            mkPi2Real (Sum.inl ⟨vy, cycPrev hm i', false⟩) := by
          rcases hyrig with h | h
          · exfalso; have h1 := h i0; simp only [ay] at hay
            exact (of_decide_eq_false hay) h1
          · exact h
        have hpart : μ.val (mkPi2Real (Sum.inl ⟨vy, i, true⟩)) =
            mkPi2Real (Sum.inl ⟨vy, cycPrev hm i, false⟩) := h_all i
        have hocc' : yOccOf φ ⟨vy, i, true⟩ = some (c, jc) := by simpa [yPortOf, i] using hocc
        have hport_u : degPi2Port φ k c jc = mkPi2Real (Sum.inl ⟨vy, i, true⟩) := by
          rw [hport_eq]; simp [yPortOf, i]
        have hadj : (degPi2Graph φ h4 hk).Adj
            (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Real (Sum.inl ⟨vy, i, true⟩)) := by
          change _ ∈ degPi2Pref φ hk _; rw [← hport_u]; simp [degPi2Pref, realCorePi2]
        refine hst.2 (mkPi2Real (Sum.inr (c, .w jc))) (mkPi2Real (Sum.inl ⟨vy, i, true⟩))
          ⟨hadj, by rw [hwjc]; simp [mkPi2Real], ?_, ?_⟩
        · rw [hwjc, ← hport_u, degPi2Rank_w_port h4 hk, degPi2Rank_w_d h4 hk]; omega
        · rw [hpart, degPi2Rank_yU_occ h4 hk vy i c jc hocc', degPi2Rank_yU_prevV h4 hk vy i]
          simp [degPi2YOccW, hocc']; omega

/-! ### Negative Direction: `¬ φ.ForallExists → ¬ WeakConverges` (`k ≥ 2`) -/

private def degPi2PinFun (φ : QFormula) (k : ℕ) (x : Fin φ.numX → Bool) :
    DegPi2V φ k → DegPi2V φ k
  | Sum.inl (Sum.inl (v, .p)) => mkPi2Pin v (if x v then .t else .f)
  | Sum.inl (Sum.inl (v, .t)) => if x v then mkPi2Pin v .p else mkPi2Pin v .t
  | Sum.inl (Sum.inl (v, .f)) => if x v then mkPi2Pin v .f else mkPi2Pin v .p
  | w => w

private theorem degPi2PinFun_involutive (φ : QFormula) (k : ℕ) (x : Fin φ.numX → Bool) :
    Function.Involutive (degPi2PinFun φ k x) := by
  intro z
  rcases z with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · cases nd <;> cases hx : x v <;> simp [degPi2PinFun, mkPi2Pin, hx]
  · rfl
  · rfl
  · rfl

/-- Starting matching that pins every universal variable `p_v` to `t_v` (if `x v`) or `f_v`
(if `¬ x v`) and leaves all other vertices single. -/
def degPi2PinStart (φ : QFormula) (k : ℕ) (x : Fin φ.numX → Bool) : Matching (DegPi2V φ k) :=
  ⟨⟨degPi2PinFun φ k x, degPi2PinFun φ k x,
    degPi2PinFun_involutive φ k x, degPi2PinFun_involutive φ k x⟩,
   degPi2PinFun_involutive φ k x⟩

private theorem degPi2PinStart_isAcceptable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) (x : Fin φ.numX → Bool) :
    IsAcceptable (degPi2Graph φ h4 hk) (degPi2PinStart φ k x) := by
  intro z
  rcases z with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · cases nd <;> cases hx : x v
    · right; change _ ∈ degPi2Pref φ hk _
      simp [degPi2PinStart, degPi2PinFun, hx, degPi2Pref, mkPi2Pin]
    · right; change _ ∈ degPi2Pref φ hk _
      simp [degPi2PinStart, degPi2PinFun, hx, degPi2Pref, mkPi2Pin]
    · left; simp [degPi2PinStart, degPi2PinFun, hx, mkPi2Pin]
    · right; change _ ∈ degPi2Pref φ hk _
      simp [degPi2PinStart, degPi2PinFun, hx, degPi2Pref, mkPi2Pin]
    · right; change _ ∈ degPi2Pref φ hk _
      simp [degPi2PinStart, degPi2PinFun, hx, degPi2Pref, mkPi2Pin]
    · left; simp [degPi2PinStart, degPi2PinFun, hx, mkPi2Pin]
  · left; rfl
  · left; rfl
  · left; rfl

/-- Any locked pin edge `(p_v, t_v)` or `(p_v, f_v)` has rank `≤ 2 ≤ k` at both endpoints and
therefore survives every `k`-blocking step (`k ≥ 2`). -/
private theorem degPi2_step_preserves_pin {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ μ' : Matching (DegPi2V φ k)}
    (hstep : KBlockingStep (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ')
    (v : Fin φ.numX) (b : Bool)
    (hpin : μ.val (mkPi2Pin v .p) = mkPi2Pin v (if b then .t else .f)) :
    μ'.val (mkPi2Pin v .p) = mkPi2Pin v (if b then .t else .f) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨_, a, c, hbp, rfl⟩ := hstep
  have hrev : μ.val (mkPi2Pin v (if b then .t else .f)) = mkPi2Pin v .p := by
    have := congrArg μ.val hpin; rw [μ.property] at this; exact this.symm
  have hrk_pos : ∀ z w : DegPi2V φ k, (degPi2Graph φ h4 hk1).Adj z w →
      1 ≤ (degPi2Profile φ h4 hk1).rank z w := by
    intro z w hadj; rw [degPi2Rank_of_mem h4 hk1 hadj]; omega
  have hrk_p : (degPi2Profile φ h4 hk1).rank (mkPi2Pin v .p) (μ.val (mkPi2Pin v .p)) ≤ k := by
    rw [hpin]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_p_f h4 hk1]; omega
    · simp only [↓reduceIte, degPi2Rank_pin_p_t h4 hk1]; omega
  have hrk_lit : (degPi2Profile φ h4 hk1).rank (mkPi2Pin v (if b then .t else .f))
      (μ.val (mkPi2Pin v (if b then .t else .f))) ≤ k := by
    rw [hrev]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_f_p h4 hk1]; omega
    · simp only [↓reduceIte, degPi2Rank_pin_t_p h4 hk1]; omega
  have hne_ap : a ≠ mkPi2Pin v .p := by
    intro h; subst h; have := hrk_pos _ _ hbp.1; have := hbp.2.2.1; omega
  have hne_cp : c ≠ mkPi2Pin v .p := by
    intro h; subst h; have := hrk_pos _ _ hbp.1.symm; have := hbp.2.2.2; omega
  have hne_al : a ≠ mkPi2Pin v (if b then .t else .f) := by
    intro h; subst h; have := hrk_pos _ _ hbp.1; have := hbp.2.2.1; omega
  have hne_cl : c ≠ mkPi2Pin v (if b then .t else .f) := by
    intro h; subst h; have := hrk_pos _ _ hbp.1.symm; have := hbp.2.2.2; omega
  have hne_ma : μ.val a ≠ mkPi2Pin v .p := by
    intro h; have := congrArg μ.val h; rw [μ.property, hpin] at this; exact hne_al this
  have hne_mc : μ.val c ≠ mkPi2Pin v .p := by
    intro h; have := congrArg μ.val h; rw [μ.property, hpin] at this; exact hne_cl this
  rw [blockingMove_apply_other μ _ _ hne_ap.symm hne_cp.symm hne_ma.symm hne_mc.symm, hpin]

private theorem degPi2_reach_preserves_pin {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ μ' : Matching (DegPi2V φ k)}
    (hreach : KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ')
    (v : Fin φ.numX) (b : Bool)
    (hpin : μ.val (mkPi2Pin v .p) = mkPi2Pin v (if b then .t else .f)) :
    μ'.val (mkPi2Pin v .p) = mkPi2Pin v (if b then .t else .f) := by
  induction hreach with
  | refl => exact hpin
  | tail _ hstep ih => exact degPi2_step_preserves_pin h4 hk hstep v b ih

/-- Negative direction (`k ≥ 2`): if `¬ φ.ForallExists`, then `degPi2Profile φ h4 hk1` does
not weakly `k`-converge. -/
theorem not_weakConverges_degPi2_of_not_forallExists {φ : QFormula} (h4 : 4 ≤ qRingLen φ)
    {k : ℕ} (hk : 2 ≤ k) (hnot : ¬ φ.ForallExists) :
    ¬ WeakConverges (degPi2Graph φ h4 (k := k) (by omega))
        (degPi2Profile φ h4 (k := k) (by omega)).rank k := by
  have hk1 : 1 ≤ k := by omega
  intro hwc
  have hcex : ∃ x : Fin φ.numX → Bool, ∀ y : Fin φ.numY → Bool, ¬ φ.Holds x y := by
    by_contra hall; push_neg at hall; exact hnot hall
  obtain ⟨x, hx⟩ := hcex
  obtain ⟨μ', hreach, hst⟩ := hwc (degPi2PinStart φ k x) (degPi2PinStart_isAcceptable h4 hk1 x)
  have hinv : ∀ v : Fin φ.numX, μ'.val (mkPi2Pin v .p) = mkPi2Pin v (if x v then .t else .f) :=
    fun v => degPi2_reach_preserves_pin h4 hk hreach v (x v) rfl
  obtain ⟨_, y, hy⟩ := degPi2_isKStable_sound h4 hk1 hst
  have hxeq : (fun v => decide (μ'.val (mkPi2Pin v .p) = mkPi2Pin v .t)) = x := by
    funext v; rw [hinv v]; cases x v <;> simp [mkPi2Pin]
  rw [hxeq] at hy
  exact hx y hy

/-! ## Section 4: Positive Direction (`φ.ForallExists → WeakConverges`, `k ≥ 2`) -/

/-- Every local pad pool is internally matched on opposite sides with no internal `k`-blocking
pair. -/
private def Pi2PadsLocked {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (μ : Matching (DegPi2V φ k)) : Prop :=
  (∀ u : NonPadPi2 φ, ∀ p : LocalPad k,
    ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPi2Pad u p) = mkPi2Pad u q) ∧
  (∀ u : NonPadPi2 φ, ∀ p q : LocalPad k,
    ¬ IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ
        (mkPi2Pad u p) (mkPi2Pad u q))

private def Pi2PinsLocked (φ : QFormula) (k : ℕ) (μ : Matching (DegPi2V φ k)) : Prop :=
  ∀ v : Fin φ.numX,
    μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∨ μ.val (mkPi2Pin v .p) = mkPi2Pin v .f

private def Pi2RingClosed (φ : QFormula) (k : ℕ) (μ : Matching (DegPi2V φ k))
    (j : Fin (qRingLen φ)) : Prop :=
  μ.val (mkPi2Cln j 0) = mkPi2Cln j 1 ∧ μ.val (mkPi2Cln j 2) = mkPi2Cln j 3

private def Pi2RingReady (φ : QFormula) (k : ℕ) (μ : Matching (DegPi2V φ k))
    (j : Fin (qRingLen φ)) : Prop :=
  μ.val (mkPi2Cln j 0) = mkPi2Cln j 0 ∧
  μ.val (mkPi2Cln j 1) = mkPi2Cln j 1 ∧
  μ.val (mkPi2Cln j 2) = mkPi2Cln j 3

private theorem degPi2_nonpad_not_pad_of_padsLocked {φ : QFormula} (h4 : 4 ≤ qRingLen φ)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (DegPi2V φ k)} (hpl : Pi2PadsLocked h4 hk μ)
    (u v : NonPadPi2 φ) (p : LocalPad k) :
    μ.val (Sum.inl u) ≠ mkPi2Pad v p := by
  intro h
  obtain ⟨q, _, hq⟩ := hpl.1 v p
  have := congrArg μ.val h; rw [μ.property, hq] at this; cases this

/-- A `k`-blocking move between two non-pad vertices leaves every locked pad pool unchanged. -/
private theorem degPi2_nonpad_step_preserves_padsLocked {φ : QFormula} (h4 : 4 ≤ qRingLen φ)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (DegPi2V φ k)} (hpl : Pi2PadsLocked h4 hk μ)
    {a b : NonPadPi2 φ}
    (hbp : IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ
        (Sum.inl a) (Sum.inl b)) :
    Pi2PadsLocked h4 hk (blockingMove μ hbp.1.ne hbp.2.1) := by
  have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk hpl
  have hpad_eq : ∀ u p,
      (blockingMove μ hbp.1.ne hbp.2.1).val (mkPi2Pad u p) = μ.val (mkPi2Pad u p) := by
    intro u p
    exact blockingMove_apply_other μ hbp.1.ne hbp.2.1
      (by simp [mkPi2Pad]) (by simp [mkPi2Pad])
      (fun h => hnp a u p h.symm) (fun h => hnp b u p h.symm)
  refine ⟨fun u p => ?_, fun u p q hbp' => hpl.2 u p q ?_⟩
  · rw [hpad_eq]; exact hpl.1 u p
  · exact ⟨hbp'.1, by rw [← hpad_eq]; exact hbp'.2.1,
      by rw [← hpad_eq]; exact hbp'.2.2.1, by rw [← hpad_eq]; exact hbp'.2.2.2⟩

/-- Once all pad pools are locked, no pad vertex can participate in any `k`-blocking pair. -/
private theorem degPi2_no_pad_bp_of_padsLocked {φ : QFormula} (h4 : 4 ≤ qRingLen φ)
    {k : ℕ} (hk : 1 ≤ k) {μ : Matching (DegPi2V φ k)} (hpl : Pi2PadsLocked h4 hk μ)
    (u : NonPadPi2 φ) (p : LocalPad k) (w : DegPi2V φ k) :
    ¬ IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ
        (mkPi2Pad u p) w := by
  intro hbp
  have hadj : w ∈ degPi2Pref φ hk (mkPi2Pad u p) := hbp.1
  simp only [degPi2Pref, List.mem_append, List.mem_map] at hadj
  rcases hadj with ⟨q, _, rfl⟩ | hown
  · exact hpl.2 u p q hbp
  · have hwu : w = Sum.inl u := by
      split_ifs at hown with hmem
      · simpa using hown
      · simp at hown
    subst hwu
    obtain ⟨q, hq_side, hq⟩ := hpl.1 u p
    have hrk_cur : (degPi2Profile φ h4 hk).rank (mkPi2Pad u p) (μ.val (mkPi2Pad u p)) ≤ 2 * k - 1 := by
      rw [hq]
      rcases p with ⟨i, b⟩; rcases q with ⟨j, b'⟩; dsimp only at hq_side; subst hq_side
      rw [degPi2Rank_pad_opp h4 hk u i j b]
      have := padPos_lt hk i j; omega
    have hrk_ext := degPi2Rank_pad_ext h4 hk u p (Sum.inl u) (Or.inr hbp.1) (by intro q _ h; cases h)
    have := hbp.2.2.1; omega

private theorem degPi2_kReachable_isAcceptable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {μ μ' : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hreach : KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ μ') :
    IsAcceptable (degPi2Graph φ h4 hk) μ' := by
  induction hreach with
  | refl => exact hacc
  | tail _ hstep ih =>
    obtain ⟨_, a, b, hbp, rfl⟩ := hstep
    exact blockingMove_isAcceptable ih hbp.1 hbp.2.1

/-- Stage 1: from any acceptable matching, lock every owner's local pad pool while preserving
every already-single non-pad vertex. -/
private theorem degPi2_stage1_pads {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ₀ : Matching (DegPi2V φ k)} (hacc₀ : IsAcceptable (degPi2Graph φ h4 hk) μ₀) :
    ∃ μ₁ : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ₀ μ₁ ∧
      IsAcceptable (degPi2Graph φ h4 hk) μ₁ ∧
      Pi2PadsLocked h4 hk μ₁ ∧
      (∀ w : NonPadPi2 φ, μ₀.val (Sum.inl w) = Sum.inl w → μ₁.val (Sum.inl w) = Sum.inl w) := by
  classical
  let P (S : Finset (NonPadPi2 φ)) (μ : Matching (DegPi2V φ k)) : Prop :=
    IsAcceptable (degPi2Graph φ h4 hk) μ ∧
    (∀ u ∈ S, ∀ p : LocalPad k,
      ∃ q : LocalPad k, q.2 = !p.2 ∧ μ.val (mkPi2Pad u p) = mkPi2Pad u q) ∧
    (∀ u ∈ S, ∀ p q : LocalPad k,
      ¬ IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ
          (mkPi2Pad u p) (mkPi2Pad u q)) ∧
    (∀ w : NonPadPi2 φ, μ₀.val (Sum.inl w) = Sum.inl w → μ.val (Sum.inl w) = Sum.inl w)
  have hbuild : ∀ S : Finset (NonPadPi2 φ),
      ∃ μ : Matching (DegPi2V φ k),
        KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ₀ μ ∧ P S μ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨μ₀, .refl, hacc₀, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => h⟩
    | @insert u S hu ih =>
      obtain ⟨μ, hreach, hacc, hlock, hnobp, hsing⟩ := ih
      have hemb : Function.Injective (mkPi2Pad (φ := φ) (k := k) u) := fun _ _ h =>
        (Prod.mk.inj (Sum.inr.inj h)).2
      have hadj : ∀ i j b, (degPi2Graph φ h4 hk).Adj (mkPi2Pad u (i, b)) (mkPi2Pad u (j, !b)) := by
        intro i j b; change mkPi2Pad u (j, !b) ∈ degPi2Pref φ hk (mkPi2Pad u (i, b))
        simp only [degPi2Pref, List.mem_append, List.mem_map]
        exact Or.inl ⟨(j, !b), (mem_padNeigh_iff hk _ _).mpr rfl, rfl⟩
      have hacc_int : ∀ p q, (degPi2Graph φ h4 hk).Adj (mkPi2Pad u p) (mkPi2Pad u q) →
          q.2 = !p.2 := by
        intro p q h
        change mkPi2Pad u q ∈ degPi2Pref φ hk (mkPi2Pad u p) at h
        simp only [degPi2Pref, List.mem_append, List.mem_map] at h
        rcases h with ⟨q', hq', heq⟩ | hown
        · cases (hemb heq); exact (mem_padNeigh_iff hk p q).mp hq'
        · split_ifs at hown <;> simp [mkPi2Pad] at hown
      have hrk_self : ∀ p, 2 * k ≤ (degPi2Profile φ h4 hk).rank (mkPi2Pad u p) (mkPi2Pad u p) :=
        fun p => degPi2Rank_pad_ext h4 hk u p (mkPi2Pad u p) (Or.inl rfl)
          (fun q hq h => by have := hemb h; rw [← this] at hq; cases p.2 <;> simp at hq)
      obtain ⟨μ', hstep, hlock_u, hnobp_u, hpres, _⟩ :=
        padPool_stage1_lock hk (mkPi2Pad u) hemb hacc hadj
          (fun i j b => degPi2Rank_pad_opp h4 hk u i j b)
          hacc_int hrk_self
          (fun p x hx hne => degPi2Rank_pad_ext h4 hk u p x (Or.inr hx) (fun q _ => hne q))
      have hacc' : IsAcceptable (degPi2Graph φ h4 hk) μ' :=
        degPi2_kReachable_isAcceptable h4 hk hacc hstep
      have hother : ∀ v ∈ S, ∀ p : LocalPad k, μ'.val (mkPi2Pad v p) = μ.val (mkPi2Pad v p) := by
        intro v hv p
        have hvu : v ≠ u := fun h => hu (h ▸ hv)
        refine hpres (mkPi2Pad v p) (fun q h => hvu (Prod.mk.inj (Sum.inr.inj h)).1) ?_
        intro q hq
        obtain ⟨r, _, hr⟩ := hlock v hv p
        rw [hr] at hq
        exact hvu (Prod.mk.inj (Sum.inr.inj hq)).1
      refine ⟨μ', hreach.trans hstep, hacc', ?_, ?_, ?_⟩
      · intro v hv p
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hlock_u p
        · rw [hother v hvS p]; exact hlock v hvS p
      · intro v hv p q hbp
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hnobp_u p q hbp
        · exact hnobp v hvS p q ⟨hbp.1, by rw [← hother v hvS p]; exact hbp.2.1,
            by rw [← hother v hvS p]; exact hbp.2.2.1,
            by rw [← hother v hvS q]; exact hbp.2.2.2⟩
      · intro w hw
        have hw' := hsing w hw
        rw [hpres (Sum.inl w) (fun _ h => by cases h) (fun _ h => by rw [hw'] at h; cases h), hw']
  obtain ⟨μ₁, hreach, hacc, hlock, hnobp, hsing⟩ := hbuild Finset.univ
  exact ⟨μ₁, hreach, hacc,
    ⟨fun u p => hlock u (Finset.mem_univ u) p, fun u p q => hnobp u (Finset.mem_univ u) p q⟩,
    hsing⟩

/-- Stage 1b (`k ≥ 2`): lock every unlocked universal pin `p_v` to `if x v then t_v else f_v`,
preserving every already-locked pin and every still-single pin outside the processed set. -/
private theorem degPi2_stage1b_pins {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    (x : Fin φ.numX → Bool)
    {μ₁ : Matching (DegPi2V φ k)}
    (hacc₁ : IsAcceptable (degPi2Graph φ h4 (by omega)) μ₁)
    (hpl₁ : Pi2PadsLocked h4 (by omega) μ₁) :
    ∃ μ₂ : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ₁ μ₂ ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ₂ ∧
      Pi2PadsLocked h4 (by omega) μ₂ ∧
      Pi2PinsLocked φ k μ₂ ∧
      (∀ v : Fin φ.numX, μ₁.val (mkPi2Pin v .p) = mkPi2Pin v .p →
        μ₂.val (mkPi2Pin v .p) = mkPi2Pin v (if x v then .t else .f)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let P (S : Finset (Fin φ.numX)) (μ : Matching (DegPi2V φ k)) : Prop :=
    IsAcceptable (degPi2Graph φ h4 hk1) μ ∧
    Pi2PadsLocked h4 hk1 μ ∧
    (∀ v ∈ S, μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∨ μ.val (mkPi2Pin v .p) = mkPi2Pin v .f) ∧
    (∀ v ∈ S, μ₁.val (mkPi2Pin v .p) = mkPi2Pin v .p →
      μ.val (mkPi2Pin v .p) = mkPi2Pin v (if x v then .t else .f)) ∧
    (∀ v, v ∉ S → μ₁.val (mkPi2Pin v .p) = mkPi2Pin v .p → μ.val (mkPi2Pin v .p) = mkPi2Pin v .p)
  have hbuild : ∀ S : Finset (Fin φ.numX),
      ∃ μ : Matching (DegPi2V φ k),
        KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁ μ ∧ P S μ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨μ₁, .refl, hacc₁, hpl₁, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩
    | @insert v S hvS ih =>
      obtain ⟨μ, hreach, hacc, hpl, hpins, hmatch, hrem⟩ := ih
      by_cases hv : μ.val (mkPi2Pin v .p) = mkPi2Pin v .t ∨ μ.val (mkPi2Pin v .p) = mkPi2Pin v .f
      · refine ⟨μ, hreach, hacc, hpl, ?_, ?_, ?_⟩
        · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact hv
          · exact hpins w hwS
        · intro w hw h1p; rcases Finset.mem_insert.mp hw with rfl | hwS
          · exfalso; have hps := hrem w hvS h1p
            rcases hv with ht | hf
            · rw [hps] at ht; cases ht
            · rw [hps] at hf; cases hf
          · exact hmatch w hwS h1p
        · intro w hw h1p
          exact hrem w (fun h => hw (Finset.mem_insert.mpr (Or.inr h))) h1p
      · push_neg at hv
        have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk1 hpl
        have hp_self : μ.val (mkPi2Pin v .p) = mkPi2Pin v .p := by
          rcases hacc (mkPi2Pin v .p) with hself | hadj
          · exact hself
          · exfalso; change _ ∈ degPi2Pref φ hk1 _ at hadj
            simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
            rcases hadj with (ht | hf) | hpad
            · exact hv.1 ht
            · exact hv.2 hf
            · rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
        let lit := mkPi2Pin (φ := φ) (k := k) v (if x v then .t else .f)
        have hlit_ge : k + 1 ≤ (degPi2Profile φ h4 hk1).rank lit (μ.val lit) := by
          have h := degPi2Rank_pin_lit_ge_of_ne_p h4 hk1 v (x v) (μ.val lit)
            (hacc lit)
            (fun heq => by
              have := congrArg μ.val heq; rw [μ.property, hp_self] at this
              cases hxv : x v <;> simp [lit, hxv, mkPi2Pin] at this)
            (fun u p => by cases hxv : x v <;> simpa [lit, hxv] using hnp (Sum.inl (v, if x v then .t else .f)) u p)
          cases hxv : x v <;> simpa [lit, hxv] using h
        have hadj_pl : (degPi2Graph φ h4 hk1).Adj (mkPi2Pin v .p) lit := by
          change lit ∈ degPi2Pref φ hk1 (mkPi2Pin v .p)
          cases hxv : x v <;> simp [lit, hxv, degPi2Pref]
        have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
            (mkPi2Pin v .p) lit := by
          refine ⟨hadj_pl, ?_, ?_, ?_⟩
          · rw [hp_self]; cases hxv : x v <;> simp [lit, hxv, mkPi2Pin]
          · rw [hp_self, degPi2Rank_pin_p_self h4 hk1]
            cases hxv : x v
            · simp only [lit, hxv, Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_p_f h4 hk1]; omega
            · simp only [lit, hxv, ↓reduceIte, degPi2Rank_pin_p_t h4 hk1]; omega
          · cases hxv : x v
            · simp only [lit, hxv, Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_f_p h4 hk1] at hlit_ge ⊢
              omega
            · simp only [lit, hxv, ↓reduceIte, degPi2Rank_pin_t_p h4 hk1] at hlit_ge ⊢
              omega
        let μ' := blockingMove μ hbp.1.ne hbp.2.1
        have hstep : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ' :=
          ⟨hacc, mkPi2Pin v .p, lit, hbp, rfl⟩
        refine ⟨μ', hreach.tail hstep, blockingMove_isAcceptable hacc hbp.1 hbp.2.1,
          degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl hbp, ?_, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · have hmv : μ'.val (mkPi2Pin w .p) = lit := blockingMove_apply_left μ hbp.1.ne hbp.2.1
            cases hxv : x w
            · right; simpa [lit, hxv] using hmv
            · left; simpa [lit, hxv] using hmv
          · rcases hpins w hwS with hwt | hwf
            · left; exact degPi2_step_preserves_pin h4 hk hstep w true hwt
            · right; exact degPi2_step_preserves_pin h4 hk hstep w false hwf
        · intro w hw h1p
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact blockingMove_apply_left μ hbp.1.ne hbp.2.1
          · exact degPi2_step_preserves_pin h4 hk hstep w (x w) (hmatch w hwS h1p)
        · intro w hw h1p
          have hne : w ≠ v := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
          have hws : μ.val (mkPi2Pin w .p) = mkPi2Pin w .p :=
            hrem w (fun h => hw (Finset.mem_insert.mpr (Or.inr h))) h1p
          have hml : mkPi2Pin (φ := φ) (k := k) w .p ≠ μ.val lit := by
            intro h; have := congrArg μ.val h; rw [μ.property, hws] at this
            cases hxv : x v <;> simp [lit, hxv, mkPi2Pin] at this
          rw [blockingMove_apply_other μ hbp.1.ne hbp.2.1 (by simp [mkPi2Pin, hne])
            (by cases hxv : x v <;> simp [lit, hxv, mkPi2Pin])
            (by rw [hp_self]; simp [mkPi2Pin, hne]) hml, hws]
  obtain ⟨μ₂, hreach, hacc, hpl, hpins, hmatch, _⟩ := hbuild Finset.univ
  exact ⟨μ₂, hreach, hacc, hpl, fun v => hpins v (Finset.mem_univ v),
    fun v hv => hmatch v (Finset.mem_univ v) hv⟩

/-! ### Stage 2 Helpers: Driving One Ring Cell to `Pi2RingReady` -/

/-- Bundles a single internal `k`-blocking step on two vertices inside ring cell `j`, tracking
all global invariants (`IsAcceptable`, `Pi2PadsLocked`, `Pi2PinsLocked`, preservation of ready
cells `j' ≠ j`, and preservation of already-single real vertices). -/
private theorem degPi2_cln_internal_step {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (j : Fin (qRingLen φ)) (i₁ i₂ : Fin 4)
    (hbp : IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
        (mkPi2Cln j i₁) (mkPi2Cln j i₂)) :
    let μ' := blockingMove μ hbp.1.ne hbp.2.1
    KBlockingStep (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
    IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
    Pi2PadsLocked h4 (by omega) μ' ∧
    Pi2PinsLocked φ k μ' ∧
    (∀ j' : Fin (qRingLen φ), j' ≠ j → Pi2RingReady φ k μ j' → Pi2RingReady φ k μ' j') ∧
    (∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real r → μ'.val (mkPi2Real r) = mkPi2Real r) := by
  have hk1 : 1 ≤ k := by omega
  let μ' := blockingMove μ hbp.1.ne hbp.2.1
  have hstep : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ' :=
    ⟨hacc, mkPi2Cln j i₁, mkPi2Cln j i₂, hbp, rfl⟩
  have hne_single : ∀ z : DegPi2V φ k, z ≠ mkPi2Cln j i₁ → z ≠ mkPi2Cln j i₂ →
      μ.val z = z → μ'.val z = z := by
    intro z h1 h2 hz
    have hm1 : z ≠ μ.val (mkPi2Cln j i₁) := by
      intro h; have := congrArg μ.val h; rw [μ.property, hz] at this; exact h1 this
    have hm2 : z ≠ μ.val (mkPi2Cln j i₂) := by
      intro h; have := congrArg μ.val h; rw [μ.property, hz] at this; exact h2 this
    rw [blockingMove_apply_other μ hbp.1.ne hbp.2.1 h1 h2 hm1 hm2, hz]
  refine ⟨hstep, blockingMove_isAcceptable hacc hbp.1 hbp.2.1,
    degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl hbp, ?_, ?_, ?_⟩
  · intro v
    rcases hpins v with ht | hf
    · left; exact degPi2_step_preserves_pin h4 hk hstep v true ht
    · right; exact degPi2_step_preserves_pin h4 hk hstep v false hf
  · intro j' hj' ⟨h0, h1, h23⟩
    have h32 : μ.val (mkPi2Cln j' 3) = mkPi2Cln j' 2 := by
      have := congrArg μ.val h23; rw [μ.property] at this; exact this.symm
    have hne_cln : ∀ a b : Fin 4, mkPi2Cln (φ := φ) (k := k) j' a ≠ mkPi2Cln j b :=
      fun a b h => hj' (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))).1
    refine ⟨hne_single _ (hne_cln 0 i₁) (hne_cln 0 i₂) h0,
      hne_single _ (hne_cln 1 i₁) (hne_cln 1 i₂) h1, ?_⟩
    have hm1 : mkPi2Cln j' 2 ≠ μ.val (mkPi2Cln j i₁) := by
      intro h; have := congrArg μ.val h; rw [μ.property, h23] at this; exact hne_cln 3 i₁ this
    have hm2 : mkPi2Cln j' 2 ≠ μ.val (mkPi2Cln j i₂) := by
      intro h; have := congrArg μ.val h; rw [μ.property, h23] at this; exact hne_cln 3 i₂ this
    rw [blockingMove_apply_other μ hbp.1.ne hbp.2.1 (hne_cln 2 i₁) (hne_cln 2 i₂) hm1 hm2, h23]
  · intro r hr
    exact hne_single _ (by simp [mkPi2Real, mkPi2Cln]) (by simp [mkPi2Real, mkPi2Cln]) hr

/-- Auxiliary adjacency lemmas inside ring cell `j`. -/
private theorem degPi2_adj_cln02 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 0) (mkPi2Cln j 2) := by
  change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref]

private theorem degPi2_adj_cln03 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 0) (mkPi2Cln j 3) := by
  change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref]

private theorem degPi2_adj_cln12 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 1) (mkPi2Cln j 2) := by
  change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref]

private theorem degPi2_adj_cln23 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    (j : Fin (qRingLen φ)) : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 2) (mkPi2Cln j 3) := by
  change _ ∈ degPi2Pref φ hk _; simp [degPi2Pref]

/-- Non-pad match cases for `c₀(j)`, `c₁(j)`, `c₂(j)`, `c₃(j)` under `Pi2PadsLocked`. -/
private theorem degPi2_cln3_cases {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)} (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ) (j : Fin (qRingLen φ)) :
    μ.val (mkPi2Cln j 3) = mkPi2Cln j 3 ∨
    μ.val (mkPi2Cln j 3) = mkPi2Cln j 0 ∨
    μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
  have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk hpl
  rcases hacc (mkPi2Cln j 3) with h | h
  · exact Or.inl h
  · change _ ∈ degPi2Pref φ hk _ at h
    simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((h0 | hpad) | h2) | hpad
    · exact Or.inr (Or.inl h0)
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr h2)
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp

private theorem degPi2_cln2_cases {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)} (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ) (j : Fin (qRingLen φ)) :
    μ.val (mkPi2Cln j 2) = mkPi2Cln j 2 ∨
    μ.val (mkPi2Cln j 2) = mkPi2Cln j 3 ∨
    μ.val (mkPi2Cln j 2) = mkPi2Cln j 0 ∨
    μ.val (mkPi2Cln j 2) = mkPi2Cln j 1 := by
  have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk hpl
  rcases hacc (mkPi2Cln j 2) with h | h
  · exact Or.inl h
  · change _ ∈ degPi2Pref φ hk _ at h
    simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((((h3 | hpad) | h0) | hpad) | h1) | hpad
    · exact Or.inr (Or.inl h3)
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inl h0))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inr h1))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp

private theorem degPi2_cln1_cases {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)} (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ) (j : Fin (qRingLen φ)) :
    μ.val (mkPi2Cln j 1) = mkPi2Cln j 1 ∨
    μ.val (mkPi2Cln j 1) = mkPi2Cln j 2 ∨
    μ.val (mkPi2Cln j 1) = mkPi2Real (qRealOfRing φ j) ∨
    μ.val (mkPi2Cln j 1) = mkPi2Cln (qRingPrev φ j) 0 ∨
    μ.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by
  have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk hpl
  rcases hacc (mkPi2Cln j 1) with h | h
  · exact Or.inl h
  · change _ ∈ degPi2Pref φ hk _ at h
    simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((((h2 | hpad) | (hr | hp0)) | hpad) | h0) | hpad
    · exact Or.inr (Or.inl h2)
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp0)))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inr (Or.inr h0)))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp

private theorem degPi2_cln0_cases {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (DegPi2V φ k)} (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ) (j : Fin (qRingLen φ)) :
    μ.val (mkPi2Cln j 0) = mkPi2Cln j 0 ∨
    μ.val (mkPi2Cln j 0) = mkPi2Cln j 1 ∨
    μ.val (mkPi2Cln j 0) = mkPi2Cln j 2 ∨
    μ.val (mkPi2Cln j 0) = mkPi2Cln j 3 ∨
    μ.val (mkPi2Cln j 0) = mkPi2Real (qRealOfRing φ j) ∨
    μ.val (mkPi2Cln j 0) = mkPi2Cln (qRingNext φ j) 1 := by
  have hnp := degPi2_nonpad_not_pad_of_padsLocked h4 hk hpl
  rcases hacc (mkPi2Cln j 0) with h | h
  · exact Or.inl h
  · change _ ∈ degPi2Pref φ hk _ at h
    simp only [degPi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((((h1 | h2) | hpad) | h3) | hpad) | (hr | hn1)) | hpad
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn1))))
    · exfalso; rcases mem_privPi2.mp hpad with ⟨p, _, hp⟩; exact hnp _ _ p hp

/-- Phase B of cell reset: from `c₀(j)` single and `c₂(j) — c₃(j)`, reach `Pi2RingReady μ' j`
in 0 or 4 internal steps. -/
private theorem degPi2_makeReady_phaseB {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (j : Fin (qRingLen φ))
    (hc0 : μ.val (mkPi2Cln j 0) = mkPi2Cln j 0)
    (hc23 : μ.val (mkPi2Cln j 2) = mkPi2Cln j 3) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      Pi2RingReady φ k μ' j ∧
      (∀ j' : Fin (qRingLen φ), j' ≠ j → Pi2RingReady φ k μ j' → Pi2RingReady φ k μ' j') ∧
      (∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real r → μ'.val (mkPi2Real r) = mkPi2Real r) := by
  have hk1 : 1 ≤ k := by omega
  by_cases hc1 : μ.val (mkPi2Cln j 1) = mkPi2Cln j 1
  · exact ⟨μ, .refl, hacc, hpl, hpins, ⟨hc0, hc1, hc23⟩, fun _ _ h => h, fun _ h => h⟩
  · have hc32 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
      have := congrArg μ.val hc23; rw [μ.property] at this; exact this.symm
    -- Step 1: (c0, c3)
    have hbp1 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
        (mkPi2Cln j 0) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln03 h4 hk1 j, by rw [hc0]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [hc0, degPi2Rank_cln0_3 h4 hk1, degPi2Rank_cln0_self h4 hk1]; omega
      · rw [hc32, degPi2Rank_cln3_0 h4 hk1, degPi2Rank_cln3_2 h4 hk1]; omega
    obtain ⟨hst1, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk hacc hpl hpins j 0 3 hbp1
    set μ₁ := blockingMove μ hbp1.1.ne hbp1.2.1
    have h1_03 : μ₁.val (mkPi2Cln j 0) = mkPi2Cln j 3 := blockingMove_apply_left μ _ _
    have h1_2s : μ₁.val (mkPi2Cln j 2) = mkPi2Cln j 2 := by
      simp [μ₁, blockingMove, blockingMoveFun, hc32, mkPi2Cln]
    have h1_c1_ne0 : μ.val (mkPi2Cln j 1) ≠ mkPi2Cln j 0 := by
      intro h; have := congrArg μ.val h; rw [μ.property, hc0] at this; cases this
    have h1_c1_ne2 : μ.val (mkPi2Cln j 1) ≠ mkPi2Cln j 2 := by
      intro h; have := congrArg μ.val h; rw [μ.property, hc23] at this; cases this
    have h1_c1_eq : μ₁.val (mkPi2Cln j 1) = μ.val (mkPi2Cln j 1) := by
      refine blockingMove_apply_other μ hbp1.1.ne hbp1.2.1
        (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) (by rw [hc0]; simp [mkPi2Cln])
        (by rw [hc32]; simp [mkPi2Cln])
    have h1_c1_ge : k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Cln j 1) (μ₁.val (mkPi2Cln j 1)) := by
      rw [h1_c1_eq]
      rcases degPi2_cln1_cases h4 hk1 hacc hpl j with h | h | h | h | h
      · exact absurd h hc1
      · exact absurd h h1_c1_ne2
      · rw [h, degPi2Rank_cln1_real h4 hk1]
      · rw [h, degPi2Rank_cln1_prev0 h4 hk1]; omega
      · exact absurd h h1_c1_ne0
    -- Step 2: (c1, c2)
    have hbp2 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁
        (mkPi2Cln j 1) (mkPi2Cln j 2) := by
      refine ⟨degPi2_adj_cln12 h4 hk1 j, by rw [h1_c1_eq]; exact h1_c1_ne2, ?_, ?_⟩
      · rw [degPi2Rank_cln1_2 h4 hk1]; omega
      · rw [h1_2s, degPi2Rank_cln2_1 h4 hk1, degPi2Rank_cln2_self h4 hk1]; omega
    obtain ⟨hst2, hacc2, hpl2, hpins2, hr2, hsr2⟩ :=
      degPi2_cln_internal_step h4 hk hacc1 hpl1 hpins1 j 1 2 hbp2
    set μ₂ := blockingMove μ₁ hbp2.1.ne hbp2.2.1
    have h2_12 : μ₂.val (mkPi2Cln j 1) = mkPi2Cln j 2 := blockingMove_apply_left μ₁ _ _
    have h2_21 : μ₂.val (mkPi2Cln j 2) = mkPi2Cln j 1 := blockingMove_apply_right μ₁ _ _
    have h2_03 : μ₂.val (mkPi2Cln j 0) = mkPi2Cln j 3 := by
      have hm1 : mkPi2Cln j 0 ≠ μ₁.val (mkPi2Cln j 1) := by rw [h1_c1_eq]; exact h1_c1_ne0.symm
      rw [blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1
        (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) hm1 (by rw [h1_2s]; simp [mkPi2Cln]), h1_03]
    -- Step 3: (c0, c2)
    have hbp3 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₂
        (mkPi2Cln j 0) (mkPi2Cln j 2) := by
      refine ⟨degPi2_adj_cln02 h4 hk1 j, by rw [h2_03]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h2_03, degPi2Rank_cln0_2 h4 hk1, degPi2Rank_cln0_3 h4 hk1]; omega
      · rw [h2_21, degPi2Rank_cln2_0 h4 hk1, degPi2Rank_cln2_1 h4 hk1]; omega
    obtain ⟨hst3, hacc3, hpl3, hpins3, hr3, hsr3⟩ :=
      degPi2_cln_internal_step h4 hk hacc2 hpl2 hpins2 j 0 2 hbp3
    set μ₃ := blockingMove μ₂ hbp3.1.ne hbp3.2.1
    have h3_02 : μ₃.val (mkPi2Cln j 0) = mkPi2Cln j 2 := blockingMove_apply_left μ₂ _ _
    have h3_20 : μ₃.val (mkPi2Cln j 2) = mkPi2Cln j 0 := blockingMove_apply_right μ₂ _ _
    have h3_3s : μ₃.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
      simp [μ₃, blockingMove, blockingMoveFun, h2_03, mkPi2Cln]
    have h3_1s : μ₃.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
      simp [μ₃, blockingMove, blockingMoveFun, h2_21, mkPi2Cln]
    -- Step 4: (c2, c3)
    have hbp4 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₃
        (mkPi2Cln j 2) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln23 h4 hk1 j, by rw [h3_20]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h3_20, degPi2Rank_cln2_3 h4 hk1, degPi2Rank_cln2_0 h4 hk1]; omega
      · rw [h3_3s, degPi2Rank_cln3_2 h4 hk1, degPi2Rank_cln3_self h4 hk1]; omega
    obtain ⟨hst4, hacc4, hpl4, hpins4, hr4, hsr4⟩ :=
      degPi2_cln_internal_step h4 hk hacc3 hpl3 hpins3 j 2 3 hbp4
    set μ₄ := blockingMove μ₃ hbp4.1.ne hbp4.2.1
    have h4_23 : μ₄.val (mkPi2Cln j 2) = mkPi2Cln j 3 := blockingMove_apply_left μ₃ _ _
    have h4_0s : μ₄.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
      simp [μ₄, blockingMove, blockingMoveFun, h3_20, mkPi2Cln]
    have h4_1s : μ₄.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
      rw [blockingMove_apply_other μ₃ hbp4.1.ne hbp4.2.1
        (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) (by rw [h3_20]; simp [mkPi2Cln])
        (by rw [h3_3s]; simp [mkPi2Cln]), h3_1s]
    exact ⟨μ₄, (((Relation.ReflTransGen.single hst1).tail hst2).tail hst3).tail hst4,
      hacc4, hpl4, hpins4, ⟨h4_0s, h4_1s, h4_23⟩,
      fun j' hj' h => hr4 j' hj' (hr3 j' hj' (hr2 j' hj' (hr1 j' hj' h))),
      fun r hr => hsr4 r (hsr3 r (hsr2 r (hsr1 r hr)))⟩

/-- Full cell reset: from any non-closed cell `j` (`¬ Pi2RingClosed μ j`), reach `Pi2RingReady μ' j`
using only internal moves inside cell `j`, preserving `IsAcceptable`, `Pi2PadsLocked`,
`Pi2PinsLocked`, every ready cell `j' ≠ j`, and every already-single real vertex. -/
private theorem degPi2_makeReady_one {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (j : Fin (qRingLen φ))
    (hopen : ¬ Pi2RingClosed φ k μ j) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      Pi2RingReady φ k μ' j ∧
      (∀ j' : Fin (qRingLen φ), j' ≠ j → Pi2RingReady φ k μ j' → Pi2RingReady φ k μ' j') ∧
      (∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real r → μ'.val (mkPi2Real r) = mkPi2Real r) := by
  have hk1 : 1 ≤ k := by omega
  -- Helper: from `μ(c0) = c2`, reach `c0` single and `c2 — c3` in 1 step `(c2, c3)`, then Phase B.
  have from_c0_c2 : ∀ {ν : Matching (DegPi2V φ k)},
      IsAcceptable (degPi2Graph φ h4 hk1) ν → Pi2PadsLocked h4 hk1 ν → Pi2PinsLocked φ k ν →
      ν.val (mkPi2Cln j 0) = mkPi2Cln j 2 →
      ∃ μ', KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μ' ∧
        IsAcceptable (degPi2Graph φ h4 hk1) μ' ∧ Pi2PadsLocked h4 hk1 μ' ∧
        Pi2PinsLocked φ k μ' ∧ Pi2RingReady φ k μ' j ∧
        (∀ j', j' ≠ j → Pi2RingReady φ k ν j' → Pi2RingReady φ k μ' j') ∧
        (∀ r, ν.val (mkPi2Real r) = mkPi2Real r → μ'.val (mkPi2Real r) = mkPi2Real r) := by
    intro ν haccν hplν hpinsν h02
    have h20 : ν.val (mkPi2Cln j 2) = mkPi2Cln j 0 := by
      have := congrArg ν.val h02; rw [ν.property] at this; exact this.symm
    have h3s : ν.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
      rcases degPi2_cln3_cases h4 hk1 haccν hplν j with h | h | h
      · exact h
      · exfalso; have := congrArg ν.val h; rw [ν.property, h02] at this; cases this
      · exfalso; have := congrArg ν.val h; rw [ν.property, h20] at this; cases this
    have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
        (mkPi2Cln j 2) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln23 h4 hk1 j, by rw [h20]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h20, degPi2Rank_cln2_3 h4 hk1, degPi2Rank_cln2_0 h4 hk1]; omega
      · rw [h3s, degPi2Rank_cln3_2 h4 hk1, degPi2Rank_cln3_self h4 hk1]; omega
    obtain ⟨hst, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk haccν hplν hpinsν j 2 3 hbp
    set ν₁ := blockingMove ν hbp.1.ne hbp.2.1
    have h1_0s : ν₁.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
      simp [ν₁, blockingMove, blockingMoveFun, h20, mkPi2Cln]
    have h1_23 : ν₁.val (mkPi2Cln j 2) = mkPi2Cln j 3 := blockingMove_apply_left ν _ _
    obtain ⟨μ', hrm, hacc', hpl', hpins', hrdy', hr2, hsr2⟩ :=
      degPi2_makeReady_phaseB h4 hk hacc1 hpl1 hpins1 j h1_0s h1_23
    exact ⟨μ', (Relation.ReflTransGen.single hst).trans hrm, hacc', hpl', hpins', hrdy',
      fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩
  -- Helper: from `μ(c0) = c3`, fire `(c0, c2)` then `from_c0_c2`.
  have from_c0_c3 : ∀ {ν : Matching (DegPi2V φ k)},
      IsAcceptable (degPi2Graph φ h4 hk1) ν → Pi2PadsLocked h4 hk1 ν → Pi2PinsLocked φ k ν →
      ν.val (mkPi2Cln j 0) = mkPi2Cln j 3 →
      ∃ μ', KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μ' ∧
        IsAcceptable (degPi2Graph φ h4 hk1) μ' ∧ Pi2PadsLocked h4 hk1 μ' ∧
        Pi2PinsLocked φ k μ' ∧ Pi2RingReady φ k μ' j ∧
        (∀ j', j' ≠ j → Pi2RingReady φ k ν j' → Pi2RingReady φ k μ' j') ∧
        (∀ r, ν.val (mkPi2Real r) = mkPi2Real r → μ'.val (mkPi2Real r) = mkPi2Real r) := by
    intro ν haccν hplν hpinsν h03
    have h30 : ν.val (mkPi2Cln j 3) = mkPi2Cln j 0 := by
      have := congrArg ν.val h03; rw [ν.property] at this; exact this.symm
    have hc2_ge : 2 * k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Cln j 2) (ν.val (mkPi2Cln j 2)) := by
      rcases degPi2_cln2_cases h4 hk1 haccν hplν j with h | h | h | h
      · rw [h, degPi2Rank_cln2_self h4 hk1]; omega
      · exfalso; have := congrArg ν.val h; rw [ν.property, h30] at this; cases this
      · exfalso; have := congrArg ν.val h; rw [ν.property, h03] at this; cases this
      · rw [h, degPi2Rank_cln2_1 h4 hk1]
    have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
        (mkPi2Cln j 0) (mkPi2Cln j 2) := by
      refine ⟨degPi2_adj_cln02 h4 hk1 j, by rw [h03]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h03, degPi2Rank_cln0_2 h4 hk1, degPi2Rank_cln0_3 h4 hk1]; omega
      · rw [degPi2Rank_cln2_0 h4 hk1]; omega
    obtain ⟨hst, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk haccν hplν hpinsν j 0 2 hbp
    obtain ⟨μ', hrm, hacc', hpl', hpins', hrdy', hr2, hsr2⟩ :=
      from_c0_c2 hacc1 hpl1 hpins1 (blockingMove_apply_left ν _ _)
    exact ⟨μ', (Relation.ReflTransGen.single hst).trans hrm, hacc', hpl', hpins', hrdy',
      fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩
  -- Case split on `μ(c0)`.
  rcases degPi2_cln0_cases h4 hk1 hacc hpl j with h0s | h01 | h02 | h03 | h0r | h0n
  · -- c0 single: either c2 — c3 already, or fire `(c2, c3)` initially.
    by_cases h23 : μ.val (mkPi2Cln j 2) = mkPi2Cln j 3
    · exact degPi2_makeReady_phaseB h4 hk hacc hpl hpins j h0s h23
    · have hc2_ge : 2 * k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Cln j 2) (μ.val (mkPi2Cln j 2)) := by
        rcases degPi2_cln2_cases h4 hk1 hacc hpl j with h | h | h | h
        · rw [h, degPi2Rank_cln2_self h4 hk1]; omega
        · exact absurd h h23
        · exfalso; have := congrArg μ.val h; rw [μ.property, h0s] at this; cases this
        · rw [h, degPi2Rank_cln2_1 h4 hk1]
      have h3s : μ.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
        rcases degPi2_cln3_cases h4 hk1 hacc hpl j with h | h | h
        · exact h
        · exfalso; have := congrArg μ.val h; rw [μ.property, h0s] at this; cases this
        · exfalso; have := congrArg μ.val h; rw [μ.property] at this; exact h23 this.symm
      have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
          (mkPi2Cln j 2) (mkPi2Cln j 3) := by
        refine ⟨degPi2_adj_cln23 h4 hk1 j, h23, ?_, ?_⟩
        · rw [degPi2Rank_cln2_3 h4 hk1]; omega
        · rw [h3s, degPi2Rank_cln3_2 h4 hk1, degPi2Rank_cln3_self h4 hk1]; omega
      obtain ⟨hst, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
        degPi2_cln_internal_step h4 hk hacc hpl hpins j 2 3 hbp
      set μ₁ := blockingMove μ hbp.1.ne hbp.2.1
      have h1_0s : μ₁.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
        have hm2 : mkPi2Cln j 0 ≠ μ.val (mkPi2Cln j 2) := by
          intro h; have := congrArg μ.val h; rw [μ.property, h0s] at this; cases this
        rw [blockingMove_apply_other μ hbp.1.ne hbp.2.1
          (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) hm2 (by rw [h3s]; simp [mkPi2Cln]), h0s]
      obtain ⟨μ', hrm, hacc', hpl', hpins', hrdy', hr2, hsr2⟩ :=
        degPi2_makeReady_phaseB h4 hk hacc1 hpl1 hpins1 j h1_0s (blockingMove_apply_left μ _ _)
      exact ⟨μ', (Relation.ReflTransGen.single hst).trans hrm, hacc', hpl', hpins', hrdy',
        fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩
  · -- c0 — c1, and not closed so c2 ≠ c3: fire `(c1, c2)` then `(c2, c3)`.
    have h23 : μ.val (mkPi2Cln j 2) ≠ mkPi2Cln j 3 := fun h => hopen ⟨h01, h⟩
    have h10 : μ.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by
      have := congrArg μ.val h01; rw [μ.property] at this; exact this.symm
    have h2s : μ.val (mkPi2Cln j 2) = mkPi2Cln j 2 := by
      rcases degPi2_cln2_cases h4 hk1 hacc hpl j with h | h | h | h
      · exact h
      · exact absurd h h23
      · exfalso; have := congrArg μ.val h; rw [μ.property, h01] at this; cases this
      · exfalso; have := congrArg μ.val h; rw [μ.property, h10] at this; cases this
    have h3s : μ.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
      rcases degPi2_cln3_cases h4 hk1 hacc hpl j with h | h | h
      · exact h
      · exfalso; have := congrArg μ.val h; rw [μ.property, h01] at this; cases this
      · exfalso; have := congrArg μ.val h; rw [μ.property, h2s] at this; cases this
    have hbp1 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
        (mkPi2Cln j 1) (mkPi2Cln j 2) := by
      refine ⟨degPi2_adj_cln12 h4 hk1 j, by rw [h10]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h10, degPi2Rank_cln1_2 h4 hk1, degPi2Rank_cln1_0 h4 hk1]; omega
      · rw [h2s, degPi2Rank_cln2_1 h4 hk1, degPi2Rank_cln2_self h4 hk1]; omega
    obtain ⟨hst1, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk hacc hpl hpins j 1 2 hbp1
    set μ₁ := blockingMove μ hbp1.1.ne hbp1.2.1
    have h1_0s : μ₁.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
      simp [μ₁, blockingMove, blockingMoveFun, h10, mkPi2Cln]
    have h1_21 : μ₁.val (mkPi2Cln j 2) = mkPi2Cln j 1 := blockingMove_apply_right μ _ _
    have h1_3s : μ₁.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
      rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1
        (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) (by rw [h10]; simp [mkPi2Cln])
        (by rw [h2s]; simp [mkPi2Cln]), h3s]
    have hbp2 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁
        (mkPi2Cln j 2) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln23 h4 hk1 j, by rw [h1_21]; simp [mkPi2Cln], ?_, ?_⟩
      · rw [h1_21, degPi2Rank_cln2_3 h4 hk1, degPi2Rank_cln2_1 h4 hk1]; omega
      · rw [h1_3s, degPi2Rank_cln3_2 h4 hk1, degPi2Rank_cln3_self h4 hk1]; omega
    obtain ⟨hst2, hacc2, hpl2, hpins2, hr2, hsr2⟩ :=
      degPi2_cln_internal_step h4 hk hacc1 hpl1 hpins1 j 2 3 hbp2
    set μ₂ := blockingMove μ₁ hbp2.1.ne hbp2.2.1
    have h2_0s : μ₂.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
      rw [blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1
        (by simp [mkPi2Cln]) (by simp [mkPi2Cln]) (by rw [h1_21]; simp [mkPi2Cln])
        (by rw [h1_3s]; simp [mkPi2Cln]), h1_0s]
    have h2_1s : μ₂.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
      simp [μ₂, blockingMove, blockingMoveFun, h1_21, mkPi2Cln]
    exact ⟨μ₂, (Relation.ReflTransGen.single hst1).tail hst2, hacc2, hpl2, hpins2,
      ⟨h2_0s, h2_1s, blockingMove_apply_left μ₁ _ _⟩,
      fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩
  · exact from_c0_c2 hacc hpl hpins h02
  · exact from_c0_c3 hacc hpl hpins h03
  · -- c0 — real: fire `(c0, c3)` then `from_c0_c3`.
    have hc3_ge : k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Cln j 3) (μ.val (mkPi2Cln j 3)) := by
      rcases degPi2_cln3_cases h4 hk1 hacc hpl j with h | h | h
      · rw [h, degPi2Rank_cln3_self h4 hk1]; omega
      · exfalso; have := congrArg μ.val h; rw [μ.property, h0r] at this; cases this
      · rw [h, degPi2Rank_cln3_2 h4 hk1]
    have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
        (mkPi2Cln j 0) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln03 h4 hk1 j, by rw [h0r]; simp [mkPi2Real, mkPi2Cln], ?_, ?_⟩
      · rw [h0r, degPi2Rank_cln0_3 h4 hk1, degPi2Rank_cln0_real h4 hk1]; omega
      · rw [degPi2Rank_cln3_0 h4 hk1]; omega
    obtain ⟨hst, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk hacc hpl hpins j 0 3 hbp
    obtain ⟨μ', hrm, hacc', hpl', hpins', hrdy', hr2, hsr2⟩ :=
      from_c0_c3 hacc1 hpl1 hpins1 (blockingMove_apply_left μ _ _)
    exact ⟨μ', (Relation.ReflTransGen.single hst).trans hrm, hacc', hpl', hpins', hrdy',
      fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩
  · -- c0 — next1: fire `(c0, c3)` then `from_c0_c3`.
    have hne_next : qRingNext φ j ≠ j := by
      intro h; have := congrArg Fin.val h; simp only [qRingNext] at this
      by_cases hlt : j.val + 1 < qRingLen φ
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · have hjeq : j.val + 1 = qRingLen φ := by omega
        rw [hjeq, Nat.mod_self] at this; omega
    have hc3_ge : k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Cln j 3) (μ.val (mkPi2Cln j 3)) := by
      rcases degPi2_cln3_cases h4 hk1 hacc hpl j with h | h | h
      · rw [h, degPi2Rank_cln3_self h4 hk1]; omega
      · exfalso; have := congrArg μ.val h; rw [μ.property, h0n] at this
        have := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj this)))).1
        exact hne_next this.symm
      · rw [h, degPi2Rank_cln3_2 h4 hk1]
    have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
        (mkPi2Cln j 0) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln03 h4 hk1 j, by
        rw [h0n]; intro h; have := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))).2
        simp at this, ?_, ?_⟩
      · rw [h0n, degPi2Rank_cln0_3 h4 hk1, degPi2Rank_cln0_next1 h4 hk1]; omega
      · rw [degPi2Rank_cln3_0 h4 hk1]; omega
    obtain ⟨hst, hacc1, hpl1, hpins1, hr1, hsr1⟩ :=
      degPi2_cln_internal_step h4 hk hacc hpl hpins j 0 3 hbp
    obtain ⟨μ', hrm, hacc', hpl', hpins', hrdy', hr2, hsr2⟩ :=
      from_c0_c3 hacc1 hpl1 hpins1 (blockingMove_apply_left μ _ _)
    exact ⟨μ', (Relation.ReflTransGen.single hst).trans hrm, hacc', hpl', hpins', hrdy',
      fun j' hj' h => hr2 j' hj' (hr1 j' hj' h), fun r hr => hsr2 r (hsr1 r hr)⟩

/-- Any `k`-blocking step (`k ≥ 2`) preserves `Pi2PinsLocked`. -/
private theorem degPi2_step_preserves_pinsLocked {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ μ' : Matching (DegPi2V φ k)}
    (hstep : KBlockingStep (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ')
    (hpins : Pi2PinsLocked φ k μ) :
    Pi2PinsLocked φ k μ' := fun v => by
  rcases hpins v with ht | hf
  · left; exact degPi2_step_preserves_pin h4 hk hstep v true ht
  · right; exact degPi2_step_preserves_pin h4 hk hstep v false hf

/-- A real vertex is adjacent to at most one pin vertex in `degPi2Graph`. -/
private theorem degPi2_real_pin_unique {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 1 ≤ k)
    {r : QRealV φ} {v₁ v₂ : Fin φ.numX} {nd₁ nd₂ : PinNode}
    (ha₁ : (degPi2Graph φ h4 hk).Adj (mkPi2Real r) (mkPi2Pin v₁ nd₁))
    (ha₂ : (degPi2Graph φ h4 hk).Adj (mkPi2Real r) (mkPi2Pin v₂ nd₂)) :
    mkPi2Pin (φ := φ) (k := k) v₁ nd₁ = mkPi2Pin v₂ nd₂ := by
  have hmem_core : ∀ v nd, (degPi2Graph φ h4 hk).Adj (mkPi2Real r) (mkPi2Pin v nd) →
      mkPi2Pin (φ := φ) (k := k) v nd ∈ realCorePi2 φ k r := by
    intro v nd ha
    change mkPi2Pin v nd ∈ degPi2Pref φ hk (mkPi2Real r) at ha
    simp only [degPi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h
    · cases h
    · rcases mem_privPi2.mp h with ⟨_, _, hc⟩; cases hc
    · exact h
    · cases h
    · rcases mem_privPi2.mp h with ⟨_, _, hc⟩; cases hc
  have h1 := hmem_core v₁ nd₁ ha₁
  have h2 := hmem_core v₂ nd₂ ha₂
  have hpin_eq : ∀ v nd, mkPi2Pin (φ := φ) (k := k) v nd ∈ realCorePi2 φ k r →
      ∃ c j, r = Sum.inr (c, .w j) ∧ mkPi2Pin v nd = degPi2Port φ k c j := by
    intro v nd hm
    rcases r with ⟨u, i, b⟩ | ⟨c, ndr⟩
    · cases b <;>
      · simp [realCorePi2, degPi2YOccW, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hm
        split at hm <;> simp at hm
    · cases ndr with
      | w j =>
        simp [realCorePi2, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hm
        exact ⟨c, j, rfl, hm⟩
      | d => simp [realCorePi2, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hm
      | b => simp [realCorePi2, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hm
      | c => simp [realCorePi2, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hm
  obtain ⟨c₁, j₁, hr₁, heq₁⟩ := hpin_eq v₁ nd₁ h1
  obtain ⟨c₂, j₂, hr₂, heq₂⟩ := hpin_eq v₂ nd₂ h2
  rw [hr₁] at hr₂; cases hr₂
  exact heq₁.trans heq₂.symm

/-- If every ring cell is closed and some real vertex `r` is single, one `k`-blocking step
`(c1(j), r)` opens ring cell `j = qRingOfReal φ r`. -/
private theorem degPi2_open_from_single_real {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (hclosed : ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ j)
    (r : QRealV φ) (hsing : μ.val (mkPi2Real r) = mkPi2Real r) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      ∃ j₀ : Fin (qRingLen φ), ¬ Pi2RingClosed φ k μ' j₀ := by
  have hk1 : 1 ≤ k := by omega
  let j := qRingOfReal φ r
  have h10 : μ.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by
    have := congrArg μ.val (hclosed j).1; rw [μ.property] at this; exact this.symm
  have hadj : (degPi2Graph φ h4 hk1).Adj (mkPi2Cln j 1) (mkPi2Real r) := by
    change mkPi2Real r ∈ degPi2Pref φ hk1 (mkPi2Cln j 1)
    simp only [degPi2Pref, List.append_assoc, List.mem_append, List.mem_cons]
    right; right; left; simp [j, qRealOfRing_qRingOfReal]
  have hbp : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
      (mkPi2Cln j 1) (mkPi2Real r) := by
    refine ⟨hadj, by rw [h10]; simp [mkPi2Cln, mkPi2Real], ?_, ?_⟩
    · have hr1 := degPi2Rank_cln1_real h4 hk1 j
      rw [qRealOfRing_qRingOfReal] at hr1
      rw [h10, hr1, degPi2Rank_cln1_0 h4 hk1]; omega
    · rw [hsing, degPi2Rank_real_cln1 h4 hk1 r, degPi2Rank_real_self h4 hk1 r]; omega
  let μ' := blockingMove μ hbp.1.ne hbp.2.1
  have hstep : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ' :=
    ⟨hacc, mkPi2Cln j 1, mkPi2Real r, hbp, rfl⟩
  refine ⟨μ', Relation.ReflTransGen.single hstep, blockingMove_isAcceptable hacc hbp.1 hbp.2.1,
    degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl hbp,
    degPi2_step_preserves_pinsLocked h4 hk hstep hpins, j, ?_⟩
  intro hcl'
  have h1r : μ'.val (mkPi2Cln j 1) = mkPi2Real r := blockingMove_apply_left μ _ _
  have := congrArg μ'.val hcl'.1; rw [μ'.property, h1r] at this; cases this

/-- Under `Pi2PadsLocked`, `Pi2PinsLocked`, and all cells closed (`k ≥ 2`), no two pin vertices
form a `k`-blocking pair. -/
private theorem degPi2_no_pin_pin_bp {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (DegPi2V φ k)} (hpins : Pi2PinsLocked φ k μ)
    {v₁ v₂ : Fin φ.numX} {nd₁ nd₂ : PinNode}
    (hbp : IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
        (mkPi2Pin v₁ nd₁) (mkPi2Pin v₂ nd₂)) : False := by
  have hk1 : 1 ≤ k := by omega
  have hnot_p : ∀ (v : Fin φ.numX) (w : DegPi2V φ k),
      ¬ IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
          (mkPi2Pin v .p) w := by
    intro v w h
    have hpos : 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Pin v .p) w := by
      rw [degPi2Rank_of_mem h4 hk1 h.1]; omega
    have hcur : (degPi2Profile φ h4 hk1).rank (mkPi2Pin v .p) (μ.val (mkPi2Pin v .p)) ≤ 2 := by
      rcases hpins v with ht | hf
      · rw [ht, degPi2Rank_pin_p_t h4 hk1]; omega
      · rw [hf, degPi2Rank_pin_p_f h4 hk1]
    have := h.2.2.1; omega
  cases nd₁ with
  | p => exact hnot_p v₁ _ hbp
  | t =>
    have hadj : mkPi2Pin v₂ nd₂ ∈ degPi2Pref φ hk1 (mkPi2Pin v₁ .t) := hbp.1
    simp [degPi2Pref, degPi2XOccW, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hadj
    rcases hadj with ⟨rfl, rfl⟩
    exact hnot_p v₂ (mkPi2Pin v₂ .t)
      ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, μ.property]), hbp.2.2.2, hbp.2.2.1⟩
  | f =>
    have hadj : mkPi2Pin v₂ nd₂ ∈ degPi2Pref φ hk1 (mkPi2Pin v₁ .f) := hbp.1
    simp [degPi2Pref, degPi2XOccW, mem_privPi2, mkPi2Pin, mkPi2Real, mkPi2Pad] at hadj
    rcases hadj with ⟨rfl, rfl⟩
    exact hnot_p v₂ (mkPi2Pin v₂ .f)
      ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, μ.property]), hbp.2.2.2, hbp.2.2.1⟩

/-- If every ring cell is closed, then either a `k`-stable matching is reached, or a state is
reached in which at least one ring cell is not closed. -/
private theorem degPi2_stage2_allClosed_step {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (hclosed : ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ j) :
    (∃ μs : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μs ∧
      IsKStable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μs) ∨
    (∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      ∃ j₀ : Fin (qRingLen φ), ¬ Pi2RingClosed φ k μ' j₀) := by
  classical
  have hk1 : 1 ≤ k := by omega
  let realPinSet (ν : Matching (DegPi2V φ k)) : Finset (QRealV φ) :=
    Finset.univ.filter fun r => ∃ v nd, ν.val (mkPi2Real r) = mkPi2Pin v nd
  have haux : ∀ (n : ℕ) (ν : Matching (DegPi2V φ k)),
      (realPinSet ν).card = n →
      IsAcceptable (degPi2Graph φ h4 hk1) ν →
      Pi2PadsLocked h4 hk1 ν →
      Pi2PinsLocked φ k ν →
      (∀ j : Fin (qRingLen φ), Pi2RingClosed φ k ν j) →
      (∃ μs, KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μs ∧
        IsKStable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μs) ∨
      (∃ μ', KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μ' ∧
        IsAcceptable (degPi2Graph φ h4 hk1) μ' ∧ Pi2PadsLocked h4 hk1 μ' ∧
        Pi2PinsLocked φ k μ' ∧ ∃ j₀, ¬ Pi2RingClosed φ k μ' j₀) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ν hcard haccν hplν hpinsν hclosedν
      by_cases hstab : IsKStable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
      · exact Or.inl ⟨ν, .refl, hstab⟩
      by_cases hsing : ∃ r : QRealV φ, ν.val (mkPi2Real r) = mkPi2Real r
      · obtain ⟨r, hr⟩ := hsing
        exact Or.inr (degPi2_open_from_single_real h4 hk haccν hplν hpinsν hclosedν r hr)
      push_neg at hsing
      have hnobp : ¬ ∀ a b, ¬ IsKBlockingPair (degPi2Graph φ h4 hk1)
          (degPi2Profile φ h4 hk1).rank k ν a b := fun h => hstab ⟨haccν, h⟩
      push_neg at hnobp
      obtain ⟨a, b, hbp⟩ := hnobp
      have hnot_cln_partner : ∀ (u : NonPadPi2 φ), (∀ j i, u ≠ Sum.inr (Sum.inl (j, i))) →
          ∀ j i, ν.val (Sum.inl u) ≠ mkPi2Cln j i := by
        intro u hu j i heq
        have hinv := congrArg ν.val heq; rw [ν.property] at hinv
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
          rfl | rfl | rfl | rfl
        · rw [(hclosedν j).1] at hinv; exact hu j 1 (Sum.inl.inj hinv)
        · have h10 : ν.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by
            rw [← (hclosedν j).1, ν.property]
          rw [h10] at hinv; exact hu j 0 (Sum.inl.inj hinv)
        · rw [(hclosedν j).2] at hinv; exact hu j 3 (Sum.inl.inj hinv)
        · have h32 : ν.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
            rw [← (hclosedν j).2, ν.property]
          rw [h32] at hinv; exact hu j 2 (Sum.inl.inj hinv)
      have hopen_cln : ∀ {x y : NonPadPi2 φ}
          (hb : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
            (Sum.inl x) (Sum.inl y)) (j : Fin (qRingLen φ)) (i : Fin 4),
          x = Sum.inr (Sum.inl (j, i)) →
          ∃ μ', KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μ' ∧
            IsAcceptable (degPi2Graph φ h4 hk1) μ' ∧ Pi2PadsLocked h4 hk1 μ' ∧
            Pi2PinsLocked φ k μ' ∧ ∃ j₀, ¬ Pi2RingClosed φ k μ' j₀ := by
        intro x y hb j i hxi; subst hxi
        let ν' := blockingMove ν hb.1.ne hb.2.1
        have hst : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν ν' :=
          ⟨haccν, _, _, hb, rfl⟩
        refine ⟨ν', Relation.ReflTransGen.single hst, blockingMove_isAcceptable haccν hb.1 hb.2.1,
          degPi2_nonpad_step_preserves_padsLocked h4 hk1 hplν hb,
          degPi2_step_preserves_pinsLocked h4 hk hst hpinsν, j, fun hcl' => ?_⟩
        have hmv : ν'.val (mkPi2Cln j i) = Sum.inl y := blockingMove_apply_left ν _ _
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
          rfl | rfl | rfl | rfl
        · exact hb.2.1 (by change ν.val (mkPi2Cln j 0) = Sum.inl y; rw [(hclosedν j).1, ← hcl'.1, hmv])
        · have h10 : ν.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by rw [← (hclosedν j).1, ν.property]
          have h10' : ν'.val (mkPi2Cln j 1) = mkPi2Cln j 0 := by rw [← hcl'.1, ν'.property]
          exact hb.2.1 (by change ν.val (mkPi2Cln j 1) = Sum.inl y; rw [h10, ← h10', hmv])
        · exact hb.2.1 (by change ν.val (mkPi2Cln j 2) = Sum.inl y; rw [(hclosedν j).2, ← hcl'.2, hmv])
        · have h32 : ν.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by rw [← (hclosedν j).2, ν.property]
          have h32' : ν'.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by rw [← hcl'.2, ν'.property]
          exact hb.2.1 (by change ν.val (mkPi2Cln j 3) = Sum.inl y; rw [h32, ← h32', hmv])
      have hpres_closed : ∀ {x y : NonPadPi2 φ}
          (hb : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
            (Sum.inl x) (Sum.inl y)),
          (∀ j i, x ≠ Sum.inr (Sum.inl (j, i))) → (∀ j i, y ≠ Sum.inr (Sum.inl (j, i))) →
          ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k (blockingMove ν hb.1.ne hb.2.1) j := by
        intro x y hb hx hy j
        have hcl_eq : ∀ i : Fin 4,
            (blockingMove ν hb.1.ne hb.2.1).val (mkPi2Cln j i) = ν.val (mkPi2Cln j i) := fun i =>
          blockingMove_apply_other ν hb.1.ne hb.2.1
            (fun h => hx j i (Sum.inl.inj h.symm)) (fun h => hy j i (Sum.inl.inj h.symm))
            (fun h => hnot_cln_partner x hx j i h.symm) (fun h => hnot_cln_partner y hy j i h.symm)
        exact ⟨(hcl_eq 0).trans (hclosedν j).1, (hcl_eq 2).trans (hclosedν j).2⟩
      have hpin_real : ∀ {v : Fin φ.numX} {nd : PinNode} {r : QRealV φ}
          (hb : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
            (mkPi2Pin v nd) (mkPi2Real r)),
          ∃ μ', KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν μ' ∧
            IsAcceptable (degPi2Graph φ h4 hk1) μ' ∧ Pi2PadsLocked h4 hk1 μ' ∧
            Pi2PinsLocked φ k μ' ∧ ∃ j₀, ¬ Pi2RingClosed φ k μ' j₀ := by
        intro v nd r hb
        have hmr_real : ∃ s : QRealV φ, ν.val (mkPi2Real r) = mkPi2Real s := by
          rcases hmr : ν.val (mkPi2Real r) with (⟨vp, ndp⟩ | ⟨j, i⟩ | s) | ⟨u, p⟩
          · exfalso
            have hadj2 : (degPi2Graph φ h4 hk1).Adj (mkPi2Real r) (mkPi2Pin vp ndp) := by
              rcases haccν (mkPi2Real r) with hs | ha
              · exact absurd hs (hsing r)
              · rwa [hmr] at ha
            have heq := degPi2_real_pin_unique h4 hk1 hb.1.symm hadj2
            have hinv := congrArg ν.val hmr; rw [ν.property] at hinv
            exact hb.2.1 (by rw [heq, hinv])
          · exact absurd hmr (hnot_cln_partner (Sum.inr (Sum.inr r)) (by intro _ _ h; cases h) j i)
          · exact ⟨s, rfl⟩
          · exact absurd hmr (degPi2_nonpad_not_pad_of_padsLocked h4 hk1 hplν _ u p)
        obtain ⟨s, hs⟩ := hmr_real
        let ν' := blockingMove ν hb.1.ne hb.2.1
        have hst : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν ν' :=
          ⟨haccν, _, _, hb, rfl⟩
        have hs_sing : ν'.val (mkPi2Real s) = mkPi2Real s := by
          have hsr : s ≠ r := fun h => hsing r (by rw [hs, h])
          have hns : mkPi2Real (φ := φ) (k := k) s ≠ mkPi2Pin v nd := by simp [mkPi2Real, mkPi2Pin]
          have hms : ν.val (mkPi2Real s) = mkPi2Real r := by rw [← hs, ν.property]
          simp [ν', blockingMove, blockingMoveFun, hs, hsr, hns, mkPi2Real]
        obtain ⟨μ', hr', hacc', hpl', hpins', hopen'⟩ :=
          degPi2_open_from_single_real h4 hk (blockingMove_isAcceptable haccν hb.1 hb.2.1)
            (degPi2_nonpad_step_preserves_padsLocked h4 hk1 hplν hb)
            (degPi2_step_preserves_pinsLocked h4 hk hst hpinsν)
            (hpres_closed hb (by intro _ _ h; cases h) (by intro _ _ h; cases h)) s hs_sing
        exact ⟨μ', (Relation.ReflTransGen.single hst).trans hr', hacc', hpl', hpins', hopen'⟩
      rcases a with (⟨va, nda⟩ | ⟨ja, ia⟩ | ra) | ⟨ua, pa⟩
      · rcases b with (⟨vb, ndb⟩ | ⟨jb, ib⟩ | rb) | ⟨ub, pb⟩
        · exact absurd hbp (degPi2_no_pin_pin_bp h4 hk hpinsν)
        · exact Or.inr (hopen_cln ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, ν.property]),
            hbp.2.2.2, hbp.2.2.1⟩ jb ib rfl)
        · exact Or.inr (hpin_real hbp)
        · exact absurd ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, ν.property]),
            hbp.2.2.2, hbp.2.2.1⟩ (degPi2_no_pad_bp_of_padsLocked h4 hk1 hplν ub pb _)
      · rcases b with nb | ⟨ub, pb⟩
        · exact Or.inr (hopen_cln hbp ja ia rfl)
        · exact absurd ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, ν.property]),
            hbp.2.2.2, hbp.2.2.1⟩ (degPi2_no_pad_bp_of_padsLocked h4 hk1 hplν ub pb _)
      · rcases b with (⟨vb, ndb⟩ | ⟨jb, ib⟩ | rb) | ⟨ub, pb⟩
        · exact Or.inr (hpin_real ⟨hbp.1.symm, fun h => hbp.2.1 (by
            have := congrArg ν.val h; rw [ν.property] at this; exact this.symm),
            hbp.2.2.2, hbp.2.2.1⟩)
        · exact Or.inr (hopen_cln ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, ν.property]),
            hbp.2.2.2, hbp.2.2.1⟩ jb ib rfl)
        · -- Both `ra` and `rb` are real vertices.
          let ν' := blockingMove ν hbp.1.ne hbp.2.1
          have hst : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν ν' :=
            ⟨haccν, _, _, hbp, rfl⟩
          have hacc' := blockingMove_isAcceptable haccν hbp.1 hbp.2.1
          have hpl' := degPi2_nonpad_step_preserves_padsLocked h4 hk1 hplν hbp
          have hpins' := degPi2_step_preserves_pinsLocked h4 hk hst hpinsν
          have hcl' := hpres_closed hbp (by intro _ _ h; cases h) (by intro _ _ h; cases h)
          have hreal_sing : ∀ {r₁ r₂ : QRealV φ}
              (hb : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k ν
                (mkPi2Real r₁) (mkPi2Real r₂)) {t : QRealV φ},
              ν.val (mkPi2Real r₁) = mkPi2Real t →
              (blockingMove ν hb.1.ne hb.2.1).val (mkPi2Real t) = mkPi2Real t := by
            intro r₁ r₂ hb t ht
            have htr1 : t ≠ r₁ := fun h => hsing r₁ (by rw [ht, h])
            have htr2 : t ≠ r₂ := fun h => hb.2.1 (by rw [ht, h])
            simp [blockingMove, blockingMoveFun, ht, htr1, htr2, mkPi2Real]
          rcases hma : ν.val (mkPi2Real ra) with (⟨va, nda⟩ | ⟨j, i⟩ | ta) | ⟨u, p⟩
          · rcases hmb : ν.val (mkPi2Real rb) with (⟨vb, ndb⟩ | ⟨j, i⟩ | tb) | ⟨u, p⟩
            · -- Both `ra` and `rb` were matched to pins; `realPinSet` strictly shrinks.
              have hss : realPinSet ν' ⊂ realPinSet ν := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun t ht => ?_, fun heq => ?_⟩
                · simp only [realPinSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  obtain ⟨v, nd, hv⟩ := ht
                  have hne_ra : t ≠ ra := by
                    intro h; subst h; rw [blockingMove_apply_left ν _ _] at hv; cases hv
                  have hne_rb : t ≠ rb := by
                    intro h; subst h; rw [blockingMove_apply_right ν _ _] at hv; cases hv
                  have hsame : ν'.val (mkPi2Real t) = ν.val (mkPi2Real t) :=
                    blockingMove_apply_other ν hbp.1.ne hbp.2.1
                      (fun h => hne_ra (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))
                      (fun h => hne_rb (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))
                      (by rw [hma]; simp [mkPi2Real])
                      (by rw [hmb]; simp [mkPi2Real])
                  rw [hsame] at hv; exact ⟨v, nd, hv⟩
                · have hin : ra ∈ realPinSet ν' := heq ▸
                    Finset.mem_filter.mpr ⟨Finset.mem_univ ra, va, nda, hma⟩
                  obtain ⟨v, nd, hv⟩ := (Finset.mem_filter.mp hin).2
                  rw [blockingMove_apply_left ν _ _] at hv; cases hv
              have hlt : (realPinSet ν').card < n := hcard ▸ Finset.card_lt_card hss
              rcases ih _ hlt ν' rfl hacc' hpl' hpins' hcl' with
                ⟨μs, hr', hst'⟩ | ⟨μ', hr', ha', hp', hpi', hop'⟩
              · exact Or.inl ⟨μs, (Relation.ReflTransGen.single hst).trans hr', hst'⟩
              · exact Or.inr ⟨μ', (Relation.ReflTransGen.single hst).trans hr', ha', hp', hpi', hop'⟩
            · exact absurd hmb (hnot_cln_partner (Sum.inr (Sum.inr rb)) (by intro _ _ h; cases h) j i)
            · have htb_sing : ν'.val (mkPi2Real tb) = mkPi2Real tb := by
                have htr1 : tb ≠ rb := fun h => hsing rb (by rw [hmb, h])
                have htr2 : tb ≠ ra := fun h =>
                  hbp.2.1 (by have := congrArg ν.val hmb; rw [ν.property, h] at this; exact this.symm)
                simp [ν', blockingMove, blockingMoveFun, hmb, htr1, htr2, mkPi2Real]
              obtain ⟨μ', hr', ha', hp', hpi', hop'⟩ :=
                degPi2_open_from_single_real h4 hk hacc' hpl' hpins' hcl' tb htb_sing
              exact Or.inr ⟨μ', (Relation.ReflTransGen.single hst).trans hr', ha', hp', hpi', hop'⟩
            · exact absurd hmb (degPi2_nonpad_not_pad_of_padsLocked h4 hk1 hplν _ u p)
          · exact absurd hma (hnot_cln_partner (Sum.inr (Sum.inr ra)) (by intro _ _ h; cases h) j i)
          · obtain ⟨μ', hr', ha', hp', hpi', hop'⟩ :=
              degPi2_open_from_single_real h4 hk hacc' hpl' hpins' hcl' ta (hreal_sing hbp hma)
            exact Or.inr ⟨μ', (Relation.ReflTransGen.single hst).trans hr', ha', hp', hpi', hop'⟩
          · exact absurd hma (degPi2_nonpad_not_pad_of_padsLocked h4 hk1 hplν _ u p)
        · exact absurd ⟨hbp.1.symm, fun h => hbp.2.1 (by rw [← h, ν.property]),
            hbp.2.2.2, hbp.2.2.1⟩ (degPi2_no_pad_bp_of_padsLocked h4 hk1 hplν ub pb _)
      · exact absurd hbp (degPi2_no_pad_bp_of_padsLocked h4 hk1 hplν ua pa b)
  exact haux (realPinSet μ).card μ rfl hacc hpl hpins hclosed

/-- Propagate `Pi2RingReady` from cell `j` to its closed successor `qRingNext φ j` in four steps,
preserving `IsAcceptable`, `Pi2PadsLocked`, `Pi2PinsLocked`, and every other cell's matching. -/
private theorem degPi2_stage2_propagate_step {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (j : Fin (qRingLen φ))
    (hrdy : Pi2RingReady φ k μ j)
    (hclosed : Pi2RingClosed φ k μ (qRingNext φ j)) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      Pi2RingReady φ k μ' j ∧
      Pi2RingReady φ k μ' (qRingNext φ j) ∧
      (∀ j' : Fin (qRingLen φ), j' ≠ j → j' ≠ qRingNext φ j →
        ∀ i : Fin 4, μ'.val (mkPi2Cln j' i) = μ.val (mkPi2Cln j' i)) := by
  have hk1 : 1 ≤ k := by omega
  let jn := qRingNext φ j
  have hjne : jn ≠ j := by
    intro h; have := congrArg Fin.val h; simp only [jn, qRingNext] at this
    by_cases hlt : j.val + 1 < qRingLen φ
    · rw [Nat.mod_eq_of_lt hlt] at this; omega
    · have hjeq : j.val + 1 = qRingLen φ := by omega
      rw [hjeq, Nat.mod_self] at this; omega
  have hn_10 : μ.val (mkPi2Cln jn 1) = mkPi2Cln jn 0 := by
    rw [← hclosed.1, μ.property]
  have hj_32 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
    rw [← hrdy.2.2, μ.property]
  -- Step 1: `(c0(j), c1(jn))`.
  have hadj1 : (degPi2Graph φ h4 hk1).Adj (mkPi2Cln j 0) (mkPi2Cln jn 1) := by
    change mkPi2Cln jn 1 ∈ degPi2Pref φ hk1 (mkPi2Cln j 0)
    simp [degPi2Pref, jn]
  have hbp1 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
      (mkPi2Cln j 0) (mkPi2Cln jn 1) := by
    refine ⟨hadj1, by rw [hrdy.1]; simp [mkPi2Cln], ?_, ?_⟩
    · rw [hrdy.1, degPi2Rank_cln0_next1 h4 hk1 j, degPi2Rank_cln0_self h4 hk1 j]; omega
    · have hp0 := degPi2Rank_cln1_prev0 h4 hk1 jn
      rw [show qRingPrev φ jn = j from qRingPrev_qRingNext h4 j] at hp0
      rw [hn_10, hp0, degPi2Rank_cln1_0 h4 hk1 jn]; omega
  set μ₁ := blockingMove μ hbp1.1.ne hbp1.2.1
  have hst1 : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ₁ :=
    ⟨hacc, _, _, hbp1, rfl⟩
  have hacc1 := blockingMove_isAcceptable hacc hbp1.1 hbp1.2.1
  have hpl1 := degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl hbp1
  have hpins1 := degPi2_step_preserves_pinsLocked h4 hk hst1 hpins
  have h1_j0 : μ₁.val (mkPi2Cln j 0) = mkPi2Cln jn 1 := blockingMove_apply_left μ _ _
  have h1_j1 : μ₁.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
    rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Cln])
      (by simp [mkPi2Cln, hjne.symm]) (by rw [hrdy.1]; simp [mkPi2Cln])
      (by rw [hn_10]; simp [mkPi2Cln, hjne.symm]), hrdy.2.1]
  have h1_j3 : μ₁.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
    rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Cln])
      (by simp [mkPi2Cln, hjne.symm]) (by rw [hrdy.1]; simp [mkPi2Cln])
      (by rw [hn_10]; simp [mkPi2Cln, hjne.symm]), hj_32]
  have h1_n0 : μ₁.val (mkPi2Cln jn 0) = mkPi2Cln jn 0 := by
    simp [μ₁, blockingMove, blockingMoveFun, hn_10, hrdy.1, hjne, mkPi2Cln]
  have h1_n2 : μ₁.val (mkPi2Cln jn 2) = mkPi2Cln jn 3 := by
    rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Cln, hjne])
      (by simp [mkPi2Cln]) (by rw [hrdy.1]; simp [mkPi2Cln, hjne])
      (by rw [hn_10]; simp [mkPi2Cln]), hclosed.2]
  have h1_other : ∀ j' : Fin (qRingLen φ), j' ≠ j → j' ≠ jn →
      ∀ i : Fin 4, μ₁.val (mkPi2Cln j' i) = μ.val (mkPi2Cln j' i) := fun j' hj' hjn' i =>
    blockingMove_apply_other μ hbp1.1.ne hbp1.2.1
      (by simp [mkPi2Cln, hj']) (by simp [mkPi2Cln, hjn'])
      (by rw [hrdy.1]; simp [mkPi2Cln, hj']) (by rw [hn_10]; simp [mkPi2Cln, hjn'])
  -- Step 2: `(c0(j), c3(j))`.
  have hbp2 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁
      (mkPi2Cln j 0) (mkPi2Cln j 3) := by
    refine ⟨degPi2_adj_cln03 h4 hk1 j, by rw [h1_j0]; simp [mkPi2Cln, hjne], ?_, ?_⟩
    · rw [h1_j0, degPi2Rank_cln0_3 h4 hk1 j, degPi2Rank_cln0_next1 h4 hk1 j]; omega
    · rw [h1_j3, degPi2Rank_cln3_0 h4 hk1 j, degPi2Rank_cln3_2 h4 hk1 j]; omega
  set μ₂ := blockingMove μ₁ hbp2.1.ne hbp2.2.1
  have hst2 : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁ μ₂ :=
    ⟨hacc1, _, _, hbp2, rfl⟩
  have hacc2 := blockingMove_isAcceptable hacc1 hbp2.1 hbp2.2.1
  have hpl2 := degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl1 hbp2
  have hpins2 := degPi2_step_preserves_pinsLocked h4 hk hst2 hpins1
  have h2_j0 : μ₂.val (mkPi2Cln j 0) = mkPi2Cln j 3 := blockingMove_apply_left μ₁ _ _
  have h2_j1 : μ₂.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
    rw [blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1 (by simp [mkPi2Cln]) (by simp [mkPi2Cln])
      (by rw [h1_j0]; simp [mkPi2Cln, hjne.symm]) (by rw [h1_j3]; simp [mkPi2Cln]), h1_j1]
  have h2_j2 : μ₂.val (mkPi2Cln j 2) = mkPi2Cln j 2 := by
    simp [μ₂, blockingMove, blockingMoveFun, h1_j3, h1_j0, hjne.symm, mkPi2Cln]
  have h2_n1 : μ₂.val (mkPi2Cln jn 1) = mkPi2Cln jn 1 := by
    simp [μ₂, blockingMove, blockingMoveFun, h1_j0, hjne, mkPi2Cln]
  have h2_n0 : μ₂.val (mkPi2Cln jn 0) = mkPi2Cln jn 0 := by
    rw [blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1 (by simp [mkPi2Cln, hjne])
      (by simp [mkPi2Cln, hjne]) (by rw [h1_j0]; simp [mkPi2Cln])
      (by rw [h1_j3]; simp [mkPi2Cln, hjne]), h1_n0]
  have h2_n2 : μ₂.val (mkPi2Cln jn 2) = mkPi2Cln jn 3 := by
    rw [blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1 (by simp [mkPi2Cln, hjne])
      (by simp [mkPi2Cln, hjne]) (by rw [h1_j0]; simp [mkPi2Cln])
      (by rw [h1_j3]; simp [mkPi2Cln, hjne]), h1_n2]
  have h2_other : ∀ j' : Fin (qRingLen φ), j' ≠ j → j' ≠ jn →
      ∀ i : Fin 4, μ₂.val (mkPi2Cln j' i) = μ₁.val (mkPi2Cln j' i) := fun j' hj' hjn' i =>
    blockingMove_apply_other μ₁ hbp2.1.ne hbp2.2.1
      (by simp [mkPi2Cln, hj']) (by simp [mkPi2Cln, hj'])
      (by rw [h1_j0]; simp [mkPi2Cln, hjn']) (by rw [h1_j3]; simp [mkPi2Cln, hj'])
  -- Step 3: `(c0(j), c2(j))`.
  have hbp3 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₂
      (mkPi2Cln j 0) (mkPi2Cln j 2) := by
    refine ⟨degPi2_adj_cln02 h4 hk1 j, by rw [h2_j0]; simp [mkPi2Cln], ?_, ?_⟩
    · rw [h2_j0, degPi2Rank_cln0_2 h4 hk1 j, degPi2Rank_cln0_3 h4 hk1 j]; omega
    · rw [h2_j2, degPi2Rank_cln2_0 h4 hk1 j, degPi2Rank_cln2_self h4 hk1 j]; omega
  set μ₃ := blockingMove μ₂ hbp3.1.ne hbp3.2.1
  have hst3 : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₂ μ₃ :=
    ⟨hacc2, _, _, hbp3, rfl⟩
  have hacc3 := blockingMove_isAcceptable hacc2 hbp3.1 hbp3.2.1
  have hpl3 := degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl2 hbp3
  have hpins3 := degPi2_step_preserves_pinsLocked h4 hk hst3 hpins2
  have h3_j0 : μ₃.val (mkPi2Cln j 0) = mkPi2Cln j 2 := blockingMove_apply_left μ₂ _ _
  have h3_j2 : μ₃.val (mkPi2Cln j 2) = mkPi2Cln j 0 := blockingMove_apply_right μ₂ _ _
  have h3_j1 : μ₃.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
    rw [blockingMove_apply_other μ₂ hbp3.1.ne hbp3.2.1 (by simp [mkPi2Cln]) (by simp [mkPi2Cln])
      (by rw [h2_j0]; simp [mkPi2Cln]) (by rw [h2_j2]; simp [mkPi2Cln]), h2_j1]
  have h3_j3 : μ₃.val (mkPi2Cln j 3) = mkPi2Cln j 3 := by
    simp [μ₃, blockingMove, blockingMoveFun, h2_j0, mkPi2Cln]
  have h3_out : ∀ j' : Fin (qRingLen φ), j' ≠ j →
      ∀ i : Fin 4, μ₃.val (mkPi2Cln j' i) = μ₂.val (mkPi2Cln j' i) := fun j' hj' i =>
    blockingMove_apply_other μ₂ hbp3.1.ne hbp3.2.1 (by simp [mkPi2Cln, hj'])
      (by simp [mkPi2Cln, hj']) (by rw [h2_j0]; simp [mkPi2Cln, hj'])
      (by rw [h2_j2]; simp [mkPi2Cln, hj'])
  -- Step 4: `(c2(j), c3(j))`.
  have hbp4 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₃
      (mkPi2Cln j 2) (mkPi2Cln j 3) := by
    refine ⟨degPi2_adj_cln23 h4 hk1 j, by rw [h3_j2]; simp [mkPi2Cln], ?_, ?_⟩
    · rw [h3_j2, degPi2Rank_cln2_3 h4 hk1 j, degPi2Rank_cln2_0 h4 hk1 j]; omega
    · rw [h3_j3, degPi2Rank_cln3_2 h4 hk1 j, degPi2Rank_cln3_self h4 hk1 j]; omega
  set μ₄ := blockingMove μ₃ hbp4.1.ne hbp4.2.1
  have hst4 : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₃ μ₄ :=
    ⟨hacc3, _, _, hbp4, rfl⟩
  have h4_j0 : μ₄.val (mkPi2Cln j 0) = mkPi2Cln j 0 := by
    simp [μ₄, blockingMove, blockingMoveFun, h3_j2, mkPi2Cln]
  have h4_j1 : μ₄.val (mkPi2Cln j 1) = mkPi2Cln j 1 := by
    rw [blockingMove_apply_other μ₃ hbp4.1.ne hbp4.2.1 (by simp [mkPi2Cln]) (by simp [mkPi2Cln])
      (by rw [h3_j2]; simp [mkPi2Cln]) (by rw [h3_j3]; simp [mkPi2Cln]), h3_j1]
  have h4_j2 : μ₄.val (mkPi2Cln j 2) = mkPi2Cln j 3 := blockingMove_apply_left μ₃ _ _
  have h4_out : ∀ j' : Fin (qRingLen φ), j' ≠ j →
      ∀ i : Fin 4, μ₄.val (mkPi2Cln j' i) = μ₃.val (mkPi2Cln j' i) := fun j' hj' i =>
    blockingMove_apply_other μ₃ hbp4.1.ne hbp4.2.1 (by simp [mkPi2Cln, hj'])
      (by simp [mkPi2Cln, hj']) (by rw [h3_j2]; simp [mkPi2Cln, hj'])
      (by rw [h3_j3]; simp [mkPi2Cln, hj'])
  refine ⟨μ₄, (((Relation.ReflTransGen.single hst1).tail hst2).tail hst3).tail hst4,
    blockingMove_isAcceptable hacc3 hbp4.1 hbp4.2.1,
    degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl3 hbp4,
    degPi2_step_preserves_pinsLocked h4 hk hst4 hpins3,
    ⟨h4_j0, h4_j1, h4_j2⟩,
    ⟨by rw [h4_out jn hjne 0, h3_out jn hjne 0, h2_n0],
     by rw [h4_out jn hjne 1, h3_out jn hjne 1, h2_n1],
     by rw [h4_out jn hjne 2, h3_out jn hjne 2, h2_n2]⟩,
    fun j' hj' hjn' i => by
      rw [h4_out j' hj' i, h3_out j' hj' i, h2_other j' hj' hjn' i, h1_other j' hj' hjn' i]⟩

/-- Stage 2 (`k ≥ 2`): from `IsAcceptable ∧ Pi2PadsLocked ∧ Pi2PinsLocked`, either reach a
`k`-stable matching directly, or reach a state with every ring cell in `Pi2RingReady`. -/
private theorem degPi2_stage2_all_ready_or_stable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ) :
    (∃ μs : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μs ∧
      IsKStable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μs) ∨
    (∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      ∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ' j) := by
  have hk1 : 1 ≤ k := by omega
  -- Obtain either a `k`-stable matching or a state with at least one ready cell `j₀`.
  have hone :
      (∃ μs, KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μs ∧
        IsKStable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μs) ∨
      (∃ μ₁, KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ₁ ∧
        IsAcceptable (degPi2Graph φ h4 hk1) μ₁ ∧ Pi2PadsLocked h4 hk1 μ₁ ∧
        Pi2PinsLocked φ k μ₁ ∧ ∃ j₀ : Fin (qRingLen φ), Pi2RingReady φ k μ₁ j₀) := by
    by_cases hall : ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ j
    · rcases degPi2_stage2_allClosed_step h4 hk hacc hpl hpins hall with
        hstab | ⟨μ₀, hr₀, hacc₀, hpl₀, hpins₀, j₀, hopen₀⟩
      · exact Or.inl hstab
      · obtain ⟨μ₁, hr₁, hacc₁, hpl₁, hpins₁, hrdy₁, _, _⟩ :=
          degPi2_makeReady_one h4 hk hacc₀ hpl₀ hpins₀ j₀ hopen₀
        exact Or.inr ⟨μ₁, hr₀.trans hr₁, hacc₁, hpl₁, hpins₁, j₀, hrdy₁⟩
    · push_neg at hall
      obtain ⟨j₀, hopen₀⟩ := hall
      obtain ⟨μ₁, hr₁, hacc₁, hpl₁, hpins₁, hrdy₁, _, _⟩ :=
        degPi2_makeReady_one h4 hk hacc hpl hpins j₀ hopen₀
      exact Or.inr ⟨μ₁, hr₁, hacc₁, hpl₁, hpins₁, j₀, hrdy₁⟩
  rcases hone with hstab | ⟨μ₁, hr₁, hacc₁, hpl₁, hpins₁, j₀, hrdy₀⟩
  · exact Or.inl hstab
  · right
    let ringStep : ℕ → Fin (qRingLen φ) :=
      fun t => ⟨(j₀.val + t) % qRingLen φ, Nat.mod_lt _ (by omega)⟩
    have hstep_zero : ringStep 0 = j₀ := by
      apply Fin.ext; simp [ringStep, Nat.mod_eq_of_lt j₀.isLt]
    have hstep_succ : ∀ t : ℕ, ringStep (t + 1) = qRingNext φ (ringStep t) := by
      intro t; apply Fin.ext
      simp only [ringStep, qRingNext]
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < qRingLen φ)]
    have hind : ∀ n : ℕ,
        ∃ ν : Matching (DegPi2V φ k),
          KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁ ν ∧
          IsAcceptable (degPi2Graph φ h4 hk1) ν ∧
          Pi2PadsLocked h4 hk1 ν ∧
          Pi2PinsLocked φ k ν ∧
          ∀ t ≤ n, Pi2RingReady φ k ν (ringStep t) := by
      intro n
      induction n with
      | zero =>
        refine ⟨μ₁, .refl, hacc₁, hpl₁, hpins₁, fun t ht => ?_⟩
        have ht0 : t = 0 := by omega
        rw [ht0, hstep_zero]; exact hrdy₀
      | succ n ih =>
        obtain ⟨ν, hrν, haccν, hplν, hpinsν, hpref⟩ := ih
        by_cases hcl : Pi2RingClosed φ k ν (ringStep (n + 1))
        · rw [hstep_succ n] at hcl
          obtain ⟨ν', hr', hacc', hpl', hpins', hrdy_n, hrdy_next, hother⟩ :=
            degPi2_stage2_propagate_step h4 hk haccν hplν hpinsν (ringStep n)
              (hpref n (Nat.le_refl n)) hcl
          refine ⟨ν', hrν.trans hr', hacc', hpl', hpins', fun t ht => ?_⟩
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          · rw [hstep_succ n]; exact hrdy_next
          · have ht_le : t ≤ n := Nat.lt_succ_iff.mp hlt
            by_cases h1 : ringStep t = ringStep n
            · exact h1 ▸ hrdy_n
            by_cases h2 : ringStep t = qRingNext φ (ringStep n)
            · exact h2 ▸ hrdy_next
            · have hp := hpref t ht_le
              exact ⟨(hother _ h1 h2 0).trans hp.1, (hother _ h1 h2 1).trans hp.2.1,
                (hother _ h1 h2 2).trans hp.2.2⟩
        · obtain ⟨ν', hr', hacc', hpl', hpins', hrdy_next, hpres, _⟩ :=
            degPi2_makeReady_one h4 hk haccν hplν hpinsν (ringStep (n + 1)) hcl
          refine ⟨ν', hrν.trans hr', hacc', hpl', hpins', fun t ht => ?_⟩
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          · exact hrdy_next
          · by_cases heq : ringStep t = ringStep (n + 1)
            · exact heq ▸ hrdy_next
            · exact hpres _ heq (hpref t (Nat.lt_succ_iff.mp hlt))
    obtain ⟨μ₂, hr₂, hacc₂, hpl₂, hpins₂, hpref₂⟩ := hind (qRingLen φ)
    refine ⟨μ₂, hr₁.trans hr₂, hacc₂, hpl₂, hpins₂, fun j => ?_⟩
    let t := (j.val + qRingLen φ - j₀.val) % qRingLen φ
    have ht_le : t ≤ qRingLen φ := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hst : ringStep t = j := by
      apply Fin.ext; dsimp only [ringStep, t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hj₀ := j₀.isLt; have hj := j.isLt
      have h1 : j₀.val + (j.val + qRingLen φ - j₀.val) = j.val + qRingLen φ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [← hst]; exact hpref₂ t ht_le

/-- Stage 3 helper: using ready cell `j`, make `mkPi2Real (qRealOfRing φ j)` single while
preserving `IsAcceptable`, `Pi2PadsLocked`, `Pi2PinsLocked`, `∀ j', Pi2RingReady`, and every
already-single real vertex. -/
private theorem degPi2_clear_one_real {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (hrdy : ∀ j' : Fin (qRingLen φ), Pi2RingReady φ k μ j')
    (j : Fin (qRingLen φ)) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      (∀ j' : Fin (qRingLen φ), Pi2RingReady φ k μ' j') ∧
      μ'.val (mkPi2Real (qRealOfRing φ j)) = mkPi2Real (qRealOfRing φ j) ∧
      (∀ t : QRealV φ, μ.val (mkPi2Real t) = mkPi2Real t → μ'.val (mkPi2Real t) = mkPi2Real t) := by
  have hk1 : 1 ≤ k := by omega
  let r := qRealOfRing φ j
  by_cases hsing : μ.val (mkPi2Real r) = mkPi2Real r
  · exact ⟨μ, .refl, hacc, hpl, hpins, hrdy, hsing, fun _ h => h⟩
  · have hr_not_cln : ∀ j' i, μ.val (mkPi2Real r) ≠ mkPi2Cln j' i := by
      intro j' i heq
      have hinv := congrArg μ.val heq; rw [μ.property] at hinv
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
        rfl | rfl | rfl | rfl
      · rw [(hrdy j').1] at hinv; cases hinv
      · rw [(hrdy j').2.1] at hinv; cases hinv
      · rw [(hrdy j').2.2] at hinv; cases hinv
      · have h32 : μ.val (mkPi2Cln j' 3) = mkPi2Cln j' 2 := by rw [← (hrdy j').2.2, μ.property]
        rw [h32] at hinv; cases hinv
    have hrk_r_ge : k + 1 ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Real r) (μ.val (mkPi2Real r)) := by
      have hmem : μ.val (mkPi2Real r) ∈ degPi2Pref φ hk1 (mkPi2Real r) := by
        rcases hacc (mkPi2Real r) with hs | ha
        · exact absurd hs hsing
        · exact ha
      have hpref : degPi2Pref φ hk1 (mkPi2Real r) =
          ([mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k)) ++
          (realCorePi2 φ k r ++ [mkPi2Cln (qRingOfReal φ r) 1] ++
            privPi2 (Sum.inr (Sum.inr r)) (p2Idx k)) := by
        simp [degPi2Pref, List.append_assoc]
      rw [hpref, List.mem_append] at hmem
      have hmem_rest : μ.val (mkPi2Real r) ∈
          realCorePi2 φ k r ++ [mkPi2Cln (qRingOfReal φ r) 1] ++
            privPi2 (Sum.inr (Sum.inr r)) (p2Idx k) := by
        rcases hmem with hpre | hrest
        · exfalso; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with h0 | hpb
          · exact hr_not_cln (qRingOfReal φ r) 0 h0
          · rcases mem_privPi2.mp hpb with ⟨p, _, hp⟩
            exact degPi2_nonpad_not_pad_of_padsLocked h4 hk1 hpl _ _ p hp
        · exact hrest
      obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem_rest
      rw [hl] at hpref
      have hsplit : degPi2Pref φ hk1 (mkPi2Real r) =
          (([mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k)) ++ l₁) ++
          μ.val (mkPi2Real r) :: l₂ := by
        rw [hpref]; simp [List.append_assoc]
      rw [degPi2Rank_of_split h4 hk1 hsplit]
      have hpb := length_pbIdx hk1
      simp only [List.length_append, List.length_cons, List.length_nil, length_privPi2, hpb]
      omega
    -- Move 1: `(c0(j), r)`.
    have hadj1 : (degPi2Graph φ h4 hk1).Adj (mkPi2Cln j 0) (mkPi2Real r) := by
      change mkPi2Real r ∈ degPi2Pref φ hk1 (mkPi2Cln j 0); simp [degPi2Pref, r]
    have hbp1 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ
        (mkPi2Cln j 0) (mkPi2Real r) := by
      refine ⟨hadj1, by rw [(hrdy j).1]; simp [mkPi2Cln, mkPi2Real], ?_, ?_⟩
      · rw [(hrdy j).1, degPi2Rank_cln0_real h4 hk1 j, degPi2Rank_cln0_self h4 hk1 j]; omega
      · have hr0 := degPi2Rank_real_cln0 h4 hk1 r
        rw [show qRingOfReal φ r = j from qRingOfReal_qRealOfRing φ j] at hr0
        rw [hr0]; omega
    set μ₁ := blockingMove μ hbp1.1.ne hbp1.2.1
    have hst1 : KBlockingStep (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ μ₁ :=
      ⟨hacc, _, _, hbp1, rfl⟩
    have hacc1 := blockingMove_isAcceptable hacc hbp1.1 hbp1.2.1
    have hpl1 := degPi2_nonpad_step_preserves_padsLocked h4 hk1 hpl hbp1
    have hpins1 := degPi2_step_preserves_pinsLocked h4 hk hst1 hpins
    have h1_0r : μ₁.val (mkPi2Cln j 0) = mkPi2Real r := blockingMove_apply_left μ _ _
    have h32 : μ.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by rw [← (hrdy j).2.2, μ.property]
    have h1_32 : μ₁.val (mkPi2Cln j 3) = mkPi2Cln j 2 := by
      rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Cln])
        (by simp [mkPi2Cln, mkPi2Real]) (by rw [(hrdy j).1]; simp [mkPi2Cln])
        (fun h => hr_not_cln j 3 h.symm), h32]
    have h1_other : ∀ j' : Fin (qRingLen φ), j' ≠ j → Pi2RingReady φ k μ₁ j' := by
      intro j' hj'
      have hpres : ∀ i : Fin 4, μ₁.val (mkPi2Cln j' i) = μ.val (mkPi2Cln j' i) := fun i =>
        blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Cln, hj'])
          (by simp [mkPi2Cln, mkPi2Real]) (by rw [(hrdy j).1]; simp [mkPi2Cln, hj'])
          (fun h => hr_not_cln j' i h.symm)
      exact ⟨(hpres 0).trans (hrdy j').1, (hpres 1).trans (hrdy j').2.1, (hpres 2).trans (hrdy j').2.2⟩
    have h1_sing : ∀ t : QRealV φ, μ.val (mkPi2Real t) = mkPi2Real t →
        μ₁.val (mkPi2Real t) = mkPi2Real t := by
      intro t ht
      have htr : t ≠ r := fun h => hsing (h ▸ ht)
      have hmt : mkPi2Real (φ := φ) (k := k) t ≠ μ.val (mkPi2Real r) := by
        intro h; have := congrArg μ.val h; rw [μ.property, ht] at this
        exact htr (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this)))
      rw [blockingMove_apply_other μ hbp1.1.ne hbp1.2.1 (by simp [mkPi2Real, mkPi2Cln])
        (by simp [mkPi2Real, htr]) (by rw [(hrdy j).1]; simp [mkPi2Real, mkPi2Cln]) hmt, ht]
    -- Move 2: `(c0(j), c3(j))` makes `r` single.
    have hbp2 : IsKBlockingPair (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ₁
        (mkPi2Cln j 0) (mkPi2Cln j 3) := by
      refine ⟨degPi2_adj_cln03 h4 hk1 j, by rw [h1_0r]; simp [mkPi2Real, mkPi2Cln], ?_, ?_⟩
      · rw [h1_0r, degPi2Rank_cln0_3 h4 hk1 j, degPi2Rank_cln0_real h4 hk1 j]; omega
      · rw [h1_32, degPi2Rank_cln3_0 h4 hk1 j, degPi2Rank_cln3_2 h4 hk1 j]; omega
    obtain ⟨hst2, hacc2, hpl2, hpins2, hr2_other, h2_sing⟩ :=
      degPi2_cln_internal_step h4 hk hacc1 hpl1 hpins1 j 0 3 hbp2
    set μ₂ := blockingMove μ₁ hbp2.1.ne hbp2.2.1
    have h2_03 : μ₂.val (mkPi2Cln j 0) = mkPi2Cln j 3 := blockingMove_apply_left μ₁ _ _
    have h2_r : μ₂.val (mkPi2Real r) = mkPi2Real r := by
      simp [μ₂, blockingMove, blockingMoveFun, h1_0r, mkPi2Real, mkPi2Cln]
    have hopen2 : ¬ Pi2RingClosed φ k μ₂ j := by
      intro hcl; have := hcl.1; rw [h2_03] at this; simp [mkPi2Cln] at this
    obtain ⟨μ₃, hr3, hacc3, hpl3, hpins3, hrdy_j3, hr3_other, h3_sing⟩ :=
      degPi2_makeReady_one h4 hk hacc2 hpl2 hpins2 j hopen2
    refine ⟨μ₃, ((Relation.ReflTransGen.single hst1).tail hst2).trans hr3,
      hacc3, hpl3, hpins3, fun j' => ?_, h3_sing r h2_r, fun t ht => h3_sing t (h2_sing t (h1_sing t ht))⟩
    by_cases hj' : j' = j
    · exact hj' ▸ hrdy_j3
    · exact hr3_other j' hj' (hr2_other j' hj' (h1_other j' hj'))

/-- Stage 3 (`k ≥ 2`): from `IsAcceptable ∧ Pi2PadsLocked ∧ Pi2PinsLocked ∧ ∀ j, Pi2RingReady`,
reach a state where every real vertex in `QRealV φ` is single. -/
private theorem degPi2_stage3_clear_all_reals {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpins : Pi2PinsLocked φ k μ)
    (hrdy : ∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ j) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 (by omega)) μ' ∧
      Pi2PadsLocked h4 (by omega) μ' ∧
      Pi2PinsLocked φ k μ' ∧
      (∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ' j) ∧
      (∀ r : QRealV φ, μ'.val (mkPi2Real r) = mkPi2Real r) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hbuild : ∀ S : Finset (Fin (qRingLen φ)),
      ∃ ν : Matching (DegPi2V φ k),
        KReachable (degPi2Graph φ h4 hk1) (degPi2Profile φ h4 hk1).rank k μ ν ∧
        IsAcceptable (degPi2Graph φ h4 hk1) ν ∧
        Pi2PadsLocked h4 hk1 ν ∧
        Pi2PinsLocked φ k ν ∧
        (∀ j : Fin (qRingLen φ), Pi2RingReady φ k ν j) ∧
        ∀ j ∈ S, ν.val (mkPi2Real (qRealOfRing φ j)) = mkPi2Real (qRealOfRing φ j) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨μ, .refl, hacc, hpl, hpins, hrdy, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert j S _ ih =>
      obtain ⟨ν, hrν, haccν, hplν, hpinsν, hrdyν, hsingν⟩ := ih
      obtain ⟨ν', hr', hacc', hpl', hpins', hrdy', hsing_j, hkeep⟩ :=
        degPi2_clear_one_real h4 hk haccν hplν hpinsν hrdyν j
      refine ⟨ν', hrν.trans hr', hacc', hpl', hpins', hrdy', fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hj'S
      · exact hsing_j
      · exact hkeep (qRealOfRing φ j') (hsingν j' hj'S)
  obtain ⟨μ', hr', hacc', hpl', hpins', hrdy', hsing'⟩ := hbuild Finset.univ
  refine ⟨μ', hr', hacc', hpl', hpins', hrdy', fun r => ?_⟩
  have h := hsing' (qRingOfReal φ r) (Finset.mem_univ _)
  rwa [qRealOfRing_qRingOfReal] at h

/-! ### Stage 4: Rebuilding Real Vertices and Closing the Ring -/

/-- Exact pin assignment predicate: each `p_v` is matched to `t_v` if `x v = true` and `f_v`
if `x v = false`. -/
private def Pi2PinsMatch {φ : QFormula} {k : ℕ} (x : Fin φ.numX → Bool)
    (μ : Matching (DegPi2V φ k)) : Prop :=
  ∀ v : Fin φ.numX, μ.val (mkPi2Pin v .p) = mkPi2Pin v (if x v then .t else .f)

private noncomputable def degPi2SatSlot {φ : QFormula} {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (c : Fin φ.clauses.length) : Fin 3 :=
  Classical.choose (hholds c)

private theorem degPi2SatSlot_spec {φ : QFormula} {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    (hholds : φ.Holds x y) (c : Fin φ.clauses.length) :
    Sum.elim x y (φ.clauses[c] (degPi2SatSlot hholds c)).1 =
      (φ.clauses[c] (degPi2SatSlot hholds c)).2 :=
  Classical.choose_spec (hholds c)

/-- Target fixed-point-free involution on `QRealV φ` induced by `(x, y)` with `φ.Holds x y`. -/
private noncomputable def degPi2TargetReal (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) : QRealV φ → QRealV φ
  | Sum.inl ⟨v, i, true⟩ =>
      if y v then Sum.inl ⟨v, i, false⟩
      else Sum.inl ⟨v, cycPrev (two_le_yVarLen φ v) i, false⟩
  | Sum.inl ⟨v, i, false⟩ =>
      if y v then Sum.inl ⟨v, i, true⟩
      else Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩
  | Sum.inr (c, .d) => Sum.inr (c, .w (degPi2SatSlot hholds c))
  | Sum.inr (c, .b) => Sum.inr (c, .c)
  | Sum.inr (c, .c) => Sum.inr (c, .b)
  | Sum.inr (c, .w j) =>
      if j = degPi2SatSlot hholds c then Sum.inr (c, .d)
      else if j = degPi2SatSlot hholds c + 1 then Sum.inr (c, .w (degPi2SatSlot hholds c + 2))
      else Sum.inr (c, .w (degPi2SatSlot hholds c + 1))

private theorem degPi2TargetReal_invol (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    degPi2TargetReal φ hholds (degPi2TargetReal φ hholds r) = r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;>
      simp [degPi2TargetReal, hyv, cycPrev_cycNext, cycNext_cycPrev]
  · cases nd with
    | d => simp [degPi2TargetReal]
    | b => simp [degPi2TargetReal]
    | c => simp [degPi2TargetReal]
    | w j =>
      generalize hs : degPi2SatSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp [degPi2TargetReal, hs]

private theorem degPi2TargetReal_ne (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    degPi2TargetReal φ hholds r ≠ r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;> simp [degPi2TargetReal, hyv]
  · cases nd with
    | d => simp [degPi2TargetReal]
    | b => simp [degPi2TargetReal]
    | c => simp [degPi2TargetReal]
    | w j =>
      generalize hs : degPi2SatSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp [degPi2TargetReal, hs]

private theorem degPi2TargetReal_mem_core (φ : QFormula) (k : ℕ) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    mkPi2Real (k := k) (degPi2TargetReal φ hholds r) ∈ realCorePi2 φ k r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;> simp [degPi2TargetReal, realCorePi2, hyv]
  · cases nd with
    | d =>
      simp only [degPi2TargetReal, realCorePi2, List.append_assoc, List.mem_append, List.mem_cons]
      generalize degPi2SatSlot hholds c = s
      fin_cases s <;> simp
    | b => simp [degPi2TargetReal, realCorePi2]
    | c => simp [degPi2TargetReal, realCorePi2]
    | w j =>
      simp only [degPi2TargetReal, realCorePi2, List.append_assoc, List.mem_append, List.mem_cons]
      generalize hs : degPi2SatSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp

private theorem degPi2Rank_real_core_lt_cln1 {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {r : QRealV φ} {w : DegPi2V φ k} (hw : w ∈ realCorePi2 φ k r) :
    (degPi2Profile φ h4 hk).rank (mkPi2Real r) w <
      (degPi2Profile φ h4 hk).rank (mkPi2Real r) (mkPi2Cln (qRingOfReal φ r) 1) := by
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hw
  rw [degPi2Rank_real_of_core_split h4 hk hl, degPi2Rank_real_cln1 h4 hk r, hl]
  simp only [List.length_append, List.length_cons]
  omega

/-- Stage 4a: from all real vertices single, pair each `r : QRealV φ` with
`degPi2TargetReal φ hholds r`, preserving pads, exact pin assignment `x`, and ready ring cells. -/
private theorem degPi2_stage4_rebuild_reals {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ)
    (hpm : Pi2PinsMatch x μ)
    (hrdy : ∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ j)
    (hsing : ∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real r) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 hk) μ' ∧
      Pi2PadsLocked h4 hk μ' ∧
      Pi2PinsMatch x μ' ∧
      (∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ' j) ∧
      (∀ r : QRealV φ, μ'.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) := by
  classical
  let t := degPi2TargetReal φ hholds
  let singleSet (ν : Matching (DegPi2V φ k)) : Finset (QRealV φ) :=
    Finset.univ.filter fun r => ν.val (mkPi2Real r) = mkPi2Real r
  have haux : ∀ (n : ℕ) (ν : Matching (DegPi2V φ k)),
      (singleSet ν).card ≤ n →
      IsAcceptable (degPi2Graph φ h4 hk) ν →
      Pi2PadsLocked h4 hk ν →
      Pi2PinsMatch x ν →
      (∀ j : Fin (qRingLen φ), Pi2RingReady φ k ν j) →
      (∀ r : QRealV φ, ν.val (mkPi2Real r) = mkPi2Real r ∨ ν.val (mkPi2Real r) = mkPi2Real (t r)) →
      ∃ μ', KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k ν μ' ∧
        IsAcceptable (degPi2Graph φ h4 hk) μ' ∧ Pi2PadsLocked h4 hk μ' ∧
        Pi2PinsMatch x μ' ∧ (∀ j, Pi2RingReady φ k μ' j) ∧
        (∀ r, μ'.val (mkPi2Real r) = mkPi2Real (t r)) := by
    intro n
    induction n with
    | zero =>
      intro ν hcard haccν hplν hpmν hrdyν hinvν
      refine ⟨ν, .refl, haccν, hplν, hpmν, hrdyν, fun r => ?_⟩
      rcases hinvν r with hs | ht
      · exfalso
        have hmem : r ∈ singleSet ν := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hs⟩
        have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
        omega
      · exact ht
    | succ n ih =>
      intro ν hcard haccν hplν hpmν hrdyν hinvν
      by_cases hex : ∃ r : QRealV φ, ν.val (mkPi2Real r) = mkPi2Real r
      · obtain ⟨r, hr_s⟩ := hex
        have htr_s : ν.val (mkPi2Real (t r)) = mkPi2Real (t r) := by
          rcases hinvν (t r) with hs | ht
          · exact hs
          · exfalso
            have := congrArg ν.val ht
            rw [ν.property] at this; dsimp only [t] at this
            rw [degPi2TargetReal_invol φ hholds r, hr_s] at this
            exact degPi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj this)))
        have hmem1 : mkPi2Real (k := k) (t r) ∈ realCorePi2 φ k r :=
          degPi2TargetReal_mem_core φ k hholds r
        have hmem2 : mkPi2Real (k := k) r ∈ realCorePi2 φ k (t r) := by
          have := degPi2TargetReal_mem_core φ k hholds (t r)
          dsimp only [t] at this ⊢; rwa [degPi2TargetReal_invol φ hholds r] at this
        have hadj : (degPi2Graph φ h4 hk).Adj (mkPi2Real r) (mkPi2Real (t r)) := by
          change mkPi2Real (t r) ∈ degPi2Pref φ hk (mkPi2Real r)
          simp [degPi2Pref, hmem1]
        have hbp : IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k ν
            (mkPi2Real r) (mkPi2Real (t r)) := by
          refine ⟨hadj, ?_, ?_, ?_⟩
          · rw [hr_s]; intro h
            exact degPi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h.symm)))
          · rw [hr_s]
            have h1 := degPi2Rank_real_core_lt_cln1 h4 hk hmem1
            have h2 := degPi2Rank_real_cln1 h4 hk r
            have h3 := degPi2Rank_real_self h4 hk r; omega
          · rw [htr_s]
            have h1 := degPi2Rank_real_core_lt_cln1 h4 hk hmem2
            have h2 := degPi2Rank_real_cln1 h4 hk (t r)
            have h3 := degPi2Rank_real_self h4 hk (t r); omega
        set ν₁ := blockingMove ν hbp.1.ne hbp.2.1
        have hst : KBlockingStep (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k ν ν₁ :=
          ⟨haccν, _, _, hbp, rfl⟩
        have hnonreal : ∀ z : DegPi2V φ k, (∀ s : QRealV φ, z ≠ mkPi2Real s) →
            ν₁.val z = ν.val z := fun z hz =>
          blockingMove_apply_other ν hbp.1.ne hbp.2.1 (hz r) (hz (t r))
            (by rw [hr_s]; exact hz r) (by rw [htr_s]; exact hz (t r))
        have hpm₁ : Pi2PinsMatch x ν₁ := fun v => by
          rw [hnonreal _ (fun _ h => by cases h), hpmν v]
        have hrdy₁ : ∀ j : Fin (qRingLen φ), Pi2RingReady φ k ν₁ j := fun j =>
          ⟨by rw [hnonreal _ (fun _ h => by cases h), (hrdyν j).1],
           by rw [hnonreal _ (fun _ h => by cases h), (hrdyν j).2.1],
           by rw [hnonreal _ (fun _ h => by cases h), (hrdyν j).2.2]⟩
        have hinv₁ : ∀ s : QRealV φ,
            ν₁.val (mkPi2Real s) = mkPi2Real s ∨ ν₁.val (mkPi2Real s) = mkPi2Real (t s) := fun s => by
          by_cases h1 : s = r
          · subst h1; right; exact blockingMove_apply_left ν _ _
          · by_cases h2 : s = t r
            · subst h2; right
              rw [blockingMove_apply_right ν _ _]; dsimp only [t]
              rw [degPi2TargetReal_invol φ hholds r]
            · have hsame : ν₁.val (mkPi2Real s) = ν.val (mkPi2Real s) :=
                blockingMove_apply_other ν hbp.1.ne hbp.2.1 (by simp [mkPi2Real, h1])
                  (by simp [mkPi2Real, h2]) (by rw [hr_s]; simp [mkPi2Real, h1])
                  (by rw [htr_s]; simp [mkPi2Real, h2])
              rw [hsame]; exact hinvν s
        have hss : singleSet ν₁ ⊂ singleSet ν := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun s hs => ?_, fun heq => ?_⟩
          · simp only [singleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            by_cases h1 : s = r
            · subst h1; exact hr_s
            · by_cases h2 : s = t r
              · subst h2; exact htr_s
              · have hsame : ν₁.val (mkPi2Real s) = ν.val (mkPi2Real s) :=
                  blockingMove_apply_other ν hbp.1.ne hbp.2.1 (by simp [mkPi2Real, h1])
                    (by simp [mkPi2Real, h2]) (by rw [hr_s]; simp [mkPi2Real, h1])
                    (by rw [htr_s]; simp [mkPi2Real, h2])
                rw [hsame] at hs; exact hs
          · have hin : r ∈ singleSet ν₁ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_s⟩
            have hself := (Finset.mem_filter.mp hin).2
            rw [blockingMove_apply_left ν _ _] at hself
            exact degPi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hself)))
        have hlt := Finset.card_lt_card hss
        obtain ⟨μ', hr', hacc', hpl', hpm', hrdy', ht'⟩ :=
          ih ν₁ (by omega) (blockingMove_isAcceptable haccν hbp.1 hbp.2.1)
            (degPi2_nonpad_step_preserves_padsLocked h4 hk hplν hbp) hpm₁ hrdy₁ hinv₁
        exact ⟨μ', Relation.ReflTransGen.head hst hr', hacc', hpl', hpm', hrdy', ht'⟩
      · push_neg at hex
        have hzero : (singleSet ν).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr; exact hex r (Finset.mem_filter.mp hr).2
        exact ih ν (by omega) haccν hplν hpmν hrdyν hinvν
  exact haux (singleSet μ).card μ le_rfl hacc hpl hpm hrdy (fun r => Or.inl (hsing r))

/-- Stage 4b: from all ring cells in `Pi2RingReady`, close every ring cell by pairing
`(c0(j), c1(j))`, preserving pads, exact pin assignment `x`, and real partners. -/
private theorem degPi2_stage4_close_ring {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 1 ≤ k) {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 hk) μ)
    (hpl : Pi2PadsLocked h4 hk μ)
    (hpm : Pi2PinsMatch x μ)
    (hrdy : ∀ j : Fin (qRingLen φ), Pi2RingReady φ k μ j)
    (ht : ∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ μ' ∧
      IsAcceptable (degPi2Graph φ h4 hk) μ' ∧
      Pi2PadsLocked h4 hk μ' ∧
      Pi2PinsMatch x μ' ∧
      (∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ' j) ∧
      (∀ r : QRealV φ, μ'.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) := by
  classical
  have hbuild : ∀ S : Finset (Fin (qRingLen φ)),
      ∃ ν : Matching (DegPi2V φ k),
        KReachable (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k μ ν ∧
        IsAcceptable (degPi2Graph φ h4 hk) ν ∧
        Pi2PadsLocked h4 hk ν ∧
        Pi2PinsMatch x ν ∧
        (∀ j ∈ S, Pi2RingClosed φ k ν j) ∧
        (∀ j, j ∉ S → Pi2RingReady φ k ν j) ∧
        (∀ r : QRealV φ, ν.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨μ, .refl, hacc, hpl, hpm, fun _ h => absurd h (Finset.notMem_empty _),
        fun j _ => hrdy j, ht⟩
    | @insert j S hj ih =>
      obtain ⟨ν, hrν, haccν, hplν, hpmν, hclν, hrdyν, htν⟩ := ih
      have hjr := hrdyν j hj
      have hadj : (degPi2Graph φ h4 hk).Adj (mkPi2Cln j 0) (mkPi2Cln j 1) := by
        change mkPi2Cln j 1 ∈ degPi2Pref φ hk (mkPi2Cln j 0); simp [degPi2Pref]
      have hbp : IsKBlockingPair (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k ν
          (mkPi2Cln j 0) (mkPi2Cln j 1) := by
        refine ⟨hadj, by rw [hjr.1]; simp [mkPi2Cln], ?_, ?_⟩
        · rw [hjr.1, degPi2Rank_cln0_1 h4 hk j, degPi2Rank_cln0_self h4 hk j]; omega
        · rw [hjr.2.1, degPi2Rank_cln1_0 h4 hk j, degPi2Rank_cln1_self h4 hk j]; omega
      set ν' := blockingMove ν hbp.1.ne hbp.2.1
      have hst : KBlockingStep (degPi2Graph φ h4 hk) (degPi2Profile φ h4 hk).rank k ν ν' :=
        ⟨haccν, _, _, hbp, rfl⟩
      have hother : ∀ z : DegPi2V φ k, z ≠ mkPi2Cln j 0 → z ≠ mkPi2Cln j 1 →
          ν'.val z = ν.val z := fun z h0 h1 =>
        blockingMove_apply_other ν hbp.1.ne hbp.2.1 h0 h1 (by rw [hjr.1]; exact h0)
          (by rw [hjr.2.1]; exact h1)
      refine ⟨ν', hrν.tail hst, blockingMove_isAcceptable haccν hbp.1 hbp.2.1,
        degPi2_nonpad_step_preserves_padsLocked h4 hk hplν hbp,
        fun v => by rw [hother _ (by simp [mkPi2Pin, mkPi2Cln]) (by simp [mkPi2Pin, mkPi2Cln]), hpmν v],
        fun j' hj' => ?_, fun j' hj' => ?_,
        fun r => by rw [hother _ (by simp [mkPi2Real, mkPi2Cln]) (by simp [mkPi2Real, mkPi2Cln]), htν r]⟩
      · rcases Finset.mem_insert.mp hj' with rfl | hj'S
        · exact ⟨blockingMove_apply_left ν _ _,
            by rw [hother _ (by simp [mkPi2Cln]) (by simp [mkPi2Cln]), hjr.2.2]⟩
        · have hne : j' ≠ j := fun h => hj (h ▸ hj'S)
          exact ⟨by rw [hother _ (by simp [mkPi2Cln, hne]) (by simp [mkPi2Cln, hne]), (hclν j' hj'S).1],
            by rw [hother _ (by simp [mkPi2Cln, hne]) (by simp [mkPi2Cln, hne]), (hclν j' hj'S).2]⟩
      · have hne : j' ≠ j := fun h => hj' (Finset.mem_insert.mpr (Or.inl h))
        have hnotS : j' ∉ S := fun h => hj' (Finset.mem_insert.mpr (Or.inr h))
        exact ⟨by rw [hother _ (by simp [mkPi2Cln, hne]) (by simp [mkPi2Cln, hne]), (hrdyν j' hnotS).1],
          by rw [hother _ (by simp [mkPi2Cln, hne]) (by simp [mkPi2Cln, hne]), (hrdyν j' hnotS).2.1],
          by rw [hother _ (by simp [mkPi2Cln, hne]) (by simp [mkPi2Cln, hne]), (hrdyν j' hnotS).2.2]⟩
  obtain ⟨μ', hr', hacc', hpl', hpm', hcl', _, ht'⟩ := hbuild Finset.univ
  exact ⟨μ', hr', hacc', hpl', hpm', fun j => hcl' j (Finset.mem_univ j), ht'⟩

/-- If `yOccOf φ ⟨v, i, pol⟩ = some (c, j)`, then slot `(c, j)` holds existential literal `(v, pol)`. -/
private theorem degPi2_yOccOf_lit (φ : QFormula) {v : Fin φ.numY} {i : Fin (yVarLen φ v)}
    {pol : Bool} {c : Fin φ.clauses.length} {j : Fin 3}
    (h : yOccOf φ ⟨v, i, pol⟩ = some (c, j)) :
    φ.clauses[c] j = (Sum.inr v, pol) := by
  unfold yOccOf at h; dsimp only at h
  exact (mem_qLitOccs φ (Sum.inr v) pol (c, j)).mp (List.mem_of_getElem? h)

/-- Stage 4c (part 1): in the rebuilt target matching with all ring cells closed (`k ≥ 2`), no
`k`-blocking pair involves a pad, a ring vertex, a real vertex matched at rank `≤ k + 2`, or a
pin vertex. -/
private theorem degPi2_target_no_noncore_bp {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (DegPi2V φ k)}
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpm : Pi2PinsMatch x μ)
    (hcl : ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ j)
    (ht : ∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) :
    (∀ u p z, ¬ IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
      (mkPi2Pad u p) z) ∧
    (∀ j i z, ¬ IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
      (mkPi2Cln j i) z) ∧
    (∀ r z, (degPi2Profile φ h4 (k := k) (by omega)).rank (mkPi2Real r)
        (mkPi2Real (degPi2TargetReal φ hholds r)) ≤ k + 2 →
      ¬ IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
        (mkPi2Real r) z) ∧
    (∀ v nd z, ¬ IsKBlockingPair (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ
      (mkPi2Pin v nd) z) := by
  have hk1 : 1 ≤ k := by omega
  let G := degPi2Graph φ h4 hk1
  let rk := (degPi2Profile φ h4 hk1).rank
  let t := degPi2TargetReal φ hholds
  have hsym : ∀ {a b}, IsKBlockingPair G rk k μ a b → IsKBlockingPair G rk k μ b a := fun h =>
    ⟨h.1.symm, fun heq => h.2.1 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm),
     h.2.2.2, h.2.2.1⟩
  have hpos : ∀ {a b}, G.Adj a b → 1 ≤ rk a b := fun ha => by
    dsimp only [rk]; rw [degPi2Rank_of_mem h4 hk1 ha]; omega
  have hno_pad : ∀ u p z, ¬ IsKBlockingPair G rk k μ (mkPi2Pad u p) z :=
    degPi2_no_pad_bp_of_padsLocked h4 hk1 hpl
  have hno_c0 : ∀ j z, ¬ IsKBlockingPair G rk k μ (mkPi2Cln j 0) z := fun j z hbp => by
    have hp := hpos hbp.1; have h := hbp.2.2.1; dsimp only [rk] at h
    rw [(hcl j).1, degPi2Rank_cln0_1 h4 hk1 j] at h; omega
  have hno_c2 : ∀ j z, ¬ IsKBlockingPair G rk k μ (mkPi2Cln j 2) z := fun j z hbp => by
    have hp := hpos hbp.1; have h := hbp.2.2.1; dsimp only [rk] at h
    rw [(hcl j).2, degPi2Rank_cln2_3 h4 hk1 j] at h; omega
  have hno_c3 : ∀ j z, ¬ IsKBlockingPair G rk k μ (mkPi2Cln j 3) z := fun j z hbp => by
    have hm : z ∈ degPi2Pref φ hk1 (mkPi2Cln j 3) := hbp.1
    simp only [degPi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hp0 | rfl | hp2
    · exact hno_c0 j _ (hsym hbp)
    · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · exact hbp.2.1 (by rw [← (hcl j).2, μ.property])
    · rcases mem_privPi2.mp hp2 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
  have hno_c1 : ∀ j z, ¬ IsKBlockingPair G rk k μ (mkPi2Cln j 1) z := fun j z hbp => by
    have hm : z ∈ degPi2Pref φ hk1 (mkPi2Cln j 1) := hbp.1
    simp only [degPi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hp0 | (rfl | rfl) | hp1 | rfl | hp2
    · exact hno_c2 j _ (hsym hbp)
    · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · have hlt := degPi2Rank_real_core_lt_cln1 h4 hk1 (degPi2TargetReal_mem_core φ k hholds (qRealOfRing φ j))
      rw [qRingOfReal_qRealOfRing] at hlt
      have h := hbp.2.2.2; dsimp only [rk] at h; rw [ht (qRealOfRing φ j)] at h; omega
    · exact hno_c0 (qRingPrev φ j) _ (hsym hbp)
    · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · exact hbp.2.1 (by rw [← (hcl j).1, μ.property])
    · rcases mem_privPi2.mp hp2 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
  have hno_cln : ∀ j i z, ¬ IsKBlockingPair G rk k μ (mkPi2Cln j i) z := fun j i => by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> decide) with
      rfl | rfl | rfl | rfl
    · exact hno_c0 j
    · exact hno_c1 j
    · exact hno_c2 j
    · exact hno_c3 j
  have hno_real_le2 : ∀ r z, rk (mkPi2Real r) (mkPi2Real (t r)) ≤ k + 2 →
      ¬ IsKBlockingPair G rk k μ (mkPi2Real r) z := fun r z hle hbp => by
    have hm : z ∈ degPi2Pref φ hk1 (mkPi2Real r) := hbp.1
    have hpref : degPi2Pref φ hk1 (mkPi2Real r) =
        ([mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k)) ++
        (realCorePi2 φ k r ++ [mkPi2Cln (qRingOfReal φ r) 1] ++
          privPi2 (Sum.inr (Sum.inr r)) (p2Idx k)) := by
      simp [degPi2Pref, List.append_assoc]
    rw [hpref, List.mem_append] at hm
    rcases hm with hpre | hrest
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | hpb
      · exact hno_c0 (qRingOfReal φ r) _ (hsym hbp)
      · rcases mem_privPi2.mp hpb with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hrest
      have hsplit : degPi2Pref φ hk1 (mkPi2Real r) =
          (([mkPi2Cln (qRingOfReal φ r) 0] ++ privPi2 (Sum.inr (Sum.inr r)) (pbIdx k)) ++ l₁) ++
          z :: l₂ := by
        rw [hpref, hl]; simp [List.append_assoc]
      have hge : k + 1 ≤ rk (mkPi2Real r) z := by
        dsimp only [rk]; rw [degPi2Rank_of_split h4 hk1 hsplit]
        have hpb := length_pbIdx hk1
        simp only [List.length_append, List.length_cons, List.length_nil, length_privPi2, hpb]; omega
      have h := hbp.2.2.1; dsimp only [t] at hle; rw [ht r] at h; omega
  have hno_pp : ∀ v z, ¬ IsKBlockingPair G rk k μ (mkPi2Pin v .p) z := fun v z hbp => by
    have hp := hpos hbp.1; have h := hbp.2.2.1; dsimp only [rk] at hp h; rw [hpm v] at h
    cases hxv : x v
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_p_f h4 hk1] at h; omega
    · simp only [hxv, ↓reduceIte, degPi2Rank_pin_p_t h4 hk1] at h; omega
  have hno_lit_locked : ∀ v z,
      ¬ IsKBlockingPair G rk k μ (mkPi2Pin v (if x v then .t else .f)) z := fun v z hbp => by
    have hp := hpos hbp.1; have h := hbp.2.2.1; dsimp only [rk] at h
    have hm : μ.val (mkPi2Pin v (if x v then .t else .f)) = mkPi2Pin v .p := by
      rw [← hpm v, μ.property]
    rw [hm] at h
    cases hxv : x v
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte, degPi2Rank_pin_f_p h4 hk1] at h; omega
    · simp only [hxv, ↓reduceIte, degPi2Rank_pin_t_p h4 hk1] at h; omega
  have hno_w_nonsat : ∀ c (j : Fin 3), j ≠ degPi2SatSlot hholds c → ∀ z,
      ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inr (c, .w j))) z := fun c j hne z => by
    apply hno_real_le2 (Sum.inr (c, .w j)) z
    dsimp only [t, degPi2TargetReal, rk]; rw [if_neg hne]
    by_cases h1 : j = degPi2SatSlot hholds c + 1
    · rw [if_pos h1]
      have heq : degPi2SatSlot hholds c + 2 = j + 1 := by
        rw [h1]; generalize degPi2SatSlot hholds c = s; fin_cases s <;> decide
      rw [heq, degPi2Rank_w_w1 h4 hk1]; omega
    · rw [if_neg h1]
      have heq : degPi2SatSlot hholds c + 1 = j + 2 := by
        revert hne h1; generalize degPi2SatSlot hholds c = s; fin_cases j <;> fin_cases s <;> decide
      rw [heq, degPi2Rank_w_w2 h4 hk1]
  have hno_pin : ∀ v nd z, ¬ IsKBlockingPair G rk k μ (mkPi2Pin v nd) z := fun v nd z hbp => by
    have hlit_free : ∀ (pol : Bool), pol ≠ x v →
        ¬ IsKBlockingPair G rk k μ (mkPi2Pin v (if pol then .t else .f)) z := fun pol hne h => by
      have hm : z ∈ degPi2Pref φ hk1 (mkPi2Pin v (if pol then .t else .f)) := h.1
      have hcases : z = mkPi2Pin v .p ∨
          (∃ p, z = mkPi2Pad (Sum.inl (v, if pol then .t else .f)) p) ∨
          z ∈ degPi2XOccW φ k v pol := by
        cases pol <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, degPi2Pref, List.append_assoc, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | hp0 | hx | hp1
          · exact Or.inl rfl
          · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact Or.inr (Or.inl ⟨p, rfl⟩)
          · exact Or.inr (Or.inr hx)
          · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact Or.inr (Or.inl ⟨p, rfl⟩)
      rcases hcases with rfl | ⟨p, rfl⟩ | hx
      · exact hno_pp v _ (hsym h)
      · exact hno_pad _ p _ (hsym h)
      · simp only [degPi2XOccW, List.mem_map] at hx
        obtain ⟨⟨c, j⟩, hmem, rfl⟩ := hx
        have hlit := (mem_qLitOccs φ (Sum.inl v) pol (c, j)).mp hmem
        have hjne : j ≠ degPi2SatSlot hholds c := fun heq => by
          have hspec := degPi2SatSlot_spec hholds c
          rw [← heq, hlit] at hspec; exact hne hspec.symm
        exact hno_w_nonsat c j hjne _ (hsym h)
    cases nd with
    | p => exact hno_pp v z hbp
    | t =>
      cases hxv : x v
      · exact hlit_free true (by simp [hxv]) hbp
      · have h := hno_lit_locked v z; simp [hxv] at h; exact h hbp
    | f =>
      cases hxv : x v
      · have h := hno_lit_locked v z; simp [hxv] at h; exact h hbp
      · exact hlit_free false (by simp [hxv]) hbp
  exact ⟨hno_pad, hno_cln, hno_real_le2, hno_pin⟩

/-- Stage 4c (part 2): the rebuilt target matching with all ring cells closed is `k`-stable
for every `k ≥ 2`. -/
private theorem degPi2_target_isKStable {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (DegPi2V φ k)}
    (hacc : IsAcceptable (degPi2Graph φ h4 (by omega)) μ)
    (hpl : Pi2PadsLocked h4 (by omega) μ)
    (hpm : Pi2PinsMatch x μ)
    (hcl : ∀ j : Fin (qRingLen φ), Pi2RingClosed φ k μ j)
    (ht : ∀ r : QRealV φ, μ.val (mkPi2Real r) = mkPi2Real (degPi2TargetReal φ hholds r)) :
    IsKStable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ := by
  have hk1 : 1 ≤ k := by omega
  let G := degPi2Graph φ h4 hk1
  let rk := (degPi2Profile φ h4 hk1).rank
  obtain ⟨hno_pad, hno_cln, hno_real_le2, hno_pin⟩ :=
    degPi2_target_no_noncore_bp h4 hk hholds hpl hpm hcl ht
  have hsym : ∀ {a b}, IsKBlockingPair G rk k μ a b → IsKBlockingPair G rk k μ b a := fun h =>
    ⟨h.1.symm, fun heq => h.2.1 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm),
     h.2.2.2, h.2.2.1⟩
  have hno_w_nonsat : ∀ c (j : Fin 3), j ≠ degPi2SatSlot hholds c → ∀ z,
      ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inr (c, .w j))) z := fun c j hne z => by
    apply hno_real_le2 (Sum.inr (c, .w j)) z
    dsimp only [degPi2TargetReal]; rw [if_neg hne]
    by_cases h1 : j = degPi2SatSlot hholds c + 1
    · rw [if_pos h1]
      have heq : degPi2SatSlot hholds c + 2 = j + 1 := by
        rw [h1]; generalize degPi2SatSlot hholds c = s; fin_cases s <;> decide
      rw [heq, degPi2Rank_w_w1 h4 hk1]; omega
    · rw [if_neg h1]
      have heq : degPi2SatSlot hholds c + 1 = j + 2 := by
        revert hne h1; generalize degPi2SatSlot hholds c = s; fin_cases j <;> fin_cases s <;> decide
      rw [heq, degPi2Rank_w_w2 h4 hk1]
  have hno_b : ∀ c z, ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inr (c, .b))) z := fun c z =>
    hno_real_le2 (Sum.inr (c, .b)) z (by
      change (degPi2Profile φ h4 hk1).rank (mkPi2Real (Sum.inr (c, .b)))
        (mkPi2Real (Sum.inr (c, .c))) ≤ k + 2
      rw [degPi2Rank_b_c h4 hk1]; omega)
  have hno_yu_true : ∀ (v : Fin φ.numY) (i : Fin (yVarLen φ v)), y v = true →
      ∀ z, ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inl ⟨v, i, true⟩)) z := fun v i hy z =>
    hno_real_le2 (Sum.inl ⟨v, i, true⟩) z (by
      change (degPi2Profile φ h4 hk1).rank (mkPi2Real (Sum.inl ⟨v, i, true⟩))
        (mkPi2Real (if y v then _ else _)) ≤ k + 2
      rw [if_pos hy, degPi2Rank_yU_sameV h4 hk1]; omega)
  have hno_yv_false : ∀ (v : Fin φ.numY) (i : Fin (yVarLen φ v)), y v = false →
      ∀ z, ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inl ⟨v, i, false⟩)) z := fun v i hy z =>
    hno_real_le2 (Sum.inl ⟨v, i, false⟩) z (by
      change (degPi2Profile φ h4 hk1).rank (mkPi2Real (Sum.inl ⟨v, i, false⟩))
        (mkPi2Real (if y v then _ else _)) ≤ k + 2
      rw [if_neg (by simp [hy]), degPi2Rank_yV_nextU h4 hk1]; omega)
  have hreal_mem_core : ∀ (r : QRealV φ) (b : DegPi2V φ k),
      IsKBlockingPair G rk k μ (mkPi2Real r) b → b ∈ realCorePi2 φ k r := fun r b hbp => by
    have hm : b ∈ degPi2Pref φ hk1 (mkPi2Real r) := hbp.1
    simp only [degPi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hpb | hcore | rfl | hp2
    · exact absurd (hsym hbp) (hno_cln _ 0 _)
    · rcases mem_privPi2.mp hpb with ⟨p, _, rfl⟩; exact absurd (hsym hbp) (hno_pad _ p _)
    · exact hcore
    · exact absurd (hsym hbp) (hno_cln _ 1 _)
    · rcases mem_privPi2.mp hp2 with ⟨p, _, rfl⟩; exact absurd (hsym hbp) (hno_pad _ p _)
  have hno_d : ∀ c z, ¬ IsKBlockingPair G rk k μ (mkPi2Real (Sum.inr (c, .d))) z := fun c z hbp => by
    have hc := hreal_mem_core (Sum.inr (c, .d)) z hbp
    simp only [realCorePi2, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | hp0 | rfl | hp1 | rfl
    · by_cases hs : (0 : Fin 3) = degPi2SatSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [degPi2TargetReal, hs])
      · exact hno_w_nonsat c 0 hs _ (hsym hbp)
    · by_cases hs : (1 : Fin 3) = degPi2SatSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [degPi2TargetReal, hs])
      · exact hno_w_nonsat c 1 hs _ (hsym hbp)
    · by_cases hs : (2 : Fin 3) = degPi2SatSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [degPi2TargetReal, hs])
      · exact hno_w_nonsat c 2 hs _ (hsym hbp)
    · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · exact hno_b c _ (hsym hbp)
    · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
    · have h := hbp.2.2.1; dsimp only [rk] at h
      rw [ht (Sum.inr (c, .d)), degPi2Rank_d_c h4 hk1 c] at h
      change 3 * k + 3 + k ≤ (degPi2Profile φ h4 hk1).rank (mkPi2Real (Sum.inr (c, .d)))
        (mkPi2Real (Sum.inr (c, .w (degPi2SatSlot hholds c)))) at h
      rw [degPi2Rank_d_w h4 hk1 c (degPi2SatSlot hholds c)] at h
      have := (degPi2SatSlot hholds c).isLt; omega
  refine ⟨hacc, fun a b hbp => ?_⟩
  rcases a with (⟨v, nd⟩ | ⟨j, i⟩ | r) | ⟨u, p⟩
  · exact hno_pin v nd b hbp
  · exact hno_cln j i b hbp
  · rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · cases pol
      · cases hyv : y v
        · exact hno_yv_false v i hyv b hbp
        · have hc := hreal_mem_core (Sum.inl ⟨v, i, false⟩) b hbp
          simp only [realCorePi2, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl | hp0 | hocc | hp1 | rfl
          · exact hno_yu_true v _ hyv _ (hsym hbp)
          · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · unfold degPi2YOccW at hocc
            cases hyo : yOccOf φ ⟨v, i, false⟩ with
            | none => simp [hyo] at hocc
            | some cj =>
              rcases cj with ⟨c, j⟩; simp only [hyo, List.mem_cons, List.not_mem_nil, or_false] at hocc
              subst hocc
              have hlit := degPi2_yOccOf_lit φ hyo
              have hne : j ≠ degPi2SatSlot hholds c := fun heq => by
                have hspec := degPi2SatSlot_spec hholds c
                rw [← heq, hlit] at hspec; simp [hyv] at hspec
              exact hno_w_nonsat c j hne _ (hsym hbp)
          · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · exact hno_yu_true v i hyv _ (hsym hbp)
      · cases hyv : y v
        · have hc := hreal_mem_core (Sum.inl ⟨v, i, true⟩) b hbp
          simp only [realCorePi2, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl | hp0 | hocc | hp1 | rfl
          · exact hno_yv_false v i hyv _ (hsym hbp)
          · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · unfold degPi2YOccW at hocc
            cases hyo : yOccOf φ ⟨v, i, true⟩ with
            | none => simp [hyo] at hocc
            | some cj =>
              rcases cj with ⟨c, j⟩; simp only [hyo, List.mem_cons, List.not_mem_nil, or_false] at hocc
              subst hocc
              have hlit := degPi2_yOccOf_lit φ hyo
              have hne : j ≠ degPi2SatSlot hholds c := fun heq => by
                have hspec := degPi2SatSlot_spec hholds c
                rw [← heq, hlit] at hspec; simp [hyv] at hspec
              exact hno_w_nonsat c j hne _ (hsym hbp)
          · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · exact hno_yv_false v _ hyv _ (hsym hbp)
        · exact hno_yu_true v i hyv b hbp
    · cases nd with
      | d => exact hno_d c b hbp
      | b => exact hno_b c b hbp
      | c =>
        have hc := hreal_mem_core (Sum.inr (c, .c)) b hbp
        simp only [realCorePi2, List.append_assoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | hp0 | rfl | hp1
        · exact hno_d c _ (hsym hbp)
        · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
        · exact hno_b c _ (hsym hbp)
        · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
      | w j =>
        by_cases hjs : j = degPi2SatSlot hholds c
        · subst hjs
          have hc := hreal_mem_core (Sum.inr (c, .w (degPi2SatSlot hholds c))) b hbp
          simp only [realCorePi2, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | hp0 | rfl | hp1 | rfl
          · exact hno_w_nonsat c (degPi2SatSlot hholds c + 1)
              (by generalize degPi2SatSlot hholds c = s; fin_cases s <;> decide) _ (hsym hbp)
          · exact hno_w_nonsat c (degPi2SatSlot hholds c + 2)
              (by generalize degPi2SatSlot hholds c = s; fin_cases s <;> decide) _ (hsym hbp)
          · rcases mem_privPi2.mp hp0 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · unfold degPi2Port at hbp
            split at hbp
            · rename_i vx hlit; exact hno_pin vx .t _ (hsym hbp)
            · rename_i vx hlit; exact hno_pin vx .f _ (hsym hbp)
            · rename_i vy pol hlit
              have hspec := degPi2SatSlot_spec hholds c
              rw [hlit] at hspec; dsimp only [Sum.elim_inr] at hspec
              cases pol
              · exact hno_yv_false vy _ hspec _ (hsym hbp)
              · exact hno_yu_true vy _ hspec _ (hsym hbp)
          · rcases mem_privPi2.mp hp1 with ⟨p, _, rfl⟩; exact hno_pad _ p _ (hsym hbp)
          · exact hno_d c _ (hsym hbp)
        · exact hno_w_nonsat c j hjs b hbp
  · exact hno_pad u p b hbp

/-- Positive direction (`k ≥ 2`): if `φ.ForallExists`, then `(degPi2Graph φ _, degPi2Profile φ _)`
weakly `k`-converges from every acceptable matching. -/
theorem weakConverges_degPi2_of_forallExists {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) (hfe : φ.ForallExists) :
    WeakConverges (degPi2Graph φ h4 (k := k) (by omega))
      (degPi2Profile φ h4 (k := k) (by omega)).rank k := by
  have hk1 : 1 ≤ k := by omega
  intro μ₀ hacc₀
  obtain ⟨μ₁, hr₁, hacc₁, hpl₁, _⟩ := degPi2_stage1_pads h4 hk1 hacc₀
  obtain ⟨μ₂, hr₂, hacc₂, hpl₂, hpins₂, _⟩ := degPi2_stage1b_pins h4 hk (fun _ => true) hacc₁ hpl₁
  rcases degPi2_stage2_all_ready_or_stable h4 hk hacc₂ hpl₂ hpins₂ with
    ⟨μs, hrs, hst⟩ | ⟨μ₃, hr₃, hacc₃, hpl₃, hpins₃, hrdy₃⟩
  · exact ⟨μs, (hr₁.trans hr₂).trans hrs, hst⟩
  · obtain ⟨μ₄, hr₄, hacc₄, hpl₄, hpins₄, hrdy₄, hsing₄⟩ :=
      degPi2_stage3_clear_all_reals h4 hk hacc₃ hpl₃ hpins₃ hrdy₃
    let x : Fin φ.numX → Bool := fun v => decide (μ₄.val (mkPi2Pin v .p) = mkPi2Pin v .t)
    have hpm₄ : Pi2PinsMatch x μ₄ := fun v => by
      rcases hpins₄ v with ht | hf
      · simp [x, ht]
      · simp [x, hf, mkPi2Pin]
    obtain ⟨y, hholds⟩ := hfe x
    obtain ⟨μ₅, hr₅, hacc₅, hpl₅, hpm₅, hrdy₅, ht₅⟩ :=
      degPi2_stage4_rebuild_reals h4 hk1 hholds hacc₄ hpl₄ hpm₄ hrdy₄ hsing₄
    obtain ⟨μ₆, hr₆, hacc₆, hpl₆, hpm₆, hcl₆, ht₆⟩ :=
      degPi2_stage4_close_ring h4 hk1 hholds hacc₅ hpl₅ hpm₅ hrdy₅ ht₅
    exact ⟨μ₆, ((((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅).trans hr₆,
      degPi2_target_isKStable h4 hk hholds hacc₆ hpl₆ hpm₆ hcl₆ ht₆⟩

/-- Empty-start convergence (`k ≥ 2`): if `φ.Satisfiable`, then a `k`-stable matching is
reachable from `emptyMatching (DegPi2V φ k)`. -/
theorem weakConvergesFromEmpty_degPi2_of_sat {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ}
    (hk : 2 ≤ k) (hsat : φ.Satisfiable) :
    ∃ μ' : Matching (DegPi2V φ k),
      KReachable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k
        (emptyMatching (DegPi2V φ k)) μ' ∧
      IsKStable (degPi2Graph φ h4 (by omega)) (degPi2Profile φ h4 (by omega)).rank k μ' := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨x, y, hholds⟩ := hsat
  have hacc₀ : IsAcceptable (degPi2Graph φ h4 hk1) (emptyMatching (DegPi2V φ k)) :=
    fun _ => Or.inl rfl
  obtain ⟨μ₁, hr₁, hacc₁, hpl₁, hsing₁⟩ := degPi2_stage1_pads h4 hk1 hacc₀
  obtain ⟨μ₂, hr₂, hacc₂, hpl₂, hpins₂, hmatch₂⟩ := degPi2_stage1b_pins h4 hk x hacc₁ hpl₁
  have hpm₂ : Pi2PinsMatch x μ₂ := fun v => hmatch₂ v (hsing₁ (Sum.inl (v, .p)) rfl)
  rcases degPi2_stage2_all_ready_or_stable h4 hk hacc₂ hpl₂ hpins₂ with
    ⟨μs, hrs, hst⟩ | ⟨μ₃, hr₃, hacc₃, hpl₃, hpins₃, hrdy₃⟩
  · exact ⟨μs, (hr₁.trans hr₂).trans hrs, hst⟩
  · obtain ⟨μ₄, hr₄, hacc₄, hpl₄, hpins₄, hrdy₄, hsing₄⟩ :=
      degPi2_stage3_clear_all_reals h4 hk hacc₃ hpl₃ hpins₃ hrdy₃
    have hpm₄ : Pi2PinsMatch x μ₄ := fun v =>
      degPi2_reach_preserves_pin h4 hk (hr₃.trans hr₄) v (x v) (hpm₂ v)
    obtain ⟨μ₅, hr₅, hacc₅, hpl₅, hpm₅, hrdy₅, ht₅⟩ :=
      degPi2_stage4_rebuild_reals h4 hk1 hholds hacc₄ hpl₄ hpm₄ hrdy₄ hsing₄
    obtain ⟨μ₆, hr₆, hacc₆, hpl₆, hpm₆, hcl₆, ht₆⟩ :=
      degPi2_stage4_close_ring h4 hk1 hholds hacc₅ hpl₅ hpm₅ hrdy₅ ht₅
    exact ⟨μ₆, ((((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr₅).trans hr₆,
      degPi2_target_isKStable h4 hk hholds hacc₆ hpl₆ hpm₆ hcl₆ ht₆⟩

/-! ## Section 5: Normalized Bounded-Degree Reduction and Final Equivalences -/

/-- The normalized formula `normBddX φ` always has real-core ring length at least `4`,
because `(normBddX φ).numY = φ.numY + φ.numX + 1 ≥ 1`. -/
theorem four_le_qRingLen_normBddX (φ : QFormula) : 4 ≤ qRingLen (normBddX φ) := by
  rw [qRingLen_eq_card]
  have hvar : Fintype.card (YVarV (normBddX φ)) =
      4 * (normBddX φ).numY + 2 * occY (normBddX φ) := by
    simp only [YVarV, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hmul : ∑ v : Fin (normBddX φ).numY, yVarLen (normBddX φ) v * 2 =
        (∑ v : Fin (normBddX φ).numY, yVarLen (normBddX φ) v) * 2 := by
      rw [Finset.sum_mul]
    rw [hmul, sum_yVarLen]; omega
  have hny : 1 ≤ (normBddX φ).numY := by show 1 ≤ φ.numY + φ.numX + 1; omega
  simp only [QRealV, Fintype.card_sum]; omega

/-- Vertex set of the bounded-degree reduction applied to `normBddX φ`. -/
abbrev DegPi2NormV (φ : QFormula) (k : ℕ) : Type := DegPi2V (normBddX φ) k

/-- Underlying simple graph of the bounded-degree reduction applied to `normBddX φ`. -/
abbrev degPi2NormGraph (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (DegPi2NormV φ k) :=
  degPi2Graph (normBddX φ) (four_le_qRingLen_normBddX φ) hk

/-- Strict incomplete-list preference profile of the bounded-degree reduction applied to `normBddX φ`. -/
def degPi2NormProfile (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (degPi2NormGraph φ hk) :=
  degPi2Profile (normBddX φ) (four_le_qRingLen_normBddX φ) hk

/-- Every vertex of `degPi2NormGraph φ hk` has degree at most `4 * k + 3`. -/
theorem degPi2NormGraph_degree_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : DegPi2NormV φ k) :
    ((degPi2NormGraph φ hk).neighborFinset x).card ≤ 4 * k + 3 :=
  degPi2Graph_degree_le (normBddX φ) (four_le_qRingLen_normBddX φ) hk
    (normBddX_xOccs_length_le_one φ) x

/-- At `k = 2`, every vertex of `degPi2NormGraph φ _` has degree at most `11`. -/
theorem degPi2NormGraph_k2_degree_le (φ : QFormula) (x : DegPi2NormV φ 2) :
    ((degPi2NormGraph φ (k := 2) (by decide)).neighborFinset x).card ≤ 11 :=
  degPi2NormGraph_degree_le φ (k := 2) (by decide) x

/-- Linear vertex-count upper bound for `DegPi2V φ k` (for fixed `k`). -/
theorem card_DegPi2V_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegPi2V φ k) ≤
      (4 * k - 1) * (3 * φ.numX + 20 * φ.numY + 60 * φ.clauses.length) := by
  rw [card_DegPi2V_eq φ hk]
  have hvar : Fintype.card (YVarV φ) = 4 * φ.numY + 2 * occY φ := by
    simp only [YVarV, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hmul : ∑ v : Fin φ.numY, yVarLen φ v * 2 = (∑ v : Fin φ.numY, yVarLen φ v) * 2 := by
      rw [Finset.sum_mul]
    rw [hmul, sum_yVarLen]; omega
  have hcl : Fintype.card (QClauseV φ) = 6 * φ.clauses.length := by
    simp [QClauseV, Fintype.card_prod, Fintype.card_fin, card_ClauseNode]; omega
  have hocc := occY_le φ
  exact Nat.mul_le_mul_left (4 * k - 1) (by omega)

/-- Linear vertex-count upper bound for `DegPi2NormV φ k` (for fixed `k`). -/
theorem card_DegPi2NormV_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegPi2NormV φ k) ≤
      (4 * k - 1) * (143 * φ.numX + 20 * φ.numY + 60 * φ.clauses.length + 20) := by
  calc Fintype.card (DegPi2NormV φ k)
      ≤ (4 * k - 1) * (3 * (normBddX φ).numX + 20 * (normBddX φ).numY +
          60 * (normBddX φ).clauses.length) := card_DegPi2V_le (normBddX φ) hk
    _ = (4 * k - 1) * (143 * φ.numX + 20 * φ.numY + 60 * φ.clauses.length + 20) := by
        have hlen := normBddX_clauses_length φ
        have hnx : (normBddX φ).numX = φ.numX := rfl
        have hny : (normBddX φ).numY = φ.numY + φ.numX + 1 := rfl
        congr 1; omega

/-- Equivalence between weak `k`-convergence from every acceptable start and `φ.ForallExists`
on `(degPi2Graph φ h4 _, degPi2Profile φ h4 _)` for every `k ≥ 2`. -/
theorem weakConverges_degPi2_iff {φ : QFormula} (h4 : 4 ≤ qRingLen φ) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degPi2Graph φ h4 (k := k) (by omega))
      (degPi2Profile φ h4 (k := k) (by omega)).rank k ↔ φ.ForallExists := by
  constructor
  · intro hwc
    by_contra hnot
    exact not_weakConverges_degPi2_of_not_forallExists h4 hk hnot hwc
  · exact weakConverges_degPi2_of_forallExists h4 hk

/-- Equivalence between weak `k`-convergence from every acceptable start and `φ.ForallExists`
on the bounded-degree normalized instance for every `k ≥ 2`. -/
theorem weakConverges_degPi2Norm_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degPi2NormGraph φ (k := k) (by omega))
      (degPi2NormProfile φ (k := k) (by omega)).rank k ↔ φ.ForallExists :=
  (weakConverges_degPi2_iff (four_le_qRingLen_normBddX φ) hk).trans (normBddX_forallExists φ)

/-- Specialization of `weakConverges_degPi2Norm_iff` to `k = 2` (maximum degree at most `11`). -/
theorem weakConverges_degPi2Norm_k2_iff (φ : QFormula) :
    WeakConverges (degPi2NormGraph φ (k := 2) (by decide))
      (degPi2NormProfile φ (k := 2) (by decide)).rank 2 ↔ φ.ForallExists :=
  weakConverges_degPi2Norm_iff φ (le_refl 2)

/-- Weak `k`-convergence from the empty matching on the bounded-degree normalized instance is
equivalent to plain satisfiability `φ.Satisfiable` (`k ≥ 2`). -/
theorem weakConvergesFromEmpty_degPi2Norm_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ' : Matching (DegPi2NormV φ k),
      KReachable (degPi2NormGraph φ (k := k) (by omega))
        (degPi2NormProfile φ (k := k) (by omega)).rank k
        (emptyMatching (DegPi2NormV φ k)) μ' ∧
      IsKStable (degPi2NormGraph φ (k := k) (by omega))
        (degPi2NormProfile φ (k := k) (by omega)).rank k μ') ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨μ', _, hst⟩
    obtain ⟨_, y, hholds⟩ :=
      degPi2_isKStable_sound (four_le_qRingLen_normBddX φ) (k := k) (by omega) hst
    exact (normBddX_satisfiable φ).mp
      ⟨fun v => decide (μ'.val (mkPi2Pin v .p) = mkPi2Pin v .t), y, hholds⟩
  · intro hsat
    exact weakConvergesFromEmpty_degPi2_of_sat (four_le_qRingLen_normBddX φ) hk
      ((normBddX_satisfiable φ).mpr hsat)

/-- Existence of a `k`-stable matching on the bounded-degree normalized instance is equivalent
to plain satisfiability `φ.Satisfiable` (`k ≥ 2`). -/
theorem exists_isKStable_degPi2Norm_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (DegPi2NormV φ k),
      IsKStable (degPi2NormGraph φ (k := k) (by omega))
        (degPi2NormProfile φ (k := k) (by omega)).rank k μ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨μ, hst⟩
    obtain ⟨_, y, hholds⟩ :=
      degPi2_isKStable_sound (four_le_qRingLen_normBddX φ) (k := k) (by omega) hst
    exact (normBddX_satisfiable φ).mp
      ⟨fun v => decide (μ.val (mkPi2Pin v .p) = mkPi2Pin v .t), y, hholds⟩
  · intro hsat
    obtain ⟨μ', _, hst⟩ := (weakConvergesFromEmpty_degPi2Norm_iff φ hk).mpr hsat
    exact ⟨μ', hst⟩

/-- Existential summary for every `k ≥ 2`: every `QFormula` reduces to an incomplete-list
preference profile of maximum degree at most `4 * k + 3` and vertex count linear in the formula
size (for fixed `k`) whose weak `k`-convergence from every acceptable start is equivalent to
`φ.ForallExists`. -/
theorem exists_bounded_degree_profile_weakConverges_iff_forallExists (φ : QFormula) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ (4 * k - 1) * (143 * φ.numX + 20 * φ.numY + 60 * φ.clauses.length + 20) ∧
      (∀ x : V, (G.neighborFinset x).card ≤ 4 * k + 3) ∧
      (WeakConverges G p.rank k ↔ φ.ForallExists) := by
  have hk1 : 1 ≤ k := by omega
  exact ⟨DegPi2NormV φ k, inferInstance, inferInstance,
    degPi2NormGraph φ hk1, inferInstance, degPi2NormProfile φ hk1,
    card_DegPi2NormV_le φ hk1, degPi2NormGraph_degree_le φ hk1,
    weakConverges_degPi2Norm_iff φ hk⟩

/-- Specialization of `exists_bounded_degree_profile_weakConverges_iff_forallExists` to `k = 2`
(maximum degree at most `11`). -/
theorem exists_bounded_degree_k2_profile_weakConverges_iff_forallExists (φ : QFormula) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ 7 * (143 * φ.numX + 20 * φ.numY + 60 * φ.clauses.length + 20) ∧
      (∀ x : V, (G.neighborFinset x).card ≤ 11) ∧
      (WeakConverges G p.rank 2 ↔ φ.ForallExists) :=
  exists_bounded_degree_profile_weakConverges_iff_forallExists φ (le_refl 2)

end Roommates.Convergence.WeakProfileDegPi2
