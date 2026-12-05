import Convergence.WeakProfileEachStart

/-
Single-Instance Weak `k`-Convergence from Every Acceptable Start (`Π₂ᵖ`-Hardness)

For every `k ≥ 2` and every quantified 3-CNF formula `φ` over universal variables `x`
(`Fin φ.numX`) and existential variables `y` (`Fin φ.numY`), this module builds an
incomplete-list graph `pi2Graph φ _` and strict preference profile `pi2Profile φ _` on
`3 * φ.numX + 4 * φ.numY + 6 * φ.clauses.length + 2 * occY φ + 4 * k + 2` vertices
(at most `3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2`, `card_Pi2V_le`)
such that:

  `WeakConverges (pi2Graph φ _) (pi2Profile φ _).rank k ↔ φ.ForallExists`

(`weakConverges_pi2_iff`, specialized to `k = 2` in `weakConverges_pi2_2_iff`, and summarized
existentially in `exists_profile_weakConverges_iff_forallExists`).

Facts not formalized in Lean:
1. Deciding `∀ x, ∃ y, φ(x, y)` for 3-CNF formulas is complete for `Π₂ᵖ`
   (Stockmeyer 1976; Wrathall 1976).
2. For each fixed (or unary) `k ≥ 2`, the instance `(pi2Graph φ _, pi2Profile φ _)` is
   computed in polynomial time in the size of `φ`.

Limits and related work:
- Incomplete lists (`pi2Graph φ _` is not `⊤`); there is no degree bound.
- No complexity upper bound is proved, so this establishes `Π₂ᵖ`-hardness rather than
  `Π₂ᵖ`-completeness.
- A `k`-stable matching exists on this instance exactly when `φ` is satisfiable
  (`exists_isKStable_pi2_iff`).
- Related work in another model: Mirrokni and Skopalik (2009) prove PSPACE-completeness of
  weak acyclicity (absence of non-singleton sink equilibria) for classes of succinctly
  represented games (weighted/player-specific congestion, anonymous, and many-to-one
  cardinal-utility two-sided market games under unilateral Nash dynamics).
-/

namespace Roommates.Convergence.WeakProfilePi2

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfileEachStart

-- Section 1: Quantified 3-CNF (`QFormula`) and sanity theorems

/-- A 3-CNF formula with `numX` universal variables (`Sum.inl`) and `numY` existential
variables (`Sum.inr`). Each literal `(u, pol)` is positive when `pol = true` and negated
when `pol = false`. -/
structure QFormula where
  numX : ℕ
  numY : ℕ
  clauses : List (Fin 3 → (Fin numX ⊕ Fin numY) × Bool)

/-- Assignments `(x, y)` satisfy `φ` when every clause contains a true literal. -/
def QFormula.Holds (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool) : Prop :=
  ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, Sum.elim x y (φ.clauses[c] j).1 = (φ.clauses[c] j).2

/-- The `∀ x ∃ y` condition on `φ`. -/
def QFormula.ForallExists (φ : QFormula) : Prop :=
  ∀ x : Fin φ.numX → Bool, ∃ y : Fin φ.numY → Bool, φ.Holds x y

/-- Plain satisfiability of `φ` (some `x` and `y` satisfy every clause). -/
def QFormula.Satisfiable (φ : QFormula) : Prop :=
  ∃ (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool), φ.Holds x y

/-- Convert a `QFormula` with `numX = 0` to `Complexity.Formula` with the same clauses. -/
def QFormula.toFormula (φ : QFormula) (hx : φ.numX = 0) : Formula where
  numVars := φ.numY
  clauses := φ.clauses.map fun cl j =>
    ((cl j).1.elim (fun v => Fin.elim0 (hx ▸ v)) id, (cl j).2)

/-- Sanity 1: when `numX = 0`, `φ.ForallExists` agrees with `Formula.Satisfiable`. -/
theorem qFormula_forallExists_numX_zero (φ : QFormula) (hx : φ.numX = 0) :
    φ.ForallExists ↔ (φ.toFormula hx).Satisfiable := by
  have hget : ∀ (n : ℕ) (hn : n < φ.clauses.length) (j : Fin 3),
      ((φ.toFormula hx).clauses[n]'(by simpa [QFormula.toFormula] using hn)) j =
        (((φ.clauses[n]'hn) j).1.elim (fun v => Fin.elim0 (hx ▸ v)) id,
         ((φ.clauses[n]'hn) j).2) := fun n hn j => by
    simp [QFormula.toFormula]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h (fun v => Fin.elim0 (hx ▸ v))
    refine ⟨y, fun c => ?_⟩
    have hc : c.val < φ.clauses.length := by simpa [QFormula.toFormula] using c.isLt
    obtain ⟨j, hj⟩ := hy ⟨c.val, hc⟩
    refine ⟨j, ?_⟩
    change y (((φ.toFormula hx).clauses[c.val]'(c.isLt)) j).1 =
      (((φ.toFormula hx).clauses[c.val]'(c.isLt)) j).2
    rw [hget c.val hc j]
    rcases hlit : (φ.clauses[c.val] j).1 with vx | vy
    · exact Fin.elim0 (hx ▸ vx)
    · simpa [hlit] using hj
  · rintro ⟨y, hy⟩ x
    refine ⟨y, fun c => ?_⟩
    obtain ⟨j, hj⟩ := hy ⟨c.val, by simp [QFormula.toFormula]⟩
    refine ⟨j, ?_⟩
    change y (((φ.toFormula hx).clauses[c.val]'(by simp [QFormula.toFormula])) j).1 =
      (((φ.toFormula hx).clauses[c.val]'(by simp [QFormula.toFormula])) j).2 at hj
    rw [hget c.val c.isLt j] at hj
    rcases hlit : (φ.clauses[c.val] j).1 with vx | vy
    · exact Fin.elim0 (hx ▸ vx)
    · simpa [hlit] using hj

/-- Sanity 2: when `numY = 0`, `φ.ForallExists` says every `x`-assignment satisfies every clause. -/
theorem qFormula_forallExists_numY_zero (φ : QFormula) (hy : φ.numY = 0) :
    φ.ForallExists ↔
      ∀ x : Fin φ.numX → Bool, ∀ c : Fin φ.clauses.length,
        ∃ j : Fin 3, x ((φ.clauses[c] j).1.elim id (fun v => Fin.elim0 (hy ▸ v))) = (φ.clauses[c] j).2 := by
  constructor
  · intro h x c
    obtain ⟨y, hyh⟩ := h x
    obtain ⟨j, hj⟩ := hyh c
    refine ⟨j, ?_⟩
    rcases hlit : (φ.clauses[c] j).1 with vx | vy
    · rw [hlit] at hj; simpa using hj
    · exact Fin.elim0 (hy ▸ vy)
  · intro h x
    refine ⟨fun v => Fin.elim0 (hy ▸ v), fun c => ?_⟩
    obtain ⟨j, hj⟩ := h x c
    refine ⟨j, ?_⟩
    rcases hlit : (φ.clauses[c] j).1 with vx | vy
    · rw [hlit] at hj; simpa using hj
    · exact Fin.elim0 (hy ▸ vy)

/-- Concrete formula with `ForallExists` true: `(x₀ ∨ y₀ ∨ y₀) ∧ (¬x₀ ∨ ¬y₀ ∨ ¬y₀)`. -/
def qFormulaTrueEx : QFormula where
  numX := 1
  numY := 1
  clauses := [
    fun j => match j with
      | ⟨0, _⟩ => (Sum.inl 0, true)
      | ⟨1, _⟩ => (Sum.inr 0, true)
      | ⟨2, _⟩ => (Sum.inr 0, true),
    fun j => match j with
      | ⟨0, _⟩ => (Sum.inl 0, false)
      | ⟨1, _⟩ => (Sum.inr 0, false)
      | ⟨2, _⟩ => (Sum.inr 0, false)
  ]

/-- Sanity 3a: `qFormulaTrueEx.ForallExists` holds. -/
theorem qFormula_true_example : qFormulaTrueEx.ForallExists := by
  intro x
  refine ⟨fun _ => !(x ⟨0, by decide⟩), fun c => ?_⟩
  fin_cases c
  · cases hx : x ⟨0, by decide⟩
    · exact ⟨1, by simp [qFormulaTrueEx]⟩
    · exact ⟨0, by simp [qFormulaTrueEx]; exact hx⟩
  · cases hx : x ⟨0, by decide⟩
    · exact ⟨0, by simp [qFormulaTrueEx]; exact hx⟩
    · exact ⟨1, by simp [qFormulaTrueEx]⟩

/-- Concrete formula with `ForallExists` false (yet satisfiable):
`(x₀ ∨ y₀ ∨ y₀) ∧ (x₀ ∨ ¬y₀ ∨ ¬y₀)`. -/
def qFormulaFalseEx : QFormula where
  numX := 1
  numY := 1
  clauses := [
    fun j => match j with
      | ⟨0, _⟩ => (Sum.inl 0, true)
      | ⟨1, _⟩ => (Sum.inr 0, true)
      | ⟨2, _⟩ => (Sum.inr 0, true),
    fun j => match j with
      | ⟨0, _⟩ => (Sum.inl 0, true)
      | ⟨1, _⟩ => (Sum.inr 0, false)
      | ⟨2, _⟩ => (Sum.inr 0, false)
  ]

/-- Sanity 3b: `qFormulaFalseEx.ForallExists` is false. -/
theorem qFormula_false_example : ¬ qFormulaFalseEx.ForallExists := by
  intro h
  obtain ⟨y, hy⟩ := h (fun _ => false)
  obtain ⟨j₀, hj₀⟩ := hy ⟨0, by decide⟩
  obtain ⟨j₁, hj₁⟩ := hy ⟨1, by decide⟩
  cases hy0 : y ⟨0, by decide⟩
  · fin_cases j₀
    · simp [qFormulaFalseEx] at hj₀
    · simp [qFormulaFalseEx] at hj₀; exact Bool.false_ne_true (hy0 ▸ hj₀)
    · simp [qFormulaFalseEx] at hj₀; exact Bool.false_ne_true (hy0 ▸ hj₀)
  · fin_cases j₁
    · simp [qFormulaFalseEx] at hj₁
    · simp [qFormulaFalseEx] at hj₁; cases (hy0 ▸ hj₁)
    · simp [qFormulaFalseEx] at hj₁; cases (hy0 ▸ hj₁)

/-- Sanity 3c: `qFormulaFalseEx` is satisfiable (separating `Satisfiable` from `ForallExists`). -/
theorem qFormula_false_example_satisfiable : qFormulaFalseEx.Satisfiable := by
  refine ⟨fun _ => true, fun _ => true, fun c => ?_⟩
  fin_cases c <;> exact ⟨0, by simp [qFormulaFalseEx]⟩

/-- Sanity 4: any formula with `clauses = []` satisfies `ForallExists`. -/
theorem qFormula_forallExists_empty_clauses (φ : QFormula) (hc : φ.clauses = []) :
    φ.ForallExists := fun _ => ⟨fun _ => false, fun c => by exfalso; rw [hc] at c; exact Fin.elim0 c⟩
-- Section 2: Occurrences, vertex type `Pi2V`, and cardinality

/-- All `(clause, slot)` occurrences in `φ`, in deterministic duplicate-free order. -/
def qAllOccs (φ : QFormula) : List (Fin φ.clauses.length × Fin 3) :=
  (List.finRange φ.clauses.length).flatMap fun c => (List.finRange 3).map (c, ·)

theorem mem_qAllOccs (φ : QFormula) (p : Fin φ.clauses.length × Fin 3) :
    p ∈ qAllOccs φ := by
  unfold qAllOccs; rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange p.1, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

theorem nodup_qAllOccs (φ : QFormula) : (qAllOccs φ).Nodup := by
  unfold qAllOccs; rw [List.nodup_flatMap]
  refine ⟨fun _ _ => (List.nodup_finRange 3).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange φ.clauses.length).pairwise_of_forall_ne fun c₁ _ c₂ _ hne x hx₁ hx₂ => ?_
  rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hx₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

theorem length_qAllOccs (φ : QFormula) : (qAllOccs φ).length = 3 * φ.clauses.length := by
  unfold qAllOccs; rw [List.length_flatMap]; simp [List.length_map, List.length_finRange, Nat.mul_comm]

/-- All occurrences of literal `(u, pol)` in `φ`. -/
def qLitOccs (φ : QFormula) (u : Fin φ.numX ⊕ Fin φ.numY) (pol : Bool) :
    List (Fin φ.clauses.length × Fin 3) :=
  (qAllOccs φ).filter fun p => decide (φ.clauses[p.1] p.2 = (u, pol))

theorem mem_qLitOccs (φ : QFormula) (u : Fin φ.numX ⊕ Fin φ.numY) (pol : Bool)
    (p : Fin φ.clauses.length × Fin 3) :
    p ∈ qLitOccs φ u pol ↔ φ.clauses[p.1] p.2 = (u, pol) := by
  simp [qLitOccs, mem_qAllOccs]

theorem nodup_qLitOccs (φ : QFormula) (u : Fin φ.numX ⊕ Fin φ.numY) (pol : Bool) :
    (qLitOccs φ u pol).Nodup := (nodup_qAllOccs φ).filter _

/-- Cycle half-length for existential variable `v`: at least `2` and strictly larger than
both occurrence counts. -/
def yVarLen (φ : QFormula) (v : Fin φ.numY) : ℕ :=
  (qLitOccs φ (Sum.inr v) true).length + (qLitOccs φ (Sum.inr v) false).length + 2

theorem two_le_yVarLen (φ : QFormula) (v : Fin φ.numY) : 2 ≤ yVarLen φ v := by
  unfold yVarLen; omega

/-- Total number of existential literal occurrences in `φ`. -/
def occY (φ : QFormula) : ℕ :=
  ∑ v : Fin φ.numY, ((qLitOccs φ (Sum.inr v) true).length + (qLitOccs φ (Sum.inr v) false).length)

theorem sum_yVarLen (φ : QFormula) :
    ∑ v : Fin φ.numY, yVarLen φ v = occY φ + 2 * φ.numY := by
  simp only [yVarLen, occY, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]; omega

theorem occY_le (φ : QFormula) : occY φ ≤ 3 * φ.clauses.length := by
  have h1 : occY φ =
      ∑ x : Fin φ.numY × Bool, (qLitOccs φ (Sum.inr x.1) x.2).length := by
    unfold occY
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun v _ => by simp
  rw [h1]
  have hcard : ∀ x : Fin φ.numY × Bool,
      (qLitOccs φ (Sum.inr x.1) x.2).length =
        ((Finset.univ : Finset (Fin φ.clauses.length × Fin 3)).filter
          (fun p => φ.clauses[p.1] p.2 = (Sum.inr x.1, x.2))).card := by
    intro x
    rw [← List.toFinset_card_of_nodup (nodup_qLitOccs φ (Sum.inr x.1) x.2)]
    congr 1; ext p; simp [mem_qLitOccs]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · calc _ ≤ (Finset.univ : Finset (Fin φ.clauses.length × Fin 3)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = 3 * φ.clauses.length := by simp [Nat.mul_comm]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    have heq := hp1.symm.trans hp2
    exact hxy (Prod.ext (Sum.inr.inj (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)

/-- The three vertices `(p_v, t_v, f_v)` of a universal-variable pin gadget. -/
inductive PinNode where
  | p
  | t
  | f
  deriving DecidableEq

instance : Fintype PinNode where
  elems := {.p, .t, .f}
  complete x := by cases x <;> simp

theorem card_PinNode : Fintype.card PinNode = 3 := by decide

/-- Universal pin vertices `X`. -/
abbrev PinV (φ : QFormula) := Fin φ.numX × PinNode
/-- Existential variable cycle vertices `Y` (`true` = `u`, `false` = `v`). -/
abbrev YVarV (φ : QFormula) := Σ v : Fin φ.numY, Fin (yVarLen φ v) × Bool
/-- Clause gadget vertices `C`. -/
abbrev QClauseV (φ : QFormula) := Fin φ.clauses.length × ClauseNode
/-- Existential cycles together with clause gadgets (`Reals = Y ∪ C`). -/
abbrev QRealV (φ : QFormula) := YVarV φ ⊕ QClauseV φ
/-- Vertex set of the `Π₂ᵖ` reduction: `r₀..r₃`, pads `P`, pins `X`, and `Y ∪ C`. -/
abbrev Pi2V (φ : QFormula) (k : ℕ) := Fin 4 ⊕ PadV k ⊕ PinV φ ⊕ QRealV φ

/-- Computable `DecidableEq` on `YVarV φ`. -/
instance instDecidableEqYVarV (φ : QFormula) : DecidableEq (YVarV φ) :=
  Sigma.instDecidableEqSigma

/-- Computable `DecidableEq` on `QRealV φ`. -/
instance instDecidableEqQRealV (φ : QFormula) : DecidableEq (QRealV φ) :=
  instDecidableEqSum

/-- Computable `DecidableEq` on `Pi2V φ k`. -/
instance instDecidableEqPi2V (φ : QFormula) (k : ℕ) : DecidableEq (Pi2V φ k) :=
  instDecidableEqSum

abbrev mkR {φ : QFormula} {k : ℕ} (i : Fin 4) : Pi2V φ k := Sum.inl i
abbrev mkP {φ : QFormula} {k : ℕ} (p : PadV k) : Pi2V φ k := Sum.inr (Sum.inl p)
abbrev mkPin {φ : QFormula} {k : ℕ} (v : Fin φ.numX) (nd : PinNode) : Pi2V φ k :=
  Sum.inr (Sum.inr (Sum.inl (v, nd)))
abbrev mkPp {φ : QFormula} {k : ℕ} (v : Fin φ.numX) : Pi2V φ k := mkPin v .p
abbrev mkPt {φ : QFormula} {k : ℕ} (v : Fin φ.numX) : Pi2V φ k := mkPin v .t
abbrev mkPf {φ : QFormula} {k : ℕ} (v : Fin φ.numX) : Pi2V φ k := mkPin v .f
abbrev mkLit {φ : QFormula} {k : ℕ} (v : Fin φ.numX) (pol : Bool) : Pi2V φ k :=
  if pol then mkPt v else mkPf v
abbrev mkReal {φ : QFormula} {k : ℕ} (r : QRealV φ) : Pi2V φ k := Sum.inr (Sum.inr (Sum.inr r))
abbrev mkYU {φ : QFormula} {k : ℕ} (v : Fin φ.numY) (i : Fin (yVarLen φ v)) : Pi2V φ k :=
  mkReal (Sum.inl ⟨v, i, true⟩)
abbrev mkYV {φ : QFormula} {k : ℕ} (v : Fin φ.numY) (i : Fin (yVarLen φ v)) : Pi2V φ k :=
  mkReal (Sum.inl ⟨v, i, false⟩)
abbrev mkCl {φ : QFormula} {k : ℕ} (c : Fin φ.clauses.length) (nd : ClauseNode) : Pi2V φ k :=
  mkReal (Sum.inr (c, nd))

theorem card_Pi2V_eq (φ : QFormula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Pi2V φ k) =
      3 * φ.numX + 4 * φ.numY + 6 * φ.clauses.length + 2 * occY φ + 4 * k + 2 := by
  simp only [Pi2V, PadV, PinV, QRealV, YVarV, QClauseV, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool, card_PinNode, card_ClauseNode]
  have hvar : ∑ v : Fin φ.numY, yVarLen φ v * 2 = (∑ v : Fin φ.numY, yVarLen φ v) * 2 := by
    rw [Finset.sum_mul]
  rw [hvar, sum_yVarLen]; omega

theorem card_Pi2V_le (φ : QFormula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Pi2V φ k) ≤
      3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2 := by
  rw [card_Pi2V_eq φ k hk]; have := occY_le φ; omega

-- Section 3: Ports, pad embedding, preference lists, graph, and profile

/-- Existential cycle port assigned to a `y`-literal occurrence `(c, j)`. -/
def yPortOf (φ : QFormula) (c : Fin φ.clauses.length) (j : Fin 3)
    (v : Fin φ.numY) (pol : Bool) (h : φ.clauses[c] j = (Sum.inr v, pol)) : YVarV φ :=
  let occs := qLitOccs φ (Sum.inr v) pol
  have hmem : (c, j) ∈ occs := (mem_qLitOccs φ (Sum.inr v) pol (c, j)).mpr h
  have hlt : occs.idxOf (c, j) < occs.length := List.idxOf_lt_length_iff.mpr hmem
  have hlt' : occs.idxOf (c, j) < yVarLen φ v := by
    unfold yVarLen; dsimp only [occs] at hlt ⊢; cases pol <;> omega
  ⟨v, ⟨occs.idxOf (c, j), hlt'⟩, pol⟩

/-- Optional `(clause, slot)` occurrence assigned to existential cycle vertex `x : YVarV φ`. -/
def yOccOf (φ : QFormula) (x : YVarV φ) : Option (Fin φ.clauses.length × Fin 3) :=
  (qLitOccs φ (Sum.inr x.1) x.2.2)[x.2.1.val]?

/-- Port vertex in `Pi2V φ k` for clause slot `(c, j)`. -/
def pi2Port (φ : QFormula) (k : ℕ) (c : Fin φ.clauses.length) (j : Fin 3) : Pi2V φ k :=
  match h : φ.clauses[c] j with
  | (Sum.inl vx, pol) => mkLit vx pol
  | (Sum.inr vy, pol) => mkReal (Sum.inl (yPortOf φ c j vy pol h))

/-- Clause vertices `w_{c,j}` where universal literal `(x_v, pol)` occurs. -/
def xOccW (φ : QFormula) (k : ℕ) (v : Fin φ.numX) (pol : Bool) : List (Pi2V φ k) :=
  (qLitOccs φ (Sum.inl v) pol).map fun o => mkCl o.1 (.w o.2)

/-- Optional clause vertex `w_{c,j}` assigned to existential cycle vertex `x`. -/
def yOccW (φ : QFormula) (k : ℕ) (x : YVarV φ) : List (Pi2V φ k) :=
  match yOccOf φ x with
  | none => []
  | some (c, j) => [mkCl c (.w j)]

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

private theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      have hne : (b == t[j]'(Nat.lt_of_succ_lt_succ hi)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; exact hl.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      rw [hne]; exact congrArg Nat.succ (ih hl.2 j (Nat.lt_of_succ_lt_succ hi))

private theorem yOccOf_yPortOf (φ : QFormula) (c : Fin φ.clauses.length) (j : Fin 3)
    (v : Fin φ.numY) (pol : Bool) (h : φ.clauses[c] j = (Sum.inr v, pol)) :
    yOccOf φ (yPortOf φ c j v pol h) = some (c, j) := by
  unfold yOccOf yPortOf
  dsimp only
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
    rcases x with ⟨v, i, pol⟩
    unfold yOccOf at h; dsimp only at h
    have hlt : i.val < (qLitOccs φ (Sum.inr v) pol).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at h; exact Option.noConfusion h
    rw [List.getElem?_eq_getElem hlt] at h
    have hget : (qLitOccs φ (Sum.inr v) pol)[i.val]'hlt = (c, j) := Option.some.inj h
    have hlit : φ.clauses[c] j = (Sum.inr v, pol) :=
      (mem_qLitOccs φ (Sum.inr v) pol (c, j)).mp (hget ▸ List.getElem_mem hlt)
    refine ⟨hlit, ?_⟩
    have hidx : (qLitOccs φ (Sum.inr v) pol).idxOf (c, j) = i.val := by
      rw [← hget]; exact nodup_idxOf_getElem (nodup_qLitOccs φ (Sum.inr v) pol) i.val hlt
    refine Sigma.ext rfl ?_
    simp only [yPortOf, heq_eq_eq]
    exact Prod.ext (Fin.ext hidx) rfl
  · rintro ⟨h, hx⟩
    rw [← hx]
    exact yOccOf_yPortOf φ c j _ _ h

private theorem mem_xOccW_iff {φ : QFormula} {k : ℕ} {v : Fin φ.numX} {pol : Bool} {z : Pi2V φ k} :
    z ∈ xOccW φ k v pol ↔
      ∃ c : Fin φ.clauses.length, ∃ j : Fin 3,
        φ.clauses[c] j = (Sum.inl v, pol) ∧ z = mkCl c (.w j) := by
  unfold xOccW
  simp only [List.mem_map, mem_qLitOccs, Prod.exists]
  exact ⟨fun ⟨c, j, h, hz⟩ => ⟨c, j, h, hz.symm⟩, fun ⟨c, j, h, hz⟩ => ⟨c, j, h, hz.symm⟩⟩

private theorem xOccW_nodup (φ : QFormula) (k : ℕ) (v : Fin φ.numX) (pol : Bool) :
    (xOccW φ k v pol).Nodup :=
  (nodup_qLitOccs φ (Sum.inl v) pol).map fun ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h => by
    have h1 := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
    have h2 := Prod.mk.inj h1
    exact Prod.ext h2.1 (ClauseNode.w.inj h2.2)

private theorem mem_yOccW_iff {φ : QFormula} {k : ℕ} {x : YVarV φ} {z : Pi2V φ k} :
    z ∈ yOccW φ k x ↔
      ∃ c : Fin φ.clauses.length, ∃ j : Fin 3, yOccOf φ x = some (c, j) ∧ z = mkCl c (.w j) := by
  unfold yOccW
  cases ho : yOccOf φ x with
  | none => simp
  | some p =>
    rcases p with ⟨c, j⟩
    simp only [List.mem_singleton, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨c, j, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; rfl

private theorem yOccW_nodup (φ : QFormula) (k : ℕ) (x : YVarV φ) : (yOccW φ k x).Nodup := by
  unfold yOccW; cases yOccOf φ x <;> simp

private theorem pi2Port_eq_mkLit_iff {φ : QFormula} {k : ℕ} {c : Fin φ.clauses.length} {j : Fin 3}
    {v : Fin φ.numX} {pol : Bool} :
    pi2Port φ k c j = mkLit v pol ↔ φ.clauses[c] j = (Sum.inl v, pol) := by
  unfold pi2Port
  split
  · next vx p h =>
    constructor
    · intro heq
      cases p <;> cases pol <;> simp [mkLit, mkPt, mkPf, mkPin] at heq
      · subst heq; exact h
      · subst heq; exact h
    · intro h2; rw [h] at h2
      have hv := Sum.inl.inj (congrArg Prod.fst h2)
      have hp := congrArg Prod.snd h2
      subst hv; subst hp; rfl
  · next vy p h =>
    constructor
    · intro heq; cases pol <;> cases heq
    · intro h2; rw [h] at h2; cases (congrArg Prod.fst h2)

private theorem pi2Port_eq_mkReal_y_iff {φ : QFormula} {k : ℕ} {c : Fin φ.clauses.length} {j : Fin 3}
    {x : YVarV φ} :
    pi2Port φ k c j = mkReal (Sum.inl x) ↔ yOccOf φ x = some (c, j) := by
  unfold pi2Port
  split
  · next vx p h =>
    constructor
    · intro heq; cases p <;> cases heq
    · intro ho
      obtain ⟨h2, _⟩ := (yOccOf_eq_some_iff φ).mp ho
      rw [h] at h2; cases (congrArg Prod.fst h2)
  · next vy p h =>
    constructor
    · intro heq
      have hx := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq)))
      rw [← hx]; exact yOccOf_yPortOf φ c j vy p h
    · intro ho
      obtain ⟨h2, hport⟩ := (yOccOf_eq_some_iff φ).mp ho
      rw [h] at h2
      have hv := Sum.inr.inj (congrArg Prod.fst h2)
      have hp := congrArg Prod.snd h2
      rcases x with ⟨vx, ix, px⟩
      dsimp only at hv hp hport ⊢
      subst hv; subst hp
      exact congrArg (fun z => mkReal (Sum.inl z)) hport
/-- Empty `Formula` used to embed pad lists and tournament orderings from `NPComplete`. -/
def emptyF : Formula := ⟨0, []⟩

/-- Embedding of `V emptyF k` (pure pad vertices) into `Pi2V φ k`. -/
def embedEmptyV {φ : QFormula} {k : ℕ} : V emptyF k → Pi2V φ k
  | Sum.inl p => mkP p
  | Sum.inr (Sum.inl ⟨v, _⟩) => Fin.elim0 v
  | Sum.inr (Sum.inr ⟨c, _⟩) => Fin.elim0 c

private theorem embedEmptyV_injective {φ : QFormula} {k : ℕ} :
    Function.Injective (embedEmptyV (φ := φ) (k := k)) := by
  rintro (p₁ | ⟨v₁, _⟩ | ⟨c₁, _⟩) (p₂ | ⟨v₂, _⟩ | ⟨c₂, _⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj h))
  · exact Fin.elim0 v₂
  · exact Fin.elim0 c₂
  · exact Fin.elim0 v₁
  · exact Fin.elim0 v₁
  · exact Fin.elim0 v₁
  · exact Fin.elim0 c₁
  · exact Fin.elim0 c₁
  · exact Fin.elim0 c₁

def pPads (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padList emptyF k).map embedEmptyV
def pP0 (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padP0 emptyF k).map embedEmptyV
def pP1 (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padP1 emptyF k).map embedEmptyV
def pP2 (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padP2 emptyF k).map embedEmptyV
def pPb (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padPb emptyF k).map embedEmptyV
def pP2' (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := (padP2' emptyF k).map embedEmptyV
def pAllR {φ : QFormula} {k : ℕ} : List (Pi2V φ k) := [mkR 0, mkR 1, mkR 2, mkR 3]
def pAllPins (φ : QFormula) (k : ℕ) : List (Pi2V φ k) :=
  (List.finRange φ.numX).flatMap fun v => [mkPp v, mkPt v, mkPf v]
def pAllYVars (φ : QFormula) (k : ℕ) : List (Pi2V φ k) :=
  (List.finRange φ.numY).flatMap fun v =>
    (List.finRange (yVarLen φ v)).flatMap fun i => [mkYU v i, mkYV v i]
def pAllClauses (φ : QFormula) (k : ℕ) : List (Pi2V φ k) :=
  (List.finRange φ.clauses.length).flatMap fun c => allClauseNodes.map fun nd => mkCl c nd
def pReals (φ : QFormula) (k : ℕ) : List (Pi2V φ k) := pAllYVars φ k ++ pAllClauses φ k

private theorem pPads_nodup (φ : QFormula) (k : ℕ) : (pPads φ k).Nodup :=
  (padList_nodup emptyF k).map embedEmptyV_injective
private theorem pPads_length (φ : QFormula) (k : ℕ) : (pPads φ k).length = 4 * k - 2 := by
  simp [pPads, padList_length]
private theorem mem_pPads_iff (φ : QFormula) (k : ℕ) (z : Pi2V φ k) :
    z ∈ pPads φ k ↔ ∃ p : PadV k, z = mkP p := by
  simp only [pPads, List.mem_map, mem_padList_iff]
  exact ⟨fun ⟨_, ⟨p, rfl⟩, h⟩ => ⟨p, h.symm⟩, fun ⟨p, hz⟩ => ⟨mkPad p, ⟨p, rfl⟩, hz.symm⟩⟩
private theorem pP_append (φ : QFormula) (k : ℕ) :
    pP0 φ k ++ pP1 φ k ++ pP2 φ k = pPads φ k := by
  simp only [pP0, pP1, pP2, pPads, ← List.map_append, padP_append]
private theorem pPb_append_pP2' (φ : QFormula) (k : ℕ) :
    pPb φ k ++ pP2' φ k = pP2 φ k := by
  simp only [pPb, pP2', pP2, ← List.map_append, padPb_append_padP2']
private theorem pP0_length (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : (pP0 φ k).length = k - 1 := by
  simp [pP0, padP0_length emptyF hk]
private theorem pP1_length (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : (pP1 φ k).length = k - 1 := by
  simp [pP1, padP1_length emptyF hk]
private theorem pP2_length (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : (pP2 φ k).length = 2 * k := by
  simp [pP2, padP2_length emptyF hk]
private theorem pPb_length (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : (pPb φ k).length = k - 1 := by
  simp [pPb, padPb_length emptyF hk]
private theorem pP2'_length (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : (pP2' φ k).length = k + 1 := by
  simp [pP2', padP2'_length emptyF hk]
private theorem mem_pP_isPad {φ : QFormula} {k : ℕ} {l : List (V emptyF k)} {z : Pi2V φ k}
    (h : z ∈ l.map (embedEmptyV (φ := φ) (k := k))) : ∃ p : PadV k, z = mkP p := by
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
  rcases u with p | ⟨v, _⟩ | ⟨c, _⟩
  · exact ⟨p, rfl⟩
  · exact Fin.elim0 v
  · exact Fin.elim0 c
private theorem pP0_nodup (φ : QFormula) (k : ℕ) : (pP0 φ k).Nodup :=
  (padP0_nodup emptyF k).map embedEmptyV_injective
private theorem pP1_nodup (φ : QFormula) (k : ℕ) : (pP1 φ k).Nodup :=
  (padP1_nodup emptyF k).map embedEmptyV_injective
private theorem pP2_nodup (φ : QFormula) (k : ℕ) : (pP2 φ k).Nodup :=
  (padP2_nodup emptyF k).map embedEmptyV_injective
private theorem pPb_nodup (φ : QFormula) (k : ℕ) : (pPb φ k).Nodup :=
  ((padP2_nodup emptyF k).sublist (List.take_sublist _ _)).map embedEmptyV_injective
private theorem pP2'_nodup (φ : QFormula) (k : ℕ) : (pP2' φ k).Nodup :=
  ((padP2_nodup emptyF k).sublist (List.drop_sublist _ _)).map embedEmptyV_injective

private theorem pAllR_nodup {φ : QFormula} {k : ℕ} : (pAllR (φ := φ) (k := k)).Nodup := by
  simp [pAllR, mkR]
private theorem mem_pAllR_iff {φ : QFormula} {k : ℕ} (z : Pi2V φ k) :
    z ∈ pAllR ↔ ∃ i : Fin 4, z = mkR i := by
  constructor
  · intro h; simp only [pAllR, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [pAllR]

private theorem pAllPins_nodup (φ : QFormula) (k : ℕ) : (pAllPins φ k).Nodup := by
  unfold pAllPins; rw [List.nodup_flatMap]
  refine ⟨fun v _ => by simp [mkPp, mkPt, mkPf, mkPin], ?_⟩
  refine (List.nodup_finRange φ.numX).pairwise_of_forall_ne fun v₁ _ v₂ _ hne z h₁ h₂ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;>
    simp [mkPp, mkPt, mkPf, mkPin] at h <;> exact hne h

private theorem mem_pAllPins_iff (φ : QFormula) (k : ℕ) (z : Pi2V φ k) :
    z ∈ pAllPins φ k ↔ ∃ v : Fin φ.numX, ∃ nd : PinNode, z = mkPin v nd := by
  unfold pAllPins; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, rfl | rfl | rfl⟩ <;> exact ⟨v, _, rfl⟩
  · rintro ⟨v, nd, rfl⟩; cases nd <;> exact ⟨v, by simp [mkPp, mkPt, mkPf]⟩

private theorem pAllYVars_nodup (φ : QFormula) (k : ℕ) : (pAllYVars φ k).Nodup := by
  unfold pAllYVars; rw [List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp [mkYU, mkYV, mkReal], ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne z h₁ h₂ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
      simp [mkYU, mkYV, mkReal] at h <;> exact hne h
  · refine (List.nodup_finRange _).pairwise_of_forall_ne fun v₁ _ v₂ _ hne z h₁ h₂ => ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at h₁ h₂
    rcases h₁ with ⟨i₁, rfl | rfl⟩ <;> rcases h₂ with ⟨i₂, h | h⟩ <;>
      simp [mkYU, mkYV, mkReal] at h <;> exact hne h.1

private theorem pAllClauses_nodup (φ : QFormula) (k : ℕ) : (pAllClauses φ k).Nodup := by
  unfold pAllClauses; rw [List.nodup_flatMap]
  refine ⟨fun c _ => allClauseNodes_nodup.map fun _ _ h =>
    (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2, ?_⟩
  refine (List.nodup_finRange _).pairwise_of_forall_ne fun c₁ _ c₂ _ hne z h₁ h₂ => ?_
  rcases List.mem_map.mp h₁ with ⟨nd₁, _, rfl⟩
  rcases List.mem_map.mp h₂ with ⟨nd₂, _, h⟩
  exact hne (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).1.symm

private theorem pReals_nodup (φ : QFormula) (k : ℕ) : (pReals φ k).Nodup := by
  unfold pReals; rw [List.nodup_append]
  refine ⟨pAllYVars_nodup φ k, pAllClauses_nodup φ k, fun a h₁ b h₂ heq => ?_⟩
  subst heq
  simp only [pAllYVars, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at h₁
  simp only [pAllClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at h₂
  rcases h₁ with ⟨v, i, rfl | rfl⟩ <;> rcases h₂ with ⟨c, nd, _, h⟩ <;> cases h

private theorem mem_pReals_iff (φ : QFormula) (k : ℕ) (z : Pi2V φ k) :
    z ∈ pReals φ k ↔ ∃ r : QRealV φ, z = mkReal r := by
  unfold pReals pAllYVars pAllClauses
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map]
  constructor
  · rintro (⟨v, i, rfl | rfl⟩ | ⟨c, nd, _, rfl⟩) <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨v, i, b⟩ | ⟨c, nd⟩, rfl⟩
    · left; cases b <;> exact ⟨v, i, by simp [mkYU, mkYV]⟩
    · right; exact ⟨c, nd, mem_allClauseNodes nd, rfl⟩
/-- Core preference list of a vertex in `QRealV φ` (between `[r₀] ++ pPb` and `[r₁] ++ pP2'`). -/
def pi2RealCore (φ : QFormula) (k : ℕ) : QRealV φ → List (Pi2V φ k)
  | Sum.inl ⟨v, i, true⟩ =>
    [mkYV v i] ++ pP0 φ k ++ yOccW φ k ⟨v, i, true⟩ ++ pP1 φ k ++
      [mkYV v (cycPrev (two_le_yVarLen φ v) i)]
  | Sum.inl ⟨v, i, false⟩ =>
    [mkYU v (cycNext (two_le_yVarLen φ v) i)] ++ pP0 φ k ++ yOccW φ k ⟨v, i, false⟩ ++ pP1 φ k ++
      [mkYU v i]
  | Sum.inr (c, .d) =>
    [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)] ++ pP0 φ k ++
      [mkCl c .b] ++ pP1 φ k ++ [mkCl c .c]
  | Sum.inr (c, .b) => [mkCl c .c] ++ pP0 φ k ++ [mkCl c .d] ++ pP1 φ k
  | Sum.inr (c, .c) => [mkCl c .d] ++ pP0 φ k ++ [mkCl c .b] ++ pP1 φ k
  | Sum.inr (c, .w j) =>
    [mkCl c (.w (j + 1)), mkCl c (.w (j + 2))] ++ pP0 φ k ++
      [pi2Port φ k c j] ++ pP1 φ k ++ [mkCl c .d]

/-- Preference list for every vertex `x : Pi2V φ k`. -/
def pi2Pref (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : Pi2V φ k → List (Pi2V φ k)
  | Sum.inl ⟨0, _⟩ => [mkR 1, mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k ++ pReals φ k ++ pP2 φ k
  | Sum.inl ⟨1, _⟩ => [mkR 2] ++ pP0 φ k ++ pReals φ k ++ pP1 φ k ++ [mkR 0] ++ pP2 φ k
  | Sum.inl ⟨2, _⟩ => [mkR 3] ++ pP0 φ k ++ [mkR 0] ++ pP1 φ k ++ [mkR 1] ++ pP2 φ k
  | Sum.inl ⟨3, _⟩ => [mkR 0] ++ pP0 φ k ++ [mkR 2] ++ pP1 φ k ++ pP2 φ k
  | Sum.inr (Sum.inl p) => (padOnlyPref emptyF hk p).map embedEmptyV ++ pAllR ++ pReals φ k ++ pAllPins φ k
  | Sum.inr (Sum.inr (Sum.inl (v, .p))) => [mkPt v, mkPf v] ++ pPads φ k
  | Sum.inr (Sum.inr (Sum.inl (v, .t))) => [mkPp v] ++ pP0 φ k ++ xOccW φ k v true ++ pP1 φ k ++ pP2 φ k
  | Sum.inr (Sum.inr (Sum.inl (v, .f))) => [mkPp v] ++ pP0 φ k ++ xOccW φ k v false ++ pP1 φ k ++ pP2 φ k
  | Sum.inr (Sum.inr (Sum.inr r)) => [mkR 0] ++ pPb φ k ++ pi2RealCore φ k r ++ [mkR 1] ++ pP2' φ k

private theorem nodup_of_perm_nonpad_pads {φ : QFormula} {k : ℕ}
    {l np : List (Pi2V φ k)} (hperm : l.Perm (np ++ pPads φ k))
    (hnp : np.Nodup) (hdisj : ∀ z ∈ np, ∀ p : PadV k, z ≠ mkP p) : l.Nodup := by
  rw [hperm.nodup_iff, List.nodup_append]
  refine ⟨hnp, pPads_nodup φ k, fun a ha b hb heq => ?_⟩
  obtain ⟨p, rfl⟩ := (mem_pPads_iff φ k b).mp hb
  exact hdisj a ha p heq

private theorem perm_five_pads {φ : QFormula} {k : ℕ}
    (a b c : List (Pi2V φ k)) :
    (a ++ pP0 φ k ++ b ++ pP1 φ k ++ c ++ pP2 φ k).Perm ((a ++ b ++ c) ++ pPads φ k) := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  rw [← pP_append φ k, List.perm_iff_count]; intro z; simp only [List.count_append]; omega

private theorem perm_four_pads {φ : QFormula} {k : ℕ}
    (a b : List (Pi2V φ k)) :
    (a ++ pP0 φ k ++ b ++ pP1 φ k ++ pP2 φ k).Perm ((a ++ b) ++ pPads φ k) := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  rw [← pP_append φ k, List.perm_iff_count]; intro z; simp only [List.count_append]; omega

private theorem perm_real_pads {φ : QFormula} {k : ℕ}
    (a b c : List (Pi2V φ k)) :
    ([mkR 0] ++ pPb φ k ++ (a ++ pP0 φ k ++ b ++ pP1 φ k ++ c) ++ [mkR 1] ++ pP2' φ k).Perm
      (([mkR 0, mkR 1] ++ a ++ b ++ c) ++ pPads φ k) := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  rw [← pP_append φ k, ← pPb_append_pP2' φ k, List.perm_iff_count]; intro z
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

private theorem perm_real_pads2 {φ : QFormula} {k : ℕ}
    (a b : List (Pi2V φ k)) :
    ([mkR 0] ++ pPb φ k ++ (a ++ pP0 φ k ++ b ++ pP1 φ k) ++ [mkR 1] ++ pP2' φ k).Perm
      (([mkR 0, mkR 1] ++ a ++ b) ++ pPads φ k) := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  rw [← pP_append φ k, ← pPb_append_pP2' φ k, List.perm_iff_count]; intro z
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

private theorem padOnlyPref_emptyF_eq {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    padOnlyPref emptyF hk p = basePref emptyF hk (mkPad p) := by
  have hreals : allReals emptyF k = [] := by
    simp [allReals, allVars, allClauses, emptyF]
  rw [basePref_pad_eq emptyF hk p, hreals, List.append_nil]

theorem pi2Pref_nodup (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Pi2V φ k) :
    (pi2Pref φ hk x).Nodup := by
  rcases x with i | p | ⟨v, nd⟩ | r
  · fin_cases i
    · refine nodup_of_perm_nonpad_pads (perm_five_pads [mkR 1, mkR 2] [mkR 3] (pReals φ k)) ?_ ?_
      · simp only [List.cons_append, List.nil_append, List.nodup_cons]
        exact ⟨by simp [mkR, mem_pReals_iff], by simp [mkR, mem_pReals_iff],
               by simp [mkR, mem_pReals_iff], pReals_nodup φ k⟩
      · intro z hz q
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff] at hz
        rcases hz with ((rfl | rfl) | rfl) | ⟨_, rfl⟩ <;> simp [mkR, mkP, mkReal]
    · refine nodup_of_perm_nonpad_pads (perm_five_pads [mkR 2] (pReals φ k) [mkR 0]) ?_ ?_
      · rw [List.nodup_append]
        refine ⟨by simp [List.nodup_cons, mem_pReals_iff, pReals_nodup φ k], by simp,
          fun a ha b hb heq => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst heq
        simp only [List.cons_append, List.nil_append, List.mem_cons, mem_pReals_iff] at ha
        rcases ha with h | ⟨_, h⟩ <;> cases h
      · intro z hz q
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff] at hz
        rcases hz with (rfl | ⟨_, rfl⟩) | rfl <;> simp [mkR, mkP, mkReal]
    · refine nodup_of_perm_nonpad_pads (perm_five_pads [mkR 3] [mkR 0] [mkR 1]) (by simp [mkR]) ?_
      intro z hz q
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | rfl) | rfl <;> simp [mkR, mkP]
    · refine nodup_of_perm_nonpad_pads (perm_four_pads [mkR 0] [mkR 2]) (by simp [mkR]) ?_
      intro z hz q
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [mkR, mkP]
  · simp only [pi2Pref]
    have hpo : ((padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k))).Nodup := by
      rw [padOnlyPref_emptyF_eq hk p]
      exact (basePref_nodup emptyF hk (mkPad p)).map embedEmptyV_injective
    rw [List.append_assoc, List.append_assoc, List.nodup_append]
    refine ⟨hpo, ?_, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      refine ⟨pAllR_nodup, ?_, fun a ha b hb heq => ?_⟩
      · rw [List.nodup_append]
        refine ⟨pReals_nodup φ k, pAllPins_nodup φ k, fun a ha b hb heq => ?_⟩
        obtain ⟨_, rfl⟩ := (mem_pReals_iff φ k a).mp ha
        obtain ⟨_, _, rfl⟩ := (mem_pAllPins_iff φ k b).mp hb; cases heq
      · obtain ⟨_, rfl⟩ := (mem_pAllR_iff a).mp ha
        rcases List.mem_append.mp hb with hr | hp
        · obtain ⟨_, rfl⟩ := (mem_pReals_iff φ k b).mp hr; cases heq
        · obtain ⟨_, _, rfl⟩ := (mem_pAllPins_iff φ k b).mp hp; cases heq
    · obtain ⟨_, rfl⟩ := mem_pP_isPad ha
      rcases List.mem_append.mp hb with hr | hb'
      · obtain ⟨_, rfl⟩ := (mem_pAllR_iff b).mp hr; cases heq
      · rcases List.mem_append.mp hb' with hre | hpi
        · obtain ⟨_, rfl⟩ := (mem_pReals_iff φ k b).mp hre; cases heq
        · obtain ⟨_, _, rfl⟩ := (mem_pAllPins_iff φ k b).mp hpi; cases heq
  · cases nd
    · refine nodup_of_perm_nonpad_pads (List.Perm.refl _) (by simp [mkPt, mkPf, mkPin]) ?_
      intro z hz q; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [mkPt, mkPf, mkPin, mkP]
    · refine nodup_of_perm_nonpad_pads (perm_four_pads [mkPp v] (xOccW φ k v true)) ?_ ?_
      · simp only [List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨fun h => ?_, xOccW_nodup φ k v true⟩
        obtain ⟨_, _, _, h⟩ := mem_xOccW_iff.mp h; cases h
      · intro z hz q
        simp only [List.cons_append, List.nil_append, List.mem_cons, mem_xOccW_iff] at hz
        rcases hz with rfl | ⟨_, _, _, rfl⟩ <;> simp [mkPp, mkPin, mkCl, mkReal, mkP]
    · refine nodup_of_perm_nonpad_pads (perm_four_pads [mkPp v] (xOccW φ k v false)) ?_ ?_
      · simp only [List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨fun h => ?_, xOccW_nodup φ k v false⟩
        obtain ⟨_, _, _, h⟩ := mem_xOccW_iff.mp h; cases h
      · intro z hz q
        simp only [List.cons_append, List.nil_append, List.mem_cons, mem_xOccW_iff] at hz
        rcases hz with rfl | ⟨_, _, _, rfl⟩ <;> simp [mkPp, mkPin, mkCl, mkReal, mkP]
  · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b
      · refine nodup_of_perm_nonpad_pads (perm_real_pads [mkYU v (cycNext (two_le_yVarLen φ v) i)]
            (yOccW φ k ⟨v, i, false⟩) [mkYU v i]) ?_ ?_
        · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.nodup_append]
          refine ⟨by simp [mkR, mkYU, mkReal, mem_yOccW_iff],
                  by simp [mkR, mkYU, mkReal, mem_yOccW_iff],
                  ?_, yOccW_nodup φ k _, by simp, fun a ha b hb heq => ?_⟩
          · intro h; simp only [List.mem_append, mem_yOccW_iff, List.mem_singleton] at h
            rcases h with ⟨_, _, _, h⟩ | h
            · cases h
            · have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp
                (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2)).1
              exact cycNext_ne (two_le_yVarLen φ v) i hi
          · simp only [List.mem_singleton] at hb; subst hb; subst heq
            obtain ⟨_, _, _, h⟩ := mem_yOccW_iff.mp ha; cases h
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff] at hz
          rcases hz with (((rfl | rfl) | rfl) | ⟨_, _, _, rfl⟩) | rfl <;>
            simp [mkR, mkYU, mkCl, mkReal, mkP]
      · refine nodup_of_perm_nonpad_pads (perm_real_pads [mkYV v i] (yOccW φ k ⟨v, i, true⟩)
            [mkYV v (cycPrev (two_le_yVarLen φ v) i)]) ?_ ?_
        · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.nodup_append]
          refine ⟨by simp [mkR, mkYV, mkReal, mem_yOccW_iff],
                  by simp [mkR, mkYV, mkReal, mem_yOccW_iff],
                  ?_, yOccW_nodup φ k _, by simp, fun a ha b hb heq => ?_⟩
          · intro h; simp only [List.mem_append, mem_yOccW_iff, List.mem_singleton] at h
            rcases h with ⟨_, _, _, h⟩ | h
            · cases h
            · have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp
                (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2)).1
              exact cycPrev_ne (two_le_yVarLen φ v) i hi.symm
          · simp only [List.mem_singleton] at hb; subst hb; subst heq
            obtain ⟨_, _, _, h⟩ := mem_yOccW_iff.mp ha; cases h
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff] at hz
          rcases hz with (((rfl | rfl) | rfl) | ⟨_, _, _, rfl⟩) | rfl <;>
            simp [mkR, mkYV, mkCl, mkReal, mkP]
    · cases nd with
      | d =>
        refine nodup_of_perm_nonpad_pads (perm_real_pads [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)]
          [mkCl c .b] [mkCl c .c]) ?_ ?_
        · simp [mkR, mkCl, mkReal]
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (((rfl | rfl) | (rfl | rfl | rfl)) | rfl) | rfl <;> simp [mkR, mkCl, mkReal, mkP]
      | b =>
        refine nodup_of_perm_nonpad_pads (perm_real_pads2 [mkCl c .c] [mkCl c .d]) ?_ ?_
        · simp [mkR, mkCl, mkReal]
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with ((rfl | rfl) | rfl) | rfl <;> simp [mkR, mkCl, mkReal, mkP]
      | c =>
        refine nodup_of_perm_nonpad_pads (perm_real_pads2 [mkCl c .d] [mkCl c .b]) ?_ ?_
        · simp [mkR, mkCl, mkReal]
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with ((rfl | rfl) | rfl) | rfl <;> simp [mkR, mkCl, mkReal, mkP]
      | w j =>
        refine nodup_of_perm_nonpad_pads (perm_real_pads [mkCl c (.w (j + 1)), mkCl c (.w (j + 2))]
          [pi2Port φ k c j] [mkCl c .d]) ?_ ?_
        · have hport_ne_r : ∀ i : Fin 4, mkR i ≠ pi2Port φ k c j := by
            intro i; unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkR, mkLit, mkPt, mkPf, mkPin, mkReal]
          have hport_ne_cl : ∀ nd : ClauseNode, mkCl c nd ≠ pi2Port φ k c j := by
            intro nd; unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkCl, mkLit, mkPt, mkPf, mkPin, mkReal]
          have hj12 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
          simp [List.nodup_cons, mkR, mkCl, mkReal, hj12, hport_ne_r, hport_ne_cl, (hport_ne_cl _).symm]
        · intro z hz q
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (((rfl | rfl) | (rfl | rfl)) | rfl) | rfl
          · simp [mkR, mkP]
          · simp [mkR, mkP]
          · simp [mkCl, mkReal, mkP]
          · simp [mkCl, mkReal, mkP]
          · unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkP]
          · simp [mkCl, mkReal, mkP]

private theorem mem_pP0_isPad {φ : QFormula} {k : ℕ} {z : Pi2V φ k} (h : z ∈ pP0 φ k) :
    ∃ p : PadV k, z = mkP p := mem_pP_isPad h
private theorem mem_pP1_isPad {φ : QFormula} {k : ℕ} {z : Pi2V φ k} (h : z ∈ pP1 φ k) :
    ∃ p : PadV k, z = mkP p := mem_pP_isPad h
private theorem mem_pP2_isPad {φ : QFormula} {k : ℕ} {z : Pi2V φ k} (h : z ∈ pP2 φ k) :
    ∃ p : PadV k, z = mkP p := mem_pP_isPad h
private theorem mem_pPb_isPad {φ : QFormula} {k : ℕ} {z : Pi2V φ k} (h : z ∈ pPb φ k) :
    ∃ p : PadV k, z = mkP p := mem_pP_isPad h
private theorem mem_pP2'_isPad {φ : QFormula} {k : ℕ} {z : Pi2V φ k} (h : z ∈ pP2' φ k) :
    ∃ p : PadV k, z = mkP p := mem_pP_isPad h

theorem pi2Pref_irrefl (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Pi2V φ k) :
    x ∉ pi2Pref φ hk x := by
  intro h
  rcases x with i | p | ⟨v, nd⟩ | r
  · fin_cases i <;> dsimp only [pi2Pref] at h
    · rw [(perm_five_pads [mkR 1, mkR 2] [mkR 3] (pReals φ k)).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff,
        mem_pPads_iff] at h
      rcases h with (((h | h) | h) | ⟨_, h⟩) | ⟨_, h⟩ <;> cases h
    · rw [(perm_five_pads [mkR 2] (pReals φ k) [mkR 0]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff,
        mem_pPads_iff] at h
      rcases h with ((h | ⟨_, h⟩) | h) | ⟨_, h⟩ <;> cases h
    · rw [(perm_five_pads [mkR 3] [mkR 0] [mkR 1]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
      rcases h with ((h | h) | h) | ⟨_, h⟩ <;> cases h
    · rw [(perm_four_pads [mkR 0] [mkR 2]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
      rcases h with (h | h) | ⟨_, h⟩ <;> cases h
  · simp only [pi2Pref, List.mem_append, mem_pAllR_iff, mem_pReals_iff, mem_pAllPins_iff] at h
    rcases h with ((hpo | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, h⟩
    · rw [padOnlyPref_emptyF_eq hk p, List.mem_map] at hpo
      obtain ⟨z, hz, heq⟩ := hpo
      have hz' : z = mkPad p := embedEmptyV_injective heq
      exact not_mem_basePref_self emptyF hk (mkPad p) (hz' ▸ hz)
    · cases h
    · cases h
    · cases h
  · cases nd <;> dsimp only [pi2Pref] at h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
      rcases h with (h | h) | ⟨_, h⟩ <;> cases h
    · rw [(perm_four_pads [mkPp v] (xOccW φ k v true)).mem_iff] at h
      simp only [List.mem_append, List.mem_singleton, mem_xOccW_iff, mem_pPads_iff] at h
      rcases h with (h | ⟨_, _, _, h⟩) | ⟨_, h⟩ <;> cases h
    · rw [(perm_four_pads [mkPp v] (xOccW φ k v false)).mem_iff] at h
      simp only [List.mem_append, List.mem_singleton, mem_xOccW_iff, mem_pPads_iff] at h
      rcases h with (h | ⟨_, _, _, h⟩) | ⟨_, h⟩ <;> cases h
  · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b <;> dsimp only [pi2Pref, pi2RealCore] at h
      · rw [(perm_real_pads [mkYU v (cycNext (two_le_yVarLen φ v) i)]
            (yOccW φ k ⟨v, i, false⟩) [mkYU v i]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff,
          mem_pPads_iff] at h
        rcases h with ((((h | h) | h) | ⟨_, _, _, h⟩) | h) | ⟨_, h⟩ <;>
          simp [mkR, mkYU, mkCl, mkReal, mkP] at h
      · rw [(perm_real_pads [mkYV v i] (yOccW φ k ⟨v, i, true⟩)
            [mkYV v (cycPrev (two_le_yVarLen φ v) i)]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff,
          mem_pPads_iff] at h
        rcases h with ((((h | h) | h) | ⟨_, _, _, h⟩) | h) | ⟨_, h⟩ <;>
          simp [mkR, mkYV, mkCl, mkReal, mkP] at h
    · cases nd with
      | d =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)]
            [mkCl c .b] [mkCl c .c]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
        rcases h with ((((h | h) | (h | h | h)) | h) | h) | ⟨_, h⟩ <;> cases h
      | b =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads2 [mkCl c .c] [mkCl c .d]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
        rcases h with (((h | h) | h) | h) | ⟨_, h⟩ <;> cases h
      | c =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads2 [mkCl c .d] [mkCl c .b]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
        rcases h with (((h | h) | h) | h) | ⟨_, h⟩ <;> cases h
      | w j =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads [mkCl c (.w (j + 1)), mkCl c (.w (j + 2))]
            [pi2Port φ k c j] [mkCl c .d]).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pPads_iff] at h
        rcases h with ((((h | h) | (h | h)) | h) | h) | ⟨_, h⟩
        · cases h
        · cases h
        · have hj := ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
          fin_cases j <;> simp at hj
        · have hj := ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2
          fin_cases j <;> simp at hj
        · unfold pi2Port at h; split at h <;> (try cases ‹Bool›) <;> cases h
        · cases h
        · cases h

private theorem mem_pi2Pref_pad_iff (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    (y : Pi2V φ k) : y ∈ pi2Pref φ hk (mkP p) ↔ y ≠ mkP p := by
  simp only [pi2Pref, List.mem_append, padOnlyPref_emptyF_eq hk p, List.mem_map,
    mem_pAllR_iff, mem_pReals_iff, mem_pAllPins_iff]
  constructor
  · rintro (((⟨z, hz, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) heq
    · have hz' : z = mkPad p := embedEmptyV_injective (heq : embedEmptyV z = embedEmptyV (mkPad p))
      exact not_mem_basePref_self emptyF hk (mkPad p) (hz' ▸ hz)
    · cases heq
    · cases heq
    · cases heq
  · intro hne
    rcases y with i | q | ⟨v, nd⟩ | r
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · left; left; left
      refine ⟨mkPad q, (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne ?_, rfl⟩
      exact congrArg mkP (Sum.inl.inj h)
    · exact Or.inr ⟨v, nd, rfl⟩
    · exact Or.inl (Or.inr ⟨r, rfl⟩)

private theorem mem_pi2Pref_of_pad (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Pi2V φ k)
    (p : PadV k) (hne : x ≠ mkP p) : mkP p ∈ pi2Pref φ hk x := by
  have hp : mkP (φ := φ) p ∈ pPads φ k := (mem_pPads_iff φ k _).mpr ⟨p, rfl⟩
  rcases x with i | q | ⟨v, nd⟩ | r
  · fin_cases i <;> dsimp only [pi2Pref]
    · exact (perm_five_pads [mkR 1, mkR 2] [mkR 3] (pReals φ k)).mem_iff.mpr (List.mem_append_right _ hp)
    · exact (perm_five_pads [mkR 2] (pReals φ k) [mkR 0]).mem_iff.mpr (List.mem_append_right _ hp)
    · exact (perm_five_pads [mkR 3] [mkR 0] [mkR 1]).mem_iff.mpr (List.mem_append_right _ hp)
    · exact (perm_four_pads [mkR 0] [mkR 2]).mem_iff.mpr (List.mem_append_right _ hp)
  · exact (mem_pi2Pref_pad_iff φ hk q (mkP p)).mpr hne.symm
  · cases nd <;> dsimp only [pi2Pref]
    · exact List.mem_append_right _ hp
    · exact (perm_four_pads [mkPp v] (xOccW φ k v true)).mem_iff.mpr (List.mem_append_right _ hp)
    · exact (perm_four_pads [mkPp v] (xOccW φ k v false)).mem_iff.mpr (List.mem_append_right _ hp)
  · rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b <;> dsimp only [pi2Pref, pi2RealCore]
      · exact (perm_real_pads _ _ _).mem_iff.mpr (List.mem_append_right _ hp)
      · exact (perm_real_pads _ _ _).mem_iff.mpr (List.mem_append_right _ hp)
    · cases nd <;> dsimp only [pi2Pref, pi2RealCore]
      · exact (perm_real_pads _ _ _).mem_iff.mpr (List.mem_append_right _ hp)
      · exact (perm_real_pads _ _ _).mem_iff.mpr (List.mem_append_right _ hp)
      · exact (perm_real_pads2 _ _).mem_iff.mpr (List.mem_append_right _ hp)
      · exact (perm_real_pads2 _ _).mem_iff.mpr (List.mem_append_right _ hp)

theorem pi2Pref_symm (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Pi2V φ k}
    (h : y ∈ pi2Pref φ hk x) : x ∈ pi2Pref φ hk y := by
  by_cases hxp : ∃ p : PadV k, x = mkP p
  · obtain ⟨p, rfl⟩ := hxp
    exact mem_pi2Pref_of_pad φ hk y p ((mem_pi2Pref_pad_iff φ hk p y).mp h)
  by_cases hyp : ∃ p : PadV k, y = mkP p
  · obtain ⟨p, rfl⟩ := hyp
    exact (mem_pi2Pref_pad_iff φ hk p x).mpr fun heq => hxp ⟨p, heq⟩
  have hnp : y ∉ pPads φ k := fun hm => hyp ((mem_pPads_iff φ k y).mp hm)
  rcases x with i | p | ⟨v, nd⟩ | r
  · fin_cases i <;> dsimp only [pi2Pref] at h
    · rw [(perm_five_pads [mkR 1, mkR 2] [mkR 3] (pReals φ k)).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff,
        hnp, or_false] at h
      rcases h with ((rfl | rfl) | rfl) | ⟨r, rfl⟩
      · simp [pi2Pref]
      · simp [pi2Pref]
      · simp [pi2Pref]
      · simp [pi2Pref]
    · rw [(perm_five_pads [mkR 2] (pReals φ k) [mkR 0]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_pReals_iff,
        hnp, or_false] at h
      rcases h with (rfl | ⟨r, rfl⟩) | rfl
      · simp [pi2Pref]
      · simp [pi2Pref]
      · simp [pi2Pref]
    · rw [(perm_five_pads [mkR 3] [mkR 0] [mkR 1]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
      rcases h with (rfl | rfl) | rfl <;> simp [pi2Pref]
    · rw [(perm_four_pads [mkR 0] [mkR 2]).mem_iff] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
      rcases h with rfl | rfl <;> simp [pi2Pref]
  · exact absurd ⟨p, rfl⟩ hxp
  · cases nd <;> dsimp only [pi2Pref] at h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
      rcases h with rfl | rfl <;> simp [pi2Pref]
    · rw [(perm_four_pads [mkPp v] (xOccW φ k v true)).mem_iff] at h
      simp only [List.mem_append, List.mem_singleton, mem_xOccW_iff, hnp, or_false] at h
      rcases h with rfl | ⟨c, j, hlit, rfl⟩
      · simp [pi2Pref]
      · have hport : pi2Port φ k c j = mkPt v := by
          simpa [mkLit] using (pi2Port_eq_mkLit_iff (k := k)).mpr hlit
        simp [pi2Pref, pi2RealCore, hport]
    · rw [(perm_four_pads [mkPp v] (xOccW φ k v false)).mem_iff] at h
      simp only [List.mem_append, List.mem_singleton, mem_xOccW_iff, hnp, or_false] at h
      rcases h with rfl | ⟨c, j, hlit, rfl⟩
      · simp [pi2Pref]
      · have hport : pi2Port φ k c j = mkPf v := by
          simpa [mkLit] using (pi2Port_eq_mkLit_iff (k := k)).mpr hlit
        simp [pi2Pref, pi2RealCore, hport]
  · have hr0 : mkReal (k := k) r ∈ pi2Pref φ hk (mkR 0) := by
      simp [pi2Pref, (mem_pReals_iff φ k _).mpr ⟨r, rfl⟩]
    have hr1 : mkReal (k := k) r ∈ pi2Pref φ hk (mkR 1) := by
      simp [pi2Pref, (mem_pReals_iff φ k _).mpr ⟨r, rfl⟩]
    rcases r with ⟨v, i, b⟩ | ⟨c, nd⟩
    · cases b <;> dsimp only [pi2Pref, pi2RealCore] at h
      · rw [(perm_real_pads _ _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff,
          hnp, or_false] at h
        rcases h with (((rfl | rfl) | rfl) | ⟨c, j, ho, rfl⟩) | rfl
        · exact hr0
        · exact hr1
        · simp [pi2Pref, pi2RealCore, cycPrev_cycNext]
        · have hport := (pi2Port_eq_mkReal_y_iff (k := k)).mpr ho
          simp [pi2Pref, pi2RealCore, hport]
        · simp [pi2Pref, pi2RealCore]
      · rw [(perm_real_pads _ _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_yOccW_iff,
          hnp, or_false] at h
        rcases h with (((rfl | rfl) | rfl) | ⟨c, j, ho, rfl⟩) | rfl
        · exact hr0
        · exact hr1
        · simp [pi2Pref, pi2RealCore]
        · have hport := (pi2Port_eq_mkReal_y_iff (k := k)).mpr ho
          simp [pi2Pref, pi2RealCore, hport]
        · simp [pi2Pref, pi2RealCore, cycNext_cycPrev]
    · cases nd with
      | d =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads _ _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
        rcases h with (((rfl | rfl) | (rfl | rfl | rfl)) | rfl) | rfl
        · exact hr0
        · exact hr1
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
      | b =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads2 _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
        rcases h with ((rfl | rfl) | rfl) | rfl
        · exact hr0
        · exact hr1
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
      | c =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads2 _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
        rcases h with ((rfl | rfl) | rfl) | rfl
        · exact hr0
        · exact hr1
        · simp [pi2Pref, pi2RealCore]
        · simp [pi2Pref, pi2RealCore]
      | w j =>
        dsimp only [pi2Pref, pi2RealCore] at h
        rw [(perm_real_pads _ _ _).mem_iff] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hnp, or_false] at h
        rcases h with (((rfl | rfl) | (rfl | rfl)) | rfl) | rfl
        · exact hr0
        · exact hr1
        · have hj : j = (j + 1) + 2 := by fin_cases j <;> decide
          simp [pi2Pref, pi2RealCore, ← hj]
        · have hj : j = (j + 2) + 1 := by fin_cases j <;> decide
          simp [pi2Pref, pi2RealCore, ← hj]
        · unfold pi2Port
          split
          · next vx pol hlit =>
            cases pol
            · simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2Pref, List.mem_append,
                List.mem_singleton, mem_xOccW_iff]
              exact Or.inl (Or.inl (Or.inr ⟨c, j, hlit, rfl⟩))
            · simp only [mkLit, ↓reduceIte, pi2Pref, List.mem_append, List.mem_singleton,
                mem_xOccW_iff]
              exact Or.inl (Or.inl (Or.inr ⟨c, j, hlit, rfl⟩))
          · next vy pol hlit =>
            have ho := yOccOf_yPortOf φ c j vy pol hlit
            generalize hp : yPortOf φ c j vy pol hlit = yp at ho ⊢
            rcases yp with ⟨v', i', b'⟩
            cases b'
            · simp only [pi2Pref, pi2RealCore, List.mem_append, List.mem_singleton, mem_yOccW_iff]
              exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨c, j, ho, rfl⟩)))))
            · simp only [pi2Pref, pi2RealCore, List.mem_append, List.mem_singleton, mem_yOccW_iff]
              exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨c, j, ho, rfl⟩)))))
        · fin_cases j <;> simp [pi2Pref, pi2RealCore]

/-- Acceptability graph of the `Π₂ᵖ` reduction. -/
abbrev pi2Graph (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (Pi2V φ k) :=
  listGraph (pi2Pref φ hk) (pi2Pref_irrefl φ hk) (fun _ _ => pi2Pref_symm φ hk)

/-- Decidable adjacency instance for `pi2Graph`. -/
instance pi2GraphDecidable (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (pi2Graph φ hk).Adj :=
  listGraphDecidable (pi2Pref φ hk) (pi2Pref_irrefl φ hk) (fun _ _ => pi2Pref_symm φ hk)

/-- Strict preference profile of the `Π₂ᵖ` reduction. -/
def pi2Profile (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (pi2Graph φ hk) :=
  listProfile (pi2Pref φ hk) (pi2Pref_nodup φ hk) (pi2Pref_irrefl φ hk) (fun _ _ => pi2Pref_symm φ hk)

@[simp] theorem pi2Profile_rank (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x y : Pi2V φ k) :
    (pi2Profile φ hk).rank x y = listRank (pi2Pref φ hk) x y :=
  congrFun (congrFun (listProfile_rank _ _ _ _) x) y

-- Section 4: Rank helpers and universal pin locking

private theorem pi2_rank_pos (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Pi2V φ k}
    (h : (pi2Graph φ hk).Adj x y) : 1 ≤ (pi2Profile φ hk).rank x y := by
  rw [pi2Profile_rank, listRank_of_mem (pi2Pref φ hk) (pi2Pref_irrefl φ hk) h]; omega

private theorem pi2_rank_eq_of_split (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Pi2V φ k}
    {l₁ l₂ : List (Pi2V φ k)} (hsplit : pi2Pref φ hk x = l₁ ++ [y] ++ l₂) (hnot : y ∉ l₁) :
    (pi2Profile φ hk).rank x y = l₁.length + 1 := by
  have hmem : y ∈ pi2Pref φ hk x := by rw [hsplit]; simp
  rw [pi2Profile_rank, listRank_of_mem (pi2Pref φ hk) (pi2Pref_irrefl φ hk) hmem, hsplit]
  rw [List.append_assoc, idxOf_append_right hnot, idxOf_append_left (List.mem_singleton_self y)]
  simp

private theorem pi2_rank_ge_of_prefix (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Pi2V φ k}
    {l₁ l₂ : List (Pi2V φ k)} (hsplit : pi2Pref φ hk x = l₁ ++ l₂)
    (hacc : y = x ∨ (pi2Graph φ hk).Adj x y) (hnot : y ∉ l₁) :
    l₁.length + 1 ≤ (pi2Profile φ hk).rank x y := by
  rw [pi2Profile_rank]
  rcases hacc with rfl | hadj
  · rw [listRank_self, hsplit, List.length_append]; omega
  · rw [listRank_of_mem (pi2Pref φ hk) (pi2Pref_irrefl φ hk) hadj, hsplit]
    have := le_idxOf_of_notMem_left (l₂ := l₂) hnot; omega

private theorem pi2_rank_le_of_prefix (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {x y : Pi2V φ k}
    {l₁ l₂ : List (Pi2V φ k)} (hsplit : pi2Pref φ hk x = l₁ ++ l₂) (hmem : y ∈ l₁) :
    (pi2Profile φ hk).rank x y ≤ l₁.length := by
  have hmem' : y ∈ pi2Pref φ hk x := by rw [hsplit]; exact List.mem_append_left _ hmem
  rw [pi2Profile_rank, listRank_of_mem (pi2Pref φ hk) (pi2Pref_irrefl φ hk) hmem', hsplit]
  have := idxOf_lt_of_mem_left (l₂ := l₂) hmem; omega

private theorem pi2_rk_pp_pt (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) :
    (pi2Profile φ hk).rank (mkPp v) (mkPt v) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := []) (l₂ := [mkPf v] ++ pPads φ k) (by simp [pi2Pref]) (by simp)

private theorem pi2_rk_pp_pf (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) :
    (pi2Profile φ hk).rank (mkPp v) (mkPf v) = 2 :=
  pi2_rank_eq_of_split φ hk (l₁ := [mkPt v]) (l₂ := pPads φ k) (by simp [pi2Pref])
    (by simp [mkPt, mkPf, mkPin])

private theorem pi2_rk_lit_pp (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool) :
    (pi2Profile φ hk).rank (mkLit v pol) (mkPp v) = 1 := by
  cases pol
  · exact pi2_rank_eq_of_split φ hk (l₁ := []) (l₂ := pP0 φ k ++ xOccW φ k v false ++ pP1 φ k ++ pP2 φ k)
      (by simp [mkLit, pi2Pref, List.append_assoc]) (by simp)
  · exact pi2_rank_eq_of_split φ hk (l₁ := []) (l₂ := pP0 φ k ++ xOccW φ k v true ++ pP1 φ k ++ pP2 φ k)
      (by simp [mkLit, pi2Pref, List.append_assoc]) (by simp)

/-- Any matched edge whose endpoints both rank each other at most `k` is preserved by all
`k`-blocking steps. -/
theorem kReachable_preserves_top_k_edge {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    (hpos : ∀ x y, G.Adj x y → 1 ≤ rank x y)
    {u v : α} (hru : rank u v ≤ k) (hrv : rank v u ≤ k)
    {μ μ' : Matching α} (hr : KReachable G rank k μ μ') (huv : μ.val u = v) :
    μ'.val u = v := by
  induction hr with
  | refl => exact huv
  | @tail μ₁ _ _ hstep ih =>
    rcases hstep with ⟨_, i, j, hbp, rfl⟩
    have hvu : μ₁.val v = u := by rw [← ih, μ₁.property]
    have hui : u ≠ i := fun h => by
      have hp := hpos i j hbp.1; have h1 := hbp.2.2.1; rw [← h] at hp; rw [← h, ih] at h1; omega
    have huj : u ≠ j := fun h => by
      have hp := hpos j i hbp.1.symm; have h1 := hbp.2.2.2; rw [← h] at hp; rw [← h, ih] at h1; omega
    have hmi : u ≠ μ₁.val i := fun h => by
      have hi : i = v := by have := congrArg μ₁.val h; rw [μ₁.property, ih] at this; exact this.symm
      have hp := hpos i j hbp.1; have h1 := hbp.2.2.1
      rw [hi] at hp; rw [hi, hvu] at h1; omega
    have hmj : u ≠ μ₁.val j := fun h => by
      have hj : j = v := by have := congrArg μ₁.val h; rw [μ₁.property, ih] at this; exact this.symm
      have hp := hpos j i hbp.1.symm; have h1 := hbp.2.2.2
      rw [hj] at hp; rw [hj, hvu] at h1; omega
    rw [blockingMove_apply_other μ₁ _ _ hui huj hmi hmj, ih]

/-- Pin locking: once `p_v` is matched to `t_v` or `f_v`, every `k`-reachable matching (`k ≥ 2`)
preserves that edge. -/
theorem pi2_pin_locked (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin φ.numX) (pol : Bool) {μ μ' : Matching (Pi2V φ k)}
    (hr : KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ μ')
    (hlock : μ.val (mkPp v) = mkLit v pol) :
    μ'.val (mkPp v) = mkLit v pol := by
  have hk1 : 1 ≤ k := by omega
  have hru : (pi2Profile φ hk1).rank (mkPp v) (mkLit v pol) ≤ k := by
    cases pol
    · simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2_rk_pp_pf]; omega
    · simp only [mkLit, ↓reduceIte, pi2_rk_pp_pt]; omega
  have hrv : (pi2Profile φ hk1).rank (mkLit v pol) (mkPp v) ≤ k := by
    rw [pi2_rk_lit_pp]; omega
  exact kReachable_preserves_top_k_edge (fun _ _ h => pi2_rank_pos φ hk1 h) hru hrv hr hlock

private theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    @List.idxOf β instBEqOfDecidableEq (f a) (l.map f) =
      @List.idxOf α instBEqOfDecidableEq a l := by
  induction l with
  | nil => simp [List.idxOf]
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hxa : x = a
    · subst hxa; simp [BEq.beq]
    · have hfxa : f x ≠ f a := fun h => hxa (hf h)
      simp [BEq.beq, hxa, hfxa, ih]

private theorem pi2_pad_rank_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k} (hne : q ≠ p) :
    (pi2Profile φ hk).rank (mkP p) (mkP q) = (profileInc emptyF hk).rank (mkPad p) (mkPad q) := by
  have hm1 : mkP (φ := φ) q ∈ pi2Pref φ hk (mkP p) :=
    (mem_pi2Pref_pad_iff φ hk p (mkP q)).mpr fun h => hne (Sum.inl.inj (Sum.inr.inj h))
  have hm2 : mkPad (φ := emptyF) q ∈ basePref emptyF hk (mkPad p) :=
    (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne (Sum.inl.inj h)
  have hmpo : mkP (φ := φ) q ∈ (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)) := by
    rw [padOnlyPref_emptyF_eq hk p]; exact List.mem_map.mpr ⟨mkPad q, hm2, rfl⟩
  rw [pi2Profile_rank, listRank_of_mem _ (pi2Pref_irrefl φ hk) hm1]
  have hr2 : (profileInc emptyF hk).rank (mkPad p) (mkPad q) =
      listRank (basePref emptyF hk) (mkPad p) (mkPad q) := by simp [profileInc]
  rw [hr2, listRank_of_mem _ (not_mem_basePref_self emptyF hk) hm2]
  have hsplit : pi2Pref φ hk (mkP p) =
      (padOnlyPref emptyF hk p).map embedEmptyV ++ (pAllR ++ pReals φ k ++ pAllPins φ k) := by
    simp [pi2Pref, List.append_assoc]
  rw [hsplit, idxOf_append_left hmpo, padOnlyPref_emptyF_eq hk p]
  exact congrArg (· + 1) (idxOf_map_inj embedEmptyV_injective (basePref emptyF hk (mkPad p)) (mkPad q))

private theorem pi2_pad_mate_adj (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (pi2Graph φ hk).Adj (mkP p) (mkP (padMate p)) :=
  (mem_pi2Pref_pad_iff φ hk p _).mpr fun h => padMate_ne p (Sum.inl.inj (Sum.inr.inj h))

private theorem pi2_pad_mate_rank (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (pi2Profile φ hk).rank (mkP p) (mkP (padMate p)) = 1 := by
  rw [pi2_pad_rank_eq φ hk (padMate_ne p)]
  exact (validRank_profileInc emptyF hk).pad_mate_rank p

private theorem pi2_pad_len_padOnly {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (padOnlyPref emptyF hk p).length = 4 * k - 3 := by
  rw [padOnlyPref_emptyF_eq hk p]
  have hnod := basePref_nodup emptyF hk (mkPad p)
  have hcard : (basePref emptyF hk (mkPad p)).length =
      (Finset.univ.erase (mkPad (φ := emptyF) p)).card := by
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext z
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact mem_basePref_pad_iff emptyF hk p z
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V_eq emptyF k hk]
  simp [emptyF]; omega

private theorem pi2_pad_nonpad_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : Pi2V φ k} (hy : ∀ q : PadV k, y ≠ mkP q) :
    4 * k - 2 ≤ (pi2Profile φ hk).rank (mkP p) y := by
  have hnot : y ∉ (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)) := fun hm => by
    obtain ⟨q, hq⟩ := mem_pP_isPad hm; exact hy q hq
  have hge := pi2_rank_ge_of_prefix φ hk (x := mkP p) (y := y)
    (l₁ := (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)))
    (l₂ := pAllR ++ pReals φ k ++ pAllPins φ k)
    (by simp [pi2Pref, List.append_assoc])
    (Or.inr ((mem_pi2Pref_pad_iff φ hk p y).mpr (hy p)))
    hnot
  rw [List.length_map, pi2_pad_len_padOnly hk p] at hge; omega

private theorem pi2_pad_self_gt (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    k < (pi2Profile φ hk).rank (mkP p) (mkP p) := by
  rw [pi2Profile_rank, listRank_self]
  have hlen : 4 * k - 3 ≤ (pi2Pref φ hk (mkP p)).length := by
    simp only [pi2Pref, List.length_append, List.length_map, pi2_pad_len_padOnly hk p]; omega
  omega

private theorem pi2_pad_top_k (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) (y : Pi2V φ k)
    (hmem : (pi2Graph φ hk).Adj (mkP p) y) (hne_mate : y ≠ mkP (padMate p))
    (hle : (pi2Profile φ hk).rank (mkP p) y ≤ k) :
    ∃ q : PadV k, y = mkP q ∧ k < (pi2Profile φ hk).rank (mkP q) (mkP p) := by
  have hisp : ∃ q : PadV k, y = mkP q := by
    by_contra hnot; push_neg at hnot
    have := pi2_pad_nonpad_ge φ hk p hnot; omega
  obtain ⟨q, rfl⟩ := hisp
  have hne : q ≠ p := fun heq => (pi2Graph φ hk).loopless (mkP p) (heq ▸ hmem)
  have hr := pi2_pad_rank_eq φ hk hne
  have hadj : (graphInc emptyF hk).Adj (mkPad p) (mkPad q) :=
    (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr fun h => hne (Sum.inl.inj h)
  obtain ⟨q', hq'eq, hq'gt⟩ := (validRank_profileInc emptyF hk).pad_top_k p (mkPad q) hadj
    (fun h => hne_mate (congrArg mkP (Sum.inl.inj h))) (by rw [← hr]; exact hle)
  have hqq : q' = q := Sum.inl.inj hq'eq.symm
  rw [hqq] at hq'gt
  exact ⟨q, rfl, by rw [pi2_pad_rank_eq φ hk hne.symm]; exact hq'gt⟩
private theorem pi2_card_pair_bound {α : Type*} [DecidableEq α]
    (D G : Finset α) (f : α → α) (hinv : ∀ x ∈ D, f (f x) = x)
    (hcover : ∀ x ∈ D, x ∈ G ∨ f x ∈ G) : D.card ≤ 2 * G.card := by
  calc D.card ≤ (G ∪ G.image f).card := Finset.card_le_card fun x hx =>
        (hcover x hx).elim (Finset.mem_union_left _) fun h =>
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f x, h, hinv x hx⟩)
    _ ≤ G.card + (G.image f).card := Finset.card_union_le _ _
    _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * G.card := (Nat.two_mul _).symm

private theorem pi2_pad_containment_of_no_mate_block (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hacc : IsAcceptable (pi2Graph φ hk) μ)
    (hnomate : ∀ p : PadV k,
      ¬ IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkP p) (mkP (padMate p))) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkP p) = mkP q := by
  classical
  let D : Finset (PadV k) := Finset.univ.filter fun p => μ.val (mkP p) ≠ mkP (padMate p)
  let Good : Finset (PadV k) := D.filter fun p => (pi2Profile φ hk).rank (mkP p) (μ.val (mkP p)) ≤ k
  have hD_mate : ∀ p ∈ D, padMate p ∈ D := fun p hp => by
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h; apply hp; have := congrArg μ.val h; rw [μ.property, padMate_padMate] at this; exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ padMate p ∈ Good := fun p hp => by
    by_contra h; push_neg at h; rcases h with ⟨hp1, hp2⟩
    have hgt1 : k < (pi2Profile φ hk).rank (mkP p) (μ.val (mkP p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : k < (pi2Profile φ hk).rank (mkP (padMate p)) (μ.val (mkP (padMate p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    apply hnomate p
    refine ⟨pi2_pad_mate_adj φ hk p, (Finset.mem_filter.mp hp).2, by rw [pi2_pad_mate_rank φ hk p]; omega, ?_⟩
    have hm : (pi2Profile φ hk).rank (mkP (padMate p)) (mkP p) = 1 := by
      simpa [padMate_padMate] using pi2_pad_mate_rank φ hk (padMate p)
    rw [hm]; omega
  have hle1 : D.card ≤ 2 * Good.card := pi2_card_pair_bound D Good padMate (fun p _ => padMate_padMate p) hcover
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, μ.val (mkP p) = mkP q := fun p hp => by
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : (pi2Profile φ hk).rank (mkP p) (μ.val (mkP p)) ≤ k := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (mkP p) ≠ mkP (padMate p) := (Finset.mem_filter.mp hpD).2
    have hne_self : μ.val (mkP p) ≠ mkP p := fun heq => by
      rw [heq] at hple; have := pi2_pad_self_gt φ hk p; omega
    have hadj : (pi2Graph φ hk).Adj (mkP p) (μ.val (mkP p)) := (hacc (mkP p)).resolve_left hne_self
    obtain ⟨q, hq_eq, hq_gt⟩ := pi2_pad_top_k φ hk p (μ.val (mkP p)) hadj hne_mate hple
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm; have h1 : μ.val (mkP q) = mkP p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm; have hr := pi2_pad_mate_rank φ hk q; rw [← hqm] at hr; omega
    · intro hqG; have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (mkP q) = mkP p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q; omega
  let f : PadV k → Pi2V φ k := fun p => μ.val (mkP p)
  have hsub_img : Good.image f ⊆ (D \ Good).image (mkP (φ := φ)) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hfeq⟩ := hgood_img p hp
    exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcard_good : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj (μ.val.injective heq))
  have hcard_sdiff : ((D \ Good).image (mkP (φ := φ))).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => Sum.inl.inj (Sum.inr.inj heq)
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub_img; rw [hcard_good, hcard_sdiff] at this; exact this
  have hsdiff_card : (D \ Good).card + Good.card = D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image (mkP (φ := φ)) :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_good, hcard_sdiff]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, hqDG, hq⟩ := hgood_img p hpG
      exact ⟨q, fun h => (Finset.mem_sdiff.mp hqDG).2 (h ▸ hpG), hq⟩
    · have hmem : mkP (φ := φ) p ∈ (D \ Good).image (mkP (φ := φ)) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem; obtain ⟨q, hqG, hq⟩ := Finset.mem_image.mp hmem
      refine ⟨q, fun h => hpG (h ▸ hqG), ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, padMate_ne p, hpD⟩

private theorem pi2_pad_containment (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkP p) = mkP q :=
  pi2_pad_containment_of_no_mate_block φ hk hμ.1 fun p => hμ.2 (mkP p) (mkP (padMate p))
private theorem not_mem_pP0 {φ : QFormula} {k : ℕ} {z : Pi2V φ k}
    (h : ∀ p : PadV k, z ≠ mkP p) : z ∉ pP0 φ k := fun hm =>
  let ⟨p, hp⟩ := mem_pP0_isPad hm; h p hp

private theorem not_mem_pP1 {φ : QFormula} {k : ℕ} {z : Pi2V φ k}
    (h : ∀ p : PadV k, z ≠ mkP p) : z ∉ pP1 φ k := fun hm =>
  let ⟨p, hp⟩ := mem_pP1_isPad hm; h p hp

private theorem not_mem_pPb {φ : QFormula} {k : ℕ} {z : Pi2V φ k}
    (h : ∀ p : PadV k, z ≠ mkP p) : z ∉ pPb φ k := fun hm =>
  let ⟨p, hp⟩ := mem_pPb_isPad hm; h p hp

private theorem pi2_rk_r0_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 0) (mkR 1) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := [])
    (l₂ := [mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k ++ pReals φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp)

private theorem pi2_rk_r0_r2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 0) (mkR 2) = 2 :=
  pi2_rank_eq_of_split φ hk (l₁ := [mkR 1])
    (l₂ := pP0 φ k ++ [mkR 3] ++ pP1 φ k ++ pReals φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp [mkR])

private theorem pi2_rk_r0_r3 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 0) (mkR 3) = k + 2 := by
  have h := pi2_rank_eq_of_split φ hk (x := mkR 0) (y := mkR 3)
    (l₁ := [mkR 1, mkR 2] ++ pP0 φ k) (l₂ := pP1 φ k ++ pReals φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, not_mem_pP0 (z := mkR 3) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; omega

private theorem pi2_rk_r2_r3 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 2) (mkR 3) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := [])
    (l₂ := pP0 φ k ++ [mkR 0] ++ pP1 φ k ++ [mkR 1] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp)

private theorem pi2_rk_r2_r0 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 2) (mkR 0) = k + 1 := by
  have h := pi2_rank_eq_of_split φ hk (x := mkR 2) (y := mkR 0)
    (l₁ := [mkR 3] ++ pP0 φ k) (l₂ := pP1 φ k ++ [mkR 1] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, not_mem_pP0 (z := mkR 0) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; omega

private theorem pi2_rk_r3_r0 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 3) (mkR 0) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := [])
    (l₂ := pP0 φ k ++ [mkR 2] ++ pP1 φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp)

private theorem pi2_rk_r3_r2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 3) (mkR 2) = k + 1 := by
  have h := pi2_rank_eq_of_split φ hk (x := mkR 3) (y := mkR 2)
    (l₁ := [mkR 0] ++ pP0 φ k) (l₂ := pP1 φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, not_mem_pP0 (z := mkR 2) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; omega

private theorem pi2_r_containment (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ) :
    ∀ i : Fin 4, ∃ j : Fin 4, μ.val (mkR i) = mkR j := by
  have hpad := pi2_pad_containment φ hk hμ
  have hnp : ∀ (i : Fin 4) (p : PadV k), μ.val (mkR i) ≠ mkP p := fun i p heq => by
    obtain ⟨q, _, hq⟩ := hpad p
    have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1; cases h1
  have h3 : μ.val (mkR 3) = mkR 0 ∨ μ.val (mkR 3) = mkR 2 := by
    by_contra hnot; push_neg at hnot
    have hr3 : 2 * k + 1 ≤ (pi2Profile φ hk).rank (mkR 3) (μ.val (mkR 3)) := by
      have hge := pi2_rank_ge_of_prefix φ hk (x := mkR 3) (y := μ.val (mkR 3))
        (l₁ := [mkR 0] ++ pP0 φ k ++ [mkR 2] ++ pP1 φ k) (l₂ := pP2 φ k)
        (by simp [pi2Pref, List.append_assoc]) (hμ.1 (mkR 3))
        (by simp [hnot.1, hnot.2, not_mem_pP0 (hnp 3), not_mem_pP1 (hnp 3)])
      simp only [List.length_append, List.length_cons, List.length_nil,
        pP0_length φ hk, pP1_length φ hk] at hge; omega
    have hne23 : μ.val (mkR 2) ≠ mkR 3 := fun heq =>
      hnot.2 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm)
    have hr2 : k + 1 ≤ (pi2Profile φ hk).rank (mkR 2) (μ.val (mkR 2)) := by
      have hge := pi2_rank_ge_of_prefix φ hk (x := mkR 2) (y := μ.val (mkR 2))
        (l₁ := [mkR 3] ++ pP0 φ k) (l₂ := [mkR 0] ++ pP1 φ k ++ [mkR 1] ++ pP2 φ k)
        (by simp [pi2Pref, List.append_assoc]) (hμ.1 (mkR 2))
        (by simp [hne23, not_mem_pP0 (hnp 2)])
      simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at hge; omega
    exact hμ.2 (mkR 2) (mkR 3) ⟨by simp [pi2Graph, listGraph, pi2Pref], hne23,
      by rw [pi2_rk_r2_r3 φ hk]; omega, by rw [pi2_rk_r3_r2 φ hk]; omega⟩
  have h0 : μ.val (mkR 0) = mkR 1 ∨ μ.val (mkR 0) = mkR 2 ∨ μ.val (mkR 0) = mkR 3 := by
    by_contra hnot; push_neg at hnot
    have hr0 : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 0) (μ.val (mkR 0)) := by
      have hge := pi2_rank_ge_of_prefix φ hk (x := mkR 0) (y := μ.val (mkR 0))
        (l₁ := [mkR 1, mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k) (l₂ := pReals φ k ++ pP2 φ k)
        (by simp [pi2Pref, List.append_assoc]) (hμ.1 (mkR 0))
        (by simp [hnot.1, hnot.2.1, hnot.2.2, not_mem_pP0 (hnp 0), not_mem_pP1 (hnp 0)])
      simp only [List.length_append, List.length_cons, List.length_nil,
        pP0_length φ hk, pP1_length φ hk] at hge; omega
    have h32 : μ.val (mkR 3) = mkR 2 := h3.resolve_left fun h30 =>
      hnot.2.2 (by have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm)
    exact hμ.2 (mkR 0) (mkR 3) ⟨by simp [pi2Graph, listGraph, pi2Pref], hnot.2.2,
      by rw [pi2_rk_r0_r3 φ hk]; omega, by rw [h32, pi2_rk_r3_r0 φ hk, pi2_rk_r3_r2 φ hk]; omega⟩
  have h2 : μ.val (mkR 2) = mkR 3 ∨ μ.val (mkR 2) = mkR 0 ∨ μ.val (mkR 2) = mkR 1 := by
    by_contra hnot; push_neg at hnot
    have hr2 : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 2) (μ.val (mkR 2)) := by
      have hge := pi2_rank_ge_of_prefix φ hk (x := mkR 2) (y := μ.val (mkR 2))
        (l₁ := [mkR 3] ++ pP0 φ k ++ [mkR 0] ++ pP1 φ k ++ [mkR 1]) (l₂ := pP2 φ k)
        (by simp [pi2Pref, List.append_assoc]) (hμ.1 (mkR 2))
        (by simp [hnot.1, hnot.2.1, hnot.2.2, not_mem_pP0 (hnp 2), not_mem_pP1 (hnp 2)])
      simp only [List.length_append, List.length_cons, List.length_nil,
        pP0_length φ hk, pP1_length φ hk] at hge; omega
    have h30 : μ.val (mkR 3) = mkR 0 := h3.resolve_right fun h32 =>
      hnot.1 (by have := congrArg μ.val h32; rw [μ.property] at this; exact this.symm)
    have h03 : μ.val (mkR 0) = mkR 3 := by
      have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm
    exact hμ.2 (mkR 0) (mkR 2) ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h03]; simp [mkR],
      by rw [h03, pi2_rk_r0_r2 φ hk, pi2_rk_r0_r3 φ hk]; omega,
      by rw [pi2_rk_r2_r0 φ hk]; omega⟩
  have h1 : μ.val (mkR 1) = mkR 0 ∨ μ.val (mkR 1) = mkR 2 := by
    by_contra hnot; push_neg at hnot
    have h0ne1 : μ.val (mkR 0) ≠ mkR 1 := fun h =>
      hnot.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    have h2ne1 : μ.val (mkR 2) ≠ mkR 1 := fun h =>
      hnot.2 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    rcases h3 with h30 | h32
    · have h03 : μ.val (mkR 0) = mkR 3 := by
        have := congrArg μ.val h30; rw [μ.property] at this; exact this.symm
      rcases h2 with h23 | h20 | h21
      · have := congrArg μ.val h23; rw [μ.property, h30] at this; simp [mkR] at this
      · have := congrArg μ.val h20; rw [μ.property, h03] at this; simp [mkR] at this
      · exact h2ne1 h21
    · have h23 : μ.val (mkR 2) = mkR 3 := by
        have := congrArg μ.val h32; rw [μ.property] at this; exact this.symm
      rcases h0 with h01 | h02 | h03
      · exact h0ne1 h01
      · have := congrArg μ.val h02; rw [μ.property, h23] at this; simp [mkR] at this
      · have := congrArg μ.val h03; rw [μ.property, h32] at this; simp [mkR] at this
  intro i; fin_cases i
  · rcases h0 with h | h | h <;> exact ⟨_, h⟩
  · rcases h1 with h | h <;> exact ⟨_, h⟩
  · rcases h2 with h | h | h <;> exact ⟨_, h⟩
  · rcases h3 with h | h <;> exact ⟨_, h⟩
private theorem pi2_real_core_eq_of_split (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {r : QRealV φ}
    {y : Pi2V φ k} {a b : List (Pi2V φ k)}
    (hcore : pi2RealCore φ k r = a ++ [y] ++ b)
    (hy0 : y ≠ mkR 0) (hyp : ∀ p : PadV k, y ≠ mkP p) (hnot : y ∉ a) :
    (pi2Profile φ hk).rank (mkReal r) y = k + a.length + 1 := by
  have h := pi2_rank_eq_of_split φ hk (x := mkReal r) (y := y)
    (l₁ := [mkR 0] ++ pPb φ k ++ a) (l₂ := b ++ [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, hcore, List.append_assoc])
    (by simp [hy0, not_mem_pPb hyp, hnot])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_real_core_ge_of_prefix (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {r : QRealV φ}
    {y : Pi2V φ k} {a b : List (Pi2V φ k)}
    (hcore : pi2RealCore φ k r = a ++ b)
    (hacc : y = mkReal r ∨ (pi2Graph φ hk).Adj (mkReal r) y)
    (hy0 : y ≠ mkR 0) (hyp : ∀ p : PadV k, y ≠ mkP p) (hnot : y ∉ a) :
    k + a.length + 1 ≤ (pi2Profile φ hk).rank (mkReal r) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkReal r) (y := y)
    (l₁ := [mkR 0] ++ pPb φ k ++ a) (l₂ := b ++ [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, hcore, List.append_assoc]) hacc
    (by simp [hy0, not_mem_pPb hyp, hnot])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_real_noncore_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {r : QRealV φ}
    {y : Pi2V φ k} (hacc : y = mkReal r ∨ (pi2Graph φ hk).Adj (mkReal r) y)
    (hy0 : y ≠ mkR 0) (hyp : ∀ p : PadV k, y ≠ mkP p) (hnot : y ∉ pi2RealCore φ k r) :
    k + (pi2RealCore φ k r).length + 1 ≤ (pi2Profile φ hk).rank (mkReal r) y := by
  have := pi2_real_core_ge_of_prefix φ hk (r := r) (y := y) (a := pi2RealCore φ k r) (b := [])
    (by simp) hacc hy0 hyp hnot
  omega

private theorem pi2_real_core_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {r : QRealV φ}
    {y : Pi2V φ k} (hmem : y ∈ pi2RealCore φ k r) :
    (pi2Profile φ hk).rank (mkReal r) y ≤ k + (pi2RealCore φ k r).length := by
  have h := pi2_rank_le_of_prefix φ hk (x := mkReal r) (y := y)
    (l₁ := [mkR 0] ++ pPb φ k ++ pi2RealCore φ k r) (l₂ := [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp [hmem])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_rk_pp_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) :
    (pi2Profile φ hk).rank (mkPp v) (mkPp v) = 4 * k + 1 := by
  rw [pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil, pPads_length]; omega

private theorem pi2_rk_lit_w_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool)
    (c : Fin φ.clauses.length) (j : Fin 3) (hlit : φ.clauses[c] j = (Sum.inl v, pol)) :
    k + 1 ≤ (pi2Profile φ hk).rank (mkLit v pol) (mkCl c (.w j)) := by
  have hadj : (pi2Graph φ hk).Adj (mkLit v pol) (mkCl c (.w j)) := by
    cases pol <;> simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2Graph, listGraph, pi2Pref,
      List.mem_append, List.mem_singleton, mem_xOccW_iff] <;> exact Or.inl (Or.inl (Or.inr ⟨c, j, hlit, rfl⟩))
  cases pol
  · have h := pi2_rank_ge_of_prefix φ hk (x := mkPf v) (y := mkCl c (.w j))
      (l₁ := [mkPp v] ++ pP0 φ k) (l₂ := xOccW φ k v false ++ pP1 φ k ++ pP2 φ k)
      (by simp [pi2Pref, List.append_assoc]) (Or.inr (by simpa [mkLit] using hadj))
      (by simp [mkPp, mkPin, mkCl, mkReal, not_mem_pP0 (z := mkCl c (.w j)) (fun _ h => by cases h)])
    simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h
    simpa [mkLit] using (by omega : k + 1 ≤ (pi2Profile φ hk).rank (mkPf v) (mkCl c (.w j)))
  · have h := pi2_rank_ge_of_prefix φ hk (x := mkPt v) (y := mkCl c (.w j))
      (l₁ := [mkPp v] ++ pP0 φ k) (l₂ := xOccW φ k v true ++ pP1 φ k ++ pP2 φ k)
      (by simp [pi2Pref, List.append_assoc]) (Or.inr (by simpa [mkLit] using hadj))
      (by simp [mkPp, mkPin, mkCl, mkReal, not_mem_pP0 (z := mkCl c (.w j)) (fun _ h => by cases h)])
    simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h
    simpa [mkLit] using (by omega : k + 1 ≤ (pi2Profile φ hk).rank (mkPt v) (mkCl c (.w j)))

private theorem pi2_rk_lit_w_self_gap (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool)
    (c : Fin φ.clauses.length) (j : Fin 3) (hlit : φ.clauses[c] j = (Sum.inl v, pol)) :
    (pi2Profile φ hk).rank (mkLit v pol) (mkCl c (.w j)) + 3 * k ≤
      (pi2Profile φ hk).rank (mkLit v pol) (mkLit v pol) := by
  have hmem : mkCl (k := k) c (.w j) ∈ xOccW φ k v pol := mem_xOccW_iff.mpr ⟨c, j, hlit, rfl⟩
  cases pol
  · have hle := pi2_rank_le_of_prefix φ hk (x := mkPf v) (y := mkCl c (.w j))
      (l₁ := [mkPp v] ++ pP0 φ k ++ xOccW φ k v false) (l₂ := pP1 φ k ++ pP2 φ k)
      (by simp [pi2Pref, List.append_assoc]) (by simp [hmem])
    have hself : (pi2Profile φ hk).rank (mkPf v) (mkPf v) =
        ([mkPp v] ++ pP0 φ k ++ xOccW φ k v false).length + (pP1 φ k ++ pP2 φ k).length + 1 := by
      rw [pi2Profile_rank, listRank_self]; simp [pi2Pref, List.length_append]; omega
    simp only [List.length_append] at hle
    simp only [List.length_append, pP1_length φ hk, pP2_length φ hk] at hself
    simp only [mkLit, Bool.false_eq_true, ↓reduceIte]; omega
  · have hle := pi2_rank_le_of_prefix φ hk (x := mkPt v) (y := mkCl c (.w j))
      (l₁ := [mkPp v] ++ pP0 φ k ++ xOccW φ k v true) (l₂ := pP1 φ k ++ pP2 φ k)
      (by simp [pi2Pref, List.append_assoc]) (by simp [hmem])
    have hself : (pi2Profile φ hk).rank (mkPt v) (mkPt v) =
        ([mkPp v] ++ pP0 φ k ++ xOccW φ k v true).length + (pP1 φ k ++ pP2 φ k).length + 1 := by
      rw [pi2Profile_rank, listRank_self]; simp [pi2Pref, List.length_append]; omega
    simp only [List.length_append] at hle
    simp only [List.length_append, pP1_length φ hk, pP2_length φ hk] at hself
    simp only [mkLit, ↓reduceIte]; omega

private theorem pi2_rk_lit_self_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numX) (pol : Bool) :
    4 * k ≤ (pi2Profile φ hk).rank (mkLit v pol) (mkLit v pol) := by
  cases pol
  · rw [mkLit, if_neg Bool.false_ne_true, pi2Profile_rank, listRank_self]
    simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega
  · rw [mkLit, if_pos rfl, pi2Profile_rank, listRank_self]
    simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega
private theorem fin3_other_ne {j : Fin 3} : j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

private theorem fin3_exhaustive (j j' : Fin 3) : j' = j ∨ j' = j + 1 ∨ j' = j + 2 := by
  fin_cases j <;> fin_cases j' <;> decide

private theorem pi2_rk_d_w_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (pi2Profile φ hk).rank (mkCl c .d) (mkCl c (.w j)) ≤ k + 3 := by
  have hj : mkCl (φ := φ) (k := k) c (.w j) ∈ [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)] := by
    fin_cases j <;> simp
  have h := pi2_rank_le_of_prefix φ hk (x := mkCl c .d) (y := mkCl c (.w j))
    (l₁ := [mkR 0] ++ pPb φ k ++ [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)])
    (l₂ := pP0 φ k ++ [mkCl c .b] ++ pP1 φ k ++ [mkCl c .c] ++ [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, pi2RealCore, List.append_assoc]) (by simp [hj])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_rk_d_b (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .d) (mkCl c .b) = 2 * k + 3 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .d)) (y := mkCl c .b)
    (a := [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)] ++ pP0 φ k) (b := pP1 φ k ++ [mkCl c .c])
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [mkCl, mkReal, not_mem_pP0 (z := mkCl c .b) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; dsimp only [mkCl] at *; omega

private theorem pi2_rk_d_c (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .d) (mkCl c .c) = 3 * k + 3 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .d)) (y := mkCl c .c)
    (a := [mkCl c (.w 0), mkCl c (.w 1), mkCl c (.w 2)] ++ pP0 φ k ++ [mkCl c .b] ++ pP1 φ k) (b := [])
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [mkCl, mkReal, not_mem_pP0 (z := mkCl c .c) (fun _ h => by cases h),
      not_mem_pP1 (z := mkCl c .c) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkCl] at *; omega

private theorem pi2_rk_b_c (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .b) (mkCl c .c) = k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .b)) (y := mkCl c .c)
    (a := []) (b := pP0 φ k ++ [mkCl c .d] ++ pP1 φ k)
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h) (by simp)
  simpa using h

private theorem pi2_rk_b_d (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .b) (mkCl c .d) = 2 * k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .b)) (y := mkCl c .d)
    (a := [mkCl c .c] ++ pP0 φ k) (b := pP1 φ k)
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [mkCl, mkReal, not_mem_pP0 (z := mkCl c .d) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; dsimp only [mkCl] at *; omega

private theorem pi2_rk_c_d (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .c) (mkCl c .d) = k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .c)) (y := mkCl c .d)
    (a := []) (b := pP0 φ k ++ [mkCl c .b] ++ pP1 φ k)
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h) (by simp)
  simpa using h

private theorem pi2_rk_c_b (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (pi2Profile φ hk).rank (mkCl c .c) (mkCl c .b) = 2 * k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .c)) (y := mkCl c .b)
    (a := [mkCl c .d] ++ pP0 φ k) (b := pP1 φ k)
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [mkCl, mkReal, not_mem_pP0 (z := mkCl c .b) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; dsimp only [mkCl] at *; omega

private theorem pi2_rk_w_w1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (pi2Profile φ hk).rank (mkCl c (.w j)) (mkCl c (.w (j + 1))) = k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .w j)) (y := mkCl c (.w (j + 1)))
    (a := []) (b := [mkCl c (.w (j + 2))] ++ pP0 φ k ++ [pi2Port φ k c j] ++ pP1 φ k ++ [mkCl c .d])
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h) (by simp)
  simpa using h

private theorem pi2_rk_w_w2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (pi2Profile φ hk).rank (mkCl c (.w j)) (mkCl c (.w (j + 2))) = k + 2 := by
  have hne : mkCl (φ := φ) (k := k) c (.w (j + 2)) ≠ mkCl c (.w (j + 1)) := fun h =>
    fin3_other_ne.2.2 (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2).symm
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .w j)) (y := mkCl c (.w (j + 2)))
    (a := [mkCl c (.w (j + 1))]) (b := pP0 φ k ++ [pi2Port φ k c j] ++ pP1 φ k ++ [mkCl c .d])
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [hne])
  simpa using h

private theorem pi2_rk_w_port (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (pi2Profile φ hk).rank (mkCl c (.w j)) (pi2Port φ k c j) = 2 * k + 2 := by
  have hne_r : pi2Port φ k c j ≠ mkR 0 := by
    unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkR]
  have hne_p : ∀ p : PadV k, pi2Port φ k c j ≠ mkP p := fun p => by
    unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkP]
  have hne_cl : ∀ nd : ClauseNode, pi2Port φ k c j ≠ mkCl c nd := fun nd => by
    unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkCl]
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .w j)) (y := pi2Port φ k c j)
    (a := [mkCl c (.w (j + 1)), mkCl c (.w (j + 2))] ++ pP0 φ k) (b := pP1 φ k ++ [mkCl c .d])
    (by simp [pi2RealCore, List.append_assoc]) hne_r hne_p
    (by simp [hne_cl, not_mem_pP0 hne_p])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; dsimp only [mkCl]; omega

private theorem pi2_rk_w_d (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (pi2Profile φ hk).rank (mkCl c (.w j)) (mkCl c .d) = 3 * k + 2 := by
  have hne_port : mkCl (φ := φ) (k := k) c .d ≠ pi2Port φ k c j := by
    unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkCl]
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inr (c, .w j)) (y := mkCl c .d)
    (a := [mkCl c (.w (j + 1)), mkCl c (.w (j + 2))] ++ pP0 φ k ++ [pi2Port φ k c j] ++ pP1 φ k) (b := [])
    (by simp [pi2RealCore, List.append_assoc]) (by simp [mkCl, mkReal, mkR]) (fun _ h => by cases h)
    (by simp [mkCl, mkReal, hne_port, not_mem_pP0 (z := mkCl c .d) (fun _ h => by cases h),
      not_mem_pP1 (z := mkCl c .d) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkCl] at *; omega

private theorem pi2_real_partner_in_core_or_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (r : QRealV φ) :
    μ.val (mkReal r) = mkReal r ∨
      (μ.val (mkReal r) ∈ pi2RealCore φ k r ∧ ∀ p : PadV k, μ.val (mkReal r) ≠ mkP p) := by
  have hpad := pi2_pad_containment φ hk hμ
  have hrc := pi2_r_containment φ hk hμ
  have hnp : ∀ p : PadV k, μ.val (mkReal r) ≠ mkP p := fun p heq => by
    obtain ⟨q, _, hq⟩ := hpad p
    have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1; cases h1
  have hnr : ∀ i : Fin 4, μ.val (mkReal r) ≠ mkR i := fun i heq => by
    obtain ⟨j, hj⟩ := hrc i
    have h1 := congrArg μ.val heq; rw [μ.property, hj] at h1; cases h1
  rcases hμ.1 (mkReal r) with hself | hadj
  · exact Or.inl hself
  · right; refine ⟨?_, hnp⟩
    have hm : μ.val (mkReal r) ∈ pi2Pref φ hk (mkReal r) := hadj
    simp only [pi2Pref, List.mem_append, List.mem_singleton] at hm
    rcases hm with ((((h0 | hpb) | hcore) | h1) | hp2')
    · exact absurd h0 (hnr 0)
    · exact absurd hpb (not_mem_pPb hnp)
    · exact hcore
    · exact absurd h1 (hnr 1)
    · obtain ⟨p, hp⟩ := mem_pP2'_isPad hp2'; exact absurd hp (hnp p)

private theorem pi2_real_self_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    2 * k + (pi2RealCore φ k r).length + 3 ≤ (pi2Profile φ hk).rank (mkReal r) (mkReal r) := by
  rw [pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pPb_length φ hk, pP2'_length φ hk]; omega

private theorem pi2_clause_rigidity (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (c : Fin φ.clauses.length) :
    ∃ jc : Fin 3, μ.val (mkCl c .d) = mkCl c (.w jc) ∧
      μ.val (mkCl c .b) = mkCl c .c ∧
      μ.val (mkCl c (.w (jc + 1))) = mkCl c (.w (jc + 2)) := by
  have hmem_core : ∀ (r : QRealV φ), μ.val (mkReal r) = mkReal r ∨
      (μ.val (mkReal r) ∈ pi2RealCore φ k r ∧ ∀ p : PadV k, μ.val (mkReal r) ≠ mkP p) :=
    pi2_real_partner_in_core_or_self φ hk hμ
  have hb_cases : μ.val (mkCl c .b) = mkCl c .b ∨ μ.val (mkCl c .b) = mkCl c .c ∨
      μ.val (mkCl c .b) = mkCl c .d := by
    rcases hmem_core (Sum.inr (c, .b)) with h | ⟨hm, hnp⟩
    · exact Or.inl h
    · simp only [pi2RealCore, List.mem_append, List.mem_singleton] at hm
      rcases hm with ((h | h) | h) | h
      · exact Or.inr (Or.inl h)
      · exact absurd h (not_mem_pP0 hnp)
      · exact Or.inr (Or.inr h)
      · exact absurd h (not_mem_pP1 hnp)
  have hc_cases : μ.val (mkCl c .c) = mkCl c .c ∨ μ.val (mkCl c .c) = mkCl c .d ∨
      μ.val (mkCl c .c) = mkCl c .b := by
    rcases hmem_core (Sum.inr (c, .c)) with h | ⟨hm, hnp⟩
    · exact Or.inl h
    · simp only [pi2RealCore, List.mem_append, List.mem_singleton] at hm
      rcases hm with ((h | h) | h) | h
      · exact Or.inr (Or.inl h)
      · exact absurd h (not_mem_pP0 hnp)
      · exact Or.inr (Or.inr h)
      · exact absurd h (not_mem_pP1 hnp)
  have hself_b : 4 * k + 1 ≤ (pi2Profile φ hk).rank (mkCl c .b) (mkCl c .b) := by
    have h := pi2_real_self_ge φ hk (Sum.inr (c, .b))
    simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkCl]; omega
  have hself_c : 4 * k + 1 ≤ (pi2Profile φ hk).rank (mkCl c .c) (mkCl c .c) := by
    have h := pi2_real_self_ge φ hk (Sum.inr (c, .c))
    simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkCl]; omega
  have hself_d : 4 * k + 4 ≤ (pi2Profile φ hk).rank (mkCl c .d) (mkCl c .d) := by
    have h := pi2_real_self_ge φ hk (Sum.inr (c, .d))
    simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkCl]; omega
  have hbc : μ.val (mkCl c .b) = mkCl c .c := by
    rcases hb_cases with hbb | hbc | hbd
    · exfalso; rcases hc_cases with hcc | hcd | hcb
      · exact hμ.2 (mkCl c .b) (mkCl c .c) ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
          by rw [hbb]; simp [mkCl, mkReal],
          by rw [hbb, pi2_rk_b_c φ hk]; omega, by rw [hcc, pi2_rk_c_b φ hk]; omega⟩
      · have hdc : μ.val (mkCl c .d) = mkCl c .c := by
          have := congrArg μ.val hcd; rw [μ.property] at this; exact this.symm
        exact hμ.2 (mkCl c .b) (mkCl c .d) ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
          by rw [hbb]; simp [mkCl, mkReal],
          by rw [hbb, pi2_rk_b_d φ hk]; omega, by rw [hdc, pi2_rk_d_b φ hk, pi2_rk_d_c φ hk]; omega⟩
      · have := congrArg μ.val hcb; rw [μ.property, hbb] at this; simp [mkCl, mkReal] at this
    · exact hbc
    · exfalso
      have hcc : μ.val (mkCl c .c) = mkCl c .c := by
        rcases hc_cases with h | hcd | hcb
        · exact h
        · have := congrArg μ.val hbd; rw [μ.property] at this
          have := congrArg μ.val hcd; rw [μ.property] at this
          have h1 : mkCl (φ := φ) (k := k) c .b = mkCl c .c := by
            have hd1 : μ.val (mkCl c .d) = mkCl c .b := by
              have := congrArg μ.val hbd; rw [μ.property] at this; exact this.symm
            have hd2 : μ.val (mkCl c .d) = mkCl c .c := by
              have := congrArg μ.val hcd; rw [μ.property] at this; exact this.symm
            exact hd1.symm.trans hd2
          simp [mkCl, mkReal] at h1
        · have := congrArg μ.val hcb; rw [μ.property, hbd] at this; simp [mkCl, mkReal] at this
      exact hμ.2 (mkCl c .b) (mkCl c .c) ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
        by rw [hbd]; simp [mkCl, mkReal],
        by rw [hbd, pi2_rk_b_c φ hk, pi2_rk_b_d φ hk]; omega, by rw [hcc, pi2_rk_c_b φ hk]; omega⟩
  have hcb : μ.val (mkCl c .c) = mkCl c .b := by
    have := congrArg μ.val hbc; rw [μ.property] at this; exact this.symm
  have hd_w : ∃ jc : Fin 3, μ.val (mkCl c .d) = mkCl c (.w jc) := by
    rcases hmem_core (Sum.inr (c, .d)) with hdd | ⟨hm, hnp⟩
    · exfalso
      exact hμ.2 (mkCl c .c) (mkCl c .d) ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
        by rw [hcb]; simp [mkCl, mkReal],
        by rw [hcb, pi2_rk_c_d φ hk, pi2_rk_c_b φ hk]; omega,
        by dsimp only [mkCl] at hdd ⊢; rw [hdd, pi2_rk_d_c φ hk]; dsimp only [mkCl] at hself_d; omega⟩
    · simp only [pi2RealCore, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (((((h0 | h1 | h2) | hp0) | hdb) | hp1) | hdc)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exfalso; have := congrArg μ.val hdb; rw [μ.property, hbc] at this; simp [mkCl, mkReal] at this
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exfalso; have := congrArg μ.val hdc; rw [μ.property, hcb] at this; simp [mkCl, mkReal] at this
  obtain ⟨jc, hdjc⟩ := hd_w
  have hwjc : μ.val (mkCl c (.w jc)) = mkCl c .d := by
    have := congrArg μ.val hdjc; rw [μ.property] at this; exact this.symm
  have hother : μ.val (mkCl c (.w (jc + 1))) = mkCl c (.w (jc + 2)) := by
    by_contra hne
    have hge_of : ∀ (j : Fin 3), j ≠ jc → μ.val (mkCl c (.w j)) ≠ mkCl c (.w (jc + 1)) →
        μ.val (mkCl c (.w j)) ≠ mkCl c (.w (jc + 2)) →
        2 * k + 2 ≤ (pi2Profile φ hk).rank (mkCl c (.w j)) (μ.val (mkCl c (.w j))) := by
      intro j hj h1 h2
      rcases hmem_core (Sum.inr (c, .w j)) with hself | ⟨hm, hnp⟩
      · have hs := pi2_real_self_ge φ hk (Sum.inr (c, .w j))
        simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
          pP0_length φ hk, pP1_length φ hk] at hs; dsimp only [mkCl] at *; rw [hself]; omega
      · simp only [pi2RealCore, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with ((((hw1 | hw2) | hp0) | hport) | hp1) | hwd
        · exfalso
          rcases fin3_exhaustive jc (j + 1) with he | he | he
          · have := congrArg μ.val hw1; rw [μ.property, he, hwjc] at this; simp [mkCl, mkReal] at this
          · exact h1 (by rw [hw1, he])
          · exact h2 (by rw [hw1, he])
        · exfalso
          rcases fin3_exhaustive jc (j + 2) with he | he | he
          · have := congrArg μ.val hw2; rw [μ.property, he, hwjc] at this; simp [mkCl, mkReal] at this
          · exact h1 (by rw [hw2, he])
          · exact h2 (by rw [hw2, he])
        · exact absurd hp0 (not_mem_pP0 hnp)
        · rw [hport, pi2_rk_w_port φ hk]
        · exact absurd hp1 (not_mem_pP1 hnp)
        · exfalso; have := congrArg μ.val hwd; rw [μ.property, hdjc] at this
          exact hj (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj this))))).2)
    have h1ne1 : μ.val (mkCl c (.w (jc + 1))) ≠ mkCl c (.w (jc + 1)) ∨
        2 * k + 2 ≤ (pi2Profile φ hk).rank (mkCl c (.w (jc + 1))) (μ.val (mkCl c (.w (jc + 1)))) := by
      by_cases h : μ.val (mkCl c (.w (jc + 1))) = mkCl c (.w (jc + 1))
      · right; rw [h]; have hs := pi2_real_self_ge φ hk (Sum.inr (c, .w (jc + 1)))
        simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
          pP0_length φ hk, pP1_length φ hk] at hs; dsimp only [mkCl] at *; omega
      · exact Or.inl h
    have hr1 : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkCl c (.w (jc + 1))) (μ.val (mkCl c (.w (jc + 1)))) := by
      rcases h1ne1 with hne1 | hr
      · exact hge_of (jc + 1) fin3_other_ne.1 hne1 hne
      · exact hr
    have hne' : μ.val (mkCl c (.w (jc + 2))) ≠ mkCl c (.w (jc + 1)) := fun h =>
      hne (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm)
    have hr2 : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkCl c (.w (jc + 2))) (μ.val (mkCl c (.w (jc + 2)))) := by
      by_cases h : μ.val (mkCl c (.w (jc + 2))) = mkCl c (.w (jc + 2))
      · rw [h]; have hs := pi2_real_self_ge φ hk (Sum.inr (c, .w (jc + 2)))
        simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
          pP0_length φ hk, pP1_length φ hk] at hs; dsimp only [mkCl] at *; omega
      · exact hge_of (jc + 2) fin3_other_ne.2.1 hne' h
    have h12 : (jc + 1 : Fin 3) + 1 = jc + 2 := by fin_cases jc <;> decide
    have h21 : (jc + 2 : Fin 3) + 2 = jc + 1 := by fin_cases jc <;> decide
    have hadj : (pi2Graph φ hk).Adj (mkCl c (.w (jc + 1))) (mkCl c (.w (jc + 2))) := by
      rw [← h12]; simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl]
    exact hμ.2 (mkCl c (.w (jc + 1))) (mkCl c (.w (jc + 2))) ⟨hadj, hne,
      by rw [← h12, pi2_rk_w_w1 φ hk]; omega, by rw [← h21, pi2_rk_w_w2 φ hk]; omega⟩
  exact ⟨jc, hdjc, hbc, hother⟩
private theorem pi2_w_ne_port (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    μ.val (mkCl c (.w j)) ≠ pi2Port φ k c j := by
  obtain ⟨jc, hdjc, _, hother⟩ := pi2_clause_rigidity φ hk hμ c
  have hne_cl : ∀ (j' : Fin 3) (nd : ClauseNode),
      mkCl (φ := φ) (k := k) c nd ≠ pi2Port φ k c j' := fun j' nd => by
    unfold pi2Port; split <;> (try cases ‹Bool›) <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal, mkCl]
  rcases fin3_exhaustive jc j with h | h | h
  · rw [h]; have hw : μ.val (mkCl c (.w jc)) = mkCl c .d := by
      have := congrArg μ.val hdjc; rw [μ.property] at this; exact this.symm
    rw [hw]; exact hne_cl jc .d
  · rw [h, hother]; exact hne_cl (jc + 1) (.w (jc + 2))
  · rw [h]; have hw2 : μ.val (mkCl c (.w (jc + 2))) = mkCl c (.w (jc + 1)) := by
      have := congrArg μ.val hother; rw [μ.property] at this; exact this.symm
    rw [hw2]; exact hne_cl (jc + 2) (.w (jc + 1))

private theorem pi2_lit_partner_pp_or_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (v : Fin φ.numX) (pol : Bool) :
    μ.val (mkLit v pol) = mkPp v ∨ μ.val (mkLit v pol) = mkLit v pol := by
  have hpad := pi2_pad_containment φ hk hμ
  have hnp : ∀ p : PadV k, μ.val (mkLit v pol) ≠ mkP p := fun p heq => by
    obtain ⟨q, _, hq⟩ := hpad p
    have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1
    cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkP] at h1
  rcases hμ.1 (mkLit v pol) with hself | hadj
  · exact Or.inr hself
  · have hm : μ.val (mkLit v pol) ∈ pi2Pref φ hk (mkLit v pol) := hadj
    have hcases : μ.val (mkLit v pol) = mkPp v ∨ μ.val (mkLit v pol) ∈ pP0 φ k ∨
        μ.val (mkLit v pol) ∈ xOccW φ k v pol ∨ μ.val (mkLit v pol) ∈ pP1 φ k ∨
        μ.val (mkLit v pol) ∈ pP2 φ k := by
      cases pol <;> simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2Pref,
        List.mem_append, List.mem_singleton] at hm ⊢ <;> tauto
    rcases hcases with hpp | hp0 | hx | hp1 | hp2
    · exact Or.inl hpp
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exfalso
      obtain ⟨c, j, hlit, heq⟩ := mem_xOccW_iff.mp hx
      have hport : pi2Port φ k c j = mkLit v pol := pi2Port_eq_mkLit_iff.mpr hlit
      have h1 := congrArg μ.val heq; rw [μ.property] at h1
      exact pi2_w_ne_port φ hk hμ c j (h1.symm.trans hport.symm)
    · exact absurd hp1 (not_mem_pP1 hnp)
    · obtain ⟨p, hp⟩ := mem_pP2_isPad hp2; exact absurd hp (hnp p)

private theorem pi2_pin_rigidity (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (v : Fin φ.numX) :
    (μ.val (mkPp v) = mkPt v ∧ μ.val (mkPf v) = mkPf v) ∨
      (μ.val (mkPp v) = mkPf v ∧ μ.val (mkPt v) = mkPt v) := by
  have hpad := pi2_pad_containment φ hk hμ
  have hnp : ∀ p : PadV k, μ.val (mkPp v) ≠ mkP p := fun p heq => by
    obtain ⟨q, _, hq⟩ := hpad p
    have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1; cases h1
  have hpp : μ.val (mkPp v) = mkPt v ∨ μ.val (mkPp v) = mkPf v := by
    rcases hμ.1 (mkPp v) with hself | hadj
    · exfalso
      have htself : μ.val (mkPt v) = mkPt v := by
        rcases pi2_lit_partner_pp_or_self φ hk hμ v true with h | h
        · exfalso; have := congrArg μ.val h; rw [μ.property, hself] at this; simp [mkLit, mkPt, mkPp, mkPin] at this
        · simpa [mkLit] using h
      have hge := pi2_rk_lit_self_ge φ hk v true
      simp only [mkLit, ↓reduceIte] at hge
      exact hμ.2 (mkPp v) (mkPt v) ⟨by simp [pi2Graph, listGraph, pi2Pref],
        by rw [hself]; simp [mkPp, mkPt, mkPin],
        by rw [hself, pi2_rk_pp_pt φ hk, pi2_rk_pp_self φ hk]; omega,
        by rw [htself]; have := pi2_rk_lit_pp φ hk v true; simp only [mkLit, ↓reduceIte] at this; omega⟩
    · have hm : μ.val (mkPp v) ∈ pi2Pref φ hk (mkPp v) := hadj
      simp only [pi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | hp
      · exact Or.inl h
      · exact Or.inr h
      · obtain ⟨p, hp'⟩ := (mem_pPads_iff φ k _).mp hp; exact absurd hp' (hnp p)
  rcases hpp with ht | hf
  · left; refine ⟨ht, ?_⟩
    rcases pi2_lit_partner_pp_or_self φ hk hμ v false with h | h
    · exfalso; have := congrArg μ.val h; rw [μ.property, ht] at this
      simp [mkLit, mkPt, mkPf, mkPin] at this
    · simpa [mkLit] using h
  · right; refine ⟨hf, ?_⟩
    rcases pi2_lit_partner_pp_or_self φ hk hμ v true with h | h
    · exfalso; have := congrArg μ.val h; rw [μ.property, hf] at this
      simp [mkLit, mkPt, mkPf, mkPin] at this
    · simpa [mkLit] using h

-- Section 5: Soundness of `k`-stable matchings and negative direction

private theorem pi2_rk_yu_yv_same (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (pi2Profile φ hk).rank (mkYU v i) (mkYV v i) = k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, true⟩) (y := mkYV v i)
    (a := [])
    (b := pP0 φ k ++ yOccW φ k ⟨v, i, true⟩ ++ pP1 φ k ++ [mkYV v (cycPrev (two_le_yVarLen φ v) i)])
    (by simp [pi2RealCore, mkYV, List.append_assoc]) (by simp [mkYV, mkReal, mkR])
    (fun _ h => by cases h) (by simp)
  simp only [List.length_nil] at h; dsimp only [mkYU, mkYV] at *; omega

private theorem pi2_rk_yu_w (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) (c : Fin φ.clauses.length) (j : Fin 3)
    (hocc : yOccOf φ ⟨v, i, true⟩ = some (c, j)) :
    (pi2Profile φ hk).rank (mkYU v i) (mkCl c (.w j)) = 2 * k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, true⟩) (y := mkCl c (.w j))
    (a := [mkYV v i] ++ pP0 φ k)
    (b := pP1 φ k ++ [mkYV v (cycPrev (two_le_yVarLen φ v) i)])
    (by simp [pi2RealCore, yOccW, hocc, mkYV, List.append_assoc]) (by simp [mkCl, mkReal, mkR])
    (fun _ h => by cases h)
    (by simp [mkCl, mkYV, mkReal, not_mem_pP0 (z := mkCl c (.w j)) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h
  dsimp only [mkYU, mkCl] at *; omega

private theorem pi2_rk_yu_yv_prev (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (pi2Profile φ hk).rank (mkYU v i) (mkYV v (cycPrev (two_le_yVarLen φ v) i)) =
      3 * k + (yOccW φ k ⟨v, i, true⟩).length := by
  have hne_i : mkYV (φ := φ) (k := k) v (cycPrev (two_le_yVarLen φ v) i) ≠ mkYV v i := fun h =>
    cycPrev_ne (two_le_yVarLen φ v) i
      (by simp only [mkYV, mkReal, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq] at h; exact h.2.1)
  have hnot_occ : mkYV (φ := φ) (k := k) v (cycPrev (two_le_yVarLen φ v) i) ∉
      yOccW φ k ⟨v, i, true⟩ := by
    intro hm; obtain ⟨_, _, _, heq⟩ := mem_yOccW_iff.mp hm; simp [mkYV, mkCl, mkReal] at heq
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, true⟩)
    (y := mkYV v (cycPrev (two_le_yVarLen φ v) i))
    (a := [mkYV v i] ++ pP0 φ k ++ yOccW φ k ⟨v, i, true⟩ ++ pP1 φ k) (b := [])
    (by simp [pi2RealCore, mkYV, List.append_assoc]) (by simp [mkYV, mkReal, mkR])
    (fun _ h => by cases h)
    (by simp [hne_i, hnot_occ,
      not_mem_pP0 (z := mkYV v (cycPrev (two_le_yVarLen φ v) i)) (fun _ h => by cases h),
      not_mem_pP1 (z := mkYV v (cycPrev (two_le_yVarLen φ v) i)) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h
  dsimp only [mkYU, mkYV] at *; omega

private theorem pi2_rk_yv_yu_next (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (pi2Profile φ hk).rank (mkYV v i) (mkYU v (cycNext (two_le_yVarLen φ v) i)) = k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, false⟩)
    (y := mkYU v (cycNext (two_le_yVarLen φ v) i))
    (a := [])
    (b := pP0 φ k ++ yOccW φ k ⟨v, i, false⟩ ++ pP1 φ k ++ [mkYU v i])
    (by simp [pi2RealCore, mkYU, List.append_assoc]) (by simp [mkYU, mkReal, mkR])
    (fun _ h => by cases h) (by simp)
  simp only [List.length_nil] at h; dsimp only [mkYU, mkYV] at *; omega

private theorem pi2_rk_yv_w (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) (c : Fin φ.clauses.length) (j : Fin 3)
    (hocc : yOccOf φ ⟨v, i, false⟩ = some (c, j)) :
    (pi2Profile φ hk).rank (mkYV v i) (mkCl c (.w j)) = 2 * k + 1 := by
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, false⟩) (y := mkCl c (.w j))
    (a := [mkYU v (cycNext (two_le_yVarLen φ v) i)] ++ pP0 φ k) (b := pP1 φ k ++ [mkYU v i])
    (by simp [pi2RealCore, yOccW, hocc, mkYU, List.append_assoc]) (by simp [mkCl, mkReal, mkR])
    (fun _ h => by cases h)
    (by simp [mkCl, mkYU, mkReal, not_mem_pP0 (z := mkCl c (.w j)) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h
  dsimp only [mkYV, mkCl] at *; omega

private theorem pi2_rk_yv_yu_same (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numY) (i : Fin (yVarLen φ v)) :
    (pi2Profile φ hk).rank (mkYV v i) (mkYU v i) =
      3 * k + (yOccW φ k ⟨v, i, false⟩).length := by
  have hne_i : mkYU (φ := φ) (k := k) v i ≠ mkYU v (cycNext (two_le_yVarLen φ v) i) := fun h =>
    cycNext_ne (two_le_yVarLen φ v) i
      (by simp only [mkYU, mkReal, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq] at h; exact h.2.1.symm)
  have hnot_occ : mkYU (φ := φ) (k := k) v i ∉ yOccW φ k ⟨v, i, false⟩ := by
    intro hm; obtain ⟨_, _, _, heq⟩ := mem_yOccW_iff.mp hm; simp [mkYU, mkCl, mkReal] at heq
  have h := pi2_real_core_eq_of_split φ hk (r := Sum.inl ⟨v, i, false⟩) (y := mkYU v i)
    (a := [mkYU v (cycNext (two_le_yVarLen φ v) i)] ++ pP0 φ k ++ yOccW φ k ⟨v, i, false⟩ ++ pP1 φ k)
    (b := [])
    (by simp [pi2RealCore, mkYU, List.append_assoc]) (by simp [mkYU, mkReal, mkR])
    (fun _ h => by cases h)
    (by simp [hne_i, hnot_occ, not_mem_pP0 (z := mkYU v i) (fun _ h => by cases h),
      not_mem_pP1 (z := mkYU v i) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h
  dsimp only [mkYU, mkYV] at *; omega

private theorem yOccW_length_le_one (φ : QFormula) (k : ℕ) (x : YVarV φ) :
    (yOccW φ k x).length ≤ 1 := by
  unfold yOccW; cases yOccOf φ x <;> simp

private theorem pi2_yvar_rigidity (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hμ : IsKStable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ)
    (v : Fin φ.numY) :
    (∀ i : Fin (yVarLen φ v), μ.val (mkYU v i) = mkYV v i) ∨
      (∀ i : Fin (yVarLen φ v), μ.val (mkYU v i) = mkYV v (cycPrev (two_le_yVarLen φ v) i)) := by
  have hm := two_le_yVarLen φ v
  have hu_cases : ∀ i : Fin (yVarLen φ v),
      μ.val (mkYU v i) = mkYU v i ∨ μ.val (mkYU v i) = mkYV v i ∨
        μ.val (mkYU v i) = mkYV v (cycPrev hm i) := by
    intro i
    rcases pi2_real_partner_in_core_or_self φ hk hμ (Sum.inl ⟨v, i, true⟩) with hself | ⟨hmem, hnp⟩
    · exact Or.inl hself
    · simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | hp0 | hocc | hp1 | h2
      · exact Or.inr (Or.inl h1)
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exfalso
        obtain ⟨c, j, ho, heq⟩ := mem_yOccW_iff.mp hocc
        have hport : pi2Port φ k c j = mkYU v i := pi2Port_eq_mkReal_y_iff.mpr ho
        have h1 := congrArg μ.val heq; rw [μ.property] at h1
        exact pi2_w_ne_port φ hk hμ c j (h1.symm.trans hport.symm)
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exact Or.inr (Or.inr h2)
  have hv_cases : ∀ i : Fin (yVarLen φ v),
      μ.val (mkYV v i) = mkYV v i ∨ μ.val (mkYV v i) = mkYU v (cycNext hm i) ∨
        μ.val (mkYV v i) = mkYU v i := by
    intro i
    rcases pi2_real_partner_in_core_or_self φ hk hμ (Sum.inl ⟨v, i, false⟩) with hself | ⟨hmem, hnp⟩
    · exact Or.inl hself
    · simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | hp0 | hocc | hp1 | h2
      · exact Or.inr (Or.inl h1)
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exfalso
        obtain ⟨c, j, ho, heq⟩ := mem_yOccW_iff.mp hocc
        have hport : pi2Port φ k c j = mkYV v i := pi2Port_eq_mkReal_y_iff.mpr ho
        have h1 := congrArg μ.val heq; rw [μ.property] at h1
        exact pi2_w_ne_port φ hk hμ c j (h1.symm.trans hport.symm)
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exact Or.inr (Or.inr h2)
  have hu_self_ge : ∀ i, 4 * k + 3 ≤ (pi2Profile φ hk).rank (mkYU v i) (mkYU v i) := fun i => by
    have h := pi2_real_self_ge φ hk (Sum.inl ⟨v, i, true⟩)
    simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkYU]; omega
  have hv_self_ge : ∀ i, 4 * k + 3 ≤ (pi2Profile φ hk).rank (mkYV v i) (mkYV v i) := fun i => by
    have h := pi2_real_self_ge φ hk (Sum.inl ⟨v, i, false⟩)
    simp only [pi2RealCore, List.length_append, List.length_cons, List.length_nil,
      pP0_length φ hk, pP1_length φ hk] at h; dsimp only [mkYV]; omega
  have hu_not_self : ∀ i, μ.val (mkYU v i) ≠ mkYU v i := fun i hself => by
    have hv_ge : 3 * k ≤ (pi2Profile φ hk).rank (mkYV v (cycPrev hm i)) (μ.val (mkYV v (cycPrev hm i))) := by
      rcases hv_cases (cycPrev hm i) with hs | hn | he
      · rw [hs]; have := hv_self_ge (cycPrev hm i); omega
      · exfalso; rw [cycNext_cycPrev] at hn
        have := congrArg μ.val hn; rw [μ.property, hself] at this
        simp [mkYU, mkYV, mkReal] at this
      · rw [he, pi2_rk_yv_yu_same φ hk]; omega
    have hru := pi2_rk_yu_yv_prev φ hk v i
    have hlen := yOccW_length_le_one φ k ⟨v, i, true⟩
    have hrv := pi2_rk_yv_yu_next φ hk v (cycPrev hm i)
    rw [cycNext_cycPrev] at hrv
    have hadj : (pi2Graph φ hk).Adj (mkYU v i) (mkYV v (cycPrev hm i)) := by
      simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkYU, mkYV]
    exact hμ.2 (mkYU v i) (mkYV v (cycPrev hm i)) ⟨hadj, by rw [hself]; simp [mkYU, mkYV, mkReal],
      by rw [hself]; have := hu_self_ge i; omega, by omega⟩
  have hu_bin : ∀ i, μ.val (mkYU v i) = mkYV v i ∨ μ.val (mkYU v i) = mkYV v (cycPrev hm i) :=
    fun i => (hu_cases i).resolve_left (hu_not_self i)
  have hstep_same : ∀ i, μ.val (mkYU v i) = mkYV v i →
      μ.val (mkYU v (cycNext hm i)) = mkYV v (cycNext hm i) := by
    intro i hi
    rcases hu_bin (cycNext hm i) with h | h
    · exact h
    · exfalso; rw [cycPrev_cycNext] at h
      have h1 : μ.val (mkYV v i) = mkYU v i := by
        have := congrArg μ.val hi; rw [μ.property] at this; exact this.symm
      have h2 : μ.val (mkYV v i) = mkYU v (cycNext hm i) := by
        have := congrArg μ.val h; rw [μ.property] at this; exact this.symm
      have heq := h1.symm.trans h2
      simp only [mkYU, mkReal, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq] at heq
      exact cycNext_ne hm i heq.2.1.symm
  have hsame_all : ∀ i₀, μ.val (mkYU v i₀) = mkYV v i₀ → ∀ i, μ.val (mkYU v i) = mkYV v i := by
    intro i₀ hi₀ i
    have hcyc : ∀ t : ℕ, μ.val (mkYU v (cycAdd hm i₀ t)) = mkYV v (cycAdd hm i₀ t) := by
      intro t; induction t with
      | zero => simpa [cycAdd] using hi₀
      | succ t ih => simpa [cycAdd] using hstep_same _ ih
    let t := (i.val + yVarLen φ v - i₀.val) % yVarLen φ v
    have ht : cycAdd hm i₀ t = i := by
      apply Fin.ext; rw [cycAdd_val]
      have hi := i.isLt; have hi0 := i₀.isLt
      simp only [t, Nat.add_mod_mod]
      rw [show i₀.val + (i.val + yVarLen φ v - i₀.val) = i.val + yVarLen φ v by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [← ht]; exact hcyc t
  let i0 : Fin (yVarLen φ v) := ⟨0, by omega⟩
  rcases hu_bin i0 with h0 | h0
  · exact Or.inl (hsame_all i0 h0)
  · right; intro i
    rcases hu_bin i with hi | hi
    · exfalso
      have heq := (hsame_all i hi i0).symm.trans h0
      simp only [mkYV, mkReal, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
        Prod.mk.injEq] at heq
      exact cycPrev_ne hm i0 heq.2.1.symm
    · exact hi

/-- Soundness of `k`-stable matchings: in any `k`-stable matching (`k ≥ 2`), every `p_v` matches
`t_v` or `f_v`, and there exists `y` such that `(x, y)` satisfies `φ`, where `x v := (μ(p_v) = t_v)`. -/
theorem pi2_isKStable_sound (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Pi2V φ k)}
    (hμ : IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ) :
    (∀ v : Fin φ.numX, μ.val (mkPp v) = mkPt v ∨ μ.val (mkPp v) = mkPf v) ∧
      ∃ y : Fin φ.numY → Bool,
        φ.Holds (fun v => decide (μ.val (mkPp v) = mkPt v)) y := by
  have hk1 : 1 ≤ k := by omega
  have hpin := pi2_pin_rigidity φ hk1 hμ
  refine ⟨fun v => (hpin v).imp And.left And.left, ?_⟩
  let ax : Fin φ.numX → Bool := fun v => decide (μ.val (mkPp v) = mkPt v)
  let ay : Fin φ.numY → Bool := fun v =>
    decide (μ.val (mkYU v ⟨0, by have := two_le_yVarLen φ v; omega⟩) =
      mkYV v ⟨0, by have := two_le_yVarLen φ v; omega⟩)
  refine ⟨ay, fun c => ?_⟩
  obtain ⟨jc, hdjc, _, _⟩ := pi2_clause_rigidity φ hk1 hμ c
  have hwjc : μ.val (mkCl c (.w jc)) = mkCl c .d := by
    have := congrArg μ.val hdjc; rw [μ.property] at this; exact this.symm
  refine ⟨jc, ?_⟩
  cases hlit : φ.clauses[c] jc with
  | mk var pol =>
    cases var with
    | inl vx =>
      by_contra hne
      have hsingle : μ.val (mkLit vx pol) = mkLit vx pol := by
        rcases hpin vx with ⟨ht, hf⟩ | ⟨hf, ht⟩
        · have hpf : pol = false := by cases pol <;> simp_all
          subst hpf; simpa [mkLit] using hf
        · have hne_tf : μ.val (mkPp vx) ≠ mkPt vx := by rw [hf]; simp [mkPf, mkPt, mkPin]
          have hpt : pol = true := by cases pol <;> simp_all
          subst hpt; simpa [mkLit] using ht
      have hport : pi2Port φ k c jc = mkLit vx pol := pi2Port_eq_mkLit_iff.mpr hlit
      have hadj : (pi2Graph φ hk1).Adj (mkCl c (.w jc)) (mkLit vx pol) := by
        rw [← hport]; simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl]
      have hgap := pi2_rk_lit_w_self_gap φ hk1 vx pol c jc hlit
      exact hμ.2 (mkCl c (.w jc)) (mkLit vx pol) ⟨hadj,
        by rw [hwjc]; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal],
        by rw [hwjc, ← hport, pi2_rk_w_port φ hk1, pi2_rk_w_d φ hk1]; omega,
        by rw [hsingle]; omega⟩
    | inr vy =>
      by_contra hne
      have hyrig := pi2_yvar_rigidity φ hk1 hμ vy
      have hm := two_le_yVarLen φ vy
      let i0 : Fin (yVarLen φ vy) := ⟨0, by omega⟩
      have hne_i0 : mkYV (φ := φ) (k := k) vy (cycPrev hm i0) ≠ mkYV vy i0 := fun h =>
        cycPrev_ne hm i0
          (by simp only [mkYV, mkReal, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
            Prod.mk.injEq] at h; exact h.2.1)
      have hocc := yOccOf_yPortOf φ c jc vy pol hlit
      let i := (yPortOf φ c jc vy pol hlit).2.1
      have hport_eq : pi2Port φ k c jc = mkReal (Sum.inl (yPortOf φ c jc vy pol hlit)) :=
        pi2Port_eq_mkReal_y_iff.mpr hocc
      cases pol
      · have hay : ay vy = true := by cases h : ay vy <;> simp_all
        have h_all : ∀ i', μ.val (mkYU vy i') = mkYV vy i' := by
          rcases hyrig with h | h
          · exact h
          · exfalso; have h1 := h i0; simp only [ay] at hay
            exact hne_i0 (h1.symm.trans (of_decide_eq_true hay))
        have hpart : μ.val (mkYV vy i) = mkYU vy i := by
          have := congrArg μ.val (h_all i); rw [μ.property] at this; exact this.symm
        have hocc' : yOccOf φ ⟨vy, i, false⟩ = some (c, jc) := by simpa [yPortOf, i] using hocc
        have hport_v : pi2Port φ k c jc = mkYV vy i := by
          rw [hport_eq]; simp [yPortOf, mkYV, i]
        have hadj : (pi2Graph φ hk1).Adj (mkCl c (.w jc)) (mkYV vy i) := by
          rw [← hport_v]; simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl]
        exact hμ.2 (mkCl c (.w jc)) (mkYV vy i) ⟨hadj,
          by rw [hwjc]; simp [mkCl, mkYV, mkReal],
          by rw [hwjc, ← hport_v, pi2_rk_w_port φ hk1, pi2_rk_w_d φ hk1]; omega,
          by rw [hpart, pi2_rk_yv_w φ hk1 vy i c jc hocc', pi2_rk_yv_yu_same φ hk1 vy i]
             simp [yOccW, hocc']; omega⟩
      · have hay : ay vy = false := by cases h : ay vy <;> simp_all
        have h_all : ∀ i', μ.val (mkYU vy i') = mkYV vy (cycPrev hm i') := by
          rcases hyrig with h | h
          · exfalso; have h1 := h i0; simp only [ay] at hay
            exact (of_decide_eq_false hay) h1
          · exact h
        have hpart : μ.val (mkYU vy i) = mkYV vy (cycPrev hm i) := h_all i
        have hocc' : yOccOf φ ⟨vy, i, true⟩ = some (c, jc) := by simpa [yPortOf, i] using hocc
        have hport_u : pi2Port φ k c jc = mkYU vy i := by
          rw [hport_eq]; simp [yPortOf, mkYU, i]
        have hadj : (pi2Graph φ hk1).Adj (mkCl c (.w jc)) (mkYU vy i) := by
          rw [← hport_u]; simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl]
        exact hμ.2 (mkCl c (.w jc)) (mkYU vy i) ⟨hadj,
          by rw [hwjc]; simp [mkCl, mkYU, mkReal],
          by rw [hwjc, ← hport_u, pi2_rk_w_port φ hk1, pi2_rk_w_d φ hk1]; omega,
          by rw [hpart, pi2_rk_yu_w φ hk1 vy i c jc hocc', pi2_rk_yu_yv_prev φ hk1 vy i]
             simp [yOccW, hocc']; omega⟩

private def pi2TrapFun (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) : Pi2V φ k → Pi2V φ k
  | Sum.inr (Sum.inr (Sum.inl (v, .p))) => mkLit v (a v)
  | Sum.inr (Sum.inr (Sum.inl (v, .t))) => if a v then mkPp v else mkPt v
  | Sum.inr (Sum.inr (Sum.inl (v, .f))) => if a v then mkPf v else mkPp v
  | x => x

private theorem pi2TrapFun_involutive (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) :
    Function.Involutive (pi2TrapFun φ k a) := by
  intro z
  rcases z with i | p | ⟨v, nd⟩ | r
  · rfl
  · rfl
  · cases nd <;> cases h : a v <;> simp [pi2TrapFun, mkLit, mkPp, mkPt, mkPf, mkPin, h]
  · rfl

private def pi2TrapStart (φ : QFormula) (k : ℕ) (a : Fin φ.numX → Bool) : Matching (Pi2V φ k) :=
  ⟨⟨pi2TrapFun φ k a, pi2TrapFun φ k a,
    pi2TrapFun_involutive φ k a, pi2TrapFun_involutive φ k a⟩,
   pi2TrapFun_involutive φ k a⟩

/-- If `¬ φ.ForallExists`, then `(pi2Graph φ _, pi2Profile φ _)` does not weakly `k`-converge
from every acceptable start (`k ≥ 2`). -/
theorem not_weakConverges_pi2_of_not_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    (hnot : ¬ φ.ForallExists) :
    ¬ WeakConverges (pi2Graph φ (k := k) (by omega)) (pi2Profile φ (k := k) (by omega)).rank k := by
  have hk1 : 1 ≤ k := by omega
  simp only [QFormula.ForallExists, not_forall, not_exists] at hnot
  obtain ⟨a, ha⟩ := hnot
  intro hwc
  have hacc : IsAcceptable (pi2Graph φ hk1) (pi2TrapStart φ k a) := by
    intro z
    rcases z with i | p | ⟨v, nd⟩ | r
    · exact Or.inl rfl
    · exact Or.inl rfl
    · cases nd
      · right; cases h : a v <;>
          simp [pi2TrapStart, pi2TrapFun, mkLit, mkPt, mkPf, mkPin, pi2Graph, listGraph, pi2Pref, h]
      · cases h : a v
        · exact Or.inl (by simp [pi2TrapStart, pi2TrapFun, mkPt, mkPin, h])
        · right; simp [pi2TrapStart, pi2TrapFun, mkPp, mkPin, h, pi2Graph, listGraph, pi2Pref]
      · cases h : a v
        · right; simp [pi2TrapStart, pi2TrapFun, mkPp, mkPin, h, pi2Graph, listGraph, pi2Pref]
        · exact Or.inl (by simp [pi2TrapStart, pi2TrapFun, mkPf, mkPin, h])
    · exact Or.inl rfl
  obtain ⟨μ', hreach, hstab⟩ := hwc (pi2TrapStart φ k a) hacc
  obtain ⟨_, y, hy⟩ := pi2_isKStable_sound φ hk hstab
  have hpin_eq : ∀ v : Fin φ.numX, μ'.val (mkPp v) = mkLit v (a v) := fun v =>
    pi2_pin_locked φ hk v (a v) hreach rfl
  have hax : (fun v => decide (μ'.val (mkPp v) = mkPt v)) = a := by
    funext v; rw [hpin_eq v]; cases h : a v <;> simp [mkLit, mkPt, mkPf, mkPin]
  rw [hax] at hy
  exact ha y hy

-- Section 6: Convergence from every acceptable start when `φ.ForallExists`

/-- Pad-locked invariant: matching is acceptable, every pad is matched to a distinct pad, and no
two pads `k`-block `μ`. -/
def PadsLocked (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (μ : Matching (Pi2V φ k)) : Prop :=
  IsAcceptable (pi2Graph φ hk) μ ∧
  (∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (mkP p) = mkP q) ∧
  (∀ p q : PadV k,
    ¬ IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkP p) (mkP q))

/-- Target state on `r₀..r₃` for clearing `QRealV`: `r₀, r₁` single and `r₂ ↔ r₃`. -/
def ResetReady {φ : QFormula} {k : ℕ} (μ : Matching (Pi2V φ k)) : Prop :=
  μ.val (mkR 0) = mkR 0 ∧ μ.val (mkR 1) = mkR 1 ∧ μ.val (mkR 2) = mkR 3

/-- Pin consistency with `x`: no `p_v` is locked to the opposite literal of `x v`. -/
def PinAgrees {φ : QFormula} {k : ℕ} (x : Fin φ.numX → Bool) (μ : Matching (Pi2V φ k)) : Prop :=
  ∀ v : Fin φ.numX, μ.val (mkPp v) ≠ mkLit v (!(x v))

private theorem blockingMove_apply_old_left {α : Type*} [DecidableEq α]
    (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hni : μ.val i ≠ i) :
    (blockingMove μ hij hneq).val (μ.val i) = μ.val i := by
  simp [blockingMove, blockingMoveFun, hni, hneq]

private theorem blockingMove_apply_old_right {α : Type*} [DecidableEq α]
    (μ : Matching α) {i j : α} (hij : i ≠ j) (hneq : μ.val i ≠ j)
    (hnj : μ.val j ≠ j) :
    (blockingMove μ hij hneq).val (μ.val j) = μ.val j := by
  have hni : μ.val j ≠ i := fun h => hneq (by rw [← h, μ.property])
  simp [blockingMove, blockingMoveFun, hni, hnj]

private theorem kStep_of_bp {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} {μ : Matching α}
    (hacc : IsAcceptable G μ) {i j : α} (hbp : IsKBlockingPair G rank k μ i j) :
    KBlockingStep G rank k μ (blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1) :=
  ⟨hacc, i, j, hbp, rfl⟩
private theorem blockingMove_preserves_pinAgrees {φ : QFormula} {k : ℕ} {x : Fin φ.numX → Bool}
    {μ : Matching (Pi2V φ k)} (hag : PinAgrees x μ)
    {i j : Pi2V φ k} (hne : i ≠ j) (hnm : μ.val i ≠ j)
    (hij : ∀ v : Fin φ.numX, i = mkPp v → j ≠ mkLit v (!(x v)))
    (hji : ∀ v : Fin φ.numX, j = mkPp v → i ≠ mkLit v (!(x v))) :
    PinAgrees x (blockingMove μ hne hnm) := by
  intro v
  by_cases hi : mkPp v = i
  · rw [hi, blockingMove_apply_left]; exact hij v hi.symm
  · by_cases hj : mkPp v = j
    · rw [hj, blockingMove_apply_right]; exact hji v hj.symm
    · by_cases hmi : mkPp v = μ.val i
      · rw [hmi, blockingMove_apply_old_left μ hne hnm (by rw [← hmi]; exact hi)]
        rw [← hmi]; cases h : x v <;> simp [mkLit, mkPp, mkPt, mkPf, mkPin]
      · by_cases hmj : mkPp v = μ.val j
        · rw [hmj, blockingMove_apply_old_right μ hne hnm (by rw [← hmj]; exact hj)]
          rw [← hmj]; cases h : x v <;> simp [mkLit, mkPp, mkPt, mkPf, mkPin]
        · rw [blockingMove_apply_other μ hne hnm hi hj hmi hmj]; exact hag v

private theorem pinAgrees_step {φ : QFormula} {k : ℕ} {hk : 1 ≤ k} {x : Fin φ.numX → Bool}
    {μ : Matching (Pi2V φ k)} (hag : PinAgrees x μ)
    {i j : Pi2V φ k} (hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ i j)
    (hij : ∀ v : Fin φ.numX, i = mkPp v → j ≠ mkLit v (!(x v)))
    (hji : ∀ v : Fin φ.numX, j = mkPp v → i ≠ mkLit v (!(x v))) :
    PinAgrees x (blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1) :=
  blockingMove_preserves_pinAgrees hag _ _ hij hji
private theorem pi2_kStep_preserves_pad_mate {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} {i j : Pi2V φ k}
    (hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ i j)
    {r : PadV k} (hr : μ.val (mkP r) = mkP (padMate r)) :
    (blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1).val (mkP r) = mkP (padMate r) := by
  have h1 : (pi2Profile φ hk).rank (mkP r) (μ.val (mkP r)) = 1 := by
    rw [hr]; exact pi2_pad_mate_rank φ hk r
  have h2 : (pi2Profile φ hk).rank (mkP (padMate r)) (μ.val (mkP (padMate r))) = 1 := by
    have hrm : μ.val (mkP (padMate r)) = mkP r := by rw [← hr, μ.property]
    rw [hrm]; simpa [padMate_padMate] using pi2_pad_mate_rank φ hk (padMate r)
  have hri : mkP r ≠ i := fun h => by
    have hpos := pi2_rank_pos φ hk hbp.1; have := hbp.2.2.1; rw [← h] at hpos this; rw [h1] at this; omega
  have hrj : mkP r ≠ j := fun h => by
    have hpos := pi2_rank_pos φ hk hbp.1.symm; have := hbp.2.2.2; rw [← h] at hpos this; rw [h1] at this; omega
  have hmi : mkP r ≠ μ.val i := fun h => by
    have hpos := pi2_rank_pos φ hk hbp.1
    have hi : i = mkP (padMate r) := by
      have := congrArg μ.val h; rw [μ.property, hr] at this; exact this.symm
    have := hbp.2.2.1; rw [hi] at hpos this; rw [h2] at this; omega
  have hmj : mkP r ≠ μ.val j := fun h => by
    have hpos := pi2_rank_pos φ hk hbp.1.symm
    have hj : j = mkP (padMate r) := by
      have := congrArg μ.val h; rw [μ.property, hr] at this; exact this.symm
    have := hbp.2.2.2; rw [hj] at hpos this; rw [h2] at this; omega
  rw [blockingMove_apply_other μ _ _ hri hrj hmi hmj, hr]

/-- Pad locking phase: from any acceptable start `μ₀` consistent with `x`, reach a `PadsLocked`
matching still consistent with `x`. -/
theorem pi2_stage1_pads (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ₀ : Matching (Pi2V φ k)} (hacc : IsAcceptable (pi2Graph φ hk) μ₀) (hag : PinAgrees x μ₀) :
    ∃ μ₁ : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀ μ₁ ∧
      PadsLocked φ hk μ₁ ∧ PinAgrees x μ₁ := by
  classical
  let G := pi2Graph φ hk
  let rank := (pi2Profile φ hk).rank
  let mSet : Matching (Pi2V φ k) → Finset (PadV k) := fun μ =>
    Finset.univ.filter fun p => μ.val (mkP p) = mkP (padMate p)
  have haux : ∀ (n : ℕ) (μ : Matching (Pi2V φ k)),
      Fintype.card (PadV k) - (mSet μ).card ≤ n → IsAcceptable G μ → PinAgrees x μ →
      ∃ μ₁, KReachable G rank k μ μ₁ ∧ PadsLocked φ hk μ₁ ∧ PinAgrees x μ₁ := by
    intro n
    induction n with
    | zero =>
      intro μ hle hacc' hag'
      have hall : ∀ p : PadV k, μ.val (mkP p) = mkP (padMate p) := fun p => by
        have hcard : (mSet μ).card = Fintype.card (PadV k) := by
          have := Finset.card_le_univ (mSet μ); omega
        have heq : mSet μ = Finset.univ := Finset.eq_univ_of_card _ hcard
        have hp : p ∈ mSet μ := heq ▸ Finset.mem_univ p
        exact (Finset.mem_filter.mp hp).2
      refine ⟨μ, Relation.ReflTransGen.refl, ⟨hacc', fun p => ⟨padMate p, padMate_ne p, hall p⟩,
        fun p q hbp => ?_⟩, hag'⟩
      have h1 : rank (mkP p) (μ.val (mkP p)) = 1 := by
        rw [hall p]; exact pi2_pad_mate_rank φ hk p
      have hpos : 1 ≤ rank (mkP p) (mkP q) := pi2_rank_pos φ hk hbp.1
      have := hbp.2.2.1; dsimp only [rank] at h1 hpos; omega
    | succ n ih =>
      intro μ hle hacc' hag'
      have hstep_inc : ∀ {μ' : Matching (Pi2V φ k)} (hsub : mSet μ ⊆ mSet μ') {p : PadV k}
          (hbp : IsKBlockingPair G rank k μ' (mkP p) (mkP (padMate p))),
          Fintype.card (PadV k) - (mSet (blockingMove μ' (G.ne_of_adj hbp.1) hbp.2.1)).card ≤ n := by
        intro μ' hsub p hbp
        let μ'' := blockingMove μ' (G.ne_of_adj hbp.1) hbp.2.1
        have hsub' : mSet μ' ⊆ mSet μ'' := fun r hr =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            pi2_kStep_preserves_pad_mate hk hbp (Finset.mem_filter.mp hr).2⟩
        have hpin : p ∈ mSet μ'' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, blockingMove_apply_left μ' _ _⟩
        have hpnot : p ∉ mSet μ' := fun hp => hbp.2.1 (Finset.mem_filter.mp hp).2
        have hlt : (mSet μ').card < (mSet μ'').card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', fun heq => hpnot (heq ▸ hpin)⟩)
        have hle1 : (mSet μ).card ≤ (mSet μ').card := Finset.card_le_card hsub
        have hle2 : (mSet μ'').card ≤ Fintype.card (PadV k) := Finset.card_le_univ _
        change Fintype.card (PadV k) - (mSet μ'').card ≤ n; omega
      by_cases hmate : ∃ p : PadV k, IsKBlockingPair G rank k μ (mkP p) (mkP (padMate p))
      · obtain ⟨p, hbp⟩ := hmate
        let μ' := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
        have hacc1 : IsAcceptable G μ' := blockingMove_isAcceptable hacc' hbp.1 hbp.2.1
        have hag1 : PinAgrees x μ' := blockingMove_preserves_pinAgrees hag' _ _
          (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨μ₁, hr, hl, ha⟩ := ih μ' (hstep_inc (Finset.Subset.refl _) hbp) hacc1 hag1
        exact ⟨μ₁, Relation.ReflTransGen.head (kStep_of_bp hacc' hbp) hr, hl, ha⟩
      · push_neg at hmate
        have hcont := pi2_pad_containment_of_no_mate_block φ hk hacc' hmate
        by_cases hpp : ∃ p q : PadV k, IsKBlockingPair G rank k μ (mkP p) (mkP q)
        · obtain ⟨p, q, hbp⟩ := hpp
          let μ' := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
          have hacc1 : IsAcceptable G μ' := blockingMove_isAcceptable hacc' hbp.1 hbp.2.1
          have hag1 : PinAgrees x μ' := blockingMove_preserves_pinAgrees hag' _ _
            (fun _ h => by cases h) (fun _ h => by cases h)
          have hsub : mSet μ ⊆ mSet μ' := fun r hr =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              pi2_kStep_preserves_pad_mate hk hbp (Finset.mem_filter.mp hr).2⟩
          obtain ⟨u, hune, hu⟩ := hcont p
          have husingle : μ'.val (mkP u) = mkP u := by
            have h1 : μ'.val (μ.val (mkP p)) = μ.val (mkP p) :=
              blockingMove_apply_old_left μ (G.ne_of_adj hbp.1) hbp.2.1
                (by rw [hu]; intro h; exact hune (Sum.inl.inj (Sum.inr.inj h)))
            rw [hu] at h1; exact h1
          have hmate' : ∃ p' : PadV k, IsKBlockingPair G rank k μ' (mkP p') (mkP (padMate p')) := by
            by_contra hno; push_neg at hno
            obtain ⟨w, hwne, hw⟩ := pi2_pad_containment_of_no_mate_block φ hk hacc1 hno u
            rw [husingle] at hw; exact hwne (Sum.inl.inj (Sum.inr.inj hw.symm))
          obtain ⟨p', hbp'⟩ := hmate'
          let μ'' := blockingMove μ' (G.ne_of_adj hbp'.1) hbp'.2.1
          have hacc2 : IsAcceptable G μ'' := blockingMove_isAcceptable hacc1 hbp'.1 hbp'.2.1
          have hag2 : PinAgrees x μ'' := blockingMove_preserves_pinAgrees hag1 _ _
            (fun _ h => by cases h) (fun _ h => by cases h)
          obtain ⟨μ₁, hr, hl, ha⟩ := ih μ'' (hstep_inc hsub hbp') hacc2 hag2
          exact ⟨μ₁,
            Relation.ReflTransGen.head (kStep_of_bp hacc' hbp)
              (Relation.ReflTransGen.head (kStep_of_bp hacc1 hbp') hr), hl, ha⟩
        · push_neg at hpp
          exact ⟨μ, Relation.ReflTransGen.refl, ⟨hacc', hcont, hpp⟩, hag'⟩
  exact haux _ μ₀ le_rfl hacc hag

private theorem padsLocked_nonpad_partner {φ : QFormula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    {z : Pi2V φ k} (hz : ∀ p : PadV k, z ≠ mkP p) :
    ∀ p : PadV k, μ.val z ≠ mkP p := fun p heq => by
  obtain ⟨q, _, hq⟩ := hl.2.1 p
  have h1 := congrArg μ.val heq; rw [μ.property, hq] at h1; exact hz q h1

private theorem padsLocked_no_pad_nonpad_bp {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    (p : PadV k) {z : Pi2V φ k} (hz : ∀ q : PadV k, z ≠ mkP q) :
    ¬ IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkP p) z := by
  intro hbp
  obtain ⟨q, hqp, hq⟩ := hl.2.1 p
  have hmpo : mkP (φ := φ) q ∈ (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)) := by
    rw [padOnlyPref_emptyF_eq hk p]
    exact List.mem_map.mpr ⟨mkPad q, (mem_basePref_pad_iff emptyF hk p (mkPad q)).mpr
      fun h => hqp (Sum.inl.inj h), rfl⟩
  have hlt : (pi2Profile φ hk).rank (mkP p) (mkP q) ≤ 4 * k - 3 := by
    have h := pi2_rank_le_of_prefix φ hk (x := mkP p) (y := mkP q)
      (l₁ := (padOnlyPref emptyF hk p).map (embedEmptyV (φ := φ) (k := k)))
      (l₂ := pAllR ++ pReals φ k ++ pAllPins φ k)
      (by simp [pi2Pref, List.append_assoc]) hmpo
    simp only [List.length_map, pi2_pad_len_padOnly hk p] at h; exact h
  have hge : 4 * k - 2 ≤ (pi2Profile φ hk).rank (mkP p) z :=
    pi2_pad_nonpad_ge φ hk p hz
  have := hbp.2.2.1; rw [hq] at this; omega

private theorem padsLocked_step {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    {i j : Pi2V φ k} (hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ i j)
    (hi : ∀ p : PadV k, i ≠ mkP p) (hj : ∀ p : PadV k, j ≠ mkP p) :
    PadsLocked φ hk (blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1) := by
  let μ' := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
  have hpad_same : ∀ p : PadV k, μ'.val (mkP p) = μ.val (mkP p) := fun p =>
    blockingMove_apply_other μ _ _ (fun h => hi p h.symm) (fun h => hj p h.symm)
      (fun h => padsLocked_nonpad_partner hl hi p h.symm)
      (fun h => padsLocked_nonpad_partner hl hj p h.symm)
  refine ⟨blockingMove_isAcceptable hl.1 hbp.1 hbp.2.1,
    fun p => by rw [hpad_same p]; exact hl.2.1 p,
    fun p q hbp' => hl.2.2 p q ⟨hbp'.1, by rw [← hpad_same p]; exact hbp'.2.1,
      by rw [← hpad_same p]; exact hbp'.2.2.1, by rw [← hpad_same q]; exact hbp'.2.2.2⟩⟩
private theorem pi2_rk_r0_real_self_gap (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    (pi2Profile φ hk).rank (mkR 0) (mkReal r) + 2 * k + 1 ≤
      (pi2Profile φ hk).rank (mkR 0) (mkR 0) := by
  have hle := pi2_rank_le_of_prefix φ hk (x := mkR 0) (y := mkReal r)
    (l₁ := [mkR 1, mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k ++ pReals φ k) (l₂ := pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp [mem_pReals_iff])
  have hself : (pi2Profile φ hk).rank (mkR 0) (mkR 0) =
      ([mkR 1, mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k ++ pReals φ k).length + (pP2 φ k).length + 1 := by
    rw [pi2Profile_rank, listRank_self]; simp [pi2Pref, List.length_append]; omega
  simp only [List.length_append, pP2_length φ hk] at hself hle; omega

private theorem pi2_rk_r0_self_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    4 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 0) (mkR 0) := by
  rw [pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega

private theorem pi2_rk_r1_r2 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 1) (mkR 2) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := [])
    (l₂ := pP0 φ k ++ pReals φ k ++ pP1 φ k ++ [mkR 0] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp)

private theorem pi2_rk_r1_r0 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 1) (mkR 0) = 2 * k + (pReals φ k).length := by
  have hnot_r : mkR (φ := φ) (k := k) 0 ∉ pReals φ k := fun hm => by
    obtain ⟨r, hr⟩ := (mem_pReals_iff φ k _).mp hm; cases hr
  have h := pi2_rank_eq_of_split φ hk (x := mkR 1) (y := mkR 0)
    (l₁ := [mkR 2] ++ pP0 φ k ++ pReals φ k ++ pP1 φ k) (l₂ := pP2 φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, hnot_r, not_mem_pP0 (z := mkR 0) (fun _ h => by cases h),
      not_mem_pP1 (z := mkR 0) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h; omega

private theorem pi2_rk_r1_real_r0_gap (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    (pi2Profile φ hk).rank (mkR 1) (mkReal r) + k ≤
      (pi2Profile φ hk).rank (mkR 1) (mkR 0) := by
  have hle := pi2_rank_le_of_prefix φ hk (x := mkR 1) (y := mkReal r)
    (l₁ := [mkR 2] ++ pP0 φ k ++ pReals φ k) (l₂ := pP1 φ k ++ [mkR 0] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp [mem_pReals_iff])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at hle
  rw [pi2_rk_r1_r0 φ hk]; omega

private theorem pi2_rk_r1_r0_self_gap (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 1) (mkR 0) + 2 * k + 1 =
      (pi2Profile φ hk).rank (mkR 1) (mkR 1) := by
  rw [pi2_rk_r1_r0 φ hk, pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega

private theorem pi2_rk_r2_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 2) (mkR 1) = 2 * k + 1 := by
  have h := pi2_rank_eq_of_split φ hk (x := mkR 2) (y := mkR 1)
    (l₁ := [mkR 3] ++ pP0 φ k ++ [mkR 0] ++ pP1 φ k) (l₂ := pP2 φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, not_mem_pP0 (z := mkR 1) (fun _ h => by cases h),
      not_mem_pP1 (z := mkR 1) (fun _ h => by cases h)])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h; omega

private theorem pi2_rk_r2_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 2) (mkR 2) = 4 * k + 2 := by
  rw [pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega

private theorem pi2_rk_r3_self (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    (pi2Profile φ hk).rank (mkR 3) (mkR 3) = 4 * k + 1 := by
  rw [pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk, pP2_length φ hk]; omega

private theorem pi2_rk_real_r0 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    (pi2Profile φ hk).rank (mkReal r) (mkR 0) = 1 :=
  pi2_rank_eq_of_split φ hk (l₁ := [])
    (l₂ := pPb φ k ++ pi2RealCore φ k r ++ [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, List.append_assoc]) (by simp)

private theorem pi2_rk_real_nonr0_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ)
    {y : Pi2V φ k} (hacc : y = mkReal r ∨ (pi2Graph φ hk).Adj (mkReal r) y)
    (hy0 : y ≠ mkR 0) (hyp : ∀ p : PadV k, y ≠ mkP p) :
    k + 1 ≤ (pi2Profile φ hk).rank (mkReal r) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkReal r) (y := y)
    (l₁ := [mkR 0] ++ pPb φ k) (l₂ := pi2RealCore φ k r ++ [mkR 1] ++ pP2' φ k)
    (by simp [pi2Pref, List.append_assoc]) hacc (by simp [hy0, not_mem_pPb hyp])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_rk_real_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    (pi2Profile φ hk).rank (mkReal r) (mkR 1) = k + (pi2RealCore φ k r).length + 1 := by
  have hnot : mkR (φ := φ) (k := k) 1 ∉ pi2RealCore φ k r := by
    intro hm
    rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · cases pol <;> simp [pi2RealCore, mkYV, mkYU, mkR, mkReal, mem_yOccW_iff,
        not_mem_pP0 (z := mkR 1) (fun _ h => by cases h),
        not_mem_pP1 (z := mkR 1) (fun _ h => by cases h)] at hm
    · cases nd <;> simp [pi2RealCore, mkCl, mkR, mkReal,
        not_mem_pP0 (z := mkR 1) (fun _ h => by cases h),
        not_mem_pP1 (z := mkR 1) (fun _ h => by cases h)] at hm
      · unfold pi2Port at hm; split at hm <;> (try cases ‹Bool›) <;>
          simp [mkLit, mkPt, mkPf, mkPin, mkReal] at hm
  have h := pi2_rank_eq_of_split φ hk (x := mkReal r) (y := mkR 1)
    (l₁ := [mkR 0] ++ pPb φ k ++ pi2RealCore φ k r) (l₂ := pP2' φ k)
    (by simp [pi2Pref, List.append_assoc])
    (by simp [mkR, not_mem_pPb (z := mkR 1) (fun _ h => by cases h), hnot])
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at h; omega

private theorem pi2_rk_real_r1_self_gap (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ) :
    (pi2Profile φ hk).rank (mkReal r) (mkR 1) + k + 2 =
      (pi2Profile φ hk).rank (mkReal r) (mkReal r) := by
  rw [pi2_rk_real_r1 φ hk r, pi2Profile_rank, listRank_self]
  simp only [pi2Pref, List.length_append, List.length_cons, List.length_nil,
    pPb_length φ hk, pP2'_length φ hk]; omega
private theorem pi2_rk_r0_non123_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {y : Pi2V φ k}
    (hacc : y = mkR 0 ∨ (pi2Graph φ hk).Adj (mkR 0) y)
    (h1 : y ≠ mkR 1) (h2 : y ≠ mkR 2) (h3 : y ≠ mkR 3) (hp : ∀ p : PadV k, y ≠ mkP p) :
    2 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 0) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkR 0) (y := y)
    (l₁ := [mkR 1, mkR 2] ++ pP0 φ k ++ [mkR 3] ++ pP1 φ k) (l₂ := pReals φ k ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) hacc
    (by simp [h1, h2, h3, not_mem_pP0 hp, not_mem_pP1 hp])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h; omega

private theorem pi2_rk_r1_non2_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {y : Pi2V φ k}
    (hacc : y = mkR 1 ∨ (pi2Graph φ hk).Adj (mkR 1) y)
    (h2 : y ≠ mkR 2) (hp : ∀ p : PadV k, y ≠ mkP p) :
    k + 1 ≤ (pi2Profile φ hk).rank (mkR 1) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkR 1) (y := y)
    (l₁ := [mkR 2] ++ pP0 φ k) (l₂ := pReals φ k ++ pP1 φ k ++ [mkR 0] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) hacc (by simp [h2, not_mem_pP0 hp])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; omega

private theorem pi2_rk_r2_non3_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {y : Pi2V φ k}
    (hacc : y = mkR 2 ∨ (pi2Graph φ hk).Adj (mkR 2) y)
    (h3 : y ≠ mkR 3) (hp : ∀ p : PadV k, y ≠ mkP p) :
    k + 1 ≤ (pi2Profile φ hk).rank (mkR 2) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkR 2) (y := y)
    (l₁ := [mkR 3] ++ pP0 φ k) (l₂ := [mkR 0] ++ pP1 φ k ++ [mkR 1] ++ pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) hacc (by simp [h3, not_mem_pP0 hp])
  simp only [List.length_append, List.length_cons, List.length_nil, pP0_length φ hk] at h; omega

private theorem pi2_rk_r3_non02_ge (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) {y : Pi2V φ k}
    (hacc : y = mkR 3 ∨ (pi2Graph φ hk).Adj (mkR 3) y)
    (h0 : y ≠ mkR 0) (h2 : y ≠ mkR 2) (hp : ∀ p : PadV k, y ≠ mkP p) :
    2 * k + 1 ≤ (pi2Profile φ hk).rank (mkR 3) y := by
  have h := pi2_rank_ge_of_prefix φ hk (x := mkR 3) (y := y)
    (l₁ := [mkR 0] ++ pP0 φ k ++ [mkR 2] ++ pP1 φ k) (l₂ := pP2 φ k)
    (by simp [pi2Pref, List.append_assoc]) hacc (by simp [h0, h2, not_mem_pP0 hp, not_mem_pP1 hp])
  simp only [List.length_append, List.length_cons, List.length_nil,
    pP0_length φ hk, pP1_length φ hk] at h; omega

private theorem reset_from_r3_r0_r2_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hag : PinAgrees x μ)
    (h30 : μ.val (mkR 3) = mkR 0) (h21 : μ.val (mkR 2) = mkR 1) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' ∧
      (∀ r : QRealV φ, μ'.val (mkReal r) = μ.val (mkReal r)) := by
  have h03 : μ.val (mkR 0) = mkR 3 := by rw [← h30, μ.property]
  have hbp1 : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkR 0) (mkR 2) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h03]; simp [mkR],
     by rw [h03, pi2_rk_r0_r2 φ hk, pi2_rk_r0_r3 φ hk]; omega,
     by rw [h21, pi2_rk_r2_r0 φ hk, pi2_rk_r2_r1 φ hk]; omega⟩
  let μ₁ := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp1.1) hbp1.2.1
  have hl₁ := padsLocked_step hk hl hbp1 (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₁ := pinAgrees_step hag hbp1 (fun _ h => by cases h) (fun _ h => by cases h)
  have h1_20 : μ₁.val (mkR 2) = mkR 0 := blockingMove_apply_right μ _ _
  have h1_33 : μ₁.val (mkR 3) = mkR 3 := by
    have h := blockingMove_apply_old_left μ ((pi2Graph φ hk).ne_of_adj hbp1.1) hbp1.2.1
      (by rw [h03]; simp [mkR])
    change μ₁.val (μ.val (mkR 0)) = μ.val (mkR 0) at h; rw [h03] at h; exact h
  have h1_11 : μ₁.val (mkR 1) = mkR 1 := by
    have h := blockingMove_apply_old_right μ ((pi2Graph φ hk).ne_of_adj hbp1.1) hbp1.2.1
      (by rw [h21]; simp [mkR])
    change μ₁.val (μ.val (mkR 2)) = μ.val (mkR 2) at h; rw [h21] at h; exact h
  have h1_real : ∀ r : QRealV φ, μ₁.val (mkReal r) = μ.val (mkReal r) := fun r =>
    blockingMove_apply_other μ _ _ (by simp [mkR, mkReal]) (by simp [mkR, mkReal])
      (by rw [h03]; simp [mkR, mkReal]) (by rw [h21]; simp [mkR, mkReal])
  have hbp2 : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₁ (mkR 2) (mkR 3) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h1_20]; simp [mkR],
     by rw [h1_20, pi2_rk_r2_r3 φ hk, pi2_rk_r2_r0 φ hk]; omega,
     by rw [h1_33, pi2_rk_r3_r2 φ hk, pi2_rk_r3_self φ hk]; omega⟩
  let μ₂ := blockingMove μ₁ ((pi2Graph φ hk).ne_of_adj hbp2.1) hbp2.2.1
  have hl₂ := padsLocked_step hk hl₁ hbp2 (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₂ := pinAgrees_step hag₁ hbp2 (fun _ h => by cases h) (fun _ h => by cases h)
  have h2_00 : μ₂.val (mkR 0) = mkR 0 := by
    have h := blockingMove_apply_old_left μ₁ ((pi2Graph φ hk).ne_of_adj hbp2.1) hbp2.2.1
      (by rw [h1_20]; simp [mkR])
    change μ₂.val (μ₁.val (mkR 2)) = μ₁.val (mkR 2) at h; rw [h1_20] at h; exact h
  have h2_11 : μ₂.val (mkR 1) = mkR 1 := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [h1_20]; simp [mkR]) (by rw [h1_33]; simp [mkR]), h1_11]
  have h2_23 : μ₂.val (mkR 2) = mkR 3 := blockingMove_apply_left μ₁ _ _
  have h2_real : ∀ r : QRealV φ, μ₂.val (mkReal r) = μ₁.val (mkReal r) := fun r =>
    blockingMove_apply_other μ₁ _ _ (by simp [mkR, mkReal]) (by simp [mkR, mkReal])
      (by rw [h1_20]; simp [mkR, mkReal]) (by rw [h1_33]; simp [mkR, mkReal])
  exact ⟨μ₂, Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp1)
    (Relation.ReflTransGen.single (kStep_of_bp hl₁.1 hbp2)),
    hl₂, ⟨h2_00, h2_11, h2_23⟩, hag₂, fun r => (h2_real r).trans (h1_real r)⟩

private theorem reset_from_r3_r0 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hag : PinAgrees x μ)
    (h30 : μ.val (mkR 3) = mkR 0) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' := by
  by_cases h21 : μ.val (mkR 2) = mkR 1
  · obtain ⟨μ', hr, hl', hrr, ha, _⟩ := reset_from_r3_r0_r2_r1 φ hk x hl hag h30 h21
    exact ⟨μ', hr, hl', hrr, ha⟩
  · have h22 : μ.val (mkR 2) = mkR 2 := by
      rcases hl.1 (mkR 2) with hs | hadj
      · exact hs
      · have hm : μ.val (mkR 2) ∈ pi2Pref φ hk (mkR 2) := hadj
        have hnp := padsLocked_nonpad_partner hl (z := mkR 2) (fun _ h => by cases h)
        simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h23 | hp0 | h20 | hp1 | h21' | hp2
        · exfalso; have := congrArg μ.val h23; rw [μ.property, h30] at this; simp [mkR] at this
        · exact absurd hp0 (not_mem_pP0 hnp)
        · exfalso; have h03 : μ.val (mkR 0) = mkR 3 := by rw [← h30, μ.property]
          have := congrArg μ.val h20; rw [μ.property, h03] at this; simp [mkR] at this
        · exact absurd hp1 (not_mem_pP1 hnp)
        · exact absurd h21' h21
        · obtain ⟨p, hp⟩ := mem_pP2_isPad hp2; exact absurd hp (hnp p)
    have h1ne2 : μ.val (mkR 1) ≠ mkR 2 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h22] at this; simp [mkR] at this
    have hr1 : k + 1 ≤ (pi2Profile φ hk).rank (mkR 1) (μ.val (mkR 1)) :=
      pi2_rk_r1_non2_ge φ hk (hl.1 (mkR 1)) h1ne2 (padsLocked_nonpad_partner hl (fun _ h => by cases h))
    have hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkR 1) (mkR 2) :=
      ⟨by simp [pi2Graph, listGraph, pi2Pref], h1ne2,
       by rw [pi2_rk_r1_r2 φ hk]; omega,
       by rw [h22, pi2_rk_r2_r1 φ hk, pi2_rk_r2_self φ hk]; omega⟩
    let μ₁ := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
    have hl₁ := padsLocked_step hk hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
    have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
    have h1_30 : μ₁.val (mkR 3) = mkR 0 := by
      have hne3 : mkR 3 ≠ μ.val (mkR 1) := fun h => by
        have := congrArg μ.val h.symm; rw [μ.property, h30] at this; simp [mkR] at this
      rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR]) hne3
        (by rw [h22]; simp [mkR]), h30]
    have h1_21 : μ₁.val (mkR 2) = mkR 1 := blockingMove_apply_right μ _ _
    obtain ⟨μ', hr', hl', hrr', ha', _⟩ := reset_from_r3_r0_r2_r1 φ hk x hl₁ hag₁ h1_30 h1_21
    exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩

private theorem reset_from_r2_r3_not_r0_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hag : PinAgrees x μ)
    (h23 : μ.val (mkR 2) = mkR 3) (h0ne1 : μ.val (mkR 0) ≠ mkR 1) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' := by
  by_cases hrr : μ.val (mkR 0) = mkR 0 ∧ μ.val (mkR 1) = mkR 1
  · exact ⟨μ, Relation.ReflTransGen.refl, hl, ⟨hrr.1, hrr.2, h23⟩, hag⟩
  · have h32 : μ.val (mkR 3) = mkR 2 := by rw [← h23, μ.property]
    have h0ne2 : μ.val (mkR 0) ≠ mkR 2 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h23] at this; simp [mkR] at this
    have h0ne3 : μ.val (mkR 0) ≠ mkR 3 := fun h => by
      have := congrArg μ.val h; rw [μ.property, h32] at this; simp [mkR] at this
    have hr0 : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 0) (μ.val (mkR 0)) :=
      pi2_rk_r0_non123_ge φ hk (hl.1 (mkR 0)) h0ne1 h0ne2 h0ne3
        (padsLocked_nonpad_partner hl (fun _ h => by cases h))
    have hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkR 3) (mkR 0) :=
      ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h32]; simp [mkR],
       by rw [h32, pi2_rk_r3_r0 φ hk, pi2_rk_r3_r2 φ hk]; omega,
       by rw [pi2_rk_r0_r3 φ hk]; omega⟩
    let μ₁ := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
    have hl₁ := padsLocked_step hk hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
    have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
      reset_from_r3_r0 φ hk x hl₁ hag₁ (blockingMove_apply_left μ _ _)
    exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩

private theorem reset_from_paired_single_real (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hag : PinAgrees x μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    {r : QRealV φ} (hr : μ.val (mkReal r) = mkReal r) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' := by
  have h10 : μ.val (mkR 1) = mkR 0 := by rw [← h01, μ.property]
  have hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkR 1) (mkReal r) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref, mem_pReals_iff],
     by rw [h10]; simp [mkR, mkReal],
     by rw [h10]; exact pi2_rk_r1_real_r0_gap φ hk r,
     by rw [hr]; have := pi2_rk_real_r1_self_gap φ hk r; omega⟩
  let μ₁ := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
  have hl₁ := padsLocked_step hk hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
  have h1_00 : μ₁.val (mkR 0) = mkR 0 := by
    have h := blockingMove_apply_old_left μ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
      (by rw [h10]; simp [mkR])
    change μ₁.val (μ.val (mkR 1)) = μ.val (mkR 1) at h; rw [h10] at h; exact h
  have h1_23 : μ₁.val (mkR 2) = mkR 3 := by
    rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR, mkReal])
      (by rw [h10]; simp [mkR]) (by rw [hr]; simp [mkR, mkReal]), h23]
  obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
    reset_from_r2_r3_not_r0_r1 φ hk x hl₁ hag₁ h1_23 (by rw [h1_00]; simp [mkR])
  exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
private theorem pi2_paired_real_partner_cases (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    (hns : ∀ r : QRealV φ, μ.val (mkReal r) ≠ mkReal r) (r : QRealV φ) :
    μ.val (mkReal r) ∈ pi2RealCore φ k r ∧
      (∀ p : PadV k, μ.val (mkReal r) ≠ mkP p) ∧
      (∀ i : Fin 4, μ.val (mkReal r) ≠ mkR i) := by
  have hnp := padsLocked_nonpad_partner hl (z := mkReal r) (fun _ h => by cases h)
  have hnr : ∀ i : Fin 4, μ.val (mkReal r) ≠ mkR i := fun i heq => by
    have h1 := congrArg μ.val heq; rw [μ.property] at h1
    match i with
    | ⟨0, _⟩ => change mkReal r = μ.val (mkR 0) at h1; rw [h01] at h1; cases h1
    | ⟨1, _⟩ =>
      have h10 : μ.val (mkR 1) = mkR 0 := by rw [← h01, μ.property]
      change mkReal r = μ.val (mkR 1) at h1; rw [h10] at h1; cases h1
    | ⟨2, _⟩ => change mkReal r = μ.val (mkR 2) at h1; rw [h23] at h1; cases h1
    | ⟨3, _⟩ =>
      have h32 : μ.val (mkR 3) = mkR 2 := by rw [← h23, μ.property]
      change mkReal r = μ.val (mkR 3) at h1; rw [h32] at h1; cases h1
  rcases hl.1 (mkReal r) with hs | hadj
  · exact absurd hs (hns r)
  · refine ⟨?_, hnp, hnr⟩
    have hm : μ.val (mkReal r) ∈ pi2Pref φ hk (mkReal r) := hadj
    simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with h0 | hpb | hcore | h1 | hp2'
    · exact absurd h0 (hnr 0)
    · exact absurd hpb (not_mem_pPb hnp)
    · exact hcore
    · exact absurd h1 (hnr 1)
    · obtain ⟨p, hp⟩ := mem_pP2'_isPad hp2'; exact absurd hp (hnp p)

private theorem pi2_paired_real_partner_real_or_lit (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    (hns : ∀ r : QRealV φ, μ.val (mkReal r) ≠ mkReal r) (r : QRealV φ) :
    (∃ r' : QRealV φ, μ.val (mkReal r) = mkReal r') ∨
      (∃ v : Fin φ.numX, ∃ pol : Bool, μ.val (mkReal r) = mkLit v pol) := by
  obtain ⟨hcore, hnp, _⟩ := pi2_paired_real_partner_cases φ hk hl h01 h23 hns r
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;>
    · simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcore
      rcases hcore with h1 | hp0 | hocc | hp1 | h2
      · exact Or.inl ⟨_, h1⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · obtain ⟨c, j, _, heq⟩ := mem_yOccW_iff.mp hocc; exact Or.inl ⟨_, heq⟩
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exact Or.inl ⟨_, h2⟩
  · cases nd with
    | d =>
      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc] at hcore
      rcases hcore with h0 | h1 | h2 | hp0 | hb | hp1 | hc
      · exact Or.inl ⟨_, h0⟩
      · exact Or.inl ⟨_, h1⟩
      · exact Or.inl ⟨_, h2⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exact Or.inl ⟨_, hb⟩
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exact Or.inl ⟨_, hc⟩
    | b =>
      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcore
      rcases hcore with hc | hp0 | hd | hp1
      · exact Or.inl ⟨_, hc⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exact Or.inl ⟨_, hd⟩
      · exact absurd hp1 (not_mem_pP1 hnp)
    | c =>
      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcore
      rcases hcore with hd | hp0 | hb | hp1
      · exact Or.inl ⟨_, hd⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · exact Or.inl ⟨_, hb⟩
      · exact absurd hp1 (not_mem_pP1 hnp)
    | w j =>
      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc] at hcore
      rcases hcore with h1 | h2 | hp0 | hport | hp1 | hd
      · exact Or.inl ⟨_, h1⟩
      · exact Or.inl ⟨_, h2⟩
      · exact absurd hp0 (not_mem_pP0 hnp)
      · rw [hport]; unfold pi2Port; split
        · rename_i vx pol _; exact Or.inr ⟨vx, pol, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
      · exact absurd hp1 (not_mem_pP1 hnp)
      · exact Or.inl ⟨_, hd⟩

private theorem pi2_paired_no_w_lit (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    (hns : ∀ r : QRealV φ, μ.val (mkReal r) ≠ mkReal r)
    (hno_rr : ∀ r₁ r₂ : QRealV φ,
      ¬ IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkReal r₁) (mkReal r₂))
    (c : Fin φ.clauses.length) (j : Fin 3) (v : Fin φ.numX) (pol : Bool) :
    μ.val (mkCl c (.w j)) ≠ mkLit v pol := by
  intro hwlit
  have hpart := pi2_paired_real_partner_cases φ hk hl h01 h23 hns
  -- b, c only match inside {b, c, d}, so d must match some w j'
  have hb_cd : μ.val (mkCl c .b) = mkCl c .c ∨ μ.val (mkCl c .b) = mkCl c .d := by
    obtain ⟨hm, hnp, _⟩ := hpart (Sum.inr (c, .b))
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with hc | hp0 | hd | hp1
    · exact Or.inl hc
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exact Or.inr hd
    · exact absurd hp1 (not_mem_pP1 hnp)
  have hc_db : μ.val (mkCl c .c) = mkCl c .d ∨ μ.val (mkCl c .c) = mkCl c .b := by
    obtain ⟨hm, hnp, _⟩ := hpart (Sum.inr (c, .c))
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with hd | hp0 | hb | hp1
    · exact Or.inl hd
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exact Or.inr hb
    · exact absurd hp1 (not_mem_pP1 hnp)
  have hbc : μ.val (mkCl c .b) = mkCl c .c := by
    rcases hb_cd with h | hbd
    · exact h
    · exfalso
      rcases hc_db with hcd | hcb
      · have hd1 : μ.val (mkCl c .d) = mkCl c .b := by rw [← hbd, μ.property]
        have hd2 : μ.val (mkCl c .d) = mkCl c .c := by rw [← hcd, μ.property]
        have heq := hd1.symm.trans hd2; simp [mkCl, mkReal] at heq
      · have := congrArg μ.val hcb; rw [μ.property, hbd] at this; simp [mkCl, mkReal] at this
  have hcb : μ.val (mkCl c .c) = mkCl c .b := by rw [← hbc, μ.property]
  have hd_w : ∃ j' : Fin 3, μ.val (mkCl c .d) = mkCl c (.w j') := by
    obtain ⟨hm, hnp, _⟩ := hpart (Sum.inr (c, .d))
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (h0 | h1 | h2) | hp0 | hdb | hp1 | hdc
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exfalso; have := congrArg μ.val hdb; rw [μ.property, hbc] at this; simp [mkCl, mkReal] at this
    · exact absurd hp1 (not_mem_pP1 hnp)
    · exfalso; have := congrArg μ.val hdc; rw [μ.property, hcb] at this; simp [mkCl, mkReal] at this
  obtain ⟨j', hdj'⟩ := hd_w
  have hwj' : μ.val (mkCl c (.w j')) = mkCl c .d := by rw [← hdj', μ.property]
  have hjne : j' ≠ j := fun heq => by
    subst heq; rw [hwlit] at hwj'; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal] at hwj'
  have hj_port : μ.val (mkCl c (.w j)) = pi2Port φ k c j := by
    obtain ⟨hm, hnp, _⟩ := hpart (Sum.inr (c, .w j))
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (h1 | h2) | hp0 | hport | hp1 | hd
    · rw [hwlit] at h1; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal] at h1
    · rw [hwlit] at h2; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal] at h2
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exact hport
    · exact absurd hp1 (not_mem_pP1 hnp)
    · rw [hwlit] at hd; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal] at hd
  let j'' : Fin 3 := if j' = j + 1 then j + 2 else j + 1
  have hj''_ne : j'' ≠ j ∧ j'' ≠ j' ∧ (j'' = j + 1 ∨ j'' = j + 2) := by
    clear * - hjne; dsimp only [j'']; fin_cases j <;> fin_cases j' <;> simp_all
  have hj''_port : μ.val (mkCl c (.w j'')) = pi2Port φ k c j'' := by
    obtain ⟨hm, hnp, _⟩ := hpart (Sum.inr (c, .w j''))
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    have hnot_w : ∀ a : Fin 3, a ≠ j'' → μ.val (mkCl c (.w j'')) ≠ mkCl c (.w a) := by
      intro a ha heq
      rcases fin3_exhaustive j a with h | h | h
      · rw [h] at heq; have := congrArg μ.val heq; rw [μ.property, hwlit] at this
        cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkCl, mkReal] at this
      · by_cases hj'1 : j' = j + 1
        · rw [h, ← hj'1] at heq; have := congrArg μ.val heq; rw [μ.property, hwj'] at this
          simp [mkCl, mkReal] at this
        · have : j'' = j + 1 := by simp [j'', hj'1]
          exact ha (h.trans this.symm)
      · by_cases hj'1 : j' = j + 1
        · have : j'' = j + 2 := by simp [j'', hj'1]
          exact ha (h.trans this.symm)
        · have hj'2 : j' = j + 2 := by
            rcases fin3_exhaustive j j' with h0 | h1 | h2
            · exact absurd h0 hjne
            · exact absurd h1 hj'1
            · exact h2
          rw [h, ← hj'2] at heq; have := congrArg μ.val heq; rw [μ.property, hwj'] at this
          simp [mkCl, mkReal] at this
    rcases hm with (h1 | h2) | hp0 | hport | hp1 | hd
    · exact absurd h1 (hnot_w (j'' + 1) fin3_other_ne.1)
    · exact absurd h2 (hnot_w (j'' + 2) fin3_other_ne.2.1)
    · exact absurd hp0 (not_mem_pP0 hnp)
    · exact hport
    · exact absurd hp1 (not_mem_pP1 hnp)
    · exfalso; have := congrArg μ.val hd; rw [μ.property, hdj'] at this
      exact hj''_ne.2.1 (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj this))))).2)
  have h12 : (j + 1 : Fin 3) + 2 = j ∧ (j + 2 : Fin 3) + 1 = j := by fin_cases j <;> decide
  rcases hj''_ne.2.2 with h1 | h2
  · rw [h1] at hj''_port
    have hr2 := pi2_rk_w_w2 φ hk c (j + 1); rw [h12.1] at hr2
    exact hno_rr (Sum.inr (c, .w j)) (Sum.inr (c, .w (j + 1)))
      ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
       by rw [hwlit]; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal],
       by rw [hj_port, pi2_rk_w_w1 φ hk, pi2_rk_w_port φ hk]; omega,
       by rw [hj''_port, hr2, pi2_rk_w_port φ hk]; omega⟩
  · rw [h2] at hj''_port
    have hr1 := pi2_rk_w_w1 φ hk c (j + 2); rw [h12.2] at hr1
    exact hno_rr (Sum.inr (c, .w j)) (Sum.inr (c, .w (j + 2)))
      ⟨by simp [pi2Graph, listGraph, pi2Pref, pi2RealCore, mkCl],
       by rw [hwlit]; cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkReal],
       by rw [hj_port, pi2_rk_w_w2 φ hk, pi2_rk_w_port φ hk]; omega,
       by rw [hj''_port, hr1, pi2_rk_w_port φ hk]; omega⟩
private theorem bp_symm {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {a b : α} (h : IsKBlockingPair G rank k μ a b) :
    IsKBlockingPair G rank k μ b a :=
  ⟨h.1.symm, fun heq => h.2.1 (by have := congrArg μ.val heq; rw [μ.property] at this; exact this.symm),
   h.2.2.2, h.2.2.1⟩
private theorem pi2_paired_bp_is_pp (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ (by omega) μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    (hr1r : ∀ r : QRealV φ,
      ¬ IsKBlockingPair (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ (mkR 1) (mkReal r))
    (hrr : ∀ r₁ r₂ : QRealV φ,
      ¬ IsKBlockingPair (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ (mkReal r₁) (mkReal r₂))
    (hlr : ∀ (v : Fin φ.numX) (pol : Bool) (r : QRealV φ),
      ¬ IsKBlockingPair (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ (mkLit v pol) (mkReal r))
    {a b : Pi2V φ k}
    (hbp : IsKBlockingPair (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ a b) :
    ∃ v : Fin φ.numX, μ.val (mkPp v) = mkPp v := by
  have hk1 : 1 ≤ k := by omega
  let G := pi2Graph φ hk1
  let rank := (pi2Profile φ hk1).rank
  have hno_r0 : ∀ z, ¬ IsKBlockingPair G rank k μ (mkR 0) z := fun z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have := hz.2.2.1
    dsimp only [rank] at this; rw [h01, pi2_rk_r0_r1 φ hk1] at this; omega
  have hno_r2 : ∀ z, ¬ IsKBlockingPair G rank k μ (mkR 2) z := fun z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have := hz.2.2.1
    dsimp only [rank] at this; rw [h23, pi2_rk_r2_r3 φ hk1] at this; omega
  have hno_r3 : ∀ z, ¬ IsKBlockingPair G rank k μ (mkR 3) z := fun z hz => by
    rcases z with j | p | pn | r
    · match j with
      | ⟨0, _⟩ => exact hno_r0 (mkR 3) (bp_symm hz)
      | ⟨1, _⟩ =>
        have hm : mkR (φ := φ) (k := k) 1 ∈ pi2Pref φ hk1 (mkR 3) := hz.1
        simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · simp [mkR] at h
        · exact not_mem_pP0 (z := mkR 1) (fun _ h => by cases h) h
        · simp [mkR] at h
        · exact not_mem_pP1 (z := mkR 1) (fun _ h => by cases h) h
        · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
      | ⟨2, _⟩ => exact hno_r2 (mkR 3) (bp_symm hz)
      | ⟨3, _⟩ => exact G.loopless (mkR 3) hz.1
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) (bp_symm hz)
    · have hm : Sum.inr (Sum.inr (Sum.inl pn)) ∈ pi2Pref φ hk1 (mkR 3) := hz.1
      simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · cases h
      · exact not_mem_pP0 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ h => by cases h) h
      · cases h
      · exact not_mem_pP1 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ h => by cases h) h
      · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
    · have hm : mkReal r ∈ pi2Pref φ hk1 (mkR 3) := hz.1
      simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · cases h
      · exact not_mem_pP0 (z := mkReal r) (fun _ h => by cases h) h
      · cases h
      · exact not_mem_pP1 (z := mkReal r) (fun _ h => by cases h) h
      · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
  have hno_r1 : ∀ z, ¬ IsKBlockingPair G rank k μ (mkR 1) z := fun z hz => by
    rcases z with j | p | pn | r
    · match j with
      | ⟨0, _⟩ => exact hno_r0 (mkR 1) (bp_symm hz)
      | ⟨1, _⟩ => exact G.loopless (mkR 1) hz.1
      | ⟨2, _⟩ => exact hno_r2 (mkR 1) (bp_symm hz)
      | ⟨3, _⟩ => exact hno_r3 (mkR 1) (bp_symm hz)
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) (bp_symm hz)
    · have hm : Sum.inr (Sum.inr (Sum.inl pn)) ∈ pi2Pref φ hk1 (mkR 1) := hz.1
      simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h
      · cases h
      · exact not_mem_pP0 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ h => by cases h) h
      · obtain ⟨_, hr⟩ := (mem_pReals_iff φ k _).mp h; cases hr
      · exact not_mem_pP1 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ h => by cases h) h
      · cases h
      · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
    · exact hr1r r hz
  have hno_r : ∀ (i : Fin 4) (z : Pi2V φ k), ¬ IsKBlockingPair G rank k μ (mkR i) z := fun i z =>
    match i with
    | ⟨0, _⟩ => hno_r0 z
    | ⟨1, _⟩ => hno_r1 z
    | ⟨2, _⟩ => hno_r2 z
    | ⟨3, _⟩ => hno_r3 z
  have hpp_single : ∀ (v : Fin φ.numX) (z : Pi2V φ k),
      IsKBlockingPair G rank k μ (mkPp v) z → μ.val (mkPp v) = mkPp v := fun v z hz => by
    rcases hl.1 (mkPp v) with hs | hadj
    · exact hs
    · exfalso
      have hm : μ.val (mkPp v) ∈ pi2Pref φ hk1 (mkPp v) := hadj
      simp only [pi2Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      have hpos := pi2_rank_pos φ hk1 hz.1; have := hz.2.2.1
      dsimp only [rank] at this
      rcases hm with (ht | hf) | hp
      · rw [ht, pi2_rk_pp_pt φ hk1] at this; omega
      · rw [hf, pi2_rk_pp_pf φ hk1] at this; omega
      · obtain ⟨p, hp'⟩ := (mem_pPads_iff φ k _).mp hp
        exact padsLocked_nonpad_partner hl (z := mkPp v) (fun _ h => by cases h) p hp'
  have hlit_not_lit : ∀ (v v' : Fin φ.numX) (p1 p2 : Bool),
      ¬ G.Adj (mkLit v p1) (mkLit v' p2) := fun v v' p1 p2 hadj => by
    have hm : mkLit v' p2 ∈ pi2Pref φ hk1 (mkLit v p1) := hadj
    cases p1 <;> cases p2 <;>
    · simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2Pref, List.append_assoc,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · simp [mkPt, mkPf, mkPp, mkPin] at h
      · exact not_mem_pP0 (fun _ h => by cases h) h
      · obtain ⟨_, _, _, heq⟩ := mem_xOccW_iff.mp h; cases heq
      · exact not_mem_pP1 (fun _ h => by cases h) h
      · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
  rcases a with i | p | ⟨v, nd⟩ | r
  · exact absurd hbp (hno_r i b)
  · exfalso; rcases b with _ | q | _ | _
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
    · exact hl.2.2 p q hbp
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
  · cases nd with
    | p => exact ⟨v, hpp_single v b hbp⟩
    | t =>
      rcases b with j | q | ⟨v', nd'⟩ | r
      · exact absurd (bp_symm hbp) (hno_r j _)
      · exact absurd (bp_symm hbp) (padsLocked_no_pad_nonpad_bp hk1 hl q (fun _ h => by cases h))
      · cases nd' with
        | p => exact ⟨v', hpp_single v' _ (bp_symm hbp)⟩
        | t => exact absurd hbp.1 (hlit_not_lit v v' true true)
        | f => exact absurd hbp.1 (hlit_not_lit v v' true false)
      · exact absurd hbp (hlr v true r)
    | f =>
      rcases b with j | q | ⟨v', nd'⟩ | r
      · exact absurd (bp_symm hbp) (hno_r j _)
      · exact absurd (bp_symm hbp) (padsLocked_no_pad_nonpad_bp hk1 hl q (fun _ h => by cases h))
      · cases nd' with
        | p => exact ⟨v', hpp_single v' _ (bp_symm hbp)⟩
        | t => exact absurd hbp.1 (hlit_not_lit v v' false true)
        | f => exact absurd hbp.1 (hlit_not_lit v v' false false)
      · exact absurd hbp (hlr v false r)
  · rcases b with j | q | ⟨v', nd'⟩ | r₂
    · exact absurd (bp_symm hbp) (hno_r j _)
    · exact absurd (bp_symm hbp) (padsLocked_no_pad_nonpad_bp hk1 hl q (fun _ h => by cases h))
    · cases nd' with
      | p => exact ⟨v', hpp_single v' _ (bp_symm hbp)⟩
      | t => exact absurd (bp_symm hbp) (hlr v' true r)
      | f => exact absurd (bp_symm hbp) (hlr v' false r)
    · exact absurd hbp (hrr r r₂)
private def crossEdgeSet {φ : QFormula} {k : ℕ} (μ : Matching (Pi2V φ k)) : Finset (QRealV φ) :=
  Finset.univ.filter fun r => ∃ v : Fin φ.numX, ∃ pol : Bool, μ.val (mkReal r) = mkLit v pol

private def singlePpSet {φ : QFormula} {k : ℕ} (μ : Matching (Pi2V φ k)) : Finset (Fin φ.numX) :=
  Finset.univ.filter fun v => μ.val (mkPp v) = mkPp v

private theorem pi2_reset_paired (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (x : Fin φ.numX → Bool)
    {μ₀ : Matching (Pi2V φ k)} (hl₀ : PadsLocked φ (by omega) μ₀) (hag₀ : PinAgrees x μ₀)
    (h01₀ : μ₀.val (mkR 0) = mkR 1) (h23₀ : μ₀.val (mkR 2) = mkR 3) :
    (∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ₀ μ' ∧
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ') ∨
    (∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ₀ μ' ∧
      PadsLocked φ (by omega) μ' ∧ ResetReady μ' ∧ PinAgrees x μ') := by
  classical
  have hk1 : 1 ≤ k := by omega
  let G := pi2Graph φ hk1
  have haux : ∀ (n : ℕ), ∀ (μ : Matching (Pi2V φ k)),
      (crossEdgeSet μ).card + (singlePpSet μ).card = n →
      PadsLocked φ hk1 μ → PinAgrees x μ →
      μ.val (mkR 0) = mkR 1 → μ.val (mkR 2) = mkR 3 →
      (∃ μ', KReachable G (pi2Profile φ hk1).rank k μ μ' ∧ IsKStable G (pi2Profile φ hk1).rank k μ') ∨
      (∃ μ', KReachable G (pi2Profile φ hk1).rank k μ μ' ∧ PadsLocked φ hk1 μ' ∧ ResetReady μ' ∧ PinAgrees x μ') := by
    intro n
    refine Nat.strongRecOn n fun n ih μ hmeas hl hag h01 h23 => ?_
    by_cases hstab : IsKStable G (pi2Profile φ hk1).rank k μ
    · exact Or.inl ⟨μ, Relation.ReflTransGen.refl, hstab⟩
    · -- Rule 1: single real
      by_cases hsr : ∃ r : QRealV φ, μ.val (mkReal r) = mkReal r
      · obtain ⟨r, hr⟩ := hsr
        exact Or.inr (reset_from_paired_single_real φ hk1 x hl hag h01 h23 hr)
      · push_neg at hsr
        -- Rule 2: {r₁, r} blocks
        by_cases hr1r : ∃ r : QRealV φ, IsKBlockingPair G (pi2Profile φ hk1).rank k μ (mkR 1) (mkReal r)
        · obtain ⟨r, hbp⟩ := hr1r
          let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
          have hl₁ := padsLocked_step hk1 hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
          have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
          have h10 : μ.val (mkR 1) = mkR 0 := by rw [← h01, μ.property]
          have h1_00 : μ₁.val (mkR 0) = mkR 0 := by
            have h := blockingMove_apply_old_left μ (G.ne_of_adj hbp.1) hbp.2.1 (by rw [h10]; simp [mkR])
            change μ₁.val (μ.val (mkR 1)) = μ.val (mkR 1) at h; rw [h10] at h; exact h
          have h1_23 : μ₁.val (mkR 2) = mkR 3 := by
            have hne2 : mkR 2 ≠ μ.val (mkReal r) := fun h => by
              have := congrArg μ.val h.symm; rw [μ.property, h23] at this; cases this
            rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR])
              (by rw [h10]; simp [mkR]) hne2, h23]
          obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
            reset_from_r2_r3_not_r0_r1 φ hk1 x hl₁ hag₁ h1_23 (by rw [h1_00]; simp [mkR])
          exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
        · push_neg at hr1r
          -- Rule 3: {r₁, r₂} inside QRealV blocks
          by_cases hrr : ∃ r₁ r₂ : QRealV φ, IsKBlockingPair G (pi2Profile φ hk1).rank k μ (mkReal r₁) (mkReal r₂)
          · obtain ⟨r₁, r₂, hbp⟩ := hrr
            let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
            have hl₁ := padsLocked_step hk1 hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
            have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
            have h1_01 : μ₁.val (mkR 0) = mkR 1 := by
              have hne1 : mkR 0 ≠ μ.val (mkReal r₁) := fun h => by
                have := congrArg μ.val h.symm; rw [μ.property, h01] at this; cases this
              have hne2 : mkR 0 ≠ μ.val (mkReal r₂) := fun h => by
                have := congrArg μ.val h.symm; rw [μ.property, h01] at this; cases this
              rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR]) hne1 hne2, h01]
            have h1_23 : μ₁.val (mkR 2) = mkR 3 := by
              have hne1 : mkR 2 ≠ μ.val (mkReal r₁) := fun h => by
                have := congrArg μ.val h.symm; rw [μ.property, h23] at this; cases this
              have hne2 : mkR 2 ≠ μ.val (mkReal r₂) := fun h => by
                have := congrArg μ.val h.symm; rw [μ.property, h23] at this; cases this
              rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR]) hne1 hne2, h23]
            rcases pi2_paired_real_partner_real_or_lit φ hk1 hl h01 h23 hsr r₁ with ⟨r₁', hr₁'⟩ | ⟨v₁, p₁, hlit₁⟩
            · have h1_s : μ₁.val (mkReal r₁') = mkReal r₁' := by
                have h := blockingMove_apply_old_left μ (G.ne_of_adj hbp.1) hbp.2.1 (hsr r₁)
                change μ₁.val (μ.val (mkReal r₁)) = μ.val (mkReal r₁) at h; rw [hr₁'] at h; exact h
              obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
                reset_from_paired_single_real φ hk1 x hl₁ hag₁ h1_01 h1_23 h1_s
              exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
            · rcases pi2_paired_real_partner_real_or_lit φ hk1 hl h01 h23 hsr r₂ with ⟨r₂', hr₂'⟩ | ⟨v₂, p₂, hlit₂⟩
              · have h1_s : μ₁.val (mkReal r₂') = mkReal r₂' := by
                  have h := blockingMove_apply_old_right μ (G.ne_of_adj hbp.1) hbp.2.1 (hsr r₂)
                  change μ₁.val (μ.val (mkReal r₂)) = μ.val (mkReal r₂) at h; rw [hr₂'] at h; exact h
                obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
                  reset_from_paired_single_real φ hk1 x hl₁ hag₁ h1_01 h1_23 h1_s
                exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
              · have hpp_eq : singlePpSet μ₁ = singlePpSet μ := by
                  ext v; simp only [singlePpSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hsame : μ₁.val (mkPp v) = μ.val (mkPp v) :=
                    blockingMove_apply_other μ _ _ (by simp [mkPp, mkPin]) (by simp [mkPp, mkPin])
                      (by rw [hlit₁]; cases p₁ <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
                      (by rw [hlit₂]; cases p₂ <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
                  rw [hsame]
                have hcr_ss : crossEdgeSet μ₁ ⊂ crossEdgeSet μ := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun r hr => ?_, fun heq => ?_⟩
                  · simp only [crossEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                    obtain ⟨v, pol, hrv⟩ := hr
                    by_cases hr1 : r = r₁
                    · subst hr1; rw [blockingMove_apply_left μ _ _] at hrv
                      cases pol <;> simp [mkLit, mkPt, mkPf, mkPin] at hrv
                    · by_cases hr2 : r = r₂
                      · subst hr2; rw [blockingMove_apply_right μ _ _] at hrv
                        cases pol <;> simp [mkLit, mkPt, mkPf, mkPin] at hrv
                      · have hsame : μ₁.val (mkReal r) = μ.val (mkReal r) :=
                          blockingMove_apply_other μ _ _
                            (fun h => hr1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                            (fun h => hr2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                            (by rw [hlit₁]; cases p₁ <;> simp [mkLit, mkPt, mkPf, mkPin])
                            (by rw [hlit₂]; cases p₂ <;> simp [mkLit, mkPt, mkPf, mkPin])
                        rw [hsame] at hrv; exact ⟨v, pol, hrv⟩
                  · have hin : r₁ ∈ crossEdgeSet μ :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, v₁, p₁, hlit₁⟩
                    have hin' : r₁ ∈ crossEdgeSet μ₁ := heq ▸ hin
                    obtain ⟨_, pol, hrv⟩ := (Finset.mem_filter.mp hin').2
                    rw [blockingMove_apply_left μ _ _] at hrv
                    cases pol <;> simp [mkLit, mkPt, mkPf, mkPin] at hrv
                have hlt : (crossEdgeSet μ₁).card + (singlePpSet μ₁).card < n := by
                  rw [← hmeas, hpp_eq]; exact Nat.add_lt_add_right (Finset.card_lt_card hcr_ss) _
                rcases ih _ hlt μ₁ rfl hl₁ hag₁ h1_01 h1_23 with ⟨μ', hr', hs'⟩ | ⟨μ', hr', hl', hrr', ha'⟩
                · exact Or.inl ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hs'⟩
                · exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
          · push_neg at hrr
            -- Rule 4: {mkLit v pol, mkReal r} blocks
            by_cases hlr : ∃ (v : Fin φ.numX) (pol : Bool) (r : QRealV φ),
                IsKBlockingPair G (pi2Profile φ hk1).rank k μ (mkLit v pol) (mkReal r)
            · obtain ⟨v, pol, r, hbp⟩ := hlr
              have hr_real : ∃ r' : QRealV φ, μ.val (mkReal r) = mkReal r' := by
                rcases pi2_paired_real_partner_real_or_lit φ hk1 hl h01 h23 hsr r with h | ⟨v', p', hlit⟩
                · exact h
                · exfalso
                  rcases r with y | ⟨c, nd⟩
                  · obtain ⟨hm, hnp, _⟩ := pi2_paired_real_partner_cases φ hk1 hl h01 h23 hsr (Sum.inl y)
                    rcases y with ⟨vy, iy, by_⟩
                    cases by_ <;>
                    · simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
                        List.not_mem_nil, or_false] at hm
                      rcases hm with h1 | hp0 | hocc | hp1 | h2
                      · rw [hlit] at h1; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h1
                      · exact not_mem_pP0 hnp hp0
                      · obtain ⟨_, _, _, heq⟩ := mem_yOccW_iff.mp hocc
                        rw [hlit] at heq; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at heq
                      · exact not_mem_pP1 hnp hp1
                      · rw [hlit] at h2; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h2
                  · cases nd with
                    | w j => exact pi2_paired_no_w_lit φ hk1 hl h01 h23 hsr hrr c j v' p' hlit
                    | d =>
                      obtain ⟨hm, hnp, _⟩ := pi2_paired_real_partner_cases φ hk1 hl h01 h23 hsr (Sum.inr (c, .d))
                      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
                        List.not_mem_nil, or_false, or_assoc] at hm
                      rcases hm with h | h | h | hp0 | h | hp1 | h
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP0 hnp hp0
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP1 hnp hp1
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                    | b =>
                      obtain ⟨hm, hnp, _⟩ := pi2_paired_real_partner_cases φ hk1 hl h01 h23 hsr (Sum.inr (c, .b))
                      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
                        List.not_mem_nil, or_false] at hm
                      rcases hm with h | hp0 | h | hp1
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP0 hnp hp0
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP1 hnp hp1
                    | c =>
                      obtain ⟨hm, hnp, _⟩ := pi2_paired_real_partner_cases φ hk1 hl h01 h23 hsr (Sum.inr (c, .c))
                      simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
                        List.not_mem_nil, or_false] at hm
                      rcases hm with h | hp0 | h | hp1
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP0 hnp hp0
                      · rw [hlit] at h; cases p' <;> simp [mkLit, mkPt, mkPf, mkPin] at h
                      · exact not_mem_pP1 hnp hp1
              obtain ⟨r', hr'⟩ := hr_real
              let μ₁ := blockingMove μ (G.ne_of_adj hbp.1) hbp.2.1
              have hl₁ := padsLocked_step hk1 hl hbp
                (fun _ h => by cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkP] at h)
                (fun _ h => by cases h)
              have hag₁ := pinAgrees_step hag hbp
                (fun _ h => by cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkPp] at h)
                (fun _ h => by cases h)
              have h1_01 : μ₁.val (mkR 0) = mkR 1 := by
                have hne1 : mkR 0 ≠ μ.val (mkLit v pol) := fun h => by
                  have := congrArg μ.val h.symm; rw [μ.property, h01] at this
                  cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkR] at this
                have hne2 : mkR 0 ≠ μ.val (mkReal r) := by rw [hr']; simp [mkR]
                rw [blockingMove_apply_other μ _ _
                  (by cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
                  (by simp [mkR]) hne1 hne2, h01]
              have h1_23 : μ₁.val (mkR 2) = mkR 3 := by
                have hne1 : mkR 2 ≠ μ.val (mkLit v pol) := fun h => by
                  have := congrArg μ.val h.symm; rw [μ.property, h23] at this
                  cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkR] at this
                have hne2 : mkR 2 ≠ μ.val (mkReal r) := by rw [hr']; simp [mkR]
                rw [blockingMove_apply_other μ _ _
                  (by cases pol <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
                  (by simp [mkR]) hne1 hne2, h23]
              have h1_s : μ₁.val (mkReal r') = mkReal r' := by
                have h := blockingMove_apply_old_right μ (G.ne_of_adj hbp.1) hbp.2.1 (hsr r)
                change μ₁.val (μ.val (mkReal r)) = μ.val (mkReal r) at h; rw [hr'] at h; exact h
              obtain ⟨μ', hr', hl', hrr', ha'⟩ :=
                reset_from_paired_single_real φ hk1 x hl₁ hag₁ h1_01 h1_23 h1_s
              exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
            · push_neg at hlr
              -- Rule 5: some blocking pair exists, so some mkPp v is single; lock it to mkLit v (x v)
              have hex_bp : ∃ a b : Pi2V φ k, IsKBlockingPair G (pi2Profile φ hk1).rank k μ a b := by
                by_contra hno; push_neg at hno; exact hstab ⟨hl.1, hno⟩
              obtain ⟨a, b, hbp_ex⟩ := hex_bp
              obtain ⟨v, hv_single⟩ := pi2_paired_bp_is_pp φ hk hl h01 h23 hr1r hrr hlr hbp_ex
              have hlit_single : μ.val (mkLit v (x v)) = mkLit v (x v) := by
                rcases hl.1 (mkLit v (x v)) with hs | hadj
                · exact hs
                · exfalso
                  have hnp := padsLocked_nonpad_partner hl (z := mkLit v (x v))
                    (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkP] at h)
                  have hm : μ.val (mkLit v (x v)) ∈ pi2Pref φ hk1 (mkLit v (x v)) := hadj
                  have hcases : μ.val (mkLit v (x v)) = mkPp v ∨ μ.val (mkLit v (x v)) ∈ pP0 φ k ∨
                      μ.val (mkLit v (x v)) ∈ xOccW φ k v (x v) ∨ μ.val (mkLit v (x v)) ∈ pP1 φ k ∨
                      μ.val (mkLit v (x v)) ∈ pP2 φ k := by
                    cases hxv : x v <;> simp only [hxv, mkLit, Bool.false_eq_true, ↓reduceIte,
                      pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
                      List.not_mem_nil, or_false] at hm ⊢ <;> tauto
                  rcases hcases with hpp | hp0 | hx | hp1 | hp2
                  · have := congrArg μ.val hpp; rw [μ.property, hv_single] at this
                    cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPp, mkPin] at this
                  · exact not_mem_pP0 hnp hp0
                  · obtain ⟨c, j, _, heq⟩ := mem_xOccW_iff.mp hx
                    have h1 := congrArg μ.val heq; rw [μ.property] at h1
                    exact pi2_paired_no_w_lit φ hk1 hl h01 h23 hsr hrr c j v (x v) h1.symm
                  · exact not_mem_pP1 hnp hp1
                  · obtain ⟨p, hp⟩ := mem_pP2_isPad hp2; exact hnp p hp
              have hbp5 : IsKBlockingPair G (pi2Profile φ hk1).rank k μ (mkPp v) (mkLit v (x v)) := by
                refine ⟨by cases x v <;> simp [G, listGraph, pi2Pref, mkLit],
                  by rw [hv_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin],
                  ?_, ?_⟩
                · rw [hv_single, pi2_rk_pp_self φ hk1]
                  cases hxv : x v
                  · simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2_rk_pp_pf φ hk1]; omega
                  · simp only [mkLit, ↓reduceIte, pi2_rk_pp_pt φ hk1]; omega
                · rw [hlit_single, pi2_rk_lit_pp φ hk1]
                  have := pi2_rk_lit_self_ge φ hk1 v (x v); omega
              let μ₁ := blockingMove μ (G.ne_of_adj hbp5.1) hbp5.2.1
              have hl₁ := padsLocked_step hk1 hl hbp5 (fun _ h => by cases h)
                (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkP] at h)
              have hag₁ := pinAgrees_step hag hbp5
                (fun w hw => by
                  have hvw : v = w := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hw)))).1
                  subst hvw; cases hxv : x v <;> simp [mkLit, mkPt, mkPf, mkPin])
                (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkPp] at h)
              have h1_01 : μ₁.val (mkR 0) = mkR 1 := by
                rw [blockingMove_apply_other μ _ _ (by simp [mkR])
                  (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
                  (by rw [hv_single]; simp [mkR])
                  (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR]), h01]
              have h1_23 : μ₁.val (mkR 2) = mkR 3 := by
                rw [blockingMove_apply_other μ _ _ (by simp [mkR])
                  (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
                  (by rw [hv_single]; simp [mkR])
                  (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR]), h23]
              have hcr_eq : crossEdgeSet μ₁ = crossEdgeSet μ := by
                ext r; simp only [crossEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
                have hsame : μ₁.val (mkReal r) = μ.val (mkReal r) :=
                  blockingMove_apply_other μ _ _ (by simp [mkPp, mkPin])
                    (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPin])
                    (by rw [hv_single]; simp [mkPp, mkPin])
                    (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin])
                rw [hsame]
              have hpp_ss : singlePpSet μ₁ ⊂ singlePpSet μ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun w hw => ?_, fun heq => ?_⟩
                · simp only [singlePpSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                  by_cases hvw : w = v
                  · subst hvw; exact hv_single
                  · have hsame : μ₁.val (mkPp w) = μ.val (mkPp w) :=
                      blockingMove_apply_other μ _ _
                        (fun h => hvw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).1)
                        (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
                        (by rw [hv_single]; intro h
                            exact hvw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).1)
                        (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
                    rw [hsame] at hw; exact hw
                · have hin : v ∈ singlePpSet μ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_single⟩
                  have hin' : v ∈ singlePpSet μ₁ := heq ▸ hin
                  have hself := (Finset.mem_filter.mp hin').2
                  rw [blockingMove_apply_left μ _ _] at hself
                  cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPp, mkPin] at hself
              have hlt : (crossEdgeSet μ₁).card + (singlePpSet μ₁).card < n := by
                rw [← hmeas, hcr_eq]; exact Nat.add_lt_add_left (Finset.card_lt_card hpp_ss) _
              rcases ih _ hlt μ₁ rfl hl₁ hag₁ h1_01 h1_23 with ⟨μ', hr', hs'⟩ | ⟨μ', hr', hl', hrr', ha'⟩
              · exact Or.inl ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp5) hr', hs'⟩
              · exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp5) hr', hl', hrr', ha'⟩
  exact haux _ μ₀ rfl hl₀ hag₀ h01₀ h23₀

/-- Reset preparation phase: from `PadsLocked ∧ PinAgrees x`, reach either a `k`-stable matching
or `PadsLocked ∧ ResetReady ∧ PinAgrees x` (`k ≥ 2`). -/
theorem pi2_stage2_reset (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ (by omega) μ) (hag : PinAgrees x μ) :
    (∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ μ' ∧
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ') ∨
    (∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ μ' ∧
      PadsLocked φ (by omega) μ' ∧ ResetReady μ' ∧ PinAgrees x μ') := by
  have hk1 : 1 ≤ k := by omega
  by_cases h30 : μ.val (mkR 3) = mkR 0
  · exact Or.inr (reset_from_r3_r0 φ hk1 x hl hag h30)
  · by_cases h32 : μ.val (mkR 3) = mkR 2
    · have h23 : μ.val (mkR 2) = mkR 3 := by rw [← h32, μ.property]
      by_cases h01 : μ.val (mkR 0) = mkR 1
      · exact pi2_reset_paired φ hk x hl hag h01 h23
      · exact Or.inr (reset_from_r2_r3_not_r0_r1 φ hk1 x hl hag h23 h01)
    · have h2ne3 : μ.val (mkR 2) ≠ mkR 3 := fun h =>
        h32 (by rw [← h, μ.property])
      have hr2 : k + 1 ≤ (pi2Profile φ hk1).rank (mkR 2) (μ.val (mkR 2)) :=
        pi2_rk_r2_non3_ge φ hk1 (hl.1 (mkR 2)) h2ne3 (padsLocked_nonpad_partner hl (fun _ h => by cases h))
      have hr3 : 2 * k + 1 ≤ (pi2Profile φ hk1).rank (mkR 3) (μ.val (mkR 3)) :=
        pi2_rk_r3_non02_ge φ hk1 (hl.1 (mkR 3)) h30 h32 (padsLocked_nonpad_partner hl (fun _ h => by cases h))
      have hbp : IsKBlockingPair (pi2Graph φ hk1) (pi2Profile φ hk1).rank k μ (mkR 2) (mkR 3) :=
        ⟨by simp [pi2Graph, listGraph, pi2Pref], h2ne3,
         by rw [pi2_rk_r2_r3 φ hk1]; omega, by rw [pi2_rk_r3_r2 φ hk1]; omega⟩
      let μ₁ := blockingMove μ ((pi2Graph φ hk1).ne_of_adj hbp.1) hbp.2.1
      have hl₁ := padsLocked_step hk1 hl hbp (fun _ h => by cases h) (fun _ h => by cases h)
      have hag₁ := pinAgrees_step hag hbp (fun _ h => by cases h) (fun _ h => by cases h)
      have h1_23 : μ₁.val (mkR 2) = mkR 3 := blockingMove_apply_left μ _ _
      by_cases h01 : μ₁.val (mkR 0) = mkR 1
      · rcases pi2_reset_paired φ hk x hl₁ hag₁ h01 h1_23 with ⟨μ', hr', hs'⟩ | ⟨μ', hr', hl', hrr', ha'⟩
        · exact Or.inl ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hs'⟩
        · exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩
      · obtain ⟨μ', hr', hl', hrr', ha'⟩ := reset_from_r2_r3_not_r0_r1 φ hk1 x hl₁ hag₁ h1_23 h01
        exact Or.inr ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp) hr', hl', hrr', ha'⟩

private def matchedRealSet {φ : QFormula} {k : ℕ} (μ : Matching (Pi2V φ k)) : Finset (QRealV φ) :=
  Finset.univ.filter fun r => μ.val (mkReal r) ≠ mkReal r

private theorem pi2_clear_step (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hr : ResetReady μ) (hag : PinAgrees x μ)
    {rx : QRealV φ} (hmatch : μ.val (mkReal rx) ≠ mkReal rx) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' ∧
      (matchedRealSet μ').card < (matchedRealSet μ).card := by
  have h32 : μ.val (mkR 3) = mkR 2 := by rw [← hr.2.2, μ.property]
  have hrx_ne0 : μ.val (mkReal rx) ≠ mkR 0 := fun h => by
    have := congrArg μ.val h; rw [μ.property, hr.1] at this; cases this
  have hrx_rk : k + 1 ≤ (pi2Profile φ hk).rank (mkReal rx) (μ.val (mkReal rx)) :=
    pi2_rk_real_nonr0_ge φ hk rx (hl.1 (mkReal rx)) hrx_ne0
      (padsLocked_nonpad_partner hl (fun _ h => by cases h))
  -- Step 1: {r₀, rx}
  have hbp1 : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ (mkR 0) (mkReal rx) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref, mem_pReals_iff],
     by rw [hr.1]; simp [mkR, mkReal],
     by rw [hr.1]; have := pi2_rk_r0_real_self_gap φ hk rx; omega,
     by rw [pi2_rk_real_r0 φ hk rx]; omega⟩
  let μ₁ := blockingMove μ ((pi2Graph φ hk).ne_of_adj hbp1.1) hbp1.2.1
  have hl₁ := padsLocked_step hk hl hbp1 (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₁ := pinAgrees_step hag hbp1 (fun _ h => by cases h) (fun _ h => by cases h)
  have h1_0x : μ₁.val (mkR 0) = mkReal rx := blockingMove_apply_left μ _ _
  have h1_11 : μ₁.val (mkR 1) = mkR 1 := by
    have hne : mkR 1 ≠ μ.val (mkReal rx) := fun h => by
      have := congrArg μ.val h.symm; rw [μ.property, hr.2.1] at this; cases this
    rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR, mkReal])
      (by rw [hr.1]; simp [mkR]) hne, hr.2.1]
  have h1_32 : μ₁.val (mkR 3) = mkR 2 := by
    have hne : mkR 3 ≠ μ.val (mkReal rx) := fun h => by
      have := congrArg μ.val h.symm; rw [μ.property, h32] at this; cases this
    rw [blockingMove_apply_other μ _ _ (by simp [mkR]) (by simp [mkR, mkReal])
      (by rw [hr.1]; simp [mkR]) hne, h32]
  have h1_real_sub : ∀ r : QRealV φ, r ≠ rx → μ.val (mkReal r) = mkReal r →
      μ₁.val (mkReal r) = mkReal r := fun r hnr hrs => by
    have hne : mkReal r ≠ μ.val (mkReal rx) := fun h => by
      have := congrArg μ.val h.symm; rw [μ.property, hrs] at this
      exact hnr (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj this.symm)))
    rw [blockingMove_apply_other μ _ _ (by simp [mkR])
      (fun h => hnr (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
      (by rw [hr.1]; simp [mkR]) hne, hrs]
  -- Step 2: {r₃, r₀}
  have h1_r0_ge : 2 * k + 2 ≤ (pi2Profile φ hk).rank (mkR 0) (μ₁.val (mkR 0)) :=
    pi2_rk_r0_non123_ge φ hk (hl₁.1 (mkR 0))
      (by rw [h1_0x]; simp [mkR, mkReal]) (by rw [h1_0x]; simp [mkR, mkReal])
      (by rw [h1_0x]; simp [mkR, mkReal]) (fun _ h => by rw [h1_0x] at h; cases h)
  have hbp2 : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₁ (mkR 3) (mkR 0) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h1_32]; simp [mkR],
     by rw [h1_32, pi2_rk_r3_r0 φ hk, pi2_rk_r3_r2 φ hk]; omega,
     by rw [pi2_rk_r0_r3 φ hk]; omega⟩
  let μ₂ := blockingMove μ₁ ((pi2Graph φ hk).ne_of_adj hbp2.1) hbp2.2.1
  have hl₂ := padsLocked_step hk hl₁ hbp2 (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₂ := pinAgrees_step hag₁ hbp2 (fun _ h => by cases h) (fun _ h => by cases h)
  have h2_30 : μ₂.val (mkR 3) = mkR 0 := blockingMove_apply_left μ₁ _ _
  have h2_11 : μ₂.val (mkR 1) = mkR 1 := by
    rw [blockingMove_apply_other μ₁ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [h1_32]; simp [mkR]) (by rw [h1_0x]; simp [mkR, mkReal]), h1_11]
  have h2_22 : μ₂.val (mkR 2) = mkR 2 := by
    have h := blockingMove_apply_old_left μ₁ ((pi2Graph φ hk).ne_of_adj hbp2.1) hbp2.2.1
      (by rw [h1_32]; simp [mkR])
    change μ₂.val (μ₁.val (mkR 3)) = μ₁.val (mkR 3) at h; rw [h1_32] at h; exact h
  have h2_xx : μ₂.val (mkReal rx) = mkReal rx := by
    have h := blockingMove_apply_old_right μ₁ ((pi2Graph φ hk).ne_of_adj hbp2.1) hbp2.2.1
      (by rw [h1_0x]; simp [mkR, mkReal])
    change μ₂.val (μ₁.val (mkR 0)) = μ₁.val (mkR 0) at h; rw [h1_0x] at h; exact h
  have h2_real : ∀ r : QRealV φ, r ≠ rx → μ₂.val (mkReal r) = μ₁.val (mkReal r) := fun r hnr =>
    blockingMove_apply_other μ₁ _ _ (by simp [mkR, mkReal]) (by simp [mkR, mkReal])
      (by rw [h1_32]; simp [mkR, mkReal])
      (by rw [h1_0x]; intro h; exact hnr (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
  -- Step 3: {r₁, r₂}
  have hr1_2 : k + 1 ≤ (pi2Profile φ hk).rank (mkR 1) (μ₂.val (mkR 1)) :=
    pi2_rk_r1_non2_ge φ hk (hl₂.1 (mkR 1)) (by rw [h2_11]; simp [mkR])
      (fun _ h => by rw [h2_11] at h; cases h)
  have hbp3 : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₂ (mkR 1) (mkR 2) :=
    ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [h2_11]; simp [mkR],
     by rw [pi2_rk_r1_r2 φ hk]; omega,
     by rw [h2_22, pi2_rk_r2_r1 φ hk, pi2_rk_r2_self φ hk]; omega⟩
  let μ₃ := blockingMove μ₂ ((pi2Graph φ hk).ne_of_adj hbp3.1) hbp3.2.1
  have hl₃ := padsLocked_step hk hl₂ hbp3 (fun _ h => by cases h) (fun _ h => by cases h)
  have hag₃ := pinAgrees_step hag₂ hbp3 (fun _ h => by cases h) (fun _ h => by cases h)
  have h3_30 : μ₃.val (mkR 3) = mkR 0 := by
    rw [blockingMove_apply_other μ₂ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [h2_11]; simp [mkR]) (by rw [h2_22]; simp [mkR]), h2_30]
  have h3_21 : μ₃.val (mkR 2) = mkR 1 := blockingMove_apply_right μ₂ _ _
  have h3_real : ∀ r : QRealV φ, μ₃.val (mkReal r) = μ₂.val (mkReal r) := fun r =>
    blockingMove_apply_other μ₂ _ _ (by simp [mkR, mkReal]) (by simp [mkR, mkReal])
      (by rw [h2_11]; simp [mkR, mkReal]) (by rw [h2_22]; simp [mkR, mkReal])
  -- Steps 4-5: reset {r₀, r₂}, {r₂, r₃}
  obtain ⟨μ', hr', hl', hrr', hag', hreal'⟩ := reset_from_r3_r0_r2_r1 φ hk x hl₃ hag₃ h3_30 h3_21
  have hss : matchedRealSet μ' ⊂ matchedRealSet μ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hrm => ?_, fun heq => ?_⟩
    · simp only [matchedRealSet, Finset.mem_filter, Finset.mem_univ, true_and] at hrm ⊢
      intro hrs
      by_cases hrrx : r = rx
      · subst hrrx; exact hmatch hrs
      · rw [hreal' r, h3_real r, h2_real r hrrx, h1_real_sub r hrrx hrs] at hrm; exact hrm rfl
    · have hrx_in : rx ∈ matchedRealSet μ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ rx, hmatch⟩
      have hrx_in' : rx ∈ matchedRealSet μ' := heq ▸ hrx_in
      have hne' := (Finset.mem_filter.mp hrx_in').2
      rw [hreal' rx, h3_real rx, h2_xx] at hne'; exact hne' rfl
  exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl.1 hbp1)
    (Relation.ReflTransGen.head (kStep_of_bp hl₁.1 hbp2)
      (Relation.ReflTransGen.head (kStep_of_bp hl₂.1 hbp3) hr')),
    hl', hrr', hag', Finset.card_lt_card hss⟩

/-- Clearing phase: from `PadsLocked ∧ ResetReady ∧ PinAgrees x`, unmatch every `r : QRealV φ`
while preserving `PadsLocked ∧ ResetReady ∧ PinAgrees x`. -/
theorem pi2_stage3_clear (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hr : ResetReady μ) (hag : PinAgrees x μ) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' ∧
      (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal r) := by
  have haux : ∀ (n : ℕ) (μ₀ : Matching (Pi2V φ k)),
      (matchedRealSet μ₀).card ≤ n → PadsLocked φ hk μ₀ → ResetReady μ₀ → PinAgrees x μ₀ →
      ∃ μ', KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀ μ' ∧
        PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinAgrees x μ' ∧
        (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal r) := by
    intro n; induction n with
    | zero =>
      intro μ₀ hcard hl₀ hr₀ hag₀
      refine ⟨μ₀, Relation.ReflTransGen.refl, hl₀, hr₀, hag₀, fun r => ?_⟩
      by_contra hne
      have hmem : r ∈ matchedRealSet μ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
    | succ n ih =>
      intro μ₀ hcard hl₀ hr₀ hag₀
      by_cases hall : ∀ r : QRealV φ, μ₀.val (mkReal r) = mkReal r
      · exact ⟨μ₀, Relation.ReflTransGen.refl, hl₀, hr₀, hag₀, hall⟩
      · push_neg at hall; obtain ⟨rx, hmatch⟩ := hall
        obtain ⟨μ₁, hr₁, hl₁, hrr₁, hag₁, hlt⟩ := pi2_clear_step φ hk x hl₀ hr₀ hag₀ hmatch
        obtain ⟨μ', hr', hl', hrr', hag', hall'⟩ := ih μ₁ (by omega) hl₁ hrr₁ hag₁
        exact ⟨μ', Relation.ReflTransGen.trans hr₁ hr', hl', hrr', hag', hall'⟩
  exact haux (matchedRealSet μ).card μ le_rfl hl hr hag

private theorem pi2_rk_real_core_lt_r1 (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (r : QRealV φ)
    {z : Pi2V φ k} (hz : z ∈ pi2RealCore φ k r) :
    (pi2Profile φ hk).rank (mkReal r) z < (pi2Profile φ hk).rank (mkReal r) (mkR 1) := by
  letI : BEq (Pi2V φ k) := instBEqOfDecidableEq
  have h1 : pi2Pref φ hk (mkReal r) =
      ([mkR 0] ++ pPb φ k ++ pi2RealCore φ k r) ++ ([mkR 1] ++ pP2' φ k) := by
    simp [pi2Pref, List.append_assoc]
  have hmem : z ∈ [mkR 0] ++ pPb φ k ++ pi2RealCore φ k r := by simp [hz]
  have hne : z ≠ mkReal r := fun heq =>
    pi2Pref_irrefl φ hk (mkReal r) (by rw [h1]; exact List.mem_append_left _ (heq ▸ hmem))
  have hrk : (pi2Profile φ hk).rank (mkReal r) z =
      ([mkR 0] ++ pPb φ k ++ pi2RealCore φ k r).idxOf z + 1 := by
    rw [pi2Profile_rank, listRank, if_neg hne, h1, if_pos (List.mem_append_left _ hmem),
      List.idxOf_append_of_mem hmem]
  have hlt : ([mkR 0] ++ pPb φ k ++ pi2RealCore φ k r).idxOf z <
      ([mkR 0] ++ pPb φ k ++ pi2RealCore φ k r).length := List.idxOf_lt_length_iff.mpr hmem
  rw [hrk, pi2_rk_real_r1 φ hk r]
  simp only [List.length_append, List.length_cons, List.length_nil, pPb_length φ hk] at hlt
  omega

/-- All universal pin vertices `p_v` are locked to their `x`-assigned literal `mkLit v (x v)`. -/
private def PinsLocked {φ : QFormula} {k : ℕ} (x : Fin φ.numX → Bool)
    (μ : Matching (Pi2V φ k)) : Prop :=
  ∀ v : Fin φ.numX, μ.val (mkPp v) = mkLit v (x v)

private theorem pinsLocked_other_lit_single {φ : QFormula} {k : ℕ} (hk : 1 ≤ k)
    {x : Fin φ.numX → Bool} {μ : Matching (Pi2V φ k)}
    (hl : PadsLocked φ hk μ) (hp : PinsLocked x μ)
    (hsingle : ∀ r : QRealV φ, μ.val (mkReal r) = mkReal r) (v : Fin φ.numX) :
    μ.val (mkLit v (!x v)) = mkLit v (!x v) := by
  rcases hl.1 (mkLit v (!x v)) with hs | hadj
  · exact hs
  · exfalso
    have hnp := padsLocked_nonpad_partner hl (z := mkLit v (!x v))
      (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkP] at h)
    have hm : μ.val (mkLit v (!x v)) ∈ pi2Pref φ hk (mkLit v (!x v)) := hadj
    have hcases : μ.val (mkLit v (!x v)) = mkPp v ∨ μ.val (mkLit v (!x v)) ∈ pP0 φ k ∨
        μ.val (mkLit v (!x v)) ∈ xOccW φ k v (!x v) ∨ μ.val (mkLit v (!x v)) ∈ pP1 φ k ∨
        μ.val (mkLit v (!x v)) ∈ pP2 φ k := by
      cases hxv : x v <;> simp only [hxv, Bool.not_false, Bool.not_true, mkLit, Bool.false_eq_true,
        ↓reduceIte, pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm ⊢ <;> tauto
    rcases hcases with hpp | hp0 | hx | hp1 | hp2
    · have := congrArg μ.val hpp; rw [μ.property, hp v] at this
      cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin] at this
    · exact not_mem_pP0 hnp hp0
    · obtain ⟨c, j, _, heq⟩ := mem_xOccW_iff.mp hx
      have := congrArg μ.val heq; rw [μ.property, hsingle (Sum.inr (c, .w j))] at this
      cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkReal] at this
    · exact not_mem_pP1 hnp hp1
    · obtain ⟨p, hpe⟩ := mem_pP2_isPad hp2; exact hnp p hpe

private theorem pi2_lock_pins (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : Fin φ.numX → Bool)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hr : ResetReady μ) (hag : PinAgrees x μ)
    (hsingle : ∀ r : QRealV φ, μ.val (mkReal r) = mkReal r) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinsLocked x μ' ∧
      (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal r) := by
  classical
  have haux : ∀ (n : ℕ) (μ₀ : Matching (Pi2V φ k)),
      (singlePpSet μ₀).card ≤ n →
      PadsLocked φ hk μ₀ → ResetReady μ₀ → PinAgrees x μ₀ →
      (∀ r : QRealV φ, μ₀.val (mkReal r) = mkReal r) →
      ∃ μ', KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀ μ' ∧
        PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinsLocked x μ' ∧
        (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal r) := by
    intro n; induction n with
    | zero =>
      intro μ₀ hcard hl₀ hr₀ hag₀ hs₀
      refine ⟨μ₀, Relation.ReflTransGen.refl, hl₀, hr₀, fun v => ?_, hs₀⟩
      have hne_self : μ₀.val (mkPp v) ≠ mkPp v := fun heq => by
        have hmem : v ∈ singlePpSet μ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩
        have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      rcases hl₀.1 (mkPp v) with hself | hadj
      · exact absurd hself hne_self
      · have hnp := padsLocked_nonpad_partner hl₀ (z := mkPp v) (fun _ h => by cases h)
        have hm : μ₀.val (mkPp v) ∈ [mkPt v, mkPf v] ++ pPads φ k := hadj
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (ht | hf) | hp
        · cases hxv : x v
          · exact absurd (by simpa [hxv, mkLit] using ht) (hag₀ v)
          · simpa [mkLit] using ht
        · cases hxv : x v
          · simpa [mkLit] using hf
          · exact absurd (by simpa [hxv, mkLit] using hf) (hag₀ v)
        · obtain ⟨p, hpe⟩ := (mem_pPads_iff φ k _).mp hp; exact absurd hpe (hnp p)
    | succ n ih =>
      intro μ₀ hcard hl₀ hr₀ hag₀ hs₀
      by_cases hex : ∃ v : Fin φ.numX, μ₀.val (mkPp v) = mkPp v
      · obtain ⟨v, hv_single⟩ := hex
        have hlit_single : μ₀.val (mkLit v (x v)) = mkLit v (x v) := by
          rcases hl₀.1 (mkLit v (x v)) with hs | hadj
          · exact hs
          · exfalso
            have hnp := padsLocked_nonpad_partner hl₀ (z := mkLit v (x v))
              (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkP] at h)
            have hm : μ₀.val (mkLit v (x v)) ∈ pi2Pref φ hk (mkLit v (x v)) := hadj
            have hcases : μ₀.val (mkLit v (x v)) = mkPp v ∨ μ₀.val (mkLit v (x v)) ∈ pP0 φ k ∨
                μ₀.val (mkLit v (x v)) ∈ xOccW φ k v (x v) ∨ μ₀.val (mkLit v (x v)) ∈ pP1 φ k ∨
                μ₀.val (mkLit v (x v)) ∈ pP2 φ k := by
              cases hxv : x v <;> simp only [hxv, mkLit, Bool.false_eq_true, ↓reduceIte,
                pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hm ⊢ <;> tauto
            rcases hcases with hpp | hp0 | hx | hp1 | hp2
            · have := congrArg μ₀.val hpp; rw [μ₀.property, hv_single] at this
              cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPp, mkPin] at this
            · exact not_mem_pP0 hnp hp0
            · obtain ⟨c, j, _, heq⟩ := mem_xOccW_iff.mp hx
              have := congrArg μ₀.val heq; rw [μ₀.property, hs₀ (Sum.inr (c, .w j))] at this
              cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkReal] at this
            · exact not_mem_pP1 hnp hp1
            · obtain ⟨p, hpe⟩ := mem_pP2_isPad hp2; exact hnp p hpe
        have hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀
            (mkPp v) (mkLit v (x v)) := by
          refine ⟨by cases x v <;> simp [pi2Graph, listGraph, pi2Pref, mkLit],
            by rw [hv_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin], ?_, ?_⟩
          · rw [hv_single, pi2_rk_pp_self φ hk]
            cases hxv : x v
            · simp only [mkLit, Bool.false_eq_true, ↓reduceIte, pi2_rk_pp_pf φ hk]; omega
            · simp only [mkLit, ↓reduceIte, pi2_rk_pp_pt φ hk]; omega
          · rw [hlit_single, pi2_rk_lit_pp φ hk]
            have := pi2_rk_lit_self_ge φ hk v (x v); omega
        let μ₁ := blockingMove μ₀ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
        have hl₁ := padsLocked_step hk hl₀ hbp (fun _ h => by cases h)
          (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkP] at h)
        have hag₁ := pinAgrees_step hag₀ hbp
          (fun w hw => by
            have hvw : v = w := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hw)))).1
            subst hvw; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin])
          (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin, mkPp] at h)
        have hsameR : ∀ i : Fin 4, μ₁.val (mkR i) = μ₀.val (mkR i) := fun i =>
          blockingMove_apply_other μ₀ _ _ (by simp [mkR])
            (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
            (by rw [hv_single]; simp [mkR])
            (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin, mkR])
        have hr₁ : ResetReady μ₁ := ⟨by rw [hsameR 0, hr₀.1], by rw [hsameR 1, hr₀.2.1],
          by rw [hsameR 2, hr₀.2.2]⟩
        have hs₁ : ∀ r : QRealV φ, μ₁.val (mkReal r) = mkReal r := fun r => by
          rw [blockingMove_apply_other μ₀ _ _ (by simp [mkPp, mkPin])
            (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPin])
            (by rw [hv_single]; simp [mkPp, mkPin])
            (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPin]), hs₀ r]
        have hss : singlePpSet μ₁ ⊂ singlePpSet μ₀ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [singlePpSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            by_cases hvw : w = v
            · subst hvw; exact hv_single
            · have hsame : μ₁.val (mkPp w) = μ₀.val (mkPp w) :=
                blockingMove_apply_other μ₀ _ _
                  (fun h => hvw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).1)
                  (by cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
                  (by rw [hv_single]; intro h
                      exact hvw (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).1)
                  (by rw [hlit_single]; cases x v <;> simp [mkLit, mkPt, mkPf, mkPp, mkPin])
              rw [hsame] at hw; exact hw
          · have hin : v ∈ singlePpSet μ₁ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_single⟩
            have hself := (Finset.mem_filter.mp hin).2
            rw [blockingMove_apply_left μ₀ _ _] at hself
            cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPp, mkPin] at hself
        have hlt := Finset.card_lt_card hss
        obtain ⟨μ', hr', hl', hrr', hp', hs'⟩ := ih μ₁ (by omega) hl₁ hr₁ hag₁ hs₁
        exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl₀.1 hbp) hr', hl', hrr', hp', hs'⟩
      · push_neg at hex
        have hzero : (singlePpSet μ₀).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv; exact hex v (Finset.mem_filter.mp hv).2
        exact ih μ₀ (by omega) hl₀ hr₀ hag₀ hs₀
  exact haux (singlePpSet μ).card μ le_rfl hl hr hag hsingle

/-- Chosen satisfying literal slot for clause `c` under `(x, y)`. -/
private noncomputable def satSlot {φ : QFormula} {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    (hholds : φ.Holds x y) (c : Fin φ.clauses.length) : Fin 3 :=
  Classical.choose (hholds c)

private theorem satSlot_spec {φ : QFormula} {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool}
    (hholds : φ.Holds x y) (c : Fin φ.clauses.length) :
    Sum.elim x y (φ.clauses[c] (satSlot hholds c)).1 = (φ.clauses[c] (satSlot hholds c)).2 :=
  Classical.choose_spec (hholds c)

/-- Target fixed-point-free involution on `QRealV φ` determined by `(x, y)` with `φ.Holds x y`. -/
private noncomputable def pi2TargetReal (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) : QRealV φ → QRealV φ
  | Sum.inl ⟨v, i, true⟩ =>
    if y v then Sum.inl ⟨v, i, false⟩
    else Sum.inl ⟨v, cycPrev (two_le_yVarLen φ v) i, false⟩
  | Sum.inl ⟨v, i, false⟩ =>
    if y v then Sum.inl ⟨v, i, true⟩
    else Sum.inl ⟨v, cycNext (two_le_yVarLen φ v) i, true⟩
  | Sum.inr (c, .d) => Sum.inr (c, .w (satSlot hholds c))
  | Sum.inr (c, .b) => Sum.inr (c, .c)
  | Sum.inr (c, .c) => Sum.inr (c, .b)
  | Sum.inr (c, .w j) =>
    if j = satSlot hholds c then Sum.inr (c, .d)
    else if j = satSlot hholds c + 1 then Sum.inr (c, .w (satSlot hholds c + 2))
    else Sum.inr (c, .w (satSlot hholds c + 1))

private theorem pi2TargetReal_invol (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    pi2TargetReal φ hholds (pi2TargetReal φ hholds r) = r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;>
      simp [pi2TargetReal, hyv, cycPrev_cycNext, cycNext_cycPrev]
  · cases nd with
    | d => simp [pi2TargetReal]
    | b => simp [pi2TargetReal]
    | c => simp [pi2TargetReal]
    | w j =>
      generalize hs : satSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp [pi2TargetReal, hs]

private theorem pi2TargetReal_ne (φ : QFormula) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    pi2TargetReal φ hholds r ≠ r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;> simp [pi2TargetReal, hyv]
  · cases nd with
    | d => simp [pi2TargetReal]
    | b => simp [pi2TargetReal]
    | c => simp [pi2TargetReal]
    | w j =>
      generalize hs : satSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp [pi2TargetReal, hs]

private theorem pi2TargetReal_mem_core (φ : QFormula) (k : ℕ) {x : Fin φ.numX → Bool}
    {y : Fin φ.numY → Bool} (hholds : φ.Holds x y) (r : QRealV φ) :
    mkReal (pi2TargetReal φ hholds r) ∈ pi2RealCore φ k r := by
  rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;> cases hyv : y v <;> simp [pi2TargetReal, pi2RealCore, hyv, mkYU, mkYV]
  · cases nd with
    | d =>
      simp only [pi2TargetReal, pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons]
      generalize satSlot hholds c = s
      fin_cases s <;> simp [mkCl]
    | b => simp [pi2TargetReal, pi2RealCore, mkCl]
    | c => simp [pi2TargetReal, pi2RealCore, mkCl]
    | w j =>
      simp only [pi2TargetReal, pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons]
      generalize hs : satSlot hholds c = s
      fin_cases j <;> fin_cases s <;> simp [mkCl]

private def singleRealSet {φ : QFormula} {k : ℕ} (μ : Matching (Pi2V φ k)) : Finset (QRealV φ) :=
  Finset.univ.filter fun r => μ.val (mkReal r) = mkReal r

private theorem pi2_rebuild_reals (φ : QFormula) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ hk μ) (hr : ResetReady μ)
    (hp : PinsLocked x μ) (hsingle : ∀ r : QRealV φ, μ.val (mkReal r) = mkReal r) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ μ' ∧
      PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinsLocked x μ' ∧
      (∀ v : Fin φ.numX, μ'.val (mkLit v (!x v)) = mkLit v (!x v)) ∧
      (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal (pi2TargetReal φ hholds r)) := by
  classical
  let t := pi2TargetReal φ hholds
  have haux : ∀ (n : ℕ) (μ₀ : Matching (Pi2V φ k)),
      (singleRealSet μ₀).card ≤ n →
      PadsLocked φ hk μ₀ → ResetReady μ₀ → PinsLocked x μ₀ →
      (∀ v : Fin φ.numX, μ₀.val (mkLit v (!x v)) = mkLit v (!x v)) →
      (∀ r : QRealV φ, μ₀.val (mkReal r) = mkReal r ∨ μ₀.val (mkReal r) = mkReal (t r)) →
      ∃ μ', KReachable (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀ μ' ∧
        PadsLocked φ hk μ' ∧ ResetReady μ' ∧ PinsLocked x μ' ∧
        (∀ v : Fin φ.numX, μ'.val (mkLit v (!x v)) = mkLit v (!x v)) ∧
        (∀ r : QRealV φ, μ'.val (mkReal r) = mkReal (t r)) := by
    intro n; induction n with
    | zero =>
      intro μ₀ hcard hl₀ hr₀ hp₀ hol₀ hinv₀
      refine ⟨μ₀, Relation.ReflTransGen.refl, hl₀, hr₀, hp₀, hol₀, fun r => ?_⟩
      rcases hinv₀ r with hs | ht
      · exfalso
        have hmem : r ∈ singleRealSet μ₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hs⟩
        have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
      · exact ht
    | succ n ih =>
      intro μ₀ hcard hl₀ hr₀ hp₀ hol₀ hinv₀
      by_cases hex : ∃ r : QRealV φ, μ₀.val (mkReal r) = mkReal r
      · obtain ⟨r, hr_s⟩ := hex
        have htr_s : μ₀.val (mkReal (t r)) = mkReal (t r) := by
          rcases hinv₀ (t r) with hs | ht
          · exact hs
          · exfalso
            have := congrArg μ₀.val ht
            rw [μ₀.property] at this
            dsimp only [t] at this
            rw [pi2TargetReal_invol φ hholds r, hr_s] at this
            exact pi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj this)))
        have hmem1 : mkReal (t r) ∈ pi2RealCore φ k r := pi2TargetReal_mem_core φ k hholds r
        have hmem2 : mkReal r ∈ pi2RealCore φ k (t r) := by
          have := pi2TargetReal_mem_core φ k hholds (t r)
          dsimp only [t] at this ⊢; rwa [pi2TargetReal_invol φ hholds r] at this
        have hbp : IsKBlockingPair (pi2Graph φ hk) (pi2Profile φ hk).rank k μ₀
            (mkReal r) (mkReal (t r)) := by
          refine ⟨by simp [pi2Graph, listGraph, pi2Pref, hmem1],
            by rw [hr_s]; intro h
               exact pi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h.symm))),
            ?_, ?_⟩
          · rw [hr_s]
            have h1 := pi2_rk_real_core_lt_r1 φ hk r hmem1
            have h2 := pi2_rk_real_r1_self_gap φ hk r; omega
          · rw [htr_s]
            have h1 := pi2_rk_real_core_lt_r1 φ hk (t r) hmem2
            have h2 := pi2_rk_real_r1_self_gap φ hk (t r); omega
        let μ₁ := blockingMove μ₀ ((pi2Graph φ hk).ne_of_adj hbp.1) hbp.2.1
        have hl₁ := padsLocked_step hk hl₀ hbp (fun _ h => by cases h) (fun _ h => by cases h)
        have hsame_nonreal : ∀ z : Pi2V φ k, (∀ r' : QRealV φ, z ≠ mkReal r') →
            μ₁.val z = μ₀.val z := fun z hz =>
          blockingMove_apply_other μ₀ _ _ (hz r) (hz (t r)) (by rw [hr_s]; exact hz r)
            (by rw [htr_s]; exact hz (t r))
        have hr₁ : ResetReady μ₁ :=
          ⟨by rw [hsame_nonreal _ (fun _ h => by cases h), hr₀.1],
           by rw [hsame_nonreal _ (fun _ h => by cases h), hr₀.2.1],
           by rw [hsame_nonreal _ (fun _ h => by cases h), hr₀.2.2]⟩
        have hp₁ : PinsLocked x μ₁ := fun v => by
          rw [hsame_nonreal _ (fun _ h => by cases h), hp₀ v]
        have hol₁ : ∀ v : Fin φ.numX, μ₁.val (mkLit v (!x v)) = mkLit v (!x v) := fun v => by
          rw [hsame_nonreal _ (fun _ h => by cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPin] at h), hol₀ v]
        have hinv₁ : ∀ r' : QRealV φ, μ₁.val (mkReal r') = mkReal r' ∨
            μ₁.val (mkReal r') = mkReal (t r') := fun r' => by
          by_cases h1 : r' = r
          · subst h1; right; exact blockingMove_apply_left μ₀ _ _
          · by_cases h2 : r' = t r
            · subst h2; right
              rw [blockingMove_apply_right μ₀ _ _]
              dsimp only [t]; rw [pi2TargetReal_invol φ hholds r]
            · have hsame : μ₁.val (mkReal r') = μ₀.val (mkReal r') :=
                blockingMove_apply_other μ₀ _ _
                  (fun h => h1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                  (fun h => h2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                  (by rw [hr_s]; exact fun h => h1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                  (by rw [htr_s]; exact fun h => h2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
              rw [hsame]; exact hinv₀ r'
        have hss : singleRealSet μ₁ ⊂ singleRealSet μ₀ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r' hr' => ?_, fun heq => ?_⟩
          · simp only [singleRealSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
            by_cases h1 : r' = r
            · subst h1; exact hr_s
            · by_cases h2 : r' = t r
              · subst h2; exact htr_s
              · have hsame : μ₁.val (mkReal r') = μ₀.val (mkReal r') :=
                  blockingMove_apply_other μ₀ _ _
                    (fun h => h1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                    (fun h => h2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                    (by rw [hr_s]; exact fun h => h1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                    (by rw [htr_s]; exact fun h => h2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
                rw [hsame] at hr'; exact hr'
          · have hin : r ∈ singleRealSet μ₁ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_s⟩
            have hself := (Finset.mem_filter.mp hin).2
            rw [blockingMove_apply_left μ₀ _ _] at hself
            exact pi2TargetReal_ne φ hholds r (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hself)))
        have hlt := Finset.card_lt_card hss
        obtain ⟨μ', hr', hl', hrr', hp', hol', ht'⟩ := ih μ₁ (by omega) hl₁ hr₁ hp₁ hol₁ hinv₁
        exact ⟨μ', Relation.ReflTransGen.head (kStep_of_bp hl₀.1 hbp) hr', hl', hrr', hp', hol', ht'⟩
      · push_neg at hex
        have hzero : (singleRealSet μ₀).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr; exact hex r (Finset.mem_filter.mp hr).2
        exact ih μ₀ (by omega) hl₀ hr₀ hp₀ hol₀ hinv₀
  exact haux (singleRealSet μ).card μ le_rfl hl hr hp
    (pinsLocked_other_lit_single hk hl hp hsingle) (fun r => Or.inl (hsingle r))

private theorem pi2_target_isKStable (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ (by omega) μ)
    (h01 : μ.val (mkR 0) = mkR 1) (h23 : μ.val (mkR 2) = mkR 3)
    (hp : PinsLocked x μ)
    (ht : ∀ r : QRealV φ, μ.val (mkReal r) = mkReal (pi2TargetReal φ hholds r)) :
    IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ := by
  have hk1 : 1 ≤ k := by omega
  let G := pi2Graph φ hk1
  let rk := (pi2Profile φ hk1).rank
  let t := pi2TargetReal φ hholds
  have h10 : μ.val (mkR 1) = mkR 0 := by rw [← h01, μ.property]
  have h32 : μ.val (mkR 3) = mkR 2 := by rw [← h23, μ.property]
  have hno_pad : ∀ (p : PadV k) z, ¬ IsKBlockingPair G rk k μ (mkP p) z := fun p z hbp => by
    rcases z with j | q | pn | r
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
    · exact hl.2.2 p q hbp
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
    · exact padsLocked_no_pad_nonpad_bp hk1 hl p (fun _ h => by cases h) hbp
  have hno_r0 : ∀ z, ¬ IsKBlockingPair G rk k μ (mkR 0) z := fun z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have h := hz.2.2.1
    dsimp only [rk] at h; rw [h01, pi2_rk_r0_r1 φ hk1] at h; omega
  have hno_r2 : ∀ z, ¬ IsKBlockingPair G rk k μ (mkR 2) z := fun z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have h := hz.2.2.1
    dsimp only [rk] at h; rw [h23, pi2_rk_r2_r3 φ hk1] at h; omega
  have hno_r3 : ∀ z, ¬ IsKBlockingPair G rk k μ (mkR 3) z := fun z hz => by
    by_cases hz0 : z = mkR 0
    · subst hz0; exact hno_r0 (mkR 3) (bp_symm hz)
    · by_cases hz2 : z = mkR 2
      · subst hz2; exact hz.2.1 h32
      · by_cases hzp : ∃ p : PadV k, z = mkP p
        · obtain ⟨p, rfl⟩ := hzp; exact hno_pad p (mkR 3) (bp_symm hz)
        · push_neg at hzp
          have hge := pi2_rk_r3_non02_ge φ hk1 (Or.inr hz.1) hz0 hz2 hzp
          have h := hz.2.2.1; dsimp only [rk] at h
          rw [h32, pi2_rk_r3_r2 φ hk1] at h; omega
  have hno_r1 : ∀ z, ¬ IsKBlockingPair G rk k μ (mkR 1) z := fun z hz => by
    rcases z with j | p | pn | r
    · fin_cases j
      · exact hz.2.1 h10
      · exact (G.loopless (mkR 1)) hz.1
      · exact hno_r2 (mkR 1) (bp_symm hz)
      · have hm : mkR (φ := φ) (k := k) 3 ∈ pi2Pref φ hk1 (mkR 1) := hz.1
        simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h
        · cases h
        · exact not_mem_pP0 (z := mkR 3) (fun _ hc => by cases hc) h
        · obtain ⟨_, hr⟩ := (mem_pReals_iff φ k _).mp h; cases hr
        · exact not_mem_pP1 (z := mkR 3) (fun _ hc => by cases hc) h
        · cases h
        · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
    · exact hno_pad p (mkR 1) (bp_symm hz)
    · have hm : Sum.inr (Sum.inr (Sum.inl pn)) ∈ pi2Pref φ hk1 (mkR 1) := hz.1
      simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h
      · cases h
      · exact not_mem_pP0 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ hc => by cases hc) h
      · obtain ⟨_, hr⟩ := (mem_pReals_iff φ k _).mp h; cases hr
      · exact not_mem_pP1 (z := Sum.inr (Sum.inr (Sum.inl pn))) (fun _ hc => by cases hc) h
      · cases h
      · obtain ⟨_, hp⟩ := mem_pP2_isPad h; cases hp
    · have hlt := pi2_rk_real_core_lt_r1 φ hk1 r (pi2TargetReal_mem_core φ k hholds r)
      have h : (pi2Profile φ hk1).rank (mkReal r) (mkR 1) + k ≤
          (pi2Profile φ hk1).rank (mkReal r) (mkReal (pi2TargetReal φ hholds r)) := by
        simpa only [rk, ht r] using hz.2.2.2
      omega
  have hno_r : ∀ (i : Fin 4) z, ¬ IsKBlockingPair G rk k μ (mkR i) z := fun i => by
    fin_cases i
    · exact hno_r0
    · exact hno_r1
    · exact hno_r2
    · exact hno_r3
  have hno_pp : ∀ (v : Fin φ.numX) z, ¬ IsKBlockingPair G rk k μ (mkPp v) z := fun v z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have h := hz.2.2.1; dsimp only [rk] at h
    rw [hp v] at h
    cases hxv : x v
    · simp only [hxv, mkLit, Bool.false_eq_true, ↓reduceIte, pi2_rk_pp_pf φ hk1] at h; omega
    · simp only [hxv, mkLit, ↓reduceIte, pi2_rk_pp_pt φ hk1] at h; omega
  have hno_lit_true : ∀ (v : Fin φ.numX) z, ¬ IsKBlockingPair G rk k μ (mkLit v (x v)) z :=
      fun v z hz => by
    have hpos := pi2_rank_pos φ hk1 hz.1; have h := hz.2.2.1; dsimp only [rk] at h
    have hm : μ.val (mkLit v (x v)) = mkPp v := by rw [← hp v, μ.property]
    rw [hm, pi2_rk_lit_pp φ hk1] at h; omega
  -- Any real vertex matched at rank ≤ k + 2 cannot block with any non-r₀, non-pad vertex (since k ≥ 2)
  have hno_real_le2 : ∀ (r : QRealV φ) z,
      (pi2Profile φ hk1).rank (mkReal r) (mkReal (t r)) ≤ k + 2 →
      ¬ IsKBlockingPair G rk k μ (mkReal r) z := fun r z hle hbp => by
    by_cases hz0 : z = mkR 0
    · subst hz0; exact hno_r0 _ (bp_symm hbp)
    · by_cases hzp : ∃ p : PadV k, z = mkP p
      · obtain ⟨p, rfl⟩ := hzp; exact hno_pad p _ (bp_symm hbp)
      · push_neg at hzp
        have hge := pi2_rk_real_nonr0_ge φ hk1 r (Or.inr hbp.1) hz0 hzp
        have h := hbp.2.2.1; dsimp only [rk] at h; dsimp only [t] at hle; rw [ht r] at h; omega
  have hno_w_nonsat : ∀ (c : Fin φ.clauses.length) (j : Fin 3) (hne : j ≠ satSlot hholds c) z,
      ¬ IsKBlockingPair G rk k μ (mkCl c (.w j)) z := fun c j hne z => by
    apply hno_real_le2 (Sum.inr (c, .w j)) z
    dsimp only [t, pi2TargetReal]; rw [if_neg hne]
    by_cases h1 : j = satSlot hholds c + 1
    · rw [if_pos h1]
      have heq : satSlot hholds c + 2 = j + 1 := by
        rw [h1]; generalize satSlot hholds c = s; fin_cases s <;> decide
      rw [heq]; change (pi2Profile φ hk1).rank (mkCl c (.w j)) (mkCl c (.w (j + 1))) ≤ k + 2
      rw [pi2_rk_w_w1 φ hk1]; omega
    · rw [if_neg h1]
      have heq : satSlot hholds c + 1 = j + 2 := by
        revert hne h1; generalize satSlot hholds c = s; fin_cases j <;> fin_cases s <;> decide
      rw [heq]; change (pi2Profile φ hk1).rank (mkCl c (.w j)) (mkCl c (.w (j + 2))) ≤ k + 2
      rw [pi2_rk_w_w2 φ hk1]
  have hno_b : ∀ (c : Fin φ.clauses.length) z, ¬ IsKBlockingPair G rk k μ (mkCl c .b) z :=
      fun c z => hno_real_le2 (Sum.inr (c, .b)) z (by
    change (pi2Profile φ hk1).rank (mkCl c .b) (mkCl c .c) ≤ k + 2
    rw [pi2_rk_b_c φ hk1]; omega)
  have hno_yu_true : ∀ (v : Fin φ.numY) (i : Fin (yVarLen φ v)), y v = true →
      ∀ z, ¬ IsKBlockingPair G rk k μ (mkYU v i) z := fun v i hy z =>
    hno_real_le2 (Sum.inl ⟨v, i, true⟩) z (by
      change (pi2Profile φ hk1).rank (mkYU v i) (mkReal (if y v then _ else _)) ≤ k + 2
      rw [if_pos hy]; change (pi2Profile φ hk1).rank (mkYU v i) (mkYV v i) ≤ k + 2
      rw [pi2_rk_yu_yv_same φ hk1]; omega)
  have hno_yv_false : ∀ (v : Fin φ.numY) (i : Fin (yVarLen φ v)), y v = false →
      ∀ z, ¬ IsKBlockingPair G rk k μ (mkYV v i) z := fun v i hy z =>
    hno_real_le2 (Sum.inl ⟨v, i, false⟩) z (by
      change (pi2Profile φ hk1).rank (mkYV v i) (mkReal (if y v then _ else _)) ≤ k + 2
      rw [if_neg (by simp [hy])]
      change (pi2Profile φ hk1).rank (mkYV v i) (mkYU v (cycNext (two_le_yVarLen φ v) i)) ≤ k + 2
      rw [pi2_rk_yv_yu_next φ hk1]; omega)
  have hno_lit_false : ∀ (v : Fin φ.numX) z, ¬ IsKBlockingPair G rk k μ (mkLit v (!x v)) z :=
      fun v z hz => by
    have hm : z ∈ pi2Pref φ hk1 (mkLit v (!x v)) := hz.1
    have hcases : z = mkPp v ∨ z ∈ pP0 φ k ∨ z ∈ xOccW φ k v (!x v) ∨ z ∈ pP1 φ k ∨ z ∈ pP2 φ k := by
      cases hxv : x v <;> simp only [hxv, Bool.not_false, Bool.not_true, mkLit, Bool.false_eq_true,
        ↓reduceIte, pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hm ⊢ <;> tauto
    rcases hcases with rfl | hp0 | hx | hp1 | hp2
    · exact hno_pp v _ (bp_symm hz)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hz)
    · obtain ⟨c, j, hlit, rfl⟩ := mem_xOccW_iff.mp hx
      have hne : j ≠ satSlot hholds c := fun heq => by
        have hspec := satSlot_spec hholds c
        rw [← heq, hlit] at hspec; simp at hspec
      exact hno_w_nonsat c j hne _ (bp_symm hz)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hz)
    · obtain ⟨p, rfl⟩ := mem_pP2_isPad hp2; exact hno_pad p _ (bp_symm hz)
  have hno_pin : ∀ (v : Fin φ.numX) (nd : PinNode) z,
      ¬ IsKBlockingPair G rk k μ (mkPin v nd) z := fun v nd z => by
    cases nd with
    | p => exact hno_pp v z
    | t =>
      cases hxv : x v
      · have h := hno_lit_false v z; simp [hxv, mkLit] at h; exact h
      · have h := hno_lit_true v z; simp [hxv, mkLit] at h; exact h
    | f =>
      cases hxv : x v
      · have h := hno_lit_true v z; simp [hxv, mkLit] at h; exact h
      · have h := hno_lit_false v z; simp [hxv, mkLit] at h; exact h
  -- Helper: any blocking partner of mkReal r is in pi2RealCore φ k r (once non-reals are ruled out)
  have hreal_mem_core : ∀ (r : QRealV φ) (b : Pi2V φ k),
      IsKBlockingPair G rk k μ (mkReal r) b → b ∈ pi2RealCore φ k r := fun r b hbp => by
    have hm : b ∈ pi2Pref φ hk1 (mkReal r) := hbp.1
    simp only [pi2Pref, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hpb | hcore | rfl | hp2'
    · exact absurd (bp_symm hbp) (hno_r0 _)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hpb; exact absurd (bp_symm hbp) (hno_pad p _)
    · exact hcore
    · exact absurd (bp_symm hbp) (hno_r1 _)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hp2'; exact absurd (bp_symm hbp) (hno_pad p _)
  have hno_d : ∀ (c : Fin φ.clauses.length) z, ¬ IsKBlockingPair G rk k μ (mkCl c .d) z :=
      fun c z hbp => by
    have hc := hreal_mem_core (Sum.inr (c, .d)) z hbp
    simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl) | hp0 | rfl | hp1 | rfl
    · by_cases hs : (0 : Fin 3) = satSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [pi2TargetReal, hs, mkCl])
      · exact hno_w_nonsat c 0 hs _ (bp_symm hbp)
    · by_cases hs : (1 : Fin 3) = satSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [pi2TargetReal, hs, mkCl])
      · exact hno_w_nonsat c 1 hs _ (bp_symm hbp)
    · by_cases hs : (2 : Fin 3) = satSlot hholds c
      · exact hbp.2.1 (by rw [ht (Sum.inr (c, .d))]; simp [pi2TargetReal, hs, mkCl])
      · exact hno_w_nonsat c 2 hs _ (bp_symm hbp)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hbp)
    · exact hno_b c _ (bp_symm hbp)
    · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hbp)
    · have h := hbp.2.2.1; dsimp only [rk] at h; rw [ht (Sum.inr (c, .d))] at h
      have hdw := pi2_rk_d_w_le φ hk1 c (satSlot hholds c)
      have hdc := pi2_rk_d_c φ hk1 c
      change (pi2Profile φ hk1).rank (mkCl c .d) (mkCl c .c) + k ≤
        (pi2Profile φ hk1).rank (mkCl c .d) (mkCl c (.w (satSlot hholds c))) at h
      omega
  refine ⟨hl.1, fun a b hbp => ?_⟩
  rcases a with i | p | ⟨v, nd⟩ | r
  · exact hno_r i b hbp
  · exact hno_pad p b hbp
  · exact hno_pin v nd b hbp
  · rcases r with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · cases pol
      · cases hyv : y v
        · exact hno_yv_false v i hyv b hbp
        · have hc := hreal_mem_core (Sum.inl ⟨v, i, false⟩) b hbp
          simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl | hp0 | hocc | hp1 | rfl
          · exact hno_yu_true v _ hyv _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hbp)
          · obtain ⟨c, j, hocc_eq, rfl⟩ := mem_yOccW_iff.mp hocc
            obtain ⟨hlit, _⟩ := (yOccOf_eq_some_iff φ).mp hocc_eq
            have hne : j ≠ satSlot hholds c := fun heq => by
              have hspec := satSlot_spec hholds c
              rw [← heq, hlit] at hspec; simp [hyv] at hspec
            exact hno_w_nonsat c j hne _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hbp)
          · exact hno_yu_true v i hyv _ (bp_symm hbp)
      · cases hyv : y v
        · have hc := hreal_mem_core (Sum.inl ⟨v, i, true⟩) b hbp
          simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with rfl | hp0 | hocc | hp1 | rfl
          · exact hno_yv_false v i hyv _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hbp)
          · obtain ⟨c, j, hocc_eq, rfl⟩ := mem_yOccW_iff.mp hocc
            obtain ⟨hlit, _⟩ := (yOccOf_eq_some_iff φ).mp hocc_eq
            have hne : j ≠ satSlot hholds c := fun heq => by
              have hspec := satSlot_spec hholds c
              rw [← heq, hlit] at hspec; simp [hyv] at hspec
            exact hno_w_nonsat c j hne _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hbp)
          · exact hno_yv_false v _ hyv _ (bp_symm hbp)
        · exact hno_yu_true v i hyv b hbp
    · cases nd with
      | d => exact hno_d c b hbp
      | b => exact hno_b c b hbp
      | c =>
        have hc := hreal_mem_core (Sum.inr (c, .c)) b hbp
        simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | hp0 | rfl | hp1
        · exact hno_d c _ (bp_symm hbp)
        · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hbp)
        · exact hno_b c _ (bp_symm hbp)
        · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hbp)
      | w j =>
        by_cases hjs : j = satSlot hholds c
        · subst hjs
          have hc := hreal_mem_core (Sum.inr (c, .w (satSlot hholds c))) b hbp
          simp only [pi2RealCore, List.append_assoc, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | hp0 | rfl | hp1 | rfl
          · exact hno_w_nonsat c (satSlot hholds c + 1)
              (by generalize satSlot hholds c = s; fin_cases s <;> decide) _ (bp_symm hbp)
          · exact hno_w_nonsat c (satSlot hholds c + 2)
              (by generalize satSlot hholds c = s; fin_cases s <;> decide) _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp0; exact hno_pad p _ (bp_symm hbp)
          · unfold pi2Port at hbp
            split at hbp
            · rename_i vx pol hlit
              have hspec := satSlot_spec hholds c
              rw [hlit] at hspec; dsimp only [Sum.elim_inl] at hspec
              rw [← hspec] at hbp
              exact hno_lit_true vx _ (bp_symm hbp)
            · rename_i vy pol hlit
              have hspec := satSlot_spec hholds c
              rw [hlit] at hspec; dsimp only [Sum.elim_inr] at hspec
              cases pol
              · exact hno_yv_false vy _ hspec _ (bp_symm hbp)
              · exact hno_yu_true vy _ hspec _ (bp_symm hbp)
          · obtain ⟨p, rfl⟩ := mem_pP_isPad hp1; exact hno_pad p _ (bp_symm hbp)
          · exact hno_d c _ (bp_symm hbp)
        · exact hno_w_nonsat c j hjs b hbp

/-- Rebuild phase: from `PadsLocked ∧ ResetReady ∧ PinAgrees x` with all `QRealV φ` single, given
`φ.Holds x y` (`k ≥ 2`), lock remaining `p_v`, rebuild `QRealV φ`, and close `{r₀, r₁}`. -/
theorem pi2_stage4_rebuild (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin φ.numX → Bool} {y : Fin φ.numY → Bool} (hholds : φ.Holds x y)
    {μ : Matching (Pi2V φ k)} (hl : PadsLocked φ (by omega) μ) (hr : ResetReady μ)
    (hag : PinAgrees x μ) (hsingle : ∀ r : QRealV φ, μ.val (mkReal r) = mkReal r) :
    ∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ μ' ∧
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ' := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨μ₁, hr₁, hl₁, hrr₁, hp₁, hs₁⟩ := pi2_lock_pins φ hk1 x hl hr hag hsingle
  obtain ⟨μ₂, hr₂, hl₂, hrr₂, hp₂, _, ht₂⟩ := pi2_rebuild_reals φ hk1 hholds hl₁ hrr₁ hp₁ hs₁
  have hbp01 : IsKBlockingPair (pi2Graph φ hk1) (pi2Profile φ hk1).rank k μ₂ (mkR 0) (mkR 1) := by
    refine ⟨by simp [pi2Graph, listGraph, pi2Pref], by rw [hrr₂.1]; simp [mkR], ?_, ?_⟩
    · rw [hrr₂.1, pi2_rk_r0_r1 φ hk1]; have := pi2_rk_r0_self_ge φ hk1; omega
    · rw [hrr₂.2.1]; have := pi2_rk_r1_r0_self_gap φ hk1; omega
  let μ₃ := blockingMove μ₂ ((pi2Graph φ hk1).ne_of_adj hbp01.1) hbp01.2.1
  have hl₃ := padsLocked_step hk1 hl₂ hbp01 (fun _ h => by cases h) (fun _ h => by cases h)
  have h3_01 : μ₃.val (mkR 0) = mkR 1 := blockingMove_apply_left μ₂ _ _
  have h3_23 : μ₃.val (mkR 2) = mkR 3 := by
    rw [blockingMove_apply_other μ₂ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [hrr₂.1]; simp [mkR]) (by rw [hrr₂.2.1]; simp [mkR]), hrr₂.2.2]
  have hp₃ : PinsLocked x μ₃ := fun v => by
    rw [blockingMove_apply_other μ₂ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [hrr₂.1]; simp [mkR]) (by rw [hrr₂.2.1]; simp [mkR]), hp₂ v]
  have ht₃ : ∀ r : QRealV φ, μ₃.val (mkReal r) = mkReal (pi2TargetReal φ hholds r) := fun r => by
    rw [blockingMove_apply_other μ₂ _ _ (by simp [mkR]) (by simp [mkR])
      (by rw [hrr₂.1]; simp [mkR]) (by rw [hrr₂.2.1]; simp [mkR]), ht₂ r]
  have hstab := pi2_target_isKStable φ hk hholds hl₃ h3_01 h3_23 hp₃ ht₃
  exact ⟨μ₃, Relation.ReflTransGen.trans hr₁
    (Relation.ReflTransGen.trans hr₂ (Relation.ReflTransGen.single (kStep_of_bp hl₂.1 hbp01))),
    hstab⟩

/-- If `φ.ForallExists`, then `(pi2Graph φ _, pi2Profile φ _)` weakly `k`-converges from
every acceptable start (`k ≥ 2`). -/
theorem weakConverges_pi2_of_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k)
    (hfe : φ.ForallExists) :
    WeakConverges (pi2Graph φ (k := k) (by omega)) (pi2Profile φ (k := k) (by omega)).rank k := by
  have hk1 : 1 ≤ k := by omega
  intro μ₀ hacc
  let x : Fin φ.numX → Bool := fun v => decide (μ₀.val (mkPp v) = mkPt v)
  have hag₀ : PinAgrees x μ₀ := by
    intro v h
    by_cases hpt : μ₀.val (mkPp v) = mkPt v
    · simp only [x, hpt, decide_true, Bool.not_true, mkLit, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    · simp only [x, hpt, decide_false, Bool.not_false, mkLit, ↓reduceIte] at h
  obtain ⟨y, hholds⟩ := hfe x
  obtain ⟨μ₁, hr₁, hl₁, hag₁⟩ := pi2_stage1_pads φ hk1 x hacc hag₀
  rcases pi2_stage2_reset φ hk x hl₁ hag₁ with ⟨μ', hr', hst'⟩ | ⟨μ₂, hr₂, hl₂, hrr₂, hag₂⟩
  · exact ⟨μ', Relation.ReflTransGen.trans hr₁ hr', hst'⟩
  · obtain ⟨μ₃, hr₃, hl₃, hrr₃, hag₃, hs₃⟩ := pi2_stage3_clear φ hk1 x hl₂ hrr₂ hag₂
    obtain ⟨μ₄, hr₄, hst₄⟩ := pi2_stage4_rebuild φ hk hholds hl₃ hrr₃ hag₃ hs₃
    exact ⟨μ₄, Relation.ReflTransGen.trans hr₁
      (Relation.ReflTransGen.trans hr₂ (Relation.ReflTransGen.trans hr₃ hr₄)), hst₄⟩

-- Section 7: Final equivalence theorems and existential summary

/-- Equivalence between weak `k`-convergence from every acceptable start and `φ.ForallExists`
for every `k ≥ 2`. -/
theorem weakConverges_pi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (pi2Graph φ (k := k) (by omega)) (pi2Profile φ (k := k) (by omega)).rank k ↔
      φ.ForallExists := by
  constructor
  · intro hwc
    by_contra hnot
    exact not_weakConverges_pi2_of_not_forallExists φ hk hnot hwc
  · exact weakConverges_pi2_of_forallExists φ hk

/-- Specialization of `weakConverges_pi2_iff` to `k = 2`. -/
theorem weakConverges_pi2_2_iff (φ : QFormula) :
    WeakConverges (pi2Graph φ (k := 2) (by decide)) (pi2Profile φ (k := 2) (by decide)).rank 2 ↔
      φ.ForallExists :=
  weakConverges_pi2_iff φ (le_refl 2)

/-- Weak `k`-convergence from the empty matching on `(pi2Graph φ _, pi2Profile φ _)` is
equivalent to plain satisfiability `φ.Satisfiable` (`k ≥ 2`). -/
theorem weakConvergesFromEmpty_pi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ' : Matching (Pi2V φ k),
      KReachable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k
        (emptyMatching (Pi2V φ k)) μ' ∧
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ') ↔
      φ.Satisfiable := by
  have hk1 : 1 ≤ k := by omega
  constructor
  · rintro ⟨μ', _, hst⟩
    obtain ⟨_, y, hholds⟩ := pi2_isKStable_sound φ hk hst
    exact ⟨fun v => decide (μ'.val (mkPp v) = mkPt v), y, hholds⟩
  · rintro ⟨x, y, hholds⟩
    have hacc : IsAcceptable (pi2Graph φ hk1) (emptyMatching (Pi2V φ k)) := fun _ => Or.inl rfl
    have hag : PinAgrees x (emptyMatching (Pi2V φ k)) := fun v h => by
      change mkPp v = mkLit v (!x v) at h
      cases hxv : x v <;> simp [hxv, mkLit, mkPt, mkPf, mkPp, mkPin] at h
    obtain ⟨μ₁, hr₁, hl₁, hag₁⟩ := pi2_stage1_pads φ hk1 x hacc hag
    rcases pi2_stage2_reset φ hk x hl₁ hag₁ with ⟨μ', hr', hst'⟩ | ⟨μ₂, hr₂, hl₂, hrr₂, hag₂⟩
    · exact ⟨μ', Relation.ReflTransGen.trans hr₁ hr', hst'⟩
    · obtain ⟨μ₃, hr₃, hl₃, hrr₃, hag₃, hs₃⟩ := pi2_stage3_clear φ hk1 x hl₂ hrr₂ hag₂
      obtain ⟨μ₄, hr₄, hst₄⟩ := pi2_stage4_rebuild φ hk hholds hl₃ hrr₃ hag₃ hs₃
      exact ⟨μ₄, Relation.ReflTransGen.trans hr₁
        (Relation.ReflTransGen.trans hr₂ (Relation.ReflTransGen.trans hr₃ hr₄)), hst₄⟩

/-- Existence of a `k`-stable matching on `(pi2Graph φ _, pi2Profile φ _)` is equivalent to
plain satisfiability `φ.Satisfiable` (`k ≥ 2`). -/
theorem exists_isKStable_pi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Pi2V φ k),
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ) ↔
      φ.Satisfiable := by
  constructor
  · rintro ⟨μ, hst⟩
    obtain ⟨_, y, hholds⟩ := pi2_isKStable_sound φ hk hst
    exact ⟨fun v => decide (μ.val (mkPp v) = mkPt v), y, hholds⟩
  · intro hsat
    obtain ⟨μ', _, hst⟩ := (weakConvergesFromEmpty_pi2_iff φ hk).mpr hsat
    exact ⟨μ', hst⟩

/-- Existential summary with linear vertex bound for every `k ≥ 2`. -/
theorem exists_profile_weakConverges_iff_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ 3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2 ∧
      (WeakConverges G p.rank k ↔ φ.ForallExists) := by
  have hk1 : 1 ≤ k := by omega
  exact ⟨Pi2V φ k, inferInstance, inferInstance,
    pi2Graph φ hk1, pi2GraphDecidable φ hk1, pi2Profile φ hk1,
    card_Pi2V_le φ k hk1,
    weakConverges_pi2_iff φ hk⟩

/-- Concrete separation at every `k ≥ 2`: on `qFormulaFalseEx`, a `k`-stable matching exists
(and is reachable from the empty matching), yet weak `k`-convergence from every acceptable
start fails. -/
theorem qFormulaFalseEx_separates_convergence {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Pi2V qFormulaFalseEx k),
      IsKStable (pi2Graph qFormulaFalseEx (by omega)) (pi2Profile qFormulaFalseEx (by omega)).rank k μ) ∧
    ¬ WeakConverges (pi2Graph qFormulaFalseEx (k := k) (by omega))
        (pi2Profile qFormulaFalseEx (k := k) (by omega)).rank k :=
  ⟨(exists_isKStable_pi2_iff qFormulaFalseEx hk).mpr qFormula_false_example_satisfiable,
   fun h => qFormula_false_example ((weakConverges_pi2_iff qFormulaFalseEx hk).mp h)⟩
end Roommates.Convergence.WeakProfilePi2
