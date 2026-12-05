import Convergence.WeakProfilePi2

/-
Reachability to a `k`-Stable Matching from a Given Start (PSPACE-Hardness for Fixed `k ≥ 2`):
Formulas, Instance Construction, Acceptability, and Vertex Bound

For every integer `k ≥ 2` and every quantified Boolean formula `Φ : QBF` in prenex CNF,
this module defines `QBF`, `QBF.eval`, the structured finite vertex type `QBFV Φ k`, the
incomplete-list acceptability graph `qbfGraph Φ hk`, the strict preference profile
`qbfProfile Φ hk : GraphProfile (qbfGraph Φ hk)`, and the acceptable start matching
`qbfStart Φ k`, and proves `qbfStart_isAcceptable` and `card_QBFV_le`
(`Fintype.card (QBFV Φ k) ≤ 104 * Φ.size + 4 * k`). The equivalence with `Φ.eval = true`
is established across `Convergence.ReachQBF`, `Convergence.ReachQBFSoundEnd`, and
`Convergence.ReachQBFIff`.

Facts not formalized in Lean:
1. Deciding truth of a quantified Boolean formula with a CNF matrix (`QBF.eval Φ = true`)
   is PSPACE-complete (Stockmeyer and Meyer, STOC 1973).
2. For each fixed (or unary) `k ≥ 2`, the instance `(qbfGraph Φ hk, qbfProfile Φ hk, qbfStart Φ k)`
   is built in polynomial time in the size of `Φ`.
3. Membership of reachability to a `k`-stable matching in PSPACE follows from a search using
   polynomial space (Savitch 1970); together with this upper bound (not formalized in Lean),
   the problem is PSPACE-complete.

Scope and limits:
- One fixed start matching `qbfStart Φ k`; this does not address the each-start question
  (`WeakConverges`, reachability from every acceptable start).
- Applies to each fixed (or unary) `k ≥ 2`; `k` given in binary is not covered (`card_QBFV_le`
  is linear in `k`), and no statement is made for `k = 1`, where reachability to a `1`-stable
  matching is polynomial-time solvable (Irving 1985; Gusfield and Irving 1989 §4.5.2;
  Diamantoudi, Miyagawa and Xue 2004).
- Incomplete preference lists (`qbfGraph Φ hk` is not `⊤`); complete lists are not formalized here.
- No constant bound on the maximum degree of `qbfGraph Φ hk` is proved (the `4 * (k - 1)`
  padding vertices are shared across core vertices).

Closest earlier work:
- V. Mirrokni and A. Skopalik, EC 2009 (arXiv:0902.0382): PSPACE-completeness of weak
  acyclicity (absence of non-singleton sink equilibria) for classes of succinctly represented
  games (weighted/player-specific congestion, anonymous, and many-to-one cardinal-utility
  two-sided market games under unilateral Nash dynamics).
- A. Fabrikant, C. Papadimitriou and K. Talwar, STOC 2004: complexity of pure Nash equilibria
  and dynamics in congestion games.
- M. Hoefer and L. Wagner, "Locally stable marriage with strict preferences", ICALP 2013
  (arXiv:1207.1265): NP-hardness and exponential path lengths for locally stable matching in
  a model with a visibility rule.
-/

namespace Roommates.Convergence.ReachQBF

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.WeakProfilePi2

-- Section 1: Quantified CNF Formulas (`QBF`) and Sanity Theorems

/-- Quantifier kind in a prenex prefix. -/
inductive Quant where
  | all
  | ex
  deriving DecidableEq, Repr

/-- A quantified Boolean formula in prenex CNF: a list of quantifiers `qprefix` and a list of
clauses, each a list of literals `(var, polarity)`. -/
structure QBF where
  qprefix : List Quant
  clauses : List (List (Fin qprefix.length × Bool))

/-- Evaluate a single clause under a Boolean assignment. -/
def evalClause {n : ℕ} (a : Fin n → Bool) (cl : List (Fin n × Bool)) : Bool :=
  cl.any fun lit => a lit.1 == lit.2

/-- Evaluate a CNF matrix under a Boolean assignment. -/
def evalMatrix {n : ℕ} (a : Fin n → Bool) (cls : List (List (Fin n × Bool))) : Bool :=
  cls.all (evalClause a)

/-- Recursive evaluation over a quantifier prefix `qs`. -/
def evalPrefix : (qs : List Quant) → ((Fin qs.length → Bool) → Bool) → Bool
  | [], f => f (fun i => Fin.elim0 i)
  | .all :: qs, f =>
      evalPrefix qs (fun a => f (Fin.cases false a)) &&
      evalPrefix qs (fun a => f (Fin.cases true a))
  | .ex :: qs, f =>
      evalPrefix qs (fun a => f (Fin.cases false a)) ||
      evalPrefix qs (fun a => f (Fin.cases true a))

/-- Truth value of a quantified CNF formula `Φ : QBF`. -/
def QBF.eval (Φ : QBF) : Bool :=
  evalPrefix Φ.qprefix (fun a => evalMatrix a Φ.clauses)

/-- Total literal count of a `QBF`. -/
def QBF.litCount (Φ : QBF) : ℕ :=
  (Φ.clauses.map List.length).sum

/-- Formula size metric: variables + clauses + literal occurrences + 1. -/
def QBF.size (Φ : QBF) : ℕ :=
  Φ.qprefix.length + Φ.clauses.length + Φ.litCount + 1

/-- Sanity 1: a 1-variable `∀` formula evaluates to `true` iff the matrix holds for both values. -/
theorem evalPrefix_all_one (f : (Fin 1 → Bool) → Bool) :
    evalPrefix [.all] f = true ↔ ∀ b : Bool, f (fun _ => b) = true := by
  simp only [evalPrefix, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1⟩ b
    cases b
    · convert h0 using 2; ext i; fin_cases i; rfl
    · convert h1 using 2; ext i; fin_cases i; rfl
  · intro h
    constructor
    · convert h false using 2; ext i; fin_cases i; rfl
    · convert h true using 2; ext i; fin_cases i; rfl

/-- Sanity 2: a 1-variable `∃` formula evaluates to `true` iff the matrix holds for some value. -/
theorem evalPrefix_ex_one (f : (Fin 1 → Bool) → Bool) :
    evalPrefix [.ex] f = true ↔ ∃ b : Bool, f (fun _ => b) = true := by
  simp only [evalPrefix, Bool.or_eq_true]
  constructor
  · rintro (h0 | h1)
    · exact ⟨false, by convert h0 using 2; ext i; fin_cases i; rfl⟩
    · exact ⟨true, by convert h1 using 2; ext i; fin_cases i; rfl⟩
  · rintro ⟨b, hb⟩
    cases b
    · left; convert hb using 2; ext i; fin_cases i; rfl
    · right; convert hb using 2; ext i; fin_cases i; rfl

/-- Helper: an all-`∃` prefix evaluates to `true` iff some assignment satisfies `f`. -/
theorem evalPrefix_replicate_ex (m : ℕ) (f : (Fin (List.replicate m Quant.ex).length → Bool) → Bool) :
    evalPrefix (List.replicate m Quant.ex) f = true ↔
      ∃ a : Fin (List.replicate m Quant.ex).length → Bool, f a = true := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, evalPrefix]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨a, ha⟩ => by
      convert ha using 2; ext i; exact Fin.elim0 i⟩
  | succ m ih =>
    simp only [List.replicate_succ, evalPrefix, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨Fin.cases false a, ha⟩
      · exact ⟨Fin.cases true a, ha⟩
    · rintro ⟨a, ha⟩
      let a0 : Bool := a ⟨0, Nat.succ_pos _⟩
      let a' : Fin (List.replicate m Quant.ex).length → Bool := fun i => a i.succ
      have heq : a = Fin.cases a0 a' := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      cases h0 : a0
      · left; exact ⟨a', by
          have : Fin.cases false a' = a := by rw [← h0, ← heq]
          rw [this]; exact ha⟩
      · right; exact ⟨a', by
          have : Fin.cases true a' = a := by rw [← h0, ← heq]
          rw [this]; exact ha⟩

/-- Helper: a `∀`-block followed by `qs` universally quantifies the block's variables. -/
theorem evalPrefix_replicate_all_append (m : ℕ) (qs : List Quant)
    (f : (Fin (List.replicate m Quant.all ++ qs).length → Bool) → Bool) :
    evalPrefix (List.replicate m Quant.all ++ qs) f = true ↔
      ∀ x : Fin m → Bool, evalPrefix qs (fun y =>
        f (fun i =>
          if h : i.val < m then x ⟨i.val, h⟩
          else y ⟨i.val - m, by
            have hi := i.isLt
            simp only [List.length_append, List.length_replicate] at hi
            omega⟩)) = true := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, evalPrefix, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ x
      have step : ∀ b : Bool, x 0 = b →
          evalPrefix qs (fun y => f (Fin.cases b (fun j =>
            if h : j.val < m then x ⟨j.val + 1, Nat.succ_lt_succ h⟩
            else y ⟨j.val - m, by
              have hj := j.isLt
              simp only [List.append_eq, List.length_append, List.length_replicate] at hj
              omega⟩))) =
          evalPrefix qs (fun y => f (fun i =>
            if h : i.val < m + 1 then x ⟨i.val, h⟩
            else y ⟨i.val - (m + 1), by
              have hi := i.isLt
              simp only [List.length_append, List.length_replicate] at hi
              omega⟩)) := by
        intro b hxb
        congr 1; ext y; congr 1; ext i
        refine Fin.cases (by simp [hxb]) (fun j => ?_) i
        by_cases hjm : j.val < m
        · simp [hjm]
        · simp [hjm, Nat.succ_sub_succ_eq_sub]
      cases hxb : x 0
      · convert h0 (fun j => x j.succ) using 1; exact (step false hxb).symm
      · convert h1 (fun j => x j.succ) using 1; exact (step true hxb).symm
    · intro h
      constructor
      · intro x
        convert h (Fin.cases false x) using 2; ext y; congr 1; ext i
        refine Fin.cases (by simp) (fun j => ?_) i
        by_cases hjm : j.val < m
        · simp [hjm]
        · simp [hjm, Nat.succ_sub_succ_eq_sub]
      · intro x
        convert h (Fin.cases true x) using 2; ext y; congr 1; ext i
        refine Fin.cases (by simp) (fun j => ?_) i
        by_cases hjm : j.val < m
        · simp [hjm]
        · simp [hjm, Nat.succ_sub_succ_eq_sub]

/-- Sanity 3: an all-`∃` `QBF` evaluates to `true` iff its CNF matrix is satisfiable. -/
theorem qbf_eval_replicate_ex (m : ℕ)
    (cls : List (List (Fin (List.replicate m Quant.ex).length × Bool))) :
    (QBF.mk (List.replicate m Quant.ex) cls).eval = true ↔
      ∃ a : Fin (List.replicate m Quant.ex).length → Bool,
        ∀ cl ∈ cls, ∃ lit ∈ cl, a lit.1 = lit.2 := by
  simp only [QBF.eval, evalPrefix_replicate_ex, evalMatrix, evalClause,
    List.all_eq_true, List.any_eq_true, beq_iff_eq]

/-- Translate a `QFormula` (`∀ x ∃ y`) from `WeakProfilePi2` into `QBF`. -/
def qFormulaToQBF (φ : QFormula) : QBF where
  qprefix := List.replicate φ.numX Quant.all ++ List.replicate φ.numY Quant.ex
  clauses := φ.clauses.map fun cl =>
    (List.finRange 3).map fun j =>
      let v : Fin (List.replicate φ.numX Quant.all ++ List.replicate φ.numY Quant.ex).length :=
        match (cl j).1 with
        | .inl x => ⟨x.val, by simp [List.length_append, List.length_replicate]; omega⟩
        | .inr y => ⟨φ.numX + y.val, by simp [List.length_append, List.length_replicate]⟩
      (v, (cl j).2)

/-- Sanity 4: on `∀…∀∃…∃` 3-CNF formulas, `QBF.eval` agrees with `QFormula.ForallExists`. -/
theorem qbf_eval_qFormulaToQBF (φ : QFormula) :
    (qFormulaToQBF φ).eval = true ↔ φ.ForallExists := by
  simp only [QBF.eval, qFormulaToQBF, evalPrefix_replicate_all_append, evalPrefix_replicate_ex,
    evalMatrix, evalClause, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.mem_map, QFormula.ForallExists, QFormula.Holds]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    refine ⟨fun j => y ⟨j.val, by simp [List.length_replicate]⟩, fun c => ?_⟩
    obtain ⟨lit, hlit_mem, hlit⟩ := hy _ ⟨φ.clauses[c], List.getElem_mem c.isLt, rfl⟩
    rw [List.mem_map] at hlit_mem
    obtain ⟨j, -, rfl⟩ := hlit_mem
    refine ⟨j, ?_⟩
    cases hvar : (φ.clauses[c.val] j).1 with
    | inl vx =>
      have hxlt : vx.val < φ.numX := vx.isLt
      simpa [hvar, hxlt] using hlit
    | inr vy =>
      have hnot : ¬ (φ.numX + vy.val < φ.numX) := by omega
      simpa [hvar, hnot, Nat.add_sub_cancel_left] using hlit
  · intro h x
    obtain ⟨y, hy⟩ := h x
    refine ⟨fun j => y ⟨j.val, by simpa [List.length_replicate] using j.isLt⟩, ?_⟩
    rintro _ ⟨cl, hcl, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcl
    obtain ⟨j, hj⟩ := hy ⟨c, hc⟩
    refine ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    cases hvar : (φ.clauses[c] j).1 with
    | inl vx =>
      have hxlt : vx.val < φ.numX := vx.isLt
      simpa [hvar, hxlt] using hj
    | inr vy =>
      have hnot : ¬ (φ.numX + vy.val < φ.numX) := by omega
      simpa [hvar, hnot, Nat.add_sub_cancel_left] using hj

/-- Sanity 5a: concrete true `∀∃` formula `∀ x₀, ∃ x₁, (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)`. -/
def qbfTrueEx : QBF where
  qprefix := [.all, .ex]
  clauses := [[(⟨0, by decide⟩, true), (⟨1, by decide⟩, false)],
              [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)]]

/-- Sanity 5b: concrete false `∃∀` formula `∃ x₀, ∀ x₁, (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)`. -/
def qbfFalseEx : QBF where
  qprefix := [.ex, .all]
  clauses := [[(⟨0, by decide⟩, true), (⟨1, by decide⟩, false)],
              [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)]]

theorem qbfTrueEx_eval : qbfTrueEx.eval = true := by decide
theorem qbfFalseEx_eval : qbfFalseEx.eval = false := by decide

-- Section 2: Uniform Program AST, Structured Vertex Type, and Preference Lists

/-- Shared padding agents: 4 blocks of `k - 1` agents each (`4k - 4` total). -/
abbrev PadV (k : ℕ) := Fin 4 × Fin (k - 1)

/-- Partner of a padding agent: block `0 ↔ 1`, block `2 ↔ 3`. -/
def padMate {k : ℕ} (p : PadV k) : PadV k :=
  (match p.1 with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
                  | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩, p.2)

/-- Root gadget vertices (5). -/
inductive RootV where | src | mr | rr | fin | fin0
  deriving DecidableEq, Repr

/-- Vertices of a 4-vertex cycle with no way out (`SinkV`). -/
inductive SinkV where | d | a | b | c
  deriving DecidableEq, Repr

/-- 2-vertex Noop module vertices. -/
inductive NoopV where | ent | out
  deriving DecidableEq, Repr

/-- 8-vertex Fail module vertices (4 control + 4-vertex cycle with no way out). -/
inductive FailV where | ent | inp | om | out | sink (s : SinkV)
  deriving DecidableEq, Repr

/-- 18-vertex uniform bit Port module vertices (10 control + two 4-vertex cycles with no way out). -/
inductive PortV where
  | ent | s | x | inp | h | c_ | e | q | d | out
  | tin (t : SinkV) | tq (t : SinkV)
  deriving DecidableEq, Repr

/-- 6-vertex binary Seq2 control vertices. -/
inductive SeqV where | ent | p0 | m0 | p1 | m1 | p2
  deriving DecidableEq, Repr

/-- 4-vertex binary Choice control vertices. -/
inductive ChoiceV where | ent | inp | m | out
  deriving DecidableEq, Repr

/-- 18-vertex Forall outer-sequencer + dispatcher control vertices. -/
inductive ForallV where
  | ent | p (j : Fin 5) | m (j : Fin 4)
  | de | di | mbt | be | mb0 | o0 | mb1 | o1
  deriving DecidableEq, Repr

instance : Fintype RootV :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun | ⟨0,_⟩ => .src | ⟨1,_⟩ => .mr | ⟨2,_⟩ => .rr | ⟨3,_⟩ => .fin | ⟨4,_⟩ => .fin0
      invFun := fun | .src => 0 | .mr => 1 | .rr => 2 | .fin => 3 | .fin0 => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance : Fintype SinkV :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0,_⟩ => .d | ⟨1,_⟩ => .a | ⟨2,_⟩ => .b | ⟨3,_⟩ => .c
      invFun := fun | .d => 0 | .a => 1 | .b => 2 | .c => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance : Fintype NoopV :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun | ⟨0,_⟩ => .ent | ⟨1,_⟩ => .out
      invFun := fun | .ent => 0 | .out => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

instance : Fintype FailV :=
  Fintype.ofEquiv (Fin 4 ⊕ SinkV)
    { toFun := fun | .inl ⟨0,_⟩ => .ent | .inl ⟨1,_⟩ => .inp
                   | .inl ⟨2,_⟩ => .om | .inl ⟨3,_⟩ => .out | .inr s => .sink s
      invFun := fun | .ent => .inl 0 | .inp => .inl 1 | .om => .inl 2
                    | .out => .inl 3 | .sink s => .inr s
      left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr _ => rfl
      right_inv := fun u => by cases u <;> rfl }

instance : Fintype PortV :=
  Fintype.ofEquiv (Fin 10 ⊕ SinkV ⊕ SinkV)
    { toFun := fun | .inl ⟨0,_⟩ => .ent | .inl ⟨1,_⟩ => .s | .inl ⟨2,_⟩ => .x
                   | .inl ⟨3,_⟩ => .inp | .inl ⟨4,_⟩ => .h | .inl ⟨5,_⟩ => .c_
                   | .inl ⟨6,_⟩ => .e | .inl ⟨7,_⟩ => .q | .inl ⟨8,_⟩ => .d
                   | .inl ⟨9,_⟩ => .out | .inr (.inl t) => .tin t | .inr (.inr t) => .tq t
      invFun := fun | .ent => .inl 0 | .s => .inl 1 | .x => .inl 2 | .inp => .inl 3
                    | .h => .inl 4 | .c_ => .inl 5 | .e => .inl 6 | .q => .inl 7
                    | .d => .inl 8 | .out => .inl 9 | .tin t => .inr (.inl t)
                    | .tq t => .inr (.inr t)
      left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun u => by cases u <;> rfl }

instance : Fintype SeqV :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun | ⟨0,_⟩ => .ent | ⟨1,_⟩ => .p0 | ⟨2,_⟩ => .m0
                   | ⟨3,_⟩ => .p1 | ⟨4,_⟩ => .m1 | ⟨5,_⟩ => .p2
      invFun := fun | .ent => 0 | .p0 => 1 | .m0 => 2 | .p1 => 3 | .m1 => 4 | .p2 => 5
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun u => by cases u <;> rfl }

instance : Fintype ChoiceV :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0,_⟩ => .ent | ⟨1,_⟩ => .inp | ⟨2,_⟩ => .m | ⟨3,_⟩ => .out
      invFun := fun | .ent => 0 | .inp => 1 | .m => 2 | .out => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun u => by cases u <;> rfl }

instance : Fintype ForallV :=
  Fintype.ofEquiv (Fin 9 ⊕ Fin 5 ⊕ Fin 4)
    { toFun := fun | .inl ⟨0,_⟩ => .ent | .inl ⟨1,_⟩ => .de | .inl ⟨2,_⟩ => .di
                   | .inl ⟨3,_⟩ => .mbt | .inl ⟨4,_⟩ => .be | .inl ⟨5,_⟩ => .mb0
                   | .inl ⟨6,_⟩ => .o0 | .inl ⟨7,_⟩ => .mb1 | .inl ⟨8,_⟩ => .o1
                   | .inr (.inl j) => .p j | .inr (.inr j) => .m j
      invFun := fun | .ent => .inl 0 | .de => .inl 1 | .di => .inl 2 | .mbt => .inl 3
                    | .be => .inl 4 | .mb0 => .inl 5 | .o0 => .inl 6 | .mb1 => .inl 7
                    | .o1 => .inl 8 | .p j => .inr (.inl j) | .m j => .inr (.inr j)
      left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun u => by cases u <;> rfl }

/-- Bit-port operation kind. -/
inductive PortKind where
  | r0 | r1 | f01 | f10
  deriving DecidableEq, Repr

/-- Structured module AST operating on `n` Boolean bit registers. -/
inductive Prog (n : ℕ) where
  | noop
  | fail
  | port (v : Fin n) (kind : PortKind) (slot : ℕ)
  | seq2 (m0 m1 : Prog n)
  | choice (m0 m1 : Prog n)
  | forallVar (v : Fin n) (s0 s1 : ℕ) (body : Prog n)
  deriving DecidableEq

/-- Local vertex type of a compiled program `M : Prog n`. -/
def ModV {n : ℕ} : Prog n → Type
  | .noop => NoopV
  | .fail => FailV
  | .port _ _ _ => PortV
  | .seq2 m0 m1 => SeqV ⊕ ModV m0 ⊕ ModV m1
  | .choice m0 m1 => ChoiceV ⊕ ModV m0 ⊕ ModV m1
  | .forallVar _ _ _ body => ForallV ⊕ ModV body ⊕ (Fin 4 × PortV)

instance modVDecEq {n : ℕ} : (M : Prog n) → DecidableEq (ModV M)
  | .noop => inferInstanceAs (DecidableEq NoopV)
  | .fail => inferInstanceAs (DecidableEq FailV)
  | .port _ _ _ => inferInstanceAs (DecidableEq PortV)
  | .seq2 m0 m1 => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ (modVDecEq m0) (modVDecEq m1))
  | .choice m0 m1 => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ (modVDecEq m0) (modVDecEq m1))
  | .forallVar _ _ _ body => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ (modVDecEq body) inferInstance)

instance modVFintype {n : ℕ} : (M : Prog n) → Fintype (ModV M)
  | .noop => inferInstanceAs (Fintype NoopV)
  | .fail => inferInstanceAs (Fintype FailV)
  | .port _ _ _ => inferInstanceAs (Fintype PortV)
  | .seq2 m0 m1 => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (modVFintype m0) (modVFintype m1))
  | .choice m0 m1 => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (modVFintype m0) (modVFintype m1))
  | .forallVar _ _ _ body => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (modVFintype body) inferInstance)

/-- Entry vertex of a module `M`. -/
def ModV.ent {n : ℕ} : (M : Prog n) → ModV M
  | .noop => NoopV.ent
  | .fail => FailV.ent
  | .port _ _ _ => PortV.ent
  | .seq2 _ _ => .inl SeqV.ent
  | .choice _ _ => .inl ChoiceV.ent
  | .forallVar _ _ _ _ => .inl ForallV.ent

/-- Exit vertex of a module `M`. -/
def ModV.out {n : ℕ} : (M : Prog n) → ModV M
  | .noop => NoopV.out
  | .fail => FailV.out
  | .port _ _ _ => PortV.out
  | .seq2 _ _ => .inl SeqV.p2
  | .choice _ _ => .inl ChoiceV.out
  | .forallVar _ _ _ _ => .inl (ForallV.p ⟨4, by decide⟩)

/-- Descriptor identifying each read port attached to a bit register. -/
inductive ReadLoc where
  | forallR (pol : Bool)
  | clauseLit (c j : ℕ) (pol : Bool)
  deriving DecidableEq, Repr

/-- Polarity tested by a `ReadLoc`. -/
def ReadLoc.pol : ReadLoc → Bool
  | .forallR p => p
  | .clauseLit _ _ p => p

/-- Ordered list of all read ports on variable `v` in `compileProg Φ`. -/
def bitReads (Φ : QBF) (v : Fin Φ.qprefix.length) : List ReadLoc :=
  (if Φ.qprefix[v.val] == .all then [.forallR false, .forallR true] else []) ++
  ((List.finRange Φ.clauses.length).flatMap fun c =>
    (List.finRange (Φ.clauses[c.val]).length).filterMap fun j =>
      if (Φ.clauses[c.val][j.val]).1 == v then
        some (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2)
      else none)

/-- Number of read ports on variable `v`. -/
def numReads (Φ : QBF) (v : Fin Φ.qprefix.length) : ℕ :=
  (bitReads Φ v).length

/-- Cycle length `L_v = 4 * r_v + 6` of bit register `X_v`. -/
def bitLen (Φ : QBF) (v : Fin Φ.qprefix.length) : ℕ :=
  4 * numReads Φ v + 6

/-- Compile a single clause starting at literal index `j`. -/
def compileClause (Φ : QBF) (c j : ℕ) : List (Fin Φ.qprefix.length × Bool) → Prog Φ.qprefix.length
  | [] => .fail
  | [(v, pol)] =>
      .port v (if pol then .r1 else .r0) ((bitReads Φ v).idxOf (.clauseLit c j pol))
  | (v, pol) :: rest =>
      .choice (.port v (if pol then .r1 else .r0) ((bitReads Φ v).idxOf (.clauseLit c j pol)))
              (compileClause Φ c (j + 1) rest)

/-- Compile a clause list starting at clause index `c`. -/
def compileClauses (Φ : QBF) (c : ℕ) :
    List (List (Fin Φ.qprefix.length × Bool)) → Prog Φ.qprefix.length
  | [] => .noop
  | [cl] => compileClause Φ c 0 cl
  | cl :: rest => .seq2 (compileClause Φ c 0 cl) (compileClauses Φ (c + 1) rest)

/-- Compile the last `rem` quantifier levels of `Φ` (wrapping `compileClauses`). -/
def compileSuffix (Φ : QBF) : (rem : ℕ) → rem ≤ Φ.qprefix.length → Prog Φ.qprefix.length
  | 0, _ => compileClauses Φ 0 Φ.clauses
  | r + 1, hr =>
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      let nxt := compileSuffix Φ r (by omega)
      match Φ.qprefix[v.val] with
      | .all => .forallVar v 0 1 nxt
      | .ex => .seq2 (.choice .noop (.port v .f01 0)) (.seq2 nxt (.port v .f10 0))

/-- Top-level compiled program for `Φ`. -/
def compileProg (Φ : QBF) : Prog Φ.qprefix.length :=
  compileSuffix Φ Φ.qprefix.length le_rfl

/-- Locate the embedding `PortV → ModV M` of the port `(v, kind, slot)` in `M`. -/
def findPort {n : ℕ} : (M : Prog n) → Fin n → PortKind → ℕ → Option (PortV → ModV M)
  | .noop, _, _, _ => none
  | .fail, _, _, _ => none
  | .port v' k' s', v, k, s =>
      if v' = v ∧ k' = k ∧ s' = s then some id else none
  | .seq2 m0 m1, v, k, s =>
      match findPort m0 v k s with
      | some f => some (fun p => .inr (.inl (f p)))
      | none => (findPort m1 v k s).map (fun f p => .inr (.inr (f p)))
  | .choice m0 m1, v, k, s =>
      match findPort m0 v k s with
      | some f => some (fun p => .inr (.inl (f p)))
      | none => (findPort m1 v k s).map (fun f p => .inr (.inr (f p)))
  | .forallVar v' s0 s1 body, v, k, s =>
      if v' = v ∧ k = .r0 ∧ s = s0 then some (fun p => .inr (.inr (⟨0, by decide⟩, p)))
      else if v' = v ∧ k = .r1 ∧ s = s1 then some (fun p => .inr (.inr (⟨1, by decide⟩, p)))
      else if v' = v ∧ k = .f01 ∧ s = 0 then some (fun p => .inr (.inr (⟨2, by decide⟩, p)))
      else if v' = v ∧ k = .f10 ∧ s = 0 then some (fun p => .inr (.inr (⟨3, by decide⟩, p)))
      else (findPort body v k s).map (fun f p => .inr (.inl (f p)))

/-- Count occurrences of port `(v, kind, slot)` in `M`. -/
def portCount {n : ℕ} : (M : Prog n) → Fin n → PortKind → ℕ → ℕ
  | .noop, _, _, _ => 0
  | .fail, _, _, _ => 0
  | .port v' k' s', v, k, s => if v' = v ∧ k' = k ∧ s' = s then 1 else 0
  | .seq2 m0 m1, v, k, s => portCount m0 v k s + portCount m1 v k s
  | .choice m0 m1, v, k, s => portCount m0 v k s + portCount m1 v k s
  | .forallVar v' s0 s1 body, v, k, s =>
      (if v' = v ∧ k = .r0 ∧ s = s0 then 1 else 0) +
      (if v' = v ∧ k = .r1 ∧ s = s1 then 1 else 0) +
      (if v' = v ∧ k = .f01 ∧ s = 0 then 1 else 0) +
      (if v' = v ∧ k = .f10 ∧ s = 0 then 1 else 0) +
      portCount body v k s

/-- Bit register vertices across all `n` variables. -/
abbrev BitV (Φ : QBF) := (v : Fin Φ.qprefix.length) × Fin (bitLen Φ v)

/-- Core (non-padding) vertex type for `Φ`. -/
inductive CoreV (Φ : QBF) where
  | root (r : RootV)
  | mod (x : ModV (compileProg Φ))
  | bit (b : BitV Φ)

instance (Φ : QBF) : DecidableEq (CoreV Φ) := fun a b =>
  match a, b with
  | .root x, .root y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .mod x, .mod y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .bit x, .bit y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .root _, .mod _ => isFalse (by intro e; cases e)
  | .root _, .bit _ => isFalse (by intro e; cases e)
  | .mod _, .root _ => isFalse (by intro e; cases e)
  | .mod _, .bit _ => isFalse (by intro e; cases e)
  | .bit _, .root _ => isFalse (by intro e; cases e)
  | .bit _, .mod _ => isFalse (by intro e; cases e)

instance (Φ : QBF) : Fintype (CoreV Φ) :=
  Fintype.ofEquiv (RootV ⊕ ModV (compileProg Φ) ⊕ BitV Φ)
    { toFun := fun | .inl r => .root r | .inr (.inl m) => .mod m | .inr (.inr b) => .bit b
      invFun := fun | .root r => .inl r | .mod m => .inr (.inl m) | .bit b => .inr (.inr b)
      left_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun u => by cases u <;> rfl }

/-- Full vertex type of the instance for `(Φ, k)`. -/
abbrev QBFV (Φ : QBF) (k : ℕ) := CoreV Φ ⊕ PadV k

/-- Padding block `P_b` (`k - 1` agents). -/
def padBlock (Φ : QBF) (k : ℕ) (b : Fin 4) : List (QBFV Φ k) :=
  (List.finRange (k - 1)).map fun j => .inr (b, j)

/-- Shortened padding block `P_0 \ {P_{0,0}}` (`k - 2` agents for `k ≥ 2`). -/
def padBlock0m1 (Φ : QBF) (k : ℕ) : List (QBFV Φ k) :=
  ((List.finRange (k - 1)).drop 1).map fun j => .inr (⟨0, by decide⟩, j)

/-- Bit cycle index `tv` (`in`-target) of port `(kind, slot)` on a bit of length `L = 4r + 6`. -/
def portTvNat (r : ℕ) (kind : PortKind) (slot : ℕ) : ℕ :=
  match kind with
  | .r0 => 4 * slot + 4
  | .r1 => 4 * slot + 5
  | .f01 => 0
  | .f10 => 4 * r + 5

/-- Bit cycle index `tu` (`c_`-target) of port `(kind, slot)` on a bit of length `L = 4r + 6`. -/
def portTuNat (kind : PortKind) (slot : ℕ) : ℕ :=
  match kind with
  | .r0 => 4 * slot + 3
  | .r1 => 4 * slot + 4
  | .f01 => 1
  | .f10 => 0

/-- Bit vertex `tv` for port `(v, kind, slot)` (clamped modulo `bitLen Φ v`). -/
def portTv (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ) : QBFV Φ k :=
  .inl (.bit ⟨v, ⟨portTvNat (numReads Φ v) kind slot % bitLen Φ v,
    Nat.mod_lt _ (by simp [bitLen])⟩⟩)

/-- Bit vertex `tu` for port `(v, kind, slot)` (clamped modulo `bitLen Φ v`). -/
def portTu (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ) : QBFV Φ k :=
  .inl (.bit ⟨v, ⟨portTuNat kind slot % bitLen Φ v,
    Nat.mod_lt _ (by simp [bitLen])⟩⟩)

/-- Preference list for a 4-vertex cycle with no way out (`SinkV`) attached to `entry`. -/
def sinkPref (Φ : QBF) (k : ℕ) (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k) :
    SinkV → List (QBFV Φ k)
  | .d => [entry] ++ padBlock Φ k 0 ++ [lift .a] ++ padBlock Φ k 1
  | .a => [lift .d, lift .c] ++ padBlock Φ k 0 ++ [lift .b] ++ padBlock Φ k 1
  | .b => [lift .a] ++ padBlock Φ k 0 ++ [lift .c] ++ padBlock Φ k 1
  | .c => [lift .b] ++ padBlock Φ k 0 ++ [lift .a] ++ padBlock Φ k 1

/-- Preference list for the 18-vertex uniform bit Port module. -/
def portPref (Φ : QBF) (k : ℕ) (caller ret tv tu : QBFV Φ k) (lift : PortV → QBFV Φ k) :
    PortV → List (QBFV Φ k)
  | .ent => [caller] ++ padBlock Φ k 0 ++ [lift .s] ++ padBlock Φ k 1 ++ [lift .d] ++ padBlock Φ k 2
  | .s => [lift .q] ++ padBlock0m1 Φ k ++ [lift .ent, lift .x] ++ padBlock Φ k 1
  | .x => [lift .s] ++ padBlock Φ k 0 ++ [lift .inp] ++ padBlock Φ k 1
  | .inp => [lift .x] ++ padBlock Φ k 0 ++ [tv, lift (.tin .d)] ++ padBlock Φ k 1
  | .h => [lift .c_] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1
  | .c_ => [tu] ++ padBlock Φ k 0 ++ [lift .h] ++ padBlock Φ k 1
  | .e => [lift .h] ++ padBlock Φ k 0 ++ [lift .q, lift .d] ++ padBlock Φ k 1
  | .q => [lift .e] ++ padBlock Φ k 0 ++ [lift .s, lift (.tq .d)] ++ padBlock Φ k 1
  | .d => [lift .ent] ++ padBlock Φ k 0 ++ [lift .e] ++ padBlock Φ k 1 ++ [lift .out] ++ padBlock Φ k 2
  | .out => [lift .d] ++ padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1
  | .tin t => sinkPref Φ k (lift .inp) (fun u => lift (.tin u)) t
  | .tq t => sinkPref Φ k (lift .q) (fun u => lift (.tq u)) t

/-- Preference list for any compiled program module `M : Prog Φ.qprefix.length`. -/
def modPref (Φ : QBF) (k : ℕ) : (M : Prog Φ.qprefix.length) →
    QBFV Φ k → QBFV Φ k → (ModV M → QBFV Φ k) → ModV M → List (QBFV Φ k)
  | .noop, caller, ret, lift, u =>
      match u with
      | NoopV.ent => [caller] ++ padBlock Φ k 0 ++ [lift NoopV.out] ++ padBlock Φ k 1
      | NoopV.out => [lift NoopV.ent] ++ padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1
  | .fail, caller, ret, lift, u =>
      match u with
      | FailV.ent => [caller] ++ padBlock Φ k 0 ++ [lift FailV.inp] ++ padBlock Φ k 1
      | FailV.inp => [lift FailV.ent] ++ padBlock Φ k 0 ++ [lift (FailV.sink .d)] ++ padBlock Φ k 1
      | FailV.om => [lift FailV.out] ++ padBlock Φ k 0
      | FailV.out => [lift FailV.om] ++ padBlock Φ k 0 ++ [ret] ++ padBlock Φ k 1
      | FailV.sink t => sinkPref Φ k (lift FailV.inp) (fun s => lift (FailV.sink s)) t
  | .port v kind slot, caller, ret, lift, u =>
      portPref Φ k caller ret (portTv Φ k v kind slot) (portTu Φ k v kind slot) lift u
  | .seq2 m0 m1, caller, ret, lift, u =>
      let L (s : SeqV) := lift (.inl s)
      let e0 := lift (.inr (.inl (ModV.ent m0)))
      let o0 := lift (.inr (.inl (ModV.out m0)))
      let e1 := lift (.inr (.inr (ModV.ent m1)))
      let o1 := lift (.inr (.inr (ModV.out m1)))
      match u with
      | .inl .ent => [caller] ++ padBlock Φ k 0 ++ [L .p0] ++ padBlock Φ k 1
      | .inl .p0 => [L .ent] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1 ++ [e0] ++ padBlock Φ k 2
      | .inl .m0 => [L .p1, L .p0] ++ padBlock Φ k 0
      | .inl .p1 => [o0] ++ padBlock Φ k 0 ++ [L .m0] ++ padBlock Φ k 1 ++
                    [L .m1] ++ padBlock Φ k 2 ++ [e1] ++ padBlock Φ k 3
      | .inl .m1 => [L .p2, L .p1] ++ padBlock Φ k 0
      | .inl .p2 => [o1] ++ padBlock Φ k 0 ++ [L .m1] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2
      | .inr (.inl z) => modPref Φ k m0 (L .p0) (L .p1) (fun w => lift (.inr (.inl w))) z
      | .inr (.inr z) => modPref Φ k m1 (L .p1) (L .p2) (fun w => lift (.inr (.inr w))) z
  | .choice m0 m1, caller, ret, lift, u =>
      let L (c : ChoiceV) := lift (.inl c)
      let e0 := lift (.inr (.inl (ModV.ent m0)))
      let o0 := lift (.inr (.inl (ModV.out m0)))
      let e1 := lift (.inr (.inr (ModV.ent m1)))
      let o1 := lift (.inr (.inr (ModV.out m1)))
      match u with
      | .inl .ent => [caller] ++ padBlock Φ k 0 ++ [L .inp] ++ padBlock Φ k 1
      | .inl .inp => [L .ent] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1 ++ [e0, e1] ++ padBlock Φ k 2
      | .inl .m => [L .out, L .inp] ++ padBlock Φ k 0
      | .inl .out => [o0, o1] ++ padBlock Φ k 0 ++ [L .m] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2
      | .inr (.inl z) => modPref Φ k m0 (L .inp) (L .out) (fun w => lift (.inr (.inl w))) z
      | .inr (.inr z) => modPref Φ k m1 (L .inp) (L .out) (fun w => lift (.inr (.inr w))) z
  | .forallVar v s0 s1 body, caller, ret, lift, u =>
      let L (f : ForallV) := lift (.inl f)
      let P (i : Fin 4) (pv : PortV) := lift (.inr (.inr (i, pv)))
      let be := lift (.inr (.inl (ModV.ent body)))
      let bo := lift (.inr (.inl (ModV.out body)))
      match u with
      | .inl .de => [L (.p 0), L (.p 2)] ++ padBlock Φ k 0 ++ [L .di] ++ padBlock Φ k 1
      | .inl .di => [L .de] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++ [be] ++ padBlock Φ k 2
      | .inl .mbt => [L .be, L .di] ++ padBlock Φ k 0
      | .inl .be => [bo] ++ padBlock Φ k 0 ++ [L .mbt] ++ padBlock Φ k 1 ++
                    [L .mb0, L .mb1] ++ padBlock Φ k 2 ++ [P 0 .ent, P 1 .ent] ++ padBlock Φ k 3
      | .inl .mb0 => [L .o0, L .be] ++ padBlock Φ k 0
      | .inl .o0 => [P 0 .out] ++ padBlock Φ k 0 ++ [L .mb0] ++ padBlock Φ k 1 ++ [L (.p 1)] ++ padBlock Φ k 2
      | .inl .mb1 => [L .o1, L .be] ++ padBlock Φ k 0
      | .inl .o1 => [P 1 .out] ++ padBlock Φ k 0 ++ [L .mb1] ++ padBlock Φ k 1 ++ [L (.p 3)] ++ padBlock Φ k 2
      | .inl .ent => [caller] ++ padBlock Φ k 0 ++ [L (.p 0)] ++ padBlock Φ k 1
      | .inl (.p ⟨0, _⟩) => [L .ent] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1 ++ [L .de] ++ padBlock Φ k 2
      | .inl (.p ⟨1, _⟩) => [L .o0] ++ padBlock Φ k 0 ++ [L (.m 0)] ++ padBlock Φ k 1 ++
                            [L (.m 1)] ++ padBlock Φ k 2 ++ [P 2 .ent] ++ padBlock Φ k 3
      | .inl (.p ⟨2, _⟩) => [P 2 .out] ++ padBlock Φ k 0 ++ [L (.m 1)] ++ padBlock Φ k 1 ++
                            [L (.m 2)] ++ padBlock Φ k 2 ++ [L .de] ++ padBlock Φ k 3
      | .inl (.p ⟨3, _⟩) => [L .o1] ++ padBlock Φ k 0 ++ [L (.m 2)] ++ padBlock Φ k 1 ++
                            [L (.m 3)] ++ padBlock Φ k 2 ++ [P 3 .ent] ++ padBlock Φ k 3
      | .inl (.p ⟨4, _⟩) => [P 3 .out] ++ padBlock Φ k 0 ++ [L (.m 3)] ++ padBlock Φ k 1 ++ [ret] ++ padBlock Φ k 2
      | .inl (.m j) => [L (.p j.succ), L (.p j.castSucc)] ++ padBlock Φ k 0
      | .inr (.inl z) => modPref Φ k body (L .di) (L .be) (fun w => lift (.inr (.inl w))) z
      | .inr (.inr (⟨0, _⟩, pv)) =>
          portPref Φ k (L .be) (L .o0) (portTv Φ k v .r0 s0) (portTu Φ k v .r0 s0) (P 0) pv
      | .inr (.inr (⟨1, _⟩, pv)) =>
          portPref Φ k (L .be) (L .o1) (portTv Φ k v .r1 s1) (portTu Φ k v .r1 s1) (P 1) pv
      | .inr (.inr (⟨2, _⟩, pv)) =>
          portPref Φ k (L (.p 1)) (L (.p 2)) (portTv Φ k v .f01 0) (portTu Φ k v .f01 0) (P 2) pv
      | .inr (.inr (⟨3, _⟩, pv)) =>
          portPref Φ k (L (.p 3)) (L (.p 4)) (portTv Φ k v .f10 0) (portTu Φ k v .f10 0) (P 3) pv

/-- Preference list for the 5-vertex Root gadget. -/
def rootPref (Φ : QBF) (k : ℕ) : RootV → List (QBFV Φ k)
  | .src => [.inl (.root .mr)] ++ padBlock Φ k 0 ++
            [.inl (.mod (ModV.ent (compileProg Φ)))] ++ padBlock Φ k 1
  | .mr => [.inl (.root .rr), .inl (.root .src)] ++ padBlock Φ k 0
  | .rr => [.inl (.mod (ModV.out (compileProg Φ)))] ++ padBlock Φ k 0 ++
           [.inl (.root .mr)] ++ padBlock Φ k 1 ++ [.inl (.root .fin)] ++ padBlock Φ k 2
  | .fin => [.inl (.root .rr)] ++ padBlock Φ k 0 ++ [.inl (.root .fin0)] ++ padBlock Φ k 1
  | .fin0 => [.inl (.root .fin)] ++ padBlock Φ k 0

/-- Helper: lookup a port vertex `(v, kind, slot, pv)` inside `compileProg Φ` as a 0/1-element list. -/
def portVertList (Φ : QBF) (k : ℕ) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (pv : PortV) : List (QBFV Φ k) :=
  match findPort (compileProg Φ) v kind slot with
  | some f => [.inl (.mod (f pv))]
  | none => []

/-- Preference list for bit register vertex `⟨v, idx⟩`. -/
def bitPref (Φ : QBF) (k : ℕ) (b : BitV Φ) : List (QBFV Φ k) :=
  let v := b.1
  let idx := b.2.val
  let r := numReads Φ v
  let L := bitLen Φ v
  have hL : 6 ≤ L := by simp [L, bitLen]
  have hlt : idx < L := b.2.isLt
  let B (i : ℕ) (hi : i < L) : QBFV Φ k := .inl (.bit ⟨v, ⟨i, hi⟩⟩)
  let P0 := padBlock Φ k 0
  let P1 := padBlock Φ k 1
  let P2 := padBlock Φ k 2
  if h0 : idx = 0 then
    portVertList Φ k v .f01 0 .inp ++ P0 ++ [B (L - 1) (by omega)] ++ P1 ++
      [B 1 (by omega)] ++ portVertList Φ k v .f10 0 .c_ ++ P2
  else if h1 : idx = 1 then
    [B 2 (by omega)] ++ P0 ++ [B 0 (by omega)] ++ P1 ++
      portVertList Φ k v .f01 0 .c_ ++ P2
  else if hlast : idx = L - 1 then
    portVertList Φ k v .f10 0 .inp ++ P0 ++ [B (L - 2) (by omega), B 0 (by omega)] ++ P1
  else
    let prv := B (idx - 1) (by omega)
    let nxt := B (idx + 1) (by omega)
    if hge : 3 ≤ idx then
      let s := (idx - 3) / 4
      let off := (idx - 3) % 4
      if hs : s < r then
        let pol := ((bitReads Φ v)[s]'hs).pol
        let kind : PortKind := if pol then .r1 else .r0
        if (pol = false ∧ off = 0) ∨ (pol = true ∧ off = 1) then
          [nxt] ++ P0 ++ [prv] ++ portVertList Φ k v kind s .c_ ++ P1
        else if (pol = false ∧ off = 1) ∨ (pol = true ∧ off = 2) then
          [nxt] ++ P0 ++ portVertList Φ k v kind s .inp ++ P1 ++ [prv] ++ P2
        else
          [nxt] ++ P0 ++ [prv] ++ P1
      else
        [nxt] ++ P0 ++ [prv] ++ P1
    else
      [nxt] ++ P0 ++ [prv] ++ P1

/-- Preference list for any core vertex. -/
def corePref (Φ : QBF) (k : ℕ) : CoreV Φ → List (QBFV Φ k)
  | .root r => rootPref Φ k r
  | .mod u => modPref Φ k (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
      (fun w => .inl (.mod w)) u
  | .bit b => bitPref Φ k b

/-- Computable complete list of all `SinkV` vertices. -/
def allSinkV : List SinkV := [.d, .a, .b, .c]

/-- Computable complete list of all `PortV` vertices. -/
def allPortV : List PortV :=
  [.ent, .s, .x, .inp, .h, .c_, .e, .q, .d, .out] ++
  allSinkV.map PortV.tin ++ allSinkV.map PortV.tq

/-- Computable complete list of all `ForallV` vertices. -/
def allForallV : List ForallV :=
  [.ent, .de, .di, .mbt, .be, .mb0, .o0, .mb1, .o1] ++
  (List.finRange 5).map ForallV.p ++ (List.finRange 4).map ForallV.m

/-- Computable complete list of all vertices of `ModV M`. -/
def allModVerts {n : ℕ} : (M : Prog n) → List (ModV M)
  | .noop => [NoopV.ent, NoopV.out]
  | .fail => [FailV.ent, FailV.inp, FailV.om, FailV.out] ++ allSinkV.map FailV.sink
  | .port _ _ _ => allPortV
  | .seq2 m0 m1 =>
      ([SeqV.ent, .p0, .m0, .p1, .m1, .p2].map Sum.inl) ++
      ((allModVerts m0).map fun z => .inr (.inl z)) ++
      ((allModVerts m1).map fun z => .inr (.inr z))
  | .choice m0 m1 =>
      ([ChoiceV.ent, .inp, .m, .out].map Sum.inl) ++
      ((allModVerts m0).map fun z => .inr (.inl z)) ++
      ((allModVerts m1).map fun z => .inr (.inr z))
  | .forallVar _ _ _ body =>
      (allForallV.map Sum.inl) ++
      ((allModVerts body).map fun z => .inr (.inl z)) ++
      ((List.finRange 4).flatMap fun i => allPortV.map fun pv => .inr (.inr (i, pv)))

/-- Computable complete list of all core vertices in `CoreV Φ`. -/
def allCoreVerts (Φ : QBF) : List (CoreV Φ) :=
  ([RootV.src, .mr, .rr, .fin, .fin0].map CoreV.root) ++
  ((allModVerts (compileProg Φ)).map CoreV.mod) ++
  ((List.finRange Φ.qprefix.length).flatMap fun v =>
    (List.finRange (bitLen Φ v)).map fun idx => CoreV.bit ⟨v, idx⟩)

/-- Full preference list of every vertex in `QBFV Φ k`. -/
def qbfPref (Φ : QBF) (k : ℕ) : QBFV Φ k → List (QBFV Φ k)
  | .inl u => corePref Φ k u
  | .inr p => .inr (padMate p) ::
      ((allCoreVerts Φ).filter fun u => (corePref Φ k u).contains (.inr p)).map Sum.inl

/-- Resting partner inside `SinkV`. -/
def sinkRest : SinkV → SinkV
  | .d => .a | .a => .d | .b => .c | .c => .b

/-- Resting partner inside `PortV`. -/
def portRest : PortV → PortV
  | .ent => .s | .s => .ent | .x => .inp | .inp => .x | .h => .c_ | .c_ => .h
  | .e => .q | .q => .e | .d => .out | .out => .d
  | .tin t => .tin (sinkRest t) | .tq t => .tq (sinkRest t)

/-- Resting partner inside `ModV M`. -/
def modRest {n : ℕ} : (M : Prog n) → ModV M → ModV M
  | .noop, NoopV.ent => NoopV.out
  | .noop, NoopV.out => NoopV.ent
  | .fail, FailV.ent => FailV.inp
  | .fail, FailV.inp => FailV.ent
  | .fail, FailV.om => FailV.out
  | .fail, FailV.out => FailV.om
  | .fail, FailV.sink t => FailV.sink (sinkRest t)
  | .port _ _ _, pv => portRest pv
  | .seq2 _ _, .inl .ent => .inl .p0
  | .seq2 _ _, .inl .p0 => .inl .ent
  | .seq2 _ _, .inl .m0 => .inl .p1
  | .seq2 _ _, .inl .p1 => .inl .m0
  | .seq2 _ _, .inl .m1 => .inl .p2
  | .seq2 _ _, .inl .p2 => .inl .m1
  | .seq2 m0 _, .inr (.inl z) => .inr (.inl (modRest m0 z))
  | .seq2 _ m1, .inr (.inr z) => .inr (.inr (modRest m1 z))
  | .choice _ _, .inl .ent => .inl .inp
  | .choice _ _, .inl .inp => .inl .ent
  | .choice _ _, .inl .m => .inl .out
  | .choice _ _, .inl .out => .inl .m
  | .choice m0 _, .inr (.inl z) => .inr (.inl (modRest m0 z))
  | .choice _ m1, .inr (.inr z) => .inr (.inr (modRest m1 z))
  | .forallVar _ _ _ _, .inl .de => .inl .di
  | .forallVar _ _ _ _, .inl .di => .inl .de
  | .forallVar _ _ _ _, .inl .mbt => .inl .be
  | .forallVar _ _ _ _, .inl .be => .inl .mbt
  | .forallVar _ _ _ _, .inl .mb0 => .inl .o0
  | .forallVar _ _ _ _, .inl .o0 => .inl .mb0
  | .forallVar _ _ _ _, .inl .mb1 => .inl .o1
  | .forallVar _ _ _ _, .inl .o1 => .inl .mb1
  | .forallVar _ _ _ _, .inl .ent => .inl (.p ⟨0, by decide⟩)
  | .forallVar _ _ _ _, .inl (.p ⟨0, _⟩) => .inl .ent
  | .forallVar _ _ _ _, .inl (.p ⟨j + 1, hj⟩) => .inl (.m ⟨j, by omega⟩)
  | .forallVar _ _ _ _, .inl (.m j) => .inl (.p j.succ)
  | .forallVar _ _ _ body, .inr (.inl z) => .inr (.inl (modRest body z))
  | .forallVar _ _ _ _, .inr (.inr (i, pv)) => .inr (.inr (i, portRest pv))

/-- Bit `0`-state matching (`M_0`): `(fL, fR)` and `(v_{2t}, v_{2t+1})`. -/
def bitMatch0 (Φ : QBF) (v : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v)) : Fin (bitLen Φ v) :=
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  have hlt : idx.val < bitLen Φ v := idx.isLt
  if h0 : idx.val = 0 then ⟨bitLen Φ v - 1, by omega⟩
  else if hl : idx.val = bitLen Φ v - 1 then ⟨0, by omega⟩
  else if ho : idx.val % 2 = 1 then ⟨idx.val + 1, by omega⟩
  else ⟨idx.val - 1, by omega⟩

/-- Bit `1`-state matching (`M_1`): `(fL, v_0)`, `(v_1, v_2)`, ..., `(v_{last}, fR)`. -/
def bitMatch1 (Φ : QBF) (v : Fin Φ.qprefix.length) (idx : Fin (bitLen Φ v)) : Fin (bitLen Φ v) :=
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  have hlt : idx.val < bitLen Φ v := idx.isLt
  if he : idx.val % 2 = 0 then ⟨idx.val + 1, by omega⟩
  else ⟨idx.val - 1, by omega⟩

/-- Starting matching function `μ₀` (`Root.src` single, everything else at rest, all bits `0`). -/
def qbfStartFun (Φ : QBF) (k : ℕ) : QBFV Φ k → QBFV Φ k
  | .inl (.root .src) => .inl (.root .src)
  | .inl (.root .mr) => .inl (.root .rr)
  | .inl (.root .rr) => .inl (.root .mr)
  | .inl (.root .fin) => .inl (.root .fin0)
  | .inl (.root .fin0) => .inl (.root .fin)
  | .inl (.mod u) => .inl (.mod (modRest (compileProg Φ) u))
  | .inl (.bit ⟨v, idx⟩) => .inl (.bit ⟨v, bitMatch0 Φ v idx⟩)
  | .inr p => .inr (padMate p)

theorem padMate_involutive {k : ℕ} : Function.Involutive (@padMate k) := by
  rintro ⟨b, j⟩; fin_cases b <;> rfl

theorem sinkRest_involutive : Function.Involutive sinkRest := by
  intro s; cases s <;> rfl

theorem portRest_involutive : Function.Involutive portRest := by
  intro pv; cases pv <;> simp [portRest, sinkRest_involutive _]

theorem modRest_involutive {n : ℕ} (M : Prog n) : Function.Involutive (modRest M) := by
  induction M with
  | noop => intro u; cases u <;> rfl
  | fail => intro u; cases u <;> simp [modRest, sinkRest_involutive _]
  | port _ _ _ => exact portRest_involutive
  | seq2 m0 m1 ih0 ih1 =>
    rintro (s | (z | z))
    · cases s <;> rfl
    · simp [modRest, ih0 z]
    · simp [modRest, ih1 z]
  | choice m0 m1 ih0 ih1 =>
    rintro (c | (z | z))
    · cases c <;> rfl
    · simp [modRest, ih0 z]
    · simp [modRest, ih1 z]
  | forallVar _ _ _ body ih =>
    rintro (f | (z | ⟨i, pv⟩))
    · cases f with
      | p j => fin_cases j <;> rfl
      | m j => fin_cases j <;> rfl
      | _ => rfl
    · simp [modRest, ih z]
    · simp [modRest, portRest_involutive pv]

theorem bitMatch0_involutive (Φ : QBF) (v : Fin Φ.qprefix.length) :
    Function.Involutive (bitMatch0 Φ v) := by
  intro idx
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  have hlt := idx.isLt
  ext
  have hne : bitLen Φ v - 1 ≠ 0 := by omega
  by_cases h0 : idx.val = 0
  · simp [bitMatch0, h0, hne]
  by_cases hl : idx.val = bitLen Φ v - 1
  · simp [bitMatch0, hl, hne]
  by_cases ho : idx.val % 2 = 1
  · have h2 : idx.val + 1 ≠ bitLen Φ v - 1 := by omega
    have h3 : (idx.val + 1) % 2 ≠ 1 := by omega
    simp [bitMatch0, h0, hl, ho, h2, h3]
  · have h1 : idx.val - 1 ≠ 0 := by omega
    have h2 : idx.val - 1 ≠ bitLen Φ v - 1 := by omega
    have h3 : (idx.val - 1) % 2 = 1 := by omega
    simp [bitMatch0, h0, hl, ho, h1, h2, h3]; omega

theorem qbfStartFun_involutive (Φ : QBF) (k : ℕ) : Function.Involutive (qbfStartFun Φ k) := by
  rintro ((r | u | ⟨v, idx⟩) | p)
  · cases r <;> rfl
  · simp [qbfStartFun, modRest_involutive _ u]
  · simp [qbfStartFun, bitMatch0_involutive Φ v idx]
  · simp [qbfStartFun, padMate_involutive p]

/-- Starting acceptable matching `μ₀` for `(Φ, k)`. -/
def qbfStart (Φ : QBF) (k : ℕ) : Matching (QBFV Φ k) :=
  ⟨(qbfStartFun_involutive Φ k).toPerm _, qbfStartFun_involutive Φ k⟩

-- Section 3: List Well-Formedness, Acceptability Graph, Profile, and Vertex Bound

-- 3.1 Padding block, core enumeration, and `bitReads` lemmas

theorem mem_padBlock {Φ : QBF} {k : ℕ} {b : Fin 4} {x : QBFV Φ k} :
    x ∈ padBlock Φ k b ↔ ∃ j : Fin (k - 1), x = .inr (b, j) := by
  simp [padBlock, eq_comm]

theorem mem_padBlock0m1 {Φ : QBF} {k : ℕ} {x : QBFV Φ k} :
    x ∈ padBlock0m1 Φ k ↔ ∃ j : Fin (k - 1), 1 ≤ j.val ∧ x = .inr (⟨0, by decide⟩, j) := by
  simp only [padBlock0m1, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_iff_getElem] at hj
    obtain ⟨i, hi, heq⟩ := hj
    have hi' : 1 + i < k - 1 := by
      simp only [List.length_drop, List.length_finRange] at hi; omega
    simp only [List.getElem_drop, List.getElem_finRange] at heq
    exact ⟨j, by rw [← heq]; dsimp; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    have hlt : j.val - 1 < ((List.finRange (k - 1)).drop 1).length := by
      simp only [List.length_drop, List.length_finRange]; omega
    refine ⟨j.val - 1, hlt, ?_⟩
    simp only [List.getElem_drop, List.getElem_finRange]
    ext; dsimp; omega

theorem padBlock_nodup (Φ : QBF) (k : ℕ) (b : Fin 4) : (padBlock Φ k b).Nodup := by
  refine (List.nodup_finRange (k - 1)).map ?_
  intro a c h; cases h; rfl

theorem padBlock0m1_nodup (Φ : QBF) (k : ℕ) : (padBlock0m1 Φ k).Nodup := by
  have hd : ((List.finRange (k - 1)).drop 1).Nodup := (List.nodup_finRange (k - 1)).drop
  exact hd.map fun a c h => by cases h; rfl

theorem padBlock_length (Φ : QBF) (k : ℕ) (b : Fin 4) : (padBlock Φ k b).length = k - 1 := by
  simp [padBlock]

theorem padBlock0m1_length (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : (padBlock0m1 Φ k).length = k - 2 := by
  simp [padBlock0m1]; omega

theorem inl_not_mem_padBlock {Φ : QBF} {k : ℕ} {b : Fin 4} (u : CoreV Φ) :
    .inl u ∉ padBlock Φ k b := by
  simp [mem_padBlock]

theorem inl_not_mem_padBlock0m1 {Φ : QBF} {k : ℕ} (u : CoreV Φ) :
    .inl u ∉ padBlock0m1 Φ k := by
  simp [mem_padBlock0m1]

theorem padBlock_disjoint {Φ : QBF} {k : ℕ} {b1 b2 : Fin 4} (hne : b1 ≠ b2) :
    List.Disjoint (padBlock Φ k b1) (padBlock Φ k b2) := by
  intro x h1 h2
  rw [mem_padBlock] at h1 h2
  obtain ⟨j1, rfl⟩ := h1; obtain ⟨j2, heq⟩ := h2
  cases heq; exact hne rfl

theorem padBlock0m1_disjoint {Φ : QBF} {k : ℕ} {b : Fin 4} (hne : (⟨0, by decide⟩ : Fin 4) ≠ b) :
    List.Disjoint (padBlock0m1 Φ k) (padBlock Φ k b) := by
  intro x h1 h2
  rw [mem_padBlock0m1] at h1; rw [mem_padBlock] at h2
  obtain ⟨j1, _, rfl⟩ := h1; obtain ⟨j2, heq⟩ := h2
  cases heq; exact hne rfl

theorem allModVerts_nodup {n : ℕ} (M : Prog n) : (allModVerts M).Nodup := by
  have hs : allSinkV.Nodup := by decide
  have hp : allPortV.Nodup := by decide
  have hf : allForallV.Nodup := by decide
  have hnoop : ([NoopV.ent, NoopV.out]).Nodup := by decide
  have hfail : ([FailV.ent, FailV.inp, FailV.om, FailV.out]).Nodup := by decide
  have hseq : ([SeqV.ent, .p0, .m0, .p1, .m1, .p2]).Nodup := by decide
  have hch : ([ChoiceV.ent, .inp, .m, .out]).Nodup := by decide
  induction M with
  | noop => exact hnoop
  | fail =>
    simp only [allModVerts, List.nodup_append, List.mem_map]
    refine ⟨hfail, hs.map (fun _ _ h => by cases h; rfl), ?_⟩
    rintro x hx _ ⟨_, _, rfl⟩ rfl; simp at hx
  | port _ _ _ => exact hp
  | seq2 m0 m1 ih0 ih1 =>
    simp only [allModVerts, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hseq.map (fun _ _ h => by cases h; rfl),
             ih0.map (fun _ _ h => by cases h; rfl), ?_⟩,
            ih1.map (fun _ _ h => by cases h; rfl), ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h
  | choice m0 m1 ih0 ih1 =>
    simp only [allModVerts, List.nodup_append, List.mem_append, List.mem_map]
    refine ⟨⟨hch.map (fun _ _ h => by cases h; rfl),
             ih0.map (fun _ _ h => by cases h; rfl), ?_⟩,
            ih1.map (fun _ _ h => by cases h; rfl), ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, rfl⟩ h <;> cases h
  | forallVar _ _ _ body ih =>
    simp only [allModVerts, List.nodup_append, List.mem_append, List.mem_map, List.mem_flatMap]
    refine ⟨⟨hf.map (fun _ _ h => by cases h; rfl),
             ih.map (fun _ _ h => by cases h; rfl), ?_⟩, ?_, ?_⟩
    · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => hp.map (fun _ _ h => by cases h; rfl),
              (List.nodup_finRange 4).pairwise_of_forall_ne ?_⟩
      intro i _ j _ hij x hx hy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h; exact hij rfl
    · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, _, _, rfl⟩ h <;> cases h

theorem mem_allModVerts {n : ℕ} (M : Prog n) (u : ModV M) : u ∈ allModVerts M := by
  have hs : ∀ t : SinkV, t ∈ allSinkV := fun t => by cases t <;> decide
  have hp : ∀ pv : PortV, pv ∈ allPortV := fun pv => by
    cases pv with
    | tin t => simp [allPortV, hs t]
    | tq t => simp [allPortV, hs t]
    | _ => decide
  have hf : ∀ f : ForallV, f ∈ allForallV := fun f => by
    cases f with
    | p j => simp [allForallV]
    | m j => simp [allForallV]
    | _ => decide
  induction M with
  | noop => cases u <;> simp [allModVerts]
  | fail => cases u with | sink t => simp [allModVerts]; exact ⟨t, hs t, rfl⟩ | _ => simp [allModVerts]
  | port _ _ _ => exact hp u
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; left; exact ⟨s, by cases s <;> decide, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; right; exact ⟨z, ih0 z, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_map]
      right; exact ⟨z, ih1 z, rfl⟩
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; left; exact ⟨c, by cases c <;> decide, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; right; exact ⟨z, ih0 z, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_map]
      right; exact ⟨z, ih1 z, rfl⟩
  | forallVar _ _ _ body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; left; exact ⟨f, hf f, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_map]
      left; right; exact ⟨z, ih z, rfl⟩
    · simp only [allModVerts, List.mem_append, List.mem_flatMap, List.mem_map]
      right; exact ⟨i, List.mem_finRange i, pv, hp pv, rfl⟩

theorem allCoreVerts_nodup (Φ : QBF) : (allCoreVerts Φ).Nodup := by
  have hroot : ([RootV.src, .mr, .rr, .fin, .fin0]).Nodup := by decide
  simp only [allCoreVerts, List.nodup_append, List.mem_append, List.mem_map, List.mem_flatMap]
  refine ⟨⟨hroot.map (fun _ _ h => by cases h; rfl),
           (allModVerts_nodup _).map (fun _ _ h => by cases h; rfl), ?_⟩, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ h; cases h
  · rw [List.nodup_flatMap]
    refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl),
            (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro v1 _ v2 _ hne x hx hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h; exact hne rfl
  · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) _ ⟨_, _, _, _, rfl⟩ h <;> cases h

theorem mem_allCoreVerts (Φ : QBF) (u : CoreV Φ) : u ∈ allCoreVerts Φ := by
  cases u with
  | root r =>
    simp only [allCoreVerts, List.mem_append, List.mem_map]
    left; left; exact ⟨r, by cases r <;> decide, rfl⟩
  | mod m =>
    simp only [allCoreVerts, List.mem_append, List.mem_map]
    left; right; exact ⟨m, mem_allModVerts _ m, rfl⟩
  | bit b =>
    simp only [allCoreVerts, List.mem_append, List.mem_flatMap, List.mem_map]
    right; exact ⟨b.1, List.mem_finRange _, b.2, List.mem_finRange _, rfl⟩

theorem bitReads_nodup (Φ : QBF) (v : Fin Φ.qprefix.length) : (bitReads Φ v).Nodup := by
  simp only [bitReads, List.nodup_append]
  refine ⟨by split_ifs <;> decide, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    · refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro j1 j2 x h1 h2
      split_ifs at h1 h2 <;> simp_all
      subst h1; injection h2 with _ hjj _; exact Fin.ext hjj.symm
    · intro c1 _ c2 _ hne x hx hy
      simp only [List.mem_filterMap] at hx hy
      obtain ⟨_, _, h1⟩ := hx; obtain ⟨_, _, h2⟩ := hy
      split_ifs at h1 h2; simp_all
      (subst h1; injection h2 with hcc _ _; exact hne (Fin.ext hcc.symm))
  · intro x hx y hy
    simp only [List.mem_flatMap, List.mem_filterMap] at hy
    obtain ⟨_, _, _, _, h2⟩ := hy
    split_ifs at hx h2 <;> simp_all
    rcases hx with rfl | rfl <;> (intro h; subst h; cases h2)

theorem mem_bitReads_clauseLit (Φ : QBF) (v : Fin Φ.qprefix.length)
    (c : Fin Φ.clauses.length) (j : Fin (Φ.clauses[c.val]).length)
    (hv : (Φ.clauses[c.val][j.val]).1 = v) :
    ReadLoc.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 ∈ bitReads Φ v := by
  simp only [bitReads, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  right
  exact ⟨c, List.mem_finRange c, j, List.mem_finRange j, by simp [hv]⟩

theorem bitReads_idxOf_inj {Φ : QBF} {v : Fin Φ.qprefix.length} {a b : ReadLoc}
    (ha : a ∈ bitReads Φ v) (hb : b ∈ bitReads Φ v)
    (heq : (bitReads Φ v).idxOf a = (bitReads Φ v).idxOf b) : a = b := by
  have hlt1 : (bitReads Φ v).idxOf a < (bitReads Φ v).length := List.idxOf_lt_length_iff.mpr ha
  have hlt2 : (bitReads Φ v).idxOf b < (bitReads Φ v).length := List.idxOf_lt_length_iff.mpr hb
  have h1 : (bitReads Φ v)[(bitReads Φ v).idxOf a]'hlt1 = a := List.getElem_idxOf hlt1
  have h2 : (bitReads Φ v)[(bitReads Φ v).idxOf b]'hlt2 = b := List.getElem_idxOf hlt2
  rw [← h1, ← h2]; simp [heq]

-- 3.2 Port lookup (`findPort`) and port-count uniqueness on `compileProg Φ`

theorem findPort_injective {n : ℕ} (M : Prog n) (v : Fin n) (kind : PortKind) (s : ℕ)
    {f : PortV → ModV M} (hf : findPort M v kind s = some f) : Function.Injective f := by
  induction M with
  | noop => simp [findPort] at hf
  | fail => simp [findPort] at hf
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf; cases hf; exact Function.injective_id
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind s with
    | some f0 =>
      rw [h0] at hf; cases hf
      intro a b h; exact ih0 h0 (Sum.inl.inj (Sum.inr.inj h))
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind s with
      | none => simp [h1] at hf
      | some f1 =>
        simp [h1] at hf; subst hf
        intro a b h; exact ih1 h1 (Sum.inr.inj (Sum.inr.inj h))
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind s with
    | some f0 =>
      rw [h0] at hf; cases hf
      intro a b h; exact ih0 h0 (Sum.inl.inj (Sum.inr.inj h))
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind s with
      | none => simp [h1] at hf
      | some f1 =>
        simp [h1] at hf; subst hf
        intro a b h; exact ih1 h1 (Sum.inr.inj (Sum.inr.inj h))
  | forallVar v' s0 s1 body ih =>
    simp only [findPort] at hf
    split_ifs at hf
    · cases hf; intro a b h; exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    · cases hf; intro a b h; exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    · cases hf; intro a b h; exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    · cases hf; intro a b h; exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    · cases hb : findPort body v kind s with
      | none => simp [hb] at hf
      | some fb =>
        simp [hb] at hf; subst hf
        intro a b h; exact ih hb (Sum.inl.inj (Sum.inr.inj h))

theorem findPort_eq_none_iff {n : ℕ} (M : Prog n) (v : Fin n) (kind : PortKind) (s : ℕ) :
    findPort M v kind s = none ↔ portCount M v kind s = 0 := by
  induction M with
  | noop => simp [findPort, portCount]
  | fail => simp [findPort, portCount]
  | port v' k' s' => simp only [findPort, portCount]; split_ifs <;> simp
  | seq2 m0 m1 ih0 ih1 =>
    simp only [findPort, portCount, Nat.add_eq_zero_iff, ← ih0, ← ih1]
    cases findPort m0 v kind s <;> cases findPort m1 v kind s <;> simp
  | choice m0 m1 ih0 ih1 =>
    simp only [findPort, portCount, Nat.add_eq_zero_iff, ← ih0, ← ih1]
    cases findPort m0 v kind s <;> cases findPort m1 v kind s <;> simp
  | forallVar v' s0 s1 body ih =>
    simp only [findPort, portCount]
    split_ifs <;> simp_all

theorem portCount_compileClause_flip (Φ : QBF) (c j : ℕ)
    (lits : List (Fin Φ.qprefix.length × Bool)) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) (s : ℕ) :
    portCount (compileClause Φ c j lits) v kind s = 0 := by
  induction lits generalizing j with
  | nil => rfl
  | cons lit rest ih =>
    cases rest with
    | nil =>
      rcases lit with ⟨v', pol⟩
      simp only [compileClause, portCount]
      rcases hk with rfl | rfl <;> cases pol <;> simp
    | cons lit2 rest2 =>
      rcases lit with ⟨v', pol⟩
      simp only [compileClause, portCount, ih (j + 1), add_zero]
      rcases hk with rfl | rfl <;> cases pol <;> simp

theorem portCount_compileClauses_flip (Φ : QBF) (c : ℕ)
    (cls : List (List (Fin Φ.qprefix.length × Bool))) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) (s : ℕ) :
    portCount (compileClauses Φ c cls) v kind s = 0 := by
  induction cls generalizing c with
  | nil => rfl
  | cons cl rest ih =>
    cases rest with
    | nil => exact portCount_compileClause_flip Φ c 0 cl v kind hk s
    | cons cl2 rest2 =>
      simp [compileClauses, portCount, portCount_compileClause_flip Φ c 0 cl v kind hk s, ih (c + 1)]

theorem portCount_compileSuffix_flip (Φ : QBF) (rem : ℕ) (hr : rem ≤ Φ.qprefix.length)
    (v : Fin Φ.qprefix.length) (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) (s : ℕ) :
    portCount (compileSuffix Φ rem hr) v kind s =
      if Φ.qprefix.length - rem ≤ v.val ∧ s = 0 then 1 else 0 := by
  induction rem with
  | zero =>
    have := v.isLt
    have h0 : ¬ (Φ.qprefix.length - 0 ≤ v.val ∧ s = 0) := by omega
    rw [compileSuffix, portCount_compileClauses_flip Φ 0 Φ.clauses v kind hk s, if_neg h0]
  | succ r ih =>
    simp only [compileSuffix]
    have ihr := ih (by omega)
    cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
    | all =>
      simp only [portCount, ihr, Fin.ext_iff]
      rcases hk with rfl | rfl <;> (simp only [reduceCtorEq, false_and, and_false, ite_false,
        zero_add, add_zero, true_and]; split_ifs <;> omega)
    | ex =>
      simp only [portCount, ihr, Fin.ext_iff]
      rcases hk with rfl | rfl <;> (simp only [reduceCtorEq, false_and, and_false, ite_false,
        zero_add, add_zero, true_and]; split_ifs <;> omega)

theorem portCount_compileProg_flip (Φ : QBF) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) (s : ℕ) :
    portCount (compileProg Φ) v kind s = if s = 0 then 1 else 0 := by
  simpa [compileProg] using portCount_compileSuffix_flip Φ Φ.qprefix.length le_rfl v kind hk s

theorem portCount_compileClause_read (Φ : QBF) (c : Fin Φ.clauses.length)
    (j : ℕ) (hj : j ≤ (Φ.clauses[c.val]).length)
    (v : Fin Φ.qprefix.length) (pol : Bool) (s : ℕ) :
    portCount (compileClause Φ c.val j ((Φ.clauses[c.val]).drop j)) v (if pol then .r1 else .r0) s =
      if ∃ t : Fin (Φ.clauses[c.val]).length,
        j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s
      then 1 else 0 := by
  have hk : ∀ b : Bool, ((if b then PortKind.r1 else .r0) = (if pol then .r1 else .r0)) ↔ b = pol := by
    intro b; cases b <;> cases pol <;> simp
  suffices h : ∀ (rem : ℕ) (j : ℕ) (hrem : (Φ.clauses[c.val]).length - j = rem),
      j ≤ (Φ.clauses[c.val]).length →
      portCount (compileClause Φ c.val j ((Φ.clauses[c.val]).drop j)) v (if pol then .r1 else .r0) s =
        if ∃ t : Fin (Φ.clauses[c.val]).length,
          j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
          (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s
        then 1 else 0 from h _ j rfl hj
  intro rem
  induction rem with
  | zero =>
    intro j hrem hj
    have hdrop : (Φ.clauses[c.val]).drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]; simp only [compileClause, portCount]
    have hno : ¬ ∃ t : Fin (Φ.clauses[c.val]).length,
        j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s := by
      rintro ⟨t, ht, _⟩; have := t.isLt; omega
    simp [hno]
  | succ rem ih =>
    intro j hrem hj
    have hjlt : j < (Φ.clauses[c.val]).length := by omega
    have hcons : (Φ.clauses[c.val]).drop j =
        Φ.clauses[c.val][j] :: (Φ.clauses[c.val]).drop (j + 1) := List.drop_eq_getElem_cons hjlt
    rw [hcons]
    rcases hhead : Φ.clauses[c.val][j] with ⟨v', pol'⟩
    cases hrem2 : (Φ.clauses[c.val]).drop (j + 1) with
    | nil =>
      have hjend : j + 1 = (Φ.clauses[c.val]).length := by
        have := congrArg List.length hrem2; simp at this; omega
      simp only [compileClause, portCount, hk]
      by_cases heq : v' = v ∧ pol' = pol ∧ (bitReads Φ v').idxOf (.clauseLit c.val j pol') = s
      · rcases heq with ⟨rfl, rfl, hs⟩
        have hex : ∃ t : Fin (Φ.clauses[c.val]).length,
            j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v', pol') ∧
            (bitReads Φ v').idxOf (.clauseLit c.val t.val pol') = s :=
          ⟨⟨j, hjlt⟩, le_rfl, hhead, hs⟩
        simp [hs, hex]
      · have hno : ¬ ∃ t : Fin (Φ.clauses[c.val]).length,
            j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s := by
          rintro ⟨t, hjt, htv, hts⟩
          have ht : t.val = j := by have := t.isLt; omega
          subst ht; rw [hhead] at htv; cases htv; exact heq ⟨rfl, rfl, hts⟩
        simp [heq, hno]
    | cons lit2 rest2 =>
      simp only [compileClause, portCount, hk]
      rw [← hrem2, ih (j + 1) (by omega) (by omega)]
      by_cases heq : v' = v ∧ pol' = pol ∧ (bitReads Φ v').idxOf (.clauseLit c.val j pol') = s
      · rcases heq with ⟨rfl, rfl, hs⟩
        have hno2 : ¬ ∃ t : Fin (Φ.clauses[c.val]).length,
            j + 1 ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v', pol') ∧
            (bitReads Φ v').idxOf (.clauseLit c.val t.val pol') = s := by
          rintro ⟨t, hjt, htv, hts⟩
          have hm1 : ReadLoc.clauseLit c.val j pol' ∈ bitReads Φ v' := by
            have := mem_bitReads_clauseLit Φ v' c ⟨j, hjlt⟩ (by simp [hhead])
            simpa [hhead] using this
          have hm2 : ReadLoc.clauseLit c.val t.val pol' ∈ bitReads Φ v' := by
            have := mem_bitReads_clauseLit Φ v' c t (by simp [htv])
            simpa [htv] using this
          have hinj := bitReads_idxOf_inj hm1 hm2 (hs.trans hts.symm)
          injection hinj with _ hjeq _; omega
        have hex : ∃ t : Fin (Φ.clauses[c.val]).length,
            j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v', pol') ∧
            (bitReads Φ v').idxOf (.clauseLit c.val t.val pol') = s :=
          ⟨⟨j, hjlt⟩, le_rfl, hhead, hs⟩
        simp [hs, hno2, hex]
      · have hiff : (∃ t : Fin (Φ.clauses[c.val]).length,
            j + 1 ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s) ↔
          (∃ t : Fin (Φ.clauses[c.val]).length,
            j ≤ t.val ∧ Φ.clauses[c.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c.val t.val pol) = s) := by
          constructor
          · rintro ⟨t, hjt, htv, hts⟩; exact ⟨t, by omega, htv, hts⟩
          · rintro ⟨t, hjt, htv, hts⟩
            by_cases ht : t.val = j
            · subst ht; rw [hhead] at htv; cases htv; exact (heq ⟨rfl, rfl, hts⟩).elim
            · exact ⟨t, by omega, htv, hts⟩
        simp [heq, hiff]

theorem portCount_compileClauses_read (Φ : QBF)
    (c : ℕ) (hc : c ≤ Φ.clauses.length)
    (v : Fin Φ.qprefix.length) (pol : Bool) (s : ℕ) :
    portCount (compileClauses Φ c (Φ.clauses.drop c)) v (if pol then .r1 else .r0) s =
      if ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
        c ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s
      then 1 else 0 := by
  suffices h : ∀ (rem : ℕ) (c : ℕ) (hrem : Φ.clauses.length - c = rem), c ≤ Φ.clauses.length →
      portCount (compileClauses Φ c (Φ.clauses.drop c)) v (if pol then .r1 else .r0) s =
        if ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
          c ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
          (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s
        then 1 else 0 from h _ c rfl hc
  intro rem
  induction rem with
  | zero =>
    intro c hrem hc
    have hdrop : Φ.clauses.drop c = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]; simp only [compileClauses, portCount]
    have hno : ¬ ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
        c ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s := by
      rintro ⟨c', _, hc', _⟩; have := c'.isLt; omega
    rw [if_neg hno]
  | succ rem ih =>
    intro c hrem hc
    have hclt : c < Φ.clauses.length := by omega
    have hcons : Φ.clauses.drop c = Φ.clauses[c] :: Φ.clauses.drop (c + 1) :=
      List.drop_eq_getElem_cons hclt
    rw [hcons]
    have hcur := portCount_compileClause_read Φ ⟨c, hclt⟩ 0 (Nat.zero_le _) v pol s
    simp only [List.drop_zero, Nat.zero_le, true_and] at hcur
    cases hrem2 : Φ.clauses.drop (c + 1) with
    | nil =>
      have hcend : c + 1 = Φ.clauses.length := by
        have := congrArg List.length hrem2; simp at this; omega
      simp only [compileClauses, hcur]
      congr 1; refine propext ⟨?_, ?_⟩
      · rintro ⟨t, htv, hts⟩; exact ⟨⟨c, hclt⟩, t, le_rfl, htv, hts⟩
      · rintro ⟨c', t, hc', htv, hts⟩
        have hceq : c' = ⟨c, hclt⟩ := Fin.ext (by have := c'.isLt; dsimp; omega)
        subst hceq; exact ⟨t, htv, hts⟩
    | cons cl2 rest2 =>
      simp only [compileClauses, portCount, hcur]
      rw [← hrem2, ih (c + 1) (by omega) (by omega)]
      by_cases h1 : ∃ t : Fin (Φ.clauses[c]).length,
          Φ.clauses[c][t.val] = (v, pol) ∧ (bitReads Φ v).idxOf (.clauseLit c t.val pol) = s
      · rcases h1 with ⟨t, htv, hts⟩
        have hno2 : ¬ ∃ (c' : Fin Φ.clauses.length) (t' : Fin (Φ.clauses[c'.val]).length),
            c + 1 ≤ c'.val ∧ Φ.clauses[c'.val][t'.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c'.val t'.val pol) = s := by
          rintro ⟨c', t', hc', htv', hts'⟩
          have hm1 : ReadLoc.clauseLit c t.val pol ∈ bitReads Φ v := by
            have := mem_bitReads_clauseLit Φ v ⟨c, hclt⟩ t (by simp [htv])
            simpa [htv] using this
          have hm2 : ReadLoc.clauseLit c'.val t'.val pol ∈ bitReads Φ v := by
            have := mem_bitReads_clauseLit Φ v c' t' (by simp [htv'])
            simpa [htv'] using this
          have hinj := bitReads_idxOf_inj hm1 hm2 (hts.trans hts'.symm)
          injection hinj with hceq _ _; omega
        have hex : ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
            c ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s :=
          ⟨⟨c, hclt⟩, t, le_rfl, htv, hts⟩
        rw [if_pos ⟨t, htv, hts⟩, if_neg hno2, if_pos hex]
      · have hiff : (∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
            c + 1 ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s) ↔
          (∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
            c ≤ c'.val ∧ Φ.clauses[c'.val][t.val] = (v, pol) ∧
            (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s) := by
          constructor
          · rintro ⟨c', t, hc', htv, hts⟩; exact ⟨c', t, by omega, htv, hts⟩
          · rintro ⟨c', t, hc', htv, hts⟩
            by_cases hceq : c'.val = c
            · have : c' = ⟨c, hclt⟩ := Fin.ext hceq
              subst this; exact (h1 ⟨t, htv, hts⟩).elim
            · exact ⟨c', t, by omega, htv, hts⟩
        rw [if_neg h1, zero_add]; congr 1; exact propext hiff

theorem portCount_compileProg_read (Φ : QBF) (v : Fin Φ.qprefix.length) (pol : Bool) (s : ℕ) :
    portCount (compileProg Φ) v (if pol then .r1 else .r0) s =
      if hs : s < numReads Φ v then
        if ((bitReads Φ v)[s]'hs).pol = pol then 1 else 0
      else 0 := by
  have hcl := portCount_compileClauses_read Φ 0 (Nat.zero_le _) v pol s
  simp only [List.drop_zero, Nat.zero_le, true_and] at hcl
  have hsuf : ∀ (rem : ℕ) (hr : rem ≤ Φ.qprefix.length),
      portCount (compileSuffix Φ rem hr) v (if pol then .r1 else .r0) s =
        (if Φ.qprefix.length - rem ≤ v.val ∧ Φ.qprefix[v.val] = .all ∧
            s = (if pol then 1 else 0) then 1 else 0) +
        portCount (compileClauses Φ 0 Φ.clauses) v (if pol then .r1 else .r0) s := by
    intro rem
    induction rem with
    | zero =>
      intro hr; have := v.isLt
      have h0 : ¬ (Φ.qprefix.length - 0 ≤ v.val ∧ Φ.qprefix[v.val] = .all ∧
          s = (if pol then 1 else 0)) := by omega
      rw [compileSuffix, if_neg h0, zero_add]
    | succ r ih =>
      intro hr
      simp only [compileSuffix]
      have ihr := ih (by omega)
      by_cases hv : Φ.qprefix.length - (r + 1) = v.val
      · have hne1 : ¬ (Φ.qprefix.length - r ≤ v.val) := by omega
        have hle2 : Φ.qprefix.length - (r + 1) ≤ v.val := by omega
        cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
        | all =>
          have hqv : Φ.qprefix[v.val] = .all := by simpa [hv] using hq
          simp only [portCount, ihr, hv, hne1, hqv, true_and, false_and, ite_false, zero_add]
          cases pol <;> simp
        | ex =>
          have hqv : Φ.qprefix[v.val] = .ex := by simpa [hv] using hq
          simp only [portCount, ihr, hne1, hle2, hqv, reduceCtorEq, false_and, true_and,
            ite_false, zero_add]
          cases pol <;> simp
      · have hiff : (Φ.qprefix.length - r ≤ v.val) ↔ (Φ.qprefix.length - (r + 1) ≤ v.val) := by omega
        cases hq : Φ.qprefix[Φ.qprefix.length - (r + 1)] with
        | all =>
          simp only [portCount, ihr, Fin.ext_iff, hv, false_and, ite_false, zero_add, hiff]
        | ex =>
          simp only [portCount, ihr, Fin.ext_iff, hv, false_and, ite_false, zero_add, add_zero, hiff]
  have htop := hsuf Φ.qprefix.length le_rfl
  simp only [Nat.sub_self, Nat.zero_le, true_and, hcl] at htop
  rw [compileProg, htop]
  have hbr_get : ∀ (hs : s < numReads Φ v),
      (Φ.qprefix[v.val] = .all ∧ s = (if pol then 1 else 0)) ∨
      (∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
        Φ.clauses[c'.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s) ↔
      ((bitReads Φ v)[s]'hs).pol = pol := by
    intro hs
    have hmem : (bitReads Φ v)[s]'hs ∈ bitReads Φ v := List.getElem_mem hs
    have hidx : (bitReads Φ v).idxOf ((bitReads Φ v)[s]'hs) = s :=
      List.idxOf_getElem (bitReads_nodup Φ v) s hs
    constructor
    · rintro (⟨hall, rfl⟩ | ⟨c', t, htv, hts⟩)
      · cases pol <;> simp [bitReads, hall, ReadLoc.pol]
      · have hm : ReadLoc.clauseLit c'.val t.val pol ∈ bitReads Φ v := by
          have := mem_bitReads_clauseLit Φ v c' t (by simp [htv])
          simpa [htv] using this
        have heq := bitReads_idxOf_inj hm hmem (hts.trans hidx.symm)
        rw [← heq]; rfl
    · intro hpol
      generalize hx : (bitReads Φ v)[s]'hs = x at hmem hidx hpol
      simp only [bitReads, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hmem
      rcases hmem with hhead | ⟨c', _, t, _, ht⟩
      · split_ifs at hhead with hall
        · have hall' : Φ.qprefix[v.val] = .all := by simpa using hall
          left; refine ⟨hall', ?_⟩
          have h0 : (bitReads Φ v)[0]'(by simp [bitReads, hall']) = .forallR false := by
            simp [bitReads, hall']
          have h1 : (bitReads Φ v)[1]'(by simp [bitReads, hall']) = .forallR true := by
            simp [bitReads, hall']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl
          · have hs0 : s = 0 := by
              rw [← hidx, ← h0]; exact List.idxOf_getElem (bitReads_nodup Φ v) 0 _
            simp [ReadLoc.pol] at hpol; simp [hs0, ← hpol]
          · have hs1 : s = 1 := by
              rw [← hidx, ← h1]; exact List.idxOf_getElem (bitReads_nodup Φ v) 1 _
            simp [ReadLoc.pol] at hpol; simp [hs1, ← hpol]
        · simp at hhead
      · right
        split_ifs at ht with hvar
        · have hv' : (Φ.clauses[c'.val][t.val]).1 = v := by simpa using hvar
          have hget : x = .clauseLit c'.val t.val (Φ.clauses[c'.val][t.val]).2 :=
            (Option.some.inj ht).symm
          have hp' : (Φ.clauses[c'.val][t.val]).2 = pol := by rw [hget] at hpol; exact hpol
          refine ⟨c', t, Prod.ext hv' hp', ?_⟩
          rw [← hp', ← hget, hidx]
  by_cases hs : s < numReads Φ v
  · have hdisj : ¬ ((Φ.qprefix[v.val] = .all ∧ s = (if pol then 1 else 0)) ∧
        ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
          Φ.clauses[c'.val][t.val] = (v, pol) ∧
          (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s) := by
      rintro ⟨⟨hall, rfl⟩, c', t, htv, hts⟩
      have hm : ReadLoc.clauseLit c'.val t.val pol ∈ bitReads Φ v := by
        have := mem_bitReads_clauseLit Φ v c' t (by simp [htv])
        simpa [htv] using this
      have hm0 : ReadLoc.forallR pol ∈ bitReads Φ v := by
        cases pol <;> simp [bitReads, hall]
      have hidx0 : (bitReads Φ v).idxOf (.forallR pol) = (if pol then 1 else 0) := by
        have hlt0 : (if pol then 1 else 0) < (bitReads Φ v).length := by
          cases pol <;> simp [bitReads, hall]
        have hget0 : (bitReads Φ v)[if pol then 1 else 0]'hlt0 = .forallR pol := by
          cases pol <;> simp [bitReads, hall]
        rw [← hget0]; exact List.idxOf_getElem (bitReads_nodup Φ v) _ hlt0
      have heq := bitReads_idxOf_inj hm hm0 (hts.trans hidx0.symm)
      cases heq
    have hiff := hbr_get hs
    rw [dif_pos hs]
    by_cases hA : Φ.qprefix[v.val] = .all ∧ s = (if pol then 1 else 0)
    · have hB : ¬ ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
          Φ.clauses[c'.val][t.val] = (v, pol) ∧
          (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s := fun hb => hdisj ⟨hA, hb⟩
      rw [if_pos hA, if_neg hB, if_pos (hiff.mp (Or.inl hA))]
    · by_cases hB : ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
          Φ.clauses[c'.val][t.val] = (v, pol) ∧
          (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s
      · rw [if_neg hA, if_pos hB, if_pos (hiff.mp (Or.inr hB))]
      · have hnp : ¬ ((bitReads Φ v)[s]'hs).pol = pol := fun hp => by
          rcases hiff.mpr hp with ha | hb; exact hA ha; exact hB hb
        rw [if_neg hA, if_neg hB, if_neg hnp]
  · have hno1 : ¬ (Φ.qprefix[v.val] = .all ∧ s = (if pol then 1 else 0)) := by
      rintro ⟨hall, rfl⟩; apply hs
      cases pol <;> simp [numReads, bitReads, hall]
    have hno2 : ¬ ∃ (c' : Fin Φ.clauses.length) (t : Fin (Φ.clauses[c'.val]).length),
        Φ.clauses[c'.val][t.val] = (v, pol) ∧
        (bitReads Φ v).idxOf (.clauseLit c'.val t.val pol) = s := by
      rintro ⟨c', t, htv, rfl⟩; apply hs
      have hm : ReadLoc.clauseLit c'.val t.val pol ∈ bitReads Φ v := by
        have := mem_bitReads_clauseLit Φ v c' t (by simp [htv])
        simpa [htv] using this
      exact List.idxOf_lt_length_iff.mpr hm
    simp [hs, hno1, hno2]

theorem portCount_compileProg_le_one (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (s : ℕ) :
    portCount (compileProg Φ) v kind s ≤ 1 := by
  cases kind with
  | r0 =>
    have h := portCount_compileProg_read Φ v false s
    simp only [Bool.false_eq_true, ite_false] at h
    rw [h]; split_ifs <;> omega
  | r1 =>
    have h := portCount_compileProg_read Φ v true s
    simp only [ite_true] at h
    rw [h]; split_ifs <;> omega
  | f01 => rw [portCount_compileProg_flip Φ v .f01 (Or.inl rfl) s]; split_ifs <;> omega
  | f10 => rw [portCount_compileProg_flip Φ v .f10 (Or.inr rfl) s]; split_ifs <;> omega

theorem findPort_compileProg_flip_isSome (Φ : QBF) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) :
    ∃ f, findPort (compileProg Φ) v kind 0 = some f := by
  cases hf : findPort (compileProg Φ) v kind 0 with
  | some f => exact ⟨f, rfl⟩
  | none =>
    have h0 := (findPort_eq_none_iff (compileProg Φ) v kind 0).mp hf
    rw [portCount_compileProg_flip Φ v kind hk 0] at h0; simp at h0

theorem findPort_compileProg_read_isSome (Φ : QBF) (v : Fin Φ.qprefix.length)
    (s : ℕ) (hs : s < numReads Φ v) :
    ∃ f, findPort (compileProg Φ) v (if ((bitReads Φ v)[s]'hs).pol then .r1 else .r0) s = some f := by
  cases hf : findPort (compileProg Φ) v (if ((bitReads Φ v)[s]'hs).pol then .r1 else .r0) s with
  | some f => exact ⟨f, rfl⟩
  | none =>
    have h0 := (findPort_eq_none_iff (compileProg Φ) v _ s).mp hf
    rw [portCount_compileProg_read Φ v ((bitReads Φ v)[s]'hs).pol s] at h0
    simp [hs] at h0

theorem findPort_compileProg_read_spec (Φ : QBF) (v : Fin Φ.qprefix.length)
    (pol : Bool) (s : ℕ) {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v (if pol then .r1 else .r0) s = some f) :
    ∃ hs : s < numReads Φ v, ((bitReads Φ v)[s]'hs).pol = pol := by
  have hne : portCount (compileProg Φ) v (if pol then .r1 else .r0) s ≠ 0 := by
    intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
  rw [portCount_compileProg_read Φ v pol s] at hne
  split_ifs at hne with hs hp
  · exact ⟨hs, hp⟩
  · exact (hne rfl).elim
  · exact (hne rfl).elim

theorem findPort_compileProg_flip_slot (Φ : QBF) (v : Fin Φ.qprefix.length)
    (kind : PortKind) (hk : kind = .f01 ∨ kind = .f10) (s : ℕ) {f : PortV → ModV (compileProg Φ)}
    (hf : findPort (compileProg Φ) v kind s = some f) : s = 0 := by
  have hne : portCount (compileProg Φ) v kind s ≠ 0 := by
    intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hf; cases hf
  rw [portCount_compileProg_flip Φ v kind hk s] at hne
  split_ifs at hne with hs
  · exact hs
  · exact (hne rfl).elim

-- 3.3 `qbfPref_nodup` and `qbfPref_irrefl`

theorem nodup_core_join {Φ : QBF} {k : ℕ}
    {a b : List (QBFV Φ k)} (ha : a.Nodup) (hb : b.Nodup)
    (hd : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha, hb, hd⟩

theorem nodup_pad_split {Φ : QBF} {k : ℕ}
    {c0 c1 c2 c3 : List (QBFV Φ k)}
    (hc : (c0 ++ c1 ++ c2 ++ c3).Nodup)
    (hinl : ∀ x ∈ c0 ++ c1 ++ c2 ++ c3, ∃ u, x = .inl u)
    (p0 p1 p2 p3 : List (QBFV Φ k))
    (hp0 : p0.Nodup) (hp1 : p1.Nodup) (hp2 : p2.Nodup) (hp3 : p3.Nodup)
    (hb0 : ∀ x ∈ p0, ∃ j, x = .inr (⟨0, by decide⟩, j))
    (hb1 : ∀ x ∈ p1, ∃ j, x = .inr (⟨1, by decide⟩, j))
    (hb2 : ∀ x ∈ p2, ∃ j, x = .inr (⟨2, by decide⟩, j))
    (hb3 : ∀ x ∈ p3, ∃ j, x = .inr (⟨3, by decide⟩, j)) :
    (c0 ++ p0 ++ c1 ++ p1 ++ c2 ++ p2 ++ c3 ++ p3).Nodup := by
  have hperm : (c0 ++ p0 ++ c1 ++ p1 ++ c2 ++ p2 ++ c3 ++ p3).Perm
      ((c0 ++ c1 ++ c2 ++ c3) ++ (p0 ++ p1 ++ p2 ++ p3)) := by
    have s1 : (c0 ++ p0 ++ c1).Perm (c0 ++ c1 ++ p0) := by
      simpa [List.append_assoc] using List.Perm.append_left c0 (List.perm_append_comm (l₁ := p0) (l₂ := c1))
    have s2 : (c0 ++ c1 ++ p0 ++ p1 ++ c2).Perm (c0 ++ c1 ++ c2 ++ p0 ++ p1) := by
      have := List.perm_append_comm (l₁ := p0 ++ p1) (l₂ := c2)
      simpa [List.append_assoc] using List.Perm.append_left (c0 ++ c1) this
    have s3 : (c0 ++ c1 ++ c2 ++ p0 ++ p1 ++ p2 ++ c3).Perm (c0 ++ c1 ++ c2 ++ c3 ++ p0 ++ p1 ++ p2) := by
      have := List.perm_append_comm (l₁ := p0 ++ p1 ++ p2) (l₂ := c3)
      simpa [List.append_assoc] using List.Perm.append_left (c0 ++ c1 ++ c2) this
    have t1 := (List.Perm.append_right (p1 ++ c2 ++ p2 ++ c3 ++ p3) s1)
    have t2 := (List.Perm.append_right (p2 ++ c3 ++ p3) s2)
    have t3 := (List.Perm.append_right p3 s3)
    simp only [List.append_assoc] at t1 t2 t3 ⊢
    exact t1.trans (t2.trans t3)
  rw [hperm.nodup_iff]
  have hp : (p0 ++ p1 ++ p2 ++ p3).Nodup := by
    refine nodup_core_join (nodup_core_join (nodup_core_join hp0 hp1 ?_) hp2 ?_) hp3 ?_
    · intro x hx y hy h; subst h; obtain ⟨_, h1⟩ := hb0 _ hx; obtain ⟨_, h2⟩ := hb1 _ hy
      rw [h1] at h2; cases h2
    · intro x hx y hy h; subst h; simp only [List.mem_append] at hx
      obtain ⟨_, h2⟩ := hb2 _ hy
      rcases hx with hx | hx
      · obtain ⟨_, h1⟩ := hb0 _ hx; rw [h1] at h2; cases h2
      · obtain ⟨_, h1⟩ := hb1 _ hx; rw [h1] at h2; cases h2
    · intro x hx y hy h; subst h; simp only [List.mem_append] at hx
      obtain ⟨_, h2⟩ := hb3 _ hy
      rcases hx with (hx | hx) | hx
      · obtain ⟨_, h1⟩ := hb0 _ hx; rw [h1] at h2; cases h2
      · obtain ⟨_, h1⟩ := hb1 _ hx; rw [h1] at h2; cases h2
      · obtain ⟨_, h1⟩ := hb2 _ hx; rw [h1] at h2; cases h2
  refine nodup_core_join hc hp ?_
  intro x hx y hy h; subst h
  obtain ⟨u, hu⟩ := hinl _ hx
  simp only [List.mem_append] at hy
  rcases hy with ((hy | hy) | hy) | hy
  · obtain ⟨_, h1⟩ := hb0 _ hy; rw [hu] at h1; cases h1
  · obtain ⟨_, h1⟩ := hb1 _ hy; rw [hu] at h1; cases h1
  · obtain ⟨_, h1⟩ := hb2 _ hy; rw [hu] at h1; cases h1
  · obtain ⟨_, h1⟩ := hb3 _ hy; rw [hu] at h1; cases h1

theorem nodup_p4 {Φ : QBF} {k : ℕ} {c0 c1 c2 c3 : List (QBFV Φ k)}
    (hc : (c0 ++ c1 ++ c2 ++ c3).Nodup)
    (hinl : ∀ x ∈ c0 ++ c1 ++ c2 ++ c3, ∃ u, x = .inl u) :
    (c0 ++ padBlock Φ k 0 ++ c1 ++ padBlock Φ k 1 ++
     c2 ++ padBlock Φ k 2 ++ c3 ++ padBlock Φ k 3).Nodup :=
  nodup_pad_split hc hinl _ _ _ _
    (padBlock_nodup Φ k 0) (padBlock_nodup Φ k 1) (padBlock_nodup Φ k 2) (padBlock_nodup Φ k 3)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)

theorem nodup_p3 {Φ : QBF} {k : ℕ} {c0 c1 c2 : List (QBFV Φ k)}
    (hc : (c0 ++ c1 ++ c2).Nodup)
    (hinl : ∀ x ∈ c0 ++ c1 ++ c2, ∃ u, x = .inl u) :
    (c0 ++ padBlock Φ k 0 ++ c1 ++ padBlock Φ k 1 ++ c2 ++ padBlock Φ k 2).Nodup := by
  have h := nodup_pad_split (Φ := Φ) (k := k) (c0 := c0) (c1 := c1) (c2 := c2) (c3 := [])
    (by simpa using hc) (by simpa using hinl)
    (padBlock Φ k 0) (padBlock Φ k 1) (padBlock Φ k 2) []
    (padBlock_nodup Φ k 0) (padBlock_nodup Φ k 1) (padBlock_nodup Φ k 2) List.nodup_nil
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (by simp)
  simpa [List.append_assoc] using h

theorem nodup_p2 {Φ : QBF} {k : ℕ} {c0 c1 : List (QBFV Φ k)}
    (hc : (c0 ++ c1).Nodup) (hinl : ∀ x ∈ c0 ++ c1, ∃ u, x = .inl u) :
    (c0 ++ padBlock Φ k 0 ++ c1 ++ padBlock Φ k 1).Nodup := by
  have h := nodup_pad_split (Φ := Φ) (k := k) (c0 := c0) (c1 := c1) (c2 := []) (c3 := [])
    (by simpa using hc) (by simpa using hinl)
    (padBlock Φ k 0) (padBlock Φ k 1) [] []
    (padBlock_nodup Φ k 0) (padBlock_nodup Φ k 1) List.nodup_nil List.nodup_nil
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (by simp) (by simp)
  simpa [List.append_assoc] using h

theorem nodup_p2_0m1 {Φ : QBF} {k : ℕ} {c0 c1 : List (QBFV Φ k)}
    (hc : (c0 ++ c1).Nodup) (hinl : ∀ x ∈ c0 ++ c1, ∃ u, x = .inl u) :
    (c0 ++ padBlock0m1 Φ k ++ c1 ++ padBlock Φ k 1).Nodup := by
  have h := nodup_pad_split (Φ := Φ) (k := k) (c0 := c0) (c1 := c1) (c2 := []) (c3 := [])
    (by simpa using hc) (by simpa using hinl)
    (padBlock0m1 Φ k) (padBlock Φ k 1) [] []
    (padBlock0m1_nodup Φ k) (padBlock_nodup Φ k 1) List.nodup_nil List.nodup_nil
    (fun _ h => by obtain ⟨j, _, rfl⟩ := mem_padBlock0m1.mp h; exact ⟨j, rfl⟩)
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (by simp) (by simp)
  simpa [List.append_assoc] using h

theorem nodup_p1 {Φ : QBF} {k : ℕ} {c0 : List (QBFV Φ k)}
    (hc : c0.Nodup) (hinl : ∀ x ∈ c0, ∃ u, x = .inl u) :
    (c0 ++ padBlock Φ k 0).Nodup := by
  have h := nodup_pad_split (Φ := Φ) (k := k) (c0 := c0) (c1 := []) (c2 := []) (c3 := [])
    (by simpa using hc) (by simpa using hinl)
    (padBlock Φ k 0) [] [] []
    (padBlock_nodup Φ k 0) List.nodup_nil List.nodup_nil List.nodup_nil
    (fun _ h => by obtain ⟨j, rfl⟩ := mem_padBlock.mp h; exact ⟨j, rfl⟩)
    (by simp) (by simp) (by simp)
  simpa [List.append_assoc] using h

theorem not_mem_padBlock_of_inl {Φ : QBF} {k : ℕ} {x : QBFV Φ k}
    (hx : ∃ c, x = .inl c) (b : Fin 4) : x ∉ padBlock Φ k b := by
  obtain ⟨c, rfl⟩ := hx; exact inl_not_mem_padBlock c

theorem not_mem_padBlock0m1_of_inl {Φ : QBF} {k : ℕ} {x : QBFV Φ k}
    (hx : ∃ c, x = .inl c) : x ∉ padBlock0m1 Φ k := by
  obtain ⟨c, rfl⟩ := hx; exact inl_not_mem_padBlock0m1 c

theorem sinkPref_nodup_irrefl {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    (hinj : Function.Injective lift) (hne : ∀ s, entry ≠ lift s)
    (he : ∃ u, entry = .inl u) (hl : ∀ s, ∃ u, lift s = .inl u) (s : SinkV) :
    (sinkPref Φ k entry lift s).Nodup ∧ lift s ∉ sinkPref Φ k entry lift s := by
  cases s <;>
    exact ⟨nodup_p2 (by simp [hinj.eq_iff, hne]) (by simp [he, hl]),
           by simp [sinkPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hne _).symm]⟩

theorem portPref_nodup_irrefl {Φ : QBF} {k : ℕ} {caller ret tv tu : QBFV Φ k}
    {lift : PortV → QBFV Φ k}
    (hinj : Function.Injective lift)
    (hcal : ∀ p, caller ≠ lift p) (hret : ∀ p, ret ≠ lift p)
    (htv : ∀ p, tv ≠ lift p) (htu : ∀ p, tu ≠ lift p)
    (hc : ∃ u, caller = .inl u) (hr : ∃ u, ret = .inl u)
    (htv_i : ∃ u, tv = .inl u) (htu_i : ∃ u, tu = .inl u)
    (hl : ∀ p, ∃ u, lift p = .inl u) (pv : PortV) :
    (portPref Φ k caller ret tv tu lift pv).Nodup ∧
      lift pv ∉ portPref Φ k caller ret tv tu lift pv := by
  cases pv with
  | tin t =>
    exact sinkPref_nodup_irrefl (fun _ _ h => by cases hinj h; rfl)
      (fun _ => hinj.ne (by simp)) (hl _) (fun _ => hl _) t
  | tq t =>
    exact sinkPref_nodup_irrefl (fun _ _ h => by cases hinj h; rfl)
      (fun _ => hinj.ne (by simp)) (hl _) (fun _ => hl _) t
  | ent =>
    exact ⟨nodup_p3 (by simp [hinj.eq_iff, hcal]) (by simp [hc, hl]),
           by simp [portPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hcal _).symm]⟩
  | s =>
    exact ⟨nodup_p2_0m1 (by simp [hinj.eq_iff]) (by simp [hl]),
           by simp [portPref, not_mem_padBlock_of_inl (hl _), not_mem_padBlock0m1_of_inl (hl _), hinj.eq_iff]⟩
  | d =>
    exact ⟨nodup_p3 (by simp [hinj.eq_iff]) (by simp [hl]),
           by simp [portPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff]⟩
  | _ =>
    exact ⟨nodup_p2 (by simp [hinj.eq_iff, htv, (htv _).symm, htu, (hret _).symm])
             (by simp [hr, htv_i, htu_i, hl]),
           by simp [portPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff,
             (hret _).symm, (htv _).symm, (htu _).symm]⟩

theorem modPref_nodup_irrefl {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (hinj : Function.Injective lift)
    (hcal : ∀ x, caller ≠ lift x) (hret : ∀ x, ret ≠ lift x)
    (hc : ∃ u, caller = .inl u) (hr : ∃ u, ret = .inl u)
    (hl_mod : ∀ x, ∃ m, lift x = .inl (.mod m)) (u : ModV M) :
    (modPref Φ k M caller ret lift u).Nodup ∧ lift u ∉ modPref Φ k M caller ret lift u := by
  induction M generalizing caller ret with
  | noop =>
    have hl : ∀ x, ∃ c, lift x = .inl c := fun x => by obtain ⟨m, hm⟩ := hl_mod x; exact ⟨.mod m, hm⟩
    cases u <;>
      exact ⟨nodup_p2 (by simp [hcal, (hret _).symm]) (by simp [hc, hr, hl]),
             by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hcal _).symm, (hret _).symm]⟩
  | fail =>
    have hl : ∀ x, ∃ c, lift x = .inl c := fun x => by obtain ⟨m, hm⟩ := hl_mod x; exact ⟨.mod m, hm⟩
    cases u with
    | sink t =>
      exact sinkPref_nodup_irrefl (fun _ _ h => by cases hinj h; rfl)
        (fun _ => hinj.ne (by simp)) (hl _) (fun _ => hl _) t
    | om =>
      exact ⟨nodup_p1 (by simp) (by simp [hl]),
             by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff]⟩
    | _ =>
      exact ⟨nodup_p2 (by simp [hinj.eq_iff, hcal, (hret _).symm]) (by simp [hc, hr, hl]),
             by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hcal _).symm, (hret _).symm]⟩
  | port v kind slot =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    have hbit_ne : ∀ (b : BitV Φ) (w : ModV (.port v kind slot)),
        (Sum.inl (CoreV.bit b) : QBFV Φ k) ≠ lift w := by
      intro b w h; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at h; cases h
    exact portPref_nodup_irrefl hinj hcal hret (fun p => hbit_ne _ p) (fun p => hbit_ne _ p)
      hc hr ⟨_, rfl⟩ ⟨_, rfl⟩ hl u
  | seq2 m0 m1 ih0 ih1 =>
    have hl : ∀ x, ∃ c, lift x = .inl c := fun x => by obtain ⟨m, hm⟩ := hl_mod x; exact ⟨.mod m, hm⟩
    rcases u with s | (z | z)
    · cases s with
      | ent =>
        exact ⟨nodup_p2 (by simp [hcal]) (by simp [hc, hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hcal _).symm]⟩
      | p0 | p2 =>
        exact ⟨nodup_p3 (by simp [hinj.eq_iff, ModV, (hret _).symm]) (by simp [hr, hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hret _).symm]⟩
      | p1 =>
        exact ⟨nodup_p4 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | m0 | m1 =>
        exact ⟨nodup_p1 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
    · exact ih0 (lift (.inl .p0)) (lift (.inl .p1)) (fun w => lift (.inr (.inl w)))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj (hinj h)))
        (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
        (hl _) (hl _) (fun _ => hl_mod _) z
    · exact ih1 (lift (.inl .p1)) (lift (.inl .p2)) (fun w => lift (.inr (.inr w)))
        (fun _ _ h => Sum.inr.inj (Sum.inr.inj (hinj h)))
        (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
        (hl _) (hl _) (fun _ => hl_mod _) z
  | choice m0 m1 ih0 ih1 =>
    have hl : ∀ x, ∃ c, lift x = .inl c := fun x => by obtain ⟨m, hm⟩ := hl_mod x; exact ⟨.mod m, hm⟩
    rcases u with c | (z | z)
    · cases c with
      | ent =>
        exact ⟨nodup_p2 (by simp [hcal]) (by simp [hc, hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hcal _).symm]⟩
      | inp | out =>
        exact ⟨nodup_p3 (by simp [hinj.eq_iff, ModV, (hret _).symm]) (by simp [hr, hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hret _).symm]⟩
      | m =>
        exact ⟨nodup_p1 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
    · exact ih0 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inl w)))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj (hinj h)))
        (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
        (hl _) (hl _) (fun _ => hl_mod _) z
    · exact ih1 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inr w)))
        (fun _ _ h => Sum.inr.inj (Sum.inr.inj (hinj h)))
        (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
        (hl _) (hl _) (fun _ => hl_mod _) z
  | forallVar v s0 s1 body ih =>
    have hl : ∀ x, ∃ c, lift x = .inl c := fun x => by obtain ⟨m, hm⟩ := hl_mod x; exact ⟨.mod m, hm⟩
    have hbit_ne : ∀ (b : BitV Φ) (w : ModV (.forallVar v s0 s1 body)),
        (Sum.inl (CoreV.bit b) : QBFV Φ k) ≠ lift w := by
      intro b w h; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at h; cases h
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | ent =>
        exact ⟨nodup_p2 (by simp [hcal]) (by simp [hc, hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hcal _).symm]⟩
      | de =>
        exact ⟨nodup_p2 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | di | o0 | o1 =>
        exact ⟨nodup_p3 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | be =>
        exact ⟨nodup_p4 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | mbt | mb0 | mb1 =>
        exact ⟨nodup_p1 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | m j =>
        have hne : j.succ ≠ j.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        exact ⟨nodup_p1 (by simp [hinj.eq_iff, ModV, hne]) (by simp [hl]),
               by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
      | p j =>
        match j with
        | ⟨0, _⟩ | ⟨4, _⟩ =>
          exact ⟨nodup_p3 (by simp [hinj.eq_iff, ModV, (hret _).symm]) (by simp [hr, hl]),
                 by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hret _).symm]⟩
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          exact ⟨nodup_p4 (by simp [hinj.eq_iff, ModV]) (by simp [hl]),
                 by simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV]⟩
    · exact ih (lift (.inl .di)) (lift (.inl .be)) (fun w => lift (.inr (.inl w)))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj (hinj h)))
        (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
        (hl _) (hl _) (fun _ => hl_mod _) z
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        exact portPref_nodup_irrefl
          (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (hinj h)))).2)
          (fun _ => hinj.ne (by simp)) (fun _ => hinj.ne (by simp))
          (fun _ => hbit_ne _ _) (fun _ => hbit_ne _ _)
          (hl _) (hl _) ⟨_, rfl⟩ ⟨_, rfl⟩ (fun _ => hl _) pv

theorem portVertList_nodup {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    (kind : PortKind) (slot : ℕ) (pv : PortV) :
    (portVertList Φ k v kind slot pv).Nodup := by
  unfold portVertList; cases findPort (compileProg Φ) v kind slot <;> simp

theorem mem_portVertList_mod {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {kind : PortKind} {slot : ℕ} {pv : PortV} {x : QBFV Φ k}
    (hx : x ∈ portVertList Φ k v kind slot pv) : ∃ m, x = .inl (.mod m) := by
  unfold portVertList at hx
  cases h : findPort (compileProg Φ) v kind slot with
  | none => rw [h] at hx; simp at hx
  | some f => rw [h] at hx; simp at hx; exact ⟨f pv, hx⟩

theorem portVertList_not_bit {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    (kind : PortKind) (slot : ℕ) (pv : PortV) (b : BitV Φ) :
    Sum.inl (.bit b) ∉ portVertList Φ k v kind slot pv := by
  intro h; obtain ⟨m, hm⟩ := mem_portVertList_mod h; cases hm
theorem findPort_forallVar_cases {n : ℕ} {v' : Fin n} {s0 s1' : ℕ} {body : Prog n}
    {v : Fin n} {k : PortKind} {s : ℕ} {f : PortV → ModV (.forallVar v' s0 s1' body)}
    (h : findPort (.forallVar v' s0 s1' body) v k s = some f) :
    (v' = v ∧ k = .r0 ∧ s = s0 ∧ f = fun pv => .inr (.inr (0, pv))) ∨
    (v' = v ∧ k = .r1 ∧ s = s1' ∧ f = fun pv => .inr (.inr (1, pv))) ∨
    (v' = v ∧ k = .f01 ∧ s = 0 ∧ f = fun pv => .inr (.inr (2, pv))) ∨
    (v' = v ∧ k = .f10 ∧ s = 0 ∧ f = fun pv => .inr (.inr (3, pv))) ∨
    (∃ g, findPort body v k s = some g ∧ f = fun pv => .inr (.inl (g pv))) := by
  simp only [findPort] at h
  by_cases c0 : v' = v ∧ k = .r0 ∧ s = s0
  · rw [if_pos c0] at h; cases h; exact Or.inl ⟨c0.1, c0.2.1, c0.2.2, rfl⟩
  rw [if_neg c0] at h
  by_cases c1 : v' = v ∧ k = .r1 ∧ s = s1'
  · rw [if_pos c1] at h; cases h; exact Or.inr (Or.inl ⟨c1.1, c1.2.1, c1.2.2, rfl⟩)
  rw [if_neg c1] at h
  by_cases c2 : v' = v ∧ k = .f01 ∧ s = 0
  · rw [if_pos c2] at h; cases h; exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2.1, c2.2.2, rfl⟩))
  rw [if_neg c2] at h
  by_cases c3 : v' = v ∧ k = .f10 ∧ s = 0
  · rw [if_pos c3] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2.1, c3.2.2, rfl⟩)))
  rw [if_neg c3] at h
  cases hb : findPort body v k s with
  | none => rw [hb] at h; cases h
  | some g => rw [hb] at h; cases h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g, rfl, rfl⟩)))

theorem findPort_disjoint {n : ℕ} (M : Prog n) {v1 v2 : Fin n} {k1 k2 : PortKind} {s1 s2 : ℕ}
    {f1 f2 : PortV → ModV M} (h1 : findPort M v1 k1 s1 = some f1)
    (h2 : findPort M v2 k2 s2 = some f2) {p1 p2 : PortV} (heq : f1 p1 = f2 p2) :
    v1 = v2 ∧ k1 = k2 ∧ s1 = s2 ∧ p1 = p2 := by
  induction M with
  | noop | fail => simp [findPort] at h1
  | port v' k' s' =>
    simp only [findPort] at h1 h2
    split_ifs at h1 h2 with c1 c2; any_goals (try cases h1; try cases h2)
    rcases c1 with ⟨rfl, rfl, rfl⟩; rcases c2 with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, heq⟩
  | seq2 m0 m1 ih0 ih1 | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at h1 h2
    cases ha : findPort m0 v1 k1 s1 <;> cases hb : findPort m0 v2 k2 s2 <;>
      rw [ha] at h1 <;> rw [hb] at h2
    · cases hc : findPort m1 v1 k1 s1 <;> cases hd : findPort m1 v2 k2 s2 <;>
        rw [hc] at h1 <;> rw [hd] at h2 <;> simp only [Option.map_some, Option.map_none] at h1 h2
      · cases h1
      · cases h1
      · cases h2
      · cases h1; cases h2; exact ih1 hc hd (Sum.inr.inj (Sum.inr.inj heq))
    · cases hc : findPort m1 v1 k1 s1 <;> rw [hc] at h1 <;> simp only [Option.map_some, Option.map_none] at h1
      · cases h1
      · cases h1; cases h2; cases Sum.inr.inj heq
    · cases hd : findPort m1 v2 k2 s2 <;> rw [hd] at h2 <;> simp only [Option.map_some, Option.map_none] at h2
      · cases h2
      · cases h1; cases h2; cases Sum.inr.inj heq
    · cases h1; cases h2; exact ih0 ha hb (Sum.inl.inj (Sum.inr.inj heq))
  | forallVar v' s0 s1' body ih =>
    rcases findPort_forallVar_cases h1 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨g1, hg1, rfl⟩ <;>
    rcases findPort_forallVar_cases h2 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨g2, hg2, rfl⟩ <;>
    try (cases Sum.inr.inj heq; done)
    all_goals first
      | exact ⟨rfl, rfl, rfl, (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj heq))).2⟩
      | exact ih ‹_› ‹_› (Sum.inl.inj (Sum.inr.inj heq))

theorem fin_ne_of_val {m : ℕ} {a b : Fin m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

theorem bit_nodup_plain {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a b c : Fin (bitLen Φ v)} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ([(Sum.inl (CoreV.bit ⟨v, a⟩) : QBFV Φ k)] ++ padBlock Φ k 0 ++
        [Sum.inl (CoreV.bit ⟨v, b⟩)] ++ padBlock Φ k 1).Nodup ∧
      (Sum.inl (CoreV.bit ⟨v, c⟩) : QBFV Φ k) ∉
        [Sum.inl (CoreV.bit ⟨v, a⟩)] ++ padBlock Φ k 0 ++
          [Sum.inl (CoreV.bit ⟨v, b⟩)] ++ padBlock Φ k 1 := by
  refine ⟨nodup_p2 ?_ (by simp), ?_⟩
  · simp [hab]
  · simp [inl_not_mem_padBlock, hca, hcb]

theorem bit_nodup_c_ {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a b c : Fin (bitLen Φ v)} (kind : PortKind) (slot : ℕ)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ([(Sum.inl (CoreV.bit ⟨v, a⟩) : QBFV Φ k)] ++ padBlock Φ k 0 ++
        [Sum.inl (CoreV.bit ⟨v, b⟩)] ++
        portVertList Φ k v kind slot .c_ ++ padBlock Φ k 1).Nodup ∧
      (Sum.inl (CoreV.bit ⟨v, c⟩) : QBFV Φ k) ∉
        [Sum.inl (CoreV.bit ⟨v, a⟩)] ++ padBlock Φ k 0 ++
          [Sum.inl (CoreV.bit ⟨v, b⟩)] ++
          portVertList Φ k v kind slot .c_ ++ padBlock Φ k 1 := by
  have hdisj : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v kind slot .c_ :=
    fun x => portVertList_not_bit v kind slot .c_ ⟨v, x⟩
  constructor
  · have heq : [(Sum.inl (CoreV.bit ⟨v, a⟩) : QBFV Φ k)] ++ padBlock Φ k 0 ++
        [Sum.inl (CoreV.bit ⟨v, b⟩)] ++
        portVertList Φ k v kind slot .c_ ++ padBlock Φ k 1 =
        [Sum.inl (CoreV.bit ⟨v, a⟩)] ++ padBlock Φ k 0 ++
        ([Sum.inl (CoreV.bit ⟨v, b⟩)] ++ portVertList Φ k v kind slot .c_) ++ padBlock Φ k 1 := by
      simp [List.append_assoc]
    rw [heq]
    refine nodup_p2 ?_ ?_
    · simp [portVertList_nodup, hab, hdisj]
    · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
  · simp [inl_not_mem_padBlock, hdisj, hca, hcb]

theorem bit_nodup_inp {Φ : QBF} {k : ℕ} {v : Fin Φ.qprefix.length}
    {a b c : Fin (bitLen Φ v)} (kind : PortKind) (slot : ℕ)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ([(Sum.inl (CoreV.bit ⟨v, a⟩) : QBFV Φ k)] ++ padBlock Φ k 0 ++
        portVertList Φ k v kind slot .inp ++
        padBlock Φ k 1 ++ [Sum.inl (CoreV.bit ⟨v, b⟩)] ++ padBlock Φ k 2).Nodup ∧
      (Sum.inl (CoreV.bit ⟨v, c⟩) : QBFV Φ k) ∉
        [Sum.inl (CoreV.bit ⟨v, a⟩)] ++ padBlock Φ k 0 ++
          portVertList Φ k v kind slot .inp ++
          padBlock Φ k 1 ++ [Sum.inl (CoreV.bit ⟨v, b⟩)] ++ padBlock Φ k 2 := by
  have hdisj : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v kind slot .inp :=
    fun x => portVertList_not_bit v kind slot .inp ⟨v, x⟩
  constructor
  · refine nodup_p3 ?_ ?_
    · simp only [List.nodup_append, List.nodup_singleton, portVertList_nodup, true_and,
        List.mem_append, List.mem_singleton]
      refine ⟨fun _ hx _ hy => ?_, fun _ hx _ hy => ?_⟩
      · subst hx; rintro rfl; exact hdisj a hy
      · subst hy
        rcases hx with rfl | hx
        · simp [hab]
        · rintro rfl; exact hdisj b hx
    · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (rfl | hx) | rfl
      · exact ⟨_, rfl⟩
      · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
      · exact ⟨_, rfl⟩
  · simp [inl_not_mem_padBlock, hdisj, hca, hcb]

theorem bitPref_nodup_irrefl {Φ : QBF} {k : ℕ} (b : BitV Φ) :
    (bitPref Φ k b).Nodup ∧ Sum.inl (.bit b) ∉ bitPref Φ k b := by
  rcases b with ⟨v, ⟨idx, hlt⟩⟩
  unfold bitPref
  dsimp only
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  by_cases h0 : idx = 0
  · rw [dif_pos h0]
    have hdisj1 : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v .f01 0 .inp :=
      fun x => portVertList_not_bit _ _ _ _ ⟨v, x⟩
    have hdisj2 : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v .f10 0 .c_ :=
      fun x => portVertList_not_bit _ _ _ _ ⟨v, x⟩
    constructor
    · have heq : portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
          [Sum.inl (CoreV.bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)] ++ padBlock Φ k 1 ++
          [Sum.inl (CoreV.bit ⟨v, ⟨1, by omega⟩⟩)] ++ portVertList Φ k v .f10 0 .c_ ++ padBlock Φ k 2 =
          portVertList Φ k v .f01 0 .inp ++ padBlock Φ k 0 ++
          [Sum.inl (CoreV.bit ⟨v, ⟨bitLen Φ v - 1, by omega⟩⟩)] ++ padBlock Φ k 1 ++
          ([Sum.inl (CoreV.bit ⟨v, ⟨1, by omega⟩⟩)] ++ portVertList Φ k v .f10 0 .c_) ++ padBlock Φ k 2 := by
        simp [List.append_assoc]
      rw [heq]
      refine nodup_p3 ?_ ?_
      · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨portVertList_nodup _ _ _ _, by simp, ?_⟩,
          List.nodup_append.2 ⟨by simp, portVertList_nodup _ _ _ _, ?_⟩, ?_⟩
        · intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
          rintro rfl; exact hdisj1 _ hx
        · intro x hx y hy; simp only [List.mem_singleton] at hx; subst hx
          rintro rfl; exact hdisj2 _ hy
        · intro x hx y hy
          simp only [List.mem_append, List.mem_singleton] at hx hy
          rcases hx with hx | rfl
          · rcases hy with rfl | hy
            · rintro rfl; exact hdisj1 _ hx
            · rintro rfl
              unfold portVertList at hx hy
              cases hf1 : findPort (compileProg Φ) v .f01 0 with
              | none => rw [hf1] at hx; simp at hx
              | some f1 =>
                cases hf2 : findPort (compileProg Φ) v .f10 0 with
                | none => rw [hf2] at hy; simp at hy
                | some f2 =>
                  rw [hf1] at hx; rw [hf2] at hy; simp at hx hy
                  have := findPort_disjoint (compileProg Φ) hf1 hf2 (CoreV.mod.inj (Sum.inl.inj (hx.symm.trans hy)))
                  exact absurd this.2.1 (by decide)
          · rcases hy with rfl | hy
            · intro h; cases h
            · rintro rfl; exact hdisj2 _ hy
      · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | (rfl | hx)
        · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
    · simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, hdisj1, hdisj2,
        or_false, false_or, Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
        Fin.mk.injEq]
      omega
  · rw [dif_neg h0]
    by_cases h1 : idx = 1
    · rw [dif_pos h1]
      have hdisj : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v .f01 0 .c_ :=
        fun x => portVertList_not_bit _ _ _ _ ⟨v, x⟩
      constructor
      · refine nodup_p3 ?_ ?_
        · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨by simp, by simp, ?_⟩,
            portVertList_nodup _ _ _ _, ?_⟩
          · intro x hx y hy; simp only [List.mem_singleton] at hx hy; subst hx; subst hy
            intro h; cases h
          · intro x hx y hy; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with rfl | rfl <;> (rintro rfl; exact hdisj _ hy)
        · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (rfl | rfl) | hx
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
          · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
      · simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, hdisj,
          or_false, Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
          Fin.mk.injEq]
        omega
    · rw [dif_neg h1]
      by_cases hlast : idx = bitLen Φ v - 1
      · rw [dif_pos hlast]
        have hdisj : ∀ x : Fin (bitLen Φ v), Sum.inl (CoreV.bit ⟨v, x⟩) ∉ portVertList Φ k v .f10 0 .inp :=
          fun x => portVertList_not_bit _ _ _ _ ⟨v, x⟩
        constructor
        · refine nodup_p2 ?_ ?_
          · refine List.nodup_append.2 ⟨portVertList_nodup _ _ _ _, ?_, ?_⟩
            · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
              intro h; cases h
            · intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> (rintro rfl; exact hdisj _ hx)
          · intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with hx | rfl | rfl
            · obtain ⟨m, hm⟩ := mem_portVertList_mod hx; exact ⟨.mod m, hm⟩
            · exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, inl_not_mem_padBlock, hdisj,
            or_false, false_or, Sum.inl.injEq, CoreV.bit.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
            Fin.mk.injEq]
          omega
      · rw [dif_neg hlast]
        by_cases hge : 3 ≤ idx
        · rw [dif_pos hge]
          by_cases hs : (idx - 3) / 4 < numReads Φ v
          · rw [dif_pos hs]
            set kind : PortKind := if ((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true then .r1 else .r0
            by_cases hc1 : (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = false ∧ (idx - 3) % 4 = 0) ∨
                (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true ∧ (idx - 3) % 4 = 1)
            · rw [if_pos hc1]
              exact bit_nodup_c_ kind ((idx - 3) / 4)
                (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))
            · rw [if_neg hc1]
              by_cases hc2 : (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = false ∧ (idx - 3) % 4 = 1) ∨
                  (((bitReads Φ v)[(idx - 3) / 4]'hs).pol = true ∧ (idx - 3) % 4 = 2)
              · rw [if_pos hc2]
                exact bit_nodup_inp kind ((idx - 3) / 4)
                  (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))
              · rw [if_neg hc2]
                exact bit_nodup_plain
                  (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))
          · rw [dif_neg hs]
            exact bit_nodup_plain
              (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))
        · rw [dif_neg hge]
          exact bit_nodup_plain
            (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega)) (fin_ne_of_val (by dsimp; omega))

theorem padMate_ne {k : ℕ} (p : PadV k) : padMate p ≠ p := by
  rcases p with ⟨b, j⟩
  intro h
  have := congrArg Prod.fst h
  fin_cases b <;> cases this

theorem qbfPref_nodup (Φ : QBF) {k : ℕ} (_hk : 2 ≤ k) (u : QBFV Φ k) :
    (qbfPref Φ k u).Nodup := by
  rcases u with c | p
  · rcases c with r | m | b
    · cases r with
      | src | fin => exact nodup_p2 (by simp) (by simp)
      | mr | fin0 => exact nodup_p1 (by simp) (by simp)
      | rr => exact nodup_p3 (by simp) (by simp)
    · exact (modPref_nodup_irrefl (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) (fun _ _ h => CoreV.mod.inj (Sum.inl.inj h))
        (fun _ h => by cases h) (fun _ h => by cases h) ⟨_, rfl⟩ ⟨_, rfl⟩ (fun _ => ⟨_, rfl⟩) m).1
    · exact (bitPref_nodup_irrefl b).1
  · simp only [qbfPref, List.nodup_cons, List.mem_map]
    refine ⟨(by rintro ⟨_, _, h⟩; cases h), ?_⟩
    exact ((allCoreVerts_nodup Φ).filter _).map (fun _ _ h => Sum.inl.inj h)

theorem qbfPref_irrefl (Φ : QBF) {k : ℕ} (_hk : 2 ≤ k) (u : QBFV Φ k) :
    u ∉ qbfPref Φ k u := by
  rcases u with c | p
  · rcases c with r | m | b
    · cases r <;> simp [qbfPref, corePref, rootPref, inl_not_mem_padBlock]
    · exact (modPref_nodup_irrefl (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) (fun _ _ h => CoreV.mod.inj (Sum.inl.inj h))
        (fun _ h => by cases h) (fun _ h => by cases h) ⟨_, rfl⟩ ⟨_, rfl⟩ (fun _ => ⟨_, rfl⟩) m).2
    · exact (bitPref_nodup_irrefl b).2
  · simp only [qbfPref, List.mem_cons, List.mem_map, Sum.inr.injEq, not_or]
    exact ⟨(padMate_ne p).symm, by rintro ⟨_, _, h⟩; cases h⟩

theorem mem_sinkPref_entry {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    (hne : ∀ s, entry ≠ lift s) (he : ∃ c, entry = .inl c) (s : SinkV) :
    entry ∈ sinkPref Φ k entry lift s ↔ s = .d := by
  cases s <;> simp [sinkPref, not_mem_padBlock_of_inl he, hne]

theorem mem_sinkPref_range {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    {s : SinkV} {w : QBFV Φ k} (hw : w ∈ sinkPref Φ k entry lift s) (hcore : ∃ c, w = .inl c) :
    w = entry ∨ ∃ t, w = lift t := by
  cases s <;> simp only [sinkPref, List.mem_append, List.mem_cons, List.not_mem_nil,
    not_mem_padBlock_of_inl hcore, or_false, or_assoc] at hw
  · rcases hw with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨.a, rfl⟩
  · rcases hw with rfl | rfl | rfl <;> exact Or.inr ⟨_, rfl⟩
  · rcases hw with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩
  · rcases hw with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩

theorem sinkPref_symm {Φ : QBF} {k : ℕ} {entry : QBFV Φ k} {lift : SinkV → QBFV Φ k}
    (hinj : Function.Injective lift) (hne : ∀ s, entry ≠ lift s)
    (hl : ∀ s, ∃ c, lift s = .inl c) {s t : SinkV}
    (h : lift t ∈ sinkPref Φ k entry lift s) : lift s ∈ sinkPref Φ k entry lift t := by
  cases s <;> simp [sinkPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hne _).symm] at h
  · subst h; simp [sinkPref]
  · rcases h with rfl | rfl | rfl <;> simp [sinkPref]
  · rcases h with rfl | rfl <;> simp [sinkPref]
  · rcases h with rfl | rfl <;> simp [sinkPref]

theorem mem_portPref_range {Φ : QBF} {k : ℕ} {caller ret tv tu : QBFV Φ k}
    {lift : PortV → QBFV Φ k} {pv : PortV} {w : QBFV Φ k}
    (hw : w ∈ portPref Φ k caller ret tv tu lift pv) (hcore : ∃ c, w = .inl c) :
    w = caller ∨ w = ret ∨ w = tv ∨ w = tu ∨ ∃ r, w = lift r := by
  cases pv with
  | tin t =>
    dsimp only [portPref] at hw
    rcases mem_sinkPref_range hw hcore with rfl | ⟨t', rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.inp, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.tin t', rfl⟩)))
  | tq t =>
    dsimp only [portPref] at hw
    rcases mem_sinkPref_range hw hcore with rfl | ⟨t', rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.q, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨.tq t', rfl⟩)))
  | _ =>
    simp only [portPref, List.mem_append, List.mem_cons, List.not_mem_nil,
      not_mem_padBlock_of_inl hcore, not_mem_padBlock0m1_of_inl hcore, or_false, or_assoc] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp

theorem mem_portPref_caller {Φ : QBF} {k : ℕ} {caller ret tv tu : QBFV Φ k}
    {lift : PortV → QBFV Φ k}
    (hcal : ∀ p, caller ≠ lift p) (hcr : caller ≠ ret) (hctv : caller ≠ tv) (hctu : caller ≠ tu)
    (hc : ∃ c, caller = .inl c) (pv : PortV) :
    caller ∈ portPref Φ k caller ret tv tu lift pv ↔ pv = .ent := by
  cases pv with
  | tin t | tq t =>
    dsimp only [portPref]
    constructor
    · intro h
      rcases mem_sinkPref_range h hc with heq | ⟨_, heq⟩
      · exact absurd heq (hcal _)
      · exact absurd heq (hcal _)
    · intro h; cases h
  | _ =>
    simp [portPref, not_mem_padBlock_of_inl hc, not_mem_padBlock0m1_of_inl hc, hcal, hcr, hctv, hctu]

theorem mem_portPref_ret {Φ : QBF} {k : ℕ} {caller ret tv tu : QBFV Φ k}
    {lift : PortV → QBFV Φ k}
    (hret : ∀ p, ret ≠ lift p) (hrc : ret ≠ caller) (hrtv : ret ≠ tv) (hrtu : ret ≠ tu)
    (hr : ∃ c, ret = .inl c) (pv : PortV) :
    ret ∈ portPref Φ k caller ret tv tu lift pv ↔ pv = .out := by
  cases pv with
  | tin t | tq t =>
    dsimp only [portPref]
    constructor
    · intro h
      rcases mem_sinkPref_range h hr with heq | ⟨_, heq⟩
      · exact absurd heq (hret _)
      · exact absurd heq (hret _)
    · intro h; cases h
  | _ =>
    simp [portPref, not_mem_padBlock_of_inl hr, not_mem_padBlock0m1_of_inl hr, hret, hrc, hrtv, hrtu]

theorem portPref_symm {Φ : QBF} {k : ℕ} {caller ret tv tu : QBFV Φ k}
    {lift : PortV → QBFV Φ k}
    (hinj : Function.Injective lift)
    (hcal : ∀ p, caller ≠ lift p) (hret : ∀ p, ret ≠ lift p)
    (htv : ∀ p, tv ≠ lift p) (htu : ∀ p, tu ≠ lift p)
    (hl : ∀ p, ∃ c, lift p = .inl c) {p r : PortV}
    (h : lift r ∈ portPref Φ k caller ret tv tu lift p) :
    lift p ∈ portPref Φ k caller ret tv tu lift r := by
  cases p with
  | tin t =>
    dsimp only [portPref] at h
    rcases mem_sinkPref_range h (hl r) with hr' | ⟨t', hr'⟩
    · cases hinj hr'
      have hd : t = .d := (mem_sinkPref_entry (entry := lift .inp) (lift := fun u => lift (.tin u)) (fun _ => hinj.ne (by simp)) (hl _) t).1 h
      subst hd; simp [portPref]
    · cases hinj hr'
      exact sinkPref_symm (fun _ _ e => by cases hinj e; rfl) (fun _ => hinj.ne (by simp)) (fun _ => hl _) h
  | tq t =>
    dsimp only [portPref] at h
    rcases mem_sinkPref_range h (hl r) with hr' | ⟨t', hr'⟩
    · cases hinj hr'
      have hd : t = .d := (mem_sinkPref_entry (entry := lift .q) (lift := fun u => lift (.tq u)) (fun _ => hinj.ne (by simp)) (hl _) t).1 h
      subst hd; simp [portPref]
    · cases hinj hr'
      exact sinkPref_symm (fun _ _ e => by cases hinj e; rfl) (fun _ => hinj.ne (by simp)) (fun _ => hl _) h
  | _ =>
    simp [portPref, not_mem_padBlock_of_inl (hl _), not_mem_padBlock0m1_of_inl (hl _),
      hinj.eq_iff, (hcal _).symm, (hret _).symm, (htv _).symm, (htu _).symm] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [portPref, sinkPref]

theorem mem_modPref_range {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    {u : ModV M} {w : QBFV Φ k}
    (hw : w ∈ modPref Φ k M caller ret lift u) (hcore : ∃ c, w = .inl c) :
    w = caller ∨ w = ret ∨ (∃ b : BitV Φ, w = .inl (.bit b)) ∨ ∃ y, w = lift y := by
  induction M generalizing caller ret with
  | noop =>
    cases u <;> simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
      not_mem_padBlock_of_inl hcore, or_false] at hw <;>
      rcases hw with rfl | rfl <;> simp
  | fail =>
    cases u with
    | sink t =>
      dsimp only [modPref] at hw
      rcases mem_sinkPref_range hw hcore with rfl | ⟨t', rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨FailV.inp, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨FailV.sink t', rfl⟩))
    | _ =>
      simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
        not_mem_padBlock_of_inl hcore, or_false] at hw
      rcases hw with (rfl | rfl) | rfl <;> simp
  | port v kind slot =>
    dsimp only [modPref] at hw
    rcases mem_portPref_range hw hcore with rfl | rfl | rfl | rfl | ⟨r, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s <;> simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
        not_mem_padBlock_of_inl hcore, or_false] at hw
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with (rfl | rfl) | rfl <;> simp
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with (rfl | rfl) | rfl <;> simp
    · rcases ih0 _ _ _ hw with rfl | rfl | hbit | ⟨y, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .p0, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .p1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inl y), rfl⟩))
    · rcases ih1 _ _ _ hw with rfl | rfl | hbit | ⟨y, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .p1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .p2, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inr y), rfl⟩))
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c <;> simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
        not_mem_padBlock_of_inl hcore, or_false] at hw
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with (rfl | rfl) | rfl | rfl <;> simp
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp
    · rcases ih0 _ _ _ hw with rfl | rfl | hbit | ⟨y, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .inp, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .out, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inl y), rfl⟩))
    · rcases ih1 _ _ _ hw with rfl | rfl | hbit | ⟨y, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .inp, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .out, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inr y), rfl⟩))
  | forallVar v s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        match j with
        | ⟨0, _⟩ =>
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            not_mem_padBlock_of_inl hcore, or_false] at hw
          rcases hw with (rfl | rfl) | rfl <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        | ⟨4, _⟩ =>
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            not_mem_padBlock_of_inl hcore, or_false] at hw
          rcases hw with (rfl | rfl) | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
          · exact Or.inr (Or.inl rfl)
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
            not_mem_padBlock_of_inl hcore, or_false] at hw
          rcases hw with ((rfl | rfl) | rfl) | rfl <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      | be =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          not_mem_padBlock_of_inl hcore, or_false] at hw
        rcases hw with (((rfl | rfl) | rfl | rfl) | rfl | rfl) <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      | de | di | o0 | o1 =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          not_mem_padBlock_of_inl hcore, or_false] at hw
        rcases hw with (rfl | rfl) | rfl <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      | ent =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          not_mem_padBlock_of_inl hcore, or_false] at hw
        rcases hw with rfl | rfl <;> simp
      | mbt | mb0 | mb1 | m _ =>
        simp only [modPref, List.mem_append, List.mem_cons, List.not_mem_nil,
          not_mem_padBlock_of_inl hcore, or_false] at hw
        rcases hw with rfl | rfl <;> exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · rcases ih _ _ _ hw with rfl | rfl | hbit | ⟨y, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .di, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl .be, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl hbit))
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inl y), rfl⟩))
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        dsimp only [modPref] at hw
        rcases mem_portPref_range hw hcore with rfl | rfl | rfl | rfl | ⟨r, rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

theorem mem_modPref_caller {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (hcal : ∀ w, caller ≠ lift w) (hcr : caller ≠ ret)
    (hc : ∃ c, caller = .inl c) (hcnbit : ∀ b, caller ≠ .inl (.bit b)) (u : ModV M) :
    caller ∈ modPref Φ k M caller ret lift u ↔ u = ModV.ent M := by
  cases M with
  | noop => cases u <;> simp [modPref, ModV.ent, not_mem_padBlock_of_inl hc, hcal, hcr]
  | fail =>
    cases u with
    | sink t =>
      dsimp only [modPref]
      constructor
      · intro h; rcases mem_sinkPref_range h hc with e | ⟨_, e⟩ <;> exact absurd e (hcal _)
      · intro h; cases h
    | _ => simp [modPref, ModV.ent, not_mem_padBlock_of_inl hc, hcal, hcr]
  | port v kind slot =>
    exact mem_portPref_caller hcal hcr (hcnbit _) (hcnbit _) hc u
  | seq2 m0 m1 =>
    rcases u with s | (z | z)
    · cases s <;> simp [modPref, ModV.ent, ModV, not_mem_padBlock_of_inl hc, hcal, hcr]
    · constructor
      · intro h; rcases mem_modPref_range m0 _ _ _ h hc with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hcal _)
        · exact absurd e (hcal _)
        · exact absurd e (hcnbit b)
        · exact absurd e (hcal _)
      · intro h; cases h
    · constructor
      · intro h; rcases mem_modPref_range m1 _ _ _ h hc with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hcal _)
        · exact absurd e (hcal _)
        · exact absurd e (hcnbit b)
        · exact absurd e (hcal _)
      · intro h; cases h
  | choice m0 m1 =>
    rcases u with c | (z | z)
    · cases c <;> simp [modPref, ModV.ent, ModV, not_mem_padBlock_of_inl hc, hcal, hcr]
    · constructor
      · intro h; rcases mem_modPref_range m0 _ _ _ h hc with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hcal _)
        · exact absurd e (hcal _)
        · exact absurd e (hcnbit b)
        · exact absurd e (hcal _)
      · intro h; cases h
    · constructor
      · intro h; rcases mem_modPref_range m1 _ _ _ h hc with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hcal _)
        · exact absurd e (hcal _)
        · exact absurd e (hcnbit b)
        · exact absurd e (hcal _)
      · intro h; cases h
  | forallVar v s0 s1 body =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        match j with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
          simp [modPref, ModV.ent, ModV, not_mem_padBlock_of_inl hc, hcal, hcr]
      | _ => simp [modPref, ModV.ent, ModV, not_mem_padBlock_of_inl hc, hcal]
    · constructor
      · intro h; rcases mem_modPref_range body _ _ _ h hc with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hcal _)
        · exact absurd e (hcal _)
        · exact absurd e (hcnbit b)
        · exact absurd e (hcal _)
      · intro h; cases h
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        dsimp only [modPref]
        constructor
        · intro h; rcases mem_portPref_range h hc with e | e | e | e | ⟨_, e⟩
          · exact absurd e (hcal _)
          · exact absurd e (hcal _)
          · exact absurd e (hcnbit _)
          · exact absurd e (hcnbit _)
          · exact absurd e (hcal _)
        · intro h; cases h

theorem mem_modPref_ret {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (hret : ∀ w, ret ≠ lift w) (hrc : ret ≠ caller)
    (hr : ∃ c, ret = .inl c) (hrnbit : ∀ b, ret ≠ .inl (.bit b)) (u : ModV M) :
    ret ∈ modPref Φ k M caller ret lift u ↔ u = ModV.out M := by
  cases M with
  | noop => cases u <;> simp [modPref, ModV.out, not_mem_padBlock_of_inl hr, hret, hrc]
  | fail =>
    cases u with
    | sink t =>
      dsimp only [modPref]
      constructor
      · intro h; rcases mem_sinkPref_range h hr with e | ⟨_, e⟩ <;> exact absurd e (hret _)
      · intro h; cases h
    | _ => simp [modPref, ModV.out, not_mem_padBlock_of_inl hr, hret, hrc]
  | port v kind slot =>
    exact mem_portPref_ret hret hrc (hrnbit _) (hrnbit _) hr u
  | seq2 m0 m1 =>
    rcases u with s | (z | z)
    · cases s <;> simp [modPref, ModV.out, ModV, not_mem_padBlock_of_inl hr, hret, hrc]
    · constructor
      · intro h; rcases mem_modPref_range m0 _ _ _ h hr with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hret _)
        · exact absurd e (hret _)
        · exact absurd e (hrnbit b)
        · exact absurd e (hret _)
      · intro h; cases h
    · constructor
      · intro h; rcases mem_modPref_range m1 _ _ _ h hr with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hret _)
        · exact absurd e (hret _)
        · exact absurd e (hrnbit b)
        · exact absurd e (hret _)
      · intro h; cases h
  | choice m0 m1 =>
    rcases u with c | (z | z)
    · cases c <;> simp [modPref, ModV.out, ModV, not_mem_padBlock_of_inl hr, hret, hrc]
    · constructor
      · intro h; rcases mem_modPref_range m0 _ _ _ h hr with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hret _)
        · exact absurd e (hret _)
        · exact absurd e (hrnbit b)
        · exact absurd e (hret _)
      · intro h; cases h
    · constructor
      · intro h; rcases mem_modPref_range m1 _ _ _ h hr with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hret _)
        · exact absurd e (hret _)
        · exact absurd e (hrnbit b)
        · exact absurd e (hret _)
      · intro h; cases h
  | forallVar v s0 s1 body =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        match j with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
          simp [modPref, ModV.out, ModV, not_mem_padBlock_of_inl hr, hret]
      | _ => simp [modPref, ModV.out, ModV, not_mem_padBlock_of_inl hr, hret, hrc]
    · constructor
      · intro h; rcases mem_modPref_range body _ _ _ h hr with e | e | ⟨b, e⟩ | ⟨_, e⟩
        · exact absurd e (hret _)
        · exact absurd e (hret _)
        · exact absurd e (hrnbit b)
        · exact absurd e (hret _)
      · intro h; cases h
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        dsimp only [modPref]
        constructor
        · intro h; rcases mem_portPref_range h hr with e | e | e | e | ⟨_, e⟩
          · exact absurd e (hret _)
          · exact absurd e (hret _)
          · exact absurd e (hrnbit _)
          · exact absurd e (hrnbit _)
          · exact absurd e (hret _)
        · intro h; cases h

theorem modPref_symm_mod {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (hinj : Function.Injective lift)
    (hcal : ∀ w, caller ≠ lift w) (hret : ∀ w, ret ≠ lift w)
    (hl_mod : ∀ w, ∃ m, lift w = .inl (.mod m)) {u v : ModV M}
    (h : lift v ∈ modPref Φ k M caller ret lift u) :
    lift u ∈ modPref Φ k M caller ret lift v := by
  induction M generalizing caller ret with
  | noop =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    cases u <;> simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hcal _).symm, (hret _).symm] at h <;>
      (subst h; simp [modPref])
  | fail =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    cases u with
    | sink t =>
      dsimp only [modPref] at h
      rcases mem_sinkPref_range h (hl v) with hv | ⟨t', hv⟩
      · cases hinj hv
        have hd : t = .d := (mem_sinkPref_entry (lift := fun s => lift (.sink s))
          (fun _ => hinj.ne (by simp)) (hl _) t).1 h
        subst hd; simp [modPref]
      · cases hinj hv
        exact sinkPref_symm (fun _ _ e => by cases hinj e; rfl) (fun _ => hinj.ne (by simp)) (fun _ => hl _) h
    | _ =>
      simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, (hcal _).symm, (hret _).symm] at h
      rcases h with rfl | rfl <;> simp [modPref, sinkPref]
  | port v' kind slot =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    have hbit : ∀ (b : BitV Φ) (w : ModV (.port v' kind slot)), (Sum.inl (CoreV.bit b) : QBFV Φ k) ≠ lift w := by
      intro b w e; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at e; cases e
    exact portPref_symm hinj hcal hret (fun _ => hbit _ _) (fun _ => hbit _ _) hl h
  | seq2 m0 m1 ih0 ih1 =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    have hnb : ∀ (w : ModV (.seq2 m0 m1)) (b : BitV Φ), lift w ≠ .inl (.bit b) := by
      intro w b e; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at e; cases e
    rcases u with s | (z | z)
    · cases s <;> simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV,
        (hcal _).symm, (hret _).symm] at h
      · subst h; simp [modPref]
      · rcases h with rfl | rfl | rfl
        · simp [modPref]
        · simp [modPref]
        · dsimp only [modPref]
          exact (mem_modPref_caller m0 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
      · rcases h with rfl | rfl <;> simp [modPref]
      · rcases h with rfl | rfl | rfl | rfl
        · dsimp only [modPref]
          exact (mem_modPref_ret m0 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · simp [modPref]
        · simp [modPref]
        · dsimp only [modPref]
          exact (mem_modPref_caller m1 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
      · rcases h with rfl | rfl <;> simp [modPref]
      · rcases h with rfl | rfl
        · dsimp only [modPref]
          exact (mem_modPref_ret m1 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · simp [modPref]
    · dsimp only [modPref] at h
      rcases mem_modPref_range m0 _ _ _ h (hl v) with hv | hv | ⟨b, hv⟩ | ⟨y, hv⟩
      · cases hinj hv
        have hz : z = ModV.ent m0 :=
          (mem_modPref_caller m0 (lift (.inl .p0)) (lift (.inl .p1)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · cases hinj hv
        have hz : z = ModV.out m0 :=
          (mem_modPref_ret m0 (lift (.inl .p0)) (lift (.inl .p1)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · exact absurd hv (hnb v b)
      · cases hinj hv
        exact ih0 _ _ _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj (hinj e)))
          (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV])) (fun _ => hl_mod _) h
    · dsimp only [modPref] at h
      rcases mem_modPref_range m1 _ _ _ h (hl v) with hv | hv | ⟨b, hv⟩ | ⟨y, hv⟩
      · cases hinj hv
        have hz : z = ModV.ent m1 :=
          (mem_modPref_caller m1 (lift (.inl .p1)) (lift (.inl .p2)) (fun w => lift (.inr (.inr w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · cases hinj hv
        have hz : z = ModV.out m1 :=
          (mem_modPref_ret m1 (lift (.inl .p1)) (lift (.inl .p2)) (fun w => lift (.inr (.inr w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · exact absurd hv (hnb v b)
      · cases hinj hv
        exact ih1 _ _ _ (fun _ _ e => Sum.inr.inj (Sum.inr.inj (hinj e)))
          (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV])) (fun _ => hl_mod _) h
  | choice m0 m1 ih0 ih1 =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    have hnb : ∀ (w : ModV (.choice m0 m1)) (b : BitV Φ), lift w ≠ .inl (.bit b) := by
      intro w b e; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at e; cases e
    rcases u with c | (z | z)
    · cases c <;> simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV,
        (hcal _).symm, (hret _).symm] at h
      · subst h; simp [modPref]
      · rcases h with rfl | rfl | rfl | rfl
        · simp [modPref]
        · simp [modPref]
        · exact (mem_modPref_caller m0 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · exact (mem_modPref_caller m1 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
      · rcases h with rfl | rfl <;> simp [modPref]
      · rcases h with rfl | rfl | rfl
        · exact (mem_modPref_ret m0 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · exact (mem_modPref_ret m1 _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · simp [modPref]
    · dsimp only [modPref] at h
      rcases mem_modPref_range m0 _ _ _ h (hl v) with hv | hv | ⟨b, hv⟩ | ⟨y, hv⟩
      · cases hinj hv
        have hz : z = ModV.ent m0 :=
          (mem_modPref_caller m0 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · cases hinj hv
        have hz : z = ModV.out m0 :=
          (mem_modPref_ret m0 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · exact absurd hv (hnb v b)
      · cases hinj hv
        exact ih0 _ _ _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj (hinj e)))
          (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV])) (fun _ => hl_mod _) h
    · dsimp only [modPref] at h
      rcases mem_modPref_range m1 _ _ _ h (hl v) with hv | hv | ⟨b, hv⟩ | ⟨y, hv⟩
      · cases hinj hv
        have hz : z = ModV.ent m1 :=
          (mem_modPref_caller m1 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inr w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · cases hinj hv
        have hz : z = ModV.out m1 :=
          (mem_modPref_ret m1 (lift (.inl .inp)) (lift (.inl .out)) (fun w => lift (.inr (.inr w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · exact absurd hv (hnb v b)
      · cases hinj hv
        exact ih1 _ _ _ (fun _ _ e => Sum.inr.inj (Sum.inr.inj (hinj e)))
          (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV])) (fun _ => hl_mod _) h
  | forallVar v' s0 s1 body ih =>
    have hl : ∀ w, ∃ c, lift w = .inl c := fun w => by obtain ⟨m, hm⟩ := hl_mod w; exact ⟨.mod m, hm⟩
    have hnb : ∀ (w : ModV (.forallVar v' s0 s1 body)) (b : BitV Φ), lift w ≠ .inl (.bit b) := by
      intro w b e; obtain ⟨m, hm⟩ := hl_mod w; rw [hm] at e; cases e
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        match j with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
          simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hret _).symm] at h
          rcases h with rfl | rfl | rfl | rfl <;> simp [modPref, portPref]
      | m j =>
        simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV] at h
        fin_cases j <;> rcases h with rfl | rfl <;> simp [modPref]
      | di =>
        simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV] at h
        rcases h with rfl | rfl | rfl
        · simp [modPref]
        · simp [modPref]
        · exact (mem_modPref_caller body _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
      | be =>
        simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (mem_modPref_ret body _ _ _ (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) _).2 rfl
        · simp [modPref]
        · simp [modPref]
        · simp [modPref]
        · simp [modPref, portPref]
        · simp [modPref, portPref]
      | _ =>
        simp [modPref, not_mem_padBlock_of_inl (hl _), hinj.eq_iff, ModV, (hcal _).symm] at h
        rcases h with rfl | rfl | rfl <;> simp [modPref, portPref]
    · dsimp only [modPref] at h
      rcases mem_modPref_range body _ _ _ h (hl v) with hv | hv | ⟨b, hv⟩ | ⟨y, hv⟩
      · cases hinj hv
        have hz : z = ModV.ent body :=
          (mem_modPref_caller body (lift (.inl .di)) (lift (.inl .be)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · cases hinj hv
        have hz : z = ModV.out body :=
          (mem_modPref_ret body (lift (.inl .di)) (lift (.inl .be)) (fun w => lift (.inr (.inl w)))
            (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV])) (hl _) (hnb _) z).1 h
        subst hz; simp [modPref]
      · exact absurd hv (hnb v b)
      · cases hinj hv
        exact ih _ _ _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj (hinj e)))
          (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV])) (fun _ => hl_mod _) h
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        dsimp only [modPref] at h
        rcases mem_portPref_range h (hl v) with hv | hv | hv | hv | ⟨r, hv⟩
        · cases hinj hv
          have hpv : pv = .ent :=
            (mem_portPref_caller (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV]))
              (hnb _ _) (hnb _ _) (hl _) pv).1 h
          subst hpv; simp [modPref]
        · cases hinj hv
          have hpv : pv = .out :=
            (mem_portPref_ret (fun _ => hinj.ne (by simp [ModV])) (hinj.ne (by simp [ModV]))
              (hnb _ _) (hnb _ _) (hl _) pv).1 h
          subst hpv; simp [modPref]
        · exact absurd hv (hnb v _)
        · exact absurd hv (hnb v _)
        · cases hinj hv
          exact portPref_symm (fun _ _ e => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (hinj e)))).2)
            (fun _ => hinj.ne (by simp [ModV])) (fun _ => hinj.ne (by simp [ModV]))
            (fun _ e => hnb _ _ e.symm) (fun _ e => hnb _ _ e.symm) (fun _ => hl _) h
theorem mem_modPref_of_findPort {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ} {f : PortV → ModV M}
    (hf : findPort M v kind s = some f) :
    portTv Φ k v kind s ∈ modPref Φ k M caller ret lift (f .inp) ∧
    portTu Φ k v kind s ∈ modPref Φ k M caller ret lift (f .c_) := by
  induction M generalizing caller ret with
  | noop | fail => simp [findPort] at hf
  | port v' k' s' =>
    simp only [findPort] at hf
    split_ifs at hf with h
    · cases hf; rcases h with ⟨rfl, rfl, rfl⟩; simp [modPref, portPref]
  | seq2 m0 m1 ih0 ih1 | choice m0 m1 ih0 ih1 =>
    simp only [findPort] at hf
    cases h0 : findPort m0 v kind s with
    | some g => rw [h0] at hf; cases hf; exact ih0 _ _ _ h0
    | none =>
      rw [h0] at hf
      cases h1 : findPort m1 v kind s with
      | none => rw [h1] at hf; cases hf
      | some g => rw [h1] at hf; cases hf; exact ih1 _ _ _ h1
  | forallVar v' s0 s1 body ih =>
    rcases findPort_forallVar_cases hf with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨g, hg, rfl⟩
    · simp [modPref, portPref]
    · simp [modPref, portPref]
    · simp [modPref, portPref]
    · simp [modPref, portPref]
    · exact ih _ _ _ hg

theorem mem_portPref_bit {Φ : QBF} {k : ℕ} {caller ret : QBFV Φ k}
    {v : Fin Φ.qprefix.length} {kind : PortKind} {s : ℕ} {lift : PortV → QBFV Φ k}
    (hcal : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hret : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hl : ∀ p (b : BitV Φ), lift p ≠ .inl (.bit b))
    {pv : PortV} {b : BitV Φ}
    (h : Sum.inl (.bit b) ∈ portPref Φ k caller ret (portTv Φ k v kind s) (portTu Φ k v kind s) lift pv) :
    (pv = .inp ∧ Sum.inl (.bit b) = portTv Φ k v kind s) ∨
    (pv = .c_ ∧ Sum.inl (.bit b) = portTu Φ k v kind s) := by
  cases pv with
  | tin t | tq t =>
    dsimp only [portPref] at h
    rcases mem_sinkPref_range h ⟨_, rfl⟩ with e | ⟨_, e⟩ <;> exact absurd e.symm (hl _ b)
  | inp =>
    simp [portPref, inl_not_mem_padBlock, (hl _ b).symm] at h
    exact Or.inl ⟨rfl, h⟩
  | c_ =>
    simp [portPref, inl_not_mem_padBlock, (hl _ b).symm] at h
    exact Or.inr ⟨rfl, h⟩
  | _ =>
    simp [portPref, inl_not_mem_padBlock, inl_not_mem_padBlock0m1,
      (hcal b).symm, (hret b).symm, (hl _ b).symm] at h

theorem mem_modPref_bit {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k)
    (hcal : ∀ b : BitV Φ, caller ≠ .inl (.bit b))
    (hret : ∀ b : BitV Φ, ret ≠ .inl (.bit b))
    (hl : ∀ w (b : BitV Φ), lift w ≠ .inl (.bit b))
    (hle : ∀ v kind s, portCount M v kind s ≤ 1)
    {u : ModV M} {b : BitV Φ}
    (h : Sum.inl (.bit b) ∈ modPref Φ k M caller ret lift u) :
    ∃ v kind s f, findPort M v kind s = some f ∧
      ((u = f .inp ∧ Sum.inl (.bit b) = portTv Φ k v kind s) ∨
       (u = f .c_ ∧ Sum.inl (.bit b) = portTu Φ k v kind s)) := by
  induction M generalizing caller ret with
  | noop =>
    cases u <;> simp [modPref, inl_not_mem_padBlock, (hcal b).symm, (hret b).symm, (hl _ b).symm] at h
  | fail =>
    cases u with
    | sink t =>
      dsimp only [modPref] at h
      rcases mem_sinkPref_range h ⟨_, rfl⟩ with e | ⟨_, e⟩ <;> exact absurd e.symm (hl _ b)
    | _ => simp [modPref, inl_not_mem_padBlock, (hcal b).symm, (hret b).symm, (hl _ b).symm] at h
  | port v kind s =>
    refine ⟨v, kind, s, id, by simp [findPort], ?_⟩
    exact mem_portPref_bit hcal hret hl h
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s <;> simp [modPref, inl_not_mem_padBlock, (hcal b).symm, (hret b).symm, (hl _ b).symm] at h
    · obtain ⟨v, kind, s, g, hg, hspec⟩ := ih0 _ _ _ (hl _) (hl _) (fun _ => hl _)
        (fun v kind s => by have := hle v kind s; simp only [portCount] at this; omega) h
      refine ⟨v, kind, s, fun pv => .inr (.inl (g pv)), by simp [findPort, hg], ?_⟩
      rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
    · obtain ⟨v, kind, s, g, hg, hspec⟩ := ih1 _ _ _ (hl _) (hl _) (fun _ => hl _)
        (fun v kind s => by have := hle v kind s; simp only [portCount] at this; omega) h
      have h0none : findPort m0 v kind s = none := by
        rw [findPort_eq_none_iff]
        have h1pos : portCount m1 v kind s ≠ 0 := by
          intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hg; cases hg
        have := hle v kind s; simp only [portCount] at this; omega
      refine ⟨v, kind, s, fun pv => .inr (.inr (g pv)), by simp [findPort, h0none, hg], ?_⟩
      rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c <;> simp [modPref, inl_not_mem_padBlock, (hcal b).symm, (hret b).symm, (hl _ b).symm] at h
    · obtain ⟨v, kind, s, g, hg, hspec⟩ := ih0 _ _ _ (hl _) (hl _) (fun _ => hl _)
        (fun v kind s => by have := hle v kind s; simp only [portCount] at this; omega) h
      refine ⟨v, kind, s, fun pv => .inr (.inl (g pv)), by simp [findPort, hg], ?_⟩
      rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
    · obtain ⟨v, kind, s, g, hg, hspec⟩ := ih1 _ _ _ (hl _) (hl _) (fun _ => hl _)
        (fun v kind s => by have := hle v kind s; simp only [portCount] at this; omega) h
      have h0none : findPort m0 v kind s = none := by
        rw [findPort_eq_none_iff]
        have h1pos : portCount m1 v kind s ≠ 0 := by
          intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hg; cases hg
        have := hle v kind s; simp only [portCount] at this; omega
      refine ⟨v, kind, s, fun pv => .inr (.inr (g pv)), by simp [findPort, h0none, hg], ?_⟩
      rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
  | forallVar v' s0 s1 body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j =>
        match j with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
          simp [modPref, inl_not_mem_padBlock, (hret b).symm, (hl _ b).symm] at h
      | _ => simp [modPref, inl_not_mem_padBlock, (hcal b).symm, (hl _ b).symm] at h
    · obtain ⟨v, kind, s, g, hg, hspec⟩ := ih _ _ _ (hl _) (hl _) (fun _ => hl _)
        (fun v kind s => by have := hle v kind s; simp only [portCount] at this; omega) h
      have hcnt : portCount body v kind s ≠ 0 := by
        intro h0; rw [← findPort_eq_none_iff] at h0; rw [h0] at hg; cases hg
      have hle' := hle v kind s; simp only [portCount] at hle'
      have hc0 : ¬(v' = v ∧ kind = .r0 ∧ s = s0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle'; omega
      have hc1 : ¬(v' = v ∧ kind = .r1 ∧ s = s1) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle'; omega
      have hc2 : ¬(v' = v ∧ kind = .f01 ∧ s = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle'; omega
      have hc3 : ¬(v' = v ∧ kind = .f10 ∧ s = 0) := by rintro ⟨rfl, rfl, rfl⟩; simp at hle'; omega
      refine ⟨v, kind, s, fun p => .inr (.inl (g p)), by simp [findPort, hc0, hc1, hc2, hc3, hg], ?_⟩
      rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr ⟨rfl, hb⟩
    · match i with
      | ⟨0, _⟩ =>
        dsimp only [modPref] at h
        refine ⟨v', .r0, s0, fun p => .inr (.inr (0, p)), by simp [findPort], ?_⟩
        rcases mem_portPref_bit (hl _) (hl _) (fun _ => hl _) h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact Or.inl ⟨rfl, hb⟩
        · exact Or.inr ⟨rfl, hb⟩
      | ⟨1, _⟩ =>
        dsimp only [modPref] at h
        refine ⟨v', .r1, s1, fun p => .inr (.inr (1, p)), by simp [findPort], ?_⟩
        rcases mem_portPref_bit (hl _) (hl _) (fun _ => hl _) h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact Or.inl ⟨rfl, hb⟩
        · exact Or.inr ⟨rfl, hb⟩
      | ⟨2, _⟩ =>
        dsimp only [modPref] at h
        refine ⟨v', .f01, 0, fun p => .inr (.inr (2, p)), by simp [findPort], ?_⟩
        rcases mem_portPref_bit (hl _) (hl _) (fun _ => hl _) h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact Or.inl ⟨rfl, hb⟩
        · exact Or.inr ⟨rfl, hb⟩
      | ⟨3, _⟩ =>
        dsimp only [modPref] at h
        refine ⟨v', .f10, 0, fun p => .inr (.inr (3, p)), by simp [findPort], ?_⟩
        rcases mem_portPref_bit (hl _) (hl _) (fun _ => hl _) h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · exact Or.inl ⟨rfl, hb⟩
        · exact Or.inr ⟨rfl, hb⟩

theorem bitPref_mid_mem {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    {idx : ℕ} (h2 : 2 ≤ idx) (hlt : idx < bitLen Φ v - 1) :
    (Sum.inl (CoreV.bit ⟨v, ⟨idx + 1, by omega⟩⟩) : QBFV Φ k) ∈ bitPref Φ k ⟨v, ⟨idx, by omega⟩⟩ ∧
    (Sum.inl (CoreV.bit ⟨v, ⟨idx - 1, by omega⟩⟩) : QBFV Φ k) ∈ bitPref Φ k ⟨v, ⟨idx, by omega⟩⟩ := by
  unfold bitPref; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  split_ifs <;> simp

theorem bitPref_symm_bit {Φ : QBF} {k : ℕ} {b1 b2 : BitV Φ}
    (h : Sum.inl (.bit b2) ∈ bitPref Φ k b1) :
    Sum.inl (.bit b1) ∈ bitPref Φ k b2 := by
  rcases b1 with ⟨v, ⟨idx, hlt⟩⟩
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  unfold bitPref at h; dsimp only at h
  by_cases h0 : idx = 0
  · subst h0; rw [dif_pos rfl] at h
    simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, portVertList_not_bit,
      or_false, false_or, Sum.inl.injEq, CoreV.bit.injEq] at h
    rcases h with rfl | rfl
    · unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; simp
    · unfold bitPref; dsimp only; rw [dif_neg (by omega), dif_pos rfl]; simp
  · rw [dif_neg h0] at h
    by_cases h1 : idx = 1
    · subst h1; rw [dif_pos rfl] at h
      simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, portVertList_not_bit,
        or_false, Sum.inl.injEq, CoreV.bit.injEq] at h
      rcases h with rfl | rfl
      · exact (bitPref_mid_mem v (idx := 2) (by omega) (by omega)).2
      · unfold bitPref; dsimp only; rw [dif_pos rfl]; simp
    · rw [dif_neg h1] at h
      by_cases hlast : idx = bitLen Φ v - 1
      · subst hlast; rw [dif_pos rfl] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, inl_not_mem_padBlock,
          portVertList_not_bit, or_false, false_or, Sum.inl.injEq, CoreV.bit.injEq] at h
        rcases h with rfl | rfl
        · have hm := (bitPref_mid_mem (Φ := Φ) (k := k) v (idx := bitLen Φ v - 2) (by omega) (by omega)).1
          convert hm using 4
        · unfold bitPref; dsimp only; rw [dif_pos rfl]; simp
      · rw [dif_neg hlast] at h
        have hmem : b2 = ⟨v, ⟨idx + 1, by omega⟩⟩ ∨ b2 = ⟨v, ⟨idx - 1, by omega⟩⟩ := by
          split_ifs at h <;>
            simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock,
              portVertList_not_bit, or_false, Sum.inl.injEq, CoreV.bit.injEq] at h <;>
            rcases h with rfl | rfl <;> simp
        rcases hmem with rfl | rfl
        · by_cases htop : idx + 1 = bitLen Φ v - 1
          · unfold bitPref; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos htop]
            have : idx = bitLen Φ v - 2 := by omega
            simp [this]
          · have hm := (bitPref_mid_mem (Φ := Φ) (k := k) v (idx := idx + 1) (by omega) (by omega)).2
            convert hm using 4
        · by_cases hbot : idx - 1 = 1
          · unfold bitPref; dsimp only
            rw [dif_neg (by omega), dif_pos hbot]
            have : idx = 2 := by omega
            simp [this]
          · have hm := (bitPref_mid_mem (Φ := Φ) (k := k) v (idx := idx - 1) (by omega) (by omega)).1
            convert hm using 4; exact Fin.ext (by dsimp; omega)

theorem bitPref_symm_mod {Φ : QBF} {k : ℕ} {b : BitV Φ} {m : ModV (compileProg Φ)}
    (h : Sum.inl (.mod m) ∈ bitPref Φ k b) :
    Sum.inl (.bit b) ∈ corePref Φ k (.mod m) := by
  rcases b with ⟨v, ⟨idx, hlt⟩⟩
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hmem_pvl : ∀ {kind : PortKind} {s : ℕ} {pv : PortV},
      Sum.inl (.mod m) ∈ portVertList Φ k v kind s pv →
      ∃ f, findPort (compileProg Φ) v kind s = some f ∧ m = f pv := by
    intro kind s pv hm
    unfold portVertList at hm
    cases hf : findPort (compileProg Φ) v kind s with
    | none => rw [hf] at hm; simp at hm
    | some f => rw [hf] at hm; simp at hm; exact ⟨f, rfl, hm⟩
  unfold bitPref at h; dsimp only at h
  by_cases h0 : idx = 0
  · subst h0; rw [dif_pos rfl] at h
    simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, or_false,
      Sum.inl.injEq, reduceCtorEq] at h
    rcases h with h1 | h2
    · obtain ⟨f, hf, rfl⟩ := hmem_pvl h1
      have := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) hf).1
      simpa [corePref, portTv, portTvNat] using this
    · obtain ⟨f, hf, rfl⟩ := hmem_pvl h2
      have := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) hf).2
      simpa [corePref, portTu, portTuNat] using this
  · rw [dif_neg h0] at h
    by_cases h1 : idx = 1
    · subst h1; rw [dif_pos rfl] at h
      simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, or_false, false_or,
        Sum.inl.injEq, reduceCtorEq] at h
      obtain ⟨f, hf, rfl⟩ := hmem_pvl h
      have := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) hf).2
      simpa [corePref, portTu, portTuNat] using this
    · rw [dif_neg h1] at h
      by_cases hlast : idx = bitLen Φ v - 1
      · subst hlast; rw [dif_pos rfl] at h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, inl_not_mem_padBlock,
          or_false, Sum.inl.injEq, reduceCtorEq] at h
        obtain ⟨f, hf, rfl⟩ := hmem_pvl h
        have hmem := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src))
          (.inl (.root .rr)) (fun w => .inl (.mod w)) hf).1
        have hidx : (4 * numReads Φ v + 5) % bitLen Φ v = bitLen Φ v - 1 := by
          have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa [corePref, portTv, portTvNat, hidx] using hmem
      · rw [dif_neg hlast] at h
        by_cases hge : 3 ≤ idx
        · rw [dif_pos hge] at h
          by_cases hs : (idx - 3) / 4 < numReads Φ v
          · rw [dif_pos hs] at h
            set pol := ((bitReads Φ v)[(idx - 3) / 4]'hs).pol
            set kind : PortKind := if pol = true then .r1 else .r0
            by_cases hc1 : (pol = false ∧ (idx - 3) % 4 = 0) ∨ (pol = true ∧ (idx - 3) % 4 = 1)
            · rw [if_pos hc1] at h
              simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, or_false,
                false_or, Sum.inl.injEq, reduceCtorEq] at h
              obtain ⟨f, hf, rfl⟩ := hmem_pvl h
              have hmem := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src))
                (.inl (.root .rr)) (fun w => .inl (.mod w)) hf).2
              have hidx : portTuNat kind ((idx - 3) / 4) % bitLen Φ v = idx := by
                have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
                rcases hc1 with ⟨hp, hm⟩ | ⟨hp, hm⟩
                · simp only [kind, hp, Bool.false_eq_true, ↓reduceIte, portTuNat]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                · simp only [kind, hp, ↓reduceIte, portTuNat]
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
              simpa [corePref, portTu, hidx] using hmem
            · rw [if_neg hc1] at h
              by_cases hc2 : (pol = false ∧ (idx - 3) % 4 = 1) ∨ (pol = true ∧ (idx - 3) % 4 = 2)
              · rw [if_pos hc2] at h
                simp only [List.mem_append, List.mem_singleton, inl_not_mem_padBlock, or_false,
                  false_or, Sum.inl.injEq, reduceCtorEq] at h
                obtain ⟨f, hf, rfl⟩ := hmem_pvl h
                have hmem := (mem_modPref_of_findPort (k := k) (compileProg Φ) (.inl (.root .src))
                  (.inl (.root .rr)) (fun w => .inl (.mod w)) hf).1
                have hidx : portTvNat (numReads Φ v) kind ((idx - 3) / 4) % bitLen Φ v = idx := by
                  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
                  rcases hc2 with ⟨hp, hm⟩ | ⟨hp, hm⟩
                  · simp only [kind, hp, Bool.false_eq_true, ↓reduceIte, portTvNat]
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · simp only [kind, hp, ↓reduceIte, portTvNat]
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                simpa [corePref, portTv, hidx] using hmem
              · rw [if_neg hc2] at h
                simp [inl_not_mem_padBlock] at h
          · rw [dif_neg hs] at h; simp [inl_not_mem_padBlock] at h
        · rw [dif_neg hge] at h; simp [inl_not_mem_padBlock] at h

theorem modPref_symm_bit {Φ : QBF} {k : ℕ} {m : ModV (compileProg Φ)} {b : BitV Φ}
    (h : Sum.inl (.bit b) ∈ corePref Φ k (.mod m)) :
    Sum.inl (.mod m) ∈ bitPref Φ k b := by
  obtain ⟨v, kind, s, f, hf, hspec⟩ := mem_modPref_bit (compileProg Φ)
    (.inl (.root .src)) (.inl (.root .rr)) (fun w => .inl (.mod w))
    (fun _ e => by cases e) (fun _ e => by cases e) (fun _ _ e => by cases e)
    (portCount_compileProg_le_one Φ) h
  have hbl : bitLen Φ v = 4 * numReads Φ v + 6 := rfl
  have hL : 6 ≤ bitLen Φ v := by omega
  have hbit_eq : ∀ {n : ℕ} (hn : n < bitLen Φ v),
      b = ⟨v, ⟨n % bitLen Φ v, Nat.mod_lt _ (by omega)⟩⟩ → b = ⟨v, ⟨n, hn⟩⟩ := by
    intro n hn hb; rw [hb]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hn)
  cases kind with
  | f01 =>
    have hs0 : s = 0 := findPort_compileProg_flip_slot Φ v .f01 (Or.inl rfl) s hf
    subst hs0
    rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · simp only [portTv, portTvNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only; rw [dif_pos rfl]; simp [portVertList, hf]
    · simp only [portTu, portTuNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_pos rfl]; simp [portVertList, hf]
  | f10 =>
    have hs0 : s = 0 := findPort_compileProg_flip_slot Φ v .f10 (Or.inr rfl) s hf
    subst hs0
    rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · simp only [portTv, portTvNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      have hb' := hbit_eq (by omega) hb
      have heq : bitLen Φ v - 1 = 4 * numReads Φ v + 5 := by omega
      rw [hb']; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; simp [portVertList, hf]
    · simp only [portTu, portTuNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only; rw [dif_pos rfl]; simp [portVertList, hf]
  | r0 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v false s hf
    rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · simp only [portTv, portTvNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 4 - 3 = 4 * s + 1 := by omega
      have hdiv : (4 * s + 1) / 4 = s := by omega
      have hmod : (4 * s + 1) % 4 = 1 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, Bool.false_eq_true, ↓reduceIte,
        false_and, true_and, or_false, and_self]
      simp [portVertList, hf]
    · simp only [portTu, portTuNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 3 - 3 = 4 * s := by omega
      have hdiv : (4 * s) / 4 = s := by omega
      have hmod : (4 * s) % 4 = 0 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, Bool.false_eq_true, ↓reduceIte,
        and_self, true_or]
      simp [portVertList, hf]
  | r1 =>
    obtain ⟨hs, hpol⟩ := findPort_compileProg_read_spec Φ v true s hf
    rcases hspec with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · simp only [portTv, portTvNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 5 - 3 = 4 * s + 2 := by omega
      have hdiv : (4 * s + 2) / 4 = s := by omega
      have hmod : (4 * s + 2) % 4 = 2 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, ↓reduceIte,
        Bool.true_eq_false, false_and, true_and, and_self, or_true]
      simp [portVertList, hf]
    · simp only [portTu, portTuNat, Sum.inl.injEq, CoreV.bit.injEq] at hb
      rw [hbit_eq (by omega) hb]; unfold bitPref; dsimp only
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hsub : 4 * s + 4 - 3 = 4 * s + 1 := by omega
      have hdiv : (4 * s + 1) / 4 = s := by omega
      have hmod : (4 * s + 1) % 4 = 1 := by omega
      rw [dif_pos (by omega)]
      simp only [hsub, hdiv, hmod, hpol, ↓reduceIte,
        and_self, or_true]
      simp [portVertList, hf]

theorem mem_iff_contains_inr {Φ : QBF} {k : ℕ} (l : List (QBFV Φ k)) (p : PadV k) :
    l.contains (.inr p) = true ↔ .inr p ∈ l := by
  have hbeq : ∀ x : QBFV Φ k, ((Sum.inr p : QBFV Φ k) == x) = true ↔ x = .inr p := by
    intro x; cases x with
    | inl _ => change false = true ↔ _; simp
    | inr q =>
      change (p == q) = true ↔ _
      rw [beq_iff_eq]
      exact ⟨fun e => congrArg Sum.inr e.symm, fun e => (Sum.inr.inj e).symm⟩
  rw [List.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨x, hx, hxp⟩; rw [(hbeq x).1 hxp] at hx; exact hx
  · intro h; exact ⟨.inr p, h, (hbeq _).2 rfl⟩

theorem qbfPref_symm (Φ : QBF) {k : ℕ} (_hk : 2 ≤ k) (u v : QBFV Φ k) :
    v ∈ qbfPref Φ k u → u ∈ qbfPref Φ k v := by
  intro h
  rcases u with cu | pu <;> rcases v with cv | pv

  · rcases cu with ru | mu | bu <;> rcases cv with rv | mv | bv
    · cases ru <;> simp [qbfPref, corePref, rootPref, inl_not_mem_padBlock] at h <;>
        (rcases h with rfl | rfl <;> simp [qbfPref, corePref, rootPref])
    · cases ru <;> simp [qbfPref, corePref, rootPref, inl_not_mem_padBlock] at h
      · subst h
        exact (mem_modPref_caller (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
          (fun w => .inl (.mod w)) (fun _ e => by cases e) (by simp) ⟨_, rfl⟩
          (fun _ e => by cases e) _).2 rfl
      · subst h
        exact (mem_modPref_ret (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
          (fun w => .inl (.mod w)) (fun _ e => by cases e) (by simp) ⟨_, rfl⟩
          (fun _ e => by cases e) _).2 rfl
    · cases ru <;> simp [qbfPref, corePref, rootPref, inl_not_mem_padBlock] at h
    · dsimp only [qbfPref, corePref] at h
      rcases mem_modPref_range (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) h ⟨_, rfl⟩ with e | e | ⟨_, e⟩ | ⟨_, e⟩
      · cases e
        have hmu : mu = ModV.ent (compileProg Φ) :=
          (mem_modPref_caller (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
            (fun w => .inl (.mod w)) (fun _ e => by cases e) (by simp) ⟨_, rfl⟩
            (fun _ e => by cases e) mu).1 h
        subst hmu; simp [qbfPref, corePref, rootPref]
      · cases e
        have hmu : mu = ModV.out (compileProg Φ) :=
          (mem_modPref_ret (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
            (fun w => .inl (.mod w)) (fun _ e => by cases e) (by simp) ⟨_, rfl⟩
            (fun _ e => by cases e) mu).1 h
        subst hmu; simp [qbfPref, corePref, rootPref]
      · cases e
      · cases e
    · exact modPref_symm_mod (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) (fun _ _ e => CoreV.mod.inj (Sum.inl.inj e))
        (fun _ e => by cases e) (fun _ e => by cases e) (fun _ => ⟨_, rfl⟩) h
    · exact modPref_symm_bit h
    · rcases bu with ⟨v, ⟨idx, hlt⟩⟩
      unfold qbfPref corePref bitPref at h; dsimp only at h
      split_ifs at h <;>
        simp [inl_not_mem_padBlock, show ∀ kind s pv, Sum.inl (CoreV.root rv) ∉ portVertList Φ k v kind s pv from
          fun kind s pv hm => by obtain ⟨_, hm⟩ := mem_portVertList_mod hm; cases hm] at h
    · exact bitPref_symm_mod h
    · exact bitPref_symm_bit h
  · simp only [qbfPref, List.mem_cons, List.mem_map, List.mem_filter]
    exact Or.inr ⟨cu, ⟨mem_allCoreVerts Φ cu, (mem_iff_contains_inr _ pv).2 h⟩, rfl⟩
  · simp only [qbfPref, List.mem_cons, List.mem_map, List.mem_filter] at h
    rcases h with h | ⟨c, ⟨_, hc⟩, heq⟩
    · cases h
    · cases heq; exact (mem_iff_contains_inr _ pu).1 hc
  · simp only [qbfPref, List.mem_cons, List.mem_map] at h ⊢
    rcases h with h | ⟨_, _, h⟩
    · cases h; exact Or.inl (by exact congrArg Sum.inr (padMate_involutive pu).symm)
    · cases h

/-- Acceptability graph for `(Φ, k)`. -/
def qbfGraph (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (QBFV Φ k) :=
  listGraph (qbfPref Φ k) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)

instance (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : DecidableRel (qbfGraph Φ hk).Adj :=
  listGraphDecidable (qbfPref Φ k) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)

/-- Strict preference profile for `(Φ, k)`. -/
def qbfProfile (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (qbfGraph Φ hk) :=
  listProfile (qbfPref Φ k) (qbfPref_nodup Φ hk) (qbfPref_irrefl Φ hk) (qbfPref_symm Φ hk)

theorem sinkRest_mem {Φ : QBF} {k : ℕ} (entry : QBFV Φ k) (lift : SinkV → QBFV Φ k)
    (s : SinkV) : lift (sinkRest s) ∈ sinkPref Φ k entry lift s := by
  cases s <;> simp [sinkRest, sinkPref]

theorem portRest_mem {Φ : QBF} {k : ℕ} (caller ret tv tu : QBFV Φ k)
    (lift : PortV → QBFV Φ k) (pv : PortV) :
    lift (portRest pv) ∈ portPref Φ k caller ret tv tu lift pv := by
  cases pv <;> simp [portRest, portPref, sinkRest_mem]

theorem modRest_mem {Φ : QBF} {k : ℕ} (M : Prog Φ.qprefix.length)
    (caller ret : QBFV Φ k) (lift : ModV M → QBFV Φ k) (u : ModV M) :
    lift (modRest M u) ∈ modPref Φ k M caller ret lift u := by
  induction M generalizing caller ret with
  | noop => cases u <;> simp [modRest, modPref]
  | fail => cases u <;> simp [modRest, modPref, sinkRest_mem]
  | port _ _ _ => exact portRest_mem _ _ _ _ lift u
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with s | (z | z)
    · cases s <;> simp [modRest, modPref]
    · exact ih0 _ _ _ z
    · exact ih1 _ _ _ z
  | choice m0 m1 ih0 ih1 =>
    rcases u with c | (z | z)
    · cases c <;> simp [modRest, modPref]
    · exact ih0 _ _ _ z
    · exact ih1 _ _ _ z
  | forallVar _ _ _ body ih =>
    rcases u with f | (z | ⟨i, pv⟩)
    · cases f with
      | p j => fin_cases j <;> simp [modRest, modPref]
      | m j => fin_cases j <;> simp [modRest, modPref]
      | _ => simp [modRest, modPref]
    · exact ih _ _ _ z
    · match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only [modRest, modPref]; exact portRest_mem _ _ _ _ _ pv

theorem bitMatch0_mem {Φ : QBF} {k : ℕ} (v : Fin Φ.qprefix.length)
    (idx : Fin (bitLen Φ v)) :
    Sum.inl (.bit ⟨v, bitMatch0 Φ v idx⟩) ∈ bitPref Φ k ⟨v, idx⟩ := by
  have hL : 6 ≤ bitLen Φ v := by simp [bitLen]
  have hLeven : bitLen Φ v % 2 = 0 := by simp [bitLen]; omega
  rcases idx with ⟨i, hlt⟩
  by_cases h0 : i = 0
  · subst h0; simp only [bitMatch0, ↓reduceDIte]; unfold bitPref; dsimp only; rw [dif_pos rfl]; simp
  by_cases hl : i = bitLen Φ v - 1
  · subst hl; simp only [bitMatch0, h0, ↓reduceDIte]
    unfold bitPref; dsimp only; rw [dif_neg h0, dif_neg (by omega), dif_pos rfl]; simp
  by_cases h1 : i = 1
  · subst h1; simp only [bitMatch0, h0, hl, ↓reduceDIte, show (1 : ℕ) % 2 = 1 by decide]
    unfold bitPref; dsimp only; rw [dif_neg h0, dif_pos rfl]; simp
  by_cases ho : i % 2 = 1
  · simp only [bitMatch0, h0, hl, ho, ↓reduceDIte]
    exact (bitPref_mid_mem v (idx := i) (by omega) (by omega)).1
  · simp only [bitMatch0, h0, hl, ho, ↓reduceDIte]
    exact (bitPref_mid_mem v (idx := i) (by omega) (by omega)).2

/-- The starting matching `qbfStart Φ k` is acceptable in `qbfGraph Φ hk`. -/
theorem qbfStart_isAcceptable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (qbfGraph Φ hk) (qbfStart Φ k) := by
  intro u
  by_cases hfix : (qbfStart Φ k).val u = u
  · exact Or.inl hfix
  · right
    change qbfStartFun Φ k u ∈ qbfPref Φ k u
    rcases u with (r | m | ⟨v, idx⟩) | p
    · cases r with
      | src => exact absurd rfl hfix
      | _ => simp [qbfStartFun, qbfPref, corePref, rootPref]
    · exact modRest_mem (compileProg Φ) (.inl (.root .src)) (.inl (.root .rr))
        (fun w => .inl (.mod w)) m
    · exact bitMatch0_mem v idx
    · simp [qbfStartFun, qbfPref]

theorem card_modV_compileClause_le (Φ : QBF) (c j : ℕ)
    (cl : List (Fin Φ.qprefix.length × Bool)) :
    Fintype.card (ModV (compileClause Φ c j cl)) ≤ 22 * cl.length + 8 := by
  induction cl generalizing j with
  | nil =>
    change Fintype.card FailV ≤ 8
    have : Fintype.card FailV = 8 := by decide
    omega
  | cons lit rest ih =>
    rcases lit with ⟨v, pol⟩
    cases rest with
    | nil =>
      change Fintype.card PortV ≤ 22 * 1 + 8
      have : Fintype.card PortV = 18 := by decide
      omega
    | cons lit2 rest2 =>
      have hcard : Fintype.card (ModV (compileClause Φ c j ((v, pol) :: lit2 :: rest2))) =
          Fintype.card ChoiceV + (Fintype.card PortV +
            Fintype.card (ModV (compileClause Φ c (j + 1) (lit2 :: rest2)))) := by
        simp only [compileClause, ModV, Fintype.card_sum]
      have hch : Fintype.card ChoiceV = 4 := by decide
      have hpt : Fintype.card PortV = 18 := by decide
      have hih := ih (j + 1)
      simp only [List.length_cons] at hih ⊢
      omega

theorem card_modV_compileClauses_le (Φ : QBF) (c : ℕ)
    (cls : List (List (Fin Φ.qprefix.length × Bool))) :
    Fintype.card (ModV (compileClauses Φ c cls)) ≤
      22 * (cls.map List.length).sum + 14 * cls.length + 2 := by
  induction cls generalizing c with
  | nil =>
    change Fintype.card NoopV ≤ 2
    have : Fintype.card NoopV = 2 := by decide
    omega
  | cons cl rest ih =>
    cases rest with
    | nil =>
      have h1 := card_modV_compileClause_le Φ c 0 cl
      simp only [compileClauses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil] at ⊢
      omega
    | cons cl2 rest2 =>
      have hcard : Fintype.card (ModV (compileClauses Φ c (cl :: cl2 :: rest2))) =
          Fintype.card SeqV + (Fintype.card (ModV (compileClause Φ c 0 cl)) +
            Fintype.card (ModV (compileClauses Φ (c + 1) (cl2 :: rest2)))) := by
        simp only [compileClauses, ModV, Fintype.card_sum]
      have hsq : Fintype.card SeqV = 6 := by decide
      have h1 := card_modV_compileClause_le Φ c 0 cl
      have h2 := ih (c + 1)
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
      omega

theorem card_modV_compileSuffix_le (Φ : QBF) (r : ℕ) (hr : r ≤ Φ.qprefix.length) :
    Fintype.card (ModV (compileSuffix Φ r hr)) ≤
      90 * r + 22 * Φ.litCount + 14 * Φ.clauses.length + 2 := by
  induction r with
  | zero =>
    simpa [compileSuffix, QBF.litCount] using card_modV_compileClauses_le Φ 0 Φ.clauses
  | succ r ih =>
    have hih := ih (by omega)
    unfold compileSuffix
    dsimp only
    split <;> dsimp only
    · have hcard : Fintype.card (ModV (.forallVar ⟨Φ.qprefix.length - (r + 1), by omega⟩ 0 1
          (compileSuffix Φ r (by omega)))) =
          Fintype.card ForallV + (Fintype.card (ModV (compileSuffix Φ r (by omega))) +
            Fintype.card (Fin 4 × PortV)) := by
        simp only [ModV, Fintype.card_sum]
      have hfa : Fintype.card ForallV = 18 := by decide
      have hfp : Fintype.card (Fin 4 × PortV) = 72 := by decide
      omega
    · have hcard : Fintype.card (ModV (Prog.seq2 (Prog.choice Prog.noop
          (Prog.port ⟨Φ.qprefix.length - (r + 1), by omega⟩ PortKind.f01 0))
          (Prog.seq2 (compileSuffix Φ r (by omega))
            (Prog.port ⟨Φ.qprefix.length - (r + 1), by omega⟩ PortKind.f10 0)))) =
          Fintype.card SeqV + ((Fintype.card ChoiceV + (Fintype.card NoopV + Fintype.card PortV)) +
            (Fintype.card SeqV + (Fintype.card (ModV (compileSuffix Φ r (by omega))) +
              Fintype.card PortV))) := by
        simp only [ModV, Fintype.card_sum]
      have hsq : Fintype.card SeqV = 6 := by decide
      have hch : Fintype.card ChoiceV = 4 := by decide
      have hno : Fintype.card NoopV = 2 := by decide
      have hpt : Fintype.card PortV = 18 := by decide
      omega

theorem sum_filterMap_eq_length {α β : Type*} {n : ℕ}
    (l : List α) (f : α → Fin n) (g : α → β) :
    ∑ v : Fin n, (l.filterMap fun x => if f x = v then some (g x) else none).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hstep : ∀ v : Fin n,
        ((x :: xs).filterMap fun y => if f y = v then some (g y) else none).length =
        (if f x = v then 1 else 0) +
        (xs.filterMap fun y => if f y = v then some (g y) else none).length := by
      intro v; simp only [List.filterMap_cons]; split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq, Nat.add_comm]

theorem sum_list_sum_map {α : Type*} {n : ℕ} (l : List α) (h : α → Fin n → ℕ) :
    ∑ v : Fin n, (l.map fun a => h a v).sum = (l.map fun a => ∑ v : Fin n, h a v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

theorem map_finRange_eq_map {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun i => f l[i.val]) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

theorem sum_numReads_le (Φ : QBF) :
    ∑ v : Fin Φ.qprefix.length, numReads Φ v ≤ 2 * Φ.qprefix.length + Φ.litCount := by
  let clauseSum : Fin Φ.qprefix.length → ℕ := fun v =>
    ((List.finRange Φ.clauses.length).map fun a =>
      ((List.finRange Φ.clauses[a.val].length).filterMap fun j =>
        if Φ.clauses[a.val][j.val].1 = v then
          some (ReadLoc.clauseLit a.val j.val Φ.clauses[a.val][j.val].2)
        else none).length).sum
  have hle : ∀ v : Fin Φ.qprefix.length, numReads Φ v ≤ 2 + clauseSum v := by
    intro v; unfold numReads bitReads
    cases Φ.qprefix[v.val]
    · simp [clauseSum]; omega
    · simp [clauseSum]
  have hcsum : ∑ v : Fin Φ.qprefix.length, clauseSum v = Φ.litCount := by
    simp only [clauseSum, sum_list_sum_map]
    have hinner : ∀ a : Fin Φ.clauses.length,
        ∑ v : Fin Φ.qprefix.length,
          ((List.finRange Φ.clauses[a.val].length).filterMap fun j =>
            if Φ.clauses[a.val][j.val].1 = v then
              some (ReadLoc.clauseLit a.val j.val Φ.clauses[a.val][j.val].2)
            else none).length = Φ.clauses[a.val].length := by
      intro a
      simpa using sum_filterMap_eq_length (List.finRange Φ.clauses[a.val].length)
        (fun j => Φ.clauses[a.val][j.val].1)
        (fun j => ReadLoc.clauseLit a.val j.val Φ.clauses[a.val][j.val].2)
    simp_rw [hinner]
    rw [map_finRange_eq_map Φ.clauses List.length]
    rfl
  calc ∑ v : Fin Φ.qprefix.length, numReads Φ v
      ≤ ∑ v : Fin Φ.qprefix.length, (2 + clauseSum v) :=
        Finset.sum_le_sum fun v _ => hle v
    _ = ∑ _v : Fin Φ.qprefix.length, 2 + ∑ v : Fin Φ.qprefix.length, clauseSum v :=
        Finset.sum_add_distrib
    _ = 2 * Φ.qprefix.length + Φ.litCount := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, hcsum]

/-- Linear vertex count bound: `|QBFV Φ k| ≤ 104 * Φ.size + 4 * k`. -/
theorem card_QBFV_le (Φ : QBF) (k : ℕ) :
    Fintype.card (QBFV Φ k) ≤ 104 * Φ.size + 4 * k := by
  have hqbf : Fintype.card (QBFV Φ k) = Fintype.card (CoreV Φ) + Fintype.card (PadV k) :=
    Fintype.card_sum
  have hpad : Fintype.card (PadV k) = 4 * (k - 1) := by
    simp [PadV, Fintype.card_prod]
  have hcore : Fintype.card (CoreV Φ) =
      Fintype.card RootV + (Fintype.card (ModV (compileProg Φ)) + Fintype.card (BitV Φ)) := by
    let e : CoreV Φ ≃ RootV ⊕ ModV (compileProg Φ) ⊕ BitV Φ :=
      { toFun := fun | .root r => .inl r | .mod m => .inr (.inl m) | .bit b => .inr (.inr b)
        invFun := fun | .inl r => .root r | .inr (.inl m) => .mod m | .inr (.inr b) => .bit b
        left_inv := fun u => by cases u <;> rfl
        right_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
  have hroot : Fintype.card RootV = 5 := by decide
  have hmod : Fintype.card (ModV (compileProg Φ)) ≤
      90 * Φ.qprefix.length + 22 * Φ.litCount + 14 * Φ.clauses.length + 2 :=
    card_modV_compileSuffix_le Φ Φ.qprefix.length le_rfl
  have hbit : Fintype.card (BitV Φ) = 4 * (∑ v : Fin Φ.qprefix.length, numReads Φ v) +
      6 * Φ.qprefix.length := by
    have h1 : Fintype.card (BitV Φ) = ∑ v : Fin Φ.qprefix.length, bitLen Φ v := by
      simp [BitV, Fintype.card_sigma]
    rw [h1]
    simp only [bitLen, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hreads := sum_numReads_le Φ
  have hsize : Φ.size = Φ.qprefix.length + Φ.clauses.length + Φ.litCount + 1 := rfl
  omega

end Roommates.Convergence.ReachQBF
