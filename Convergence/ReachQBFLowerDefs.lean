import Convergence.ReachQBFLowerHT

/-!
Degree-`(2k + 1)` PSPACE reduction for given-start `k`-stable reachability (`k ≥ 2`):
Compiled program, structured vertex types, `HTGraph` wiring, initial matching, and size bound.
-/

namespace Roommates.Convergence.ReachQBFLower

open Roommates
open Roommates.Complexity
open Roommates.Convergence
open Roommates.Convergence.ReachQBF

/-! ### Section 1: Program compiler and relational semantics -/

/-- Read-port descriptor attached to a bit register in the degree-`(2k + 1)` reduction. -/
inductive LowerReadLoc where
  | forallR (pol : Bool)
  | existR0
  | clauseLit (c j : ℕ) (pol : Bool)
  deriving DecidableEq, Repr

/-- Polarity tested by a `LowerReadLoc`. -/
def LowerReadLoc.pol : LowerReadLoc → Bool
  | .forallR p => p
  | .existR0 => false
  | .clauseLit _ _ p => p

/-- Ordered list of all read ports on variable `v` in `lowerCompileProg Φ`. -/
def lowerBitReads (Φ : QBF) (v : Fin Φ.qprefix.length) : List LowerReadLoc :=
  (match Φ.qprefix[v.val] with
   | .all => [.forallR false, .forallR true]
   | .ex => [.existR0]) ++
  ((List.finRange Φ.clauses.length).flatMap fun c =>
    (List.finRange (Φ.clauses[c.val]).length).filterMap fun j =>
      if (Φ.clauses[c.val][j.val]).1 == v then
        some (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2)
      else none)

/-- Number of read ports on variable `v`. -/
def lowerNumReads (Φ : QBF) (v : Fin Φ.qprefix.length) : ℕ :=
  (lowerBitReads Φ v).length

/-- Cycle length `L_v = 4 * r_v + 6` of bit register `v`. -/
def lowerBitLen (Φ : QBF) (v : Fin Φ.qprefix.length) : ℕ :=
  4 * lowerNumReads Φ v + 6

/-- Compile a single clause starting at literal index `j`. -/
def lowerCompileClause (Φ : QBF) (c j : ℕ) :
    List (Fin Φ.qprefix.length × Bool) → Prog Φ.qprefix.length
  | [] => .fail
  | [(v, pol)] =>
      .port v (if pol then .r1 else .r0) ((lowerBitReads Φ v).idxOf (.clauseLit c j pol))
  | (v, pol) :: rest =>
      .choice (.port v (if pol then .r1 else .r0) ((lowerBitReads Φ v).idxOf (.clauseLit c j pol)))
              (lowerCompileClause Φ c (j + 1) rest)

/-- Compile a clause list starting at clause index `c`. -/
def lowerCompileClauses (Φ : QBF) (c : ℕ) :
    List (List (Fin Φ.qprefix.length × Bool)) → Prog Φ.qprefix.length
  | [] => .noop
  | [cl] => lowerCompileClause Φ c 0 cl
  | cl :: rest => .seq2 (lowerCompileClause Φ c 0 cl) (lowerCompileClauses Φ (c + 1) rest)

/-- Compile the last `rem` quantifier levels of `Φ`. -/
def lowerCompileSuffix (Φ : QBF) : (rem : ℕ) → rem ≤ Φ.qprefix.length → Prog Φ.qprefix.length
  | 0, _ => lowerCompileClauses Φ 0 Φ.clauses
  | r + 1, hr =>
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      let nxt := lowerCompileSuffix Φ r (by omega)
      match Φ.qprefix[v.val] with
      | .all => .forallVar v 0 1 nxt
      | .ex =>
          .seq2 (.choice .noop (.port v .f01 0))
                (.seq2 nxt (.choice (.port v .r0 0) (.port v .f10 0)))

/-- Top-level compiled program for `Φ`. -/
def lowerCompileProg (Φ : QBF) : Prog Φ.qprefix.length :=
  lowerCompileSuffix Φ Φ.qprefix.length le_rfl

/-- Relational semantics of `Prog n` matching the degree-`(2k + 1)` bit ring
(`f01` sets to `true`, `f10` strictly flips `true → false`). -/
def LowerModSound {n : ℕ} : Prog n → (Fin n → Bool) → (Fin n → Bool) → Prop
  | .noop, a, a' => a' = a
  | .fail, _, _ => False
  | .port v .r0 _, a, a' => a v = false ∧ a' = a
  | .port v .r1 _, a, a' => a v = true ∧ a' = a
  | .port v .f01 _, a, a' => a' = Function.update a v true
  | .port v .f10 _, a, a' => a v = true ∧ a' = Function.update a v false
  | .seq2 m0 m1, a, a' => ∃ a1, LowerModSound m0 a a1 ∧ LowerModSound m1 a1 a'
  | .choice m0 m1, a, a' => LowerModSound m0 a a' ∨ LowerModSound m1 a a'
  | .forallVar v _ _ body, a, a' =>
      ∃ a1 a3, LowerModSound body a a1 ∧ a1 v = false ∧
        LowerModSound body (Function.update a1 v true) a3 ∧ a3 v = true ∧
        a' = Function.update a3 v false

theorem lowerModSound_clause {Φ : QBF} {c j : ℕ} {cl : List (Fin Φ.qprefix.length × Bool)}
    {a a' : Fin Φ.qprefix.length → Bool} :
    LowerModSound (lowerCompileClause Φ c j cl) a a' ↔ evalClause a cl = true ∧ a' = a := by
  induction cl generalizing j with
  | nil => simp [lowerCompileClause, LowerModSound, evalClause]
  | cons lit rest ih =>
    rcases lit with ⟨v, pol⟩
    cases rest with
    | nil =>
      cases pol <;> simp [lowerCompileClause, LowerModSound, evalClause]
    | cons lit2 rest2 =>
      simp only [lowerCompileClause, LowerModSound, ih, evalClause, List.any_cons, Bool.or_eq_true]
      cases pol <;> simp [LowerModSound] <;> tauto

theorem lowerModSound_clauses {Φ : QBF} {c : ℕ} {cls : List (List (Fin Φ.qprefix.length × Bool))}
    {a a' : Fin Φ.qprefix.length → Bool} :
    LowerModSound (lowerCompileClauses Φ c cls) a a' ↔ evalMatrix a cls = true ∧ a' = a := by
  induction cls generalizing c a with
  | nil => simp [lowerCompileClauses, LowerModSound, evalMatrix]
  | cons cl rest ih =>
    cases rest with
    | nil =>
      simpa [lowerCompileClauses, evalMatrix] using (lowerModSound_clause (Φ := Φ) (c := c) (j := 0))
    | cons cl2 rest2 =>
      simp only [lowerCompileClauses, LowerModSound, lowerModSound_clause, ih,
        evalMatrix, List.all_cons, Bool.and_eq_true]
      constructor
      · rintro ⟨a1, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩; exact ⟨⟨h1, h2⟩, rfl⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨_, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩

/-- Direct suffix evaluator matching `lowerCompileSuffix`. -/
def lowerEvalSuffix (Φ : QBF) : (rem : ℕ) → rem ≤ Φ.qprefix.length → (Fin Φ.qprefix.length → Bool) → Bool
  | 0, _, a => evalMatrix a Φ.clauses
  | r + 1, hr, a =>
      let v : Fin Φ.qprefix.length := ⟨Φ.qprefix.length - (r + 1), by omega⟩
      match Φ.qprefix[v.val] with
      | .all => lowerEvalSuffix Φ r (by omega) (Function.update a v false) &&
                lowerEvalSuffix Φ r (by omega) (Function.update a v true)
      | .ex  => lowerEvalSuffix Φ r (by omega) (Function.update a v false) ||
                lowerEvalSuffix Φ r (by omega) (Function.update a v true)

private theorem lowerModSound_compileSuffix (Φ : QBF) (rem : ℕ) (hr : rem ≤ Φ.qprefix.length)
    (a a' : Fin Φ.qprefix.length → Bool)
    (hzero : ∀ i : Fin Φ.qprefix.length, Φ.qprefix.length - rem ≤ i.val → a i = false) :
    LowerModSound (lowerCompileSuffix Φ rem hr) a a' ↔
      a' = a ∧ lowerEvalSuffix Φ rem hr a = true := by
  induction rem generalizing a a' with
  | zero =>
    simp only [lowerCompileSuffix, lowerModSound_clauses, lowerEvalSuffix]
    exact and_comm
  | succ r ih =>
    let idx := Φ.qprefix.length - (r + 1)
    let v : Fin Φ.qprefix.length := ⟨idx, by omega⟩
    have hav : a v = false := hzero v (by simp [v, idx])
    have hupd0 : Function.update a v false = a := by
      ext i; by_cases h : i = v
      · subst h; simp [hav]
      · simp [Function.update_of_ne h]
    have hupd_back : Function.update (Function.update a v true) v false = a := by
      ext i; by_cases h : i = v
      · subst h; simp [hav]
      · simp [Function.update_of_ne h]
    have hzero_r : ∀ b : Bool, ∀ i : Fin Φ.qprefix.length,
        Φ.qprefix.length - r ≤ i.val → Function.update a v b i = false := by
      intro b i hi
      have hne : i ≠ v := by intro h; subst h; simp [v, idx] at hi; omega
      rw [Function.update_of_ne hne]
      exact hzero i (by omega)
    unfold lowerCompileSuffix lowerEvalSuffix
    dsimp only
    change LowerModSound (match Φ.qprefix[idx] with
      | .all => .forallVar v 0 1 (lowerCompileSuffix Φ r (by omega))
      | .ex => .seq2 (.choice .noop (.port v .f01 0))
          (.seq2 (lowerCompileSuffix Φ r (by omega)) (.choice (.port v .r0 0) (.port v .f10 0)))) a a' ↔
      a' = a ∧ (match Φ.qprefix[idx] with
      | .all => lowerEvalSuffix Φ r (by omega) (Function.update a v false) &&
                lowerEvalSuffix Φ r (by omega) (Function.update a v true)
      | .ex => lowerEvalSuffix Φ r (by omega) (Function.update a v false) ||
                lowerEvalSuffix Φ r (by omega) (Function.update a v true)) = true
    cases Φ.qprefix[idx] with
    | all =>
      simp only [LowerModSound, Bool.and_eq_true, hupd0]
      constructor
      · rintro ⟨a1, a3, h1, _, h3, _, rfl⟩
        rw [ih (by omega) a a1 (fun i hi => hzero i (by omega))] at h1
        rcases h1 with ⟨ha1, he0⟩; rw [ha1] at h3
        rw [ih (by omega) (Function.update a v true) a3 (hzero_r true)] at h3
        rcases h3 with ⟨ha3, he1⟩; rw [ha3]
        exact ⟨hupd_back, he0, he1⟩
      · rintro ⟨hEq, he0, he1⟩
        rw [hEq]
        refine ⟨a, Function.update a v true, ?_, hav, ?_, Function.update_self v true a, hupd_back.symm⟩
        · exact (ih (by omega) a a (fun i hi => hzero i (by omega))).mpr ⟨rfl, he0⟩
        · exact (ih (by omega) (Function.update a v true) (Function.update a v true) (hzero_r true)).mpr ⟨rfl, he1⟩
    | ex =>
      simp only [LowerModSound, Bool.or_eq_true, hupd0]
      constructor
      · rintro ⟨a1, h1, a2, hmid, h2⟩
        rcases h1 with ha1 | ha1 <;> rw [ha1] at hmid
        · rw [ih (by omega) a a2 (fun i hi => hzero i (by omega))] at hmid
          rcases hmid with ⟨h2eq, he0⟩; rw [h2eq] at h2
          rcases h2 with ⟨_, hEq⟩ | ⟨hv2, _⟩
          · exact ⟨hEq, Or.inl he0⟩
          · simp [hav] at hv2
        · rw [ih (by omega) (Function.update a v true) a2 (hzero_r true)] at hmid
          rcases hmid with ⟨h2eq, he1⟩; rw [h2eq] at h2
          rcases h2 with ⟨hv2, _⟩ | ⟨_, hEq⟩
          · simp at hv2
          · exact ⟨hEq.trans hupd_back, Or.inr he1⟩
      · rintro ⟨hEq, he0 | he1⟩
        · rw [hEq]
          refine ⟨a, Or.inl rfl, a, ?_, Or.inl ⟨hav, rfl⟩⟩
          exact (ih (by omega) a a (fun i hi => hzero i (by omega))).mpr ⟨rfl, he0⟩
        · rw [hEq]
          refine ⟨Function.update a v true, Or.inr rfl, Function.update a v true, ?_,
            Or.inr ⟨Function.update_self v true a, hupd_back.symm⟩⟩
          exact (ih (by omega) (Function.update a v true) (Function.update a v true) (hzero_r true)).mpr ⟨rfl, he1⟩

private theorem evalPrefix_eq_lowerEvalSuffix_aux
    (Φ : QBF) (rem : ℕ) (hr : rem ≤ Φ.qprefix.length)
    (qs : List Quant) (hqs : qs = Φ.qprefix.drop (Φ.qprefix.length - rem))
    (a : Fin Φ.qprefix.length → Bool) :
    lowerEvalSuffix Φ rem hr a =
      evalPrefix qs (fun b => evalMatrix
        (fun i => if h : i.val < Φ.qprefix.length - rem then a i
          else b ⟨i.val - (Φ.qprefix.length - rem), by
            have := i.isLt; rw [hqs, List.length_drop]; omega⟩)
        Φ.clauses) := by
  induction rem generalizing qs a with
  | zero =>
    have hnil : qs = [] := by simp [hqs]
    subst hnil
    simp only [lowerEvalSuffix, evalPrefix]
    congr 1; ext i; simp [i.isLt]
  | succ r ih =>
    let idx := Φ.qprefix.length - (r + 1)
    let v : Fin Φ.qprefix.length := ⟨idx, by omega⟩
    have hidx_lt : idx < Φ.qprefix.length := by omega
    have hidx_succ : idx + 1 = Φ.qprefix.length - r := by omega
    have hcons : qs = Φ.qprefix[idx] :: Φ.qprefix.drop (Φ.qprefix.length - r) := by
      rw [hqs, List.drop_eq_getElem_cons hidx_lt, hidx_succ]
    subst hcons
    have hstep : ∀ (b : Bool),
        lowerEvalSuffix Φ r (by omega) (Function.update a v b) =
        evalPrefix (Φ.qprefix.drop (Φ.qprefix.length - r))
          (fun rest => evalMatrix
            (fun i => if h : i.val < idx then a i
              else (Fin.cases (motive := fun _ => Bool) b rest)
                ⟨i.val - idx, by have := i.isLt; simp [List.length_drop]; omega⟩)
            Φ.clauses) := by
      intro b
      rw [ih (by omega) _ rfl (Function.update a v b)]
      congr 1; funext rest; congr 1; ext i
      by_cases h1 : i.val < idx
      · have h2 : i.val < Φ.qprefix.length - r := by omega
        have hne : i ≠ v := by intro h; subst h; simp [v] at h1
        simp [h1, h2, Function.update_of_ne hne]
      · by_cases h2 : i.val = idx
        · have hiv : i = v := Fin.ext h2
          have h3 : i.val < Φ.qprefix.length - r := by omega
          have h0 : (⟨i.val - idx, by have := i.isLt; simp [List.length_drop]; omega⟩ :
              Fin ((Φ.qprefix.drop (Φ.qprefix.length - r)).length + 1)) = 0 := by
            ext; simp [h2]
          rw [dif_pos h3, dif_neg h1, h0, Fin.cases_zero, hiv, Function.update_self]
        · have h3 : ¬ (i.val < Φ.qprefix.length - r) := by omega
          have hs : (⟨i.val - idx, by have := i.isLt; simp [List.length_drop]; omega⟩ :
              Fin ((Φ.qprefix.drop (Φ.qprefix.length - r)).length + 1)) =
            Fin.succ ⟨i.val - (Φ.qprefix.length - r), by have := i.isLt; simp [List.length_drop]; omega⟩ := by
            ext; simp [idx]; omega
          rw [dif_neg h3, dif_neg h1, hs, Fin.cases_succ]
    unfold lowerEvalSuffix; dsimp only
    have heq_rhs : ∀ q : Quant,
        (match q with
         | .all => lowerEvalSuffix Φ r (by omega) (Function.update a v false) &&
                   lowerEvalSuffix Φ r (by omega) (Function.update a v true)
         | .ex => lowerEvalSuffix Φ r (by omega) (Function.update a v false) ||
                  lowerEvalSuffix Φ r (by omega) (Function.update a v true)) =
        evalPrefix (q :: Φ.qprefix.drop (Φ.qprefix.length - r))
          (fun b => evalMatrix
            (fun i => if h : i.val < idx then a i
              else b ⟨i.val - idx, by have := i.isLt; simp [List.length_drop]; omega⟩)
            Φ.clauses) := by
      intro q; cases q <;> simp only [evalPrefix, hstep false, hstep true]
    exact heq_rhs Φ.qprefix[idx]

/-- Main semantic equivalence for `lowerCompileProg Φ`. -/
theorem lowerModSound_compileProg_iff (Φ : QBF) :
    (∃ a', LowerModSound (lowerCompileProg Φ) (fun _ => false) a') ↔ Φ.eval = true := by
  unfold lowerCompileProg QBF.eval
  have hev : lowerEvalSuffix Φ Φ.qprefix.length le_rfl (fun _ => false) =
      evalPrefix Φ.qprefix (fun b => evalMatrix b Φ.clauses) := by
    have h := evalPrefix_eq_lowerEvalSuffix_aux Φ Φ.qprefix.length le_rfl Φ.qprefix
      (by simp) (fun _ => false)
    rw [h]
    congr 1; funext b; congr 1; ext i; simp
  constructor
  · rintro ⟨a', h⟩
    rw [lowerModSound_compileSuffix Φ Φ.qprefix.length le_rfl (fun _ => false) a' (fun _ _ => rfl)] at h
    exact hev ▸ h.2
  · intro he
    refine ⟨fun _ => false, ?_⟩
    rw [lowerModSound_compileSuffix Φ Φ.qprefix.length le_rfl (fun _ => false) (fun _ => false) (fun _ _ => rfl)]
    exact ⟨rfl, hev.symm ▸ he⟩

/-! ### Section 2: Structured vertex types and `Fintype` instances -/

/-- Root gadget vertices (3): initial single `src`, exit gate `fin`, goal single `fin0`. -/
inductive LowerRootV where
  | src | fin | fin0
  deriving DecidableEq, Repr

instance : Fintype LowerRootV :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun | ⟨0, _⟩ => .src | ⟨1, _⟩ => .fin | ⟨2, _⟩ => .fin0
      invFun := fun | .src => 0 | .fin => 1 | .fin0 => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The 30 logic vertices of the degree-`(2k + 1)` `Call(M)` gadget. -/
inductive CallLogicV where
  | A | x0 | O | o0
  | g | g_hi | b | b_hi
  | b_r | b_r1 | b_r2 | b_r3
  | q0 | q1 | t0 | t1
  | e0 | e1 | e2 | E
  | r0 | r1
  | b_m0 | b_m1 | s0 | s1
  | u0 | u1 | s2 | B
  deriving DecidableEq, Repr

def CallLogicV.ofFin : Fin 30 → CallLogicV
  | ⟨0, _⟩ => .A    | ⟨1, _⟩ => .x0   | ⟨2, _⟩ => .O    | ⟨3, _⟩ => .o0
  | ⟨4, _⟩ => .g    | ⟨5, _⟩ => .g_hi | ⟨6, _⟩ => .b    | ⟨7, _⟩ => .b_hi
  | ⟨8, _⟩ => .b_r  | ⟨9, _⟩ => .b_r1 | ⟨10, _⟩ => .b_r2 | ⟨11, _⟩ => .b_r3
  | ⟨12, _⟩ => .q0  | ⟨13, _⟩ => .q1  | ⟨14, _⟩ => .t0  | ⟨15, _⟩ => .t1
  | ⟨16, _⟩ => .e0  | ⟨17, _⟩ => .e1  | ⟨18, _⟩ => .e2  | ⟨19, _⟩ => .E
  | ⟨20, _⟩ => .r0  | ⟨21, _⟩ => .r1
  | ⟨22, _⟩ => .b_m0 | ⟨23, _⟩ => .b_m1 | ⟨24, _⟩ => .s0 | ⟨25, _⟩ => .s1
  | ⟨26, _⟩ => .u0  | ⟨27, _⟩ => .u1  | ⟨28, _⟩ => .s2  | ⟨_, _⟩ => .B

def CallLogicV.toFin : CallLogicV → Fin 30
  | .A => 0    | .x0 => 1   | .O => 2    | .o0 => 3
  | .g => 4    | .g_hi => 5 | .b => 6    | .b_hi => 7
  | .b_r => 8  | .b_r1 => 9 | .b_r2 => 10 | .b_r3 => 11
  | .q0 => 12  | .q1 => 13  | .t0 => 14  | .t1 => 15
  | .e0 => 16  | .e1 => 17  | .e2 => 18  | .E => 19
  | .r0 => 20  | .r1 => 21
  | .b_m0 => 22 | .b_m1 => 23 | .s0 => 24 | .s1 => 25
  | .u0 => 26  | .u1 => 27  | .s2 => 28  | .B => 29

instance : Fintype CallLogicV :=
  Fintype.ofEquiv (Fin 30)
    { toFun := CallLogicV.ofFin
      invFun := CallLogicV.toFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Complete 42-vertex `Call(M)` gadget: 30 logic vertices + 3 four-vertex sinks (`So, Sg, Sr`). -/
inductive CallV where
  | logic (u : CallLogicV)
  | so (s : SinkV)
  | sg (s : SinkV)
  | sr (s : SinkV)
  deriving DecidableEq, Repr

instance : Fintype CallV :=
  Fintype.ofEquiv (CallLogicV ⊕ SinkV ⊕ SinkV ⊕ SinkV)
    { toFun := fun
        | .inl u => .logic u
        | .inr (.inl s) => .so s
        | .inr (.inr (.inl s)) => .sg s
        | .inr (.inr (.inr s)) => .sr s
      invFun := fun
        | .logic u => .inl u
        | .so s => .inr (.inl s)
        | .sg s => .inr (.inr (.inl s))
        | .sr s => .inr (.inr (.inr s))
      left_inv := fun x => by rcases x with _ | _ | _ | _ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Universal 8-vertex `raw_4` port core (4 logic vertices + 4-vertex sink `Sr`). -/
inductive Raw4V where
  | ent | a | c | out | sr (s : SinkV)
  deriving DecidableEq, Repr

instance : Fintype Raw4V :=
  Fintype.ofEquiv (Fin 4 ⊕ SinkV)
    { toFun := fun
        | .inl ⟨0, _⟩ => .ent | .inl ⟨1, _⟩ => .a
        | .inl ⟨2, _⟩ => .c   | .inl ⟨3, _⟩ => .out | .inr s => .sr s
      invFun := fun
        | .ent => .inl 0 | .a => .inl 1 | .c => .inl 2 | .out => .inl 3 | .sr s => .inr s
      left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr _ => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Four control vertices of a `forallVar` dispatcher (`de, di, be, bi`). -/
inductive ForallCtrlV where
  | de | di | be | bi
  deriving DecidableEq, Repr

instance : Fintype ForallCtrlV :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0, _⟩ => .de | ⟨1, _⟩ => .di | ⟨2, _⟩ => .be | ⟨3, _⟩ => .bi
      invFun := fun | .de => 0 | .di => 1 | .be => 2 | .bi => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The 7 `Call` instances inside a `forallVar` module. -/
inductive ForallCallIdx where
  | cb | c1 | c2 | c3 | c4 | p0 | p1
  deriving DecidableEq, Repr

instance : Fintype ForallCallIdx :=
  Fintype.ofEquiv (Fin 7)
    { toFun := fun
        | ⟨0, _⟩ => .cb | ⟨1, _⟩ => .c1 | ⟨2, _⟩ => .c2 | ⟨3, _⟩ => .c3
        | ⟨4, _⟩ => .c4 | ⟨5, _⟩ => .p0 | ⟨6, _⟩ => .p1
      invFun := fun
        | .cb => 0 | .c1 => 1 | .c2 => 2 | .c3 => 3 | .c4 => 4 | .p0 => 5 | .p1 => 6
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- The 4 `Raw4` ports inside a `forallVar` module (`p0=r0, p1=r1, p2=f01, p3=f10`). -/
inductive ForallRawIdx where
  | p0 | p1 | p2 | p3
  deriving DecidableEq, Repr

instance : Fintype ForallRawIdx :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0, _⟩ => .p0 | ⟨1, _⟩ => .p1 | ⟨2, _⟩ => .p2 | ⟨3, _⟩ => .p3
      invFun := fun | .p0 => 0 | .p1 => 1 | .p2 => 2 | .p3 => 3
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Local core vertex type of a compiled module `M : Prog n`. -/
def LowerModV {n : ℕ} : Prog n → Type
  | .noop => NoopV
  | .fail => FailV
  | .port _ _ _ => CallV ⊕ Raw4V
  | .seq2 m0 m1 => CallV ⊕ LowerModV m0 ⊕ LowerModV m1
  | .choice m0 m1 => ChoiceV ⊕ LowerModV m0 ⊕ LowerModV m1
  | .forallVar _ _ _ body =>
      ForallCtrlV ⊕ (ForallCallIdx × CallV) ⊕ (ForallRawIdx × Raw4V) ⊕ LowerModV body

instance lowerModVDecEq {n : ℕ} : (M : Prog n) → DecidableEq (LowerModV M)
  | .noop => inferInstanceAs (DecidableEq NoopV)
  | .fail => inferInstanceAs (DecidableEq FailV)
  | .port _ _ _ => inferInstanceAs (DecidableEq (CallV ⊕ Raw4V))
  | .seq2 m0 m1 => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ (lowerModVDecEq m0) (lowerModVDecEq m1))
  | .choice m0 m1 => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ (lowerModVDecEq m0) (lowerModVDecEq m1))
  | .forallVar _ _ _ body => @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance (lowerModVDecEq body)))

instance lowerModVFintype {n : ℕ} : (M : Prog n) → Fintype (LowerModV M)
  | .noop => inferInstanceAs (Fintype NoopV)
  | .fail => inferInstanceAs (Fintype FailV)
  | .port _ _ _ => inferInstanceAs (Fintype (CallV ⊕ Raw4V))
  | .seq2 m0 m1 => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (lowerModVFintype m0) (lowerModVFintype m1))
  | .choice m0 m1 => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (lowerModVFintype m0) (lowerModVFintype m1))
  | .forallVar _ _ _ body => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance (lowerModVFintype body)))

/-- Entry core vertex of a module `M`. -/
def LowerModV.ent {n : ℕ} : (M : Prog n) → LowerModV M
  | .noop => NoopV.ent
  | .fail => FailV.ent
  | .port _ _ _ => .inl (.logic .A)
  | .seq2 _ _ => .inl (.logic .A)
  | .choice _ _ => .inl ChoiceV.ent
  | .forallVar _ _ _ _ => .inr (.inl (.c1, .logic .A))

/-- Exit core vertex of a module `M`. -/
def LowerModV.out {n : ℕ} : (M : Prog n) → LowerModV M
  | .noop => NoopV.out
  | .fail => FailV.out
  | .port _ _ _ => .inl (.logic .B)
  | .seq2 _ m1 => .inr (.inr (LowerModV.out m1))
  | .choice _ _ => .inl ChoiceV.m
  | .forallVar _ _ _ _ => .inr (.inl (.c4, .logic .B))

/-- Bit-ring core vertices for a variable with cycle length `L` (`L + 6` vertices). -/
inductive BitV (L : ℕ) where
  | ring (i : Fin L)
  | l0
  | l1
  | sl1 (s : SinkV)
  deriving DecidableEq, Repr

instance (L : ℕ) : Fintype (BitV L) :=
  Fintype.ofEquiv (Fin L ⊕ Bool ⊕ SinkV)
    { toFun := fun
        | .inl i => .ring i
        | .inr (.inl false) => .l0
        | .inr (.inl true) => .l1
        | .inr (.inr s) => .sl1 s
      invFun := fun
        | .ring i => .inl i
        | .l0 => .inr (.inl false)
        | .l1 => .inr (.inl true)
        | .sl1 s => .inr (.inr s)
      left_inv := fun
        | .inl _ => rfl | .inr (.inl false) => rfl
        | .inr (.inl true) => rfl | .inr (.inr _) => rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Core vertex type of the degree-`(2k + 1)` QBF reduction. -/
abbrev LowerCoreV (Φ : QBF) : Type :=
  LowerRootV ⊕ LowerModV (lowerCompileProg Φ) ⊕ Σ v : Fin Φ.qprefix.length, BitV (lowerBitLen Φ v)

/-- Locate the `Raw4V → LowerModV M` embedding of port `(v, kind, slot)` in `M`. -/
def lowerPortLookup {n : ℕ} :
    (M : Prog n) → Fin n → PortKind → ℕ → Option (Raw4V → LowerModV M)
  | .noop, _, _, _ => none
  | .fail, _, _, _ => none
  | .port v' k' s', v, k, s =>
      if v' = v ∧ k' = k ∧ s' = s then some Sum.inr else none
  | .seq2 m0 m1, v, k, s =>
      match lowerPortLookup m0 v k s with
      | some f => some fun r => .inr (.inl (f r))
      | none => (lowerPortLookup m1 v k s).map fun f r => .inr (.inr (f r))
  | .choice m0 m1, v, k, s =>
      match lowerPortLookup m0 v k s with
      | some f => some fun r => .inr (.inl (f r))
      | none => (lowerPortLookup m1 v k s).map fun f r => .inr (.inr (f r))
  | .forallVar v' s0 s1 body, v, k, s =>
      if v' = v ∧ k = .r0 ∧ s = s0 then some fun r => .inr (.inr (.inl (.p0, r)))
      else if v' = v ∧ k = .r1 ∧ s = s1 then some fun r => .inr (.inr (.inl (.p1, r)))
      else if v' = v ∧ k = .f01 ∧ s = 0 then some fun r => .inr (.inr (.inl (.p2, r)))
      else if v' = v ∧ k = .f10 ∧ s = 0 then some fun r => .inr (.inr (.inl (.p3, r)))
      else (lowerPortLookup body v k s).map fun f r => .inr (.inr (.inr (f r)))

/-! ### Section 3: `HTNode` wiring for every gadget and full instance -/

/-- `HTNode` for a 4-vertex deadlock sink `SinkV` attached to `entry`. -/
def sinkHTNode {C : Type*} (embed : SinkV → C) (entry : C) : SinkV → HTNode C
  | .d => ⟨some entry, none, some (embed .a), none⟩
  | .a => ⟨some (embed .d), some (embed .c), none, some (embed .b)⟩
  | .b => ⟨some (embed .a), none, none, some (embed .c)⟩
  | .c => ⟨some (embed .b), none, none, some (embed .a)⟩

/-- `HTNode` for the 42-vertex `CallV` gadget with ports `(caller, mEnt, mOut, ret)`. -/
def callHTNode {C : Type*} (embed : CallV → C) (caller mEnt mOut ret : C) : CallV → HTNode C
  | .so s => sinkHTNode (fun x => embed (.so x)) (embed (.logic .o0)) s
  | .sg s => sinkHTNode (fun x => embed (.sg x)) (embed (.logic .g_hi)) s
  | .sr s => sinkHTNode (fun x => embed (.sr x)) (embed (.logic .r1)) s
  | .logic u =>
      let L (x : CallLogicV) : C := embed (.logic x)
      match u with
      | .A    => ⟨some caller,   none,        some (L .x0),   none⟩
      | .x0   => ⟨some (L .A),   some (L .o0), some (L .b),   some (L .g)⟩
      | .O    => ⟨some mOut,     none,        some (L .o0),   none⟩
      | .o0   => ⟨some (L .O),   none,        some (L .x0),   some (embed (.so .d))⟩
      | .g    => ⟨some (L .t1),  some (L .x0), some (L .b_hi), some (L .g_hi)⟩
      | .g_hi => ⟨some (L .g),   none,        some (embed (.sg .d)), some (L .e0)⟩
      | .b    => ⟨some (L .b_hi), some (L .x0), some (L .t0), some (L .b_r)⟩
      | .b_hi => ⟨some (L .g),   none,        some (L .b),    none⟩
      | .b_r  => ⟨some (L .b_r3), some (L .b), some (L .b_r2), some (L .b_r1)⟩
      | .b_r1 => ⟨some (L .b_r3), some (L .b_r), some (L .b_m0), some (L .q1)⟩
      | .b_r2 => ⟨none,          some (L .b_r), none,         some (L .b_r3)⟩
      | .b_r3 => ⟨some (L .b_r2), some (L .q1), some (L .b_r), some (L .b_r1)⟩
      | .q0   => ⟨some (L .r1),  none,        some (L .q1),   none⟩
      | .q1   => ⟨some (L .q0),  some (L .b_r1), some (L .b_m0), some (L .b_r3)⟩
      | .t0   => ⟨some (L .b),   none,        some (L .t1),   none⟩
      | .t1   => ⟨some (L .t0),  none,        some (L .g),    none⟩
      | .e0   => ⟨some (L .u0),  some (L .g_hi), some (L .r0), some (L .e1)⟩
      | .e1   => ⟨some (L .s1),  some (L .e0), some (L .e2),  some (L .u0)⟩
      | .e2   => ⟨some (L .e1),  none,        some (L .E),    none⟩
      | .E    => ⟨some (L .e2),  none,        some mEnt,      none⟩
      | .r0   => ⟨some (L .e0),  none,        some (L .r1),   none⟩
      | .r1   => ⟨some (L .r0),  none,        some (embed (.sr .d)), some (L .q0)⟩
      | .b_m0 => ⟨some (L .b_r1), some (L .q1), none,         some (L .b_m1)⟩
      | .b_m1 => ⟨some (L .b_m0), none,       some (L .s0),   none⟩
      | .s0   => ⟨some (L .b_m1), none,       some (L .s1),   some (L .u0)⟩
      | .s1   => ⟨some (L .s0),  none,        some (L .e1),   none⟩
      | .u0   => ⟨some (L .s0),  some (L .e1), some (L .u1),  some (L .e0)⟩
      | .u1   => ⟨some (L .u0),  none,        some (L .s2),   none⟩
      | .s2   => ⟨some (L .u1),  none,        some (L .B),    none⟩
      | .B    => ⟨some (L .s2),  none,        some ret,       none⟩

/-- `HTNode` for the 8-vertex `Raw4V` bit-port core with ports `(cE, cO, tv, tu)`. -/
def raw4HTNode {C : Type*} (embed : Raw4V → C) (cE cO tv tu : C) : Raw4V → HTNode C
  | .ent  => ⟨some cE, none, some (embed .a), none⟩
  | .a    => ⟨some (embed .ent), none, some (embed (.sr .d)), some tv⟩
  | .c    => ⟨some tu, none, some (embed .out), none⟩
  | .out  => ⟨some (embed .c), none, some cO, none⟩
  | .sr s => sinkHTNode (fun x => embed (.sr x)) (embed .a) s

/-- Ring index modulo `L` (for `L ≥ 6`, `Fin.mk (i % L)`). -/
def ringFin {L : ℕ} (hL : 0 < L) (i : ℕ) : Fin L := ⟨i % L, Nat.mod_lt i hL⟩

/-- Target bit-ring vertices `(tv, tu)` for port `(v, kind, slot)` on bit `v`. -/
def lowerPortTargets (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ) :
    BitV (lowerBitLen Φ v) × BitV (lowerBitLen Φ v) :=
  let hL : 0 < lowerBitLen Φ v := by unfold lowerBitLen; omega
  match kind with
  | .r0  => (.ring (ringFin hL (4 * slot + 4)), .ring (ringFin hL (4 * slot + 3)))
  | .r1  => (.ring (ringFin hL (4 * slot + 5)), .ring (ringFin hL (4 * slot + 4)))
  | .f01 => (.ring (ringFin hL 0), .l0)
  | .f10 => (.ring (ringFin hL 0), .ring (ringFin hL 1))

/-- Recursive `HTNode` wiring for a compiled module `M : Prog Φ.qprefix.length`
embedded into `C` via `embed`, with external caller/return vertices and bit-target map `bitMap`. -/
def modHTNode {C : Type*} {n : ℕ}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C) : LowerModV M → HTNode C :=
  match M with
  | .noop => fun
      | NoopV.ent => ⟨some caller, none, some (embed NoopV.out), none⟩
      | NoopV.out => ⟨some (embed NoopV.ent), none, some ret, none⟩
  | .fail => fun
      | FailV.ent  => ⟨some caller, none, some (embed FailV.inp), none⟩
      | FailV.inp  => ⟨some (embed FailV.ent), none, some (embed (FailV.sink .d)), none⟩
      | FailV.om   => ⟨none, none, some (embed FailV.out), none⟩
      | FailV.out  => ⟨some (embed FailV.om), none, some ret, none⟩
      | FailV.sink s => sinkHTNode (fun x => embed (FailV.sink x)) (embed FailV.inp) s
  | .port v kind slot =>
      let (tv, tu) := bitTargets v kind slot
      let embC : CallV → C := fun u => embed (.inl u)
      let embR : Raw4V → C := fun u => embed (.inr u)
      fun
      | .inl u => callHTNode embC caller (embR .ent) (embR .out) ret u
      | .inr u => raw4HTNode embR (embC (.logic .E)) (embC (.logic .O)) tv tu u
  | .seq2 m0 m1 =>
      let embC : CallV → C := fun u => embed (.inl u)
      let emb0 : LowerModV m0 → C := fun u => embed (.inr (.inl u))
      let emb1 : LowerModV m1 → C := fun u => embed (.inr (.inr u))
      fun
      | .inl u => callHTNode embC caller (emb0 (LowerModV.ent m0))
          (emb0 (LowerModV.out m0)) (emb1 (LowerModV.ent m1)) u
      | .inr (.inl u) => modHTNode bitTargets m0 emb0 (embC (.logic .E)) (embC (.logic .O)) u
      | .inr (.inr u) => modHTNode bitTargets m1 emb1 (embC (.logic .B)) ret u
  | .choice m0 m1 =>
      let embCh : ChoiceV → C := fun u => embed (.inl u)
      let emb0 : LowerModV m0 → C := fun u => embed (.inr (.inl u))
      let emb1 : LowerModV m1 → C := fun u => embed (.inr (.inr u))
      fun
      | .inl .ent => ⟨some caller, none, some (embCh .inp), none⟩
      | .inl .inp => ⟨some (embCh .ent), none, some (emb0 (LowerModV.ent m0)),
          some (emb1 (LowerModV.ent m1))⟩
      | .inl .out => ⟨some (emb0 (LowerModV.out m0)), some (emb1 (LowerModV.out m1)),
          none, some (embCh .m)⟩
      | .inl .m   => ⟨some (embCh .out), none, some ret, none⟩
      | .inr (.inl u) => modHTNode bitTargets m0 emb0 (embCh .inp) (embCh .out) u
      | .inr (.inr u) => modHTNode bitTargets m1 emb1 (embCh .inp) (embCh .out) u
  | .forallVar v s0 s1 body =>
      let embCtrl : ForallCtrlV → C := fun u => embed (.inl u)
      let embC (idx : ForallCallIdx) : CallV → C := fun u => embed (.inr (.inl (idx, u)))
      let embR (idx : ForallRawIdx) : Raw4V → C := fun u => embed (.inr (.inr (.inl (idx, u))))
      let embB : LowerModV body → C := fun u => embed (.inr (.inr (.inr u)))
      let (tv0, tu0) := bitTargets v .r0 s0
      let (tv1, tu1) := bitTargets v .r1 s1
      let (tv2, tu2) := bitTargets v .f01 0
      let (tv3, tu3) := bitTargets v .f10 0
      fun
      | .inl .de => ⟨some (embC .c1 (.logic .E)), some (embC .c3 (.logic .E)),
          none, some (embCtrl .di)⟩
      | .inl .di => ⟨some (embCtrl .de), none, some (embC .cb (.logic .A)), none⟩
      | .inl .be => ⟨some (embC .cb (.logic .B)), none, some (embCtrl .bi), none⟩
      | .inl .bi => ⟨some (embCtrl .be), none,
          some (embC .p0 (.logic .A)), some (embC .p1 (.logic .A))⟩
      | .inr (.inl (.cb, u)) => callHTNode (embC .cb) (embCtrl .di)
          (embB (LowerModV.ent body)) (embB (LowerModV.out body)) (embCtrl .be) u
      | .inr (.inl (.c1, u)) => callHTNode (embC .c1) caller
          (embCtrl .de) (embC .p0 (.logic .B)) (embC .c2 (.logic .A)) u
      | .inr (.inl (.c2, u)) => callHTNode (embC .c2) (embC .c1 (.logic .B))
          (embR .p2 .ent) (embR .p2 .out) (embC .c3 (.logic .A)) u
      | .inr (.inl (.c3, u)) => callHTNode (embC .c3) (embC .c2 (.logic .B))
          (embCtrl .de) (embC .p1 (.logic .B)) (embC .c4 (.logic .A)) u
      | .inr (.inl (.c4, u)) => callHTNode (embC .c4) (embC .c3 (.logic .B))
          (embR .p3 .ent) (embR .p3 .out) ret u
      | .inr (.inl (.p0, u)) => callHTNode (embC .p0) (embCtrl .bi)
          (embR .p0 .ent) (embR .p0 .out) (embC .c1 (.logic .O)) u
      | .inr (.inl (.p1, u)) => callHTNode (embC .p1) (embCtrl .bi)
          (embR .p1 .ent) (embR .p1 .out) (embC .c3 (.logic .O)) u
      | .inr (.inr (.inl (.p0, u))) => raw4HTNode (embR .p0)
          (embC .p0 (.logic .E)) (embC .p0 (.logic .O)) tv0 tu0 u
      | .inr (.inr (.inl (.p1, u))) => raw4HTNode (embR .p1)
          (embC .p1 (.logic .E)) (embC .p1 (.logic .O)) tv1 tu1 u
      | .inr (.inr (.inl (.p2, u))) => raw4HTNode (embR .p2)
          (embC .c2 (.logic .E)) (embC .c2 (.logic .O)) tv2 tu2 u
      | .inr (.inr (.inl (.p3, u))) => raw4HTNode (embR .p3)
          (embC .c4 (.logic .E)) (embC .c4 (.logic .O)) tv3 tu3 u
      | .inr (.inr (.inr u)) => modHTNode bitTargets body embB
          (embC .cb (.logic .E)) (embC .cb (.logic .O)) u

/-- Helper: look up the `Raw4V` embedding for `(v, kind, slot)` in `LowerCoreV Φ`. -/
def lowerPortCore (Φ : QBF) (v : Fin Φ.qprefix.length) (kind : PortKind) (slot : ℕ)
    (r : Raw4V) : Option (LowerCoreV Φ) :=
  (lowerPortLookup (lowerCompileProg Φ) v kind slot).map fun f => .inr (.inl (f r))

/-- `HTNode` for bit `v`'s ring (`BitV (lowerBitLen Φ v)`). -/
def bitHTNode (Φ : QBF) (v : Fin Φ.qprefix.length) :
    BitV (lowerBitLen Φ v) → HTNode (LowerCoreV Φ) :=
  let L := lowerBitLen Φ v
  let hL : 0 < L := by unfold L lowerBitLen; omega
  let B (i : ℕ) : LowerCoreV Φ := .inr (.inr ⟨v, .ring (ringFin hL i)⟩)
  let L0 : LowerCoreV Φ := .inr (.inr ⟨v, .l0⟩)
  let L1 : LowerCoreV Φ := .inr (.inr ⟨v, .l1⟩)
  let reads := lowerBitReads Φ v
  fun
  | .l0 => ⟨some (B 0), some L1, lowerPortCore Φ v .f01 0 .c, some (B 1)⟩
  | .l1 => ⟨some (B 1), none, some L0, some (.inr (.inr ⟨v, .sl1 .d⟩))⟩
  | .sl1 s => sinkHTNode (fun x => .inr (.inr ⟨v, .sl1 x⟩)) L1 s
  | .ring idx =>
      let i := idx.val
      if i = 0 then
        ⟨lowerPortCore Φ v .f01 0 .a, lowerPortCore Φ v .f10 0 .a, some (B (L - 1)), some L0⟩
      else if i = 1 then
        ⟨some (B 2), some L0, lowerPortCore Φ v .f10 0 .c, some L1⟩
      else if h3 : 3 ≤ i ∧ (i - 3) / 4 < reads.length then
        let s := (i - 3) / 4
        let pol := (reads[s]'(h3.2)).pol
        let kind := if pol then PortKind.r1 else PortKind.r0
        let idxC := if pol then 4 * s + 5 else 4 * s + 4
        if i = idxC then
          ⟨some (B (i + 1)), lowerPortCore Φ v kind s .a, none, some (B (i - 1))⟩
        else if i + 1 = idxC then
          ⟨some (B (i + 1)), none, some (B (i - 1)), lowerPortCore Φ v kind s .c⟩
        else
          ⟨some (B (i + 1)), none, some (B (i - 1)), none⟩
      else
        ⟨some (B (i + 1)), none, some (B (i + L - 1)), none⟩

/-- Complete `HTNode` map on `LowerCoreV Φ`. -/
def lowerHTNode (Φ : QBF) : LowerCoreV Φ → HTNode (LowerCoreV Φ)
  | .inl .src  => ⟨none, none, some (.inr (.inl (LowerModV.ent (lowerCompileProg Φ)))), none⟩
  | .inl .fin  => ⟨some (.inr (.inl (LowerModV.out (lowerCompileProg Φ)))),
      none, some (.inl .fin0), none⟩
  | .inl .fin0 => ⟨some (.inl .fin), none, none, none⟩
  | .inr (.inl u) =>
      let bitTargets (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) :=
        let p := lowerPortTargets Φ v k s
        (Sum.inr (Sum.inr ⟨v, p.1⟩), Sum.inr (Sum.inr ⟨v, p.2⟩))
      modHTNode bitTargets (lowerCompileProg Φ) (fun x => .inr (.inl x))
        (.inl .src) (.inl .fin) u
  | .inr (.inr ⟨v, b⟩) => bitHTNode Φ v b

/-! ### Section 4: Initial matching `lowerStart` and vertex-count bound -/

/-- Initial partner inside a 4-vertex sink: `(d, a), (b, c)`. -/
def sinkPartner : SinkV → SinkV
  | .d => .a | .a => .d | .b => .c | .c => .b

theorem sinkPartner_involutive (s : SinkV) : sinkPartner (sinkPartner s) = s := by
  cases s <;> rfl

/-- Initial partner inside `CallLogicV` (15 disjoint pairs). -/
def callLogicPartner : CallLogicV → CallLogicV
  | .A    => .x0   | .x0   => .A
  | .O    => .o0   | .o0   => .O
  | .g    => .g_hi | .g_hi => .g
  | .b    => .b_hi | .b_hi => .b
  | .b_r  => .b_r1 | .b_r1 => .b_r
  | .b_r2 => .b_r3 | .b_r3 => .b_r2
  | .q0   => .q1   | .q1   => .q0
  | .t0   => .t1   | .t1   => .t0
  | .e0   => .e1   | .e1   => .e0
  | .e2   => .E    | .E    => .e2
  | .r0   => .r1   | .r1   => .r0
  | .b_m0 => .b_m1 | .b_m1 => .b_m0
  | .s0   => .s1   | .s1   => .s0
  | .u0   => .u1   | .u1   => .u0
  | .s2   => .B    | .B    => .s2

theorem callLogicPartner_involutive (u : CallLogicV) :
    callLogicPartner (callLogicPartner u) = u := by
  cases u <;> rfl

/-- Initial partner inside `CallV`. -/
def callPartner : CallV → CallV
  | .logic u => .logic (callLogicPartner u)
  | .so s    => .so (sinkPartner s)
  | .sg s    => .sg (sinkPartner s)
  | .sr s    => .sr (sinkPartner s)

theorem callPartner_involutive (u : CallV) : callPartner (callPartner u) = u := by
  cases u with
  | logic x => simp [callPartner, callLogicPartner_involutive]
  | so s => simp [callPartner, sinkPartner_involutive]
  | sg s => simp [callPartner, sinkPartner_involutive]
  | sr s => simp [callPartner, sinkPartner_involutive]

/-- Initial partner inside `Raw4V`: `(ent, a), (c, out)`, plus sink `sr`. -/
def raw4Partner : Raw4V → Raw4V
  | .ent  => .a   | .a   => .ent
  | .c    => .out | .out => .c
  | .sr s => .sr (sinkPartner s)

theorem raw4Partner_involutive (u : Raw4V) : raw4Partner (raw4Partner u) = u := by
  cases u with
  | sr s => simp [raw4Partner, sinkPartner_involutive]
  | _ => rfl

/-- Initial partner inside `ForallCtrlV`: `(de, di), (be, bi)`. -/
def forallCtrlPartner : ForallCtrlV → ForallCtrlV
  | .de => .di | .di => .de | .be => .bi | .bi => .be

theorem forallCtrlPartner_involutive (u : ForallCtrlV) :
    forallCtrlPartner (forallCtrlPartner u) = u := by
  cases u <;> rfl

/-- Initial partner inside any compiled module `LowerModV M`. -/
def modPartner {n : ℕ} : (M : Prog n) → LowerModV M → LowerModV M
  | .noop => fun | NoopV.ent => NoopV.out | NoopV.out => NoopV.ent
  | .fail => fun
      | FailV.ent => FailV.inp | FailV.inp => FailV.ent
      | FailV.om => FailV.out  | FailV.out => FailV.om
      | FailV.sink s => FailV.sink (sinkPartner s)
  | .port _ _ _ => fun
      | .inl u => .inl (callPartner u)
      | .inr u => .inr (raw4Partner u)
  | .seq2 m0 m1 => fun
      | .inl u => .inl (callPartner u)
      | .inr (.inl u) => .inr (.inl (modPartner m0 u))
      | .inr (.inr u) => .inr (.inr (modPartner m1 u))
  | .choice m0 m1 => fun
      | .inl ChoiceV.ent => .inl ChoiceV.inp | .inl ChoiceV.inp => .inl ChoiceV.ent
      | .inl ChoiceV.out => .inl ChoiceV.m   | .inl ChoiceV.m   => .inl ChoiceV.out
      | .inr (.inl u) => .inr (.inl (modPartner m0 u))
      | .inr (.inr u) => .inr (.inr (modPartner m1 u))
  | .forallVar _ _ _ body => fun
      | .inl u => .inl (forallCtrlPartner u)
      | .inr (.inl (idx, u)) => .inr (.inl (idx, callPartner u))
      | .inr (.inr (.inl (idx, u))) => .inr (.inr (.inl (idx, raw4Partner u)))
      | .inr (.inr (.inr u)) => .inr (.inr (.inr (modPartner body u)))

theorem modPartner_involutive {n : ℕ} (M : Prog n) (u : LowerModV M) :
    modPartner M (modPartner M u) = u := by
  induction M with
  | noop => cases u <;> rfl
  | fail =>
    cases u with
    | sink s => simp [modPartner, sinkPartner_involutive]
    | _ => rfl
  | port _ _ _ =>
    rcases u with u | u <;> simp [modPartner, callPartner_involutive, raw4Partner_involutive]
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · simp [modPartner, callPartner_involutive]
    · simp [modPartner, ih0]
    · simp [modPartner, ih1]
  | choice m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · cases u <;> rfl
    · simp [modPartner, ih0]
    · simp [modPartner, ih1]
  | forallVar _ _ _ body ih =>
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · simp [modPartner, forallCtrlPartner_involutive]
    · simp [modPartner, callPartner_involutive]
    · simp [modPartner, raw4Partner_involutive]
    · simp [modPartner, ih]

/-- Bit-ring partner in canonical Boolean state `val` for an even cycle length `L ≥ 6`. -/
def bitRingPartner {L : ℕ} (hL : 6 ≤ L) (hEven : L % 2 = 0) (val : Bool) (i : Fin L) : Fin L :=
  have hi := i.isLt
  if val then
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  else
    if h0 : i.val = 0 then ⟨L - 1, by omega⟩
    else if h1 : i.val = L - 1 then ⟨0, by omega⟩
    else if h2 : i.val % 2 = 1 then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩

theorem bitRingPartner_involutive {L : ℕ} (hL : 6 ≤ L) (hEven : L % 2 = 0)
    (val : Bool) (i : Fin L) :
    bitRingPartner hL hEven val (bitRingPartner hL hEven val i) = i := by
  have hi := i.isLt
  ext
  cases val
  · have hL1 : L - 1 ≠ 0 := by omega
    by_cases h0 : i.val = 0
    · simp [bitRingPartner, h0, hL1]
    · by_cases h1 : i.val = L - 1
      · simp [bitRingPartner, h1, hL1]
      · by_cases h2 : i.val % 2 = 1
        · have hne1 : i.val + 1 ≠ L - 1 := by omega
          have hne2 : (i.val + 1) % 2 ≠ 1 := by omega
          simp [bitRingPartner, h0, h1, h2, hne1, hne2]
        · have hne0 : i.val - 1 ≠ 0 := by omega
          have hne1 : i.val - 1 ≠ L - 1 := by omega
          have h2' : (i.val - 1) % 2 = 1 := by omega
          simp [bitRingPartner, h0, h1, h2, hne0, hne1, h2']; omega
  · by_cases h2 : i.val % 2 = 0
    · have h2' : (i.val + 1) % 2 ≠ 0 := by omega
      simp [bitRingPartner, h2, h2']
    · have h2' : (i.val - 1) % 2 = 0 := by omega
      simp [bitRingPartner, h2, h2']; omega

/-- Canonical bit-gadget partner for Boolean value `val` (`false` = `0`, `true` = `1`).
In state `false`: `l0 ↔ l1`, `0 ↔ L-1`, `1 ↔ 2`, `3 ↔ 4`, …, `L-3 ↔ L-2`.
In state `true`:  `0 ↔ l0`, `1 ↔ l1`, `2 ↔ 3`, `4 ↔ 5`, …, `L-2 ↔ L-1`. -/
def bitPartner {L : ℕ} (hL : 6 ≤ L) (hEven : L % 2 = 0) (val : Bool) : BitV L → BitV L
  | .sl1 s => .sl1 (sinkPartner s)
  | .l0 => if val then .ring ⟨0, by omega⟩ else .l1
  | .l1 => if val then .ring ⟨1, by omega⟩ else .l0
  | .ring i =>
      if val then
        if h0 : i.val = 0 then .l0
        else if h1 : i.val = 1 then .l1
        else if h2 : i.val % 2 = 0 then .ring ⟨i.val + 1, by have := i.isLt; omega⟩
        else .ring ⟨i.val - 1, by have := i.isLt; omega⟩
      else
        .ring (bitRingPartner hL hEven false i)

theorem bitPartner_involutive {L : ℕ} (hL : 6 ≤ L) (hEven : L % 2 = 0)
    (val : Bool) (b : BitV L) :
    bitPartner hL hEven val (bitPartner hL hEven val b) = b := by
  cases val
  · cases b with
    | ring i => simp [bitPartner, bitRingPartner_involutive]
    | l0 => rfl
    | l1 => rfl
    | sl1 s => simp [bitPartner, sinkPartner_involutive]
  · cases b with
    | sl1 s => simp [bitPartner, sinkPartner_involutive]
    | l0 => simp [bitPartner]
    | l1 => simp [bitPartner]
    | ring i =>
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · simp [bitPartner, h0]; exact Fin.ext h0.symm
      · by_cases h1 : i.val = 1
        · simp [bitPartner, h1]; exact Fin.ext h1.symm
        · by_cases h2 : i.val % 2 = 0
          · have hne2 : (i.val + 1) % 2 ≠ 0 := by omega
            simp [bitPartner, h0, h1, h2, hne2]
          · have hne0 : i.val - 1 ≠ 0 := by omega
            have hne1 : i.val - 1 ≠ 1 := by omega
            have h2' : (i.val - 1) % 2 = 0 := by omega
            simp [bitPartner, h0, h1, h2, hne0, hne1, h2']
            exact Fin.ext (by dsimp; omega)

theorem lowerBitLen_ge_six (Φ : QBF) (v : Fin Φ.qprefix.length) : 6 ≤ lowerBitLen Φ v := by
  unfold lowerBitLen; omega

theorem lowerBitLen_even (Φ : QBF) (v : Fin Φ.qprefix.length) : lowerBitLen Φ v % 2 = 0 := by
  unfold lowerBitLen; omega

/-- Canonical initial matching `lowerStart Φ` on `LowerCoreV Φ`:
only `.inl .src` is unmatched; all bits are initialized to `false` (`0`). -/
def lowerStartFun (Φ : QBF) : LowerCoreV Φ → LowerCoreV Φ
  | .inl .src  => .inl .src
  | .inl .fin  => .inl .fin0
  | .inl .fin0 => .inl .fin
  | .inr (.inl u) => .inr (.inl (modPartner (lowerCompileProg Φ) u))
  | .inr (.inr ⟨v, b⟩) =>
      .inr (.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b⟩)

theorem lowerStartFun_involutive (Φ : QBF) : Function.Involutive (lowerStartFun Φ) := by
  intro x
  rcases x with r | u | ⟨v, b⟩
  · cases r <;> rfl
  · simp [lowerStartFun, modPartner_involutive]
  · simp [lowerStartFun, bitPartner_involutive]

def lowerStart (Φ : QBF) : Matching (LowerCoreV Φ) :=
  ⟨(lowerStartFun_involutive Φ).toPerm, lowerStartFun_involutive Φ⟩

/-! ### Section 5: Port uniqueness, `HTGraph` invariants, and `lowerHT` -/

/-- List of all `(var, kind, slot)` port occurrences in a program `M`. -/
def progPorts {n : ℕ} : Prog n → List (Fin n × PortKind × ℕ)
  | .noop => []
  | .fail => []
  | .port v k s => [(v, k, s)]
  | .seq2 m0 m1 => progPorts m0 ++ progPorts m1
  | .choice m0 m1 => progPorts m0 ++ progPorts m1
  | .forallVar v s0 s1 body =>
      [(v, .r0, s0), (v, .r1, s1), (v, .f01, 0), (v, .f10, 0)] ++ progPorts body

theorem lowerPortLookup_eq_none_iff {n : ℕ} (M : Prog n) (v : Fin n) (k : PortKind) (s : ℕ) :
    lowerPortLookup M v k s = none ↔ (v, k, s) ∉ progPorts M := by
  induction M with
  | noop => simp [lowerPortLookup, progPorts]
  | fail => simp [lowerPortLookup, progPorts]
  | port v' k' s' =>
    simp only [lowerPortLookup, progPorts, List.mem_singleton, Prod.mk.injEq]
    split_ifs with h
    · simp [h]
    · simp only [true_iff]; rintro ⟨rfl, rfl, rfl⟩; exact h ⟨rfl, rfl, rfl⟩
  | seq2 m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup, progPorts, List.mem_append, not_or]
    cases h0 : lowerPortLookup m0 v k s with
    | none =>
      have hm0 : (v, k, s) ∉ progPorts m0 := ih0.mp h0
      simp [hm0, ← ih1]
    | some f =>
      have hm0 : (v, k, s) ∈ progPorts m0 := by
        by_contra hnot; exact absurd (ih0.mpr hnot) (by rw [h0]; simp)
      simp [hm0]
  | choice m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup, progPorts, List.mem_append, not_or]
    cases h0 : lowerPortLookup m0 v k s with
    | none =>
      have hm0 : (v, k, s) ∉ progPorts m0 := ih0.mp h0
      simp [hm0, ← ih1]
    | some f =>
      have hm0 : (v, k, s) ∈ progPorts m0 := by
        by_contra hnot; exact absurd (ih0.mpr hnot) (by rw [h0]; simp)
      simp [hm0]
  | forallVar v' s0 s1 body ih =>
    simp only [lowerPortLookup, progPorts, List.cons_append, List.nil_append,
      List.mem_cons, Prod.mk.injEq, not_or]
    split_ifs with h0 h1 h2 h3
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp only [Option.map_eq_none_iff, ih]
      constructor
      · intro hb
        refine ⟨?_, ?_, ?_, ?_, hb⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact h0 ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact h1 ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact h2 ⟨rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact h3 ⟨rfl, rfl, rfl⟩
      · exact fun h => h.2.2.2.2

theorem lowerPortLookup_isSome_iff {n : ℕ} (M : Prog n) (v : Fin n) (k : PortKind) (s : ℕ) :
    (lowerPortLookup M v k s).isSome ↔ (v, k, s) ∈ progPorts M := by
  cases h : lowerPortLookup M v k s with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact (lowerPortLookup_eq_none_iff M v k s).mp h
  | some f =>
    simp only [Option.isSome_some, true_iff]
    by_contra hnot
    exact absurd ((lowerPortLookup_eq_none_iff M v k s).mpr hnot) (by rw [h]; simp)

/-- Clause-literal reader tail of `lowerBitReads`. -/
def clauseBitReads (Φ : QBF) (v : Fin Φ.qprefix.length) : List LowerReadLoc :=
  (List.finRange Φ.clauses.length).flatMap fun c =>
    (List.finRange (Φ.clauses[c.val]).length).filterMap fun j =>
      if (Φ.clauses[c.val][j.val]).1 == v then
        some (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2)
      else none

theorem lowerBitReads_eq (Φ : QBF) (v : Fin Φ.qprefix.length) :
    lowerBitReads Φ v =
      (match Φ.qprefix[v.val] with
       | .all => [.forallR false, .forallR true]
       | .ex  => [.existR0]) ++ clauseBitReads Φ v := rfl

private theorem clauseBitReads_mem_iff (Φ : QBF) (v : Fin Φ.qprefix.length) (x : LowerReadLoc) :
    x ∈ clauseBitReads Φ v ↔
      ∃ (c : Fin Φ.clauses.length) (j : Fin (Φ.clauses[c.val]).length),
        (Φ.clauses[c.val][j.val]).1 = v ∧
        x = .clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 := by
  simp only [clauseBitReads, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨c, j, hif⟩
    split_ifs at hif with hv
    · injection hif with hx
      exact ⟨c, j, beq_iff_eq.mp hv, hx.symm⟩
  · rintro ⟨c, j, hv, rfl⟩
    exact ⟨c, j, by simp [hv]⟩

private theorem clauseBitReads_nodup (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (clauseBitReads Φ v).Nodup := by
  unfold clauseBitReads
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro c _
    refine List.Nodup.filterMap (fun j1 j2 x h1 h2 => ?_) (List.nodup_finRange _)
    split_ifs at h1 h2 <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h1 h2
    rw [← h2] at h1; injection h1 with _ hj _
    exact Fin.ext hj
  · refine List.Pairwise.imp_of_mem (R := fun c1 c2 => c1 ≠ c2) ?_ (List.nodup_finRange _)
    intro c1 c2 _ _ hne x hx1 hx2
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hx1 hx2
    rcases hx1 with ⟨j1, h1⟩; rcases hx2 with ⟨j2, h2⟩
    split_ifs at h1 h2
    injection h1 with h1'; injection h2 with h2'
    rw [← h2'] at h1'; injection h1' with hc _
    exact hne (Fin.ext hc)

theorem lowerBitReads_nodup (Φ : QBF) (v : Fin Φ.qprefix.length) :
    (lowerBitReads Φ v).Nodup := by
  rw [lowerBitReads_eq, List.nodup_append]
  refine ⟨?_, clauseBitReads_nodup Φ v, ?_⟩
  · cases Φ.qprefix[v.val] <;> decide
  · intro x hx y hy hxy
    subst hxy
    rw [clauseBitReads_mem_iff] at hy
    rcases hy with ⟨_, _, _, rfl⟩
    cases hq : Φ.qprefix[v.val] <;> simp [hq] at hx

/-- Helper: polarity of a `clauseLit` port matches `lowerBitReads`. -/
theorem clauseLit_mem_lowerBitReads (Φ : QBF) (c : Fin Φ.clauses.length)
    (j : Fin (Φ.clauses[c.val]).length) :
    LowerReadLoc.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 ∈
      lowerBitReads Φ (Φ.clauses[c.val][j.val]).1 := by
  rw [lowerBitReads_eq, List.mem_append]
  exact Or.inr ((clauseBitReads_mem_iff Φ _ _).mpr ⟨c, j, rfl, rfl⟩)

private theorem progPorts_compileClause_eq (Φ : QBF) (c : ℕ) (j : ℕ)
    (cl : List (Fin Φ.qprefix.length × Bool)) :
    progPorts (lowerCompileClause Φ c j cl) =
      (List.finRange cl.length).map fun idx =>
        let l := cl[idx.val]
        (l.1, if l.2 then PortKind.r1 else PortKind.r0,
          (lowerBitReads Φ l.1).idxOf (.clauseLit c (j + idx.val) l.2)) := by
  induction cl generalizing j with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [lowerCompileClause, progPorts, List.finRange_succ]
    | cons b bs =>
      have h1 := ih (j + 1)
      simp only [lowerCompileClause, progPorts, List.singleton_append, h1]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ k => simp [Nat.add_assoc, Nat.add_comm 1]

private theorem progPorts_compileClauses_eq (Φ : QBF) (c : ℕ)
    (rest : List (List (Fin Φ.qprefix.length × Bool))) :
    progPorts (lowerCompileClauses Φ c rest) =
      (List.finRange rest.length).flatMap fun ci =>
        (List.finRange (rest[ci.val]'ci.isLt).length).map fun ji =>
          let l := (rest[ci.val]'ci.isLt)[ji.val]'ji.isLt
          (l.1, if l.2 then PortKind.r1 else PortKind.r0,
            (lowerBitReads Φ l.1).idxOf (.clauseLit (c + ci.val) ji.val l.2)) := by
  induction rest generalizing c with
  | nil => rfl
  | cons cl cs ih =>
    cases cs with
    | nil =>
      simp [lowerCompileClauses, progPorts_compileClause_eq, List.finRange_succ]
    | cons cl2 cs2 =>
      have h1 := ih (c + 1)
      simp only [lowerCompileClauses, progPorts, progPorts_compileClause_eq, h1]
      have hfr : List.finRange (cl :: cl2 :: cs2).length =
          ⟨0, by simp⟩ :: (List.finRange (cl2 :: cs2).length).map Fin.succ := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; cases i <;> ext <;> simp
      rw [hfr, List.flatMap_cons, List.flatMap_map]
      congr 1
      · simp
      · apply List.flatMap_congr
        intro ci _
        apply List.map_congr_left
        intro ji _
        simp [Nat.add_assoc, Nat.add_comm 1]

private theorem progPorts_compileClauses_nodup (Φ : QBF) :
    (progPorts (lowerCompileClauses Φ 0 Φ.clauses)).Nodup := by
  rw [progPorts_compileClauses_eq, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro ci _
    refine List.Nodup.map_on (fun ji1 _ ji2 _ heq => ?_) (List.nodup_finRange _)
    simp only [Nat.zero_add, Prod.mk.injEq] at heq
    rcases heq with ⟨hv, _, hidx⟩
    have hm1 := clauseLit_mem_lowerBitReads Φ ci ji1
    have hm2 := clauseLit_mem_lowerBitReads Φ ci ji2
    rw [← hv] at hm2
    have hget1 := List.getElem_idxOf (l := lowerBitReads Φ (Φ.clauses[ci.val][ji1.val]).1)
      (a := .clauseLit ci.val ji1.val (Φ.clauses[ci.val][ji1.val]).2)
      (List.idxOf_lt_length_of_mem hm1)
    have hget2 := List.getElem_idxOf (l := lowerBitReads Φ (Φ.clauses[ci.val][ji1.val]).1)
      (a := .clauseLit ci.val ji2.val (Φ.clauses[ci.val][ji2.val]).2)
      (List.idxOf_lt_length_of_mem hm2)
    have heqLoc : LowerReadLoc.clauseLit ci.val ji1.val (Φ.clauses[ci.val][ji1.val]).2 =
        LowerReadLoc.clauseLit ci.val ji2.val (Φ.clauses[ci.val][ji2.val]).2 := by
      rw [← hget1, ← hget2]; congr 1; rw [← hv] at hidx; exact hidx
    injection heqLoc with _ hj _
    exact Fin.ext hj
  · refine List.Pairwise.imp_of_mem (R := fun c1 c2 => c1 ≠ c2) ?_ (List.nodup_finRange _)
    intro c1 c2 _ _ hne x hx1 hx2
    simp only [List.mem_map, List.mem_finRange, true_and, Nat.zero_add] at hx1 hx2
    rcases hx1 with ⟨j1, rfl⟩
    rcases hx2 with ⟨j2, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hv, _, hidx⟩
    have hm1 := clauseLit_mem_lowerBitReads Φ c1 j1
    have hm2 := clauseLit_mem_lowerBitReads Φ c2 j2
    rw [hv] at hm2
    have hget1 := List.getElem_idxOf (l := lowerBitReads Φ (Φ.clauses[c1.val][j1.val]).1)
      (a := .clauseLit c1.val j1.val (Φ.clauses[c1.val][j1.val]).2)
      (List.idxOf_lt_length_of_mem hm1)
    have hget2 := List.getElem_idxOf (l := lowerBitReads Φ (Φ.clauses[c1.val][j1.val]).1)
      (a := .clauseLit c2.val j2.val (Φ.clauses[c2.val][j2.val]).2)
      (List.idxOf_lt_length_of_mem hm2)
    have heqLoc : LowerReadLoc.clauseLit c2.val j2.val (Φ.clauses[c2.val][j2.val]).2 =
        LowerReadLoc.clauseLit c1.val j1.val (Φ.clauses[c1.val][j1.val]).2 := by
      rw [← hget2, ← hget1]; congr 1; rw [hv] at hidx; exact hidx
    injection heqLoc with hc _
    exact hne (Fin.ext hc.symm)

private theorem mem_progPorts_compileClauses_iff (Φ : QBF)
    (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) :
    (v, k, s) ∈ progPorts (lowerCompileClauses Φ 0 Φ.clauses) ↔
      ∃ (hs : s < (lowerBitReads Φ v).length),
        (match Φ.qprefix[v.val] with | .all => 2 ≤ s | .ex => 1 ≤ s) ∧
        k = if ((lowerBitReads Φ v)[s]'hs).pol then .r1 else .r0 := by
  rw [progPorts_compileClauses_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Nat.zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨c, j, hv, hk, hs⟩
    subst hv; subst hk; subst hs
    have hmem := clauseLit_mem_lowerBitReads Φ c j
    have hlt : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1).idxOf
        (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2) <
        (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1).length :=
      List.idxOf_lt_length_of_mem hmem
    have hget := List.getElem_idxOf hlt
    refine ⟨hlt, ?_, by simp [hget, LowerReadLoc.pol]⟩
    cases hq : Φ.qprefix[(Φ.clauses[c.val][j.val]).1.val] with
    | all =>
      by_contra hlt2
      have hcases : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1).idxOf
          (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2) = 0 ∨
          (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1).idxOf
          (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2) = 1 := by omega
      rcases hcases with h0 | h1
      · have hg0 : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1)[0]'(by omega) =
            .clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 := by
          simpa only [h0] using hget
        simp [lowerBitReads_eq, hq] at hg0
      · have hg1 : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1)[1]'(by omega) =
            .clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 := by
          simpa only [h1] using hget
        simp [lowerBitReads_eq, hq] at hg1
    | ex =>
      by_contra hlt1
      have h0 : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1).idxOf
          (.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2) = 0 := by omega
      have hg0 : (lowerBitReads Φ (Φ.clauses[c.val][j.val]).1)[0]'(by omega) =
          .clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2 := by
        simpa only [h0] using hget
      simp [lowerBitReads_eq, hq] at hg0
  · rintro ⟨hs, hge, rfl⟩
    let hd : List LowerReadLoc := match Φ.qprefix[v.val] with
      | .all => [.forallR false, .forallR true] | .ex => [.existR0]
    have hlen_hd : hd.length ≤ s := by
      dsimp only [hd]; cases hq : Φ.qprefix[v.val] <;> simp [hq] at hge ⊢ <;> omega
    have htot : (lowerBitReads Φ v).length = hd.length + (clauseBitReads Φ v).length := by
      have := congrArg List.length (lowerBitReads_eq Φ v); rwa [List.length_append] at this
    have hloc_mem : (lowerBitReads Φ v)[s]'hs ∈ clauseBitReads Φ v := by
      have hget_eq : (lowerBitReads Φ v)[s]'hs = (clauseBitReads Φ v)[s - hd.length]'(by omega) := by
        simp only [lowerBitReads_eq]
        exact List.getElem_append_right hlen_hd
      rw [hget_eq]; exact List.getElem_mem _
    rcases (clauseBitReads_mem_iff Φ v _).mp hloc_mem with ⟨c, j, hv, hloc_eq⟩
    refine ⟨c, j, hv, ?_, ?_⟩
    · rw [hloc_eq]; rfl
    · rw [hv, ← hloc_eq]
      exact (List.idxOf_getElem (lowerBitReads_nodup Φ v) s hs)

theorem progPorts_compileSuffix_nodup_and_mem (Φ : QBF) (rem : ℕ) (hr : rem ≤ Φ.qprefix.length) :
    (progPorts (lowerCompileSuffix Φ rem hr)).Nodup ∧
    (∀ v k s, (v, k, s) ∈ progPorts (lowerCompileSuffix Φ rem hr) ↔
      (v, k, s) ∈ progPorts (lowerCompileClauses Φ 0 Φ.clauses) ∨
      (Φ.qprefix.length - rem ≤ v.val ∧
        ((k = .f01 ∧ s = 0) ∨ (k = .f10 ∧ s = 0) ∨
         (match Φ.qprefix[v.val] with
          | .all => (k = .r0 ∧ s = 0) ∨ (k = .r1 ∧ s = 1)
          | .ex  => k = .r0 ∧ s = 0)))) := by
  induction rem with
  | zero =>
    refine ⟨progPorts_compileClauses_nodup Φ, fun v k s => ?_⟩
    have hv := v.isLt
    simp only [lowerCompileSuffix, Nat.sub_zero, iff_self_or]
    intro h; omega
  | succ r ih =>
    rcases ih (by omega) with ⟨hnd, hmem⟩
    let idx := Φ.qprefix.length - (r + 1)
    let v0 : Fin Φ.qprefix.length := ⟨idx, by omega⟩
    have hnot_in_rest : ∀ k s,
        ((k = .f01 ∧ s = 0) ∨ (k = .f10 ∧ s = 0) ∨
         (match Φ.qprefix[v0.val] with
          | .all => (k = .r0 ∧ s = 0) ∨ (k = .r1 ∧ s = 1)
          | .ex  => k = .r0 ∧ s = 0)) →
        (v0, k, s) ∉ progPorts (lowerCompileSuffix Φ r (by omega)) := by
      intro k s hk hIn
      rw [hmem] at hIn
      rcases hIn with hCl | ⟨hge, _⟩
      · rw [mem_progPorts_compileClauses_iff] at hCl
        rcases hCl with ⟨hs, hge, rfl⟩
        rcases hk with ⟨hk1, _⟩ | ⟨hk1, _⟩ | hk1
        · split_ifs at hk1
        · split_ifs at hk1
        · cases hq : Φ.qprefix[v0.val] <;> simp [hq] at hge hk1 <;> omega
      · simp [v0, idx] at hge; omega
    unfold lowerCompileSuffix; dsimp only
    cases hq : Φ.qprefix[idx] with
    | all =>
      have hhead_nd : ([(v0, PortKind.r0, 0), (v0, .r1, 1), (v0, .f01, 0), (v0, .f10, 0)]).Nodup := by
        simp [List.nodup_cons]
      have hnd' : (progPorts (.forallVar v0 0 1 (lowerCompileSuffix Φ r (by omega)))).Nodup := by
        simp only [progPorts, List.nodup_append]
        refine ⟨hhead_nd, hnd, ?_⟩
        intro a ha b hb hab; subst hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact hnot_in_rest .r0 0 (Or.inr (Or.inr (by simp [v0, hq]))) hb
        · exact hnot_in_rest .r1 1 (Or.inr (Or.inr (by simp [v0, hq]))) hb
        · exact hnot_in_rest .f01 0 (Or.inl ⟨rfl, rfl⟩) hb
        · exact hnot_in_rest .f10 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hb
      refine ⟨hnd', fun v k s => ?_⟩
      simp only [progPorts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, hmem]
      constructor
      · rintro ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | (hCl | ⟨hge, hk⟩))
        · exact Or.inr ⟨le_rfl, Or.inr (Or.inr (by change match Φ.qprefix[idx] with | .all => _ | .ex => _; rw [hq]; exact Or.inl ⟨rfl, rfl⟩))⟩
        · exact Or.inr ⟨le_rfl, Or.inr (Or.inr (by change match Φ.qprefix[idx] with | .all => _ | .ex => _; rw [hq]; exact Or.inr ⟨rfl, rfl⟩))⟩
        · exact Or.inr ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨le_rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact Or.inl hCl
        · exact Or.inr ⟨by omega, hk⟩
      · rintro (hCl | ⟨hge, hk⟩)
        · exact Or.inr (Or.inl hCl)
        · by_cases heq : v.val = idx
          · have hv0 : v = v0 := Fin.ext heq; subst hv0
            simp only [v0, hq] at hk
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
            · exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inr ⟨by omega, hk⟩)
    | ex =>
      have hnd' : (progPorts (.seq2 (.choice .noop (.port v0 .f01 0))
          (.seq2 (lowerCompileSuffix Φ r (by omega))
            (.choice (.port v0 .r0 0) (.port v0 .f10 0))))).Nodup := by
        simp only [progPorts, List.nil_append, List.singleton_append, List.nodup_cons,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          List.nodup_append]
        refine ⟨?_, hnd, ?_, ?_⟩
        · rintro (hIn | ⟨_, h, _⟩ | ⟨_, h, _⟩)
          · exact hnot_in_rest .f01 0 (Or.inl ⟨rfl, rfl⟩) hIn
          · cases h
          · cases h
        · simp
        · intro a ha b hb hab; subst hab
          rcases hb with rfl | rfl
          · exact hnot_in_rest .r0 0 (Or.inr (Or.inr (by simp [v0, hq]))) ha
          · exact hnot_in_rest .f10 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha
      refine ⟨hnd', fun v k s => ?_⟩
      simp only [progPorts, List.nil_append, List.singleton_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq, hmem]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | (hCl | ⟨hge, hk⟩) | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact Or.inr ⟨le_rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl hCl
        · exact Or.inr ⟨by omega, hk⟩
        · exact Or.inr ⟨le_rfl, Or.inr (Or.inr (by change match Φ.qprefix[idx] with | .all => _ | .ex => _; rw [hq]; exact ⟨rfl, rfl⟩))⟩
        · exact Or.inr ⟨le_rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · rintro (hCl | ⟨hge, hk⟩)
        · exact Or.inr (Or.inl (Or.inl hCl))
        · by_cases heq : v.val = idx
          · have hv0 : v = v0 := Fin.ext heq; subst hv0
            simp only [v0, hq] at hk
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨by omega, hk⟩))

theorem progPorts_compileProg_nodup (Φ : QBF) :
    (progPorts (lowerCompileProg Φ)).Nodup :=
  (progPorts_compileSuffix_nodup_and_mem Φ Φ.qprefix.length le_rfl).1

theorem mem_progPorts_compileProg_iff (Φ : QBF)
    (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ) :
    (v, k, s) ∈ progPorts (lowerCompileProg Φ) ↔
      (k = .f01 ∧ s = 0) ∨ (k = .f10 ∧ s = 0) ∨
      ∃ (hs : s < (lowerBitReads Φ v).length),
        k = if ((lowerBitReads Φ v)[s]'hs).pol then .r1 else .r0 := by
  have h := (progPorts_compileSuffix_nodup_and_mem Φ Φ.qprefix.length le_rfl).2 v k s
  unfold lowerCompileProg
  rw [h, mem_progPorts_compileClauses_iff]
  simp only [Nat.sub_self, Nat.zero_le, true_and]
  constructor
  · rintro (⟨hs, _, hk⟩ | (h1 | h2 | h3))
    · exact Or.inr (Or.inr ⟨hs, hk⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · cases hq : Φ.qprefix[v.val] with
      | all =>
        simp only [hq] at h3
        have hlen : 2 ≤ (lowerBitReads Φ v).length := by
          rw [lowerBitReads_eq, hq]; simp
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨by omega, by simp [lowerBitReads_eq, hq, LowerReadLoc.pol]⟩)
        · exact Or.inr (Or.inr ⟨by omega, by simp [lowerBitReads_eq, hq, LowerReadLoc.pol]⟩)
      | ex =>
        simp only [hq] at h3
        have hlen : 1 ≤ (lowerBitReads Φ v).length := by
          rw [lowerBitReads_eq, hq]; simp
        rcases h3 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨by omega, by simp [lowerBitReads_eq, hq, LowerReadLoc.pol]⟩)
  · rintro (h1 | h2 | ⟨hs, rfl⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · cases hq : Φ.qprefix[v.val] with
      | all =>
        by_cases hs2 : 2 ≤ s
        · exact Or.inl ⟨hs, hs2, rfl⟩
        · have hcases : s = 0 ∨ s = 1 := by omega
          rcases hcases with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (by simp [lowerBitReads_eq, hq, LowerReadLoc.pol])))
          · exact Or.inr (Or.inr (Or.inr (by simp [lowerBitReads_eq, hq, LowerReadLoc.pol])))
      | ex =>
        by_cases hs1 : 1 ≤ s
        · exact Or.inl ⟨hs, hs1, rfl⟩
        · have hs0 : s = 0 := by omega
          subst hs0
          exact Or.inr (Or.inr (Or.inr (by simp [lowerBitReads_eq, hq, LowerReadLoc.pol])))

/-- `v` occupies an outgoing slot (`lo` or `hi`) of `nd`. -/
def HTNode.isOut {C : Type*} (nd : HTNode C) (v : C) : Prop :=
  nd.lo = some v ∨ nd.hi = some v

theorem HTNode.mem_ins_iff {C : Type*} (nd : HTNode C) (v : C) :
    v ∈ nd.ins ↔ nd.isIn v := by
  rcases nd with ⟨si, wi, lo, hi⟩
  cases si <;> cases wi <;> simp [HTNode.ins, HTNode.isIn, optToList, eq_comm]

theorem HTNode.mem_outs_iff {C : Type*} (nd : HTNode C) (v : C) :
    v ∈ nd.outs ↔ nd.isOut v := by
  rcases nd with ⟨si, wi, lo, hi⟩
  cases lo <;> cases hi <;> simp [HTNode.outs, HTNode.isOut, optToList, eq_comm]

theorem HTNode.mem_neighbors_iff {C : Type*} (nd : HTNode C) (v : C) :
    v ∈ nd.neighbors ↔ nd.isIn v ∨ nd.isOut v := by
  simp [HTNode.neighbors, HTNode.mem_ins_iff, HTNode.mem_outs_iff]

/-- Build an `HTGraph` from `nodup` + strict orientation (`isOut u v ↔ isIn v u`). -/
def htGraphOfOriented {C : Type*} [Fintype C] [DecidableEq C]
    (node : C → HTNode C)
    (hnodup : ∀ u, (node u).neighbors.Nodup)
    (horient : ∀ u v, (node u).isOut v ↔ (node v).isIn u) :
    HTGraph C where
  node := node
  nodup := hnodup
  irrefl := fun u hu => by
    have hnd := (List.nodup_append.mp (hnodup u)).2.2 u
    rw [HTNode.mem_neighbors_iff] at hu
    rcases hu with hin | hout
    · exact hnd ((HTNode.mem_ins_iff _ _).mpr hin) u ((HTNode.mem_outs_iff _ _).mpr ((horient u u).mpr hin)) rfl
    · exact hnd ((HTNode.mem_ins_iff _ _).mpr ((horient u u).mp hout)) u ((HTNode.mem_outs_iff _ _).mpr hout) rfl
  symm := fun u v huv => by
    rw [HTNode.mem_neighbors_iff] at huv ⊢
    rcases huv with hin | hout
    · exact Or.inr ((horient v u).mpr hin)
    · exact Or.inl ((horient u v).mp hout)
  noMutualIn := fun u v huv hvu => by
    have hnd := (List.nodup_append.mp (hnodup u)).2.2 v
    exact hnd ((HTNode.mem_ins_iff _ _).mpr huv) v
      ((HTNode.mem_outs_iff _ _).mpr ((horient u v).mpr hvu)) rfl

/-- Helper to prove `nd.neighbors.Nodup` from pairwise inequality of its 4 optional slots. -/
theorem HTNode.nodup_of_slots {C : Type*} (nd : HTNode C)
    (h12 : ∀ x, nd.si = some x → nd.wi ≠ some x)
    (h13 : ∀ x, nd.si = some x → nd.lo ≠ some x)
    (h14 : ∀ x, nd.si = some x → nd.hi ≠ some x)
    (h23 : ∀ x, nd.wi = some x → nd.lo ≠ some x)
    (h24 : ∀ x, nd.wi = some x → nd.hi ≠ some x)
    (h34 : ∀ x, nd.lo = some x → nd.hi ≠ some x) :
    nd.neighbors.Nodup := by
  rcases nd with ⟨si, wi, lo, hi⟩
  cases si <;> cases wi <;> cases lo <;> cases hi <;>
    simp_all [HTNode.neighbors, HTNode.ins, HTNode.outs, optToList, List.nodup_cons, eq_comm]

/-- Helper: `lowerPortLookup` returns injective `Raw4V → LowerModV M` functions. -/
theorem lowerPortLookup_injective {n : ℕ} (M : Prog n) (v : Fin n) (k : PortKind) (s : ℕ)
    (f : Raw4V → LowerModV M) (hf : lowerPortLookup M v k s = some f) :
    Function.Injective f := by
  induction M with
  | noop => simp [lowerPortLookup] at hf
  | fail => simp [lowerPortLookup] at hf
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf
    injection hf with h; subst h; exact Sum.inr_injective
  | seq2 m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      intro x y hab
      exact ih0 f0 h0 (Sum.inl.inj (Sum.inr.inj hab))
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      intro x y hab
      exact ih1 f1 h1 (Sum.inr.inj (Sum.inr.inj hab))
  | choice m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      intro x y hab
      exact ih0 f0 h0 (Sum.inl.inj (Sum.inr.inj hab))
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      intro x y hab
      exact ih1 f1 h1 (Sum.inr.inj (Sum.inr.inj hab))
  | forallVar v' s0 s1 body ih =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf
    · injection hf with h; subst h; intro x y hab; exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)))).2
    · injection hf with h; subst h; intro x y hab; exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)))).2
    · injection hf with h; subst h; intro x y hab; exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)))).2
    · injection hf with h; subst h; intro x y hab; exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hab)))).2
    · rw [Option.map_eq_some_iff] at hf
      rcases hf with ⟨fb, hb, rfl⟩
      intro x y hab
      exact ih fb hb (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hab)))

/-- Distinct `(v, k, s)` ports map to disjoint `LowerModV` vertices. -/
theorem lowerPortLookup_disjoint {n : ℕ} (M : Prog n)
    (v1 v2 : Fin n) (k1 k2 : PortKind) (s1 s2 : ℕ)
    (f1 f2 : Raw4V → LowerModV M)
    (hf1 : lowerPortLookup M v1 k1 s1 = some f1)
    (hf2 : lowerPortLookup M v2 k2 s2 = some f2)
    (r1 r2 : Raw4V) (heq : f1 r1 = f2 r2) :
    v1 = v2 ∧ k1 = k2 ∧ s1 = s2 ∧ r1 = r2 := by
  induction M with
  | noop => simp [lowerPortLookup] at hf1
  | fail => simp [lowerPortLookup] at hf1
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf1 hf2
    split_ifs at hf1 with h1
    split_ifs at hf2 with h2
    injection hf1 with h1'; injection hf2 with h2'
    subst h1'; subst h2'
    exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2,
      Sum.inr.inj heq⟩
  | seq2 m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf1 hf2
    cases h1 : lowerPortLookup m0 v1 k1 s1 <;> rw [h1] at hf1
    · rw [Option.map_eq_some_iff] at hf1; rcases hf1 with ⟨g1, hg1, rfl⟩
      cases h2 : lowerPortLookup m0 v2 k2 s2 <;> rw [h2] at hf2
      · rw [Option.map_eq_some_iff] at hf2; rcases hf2 with ⟨g2, hg2, rfl⟩
        exact ih1 g1 g2 hg1 hg2 (Sum.inr.inj (Sum.inr.inj heq))
      · injection hf2 with h2'; subst h2'; cases heq
    · injection hf1 with h1'; subst h1'
      cases h2 : lowerPortLookup m0 v2 k2 s2 <;> rw [h2] at hf2
      · rw [Option.map_eq_some_iff] at hf2; rcases hf2 with ⟨g2, _, rfl⟩; cases heq
      · injection hf2 with h2'; subst h2'
        exact ih0 _ _ h1 h2 (Sum.inl.inj (Sum.inr.inj heq))
  | choice m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf1 hf2
    cases h1 : lowerPortLookup m0 v1 k1 s1 <;> rw [h1] at hf1
    · rw [Option.map_eq_some_iff] at hf1; rcases hf1 with ⟨g1, hg1, rfl⟩
      cases h2 : lowerPortLookup m0 v2 k2 s2 <;> rw [h2] at hf2
      · rw [Option.map_eq_some_iff] at hf2; rcases hf2 with ⟨g2, hg2, rfl⟩
        exact ih1 g1 g2 hg1 hg2 (Sum.inr.inj (Sum.inr.inj heq))
      · injection hf2 with h2'; subst h2'; cases heq
    · injection hf1 with h1'; subst h1'
      cases h2 : lowerPortLookup m0 v2 k2 s2 <;> rw [h2] at hf2
      · rw [Option.map_eq_some_iff] at hf2; rcases hf2 with ⟨g2, _, rfl⟩; cases heq
      · injection hf2 with h2'; subst h2'
        exact ih0 _ _ h1 h2 (Sum.inl.inj (Sum.inr.inj heq))
  | forallVar v' s0 s1 body ih =>
    simp only [lowerPortLookup] at hf1 hf2
    split_ifs at hf1 with a1 a2 a3 a4 <;> split_ifs at hf2 with b1 b2 b3 b4
    all_goals try (injection hf1 with h1'; subst h1')
    all_goals try (injection hf2 with h2'; subst h2')
    all_goals try (rw [Option.map_eq_some_iff] at hf1; rcases hf1 with ⟨g1, hg1, rfl⟩)
    all_goals try (rw [Option.map_eq_some_iff] at hf2; rcases hf2 with ⟨g2, hg2, rfl⟩)
    all_goals try exact ih _ _ hg1 hg2 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq)))
    all_goals
      have h := Sum.inr.inj (Sum.inr.inj heq)
      cases h <;> exact ⟨by simp_all, by simp_all, by simp_all, rfl⟩

/-- Local `nodup` for `sinkHTNode`. -/
theorem sinkHTNode_nodup {C : Type*} (embed : SinkV → C) (entry : C)
    (hinj : Function.Injective embed) (hdisj : ∀ s, embed s ≠ entry) (s : SinkV) :
    (sinkHTNode embed entry s).neighbors.Nodup := by
  cases s <;> apply HTNode.nodup_of_slots <;> intro x h1 h2 <;>
    simp only [sinkHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
    (try rw [← h1] at h2) <;>
    first
    | exact hdisj _ h2
    | exact hdisj _ h2.symm
    | exact absurd (hinj h2) (by decide)

/-- Local `nodup` for `callHTNode`. -/
theorem callHTNode_nodup {C : Type*} (embed : CallV → C) (caller mEnt mOut ret : C)
    (hinj : Function.Injective embed)
    (hcaller : ∀ u, embed u ≠ caller) (hmEnt : ∀ u, embed u ≠ mEnt)
    (hmOut : ∀ u, embed u ≠ mOut) (hret : ∀ u, embed u ≠ ret) (u : CallV) :
    (callHTNode embed caller mEnt mOut ret u).neighbors.Nodup := by
  cases u with
  | so s =>
    exact sinkHTNode_nodup (fun x => embed (.so x)) (embed (.logic .o0))
      (fun x y h => by cases hinj h; rfl) (fun s h => by cases hinj h) s
  | sg s =>
    exact sinkHTNode_nodup (fun x => embed (.sg x)) (embed (.logic .g_hi))
      (fun x y h => by cases hinj h; rfl) (fun s h => by cases hinj h) s
  | sr s =>
    exact sinkHTNode_nodup (fun x => embed (.sr x)) (embed (.logic .r1))
      (fun x y h => by cases hinj h; rfl) (fun s h => by cases hinj h) s
  | logic x =>
    cases x <;> apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
      simp only [callHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
      (try rw [← h1] at h2) <;>
      first
      | exact hcaller _ h2
      | exact hcaller _ h2.symm
      | exact hmEnt _ h2
      | exact hmEnt _ h2.symm
      | exact hmOut _ h2
      | exact hmOut _ h2.symm
      | exact hret _ h2
      | exact hret _ h2.symm
      | exact absurd (hinj h2) (by decide)

/-- Local `nodup` for `raw4HTNode`. -/
theorem raw4HTNode_nodup {C : Type*} (embed : Raw4V → C) (cE cO tv tu : C)
    (hinj : Function.Injective embed)
    (hcE : ∀ u, embed u ≠ cE) (hcO : ∀ u, embed u ≠ cO)
    (htv : ∀ u, embed u ≠ tv) (htu : ∀ u, embed u ≠ tu) (u : Raw4V) :
    (raw4HTNode embed cE cO tv tu u).neighbors.Nodup := by
  cases u with
  | sr s =>
    exact sinkHTNode_nodup (fun x => embed (.sr x)) (embed .a)
      (fun x y h => by cases hinj h; rfl) (fun s h => by cases hinj h) s
  | ent | a | c | out =>
    apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
      simp only [raw4HTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
      (try rw [← h1] at h2) <;>
      first
      | exact hcE _ h2 | exact hcE _ h2.symm
      | exact hcO _ h2 | exact hcO _ h2.symm
      | exact htv _ h2 | exact htv _ h2.symm
      | exact htu _ h2 | exact htu _ h2.symm
      | exact absurd (hinj h2) (by decide)

/-- Helper for `ringFin`: `i + 1` and `i - 1` (mod `L`) are distinct when `6 ≤ L` and `1 ≤ i < L`. -/
theorem ringFin_succ_ne_pred {L : ℕ} (hL : 6 ≤ L) (hL0 : 0 < L) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < L) :
    ringFin hL0 (i + 1) ≠ ringFin hL0 (i - 1) := by
  intro h
  have hv : (i + 1) % L = (i - 1) % L := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt (by omega : i - 1 < L)] at hv
  by_cases hlast : i + 1 < L
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have hEq : i + 1 = L := by omega
    rw [hEq, Nat.mod_self] at hv; omega

/-- Helper for `ringFin`: `i + 1` and `i + L - 1` (mod `L`) are distinct when `6 ≤ L` and `i < L`. -/
theorem ringFin_succ_ne_prev {L : ℕ} (hL : 6 ≤ L) (hL0 : 0 < L) {i : ℕ} (hi : i < L) :
    ringFin hL0 (i + 1) ≠ ringFin hL0 (i + L - 1) := by
  intro h
  have hv : (i + 1) % L = (i + L - 1) % L := congrArg Fin.val h
  by_cases hi0 : i = 0
  · subst hi0
    rw [Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt (by omega : 0 + L - 1 < L)] at hv
    omega
  · have hmod : (i + L - 1) % L = i - 1 := by
      have : i + L - 1 = (i - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hv
    exact ringFin_succ_ne_pred hL hL0 (by omega) hi (Fin.ext (by
      simpa [ringFin, Nat.mod_eq_of_lt (by omega : i - 1 < L)] using hv))

/-- Local `nodup` for `modHTNode`. -/
theorem modHTNode_nodup {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C)
    (hinj : Function.Injective embed)
    (hcaller : ∀ u, embed u ≠ caller)
    (hret : ∀ u, embed u ≠ ret)
    (htargets : ∀ v k s u, embed u ≠ (bitTargets v k s).1 ∧ embed u ≠ (bitTargets v k s).2)
    (u : LowerModV M) :
    (modHTNode bitTargets M embed caller ret u).neighbors.Nodup := by
  induction M generalizing C with
  | noop =>
    cases u <;> apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
      simp only [modHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
      (try rw [← h1] at h2) <;>
      first | exact hcaller _ h2 | exact hcaller _ h2.symm
            | exact hret _ h2 | exact hret _ h2.symm
  | fail =>
    cases u with
    | sink s =>
      exact sinkHTNode_nodup (fun x => embed (.sink x)) (embed .inp)
        (fun x y h => by cases hinj h; rfl) (fun s h => by cases hinj h) s
    | ent | inp | om | out =>
      apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
        simp only [modHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
        (try rw [← h1] at h2) <;>
        first | exact hcaller _ h2 | exact hcaller _ h2.symm
              | exact hret _ h2 | exact hret _ h2.symm
              | (have := hinj h2; cases this)
  | port v k s =>
    rcases u with u | u
    · exact callHTNode_nodup (fun x => embed (.inl x)) caller
        (embed (.inr .ent)) (embed (.inr .out)) ret
        (fun x y h => by cases hinj h; rfl)
        (fun x => hcaller (.inl x)) (fun x h => by cases hinj h)
        (fun x h => by cases hinj h) (fun x => hret (.inl x)) u
    · exact raw4HTNode_nodup (fun x => embed (.inr x))
        (embed (.inl (.logic .E))) (embed (.inl (.logic .O)))
        (bitTargets v k s).1 (bitTargets v k s).2
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h)
        (fun x => (htargets v k s (.inr x)).1) (fun x => (htargets v k s (.inr x)).2) u
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · exact callHTNode_nodup (fun x => embed (.inl x)) caller
        (embed (.inr (.inl (LowerModV.ent m0))))
        (embed (.inr (.inl (LowerModV.out m0))))
        (embed (.inr (.inr (LowerModV.ent m1))))
        (fun x y h => by cases hinj h; rfl)
        (fun x => hcaller (.inl x)) (fun x h => by cases hinj h)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
    · exact ih0 bitTargets (fun x => embed (.inr (.inl x)))
        (embed (.inl (.logic .E))) (embed (.inl (.logic .O)))
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h)
        (fun v k s x => htargets v k s (.inr (.inl x))) u
    · exact ih1 bitTargets (fun x => embed (.inr (.inr x)))
        (embed (.inl (.logic .B))) ret
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x => hret (.inr (.inr x)))
        (fun v k s x => htargets v k s (.inr (.inr x))) u
  | choice m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · cases u <;> apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
        simp only [modHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
        (try rw [← h1] at h2) <;>
        first | exact hcaller _ h2 | exact hcaller _ h2.symm
              | exact hret _ h2 | exact hret _ h2.symm
              | (have := hinj h2; cases this)
    · exact ih0 bitTargets (fun x => embed (.inr (.inl x)))
        (embed (.inl .inp)) (embed (.inl .out))
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h)
        (fun v k s x => htargets v k s (.inr (.inl x))) u
    · exact ih1 bitTargets (fun x => embed (.inr (.inr x)))
        (embed (.inl .inp)) (embed (.inl .out))
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h)
        (fun v k s x => htargets v k s (.inr (.inr x))) u
  | forallVar v s0 s1 body ih =>
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · cases u <;> apply HTNode.nodup_of_slots <;> intro y h1 h2 <;>
        simp only [modHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
        (try rw [← h1] at h2) <;>
        (have := hinj h2; cases this)
    · cases idx with
      | cb =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.cb, x))))
          (embed (.inl .di)) (embed (.inr (.inr (.inr (LowerModV.ent body)))))
          (embed (.inr (.inr (.inr (LowerModV.out body))))) (embed (.inl .be))
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
      | c1 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.c1, x))))
          caller (embed (.inl .de))
          (embed (.inr (.inl (.p0, .logic .B)))) (embed (.inr (.inl (.c2, .logic .A))))
          (fun x y h => by cases hinj h; rfl)
          (fun x => hcaller _) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
      | c2 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.c2, x))))
          (embed (.inr (.inl (.c1, .logic .B)))) (embed (.inr (.inr (.inl (.p2, .ent)))))
          (embed (.inr (.inr (.inl (.p2, .out))))) (embed (.inr (.inl (.c3, .logic .A))))
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
      | c3 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.c3, x))))
          (embed (.inr (.inl (.c2, .logic .B)))) (embed (.inl .de))
          (embed (.inr (.inl (.p1, .logic .B)))) (embed (.inr (.inl (.c4, .logic .A))))
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
      | c4 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.c4, x))))
          (embed (.inr (.inl (.c3, .logic .B)))) (embed (.inr (.inr (.inl (.p3, .ent)))))
          (embed (.inr (.inr (.inl (.p3, .out))))) ret
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x => hret _) u
      | p0 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.p0, x))))
          (embed (.inl .bi)) (embed (.inr (.inr (.inl (.p0, .ent)))))
          (embed (.inr (.inr (.inl (.p0, .out))))) (embed (.inr (.inl (.c1, .logic .O))))
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
      | p1 =>
        exact callHTNode_nodup (fun x => embed (.inr (.inl (.p1, x))))
          (embed (.inl .bi)) (embed (.inr (.inr (.inl (.p1, .ent)))))
          (embed (.inr (.inr (.inl (.p1, .out))))) (embed (.inr (.inl (.c3, .logic .O))))
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h) u
    · cases idx with
      | p0 =>
        exact raw4HTNode_nodup (fun x => embed (.inr (.inr (.inl (.p0, x)))))
          (embed (.inr (.inl (.p0, .logic .E)))) (embed (.inr (.inl (.p0, .logic .O))))
          (bitTargets v .r0 s0).1 (bitTargets v .r0 s0).2
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x => (htargets v .r0 s0 _).1) (fun x => (htargets v .r0 s0 _).2) u
      | p1 =>
        exact raw4HTNode_nodup (fun x => embed (.inr (.inr (.inl (.p1, x)))))
          (embed (.inr (.inl (.p1, .logic .E)))) (embed (.inr (.inl (.p1, .logic .O))))
          (bitTargets v .r1 s1).1 (bitTargets v .r1 s1).2
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x => (htargets v .r1 s1 _).1) (fun x => (htargets v .r1 s1 _).2) u
      | p2 =>
        exact raw4HTNode_nodup (fun x => embed (.inr (.inr (.inl (.p2, x)))))
          (embed (.inr (.inl (.c2, .logic .E)))) (embed (.inr (.inl (.c2, .logic .O))))
          (bitTargets v .f01 0).1 (bitTargets v .f01 0).2
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x => (htargets v .f01 0 _).1) (fun x => (htargets v .f01 0 _).2) u
      | p3 =>
        exact raw4HTNode_nodup (fun x => embed (.inr (.inr (.inl (.p3, x)))))
          (embed (.inr (.inl (.c4, .logic .E)))) (embed (.inr (.inl (.c4, .logic .O))))
          (bitTargets v .f10 0).1 (bitTargets v .f10 0).2
          (fun x y h => by cases hinj h; rfl)
          (fun x h => by cases hinj h) (fun x h => by cases hinj h)
          (fun x => (htargets v .f10 0 _).1) (fun x => (htargets v .f10 0 _).2) u
    · exact ih bitTargets (fun x => embed (.inr (.inr (.inr x))))
        (embed (.inr (.inl (.cb, .logic .E)))) (embed (.inr (.inl (.cb, .logic .O))))
        (fun x y h => by cases hinj h; rfl)
        (fun x h => by cases hinj h) (fun x h => by cases hinj h)
        (fun v' k s x => htargets v' k s (.inr (.inr (.inr x)))) u

/-- Helper: `lowerPortCore` always produces a module vertex `.inr (.inl _)`, never `.inr (.inr _)`. -/
theorem lowerPortCore_ne_bit (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ)
    (r : Raw4V) (v' : Fin Φ.qprefix.length) (b : BitV (lowerBitLen Φ v')) :
    lowerPortCore Φ v k s r ≠ some (.inr (.inr ⟨v', b⟩)) := by
  unfold lowerPortCore
  cases lowerPortLookup (lowerCompileProg Φ) v k s <;> simp

/-- Helper: distinct `(k1, k2)` port cores are never equal. -/
theorem lowerPortCore_ne_of_kind_ne (Φ : QBF) (v : Fin Φ.qprefix.length)
    (k1 k2 : PortKind) (hk : k1 ≠ k2) (s1 s2 : ℕ) (r1 r2 : Raw4V) (x : LowerCoreV Φ)
    (h1 : lowerPortCore Φ v k1 s1 r1 = some x) (h2 : lowerPortCore Φ v k2 s2 r2 = some x) :
    False := by
  unfold lowerPortCore at h1 h2
  rw [Option.map_eq_some_iff] at h1 h2
  rcases h1 with ⟨f1, hf1, rfl⟩
  rcases h2 with ⟨f2, hf2, heq⟩
  have hdisj := lowerPortLookup_disjoint (lowerCompileProg Φ) v v k1 k2 s1 s2 f1 f2 hf1 hf2 r1 r2
    (Sum.inl.inj (Sum.inr.inj heq.symm))
  exact hk hdisj.2.1

/-- Local `nodup` for `bitHTNode`. -/
theorem bitHTNode_nodup (Φ : QBF) (v : Fin Φ.qprefix.length) (b : BitV (lowerBitLen Φ v)) :
    (bitHTNode Φ v b).neighbors.Nodup := by
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  cases b with
  | sl1 s =>
    exact sinkHTNode_nodup (C := LowerCoreV Φ)
      (fun x => Sum.inr (Sum.inr ⟨v, .sl1 x⟩)) (Sum.inr (Sum.inr ⟨v, .l1⟩))
      (fun x y h => by cases h; rfl) (fun s h => by cases h) s
  | l1 =>
    apply HTNode.nodup_of_slots <;> intro x h1 h2 <;>
      simp only [bitHTNode, Option.some.injEq, reduceCtorEq] at h1 h2 <;>
      (try rw [← h1] at h2) <;> cases h2
  | l0 =>
    apply HTNode.nodup_of_slots <;> intro x h1 h2 <;>
      simp only [bitHTNode, Option.some.injEq] at h1 h2 <;>
      (try subst h1) <;> (try subst h2) <;>
      first
      | exact lowerPortCore_ne_bit Φ v .f01 0 .c v _ h1
      | exact lowerPortCore_ne_bit Φ v .f01 0 .c v _ h2
      | (cases h2)
  | ring idx =>
    have hi := idx.isLt
    unfold bitHTNode
    dsimp only
    split_ifs with h0 h1 h3 h4 h5 <;> apply HTNode.nodup_of_slots <;> intro x hA hB <;>
      simp only [Option.some.injEq, reduceCtorEq] at hA hB <;>
      (try subst hA) <;> (try subst hB) <;>
      first
      | exact lowerPortCore_ne_of_kind_ne Φ v .f01 .f10 (by decide) 0 0 .a .a x hA hB
      | exact lowerPortCore_ne_bit Φ v _ _ _ v _ hA
      | exact lowerPortCore_ne_bit Φ v _ _ _ v _ hB
      | (cases hB)
      | (simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, BitV.ring.injEq] at hB
         first
         | exact ringFin_succ_ne_pred hL6 (by omega) (by omega) hi hB.symm
         | exact ringFin_succ_ne_prev hL6 (by omega) hi hB.symm)

/-- Global `nodup` for `lowerHTNode Φ`. -/
theorem lowerHTNode_nodup (Φ : QBF) (u : LowerCoreV Φ) :
    (lowerHTNode Φ u).neighbors.Nodup := by
  rcases u with r | u | ⟨v, b⟩
  · cases r <;> apply HTNode.nodup_of_slots <;>
      (intro x h1 h2; simp only [lowerHTNode, Option.some.injEq, reduceCtorEq] at h1 h2;
       try rw [← h1] at h2; cases h2)
  · exact modHTNode_nodup (C := LowerCoreV Φ) _ (lowerCompileProg Φ)
      (fun x => Sum.inr (Sum.inl x)) (Sum.inl .src) (Sum.inl .fin)
      (fun x y h => by cases h; rfl)
      (fun x h => by cases h) (fun x h => by cases h)
      (fun v k s x => ⟨(fun h => by cases h), (fun h => by cases h)⟩) u
  · exact bitHTNode_nodup Φ v b

/-- Local outgoing-to-incoming orientation for `sinkHTNode`. -/
theorem sinkHTNode_isOut {C : Type*} (embed : SinkV → C) (entry : C) (s : SinkV) (y : C)
    (h : (sinkHTNode embed entry s).isOut y) :
    ∃ s', y = embed s' ∧ (sinkHTNode embed entry s').isIn (embed s) := by
  cases s <;> simp only [sinkHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, false_or, or_false] at h
  · subst h; exact ⟨.a, rfl, by simp [sinkHTNode, HTNode.isIn]⟩
  · subst h; exact ⟨.b, rfl, by simp [sinkHTNode, HTNode.isIn]⟩
  · subst h; exact ⟨.c, rfl, by simp [sinkHTNode, HTNode.isIn]⟩
  · subst h; exact ⟨.a, rfl, by simp [sinkHTNode, HTNode.isIn]⟩

/-- Local incoming-to-outgoing orientation for `sinkHTNode`. -/
theorem sinkHTNode_isIn {C : Type*} (embed : SinkV → C) (entry : C) (s : SinkV) (y : C)
    (h : (sinkHTNode embed entry s).isIn y) :
    (s = .d ∧ y = entry) ∨
      ∃ s', y = embed s' ∧ (sinkHTNode embed entry s').isOut (embed s) := by
  cases s <;> simp only [sinkHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
  · exact Or.inl ⟨rfl, h.symm⟩
  · rcases h with rfl | rfl
    · exact Or.inr ⟨.d, rfl, by simp [sinkHTNode, HTNode.isOut]⟩
    · exact Or.inr ⟨.c, rfl, by simp [sinkHTNode, HTNode.isOut]⟩
  · subst h; exact Or.inr ⟨.a, rfl, by simp [sinkHTNode, HTNode.isOut]⟩
  · subst h; exact Or.inr ⟨.b, rfl, by simp [sinkHTNode, HTNode.isOut]⟩

/-- Local outgoing-to-incoming orientation for `callHTNode`. -/
theorem callHTNode_isOut {C : Type*} (embed : CallV → C) (caller mEnt mOut ret : C)
    (u : CallV) (y : C) (h : (callHTNode embed caller mEnt mOut ret u).isOut y) :
    (u = .logic .E ∧ y = mEnt) ∨ (u = .logic .B ∧ y = ret) ∨
      ∃ u', y = embed u' ∧ (callHTNode embed caller mEnt mOut ret u').isIn (embed u) := by
  cases u with
  | so s =>
    rcases sinkHTNode_isOut (fun x => embed (.so x)) (embed (.logic .o0)) s y h with ⟨s', rfl, hin⟩
    exact Or.inr (Or.inr ⟨.so s', rfl, hin⟩)
  | sg s =>
    rcases sinkHTNode_isOut (fun x => embed (.sg x)) (embed (.logic .g_hi)) s y h with ⟨s', rfl, hin⟩
    exact Or.inr (Or.inr ⟨.sg s', rfl, hin⟩)
  | sr s =>
    rcases sinkHTNode_isOut (fun x => embed (.sr x)) (embed (.logic .r1)) s y h with ⟨s', rfl, hin⟩
    exact Or.inr (Or.inr ⟨.sr s', rfl, hin⟩)
  | logic x =>
    cases x <;>
      simp only [callHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, false_or, or_false] at h <;>
      (try rcases h with rfl | rfl)
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | (refine Or.inr (Or.inr ⟨_, rfl, ?_⟩); simp [callHTNode, sinkHTNode, HTNode.isIn])

/-- Local incoming-to-outgoing orientation for `callHTNode`. -/
theorem callHTNode_isIn {C : Type*} (embed : CallV → C) (caller mEnt mOut ret : C)
    (u : CallV) (y : C) (h : (callHTNode embed caller mEnt mOut ret u).isIn y) :
    (u = .logic .A ∧ y = caller) ∨ (u = .logic .O ∧ y = mOut) ∨
      ∃ u', y = embed u' ∧ (callHTNode embed caller mEnt mOut ret u').isOut (embed u) := by
  cases u with
  | so s =>
    rcases sinkHTNode_isIn (fun x => embed (.so x)) (embed (.logic .o0)) s y h with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
    · exact Or.inr (Or.inr ⟨.logic .o0, rfl, by simp [callHTNode, HTNode.isOut]⟩)
    · exact Or.inr (Or.inr ⟨.so s', rfl, hout⟩)
  | sg s =>
    rcases sinkHTNode_isIn (fun x => embed (.sg x)) (embed (.logic .g_hi)) s y h with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
    · exact Or.inr (Or.inr ⟨.logic .g_hi, rfl, by simp [callHTNode, HTNode.isOut]⟩)
    · exact Or.inr (Or.inr ⟨.sg s', rfl, hout⟩)
  | sr s =>
    rcases sinkHTNode_isIn (fun x => embed (.sr x)) (embed (.logic .r1)) s y h with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
    · exact Or.inr (Or.inr ⟨.logic .r1, rfl, by simp [callHTNode, HTNode.isOut]⟩)
    · exact Or.inr (Or.inr ⟨.sr s', rfl, hout⟩)
  | logic x =>
    cases x <;>
      simp only [callHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, false_or, or_false] at h <;>
      (try rcases h with rfl | rfl)
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | (refine Or.inr (Or.inr ⟨_, rfl, ?_⟩); simp [callHTNode, HTNode.isOut])

/-- Local outgoing-to-incoming orientation for `raw4HTNode`. -/
theorem raw4HTNode_isOut {C : Type*} (embed : Raw4V → C) (cE cO tv tu : C)
    (u : Raw4V) (y : C) (h : (raw4HTNode embed cE cO tv tu u).isOut y) :
    (u = .a ∧ y = tv) ∨ (u = .out ∧ y = cO) ∨
      ∃ u', y = embed u' ∧ (raw4HTNode embed cE cO tv tu u').isIn (embed u) := by
  cases u with
  | sr s =>
    rcases sinkHTNode_isOut (fun x => embed (.sr x)) (embed .a) s y h with ⟨s', rfl, hin⟩
    exact Or.inr (Or.inr ⟨.sr s', rfl, hin⟩)
  | ent | a | c | out =>
    simp only [raw4HTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, or_false] at h
    (try rcases h with rfl | rfl)
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | (refine Or.inr (Or.inr ⟨_, rfl, ?_⟩); simp [raw4HTNode, sinkHTNode, HTNode.isIn])

/-- Local incoming-to-outgoing orientation for `raw4HTNode`. -/
theorem raw4HTNode_isIn {C : Type*} (embed : Raw4V → C) (cE cO tv tu : C)
    (u : Raw4V) (y : C) (h : (raw4HTNode embed cE cO tv tu u).isIn y) :
    (u = .ent ∧ y = cE) ∨ (u = .c ∧ y = tu) ∨
      ∃ u', y = embed u' ∧ (raw4HTNode embed cE cO tv tu u').isOut (embed u) := by
  cases u with
  | sr s =>
    rcases sinkHTNode_isIn (fun x => embed (.sr x)) (embed .a) s y h with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
    · exact Or.inr (Or.inr ⟨.a, rfl, by simp [raw4HTNode, HTNode.isOut]⟩)
    · exact Or.inr (Or.inr ⟨.sr s', rfl, hout⟩)
  | ent | a | c | out =>
    simp only [raw4HTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
    (try rcases h with rfl | rfl)
    all_goals first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | (refine Or.inr (Or.inr ⟨_, rfl, ?_⟩); simp [raw4HTNode, HTNode.isOut])

/-- Module entry vertex always has `caller` as an incoming neighbor. -/
theorem modHTNode_ent_isIn {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C) :
    (modHTNode bitTargets M embed caller ret (LowerModV.ent M)).isIn caller := by
  cases M <;> simp [modHTNode, LowerModV.ent, callHTNode, HTNode.isIn]

/-- Module exit vertex always has `ret` as an outgoing neighbor. -/
theorem modHTNode_out_isOut {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C) :
    (modHTNode bitTargets M embed caller ret (LowerModV.out M)).isOut ret := by
  induction M generalizing C with
  | noop | fail | port _ _ _ | choice _ _ | forallVar _ _ _ _ =>
    simp [modHTNode, LowerModV.out, callHTNode, HTNode.isOut]
  | seq2 m0 m1 _ ih1 =>
    exact ih1 bitTargets (fun x => embed (.inr (.inr x))) (embed (.inl (.logic .B))) ret

/-- Any looked-up port's `.a` vertex has `(bitTargets v k s).1` as an outgoing neighbor. -/
theorem modHTNode_port_a_isOut {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C)
    (v : Fin n) (k : PortKind) (s : ℕ) (f : Raw4V → LowerModV M)
    (hf : lowerPortLookup M v k s = some f) :
    (modHTNode bitTargets M embed caller ret (f .a)).isOut (bitTargets v k s).1 := by
  induction M generalizing C with
  | noop | fail => simp [lowerPortLookup] at hf
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩
    injection hf with h; subst h
    simp [modHTNode, raw4HTNode, HTNode.isOut]
  | seq2 m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      exact ih0 bitTargets _ _ _ f0 h0
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      exact ih1 bitTargets _ _ _ f1 h1
  | choice m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      exact ih0 bitTargets _ _ _ f0 h0
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      exact ih1 bitTargets _ _ _ f1 h1
  | forallVar v' s0 s1 body ih =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h1 h2 h3 h4
    · rcases h1 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isOut]
    · rcases h2 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isOut]
    · rcases h3 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isOut]
    · rcases h4 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isOut]
    · rw [Option.map_eq_some_iff] at hf
      rcases hf with ⟨fb, hb, rfl⟩
      exact ih bitTargets _ _ _ fb hb

/-- Any looked-up port's `.c` vertex has `(bitTargets v k s).2` as an incoming neighbor. -/
theorem modHTNode_port_c_isIn {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C)
    (v : Fin n) (k : PortKind) (s : ℕ) (f : Raw4V → LowerModV M)
    (hf : lowerPortLookup M v k s = some f) :
    (modHTNode bitTargets M embed caller ret (f .c)).isIn (bitTargets v k s).2 := by
  induction M generalizing C with
  | noop | fail => simp [lowerPortLookup] at hf
  | port v' k' s' =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h
    rcases h with ⟨rfl, rfl, rfl⟩
    injection hf with h; subst h
    simp [modHTNode, raw4HTNode, HTNode.isIn]
  | seq2 m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      exact ih0 bitTargets _ _ _ f0 h0
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      exact ih1 bitTargets _ _ _ f1 h1
  | choice m0 m1 ih0 ih1 =>
    simp only [lowerPortLookup] at hf
    cases h0 : lowerPortLookup m0 v k s with
    | some f0 =>
      rw [h0] at hf; injection hf with h; subst h
      exact ih0 bitTargets _ _ _ f0 h0
    | none =>
      rw [h0, Option.map_eq_some_iff] at hf
      rcases hf with ⟨f1, h1, rfl⟩
      exact ih1 bitTargets _ _ _ f1 h1
  | forallVar v' s0 s1 body ih =>
    simp only [lowerPortLookup] at hf
    split_ifs at hf with h1 h2 h3 h4
    · rcases h1 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isIn]
    · rcases h2 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isIn]
    · rcases h3 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isIn]
    · rcases h4 with ⟨rfl, rfl, rfl⟩; injection hf with h; subst h
      simp [modHTNode, raw4HTNode, HTNode.isIn]
    · rw [Option.map_eq_some_iff] at hf
      rcases hf with ⟨fb, hb, rfl⟩
      exact ih bitTargets _ _ _ fb hb

/-- Module-level outgoing-to-incoming orientation (requires `progPorts M` nodup). -/
theorem modHTNode_isOut {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (hnodup : (progPorts M).Nodup)
    (embed : LowerModV M → C) (caller ret : C)
    (u : LowerModV M) (y : C)
    (h : (modHTNode bitTargets M embed caller ret u).isOut y) :
    (u = LowerModV.out M ∧ y = ret) ∨
      (∃ v k s f, lowerPortLookup M v k s = some f ∧ u = f .a ∧ y = (bitTargets v k s).1) ∨
      ∃ u', y = embed u' ∧ (modHTNode bitTargets M embed caller ret u').isIn (embed u) := by
  induction M generalizing C with
  | noop =>
    cases u <;> simp only [modHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, or_false] at h
    · exact Or.inr (Or.inr ⟨NoopV.out, h.symm, by simp [modHTNode, HTNode.isIn]⟩)
    · exact Or.inl ⟨rfl, h.symm⟩
  | fail =>
    cases u with
    | sink s =>
      rcases sinkHTNode_isOut (fun x => embed (.sink x)) (embed .inp) s y h with ⟨s', rfl, hin⟩
      exact Or.inr (Or.inr ⟨.sink s', rfl, hin⟩)
    | ent | inp | om | out =>
      simp only [modHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, or_false] at h
      first
      | exact Or.inl ⟨rfl, h.symm⟩
      | (refine Or.inr (Or.inr ⟨_, h.symm, ?_⟩); simp [modHTNode, sinkHTNode, HTNode.isIn])
  | port v k s =>
    rcases u with u | u
    · rcases callHTNode_isOut (fun x => embed (.inl x)) caller (embed (.inr .ent))
          (embed (.inr .out)) ret u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inr .ent, rfl, by simp [modHTNode, raw4HTNode, HTNode.isIn]⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨.inl u', rfl, hin⟩)
    · rcases raw4HTNode_isOut (fun x => embed (.inr x)) (embed (.inl (.logic .E)))
          (embed (.inl (.logic .O))) (bitTargets v k s).1 (bitTargets v k s).2 u y h
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inl ⟨v, k, s, Sum.inr, by simp [lowerPortLookup], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inl (.logic .O), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
      · exact Or.inr (Or.inr ⟨.inr u', rfl, hin⟩)
  | seq2 m0 m1 ih0 ih1 =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨hn0, hn1, hdisj⟩
    rcases u with u | u | u
    · rcases callHTNode_isOut (fun x => embed (.inl x)) caller
          (embed (.inr (.inl (LowerModV.ent m0)))) (embed (.inr (.inl (LowerModV.out m0))))
          (embed (.inr (.inr (LowerModV.ent m1)))) u y h
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inr (.inl (LowerModV.ent m0)), rfl, modHTNode_ent_isIn _ m0 _ _ _⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr (LowerModV.ent m1)), rfl, modHTNode_ent_isIn _ m1 _ _ _⟩)
      · exact Or.inr (Or.inr ⟨.inl u', rfl, hin⟩)
    · rcases ih0 bitTargets hn0 (fun x => embed (.inr (.inl x)))
          (embed (.inl (.logic .E))) (embed (.inl (.logic .O))) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inl (.logic .O), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
      · exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inl (f r)),
          by simp [lowerPortLookup, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl u'), rfl, hin⟩)
    · rcases ih1 bitTargets hn1 (fun x => embed (.inr (.inr x)))
          (embed (.inl (.logic .B))) ret u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · have hmem1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by simp [hf])
        have hnot0 : (v, k, s) ∉ progPorts m0 := fun h0 => hdisj _ h0 _ hmem1 rfl
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr hnot0
        exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inr (f r)),
          by simp [lowerPortLookup, hnone0, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr u'), rfl, hin⟩)
  | choice m0 m1 ih0 ih1 =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨hn0, hn1, hdisj⟩
    rcases u with u | u | u
    · cases u <;> simp only [modHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, false_or, or_false] at h
      · exact Or.inr (Or.inr ⟨.inl .inp, h.symm, by simp [modHTNode, HTNode.isIn]⟩)
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inr ⟨.inr (.inl (LowerModV.ent m0)), rfl, modHTNode_ent_isIn _ m0 _ _ _⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (LowerModV.ent m1)), rfl, modHTNode_ent_isIn _ m1 _ _ _⟩)
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr (Or.inr ⟨.inl .m, h.symm, by simp [modHTNode, HTNode.isIn]⟩)
    · rcases ih0 bitTargets hn0 (fun x => embed (.inr (.inl x)))
          (embed (.inl .inp)) (embed (.inl .out)) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inl .out, rfl, by simp [modHTNode, HTNode.isIn]⟩)
      · exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inl (f r)),
          by simp [lowerPortLookup, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl u'), rfl, hin⟩)
    · rcases ih1 bitTargets hn1 (fun x => embed (.inr (.inr x)))
          (embed (.inl .inp)) (embed (.inl .out)) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inl .out, rfl, by simp [modHTNode, HTNode.isIn]⟩)
      · have hmem1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by simp [hf])
        have hnot0 : (v, k, s) ∉ progPorts m0 := fun h0 => hdisj _ h0 _ hmem1 rfl
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr hnot0
        exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inr (f r)),
          by simp [lowerPortLookup, hnone0, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr u'), rfl, hin⟩)
  | forallVar v s0 s1 body ih =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hnb, hdisj⟩
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · cases u <;> simp only [modHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, false_or, or_false] at h
      · exact Or.inr (Or.inr ⟨.inl .di, h.symm, by simp [modHTNode, HTNode.isIn]⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, .logic .A)), h.symm, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
      · exact Or.inr (Or.inr ⟨.inl .bi, h.symm, by simp [modHTNode, HTNode.isIn]⟩)
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, .logic .A)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, .logic .A)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
    · cases idx with
      | cb =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inr (LowerModV.ent body))), rfl, modHTNode_ent_isIn _ body _ _ _⟩)
        · exact Or.inr (Or.inr ⟨.inl .be, rfl, by simp [modHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, u')), rfl, hin⟩)
      | c1 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inl .de, rfl, by simp [modHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, .logic .A)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c1, u')), rfl, hin⟩)
      | c2 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p2, .ent))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, .logic .A)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, u')), rfl, hin⟩)
      | c3 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inl .de, rfl, by simp [modHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c4, .logic .A)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, u')), rfl, hin⟩)
      | c4 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p3, .ent))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isIn]⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c4, u')), rfl, hin⟩)
      | p0 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p0, .ent))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c1, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, u')), rfl, hin⟩)
      | p1 =>
        rcases callHTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p1, .ent))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, u')), rfl, hin⟩)
    · cases idx with
      | p0 =>
        rcases raw4HTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inl ⟨v, .r0, s0, fun r => .inr (.inr (.inl (.p0, r))), by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p0, u'))), rfl, hin⟩)
      | p1 =>
        rcases raw4HTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inl ⟨v, .r1, s1, fun r => .inr (.inr (.inl (.p1, r))), by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p1, u'))), rfl, hin⟩)
      | p2 =>
        rcases raw4HTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inl ⟨v, .f01, 0, fun r => .inr (.inr (.inl (.p2, r))), by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p2, u'))), rfl, hin⟩)
      | p3 =>
        rcases raw4HTNode_isOut _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hin⟩
        · exact Or.inr (Or.inl ⟨v, .f10, 0, fun r => .inr (.inr (.inl (.p3, r))), by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c4, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p3, u'))), rfl, hin⟩)
    · rcases ih bitTargets hnb (fun x => embed (.inr (.inr (.inr x))))
          (embed (.inr (.inl (.cb, .logic .E)))) (embed (.inr (.inl (.cb, .logic .O)))) u y h
          with ⟨rfl, rfl⟩ | ⟨v', k', s', f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, .logic .O)), rfl, by simp [modHTNode, callHTNode, HTNode.isIn]⟩)
      · have hmem : (v', k', s') ∈ progPorts body :=
          (lowerPortLookup_isSome_iff body v' k' s').mp (by simp [hf])
        have hn1 : ¬(v = v' ∧ k' = .r0 ∧ s' = s0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn2 : ¬(v = v' ∧ k' = .r1 ∧ s' = s1) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn3 : ¬(v = v' ∧ k' = .f01 ∧ s' = 0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn4 : ¬(v = v' ∧ k' = .f10 ∧ s' = 0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        exact Or.inr (Or.inl ⟨v', k', s', fun r => .inr (.inr (.inr (f r))),
          by simp [lowerPortLookup, hn1, hn2, hn3, hn4, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr (.inr u')), rfl, hin⟩)

/-- Module-level incoming-to-outgoing orientation (requires `progPorts M` nodup). -/
theorem modHTNode_isIn {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (hnodup : (progPorts M).Nodup)
    (embed : LowerModV M → C) (caller ret : C)
    (u : LowerModV M) (y : C)
    (h : (modHTNode bitTargets M embed caller ret u).isIn y) :
    (u = LowerModV.ent M ∧ y = caller) ∨
      (∃ v k s f, lowerPortLookup M v k s = some f ∧ u = f .c ∧ y = (bitTargets v k s).2) ∨
      ∃ u', y = embed u' ∧ (modHTNode bitTargets M embed caller ret u').isOut (embed u) := by
  induction M generalizing C with
  | noop =>
    cases u <;> simp only [modHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr (Or.inr ⟨NoopV.ent, h.symm, by simp [modHTNode, HTNode.isOut]⟩)
  | fail =>
    cases u with
    | sink s =>
      rcases sinkHTNode_isIn (fun x => embed (.sink x)) (embed .inp) s y h
          with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inp, rfl, by simp [modHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.sink s', rfl, hout⟩)
    | om => simp [modHTNode, HTNode.isIn] at h
    | ent | inp | out =>
      simp only [modHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
      first
      | exact Or.inl ⟨rfl, h.symm⟩
      | (refine Or.inr (Or.inr ⟨_, h.symm, ?_⟩); simp [modHTNode, HTNode.isOut])
  | port v k s =>
    rcases u with u | u
    · rcases callHTNode_isIn (fun x => embed (.inl x)) caller (embed (.inr .ent))
          (embed (.inr .out)) ret u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨.inr .out, rfl, by simp [modHTNode, raw4HTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.inl u', rfl, hout⟩)
    · rcases raw4HTNode_isIn (fun x => embed (.inr x)) (embed (.inl (.logic .E)))
          (embed (.inl (.logic .O))) (bitTargets v k s).1 (bitTargets v k s).2 u y h
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inl (.logic .E), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inl ⟨v, k, s, Sum.inr, by simp [lowerPortLookup], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr u', rfl, hout⟩)
  | seq2 m0 m1 ih0 ih1 =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨hn0, hn1, hdisj⟩
    rcases u with u | u | u
    · rcases callHTNode_isIn (fun x => embed (.inl x)) caller
          (embed (.inr (.inl (LowerModV.ent m0)))) (embed (.inr (.inl (LowerModV.out m0))))
          (embed (.inr (.inr (LowerModV.ent m1)))) u y h
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨.inr (.inl (LowerModV.out m0)), rfl, modHTNode_out_isOut _ m0 _ _ _⟩)
      · exact Or.inr (Or.inr ⟨.inl u', rfl, hout⟩)
    · rcases ih0 bitTargets hn0 (fun x => embed (.inr (.inl x)))
          (embed (.inl (.logic .E))) (embed (.inl (.logic .O))) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inl (.logic .E), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inl (f r)),
          by simp [lowerPortLookup, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl u'), rfl, hout⟩)
    · rcases ih1 bitTargets hn1 (fun x => embed (.inr (.inr x)))
          (embed (.inl (.logic .B))) ret u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inl (.logic .B), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · have hmem1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by simp [hf])
        have hnot0 : (v, k, s) ∉ progPorts m0 := fun h0 => hdisj _ h0 _ hmem1 rfl
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr hnot0
        exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inr (f r)),
          by simp [lowerPortLookup, hnone0, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr u'), rfl, hout⟩)
  | choice m0 m1 ih0 ih1 =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨hn0, hn1, hdisj⟩
    rcases u with u | u | u
    · cases u <;> simp only [modHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
      · exact Or.inl ⟨rfl, h.symm⟩
      · exact Or.inr (Or.inr ⟨.inl ChoiceV.ent, h.symm, by simp [modHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.inl ChoiceV.out, h.symm, by simp [modHTNode, HTNode.isOut]⟩)
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inr ⟨.inr (.inl (LowerModV.out m0)), rfl, modHTNode_out_isOut _ m0 _ _ _⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (LowerModV.out m1)), rfl, modHTNode_out_isOut _ m1 _ _ _⟩)
    · rcases ih0 bitTargets hn0 (fun x => embed (.inr (.inl x)))
          (embed (.inl .inp)) (embed (.inl .out)) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inl .inp, rfl, by simp [modHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inl (f r)),
          by simp [lowerPortLookup, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl u'), rfl, hout⟩)
    · rcases ih1 bitTargets hn1 (fun x => embed (.inr (.inr x)))
          (embed (.inl .inp)) (embed (.inl .out)) u y h
          with ⟨rfl, rfl⟩ | ⟨v, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inl .inp, rfl, by simp [modHTNode, HTNode.isOut]⟩)
      · have hmem1 : (v, k, s) ∈ progPorts m1 :=
          (lowerPortLookup_isSome_iff m1 v k s).mp (by simp [hf])
        have hnot0 : (v, k, s) ∉ progPorts m0 := fun h0 => hdisj _ h0 _ hmem1 rfl
        have hnone0 : lowerPortLookup m0 v k s = none :=
          (lowerPortLookup_eq_none_iff m0 v k s).mpr hnot0
        exact Or.inr (Or.inl ⟨v, k, s, fun r => .inr (.inr (f r)),
          by simp [lowerPortLookup, hnone0, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr u'), rfl, hout⟩)
  | forallVar v s0 s1 body ih =>
    simp only [progPorts, List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hnb, hdisj⟩
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · cases u <;> simp only [modHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
      · rcases h with rfl | rfl
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c1, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.inl .de, h.symm, by simp [modHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, .logic .B)), h.symm, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · exact Or.inr (Or.inr ⟨.inl .be, h.symm, by simp [modHTNode, HTNode.isOut]⟩)
    · cases idx with
      | cb =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inl .di, rfl, by simp [modHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inr (LowerModV.out body))), rfl, modHTNode_out_isOut _ body _ _ _⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, u')), rfl, hout⟩)
      | c1 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, .logic .B)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c1, u')), rfl, hout⟩)
      | c2 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c1, .logic .B)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p2, .out))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, u')), rfl, hout⟩)
      | c3 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, .logic .B)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, .logic .B)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, u')), rfl, hout⟩)
      | c4 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c3, .logic .B)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p3, .out))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c4, u')), rfl, hout⟩)
      | p0 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inl .bi, rfl, by simp [modHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p0, .out))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, u')), rfl, hout⟩)
      | p1 =>
        rcases callHTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inl .bi, rfl, by simp [modHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p1, .out))), rfl, by simp [modHTNode, raw4HTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, u')), rfl, hout⟩)
    · cases idx with
      | p0 =>
        rcases raw4HTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p0, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inl ⟨v, .r0, s0, fun r => .inr (.inr (.inl (.p0, r))),
            by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p0, u'))), rfl, hout⟩)
      | p1 =>
        rcases raw4HTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.p1, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inl ⟨v, .r1, s1, fun r => .inr (.inr (.inl (.p1, r))),
            by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p1, u'))), rfl, hout⟩)
      | p2 =>
        rcases raw4HTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c2, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inl ⟨v, .f01, 0, fun r => .inr (.inr (.inl (.p2, r))),
            by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p2, u'))), rfl, hout⟩)
      | p3 =>
        rcases raw4HTNode_isIn _ _ _ _ _ u y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u', rfl, hout⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl (.c4, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
        · exact Or.inr (Or.inl ⟨v, .f10, 0, fun r => .inr (.inr (.inl (.p3, r))),
            by simp [lowerPortLookup], rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inr (.inl (.p3, u'))), rfl, hout⟩)
    · rcases ih bitTargets hnb (fun x => embed (.inr (.inr (.inr x))))
          (embed (.inr (.inl (.cb, .logic .E)))) (embed (.inr (.inl (.cb, .logic .O)))) u y h
          with ⟨rfl, rfl⟩ | ⟨v', k', s', f, hf, rfl, rfl⟩ | ⟨u', rfl, hout⟩
      · exact Or.inr (Or.inr ⟨.inr (.inl (.cb, .logic .E)), rfl, by simp [modHTNode, callHTNode, HTNode.isOut]⟩)
      · have hmem : (v', k', s') ∈ progPorts body :=
          (lowerPortLookup_isSome_iff body v' k' s').mp (by simp [hf])
        have hn1 : ¬(v = v' ∧ k' = .r0 ∧ s' = s0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn2 : ¬(v = v' ∧ k' = .r1 ∧ s' = s1) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn3 : ¬(v = v' ∧ k' = .f01 ∧ s' = 0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        have hn4 : ¬(v = v' ∧ k' = .f10 ∧ s' = 0) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hdisj _ (by simp) _ hmem rfl
        exact Or.inr (Or.inl ⟨v', k', s', fun r => .inr (.inr (.inr (f r))),
          by simp [lowerPortLookup, hn1, hn2, hn3, hn4, hf], rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inr (.inr u')), rfl, hout⟩)

/-- Helper: `ringFin` of `i % L` equals `⟨i, hi⟩` when `i < L`. -/
theorem ringFin_of_lt {L : ℕ} (hL : 0 < L) {i : ℕ} (hi : i < L) :
    ringFin hL i = ⟨i, hi⟩ := by
  ext; exact Nat.mod_eq_of_lt hi

/-- Helper: `ringFin hL (i + L - 1) = ringFin hL (i - 1)` when `1 ≤ i`. -/
theorem ringFin_add_sub_one {L : ℕ} (hL : 0 < L) {i : ℕ} (hi : 1 ≤ i) :
    ringFin hL (i + L - 1) = ringFin hL (i - 1) := by
  ext
  simp only [ringFin]
  have : i + L - 1 = (i - 1) + L := by omega
  rw [this, Nat.add_mod_right]

/-- Every ring vertex `i ≥ 1` has `B (i + 1)` as an incoming neighbor (`si`). -/
theorem bitHTNode_ring_isIn_succ (Φ : QBF) (v : Fin Φ.qprefix.length)
    (idx : Fin (lowerBitLen Φ v)) (hi1 : 1 ≤ idx.val) :
    (bitHTNode Φ v (.ring idx)).isIn
      (.inr (.inr ⟨v, .ring (ringFin (by unfold lowerBitLen; omega) (idx.val + 1))⟩)) := by
  unfold bitHTNode
  dsimp only
  have hne0 : idx.val ≠ 0 := by omega
  rw [if_neg hne0]
  by_cases h1 : idx.val = 1
  · rw [if_pos h1, h1]; simp [HTNode.isIn, ringFin]
  · rw [if_neg h1]
    split_ifs <;> simp [HTNode.isIn, ringFin]

/-- Every ring vertex `i ≥ 2` has `B (i - 1)` as an outgoing neighbor (`lo` or `hi`). -/
theorem bitHTNode_ring_isOut_pred (Φ : QBF) (v : Fin Φ.qprefix.length)
    (idx : Fin (lowerBitLen Φ v)) (hi2 : 2 ≤ idx.val) :
    (bitHTNode Φ v (.ring idx)).isOut
      (.inr (.inr ⟨v, .ring (ringFin (by unfold lowerBitLen; omega) (idx.val - 1))⟩)) := by
  unfold bitHTNode
  dsimp only
  have hne0 : idx.val ≠ 0 := by omega
  have hne1 : idx.val ≠ 1 := by omega
  rw [if_neg hne0, if_neg hne1]
  split_ifs <;> simp [HTNode.isOut, ringFin_add_sub_one _ (by omega : 1 ≤ idx.val)]

/-- If port `(v, k, s)` is looked up as `f`, its bit target `tv` has `f .a` as an incoming neighbor. -/
theorem bitHTNode_target1_isIn (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v k s = some f) :
    (bitHTNode Φ v (lowerPortTargets Φ v k s).1).isIn (.inr (.inl (f .a))) := by
  have hmem : (v, k, s) ∈ progPorts (lowerCompileProg Φ) :=
    (lowerPortLookup_isSome_iff _ v k s).mp (by simp [hf])
  have hspec := (mem_progPorts_compileProg_iff Φ v k s).mp hmem
  have hLdef : lowerBitLen Φ v = 4 * (lowerBitReads Φ v).length + 6 := rfl
  cases k with
  | f01 =>
    simp only [reduceCtorEq, false_and, false_or, true_and] at hspec
    rcases hspec with rfl | ⟨hs, hbad⟩
    · simp [lowerPortTargets, bitHTNode, HTNode.isIn, lowerPortCore, hf, ringFin]
    · split_ifs at hbad
  | f10 =>
    simp only [reduceCtorEq, false_and, false_or, true_and] at hspec
    rcases hspec with rfl | ⟨hs, hbad⟩
    · simp [lowerPortTargets, bitHTNode, HTNode.isIn, lowerPortCore, hf, ringFin]
    · split_ifs at hbad
  | r0 =>
    simp only [reduceCtorEq, false_and, false_or] at hspec
    rcases hspec with ⟨hs, hpol⟩
    have hpf : ((lowerBitReads Φ v)[s]'hs).pol = false := by
      cases hp : ((lowerBitReads Φ v)[s]'hs).pol
      · rfl
      · simp [hp] at hpol
    have hlt : 4 * s + 4 < lowerBitLen Φ v := by omega
    have hdiv : (4 * s + 1) / 4 = s := by omega
    have hne0 : 4 * s + 4 ≠ 0 := by omega
    have hne1 : 4 * s + 4 ≠ 1 := by omega
    have h3 : 3 ≤ 4 * s + 4 ∧ (4 * s + 4 - 3) / 4 < (lowerBitReads Φ v).length := by omega
    simp only [lowerPortTargets, bitHTNode, ringFin, Nat.mod_eq_of_lt hlt]
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    simp [hdiv, hpf, HTNode.isIn, lowerPortCore, hf]
  | r1 =>
    simp only [reduceCtorEq, false_and, false_or] at hspec
    rcases hspec with ⟨hs, hpol⟩
    have hpt : ((lowerBitReads Φ v)[s]'hs).pol = true := by
      cases hp : ((lowerBitReads Φ v)[s]'hs).pol
      · simp [hp] at hpol
      · rfl
    have hlt : 4 * s + 5 < lowerBitLen Φ v := by omega
    have hdiv : (4 * s + 2) / 4 = s := by omega
    have hne0 : 4 * s + 5 ≠ 0 := by omega
    have hne1 : 4 * s + 5 ≠ 1 := by omega
    have h3 : 3 ≤ 4 * s + 5 ∧ (4 * s + 5 - 3) / 4 < (lowerBitReads Φ v).length := by omega
    simp only [lowerPortTargets, bitHTNode, ringFin, Nat.mod_eq_of_lt hlt]
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    simp [hdiv, hpt, HTNode.isIn, lowerPortCore, hf]

/-- If port `(v, k, s)` is looked up as `f`, its bit target `tu` has `f .c` as an outgoing neighbor. -/
theorem bitHTNode_target2_isOut (Φ : QBF) (v : Fin Φ.qprefix.length) (k : PortKind) (s : ℕ)
    (f : Raw4V → LowerModV (lowerCompileProg Φ))
    (hf : lowerPortLookup (lowerCompileProg Φ) v k s = some f) :
    (bitHTNode Φ v (lowerPortTargets Φ v k s).2).isOut (.inr (.inl (f .c))) := by
  have hmem : (v, k, s) ∈ progPorts (lowerCompileProg Φ) :=
    (lowerPortLookup_isSome_iff _ v k s).mp (by simp [hf])
  have hspec := (mem_progPorts_compileProg_iff Φ v k s).mp hmem
  have hLdef : lowerBitLen Φ v = 4 * (lowerBitReads Φ v).length + 6 := rfl
  cases k with
  | f01 =>
    simp only [reduceCtorEq, false_and, false_or, true_and] at hspec
    rcases hspec with rfl | ⟨hs, hbad⟩
    · simp [lowerPortTargets, bitHTNode, HTNode.isOut, lowerPortCore, hf]
    · split_ifs at hbad
  | f10 =>
    simp only [reduceCtorEq, false_and, false_or, true_and] at hspec
    rcases hspec with rfl | ⟨hs, hbad⟩
    · have hlt : 1 < lowerBitLen Φ v := by omega
      simp [lowerPortTargets, bitHTNode, HTNode.isOut, lowerPortCore, hf, ringFin,
        Nat.mod_eq_of_lt hlt]
    · split_ifs at hbad
  | r0 =>
    simp only [reduceCtorEq, false_and, false_or] at hspec
    rcases hspec with ⟨hs, hpol⟩
    have hpf : ((lowerBitReads Φ v)[s]'hs).pol = false := by
      cases hp : ((lowerBitReads Φ v)[s]'hs).pol
      · rfl
      · simp [hp] at hpol
    have hlt : 4 * s + 3 < lowerBitLen Φ v := by omega
    have hdiv : (4 * s) / 4 = s := by omega
    have hne0 : 4 * s + 3 ≠ 0 := by omega
    have hne1 : 4 * s + 3 ≠ 1 := by omega
    have h3 : 3 ≤ 4 * s + 3 ∧ (4 * s + 3 - 3) / 4 < (lowerBitReads Φ v).length := by omega
    simp only [lowerPortTargets, bitHTNode, ringFin, Nat.mod_eq_of_lt hlt]
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    simp [hdiv, hpf, HTNode.isOut, lowerPortCore, hf]
  | r1 =>
    simp only [reduceCtorEq, false_and, false_or] at hspec
    rcases hspec with ⟨hs, hpol⟩
    have hpt : ((lowerBitReads Φ v)[s]'hs).pol = true := by
      cases hp : ((lowerBitReads Φ v)[s]'hs).pol
      · simp [hp] at hpol
      · rfl
    have hlt : 4 * s + 4 < lowerBitLen Φ v := by omega
    have hdiv : (4 * s + 1) / 4 = s := by omega
    have hne0 : 4 * s + 4 ≠ 0 := by omega
    have hne1 : 4 * s + 4 ≠ 1 := by omega
    have h3 : 3 ≤ 4 * s + 4 ∧ (4 * s + 4 - 3) / 4 < (lowerBitReads Φ v).length := by omega
    simp only [lowerPortTargets, bitHTNode, ringFin, Nat.mod_eq_of_lt hlt]
    rw [if_neg hne0, if_neg hne1, dif_pos h3]
    simp [hdiv, hpt, HTNode.isOut, lowerPortCore, hf]

/-- Helper: predecessor ring vertex `idx - 1` has `idx` as incoming neighbor for `2 ≤ idx < L`. -/
theorem bitHTNode_pred_isIn (Φ : QBF) (v : Fin Φ.qprefix.length)
    (idx : Fin (lowerBitLen Φ v)) (hi2 : 2 ≤ idx.val) :
    (lowerHTNode Φ (.inr (.inr ⟨v, .ring (ringFin (by unfold lowerBitLen; omega) (idx.val - 1))⟩))).isIn
      (.inr (.inr ⟨v, .ring idx⟩)) := by
  have hi := idx.isLt
  have hL0 : 0 < lowerBitLen Φ v := by unfold lowerBitLen; omega
  have hstep := bitHTNode_ring_isIn_succ Φ v (ringFin hL0 (idx.val - 1)) (by
    simp [ringFin, Nat.mod_eq_of_lt (by omega : idx.val - 1 < lowerBitLen Φ v)]; omega)
  have hmod : ringFin hL0 ((ringFin hL0 (idx.val - 1)).val + 1) = idx := by
    ext; simp [ringFin, Nat.mod_eq_of_lt (by omega : idx.val - 1 < lowerBitLen Φ v),
      show idx.val - 1 + 1 = idx.val by omega, Nat.mod_eq_of_lt hi]
  rw [hmod] at hstep; exact hstep

/-- Helper: successor ring vertex `idx + 1` (mod `L`) has `idx` as outgoing neighbor for `1 ≤ idx < L`. -/
theorem bitHTNode_succ_isOut (Φ : QBF) (v : Fin Φ.qprefix.length)
    (idx : Fin (lowerBitLen Φ v)) (hi1 : 1 ≤ idx.val) :
    (lowerHTNode Φ (.inr (.inr ⟨v, .ring (ringFin (by unfold lowerBitLen; omega) (idx.val + 1))⟩))).isOut
      (.inr (.inr ⟨v, .ring idx⟩)) := by
  have hi := idx.isLt
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hL0 : 0 < lowerBitLen Φ v := by omega
  by_cases hlast : idx.val + 1 < lowerBitLen Φ v
  · have hstep := bitHTNode_ring_isOut_pred Φ v (ringFin hL0 (idx.val + 1)) (by
      simp [ringFin, Nat.mod_eq_of_lt hlast]; omega)
    have hmod : ringFin hL0 ((ringFin hL0 (idx.val + 1)).val - 1) = idx := by
      ext; simp [ringFin, Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt hi]
    rw [hmod] at hstep; exact hstep
  · have heqL : idx.val + 1 = lowerBitLen Φ v := by omega
    have hmod0 : ringFin hL0 (idx.val + 1) = ringFin hL0 0 := by
      ext; simp [ringFin, heqL]
    have hidxL : idx = ringFin hL0 (lowerBitLen Φ v - 1) := by
      ext; simp [ringFin, Nat.mod_eq_of_lt (by omega : lowerBitLen Φ v - 1 < lowerBitLen Φ v)]; omega
    rw [hmod0, hidxL]; simp [lowerHTNode, bitHTNode, HTNode.isOut, ringFin]

/-- Outgoing-to-incoming orientation for `bitHTNode`. -/
theorem bitHTNode_isOut (Φ : QBF) (v : Fin Φ.qprefix.length)
    (b : BitV (lowerBitLen Φ v)) (y : LowerCoreV Φ)
    (h : (bitHTNode Φ v b).isOut y) :
    (lowerHTNode Φ y).isIn (.inr (.inr ⟨v, b⟩)) := by
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hL0 : 0 < lowerBitLen Φ v := by omega
  have hLdef : lowerBitLen Φ v = 4 * (lowerBitReads Φ v).length + 6 := rfl
  cases b with
  | sl1 s =>
    rcases sinkHTNode_isOut (C := LowerCoreV Φ) (fun x => .inr (.inr ⟨v, .sl1 x⟩))
        (.inr (.inr ⟨v, .l1⟩)) s y h with ⟨s', rfl, hin⟩
    exact hin
  | l1 =>
    simp only [bitHTNode, HTNode.isOut, Option.some.injEq] at h
    rcases h with rfl | rfl <;> simp [lowerHTNode, bitHTNode, sinkHTNode, HTNode.isIn]
  | l0 =>
    simp only [bitHTNode, HTNode.isOut, Option.some.injEq] at h
    rcases h with hport | rfl
    · unfold lowerPortCore at hport
      rw [Option.map_eq_some_iff] at hport
      rcases hport with ⟨f, hf, rfl⟩
      exact modHTNode_port_c_isIn _ (lowerCompileProg Φ) _ _ _ v .f01 0 f hf
    · simp [lowerHTNode, bitHTNode, HTNode.isIn, ringFin,
        Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ v)]
  | ring idx =>
    have hi := idx.isLt
    unfold bitHTNode at h
    dsimp only at h
    by_cases h0 : idx.val = 0
    · rw [if_pos h0] at h
      have hidx0 : idx = ringFin hL0 0 := by ext; simp [ringFin, h0]
      simp only [HTNode.isOut, Option.some.injEq] at h
      rcases h with rfl | rfl
      · rw [hidx0]
        have hstep := bitHTNode_ring_isIn_succ Φ v (ringFin hL0 (lowerBitLen Φ v - 1)) (by
          simp [ringFin, Nat.mod_eq_of_lt (by omega : lowerBitLen Φ v - 1 < lowerBitLen Φ v)]; omega)
        have hmod : ringFin hL0 ((ringFin hL0 (lowerBitLen Φ v - 1)).val + 1) = ringFin hL0 0 := by
          ext; simp [ringFin, Nat.mod_eq_of_lt (by omega : lowerBitLen Φ v - 1 < lowerBitLen Φ v),
            show lowerBitLen Φ v - 1 + 1 = lowerBitLen Φ v by omega]
        rw [hmod] at hstep; exact hstep
      · rw [hidx0]; simp [lowerHTNode, bitHTNode, HTNode.isIn]
    · rw [if_neg h0] at h
      by_cases h1 : idx.val = 1
      · rw [if_pos h1] at h
        have hidx1 : idx = ringFin hL0 1 := by
          ext; simp [ringFin, h1, Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ v)]
        simp only [HTNode.isOut, Option.some.injEq] at h
        rcases h with hport | rfl
        · unfold lowerPortCore at hport
          rw [Option.map_eq_some_iff] at hport
          rcases hport with ⟨f, hf, rfl⟩
          rw [hidx1]
          exact modHTNode_port_c_isIn _ (lowerCompileProg Φ) _ _ _ v .f10 0 f hf
        · rw [hidx1]; simp [lowerHTNode, bitHTNode, HTNode.isIn]
      · rw [if_neg h1] at h
        by_cases h3 : 3 ≤ idx.val ∧ (idx.val - 3) / 4 < (lowerBitReads Φ v).length
        · rw [dif_pos h3] at h
          set s := (idx.val - 3) / 4
          set pol := ((lowerBitReads Φ v)[s]'h3.2).pol
          set kind := if pol then PortKind.r1 else PortKind.r0
          set idxC := if pol then 4 * s + 5 else 4 * s + 4
          by_cases h4 : idx.val = idxC
          · rw [if_pos h4] at h
            simp only [HTNode.isOut, reduceCtorEq, false_or, Option.some.injEq] at h
            subst h; exact bitHTNode_pred_isIn Φ v idx (by omega)
          · rw [if_neg h4] at h
            by_cases h5 : idx.val + 1 = idxC
            · rw [if_pos h5] at h
              simp only [HTNode.isOut, Option.some.injEq] at h
              rcases h with rfl | hport
              · exact bitHTNode_pred_isIn Φ v idx (by omega)
              · unfold lowerPortCore at hport
                rw [Option.map_eq_some_iff] at hport
                rcases hport with ⟨f, hf, rfl⟩
                have hpc := modHTNode_port_c_isIn (C := LowerCoreV Φ)
                  (fun v k s => (Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v k s).1⟩),
                    Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v k s).2⟩)))
                  (lowerCompileProg Φ) (fun x => .inr (.inl x)) (.inl .src) (.inl .fin)
                  v kind s f hf
                have ht2 : (lowerPortTargets Φ v kind s).2 = .ring idx := by
                  cases hp : pol <;> simp only [kind, idxC, hp, Bool.false_eq_true, ↓reduceIte, lowerPortTargets] at h5 ⊢ <;>
                    (congr 1; apply Fin.ext; simp only [ringFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                dsimp only at hpc; rw [ht2] at hpc; exact hpc
            · rw [if_neg h5] at h
              simp only [HTNode.isOut, reduceCtorEq, or_false, Option.some.injEq] at h
              subst h; exact bitHTNode_pred_isIn Φ v idx (by omega)
        · rw [dif_neg h3] at h
          simp only [HTNode.isOut, reduceCtorEq, or_false, Option.some.injEq] at h
          subst h
          rw [ringFin_add_sub_one hL0 (by omega : 1 ≤ idx.val)]
          exact bitHTNode_pred_isIn Φ v idx (by omega)

/-- Incoming-to-outgoing orientation for `bitHTNode`. -/
theorem bitHTNode_isIn (Φ : QBF) (v : Fin Φ.qprefix.length)
    (b : BitV (lowerBitLen Φ v)) (y : LowerCoreV Φ)
    (h : (bitHTNode Φ v b).isIn y) :
    (lowerHTNode Φ y).isOut (.inr (.inr ⟨v, b⟩)) := by
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hL0 : 0 < lowerBitLen Φ v := by omega
  have hLdef : lowerBitLen Φ v = 4 * (lowerBitReads Φ v).length + 6 := rfl
  cases b with
  | sl1 s =>
    rcases sinkHTNode_isIn (C := LowerCoreV Φ) (fun x => .inr (.inr ⟨v, .sl1 x⟩))
        (.inr (.inr ⟨v, .l1⟩)) s y h with ⟨rfl, rfl⟩ | ⟨s', rfl, hout⟩
    · simp [lowerHTNode, bitHTNode, HTNode.isOut]
    · exact hout
  | l1 =>
    simp only [bitHTNode, HTNode.isIn, reduceCtorEq, or_false, Option.some.injEq] at h
    subst h
    simp [lowerHTNode, bitHTNode, HTNode.isOut, ringFin,
      Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ v)]
  | l0 =>
    simp only [bitHTNode, HTNode.isIn, Option.some.injEq] at h
    rcases h with rfl | rfl <;> simp [lowerHTNode, bitHTNode, HTNode.isOut, ringFin]
  | ring idx =>
    have hi := idx.isLt
    unfold bitHTNode at h
    dsimp only at h
    by_cases h0 : idx.val = 0
    · rw [if_pos h0] at h
      have hidx0 : idx = ringFin hL0 0 := by ext; simp [ringFin, h0]
      simp only [HTNode.isIn] at h
      rcases h with hport | hport
      · unfold lowerPortCore at hport
        rw [Option.map_eq_some_iff] at hport
        rcases hport with ⟨f, hf, rfl⟩
        rw [hidx0]
        exact modHTNode_port_a_isOut _ (lowerCompileProg Φ) _ _ _ v .f01 0 f hf
      · unfold lowerPortCore at hport
        rw [Option.map_eq_some_iff] at hport
        rcases hport with ⟨f, hf, rfl⟩
        rw [hidx0]
        exact modHTNode_port_a_isOut _ (lowerCompileProg Φ) _ _ _ v .f10 0 f hf
    · rw [if_neg h0] at h
      by_cases h1 : idx.val = 1
      · rw [if_pos h1] at h
        have hidx1 : idx = ringFin hL0 1 := by
          ext; simp [ringFin, h1, Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ v)]
        simp only [HTNode.isIn, Option.some.injEq] at h
        rcases h with rfl | rfl
        · have hstep := bitHTNode_succ_isOut Φ v idx (by omega)
          have h2 : idx.val + 1 = 2 := by omega
          rw [h2] at hstep; exact hstep
        · rw [hidx1]; simp [lowerHTNode, bitHTNode, HTNode.isOut]
      · rw [if_neg h1] at h
        by_cases h3 : 3 ≤ idx.val ∧ (idx.val - 3) / 4 < (lowerBitReads Φ v).length
        · rw [dif_pos h3] at h
          set s := (idx.val - 3) / 4
          set pol := ((lowerBitReads Φ v)[s]'h3.2).pol
          set kind := if pol then PortKind.r1 else PortKind.r0
          set idxC := if pol then 4 * s + 5 else 4 * s + 4
          by_cases h4 : idx.val = idxC
          · rw [if_pos h4] at h
            simp only [HTNode.isIn, Option.some.injEq] at h
            rcases h with rfl | hport
            · exact bitHTNode_succ_isOut Φ v idx (by omega)
            · unfold lowerPortCore at hport
              rw [Option.map_eq_some_iff] at hport
              rcases hport with ⟨f, hf, rfl⟩
              have hpa := modHTNode_port_a_isOut (C := LowerCoreV Φ)
                (fun v k s => (Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v k s).1⟩),
                  Sum.inr (Sum.inr ⟨v, (lowerPortTargets Φ v k s).2⟩)))
                (lowerCompileProg Φ) (fun x => .inr (.inl x)) (.inl .src) (.inl .fin)
                v kind s f hf
              have ht1 : (lowerPortTargets Φ v kind s).1 = .ring idx := by
                cases hp : pol <;> simp only [kind, idxC, hp, Bool.false_eq_true, ↓reduceIte, lowerPortTargets] at h4 ⊢ <;>
                  (congr 1; apply Fin.ext; simp only [ringFin]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
              dsimp only at hpa; rw [ht1] at hpa; exact hpa
          · rw [if_neg h4] at h
            split_ifs at h <;>
              (simp only [HTNode.isIn, reduceCtorEq, or_false, Option.some.injEq] at h;
               subst h; exact bitHTNode_succ_isOut Φ v idx (by omega))
        · rw [dif_neg h3] at h
          simp only [HTNode.isIn, reduceCtorEq, or_false, Option.some.injEq] at h
          subst h; exact bitHTNode_succ_isOut Φ v idx (by omega)

/-- Strict global orientation of `lowerHTNode Φ`: `u → v` iff `v ← u`. -/
theorem lowerHTNode_oriented (Φ : QBF) (u v : LowerCoreV Φ) :
    (lowerHTNode Φ u).isOut v ↔ (lowerHTNode Φ v).isIn u := by
  constructor
  · intro h
    rcases u with r | u | ⟨bv, b⟩
    · cases r <;> simp only [lowerHTNode, HTNode.isOut, Option.some.injEq, reduceCtorEq, or_false] at h
      · subst h; exact modHTNode_ent_isIn _ (lowerCompileProg Φ) _ _ _
      · subst h; simp [lowerHTNode, HTNode.isIn]
    · dsimp only [lowerHTNode] at h
      rcases modHTNode_isOut _ (lowerCompileProg Φ) (progPorts_compileProg_nodup Φ)
          (fun x => .inr (.inl x)) (.inl .src) (.inl .fin) u v h
          with ⟨rfl, rfl⟩ | ⟨bv, k, s, f, hf, rfl, rfl⟩ | ⟨u', rfl, hin⟩
      · simp [lowerHTNode, HTNode.isIn]
      · exact bitHTNode_target1_isIn Φ bv k s f hf
      · exact hin
    · exact bitHTNode_isOut Φ bv b v h
  · intro h
    rcases v with r | v | ⟨bv, b⟩
    · cases r <;> simp only [lowerHTNode, HTNode.isIn, Option.some.injEq, reduceCtorEq, or_false] at h
      · subst h; exact modHTNode_out_isOut _ (lowerCompileProg Φ) _ _ _
      · subst h; simp [lowerHTNode, HTNode.isOut]
    · dsimp only [lowerHTNode] at h
      rcases modHTNode_isIn _ (lowerCompileProg Φ) (progPorts_compileProg_nodup Φ)
          (fun x => .inr (.inl x)) (.inl .src) (.inl .fin) v u h
          with ⟨rfl, rfl⟩ | ⟨bv, k, s, f, hf, rfl, rfl⟩ | ⟨v', rfl, hout⟩
      · simp [lowerHTNode, HTNode.isOut]
      · exact bitHTNode_target2_isOut Φ bv k s f hf
      · exact hout
    · exact bitHTNode_isIn Φ bv b u h

/-- The complete verified `HTGraph` for any QBF `Φ`. -/
def lowerHT (Φ : QBF) : HTGraph (LowerCoreV Φ) :=
  htGraphOfOriented (lowerHTNode Φ) (lowerHTNode_nodup Φ) (lowerHTNode_oriented Φ)

/-! ### Section 6: Initial matching acceptance, unique single, and vertex-count bound -/

theorem sinkPartner_ne (s : SinkV) : sinkPartner s ≠ s := by
  cases s <;> decide

theorem callLogicPartner_ne (u : CallLogicV) : callLogicPartner u ≠ u := by
  cases u <;> decide

theorem callPartner_ne (u : CallV) : callPartner u ≠ u := by
  cases u with
  | logic x => intro h; exact callLogicPartner_ne x (CallV.logic.inj h)
  | so s => intro h; exact sinkPartner_ne s (CallV.so.inj h)
  | sg s => intro h; exact sinkPartner_ne s (CallV.sg.inj h)
  | sr s => intro h; exact sinkPartner_ne s (CallV.sr.inj h)

theorem raw4Partner_ne (u : Raw4V) : raw4Partner u ≠ u := by
  cases u with
  | sr s => intro h; exact sinkPartner_ne s (Raw4V.sr.inj h)
  | ent | a | c | out => decide

theorem forallCtrlPartner_ne (u : ForallCtrlV) : forallCtrlPartner u ≠ u := by
  cases u <;> decide

theorem modPartner_ne {n : ℕ} (M : Prog n) (u : LowerModV M) : modPartner M u ≠ u := by
  induction M with
  | noop => cases u <;> simp [modPartner]
  | fail =>
    cases u with
    | sink s => intro h; exact sinkPartner_ne s (FailV.sink.inj h)
    | ent | inp | om | out => simp [modPartner]
  | port _ _ _ =>
    rcases u with u | u
    · intro h; exact callPartner_ne u (Sum.inl.inj h)
    · intro h; exact raw4Partner_ne u (Sum.inr.inj h)
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · intro h; exact callPartner_ne u (Sum.inl.inj h)
    · intro h; exact ih0 u (Sum.inl.inj (Sum.inr.inj h))
    · intro h; exact ih1 u (Sum.inr.inj (Sum.inr.inj h))
  | choice m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · cases u <;> (intro h; cases Sum.inl.inj h)
    · intro h; exact ih0 u (Sum.inl.inj (Sum.inr.inj h))
    · intro h; exact ih1 u (Sum.inr.inj (Sum.inr.inj h))
  | forallVar _ _ _ body ih =>
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · intro h; exact forallCtrlPartner_ne u (Sum.inl.inj h)
    · intro h; exact callPartner_ne u (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
    · intro h; exact raw4Partner_ne u (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2
    · intro h; exact ih u (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))

theorem bitPartner_ne {L : ℕ} (hL : 6 ≤ L) (hEven : L % 2 = 0) (val : Bool) (b : BitV L) :
    bitPartner hL hEven val b ≠ b := by
  cases val
  · cases b with
    | sl1 s => intro h; exact sinkPartner_ne s (BitV.sl1.inj h)
    | l0 => simp [bitPartner]
    | l1 => simp [bitPartner]
    | ring i =>
      have hi := i.isLt
      intro h
      have hv := congrArg Fin.val (BitV.ring.inj h)
      simp only [bitRingPartner] at hv
      split_ifs at hv <;> dsimp at hv <;> omega
  · cases b with
    | sl1 s => intro h; exact sinkPartner_ne s (BitV.sl1.inj h)
    | l0 => simp [bitPartner]
    | l1 => simp [bitPartner]
    | ring i =>
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · simp [bitPartner, h0]
      · by_cases h1 : i.val = 1
        · simp [bitPartner, h1]
        · by_cases h2 : i.val % 2 = 0
          · intro h; have hv := congrArg Fin.val (BitV.ring.inj (by simpa [bitPartner, h0, h1, h2] using h)); dsimp at hv; omega
          · intro h; have hv := congrArg Fin.val (BitV.ring.inj (by simpa [bitPartner, h0, h1, h2] using h)); dsimp at hv; omega

/-- `lowerStart Φ` has `.inl .src` as its unique unmatched core vertex. -/
theorem lowerStart_uniqueSingle (Φ : QBF) : HTUniqueSingle (lowerStart Φ) := by
  refine ⟨.inl .src, fun u => ⟨fun h => ?_, by rintro rfl; rfl⟩⟩
  rcases u with r | u | ⟨v, b⟩
  · cases r
    · rfl
    · simp [lowerStart, lowerStartFun] at h
    · simp [lowerStart, lowerStartFun] at h
  · exfalso; exact modPartner_ne _ u (Sum.inl.inj (Sum.inr.inj h))
  · exfalso
    have hb : bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) false b = b := by
      simpa [lowerStart, lowerStartFun] using h
    exact bitPartner_ne _ _ false b hb

theorem sinkPartner_mem_neighbors {C : Type*} (embed : SinkV → C) (entry : C) (s : SinkV) :
    embed (sinkPartner s) ∈ (sinkHTNode embed entry s).neighbors := by
  rw [HTNode.mem_neighbors_iff]
  cases s <;> simp [sinkPartner, sinkHTNode, HTNode.isIn, HTNode.isOut]

theorem callPartner_mem_neighbors {C : Type*} (embed : CallV → C) (caller mEnt mOut ret : C)
    (u : CallV) :
    embed (callPartner u) ∈ (callHTNode embed caller mEnt mOut ret u).neighbors := by
  cases u with
  | so s => exact sinkPartner_mem_neighbors (fun x => embed (.so x)) (embed (.logic .o0)) s
  | sg s => exact sinkPartner_mem_neighbors (fun x => embed (.sg x)) (embed (.logic .g_hi)) s
  | sr s => exact sinkPartner_mem_neighbors (fun x => embed (.sr x)) (embed (.logic .r1)) s
  | logic x =>
    rw [HTNode.mem_neighbors_iff]
    cases x <;> simp [callPartner, callLogicPartner, callHTNode, HTNode.isIn, HTNode.isOut]

theorem raw4Partner_mem_neighbors {C : Type*} (embed : Raw4V → C) (cE cO tv tu : C) (u : Raw4V) :
    embed (raw4Partner u) ∈ (raw4HTNode embed cE cO tv tu u).neighbors := by
  cases u with
  | sr s => exact sinkPartner_mem_neighbors (fun x => embed (.sr x)) (embed .a) s
  | ent | a | c | out =>
    rw [HTNode.mem_neighbors_iff]
    simp [raw4Partner, raw4HTNode, HTNode.isIn, HTNode.isOut]

theorem modPartner_mem_neighbors {n : ℕ} {C : Type*}
    (bitTargets : Fin n → PortKind → ℕ → C × C)
    (M : Prog n) (embed : LowerModV M → C) (caller ret : C) (u : LowerModV M) :
    embed (modPartner M u) ∈ (modHTNode bitTargets M embed caller ret u).neighbors := by
  induction M generalizing C with
  | noop =>
    rw [HTNode.mem_neighbors_iff]
    cases u <;> simp [modPartner, modHTNode, HTNode.isIn, HTNode.isOut]
  | fail =>
    cases u with
    | sink s => exact sinkPartner_mem_neighbors (fun x => embed (.sink x)) (embed .inp) s
    | ent | inp | om | out =>
      rw [HTNode.mem_neighbors_iff]
      simp [modPartner, modHTNode, HTNode.isIn, HTNode.isOut]
  | port v k s =>
    rcases u with u | u
    · exact callPartner_mem_neighbors (fun x => embed (.inl x)) _ _ _ _ u
    · exact raw4Partner_mem_neighbors (fun x => embed (.inr x)) _ _ _ _ u
  | seq2 m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · exact callPartner_mem_neighbors (fun x => embed (.inl x)) _ _ _ _ u
    · exact ih0 bitTargets (fun x => embed (.inr (.inl x))) _ _ u
    · exact ih1 bitTargets (fun x => embed (.inr (.inr x))) _ _ u
  | choice m0 m1 ih0 ih1 =>
    rcases u with u | u | u
    · rw [HTNode.mem_neighbors_iff]
      cases u <;> simp [modPartner, modHTNode, HTNode.isIn, HTNode.isOut]
    · exact ih0 bitTargets (fun x => embed (.inr (.inl x))) _ _ u
    · exact ih1 bitTargets (fun x => embed (.inr (.inr x))) _ _ u
  | forallVar v s0 s1 body ih =>
    rcases u with u | ⟨idx, u⟩ | ⟨idx, u⟩ | u
    · rw [HTNode.mem_neighbors_iff]
      cases u <;> simp [modPartner, forallCtrlPartner, modHTNode, HTNode.isIn, HTNode.isOut]
    · cases idx <;> exact callPartner_mem_neighbors (fun x => embed (.inr (.inl (_, x)))) _ _ _ _ u
    · cases idx <;> exact raw4Partner_mem_neighbors (fun x => embed (.inr (.inr (.inl (_, x))))) _ _ _ _ u
    · exact ih bitTargets (fun x => embed (.inr (.inr (.inr x)))) _ _ u

/-- Canonical bit matching (in either Boolean state `val`) is acceptable in `bitHTNode Φ v`. -/
theorem bitPartner_mem_neighbors (Φ : QBF) (v : Fin Φ.qprefix.length) (val : Bool)
    (b : BitV (lowerBitLen Φ v)) :
    Sum.inr (Sum.inr ⟨v, bitPartner (lowerBitLen_ge_six Φ v) (lowerBitLen_even Φ v) val b⟩) ∈
      (bitHTNode Φ v b).neighbors := by
  have hL6 : 6 ≤ lowerBitLen Φ v := lowerBitLen_ge_six Φ v
  have hEven : lowerBitLen Φ v % 2 = 0 := lowerBitLen_even Φ v
  have hL0 : 0 < lowerBitLen Φ v := by omega
  cases b with
  | sl1 s =>
    exact sinkPartner_mem_neighbors (C := LowerCoreV Φ)
      (fun x => .inr (.inr ⟨v, .sl1 x⟩)) (.inr (.inr ⟨v, .l1⟩)) s
  | l0 =>
    rw [HTNode.mem_neighbors_iff]
    cases val <;> simp [bitPartner, bitHTNode, HTNode.isIn, ringFin]
  | l1 =>
    rw [HTNode.mem_neighbors_iff]
    cases val <;> simp [bitPartner, bitHTNode, HTNode.isIn, HTNode.isOut, ringFin,
      Nat.mod_eq_of_lt (by omega : 1 < lowerBitLen Φ v)]
  | ring idx =>
    have hi := idx.isLt
    rw [HTNode.mem_neighbors_iff]
    cases val
    · by_cases h0 : idx.val = 0
      · right
        have hEq : bitRingPartner hL6 hEven false idx = ringFin hL0 (lowerBitLen Φ v - 1) := by
          ext; simp [bitRingPartner, h0, ringFin, Nat.mod_eq_of_lt (by omega : lowerBitLen Φ v - 1 < lowerBitLen Φ v)]
        simp only [bitPartner, hEq]
        unfold bitHTNode; dsimp only; rw [if_pos h0]; simp [HTNode.isOut]
      · by_cases h1 : idx.val = lowerBitLen Φ v - 1
        · left
          have hL1 : lowerBitLen Φ v - 1 ≠ 0 := by omega
          have hEq : bitRingPartner hL6 hEven false idx = ringFin hL0 (idx.val + 1) := by
            ext; simp [bitRingPartner, h1, hL1, ringFin, show lowerBitLen Φ v - 1 + 1 = lowerBitLen Φ v by omega]
          simp only [bitPartner, hEq]
          exact bitHTNode_ring_isIn_succ Φ v idx (by omega)
        · by_cases hodd : idx.val % 2 = 1
          · left
            have hEq : bitRingPartner hL6 hEven false idx = ringFin hL0 (idx.val + 1) := by
              ext; simp [bitRingPartner, h0, h1, hodd, ringFin, Nat.mod_eq_of_lt (by omega : idx.val + 1 < lowerBitLen Φ v)]
            simp only [bitPartner, hEq]
            exact bitHTNode_ring_isIn_succ Φ v idx (by omega)
          · right
            have hEq : bitRingPartner hL6 hEven false idx = ringFin hL0 (idx.val - 1) := by
              ext; simp [bitRingPartner, h0, h1, hodd, ringFin, Nat.mod_eq_of_lt (by omega : idx.val - 1 < lowerBitLen Φ v)]
            simp only [bitPartner, hEq]
            exact bitHTNode_ring_isOut_pred Φ v idx (by omega)
    · by_cases h0 : idx.val = 0
      · right; simp only [bitPartner, h0, ↓reduceDIte]; unfold bitHTNode; dsimp only; rw [if_pos h0]; simp [HTNode.isOut]
      · by_cases h1 : idx.val = 1
        · right; simp only [bitPartner, h1, ↓reduceDIte]; unfold bitHTNode; dsimp only; rw [if_neg h0, if_pos h1]; simp [HTNode.isOut]
        · by_cases hev : idx.val % 2 = 0
          · left
            have hEq : (⟨idx.val + 1, by omega⟩ : Fin (lowerBitLen Φ v)) = ringFin hL0 (idx.val + 1) := by
              ext; simp [ringFin, Nat.mod_eq_of_lt (by omega : idx.val + 1 < lowerBitLen Φ v)]
            simp only [bitPartner, h0, h1, hev, ↓reduceDIte, hEq]
            exact bitHTNode_ring_isIn_succ Φ v idx (by omega)
          · right
            have hEq : (⟨idx.val - 1, by omega⟩ : Fin (lowerBitLen Φ v)) = ringFin hL0 (idx.val - 1) := by
              ext; simp [ringFin, Nat.mod_eq_of_lt (by omega : idx.val - 1 < lowerBitLen Φ v)]
            simp only [bitPartner, h0, h1, hev, ↓reduceDIte, hEq]
            exact bitHTNode_ring_isOut_pred Φ v idx (by omega)

/-- `lowerStart Φ` is an acceptable matching in `lowerHT Φ`. -/
theorem lowerStart_accept (Φ : QBF) : HTAccept (lowerHT Φ) (lowerStart Φ) := by
  intro u
  rcases u with r | u | ⟨v, b⟩
  · cases r
    · exact Or.inl rfl
    · right; simp [lowerHT, htGraphOfOriented, lowerStart, lowerStartFun, lowerHTNode,
        HTNode.mem_neighbors_iff, HTNode.isOut]
    · right; simp [lowerHT, htGraphOfOriented, lowerStart, lowerStartFun, lowerHTNode,
        HTNode.mem_neighbors_iff, HTNode.isIn]
  · right
    exact modPartner_mem_neighbors (C := LowerCoreV Φ) _ (lowerCompileProg Φ)
      (fun x => .inr (.inl x)) (.inl .src) (.inl .fin) u
  · right
    exact bitPartner_mem_neighbors Φ v false b

/-- Exact cardinalities of the small fixed gadget types. -/
theorem card_sinkV : Fintype.card SinkV = 4 := by decide
theorem card_callLogicV : Fintype.card CallLogicV = 30 := by decide
theorem card_callV : Fintype.card CallV = 42 := by
  have h : Fintype.card CallV = Fintype.card (CallLogicV ⊕ SinkV ⊕ SinkV ⊕ SinkV) := by
    apply Fintype.card_congr
    refine
      { toFun := fun
          | .logic x => .inl x
          | .so s => .inr (.inl s)
          | .sg s => .inr (.inr (.inl s))
          | .sr s => .inr (.inr (.inr s))
        invFun := fun
          | .inl x => .logic x
          | .inr (.inl s) => .so s
          | .inr (.inr (.inl s)) => .sg s
          | .inr (.inr (.inr s)) => .sr s
        left_inv := by intro x; cases x <;> rfl
        right_inv := by rintro (x | s | s | s) <;> rfl }
  rw [h]; simp [card_callLogicV, card_sinkV]
theorem card_raw4V : Fintype.card Raw4V = 8 := by decide
theorem card_forallCtrlV : Fintype.card ForallCtrlV = 4 := by decide
theorem card_forallCallIdx : Fintype.card ForallCallIdx = 7 := by decide
theorem card_forallRawIdx : Fintype.card ForallRawIdx = 4 := by decide
theorem card_noopV : Fintype.card NoopV = 2 := by decide
theorem card_failV : Fintype.card FailV = 8 := by decide
theorem card_choiceV : Fintype.card ChoiceV = 4 := by decide
theorem card_lowerRootV : Fintype.card LowerRootV = 3 := by decide

theorem card_bitV (L : ℕ) : Fintype.card (BitV L) = L + 6 := by
  have h : Fintype.card (BitV L) =
      Fintype.card (Fin L ⊕ Unit ⊕ Unit ⊕ SinkV) := by
    apply Fintype.card_congr
    refine
      { toFun := fun
          | .ring i => .inl i
          | .l0 => .inr (.inl ())
          | .l1 => .inr (.inr (.inl ()))
          | .sl1 s => .inr (.inr (.inr s))
        invFun := fun
          | .inl i => .ring i
          | .inr (.inl ()) => .l0
          | .inr (.inr (.inl ())) => .l1
          | .inr (.inr (.inr s)) => .sl1 s
        left_inv := by intro x; cases x <;> rfl
        right_inv := by rintro (i | ⟨⟩ | ⟨⟩ | s) <;> rfl }
  rw [h]; simp [card_sinkV]

theorem card_lowerModV_clause (Φ : QBF) (c j : ℕ)
    (cl : List (Fin Φ.qprefix.length × Bool)) :
    Fintype.card (LowerModV (lowerCompileClause Φ c j cl)) ≤ 54 * cl.length + 8 := by
  induction cl generalizing j with
  | nil => simp [lowerCompileClause, LowerModV, card_failV]
  | cons lit rest ih =>
    rcases lit with ⟨v, pol⟩
    cases rest with
    | nil =>
      cases pol <;> simp [lowerCompileClause, LowerModV, card_callV, card_raw4V]
    | cons lit2 rest2 =>
      have hih := ih (j + 1)
      cases pol <;>
        (simp only [lowerCompileClause, LowerModV, Fintype.card_sum, card_choiceV,
           card_callV, card_raw4V, List.length_cons] at hih ⊢; omega)

theorem card_lowerModV_clauses (Φ : QBF) (c : ℕ)
    (cls : List (List (Fin Φ.qprefix.length × Bool))) :
    Fintype.card (LowerModV (lowerCompileClauses Φ c cls)) ≤
      50 * cls.length + 54 * (cls.map List.length).sum + 8 := by
  induction cls generalizing c with
  | nil => simp [lowerCompileClauses, LowerModV, card_noopV]
  | cons cl rest ih =>
    cases rest with
    | nil =>
      have hcl := card_lowerModV_clause Φ c 0 cl
      simp only [lowerCompileClauses, List.length_singleton, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      omega
    | cons cl2 rest2 =>
      have hcl := card_lowerModV_clause Φ c 0 cl
      have hih := ih (c + 1)
      simp only [lowerCompileClauses, LowerModV, Fintype.card_sum, card_callV,
        List.length_cons, List.map_cons, List.sum_cons] at hih ⊢
      omega

theorem card_lowerModV_suffix (Φ : QBF) (r : ℕ) (hr : r ≤ Φ.qprefix.length) :
    Fintype.card (LowerModV (lowerCompileSuffix Φ r hr)) ≤
      330 * r + 50 * Φ.clauses.length + 54 * Φ.litCount + 8 := by
  induction r with
  | zero =>
    simpa [lowerCompileSuffix, QBF.litCount] using card_lowerModV_clauses Φ 0 Φ.clauses
  | succ r ih =>
    have hih := ih (by omega)
    simp only [lowerCompileSuffix]
    split
    · simp only [LowerModV, Fintype.card_sum, Fintype.card_prod,
        card_forallCtrlV, card_forallCallIdx, card_forallRawIdx, card_callV, card_raw4V]
      omega
    · simp only [LowerModV, Fintype.card_sum, card_callV, card_choiceV, card_noopV, card_raw4V]
      omega

private theorem length_filterMap_ite {α β : Type*} (xs : List α) (p : α → Bool) (g : α → β) :
    (xs.filterMap (fun x => if p x then some (g x) else none)).length =
      (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [ih, Nat.add_comm]

private theorem sum_map_finRange {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  rw [Fin.sum_univ_def]

theorem sum_lowerBitReads_length (Φ : QBF) :
    (∑ v : Fin Φ.qprefix.length, (lowerBitReads Φ v).length) ≤
      2 * Φ.qprefix.length + Φ.litCount := by
  have hcl : ∀ v : Fin Φ.qprefix.length,
      ((List.finRange Φ.clauses.length).flatMap fun c =>
        (List.finRange (Φ.clauses[c.val]).length).filterMap fun j =>
          if (Φ.clauses[c.val][j.val]).1 == v then
            some (LowerReadLoc.clauseLit c.val j.val (Φ.clauses[c.val][j.val]).2)
          else none).length =
      ∑ c : Fin Φ.clauses.length, ∑ j : Fin (Φ.clauses[c.val]).length,
        if (Φ.clauses[c.val][j.val]).1 == v then 1 else 0 := by
    intro v
    rw [List.length_flatMap, sum_map_finRange]
    congr 1; funext c
    rw [length_filterMap_ite, sum_map_finRange]
  have hbound : ∀ v : Fin Φ.qprefix.length,
      (lowerBitReads Φ v).length ≤
        2 + ∑ c : Fin Φ.clauses.length, ∑ j : Fin (Φ.clauses[c.val]).length,
          if (Φ.clauses[c.val][j.val]).1 == v then 1 else 0 := by
    intro v
    rw [← hcl v]
    unfold lowerBitReads
    rw [List.length_append]
    cases Φ.qprefix[v.val] <;> simp
  have htot : (∑ v : Fin Φ.qprefix.length, ∑ c : Fin Φ.clauses.length,
      ∑ j : Fin (Φ.clauses[c.val]).length,
        if (Φ.clauses[c.val][j.val]).1 == v then 1 else 0) = Φ.litCount := by
    rw [Finset.sum_comm]
    have hinner : ∀ c : Fin Φ.clauses.length,
        (∑ v : Fin Φ.qprefix.length, ∑ j : Fin (Φ.clauses[c.val]).length,
          if (Φ.clauses[c.val][j.val]).1 == v then 1 else 0) = (Φ.clauses[c.val]).length := by
      intro c
      rw [Finset.sum_comm]
      simp [beq_iff_eq]
    simp_rw [hinner]
    rw [← sum_map_finRange]
    simp only [QBF.litCount]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  calc
    ∑ v : Fin Φ.qprefix.length, (lowerBitReads Φ v).length
      ≤ ∑ v : Fin Φ.qprefix.length, (2 + ∑ c : Fin Φ.clauses.length,
          ∑ j : Fin (Φ.clauses[c.val]).length,
            if (Φ.clauses[c.val][j.val]).1 == v then 1 else 0) :=
        Finset.sum_le_sum (fun v _ => hbound v)
    _ = 2 * Φ.qprefix.length + Φ.litCount := by
        rw [Finset.sum_add_distrib, htot]
        simp [Nat.mul_comm]

/-- Linear core vertex-count bound: `|LowerCoreV Φ| ≤ 350 * Φ.size`. -/
theorem card_lowerCoreV_le (Φ : QBF) :
    Fintype.card (LowerCoreV Φ) ≤ 350 * Φ.size := by
  have hmod := card_lowerModV_suffix Φ Φ.qprefix.length le_rfl
  have hreads := sum_lowerBitReads_length Φ
  have hbits : Fintype.card (Σ v : Fin Φ.qprefix.length, BitV (lowerBitLen Φ v)) ≤
      20 * Φ.qprefix.length + 4 * Φ.litCount := by
    rw [Fintype.card_sigma]
    simp_rw [card_bitV, lowerBitLen, lowerNumReads]
    have hsum : (∑ v : Fin Φ.qprefix.length, (4 * (lowerBitReads Φ v).length + 6 + 6)) =
        4 * (∑ v : Fin Φ.qprefix.length, (lowerBitReads Φ v).length) + 12 * Φ.qprefix.length := by
      simp_rw [show ∀ x : ℕ, 4 * x + 6 + 6 = 4 * x + 12 by intro x; omega]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Nat.mul_comm]
    rw [hsum]; omega
  have hcore : Fintype.card (LowerCoreV Φ) =
      3 + Fintype.card (LowerModV (lowerCompileProg Φ)) +
        Fintype.card (Σ v : Fin Φ.qprefix.length, BitV (lowerBitLen Φ v)) := by
    simp [LowerCoreV, card_lowerRootV, Nat.add_assoc]
  have hsize : Φ.size = Φ.qprefix.length + Φ.clauses.length + Φ.litCount + 1 := rfl
  change Fintype.card (LowerCoreV (Φ)) ≤ _
  rw [hcore]
  unfold lowerCompileProg
  omega

end Roommates.Convergence.ReachQBFLower
