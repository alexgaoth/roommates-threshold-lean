import Convergence.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Core Construction for Bipartite Degree-`2k` Target Reachability (`k ≥ 2`)

Defines the bounded-occurrence 2P2N-style interface `Inst2P2N`, the 4-vertex variable gadget
and symmetric 4-cycle clause gadget (`CoreV`), the `(2k - 2)`-pad-pair lifting (`LiftV`,
exact cardinality `(4k - 3) * |CoreV|`), the bipartite acceptability graph `liftGraph` of
maximum degree `≤ 2k` with explicit 2-coloring `liftSide`, the strict preference profile
`liftProfile`, and the acceptable start (`startMatching`) and target (`targetMatching`,
which is `k`-stable for every `I` and `k ≥ 2`) matchings.
-/

namespace Roommates.Convergence.ReachTargetBip2k

open Roommates
open Roommates.Convergence

/-- The four vertex roles of a symmetric 4-cycle clause gadget. -/
inductive ClRole where
  | x1 | x2 | y1 | y2
  deriving DecidableEq, Repr

instance : Fintype ClRole where
  elems := {.x1, .x2, .y1, .y2}
  complete x := by cases x <;> decide

private theorem card_clRole : Fintype.card ClRole = 4 := by decide

/-- The six external attachment slots of a symmetric 4-cycle clause gadget. -/
inductive ClPort where
  | x1a | x1b | x2a | x2b | y1 | y2
  deriving DecidableEq, Repr

/-- Which clause vertex owns each attachment slot. -/
def ClPort.role : ClPort → ClRole
  | .x1a | .x1b => .x1
  | .x2a | .x2b => .x2
  | .y1 => .y1
  | .y2 => .y2

/-- Bipartition color of a clause role under orientation `flip`. -/
def clRoleSide (flip : Bool) : ClRole → Bool
  | .x1 | .x2 => flip
  | .y1 | .y2 => !flip

/-- A bounded-occurrence 2P2N CNF instance with explicit port bijection. -/
structure Inst2P2N where
  Var : Type
  Cl : Type
  [varFin : Fintype Var]
  [varDec : DecidableEq Var]
  [clFin : Fintype Cl]
  [clDec : DecidableEq Cl]
  clFlip : Cl → Bool
  portTo : Var × Bool × Bool → Option (Cl × ClPort)
  slotFrom : Cl × ClPort → Option (Var × Bool × Bool)
  port_bij : ∀ p s, portTo p = some s ↔ slotFrom s = some p
  port_side : ∀ v pol s c r, portTo (v, pol, s) = some (c, r) → s ≠ clRoleSide (clFlip c) r.role

attribute [instance] Inst2P2N.varFin Inst2P2N.varDec Inst2P2N.clFin Inst2P2N.clDec

/-- Literal `(v, pol)` appears in clause `c` of `I`. -/
def Inst2P2N.LitIn (I : Inst2P2N) (c : I.Cl) (v : I.Var) (pol : Bool) : Prop :=
  ∃ (s : Bool) (r : ClPort), I.portTo (v, pol, s) = some (c, r)

/-- Satisfiability of an `Inst2P2N` instance. -/
def Inst2P2N.Satisfiable (I : Inst2P2N) : Prop :=
  ∃ α : I.Var → Bool, ∀ c : I.Cl, ∃ v pol, I.LitIn c v pol ∧ α v = pol

/-- Core vertex type (`4 * |Var| + 4 * |Cl|` vertices). -/
abbrev CoreV (I : Inst2P2N) := (I.Var × Bool × Bool) ⊕ (I.Cl × ClRole)

/-- Lifted vertex type with `2k - 2` private 2-vertex pad chains per core vertex. -/
abbrev LiftV (I : Inst2P2N) (k : ℕ) := CoreV I ⊕ (CoreV I × Fin (2 * k - 2) × Bool)

instance (I : Inst2P2N) : DecidableEq (CoreV I) := by
  letI := I.varDec; letI := I.clDec; exact inferInstance

instance (I : Inst2P2N) (k : ℕ) : DecidableEq (LiftV I k) :=
  inferInstanceAs (DecidableEq (CoreV I ⊕ (CoreV I × Fin (2 * k - 2) × Bool)))

private theorem card_coreV (I : Inst2P2N) :
    Fintype.card (CoreV I) = 4 * Fintype.card I.Var + 4 * Fintype.card I.Cl := by
  simp [CoreV, card_clRole]; ring

theorem card_liftV (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (LiftV I k) = Fintype.card (CoreV I) * (4 * k - 3) := by
  have hk' : 4 * k - 3 = 1 + (2 * k - 2) * 2 := by omega
  rw [hk']
  simp [LiftV, Fintype.card_sum, Fintype.card_prod]; ring

/-- Bipartition color of a core vertex. -/
def coreSide (I : Inst2P2N) : CoreV I → Bool
  | .inl (_, _, s) => s
  | .inr (c, r) => clRoleSide (I.clFlip c) r

/-- Bipartition color of every lifted vertex in `LiftV I k`. -/
def liftSide (I : Inst2P2N) {k : ℕ} : LiftV I k → Bool
  | .inl u => coreSide I u
  | .inr (u, _, false) => !coreSide I u
  | .inr (u, _, true) => coreSide I u

/-- Ordered list of `pA(u, j)` for `lo ≤ j < hi`. -/
def padRange {I : Inst2P2N} (k : ℕ) (u : CoreV I) (lo hi : ℕ) : List (LiftV I k) :=
  ((List.finRange (2 * k - 2)).filter (fun j => decide (lo ≤ j.1 ∧ j.1 < hi))).map
    (fun j => Sum.inr (u, j, false))

theorem mem_padRange {I : Inst2P2N} (k : ℕ) (u : CoreV I) (lo hi : ℕ) (x : LiftV I k) :
    x ∈ padRange k u lo hi ↔
      ∃ j : Fin (2 * k - 2), lo ≤ j.1 ∧ j.1 < hi ∧ x = Sum.inr (u, j, false) := by
  simp only [padRange, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, he⟩ => ⟨j, h1, h2, he.symm⟩, fun ⟨j, h1, h2, he⟩ => ⟨j, ⟨h1, h2⟩, he.symm⟩⟩

private theorem padRange_nodup {I : Inst2P2N} (k : ℕ) (u : CoreV I) (lo hi : ℕ) :
    (padRange k u lo hi).Nodup := by
  unfold padRange
  refine ((List.nodup_finRange (2 * k - 2)).filter _).map ?_
  intro j₁ j₂ h; simpa using h

theorem padRange_length {I : Inst2P2N} (k : ℕ) (u : CoreV I) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ 2 * k - 2) :
    (padRange k u lo hi).length = hi - lo := by
  unfold padRange
  rw [List.length_map]
  have hsub : ((List.finRange (2 * k - 2)).filter (fun j : Fin (2 * k - 2) =>
      decide (lo ≤ j.1 ∧ j.1 < hi))).length =
      (Finset.univ.filter (fun j : Fin (2 * k - 2) => lo ≤ j.1 ∧ j.1 < hi)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * k - 2)).filter _)]
    congr 1; ext j; simp
  rw [hsub]
  have hbij : (Finset.univ.filter (fun j : Fin (2 * k - 2) => lo ≤ j.1 ∧ j.1 < hi)).card =
      (Finset.range (hi - lo)).card := by
    refine Finset.card_bij (fun j _ => j.1 - lo) ?_ ?_ ?_
    · intro j hj; simp at hj ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at h; exact Fin.ext (by omega)
    · intro a ha; simp only [Finset.mem_range] at ha
      refine ⟨⟨lo + a, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
  rw [hbij, Finset.card_range]

/-- External variable vertices attached to clause `c` at role `r`. -/
def extVars (I : Inst2P2N) (c : I.Cl) : ClRole → List (I.Var × Bool × Bool)
  | .x1 => ([ClPort.x1a, ClPort.x1b]).filterMap (fun p => I.slotFrom (c, p))
  | .x2 => ([ClPort.x2a, ClPort.x2b]).filterMap (fun p => I.slotFrom (c, p))
  | .y1 => ([ClPort.y1]).filterMap (fun p => I.slotFrom (c, p))
  | .y2 => ([ClPort.y2]).filterMap (fun p => I.slotFrom (c, p))

/-- Number of active `pA` pads attached to core vertex `u`. -/
def numPads (I : Inst2P2N) (k : ℕ) : CoreV I → ℕ
  | .inl p => match I.portTo p with | some _ => 2 * k - 3 | none => k - 1
  | .inr (c, r) => 2 * k - 2 - (extVars I c r).length

/-- Strict preference list of every vertex in `LiftV I k`. -/
def liftList (I : Inst2P2N) (k : ℕ) : LiftV I k → List (LiftV I k)
  | .inl (.inl (v, pol, s)) =>
      let u : CoreV I := .inl (v, pol, s)
      let mate : LiftV I k := .inl (.inl (v, pol, !s))
      let opp : LiftV I k := .inl (.inl (v, !pol, !s))
      match I.portTo (v, pol, s) with
      | some (c, r) =>
          [mate] ++ padRange k u 0 (k - 1) ++ [.inl (.inr (c, r.role))] ++
          padRange k u (k - 1) (2 * k - 3) ++ [opp]
      | none =>
          [mate] ++ padRange k u 0 (k - 1) ++ [opp]
  | .inl (.inr (c, .x1)) =>
      let u : CoreV I := .inr (c, .x1)
      let ex := (extVars I c .x1).map (fun p => Sum.inl (.inl p))
      let p1 := k - ex.length
      ex ++ padRange k u 0 p1 ++ [.inl (.inr (c, .y2))] ++
      padRange k u p1 (p1 + (k - 2)) ++ [.inl (.inr (c, .y1))]
  | .inl (.inr (c, .x2)) =>
      let u : CoreV I := .inr (c, .x2)
      let ex := (extVars I c .x2).map (fun p => Sum.inl (.inl p))
      let p1 := k - ex.length
      ex ++ padRange k u 0 p1 ++ [.inl (.inr (c, .y1))] ++
      padRange k u p1 (p1 + (k - 2)) ++ [.inl (.inr (c, .y2))]
  | .inl (.inr (c, .y1)) =>
      let u : CoreV I := .inr (c, .y1)
      let ex := (extVars I c .y1).map (fun p => Sum.inl (.inl p))
      [.inl (.inr (c, .x2))] ++ ex ++ padRange k u 0 (2 * k - 2 - ex.length) ++
      [.inl (.inr (c, .x1))]
  | .inl (.inr (c, .y2)) =>
      let u : CoreV I := .inr (c, .y2)
      let ex := (extVars I c .y2).map (fun p => Sum.inl (.inl p))
      [.inl (.inr (c, .x1))] ++ ex ++ padRange k u 0 (2 * k - 2 - ex.length) ++
      [.inl (.inr (c, .x2))]
  | .inr (u, j, false) =>
      if j.1 < numPads I k u then [.inr (u, j, true), .inl u] else [.inr (u, j, true)]
  | .inr (u, j, true) => [.inr (u, j, false)]

theorem mem_extVars_iff (I : Inst2P2N) (c : I.Cl) (r : ClRole) (p : I.Var × Bool × Bool) :
    p ∈ extVars I c r ↔ ∃ pt : ClPort, pt.role = r ∧ I.portTo p = some (c, pt) := by
  cases r
  · simp only [extVars, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false,
      ← I.port_bij]
    constructor
    · rintro ⟨pt, rfl | rfl, h⟩ <;> exact ⟨_, rfl, h⟩
    · rintro ⟨pt, hr, h⟩; cases pt <;> simp [ClPort.role] at hr
      · exact ⟨.x1a, Or.inl rfl, h⟩
      · exact ⟨.x1b, Or.inr rfl, h⟩
  · simp only [extVars, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false,
      ← I.port_bij]
    constructor
    · rintro ⟨pt, rfl | rfl, h⟩ <;> exact ⟨_, rfl, h⟩
    · rintro ⟨pt, hr, h⟩; cases pt <;> simp [ClPort.role] at hr
      · exact ⟨.x2a, Or.inl rfl, h⟩
      · exact ⟨.x2b, Or.inr rfl, h⟩
  · simp only [extVars, List.mem_filterMap, List.mem_singleton, ← I.port_bij]
    constructor
    · rintro ⟨pt, rfl, h⟩; exact ⟨.y1, rfl, h⟩
    · rintro ⟨pt, hr, h⟩; cases pt <;> simp [ClPort.role] at hr
      exact ⟨.y1, rfl, h⟩
  · simp only [extVars, List.mem_filterMap, List.mem_singleton, ← I.port_bij]
    constructor
    · rintro ⟨pt, rfl, h⟩; exact ⟨.y2, rfl, h⟩
    · rintro ⟨pt, hr, h⟩; cases pt <;> simp [ClPort.role] at hr
      exact ⟨.y2, rfl, h⟩

private theorem extVars_nodup (I : Inst2P2N) (c : I.Cl) (r : ClRole) :
    (extVars I c r).Nodup := by
  have hslot_inj : ∀ pt₁ pt₂ p, I.slotFrom (c, pt₁) = some p → I.slotFrom (c, pt₂) = some p →
      pt₁ = pt₂ := by
    intro pt₁ pt₂ p h1 h2
    rw [← I.port_bij] at h1 h2; rw [h1] at h2; cases h2; rfl
  cases r <;> dsimp only [extVars, List.filterMap]
  · cases h1 : I.slotFrom (c, .x1a) <;> cases h2 : I.slotFrom (c, .x1b) <;> simp
    intro heq; subst heq; exact absurd (hslot_inj .x1a .x1b _ h1 h2) (by decide)
  · cases h1 : I.slotFrom (c, .x2a) <;> cases h2 : I.slotFrom (c, .x2b) <;> simp
    intro heq; subst heq; exact absurd (hslot_inj .x2a .x2b _ h1 h2) (by decide)
  · cases I.slotFrom (c, .y1) <;> simp
  · cases I.slotFrom (c, .y2) <;> simp

theorem extVars_len_le (I : Inst2P2N) (c : I.Cl) (r : ClRole) :
    (extVars I c r).length ≤ match r with | .x1 | .x2 => 2 | .y1 | .y2 => 1 := by
  cases r <;> dsimp only [extVars, List.filterMap]
  · cases I.slotFrom (c, .x1a) <;> cases I.slotFrom (c, .x1b) <;> simp
  · cases I.slotFrom (c, .x2a) <;> cases I.slotFrom (c, .x2b) <;> simp
  · cases I.slotFrom (c, .y1) <;> simp
  · cases I.slotFrom (c, .y2) <;> simp

private theorem liftList_nodup (I : Inst2P2N) (k : ℕ) (v : LiftV I k) :
    (liftList I k v).Nodup := by
  rcases v with (⟨w, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩
  · simp only [liftList]
    cases I.portTo (w, pol, s) with
    | none =>
      simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_self, true_and, List.mem_append, List.mem_singleton,
        mem_padRange, padRange_nodup]
      refine ⟨?_, ?_⟩
      · rintro _ rfl _ ⟨_, _, _, rfl⟩ h; cases h
      · rintro _ (rfl | ⟨_, _, _, rfl⟩) _ rfl h
        · cases pol <;> simp at h
        · cases h
    | some cr =>
      rcases cr with ⟨c, pt⟩
      simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_self, true_and, List.mem_append, List.mem_singleton,
        mem_padRange, padRange_nodup]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro _ rfl _ ⟨_, _, _, rfl⟩ h; cases h
      · rintro _ (rfl | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
      · rintro _ ((rfl | ⟨j₁, _, hj₁, rfl⟩) | rfl) _ ⟨j₂, hj₂, _, rfl⟩ heq
        · cases heq
        · cases heq; omega
        · cases heq
      · rintro _ (((rfl | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) _ rfl heq
        · cases pol <;> simp at heq
        · cases heq
        · cases heq
        · cases heq
  · cases r <;> simp only [liftList, List.nodup_append, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_self, true_and, List.mem_append,
      List.mem_singleton, List.mem_map, mem_padRange, padRange_nodup]
    · refine ⟨⟨⟨⟨(extVars_nodup I c .x1).map (fun _ _ h => by cases h; rfl), ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, _, rfl⟩ h; cases h
      · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
      · rintro _ ((⟨_, _, rfl⟩ | ⟨j₁, _, hj₁, rfl⟩) | rfl) _ ⟨j₂, hj₂, _, rfl⟩ h
        · cases h
        · cases h; omega
        · cases h
      · rintro _ (((⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
    · refine ⟨⟨⟨⟨(extVars_nodup I c .x2).map (fun _ _ h => by cases h; rfl), ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, _, rfl⟩ h; cases h
      · rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
      · rintro _ ((⟨_, _, rfl⟩ | ⟨j₁, _, hj₁, rfl⟩) | rfl) _ ⟨j₂, hj₂, _, rfl⟩ h
        · cases h
        · cases h; omega
        · cases h
      · rintro _ (((⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) | rfl) | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
    · refine ⟨⟨⟨(extVars_nodup I c .y1).map (fun _ _ h => by cases h; rfl), ?_⟩, ?_⟩, ?_⟩
      · rintro _ rfl _ ⟨_, _, rfl⟩ h; cases h
      · rintro _ (rfl | ⟨_, _, rfl⟩) _ ⟨_, _, _, rfl⟩ h <;> cases h
      · rintro _ ((rfl | ⟨_, _, rfl⟩) | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
    · refine ⟨⟨⟨(extVars_nodup I c .y2).map (fun _ _ h => by cases h; rfl), ?_⟩, ?_⟩, ?_⟩
      · rintro _ rfl _ ⟨_, _, rfl⟩ h; cases h
      · rintro _ (rfl | ⟨_, _, rfl⟩) _ ⟨_, _, _, rfl⟩ h <;> cases h
      · rintro _ ((rfl | ⟨_, _, rfl⟩) | ⟨_, _, _, rfl⟩) _ rfl h <;> cases h
  · cases b
    · simp only [liftList]; split_ifs <;> simp
    · simp [liftList]

theorem mem_liftList_var_of_var (I : Inst2P2N) (k : ℕ) (v₁ v₂ : I.Var) (p₁ p₂ s₁ s₂ : Bool) :
    Sum.inl (Sum.inl (v₂, p₂, s₂)) ∈ liftList I k (Sum.inl (Sum.inl (v₁, p₁, s₁))) ↔
      v₂ = v₁ ∧ s₂ = !s₁ := by
  simp only [liftList]
  cases I.portTo (v₁, p₁, s₁) <;>
    simp only [List.mem_append, List.mem_singleton, mem_padRange, reduceCtorEq, and_false,
      exists_false, or_false, Sum.inl.injEq, Prod.mk.injEq] <;>
    (cases p₁ <;> cases p₂ <;> cases s₁ <;> cases s₂ <;> simp)

theorem mem_liftList_cl_of_var (I : Inst2P2N) (k : ℕ) (p : I.Var × Bool × Bool)
    (c : I.Cl) (r : ClRole) :
    Sum.inl (Sum.inr (c, r)) ∈ liftList I k (Sum.inl (Sum.inl p)) ↔
      ∃ pt : ClPort, pt.role = r ∧ I.portTo p = some (c, pt) := by
  rcases p with ⟨v, pol, s⟩
  simp only [liftList]
  cases h : I.portTo (v, pol, s) with
  | none =>
    simp [List.mem_append, mem_padRange]
  | some cr =>
    rcases cr with ⟨c', pt⟩
    simp only [List.mem_append, List.mem_singleton, mem_padRange, reduceCtorEq, and_false,
      exists_false, false_or, or_false, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Option.some.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨pt, rfl, rfl, rfl⟩
    · rintro ⟨pt', hr, rfl, rfl⟩; exact ⟨rfl, hr.symm⟩

theorem mem_liftList_var_of_cl (I : Inst2P2N) (k : ℕ) (c : I.Cl) (r : ClRole)
    (p : I.Var × Bool × Bool) :
    Sum.inl (Sum.inl p) ∈ liftList I k (Sum.inl (Sum.inr (c, r))) ↔
      ∃ pt : ClPort, pt.role = r ∧ I.portTo p = some (c, pt) := by
  cases r <;> simp only [liftList, List.mem_append, List.mem_singleton, List.mem_map, mem_padRange,
    reduceCtorEq, and_false, exists_false, false_or, or_false, Sum.inl.injEq, mem_extVars_iff,
    exists_eq_right]

theorem mem_liftList_cl_of_cl (I : Inst2P2N) (k : ℕ) (c₁ c₂ : I.Cl) (r₁ r₂ : ClRole) :
    Sum.inl (Sum.inr (c₂, r₂)) ∈ liftList I k (Sum.inl (Sum.inr (c₁, r₁))) ↔
      c₂ = c₁ ∧ clRoleSide false r₂ ≠ clRoleSide false r₁ := by
  cases r₁ <;> cases r₂ <;> simp [liftList, mem_padRange, clRoleSide]

theorem mem_liftList_padA_of_core (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)
    (w u : CoreV I) (j : Fin (2 * k - 2)) :
    Sum.inr (u, j, false) ∈ liftList I k (Sum.inl w) ↔ w = u ∧ j.1 < numPads I k w := by
  rcases w with ⟨v, pol, s⟩ | ⟨c, r⟩
  · simp only [liftList, numPads]
    cases I.portTo (v, pol, s) with
    | none =>
      simp only [List.mem_append, List.mem_singleton, mem_padRange, reduceCtorEq, false_or, or_false]
      constructor
      · rintro ⟨j', _, hj', heq⟩; cases heq; exact ⟨rfl, hj'⟩
      · rintro ⟨rfl, hj⟩; exact ⟨j, by omega, hj, rfl⟩
    | some cr =>
      rcases cr with ⟨c, pt⟩
      simp only [List.mem_append, List.mem_singleton, mem_padRange, reduceCtorEq, false_or, or_false]
      constructor
      · rintro (⟨j', _, hj', heq⟩ | ⟨j', _, hj', heq⟩) <;> (cases heq; exact ⟨rfl, by omega⟩)
      · rintro ⟨rfl, hj⟩
        by_cases hlt : j.1 < k - 1
        · left; exact ⟨j, by omega, hlt, rfl⟩
        · right; exact ⟨j, by omega, hj, rfl⟩
  · have hlen := extVars_len_le I c r
    cases r <;> simp only [liftList, numPads, List.length_map, List.mem_append, List.mem_singleton,
      List.mem_map, mem_padRange, reduceCtorEq, and_false, exists_false, false_or, or_false] at hlen ⊢
    · constructor
      · rintro (⟨j', _, hj', heq⟩ | ⟨j', _, hj', heq⟩) <;> (cases heq; exact ⟨rfl, by omega⟩)
      · rintro ⟨rfl, hj⟩
        by_cases hlt : j.1 < k - (extVars I c .x1).length
        · left; exact ⟨j, by omega, hlt, rfl⟩
        · right; exact ⟨j, by omega, by omega, rfl⟩
    · constructor
      · rintro (⟨j', _, hj', heq⟩ | ⟨j', _, hj', heq⟩) <;> (cases heq; exact ⟨rfl, by omega⟩)
      · rintro ⟨rfl, hj⟩
        by_cases hlt : j.1 < k - (extVars I c .x2).length
        · left; exact ⟨j, by omega, hlt, rfl⟩
        · right; exact ⟨j, by omega, by omega, rfl⟩
    · constructor
      · rintro ⟨j', _, hj', heq⟩; cases heq; exact ⟨rfl, hj'⟩
      · rintro ⟨rfl, hj⟩; exact ⟨j, by omega, hj, rfl⟩
    · constructor
      · rintro ⟨j', _, hj', heq⟩; cases heq; exact ⟨rfl, hj'⟩
      · rintro ⟨rfl, hj⟩; exact ⟨j, by omega, hj, rfl⟩

theorem mem_liftList_padB_of_core (I : Inst2P2N) (k : ℕ)
    (w u : CoreV I) (j : Fin (2 * k - 2)) :
    Sum.inr (u, j, true) ∉ liftList I k (Sum.inl w) := by
  rcases w with ⟨v, pol, s⟩ | ⟨c, r⟩
  · simp only [liftList]; cases I.portTo (v, pol, s) <;> simp [mem_padRange]
  · cases r <;> simp [liftList, mem_padRange]

private theorem liftList_symm (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) (a b : LiftV I k) :
    b ∈ liftList I k a ↔ a ∈ liftList I k b := by
  rcases a with (⟨v₁, p₁, s₁⟩ | ⟨c₁, r₁⟩) | ⟨u₁, j₁, f₁⟩ <;>
    rcases b with (⟨v₂, p₂, s₂⟩ | ⟨c₂, r₂⟩) | ⟨u₂, j₂, f₂⟩
  · rw [mem_liftList_var_of_var, mem_liftList_var_of_var]
    cases s₁ <;> cases s₂ <;> simp [eq_comm]
  · rw [mem_liftList_cl_of_var, mem_liftList_var_of_cl]
  · cases f₂
    · rw [mem_liftList_padA_of_core I hk]; simp only [liftList]
      split_ifs with hlt <;> simp [eq_comm]
      · rintro rfl; exact hlt
      · rintro rfl; omega
    · simp only [iff_false_intro (mem_liftList_padB_of_core I k (Sum.inl (v₁, p₁, s₁)) u₂ j₂)]
      simp [liftList]
  · rw [mem_liftList_var_of_cl, mem_liftList_cl_of_var]
  · rw [mem_liftList_cl_of_cl, mem_liftList_cl_of_cl]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · cases f₂
    · rw [mem_liftList_padA_of_core I hk]; simp only [liftList]
      split_ifs with hlt <;> simp [eq_comm]
      · rintro rfl; exact hlt
      · rintro rfl; omega
    · simp only [iff_false_intro (mem_liftList_padB_of_core I k (Sum.inr (c₁, r₁)) u₂ j₂)]
      simp [liftList]
  · cases f₁
    · rw [mem_liftList_padA_of_core I hk]; simp only [liftList]
      split_ifs with hlt <;> simp [eq_comm]
      · rintro rfl; exact hlt
      · rintro rfl; omega
    · simp only [iff_false_intro (mem_liftList_padB_of_core I k (Sum.inl (v₂, p₂, s₂)) u₁ j₁)]
      simp [liftList]
  · cases f₁
    · rw [mem_liftList_padA_of_core I hk]; simp only [liftList]
      split_ifs with hlt <;> simp [eq_comm]
      · rintro rfl; exact hlt
      · rintro rfl; omega
    · simp only [iff_false_intro (mem_liftList_padB_of_core I k (Sum.inr (c₂, r₂)) u₁ j₁)]
      simp [liftList]
  · cases f₁ <;> cases f₂ <;> simp only [liftList] <;> (try split_ifs) <;> simp [eq_comm]

theorem liftList_side_ne (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) {a b : LiftV I k}
    (h : b ∈ liftList I k a) : liftSide I a ≠ liftSide I b := by
  rcases a with (⟨v₁, p₁, s₁⟩ | ⟨c₁, r₁⟩) | ⟨u₁, j₁, f₁⟩ <;>
    rcases b with (⟨v₂, p₂, s₂⟩ | ⟨c₂, r₂⟩) | ⟨u₂, j₂, f₂⟩
  · rw [mem_liftList_var_of_var] at h; rcases h with ⟨_, rfl⟩
    simp [liftSide, coreSide]
  · rw [mem_liftList_cl_of_var] at h; rcases h with ⟨pt, rfl, hpt⟩
    have hside := I.port_side v₁ p₁ s₁ c₂ pt hpt
    simp [liftSide, coreSide, hside]
  · cases f₂
    · rw [mem_liftList_padA_of_core I hk] at h; rcases h with ⟨rfl, _⟩
      simp [liftSide]
    · exact absurd h (mem_liftList_padB_of_core I k _ _ _)
  · rw [mem_liftList_var_of_cl] at h; rcases h with ⟨pt, rfl, hpt⟩
    have hside := I.port_side v₂ p₂ s₂ c₁ pt hpt
    simp [liftSide, coreSide, hside.symm]
  · rw [mem_liftList_cl_of_cl] at h; rcases h with ⟨rfl, hne⟩
    simp only [liftSide, coreSide]
    cases I.clFlip c₂ <;> cases r₁ <;> cases r₂ <;> simp_all [clRoleSide]
  · cases f₂
    · rw [mem_liftList_padA_of_core I hk] at h; rcases h with ⟨rfl, _⟩
      simp [liftSide]
    · exact absurd h (mem_liftList_padB_of_core I k _ _ _)
  · cases f₁
    · simp only [liftList] at h; split_ifs at h <;> simp at h
      rcases h with rfl; simp [liftSide]
    · simp [liftList] at h
  · cases f₁
    · simp only [liftList] at h; split_ifs at h <;> simp at h
      rcases h with rfl; simp [liftSide]
    · simp [liftList] at h
  · cases f₁ <;> cases f₂ <;> simp only [liftList] at h <;> (try split_ifs at h) <;>
      simp at h <;> (rcases h with ⟨rfl, rfl⟩; simp [liftSide])

theorem liftList_length_le (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) (a : LiftV I k) :
    (liftList I k a).length ≤ 2 * k := by
  rcases a with (⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, f⟩
  · simp only [liftList]
    cases I.portTo (v, pol, s)
    · simp only [List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega)]; omega
    · simp only [List.length_append, List.length_singleton]
      rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
  · have hlen := extVars_len_le I c r
    cases r <;> simp only [liftList, List.length_append, List.length_singleton, List.length_map] at hlen ⊢
    · rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · rw [padRange_length k _ (by omega) (by omega), padRange_length k _ (by omega) (by omega)]; omega
    · rw [padRange_length k _ (by omega) (by omega)]; omega
    · rw [padRange_length k _ (by omega) (by omega)]; omega
  · cases f <;> simp only [liftList]
    · split_ifs <;> simp <;> omega
    · simp; omega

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
      by_cases hx : x = a
      · subst hx; simp [idxOfDec]
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · simp only [idxOfDec, if_neg hx, List.getElem_cons_succ]
          exact getElem_idxOfDec hxs

theorem idxOfDec_append_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → idxOfDec a (l₁ ++ l₂) = idxOfDec a l₁
  | [], _, h => by cases h
  | x :: xs, l₂, h => by
      by_cases hx : x = a
      · subst hx; simp [idxOfDec]
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hx
        · simp [idxOfDec, hx, idxOfDec_append_of_mem hxs]

theorem idxOfDec_append_of_notMem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∉ l₁ → idxOfDec a (l₁ ++ l₂) = l₁.length + idxOfDec a l₂
  | [], l₂, _ => by simp
  | x :: xs, l₂, h => by
      have hx : x ≠ a := fun he => h (by simp [he])
      have hxs : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
      simp only [List.cons_append, idxOfDec, if_neg hx, List.length_cons,
        idxOfDec_append_of_notMem hxs]; omega

/-- Computable list membership decidability. -/
def decListMem {α : Type*} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then isTrue (by simp [h])
      else match decListMem a xs with
        | isTrue hxs => isTrue (List.mem_cons_of_mem x hxs)
        | isFalse hxs => isFalse (by simp [h, hxs])

/-- The bipartite simple graph on `LiftV I k` (for `k ≥ 2`). -/
def liftGraph (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (LiftV I k) where
  Adj u v := v ∈ liftList I k u
  symm u v h := (liftList_symm I hk u v).1 h
  loopless _ h := liftList_side_ne I hk h rfl

instance liftGraph_decidableRel (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    DecidableRel (liftGraph I hk).Adj :=
  fun u v => decListMem v (liftList I k u)

theorem liftGraph_bipartite (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) (u v : LiftV I k)
    (h : (liftGraph I hk).Adj u v) : liftSide I u ≠ liftSide I v :=
  liftList_side_ne I hk h

theorem liftGraph_degree_eq (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) (v : LiftV I k) :
    (liftGraph I hk).degree v = (liftList I k v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← List.toFinset_card_of_nodup (liftList_nodup I k v)]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, liftGraph]

theorem liftGraph_degree_le (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) (v : LiftV I k) :
    (liftGraph I hk).degree v ≤ 2 * k := by
  rw [liftGraph_degree_eq]; exact liftList_length_le I hk v

/-- Strict preference profile on `liftGraph I hk`. -/
def liftProfile (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (liftGraph I hk) where
  rank u v :=
    haveI : Decidable (v ∈ liftList I k u) := decListMem v (liftList I k u)
    if v ∈ liftList I k u then idxOfDec v (liftList I k u) + 1
    else (liftList I k u).length + 1
  rank_pos u v _ := by split_ifs <;> omega
  rank_le u v h := by
    have h' : v ∈ liftList I k u := h
    rw [liftGraph_degree_eq, if_pos h']
    exact idxOfDec_lt_length_of_mem h'
  rank_inj u v v' hv hv' heq := by
    have hv1 : v ∈ liftList I k u := hv
    have hv2 : v' ∈ liftList I k u := hv'
    rw [if_pos hv1, if_pos hv2] at heq
    have hidx : idxOfDec v (liftList I k u) = idxOfDec v' (liftList I k u) := by omega
    rw [← getElem_idxOfDec hv1, ← getElem_idxOfDec hv2]
    congr 1
  rank_self u := by
    have hnot : u ∉ liftList I k u := fun h => liftList_side_ne I hk h rfl
    rw [liftGraph_degree_eq, if_neg hnot]

/-- Start matching raw involution: vars cross, clauses `x1-y1, x2-y2`, pads `pA-pB`. -/
def startFun (I : Inst2P2N) (k : ℕ) : LiftV I k → LiftV I k
  | .inl (.inl (v, pol, s)) => .inl (.inl (v, !pol, !s))
  | .inl (.inr (c, .x1)) => .inl (.inr (c, .y1))
  | .inl (.inr (c, .y1)) => .inl (.inr (c, .x1))
  | .inl (.inr (c, .x2)) => .inl (.inr (c, .y2))
  | .inl (.inr (c, .y2)) => .inl (.inr (c, .x2))
  | .inr (u, j, b) => .inr (u, j, !b)

private theorem startFun_involutive (I : Inst2P2N) (k : ℕ) :
    Function.Involutive (startFun I k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩)
  · simp [startFun]
  · cases r <;> rfl
  · simp [startFun]

/-- Acceptable starting matching `μ₀`. -/
def startMatching (I : Inst2P2N) (k : ℕ) : Matching (LiftV I k) :=
  ⟨(startFun_involutive I k).toPerm _, startFun_involutive I k⟩

@[simp] theorem startMatching_apply (I : Inst2P2N) (k : ℕ) (x : LiftV I k) :
    (startMatching I k).val x = startFun I k x := rfl

/-- Target matching raw involution: vars parallel, clauses `x1-y2, x2-y1`, pads `pA-pB`. -/
def targetFun (I : Inst2P2N) (k : ℕ) : LiftV I k → LiftV I k
  | .inl (.inl (v, pol, s)) => .inl (.inl (v, pol, !s))
  | .inl (.inr (c, .x1)) => .inl (.inr (c, .y2))
  | .inl (.inr (c, .y2)) => .inl (.inr (c, .x1))
  | .inl (.inr (c, .x2)) => .inl (.inr (c, .y1))
  | .inl (.inr (c, .y1)) => .inl (.inr (c, .x2))
  | .inr (u, j, b) => .inr (u, j, !b)

private theorem targetFun_involutive (I : Inst2P2N) (k : ℕ) :
    Function.Involutive (targetFun I k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩)
  · simp [targetFun]
  · cases r <;> rfl
  · simp [targetFun]

/-- Acceptable `k`-stable target matching `μ*`. -/
def targetMatching (I : Inst2P2N) (k : ℕ) : Matching (LiftV I k) :=
  ⟨(targetFun_involutive I k).toPerm _, targetFun_involutive I k⟩

@[simp] theorem targetMatching_apply (I : Inst2P2N) (k : ℕ) (x : LiftV I k) :
    (targetMatching I k).val x = targetFun I k x := rfl

theorem startMatching_isAcceptable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (liftGraph I hk) (startMatching I k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩)
  · right; change (startMatching I k).val _ ∈ liftList I k _
    simp only [startMatching_apply, startFun]; rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
  · right; change (startMatching I k).val _ ∈ liftList I k _
    cases r <;> (simp only [startMatching_apply, startFun]; rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩)
  · right; change (startMatching I k).val _ ∈ liftList I k _
    cases b <;> simp only [startMatching_apply, startFun, liftList]
    · split_ifs <;> simp
    · simp

theorem targetMatching_isAcceptable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (liftGraph I hk) (targetMatching I k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨u, j, b⟩)
  · right; change (targetMatching I k).val _ ∈ liftList I k _
    simp only [targetMatching_apply, targetFun]; rw [mem_liftList_var_of_var]; exact ⟨rfl, rfl⟩
  · right; change (targetMatching I k).val _ ∈ liftList I k _
    cases r <;> (simp only [targetMatching_apply, targetFun]; rw [mem_liftList_cl_of_cl]; exact ⟨rfl, by decide⟩)
  · right; change (targetMatching I k).val _ ∈ liftList I k _
    cases b <;> simp only [targetMatching_apply, targetFun, liftList]
    · split_ifs <;> simp
    · simp

theorem rank_eq_idxOfDec_add_one (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)
    {u v : LiftV I k} (h : v ∈ liftList I k u) :
    (liftProfile I hk).rank u v = idxOfDec v (liftList I k u) + 1 := by
  simp only [liftProfile, if_pos h]

private theorem target_rank_one_of_not_x (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k)
    (u : LiftV I k) (hnotx : ∀ c, u ≠ .inl (.inr (c, .x1)) ∧ u ≠ .inl (.inr (c, .x2))) :
    (liftProfile I hk).rank u ((targetMatching I k).val u) = 1 := by
  have hmem : (targetMatching I k).val u ∈ liftList I k u := by
    rcases targetMatching_isAcceptable I hk u with hself | hadj
    · exfalso; rcases u with (⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨w, j, b⟩
      · simp [targetFun] at hself
      · cases r <;> simp [targetFun] at hself
      · simp [targetFun] at hself
    · exact hadj
  rw [rank_eq_idxOfDec_add_one I hk hmem]
  rcases u with (⟨v, pol, s⟩ | ⟨c, r⟩) | ⟨w, j, b⟩
  · simp only [targetMatching_apply, targetFun, liftList]
    cases I.portTo (v, pol, s) <;> simp [idxOfDec]
  · cases r
    · exact absurd rfl (hnotx c).1
    · exact absurd rfl (hnotx c).2
    · simp [targetFun, liftList, idxOfDec]
    · simp [targetFun, liftList, idxOfDec]
  · cases b <;> simp only [targetMatching_apply, targetFun, liftList]
    · split_ifs <;> simp [idxOfDec]
    · simp [idxOfDec]
theorem targetMatching_isKStable (I : Inst2P2N) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (liftGraph I hk) (liftProfile I hk).rank k (targetMatching I k) := by
  refine ⟨targetMatching_isAcceptable I hk, ?_⟩
  intro u v ⟨hadj, _, hu, hv⟩
  by_cases hux : ∃ c, u = .inl (.inr (c, .x1)) ∨ u = .inl (.inr (c, .x2))
  · by_cases hvx : ∃ c, v = .inl (.inr (c, .x1)) ∨ v = .inl (.inr (c, .x2))
    · rcases hux with ⟨c₁, rfl | rfl⟩ <;> rcases hvx with ⟨c₂, rfl | rfl⟩ <;>
        (change _ ∈ liftList I k _ at hadj; rw [mem_liftList_cl_of_cl] at hadj; simp [clRoleSide] at hadj)
    · push_neg at hvx
      have hr := target_rank_one_of_not_x I hk v hvx
      have hpos := (liftProfile I hk).rank_pos v u
      omega
  · push_neg at hux
    have hr := target_rank_one_of_not_x I hk u hux
    have hpos := (liftProfile I hk).rank_pos u v
    omega

end Roommates.Convergence.ReachTargetBip2k
