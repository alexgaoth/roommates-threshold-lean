import Convergence.Defs
import Convergence.BipartiteWeak
import Complexity.NPComplete

/-!
# coNP-Hardness of Single-Instance Weak `k`-Convergence from Every Acceptable Start (`k ≥ 2`)

For every 3-CNF `φ` (`Complexity.Formula`) and every `k ≥ 2`, we construct a strict graph profile
`(conpNormGraph φ hk, conpNormProfile φ hk)` on `CoNPV (normFormula φ) k` of size
`3 n' + 8 m' + 4 k + 5` (linear in `n + m` for each fixed `k ≥ 2`, or unary `k`) such that:
1. `WeakConvergesFromEmpty (conpNormGraph φ hk) (conpNormProfile φ hk).rank k` ALWAYS holds (even
   for `k ≥ 1`; hence a `k`-stable matching always exists and is reachable from `emptyMatching`).
2. `WeakConverges (conpNormGraph φ hk) (conpNormProfile φ hk).rank k ↔ ¬ φ.Satisfiable` (a trapping
   acceptable start matching exists if and only if `φ` is satisfiable).

External facts not formalized in Lean (needed to conclude coNP-hardness for each fixed `k ≥ 2`,
or unary `k`):
(i) 3-SAT is NP-complete (so UNSAT is coNP-complete);
(ii) for each fixed `k ≥ 2` (or unary `k`), the reduction `φ ↦ (conpNormGraph φ hk, conpNormProfile φ hk)`
     is computable in polynomial time (explicit preference lists, size `≤ 3n + 8m + 4k + 16`).

Caveats: `conpNormGraph` has incomplete preference lists and unbounded degree (each pad lists
all non-pad vertices, and `r₀` lists all literal vertices `t_v, f_v`); no complexity upper bound
is proved here.
-/

namespace Roommates.Convergence.WeakProfileCoNP

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-! ## Section 1: Clause Normalization and Vertex Set `CoNPV` -/

/-- Replace an empty-clause formula with a 1-clause satisfiable formula `(x₀ ∨ x₀ ∨ x₀)`,
preserving `Satisfiable` while guaranteeing at least one clause. -/
def normFormula (φ : Formula) : Formula :=
  match φ.clauses with
  | [] => ⟨1, [fun _ => (⟨0, by omega⟩, true)]⟩
  | _ :: _ => φ

theorem normFormula_clauses_pos (φ : Formula) : 0 < (normFormula φ).clauses.length := by
  unfold normFormula
  cases hc : φ.clauses with
  | nil => simp
  | cons _ _ => simp [hc]

theorem normFormula_satisfiable (φ : Formula) :
    (normFormula φ).Satisfiable ↔ φ.Satisfiable := by
  unfold normFormula
  cases hc : φ.clauses with
  | nil =>
    constructor
    · intro _; exact ⟨fun _ => true, fun c => by simp [hc] at c; exact Fin.elim0 c⟩
    · intro _; exact ⟨fun _ => true, fun c => ⟨0, by fin_cases c; rfl⟩⟩
  | cons _ _ => rfl

/-- Vertex type for the coNP reduction on a formula `φ` and threshold `k`. -/
inductive CoNPV (φ : Formula) (k : ℕ) where
  | cln : Fin 4 → CoNPV φ k
  | cyc : Fin 3 → CoNPV φ k
  | pad : PadV k → CoNPV φ k
  | var : Fin φ.numVars → Fin 3 → CoNPV φ k
  | cls : Fin φ.clauses.length → Fin 8 → CoNPV φ k
  deriving DecidableEq

/-- Explicit equivalence for `Fintype` and exact vertex count. -/
def coNPVEquiv (φ : Formula) (k : ℕ) :
    CoNPV φ k ≃
      (Fin 4 ⊕ Fin 3 ⊕ PadV k ⊕ (Fin φ.numVars × Fin 3) ⊕ (Fin φ.clauses.length × Fin 8)) where
  toFun
    | .cln i => Sum.inl i
    | .cyc i => Sum.inr (Sum.inl i)
    | .pad p => Sum.inr (Sum.inr (Sum.inl p))
    | .var v t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (v, t))))
    | .cls c t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, t))))
  invFun
    | Sum.inl i => .cln i
    | Sum.inr (Sum.inl i) => .cyc i
    | Sum.inr (Sum.inr (Sum.inl p)) => .pad p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (v, t)))) => .var v t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, t)))) => .cls c t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance (φ : Formula) (k : ℕ) : Fintype (CoNPV φ k) :=
  Fintype.ofEquiv _ (coNPVEquiv φ k).symm

theorem card_CoNPV_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (CoNPV φ k) = 3 * φ.numVars + 8 * φ.clauses.length + (4 * k + 5) := by
  rw [Fintype.card_congr (coNPVEquiv φ k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, PadV]
  omega

theorem card_CoNPV_norm_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (CoNPV (normFormula φ) k) ≤ 3 * φ.numVars + 8 * φ.clauses.length + (4 * k + 16) := by
  rw [card_CoNPV_eq (normFormula φ) hk]
  unfold normFormula
  cases hc : φ.clauses with
  | nil => simp; omega
  | cons _ _ => dsimp only; rw [hc]; omega

/-! ## Section 2: Vertex Abbreviations and Pad Tournament Lists -/

abbrev vR {φ : Formula} {k : ℕ} (i : Fin 4) : CoNPV φ k := .cln i
abbrev vC {φ : Formula} {k : ℕ} (i : Fin 3) : CoNPV φ k := .cyc i
abbrev vP {φ : Formula} {k : ℕ} (p : PadV k) : CoNPV φ k := .pad p
abbrev vX {φ : Formula} {k : ℕ} (v : Fin φ.numVars) : CoNPV φ k := .var v 0
abbrev vT {φ : Formula} {k : ℕ} (v : Fin φ.numVars) : CoNPV φ k := .var v 1
abbrev vF {φ : Formula} {k : ℕ} (v : Fin φ.numVars) : CoNPV φ k := .var v 2
abbrev vE {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) : CoNPV φ k := .cls c 0
abbrev vD {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) : CoNPV φ k := .cls c 1
abbrev vD1 {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) : CoNPV φ k := .cls c 2
abbrev vD2 {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) : CoNPV φ k := .cls c 3
abbrev vD3 {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) : CoNPV φ k := .cls c 4
abbrev vL {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (a : Fin 3) : CoNPV φ k :=
  .cls c ⟨a.val + 5, by omega⟩

/-- Variable literal vertex (`vT` or `vF`) matching polarity `pol`. -/
def varLit {φ : Formula} {k : ℕ} (v : Fin φ.numVars) (pol : Bool) : CoNPV φ k :=
  if pol then vT v else vF v

/-- Literal vertex for slot `(c, a)` of formula `φ`. -/
def clLitV {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (a : Fin 3) : CoNPV φ k :=
  varLit (φ.clauses[c] a).1 (φ.clauses[c] a).2

/-- Clause-tree parent of literal node `vL c a`: `vD3 c` for `a = 0, 1` and `vD1 c` for `a = 2`. -/
def clParV {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (a : Fin 3) : CoNPV φ k :=
  if a.val = 2 then vD1 c else vD3 c

def cpPads (φ : Formula) (k : ℕ) : List (CoNPV φ k) := (allPads k).map CoNPV.pad
def cpP0 (φ : Formula) (k : ℕ) : List (CoNPV φ k) := (cpPads φ k).take (k - 1)
def cpP1 (φ : Formula) (k : ℕ) : List (CoNPV φ k) := ((cpPads φ k).drop (k - 1)).take (k - 1)
def cpP2 (φ : Formula) (k : ℕ) : List (CoNPV φ k) := (cpPads φ k).drop (2 * (k - 1))

private theorem cpPads_nodup (φ : Formula) (k : ℕ) : (cpPads φ k).Nodup :=
  (allPads_nodup k).map fun _ _ h => CoNPV.pad.inj h

private theorem cpPads_length (φ : Formula) (k : ℕ) : (cpPads φ k).length = 4 * k - 2 := by
  simp [cpPads, allPads_length]

private theorem mem_cpPads_iff (φ : Formula) (k : ℕ) (x : CoNPV φ k) :
    x ∈ cpPads φ k ↔ ∃ p, x = .pad p := by
  simp [cpPads, mem_allPads, eq_comm]

private theorem cpP_append (φ : Formula) (k : ℕ) :
    cpP0 φ k ++ cpP1 φ k ++ cpP2 φ k = cpPads φ k := by
  have h1 : cpP0 φ k ++ cpP1 φ k = (cpPads φ k).take (2 * (k - 1)) := by
    unfold cpP0 cpP1
    have := List.take_add (l := cpPads φ k) (i := k - 1) (j := k - 1)
    rw [show k - 1 + (k - 1) = 2 * (k - 1) by omega] at this
    exact this.symm
  rw [h1]; exact List.take_append_drop _ _

private theorem cpP0_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (cpP0 φ k).length = k - 1 := by
  simp [cpP0, cpPads_length]; omega

private theorem cpP1_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (cpP1 φ k).length = k - 1 := by
  simp [cpP1, cpPads_length]; omega

private theorem cpP2_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (cpP2 φ k).length = 2 * k := by
  simp [cpP2, cpPads_length]; omega

/-- Cyclic opposite-side window of `k - 1` pads strictly after `p` in `K_{2k-1, 2k-1}`. -/
def cpPadWin (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) : List (CoNPV φ k) :=
  (List.range (k - 1)).map fun t =>
    .pad (⟨(p.1.val + t + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, !p.2)

/-- Pad-only preference prefix (all `2k - 1` opposite-side pads):
`[padMate p] ++ cpPadWin p ++ remaining opposite-side pads`. -/
def cpPadOnly (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) : List (CoNPV φ k) :=
  .pad (padMate p) :: cpPadWin φ hk p ++
    (cpPads φ k).filter (fun z => match z with
      | .pad q => decide (q.2 = !p.2 ∧ q ≠ padMate p ∧ .pad q ∉ cpPadWin φ hk p)
      | _ => false)

private theorem cpPadWin_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (cpPadWin φ hk p).Nodup := by
  refine List.nodup_range.map_on ?_
  intro a ha b hb h
  simp only [List.mem_range] at ha hb
  have hv : (p.1.val + a + 1) % (2 * k - 1) = (p.1.val + b + 1) % (2 * k - 1) :=
    congrArg (fun x => x.1.val) (CoNPV.pad.inj h)
  have hp := p.1.isLt
  by_cases h1 : p.1.val + a + 1 < 2 * k - 1 <;> by_cases h2 : p.1.val + b + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem cpPadWin_not_mem_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    .pad p ∉ cpPadWin φ hk p := by
  intro h; rw [cpPadWin, List.mem_map] at h
  rcases h with ⟨_, _, heq⟩
  have hb := congrArg (fun x => x.2) (CoNPV.pad.inj heq); dsimp only at hb
  cases p.2 <;> simp at hb

private theorem cpPadWin_not_mem_mate (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    .pad (padMate p) ∉ cpPadWin φ hk p := by
  intro h; rw [cpPadWin, List.mem_map] at h
  rcases h with ⟨t, ht, heq⟩; rw [List.mem_range] at ht
  have hv : (p.1.val + t + 1) % (2 * k - 1) = p.1.val :=
    congrArg (fun x => x.1.val) (CoNPV.pad.inj heq)
  have hp := p.1.isLt
  by_cases h1 : p.1.val + t + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem cpPadWin_asymm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k}
    (hpq : .pad q ∈ cpPadWin φ hk p) : .pad p ∉ cpPadWin φ hk q := by
  intro hqp
  rw [cpPadWin, List.mem_map] at hpq hqp
  rcases hpq with ⟨t1, ht1, he1⟩; rcases hqp with ⟨t2, ht2, he2⟩
  rw [List.mem_range] at ht1 ht2
  have hv1 : (p.1.val + t1 + 1) % (2 * k - 1) = q.1.val :=
    congrArg (fun x => x.1.val) (CoNPV.pad.inj he1)
  have hv2 : (q.1.val + t2 + 1) % (2 * k - 1) = p.1.val :=
    congrArg (fun x => x.1.val) (CoNPV.pad.inj he2)
  have hp := p.1.isLt; have hq := q.1.isLt
  by_cases h1 : p.1.val + t1 + 1 < 2 * k - 1 <;> by_cases h2 : q.1.val + t2 + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt h1] at hv1; rw [Nat.mod_eq_of_lt h2] at hv2; omega
  · rw [Nat.mod_eq_of_lt h1] at hv1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv2; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
    rw [Nat.mod_eq_of_lt h2] at hv2; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv2; omega

private theorem cpPadOnly_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (cpPadOnly φ hk p).Nodup := by
  unfold cpPadOnly; rw [List.cons_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro h; rcases List.mem_append.mp h with h1 | h2
    · exact cpPadWin_not_mem_mate φ hk p h1
    · simp only [List.mem_filter, decide_eq_true_eq] at h2; exact h2.2.2.1 rfl
  · rw [List.nodup_append]
    refine ⟨cpPadWin_nodup φ hk p, (cpPads_nodup φ k).filter _, ?_⟩
    intro a ha b hb heq; subst heq
    rw [List.mem_filter] at hb
    cases a with
    | pad q => simp only [decide_eq_true_eq] at hb; exact hb.2.2.2 ha
    | cln _ | cyc _ | var _ _ | cls _ _ => simp at hb

private theorem mem_cpPadOnly_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) (x : CoNPV φ k) :
    x ∈ cpPadOnly φ hk p ↔ ∃ q : PadV k, x = .pad q ∧ q.2 = !p.2 := by
  constructor
  · intro h
    simp only [cpPadOnly, List.cons_append, List.mem_cons, List.mem_append, List.mem_filter] at h
    rcases h with rfl | h1 | ⟨h1, h2⟩
    · exact ⟨padMate p, rfl, rfl⟩
    · rw [cpPadWin, List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rcases (mem_cpPads_iff φ k x).mp h1 with ⟨q, rfl⟩
      simp only [decide_eq_true_eq] at h2
      exact ⟨q, rfl, h2.1⟩
  · rintro ⟨q, rfl, hside⟩
    simp only [cpPadOnly, List.cons_append, List.mem_cons, List.mem_append, List.mem_filter]
    by_cases h1 : q = padMate p
    · exact Or.inl (congrArg CoNPV.pad h1)
    · by_cases h2 : (.pad q : CoNPV φ k) ∈ cpPadWin φ hk p
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨(mem_cpPads_iff φ k _).mpr ⟨q, rfl⟩, by simp [hside, h1, h2]⟩)

/-! ## Section 3: Preference Lists, Graph, and Strict Profile -/

def cpAllTF (φ : Formula) (k : ℕ) : List (CoNPV φ k) :=
  (List.finRange φ.numVars).flatMap fun v => [vT v, vF v]

def cpAllE (φ : Formula) (k : ℕ) : List (CoNPV φ k) :=
  (List.finRange φ.clauses.length).map vE

def cpOccs (φ : Formula) (k : ℕ) (v : Fin φ.numVars) (pol : Bool) : List (CoNPV φ k) :=
  (allOccs φ).filterMap fun p =>
    if φ.clauses[p.1] p.2 = (v, pol) then some (vL p.1 p.2) else none

def cpNonPads (φ : Formula) (k : ℕ) : List (CoNPV φ k) :=
  [vR 0, vR 1, vR 2, vR 3, vC 0, vC 1, vC 2] ++
  ((List.finRange φ.numVars).flatMap fun v => [vX v, vT v, vF v]) ++
  ((List.finRange φ.clauses.length).flatMap fun c =>
    [vE c, vD c, vD1 c, vD2 c, vD3 c, vL c 0, vL c 1, vL c 2])

private theorem mem_cpAllTF_iff (φ : Formula) (k : ℕ) (x : CoNPV φ k) :
    x ∈ cpAllTF φ k ↔ ∃ v pol, x = varLit v pol := by
  simp only [cpAllTF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, rfl | rfl⟩
    · exact ⟨v, true, rfl⟩
    · exact ⟨v, false, rfl⟩
  · rintro ⟨v, pol, rfl⟩; cases pol <;> exact ⟨v, by simp [varLit]⟩

private theorem mem_cpAllE_iff (φ : Formula) (k : ℕ) (x : CoNPV φ k) :
    x ∈ cpAllE φ k ↔ ∃ c, x = vE c := by
  simp [cpAllE, eq_comm]

private theorem mem_cpOccs_iff (φ : Formula) (k : ℕ) (v : Fin φ.numVars) (pol : Bool)
    (x : CoNPV φ k) :
    x ∈ cpOccs φ k v pol ↔ ∃ c a, x = vL c a ∧ φ.clauses[c] a = (v, pol) := by
  simp only [cpOccs, List.mem_filterMap, mem_allOccs, true_and]
  constructor
  · rintro ⟨⟨c, a⟩, h⟩
    split_ifs at h with heq
    · exact ⟨c, a, (Option.some.inj h).symm, heq⟩
  · rintro ⟨c, a, rfl, heq⟩
    exact ⟨(c, a), by simp [heq]⟩

private theorem mem_cpNonPads_iff (φ : Formula) (k : ℕ) (x : CoNPV φ k) :
    x ∈ cpNonPads φ k ↔ ∀ p, x ≠ .pad p := by
  constructor
  · intro h p heq; subst heq
    simp only [cpNonPads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with ((h | ⟨_, h⟩) | ⟨_, h⟩) <;> simp at h
  · intro h
    simp only [cpNonPads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and]
    cases x with
    | cln i => fin_cases i <;> simp
    | cyc i => fin_cases i <;> simp
    | pad p => exact absurd rfl (h p)
    | var v t => fin_cases t <;> exact Or.inl (Or.inr ⟨v, by simp⟩)
    | cls c t =>
      fin_cases t <;> exact Or.inr ⟨c, by simp [vE, vD, vD1, vD2, vD3, vL]⟩

/-- Strict preference lists for every vertex of `CoNPV φ k`. -/
def conpPref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : CoNPV φ k → List (CoNPV φ k)
  | .cln ⟨0, _⟩ => [vR 1, vR 2] ++ cpP0 φ k ++ [vR 3] ++ cpP1 φ k ++ cpAllTF φ k ++ cpP2 φ k
  | .cln ⟨1, _⟩ => [vR 2] ++ cpP0 φ k ++ [vC 0, vC 1, vC 2] ++ cpP1 φ k ++ [vR 0] ++ cpP2 φ k
  | .cln ⟨2, _⟩ => [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1] ++ cpP2 φ k
  | .cln ⟨3, _⟩ => [vR 0] ++ cpP0 φ k ++ [vR 2] ++ cpP1 φ k ++ cpP2 φ k
  | .cyc ⟨0, _⟩ => [vC 1] ++ cpAllE φ k ++ cpP0 φ k ++ [vC 2] ++ cpP1 φ k ++ [vR 1] ++ cpP2 φ k
  | .cyc ⟨1, _⟩ => [vC 2] ++ cpP0 φ k ++ [vC 0] ++ cpP1 φ k ++ [vR 1] ++ cpP2 φ k
  | .cyc ⟨2, _⟩ => [vC 0] ++ cpP0 φ k ++ [vC 1] ++ cpP1 φ k ++ [vR 1] ++ cpP2 φ k
  | .pad p => cpPadOnly φ hk p ++ cpNonPads φ k
  | .var v ⟨0, _⟩ => [vT v, vF v] ++ cpPads φ k
  | .var v ⟨1, _⟩ => [vR 0, vX v] ++ cpP0 φ k ++ cpOccs φ k v true ++ cpP1 φ k ++ cpP2 φ k
  | .var v ⟨2, _⟩ => [vR 0, vX v] ++ cpP0 φ k ++ cpOccs φ k v false ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨0, _⟩ => [vC 0, vD c] ++ cpPads φ k
  | .cls c ⟨1, _⟩ => [vD1 c] ++ cpP0 φ k ++ [vE c] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨2, _⟩ => [vL c 2, vD2 c] ++ cpP0 φ k ++ [vD c] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨3, _⟩ => [vD3 c] ++ cpP0 φ k ++ [vD1 c] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨4, _⟩ => [vL c 0, vL c 1] ++ cpP0 φ k ++ [vD2 c] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨5, _⟩ => [clLitV c 0] ++ cpP0 φ k ++ [clParV c 0] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨6, _⟩ => [clLitV c 1] ++ cpP0 φ k ++ [clParV c 1] ++ cpP1 φ k ++ cpP2 φ k
  | .cls c ⟨7, _⟩ => [clLitV c 2] ++ cpP0 φ k ++ [clParV c 2] ++ cpP1 φ k ++ cpP2 φ k

private theorem cpP0_nodup (φ : Formula) (k : ℕ) : (cpP0 φ k).Nodup :=
  (cpPads_nodup φ k).take

private theorem cpP1_nodup (φ : Formula) (k : ℕ) : (cpP1 φ k).Nodup :=
  (cpPads_nodup φ k).drop.take

private theorem cpP2_nodup (φ : Formula) (k : ℕ) : (cpP2 φ k).Nodup :=
  (cpPads_nodup φ k).drop

private theorem cpP_disj_01 (φ : Formula) (k : ℕ) :
    ∀ x ∈ cpP0 φ k, x ∉ cpP1 φ k := by
  have h := cpPads_nodup φ k; rw [← cpP_append φ k] at h
  intro x hx hx1; exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.2 x hx x hx1 rfl

private theorem cpP_disj_02 (φ : Formula) (k : ℕ) :
    ∀ x ∈ cpP0 φ k, x ∉ cpP2 φ k := by
  have h := cpPads_nodup φ k; rw [← cpP_append φ k] at h
  intro x hx hx2; exact (List.nodup_append.mp h).2.2 x (List.mem_append_left _ hx) x hx2 rfl

private theorem cpP_disj_12 (φ : Formula) (k : ℕ) :
    ∀ x ∈ cpP1 φ k, x ∉ cpP2 φ k := by
  have h := cpPads_nodup φ k; rw [← cpP_append φ k] at h
  intro x hx hx2; exact (List.nodup_append.mp h).2.2 x (List.mem_append_right _ hx) x hx2 rfl

private theorem mem_cpP_isPad {φ : Formula} {k : ℕ} {l : List (CoNPV φ k)}
    (hsub : ∀ x ∈ l, x ∈ cpPads φ k) {x : CoNPV φ k} (hx : x ∈ l) : ∃ p, x = .pad p :=
  (mem_cpPads_iff φ k x).mp (hsub x hx)

private theorem mem_cpP0_pad {φ : Formula} {k : ℕ} {x : CoNPV φ k} (h : x ∈ cpP0 φ k) :
    ∃ p, x = .pad p := mem_cpP_isPad (fun _ hx => List.mem_of_mem_take hx) h

private theorem mem_cpP1_pad {φ : Formula} {k : ℕ} {x : CoNPV φ k} (h : x ∈ cpP1 φ k) :
    ∃ p, x = .pad p :=
  mem_cpP_isPad (fun _ hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)) h

private theorem mem_cpP2_pad {φ : Formula} {k : ℕ} {x : CoNPV φ k} (h : x ∈ cpP2 φ k) :
    ∃ p, x = .pad p := mem_cpP_isPad (fun _ hx => List.mem_of_mem_drop hx) h

private theorem mem_cpP_iff (φ : Formula) (k : ℕ) (x : CoNPV φ k) :
    (x ∈ cpP0 φ k ∨ x ∈ cpP1 φ k ∨ x ∈ cpP2 φ k) ↔ ∃ p, x = .pad p := by
  rw [← mem_cpPads_iff φ k x, ← cpP_append φ k]
  simp only [List.mem_append, or_assoc]

private theorem cpAllTF_nodup (φ : Formula) (k : ℕ) : (cpAllTF φ k).Nodup := by
  unfold cpAllTF; rw [List.nodup_flatMap]
  refine ⟨fun v _ => by simp, (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
  intro u _ v _ hne x hu xv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu xv
  rcases hu with rfl | rfl <;> rcases xv with h | h <;> simp at h; all_goals exact hne h

private theorem cpAllE_nodup (φ : Formula) (k : ℕ) : (cpAllE φ k).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => (CoNPV.cls.inj h).1

private theorem cpOccs_nodup (φ : Formula) (k : ℕ) (v : Fin φ.numVars) (pol : Bool) :
    (cpOccs φ k v pol).Nodup := by
  unfold cpOccs
  refine (nodup_allOccs φ).filterMap ?_
  intro ⟨c1, a1⟩ ⟨c2, a2⟩ x h1 h2
  split_ifs at h1 with hc1
  · split_ifs at h2 with hc2
    · have h := (Option.some.inj h1).trans (Option.some.inj h2).symm
      rcases CoNPV.cls.inj h with ⟨rfl, ha⟩
      have : a1.val = a2.val := by have := congrArg Fin.val ha; dsimp [vL] at this; omega
      exact Prod.ext rfl (Fin.ext this)
    · cases h2
  · cases h1

private theorem cpNonPads_nodup (φ : Formula) (k : ℕ) : (cpNonPads φ k).Nodup := by
  unfold cpNonPads; rw [List.nodup_append, List.nodup_append]
  have h1 : ([vR 0, vR 1, vR 2, vR 3, vC 0, vC 1, vC 2] : List (CoNPV φ k)).Nodup := by
    simp [List.nodup_cons]
  have h2 : ((List.finRange φ.numVars).flatMap fun v => [vX v, vT v, vF v] : List (CoNPV φ k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => by simp [List.nodup_cons], (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro u _ v _ hne x hu xv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu xv
    rcases hu with rfl | rfl | rfl <;> rcases xv with h | h | h <;> simp at h
    all_goals exact hne h
  have h3 : ((List.finRange φ.clauses.length).flatMap fun c =>
      [vE c, vD c, vD1 c, vD2 c, vD3 c, vL c 0, vL c 1, vL c 2] : List (CoNPV φ k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp [List.nodup_cons, vE, vD, vD1, vD2, vD3, vL],
      (List.nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro c1 _ c2 _ hne x h1' h2'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1' h2'
    rcases h1' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases h2' with h|h|h|h|h|h|h|h <;> simp [vE, vD, vD1, vD2, vD3, vL] at h
    all_goals exact hne h
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha b hb heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and] at ha hb
    rcases hb with ⟨_, h | h | h⟩ <;> subst h <;> simp at ha
  · intro a ha b hb heq; subst heq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and] at ha hb
    rcases hb with ⟨_, h|h|h|h|h|h|h|h⟩ <;> subst h <;> rcases ha with h | ⟨_, h|h|h⟩ <;> simp [vE, vD, vD1, vD2, vD3, vL] at h

private theorem nodup_segments_pad {φ : Formula} {k : ℕ}
    {A B C : List (CoNPV φ k)}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hAnp : ∀ x ∈ A, ∀ p, x ≠ .pad p) (hBnp : ∀ x ∈ B, ∀ p, x ≠ .pad p)
    (hCnp : ∀ x ∈ C, ∀ p, x ≠ .pad p)
    (hAB : ∀ x ∈ A, x ∉ B) (hAC : ∀ x ∈ A, x ∉ C) (hBC : ∀ x ∈ B, x ∉ C) :
    (A ++ cpP0 φ k ++ B ++ cpP1 φ k ++ C ++ cpP2 φ k).Nodup := by
  have hdisj : ∀ (X Y : List (CoNPV φ k)),
      (∀ x ∈ X, ∀ p, x ≠ .pad p) → (∀ y ∈ Y, ∃ p, y = .pad p) →
      ∀ a ∈ X, ∀ b ∈ Y, a ≠ b := by
    intro X Y hX hY a ha b hb heq; subst heq; rcases hY a hb with ⟨p, rfl⟩; exact hX _ ha p rfl
  simp only [List.nodup_append, List.mem_append]
  refine ⟨⟨⟨⟨⟨hA, cpP0_nodup φ k, hdisj A (cpP0 φ k) hAnp (fun _ h => mem_cpP0_pad h)⟩, hB, ?_⟩,
      cpP1_nodup φ k, ?_⟩, hC, ?_⟩, cpP2_nodup φ k, ?_⟩
  · rintro a (ha | ha) b hb rfl
    · exact hAB a ha hb
    · rcases mem_cpP0_pad ha with ⟨p, rfl⟩; exact hBnp _ hb p rfl
  · rintro a ((ha | ha) | ha) b hb rfl
    · rcases mem_cpP1_pad hb with ⟨p, rfl⟩; exact hAnp _ ha p rfl
    · exact cpP_disj_01 φ k a ha hb
    · rcases mem_cpP1_pad hb with ⟨p, rfl⟩; exact hBnp _ ha p rfl
  · rintro a (((ha | ha) | ha) | ha) b hb rfl
    · exact hAC a ha hb
    · rcases mem_cpP0_pad ha with ⟨p, rfl⟩; exact hCnp _ hb p rfl
    · exact hBC a ha hb
    · rcases mem_cpP1_pad ha with ⟨p, rfl⟩; exact hCnp _ hb p rfl
  · rintro a ((((ha | ha) | ha) | ha) | ha) b hb rfl
    · rcases mem_cpP2_pad hb with ⟨p, rfl⟩; exact hAnp _ ha p rfl
    · exact cpP_disj_02 φ k a ha hb
    · rcases mem_cpP2_pad hb with ⟨p, rfl⟩; exact hBnp _ ha p rfl
    · exact cpP_disj_12 φ k a ha hb
    · rcases mem_cpP2_pad hb with ⟨p, rfl⟩; exact hCnp _ ha p rfl

private theorem conpPref_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (u : CoNPV φ k) :
    (conpPref φ hk u).Nodup := by
  cases u with
  | cln i =>
    fin_cases i
    · exact nodup_segments_pad (by simp) (by simp) (cpAllTF_nodup φ k)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl <;> simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; rcases (mem_cpAllTF_iff φ k x).mp hx with ⟨v, pol, rfl⟩; cases pol <;> simp [varLit])
        (by intro x hx; simp at hx ⊢; rcases hx with rfl|rfl <;> simp)
        (by intro x hx h; rcases (mem_cpAllTF_iff φ k x).mp h with ⟨v, pol, rfl⟩; cases pol <;> simp [varLit] at hx)
        (by intro x hx h; simp at hx; subst hx; rcases (mem_cpAllTF_iff φ k _).mp h with ⟨v, pol, h'⟩; cases pol <;> simp [varLit] at h')
    · exact nodup_segments_pad (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl|rfl <;> simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl|rfl|rfl <;> simp)
    · exact nodup_segments_pad (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
    · simpa [conpPref] using nodup_segments_pad (A := [vR 0]) (B := [vR 2]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp) (by simp) (by simp)
  | cyc i =>
    fin_cases i
    · have hA : ([vC 1] ++ cpAllE φ k).Nodup := by
        rw [List.nodup_append]; refine ⟨by simp, cpAllE_nodup φ k, ?_⟩
        intro a ha b hb heq; simp at ha; subst ha; subst heq
        rcases (mem_cpAllE_iff φ k _).mp hb with ⟨c, h⟩; simp at h
      exact nodup_segments_pad hA (by simp) (by simp)
        (by intro x hx p; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | hx; · simp
            · rcases (mem_cpAllE_iff φ k x).mp hx with ⟨c, rfl⟩; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx h; simp at h; subst h; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | hx; · simp at h
            · rcases (mem_cpAllE_iff φ k _).mp hx with ⟨c, h⟩; simp at h)
        (by intro x hx h; simp at h; subst h; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | hx; · simp at h
            · rcases (mem_cpAllE_iff φ k _).mp hx with ⟨c, h⟩; simp at h)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
    · exact nodup_segments_pad (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
    · exact nodup_segments_pad (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp)
  | pad p =>
    rw [conpPref, List.nodup_append]
    refine ⟨cpPadOnly_nodup φ hk p, cpNonPads_nodup φ k, ?_⟩
    intro a ha b hb heq; subst heq
    rcases (mem_cpPadOnly_iff φ hk p a).mp ha with ⟨q, rfl, _⟩
    exact (mem_cpNonPads_iff φ k _).mp hb q rfl
  | var v t =>
    fin_cases t
    · rw [conpPref, List.nodup_append]
      refine ⟨by simp, cpPads_nodup φ k, ?_⟩
      intro a ha b hb heq; subst heq
      rcases (mem_cpPads_iff φ k a).mp hb with ⟨p, rfl⟩; simp at ha
    · simpa [conpPref] using nodup_segments_pad (A := [vR 0, vX v]) (B := cpOccs φ k v true) (C := [])
        (by simp) (cpOccs_nodup φ k v true) (by simp)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl <;> simp)
        (by intro x hx p; rcases (mem_cpOccs_iff φ k v true x).mp hx with ⟨c, a, rfl, _⟩; simp [vL])
        (by simp)
        (by intro x hx h; rcases (mem_cpOccs_iff φ k v true x).mp h with ⟨c, a, rfl, _⟩; simp [vL] at hx)
        (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [vR 0, vX v]) (B := cpOccs φ k v false) (C := [])
        (by simp) (cpOccs_nodup φ k v false) (by simp)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl <;> simp)
        (by intro x hx p; rcases (mem_cpOccs_iff φ k v false x).mp hx with ⟨c, a, rfl, _⟩; simp [vL])
        (by simp)
        (by intro x hx h; rcases (mem_cpOccs_iff φ k v false x).mp h with ⟨c, a, rfl, _⟩; simp [vL] at hx)
        (by simp) (by simp)
  | cls c t =>
    fin_cases t
    · rw [conpPref, List.nodup_append]
      refine ⟨by simp, cpPads_nodup φ k, ?_⟩
      intro a ha b hb heq; subst heq
      rcases (mem_cpPads_iff φ k a).mp hb with ⟨p, rfl⟩; simp at ha
    · simpa [conpPref] using nodup_segments_pad (A := [vD1 c]) (B := [vE c]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [vL c 2, vD2 c]) (B := [vD c]) (C := [])
        (by simp [vL, vD2]) (by simp) (by simp)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl <;> simp [vL])
        (by intro x hx p; simp at hx; subst hx; simp) (by simp)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl|rfl <;> simp [vL]) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [vD3 c]) (B := [vD1 c]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; simp)
        (by intro x hx p; simp at hx; subst hx; simp) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; simp) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [vL c 0, vL c 1]) (B := [vD2 c]) (C := [])
        (by simp [vL]) (by simp) (by simp)
        (by intro x hx p; simp at hx; rcases hx with rfl|rfl <;> simp [vL])
        (by intro x hx p; simp at hx; subst hx; simp) (by simp)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl|rfl <;> simp [vL]) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [clLitV c 0]) (B := [clParV c 0]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; unfold clLitV varLit; split_ifs <;> simp)
        (by intro x hx p; simp at hx; subst hx; simp [clParV]) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; unfold clLitV varLit clParV; split_ifs <;> simp) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [clLitV c 1]) (B := [clParV c 1]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; unfold clLitV varLit; split_ifs <;> simp)
        (by intro x hx p; simp at hx; subst hx; simp [clParV]) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; unfold clLitV varLit clParV; split_ifs <;> simp) (by simp) (by simp)
    · simpa [conpPref] using nodup_segments_pad (A := [clLitV c 2]) (B := [clParV c 2]) (C := [])
        (by simp) (by simp) (by simp)
        (by intro x hx p; simp at hx; subst hx; unfold clLitV varLit; split_ifs <;> simp)
        (by intro x hx p; simp at hx; subst hx; simp [clParV]) (by simp)
        (by intro x hx; simp at hx ⊢; subst hx; unfold clLitV varLit clParV; split_ifs <;> simp) (by simp) (by simp)

private theorem conpPref_irrefl (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (u : CoNPV φ k) :
    u ∉ conpPref φ hk u := by
  cases u with
  | cln i =>
    fin_cases i
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((h|h)|h)|h)|h)|h)|h
      · simp at h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases (mem_cpAllTF_iff φ k _).mp h with ⟨v, pol, hp⟩; cases pol <;> simp [varLit] at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|(h|h|h))|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · simp at h
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
  | cyc i =>
    fin_cases i
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((h|h)|h)|h)|h)|h)|h
      · simp at h
      · rcases (mem_cpAllE_iff φ k _).mp h with ⟨c, hc⟩; simp at hc
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
  | pad p =>
    intro h; simp only [conpPref, List.mem_append] at h
    rcases h with h | h
    · rcases (mem_cpPadOnly_iff φ hk p _).mp h with ⟨q, hq, hs⟩; rcases CoNPV.pad.inj hq with rfl; cases p.2 <;> simp at hs
    · exact (mem_cpNonPads_iff φ k _).mp h p rfl
  | var v t =>
    fin_cases t
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h|h)|h
      · simp at h
      · simp at h
      · rcases (mem_cpPads_iff φ k _).mp h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp at h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · rcases (mem_cpOccs_iff φ k v true _).mp h with ⟨c, a, ha, _⟩; simp [vL] at ha
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp at h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · rcases (mem_cpOccs_iff φ k v false _).mp h with ⟨c, a, ha, _⟩; simp [vL] at ha
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
  | cls c t =>
    fin_cases t
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (h|h)|h
      · simp at h
      · simp at h
      · rcases (mem_cpPads_iff φ k _).mp h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp [vL] at h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · simp at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((h|h)|h)|h)|h)|h
      · simp [vL] at h
      · simp [vL] at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · unfold clLitV varLit at h; split_ifs at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp [clParV] at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · unfold clLitV varLit at h; split_ifs at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp [clParV] at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp
    · intro h; simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((h|h)|h)|h)|h
      · unfold clLitV varLit at h; split_ifs at h
      · rcases mem_cpP0_pad h with ⟨p, hp⟩; simp at hp
      · simp [clParV] at h
      · rcases mem_cpP1_pad h with ⟨p, hp⟩; simp at hp
      · rcases mem_cpP2_pad h with ⟨p, hp⟩; simp at hp

private theorem pad_mem_conpPref_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u : CoNPV φ k) (p : PadV k) :
    .pad p ∈ conpPref φ hk u ↔ ∀ q : PadV k, u = .pad q → p.2 = !q.2 := by
  have hpad : ∀ (A B C : List (CoNPV φ k)),
      .pad p ∈ A ++ cpP0 φ k ++ B ++ cpP1 φ k ++ C ++ cpP2 φ k := by
    intro A B C
    have hp := (mem_cpP_iff φ k (.pad p)).mpr ⟨p, rfl⟩
    simp only [List.mem_append]; tauto
  have hpad2 : ∀ (A : List (CoNPV φ k)), .pad p ∈ A ++ cpPads φ k := fun A =>
    List.mem_append_right A ((mem_cpPads_iff φ k (.pad p)).mpr ⟨p, rfl⟩)
  cases u with
  | cln i =>
    fin_cases i
    · simpa [conpPref] using hpad [vR 1, vR 2] [vR 3] (cpAllTF φ k)
    · simpa [conpPref] using hpad [vR 2] [vC 0, vC 1, vC 2] [vR 0]
    · simpa [conpPref] using hpad [vR 3] [vR 0] [vR 1]
    · simpa [conpPref] using hpad [vR 0] [vR 2] []
  | cyc i =>
    fin_cases i
    · have := hpad ([vC 1] ++ cpAllE φ k) [vC 2] [vR 1]
      simpa [conpPref, List.append_assoc] using this
    · simpa [conpPref] using hpad [vC 2] [vC 0] [vR 1]
    · simpa [conpPref] using hpad [vC 0] [vC 1] [vR 1]
  | pad q =>
    simp only [conpPref, List.mem_append, mem_cpPadOnly_iff, mem_cpNonPads_iff]
    constructor
    · rintro (⟨r, hr, hside⟩ | h)
      · intro q' hq'; rcases CoNPV.pad.inj hr with rfl; rcases CoNPV.pad.inj hq' with rfl; exact hside
      · exact absurd rfl (h p)
    · intro h; exact Or.inl ⟨p, rfl, h q rfl⟩
  | var v t =>
    fin_cases t
    · simpa [conpPref] using hpad2 [vT v, vF v]
    · simpa [conpPref] using hpad [vR 0, vX v] (cpOccs φ k v true) []
    · simpa [conpPref] using hpad [vR 0, vX v] (cpOccs φ k v false) []
  | cls c t =>
    fin_cases t
    · simpa [conpPref] using hpad2 [vC 0, vD c]
    · simpa [conpPref] using hpad [vD1 c] [vE c] []
    · simpa [conpPref] using hpad [vL c 2, vD2 c] [vD c] []
    · simpa [conpPref] using hpad [vD3 c] [vD1 c] []
    · simpa [conpPref] using hpad [vL c 0, vL c 1] [vD2 c] []
    · simpa [conpPref] using hpad [clLitV c 0] [clParV c 0] []
    · simpa [conpPref] using hpad [clLitV c 1] [clParV c 1] []
    · simpa [conpPref] using hpad [clLitV c 2] [clParV c 2] []

private theorem mem_conpPref_of_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (p : PadV k) (v : CoNPV φ k) :
    v ∈ conpPref φ hk (.pad p) ↔ ∀ q : PadV k, v = .pad q → q.2 = !p.2 := by
  simp only [conpPref, List.mem_append, mem_cpPadOnly_iff, mem_cpNonPads_iff]
  cases v with
  | pad q => simp
  | cln _ | cyc _ | var _ _ | cls _ _ => simp

private theorem conpPref_symm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {u v : CoNPV φ k}
    (h : v ∈ conpPref φ hk u) : u ∈ conpPref φ hk v := by
  by_cases hv : ∃ p, v = .pad p
  · rcases hv with ⟨p, rfl⟩
    rw [pad_mem_conpPref_iff] at h
    rw [mem_conpPref_of_pad]; intro q hq; have := h q hq; cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [hp2, hq2] at this ⊢
  have hnotpad : ∀ p, v ≠ .pad p := fun p heq => hv ⟨p, heq⟩
  cases u with
  | pad p =>
    rw [mem_conpPref_of_pad] at h
    rw [pad_mem_conpPref_iff]; intro q hq; exact absurd hq (hnotpad q)
  | cln i =>
    fin_cases i
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((rfl|rfl)|hp)|rfl)|hp)|htf)|hp
      · simp [conpPref]
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases (mem_cpAllTF_iff φ k _).mp htf with ⟨w, pol, rfl⟩; cases pol <;> simp [varLit, conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|hp)|(rfl|rfl|rfl))|hp)|rfl)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · simp [conpPref]
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|hp)|rfl)|hp)|rfl)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
  | cyc i =>
    fin_cases i
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((((rfl|he)|hp)|rfl)|hp)|rfl)|hp
      · simp [conpPref]
      · rcases (mem_cpAllE_iff φ k _).mp he with ⟨c, rfl⟩; simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|hp)|rfl)|hp)|rfl)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|hp)|rfl)|hp)|rfl)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
  | var w t =>
    fin_cases t
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl|rfl)|hp
      · simp [conpPref]
      · simp [conpPref]
      · rcases (mem_cpPads_iff φ k _).mp hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|rfl)|hp)|ho)|hp)|hp
      · simp [conpPref, mem_cpAllTF_iff]; exact Or.inr (Or.inr (Or.inl ⟨w, Or.inr rfl⟩))
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases (mem_cpOccs_iff φ k w true _).mp ho with ⟨c, a, rfl, heq⟩
        fin_cases a <;> (simp [conpPref, clLitV, varLit]; left; exact (congrArg (fun x : Fin φ.numVars × Bool => if x.2 = true then vT x.1 else vF x.1) heq).symm)
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|rfl)|hp)|ho)|hp)|hp
      · simp [conpPref, mem_cpAllTF_iff]; exact Or.inr (Or.inr (Or.inl ⟨w, Or.inl rfl⟩))
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases (mem_cpOccs_iff φ k w false _).mp ho with ⟨c, a, rfl, heq⟩
        fin_cases a <;> (simp [conpPref, clLitV, varLit]; left; exact (congrArg (fun x : Fin φ.numVars × Bool => if x.2 = true then vT x.1 else vF x.1) heq).symm)
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
  | cls c t =>
    fin_cases t
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (rfl|rfl)|hp
      · simp [conpPref, mem_cpAllE_iff]
      · simp [conpPref]
      · rcases (mem_cpPads_iff φ k _).mp hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|rfl)|hp)|rfl)|hp)|hp
      · simp [conpPref, clParV]
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · simp [conpPref]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with ((((rfl|rfl)|hp)|rfl)|hp)|hp
      · simp [conpPref, clParV]
      · simp [conpPref, clParV]
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [conpPref]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · rcases hlit : φ.clauses[c] 0 with ⟨w, pol⟩
        cases pol <;> simp [clLitV, varLit, hlit, conpPref, mem_cpOccs_iff]
        · exact Or.inr (Or.inl ⟨c, 0, ⟨rfl, rfl⟩, hlit⟩)
        · exact Or.inr (Or.inl ⟨c, 0, ⟨rfl, rfl⟩, hlit⟩)
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [clParV, conpPref, vL]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · rcases hlit : φ.clauses[c] 1 with ⟨w, pol⟩
        cases pol <;> simp [clLitV, varLit, hlit, conpPref, mem_cpOccs_iff]
        · exact Or.inr (Or.inl ⟨c, 1, ⟨rfl, rfl⟩, hlit⟩)
        · exact Or.inr (Or.inl ⟨c, 1, ⟨rfl, rfl⟩, hlit⟩)
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [clParV, conpPref, vL]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (((rfl|hp)|rfl)|hp)|hp
      · rcases hlit : φ.clauses[c] 2 with ⟨w, pol⟩
        cases pol <;> simp [clLitV, varLit, hlit, conpPref, mem_cpOccs_iff]
        · exact Or.inr (Or.inl ⟨c, 2, ⟨rfl, rfl⟩, hlit⟩)
        · exact Or.inr (Or.inl ⟨c, 2, ⟨rfl, rfl⟩, hlit⟩)
      · rcases mem_cpP0_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · simp [clParV, conpPref, vL]
      · rcases mem_cpP1_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)
      · rcases mem_cpP2_pad hp with ⟨p, hp'⟩; exact absurd hp' (hnotpad p)

/-- Adjacency graph of the coNP reduction. -/
def conpGraph (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (CoNPV φ k) :=
  listGraph (conpPref φ hk) (conpPref_irrefl φ hk) (fun _ _ => conpPref_symm φ hk)

instance conpGraphDecidable (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (conpGraph φ hk).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ conpPref φ hk u))

/-- Strict graph profile of the coNP reduction. -/
def conpProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (conpGraph φ hk) :=
  listProfile (conpPref φ hk) (conpPref_nodup φ hk) (conpPref_irrefl φ hk)
    (fun _ _ => conpPref_symm φ hk)

theorem conpProfile_rank (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (u v : CoNPV φ k) :
    (conpProfile φ hk).rank u v = listRank (conpPref φ hk) u v := rfl

/-! ## Section 4: Rank Formulas -/

private theorem idxOf_append_right_of_not_mem {α : Type*} [BEq α] [LawfulBEq α]
    {a : α} {l₁ l₂ : List α}
    (h : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hne : (x == a) = false := beq_false_of_ne (fun heq => h (heq ▸ List.mem_cons_self ..))
    have hxs : a ∉ xs := fun hx => h (List.mem_cons_of_mem x hx)
    simp only [List.cons_append, List.idxOf_cons, hne, cond_false, List.length_cons]
    rw [ih hxs]; omega

private theorem idxOf_append_left_of_mem {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : x == a
    · simp [hxa]
    · simp only [hxa, cond_false]
      have hxs : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hxs
        · simp at hxa
        · exact hxs
      rw [ih hxs]

private theorem cp_rank_eq_of_split {φ : Formula} {k : ℕ} {hk : 1 ≤ k} {u y : CoNPV φ k}
    {pre post : List (CoNPV φ k)}
    (hsplit : conpPref φ hk u = pre ++ y :: post) (hnot : y ∉ pre) :
    (conpProfile φ hk).rank u y = pre.length + 1 := by
  have hmem : y ∈ conpPref φ hk u := by rw [hsplit]; simp
  rw [conpProfile_rank, listRank_of_mem _ (conpPref_irrefl φ hk) hmem, hsplit,
    idxOf_append_right_of_not_mem hnot]
  simp

private theorem cp_rank_le_of_prefix {φ : Formula} {k : ℕ} {hk : 1 ≤ k} {u y : CoNPV φ k}
    {pre post : List (CoNPV φ k)}
    (hsplit : conpPref φ hk u = pre ++ post) (hmem : y ∈ pre) :
    (conpProfile φ hk).rank u y ≤ pre.length := by
  have hm : y ∈ conpPref φ hk u := by rw [hsplit]; exact List.mem_append_left post hmem
  rw [conpProfile_rank, listRank_of_mem _ (conpPref_irrefl φ hk) hm, hsplit,
    idxOf_append_left_of_mem hmem]
  have := List.idxOf_lt_length_iff.mpr hmem
  omega

private theorem cp_rank_ge_of_not_mem {φ : Formula} {k : ℕ} {hk : 1 ≤ k} {u y : CoNPV φ k}
    {pre post : List (CoNPV φ k)}
    (hsplit : conpPref φ hk u = pre ++ post) (hnot : y ∉ pre) (hmem : y ∈ post) :
    pre.length + 1 ≤ (conpProfile φ hk).rank u y := by
  have hm : y ∈ conpPref φ hk u := by rw [hsplit]; exact List.mem_append_right pre hmem
  rw [conpProfile_rank, listRank_of_mem _ (conpPref_irrefl φ hk) hm, hsplit,
    idxOf_append_right_of_not_mem hnot]
  omega

private theorem cpPadOnly_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (cpPadOnly φ hk p).length = 2 * k - 1 := by
  have hnodup := cpPadOnly_nodup φ hk p
  have hcard : (cpPadOnly φ hk p).toFinset.card = (cpPadOnly φ hk p).length :=
    List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  have heq : (cpPadOnly φ hk p).toFinset =
      (Finset.univ : Finset (Fin (2 * k - 1))).image (fun i => CoNPV.pad (i, !p.2)) := by
    ext x
    simp only [List.mem_toFinset, mem_cpPadOnly_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, b⟩, rfl, hb⟩; dsimp only at hb; subst hb; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(i, !p.2), rfl, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by
    have := CoNPV.pad.inj h; exact congrArg Prod.fst this)]
  simp

private theorem cp_rank_pad_mate (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (conpProfile φ hk).rank (.pad p) (.pad (padMate p)) = 1 := by
  have hsplit : conpPref φ hk (.pad p) =
      [] ++ .pad (padMate p) :: (cpPadWin φ hk p ++
        (cpPads φ k).filter (fun z => match z with
          | .pad q => decide (q.2 = !p.2 ∧ q ≠ padMate p ∧ .pad q ∉ cpPadWin φ hk p)
          | _ => false) ++ cpNonPads φ k) := by
    simp [conpPref, cpPadOnly, List.append_assoc]
  exact cp_rank_eq_of_split hsplit (by simp)

private theorem cp_rank_pad_opp_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k}
    (hside : q.2 = !p.2) :
    (conpProfile φ hk).rank (.pad p) (.pad q) ≤ 2 * k - 1 := by
  have hle := cp_rank_le_of_prefix (u := .pad p) (pre := cpPadOnly φ hk p) (post := cpNonPads φ k)
    rfl ((mem_cpPadOnly_iff φ hk p _).mpr ⟨q, rfl, hside⟩)
  rwa [cpPadOnly_length] at hle

private theorem cp_rank_pad_nonpad_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : CoNPV φ k} (hnp : ∀ q, y ≠ .pad q) :
    2 * k ≤ (conpProfile φ hk).rank (.pad p) y := by
  have hnot : y ∉ cpPadOnly φ hk p := by
    intro h; rcases (mem_cpPadOnly_iff φ hk p y).mp h with ⟨q, hq, _⟩; exact hnp q hq
  have hmem : y ∈ cpNonPads φ k := (mem_cpNonPads_iff φ k y).mpr hnp
  have hge := cp_rank_ge_of_not_mem (u := .pad p) (pre := cpPadOnly φ hk p) (post := cpNonPads φ k)
    rfl hnot hmem
  rw [cpPadOnly_length] at hge; omega

private theorem cp_rank_pad_self_gt (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    2 * k < (conpProfile φ hk).rank (.pad p) (.pad p) := by
  rw [conpProfile_rank, listRank_self, conpPref, List.length_append, cpPadOnly_length]
  have hnp : 0 < (cpNonPads φ k).length := by simp [cpNonPads]
  omega

private theorem cp_rank_pad_top_k (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k)
    {y : CoNPV φ k} (hadj : (conpGraph φ hk).Adj (.pad p) y)
    (hne : y ≠ .pad (padMate p)) (hle : (conpProfile φ hk).rank (.pad p) y ≤ k) :
    ∃ q : PadV k, y = .pad q ∧ k < (conpProfile φ hk).rank (.pad q) (.pad p) := by
  have hpad : ∃ q : PadV k, y = .pad q := by
    by_contra h; push_neg at h
    have := cp_rank_pad_nonpad_ge φ hk p h; omega
  rcases hpad with ⟨q, rfl⟩
  have hside : q.2 = !p.2 := ((mem_conpPref_of_pad φ hk p _).mp hadj) q rfl
  have hwin : (.pad q : CoNPV φ k) ∈ cpPadWin φ hk p := by
    by_contra hnot
    let post := (cpPads φ k).filter (fun z => match z with
      | .pad r => decide (r.2 = !p.2 ∧ r ≠ padMate p ∧ .pad r ∉ cpPadWin φ hk p)
      | _ => false) ++ cpNonPads φ k
    have hsplit : conpPref φ hk (.pad p) = (.pad (padMate p) :: cpPadWin φ hk p) ++ post := by
      simp [post, conpPref, cpPadOnly, List.append_assoc]
    have hnotpre : (.pad q : CoNPV φ k) ∉ .pad (padMate p) :: cpPadWin φ hk p := by
      simp [hne, hnot]
    have hmempost : (.pad q : CoNPV φ k) ∈ post := by
      apply List.mem_append_left
      rw [List.mem_filter]
      exact ⟨(mem_cpPads_iff φ k _).mpr ⟨q, rfl⟩, by simp [hside, hnot]; exact fun h => hne (congrArg CoNPV.pad h)⟩
    have hge := cp_rank_ge_of_not_mem (u := .pad p) hsplit hnotpre hmempost
    simp only [List.length_cons, cpPadWin, List.length_map, List.length_range] at hge
    omega
  have hnot_qp : (.pad p : CoNPV φ k) ∉ cpPadWin φ hk q := cpPadWin_asymm φ hk hwin
  have hne_qp : (.pad p : CoNPV φ k) ≠ .pad (padMate q) := by
    intro h; apply hne; have := CoNPV.pad.inj h; subst this; simp
  have hp_side : p.2 = !q.2 := by cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [hp2, hq2] at hside ⊢
  let post := (cpPads φ k).filter (fun z => match z with
    | .pad r => decide (r.2 = !q.2 ∧ r ≠ padMate q ∧ .pad r ∉ cpPadWin φ hk q)
    | _ => false) ++ cpNonPads φ k
  have hsplit : conpPref φ hk (.pad q) = (.pad (padMate q) :: cpPadWin φ hk q) ++ post := by
    simp [post, conpPref, cpPadOnly, List.append_assoc]
  have hnotpre : (.pad p : CoNPV φ k) ∉ .pad (padMate q) :: cpPadWin φ hk q := by
    simp [hne_qp, hnot_qp]
  have hmempost : (.pad p : CoNPV φ k) ∈ post := by
    apply List.mem_append_left
    rw [List.mem_filter]
    exact ⟨(mem_cpPads_iff φ k _).mpr ⟨p, rfl⟩, by simp [hp_side, hnot_qp]; exact fun h => hne_qp (congrArg CoNPV.pad h)⟩
  have hge := cp_rank_ge_of_not_mem (u := .pad q) hsplit hnotpre hmempost
  simp only [List.length_cons, cpPadWin, List.length_map, List.length_range] at hge
  exact ⟨q, rfl, by omega⟩

private theorem cp_rank_nonpad_self_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {u : CoNPV φ k}
    (hnp : ∀ p, u ≠ .pad p) :
    4 * k - 1 ≤ (conpProfile φ hk).rank u u := by
  rw [conpProfile_rank, listRank_self]
  have hsub : ∀ x ∈ cpPads φ k, x ∈ conpPref φ hk u := by
    intro x hx; rcases (mem_cpPads_iff φ k x).mp hx with ⟨p, rfl⟩
    exact (pad_mem_conpPref_iff φ hk u p).mpr (fun q h => absurd h (hnp q))
  have hle : (cpPads φ k).length ≤ (conpPref φ hk u).length := by
    have h1 := List.toFinset_card_of_nodup (cpPads_nodup φ k)
    have h2 := List.toFinset_card_of_nodup (conpPref_nodup φ hk u)
    have hsub' : (cpPads φ k).toFinset ⊆ (conpPref φ hk u).toFinset := by
      intro x hx; exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    have := Finset.card_le_card hsub'; omega
  rw [cpPads_length] at hle; omega

private theorem cp_rank_self_gt_2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : CoNPV φ k) :
    2 * k < (conpProfile φ (by omega : 1 ≤ k)).rank u u := by
  have hk1 : 1 ≤ k := by omega
  by_cases hp : ∃ p, u = .pad p
  · rcases hp with ⟨p, rfl⟩; exact cp_rank_pad_self_gt φ hk1 p
  · have hnp : ∀ p, u ≠ .pad p := fun p h => hp ⟨p, h⟩
    rw [conpProfile_rank, listRank_self]
    have hsub : ∀ x ∈ cpPads φ k, x ∈ conpPref φ hk1 u := by
      intro x hx; rcases (mem_cpPads_iff φ k x).mp hx with ⟨p, rfl⟩
      exact (pad_mem_conpPref_iff φ hk1 u p).mpr (fun q h => absurd h (hnp q))
    have hle : (cpPads φ k).length ≤ (conpPref φ hk1 u).length := by
      have h1 := List.toFinset_card_of_nodup (cpPads_nodup φ k)
      have h2 := List.toFinset_card_of_nodup (conpPref_nodup φ hk1 u)
      have hsub' : (cpPads φ k).toFinset ⊆ (conpPref φ hk1 u).toFinset := by
        intro x hx; exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
      have := Finset.card_le_card hsub'; omega
    rw [cpPads_length] at hle; omega

private theorem rank_head {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u y : CoNPV φ k}
    (h : (conpPref φ hk u).head? = some y) :
    (conpProfile φ hk).rank u y = 1 := by
  cases hl : conpPref φ hk u with
  | nil => simp [hl] at h
  | cons a rest =>
    simp [hl] at h; subst h
    exact cp_rank_eq_of_split (pre := []) (by simpa using hl) (by simp)

private theorem rank_second {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u x y : CoNPV φ k}
    (h : (conpPref φ hk u).take 2 = [x, y]) (hne : y ≠ x) :
    (conpProfile φ hk).rank u y = 2 := by
  cases hl : conpPref φ hk u with
  | nil => simp [hl] at h
  | cons a l1 =>
    cases l1 with
    | nil => simp [hl] at h
    | cons b rest =>
      simp [hl] at h; rcases h with ⟨rfl, rfl⟩
      exact cp_rank_eq_of_split (pre := [a]) (by simpa using hl) (by simp [hne])

private theorem rank_seg_B_singleton {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u y : CoNPV φ k}
    {A rest : List (CoNPV φ k)}
    (h : conpPref φ hk u = A ++ cpP0 φ k ++ [y] ++ rest)
    (hnotA : y ∉ A) (hnp : ∀ p, y ≠ .pad p) :
    (conpProfile φ hk).rank u y = k + A.length := by
  have hsplit : conpPref φ hk u = (A ++ cpP0 φ k) ++ y :: rest := by
    simpa [List.append_assoc] using h
  have hnot : y ∉ A ++ cpP0 φ k := by
    rw [List.mem_append]; rintro (ha | hp)
    · exact hnotA ha
    · rcases mem_cpP0_pad hp with ⟨p, rfl⟩; exact hnp p rfl
  rw [cp_rank_eq_of_split hsplit hnot, List.length_append, cpP0_length φ hk]; omega

private theorem rank_seg_C_singleton {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u y : CoNPV φ k}
    {A B rest : List (CoNPV φ k)}
    (h : conpPref φ hk u = A ++ cpP0 φ k ++ B ++ cpP1 φ k ++ [y] ++ rest)
    (hnotA : y ∉ A) (hnotB : y ∉ B) (hnp : ∀ p, y ≠ .pad p) :
    (conpProfile φ hk).rank u y = A.length + B.length + 2 * k - 1 := by
  have hsplit : conpPref φ hk u = (A ++ cpP0 φ k ++ B ++ cpP1 φ k) ++ y :: rest := by
    simpa [List.append_assoc] using h
  have hnot : y ∉ A ++ cpP0 φ k ++ B ++ cpP1 φ k := by
    simp only [List.mem_append]; rintro (((ha | hp0) | hb) | hp1)
    · exact hnotA ha
    · rcases mem_cpP0_pad hp0 with ⟨p, rfl⟩; exact hnp p rfl
    · exact hnotB hb
    · rcases mem_cpP1_pad hp1 with ⟨p, rfl⟩; exact hnp p rfl
  rw [cp_rank_eq_of_split hsplit hnot]
  simp only [List.length_append, cpP0_length φ hk, cpP1_length φ hk]; omega

private theorem rank_after_P0_ge {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u y : CoNPV φ k}
    {A post : List (CoNPV φ k)}
    (h : conpPref φ hk u = A ++ cpP0 φ k ++ post)
    (hnotA : y ∉ A) (hnp : ∀ p, y ≠ .pad p) (hmem : y ∈ post) :
    k + A.length ≤ (conpProfile φ hk).rank u y := by
  have hnot : y ∉ A ++ cpP0 φ k := by
    rw [List.mem_append]; rintro (ha | hp)
    · exact hnotA ha
    · rcases mem_cpP0_pad hp with ⟨p, rfl⟩; exact hnp p rfl
  have hge := cp_rank_ge_of_not_mem (u := u) (pre := A ++ cpP0 φ k) (post := post)
    (by simpa [List.append_assoc] using h) hnot hmem
  rw [List.length_append, cpP0_length φ hk] at hge; omega

private theorem rank_after_P1_ge {φ : Formula} {k : ℕ} (hk : 1 ≤ k) {u y : CoNPV φ k}
    {A B post : List (CoNPV φ k)}
    (h : conpPref φ hk u = A ++ cpP0 φ k ++ B ++ cpP1 φ k ++ post)
    (hnotA : y ∉ A) (hnotB : y ∉ B) (hnp : ∀ p, y ≠ .pad p) (hmem : y ∈ post) :
    A.length + B.length + 2 * k - 1 ≤ (conpProfile φ hk).rank u y := by
  have hnot : y ∉ A ++ cpP0 φ k ++ B ++ cpP1 φ k := by
    simp only [List.mem_append]; rintro (((ha | hp0) | hb) | hp1)
    · exact hnotA ha
    · rcases mem_cpP0_pad hp0 with ⟨p, rfl⟩; exact hnp p rfl
    · exact hnotB hb
    · rcases mem_cpP1_pad hp1 with ⟨p, rfl⟩; exact hnp p rfl
  have hge := cp_rank_ge_of_not_mem (u := u) (pre := A ++ cpP0 φ k ++ B ++ cpP1 φ k) (post := post)
    (by simpa [List.append_assoc] using h) hnot hmem
  simp only [List.length_append, cpP0_length φ hk, cpP1_length φ hk] at hge; omega

-- Cleaners vR 0..3
private theorem rk_r0_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 0) (vR 1) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_r0_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 0) (vR 2) = 2 := rank_second hk (x := vR 1) (by simp [conpPref]) (by simp)
private theorem rk_r0_r3 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 0) (vR 3) = k + 2 := by
  simpa using rank_seg_B_singleton hk (u := vR 0) (y := vR 3) (A := [vR 1, vR 2])
    (rest := cpP1 φ k ++ cpAllTF φ k ++ cpP2 φ k)
    (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_r0_tf_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numVars) (pol : Bool) :
    2 * k + 2 ≤ (conpProfile φ hk).rank (vR 0) (varLit v pol) := by
  have hmem : varLit v pol ∈ cpAllTF φ k ++ cpP2 φ k :=
    List.mem_append_left _ ((mem_cpAllTF_iff φ k _).mpr ⟨v, pol, rfl⟩)
  have h := rank_after_P1_ge hk (u := vR 0) (y := varLit v pol) (A := [vR 1, vR 2]) (B := [vR 3])
    (post := cpAllTF φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc])
    (by cases pol <;> simp [varLit]) (by cases pol <;> simp [varLit])
    (by intro p; cases pol <;> simp [varLit]) hmem
  simp only [List.length_cons, List.length_nil] at h; omega

private theorem rk_r1_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 1) (vR 2) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_r1_cyc_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    k + 1 ≤ (conpProfile φ hk).rank (vR 1) (vC i) := by
  have h := rank_after_P0_ge hk (u := vR 1) (y := vC i) (A := [vR 2])
    (post := [vC 0, vC 1, vC 2] ++ cpP1 φ k ++ [vR 0] ++ cpP2 φ k)
    (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
    (by fin_cases i <;> simp)
  simpa using h
private theorem rk_r1_cyc_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) :
    (conpProfile φ hk).rank (vR 1) (vC i) ≤ k + 3 := by
  have h := cp_rank_le_of_prefix (hk := hk) (u := vR 1) (y := vC i)
    (pre := [vR 2] ++ cpP0 φ k ++ [vC 0, vC 1, vC 2]) (post := cpP1 φ k ++ [vR 0] ++ cpP2 φ k)
    (by simp [conpPref, List.append_assoc]) (by fin_cases i <;> simp)
  simp only [List.length_append, List.length_cons, List.length_nil, cpP0_length φ hk] at h; omega
private theorem rk_r1_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 1) (vR 0) = 2 * k + 3 := by
  have h := rank_seg_C_singleton hk (u := vR 1) (y := vR 0) (A := [vR 2]) (B := [vC 0, vC 1, vC 2])
    (rest := cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp) (by simp)
  simp only [List.length_cons, List.length_nil] at h; omega

private theorem rk_r2_r3 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 2) (vR 3) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_r2_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 2) (vR 0) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vR 2) (y := vR 0) (A := [vR 3])
    (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_r2_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 2) (vR 1) = 2 * k + 1 := by
  have h := rank_seg_C_singleton hk (u := vR 2) (y := vR 1) (A := [vR 3]) (B := [vR 0])
    (rest := cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp) (by simp)
  simp only [List.length_cons, List.length_nil] at h; omega

private theorem rk_r3_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 3) (vR 0) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_r3_r2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vR 3) (vR 2) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vR 3) (y := vR 2) (A := [vR 0])
    (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)

-- Odd cycle vC 0..2
private theorem rk_c0_c1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 0) (vC 1) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_c0_e_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vC 0) (vE c) ≤ φ.clauses.length + 1 := by
  have h := cp_rank_le_of_prefix (hk := hk) (u := vC 0) (y := vE c)
    (pre := [vC 1] ++ cpAllE φ k) (post := cpP0 φ k ++ [vC 2] ++ cpP1 φ k ++ [vR 1] ++ cpP2 φ k)
    (by simp [conpPref, List.append_assoc])
    (List.mem_append_right _ ((mem_cpAllE_iff φ k _).mpr ⟨c, rfl⟩))
  simp [cpAllE] at h; omega
private theorem rk_c0_c2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 0) (vC 2) = φ.clauses.length + k + 1 := by
  have h := rank_seg_B_singleton hk (u := vC 0) (y := vC 2) (A := [vC 1] ++ cpAllE φ k)
    (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k) (by simp [conpPref, List.append_assoc])
    (by simp [mem_cpAllE_iff]) (by simp)
  simp [cpAllE] at h; omega
private theorem rk_c0_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 0) (vR 1) = φ.clauses.length + 2 * k + 1 := by
  have h := rank_seg_C_singleton hk (u := vC 0) (y := vR 1) (A := [vC 1] ++ cpAllE φ k) (B := [vC 2])
    (rest := cpP2 φ k) (by simp [conpPref, List.append_assoc])
    (by simp [mem_cpAllE_iff]) (by simp) (by simp)
  simp [cpAllE] at h; omega

private theorem rk_c0_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 0) (vC 0) = φ.clauses.length + 4 * k + 2 := by
  simp only [conpProfile_rank, listRank_self, conpPref, List.length_append, List.length_cons,
    List.length_nil, cpAllE, List.length_map, List.length_finRange, cpP0_length φ hk,
    cpP1_length φ hk, cpP2_length φ hk]
  omega

private theorem rk_c1_c2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 1) (vC 2) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_c1_c0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 1) (vC 0) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vC 1) (y := vC 0) (A := [vC 2])
    (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_c1_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 1) (vR 1) = 2 * k + 1 := by
  have h := rank_seg_C_singleton hk (u := vC 1) (y := vR 1) (A := [vC 2]) (B := [vC 0])
    (rest := cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp) (by simp)
  simp only [List.length_cons, List.length_nil] at h; omega

private theorem rk_c2_c0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 2) (vC 0) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_c2_c1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 2) (vC 1) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vC 2) (y := vC 1) (A := [vC 0])
    (rest := cpP1 φ k ++ [vR 1] ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_c2_r1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    (conpProfile φ hk).rank (vC 2) (vR 1) = 2 * k + 1 := by
  have h := rank_seg_C_singleton hk (u := vC 2) (y := vR 1) (A := [vC 0]) (B := [vC 1])
    (rest := cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp) (by simp)
  simp only [List.length_cons, List.length_nil] at h; omega

-- Variables and clauses
private theorem rk_x_t (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numVars) :
    (conpProfile φ hk).rank (vX v) (vT v) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_x_f (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numVars) :
    (conpProfile φ hk).rank (vX v) (vF v) = 2 := rank_second hk (x := vT v) (by simp [conpPref]) (by simp)
private theorem rk_varLit_r0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numVars) (pol : Bool) :
    (conpProfile φ hk).rank (varLit v pol) (vR 0) = 1 := by
  cases pol <;> exact rank_head hk (by simp [varLit, conpPref])
private theorem rk_varLit_x (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (v : Fin φ.numVars) (pol : Bool) :
    (conpProfile φ hk).rank (varLit v pol) (vX v) = 2 := by
  cases pol <;> exact rank_second hk (x := vR 0) (by simp [varLit, conpPref]) (by simp)
private theorem rk_varLit_L_ge (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (v : Fin φ.numVars) (pol : Bool) (c : Fin φ.clauses.length) (a : Fin 3)
    (hca : φ.clauses[c] a = (v, pol)) :
    k + 2 ≤ (conpProfile φ hk).rank (varLit v pol) (vL c a) := by
  have hmem : vL c a ∈ cpOccs φ k v pol ++ cpP1 φ k ++ cpP2 φ k :=
    List.mem_append_left _ (List.mem_append_left _ ((mem_cpOccs_iff φ k v pol _).mpr ⟨c, a, rfl, hca⟩))
  cases pol
  · have h := rank_after_P0_ge hk (u := vF v) (y := vL c a) (A := [vR 0, vX v])
      (post := cpOccs φ k v false ++ cpP1 φ k ++ cpP2 φ k)
      (by simp [conpPref, List.append_assoc]) (by simp [vL]) (by simp [vL]) hmem
    simpa [varLit] using h
  · have h := rank_after_P0_ge hk (u := vT v) (y := vL c a) (A := [vR 0, vX v])
      (post := cpOccs φ k v true ++ cpP1 φ k ++ cpP2 φ k)
      (by simp [conpPref, List.append_assoc]) (by simp [vL]) (by simp [vL]) hmem
    simpa [varLit] using h

private theorem rk_e_c0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vE c) (vC 0) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_e_d (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vE c) (vD c) = 2 := rank_second hk (x := vC 0) (by simp [conpPref]) (by simp)
private theorem rk_d_d1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD c) (vD1 c) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_d_e (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD c) (vE c) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vD c) (y := vE c) (A := [vD1 c])
    (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_d1_L2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD1 c) (vL c 2) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_d1_d2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD1 c) (vD2 c) = 2 := rank_second hk (x := vL c 2) (by simp [conpPref]) (by simp [vL])
private theorem rk_d1_d (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD1 c) (vD c) = k + 2 := by
  simpa using rank_seg_B_singleton hk (u := vD1 c) (y := vD c) (A := [vL c 2, vD2 c])
    (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp [vL]) (by simp)
private theorem rk_d2_d3 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD2 c) (vD3 c) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_d2_d1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD2 c) (vD1 c) = k + 1 := by
  simpa using rank_seg_B_singleton hk (u := vD2 c) (y := vD1 c) (A := [vD3 c])
    (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp) (by simp)
private theorem rk_d3_L0 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD3 c) (vL c 0) = 1 := rank_head hk (by simp [conpPref])
private theorem rk_d3_L1 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD3 c) (vL c 1) = 2 := rank_second hk (x := vL c 0) (by simp [conpPref]) (by simp [vL])
private theorem rk_d3_d2 (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) :
    (conpProfile φ hk).rank (vD3 c) (vD2 c) = k + 2 := by
  simpa using rank_seg_B_singleton hk (u := vD3 c) (y := vD2 c) (A := [vL c 0, vL c 1])
    (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc]) (by simp [vL]) (by simp)
private theorem rk_L_lit (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (a : Fin 3) :
    (conpProfile φ hk).rank (vL c a) (clLitV c a) = 1 := by
  fin_cases a <;> exact rank_head hk (by simp [conpPref])
private theorem rk_L_par (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (c : Fin φ.clauses.length) (a : Fin 3) :
    (conpProfile φ hk).rank (vL c a) (clParV c a) = k + 1 := by
  fin_cases a
  · simpa using rank_seg_B_singleton hk (u := vL c 0) (y := clParV c 0) (A := [clLitV c 0])
      (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc])
      (by unfold clLitV varLit clParV; split_ifs <;> simp) (by simp [clParV])
  · simpa using rank_seg_B_singleton hk (u := vL c 1) (y := clParV c 1) (A := [clLitV c 1])
      (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc])
      (by unfold clLitV varLit clParV; split_ifs <;> simp) (by simp [clParV])
  · simpa using rank_seg_B_singleton hk (u := vL c 2) (y := clParV c 2) (A := [clLitV c 2])
      (rest := cpP1 φ k ++ cpP2 φ k) (by simp [conpPref, List.append_assoc])
      (by unfold clLitV varLit clParV; split_ifs <;> simp) (by simp [clParV])

/-! ## Section 5: Direction 1 (`φ.Satisfiable → ¬ WeakConverges`) -/

/-- Witness-driven lock invariant for a satisfying assignment `α` with clause witnesses `w`. -/
def TrapInv (φ : Formula) (k : ℕ) (α : Fin φ.numVars → Bool)
    (w : Fin φ.clauses.length → Fin 3) (μ : Matching (CoNPV φ k)) : Prop :=
  (∀ p : PadV k, μ.val (.pad p) = .pad (padMate p)) ∧
  (∀ v : Fin φ.numVars, μ.val (vX v) = varLit v (α v)) ∧
  (∀ c : Fin φ.clauses.length, μ.val (vE c) = vD c) ∧
  (∀ c : Fin φ.clauses.length,
    if w c = 2 then μ.val (vD1 c) = vL c 2
    else μ.val (vD1 c) = vD2 c ∧ μ.val (vD3 c) = vL c (w c))

private def conpTrapFun (φ : Formula) (k : ℕ) (α : Fin φ.numVars → Bool)
    (w : Fin φ.clauses.length → Fin 3) : CoNPV φ k → CoNPV φ k
  | .cln i => .cln i
  | .cyc i => .cyc i
  | .pad p => .pad (padMate p)
  | .var v ⟨0, _⟩ => varLit v (α v)
  | .var v ⟨1, _⟩ => if α v then vX v else vT v
  | .var v ⟨2, _⟩ => if α v then vF v else vX v
  | .cls c ⟨0, _⟩ => vD c
  | .cls c ⟨1, _⟩ => vE c
  | .cls c ⟨2, _⟩ => if w c = 2 then vL c 2 else vD2 c
  | .cls c ⟨3, _⟩ => if w c = 2 then vD2 c else vD1 c
  | .cls c ⟨4, _⟩ => if w c = 2 then vD3 c else vL c (w c)
  | .cls c ⟨5, _⟩ => if w c = 0 then vD3 c else vL c 0
  | .cls c ⟨6, _⟩ => if w c = 1 then vD3 c else vL c 1
  | .cls c ⟨7, _⟩ => if w c = 2 then vD1 c else vL c 2

private theorem conpTrapFun_invol (φ : Formula) (k : ℕ) (α : Fin φ.numVars → Bool)
    (w : Fin φ.clauses.length → Fin 3) :
    Function.Involutive (conpTrapFun φ k α w) := by
  intro u
  cases u with
  | cln _ => rfl
  | cyc _ => rfl
  | pad p => simp [conpTrapFun, padMate_padMate]
  | var v t => fin_cases t <;> cases hα : α v <;> simp [conpTrapFun, varLit, hα]
  | cls c t =>
    fin_cases t
    · rfl
    · rfl
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]
    · rcases hw : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpTrapFun, hw]

/-- Acceptable trap starting matching for `(α, w)`. -/
def conpTrapStart (φ : Formula) (k : ℕ) (α : Fin φ.numVars → Bool)
    (w : Fin φ.clauses.length → Fin 3) : Matching (CoNPV φ k) :=
  ⟨(conpTrapFun_invol φ k α w).toPerm _, fun u => conpTrapFun_invol φ k α w u⟩

private theorem conpTrapStart_acceptable (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (α : Fin φ.numVars → Bool) (w : Fin φ.clauses.length → Fin 3) :
    IsAcceptable (conpGraph φ hk) (conpTrapStart φ k α w) := by
  intro u
  change conpTrapFun φ k α w u = u ∨ conpTrapFun φ k α w u ∈ conpPref φ hk u
  cases u with
  | cln _ => exact Or.inl rfl
  | cyc _ => exact Or.inl rfl
  | pad p => exact Or.inr (by simp [conpTrapFun, conpPref, cpPadOnly])
  | var v t =>
    fin_cases t
    · exact Or.inr (by cases hα : α v <;> simp [conpTrapFun, varLit, hα, conpPref])
    · cases hα : α v
      · exact Or.inl (by simp [conpTrapFun, hα])
      · exact Or.inr (by simp [conpTrapFun, hα, conpPref])
    · cases hα : α v
      · exact Or.inr (by simp [conpTrapFun, hα, conpPref])
      · exact Or.inl (by simp [conpTrapFun, hα])
  | cls c t =>
    fin_cases t
    · exact Or.inr (by simp [conpTrapFun, conpPref])
    · exact Or.inr (by simp [conpTrapFun, conpPref])
    · by_cases hw : w c = 2 <;> exact Or.inr (by simp [conpTrapFun, hw, conpPref])
    · by_cases hw : w c = 2
      · exact Or.inl (by simp [conpTrapFun, hw])
      · exact Or.inr (by simp [conpTrapFun, hw, conpPref])
    · rcases hwc : w c with ⟨val, hlt⟩
      match val, hlt with
      | 0, _ => exact Or.inr (by simp [conpTrapFun, hwc, conpPref])
      | 1, _ => exact Or.inr (by simp [conpTrapFun, hwc, conpPref])
      | 2, _ => exact Or.inl (by simp [conpTrapFun, hwc])
    · by_cases hw : w c = 0
      · exact Or.inr (by simp [conpTrapFun, hw, conpPref, clParV])
      · exact Or.inl (by simp [conpTrapFun, hw])
    · by_cases hw : w c = 1
      · exact Or.inr (by simp [conpTrapFun, hw, conpPref, clParV])
      · exact Or.inl (by simp [conpTrapFun, hw])
    · by_cases hw : w c = 2
      · exact Or.inr (by simp [conpTrapFun, hw, conpPref, clParV])
      · exact Or.inl (by simp [conpTrapFun, hw])

private theorem conpTrapStart_inv (φ : Formula) (k : ℕ)
    (α : Fin φ.numVars → Bool) (w : Fin φ.clauses.length → Fin 3) :
    TrapInv φ k α w (conpTrapStart φ k α w) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun c => ?_⟩
  by_cases hw : w c = 2 <;> simp [conpTrapStart, conpTrapFun, hw]

/-- Helper: a vertex `x` at rank `≤ k` cannot participate in any `k`-blocking pair. -/
private theorem not_kBlocks_of_rank_le_k {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} {x y : CoNPV φ k}
    (hr : (conpProfile φ hk).rank x (μ.val x) ≤ k)
    (hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ x y) : False := by
  have hpos : 1 ≤ (conpProfile φ hk).rank x y := (conpProfile φ hk).rank_pos x y hb.1
  have := hb.2.2.1; omega

/-- Helper: symmetric form when `y` is at rank `≤ k`. -/
private theorem not_kBlocks_right_of_rank_le_k {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} {x y : CoNPV φ k}
    (hr : (conpProfile φ hk).rank y (μ.val y) ≤ k)
    (hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ x y) : False := by
  have hpos : 1 ≤ (conpProfile φ hk).rank y x := (conpProfile φ hk).rank_pos y x hb.1.symm
  have := hb.2.2.2; omega

/-- Helper: if `μ x = y` and neither `x` nor `y` equals `u` or `v`, then `blockingMove μ u v` keeps `x ↔ y`. -/
private theorem blockingMove_preserves_pair {α : Type*} [DecidableEq α]
    {μ : Matching α} {u v x y : α} (huv : u ≠ v) (hneq : μ.val u ≠ v)
    (hxy : μ.val x = y) (hux : u ≠ x) (hvx : v ≠ x) (huy : u ≠ y) (hvy : v ≠ y) :
    (blockingMove μ huv hneq).val x = y := by
  rw [blockingMove_apply_other μ huv hneq hux.symm hvx.symm
    (fun h => huy (by rw [← hxy, h, μ.property]))
    (fun h => hvy (by rw [← hxy, h, μ.property])), hxy]

/-- Helper: in `conpPref`, if `rank u z ≤ 1` for a neighbor `z` of `u`, then `z` is the head of `conpPref u`. -/
private theorem eq_head_of_rank_le_one {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {u z y : CoNPV φ k} (hadj : (conpGraph φ hk).Adj u z)
    (hhead : (conpPref φ hk u).head? = some y)
    (hle : (conpProfile φ hk).rank u z ≤ 1) : z = y := by
  have h1 : (conpProfile φ hk).rank u y = 1 := rank_head hk hhead
  have hpos : 1 ≤ (conpProfile φ hk).rank u z := (conpProfile φ hk).rank_pos u z hadj
  have hyadj : (conpGraph φ hk).Adj u y := by
    cases hl : conpPref φ hk u with
    | nil => simp [hl] at hhead
    | cons a rest => simp [hl] at hhead; subst hhead; change a ∈ conpPref φ hk u; rw [hl]; simp
  exact (conpProfile φ hk).rank_inj u z y hadj hyadj (by omega)

/-- Helper: if `u` has rank `k + 1` to `μ u` and its unique rank-1 neighbor `h` has rank `≤ k` to `μ h`,
then `u` cannot participate in any `k`-blocking pair. -/
private theorem not_kBlocks_of_head_locked {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} {u v h : CoNPV φ k}
    (hu : (conpProfile φ hk).rank u (μ.val u) = k + 1)
    (hhead : (conpPref φ hk u).head? = some h)
    (hlock : (conpProfile φ hk).rank h (μ.val h) ≤ k)
    (hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ u v) : False := by
  have hv_le : (conpProfile φ hk).rank u v ≤ 1 := by have := hb.2.2.1; omega
  have hveq : v = h := eq_head_of_rank_le_one hb.1 hhead hv_le
  subst hveq
  exact not_kBlocks_right_of_rank_le_k hlock hb

/-- Every `k`-blocking step preserves `TrapInv` when `k ≥ 2` and `(α, w)` satisfies `φ`. -/
private theorem trapInv_step {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    (hsat : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2)
    {μ μ' : Matching (CoNPV φ k)}
    (hinv : TrapInv φ k α w μ)
    (hstep : KBlockingStep (conpGraph φ (by omega : 1 ≤ k)) (conpProfile φ (by omega)).rank k μ μ') :
    TrapInv φ k α w μ' := by
  have hk1 : 1 ≤ k := by omega
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have hb_symm : IsKBlockingPair (conpGraph φ hk1) (conpProfile φ hk1).rank k μ v u :=
    ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.property]), hb.2.2.2, hb.2.2.1⟩
  have hpad_rk : ∀ p : PadV k, (conpProfile φ hk1).rank (.pad p) (μ.val (.pad p)) ≤ k := fun p => by
    rw [hinv.1 p, cp_rank_pad_mate]; omega
  have hx_rk : ∀ x : Fin φ.numVars, (conpProfile φ hk1).rank (vX x) (μ.val (vX x)) ≤ k := fun x => by
    rw [hinv.2.1 x]; cases α x
    · simp [varLit, rk_x_f]; omega
    · simp [varLit, rk_x_t]; omega
  have hlit_rk : ∀ x : Fin φ.numVars,
      (conpProfile φ hk1).rank (varLit x (α x)) (μ.val (varLit x (α x))) ≤ k := fun x => by
    have hm : μ.val (varLit x (α x)) = vX x := by rw [← hinv.2.1 x, μ.property]
    rw [hm, rk_varLit_x]; omega
  have hd1_rk : ∀ c : Fin φ.clauses.length,
      (conpProfile φ hk1).rank (vD1 c) (μ.val (vD1 c)) ≤ k := fun c => by
    have hc := hinv.2.2.2 c; by_cases hw : w c = 2
    · simp [hw] at hc; rw [hc, rk_d1_L2]; omega
    · simp [hw] at hc; rw [hc.1, rk_d1_d2]; omega
  have hd3_rk : ∀ c : Fin φ.clauses.length, w c ≠ 2 →
      (conpProfile φ hk1).rank (vD3 c) (μ.val (vD3 c)) ≤ k := fun c hw => by
    have hc := hinv.2.2.2 c; simp [hw] at hc; rw [hc.2]
    rcases hwc : w c with ⟨val, hlt⟩
    match val, hlt with
    | 0, _ => change (conpProfile φ hk1).rank (vD3 c) (vL c 0) ≤ k; rw [rk_d3_L0]; omega
    | 1, _ => change (conpProfile φ hk1).rank (vD3 c) (vL c 1) ≤ k; rw [rk_d3_L1]; omega
    | 2, _ => exact absurd (Fin.ext (by simp [hwc])) hw
  have he_rk : ∀ c : Fin φ.clauses.length,
      (conpProfile φ hk1).rank (vE c) (μ.val (vE c)) ≤ k := fun c => by
    rw [hinv.2.2.1 c, rk_e_d]; omega
  have hno_u_pad : ∀ p, u ≠ .pad p := fun p h => not_kBlocks_of_rank_le_k (h ▸ hpad_rk p) hb
  have hno_v_pad : ∀ p, v ≠ .pad p := fun p h => not_kBlocks_right_of_rank_le_k (h ▸ hpad_rk p) hb
  have hno_u_x : ∀ x, u ≠ vX x := fun x h => not_kBlocks_of_rank_le_k (h ▸ hx_rk x) hb
  have hno_v_x : ∀ x, v ≠ vX x := fun x h => not_kBlocks_right_of_rank_le_k (h ▸ hx_rk x) hb
  have hno_u_lit : ∀ x, u ≠ varLit x (α x) := fun x h => not_kBlocks_of_rank_le_k (h ▸ hlit_rk x) hb
  have hno_v_lit : ∀ x, v ≠ varLit x (α x) := fun x h => not_kBlocks_right_of_rank_le_k (h ▸ hlit_rk x) hb
  have hno_u_d1 : ∀ c, u ≠ vD1 c := fun c h => not_kBlocks_of_rank_le_k (h ▸ hd1_rk c) hb
  have hno_v_d1 : ∀ c, v ≠ vD1 c := fun c h => not_kBlocks_right_of_rank_le_k (h ▸ hd1_rk c) hb
  have hno_u_e : ∀ c, u ≠ vE c := fun c h => not_kBlocks_of_rank_le_k (h ▸ he_rk c) hb
  have hno_v_e : ∀ c, v ≠ vE c := fun c h => not_kBlocks_right_of_rank_le_k (h ▸ he_rk c) hb
  have hno_d : ∀ c, u ≠ vD c ∧ v ≠ vD c := fun c => by
    have hm : μ.val (vD c) = vE c := by rw [← hinv.2.2.1 c, μ.property]
    have hrk : (conpProfile φ hk1).rank (vD c) (μ.val (vD c)) = k + 1 := by rw [hm, rk_d_e]
    exact ⟨fun h => not_kBlocks_of_head_locked (h ▸ hrk) (by simp [h, conpPref]) (hd1_rk c) hb,
      fun h => not_kBlocks_of_head_locked (h ▸ hrk) (by simp [h, conpPref]) (hd1_rk c) hb_symm⟩
  have hno_L : ∀ c, u ≠ vL c (w c) ∧ v ≠ vL c (w c) := fun c => by
    have hm : μ.val (vL c (w c)) = clParV c (w c) := by
      have hc := hinv.2.2.2 c; by_cases hw : w c = 2
      · simp [hw] at hc; rw [hw, ← hc, μ.property]; rfl
      · simp [hw] at hc; rw [← hc.2, μ.property]; unfold clParV; simp [show (w c).val ≠ 2 from fun hv => hw (Fin.ext hv)]
    have hrk : (conpProfile φ hk1).rank (vL c (w c)) (μ.val (vL c (w c))) = k + 1 := by rw [hm, rk_L_par]
    have hhead : (conpPref φ hk1 (vL c (w c))).head? = some (clLitV c (w c)) := by
      rcases hwc : w c with ⟨val, hlt⟩; match val, hlt with | 0, _ | 1, _ | 2, _ => simp [conpPref]
    have hlit_eq : (clLitV c (w c) : CoNPV φ k) = varLit (φ.clauses[c] (w c)).1 (α (φ.clauses[c] (w c)).1) := by
      unfold clLitV; rw [hsat c]
    have hlock : (conpProfile φ hk1).rank (clLitV c (w c)) (μ.val (clLitV c (w c))) ≤ k := by
      rw [hlit_eq]; exact hlit_rk _
    exact ⟨fun h => not_kBlocks_of_head_locked (h ▸ hrk) (h ▸ hhead) hlock hb,
      fun h => not_kBlocks_of_head_locked (h ▸ hrk) (h ▸ hhead) hlock hb_symm⟩
  refine ⟨fun p => blockingMove_preserves_pair _ _ (hinv.1 p) (hno_u_pad p) (hno_v_pad p)
      (hno_u_pad (padMate p)) (hno_v_pad (padMate p)),
    fun x => blockingMove_preserves_pair _ _ (hinv.2.1 x) (hno_u_x x) (hno_v_x x)
      (hno_u_lit x) (hno_v_lit x),
    fun c => blockingMove_preserves_pair _ _ (hinv.2.2.1 c) (hno_u_e c) (hno_v_e c)
      (hno_d c).1 (hno_d c).2,
    fun c => ?_⟩
  have hc := hinv.2.2.2 c
  by_cases hw : w c = 2
  · simp only [hw, ↓reduceIte] at hc ⊢
    exact blockingMove_preserves_pair _ _ hc (hno_u_d1 c) (hno_v_d1 c)
      (hw ▸ (hno_L c).1) (hw ▸ (hno_L c).2)
  · simp only [hw, ↓reduceIte] at hc ⊢
    have hno_u_d3 : u ≠ vD3 c := fun h => not_kBlocks_of_rank_le_k (h ▸ hd3_rk c hw) hb
    have hno_v_d3 : v ≠ vD3 c := fun h => not_kBlocks_right_of_rank_le_k (h ▸ hd3_rk c hw) hb
    have hno_d2 : u ≠ vD2 c ∧ v ≠ vD2 c := by
      have hm : μ.val (vD2 c) = vD1 c := by rw [← hc.1, μ.property]
      have hrk : (conpProfile φ hk1).rank (vD2 c) (μ.val (vD2 c)) = k + 1 := by rw [hm, rk_d2_d1]
      exact ⟨fun h => not_kBlocks_of_head_locked (h ▸ hrk) (by simp [h, conpPref]) (hd3_rk c hw) hb,
        fun h => not_kBlocks_of_head_locked (h ▸ hrk) (by simp [h, conpPref]) (hd3_rk c hw) hb_symm⟩
    exact ⟨blockingMove_preserves_pair _ _ hc.1 (hno_u_d1 c) (hno_v_d1 c) hno_d2.1 hno_d2.2,
      blockingMove_preserves_pair _ _ hc.2 hno_u_d3 hno_v_d3 (hno_L c).1 (hno_L c).2⟩

/-- Every matching reachable from `conpTrapStart` satisfies `TrapInv`. -/
private theorem trapInv_reachable {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    (hsat : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2)
    {μ : Matching (CoNPV φ k)}
    (hreach : KReachable (conpGraph φ (by omega : 1 ≤ k)) (conpProfile φ (by omega)).rank k
      (conpTrapStart φ k α w) μ) :
    TrapInv φ k α w μ := by
  induction hreach with
  | refl => exact conpTrapStart_inv φ k α w
  | tail _ hstep ih => exact trapInv_step hk hsat ih hstep

/-- No matching satisfying `TrapInv` is `k`-stable (for `k ≥ 2`). -/
private theorem trapInv_not_kStable {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {α : Fin φ.numVars → Bool} {w : Fin φ.clauses.length → Fin 3}
    {μ : Matching (CoNPV φ k)} (hinv : TrapInv φ k α w μ)
    (hst : IsKStable (conpGraph φ (by omega : 1 ≤ k)) (conpProfile φ (by omega)).rank k μ) :
    False := by
  have hk1 : 1 ≤ k := by omega
  have hno_pad : ∀ u, (∀ p, u ≠ .pad p) → ∀ p, μ.val u ≠ .pad p := fun u hnp p h => by
    have := congrArg μ.val h; rw [μ.property, hinv.1 p] at this; exact hnp (padMate p) this
  have hno_e : ∀ u, (∀ c, u ≠ vD c) → ∀ c, μ.val u ≠ vE c := fun u hnd c h => by
    have := congrArg μ.val h; rw [μ.property, hinv.2.2.1 c] at this; exact hnd c this
  have hcyc_in : ∀ i : Fin 3, μ.val (vC i) = vC 0 ∨ μ.val (vC i) = vC 1 ∨
      μ.val (vC i) = vC 2 ∨ μ.val (vC i) = vR 1 := by
    intro i
    rcases hst.1 (vC i) with heq | hadj
    · rw [heq]; fin_cases i <;> simp
    · fin_cases i
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with (((((h|h)|h)|h)|h)|h)|h
        · exact Or.inr (Or.inl h)
        · rcases (mem_cpAllE_iff φ k _).mp h with ⟨c, hc⟩
          exact absurd hc (hno_e _ (by simp) c)
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h|h)|h)|h)|h)|h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inl h
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h|h)|h)|h)|h)|h
        · exact Or.inl h
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inl h)
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
  have hcln_in : ∀ i : Fin 4,
      (i = 0 → μ.val (vR 0) = vR 0 ∨ μ.val (vR 0) = vR 1 ∨ μ.val (vR 0) = vR 2 ∨ μ.val (vR 0) = vR 3) ∧
      (i = 2 → μ.val (vR 2) = vR 2 ∨ μ.val (vR 2) = vR 3 ∨ μ.val (vR 2) = vR 0 ∨ μ.val (vR 2) = vR 1) ∧
      (i = 3 → μ.val (vR 3) = vR 3 ∨ μ.val (vR 3) = vR 0 ∨ μ.val (vR 3) = vR 2) := by
    have hr3_in : μ.val (vR 3) = vR 3 ∨ μ.val (vR 3) = vR 0 ∨ μ.val (vR 3) = vR 2 := by
      rcases hst.1 (vR 3) with heq | hadj
      · exact Or.inl heq
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with (((h|h)|h)|h)|h
        · exact Or.inr (Or.inl h)
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr h)
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
    have hr0_not_tf : ∀ v pol, μ.val (vR 0) ≠ varLit v pol := by
      intro v pol heq
      have hr0_ge : 2 * k + 2 ≤ (conpProfile φ hk1).rank (vR 0) (μ.val (vR 0)) := by
        rw [heq]; exact rk_r0_tf_ge φ hk1 v pol
      have hr3_ge : k + 1 ≤ (conpProfile φ hk1).rank (vR 3) (μ.val (vR 3)) := by
        rcases hr3_in with h | h | h
        · rw [h]; have := cp_rank_self_gt_2k φ hk (vR 3); omega
        · have := congrArg μ.val h; rw [μ.property, heq] at this; cases pol <;> simp [varLit] at this
        · rw [h, rk_r3_r2]
      exact hst.2 (vR 3) (vR 0) ⟨by change vR 0 ∈ conpPref φ hk1 (vR 3); simp [conpPref],
        by intro h; have := congrArg μ.val h; rw [μ.property, heq] at this; cases pol <;> simp [varLit] at this,
        by rw [rk_r3_r0]; omega, by rw [rk_r0_r3]; omega⟩
    have hr0_in : μ.val (vR 0) = vR 0 ∨ μ.val (vR 0) = vR 1 ∨ μ.val (vR 0) = vR 2 ∨ μ.val (vR 0) = vR 3 := by
      rcases hst.1 (vR 0) with heq | hadj
      · exact Or.inl heq
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with (((((h|h)|h)|h)|h)|h)|h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · rcases (mem_cpAllTF_iff φ k _).mp h with ⟨v, pol, htf⟩; exact absurd htf (hr0_not_tf v pol)
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
    have hr2_in : μ.val (vR 2) = vR 2 ∨ μ.val (vR 2) = vR 3 ∨ μ.val (vR 2) = vR 0 ∨ μ.val (vR 2) = vR 1 := by
      rcases hst.1 (vR 2) with heq | hadj
      · exact Or.inl heq
      · simp only [conpGraph, listGraph, conpPref, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h|h)|h)|h)|h)|h
        · exact Or.inr (Or.inl h)
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
        · exact Or.inr (Or.inr (Or.inr h))
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (hno_pad _ (by simp) p)
    intro i; exact ⟨fun _ => hr0_in, fun _ => hr2_in, fun _ => hr3_in⟩
  -- Case split on whether r1 is matched to one of c0, c1, c2
  by_cases hr1c : μ.val (vR 1) = vC 0 ∨ μ.val (vR 1) = vC 1 ∨ μ.val (vR 1) = vC 2
  · -- Then {r0, r2, r3} maps into itself -> odd 3-cycle contradiction!
    have hr0_ne_r1 : μ.val (vR 0) ≠ vR 1 := fun h => by
      have := congrArg μ.val h; rw [μ.property] at this
      rcases hr1c with hc | hc | hc <;> rw [hc] at this <;> simp at this
    have hr2_ne_r1 : μ.val (vR 2) ≠ vR 1 := fun h => by
      have := congrArg μ.val h; rw [μ.property] at this
      rcases hr1c with hc | hc | hc <;> rw [hc] at this <;> simp at this
    rcases (hcln_in 0).1 rfl with hr0 | hr0 | hr0 | hr0
    · -- r0 single: if r3 single or r3-r2, {r3, r0} blocks!
      rcases (hcln_in 3).2.2 rfl with hr3 | hr3 | hr3
      · exact hst.2 (vR 3) (vR 0) ⟨by change vR 0 ∈ conpPref φ hk1 (vR 3); simp [conpPref],
          by rw [hr3]; simp,
          by rw [hr3, rk_r3_r0]; have := cp_rank_self_gt_2k φ hk (vR 3); omega,
          by rw [hr0, rk_r0_r3]; have := cp_rank_nonpad_self_ge φ hk1 (u := vR 0) (by simp); omega⟩
      · have := congrArg μ.val hr3; rw [μ.property, hr0] at this; simp at this
      · exact hst.2 (vR 3) (vR 0) ⟨by change vR 0 ∈ conpPref φ hk1 (vR 3); simp [conpPref],
          by rw [hr3]; simp,
          by rw [hr3, rk_r3_r0, rk_r3_r2]; omega,
          by rw [hr0, rk_r0_r3]; have := cp_rank_nonpad_self_ge φ hk1 (u := vR 0) (by simp); omega⟩
    · exact hr0_ne_r1 hr0
    · -- r0 ↔ r2, so r3 must be single -> {r2, r3} blocks!
      have hr2 : μ.val (vR 2) = vR 0 := by rw [← hr0, μ.property]
      have hr3 : μ.val (vR 3) = vR 3 := by
        rcases (hcln_in 3).2.2 rfl with h | h | h
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hr0] at this; simp at this
        · have := congrArg μ.val h; rw [μ.property, hr2] at this; simp at this
      exact hst.2 (vR 2) (vR 3) ⟨by change vR 3 ∈ conpPref φ hk1 (vR 2); simp [conpPref],
        by rw [hr2]; simp,
        by rw [hr2, rk_r2_r3, rk_r2_r0]; omega,
        by rw [hr3, rk_r3_r2]; have := cp_rank_self_gt_2k φ hk (vR 3); omega⟩
    · -- r0 ↔ r3, so r2 must be single -> {r0, r2} blocks!
      have hr3 : μ.val (vR 3) = vR 0 := by rw [← hr0, μ.property]
      have hr2 : μ.val (vR 2) = vR 2 := by
        rcases (hcln_in 2).2.1 rfl with h | h | h | h
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hr3] at this; simp at this
        · have := congrArg μ.val h; rw [μ.property, hr0] at this; simp at this
        · exact absurd h hr2_ne_r1
      exact hst.2 (vR 0) (vR 2) ⟨by change vR 2 ∈ conpPref φ hk1 (vR 0); simp [conpPref],
        by rw [hr0]; simp,
        by rw [hr0, rk_r0_r2, rk_r0_r3]; omega,
        by rw [hr2, rk_r2_r0]; have := cp_rank_self_gt_2k φ hk (vR 2); omega⟩
  · -- r1 not matched to c0, c1, c2 -> {c0, c1, c2} maps into itself -> odd 3-cycle contradiction!
    push_neg at hr1c
    have hc_ne_r1 : ∀ i : Fin 3, μ.val (vC i) ≠ vR 1 := fun i h => by
      have := congrArg μ.val h; rw [μ.property] at this
      fin_cases i
      · exact hr1c.1 this.symm
      · exact hr1c.2.1 this.symm
      · exact hr1c.2.2 this.symm
    rcases hcyc_in 0 with hc0 | hc0 | hc0 | hc0
    · -- c0 single -> {c2, c0} blocks (since c2 is single or matched to c1)!
      rcases hcyc_in 2 with hc2 | hc2 | hc2 | hc2
      · have := congrArg μ.val hc2; rw [μ.property, hc0] at this; simp at this
      · exact hst.2 (vC 2) (vC 0) ⟨by change vC 0 ∈ conpPref φ hk1 (vC 2); simp [conpPref],
          by rw [hc2]; simp,
          by rw [hc2, rk_c2_c0, rk_c2_c1]; omega,
          by rw [hc0, rk_c0_c2, rk_c0_self]; omega⟩
      · exact hst.2 (vC 2) (vC 0) ⟨by change vC 0 ∈ conpPref φ hk1 (vC 2); simp [conpPref],
          by rw [hc2]; simp,
          by rw [hc2, rk_c2_c0]; have := cp_rank_self_gt_2k φ hk (vC 2); omega,
          by rw [hc0, rk_c0_c2, rk_c0_self]; omega⟩
      · exact absurd hc2 (hc_ne_r1 2)
    · -- c0 ↔ c1, so c2 single -> {c1, c2} blocks!
      have hc1 : μ.val (vC 1) = vC 0 := by rw [← hc0, μ.property]
      have hc2 : μ.val (vC 2) = vC 2 := by
        rcases hcyc_in 2 with h | h | h | h
        · have := congrArg μ.val h; rw [μ.property, hc0] at this; simp at this
        · have := congrArg μ.val h; rw [μ.property, hc1] at this; simp at this
        · exact h
        · exact absurd h (hc_ne_r1 2)
      exact hst.2 (vC 1) (vC 2) ⟨by change vC 2 ∈ conpPref φ hk1 (vC 1); simp [conpPref],
        by rw [hc1]; simp,
        by rw [hc1, rk_c1_c2, rk_c1_c0]; omega,
        by rw [hc2, rk_c2_c1]; have := cp_rank_self_gt_2k φ hk (vC 2); omega⟩
    · -- c0 ↔ c2, so c1 single -> {c0, c1} blocks!
      have hc2 : μ.val (vC 2) = vC 0 := by rw [← hc0, μ.property]
      have hc1 : μ.val (vC 1) = vC 1 := by
        rcases hcyc_in 1 with h | h | h | h
        · have := congrArg μ.val h; rw [μ.property, hc0] at this; simp at this
        · exact h
        · have := congrArg μ.val h; rw [μ.property, hc2] at this; simp at this
        · exact absurd h (hc_ne_r1 1)
      exact hst.2 (vC 0) (vC 1) ⟨by change vC 1 ∈ conpPref φ hk1 (vC 0); simp [conpPref],
        by rw [hc0]; simp,
        by rw [hc0, rk_c0_c1, rk_c0_c2]; omega,
        by rw [hc1, rk_c1_c0]; have := cp_rank_self_gt_2k φ hk (vC 1); omega⟩
    · exact absurd hc0 (hc_ne_r1 0)

/-- Direction 1: if `φ` is satisfiable and `k ≥ 2`, then `(conpGraph φ, conpProfile φ)` does NOT
weakly `k`-converge. -/
theorem not_weakConverges_of_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hsat : φ.Satisfiable) :
    ¬ WeakConverges (conpGraph φ (by omega : 1 ≤ k)) (conpProfile φ (by omega)).rank k := by
  rcases hsat with ⟨α, hα⟩
  let w : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hw : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (w c)).1 = (φ.clauses[c] (w c)).2 :=
    fun c => Classical.choose_spec (hα c)
  intro hwc
  obtain ⟨μ', hreach, hst⟩ := hwc (conpTrapStart φ k α w) (conpTrapStart_acceptable φ (by omega) α w)
  exact trapInv_not_kStable hk (trapInv_reachable hk hw hreach) hst

/-! ## Section 6: Bipartite Subgraph Lift and Stage 1 (Pad Stabilization) -/

/-- Lift a matching on a closed subset `S` into a matching on the whole vertex set, leaving `¬ S` fixed. -/
private def liftMatchingFun {α : Type*} (S : α → Prop) [DecidablePred S]
    (μ : Matching α) (ν : Matching {x // S x}) (x : α) : α :=
  if h : S x then (ν.val ⟨x, h⟩).val else μ.val x

private theorem liftMatchingFun_invol {α : Type*} (S : α → Prop) [DecidablePred S]
    (μ : Matching α) (hclosed : ∀ x, S x → S (μ.val x)) (ν : Matching {x // S x}) :
    Function.Involutive (liftMatchingFun S μ ν) := by
  intro x
  unfold liftMatchingFun
  by_cases h : S x
  · simp only [h, ↓reduceDIte, Subtype.prop, Subtype.coe_eta]
    exact congrArg Subtype.val (ν.property ⟨x, h⟩)
  · have hμx : ¬ S (μ.val x) := fun hs => h (by have h1 := hclosed (μ.val x) hs; rwa [μ.property] at h1)
    simp only [h, hμx, ↓reduceDIte]
    exact μ.property x

private def liftMatching {α : Type*} (S : α → Prop) [DecidablePred S]
    (μ : Matching α) (hclosed : ∀ x, S x → S (μ.val x)) (ν : Matching {x // S x}) : Matching α :=
  ⟨(liftMatchingFun_invol S μ hclosed ν).toPerm _, liftMatchingFun_invol S μ hclosed ν⟩

private def restrictMatching {α : Type*} (S : α → Prop) [DecidablePred S]
    (μ : Matching α) (hclosed : ∀ x, S x → S (μ.val x)) : Matching {x // S x} :=
  ⟨(show Function.Involutive (fun x : {x // S x} => (⟨μ.val x.1, hclosed x.1 x.2⟩ : {x // S x})) from
      fun x => Subtype.ext (μ.property x.1)).toPerm _,
    fun x => Subtype.ext (μ.property x.1)⟩

/-- Generic bipartite-subgraph convergence lift: if `G[S]` is 2-colourable and `μ` maps `S` to `S`,
then using only blocking moves inside `S` we reach a matching `μ'` that agrees with `μ` outside `S`,
maps `S` into `S`, and has no `k`-blocking pair inside `S`. -/
private theorem lift_bipartite_stage {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (S : α → Prop) [DecidablePred S]
    (col : {x // S x} → Bool)
    (hcol : ∀ u v : {x // S x}, G.Adj u.1 v.1 → col u ≠ col v)
    {μ : Matching α} (hacc : IsAcceptable G μ) (hclosed : ∀ x, S x → S (μ.val x)) :
    ∃ μ' : Matching α,
      KReachable G rank k μ μ' ∧
      IsAcceptable G μ' ∧
      (∀ x, ¬ S x → μ'.val x = μ.val x) ∧
      (∀ x, S x → S (μ'.val x)) ∧
      (∀ u v, S u → S v → ¬ IsKBlockingPair G rank k μ' u v) := by
  let GS : SimpleGraph {x // S x} :=
    { Adj := fun u v => G.Adj u.1 v.1
      symm := fun _ _ h => h.symm
      loopless := fun u h => G.loopless u.1 h }
  let rankS : {x // S x} → {x // S x} → ℕ := fun u v => rank u.1 v.1
  let μS := restrictMatching S μ hclosed
  have haccS : IsAcceptable GS μS := by
    intro x
    rcases hacc x.1 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h
  obtain ⟨νS, hreachS, hstS⟩ :=
    BipartiteWeak.weakConverges_of_two_coloring GS rankS hk col hcol μS haccS
  have hstep_lift : ∀ {σ τ : Matching {x // S x}},
      KBlockingStep GS rankS k σ τ →
      KBlockingStep G rank k (liftMatching S μ hclosed σ) (liftMatching S μ hclosed τ) := by
    intro σ τ ⟨hσacc, i, j, hb, hτ⟩
    have hlift_acc : IsAcceptable G (liftMatching S μ hclosed σ) := by
      intro x
      change liftMatchingFun S μ σ x = x ∨ G.Adj x (liftMatchingFun S μ σ x)
      unfold liftMatchingFun
      by_cases hx : S x
      · simp only [hx, ↓reduceDIte]
        rcases hσacc ⟨x, hx⟩ with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr h
      · simp only [hx, ↓reduceDIte]; exact hacc x
    have hlift_b : IsKBlockingPair G rank k (liftMatching S μ hclosed σ) i.1 j.1 := by
      refine ⟨hb.1, ?_, ?_, ?_⟩
      · intro h; apply hb.2.1; apply Subtype.ext
        simpa [liftMatching, liftMatchingFun, i.2] using h
      · simpa [liftMatching, liftMatchingFun, i.2] using hb.2.2.1
      · simpa [liftMatching, liftMatchingFun, j.2] using hb.2.2.2
    refine ⟨hlift_acc, i.1, j.1, hlift_b, ?_⟩
    apply Subtype.ext; ext x
    change liftMatchingFun S μ τ x = blockingMoveFun (liftMatching S μ hclosed σ) i.1 j.1 x
    rw [hτ]
    unfold liftMatchingFun blockingMoveFun
    by_cases hx : S x
    · simp only [hx, ↓reduceDIte]
      change (blockingMoveFun σ i j ⟨x, hx⟩).1 = _
      unfold blockingMoveFun
      by_cases hxi : x = i.1
      · simp [hxi]
      · by_cases hxj : x = j.1
        · have hij : j ≠ i := fun h => hxi (by rw [hxj, h])
          have hij' : j.1 ≠ i.1 := fun h => hxi (by rw [hxj, h])
          simp [hxj, hij, hij']
        · have hxi' : (⟨x, hx⟩ : {x // S x}) ≠ i := fun h => hxi (congrArg Subtype.val h)
          have hxj' : (⟨x, hx⟩ : {x // S x}) ≠ j := fun h => hxj (congrArg Subtype.val h)
          have hlift_i : (liftMatching S μ hclosed σ).val i.1 = (σ.val i).1 := by
            simp [liftMatching, liftMatchingFun, i.2]
          have hlift_j : (liftMatching S μ hclosed σ).val j.1 = (σ.val j).1 := by
            simp [liftMatching, liftMatchingFun, j.2]
          rw [hlift_i, hlift_j]
          by_cases hxp : x = (σ.val i).1 ∨ x = (σ.val j).1
          · have hxp' : (⟨x, hx⟩ : {x // S x}) = σ.val i ∨ (⟨x, hx⟩ : {x // S x}) = σ.val j := by
              rcases hxp with h | h <;> [left; right] <;> exact Subtype.ext h
            simp [hxi, hxj, hxi', hxj', hxp, hxp']
          · have hxp' : ¬ ((⟨x, hx⟩ : {x // S x}) = σ.val i ∨ (⟨x, hx⟩ : {x // S x}) = σ.val j) := by
              rintro (h | h) <;> apply hxp <;> [left; right] <;> exact congrArg Subtype.val h
            simp [hxi, hxj, hxi', hxj', hxp, hxp', liftMatching, liftMatchingFun, hx]
    · have hxi : x ≠ i.1 := fun h => hx (h ▸ i.2)
      have hxj : x ≠ j.1 := fun h => hx (h ▸ j.2)
      have hmi : x ≠ (σ.val i).1 := fun h => hx (h ▸ (σ.val i).2)
      have hmj : x ≠ (σ.val j).1 := fun h => hx (h ▸ (σ.val j).2)
      simp [hx, hxi, hxj, hmi, hmj, i.2, j.2, liftMatching, liftMatchingFun]
  have hlift_init : liftMatching S μ hclosed μS = μ := by
    apply Subtype.ext; ext x
    change liftMatchingFun S μ μS x = μ.val x
    unfold liftMatchingFun
    by_cases hx : S x <;> simp [hx, μS, restrictMatching]
  have hreach' : KReachable G rank k (liftMatching S μ hclosed μS) (liftMatching S μ hclosed νS) := by
    clear hstS
    induction hreachS with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep_lift hstep)
  have hreach : KReachable G rank k μ (liftMatching S μ hclosed νS) := by rwa [hlift_init] at hreach'
  refine ⟨liftMatching S μ hclosed νS, hreach, ?_, ?_, ?_, ?_⟩
  · intro x
    change liftMatchingFun S μ νS x = x ∨ G.Adj x (liftMatchingFun S μ νS x)
    unfold liftMatchingFun
    by_cases hx : S x
    · simp only [hx, ↓reduceDIte]
      rcases hstS.1 ⟨x, hx⟩ with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr h
    · simp only [hx, ↓reduceDIte]; exact hacc x
  · intro x hnx; simp [liftMatching, liftMatchingFun, hnx]
  · intro x hx; change S (liftMatchingFun S μ νS x); simp only [liftMatchingFun, hx, ↓reduceDIte]; exact (νS.val ⟨x, hx⟩).2
  · intro u v hu hv hb
    apply hstS.2 ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨hb.1, ?_, ?_, ?_⟩
    · intro h; apply hb.2.1; simpa [liftMatching, liftMatchingFun, hu] using congrArg Subtype.val h
    · simpa [liftMatching, liftMatchingFun, hu] using hb.2.2.1
    · simpa [liftMatching, liftMatchingFun, hv] using hb.2.2.2

/-- Pad-stabilized state: every pad is matched to a distinct pad (hence opposite-side) and no two pads `k`-block. -/
def PadsStable (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (μ : Matching (CoNPV φ k)) : Prop :=
  (∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (.pad p) = .pad q) ∧
  (∀ p q : PadV k, ¬ IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (.pad p) (.pad q))

/-- Whenever an acceptable matching has no `k`-blocking pad-mate pair, every pad is matched to a distinct pad. -/
private theorem pads_contained_of_no_mate_block {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hnomate : ∀ p : PadV k,
      ¬ IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (.pad p) (.pad (padMate p))) :
    ∀ p : PadV k, ∃ q : PadV k, q ≠ p ∧ μ.val (.pad p) = .pad q := by
  classical
  let D : Finset (PadV k) := Finset.univ.filter fun p => μ.val (.pad p) ≠ .pad (padMate p)
  let Good : Finset (PadV k) := D.filter fun p => (conpProfile φ hk).rank (.pad p) (μ.val (.pad p)) ≤ k
  have hD_mate : ∀ p ∈ D, padMate p ∈ D := by
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h; apply hp; have := congrArg μ.val h; rw [μ.property, padMate_padMate] at this; exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ padMate p ∈ Good := by
    intro p hp
    by_contra h; push_neg at h; rcases h with ⟨hp1, hp2⟩
    have hgt1 : k < (conpProfile φ hk).rank (.pad p) (μ.val (.pad p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : k < (conpProfile φ hk).rank (.pad (padMate p)) (μ.val (.pad (padMate p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    have hne : μ.val (.pad p) ≠ .pad (padMate p) := (Finset.mem_filter.mp hp).2
    apply hnomate p
    refine ⟨by change _ ∈ conpPref φ hk (.pad p); simp [conpPref, cpPadOnly], hne, ?_, ?_⟩
    · rw [cp_rank_pad_mate]; omega
    · have hm : (conpProfile φ hk).rank (.pad (padMate p)) (.pad p) = 1 := by
        simpa [padMate_padMate] using cp_rank_pad_mate φ hk (padMate p)
      rw [hm]; omega
  have hsub_cov : D ⊆ Good ∪ Good.image padMate := by
    intro p hp
    rcases hcover p hp with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨padMate p, h, padMate_padMate p⟩)
  have hle1 : D.card ≤ 2 * Good.card := by
    have h1 := Finset.card_le_card hsub_cov
    have h2 := Finset.card_union_le Good (Good.image padMate)
    have h3 : (Good.image padMate).card ≤ Good.card := Finset.card_image_le
    omega
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, q ≠ p ∧ μ.val (.pad p) = .pad q := by
    intro p hp
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : (conpProfile φ hk).rank (.pad p) (μ.val (.pad p)) ≤ k := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (.pad p) ≠ .pad (padMate p) := (Finset.mem_filter.mp hpD).2
    have hne_self : μ.val (.pad p) ≠ .pad p := by
      intro heq; rw [heq] at hple; have := cp_rank_pad_self_gt φ hk p; omega
    have hadj : (conpGraph φ hk).Adj (.pad p) (μ.val (.pad p)) := (hacc (.pad p)).resolve_left hne_self
    obtain ⟨q, hq_eq, hq_gt⟩ := cp_rank_pad_top_k φ hk p hadj hne_mate hple
    have hqp : q ≠ p := fun h => hne_self (by rw [hq_eq, h])
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hqp, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm
      have h1 : μ.val (.pad q) = .pad p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm
      have hr : (conpProfile φ hk).rank (.pad q) (.pad p) = 1 := by rw [hqm]; exact cp_rank_pad_mate φ hk q
      omega
    · intro hqG
      have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (.pad q) = .pad p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q; omega
  let f : PadV k → CoNPV φ k := fun p => μ.val (.pad p)
  have hsub_img : Good.image f ⊆ (D \ Good).image CoNPV.pad := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, _, hfeq⟩ := hgood_img p hp
    exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcard_good : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => CoNPV.pad.inj (μ.val.injective heq)
  have hcard_sdiff : ((D \ Good).image (CoNPV.pad (φ := φ))).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun _ _ _ _ heq => CoNPV.pad.inj heq
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub_img; rw [hcard_good, hcard_sdiff] at this; exact this
  have hsdiff_card : (D \ Good).card + Good.card = D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image CoNPV.pad :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_good, hcard_sdiff]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, _, hqp, hq⟩ := hgood_img p hpG; exact ⟨q, hqp, hq⟩
    · have hmem : (CoNPV.pad p : CoNPV φ k) ∈ (D \ Good).image CoNPV.pad :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem
      obtain ⟨q, hqG, hq⟩ := Finset.mem_image.mp hmem
      have hqp : q ≠ p := fun h => hpG (h ▸ hqG)
      refine ⟨q, hqp, ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, padMate_ne p, hpD⟩

/-- Under `PadsStable`, no pad can form a `k`-blocking pair with any non-pad. -/
private theorem padsStable_no_pad_nonpad_block {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) (p : PadV k) {y : CoNPV φ k} (hnp : ∀ q, y ≠ .pad q) :
    ¬ IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (.pad p) y := by
  intro hb
  rcases hpads.1 p with ⟨q, hqp, hq⟩
  have hadj : (conpGraph φ hk).Adj (.pad p) (.pad q) := by
    rcases hacc (.pad p) with h | h
    · rw [hq] at h; exact absurd (CoNPV.pad.inj h) hqp
    · rw [hq] at h; exact h
  have hside : q.2 = !p.2 := ((mem_conpPref_of_pad φ hk p _).mp hadj) q rfl
  have hle : (conpProfile φ hk).rank (.pad p) (μ.val (.pad p)) ≤ 2 * k - 1 := by
    rw [hq]; exact cp_rank_pad_opp_le φ hk hside
  have hge : 2 * k ≤ (conpProfile φ hk).rank (.pad p) y := cp_rank_pad_nonpad_ge φ hk p hnp
  have := hb.2.2.1; omega

/-- Stage 1: every acceptable matching reaches a `PadsStable` matching. -/
private theorem stage1_pads {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ₀ : Matching (CoNPV φ k)} (hacc₀ : IsAcceptable (conpGraph φ hk) μ₀) :
    ∃ μ : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ₀ μ ∧
      IsAcceptable (conpGraph φ hk) μ ∧
      PadsStable φ hk μ := by
  -- Step 1a: fire k-blocking pad-mate pairs until none remain (locked mates never break).
  have hmates : ∀ (n : ℕ) (μ : Matching (CoNPV φ k)),
      IsAcceptable (conpGraph φ hk) μ →
      Fintype.card (PadV k) - (Finset.univ.filter fun p : PadV k => μ.val (.pad p) = .pad (padMate p)).card ≤ n →
      ∃ μ₁ : Matching (CoNPV φ k),
        KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ μ₁ ∧
        IsAcceptable (conpGraph φ hk) μ₁ ∧
        ∀ p : PadV k, ¬ IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ₁
          (.pad p) (.pad (padMate p)) := by
    intro n
    induction n with
    | zero =>
      intro μ hacc hle
      have hcard : (Finset.univ.filter fun p : PadV k => μ.val (.pad p) = .pad (padMate p)).card =
          (Finset.univ : Finset (PadV k)).card :=
        le_antisymm (Finset.card_le_univ _) (by rw [Finset.card_univ]; omega)
      have hall : ∀ p : PadV k, μ.val (.pad p) = .pad (padMate p) := fun p => by
        have hu := Finset.eq_univ_of_card _ hcard
        have hm : p ∈ Finset.univ.filter fun p : PadV k => μ.val (.pad p) = .pad (padMate p) := by
          rw [hu]; exact Finset.mem_univ p
        exact (Finset.mem_filter.mp hm).2
      exact ⟨μ, Relation.ReflTransGen.refl, hacc, fun p hb => hb.2.1 (hall p)⟩
    | succ n ih =>
      intro μ hacc hle
      by_cases hex : ∃ p : PadV k,
          IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (.pad p) (.pad (padMate p))
      · rcases hex with ⟨p, hb⟩
        let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
        have hstep : KBlockingStep (conpGraph φ hk) (conpProfile φ hk).rank k μ μ' :=
          ⟨hacc, .pad p, .pad (padMate p), hb, rfl⟩
        have hacc' : IsAcceptable (conpGraph φ hk) μ' := hstep.isAcceptable_right
        let L := Finset.univ.filter fun q : PadV k => μ.val (.pad q) = .pad (padMate q)
        let L' := Finset.univ.filter fun q : PadV k => μ'.val (.pad q) = .pad (padMate q)
        have hsub : L ⊆ L' := by
          intro q hq
          have hqm : μ.val (.pad q) = .pad (padMate q) := (Finset.mem_filter.mp hq).2
          have hqp : q ≠ p := fun h => hb.2.1 (h ▸ hqm)
          have hqm' : q ≠ padMate p := fun h => hb.2.1 (by
            have := congrArg μ.val (h ▸ hqm); rw [μ.property, padMate_padMate] at this; exact this.symm)
          have h1 : (.pad q : CoNPV φ k) ≠ .pad p := fun h => hqp (CoNPV.pad.inj h)
          have h2 : (.pad q : CoNPV φ k) ≠ .pad (padMate p) := fun h => hqm' (CoNPV.pad.inj h)
          have h3 : (.pad q : CoNPV φ k) ≠ μ.val (.pad p) := fun h => by
            have := congrArg μ.val h; rw [μ.property, hqm] at this
            have h' := congrArg padMate (CoNPV.pad.inj this); rw [padMate_padMate] at h'; exact hqm' h'
          have h4 : (.pad q : CoNPV φ k) ≠ μ.val (.pad (padMate p)) := fun h => by
            have := congrArg μ.val h; rw [μ.property, hqm] at this
            have h' := congrArg padMate (CoNPV.pad.inj this); rw [padMate_padMate, padMate_padMate] at h'; exact hqp h'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q,
            by rw [blockingMove_apply_other μ _ _ h1 h2 h3 h4, hqm]⟩
        have hp_not : p ∉ L := fun hp => hb.2.1 (Finset.mem_filter.mp hp).2
        have hp_in : p ∈ L' := Finset.mem_filter.mpr ⟨Finset.mem_univ p, blockingMove_apply_left μ _ _⟩
        have hlt : L.card < L'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun h => hp_not (h ▸ hp_in)⟩)
        obtain ⟨μ₁, hreach, hacc₁, hno⟩ := ih μ' hacc' (by dsimp only [L, L'] at hlt; omega)
        exact ⟨μ₁, Relation.ReflTransGen.head hstep hreach, hacc₁, hno⟩
      · push_neg at hex
        exact ⟨μ, Relation.ReflTransGen.refl, hacc, hex⟩
  obtain ⟨μ₁, hreach₁, hacc₁, hnomate⟩ := hmates (Fintype.card (PadV k)) μ₀ hacc₀ (by omega)
  have hcont₁ := pads_contained_of_no_mate_block hk hacc₁ hnomate
  -- Step 1b: stabilize pads via BipartiteWeak on the bipartite pad subgraph K_{2k-1, 2k-1}.
  let isPad : CoNPV φ k → Prop := fun x => ∃ p : PadV k, x = .pad p
  haveI : DecidablePred isPad := fun x => match x with
    | .pad p => isTrue ⟨p, rfl⟩
    | .cln _ | .cyc _ | .var _ _ | .cls _ _ => isFalse (by rintro ⟨p, h⟩; cases h)
  have hclosed₁ : ∀ x, isPad x → isPad (μ₁.val x) := by
    rintro _ ⟨p, rfl⟩; rcases hcont₁ p with ⟨q, _, hq⟩; exact ⟨q, hq⟩
  let colP : {x // isPad x} → Bool := fun x => match x.1 with
    | .pad p => p.2
    | _ => false
  have hcolP : ∀ u v : {x // isPad x}, (conpGraph φ hk).Adj u.1 v.1 → colP u ≠ colP v := by
    rintro ⟨u, ⟨p, rfl⟩⟩ ⟨v, ⟨q, rfl⟩⟩ hadj
    have hside : q.2 = !p.2 := ((mem_conpPref_of_pad φ hk p _).mp hadj) q rfl
    simp [colP, hside]
  obtain ⟨μ₂, hreach₂, hacc₂, _, _, hstP⟩ :=
    lift_bipartite_stage (conpGraph φ hk) (conpProfile φ hk).rank hk isPad colP hcolP hacc₁ hclosed₁
  have hnomate₂ : ∀ p : PadV k,
      ¬ IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ₂ (.pad p) (.pad (padMate p)) :=
    fun p => hstP (.pad p) (.pad (padMate p)) ⟨p, rfl⟩ ⟨padMate p, rfl⟩
  exact ⟨μ₂, hreach₁.trans hreach₂, hacc₂,
    ⟨pads_contained_of_no_mate_block hk hacc₂ hnomate₂,
      fun p q => hstP (.pad p) (.pad q) ⟨p, rfl⟩ ⟨q, rfl⟩⟩⟩

-- ============================================================================
-- Section 7. Stage 4: Escaped state and bipartite stabilization
-- ============================================================================

private theorem conpProfile_rank_pos (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {u v : CoNPV φ k}
    (hadj : (conpGraph φ hk).Adj u v) : 1 ≤ (conpProfile φ hk).rank u v := by
  rw [conpProfile_rank]; simp only [listRank]; split_ifs with h1 h2
  · omega
  · omega
  · exact absurd hadj h2

private theorem kBlocking_symm {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ}
    {k : ℕ} {μ : Matching α} {u v : α}
    (hb : IsKBlockingPair G rank k μ u v) : IsKBlockingPair G rank k μ v u :=
  ⟨G.symm hb.1, fun h => hb.2.1 (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm),
    hb.2.2.2, hb.2.2.1⟩

/-- Predicate for the bipartite region `B = {c₀} ∪ Vars ∪ Clauses`. -/
private def inB (φ : Formula) (k : ℕ) : CoNPV φ k → Prop
  | .cyc i => i = 0
  | .var _ _ => True
  | .cls _ _ => True
  | .cln _ => False
  | .pad _ => False

private instance instDecidableInB (φ : Formula) (k : ℕ) : DecidablePred (inB φ k) := fun x =>
  match x with
  | .cyc i => if h : i = 0 then isTrue h else isFalse h
  | .var _ _ => isTrue trivial
  | .cls _ _ => isTrue trivial
  | .cln _ => isFalse id
  | .pad _ => isFalse id

/-- 2-colouring of the bipartite region `B`: `false` for `{c₀, x, L, d, d2}`, `true` for `{t, f, e, d1, d3}`. -/
private def colB {φ : Formula} {k : ℕ} (x : {x : CoNPV φ k // inB φ k x}) : Bool :=
  match x.1 with
  | .cyc _ => false
  | .var _ t => t != 0
  | .cls _ t => t == 0 || t == 2 || t == 4
  | .cln _ => false
  | .pad _ => false

/-- Escaped state: pads stabilized, cleaner paired `(r₀,r₁),(r₂,r₃)`, cycle paired `(c₁,c₂)`, and `c₀` paired to some `e_c`. -/
def EscapedState (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (μ : Matching (CoNPV φ k)) : Prop :=
  PadsStable φ hk μ ∧
  μ.val (vR 0) = vR 1 ∧
  μ.val (vR 2) = vR 3 ∧
  μ.val (vC 1) = vC 2 ∧
  ∃ c : Fin φ.clauses.length, μ.val (vC 0) = vE c

private theorem escapedState_inB_closed {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} (hesc : EscapedState φ hk μ) :
    ∀ x, inB φ k x → inB φ k (μ.val x) := by
  intro x hx
  rcases hesc with ⟨hpads, hr01, hr23, hc12, _, _⟩
  cases hmx : μ.val x with
  | pad p =>
    rcases hpads.1 p with ⟨q, _, hq⟩
    have h1 := congrArg μ.val hmx; rw [μ.property, hq] at h1; rw [h1] at hx; exact False.elim hx
  | cln i =>
    have h1 := congrArg μ.val hmx; rw [μ.property] at h1
    fin_cases i
    · change x = μ.val (vR 0) at h1; rw [hr01] at h1; rw [h1] at hx; exact False.elim hx
    · have hr10 : μ.val (vR 1) = vR 0 := by rw [← hr01, μ.property]
      change x = μ.val (vR 1) at h1; rw [hr10] at h1; rw [h1] at hx; exact False.elim hx
    · change x = μ.val (vR 2) at h1; rw [hr23] at h1; rw [h1] at hx; exact False.elim hx
    · have hr32 : μ.val (vR 3) = vR 2 := by rw [← hr23, μ.property]
      change x = μ.val (vR 3) at h1; rw [hr32] at h1; rw [h1] at hx; exact False.elim hx
  | cyc i =>
    have h1 := congrArg μ.val hmx; rw [μ.property] at h1
    fin_cases i
    · exact rfl
    · change x = μ.val (vC 1) at h1; rw [hc12] at h1; rw [h1] at hx; simp [inB] at hx
    · have hc21 : μ.val (vC 2) = vC 1 := by rw [← hc12, μ.property]
      change x = μ.val (vC 2) at h1; rw [hc21] at h1; rw [h1] at hx; simp [inB] at hx
  | var _ _ => trivial
  | cls _ _ => trivial

/-- In an `EscapedState`, no vertex outside `B` can participate in any `k`-blocking pair. -/
private theorem escapedState_inB_of_blocking {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hesc : EscapedState φ hk μ) {u v : CoNPV φ k}
    (hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ u v) :
    inB φ k u ∧ inB φ k v := by
  have h1 : ∀ a b : CoNPV φ k,
      IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ a b → inB φ k a := by
    intro a b hab
    rcases hesc with ⟨hpads, hr01, hr23, hc12, c, hc0e⟩
    have hr10 : μ.val (vR 1) = vR 0 := by rw [← hr01, μ.property]
    have hr32 : μ.val (vR 3) = vR 2 := by rw [← hr23, μ.property]
    have hc21 : μ.val (vC 2) = vC 1 := by rw [← hc12, μ.property]
    cases a with
    | pad p =>
      cases b with
      | pad q => exact absurd hab (hpads.2 p q)
      | _ => exact absurd hab (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
    | var _ _ => trivial
    | cls _ _ => trivial
    | cln i =>
      fin_cases i
      · have h2 := hab.2.2.1; change (conpProfile φ hk).rank (vR 0) b + k ≤ (conpProfile φ hk).rank (vR 0) (μ.val (vR 0)) at h2
        have hpos : 1 ≤ (conpProfile φ hk).rank (vR 0) b := conpProfile_rank_pos φ hk hab.1; rw [hr01, rk_r0_r1] at h2; omega
      · change IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vR 1) b at hab
        have hadj : b ∈ conpPref φ hk (vR 1) := hab.1
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with (((((rfl | h) | (rfl | rfl | rfl)) | h) | rfl) | h)
        · have h2 := hab.2.2.2; have hpos := conpProfile_rank_pos φ hk ((conpGraph φ hk).symm hab.1); rw [hr23, rk_r2_r3] at h2; omega
        · rcases mem_cpP0_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · have h2 := hab.2.2.2; rw [hc0e, rk_c0_r1] at h2; have h3 := rk_c0_e_le φ hk c; omega
        · have h2 := hab.2.2.2; have hpos := conpProfile_rank_pos φ hk ((conpGraph φ hk).symm hab.1); rw [hc12, rk_c1_c2] at h2; omega
        · have h2 := hab.2.2.2; rw [hc21, rk_c2_c1, rk_c2_r1] at h2; omega
        · rcases mem_cpP1_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · exact absurd hr10 hab.2.1
        · rcases mem_cpP2_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
      · have h2 := hab.2.2.1; change (conpProfile φ hk).rank (vR 2) b + k ≤ (conpProfile φ hk).rank (vR 2) (μ.val (vR 2)) at h2
        have hpos : 1 ≤ (conpProfile φ hk).rank (vR 2) b := conpProfile_rank_pos φ hk hab.1; rw [hr23, rk_r2_r3] at h2; omega
      · change IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vR 3) b at hab
        have hadj : b ∈ conpPref φ hk (vR 3) := hab.1
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with (((rfl | h) | rfl) | h) | h
        · have h2 := hab.2.2.2; have hpos := conpProfile_rank_pos φ hk ((conpGraph φ hk).symm hab.1); rw [hr01, rk_r0_r1] at h2; omega
        · rcases mem_cpP0_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · exact absurd hr32 hab.2.1
        · rcases mem_cpP1_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · rcases mem_cpP2_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
    | cyc i =>
      fin_cases i
      · exact rfl
      · have h2 := hab.2.2.1; change (conpProfile φ hk).rank (vC 1) b + k ≤ (conpProfile φ hk).rank (vC 1) (μ.val (vC 1)) at h2
        have hpos : 1 ≤ (conpProfile φ hk).rank (vC 1) b := conpProfile_rank_pos φ hk hab.1; rw [hc12, rk_c1_c2] at h2; omega
      · change IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vC 2) b at hab
        have hadj : b ∈ conpPref φ hk (vC 2) := hab.1
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((rfl | h) | rfl) | h) | rfl) | h
        · have h2 := hab.2.2.2; rw [hc0e, rk_c0_c2] at h2; have h3 := rk_c0_e_le φ hk c; omega
        · rcases mem_cpP0_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · exact absurd hc21 hab.2.1
        · rcases mem_cpP1_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
        · have h2 := hab.2.2.1; rw [hc21, rk_c2_c1, rk_c2_r1] at h2; omega
        · rcases mem_cpP2_pad h with ⟨p, rfl⟩
          exact absurd (kBlocking_symm hab) (padsStable_no_pad_nonpad_block hacc hpads p (fun q h => by cases h))
  exact ⟨h1 u v hb, h1 v u (kBlocking_symm hb)⟩

/-- `EscapedState` is preserved by every `k`-blocking step. -/
private theorem escapedState_step {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ μ' : Matching (CoNPV φ k)} (hesc : EscapedState φ hk μ)
    (hstep : KBlockingStep (conpGraph φ hk) (conpProfile φ hk).rank k μ μ') :
    EscapedState φ hk μ' := by
  rcases hstep with ⟨hacc, u, v, hb, rfl⟩
  have ⟨huB, hvB⟩ := escapedState_inB_of_blocking hacc hesc hb
  have hB_closed := escapedState_inB_closed hesc
  rcases hesc with ⟨hpads, hr01, hr23, hc12, c, hc0e⟩
  have hfix : ∀ x, ¬ inB φ k x → (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1).val x = μ.val x := by
    intro x hx
    exact blockingMove_apply_other μ _ _ (fun h => hx (h ▸ huB)) (fun h => hx (h ▸ hvB))
      (fun h => hx (h ▸ hB_closed u huB)) (fun h => hx (h ▸ hB_closed v hvB))
  have hpads' : PadsStable φ hk (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1) := by
    refine ⟨fun p => ?_, fun p q hbpq => ?_⟩
    · rcases hpads.1 p with ⟨q, hqp, hq⟩
      exact ⟨q, hqp, by rw [hfix (.pad p) id, hq]⟩
    · apply hpads.2 p q
      rcases hbpq with ⟨hadj, hne, h1, h2⟩
      rw [hfix (.pad p) id] at hne h1
      rw [hfix (.pad q) id] at h2
      exact ⟨hadj, hne, h1, h2⟩
  refine ⟨hpads', by rw [hfix (vR 0) id, hr01], by rw [hfix (vR 2) id, hr23],
    by rw [hfix (vC 1) (by simp [inB]), hc12], ?_⟩
  have hec0 : μ.val (vE c) = vC 0 := by rw [← hc0e, μ.property]
  have hue : u ≠ vE c := by
    intro h; have h1 := hb.2.2.1; have hpos := conpProfile_rank_pos φ hk (h ▸ hb.1)
    rw [h, hec0, rk_e_c0] at h1; omega
  have hve : v ≠ vE c := by
    intro h; have h1 := hb.2.2.2; have hpos := conpProfile_rank_pos φ hk ((conpGraph φ hk).symm (h ▸ hb.1))
    rw [h, hec0, rk_e_c0] at h1; omega
  have hneigh_c0 : ∀ w, inB φ k w → (conpGraph φ hk).Adj (vC 0) w → ∃ c', w = vE c' := by
    intro w hwB hadj
    change w ∈ conpPref φ hk (vC 0) at hadj
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
    rcases hadj with (((((rfl | h) | h) | rfl) | h) | rfl) | h
    · simp [inB] at hwB
    · exact (mem_cpAllE_iff φ k w).mp h
    · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hwB
    · simp [inB] at hwB
    · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hwB
    · exact False.elim hwB
    · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hwB
  by_cases hu0 : u = vC 0
  · obtain ⟨c', hc'⟩ := hneigh_c0 v hvB (hu0 ▸ hb.1)
    exact ⟨c', by rw [← hu0, blockingMove_apply_left, hc']⟩
  · by_cases hv0 : v = vC 0
    · obtain ⟨c', hc'⟩ := hneigh_c0 u huB ((conpGraph φ hk).symm (hv0 ▸ hb.1))
      exact ⟨c', by rw [← hv0, blockingMove_apply_right, hc']⟩
    · refine ⟨c, ?_⟩
      rw [blockingMove_apply_other μ _ _ (Ne.symm hu0) (Ne.symm hv0)
        (fun h => hue (by have := congrArg μ.val h; rw [μ.property, hc0e] at this; exact this.symm))
        (fun h => hve (by have := congrArg μ.val h; rw [μ.property, hc0e] at this; exact this.symm)), hc0e]

private theorem escapedState_reachable {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ μ' : Matching (CoNPV φ k)} (hesc : EscapedState φ hk μ)
    (hreach : KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ μ') :
    EscapedState φ hk μ' := by
  induction hreach with
  | refl => exact hesc
  | tail _ hstep ih => exact escapedState_step ih hstep

/-- Proper 2-colouring of the induced subgraph on `B`. -/
private theorem colB_proper (φ : Formula) {k : ℕ} (hk : 1 ≤ k)
    (u v : {x : CoNPV φ k // inB φ k x}) (hadj : (conpGraph φ hk).Adj u.1 v.1) :
    colB u ≠ colB v := by
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  change v ∈ conpPref φ hk u at hadj
  cases u with
  | cln _ => exact False.elim hu
  | pad _ => exact False.elim hu
  | cyc i =>
    have hi : i = 0 := hu; subst hi
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
    rcases hadj with (((((rfl | h) | h) | rfl) | h) | rfl) | h
    · simp [inB] at hv
    · rcases (mem_cpAllE_iff φ k v).mp h with ⟨c, rfl⟩; simp [colB]
    · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp [inB] at hv
    · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
    · exact False.elim hv
    · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
  | var vr t =>
    fin_cases t
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (rfl | rfl) | h
      · simp [colB]
      · simp [colB]
      · rcases (mem_cpPads_iff φ k v).mp h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((((rfl | rfl) | h) | h) | h) | h
      · exact False.elim hv
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases (mem_cpOccs_iff φ k vr true v).mp h with ⟨c, a, rfl, _⟩; fin_cases a <;> simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((((rfl | rfl) | h) | h) | h) | h
      · exact False.elim hv
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases (mem_cpOccs_iff φ k vr false v).mp h with ⟨c, a, rfl, _⟩; fin_cases a <;> simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
  | cls c t =>
    fin_cases t
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (rfl | rfl) | h
      · simp [colB]
      · simp [colB]
      · rcases (mem_cpPads_iff φ k v).mp h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((rfl | h) | rfl) | h) | h
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((((rfl | rfl) | h) | rfl) | h) | h
      · simp [colB]
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((rfl | h) | rfl) | h) | h
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with ((((rfl | rfl) | h) | rfl) | h) | h
      · simp [colB]
      · simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((rfl | h) | rfl) | h) | h
      · unfold clLitV varLit; split_ifs <;> simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB, clParV]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((rfl | h) | rfl) | h) | h
      · unfold clLitV varLit; split_ifs <;> simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB, clParV]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv
    · simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with (((rfl | h) | rfl) | h) | h
      · unfold clLitV varLit; split_ifs <;> simp [colB]
      · rcases mem_cpP0_pad h with ⟨p, rfl⟩; exact False.elim hv
      · simp [colB, clParV]
      · rcases mem_cpP1_pad h with ⟨p, rfl⟩; exact False.elim hv
      · rcases mem_cpP2_pad h with ⟨p, rfl⟩; exact False.elim hv

/-- Stage 4: every acceptable `EscapedState` reaches a `k`-stable matching. -/
private theorem stage4_bipartite {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hesc : EscapedState φ hk μ) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsKStable (conpGraph φ hk) (conpProfile φ hk).rank k ν := by
  obtain ⟨ν, hreach, haccν, _, _, hstB⟩ :=
    lift_bipartite_stage (conpGraph φ hk) (conpProfile φ hk).rank hk (inB φ k) colB (colB_proper φ hk) hacc
      (escapedState_inB_closed hesc)
  have hescν : EscapedState φ hk ν := escapedState_reachable hesc hreach
  refine ⟨ν, hreach, haccν, fun u v hb => ?_⟩
  have ⟨huB, hvB⟩ := escapedState_inB_of_blocking haccν hescν hb
  exact hstB u v huB hvB hb

-- ============================================================================
-- Section 8. Escape helpers and Stage 2 (`stage2_wake`)
-- ============================================================================

private theorem blockingMove_unmatch_left {α : Type*} [DecidableEq α] (μ : Matching α) {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hx : μ.val i = x) (h1 : x ≠ i) (h2 : x ≠ j) :
    (blockingMove μ hij hneq).val x = x := by
  simp [blockingMove, blockingMoveFun, hx, h1, h2]

private theorem blockingMove_unmatch_right {α : Type*} [DecidableEq α] (μ : Matching α) {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hx : μ.val j = x) (h1 : x ≠ i) (h2 : x ≠ j) :
    (blockingMove μ hij hneq).val x = x := by
  simp [blockingMove, blockingMoveFun, hx, h1, h2]

/-- Any non-pad `k`-blocking firing preserves `IsAcceptable` and `PadsStable`. -/
private theorem fire_nonpad {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) {u v : CoNPV φ k}
    (hu : ∀ p, u ≠ .pad p) (hv : ∀ p, v ≠ .pad p)
    (hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ u v) :
    let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
    KBlockingStep (conpGraph φ hk) (conpProfile φ hk).rank k μ μ' ∧
    IsAcceptable (conpGraph φ hk) μ' ∧
    PadsStable φ hk μ' := by
  have hstep : KBlockingStep (conpGraph φ hk) (conpProfile φ hk).rank k μ
      (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1) := ⟨hacc, u, v, hb, rfl⟩
  have hacc' := hstep.isAcceptable_right
  have hfix : ∀ p : PadV k,
      (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1).val (.pad p) = μ.val (.pad p) := by
    intro p
    rcases hpads.1 p with ⟨q, _, hq⟩
    apply blockingMove_apply_other μ _ _ (fun h => hu p h.symm) (fun h => hv p h.symm)
    · intro h; have h1 := congrArg μ.val h; rw [μ.property, hq] at h1; exact hu q h1.symm
    · intro h; have h1 := congrArg μ.val h; rw [μ.property, hq] at h1; exact hv q h1.symm
  refine ⟨hstep, hacc', fun p => ?_, fun p q hbpq => ?_⟩
  · rcases hpads.1 p with ⟨q, hqp, hq⟩; exact ⟨q, hqp, by rw [hfix p, hq]⟩
  · apply hpads.2 p q
    rcases hbpq with ⟨hadj, hne, h1, h2⟩
    rw [hfix p] at hne h1; rw [hfix q] at h2
    exact ⟨hadj, hne, h1, h2⟩

/-- Universal self-rank margin: any neighbor strictly before `cpP2` beats self by at least `k`. -/
private theorem cp_rank_add_k_le_self {φ : Formula} {k : ℕ} {hk : 1 ≤ k} {u y : CoNPV φ k}
    {pre : List (CoNPV φ k)} (hsplit : conpPref φ hk u = pre ++ cpP2 φ k) (hy : y ∈ pre) :
    (conpProfile φ hk).rank u y + k ≤ (conpProfile φ hk).rank u u := by
  have hle := cp_rank_le_of_prefix (hk := hk) hsplit hy
  have hself : (conpProfile φ hk).rank u u = pre.length + 2 * k + 1 := by
    rw [conpProfile_rank, listRank_self, hsplit, List.length_append, cpP2_length]; omega
  omega

/-- Under `PadsStable`, a non-pad `u` cannot be matched to any pad. -/
private theorem padsStable_val_ne_pad {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
    {μ : Matching (CoNPV φ k)} (hpads : PadsStable φ hk μ)
    {u : CoNPV φ k} (hu : ∀ p, u ≠ .pad p) (q : PadV k) : μ.val u ≠ .pad q := by
  intro h
  rcases hpads.1 q with ⟨r, _, hr⟩
  have h1 := congrArg μ.val h; rw [μ.property, hr] at h1; exact hu r h1

/-- Cleaner finish: given `PadsStable` and `μ c₀ = vE c` and `μ c₁ = c₂`, reach `EscapedState`. -/
private theorem finish_cleaner {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) {c : Fin φ.clauses.length}
    (hc0 : μ.val (vC 0) = vE c) (hc1 : μ.val (vC 1) = vC 2) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsAcceptable (conpGraph φ hk) ν ∧
      EscapedState φ hk ν := by
  -- Helper: given μ r₂ = r₃ (and μ c₀ = vE c, μ c₁ = c₂), reach EscapedState in ≤ 1 step.
  have h_r23 : ∀ {σ : Matching (CoNPV φ k)}, IsAcceptable (conpGraph φ hk) σ → PadsStable φ hk σ →
      σ.val (vC 0) = vE c → σ.val (vC 1) = vC 2 → σ.val (vR 2) = vR 3 →
      ∃ ν, KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ ν ∧
        IsAcceptable (conpGraph φ hk) ν ∧ EscapedState φ hk ν := by
    intro σ haccσ hpadsσ hc0σ hc1σ hr23
    by_cases hr01 : σ.val (vR 0) = vR 1
    · exact ⟨σ, Relation.ReflTransGen.refl, haccσ, hpadsσ, hr01, hr23, hc1σ, c, hc0σ⟩
    · have hr32 : σ.val (vR 3) = vR 2 := by rw [← hr23, σ.property]
      have hc21 : σ.val (vC 2) = vC 1 := by rw [← hc1σ, σ.property]
      have hr1_self : σ.val (vR 1) = vR 1 := by
        rcases haccσ (vR 1) with h | h
        · exact h
        · change σ.val (vR 1) ∈ conpPref φ hk (vR 1) at h
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with (((((h | h) | (h | h | h)) | h) | h) | h)
          · have := congrArg σ.val h; rw [σ.property, hr23] at this; cases this
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
          · have := congrArg σ.val h; rw [σ.property, hc0σ] at this; cases this
          · have := congrArg σ.val h; rw [σ.property, hc1σ] at this; cases this
          · have := congrArg σ.val h; rw [σ.property, hc21] at this; cases this
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
          · exact absurd (by have := congrArg σ.val h; rw [σ.property] at this; exact this.symm) hr01
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
      have hr0_ge : 2 * k + 2 ≤ (conpProfile φ hk).rank (vR 0) (σ.val (vR 0)) := by
        rcases haccσ (vR 0) with h | h
        · rw [h]
          have := cp_rank_add_k_le_self (hk := hk) (u := vR 0) (y := vR 3)
            (pre := [vR 1, vR 2] ++ cpP0 φ k ++ [vR 3] ++ cpP1 φ k ++ cpAllTF φ k)
            (by simp [conpPref, List.append_assoc]) (by simp)
          rw [rk_r0_r3] at this; omega
        · change σ.val (vR 0) ∈ conpPref φ hk (vR 0) at h
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with ((((((h | h) | h) | h) | h) | h) | h)
          · exact absurd h hr01
          · have := congrArg σ.val h; rw [σ.property, hr23] at this; cases this
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
          · have := congrArg σ.val h; rw [σ.property, hr32] at this; cases this
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
          · rcases (mem_cpAllTF_iff φ k _).mp h with ⟨v, pol, hv⟩; rw [hv]; exact rk_r0_tf_ge φ hk v pol
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vR 0) (vR 1) := by
        refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], hr01, ?_, ?_⟩
        · rw [rk_r0_r1]; omega
        · rw [hr1_self]
          exact cp_rank_add_k_le_self (hk := hk) (u := vR 1) (y := vR 0)
            (pre := [vR 2] ++ cpP0 φ k ++ [vC 0, vC 1, vC 2] ++ cpP1 φ k ++ [vR 0])
            (by simp [conpPref, List.append_assoc]) (by simp)
      obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb
      let σ' := blockingMove σ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
      have hne_r0 : ∀ x, x ∈ ([vR 2, vC 0, vC 1] : List (CoNPV φ k)) → x ≠ σ.val (vR 0) := by
        intro x hx heq
        have := congrArg σ.val heq; rw [σ.property] at this
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hr23] at this; cases this
        · rw [hc0σ] at this; cases this
        · rw [hc1σ] at this; cases this
      have hr23' : σ'.val (vR 2) = vR 3 := by
        rw [blockingMove_apply_other σ _ _ (by simp) (by simp) (hne_r0 _ (by simp)) (by rw [hr1_self]; simp), hr23]
      have hc0' : σ'.val (vC 0) = vE c := by
        rw [blockingMove_apply_other σ _ _ (by simp) (by simp) (hne_r0 _ (by simp)) (by rw [hr1_self]; simp), hc0σ]
      have hc1' : σ'.val (vC 1) = vC 2 := by
        rw [blockingMove_apply_other σ _ _ (by simp) (by simp) (hne_r0 _ (by simp)) (by rw [hr1_self]; simp), hc1σ]
      exact ⟨σ', Relation.ReflTransGen.single hstep, hacc', hpads', blockingMove_apply_left σ _ _, hr23', hc1', c, hc0'⟩
  -- Helper: given μ r₃ = r₃ (single) and μ c₀ = vE c, μ c₁ = c₂, fire {r₂, r₃} and finish via h_r23.
  have h_r3self : ∀ {σ : Matching (CoNPV φ k)}, IsAcceptable (conpGraph φ hk) σ → PadsStable φ hk σ →
      σ.val (vC 0) = vE c → σ.val (vC 1) = vC 2 → σ.val (vR 3) = vR 3 →
      ∃ ν, KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ ν ∧
        IsAcceptable (conpGraph φ hk) ν ∧ EscapedState φ hk ν := by
    intro σ haccσ hpadsσ hc0σ hc1σ hr3s
    have hr2_ne : σ.val (vR 2) ≠ vR 3 := fun h => by
      have := congrArg σ.val h; rw [σ.property, hr3s] at this; cases this
    have hr2_ge : k + 1 ≤ (conpProfile φ hk).rank (vR 2) (σ.val (vR 2)) := by
      rcases haccσ (vR 2) with h | h
      · rw [h]; have := cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 3)
          (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
          (by simp [conpPref, List.append_assoc]) (by simp)
        rw [rk_r2_r3] at this; omega
      · change σ.val (vR 2) ∈ conpPref φ hk (vR 2) at h
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · exact absurd h hr2_ne
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · rw [h, rk_r2_r0]
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · rw [h, rk_r2_r1]; omega
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
    have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vR 2) (vR 3) := by
      refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], hr2_ne, ?_, ?_⟩
      · rw [rk_r2_r3]; omega
      · rw [hr3s]
        exact cp_rank_add_k_le_self (hk := hk) (u := vR 3) (y := vR 2)
          (pre := [vR 0] ++ cpP0 φ k ++ [vR 2] ++ cpP1 φ k)
          (by simp [conpPref, List.append_assoc]) (by simp)
    obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb
    let σ' := blockingMove σ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
    have hne_c0 : vC 0 ≠ σ.val (vR 2) := fun h => by
      have := congrArg σ.val h; rw [σ.property, hc0σ] at this; cases this
    have hne_c1 : vC 1 ≠ σ.val (vR 2) := fun h => by
      have := congrArg σ.val h; rw [σ.property, hc1σ] at this; cases this
    have hc0' : σ'.val (vC 0) = vE c := by
      rw [blockingMove_apply_other σ _ _ (by simp) (by simp) hne_c0 (by rw [hr3s]; simp), hc0σ]
    have hc1' : σ'.val (vC 1) = vC 2 := by
      rw [blockingMove_apply_other σ _ _ (by simp) (by simp) hne_c1 (by rw [hr3s]; simp), hc1σ]
    obtain ⟨ν, hr, haccν, hesc⟩ := h_r23 hacc' hpads' hc0' hc1' (blockingMove_apply_left σ _ _)
    exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hesc⟩
  -- Case split on μ r₃ ∈ {r₀, r₂, r₃}.
  rcases hacc (vR 3) with h | h
  · exact h_r3self hacc hpads hc0 hc1 h
  · change μ.val (vR 3) ∈ conpPref φ hk (vR 3) at h
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((h | h) | h) | h) | h
    · -- μ r₃ = r₀: fire {r₀, r₂}, leaving r₃ single, then h_r3self!
      have hr03 : μ.val (vR 0) = vR 3 := by rw [← h, μ.property]
      have hr2_ge : 2 * k + 1 ≤ (conpProfile φ hk).rank (vR 2) (μ.val (vR 2)) := by
        rcases hacc (vR 2) with h2 | h2
        · rw [h2]; have := cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 1)
            (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
            (by simp [conpPref, List.append_assoc]) (by simp)
          rw [rk_r2_r1] at this; omega
        · change μ.val (vR 2) ∈ conpPref φ hk (vR 2) at h2
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with ((((h2 | h2) | h2) | h2) | h2) | h2
          · have := congrArg μ.val h2; rw [μ.property, h] at this; cases this
          · rcases mem_cpP0_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · have := congrArg μ.val h2; rw [μ.property, hr03] at this; cases this
          · rcases mem_cpP1_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · rw [h2, rk_r2_r1]
          · rcases mem_cpP2_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vR 0) (vR 2) := by
        refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [hr03]; simp, ?_, ?_⟩
        · rw [hr03, rk_r0_r2, rk_r0_r3]; omega
        · rw [rk_r2_r0]; omega
      obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad hacc hpads (by simp) (by simp) hb
      let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
      have hne_c0 : vC 0 ≠ μ.val (vR 2) := fun heq => by
        have := congrArg μ.val heq; rw [μ.property, hc0] at this; cases this
      have hne_c1 : vC 1 ≠ μ.val (vR 2) := fun heq => by
        have := congrArg μ.val heq; rw [μ.property, hc1] at this; cases this
      have hc0' : μ'.val (vC 0) = vE c := by
        rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hr03]; simp) hne_c0, hc0]
      have hc1' : μ'.val (vC 1) = vC 2 := by
        rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hr03]; simp) hne_c1, hc1]
      have hr3s' : μ'.val (vR 3) = vR 3 :=
        blockingMove_unmatch_left μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 hr03 (by simp) (by simp)
      obtain ⟨ν, hr, haccν, hesc⟩ := h_r3self hacc' hpads' hc0' hc1' hr3s'
      exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hesc⟩
    · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · exact h_r23 hacc hpads hc0 hc1 (by rw [← h, μ.property])
    · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)

/-- Escape once `μ c₀ = vE c` (fires `{c₁, c₂}` if needed, then `finish_cleaner`). -/
private theorem finish_escape {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) {c : Fin φ.clauses.length} (hc0 : μ.val (vC 0) = vE c) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsAcceptable (conpGraph φ hk) ν ∧
      EscapedState φ hk ν := by
  by_cases hc12 : μ.val (vC 1) = vC 2
  · exact finish_cleaner hk hacc hpads hc0 hc12
  · have hc1_ge : 2 * k + 1 ≤ (conpProfile φ hk).rank (vC 1) (μ.val (vC 1)) := by
      rcases hacc (vC 1) with h | h
      · rw [h]; have := cp_rank_add_k_le_self (hk := hk) (u := vC 1) (y := vR 1)
          (pre := [vC 2] ++ cpP0 φ k ++ [vC 0] ++ cpP1 φ k ++ [vR 1])
          (by simp [conpPref, List.append_assoc]) (by simp)
        rw [rk_c1_r1] at this; omega
      · change μ.val (vC 1) ∈ conpPref φ hk (vC 1) at h
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · exact absurd h hc12
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
        · have := congrArg μ.val h; rw [μ.property, hc0] at this; cases this
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
        · rw [h, rk_c1_r1]
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    have hc2_ge : 2 * k + 1 ≤ (conpProfile φ hk).rank (vC 2) (μ.val (vC 2)) := by
      rcases hacc (vC 2) with h | h
      · rw [h]; have := cp_rank_add_k_le_self (hk := hk) (u := vC 2) (y := vR 1)
          (pre := [vC 0] ++ cpP0 φ k ++ [vC 1] ++ cpP1 φ k ++ [vR 1])
          (by simp [conpPref, List.append_assoc]) (by simp)
        rw [rk_c2_r1] at this; omega
      · change μ.val (vC 2) ∈ conpPref φ hk (vC 2) at h
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · have := congrArg μ.val h; rw [μ.property, hc0] at this; cases this
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
        · exact absurd (by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm) hc12
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
        · rw [h, rk_c2_r1]
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vC 1) (vC 2) := by
      refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], hc12, ?_, ?_⟩
      · rw [rk_c1_c2]; omega
      · rw [rk_c2_c1]; omega
    obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad hacc hpads (by simp) (by simp) hb
    let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
    have hc0' : μ'.val (vC 0) = vE c := by
      have h1 : vC 0 ≠ μ.val (vC 1) := fun h => by
        have := congrArg μ.val h; rw [μ.property, hc0] at this; cases this
      have h2 : vC 0 ≠ μ.val (vC 2) := fun h => by
        have := congrArg μ.val h; rw [μ.property, hc0] at this; cases this
      rw [blockingMove_apply_other μ _ _ (by simp) (by simp) h1 h2, hc0]
    obtain ⟨ν, hr, haccν, hesc⟩ := finish_cleaner hk hacc' hpads' hc0' (blockingMove_apply_left μ _ _)
    exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hesc⟩

/-- Escape once any `vE c` is single (or `vC 0` is already matched to some `vE c'`). -/
private theorem escape_of_e_single {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) {c : Fin φ.clauses.length} (hes : μ.val (vE c) = vE c) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsAcceptable (conpGraph φ hk) ν ∧
      EscapedState φ hk ν := by
  have hfire : ∀ {σ : Matching (CoNPV φ k)}, IsAcceptable (conpGraph φ hk) σ → PadsStable φ hk σ →
      σ.val (vE c) = vE c → φ.clauses.length + k + 1 ≤ (conpProfile φ hk).rank (vC 0) (σ.val (vC 0)) →
      ∃ ν, KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ ν ∧
        IsAcceptable (conpGraph φ hk) ν ∧ EscapedState φ hk ν := by
    intro σ haccσ hpadsσ hesσ hc0ge
    have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vC 0) (vE c) := by
      refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref, mem_cpAllE_iff]),
        (fun h => by have := congrArg σ.val h; rw [σ.property, hesσ] at this; cases this), ?_, ?_⟩
      · have := rk_c0_e_le φ hk c; omega
      · rw [rk_e_c0, hesσ]
        have hself : (conpProfile φ hk).rank (vE c) (vE c) = 4 * k + 1 := by
          rw [conpProfile_rank, listRank_self]; simp [conpPref, cpPads_length]; omega
        omega
    obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb
    obtain ⟨ν, hr, haccν, hesc⟩ := finish_escape hk hacc' hpads' (blockingMove_apply_left σ _ _)
    exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hesc⟩
  rcases hacc (vC 0) with h | h
  · exact hfire hacc hpads hes (by rw [h, rk_c0_self]; omega)
  · change μ.val (vC 0) ∈ conpPref φ hk (vC 0) at h
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h
    · -- μ c₀ = c₁: fire {c₁, c₂} to free c₀, then hfire!
      have hc10 : μ.val (vC 1) = vC 0 := by rw [← h, μ.property]
      have hc2_ge : 2 * k + 1 ≤ (conpProfile φ hk).rank (vC 2) (μ.val (vC 2)) := by
        rcases hacc (vC 2) with h2 | h2
        · rw [h2]; have := cp_rank_add_k_le_self (hk := hk) (u := vC 2) (y := vR 1)
            (pre := [vC 0] ++ cpP0 φ k ++ [vC 1] ++ cpP1 φ k ++ [vR 1])
            (by simp [conpPref, List.append_assoc]) (by simp)
          rw [rk_c2_r1] at this; omega
        · change μ.val (vC 2) ∈ conpPref φ hk (vC 2) at h2
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with ((((h2 | h2) | h2) | h2) | h2) | h2
          · have := congrArg μ.val h2; rw [μ.property, h] at this; cases this
          · rcases mem_cpP0_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · have := congrArg μ.val h2; rw [μ.property, hc10] at this; cases this
          · rcases mem_cpP1_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · rw [h2, rk_c2_r1]
          · rcases mem_cpP2_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vC 1) (vC 2) := by
        refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [hc10]; simp, ?_, ?_⟩
        · rw [hc10, rk_c1_c2, rk_c1_c0]; omega
        · rw [rk_c2_c1]; omega
      obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad hacc hpads (by simp) (by simp) hb
      let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
      have hc0s : μ'.val (vC 0) = vC 0 :=
        blockingMove_unmatch_left μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 hc10 (by simp) (by simp)
      have hes' : μ'.val (vE c) = vE c := by
        have h2 : vE c ≠ μ.val (vC 2) := fun heq => by
          have := congrArg μ.val heq; rw [μ.property, hes] at this; cases this
        rw [blockingMove_apply_other μ _ _ (by simp) (by simp) (by rw [hc10]; simp) h2, hes]
      obtain ⟨ν, hr, haccν, hesc⟩ := hfire hacc' hpads' hes' (by rw [hc0s, rk_c0_self]; omega)
      exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hesc⟩
    · rcases (mem_cpAllE_iff φ k _).mp h with ⟨c', hc'⟩; exact finish_escape hk hacc hpads hc'
    · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · exact hfire hacc hpads hes (by rw [h, rk_c0_c2])
    · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · exact hfire hacc hpads hes (by rw [h, rk_c0_r1]; omega)
    · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)

/-- Vacuum-ready state: pads stabilized, `r₀` single, and `r₂ ↔ r₃`. -/
def VacuumReady (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (μ : Matching (CoNPV φ k)) : Prop :=
  PadsStable φ hk μ ∧ μ.val (vR 0) = vR 0 ∧ μ.val (vR 2) = vR 3

/-- Stage 2: from any acceptable `PadsStable` matching, reach either `EscapedState` or `VacuumReady`. -/
private theorem stage2_wake {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hpads : PadsStable φ hk μ) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsAcceptable (conpGraph φ hk) ν ∧
      (EscapedState φ hk ν ∨ VacuumReady φ hk ν) := by
  -- Helper A: from PadsStable ∧ μ r₂ = r₃, reach EscapedState or VacuumReady.
  have h_r23 : ∀ {σ : Matching (CoNPV φ k)}, IsAcceptable (conpGraph φ hk) σ → PadsStable φ hk σ →
      σ.val (vR 2) = vR 3 →
      ∃ ν, KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ ν ∧
        IsAcceptable (conpGraph φ hk) ν ∧ (EscapedState φ hk ν ∨ VacuumReady φ hk ν) := by
    intro σ haccσ hpadsσ hr23
    have hr32 : σ.val (vR 3) = vR 2 := by rw [← hr23, σ.property]
    by_cases hc0e : ∃ c : Fin φ.clauses.length, σ.val (vC 0) = vE c
    · rcases hc0e with ⟨c, hc⟩
      obtain ⟨ν, hr, haccν, hesc⟩ := finish_escape hk haccσ hpadsσ hc
      exact ⟨ν, hr, haccν, Or.inl hesc⟩
    · push_neg at hc0e
      rcases haccσ (vR 0) with hr0s | hr0a
      · exact ⟨σ, Relation.ReflTransGen.refl, haccσ, Or.inr ⟨hpadsσ, hr0s, hr23⟩⟩
      · change σ.val (vR 0) ∈ conpPref φ hk (vR 0) at hr0a
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr0a
        rcases hr0a with ((((((h | h) | h) | h) | h) | h) | h)
        · -- Sleeping cleaner: σ r₀ = r₁ and σ r₂ = r₃; since σ c₀ ∉ allE, some cᵢ is single!
          have hr10 : σ.val (vR 1) = vR 0 := by rw [← h, σ.property]
          have hcyc_in : ∀ i : Fin 3, ∃ j : Fin 3, σ.val (vC i) = vC j := by
            intro i
            rcases haccσ (vC i) with hs | ha
            · exact ⟨i, hs⟩
            · fin_cases i
              · change σ.val (vC 0) ∈ conpPref φ hk (vC 0) at ha
                simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with (((((ha | ha) | ha) | ha) | ha) | ha) | ha
                · exact ⟨1, ha⟩
                · rcases (mem_cpAllE_iff φ k _).mp ha with ⟨c, hc⟩; exact absurd hc (hc0e c)
                · rcases mem_cpP0_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · exact ⟨2, ha⟩
                · rcases mem_cpP1_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · have := congrArg σ.val ha; rw [σ.property, hr10] at this; cases this
                · rcases mem_cpP2_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
              · change σ.val (vC 1) ∈ conpPref φ hk (vC 1) at ha
                simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
                · exact ⟨2, ha⟩
                · rcases mem_cpP0_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · exact ⟨0, ha⟩
                · rcases mem_cpP1_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · have := congrArg σ.val ha; rw [σ.property, hr10] at this; cases this
                · rcases mem_cpP2_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
              · change σ.val (vC 2) ∈ conpPref φ hk (vC 2) at ha
                simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
                · exact ⟨0, ha⟩
                · rcases mem_cpP0_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · exact ⟨1, ha⟩
                · rcases mem_cpP1_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
                · have := congrArg σ.val ha; rw [σ.property, hr10] at this; cases this
                · rcases mem_cpP2_pad ha with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
          have hsingle : ∃ i : Fin 3, σ.val (vC i) = vC i := by
            by_cases h0 : σ.val (vC 0) = vC 0
            · exact ⟨0, h0⟩
            · by_cases h1 : σ.val (vC 1) = vC 1
              · exact ⟨1, h1⟩
              · by_cases h2 : σ.val (vC 2) = vC 2
                · exact ⟨2, h2⟩
                · rcases hcyc_in 0 with ⟨j0, hj0⟩
                  rcases hcyc_in 1 with ⟨j1, hj1⟩
                  rcases hcyc_in 2 with ⟨j2, hj2⟩
                  have hj0' : j0 = 1 ∨ j0 = 2 := by
                    fin_cases j0
                    · exact absurd hj0 h0
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  rcases hj0' with rfl | rfl
                  · have h10 : σ.val (vC 1) = vC 0 := by rw [← hj0, σ.property]
                    fin_cases j2
                    · have := congrArg σ.val hj2; rw [σ.property] at this; change vC 2 = σ.val (vC 0) at this; rw [hj0] at this; cases this
                    · have := congrArg σ.val hj2; rw [σ.property] at this; change vC 2 = σ.val (vC 1) at this; rw [h10] at this; cases this
                    · exact absurd hj2 h2
                  · have h20 : σ.val (vC 2) = vC 0 := by rw [← hj0, σ.property]
                    fin_cases j1
                    · have := congrArg σ.val hj1; rw [σ.property] at this; change vC 1 = σ.val (vC 0) at this; rw [hj0] at this; cases this
                    · exact absurd hj1 h1
                    · have := congrArg σ.val hj1; rw [σ.property] at this; change vC 1 = σ.val (vC 2) at this; rw [h20] at this; cases this
          rcases hsingle with ⟨i, his⟩
          have hci_margin : (conpProfile φ hk).rank (vC i) (vR 1) + k ≤ (conpProfile φ hk).rank (vC i) (vC i) := by
            fin_cases i
            · exact cp_rank_add_k_le_self (hk := hk) (u := vC 0) (y := vR 1)
                (pre := [vC 1] ++ cpAllE φ k ++ cpP0 φ k ++ [vC 2] ++ cpP1 φ k ++ [vR 1])
                (by simp [conpPref, List.append_assoc]) (by simp)
            · exact cp_rank_add_k_le_self (hk := hk) (u := vC 1) (y := vR 1)
                (pre := [vC 2] ++ cpP0 φ k ++ [vC 0] ++ cpP1 φ k ++ [vR 1])
                (by simp [conpPref, List.append_assoc]) (by simp)
            · exact cp_rank_add_k_le_self (hk := hk) (u := vC 2) (y := vR 1)
                (pre := [vC 0] ++ cpP0 φ k ++ [vC 1] ++ cpP1 φ k ++ [vR 1])
                (by simp [conpPref, List.append_assoc]) (by simp)
          have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vR 1) (vC i) := by
            refine ⟨by change _ ∈ conpPref φ hk _; fin_cases i <;> simp [conpPref],
              by rw [hr10]; simp, ?_, ?_⟩
            · rw [hr10, rk_r1_r0]; have := rk_r1_cyc_le φ hk i; omega
            · rw [his]; exact hci_margin
          obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb
          let σ' := blockingMove σ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
          have hr0s' : σ'.val (vR 0) = vR 0 :=
            blockingMove_unmatch_left σ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 hr10 (by simp) (by simp)
          have hr23' : σ'.val (vR 2) = vR 3 := by
            rw [blockingMove_apply_other σ _ _ (by simp) (by simp) (by rw [hr10]; simp) (by rw [his]; simp), hr23]
          exact ⟨σ', Relation.ReflTransGen.single hstep, hacc', Or.inr ⟨hpads', hr0s', hr23'⟩⟩
        · have := congrArg σ.val h; rw [σ.property, hr23] at this; cases this
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · have := congrArg σ.val h; rw [σ.property, hr32] at this; cases this
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · -- σ r₀ = varLit v pol: fire {r₃, r₀}, then {r₀, r₂}, then {r₂, r₃} → VacuumReady!
          rcases (mem_cpAllTF_iff φ k _).mp h with ⟨v, pol, hv⟩
          have hb1 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vR 3) (vR 0) := by
            refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [hr32]; simp, ?_, ?_⟩
            · rw [hr32, rk_r3_r0, rk_r3_r2]; omega
            · rw [hv, rk_r0_r3]; have := rk_r0_tf_ge φ hk v pol; omega
          obtain ⟨hs1, ha1, hp1⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb1
          let σ1 := blockingMove σ ((conpGraph φ hk).ne_of_adj hb1.1) hb1.2.1
          have h1_r03 : σ1.val (vR 0) = vR 3 := blockingMove_apply_right σ _ _
          have h1_r2s : σ1.val (vR 2) = vR 2 :=
            blockingMove_unmatch_left σ ((conpGraph φ hk).ne_of_adj hb1.1) hb1.2.1 hr32 (by simp) (by simp)
          have hb2 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ1 (vR 0) (vR 2) := by
            refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [h1_r03]; simp, ?_, ?_⟩
            · rw [h1_r03, rk_r0_r2, rk_r0_r3]; omega
            · rw [h1_r2s]
              exact cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 0)
                (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
                (by simp [conpPref, List.append_assoc]) (by simp)
          obtain ⟨hs2, ha2, hp2⟩ := fire_nonpad ha1 hp1 (by simp) (by simp) hb2
          let σ2 := blockingMove σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1
          have h2_r20 : σ2.val (vR 2) = vR 0 := blockingMove_apply_right σ1 _ _
          have h2_r3s : σ2.val (vR 3) = vR 3 :=
            blockingMove_unmatch_left σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1 h1_r03 (by simp) (by simp)
          have hb3 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ2 (vR 2) (vR 3) := by
            refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [h2_r20]; simp, ?_, ?_⟩
            · rw [h2_r20, rk_r2_r3, rk_r2_r0]; omega
            · rw [h2_r3s]
              exact cp_rank_add_k_le_self (hk := hk) (u := vR 3) (y := vR 2)
                (pre := [vR 0] ++ cpP0 φ k ++ [vR 2] ++ cpP1 φ k)
                (by simp [conpPref, List.append_assoc]) (by simp)
          obtain ⟨hs3, ha3, hp3⟩ := fire_nonpad ha2 hp2 (by simp) (by simp) hb3
          let σ3 := blockingMove σ2 ((conpGraph φ hk).ne_of_adj hb3.1) hb3.2.1
          have h3_r0s : σ3.val (vR 0) = vR 0 :=
            blockingMove_unmatch_left σ2 ((conpGraph φ hk).ne_of_adj hb3.1) hb3.2.1 h2_r20 (by simp) (by simp)
          exact ⟨σ3, Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.single hs3)),
            ha3, Or.inr ⟨hp3, h3_r0s, blockingMove_apply_left σ2 _ _⟩⟩
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
  -- Helper B: from PadsStable ∧ μ r₃ = r₃ (single), fire {r₂, r₃} → h_r23.
  have h_r3s : ∀ {σ : Matching (CoNPV φ k)}, IsAcceptable (conpGraph φ hk) σ → PadsStable φ hk σ →
      σ.val (vR 3) = vR 3 →
      ∃ ν, KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ ν ∧
        IsAcceptable (conpGraph φ hk) ν ∧ (EscapedState φ hk ν ∨ VacuumReady φ hk ν) := by
    intro σ haccσ hpadsσ hr3s
    have hr2_ne : σ.val (vR 2) ≠ vR 3 := fun h => by
      have := congrArg σ.val h; rw [σ.property, hr3s] at this; cases this
    have hr2_ge : k + 1 ≤ (conpProfile φ hk).rank (vR 2) (σ.val (vR 2)) := by
      rcases haccσ (vR 2) with h | h
      · rw [h]; have := cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 3)
          (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
          (by simp [conpPref, List.append_assoc]) (by simp)
        rw [rk_r2_r3] at this; omega
      · change σ.val (vR 2) ∈ conpPref φ hk (vR 2) at h
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · exact absurd h hr2_ne
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · rw [h, rk_r2_r0]
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
        · rw [h, rk_r2_r1]; omega
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpadsσ (by simp) p)
    have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ (vR 2) (vR 3) := by
      refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], hr2_ne, ?_, ?_⟩
      · rw [rk_r2_r3]; omega
      · rw [hr3s]
        exact cp_rank_add_k_le_self (hk := hk) (u := vR 3) (y := vR 2)
          (pre := [vR 0] ++ cpP0 φ k ++ [vR 2] ++ cpP1 φ k)
          (by simp [conpPref, List.append_assoc]) (by simp)
    obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad haccσ hpadsσ (by simp) (by simp) hb
    obtain ⟨ν, hr, haccν, hres⟩ := h_r23 hacc' hpads' (blockingMove_apply_left σ _ _)
    exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hres⟩
  -- Case split on μ r₃ ∈ {r₀, r₂, r₃}.
  rcases hacc (vR 3) with h | h
  · exact h_r3s hacc hpads h
  · change μ.val (vR 3) ∈ conpPref φ hk (vR 3) at h
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((h | h) | h) | h) | h
    · -- μ r₃ = r₀: fire {r₀, r₂} to free r₃, then h_r3s!
      have hr03 : μ.val (vR 0) = vR 3 := by rw [← h, μ.property]
      have hr2_ge : 2 * k + 1 ≤ (conpProfile φ hk).rank (vR 2) (μ.val (vR 2)) := by
        rcases hacc (vR 2) with h2 | h2
        · rw [h2]; have := cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 1)
            (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
            (by simp [conpPref, List.append_assoc]) (by simp)
          rw [rk_r2_r1] at this; omega
        · change μ.val (vR 2) ∈ conpPref φ hk (vR 2) at h2
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with ((((h2 | h2) | h2) | h2) | h2) | h2
          · have := congrArg μ.val h2; rw [μ.property, h] at this; cases this
          · rcases mem_cpP0_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · have := congrArg μ.val h2; rw [μ.property, hr03] at this; cases this
          · rcases mem_cpP1_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
          · rw [h2, rk_r2_r1]
          · rcases mem_cpP2_pad h2 with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vR 0) (vR 2) := by
        refine ⟨by change _ ∈ conpPref φ hk _; simp [conpPref], by rw [hr03]; simp, ?_, ?_⟩
        · rw [hr03, rk_r0_r2, rk_r0_r3]; omega
        · rw [rk_r2_r0]; omega
      obtain ⟨hstep, hacc', hpads'⟩ := fire_nonpad hacc hpads (by simp) (by simp) hb
      have hr3s' : (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1).val (vR 3) = vR 3 :=
        blockingMove_unmatch_left μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 hr03 (by simp) (by simp)
      obtain ⟨ν, hr, haccν, hres⟩ := h_r3s hacc' hpads' hr3s'
      exact ⟨ν, Relation.ReflTransGen.head hstep hr, haccν, hres⟩
    · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · exact h_r23 hacc hpads (by rw [← h, μ.property])
    · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)
    · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads (by simp) p)

-- ============================================================================
-- Section 9. Stage 3 (`reset_lit` and `stage3_escape`)
-- ============================================================================

/-- 4-step reset of a literal vertex `u = varLit v pol` not matched to `vX v`:
returns to `VacuumReady`, makes `u` single, and leaves all vertices outside `{u, μ u}` unchanged. -/
private theorem reset_lit {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hvac : VacuumReady φ hk μ) (v : Fin φ.numVars) (pol : Bool)
    (hneX : μ.val (varLit v pol) ≠ vX v) :
    ∃ μ' : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ μ' ∧
      IsAcceptable (conpGraph φ hk) μ' ∧
      VacuumReady φ hk μ' ∧
      μ'.val (varLit v pol) = varLit v pol ∧
      (∀ z : CoNPV φ k, z ≠ varLit v pol → z ≠ μ.val (varLit v pol) → μ'.val z = μ.val z) := by
  let u : CoNPV φ k := varLit v pol
  have hu_np : ∀ p, u ≠ .pad p := by intro p; cases pol <;> simp [u, varLit]
  have hu_r0 : u ≠ vR 0 := by cases pol <;> simp [u, varLit]
  have hu_r2 : u ≠ vR 2 := by cases pol <;> simp [u, varLit]
  have hu_r3 : u ≠ vR 3 := by cases pol <;> simp [u, varLit]
  rcases hvac with ⟨hpads, hr0s, hr23⟩
  have hr32 : μ.val (vR 3) = vR 2 := by rw [← hr23, μ.property]
  by_cases hus : μ.val u = u
  · exact ⟨μ, Relation.ReflTransGen.refl, hacc, ⟨hpads, hr0s, hr23⟩, hus, fun _ _ _ => rfl⟩
  · -- μ u must be some vL c' a' occurring for (v, pol), at rank ≥ k + 2.
    have hadj : μ.val u ∈ conpPref φ hk u := (hacc u).resolve_left hus
    have hocc : ∃ c' a', μ.val u = vL c' a' ∧ φ.clauses[c'] a' = (v, pol) := by
      cases pol
      · change μ.val (vF v) ∈ conpPref φ hk (vF v) at hadj
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h | h) | h) | h) | h) | h
        · have := congrArg μ.val h; rw [μ.property, hr0s] at this; exact absurd this hu_r0
        · exact absurd h hneX
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
        · exact (mem_cpOccs_iff φ k v false _).mp h
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
      · change μ.val (vT v) ∈ conpPref φ hk (vT v) at hadj
        simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hadj
        rcases hadj with ((((h | h) | h) | h) | h) | h
        · have := congrArg μ.val h; rw [μ.property, hr0s] at this; exact absurd this hu_r0
        · exact absurd h hneX
        · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
        · exact (mem_cpOccs_iff φ k v true _).mp h
        · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
        · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hpads hu_np p)
    rcases hocc with ⟨c', a', hmuL, hca'⟩
    have hmu_r0 : μ.val u ≠ vR 0 := by rw [hmuL]; fin_cases a' <;> simp [vL]
    have hmu_r2 : μ.val u ≠ vR 2 := by rw [hmuL]; fin_cases a' <;> simp [vL]
    have hmu_r3 : μ.val u ≠ vR 3 := by rw [hmuL]; fin_cases a' <;> simp [vL]
    -- Step 1: fire {r₀, u}.
    have hb1 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (vR 0) u := by
      refine ⟨(by
          change u ∈ conpPref φ hk (vR 0)
          simp only [conpPref, List.mem_append]
          exact Or.inl (Or.inr ((mem_cpAllTF_iff φ k u).mpr ⟨v, pol, rfl⟩))),
        by rw [hr0s]; exact hu_r0.symm, ?_, ?_⟩
      · rw [hr0s]
        exact cp_rank_add_k_le_self (hk := hk) (u := vR 0) (y := u)
          (pre := [vR 1, vR 2] ++ cpP0 φ k ++ [vR 3] ++ cpP1 φ k ++ cpAllTF φ k)
          (by simp [conpPref, List.append_assoc])
          (List.mem_append_right _ ((mem_cpAllTF_iff φ k u).mpr ⟨v, pol, rfl⟩))
      · rw [hmuL, rk_varLit_r0]; have := rk_varLit_L_ge φ hk v pol c' a' hca'; dsimp only [u]; omega
    obtain ⟨hs1, ha1, hp1⟩ := fire_nonpad hacc hpads (by simp) hu_np hb1
    let σ1 := blockingMove μ ((conpGraph φ hk).ne_of_adj hb1.1) hb1.2.1
    have h1_r0u : σ1.val (vR 0) = u := blockingMove_apply_left μ _ _
    have h1_r32 : σ1.val (vR 3) = vR 2 := by
      rw [blockingMove_apply_other μ _ _ (by simp) hu_r3.symm (by rw [hr0s]; simp) hmu_r3.symm, hr32]
    -- Step 2: fire {r₃, r₀}.
    have hb2 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ1 (vR 3) (vR 0) := by
      refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref]), by rw [h1_r32]; simp, ?_, ?_⟩
      · rw [h1_r32, rk_r3_r0, rk_r3_r2]; omega
      · rw [h1_r0u, rk_r0_r3]; have := rk_r0_tf_ge φ hk v pol; dsimp only [u]; omega
    obtain ⟨hs2, ha2, hp2⟩ := fire_nonpad ha1 hp1 (by simp) (by simp) hb2
    let σ2 := blockingMove σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1
    have h2_r03 : σ2.val (vR 0) = vR 3 := blockingMove_apply_right σ1 _ _
    have h2_r2s : σ2.val (vR 2) = vR 2 :=
      blockingMove_unmatch_left σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1 h1_r32 (by simp) (by simp)
    have h2_us : σ2.val u = u :=
      blockingMove_unmatch_right σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1 h1_r0u hu_r3 hu_r0
    -- Step 3: fire {r₀, r₂}.
    have hb3 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ2 (vR 0) (vR 2) := by
      refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref]), by rw [h2_r03]; simp, ?_, ?_⟩
      · rw [h2_r03, rk_r0_r2, rk_r0_r3]; omega
      · rw [h2_r2s]
        exact cp_rank_add_k_le_self (hk := hk) (u := vR 2) (y := vR 0)
          (pre := [vR 3] ++ cpP0 φ k ++ [vR 0] ++ cpP1 φ k ++ [vR 1])
          (by simp [conpPref, List.append_assoc]) (by simp)
    obtain ⟨hs3, ha3, hp3⟩ := fire_nonpad ha2 hp2 (by simp) (by simp) hb3
    let σ3 := blockingMove σ2 ((conpGraph φ hk).ne_of_adj hb3.1) hb3.2.1
    have h3_r20 : σ3.val (vR 2) = vR 0 := blockingMove_apply_right σ2 _ _
    have h3_r3s : σ3.val (vR 3) = vR 3 :=
      blockingMove_unmatch_left σ2 ((conpGraph φ hk).ne_of_adj hb3.1) hb3.2.1 h2_r03 (by simp) (by simp)
    have h3_us : σ3.val u = u := by
      rw [blockingMove_apply_other σ2 _ _ hu_r0 hu_r2 (by rw [h2_r03]; exact hu_r3) (by rw [h2_r2s]; exact hu_r2), h2_us]
    -- Step 4: fire {r₂, r₃}.
    have hb4 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ3 (vR 2) (vR 3) := by
      refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref]), by rw [h3_r20]; simp, ?_, ?_⟩
      · rw [h3_r20, rk_r2_r3, rk_r2_r0]; omega
      · rw [h3_r3s]
        exact cp_rank_add_k_le_self (hk := hk) (u := vR 3) (y := vR 2)
          (pre := [vR 0] ++ cpP0 φ k ++ [vR 2] ++ cpP1 φ k)
          (by simp [conpPref, List.append_assoc]) (by simp)
    obtain ⟨hs4, ha4, hp4⟩ := fire_nonpad ha3 hp3 (by simp) (by simp) hb4
    let σ4 := blockingMove σ3 ((conpGraph φ hk).ne_of_adj hb4.1) hb4.2.1
    have h4_r23 : σ4.val (vR 2) = vR 3 := blockingMove_apply_left σ3 _ _
    have h4_r32 : σ4.val (vR 3) = vR 2 := blockingMove_apply_right σ3 _ _
    have h4_r0s : σ4.val (vR 0) = vR 0 :=
      blockingMove_unmatch_left σ3 ((conpGraph φ hk).ne_of_adj hb4.1) hb4.2.1 h3_r20 (by simp) (by simp)
    have h4_us : σ4.val u = u := by
      rw [blockingMove_apply_other σ3 _ _ hu_r2 hu_r3 (by rw [h3_r20]; exact hu_r0) (by rw [h3_r3s]; exact hu_r3), h3_us]
    refine ⟨σ4,
      Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2
        (Relation.ReflTransGen.head hs3 (Relation.ReflTransGen.single hs4))),
      ha4, ⟨hp4, h4_r0s, h4_r23⟩, h4_us, ?_⟩
    intro z hzu hzmu
    by_cases hz0 : z = vR 0
    · rw [hz0, h4_r0s, hr0s]
    · by_cases hz2 : z = vR 2
      · rw [hz2, h4_r23, hr23]
      · by_cases hz3 : z = vR 3
        · rw [hz3, h4_r32, hr32]
        · have h4z : σ4.val z = σ3.val z :=
            blockingMove_apply_other σ3 _ _ hz2 hz3 (by rw [h3_r20]; exact hz0) (by rw [h3_r3s]; exact hz3)
          have h3z : σ3.val z = σ2.val z :=
            blockingMove_apply_other σ2 _ _ hz0 hz2 (by rw [h2_r03]; exact hz3) (by rw [h2_r2s]; exact hz2)
          have h2z : σ2.val z = σ1.val z :=
            blockingMove_apply_other σ1 _ _ hz3 hz0 (by rw [h1_r32]; exact hz2) (by rw [h1_r0u]; exact hzu)
          have h1z : σ1.val z = μ.val z :=
            blockingMove_apply_other μ _ _ hz0 hzu (by rw [hr0s]; exact hz0) hzmu
          rw [h4z, h3z, h2z, h1z]

/-- Stage 3: from `VacuumReady` and `¬ φ.Satisfiable`, unlock a falsified clause and reach `EscapedState`. -/
private theorem stage3_escape {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    (hunsat : ¬ φ.Satisfiable)
    {μ : Matching (CoNPV φ k)} (hacc : IsAcceptable (conpGraph φ hk) μ)
    (hvac : VacuumReady φ hk μ) :
    ∃ ν : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ ν ∧
      IsAcceptable (conpGraph φ hk) ν ∧
      EscapedState φ hk ν := by
  classical
  let α : Fin φ.numVars → Bool := fun v => decide (μ.val (vX v) = vT v)
  have hnot_sat : ¬ ∀ c : Fin φ.clauses.length, ∃ a : Fin 3, α (φ.clauses[c] a).1 = (φ.clauses[c] a).2 :=
    fun h => hunsat ⟨α, h⟩
  push_neg at hnot_sat
  rcases hnot_sat with ⟨c, hc_false⟩
  have hnoX_of_x : ∀ (σ : Matching (CoNPV φ k)),
      (∀ v : Fin φ.numVars, σ.val (vX v) = μ.val (vX v)) →
      ∀ a : Fin 3, σ.val (clLitV c a) ≠ vX (φ.clauses[c] a).1 := by
    intro σ hxeq a heq
    have hxv : σ.val (vX (φ.clauses[c] a).1) = clLitV c a := by rw [← heq, σ.property]
    rw [hxeq] at hxv
    have hne := hc_false a
    unfold clLitV varLit at hxv
    cases hpol : (φ.clauses[c] a).2
    · rw [hpol] at hxv hne; simp only [Bool.false_eq_true, ↓reduceIte] at hxv
      have hα : α (φ.clauses[c] a).1 = false := by
        simp only [α, decide_eq_false_iff_not]; rw [hxv]; simp
      exact hne hα
    · rw [hpol] at hxv hne; simp only [↓reduceIte] at hxv
      have hα : α (φ.clauses[c] a).1 = true := by simp only [α, decide_eq_true_eq]; exact hxv
      exact hne hα
  -- Helper: given VacuumReady σ with σ (clParV c a) = vL c a and vX unchanged, free clParV c a!
  have hfree_par : ∀ {σ : Matching (CoNPV φ k)} (a : Fin 3),
      IsAcceptable (conpGraph φ hk) σ → VacuumReady φ hk σ →
      (∀ v, σ.val (vX v) = μ.val (vX v)) →
      σ.val (clParV c a) = vL c a →
      ∃ σ' : Matching (CoNPV φ k),
        KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ σ' ∧
        IsAcceptable (conpGraph φ hk) σ' ∧
        VacuumReady φ hk σ' ∧
        (∀ v, σ'.val (vX v) = μ.val (vX v)) ∧
        σ'.val (clParV c a) = clParV c a ∧
        (∀ z : CoNPV φ k, z = vE c ∨ z = vD c ∨ (a ≠ 2 ∧ (z = vD1 c ∨ z = vD2 c)) → σ'.val z = σ.val z) := by
    intro σ a haccσ hvacσ hxeq hparL
    let v := (φ.clauses[c] a).1
    let pol := (φ.clauses[c] a).2
    have hu_eq : (clLitV c a : CoNPV φ k) = varLit v pol := rfl
    have hnoX : σ.val (varLit v pol) ≠ vX v := hnoX_of_x σ hxeq a
    obtain ⟨σ1, hr1, ha1, hv1, hu1s, h1keep⟩ := reset_lit hk haccσ hvacσ v pol hnoX
    have hmu_ne_par : σ.val (varLit v pol) ≠ clParV c a := fun h => by
      have := congrArg σ.val h; rw [σ.property, hparL] at this
      unfold varLit at this; split_ifs at this
    have hmu_ne_L : σ.val (varLit v pol) ≠ vL c a := fun h => by
      have := congrArg σ.val h; rw [σ.property] at this
      have hLpar : σ.val (vL c a) = clParV c a := by rw [← hparL, σ.property]
      rw [hLpar] at this; unfold varLit at this; split_ifs at this <;> (fin_cases a <;> simp [clParV] at this)
    have hmu_cases : σ.val (varLit v pol) = varLit v pol ∨ ∃ c' a', σ.val (varLit v pol) = vL c' a' := by
      rcases haccσ (varLit v pol) with hs | ha
      · exact Or.inl hs
      · cases hpol : pol
        · simp only [varLit, hpol, Bool.false_eq_true, ↓reduceIte] at ha; change σ.val (vF v) ∈ conpPref φ hk (vF v) at ha
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((((h | h) | h) | h) | h) | h
          · have := congrArg σ.val h; rw [σ.property, hvacσ.2.1] at this; cases this
          · exact absurd (by simpa [varLit, hpol] using h) hnoX
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
          · rcases (mem_cpOccs_iff φ k v false _).mp h with ⟨c', a', hc', _⟩; exact Or.inr ⟨c', a', by simpa [varLit, hpol] using hc'⟩
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
        · simp only [varLit, hpol, ↓reduceIte] at ha; change σ.val (vT v) ∈ conpPref φ hk (vT v) at ha
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ((((h | h) | h) | h) | h) | h
          · have := congrArg σ.val h; rw [σ.property, hvacσ.2.1] at this; cases this
          · exact absurd (by simpa [varLit, hpol] using h) hnoX
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
          · rcases (mem_cpOccs_iff φ k v true _).mp h with ⟨c', a', hc', _⟩; exact Or.inr ⟨c', a', by simpa [varLit, hpol] using hc'⟩
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvacσ.1 (by simp) p)
    have hmu_ne_x : ∀ w, vX w ≠ σ.val (varLit v pol) := fun w h => by
      rcases hmu_cases with h1 | ⟨c', a', h1⟩
      · rw [h1] at h; unfold varLit at h; split_ifs at h <;> cases h
      · rw [h1] at h; fin_cases a' <;> cases h
    have hmu_ne_cls : ∀ t : Fin 5, CoNPV.cls c ⟨t.1, by omega⟩ ≠ σ.val (varLit v pol) := fun t h => by
      rcases hmu_cases with h1 | ⟨c', a', h1⟩
      · rw [h1] at h; unfold varLit at h; split_ifs at h
      · rw [h1] at h; fin_cases a' <;> fin_cases t <;> simp [vL] at h
    have h1_Lpar : σ1.val (vL c a) = clParV c a := by
      have hne1 : (vL c a : CoNPV φ k) ≠ varLit v pol := by unfold varLit; split_ifs <;> (fin_cases a <;> simp [vL])
      rw [h1keep (vL c a) hne1 hmu_ne_L.symm, ← hparL, σ.property]
    -- Step 2: fire {clLitV c a, vL c a}.
    have hadj_uL : (conpGraph φ hk).Adj (varLit v pol) (vL c a) := by
      change vL c a ∈ conpPref φ hk (varLit v pol)
      cases hpol : pol
      · simp only [varLit, Bool.false_eq_true, ↓reduceIte, conpPref, List.mem_append]
        exact Or.inl (Or.inl (Or.inr ((mem_cpOccs_iff φ k v false _).mpr ⟨c, a, rfl, Prod.ext rfl hpol⟩)))
      · simp only [varLit, ↓reduceIte, conpPref, List.mem_append]
        exact Or.inl (Or.inl (Or.inr ((mem_cpOccs_iff φ k v true _).mpr ⟨c, a, rfl, Prod.ext rfl hpol⟩)))
    have hb2 : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ1 (varLit v pol) (vL c a) := by
      refine ⟨hadj_uL, by rw [hu1s]; cases pol <;> fin_cases a <;> simp [varLit, vL], ?_, ?_⟩
      · rw [hu1s]
        cases hpol : pol
        · exact cp_rank_add_k_le_self (hk := hk) (u := vF v) (y := vL c a)
            (pre := [vR 0, vX v] ++ cpP0 φ k ++ cpOccs φ k v false ++ cpP1 φ k)
            (by simp [conpPref, List.append_assoc])
            (List.mem_append_left _ (List.mem_append_right _ ((mem_cpOccs_iff φ k v false _).mpr ⟨c, a, rfl, Prod.ext rfl hpol⟩)))
        · exact cp_rank_add_k_le_self (hk := hk) (u := vT v) (y := vL c a)
            (pre := [vR 0, vX v] ++ cpP0 φ k ++ cpOccs φ k v true ++ cpP1 φ k)
            (by simp [conpPref, List.append_assoc])
            (List.mem_append_left _ (List.mem_append_right _ ((mem_cpOccs_iff φ k v true _).mpr ⟨c, a, rfl, Prod.ext rfl hpol⟩)))
      · rw [h1_Lpar, ← hu_eq, rk_L_lit, rk_L_par]; omega
    obtain ⟨hs2, ha2, hp2⟩ := fire_nonpad ha1 hv1.1 (by intro p; cases pol <;> simp [varLit])
      (by intro p; fin_cases a <;> simp [vL]) hb2
    let σ2 := blockingMove σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1
    have h2_pars : σ2.val (clParV c a) = clParV c a :=
      blockingMove_unmatch_right σ1 ((conpGraph φ hk).ne_of_adj hb2.1) hb2.2.1 h1_Lpar
        (by cases pol <;> fin_cases a <;> simp [varLit, clParV])
        (by fin_cases a <;> simp [clParV, vL])
    have h2_keep_other : ∀ z, z ≠ varLit v pol → z ≠ vL c a → z ≠ clParV c a → σ2.val z = σ1.val z := by
      intro z hz1 hz2 hz3
      exact blockingMove_apply_other σ1 _ _ hz1 hz2 (by rw [hu1s]; exact hz1) (by rw [h1_Lpar]; exact hz3)
    have h2_r0 : σ2.val (vR 0) = vR 0 := by
      rw [h2_keep_other (vR 0) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
        (by fin_cases a <;> simp [clParV]), hv1.2.1]
    have h2_r2 : σ2.val (vR 2) = vR 3 := by
      rw [h2_keep_other (vR 2) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
        (by fin_cases a <;> simp [clParV]), hv1.2.2]
    refine ⟨σ2, Relation.ReflTransGen.tail hr1 hs2, ha2, ⟨hp2, h2_r0, h2_r2⟩, ?_, h2_pars, ?_⟩
    · intro w
      rw [h2_keep_other (vX w) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
        (by fin_cases a <;> simp [clParV]),
        h1keep (vX w) (by cases pol <;> simp [varLit]) (hmu_ne_x w), hxeq w]
    · intro z hz
      rcases hz with rfl | rfl | ⟨ha2ne, rfl | rfl⟩
      · rw [h2_keep_other (vE c) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
          (by fin_cases a <;> simp [clParV]),
          h1keep (vE c) (by cases pol <;> simp [varLit]) (hmu_ne_cls 0)]
      · rw [h2_keep_other (vD c) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
          (by fin_cases a <;> simp [clParV]),
          h1keep (vD c) (by cases pol <;> simp [varLit]) (hmu_ne_cls 1)]
      · have hne_par : (vD1 c : CoNPV φ k) ≠ clParV c a := by
          fin_cases a
          · simp [clParV]
          · simp [clParV]
          · exact absurd rfl ha2ne
        rw [h2_keep_other (vD1 c) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL]) hne_par,
          h1keep (vD1 c) (by cases pol <;> simp [varLit]) (hmu_ne_cls 2)]
      · rw [h2_keep_other (vD2 c) (by cases pol <;> simp [varLit]) (by fin_cases a <;> simp [vL])
          (by fin_cases a <;> simp [clParV]),
          h1keep (vD2 c) (by cases pol <;> simp [varLit]) (hmu_ne_cls 3)]
  -- Step 1: check μ (vE c) ∈ {vE c, vC 0, vD c}.
  rcases hacc (vE c) with hes | hea
  · exact escape_of_e_single hk hacc hvac.1 hes
  · change μ.val (vE c) ∈ conpPref φ hk (vE c) at hea
    simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hea
    rcases hea with (hec0 | hed) | hpad
    · exact finish_escape hk hacc hvac.1 (by rw [← hec0, μ.property])
    · -- Step 2: μ (vE c) = vD c; reach σ1 with σ1 (vD3 c) ∉ {vL c 0, vL c 1}.
      have hstep2 : ∃ σ1 : Matching (CoNPV φ k),
          KReachable (conpGraph φ hk) (conpProfile φ hk).rank k μ σ1 ∧
          IsAcceptable (conpGraph φ hk) σ1 ∧
          VacuumReady φ hk σ1 ∧
          (∀ v, σ1.val (vX v) = μ.val (vX v)) ∧
          σ1.val (vE c) = vD c ∧
          (σ1.val (vD3 c) = vD3 c ∨ σ1.val (vD3 c) = vD2 c) := by
        rcases hacc (vD3 c) with h3s | h3a
        · exact ⟨μ, Relation.ReflTransGen.refl, hacc, hvac, fun _ => rfl, hed, Or.inl h3s⟩
        · change μ.val (vD3 c) ∈ conpPref φ hk (vD3 c) at h3a
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h3a
          rcases h3a with ((((h | h) | h) | h) | h) | h
          · obtain ⟨σ1, hr1, ha1, hv1, hx1, h3s, hkeep⟩ := hfree_par 0 hacc hvac (fun _ => rfl) h
            exact ⟨σ1, hr1, ha1, hv1, hx1, by rw [hkeep _ (Or.inl rfl), hed], Or.inl h3s⟩
          · obtain ⟨σ1, hr1, ha1, hv1, hx1, h3s, hkeep⟩ := hfree_par 1 hacc hvac (fun _ => rfl) h
            exact ⟨σ1, hr1, ha1, hv1, hx1, by rw [hkeep _ (Or.inl rfl), hed], Or.inl h3s⟩
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvac.1 (by simp) p)
          · exact ⟨μ, Relation.ReflTransGen.refl, hacc, hvac, fun _ => rfl, hed, Or.inr h⟩
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvac.1 (by simp) p)
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hvac.1 (by simp) p)
      rcases hstep2 with ⟨σ1, hr1, ha1, hv1, hx1, h1ed, h1d3⟩
      -- Step 3: reach σ2 with σ2 (vE c) = vD c and σ2 (vD1 c) = vD1 c.
      have hstep3 : ∃ σ2 : Matching (CoNPV φ k),
          KReachable (conpGraph φ hk) (conpProfile φ hk).rank k σ1 σ2 ∧
          IsAcceptable (conpGraph φ hk) σ2 ∧
          PadsStable φ hk σ2 ∧
          σ2.val (vE c) = vD c ∧
          σ2.val (vD1 c) = vD1 c := by
        rcases ha1 (vD1 c) with h1s | h1a
        · exact ⟨σ1, Relation.ReflTransGen.refl, ha1, hv1.1, h1ed, h1s⟩
        · change σ1.val (vD1 c) ∈ conpPref φ hk (vD1 c) at h1a
          simp only [conpPref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1a
          rcases h1a with ((((h | h) | h) | h) | h) | h
          · obtain ⟨σ2, hr2, ha2, hv2, _, h1s, hkeep⟩ := hfree_par 2 ha1 hv1 hx1 h
            exact ⟨σ2, hr2, ha2, hv2.1, by rw [hkeep _ (Or.inl rfl), h1ed], h1s⟩
          · -- σ1 (vD1 c) = vD2 c: hence σ1 (vD3 c) = vD3 c; fire {vD3 c, vD2 c} to free vD1 c!
            have h21 : σ1.val (vD2 c) = vD1 c := by rw [← h, σ1.property]
            have h3s : σ1.val (vD3 c) = vD3 c := h1d3.resolve_right fun h32 => by
              have := congrArg σ1.val h32; rw [σ1.property, h21] at this; cases this
            have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ1 (vD3 c) (vD2 c) := by
              refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref]), by rw [h3s]; simp, ?_, ?_⟩
              · rw [h3s]
                exact cp_rank_add_k_le_self (hk := hk) (u := vD3 c) (y := vD2 c)
                  (pre := [vL c 0, vL c 1] ++ cpP0 φ k ++ [vD2 c] ++ cpP1 φ k)
                  (by simp [conpPref, List.append_assoc]) (by simp)
              · rw [h21, rk_d2_d3, rk_d2_d1]; omega
            obtain ⟨hs, ha2, hp2⟩ := fire_nonpad ha1 hv1.1 (by simp) (by simp) hb
            let σ2 := blockingMove σ1 ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
            have h2d1s : σ2.val (vD1 c) = vD1 c :=
              blockingMove_unmatch_right σ1 ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 h21 (by simp) (by simp)
            have h2ed : σ2.val (vE c) = vD c := by
              rw [blockingMove_apply_other σ1 _ _ (by simp) (by simp) (by rw [h3s]; simp) (by rw [h21]; simp), h1ed]
            exact ⟨σ2, Relation.ReflTransGen.single hs, ha2, hp2, h2ed, h2d1s⟩
          · rcases mem_cpP0_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hv1.1 (by simp) p)
          · have := congrArg σ1.val h; rw [σ1.property] at this
            have hde : σ1.val (vD c) = vE c := by rw [← h1ed, σ1.property]
            rw [hde] at this; cases this
          · rcases mem_cpP1_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hv1.1 (by simp) p)
          · rcases mem_cpP2_pad h with ⟨p, hp⟩; exact absurd hp (padsStable_val_ne_pad hv1.1 (by simp) p)
      rcases hstep3 with ⟨σ2, hr2, ha2, hp2, h2ed, h2d1s⟩
      -- Step 4: fire {vD c, vD1 c} to free vE c, then escape_of_e_single!
      have h2de : σ2.val (vD c) = vE c := by rw [← h2ed, σ2.property]
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k σ2 (vD c) (vD1 c) := by
        refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref]), by rw [h2de]; simp, ?_, ?_⟩
        · rw [h2de, rk_d_d1, rk_d_e]; omega
        · rw [h2d1s]
          exact cp_rank_add_k_le_self (hk := hk) (u := vD1 c) (y := vD c)
            (pre := [vL c 2, vD2 c] ++ cpP0 φ k ++ [vD c] ++ cpP1 φ k)
            (by simp [conpPref, List.append_assoc]) (by simp)
      obtain ⟨hs3, ha3, hp3⟩ := fire_nonpad ha2 hp2 (by simp) (by simp) hb
      let σ3 := blockingMove σ2 ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
      have h3es : σ3.val (vE c) = vE c :=
        blockingMove_unmatch_left σ2 ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1 h2de (by simp) (by simp)
      obtain ⟨ν, hr4, haν, hesc⟩ := escape_of_e_single hk ha3 hp3 h3es
      exact ⟨ν, (hr1.trans hr2).trans (Relation.ReflTransGen.head hs3 hr4), haν, hesc⟩
    · rcases (mem_cpPads_iff φ k _).mp hpad with ⟨p, hp⟩
      exact absurd hp (padsStable_val_ne_pad hvac.1 (by simp) p)

-- ============================================================================
-- Section 10. Main Equivalences and Empty-Start Convergence
-- ============================================================================

/-- Direction 2: if `φ` is unsatisfiable, every acceptable matching reaches a `k`-stable matching. -/
theorem weakConverges_of_not_sat {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    WeakConverges (conpGraph φ hk) (conpProfile φ hk).rank k := by
  intro μ₀ hacc₀
  obtain ⟨μ₁, hr1, ha1, hp1⟩ := stage1_pads hk hacc₀
  obtain ⟨μ₂, hr2, ha2, h2⟩ := stage2_wake hk ha1 hp1
  rcases h2 with hesc | hvac
  · obtain ⟨ν, hr4, hst⟩ := stage4_bipartite hk ha2 hesc
    exact ⟨ν, (hr1.trans hr2).trans hr4, hst⟩
  · obtain ⟨μ₃, hr3, ha3, hesc⟩ := stage3_escape hk hunsat ha2 hvac
    obtain ⟨ν, hr4, hst⟩ := stage4_bipartite hk ha3 hesc
    exact ⟨ν, ((hr1.trans hr2).trans hr3).trans hr4, hst⟩

/-- Helper: from `emptyMatching`, pairing all pad-mates in `2k - 1` steps reaches `PadsStable`
while keeping every non-pad single. -/
private theorem empty_reaches_padsMate {φ : Formula} {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ : Matching (CoNPV φ k),
      KReachable (conpGraph φ hk) (conpProfile φ hk).rank k (emptyMatching (CoNPV φ k)) μ ∧
      IsAcceptable (conpGraph φ hk) μ ∧
      PadsStable φ hk μ ∧
      ∀ x : CoNPV φ k, (∀ p : PadV k, x ≠ .pad p) → μ.val x = x := by
  have hbuild : ∀ n : ℕ, n ≤ 2 * k - 1 →
      ∃ μ : Matching (CoNPV φ k),
        KReachable (conpGraph φ hk) (conpProfile φ hk).rank k (emptyMatching (CoNPV φ k)) μ ∧
        IsAcceptable (conpGraph φ hk) μ ∧
        (∀ p : PadV k, p.1.1 < n → μ.val (.pad p) = .pad (padMate p)) ∧
        (∀ p : PadV k, n ≤ p.1.1 → μ.val (.pad p) = .pad p) ∧
        (∀ x : CoNPV φ k, (∀ p : PadV k, x ≠ .pad p) → μ.val x = x) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨emptyMatching _, Relation.ReflTransGen.refl, fun _ => Or.inl rfl,
        fun _ h => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨μ, hr, ha, hlt, hge, hnp⟩ := ih (by omega)
      let p0 : PadV k := (⟨n, by omega⟩, false)
      let p1 : PadV k := padMate p0
      have hp0s : μ.val (.pad p0) = .pad p0 := hge p0 (le_refl n)
      have hp1s : μ.val (.pad p1) = .pad p1 := hge p1 (le_refl n)
      have hb : IsKBlockingPair (conpGraph φ hk) (conpProfile φ hk).rank k μ (.pad p0) (.pad p1) := by
        refine ⟨(by change _ ∈ conpPref φ hk _; simp [conpPref, cpPadOnly, p1]),
          by rw [hp0s]; intro h; exact padMate_ne p0 (CoNPV.pad.inj h).symm, ?_, ?_⟩
        · rw [hp0s, cp_rank_pad_mate]; have := cp_rank_pad_self_gt φ hk p0; omega
        · rw [hp1s]
          have hm : (conpProfile φ hk).rank (.pad p1) (.pad p0) = 1 := by
            simpa [p1, padMate_padMate] using cp_rank_pad_mate φ hk p1
          rw [hm]; have := cp_rank_pad_self_gt φ hk p1; omega
      have hstep : KBlockingStep (conpGraph φ hk) (conpProfile φ hk).rank k μ
          (blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1) := ⟨ha, .pad p0, .pad p1, hb, rfl⟩
      let μ' := blockingMove μ ((conpGraph φ hk).ne_of_adj hb.1) hb.2.1
      refine ⟨μ', Relation.ReflTransGen.tail hr hstep, hstep.isAcceptable_right, ?_, ?_, ?_⟩
      · intro p hp
        by_cases hpn : p.1.1 = n
        · cases hb2 : p.2
          · have heq : p = p0 := Prod.ext (Fin.ext hpn) hb2
            rw [heq]; exact blockingMove_apply_left μ _ _
          · have heq : p = p1 := Prod.ext (Fin.ext hpn) (by simp [p1, padMate, p0, hb2])
            rw [heq]; simpa [p1, padMate_padMate] using blockingMove_apply_right μ _ _
        · have hne0 : (.pad p : CoNPV φ k) ≠ .pad p0 := fun h => hpn (congrArg (fun q : PadV k => q.1.1) (CoNPV.pad.inj h))
          have hne1 : (.pad p : CoNPV φ k) ≠ .pad p1 := fun h => hpn (congrArg (fun q : PadV k => q.1.1) (CoNPV.pad.inj h))
          rw [blockingMove_apply_other μ _ _ hne0 hne1 (by rw [hp0s]; exact hne0) (by rw [hp1s]; exact hne1)]
          exact hlt p (by omega)
      · intro p hp
        have hne0 : (.pad p : CoNPV φ k) ≠ .pad p0 := fun h => by
          have := congrArg (fun q : PadV k => q.1.1) (CoNPV.pad.inj h); dsimp [p0] at this; omega
        have hne1 : (.pad p : CoNPV φ k) ≠ .pad p1 := fun h => by
          have := congrArg (fun q : PadV k => q.1.1) (CoNPV.pad.inj h); dsimp [p1, padMate, p0] at this; omega
        rw [blockingMove_apply_other μ _ _ hne0 hne1 (by rw [hp0s]; exact hne0) (by rw [hp1s]; exact hne1)]
        exact hge p (by omega)
      · intro x hx
        rw [blockingMove_apply_other μ _ _ (hx p0) (hx p1) (by rw [hp0s]; exact hx p0) (by rw [hp1s]; exact hx p1)]
        exact hnp x hx
  obtain ⟨μ, hr, ha, hall, _, hnp⟩ := hbuild (2 * k - 1) (le_refl _)
  refine ⟨μ, hr, ha, ⟨fun p => ⟨padMate p, padMate_ne p, hall p p.1.2⟩, fun p q hb => ?_⟩, hnp⟩
  have h1 := hb.2.2.1
  have hpos := conpProfile_rank_pos φ hk hb.1
  rw [hall p p.1.2, cp_rank_pad_mate] at h1
  omega

/-- Normalized acceptability graph (`normFormula φ` has at least one clause). -/
abbrev conpNormGraph (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (CoNPV (normFormula φ) k) :=
  conpGraph (normFormula φ) hk

/-- Normalized strict preference profile on `conpNormGraph φ hk`. -/
abbrev conpNormProfile (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (conpNormGraph φ hk) :=
  conpProfile (normFormula φ) hk

/-- Empty-start weak `k`-convergence always holds for `conpNormProfile φ hk` (`k ≥ 1`). -/
theorem weakConvergesFromEmpty_conp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (conpNormGraph φ hk) (conpNormProfile φ hk).rank k := by
  obtain ⟨μ₁, hr1, ha1, hp1, hnp1⟩ := empty_reaches_padsMate (φ := normFormula φ) hk
  let c0 : Fin (normFormula φ).clauses.length := ⟨0, normFormula_clauses_pos φ⟩
  have hes : μ₁.val (vE c0) = vE c0 := hnp1 (vE c0) (by simp)
  obtain ⟨μ₂, hr2, ha2, hesc⟩ := escape_of_e_single hk ha1 hp1 hes
  obtain ⟨ν, hr3, hst⟩ := stage4_bipartite hk ha2 hesc
  exact ⟨ν, (hr1.trans hr2).trans hr3, hst⟩

/-- A `k`-stable matching always exists for `conpNormProfile φ hk` (`k ≥ 1`). -/
theorem exists_isKStable_conp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ : Matching (CoNPV (normFormula φ) k),
      IsKStable (conpNormGraph φ hk) (conpNormProfile φ hk).rank k μ := by
  obtain ⟨ν, _, hst⟩ := weakConvergesFromEmpty_conp φ hk
  exact ⟨ν, hst⟩

/-- Single-instance all-start weak `k`-convergence equivalence (`k ≥ 2`):
`WeakConverges` holds if and only if `φ` is unsatisfiable, while `WeakConvergesFromEmpty`
and existence of a `k`-stable matching always hold. -/
theorem weakConverges_conp_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (conpNormGraph φ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (conpNormProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      ¬ φ.Satisfiable := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  constructor
  · intro hwc hsat
    have hsat' : (normFormula φ).Satisfiable := (normFormula_satisfiable φ).mpr hsat
    exact not_weakConverges_of_sat (normFormula φ) hk hsat' hwc
  · intro hunsat
    have hunsat' : ¬ (normFormula φ).Satisfiable := fun h => hunsat ((normFormula_satisfiable φ).mp h)
    exact weakConverges_of_not_sat hk1 hunsat'

/-- Specialization at `k = 2`. -/
theorem weakConverges_conp_2_iff (φ : Formula) :
    WeakConverges (conpNormGraph φ (by decide : 1 ≤ 2))
      (conpNormProfile φ (by decide : 1 ≤ 2)).rank 2 ↔
      ¬ φ.Satisfiable :=
  weakConverges_conp_iff φ (le_refl 2)

/-- Summary existential theorem: for every `k ≥ 2` and 3-CNF `φ`, there is a finite strict profile
on at most `3n + 8m + 4k + 16` vertices that always converges weakly from the empty matching
(hence always admits a `k`-stable matching) and converges weakly from every acceptable start
if and only if `φ` is unsatisfiable. -/
theorem exists_profile_weakConverges_iff_not_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ 3 * φ.numVars + 8 * φ.clauses.length + 4 * k + 16 ∧
      WeakConvergesFromEmpty G p.rank k ∧
      (∃ μ : Matching V, IsKStable G p.rank k μ) ∧
      (WeakConverges G p.rank k ↔ ¬ φ.Satisfiable) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  exact ⟨CoNPV (normFormula φ) k, inferInstance, inferInstance,
    conpNormGraph φ hk1, conpGraphDecidable (normFormula φ) hk1, conpNormProfile φ hk1,
    card_CoNPV_norm_le φ hk1,
    weakConvergesFromEmpty_conp φ hk1,
    exists_isKStable_conp φ hk1,
    weakConverges_conp_iff φ hk⟩

end Roommates.Convergence.WeakProfileCoNP
