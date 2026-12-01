import RoommatesGraph.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Bounded-Degree NP-Completeness of `k`-Stable Matching (`Δ ≤ 3k + 2`, Fixed `k ≥ 2`)

For every integer `k ≥ 2`, we give an explicit linear-size reduction from 3-SAT (`Formula.Satisfiable`)
to the existence of a `k`-stable matching on an incomplete acceptability graph `graphBdd φ _`
with strict preference profile `profileBdd φ _ : GraphProfile (graphBdd φ _)` such that:
1. Exact vertex count (`card_VBdd_eq`):
   `Fintype.card (VBdd φ k) = (4 * k - 1) * (4 * φ.numVars + 12 * φ.clauses.length)`.
2. Uniform maximum-degree bound (`graphBdd_degree_le`):
   `∀ x : VBdd φ k, (graphBdd φ hk).degree x ≤ 3 * k + 2` (and `≤ 8` at `k = 2`).
3. Equivalence (`exists_isKStable_bounded_iff` and `exists_is2Stable_bounded_iff`):
   `(∃ μ : Matching (VBdd φ k), IsKStable (graphBdd φ _) (profileBdd φ _).rank k μ) ↔ φ.Satisfiable`.

Each real vertex `u : RealV φ` owns a private disjoint copy `{u} × PadIdx k` of the
`(4k - 2)`-vertex pad bank `P_k` with sparse internal edges (mate + same-parity) and
`3 * (k - 1)` pads attached to `u`.

External facts not formalized in Lean (needed to conclude NP-completeness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ (graphBdd, profileBdd)` is computable in polynomial time
     (by inspection of the explicit constructive lists and linear size `card_VBdd_eq`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time).
-/

namespace Roommates.Complexity.Bounded

/-! ## Section 1: Preference-List Profile Builder and Degree Formula -/

section ListProfile

variable {α : Type*}

private theorem getElem_idxOf_beq [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (hlt : l.idxOf a < l.length) : l[l.idxOf a]'hlt = a := by
  induction l with
  | nil => simp at hlt
  | cons x xs ih =>
    simp only [List.idxOf_cons] at hlt ⊢
    by_cases h : x == a
    · simp [beq_iff_eq.mp h]
    · simp only [h, cond_false] at hlt ⊢
      exact ih (by simpa using hlt)

private theorem nodup_idxOf_getElem [BEq α] [LawfulBEq α] {l : List α} (hl : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hmem : l[i]'hi ∈ l := List.getElem_mem hi
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : l[l.idxOf (l[i]'hi)]'hlt = l[i]'hi := getElem_idxOf_beq hlt
  exact (List.Nodup.getElem_inj_iff hl).mp hget

/-- Acceptability graph whose edges are given by a symmetric irreflexive list `pref`. -/
def listGraph (pref : α → List α)
    (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) : SimpleGraph α where
  Adj x y := y ∈ pref x
  symm x y h := hsymm x y h
  loopless x h := hirrefl x h

instance listGraphDecidable [DecidableEq α] (pref : α → List α)
    (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) :
    DecidableRel (listGraph pref hirrefl hsymm).Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ pref x))

/-- Degree of any vertex in `listGraph pref` equals `(pref x).length` when `pref x` is `Nodup`. -/
theorem listGraph_degree_eq_length [Fintype α] [DecidableEq α] (pref : α → List α)
    (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (x : α) :
    (listGraph pref hirrefl hsymm).degree x = (pref x).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (listGraph pref hirrefl hsymm).neighborFinset x = (pref x).toFinset := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, listGraph]
  rw [hnb, List.toFinset_card_of_nodup (hnodup x)]

/-- One-based rank from preference lists: `idxOf y + 1` for neighbors, `length + 1` for self, `0` otherwise. -/
def listRank [DecidableEq α] (pref : α → List α) (x y : α) : ℕ :=
  if y = x then (pref x).length + 1
  else if y ∈ pref x then (pref x).idxOf y + 1
  else 0

theorem listRank_self [DecidableEq α] (pref : α → List α) (x : α) :
    listRank pref x x = (pref x).length + 1 := by
  simp [listRank]

theorem listRank_of_mem [DecidableEq α] (pref : α → List α) (hirrefl : ∀ x, x ∉ pref x)
    {x y : α} (h : y ∈ pref x) :
    listRank pref x y = (pref x).idxOf y + 1 := by
  have hne : y ≠ x := fun heq => hirrefl x (heq ▸ h)
  simp [listRank, hne, h]

/-- Build a `GraphProfile (listGraph pref ...)` from nodup, irreflexive, symmetric preference lists. -/
def listProfile [Fintype α] [DecidableEq α] (pref : α → List α)
    (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) :
    GraphProfile (listGraph pref hirrefl hsymm) :=
  GraphProfile.ofSurj (listRank pref)
    (fun x => by simp [listRank_self])
    (fun x y h => by
      change y ∈ pref x at h
      rw [listRank_of_mem pref hirrefl h]; omega)
    (fun x y h => by
      change y ∈ pref x at h
      rw [listRank_of_mem pref hirrefl h, listRank_self]
      have hlt : (pref x).idxOf y < (pref x).length := List.idxOf_lt_length_iff.mpr h
      omega)
    (fun x y y' hy hy' heq => by
      change y ∈ pref x at hy
      change y' ∈ pref x at hy'
      rw [listRank_of_mem pref hirrefl hy, listRank_of_mem pref hirrefl hy'] at heq
      have hidx : (pref x).idxOf y = (pref x).idxOf y' := by omega
      have hlt1 : (pref x).idxOf y < (pref x).length := List.idxOf_lt_length_iff.mpr hy
      have hlt2 : (pref x).idxOf y' < (pref x).length := List.idxOf_lt_length_iff.mpr hy'
      have hg1 : (pref x)[(pref x).idxOf y]'hlt1 = y := List.getElem_idxOf hlt1
      have hg2 : (pref x)[(pref x).idxOf y']'hlt2 = y' := List.getElem_idxOf hlt2
      rw [← hg1, ← hg2]; simp only [hidx])
    (fun x r h1 h2 => by
      rw [listRank_self] at h2
      have hr : r - 1 < (pref x).length := by omega
      refine ⟨(pref x)[r - 1]'hr, List.getElem_mem hr, ?_⟩
      rw [listRank_of_mem pref hirrefl (List.getElem_mem hr)]
      have hidx : (pref x).idxOf ((pref x)[r - 1]'hr) = r - 1 :=
        nodup_idxOf_getElem (hnodup x) (r - 1) hr
      omega)

@[simp] theorem listProfile_rank [Fintype α] [DecidableEq α] (pref : α → List α)
    (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y) :
    (listProfile pref hnodup hirrefl hsymm).rank = listRank pref := rfl

end ListProfile

/-! ## Section 2: 3-SAT Formula, Bounded-Degree Vertex Set `VBdd`, and Port Bijection -/

/-- A 3-CNF formula: `numVars` variables and a list of 3-literal clauses `(var, polarity)`. -/
structure Formula where
  numVars : ℕ
  clauses : List (Fin 3 → Fin numVars × Bool)

/-- Evaluate a literal `(v, pol)` under Boolean assignment `α`. -/
def evalLit {n : ℕ} (α : Fin n → Bool) (lit : Fin n × Bool) : Bool :=
  α lit.1 == lit.2

/-- A 3-CNF formula is satisfiable if some assignment satisfies at least one literal per clause. -/
def Formula.Satisfiable (φ : Formula) : Prop :=
  ∃ α : Fin φ.numVars → Bool, ∀ c : Fin φ.clauses.length, ∃ j : Fin 3,
    evalLit α (φ.clauses[c] j) = true

/-- All literal occurrence positions `(c, j)` in `φ` in canonical order. -/
def allOccs (φ : Formula) : List (Fin φ.clauses.length × Fin 3) :=
  (List.finRange φ.clauses.length).flatMap fun c =>
    (List.finRange 3).map fun j => (c, j)

theorem mem_allOccs (φ : Formula) (p : Fin φ.clauses.length × Fin 3) : p ∈ allOccs φ := by
  rcases p with ⟨c, j⟩
  simp [allOccs]

theorem nodup_allOccs (φ : Formula) : (allOccs φ).Nodup := by
  unfold allOccs
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (List.nodup_finRange 3).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange φ.clauses.length).pairwise_of_forall_ne fun c₁ _ c₂ _ hne => ?_
  intro x hx₁ hx₂
  rw [List.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨_, _, rfl⟩
  rcases hx₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

theorem length_allOccs (φ : Formula) : (allOccs φ).length = 3 * φ.clauses.length := by
  unfold allOccs
  rw [List.length_flatMap]
  simp [List.length_map, List.length_finRange, Nat.mul_comm]

/-- All occurrences of literal `(v, pol)` in `φ`. -/
def litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool) : List (Fin φ.clauses.length × Fin 3) :=
  (allOccs φ).filter fun p => decide (φ.clauses[p.1] p.2 = (v, pol))

theorem mem_litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (p : Fin φ.clauses.length × Fin 3) :
    p ∈ litOccs φ v pol ↔ φ.clauses[p.1] p.2 = (v, pol) := by
  simp [litOccs, mem_allOccs]

theorem nodup_litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool) :
    (litOccs φ v pol).Nodup :=
  (nodup_allOccs φ).filter _

/-- Cycle half-length for variable `v`. -/
def varLen (φ : Formula) (v : Fin φ.numVars) : ℕ :=
  (litOccs φ v true).length + (litOccs φ v false).length + 2

theorem two_le_varLen (φ : Formula) (v : Fin φ.numVars) : 2 ≤ varLen φ v := by
  unfold varLen; omega

theorem sum_varLen (φ : Formula) :
    ∑ v : Fin φ.numVars, varLen φ v = 3 * φ.clauses.length + 2 * φ.numVars := by
  have hsum_lit :
      ∑ v : Fin φ.numVars, ((litOccs φ v true).length + (litOccs φ v false).length) =
        (allOccs φ).length := by
    have h1 :
        ∑ v : Fin φ.numVars, ((litOccs φ v true).length + (litOccs φ v false).length) =
          ∑ x : Fin φ.numVars × Bool, (litOccs φ x.1 x.2).length := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp
    rw [h1]
    have hcard : ∀ x : Fin φ.numVars × Bool,
        (litOccs φ x.1 x.2).length =
          ((Finset.univ : Finset (Fin φ.clauses.length × Fin 3)).filter
            (fun p => φ.clauses[p.1] p.2 = x)).card := by
      intro x
      rw [← List.toFinset_card_of_nodup (nodup_litOccs φ x.1 x.2)]
      congr 1; ext p; simp [mem_litOccs]
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · have huniv :
          (Finset.univ.biUnion fun x : Fin φ.numVars × Bool =>
            Finset.univ.filter fun p : Fin φ.clauses.length × Fin 3 => φ.clauses[p.1] p.2 = x) =
          Finset.univ := by ext p; simp
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        length_allOccs]; omega
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hxy (hp1.symm.trans hp2)
  unfold varLen
  rw [Finset.sum_add_distrib, hsum_lit, length_allOccs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  omega

/-- The 6 vertex roles inside a single clause gadget `G_c`. -/
inductive ClauseNode where
  | w (j : Fin 3)
  | d
  | b
  | c
  deriving DecidableEq

instance : Fintype ClauseNode where
  elems := {.w 0, .w 1, .w 2, .d, .b, .c}
  complete x := by
    cases x with
    | w j => fin_cases j <;> simp
    | d => simp
    | b => simp
    | c => simp

theorem card_ClauseNode : Fintype.card ClauseNode = 6 := by decide

/-- Pad index inside a single copy `P_k` (`4k - 2` pads). -/
abbrev PadIdx (k : ℕ) := Fin (2 * k - 1) × Bool

/-- Variable cycle vertices `X_v`. -/
abbrev VarV (φ : Formula) := Σ v : Fin φ.numVars, Fin (varLen φ v) × Bool

/-- Clause gadget vertices `G_c`. -/
abbrev ClauseV (φ : Formula) := Fin φ.clauses.length × ClauseNode

/-- All real vertices `V_real = (⨆_v X_v) ⊕ (⨆_c G_c)`. -/
abbrev RealV (φ : Formula) := VarV φ ⊕ ClauseV φ

/-- Bounded-degree vertex set: every real vertex `u` owns a private copy `{u} × PadIdx k`. -/
abbrev VBdd (φ : Formula) (k : ℕ) := RealV φ ⊕ (RealV φ × PadIdx k)

theorem card_RealV_eq (φ : Formula) :
    Fintype.card (RealV φ) = 4 * φ.numVars + 12 * φ.clauses.length := by
  simp only [RealV, VarV, ClauseV, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool, card_ClauseNode]
  have hvar : ∑ v : Fin φ.numVars, varLen φ v * 2 = (∑ v : Fin φ.numVars, varLen φ v) * 2 := by
    rw [Finset.sum_mul]
  rw [hvar, sum_varLen]
  omega

/-- Exact vertex count of `VBdd φ k`: `(4k - 1) * (4n + 12m)`. -/
theorem card_VBdd_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (VBdd φ k) = (4 * k - 1) * (4 * φ.numVars + 12 * φ.clauses.length) := by
  rw [Fintype.card_sum, Fintype.card_prod, card_RealV_eq]
  have hpad : Fintype.card (PadIdx k) = 4 * k - 2 := by
    simp only [PadIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [hpad]
  set R := 4 * φ.numVars + 12 * φ.clauses.length
  have h1 : 1 + (4 * k - 2) = 4 * k - 1 := by omega
  calc
    R + R * (4 * k - 2) = 1 * R + (4 * k - 2) * R := by rw [Nat.one_mul, Nat.mul_comm R]
    _ = (1 + (4 * k - 2)) * R := (Nat.add_mul 1 (4 * k - 2) R).symm
    _ = (4 * k - 1) * R := by rw [h1]

/-- Mate involution on `PadIdx k`. -/
def padMate {k : ℕ} (p : PadIdx k) : PadIdx k := (p.1, !p.2)

@[simp] theorem padMate_padMate {k : ℕ} (p : PadIdx k) : padMate (padMate p) = p := by
  rcases p with ⟨r, e⟩; simp [padMate]

theorem padMate_ne {k : ℕ} (p : PadIdx k) : padMate p ≠ p := by
  rcases p with ⟨r, e⟩; cases e <;> simp [padMate]

/-- Cyclic successor on `Fin m` (`m ≥ 2`). -/
def cycNext {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on `Fin m` (`m ≥ 2`). -/
def cycPrev {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

theorem cycPrev_cycNext {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycPrev hm (cycNext hm i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [cycPrev, cycNext]
  by_cases h : i.val + 1 = m
  · have h1 : (i.val + 1) % m = 0 := by rw [h, Nat.mod_self]
    rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycNext_cycPrev {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycNext hm (cycPrev hm i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [cycPrev, cycNext]
  by_cases h : i.val = 0
  · have hmod : (i.val + m - 1) % m = m - 1 := by
      rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : m - 1 + 1 = m := by omega
    rw [h1, Nat.mod_self, h]
  · have hmod : (i.val + m - 1) % m = i.val - 1 := by
      have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem cycNext_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cycNext hm i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  have hi := i.isLt
  simp only [cycNext] at hv
  by_cases h : i.val + 1 = m
  · rw [h, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem cycPrev_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : cycPrev hm i ≠ i := by
  intro heq
  have h := congrArg (cycNext hm) heq
  rw [cycNext_cycPrev] at h
  exact cycNext_ne hm i h.symm

/-- Iterated cyclic successor. -/
def cycAdd {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ℕ → Fin m
  | 0 => i
  | t + 1 => cycNext hm (cycAdd hm i t)

theorem cycAdd_val {m : ℕ} (hm : 2 ≤ m) (i : Fin m) (t : ℕ) :
    (cycAdd hm i t).val = (i.val + t) % m := by
  induction t with
  | zero => simp [cycAdd, Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    simp only [cycAdd, cycNext, ih]
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem cycAdd_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cycAdd hm i m = i := by
  apply Fin.ext
  rw [cycAdd_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Variable-cycle port assigned to clause occurrence `(c, j)`. -/
def portOf (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) : VarV φ :=
  let lit := φ.clauses[c] j
  let idx := (litOccs φ lit.1 lit.2).idxOf (c, j)
  have hmem : (c, j) ∈ litOccs φ lit.1 lit.2 := (mem_litOccs φ lit.1 lit.2 (c, j)).mpr rfl
  have hlt : idx < varLen φ lit.1 := by
    have h1 : idx < (litOccs φ lit.1 lit.2).length := List.idxOf_lt_length_iff.mpr hmem
    unfold varLen
    rcases hpol : lit.2 with _ | _ <;> rw [hpol] at h1 <;> omega
  ⟨lit.1, ⟨idx, hlt⟩, lit.2⟩

/-- Inverse of `portOf`: optional clause occurrence assigned to variable node `⟨v, i, pol⟩`. -/
def occOf (φ : Formula) (x : VarV φ) : Option (Fin φ.clauses.length × Fin 3) :=
  (litOccs φ x.1 x.2.2)[x.2.1.val]?

theorem occOf_portOf (φ : Formula) (c : Fin φ.clauses.length) (j : Fin 3) :
    occOf φ (portOf φ c j) = some (c, j) := by
  unfold occOf portOf
  dsimp only
  set lit := φ.clauses[c] j
  have hmem : (c, j) ∈ litOccs φ lit.1 lit.2 := (mem_litOccs φ lit.1 lit.2 (c, j)).mpr rfl
  have hlt : (litOccs φ lit.1 lit.2).idxOf (c, j) < (litOccs φ lit.1 lit.2).length :=
    List.idxOf_lt_length_iff.mpr hmem
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some (getElem_idxOf_beq hlt)

theorem portOf_occOf (φ : Formula) (x : VarV φ) (c : Fin φ.clauses.length) (j : Fin 3)
    (h : occOf φ x = some (c, j)) :
    portOf φ c j = x := by
  rcases x with ⟨v, i, pol⟩
  unfold occOf at h
  dsimp only at h
  rw [List.getElem?_eq_some_iff] at h
  rcases h with ⟨hlt, hget⟩
  have hmem : (c, j) ∈ litOccs φ v pol := by
    rw [← hget]; exact List.getElem_mem hlt
  have hlit : φ.clauses[c] j = (v, pol) := (mem_litOccs φ v pol (c, j)).mp hmem
  unfold portOf
  have hidx : (litOccs φ v pol).idxOf (c, j) = i.val := by
    rw [← hget]
    exact nodup_idxOf_getElem (nodup_litOccs φ v pol) i.val hlt
  have h1 : (φ.clauses[c] j).1 = v := congrArg Prod.fst hlit
  have h2 : (φ.clauses[c] j).2 = pol := congrArg Prod.snd hlit
  refine Sigma.ext h1 ?_
  subst h1
  apply heq_of_eq
  refine Prod.ext ?_ h2
  apply Fin.ext
  dsimp only
  rw [h2]
  exact hidx

theorem portOf_inj (φ : Formula) {c₁ c₂ : Fin φ.clauses.length} {j₁ j₂ : Fin 3}
    (h : portOf φ c₁ j₁ = portOf φ c₂ j₂) : c₁ = c₂ ∧ j₁ = j₂ := by
  have h1 := congrArg (occOf φ) h
  rw [occOf_portOf, occOf_portOf] at h1
  have h2 := Option.some.inj h1
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-! ## Section 3: Bounded-Degree Preference Lists, Graph, Profile, and `Δ ≤ 3k + 2` -/

/-- Canonical list of all `4k - 2` pad indices in `PadIdx k`. -/
def padIdxList (k : ℕ) : List (PadIdx k) :=
  (List.finRange (2 * k - 1)).flatMap fun r => [(r, false), (r, true)]

theorem mem_padIdxList {k : ℕ} (p : PadIdx k) : p ∈ padIdxList k := by
  rcases p with ⟨r, e⟩
  unfold padIdxList
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_finRange r, ?_⟩
  cases e <;> simp

theorem nodup_padIdxList (k : ℕ) : (padIdxList k).Nodup := by
  unfold padIdxList
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => by simp, ?_⟩
  refine (List.nodup_finRange (2 * k - 1)).pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_
  intro x hx₁ hx₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (Prod.mk.inj h).1

theorem length_padIdxList {k : ℕ} (hk : 1 ≤ k) : (padIdxList k).length = 4 * k - 2 := by
  unfold padIdxList
  rw [List.length_flatMap]
  simp [List.length_finRange]
  omega

/-- Initial `k - 1` pad indices. -/
def padIdxP0 (k : ℕ) : List (PadIdx k) := (padIdxList k).take (k - 1)
/-- Second `k - 1` pad indices. -/
def padIdxP1 (k : ℕ) : List (PadIdx k) := ((padIdxList k).drop (k - 1)).take (k - 1)
/-- Third `k - 1` pad indices. -/
def padIdxP2 (k : ℕ) : List (PadIdx k) := ((padIdxList k).drop (2 * (k - 1))).take (k - 1)
/-- All `3 * (k - 1)` pad indices attached to an owner real vertex. -/
def attachedPadIdx (k : ℕ) : List (PadIdx k) := (padIdxList k).take (3 * (k - 1))

theorem padIdx_append_eq_attached (k : ℕ) :
    padIdxP0 k ++ padIdxP1 k ++ padIdxP2 k = attachedPadIdx k := by
  unfold padIdxP0 padIdxP1 padIdxP2 attachedPadIdx
  have h1 : 2 * (k - 1) = (k - 1) + (k - 1) := by omega
  have h2 : 3 * (k - 1) = 2 * (k - 1) + (k - 1) := by omega
  rw [h2, List.take_add, h1, List.take_add]

theorem length_padIdxP0 {k : ℕ} (hk : 1 ≤ k) : (padIdxP0 k).length = k - 1 := by
  unfold padIdxP0
  rw [List.length_take, length_padIdxList hk]
  omega

theorem length_padIdxP1 {k : ℕ} (hk : 1 ≤ k) : (padIdxP1 k).length = k - 1 := by
  unfold padIdxP1
  rw [List.length_take, List.length_drop, length_padIdxList hk]
  omega

theorem length_padIdxP2 {k : ℕ} (hk : 1 ≤ k) : (padIdxP2 k).length = k - 1 := by
  unfold padIdxP2
  rw [List.length_take, List.length_drop, length_padIdxList hk]
  omega

theorem nodup_attachedPadIdx (k : ℕ) : (attachedPadIdx k).Nodup :=
  (nodup_padIdxList k).take

theorem mem_attachedPadIdx_iff (k : ℕ) (p : PadIdx k) :
    p ∈ attachedPadIdx k ↔ p ∈ padIdxP0 k ∨ p ∈ padIdxP1 k ∨ p ∈ padIdxP2 k := by
  rw [← padIdx_append_eq_attached]
  simp

/-- The `2k - 2` same-parity pad indices distinct from `(r, e)`, ordered cyclically starting at `r + 1`. -/
def sameParityPads (k : ℕ) (hk : 2 ≤ k) (r : Fin (2 * k - 1)) (e : Bool) : List (PadIdx k) :=
  (List.range (2 * k - 2)).map fun t =>
    (⟨(r.val + t + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, e)

theorem length_sameParityPads {k : ℕ} (hk : 2 ≤ k) (r : Fin (2 * k - 1)) (e : Bool) :
    (sameParityPads k hk r e).length = 2 * k - 2 := by
  simp [sameParityPads]

private theorem mod_eq_sub_of_ge_of_lt {a m : ℕ} (h1 : m ≤ a) (h2 : a < 2 * m) :
    a % m = a - m := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem nodup_sameParityPads {k : ℕ} (hk : 2 ≤ k) (r : Fin (2 * k - 1)) (e : Bool) :
    (sameParityPads k hk r e).Nodup := by
  unfold sameParityPads
  rw [List.nodup_map_iff_inj_on (List.nodup_range)]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [List.mem_range] at ht₁ ht₂
  have hv : (r.val + t₁ + 1) % (2 * k - 1) = (r.val + t₂ + 1) % (2 * k - 1) :=
    congrArg (fun p : PadIdx k => p.1.val) heq
  have hr := r.isLt
  by_cases h1 : r.val + t₁ + 1 < 2 * k - 1 <;> by_cases h2 : r.val + t₂ + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, mod_eq_sub_of_ge_of_lt (by omega) (by omega)] at hv; omega
  · rw [mod_eq_sub_of_ge_of_lt (by omega) (by omega), Nat.mod_eq_of_lt h2] at hv; omega
  · rw [mod_eq_sub_of_ge_of_lt (by omega) (by omega),
        mod_eq_sub_of_ge_of_lt (by omega) (by omega)] at hv; omega

theorem mem_sameParityPads_iff {k : ℕ} (hk : 2 ≤ k) (r : Fin (2 * k - 1)) (e : Bool)
    (p : PadIdx k) :
    p ∈ sameParityPads k hk r e ↔ p.2 = e ∧ p.1 ≠ r := by
  rcases p with ⟨r', e'⟩
  constructor
  · intro hm
    unfold sameParityPads at hm
    rw [List.mem_map] at hm
    rcases hm with ⟨t, ht, hteq⟩
    rw [List.mem_range] at ht
    have he' : e' = e := (Prod.mk.inj hteq).2.symm
    have hv : r'.val = (r.val + t + 1) % (2 * k - 1) :=
      (congrArg (fun q : PadIdx k => q.1.val) hteq).symm
    refine ⟨he', fun hrr => ?_⟩
    dsimp only at hrr
    subst hrr
    have hv' : r'.val = (r'.val + t + 1) % (2 * k - 1) := hv
    have hr := r'.isLt
    by_cases hlt : r'.val + t + 1 < 2 * k - 1
    · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
    · rw [mod_eq_sub_of_ge_of_lt (by omega) (by omega)] at hv'; omega
  · rintro ⟨rfl, hne⟩
    dsimp only at hne
    unfold sameParityPads
    rw [List.mem_map]
    have hval_ne : r'.val ≠ r.val := fun h => hne (Fin.ext h)
    have hr := r.isLt
    have hr' := r'.isLt
    by_cases hlt : r.val < r'.val
    · refine ⟨r'.val - r.val - 1, List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp only
      have h1 : r.val + (r'.val - r.val - 1) + 1 = r'.val := by omega
      rw [h1, Nat.mod_eq_of_lt hr']
    · refine ⟨(2 * k - 1) + r'.val - r.val - 1, List.mem_range.mpr (by omega), ?_⟩
      refine Prod.ext (Fin.ext ?_) rfl
      dsimp only
      have h1 : r.val + ((2 * k - 1) + r'.val - r.val - 1) + 1 = r'.val + (2 * k - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr']

/-- Cyclic next index in `Fin 3`. -/
def wNext (j : Fin 3) : Fin 3 := ⟨(j.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
/-- Cyclic previous index in `Fin 3`. -/
def wPrev (j : Fin 3) : Fin 3 := ⟨(j.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Optional singleton list containing the clause portal `w_{c,j}` assigned to variable node `x`. -/
def occWList (φ : Formula) (k : ℕ) (x : VarV φ) : List (VBdd φ k) :=
  match occOf φ x with
  | none => []
  | some (c, j) => [Sum.inl (Sum.inr (c, .w j))]

/-- Private pad block for real vertex `u`. -/
def privPads (φ : Formula) {k : ℕ} (u : RealV φ) (ls : List (PadIdx k)) : List (VBdd φ k) :=
  ls.map fun p => Sum.inr (u, p)

/-- Bounded-degree preference lists for every vertex of `VBdd φ k`. -/
def prefBdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : VBdd φ k → List (VBdd φ k)
  | Sum.inr (u, (r, e)) =>
      [Sum.inr (u, (r, !e))] ++
      (sameParityPads k hk r e).map (fun p => Sum.inr (u, p)) ++
      (if (r, e) ∈ attachedPadIdx k then [Sum.inl u] else [])
  | Sum.inl u =>
      match u with
      | Sum.inl ⟨v, i, true⟩ =>
          [Sum.inl (Sum.inl ⟨v, i, false⟩)] ++
          privPads φ u (padIdxP0 k) ++
          occWList φ k ⟨v, i, true⟩ ++
          privPads φ u (padIdxP1 k) ++
          [Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)] ++
          privPads φ u (padIdxP2 k)
      | Sum.inl ⟨v, i, false⟩ =>
          [Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)] ++
          privPads φ u (padIdxP0 k) ++
          occWList φ k ⟨v, i, false⟩ ++
          privPads φ u (padIdxP1 k) ++
          [Sum.inl (Sum.inl ⟨v, i, true⟩)] ++
          privPads φ u (padIdxP2 k)
      | Sum.inr (c, .w j) =>
          [Sum.inl (Sum.inr (c, .w (wNext j))), Sum.inl (Sum.inr (c, .w (wPrev j)))] ++
          privPads φ u (padIdxP0 k) ++
          [Sum.inl (Sum.inl (portOf φ c j))] ++
          privPads φ u (padIdxP1 k) ++
          [Sum.inl (Sum.inr (c, .d))] ++
          privPads φ u (padIdxP2 k)
      | Sum.inr (c, .d) =>
          [Sum.inl (Sum.inr (c, .w 0)), Sum.inl (Sum.inr (c, .w 1)), Sum.inl (Sum.inr (c, .w 2))] ++
          privPads φ u (padIdxP0 k) ++
          [Sum.inl (Sum.inr (c, .b))] ++
          privPads φ u (padIdxP1 k) ++
          [Sum.inl (Sum.inr (c, .c))] ++
          privPads φ u (padIdxP2 k)
      | Sum.inr (c, .b) =>
          [Sum.inl (Sum.inr (c, .c))] ++
          privPads φ u (padIdxP0 k) ++
          [Sum.inl (Sum.inr (c, .d))] ++
          privPads φ u (padIdxP1 k) ++
          privPads φ u (padIdxP2 k)
      | Sum.inr (c, .c) =>
          [Sum.inl (Sum.inr (c, .d))] ++
          privPads φ u (padIdxP0 k) ++
          [Sum.inl (Sum.inr (c, .b))] ++
          privPads φ u (padIdxP1 k) ++
          privPads φ u (padIdxP2 k)

/-- Every preference list in `prefBdd` has length at most `3 * k + 2`. -/
theorem prefBdd_length_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    (prefBdd φ hk x).length ≤ 3 * k + 2 := by
  have hk1 : 1 ≤ k := by omega
  rcases x with u | ⟨u, ⟨r, e⟩⟩
  · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · have hocc : ∀ x : VarV φ, (occWList φ k x).length ≤ 1 := fun x => by
        unfold occWList; cases occOf φ x <;> simp
      cases pol
      · simp only [prefBdd, privPads, List.length_append, List.length_cons, List.length_nil,
          List.length_map, length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
        have := hocc ⟨v, i, false⟩; omega
      · simp only [prefBdd, privPads, List.length_append, List.length_cons, List.length_nil,
          List.length_map, length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
        have := hocc ⟨v, i, true⟩; omega
    · cases nd <;>
      · simp only [prefBdd, privPads, List.length_append, List.length_cons, List.length_nil,
          List.length_map, length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
        omega
  · simp only [prefBdd, List.length_append, List.length_cons, List.length_nil,
      List.length_map, length_sameParityPads hk]
    split_ifs <;> simp <;> omega

private theorem wNext_ne (j : Fin 3) : wNext j ≠ j := by fin_cases j <;> decide
private theorem wPrev_ne (j : Fin 3) : wPrev j ≠ j := by fin_cases j <;> decide
private theorem wNext_ne_wPrev (j : Fin 3) : wNext j ≠ wPrev j := by fin_cases j <;> decide
private theorem wPrev_wNext (j : Fin 3) : wPrev (wNext j) = j := by fin_cases j <;> decide
private theorem wNext_wPrev (j : Fin 3) : wNext (wPrev j) = j := by fin_cases j <;> decide

private theorem mem_occWList_iff (φ : Formula) (k : ℕ) (x : VarV φ) (y : VBdd φ k) :
    y ∈ occWList φ k x ↔ ∃ c j, occOf φ x = some (c, j) ∧ y = Sum.inl (Sum.inr (c, .w j)) := by
  unfold occWList
  cases h : occOf φ x with
  | none => simp
  | some cj =>
    rcases cj with ⟨c, j⟩
    simp only [List.mem_singleton]
    constructor
    · intro rfl; exact ⟨c, j, rfl, rfl⟩
    · rintro ⟨c', j', h1, rfl⟩
      have := Option.some.inj h1
      rw [(Prod.mk.inj this).1, (Prod.mk.inj this).2]

private theorem nodup_occWList (φ : Formula) (k : ℕ) (x : VarV φ) : (occWList φ k x).Nodup := by
  unfold occWList; cases occOf φ x <;> simp

private theorem mem_privPads_iff (φ : Formula) {k : ℕ} (u : RealV φ) (ls : List (PadIdx k))
    (y : VBdd φ k) :
    y ∈ privPads φ u ls ↔ ∃ p ∈ ls, y = Sum.inr (u, p) := by
  unfold privPads
  simp [eq_comm]

private theorem padIdx_disjoint_01 (k : ℕ) : ∀ p ∈ padIdxP0 k, p ∉ padIdxP1 k := by
  have hnd : (padIdxP0 k ++ padIdxP1 k ++ padIdxP2 k).Nodup := by
    rw [padIdx_append_eq_attached]; exact nodup_attachedPadIdx k
  have h1 := (List.nodup_append.mp hnd).1
  intro p hp0 hp1
  exact (List.nodup_append.mp h1).2.2 p hp0 p hp1 rfl

private theorem padIdx_disjoint_02 (k : ℕ) : ∀ p ∈ padIdxP0 k, p ∉ padIdxP2 k := by
  have hnd : (padIdxP0 k ++ padIdxP1 k ++ padIdxP2 k).Nodup := by
    rw [padIdx_append_eq_attached]; exact nodup_attachedPadIdx k
  intro p hp0 hp2
  exact (List.nodup_append.mp hnd).2.2 p (List.mem_append_left _ hp0) p hp2 rfl

private theorem padIdx_disjoint_12 (k : ℕ) : ∀ p ∈ padIdxP1 k, p ∉ padIdxP2 k := by
  have hnd : (padIdxP0 k ++ padIdxP1 k ++ padIdxP2 k).Nodup := by
    rw [padIdx_append_eq_attached]; exact nodup_attachedPadIdx k
  intro p hp1 hp2
  exact (List.nodup_append.mp hnd).2.2 p (List.mem_append_right _ hp1) p hp2 rfl

private theorem nodup_padIdxP0 (k : ℕ) : (padIdxP0 k).Nodup := (nodup_padIdxList k).take
private theorem nodup_padIdxP1 (k : ℕ) : (padIdxP1 k).Nodup := ((nodup_padIdxList k).drop).take
private theorem nodup_padIdxP2 (k : ℕ) : (padIdxP2 k).Nodup := ((nodup_padIdxList k).drop).take

private theorem nodup_privPads (φ : Formula) {k : ℕ} (u : RealV φ) {ls : List (PadIdx k)}
    (hls : ls.Nodup) : (privPads φ u ls).Nodup := by
  unfold privPads
  exact hls.map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)

private theorem nodup_interleaved (φ : Formula) {k : ℕ} (u : RealV φ)
    (r0 r1 r2 : List (VBdd φ k))
    (hr_real : ∀ x ∈ r0 ++ r1 ++ r2, ∃ w, x = Sum.inl w)
    (hr_nd : (r0 ++ r1 ++ r2).Nodup) :
    (r0 ++ privPads φ u (padIdxP0 k) ++ r1 ++ privPads φ u (padIdxP1 k) ++
      r2 ++ privPads φ u (padIdxP2 k)).Nodup := by
  have h01 := padIdx_disjoint_01 k
  have h02 := padIdx_disjoint_02 k
  have h12 := padIdx_disjoint_12 k
  have hnd01 := (List.nodup_append.mp hr_nd).1
  have hnd_r0 : r0.Nodup := (List.nodup_append.mp hnd01).1
  have hnd_r1 : r1.Nodup := (List.nodup_append.mp hnd01).2.1
  have hnd_r2 : r2.Nodup := (List.nodup_append.mp hr_nd).2.1
  have hd_r01 := (List.nodup_append.mp hnd01).2.2
  have hd_r01_2 := (List.nodup_append.mp hr_nd).2.2
  have hdisj_rp : ∀ {x} {ls : List (PadIdx k)}, x ∈ r0 ++ r1 ++ r2 → x ∉ privPads φ u ls := by
    intro x ls hx hxp
    rcases hr_real x hx with ⟨w, rfl⟩
    rw [mem_privPads_iff] at hxp
    rcases hxp with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h
  have hdisj_pp : ∀ {x} {l₁ l₂ : List (PadIdx k)},
      (∀ p ∈ l₁, p ∉ l₂) → x ∈ privPads φ u l₁ → x ∉ privPads φ u l₂ := by
    intro x l₁ l₂ hdj h1 h2
    rw [mem_privPads_iff] at h1 h2
    rcases h1 with ⟨p, hp, rfl⟩
    rcases h2 with ⟨q, hq, heq⟩
    have := (Prod.mk.inj (Sum.inr.inj heq)).2; subst this
    exact hdj p hp hq
  rw [List.nodup_append]
  refine ⟨?_, nodup_privPads φ u (nodup_padIdxP2 k), fun a ha b hb heq => ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, hnd_r2, fun a ha b hb heq => ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, nodup_privPads φ u (nodup_padIdxP1 k), fun a ha b hb heq => ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, hnd_r1, fun a ha b hb heq => ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd_r0, nodup_privPads φ u (nodup_padIdxP0 k), fun a ha b hb heq => ?_⟩
          subst heq
          exact hdisj_rp (List.mem_append_left _ (List.mem_append_left _ ha)) hb
        · subst heq
          simp only [List.mem_append] at ha
          rcases ha with ha0 | hap0
          · exact hd_r01 a ha0 a hb rfl
          · exact hdisj_rp (List.mem_append_left _ (List.mem_append_right _ hb)) hap0
      · subst heq
        simp only [List.mem_append] at ha
        rcases ha with (ha0 | hap0) | ha1
        · exact hdisj_rp (List.mem_append_left _ (List.mem_append_left _ ha0)) hb
        · exact hdisj_pp h01 hap0 hb
        · exact hdisj_rp (List.mem_append_left _ (List.mem_append_right _ ha1)) hb
    · subst heq
      simp only [List.mem_append] at ha
      rcases ha with ((ha0 | hap0) | ha1) | hap1
      · exact hd_r01_2 a (List.mem_append_left _ ha0) a hb rfl
      · exact hdisj_rp (List.mem_append_right _ hb) hap0
      · exact hd_r01_2 a (List.mem_append_right _ ha1) a hb rfl
      · exact hdisj_rp (List.mem_append_right _ hb) hap1
  · subst heq
    simp only [List.mem_append] at ha
    rcases ha with (((ha0 | hap0) | ha1) | hap1) | ha2
    · exact hdisj_rp (List.mem_append_left _ (List.mem_append_left _ ha0)) hb
    · exact hdisj_pp h02 hap0 hb
    · exact hdisj_rp (List.mem_append_left _ (List.mem_append_right _ ha1)) hb
    · exact hdisj_pp h12 hap1 hb
    · exact hdisj_rp (List.mem_append_right _ ha2) hb

theorem prefBdd_nodup (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    (prefBdd φ hk x).Nodup := by
  rcases x with u | ⟨u, ⟨r, e⟩⟩
  · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · cases pol
      · -- v_{v,i}
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy
          simp only [List.mem_append, List.mem_singleton, mem_occWList_iff] at hy
          rcases hy with (rfl | ⟨c, j, _, rfl⟩) | rfl <;> exact ⟨_, rfl⟩
        · simp only [List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true, nodup_occWList, true_and]
          refine ⟨fun a ha b hb heq => ?_, fun a ha b hb heq => ?_⟩
          · subst heq; simp only [List.mem_singleton] at ha; rw [ha, mem_occWList_iff] at hb
            rcases hb with ⟨_, _, _, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
          · subst heq; simp only [List.mem_singleton] at hb; rw [hb] at ha
            simp only [List.mem_append, List.mem_singleton, mem_occWList_iff] at ha
            rcases ha with h | ⟨_, _, _, h⟩
            · have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2)).1
              exact cycNext_ne (two_le_varLen φ v) i hi.symm
            · exact Sum.inl_ne_inr (Sum.inl.inj h)
      · -- u_{v,i}
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy
          simp only [List.mem_append, List.mem_singleton, mem_occWList_iff] at hy
          rcases hy with (rfl | ⟨c, j, _, rfl⟩) | rfl <;> exact ⟨_, rfl⟩
        · simp only [List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true, nodup_occWList, true_and]
          refine ⟨fun a ha b hb heq => ?_, fun a ha b hb heq => ?_⟩
          · subst heq; simp only [List.mem_singleton] at ha; rw [ha, mem_occWList_iff] at hb
            rcases hb with ⟨_, _, _, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
          · subst heq; simp only [List.mem_singleton] at hb; rw [hb] at ha
            simp only [List.mem_append, List.mem_singleton, mem_occWList_iff] at ha
            rcases ha with h | ⟨_, _, _, h⟩
            · have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2)).1
              exact cycPrev_ne (two_le_varLen φ v) i hi
            · exact Sum.inl_ne_inr (Sum.inl.inj h)
    · cases nd with
      | w j =>
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with ((rfl | rfl) | rfl) | rfl <;> exact ⟨_, rfl⟩
        · have hw := wNext_ne_wPrev j
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true]
          refine ⟨?_, ?_, ?_⟩
          · rintro (h | h | h)
            · exact hw (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2)
            · exact Sum.inr_ne_inl (Sum.inl.inj h)
            · exact absurd (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2 (by simp)
          · rintro (h | h)
            · exact Sum.inr_ne_inl (Sum.inl.inj h)
            · exact absurd (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2 (by simp)
          · exact ⟨fun h => Sum.inl_ne_inr (Sum.inl.inj h), not_false⟩
      | d =>
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (((rfl | rfl | rfl) | rfl) | rfl) <;> exact ⟨_, rfl⟩
        · simp
      | b =>
        have hnil : prefBdd φ hk (Sum.inl (Sum.inr (c, .b))) =
            [Sum.inl (Sum.inr (c, .c))] ++ privPads φ (Sum.inr (c, .b)) (padIdxP0 k) ++
            [Sum.inl (Sum.inr (c, .d))] ++ privPads φ (Sum.inr (c, .b)) (padIdxP1 k) ++
            [] ++ privPads φ (Sum.inr (c, .b)) (padIdxP2 k) := by simp [prefBdd]
        rw [hnil]
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy; simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
        · simp
      | c =>
        have hnil : prefBdd φ hk (Sum.inl (Sum.inr (c, .c))) =
            [Sum.inl (Sum.inr (c, .d))] ++ privPads φ (Sum.inr (c, .c)) (padIdxP0 k) ++
            [Sum.inl (Sum.inr (c, .b))] ++ privPads φ (Sum.inr (c, .c)) (padIdxP1 k) ++
            [] ++ privPads φ (Sum.inr (c, .c)) (padIdxP2 k) := by simp [prefBdd]
        rw [hnil]
        refine nodup_interleaved φ _ _ _ _ ?_ ?_
        · intro y hy; simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩
        · simp
  · -- Pad vertex
    simp only [prefBdd, List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true, true_and]
    have hsp : ((sameParityPads k hk r e).map fun p => (Sum.inr (u, p) : VBdd φ k)).Nodup :=
      (nodup_sameParityPads hk r e).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
    refine ⟨⟨hsp, ?_⟩, ?_, ?_⟩
    · intro a ha b hb heq; subst heq
      simp only [List.mem_singleton] at ha
      rw [ha, List.mem_map] at hb
      rcases hb with ⟨p, hp, hpeq⟩
      have hpe : p = (r, !e) := (Prod.mk.inj (Sum.inr.inj hpeq)).2
      rw [hpe, mem_sameParityPads_iff] at hp
      cases e <;> simp at hp
    · split_ifs <;> simp
    · intro a ha b hb heq; subst heq
      split_ifs at hb with h
      · simp only [List.mem_singleton] at hb
        rw [hb] at ha
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
        rcases ha with h1 | ⟨_, _, h1⟩
        · exact Sum.inl_ne_inr h1
        · exact Sum.inr_ne_inl h1
      · simp at hb

theorem not_mem_prefBdd_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    x ∉ prefBdd φ hk x := by
  rcases x with u | ⟨u, ⟨r, e⟩⟩
  · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
    · cases pol <;>
      · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privPads_iff, mem_occWList_iff]
        rintro (((((h | ⟨_, _, h⟩) | ⟨_, _, _, h⟩) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;>
          simp_all
    · cases nd with
      | w j =>
        simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privPads_iff]
        rintro ((((((h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩)
        · exact wNext_ne j (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2).symm
        · exact wPrev_ne j (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2).symm
        all_goals simp_all
      | d =>
        simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privPads_iff]
        rintro ((((((h | h | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) <;> simp_all
      | b =>
        simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privPads_iff]
        rintro ((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> simp_all
      | c =>
        simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_privPads_iff]
        rintro ((((h | ⟨_, _, h⟩) | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> simp_all
  · simp only [prefBdd, List.mem_append, List.mem_singleton, List.mem_map]
    rintro ((h | ⟨p, hp, hpeq⟩) | h)
    · have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
      cases e <;> simp at this
    · have hpe : p = (r, e) := (Prod.mk.inj (Sum.inr.inj hpeq)).2
      rw [hpe, mem_sameParityPads_iff] at hp
      exact hp.2 rfl
    · split_ifs at h with ha
      · simp only [List.mem_singleton] at h; exact Sum.inr_ne_inl h
      · simp at h

private theorem mem_prefBdd_real_inr_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u w : RealV φ) (p : PadIdx k) :
    Sum.inr (w, p) ∈ prefBdd φ hk (Sum.inl u) ↔ w = u ∧ p ∈ attachedPadIdx k := by
  rw [mem_attachedPadIdx_iff]
  rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
  · cases pol <;>
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        mem_privPads_iff, mem_occWList_iff]
      constructor
      · rintro (((((h | ⟨q, hq, hqe⟩) | ⟨_, _, _, h⟩) | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩)
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inl hq)⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inr hq)⟩
      · rintro ⟨rfl, hp0 | hp1 | hp2⟩
        · left; left; left; left; right; exact ⟨p, hp0, rfl⟩
        · left; left; right; exact ⟨p, hp1, rfl⟩
        · right; exact ⟨p, hp2, rfl⟩
  · cases nd with
    | w j =>
      simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privPads_iff]
      constructor
      · rintro ((((((h | h) | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩)
        · simp at h
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inl hq)⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inr hq)⟩
      · rintro ⟨rfl, hp0 | hp1 | hp2⟩
        · left; left; left; left; right; exact ⟨p, hp0, rfl⟩
        · left; left; right; exact ⟨p, hp1, rfl⟩
        · right; exact ⟨p, hp2, rfl⟩
    | d =>
      simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privPads_iff]
      constructor
      · rintro ((((((h | h | h) | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩)
        · simp at h
        · simp at h
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inl hq)⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inr hq)⟩
      · rintro ⟨rfl, hp0 | hp1 | hp2⟩
        · left; left; left; left; right; exact ⟨p, hp0, rfl⟩
        · left; left; right; exact ⟨p, hp1, rfl⟩
        · right; exact ⟨p, hp2, rfl⟩
    | b =>
      simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privPads_iff]
      constructor
      · rintro ((((h | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩) | ⟨q, hq, hqe⟩)
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inl hq)⟩
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inr hq)⟩
      · rintro ⟨rfl, hp0 | hp1 | hp2⟩
        · left; left; left; right; exact ⟨p, hp0, rfl⟩
        · left; right; exact ⟨p, hp1, rfl⟩
        · right; exact ⟨p, hp2, rfl⟩
    | c =>
      simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_privPads_iff]
      constructor
      · rintro ((((h | ⟨q, hq, hqe⟩) | h) | ⟨q, hq, hqe⟩) | ⟨q, hq, hqe⟩)
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inl hq⟩
        · simp at h
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inl hq)⟩
        · rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨rfl, rfl⟩; exact ⟨rfl, Or.inr (Or.inr hq)⟩
      · rintro ⟨rfl, hp0 | hp1 | hp2⟩
        · left; left; left; right; exact ⟨p, hp0, rfl⟩
        · left; right; exact ⟨p, hp1, rfl⟩
        · right; exact ⟨p, hp2, rfl⟩

theorem prefBdd_symm (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x y : VBdd φ k)
    (h : y ∈ prefBdd φ hk x) : x ∈ prefBdd φ hk y := by
  rcases x with u | ⟨u, ⟨r, e⟩⟩
  · rcases y with w | ⟨w, p⟩
    · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
      · cases pol
        · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, mem_occWList_iff, Sum.inl.injEq] at h
          rcases h with (((((rfl | ⟨_, _, h1⟩) | ⟨c, j, hocc, rfl⟩) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩)
          · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; right; rw [cycPrev_cycNext]
          · simp at h1
          · have hp : portOf φ c j = ⟨v, i, false⟩ := portOf_occOf φ _ c j hocc
            simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; right; rw [hp]
          · simp at h1
          · simp [prefBdd]
          · simp at h1
        · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, mem_occWList_iff, Sum.inl.injEq] at h
          rcases h with (((((rfl | ⟨_, _, h1⟩) | ⟨c, j, hocc, rfl⟩) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩)
          · simp [prefBdd]
          · simp at h1
          · have hp : portOf φ c j = ⟨v, i, true⟩ := portOf_occOf φ _ c j hocc
            simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; right; rw [hp]
          · simp at h1
          · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; left; left; rw [cycNext_cycPrev]
          · simp at h1
      · cases nd with
        | w j =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, Sum.inl.injEq] at h
          rcases h with ((((((rfl | rfl) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩)
          · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; left; left; right; rw [wPrev_wNext]
          · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; left; left; left; rw [wNext_wPrev]
          · simp at h1
          · have hocc : occOf φ (portOf φ c j) = some (c, j) := occOf_portOf φ c j
            rcases hp : portOf φ c j with ⟨v, i, pol⟩
            rw [hp] at hocc
            cases pol <;>
            · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                mem_occWList_iff]
              left; left; left; right; exact ⟨c, j, hocc, rfl⟩
          · simp at h1
          · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            left; left; left; left; left; fin_cases j <;> simp
          · simp at h1
        | d =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, Sum.inl.injEq] at h
          rcases h with ((((((rfl | rfl | rfl) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩)
          · simp [prefBdd]
          · simp [prefBdd]
          · simp [prefBdd]
          · simp at h1
          · simp [prefBdd]
          · simp at h1
          · simp [prefBdd]
          · simp at h1
        | b =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, Sum.inl.injEq] at h
          rcases h with ((((rfl | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩) | ⟨_, _, h1⟩)
          · simp [prefBdd]
          · simp at h1
          · simp [prefBdd]
          · simp at h1
          · simp at h1
        | c =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            mem_privPads_iff, Sum.inl.injEq] at h
          rcases h with ((((rfl | ⟨_, _, h1⟩) | rfl) | ⟨_, _, h1⟩) | ⟨_, _, h1⟩)
          · simp [prefBdd]
          · simp at h1
          · simp [prefBdd]
          · simp at h1
          · simp at h1
    · rw [mem_prefBdd_real_inr_iff] at h
      rcases h with ⟨rfl, hatt⟩
      rcases p with ⟨r, e⟩
      simp [prefBdd, hatt]
  · simp only [prefBdd, List.mem_append, List.mem_singleton, List.mem_map] at h
    rcases h with (rfl | ⟨⟨r', e'⟩, hsp, rfl⟩) | htail
    · simp [prefBdd]
    · rw [mem_sameParityPads_iff] at hsp
      rcases hsp with ⟨he, hne⟩
      dsimp only at he hne
      subst he
      simp only [prefBdd, List.mem_append, List.mem_singleton, List.mem_map]
      left; right
      exact ⟨(r, e'), (mem_sameParityPads_iff hk r' e' (r, e')).mpr ⟨rfl, hne.symm⟩, rfl⟩
    · split_ifs at htail with ha
      · simp only [List.mem_singleton] at htail
        subst htail
        exact (mem_prefBdd_real_inr_iff φ hk u u (r, e)).mpr ⟨rfl, ha⟩
      · simp at htail

instance instDecidableEqVarV (φ : Formula) : DecidableEq (VarV φ) := fun ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ =>
  if h : v₁ = v₂ then by
    subst h
    exact decidable_of_iff (x₁ = x₂) ⟨fun hx => by subst hx; rfl, fun h => eq_of_heq (Sigma.mk.inj h).2⟩
  else isFalse fun heq => h (Sigma.mk.inj heq).1

instance instBEqVarV (φ : Formula) : BEq (VarV φ) := instBEqOfDecidableEq
instance instLawfulBEqVarV (φ : Formula) : LawfulBEq (VarV φ) := inferInstance
instance instBEqClauseNode : BEq ClauseNode := instBEqOfDecidableEq
instance instLawfulBEqClauseNode : LawfulBEq ClauseNode := inferInstance

private instance instLawfulBEqSumLocal {α β : Type*} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] : LawfulBEq (α ⊕ β) where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · exact congrArg Sum.inl (eq_of_beq (by simpa [BEq.beq, Sum.instBEq.beq] using h))
    · simp [BEq.beq, Sum.instBEq.beq] at h
    · simp [BEq.beq, Sum.instBEq.beq] at h
    · exact congrArg Sum.inr (eq_of_beq (by simpa [BEq.beq, Sum.instBEq.beq] using h))
  rfl {a} := by
    cases a <;> simp [BEq.beq, Sum.instBEq.beq]

/-- The bounded-degree acceptability graph `G_bdd(φ, k)`. -/
def graphBdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : SimpleGraph (VBdd φ k) :=
  listGraph (prefBdd φ hk) (not_mem_prefBdd_self φ hk) (prefBdd_symm φ hk)

instance graphBddDecidable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    DecidableRel (graphBdd φ hk).Adj :=
  listGraphDecidable (prefBdd φ hk) (not_mem_prefBdd_self φ hk) (prefBdd_symm φ hk)

/-- The bounded-degree strict preference profile `profileBdd(φ, k)`. -/
def profileBdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (graphBdd φ hk) :=
  listProfile (prefBdd φ hk) (prefBdd_nodup φ hk) (not_mem_prefBdd_self φ hk) (prefBdd_symm φ hk)

/-- Every vertex in `graphBdd φ hk` has degree at most `3 * k + 2`. -/
theorem graphBdd_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    (graphBdd φ hk).degree x ≤ 3 * k + 2 := by
  have hdeg : (graphBdd φ hk).degree x = (prefBdd φ hk x).length := by
    convert listGraph_degree_eq_length (prefBdd φ hk) (prefBdd_nodup φ hk)
      (not_mem_prefBdd_self φ hk) (prefBdd_symm φ hk) x
  rw [hdeg]
  exact prefBdd_length_le φ hk x

/-- At `k = 2`, every vertex in `graphBdd` has degree at most `8`. -/
theorem graphBdd_degree_le_eight (φ : Formula) (x : VBdd φ 2) :
    (graphBdd φ (by omega : 2 ≤ 2)).degree x ≤ 8 :=
  graphBdd_degree_le φ (by omega) x

/-! ## Section 4: Pad Rank Properties and Per-Copy Pad Containment (Lemma 1) -/

private theorem idxOf_app_left {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hx : x = a
    · subst hx; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hx
      simp only [hbeq, cond_false]
      rcases List.mem_cons.mp h with rfl | hxs
      · exact absurd rfl hx
      · exact congrArg (· + 1) (ih hxs)

private theorem idxOf_app_right {α : Type*} [BEq α] [LawfulBEq α] {a : α} {l₁ l₂ : List α}
    (h : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hxs : a ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    have hbeq : (x == a) = false := beq_false_of_ne hx
    simp only [List.cons_append, List.idxOf_cons, hbeq, cond_false, List.length_cons, ih hxs]
    omega

private theorem idxOf_eq_decEq {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (l : List α) :
    @List.idxOf α instBEqOfDecidableEq a l = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have h1 : (@BEq.beq α instBEqOfDecidableEq x a) = false := decide_eq_false h
      have h2 : (x == a) = false := beq_false_of_ne h
      simp [h1, h2, ih]

private theorem rank_eq_idxOf_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    {x y : VBdd φ k} (h : y ∈ prefBdd φ hk x) :
    (profileBdd φ hk).rank x y = (prefBdd φ hk x).idxOf y + 1 := by
  simp only [profileBdd, listProfile_rank]
  rw [listRank_of_mem (prefBdd φ hk) (not_mem_prefBdd_self φ hk) h, idxOf_eq_decEq]

private theorem rank_self_eq_length_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    (profileBdd φ hk).rank x x = (prefBdd φ hk x).length + 1 := by
  simp only [profileBdd, listProfile_rank, listRank_self]

theorem pad_mate_adj (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : RealV φ) (p : PadIdx k) :
    (graphBdd φ hk).Adj (Sum.inr (u, p)) (Sum.inr (u, padMate p)) := by
  rcases p with ⟨r, e⟩
  change Sum.inr (u, (r, !e)) ∈ prefBdd φ hk (Sum.inr (u, (r, e)))
  simp [prefBdd]

theorem pad_mate_rank (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : RealV φ) (p : PadIdx k) :
    (profileBdd φ hk).rank (Sum.inr (u, p)) (Sum.inr (u, padMate p)) = 1 := by
  rcases p with ⟨r, e⟩
  change (profileBdd φ hk).rank (Sum.inr (u, (r, e))) (Sum.inr (u, (r, !e))) = 1
  have hmem : Sum.inr (u, (r, !e)) ∈ prefBdd φ hk (Sum.inr (u, (r, e))) := pad_mate_adj φ hk u (r, e)
  rw [rank_eq_idxOf_add_one φ hk hmem]
  simp [prefBdd]

theorem pad_self_rank_gt (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : RealV φ) (p : PadIdx k) :
    k < (profileBdd φ hk).rank (Sum.inr (u, p)) (Sum.inr (u, p)) := by
  rcases p with ⟨r, e⟩
  rw [rank_self_eq_length_add_one]
  simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, List.length_map,
    length_sameParityPads hk]
  omega

theorem pad_top_asymm (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : RealV φ) (p : PadIdx k)
    (y : VBdd φ k)
    (hadj : (graphBdd φ hk).Adj (Sum.inr (u, p)) y)
    (hne : y ≠ Sum.inr (u, padMate p))
    (hrk : (profileBdd φ hk).rank (Sum.inr (u, p)) y ≤ k) :
    ∃ q : PadIdx k, y = Sum.inr (u, q) ∧
      k < (profileBdd φ hk).rank (Sum.inr (u, q)) (Sum.inr (u, p)) := by
  rcases p with ⟨r, e⟩
  have hmem : y ∈ prefBdd φ hk (Sum.inr (u, (r, e))) := hadj
  rw [rank_eq_idxOf_add_one φ hk hmem] at hrk
  have hidx_le : (prefBdd φ hk (Sum.inr (u, (r, e)))).idxOf y ≤ k - 1 := by omega
  have hne_mate : y ≠ Sum.inr (u, (r, !e)) := hne
  have hmem_head : y ∈ [Sum.inr (u, (r, !e))] ++
      (sameParityPads k hk r e).map (fun q => (Sum.inr (u, q) : VBdd φ k)) := by
    by_contra hnot
    have hidx_ge : ([Sum.inr (u, (r, !e))] ++
        (sameParityPads k hk r e).map (fun q => (Sum.inr (u, q) : VBdd φ k))).length ≤
        (prefBdd φ hk (Sum.inr (u, (r, e)))).idxOf y := by
      simp only [prefBdd]
      rw [idxOf_app_right hnot]
      omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      length_sameParityPads hk] at hidx_ge
    omega
  have hmem_sp : y ∈ (sameParityPads k hk r e).map (fun q => (Sum.inr (u, q) : VBdd φ k)) := by
    simp only [List.mem_append, List.mem_singleton] at hmem_head
    rcases hmem_head with rfl | hsp
    · exact absurd rfl hne_mate
    · exact hsp
  have hidx_sp : (prefBdd φ hk (Sum.inr (u, (r, e)))).idxOf y =
      1 + ((sameParityPads k hk r e).map (fun q => (Sum.inr (u, q) : VBdd φ k))).idxOf y := by
    simp only [prefBdd]
    rw [idxOf_app_left hmem_head, idxOf_app_right (by simp [hne_mate])]
    simp
  rw [hidx_sp] at hidx_le
  set lmap := (sameParityPads k hk r e).map (fun q => (Sum.inr (u, q) : VBdd φ k))
  set t := lmap.idxOf y
  have ht_lt_len : t < lmap.length := List.idxOf_lt_length_iff.mpr hmem_sp
  have ht_lt : t < 2 * k - 2 := by simpa [lmap, length_sameParityPads hk] using ht_lt_len
  have ht_le : t ≤ k - 2 := by omega
  have hy_eq : y = lmap[t]'ht_lt_len := (getElem_idxOf_beq ht_lt_len).symm
  have hget_map : lmap[t]'ht_lt_len =
      Sum.inr (u, (⟨(r.val + t + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, e)) := by
    simp [lmap, sameParityPads]
  rw [hget_map] at hy_eq
  set r' : Fin (2 * k - 1) := ⟨(r.val + t + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨(r', e), hy_eq, ?_⟩
  have hmem_rev : Sum.inr (u, (r, e)) ∈ prefBdd φ hk (Sum.inr (u, (r', e))) :=
    prefBdd_symm φ hk (Sum.inr (u, (r, e))) (Sum.inr (u, (r', e))) (hy_eq ▸ hmem)
  rw [rank_eq_idxOf_add_one φ hk hmem_rev]
  set t' := (2 * k - 3) - t
  have ht'_lt : t' < 2 * k - 2 := by omega
  have hr_eq : (⟨(r'.val + t' + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k - 1)) = r := by
    apply Fin.ext
    dsimp only [r']
    have hm1 : ((r.val + t + 1) % (2 * k - 1) + t' + 1) % (2 * k - 1) =
        (r.val + t + 1 + t' + 1) % (2 * k - 1) := by
      rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    rw [hm1]
    have hsum : r.val + t + 1 + t' + 1 = r.val + (2 * k - 1) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hsp_mem : (r, e) ∈ sameParityPads k hk r' e := by
    rw [← hr_eq]
    unfold sameParityPads
    rw [List.mem_map]
    exact ⟨t', List.mem_range.mpr ht'_lt, rfl⟩
  have hne_mate_rev : (Sum.inr (u, (r, e)) : VBdd φ k) ≠ Sum.inr (u, (r', !e)) := by
    intro h; have := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2
    cases e <;> simp at this
  have hmem_head_rev : Sum.inr (u, (r, e)) ∈
      [Sum.inr (u, (r', !e))] ++ (sameParityPads k hk r' e).map (fun q => (Sum.inr (u, q) : VBdd φ k)) := by
    simp only [List.mem_append, List.mem_map]
    right; exact ⟨(r, e), hsp_mem, rfl⟩
  have hidx_rev : (prefBdd φ hk (Sum.inr (u, (r', e)))).idxOf (Sum.inr (u, (r, e))) = 1 + t' := by
    simp only [prefBdd]
    rw [idxOf_app_left hmem_head_rev, idxOf_app_right (by simp [hne_mate_rev])]
    simp only [List.length_singleton]
    congr 1
    have hlt' : t' < ((sameParityPads k hk r' e).map (fun q => (Sum.inr (u, q) : VBdd φ k))).length := by
      simp [length_sameParityPads hk, ht'_lt]
    have hnd' : ((sameParityPads k hk r' e).map (fun q => (Sum.inr (u, q) : VBdd φ k))).Nodup :=
      (nodup_sameParityPads hk r' e).map (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)
    have hget' : ((sameParityPads k hk r' e).map (fun q => (Sum.inr (u, q) : VBdd φ k)))[t']'hlt' =
        Sum.inr (u, (r, e)) := by
      simp only [List.getElem_map, sameParityPads, List.getElem_range]
      exact congrArg (fun x => Sum.inr (u, (x, e))) hr_eq
    rw [← hget']
    exact nodup_idxOf_getElem hnd' t' hlt'
  rw [hidx_rev]
  omega

/-- Per-copy Lemma 1 (Pad Containment): in any `k`-stable matching `μ` of `(graphBdd, profileBdd)`,
every private pad `(u, p)` is matched inside its own private copy `{u} × PadIdx k`. -/
theorem pad_containment_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (u : RealV φ) (p : PadIdx k) :
    ∃ q : PadIdx k, μ.1 (Sum.inr (u, p)) = Sum.inr (u, q) := by
  let D : Finset (PadIdx k) :=
    Finset.univ.filter fun q => μ.1 (Sum.inr (u, q)) ≠ Sum.inr (u, padMate q)
  let G : Finset (PadIdx k) :=
    D.filter fun q => (profileBdd φ hk).rank (Sum.inr (u, q)) (μ.1 (Sum.inr (u, q))) ≤ k
  let B : Finset (PadIdx k) :=
    D.filter fun q => ¬((profileBdd φ hk).rank (Sum.inr (u, q)) (μ.1 (Sum.inr (u, q))) ≤ k)
  have hmate_B_to_G : ∀ q ∈ B, padMate q ∈ G := by
    intro q hq
    simp only [B, D, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
    rcases hq with ⟨hneq, hgt⟩
    simp only [G, D, Finset.mem_filter, Finset.mem_univ, true_and]
    have hneq_m : μ.1 (Sum.inr (u, padMate q)) ≠ Sum.inr (u, padMate (padMate q)) := by
      rw [padMate_padMate]
      intro heq
      have := congrArg μ.1 heq
      rw [μ.2] at this
      exact hneq this.symm
    refine ⟨hneq_m, ?_⟩
    by_contra hgt_m
    push_neg at hgt_m
    apply hstab.2 (Sum.inr (u, q)) (Sum.inr (u, padMate q))
    refine ⟨pad_mate_adj φ hk u q, hneq, ?_, ?_⟩
    · rw [pad_mate_rank φ hk u q]; omega
    · have hm := pad_mate_rank φ hk u (padMate q)
      rw [padMate_padMate] at hm
      rw [hm]; omega
  have hB_le_G : B.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn padMate (fun q hq => hmate_B_to_G q hq) ?_
    intro q₁ _ q₂ _ heq
    have := congrArg padMate heq
    simpa using this
  have hG_to_B : ∀ q ∈ G, ∃ q' ∈ B, μ.1 (Sum.inr (u, q)) = Sum.inr (u, q') := by
    intro q hq
    simp only [G, D, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨hneq, hle⟩
    have hself_ne : μ.1 (Sum.inr (u, q)) ≠ Sum.inr (u, q) := by
      intro heq
      rw [heq] at hle
      have := pad_self_rank_gt φ hk u q
      omega
    have hadj : (graphBdd φ hk).Adj (Sum.inr (u, q)) (μ.1 (Sum.inr (u, q))) := by
      rcases hstab.1 (Sum.inr (u, q)) with hself | ha
      · exact absurd hself hself_ne
      · exact ha
    rcases pad_top_asymm φ hk u q (μ.1 (Sum.inr (u, q))) hadj hneq hle with ⟨q', hyeq, hgt'⟩
    refine ⟨q', ?_, hyeq⟩
    simp only [B, D, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hmu_q' : μ.1 (Sum.inr (u, q')) = Sum.inr (u, q) := by
      rw [← hyeq, μ.2]
    rw [hmu_q']
    refine ⟨?_, hgt'⟩
    intro hmate
    have := pad_mate_rank φ hk u q'
    rw [← hmate] at this
    omega
  let f : PadIdx k → PadIdx k := fun q =>
    if hq : q ∈ G then (hG_to_B q hq).choose else q
  have hf_mem : ∀ q ∈ G, f q ∈ B := by
    intro q hq
    simp only [f, dif_pos hq]
    exact (hG_to_B q hq).choose_spec.1
  have hf_eq : ∀ q ∈ G, μ.1 (Sum.inr (u, q)) = Sum.inr (u, f q) := by
    intro q hq
    simp only [f, dif_pos hq]
    exact (hG_to_B q hq).choose_spec.2
  have hf_inj : Set.InjOn f (G : Set (PadIdx k)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hf_eq q₁ hq₁
    have h2 := hf_eq q₂ hq₂
    rw [heq] at h1
    have h3 : μ.1 (Sum.inr (u, q₁)) = μ.1 (Sum.inr (u, q₂)) := h1.trans h2.symm
    have h4 := congrArg μ.1 h3
    rw [μ.2, μ.2] at h4
    exact (Prod.mk.inj (Sum.inr.inj h4)).2
  have himg_eq : G.image f = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      exact hf_mem q hq
    · rw [Finset.card_image_of_injOn hf_inj]
      exact hB_le_G
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ G
    · exact ⟨f p, hf_eq p hpG⟩
    · have hpB : p ∈ B := by
        simp only [G, Finset.mem_filter, not_and] at hpG
        simp only [B, Finset.mem_filter]
        exact ⟨hpD, hpG hpD⟩
      rw [← himg_eq, Finset.mem_image] at hpB
      rcases hpB with ⟨q, hqG, hfq⟩
      have hmq : μ.1 (Sum.inr (u, q)) = Sum.inr (u, p) := by
        rw [← hfq]; exact hf_eq q hqG
      refine ⟨q, ?_⟩
      rw [← hmq, μ.2]
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, hpD⟩

/-- Corollary of Per-Copy Lemma 1: in any `k`-stable matching `μ`, every real vertex
is matched to a real vertex (possibly itself). -/
theorem real_matched_real_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (u : RealV φ) :
    ∃ w : RealV φ, μ.1 (Sum.inl u) = Sum.inl w := by
  cases hmu : μ.1 (Sum.inl u) with
  | inl w => exact ⟨w, rfl⟩
  | inr up =>
    rcases up with ⟨w, p⟩
    rcases pad_containment_bdd φ hk μ hstab w p with ⟨q, hq⟩
    have hback : μ.1 (Sum.inr (w, p)) = Sum.inl u := by rw [← hmu, μ.2]
    rw [hback] at hq
    exact absurd hq Sum.inl_ne_inr

/-! ## Section 5: Real-Vertex Ranks, Clause & Variable Rigidity, and Backward Soundness -/

private theorem not_mem_privPads_inl (φ : Formula) {k : ℕ} (u w : RealV φ) (ls : List (PadIdx k)) :
    Sum.inl w ∉ privPads φ u ls := by
  rw [mem_privPads_iff]
  rintro ⟨_, _, h⟩
  exact Sum.inl_ne_inr h

private theorem length_privPads (φ : Formula) {k : ℕ} (u : RealV φ) (ls : List (PadIdx k)) :
    (privPads φ u ls).length = ls.length := List.length_map _

/-- Exact ranks and neighbor classifications for clause vertices `d_c, b_c, c_c, w_{c,j}`. -/
private theorem rank_d_w (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) (j : Fin 3) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .w j))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .w j))) ≤ 3 := by
  have hm : Sum.inl (Sum.inr (c, .w j)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .d))) := by
    fin_cases j <;> simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  have h01 : (Sum.inl (Sum.inr (c, ClauseNode.w 0)) : VBdd φ k) ≠ Sum.inl (Sum.inr (c, .w 1)) := by simp
  have h02 : (Sum.inl (Sum.inr (c, ClauseNode.w 0)) : VBdd φ k) ≠ Sum.inl (Sum.inr (c, .w 2)) := by simp
  have h12 : (Sum.inl (Sum.inr (c, ClauseNode.w 1)) : VBdd φ k) ≠ Sum.inl (Sum.inr (c, .w 2)) := by simp
  fin_cases j
  · simp [prefBdd]
  · simp [prefBdd, List.idxOf_cons, beq_false_of_ne h01]
  · simp [prefBdd, List.idxOf_cons, beq_false_of_ne h02, beq_false_of_ne h12]

private theorem rank_d_b (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .b))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .b))) = k + 3 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inr (c, .b)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .d))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_left (by simp), idxOf_app_left (by simp),
      idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, List.idxOf_cons_self]
  omega

private theorem rank_d_c (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .c))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .c))) = 2 * k + 3 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inr (c, .c)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .d))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, List.idxOf_cons_self]
  omega

private theorem rank_d_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .d))) = 3 * k + 3 := by
  have hk1 : 1 ≤ k := by omega
  rw [rank_self_eq_length_add_one]
  simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
  omega

private theorem rank_b_c (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .c))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .c))) = 1 := by
  have hm : Sum.inl (Sum.inr (c, .c)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .b))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp [prefBdd]

private theorem rank_b_d (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .d))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .d))) = k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inr (c, .d)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .b))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_left (by simp),
      idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, List.idxOf_cons_self]
  omega

private theorem rank_b_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .b))) = 3 * k := by
  have hk1 : 1 ≤ k := by omega
  rw [rank_self_eq_length_add_one]
  simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
  omega

private theorem rank_c_d (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .c))) (Sum.inl (Sum.inr (c, .d))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .c))) (Sum.inl (Sum.inr (c, .d))) = 1 := by
  have hm : Sum.inl (Sum.inr (c, .d)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .c))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp [prefBdd]

private theorem rank_c_b (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .c))) (Sum.inl (Sum.inr (c, .b))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .c))) (Sum.inl (Sum.inr (c, .b))) = k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inr (c, .b)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .c))) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_left (by simp),
      idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, List.idxOf_cons_self]
  omega

private theorem rank_c_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (c : Fin φ.clauses.length) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .c))) (Sum.inl (Sum.inr (c, .c))) = 3 * k := by
  have hk1 : 1 ≤ k := by omega
  rw [rank_self_eq_length_add_one]
  simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
  omega

private theorem rank_w_other (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin φ.clauses.length) (j j' : Fin 3) (hne : j' ≠ j) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inr (c, .w j'))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inr (c, .w j'))) ≤ 2 := by
  have hj : j' = wNext j ∨ j' = wPrev j := by fin_cases j <;> fin_cases j' <;> simp_all [wNext, wPrev]
  have hm : Sum.inl (Sum.inr (c, .w j')) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .w j))) := by
    rcases hj with rfl | rfl <;> simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  rcases hj with rfl | rfl
  · simp [prefBdd]
  · have hnw : wNext j ≠ wPrev j := wNext_ne_wPrev j
    simp only [prefBdd]
    rw [idxOf_app_left (by simp), idxOf_app_left (by simp), idxOf_app_left (by simp),
        idxOf_app_left (by simp), idxOf_app_left (by simp)]
    simp [List.idxOf_cons, beq_false_of_ne (fun h => hnw (ClauseNode.w.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2))]

private theorem rank_w_port (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inl (portOf φ c j))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inl (portOf φ c j))) = k + 2 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inl (portOf φ c j)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .w j))) := by
    simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_left (by simp), idxOf_app_left (by simp),
      idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, List.idxOf_cons_self]
  omega

private theorem rank_w_d (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inr (c, .d))) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inr (c, .d))) = 2 * k + 2 := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inr (c, .d)) ∈ prefBdd φ hk (Sum.inl (Sum.inr (c, .w j))) := by
    simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp only [prefBdd]
  rw [idxOf_app_left (by simp), idxOf_app_right (by simp [not_mem_privPads_inl])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, List.idxOf_cons_self]
  omega

private theorem rank_w_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inr (c, .w j))) = 3 * k + 2 := by
  have hk1 : 1 ≤ k := by omega
  rw [rank_self_eq_length_add_one]
  simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
  omega

private theorem rank_u_v (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inl ⟨v, i, true⟩)) (Sum.inl (Sum.inl ⟨v, i, false⟩)) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, true⟩)) (Sum.inl (Sum.inl ⟨v, i, false⟩)) = 1 := by
  have hm : Sum.inl (Sum.inl ⟨v, i, false⟩) ∈ prefBdd φ hk (Sum.inl (Sum.inl ⟨v, i, true⟩)) := by
    simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp [prefBdd]

private theorem rank_v_unext (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inl ⟨v, i, false⟩))
      (Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, false⟩))
      (Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)) = 1 := by
  have hm : Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩) ∈
      prefBdd φ hk (Sum.inl (Sum.inl ⟨v, i, false⟩)) := by
    simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  simp [prefBdd]

private theorem rank_u_vprev (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inl ⟨v, i, true⟩))
      (Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, true⟩))
      (Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)) =
      2 * k + (occWList φ k ⟨v, i, true⟩).length := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩) ∈
      prefBdd φ hk (Sum.inl (Sum.inl ⟨v, i, true⟩)) := by simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  have hne : (Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩) : VBdd φ k) ≠
      Sum.inl (Sum.inl ⟨v, i, false⟩) := by
    intro h
    have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2)).1
    exact cycPrev_ne (two_le_varLen φ v) i hi
  have hnot_occ : Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩) ∉
      occWList φ k ⟨v, i, true⟩ := by
    rw [mem_occWList_iff]; rintro ⟨_, _, _, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
  simp only [prefBdd]
  rw [idxOf_app_left (by simp),
      idxOf_app_right (by simp [hne, not_mem_privPads_inl, hnot_occ])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, List.idxOf_cons_self]
  omega

private theorem rank_v_u (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (graphBdd φ hk).Adj (Sum.inl (Sum.inl ⟨v, i, false⟩)) (Sum.inl (Sum.inl ⟨v, i, true⟩)) ∧
    (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, false⟩)) (Sum.inl (Sum.inl ⟨v, i, true⟩)) =
      2 * k + (occWList φ k ⟨v, i, false⟩).length := by
  have hk1 : 1 ≤ k := by omega
  have hm : Sum.inl (Sum.inl ⟨v, i, true⟩) ∈ prefBdd φ hk (Sum.inl (Sum.inl ⟨v, i, false⟩)) := by
    simp [prefBdd]
  refine ⟨hm, ?_⟩
  rw [rank_eq_idxOf_add_one φ hk hm]
  have hne : (Sum.inl (Sum.inl ⟨v, i, true⟩) : VBdd φ k) ≠
      Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩) := by
    intro h
    have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2)).1
    exact cycNext_ne (two_le_varLen φ v) i hi.symm
  have hnot_occ : Sum.inl (Sum.inl ⟨v, i, true⟩) ∉ occWList φ k ⟨v, i, false⟩ := by
    rw [mem_occWList_iff]; rintro ⟨_, _, _, h⟩; exact Sum.inl_ne_inr (Sum.inl.inj h)
  simp only [prefBdd]
  rw [idxOf_app_left (by simp),
      idxOf_app_right (by simp [hne, not_mem_privPads_inl, hnot_occ])]
  simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
    length_padIdxP0 hk1, length_padIdxP1 hk1, List.idxOf_cons_self]
  omega

private theorem rank_var_self (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (x : VarV φ) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl x)) =
      3 * k + (occWList φ k x).length := by
  have hk1 : 1 ≤ k := by omega
  rcases x with ⟨v, i, pol⟩
  rw [rank_self_eq_length_add_one]
  cases pol <;>
  · simp only [prefBdd, List.length_append, List.length_cons, List.length_nil, length_privPads,
      length_padIdxP0 hk1, length_padIdxP1 hk1, length_padIdxP2 hk1]
    omega

private theorem rank_port_w (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (profileBdd φ hk).rank (Sum.inl (Sum.inl (portOf φ c j))) (Sum.inl (Sum.inr (c, .w j))) = k + 1 ∧
    (occWList φ k (portOf φ c j)).length = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hocc : occOf φ (portOf φ c j) = some (c, j) := occOf_portOf φ c j
  have hocc_list : occWList φ k (portOf φ c j) = [Sum.inl (Sum.inr (c, .w j))] := by
    unfold occWList; rw [hocc]
  refine ⟨?_, by rw [hocc_list]; rfl⟩
  have hm : Sum.inl (Sum.inr (c, .w j)) ∈ prefBdd φ hk (Sum.inl (Sum.inl (portOf φ c j))) :=
    prefBdd_symm φ hk _ _ (rank_w_port φ hk c j).1
  rw [rank_eq_idxOf_add_one φ hk hm]
  rcases hp : portOf φ c j with ⟨v, i, pol⟩
  rw [hp] at hocc_list
  cases pol <;>
  · simp only [prefBdd]
    rw [hocc_list]
    rw [idxOf_app_left (by simp), idxOf_app_left (by simp), idxOf_app_left (by simp),
        idxOf_app_right (by simp [not_mem_privPads_inl])]
    simp only [List.length_append, List.length_cons, List.length_nil, length_privPads,
      length_padIdxP0 hk1, List.idxOf_cons_self]
    omega

/-- Partner classification for real vertices under any `k`-stable matching `μ` (using Lemma 1 + `hstab.1`). -/
private theorem real_partner_self_or_mem (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (u : RealV φ) :
    μ.1 (Sum.inl u) = Sum.inl u ∨
      (∃ w : RealV φ, μ.1 (Sum.inl u) = Sum.inl w ∧ Sum.inl w ∈ prefBdd φ hk (Sum.inl u)) := by
  rcases real_matched_real_bdd φ hk μ hstab u with ⟨w, hw⟩
  rcases hstab.1 (Sum.inl u) with hself | hadj
  · exact Or.inl hself
  · rw [hw] at hadj
    exact Or.inr ⟨w, hw, hadj⟩

/-- Lemma 2 (Clause Gadget Rigidity) for `profileBdd`. -/
theorem clause_rigidity_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (c : Fin φ.clauses.length) :
    (∃ j : Fin 3,
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .w j)) ∧
      μ.1 (Sum.inl (Sum.inr (c, .w (wNext j)))) = Sum.inl (Sum.inr (c, .w (wPrev j)))) ∧
    μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .c)) := by
  -- Helper: possible partners of d, b, c
  have hd_cases : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .d)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .w 0)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .w 1)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .w 2)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .b)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .c)) := by
    rcases real_partner_self_or_mem φ hk μ hstab (Sum.inr (c, .d)) with hself | ⟨w, hw, hmem⟩
    · exact Or.inl hself
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_mem_privPads_inl, Sum.inl.injEq] at hmem
      rcases hmem with (((rfl | rfl | rfl) | rfl) | rfl) <;> rw [hw] <;> tauto
  have hb_cases : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .b)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .c)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .d)) := by
    rcases real_partner_self_or_mem φ hk μ hstab (Sum.inr (c, .b)) with hself | ⟨w, hw, hmem⟩
    · exact Or.inl hself
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_mem_privPads_inl, Sum.inl.injEq] at hmem
      rcases hmem with rfl | rfl <;> rw [hw] <;> tauto
  have hc_cases : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .c)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .d)) ∨
      μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .b)) := by
    rcases real_partner_self_or_mem φ hk μ hstab (Sum.inr (c, .c)) with hself | ⟨w, hw, hmem⟩
    · exact Or.inl hself
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_mem_privPads_inl, Sum.inl.injEq] at hmem
      rcases hmem with rfl | rfl <;> rw [hw] <;> tauto
  -- Step 1: d_c is matched to some w_{c,j}
  have hd_w : ∃ j : Fin 3, μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .w j)) := by
    rcases hd_cases with hd_self | hd0 | hd1 | hd2 | hd_b | hd_c
    · -- d is single: b and c cannot match d
      exfalso
      rcases hb_cases with hb_self | hb_c | hb_d
      · -- b is single -> {d, b} blocks
        apply hstab.2 (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .b)))
        refine ⟨(rank_d_b φ hk c).1, by rw [hd_self]; simp, ?_, ?_⟩
        · rw [hd_self, (rank_d_b φ hk c).2, rank_d_self φ hk c]; omega
        · rw [hb_self, (rank_b_d φ hk c).2, rank_b_self φ hk c]; omega
      · -- b matched to c -> c matched to b -> {d, c} blocks
        have hc_b : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .b)) := by
          rw [← hb_c, μ.2]
        apply hstab.2 (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .c)))
        refine ⟨(rank_d_c φ hk c).1, by rw [hd_self]; simp, ?_, ?_⟩
        · rw [hd_self, (rank_d_c φ hk c).2, rank_d_self φ hk c]; omega
        · rw [hc_b, (rank_c_d φ hk c).2, (rank_c_b φ hk c).2]; omega
      · have : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .b)) := by
          rw [← hb_d, μ.2]
        rw [hd_self] at this; simp at this
    · exact ⟨0, hd0⟩
    · exact ⟨1, hd1⟩
    · exact ⟨2, hd2⟩
    · -- d matched to b -> c is single -> {b, c} blocks
      exfalso
      have hb_d : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .d)) := by
        rw [← hd_b, μ.2]
      have hc_self : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .c)) := by
        rcases hc_cases with h | hc_d | hc_b
        · exact h
        · have : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .c)) := by
            rw [← hc_d, μ.2]
          rw [hd_b] at this; simp at this
        · have : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .c)) := by
            rw [← hc_b, μ.2]
          rw [hb_d] at this; simp at this
      apply hstab.2 (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .c)))
      refine ⟨(rank_b_c φ hk c).1, by rw [hb_d]; simp, ?_, ?_⟩
      · rw [hb_d, (rank_b_c φ hk c).2, (rank_b_d φ hk c).2]; omega
      · rw [hc_self, (rank_c_b φ hk c).2, rank_c_self φ hk c]; omega
    · -- d matched to c -> b is single -> {d, b} blocks
      exfalso
      have hc_d : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .d)) := by
        rw [← hd_c, μ.2]
      have hb_self : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .b)) := by
        rcases hb_cases with h | hb_c | hb_d
        · exact h
        · have : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .b)) := by
            rw [← hb_c, μ.2]
          rw [hc_d] at this; simp at this
        · have : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .b)) := by
            rw [← hb_d, μ.2]
          rw [hd_c] at this; simp at this
      apply hstab.2 (Sum.inl (Sum.inr (c, .d))) (Sum.inl (Sum.inr (c, .b)))
      refine ⟨(rank_d_b φ hk c).1, by rw [hd_c]; simp, ?_, ?_⟩
      · rw [hd_c, (rank_d_b φ hk c).2, (rank_d_c φ hk c).2]; omega
      · rw [hb_self, (rank_b_d φ hk c).2, rank_b_self φ hk c]; omega
  rcases hd_w with ⟨j, hdj⟩
  -- Step 2: b_c matched to c_c
  have hbc : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .c)) := by
    rcases hb_cases with hb_self | hb_c | hb_d
    · exfalso
      have hc_self : μ.1 (Sum.inl (Sum.inr (c, .c))) = Sum.inl (Sum.inr (c, .c)) := by
        rcases hc_cases with h | hc_d | hc_b
        · exact h
        · have : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .c)) := by
            rw [← hc_d, μ.2]
          rw [hdj] at this; simp at this
        · have : μ.1 (Sum.inl (Sum.inr (c, .b))) = Sum.inl (Sum.inr (c, .c)) := by
            rw [← hc_b, μ.2]
          rw [hb_self] at this; simp at this
      apply hstab.2 (Sum.inl (Sum.inr (c, .b))) (Sum.inl (Sum.inr (c, .c)))
      refine ⟨(rank_b_c φ hk c).1, by rw [hb_self]; simp, ?_, ?_⟩
      · rw [hb_self, (rank_b_c φ hk c).2, rank_b_self φ hk c]; omega
      · rw [hc_self, (rank_c_b φ hk c).2, rank_c_self φ hk c]; omega
    · exact hb_c
    · exfalso
      have : μ.1 (Sum.inl (Sum.inr (c, .d))) = Sum.inl (Sum.inr (c, .b)) := by
        rw [← hb_d, μ.2]
      rw [hdj] at this; simp at this
  -- Step 3: w_{c, wNext j} matched to w_{c, wPrev j}
  have hww : μ.1 (Sum.inl (Sum.inr (c, .w (wNext j)))) = Sum.inl (Sum.inr (c, .w (wPrev j))) := by
    by_contra hne
    have hrank_ge : ∀ t : Fin 3, t ≠ j →
        μ.1 (Sum.inl (Sum.inr (c, .w t))) ≠ Sum.inl (Sum.inr (c, .w (wNext j))) →
        μ.1 (Sum.inl (Sum.inr (c, .w t))) ≠ Sum.inl (Sum.inr (c, .w (wPrev j))) →
        k + 2 ≤ (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w t))) (μ.1 (Sum.inl (Sum.inr (c, .w t)))) := by
      intro t htj hne1 hne2
      rcases real_partner_self_or_mem φ hk μ hstab (Sum.inr (c, .w t)) with hself | ⟨w, hw, hmem⟩
      · rw [hself, rank_w_self φ hk c t]; omega
      · rw [hw]
        simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          not_mem_privPads_inl, Sum.inl.injEq] at hmem
        rcases hmem with (((rfl | rfl) | rfl) | rfl)
        · have hwt : wNext t = j ∨ wNext t = wNext j ∨ wNext t = wPrev j := by
            fin_cases j <;> fin_cases t <;> simp_all [wNext, wPrev]
          rcases hwt with ht1 | ht1 | ht1
          · exfalso
            have : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .w t)) := by
              rw [← ht1, ← hw, μ.2]
            have hwj : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .d)) := by
              rw [← hdj, μ.2]
            rw [hwj] at this; simp at this
          · exact absurd (ht1 ▸ hw) hne1
          · exact absurd (ht1 ▸ hw) hne2
        · have hwt : wPrev t = j ∨ wPrev t = wNext j ∨ wPrev t = wPrev j := by
            fin_cases j <;> fin_cases t <;> simp_all [wNext, wPrev]
          rcases hwt with ht1 | ht1 | ht1
          · exfalso
            have : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .w t)) := by
              rw [← ht1, ← hw, μ.2]
            have hwj : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .d)) := by
              rw [← hdj, μ.2]
            rw [hwj] at this; simp at this
          · exact absurd (ht1 ▸ hw) hne1
          · exact absurd (ht1 ▸ hw) hne2
        · rw [(rank_w_port φ hk c t).2]
        · rw [(rank_w_d φ hk c t).2]; omega
    have hne_sym : μ.1 (Sum.inl (Sum.inr (c, .w (wPrev j)))) ≠ Sum.inl (Sum.inr (c, .w (wNext j))) := by
      intro heq
      have := congrArg μ.1 heq
      rw [μ.2] at this
      exact hne this.symm
    have hge1 : k + 2 ≤ (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w (wNext j))))
        (μ.1 (Sum.inl (Sum.inr (c, .w (wNext j))))) := by
      by_cases hself1 : μ.1 (Sum.inl (Sum.inr (c, .w (wNext j)))) = Sum.inl (Sum.inr (c, .w (wNext j)))
      · rw [hself1, rank_w_self φ hk c (wNext j)]; omega
      · exact hrank_ge (wNext j) (wNext_ne j) hself1 hne
    have hge2 : k + 2 ≤ (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w (wPrev j))))
        (μ.1 (Sum.inl (Sum.inr (c, .w (wPrev j))))) := by
      by_cases hself2 : μ.1 (Sum.inl (Sum.inr (c, .w (wPrev j)))) = Sum.inl (Sum.inr (c, .w (wPrev j)))
      · rw [hself2, rank_w_self φ hk c (wPrev j)]; omega
      · exact hrank_ge (wPrev j) (wPrev_ne j) hne_sym hself2
    have h12 := rank_w_other φ hk c (wNext j) (wPrev j) (wNext_ne_wPrev j).symm
    have h21 := rank_w_other φ hk c (wPrev j) (wNext j) (wNext_ne_wPrev j)
    apply hstab.2 (Sum.inl (Sum.inr (c, .w (wNext j)))) (Sum.inl (Sum.inr (c, .w (wPrev j))))
    exact ⟨h12.1, hne, by omega, by omega⟩
  exact ⟨⟨j, hdj, hww⟩, hbc⟩

/-- Corollary of Lemma 2: no variable vertex is matched to a clause vertex `w_{c,j}`. -/
private theorem var_not_matched_w_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (x : VarV φ) (c : Fin φ.clauses.length) (j : Fin 3) :
    μ.1 (Sum.inl (Sum.inl x)) ≠ Sum.inl (Sum.inr (c, .w j)) := by
  intro heq
  have hw : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inl x) := by
    rw [← heq, μ.2]
  rcases (clause_rigidity_bdd φ hk μ hstab c).1 with ⟨j0, hdj, hww⟩
  have hj : j = j0 ∨ j = wNext j0 ∨ j = wPrev j0 := by
    fin_cases j <;> fin_cases j0 <;> simp [wNext, wPrev]
  rcases hj with rfl | rfl | rfl
  · have : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .d)) := by rw [← hdj, μ.2]
    rw [hw] at this; exact Sum.inl_ne_inr (Sum.inl.inj this)
  · rw [hw] at hww; exact Sum.inl_ne_inr (Sum.inl.inj hww)
  · have : μ.1 (Sum.inl (Sum.inr (c, .w (wPrev j0)))) = Sum.inl (Sum.inr (c, .w (wNext j0))) := by
      rw [← hww, μ.2]
    rw [hw] at this; exact Sum.inl_ne_inr (Sum.inl.inj this)

/-- Lemma 3 (Variable Cycle Rigidity) for `profileBdd`. -/
theorem var_rigidity_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ)
    (v : Fin φ.numVars) :
    (∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) = Sum.inl (Sum.inl ⟨v, i, false⟩)) ∨
    (∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) =
        Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)) := by
  -- Helper: partner of u_{v,i} is self, v_{v,i}, or v_{v,i-1}
  have hu_cases : ∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) = Sum.inl (Sum.inl ⟨v, i, true⟩) ∨
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) = Sum.inl (Sum.inl ⟨v, i, false⟩) ∨
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) =
        Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩) := by
    intro i
    rcases real_partner_self_or_mem φ hk μ hstab (Sum.inl ⟨v, i, true⟩) with hself | ⟨w, hw, hmem⟩
    · exact Or.inl hself
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_mem_privPads_inl, mem_occWList_iff, Sum.inl.injEq] at hmem
      rcases hmem with (rfl | ⟨c, j, _, rfl⟩) | rfl
      · rw [hw]; exact Or.inr (Or.inl rfl)
      · exfalso; exact var_not_matched_w_bdd φ hk μ hstab _ c j hw
      · rw [hw]; exact Or.inr (Or.inr rfl)
  -- Helper: partner of v_{v,i} is self, u_{v,i+1}, or u_{v,i}
  have hv_cases : ∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) = Sum.inl (Sum.inl ⟨v, i, false⟩) ∨
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) =
        Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩) ∨
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) = Sum.inl (Sum.inl ⟨v, i, true⟩) := by
    intro i
    rcases real_partner_self_or_mem φ hk μ hstab (Sum.inl ⟨v, i, false⟩) with hself | ⟨w, hw, hmem⟩
    · exact Or.inl hself
    · simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        not_mem_privPads_inl, mem_occWList_iff, Sum.inl.injEq] at hmem
      rcases hmem with (rfl | ⟨c, j, _, rfl⟩) | rfl
      · rw [hw]; exact Or.inr (Or.inl rfl)
      · exfalso; exact var_not_matched_w_bdd φ hk μ hstab _ c j hw
      · rw [hw]; exact Or.inr (Or.inr rfl)
  -- Step 1: v_{v,i} is not single (else {u_{v,i}, v_{v,i}} k-blocks)
  have hv_not_self : ∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) ≠ Sum.inl (Sum.inl ⟨v, i, false⟩) := by
    intro i hv_self
    have hu_ne_v : μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) ≠ Sum.inl (Sum.inl ⟨v, i, false⟩) := by
      intro h
      have : μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) = Sum.inl (Sum.inl ⟨v, i, true⟩) := by
        rw [← h, μ.2]
      rw [hv_self] at this; simp at this
    have hu_rk : k + 1 ≤ (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, true⟩))
        (μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩))) := by
      rcases hu_cases i with h | h | h
      · rw [h, rank_var_self φ hk]; omega
      · exact absurd h hu_ne_v
      · rw [h, (rank_u_vprev φ hk v i).2]; omega
    apply hstab.2 (Sum.inl (Sum.inl ⟨v, i, true⟩)) (Sum.inl (Sum.inl ⟨v, i, false⟩))
    refine ⟨(rank_u_v φ hk v i).1, hu_ne_v, ?_, ?_⟩
    · rw [(rank_u_v φ hk v i).2]; omega
    · rw [hv_self, (rank_v_u φ hk v i).2, rank_var_self φ hk]; omega
  -- Step 2: Propagation: if μ(u_{v,i}) ≠ v_{v,i}, then μ(v_{v,i}) = u_{v,i+1}
  have hprop : ∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) ≠ Sum.inl (Sum.inl ⟨v, i, false⟩) →
      μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) =
        Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩) := by
    intro i hne
    rcases hv_cases i with hv_self | hv_next | hv_u
    · exact absurd hv_self (hv_not_self i)
    · exact hv_next
    · exfalso
      have : μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) = Sum.inl (Sum.inl ⟨v, i, false⟩) := by
        rw [← hv_u, μ.2]
      exact hne this
  -- Step 3: Iterated propagation around the whole cycle
  have hcycle : ∀ i0 : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i0, true⟩)) ≠ Sum.inl (Sum.inl ⟨v, i0, false⟩) →
      ∀ t : ℕ, μ.1 (Sum.inl (Sum.inl ⟨v, cycAdd (two_le_varLen φ v) i0 t, false⟩)) =
        Sum.inl (Sum.inl ⟨v, cycAdd (two_le_varLen φ v) i0 (t + 1), true⟩) := by
    intro i0 hne0 t
    induction t with
    | zero => exact hprop i0 hne0
    | succ t ih =>
      apply hprop (cycAdd (two_le_varLen φ v) i0 (t + 1))
      have hback : μ.1 (Sum.inl (Sum.inl ⟨v, cycAdd (two_le_varLen φ v) i0 (t + 1), true⟩)) =
          Sum.inl (Sum.inl ⟨v, cycAdd (two_le_varLen φ v) i0 t, false⟩) := by
        rw [← ih, μ.2]
      rw [hback]
      intro heq
      have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj heq))).2)).1
      exact cycNext_ne (two_le_varLen φ v) (cycAdd (two_le_varLen φ v) i0 t) hi.symm
  -- Step 4: Either all u_{v,i} match v_{v,i}, or some doesn't and all v_{v,i} match u_{v,i+1}
  by_cases hall : ∀ i : Fin (varLen φ v),
      μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) = Sum.inl (Sum.inl ⟨v, i, false⟩)
  · exact Or.inl hall
  · push_neg at hall
    rcases hall with ⟨i0, hne0⟩
    right
    intro i
    have ht : ∃ t : ℕ, cycAdd (two_le_varLen φ v) i0 t = i := by
      refine ⟨(i.val + varLen φ v - i0.val) % varLen φ v, ?_⟩
      apply Fin.ext
      rw [cycAdd_val]
      have hi := i.isLt
      have hi0 := i0.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : i0.val + (i.val + varLen φ v - i0.val) = i.val + varLen φ v := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rcases ht with ⟨t, rfl⟩
    exact hcycle i0 hne0 t

/-- Backward soundness: if `(graphBdd, profileBdd)` has a `k`-stable matching, then `φ` is satisfiable. -/
theorem soundness_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (μ : Matching (VBdd φ k))
    (hstab : IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ) :
    φ.Satisfiable := by
  let α : Fin φ.numVars → Bool := fun v =>
    decide (μ.1 (Sum.inl (Sum.inl ⟨v, ⟨0, by have := two_le_varLen φ v; omega⟩, true⟩)) =
      Sum.inl (Sum.inl ⟨v, ⟨0, by have := two_le_varLen φ v; omega⟩, false⟩))
  refine ⟨α, fun c => ?_⟩
  rcases (clause_rigidity_bdd φ hk μ hstab c).1 with ⟨j, hdj, _⟩
  refine ⟨j, ?_⟩
  have hwj : μ.1 (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .d)) := by
    rw [← hdj, μ.2]
  set lit := φ.clauses[c] j
  set p := portOf φ c j
  have hp_v : p.1 = lit.1 := rfl
  have hp_pol : p.2.2 = lit.2 := rfl
  rcases hpeq : p with ⟨v, i, pol⟩
  have hv_eq : v = lit.1 := by rw [← hp_v, hpeq]
  have hpol_eq : pol = lit.2 := by rw [← hp_pol, hpeq]
  have hpeq' : portOf φ c j = ⟨v, i, pol⟩ := hpeq
  have hrank_p_w := rank_port_w φ hk c j
  rw [hpeq'] at hrank_p_w
  -- Check α v = pol by ruling out the contradictory state of X_v
  have hα_eq : α v = pol := by
    rcases var_rigidity_bdd φ hk μ hstab v with hT | hF
    · have hαT : α v = true := by simp [α, hT]
      cases pol
      · exfalso
        have hmu_v : μ.1 (Sum.inl (Sum.inl ⟨v, i, false⟩)) = Sum.inl (Sum.inl ⟨v, i, true⟩) := by
          rw [← hT i, μ.2]
        apply hstab.2 (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inl ⟨v, i, false⟩))
        refine ⟨hpeq' ▸ (rank_w_port φ hk c j).1, by rw [hwj]; simp, ?_, ?_⟩
        · rw [hwj, (rank_w_d φ hk c j).2]
          have hwp := (rank_w_port φ hk c j).2
          rw [hpeq'] at hwp; rw [hwp]; omega
        · rw [hmu_v, hrank_p_w.1, (rank_v_u φ hk v i).2, hrank_p_w.2]; omega
      · exact hαT
    · have hαF : α v = false := by
        simp only [α, decide_eq_false_iff_not]
        intro h0
        have hback : μ.1 (Sum.inl (Sum.inl ⟨v, ⟨0, by have := two_le_varLen φ v; omega⟩, false⟩)) =
            Sum.inl (Sum.inl ⟨v, ⟨0, by have := two_le_varLen φ v; omega⟩, true⟩) := by
          rw [← h0, μ.2]
        have hfn := hF ⟨0, by have := two_le_varLen φ v; omega⟩
        rw [hback] at hfn
        have hi := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj hfn))).2)).1
        exact cycNext_ne (two_le_varLen φ v) ⟨0, by have := two_le_varLen φ v; omega⟩ hi.symm
      cases pol
      · exact hαF
      · exfalso
        have hmu_u : μ.1 (Sum.inl (Sum.inl ⟨v, i, true⟩)) =
            Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩) := by
          have hfn := hF (cycPrev (two_le_varLen φ v) i)
          rw [cycNext_cycPrev] at hfn
          rw [← hfn, μ.2]
        apply hstab.2 (Sum.inl (Sum.inr (c, .w j))) (Sum.inl (Sum.inl ⟨v, i, true⟩))
        refine ⟨hpeq' ▸ (rank_w_port φ hk c j).1, by rw [hwj]; simp, ?_, ?_⟩
        · rw [hwj, (rank_w_d φ hk c j).2]
          have hwp := (rank_w_port φ hk c j).2
          rw [hpeq'] at hwp; rw [hwp]; omega
        · rw [hmu_u, hrank_p_w.1, (rank_u_vprev φ hk v i).2, hrank_p_w.2]; omega
  unfold evalLit
  rw [← hv_eq, ← hpol_eq, hα_eq]
  simp

/-! ## Section 6: Forward Completeness and Main Bounded-Degree Theorems -/

/-- Forward completeness: if `φ` is satisfiable, then `(graphBdd φ hk, profileBdd φ hk)` admits
a `k`-stable matching for every `k ≥ 2`. -/
private theorem fin3_eq_wPrev_of_ne (a b : Fin 3) (h1 : b ≠ a) (h2 : b ≠ wNext a) :
    b = wPrev a := by
  fin_cases a <;> fin_cases b <;> simp_all [wNext, wPrev]

theorem completeness_bdd (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (hsat : φ.Satisfiable) :
    ∃ μ : Matching (VBdd φ k), IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ := by
  rcases hsat with ⟨α, hα⟩
  let jc : Fin φ.clauses.length → Fin 3 := fun c => (hα c).choose
  have hjc_sat : ∀ c : Fin φ.clauses.length, evalLit α (φ.clauses[c] (jc c)) = true :=
    fun c => (hα c).choose_spec
  let f : VBdd φ k → VBdd φ k := fun x =>
    match x with
    | Sum.inr (u, p) => Sum.inr (u, padMate p)
    | Sum.inl (Sum.inl ⟨v, i, true⟩) =>
        if α v then Sum.inl (Sum.inl ⟨v, i, false⟩)
        else Sum.inl (Sum.inl ⟨v, cycPrev (two_le_varLen φ v) i, false⟩)
    | Sum.inl (Sum.inl ⟨v, i, false⟩) =>
        if α v then Sum.inl (Sum.inl ⟨v, i, true⟩)
        else Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩)
    | Sum.inl (Sum.inr (c, .b)) => Sum.inl (Sum.inr (c, .c))
    | Sum.inl (Sum.inr (c, .c)) => Sum.inl (Sum.inr (c, .b))
    | Sum.inl (Sum.inr (c, .d)) => Sum.inl (Sum.inr (c, .w (jc c)))
    | Sum.inl (Sum.inr (c, .w j)) =>
        if j = jc c then Sum.inl (Sum.inr (c, .d))
        else if j = wNext (jc c) then Sum.inl (Sum.inr (c, .w (wPrev (jc c))))
        else Sum.inl (Sum.inr (c, .w (wNext (jc c))))
  have hf_invol : Function.Involutive f := by
    intro x
    rcases x with u | ⟨u, p⟩
    · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
      · cases pol <;>
        · by_cases hv : α v <;> simp [f, hv, cycNext_cycPrev, cycPrev_cycNext]
      · cases nd with
        | b => simp [f]
        | c => simp [f]
        | d => simp [f]
        | w j =>
          have h1 : wNext (jc c) ≠ jc c := wNext_ne (jc c)
          have h2 : wPrev (jc c) ≠ jc c := wPrev_ne (jc c)
          have h3 : wPrev (jc c) ≠ wNext (jc c) := (wNext_ne_wPrev (jc c)).symm
          by_cases hj1 : j = jc c
          · subst hj1; simp [f]
          · by_cases hj2 : j = wNext (jc c)
            · subst hj2; simp [f, h1, h2, h3]
            · have hj3 : j = wPrev (jc c) := fin3_eq_wPrev_of_ne (jc c) j hj1 hj2
              subst hj3; simp only [f, h1, h2, h3, ↓reduceIte]
    · simp [f]
  let μ : Matching (VBdd φ k) := ⟨Equiv.ofBijective f hf_invol.bijective, hf_invol⟩
  have hmu : ∀ x, μ.1 x = f x := fun _ => rfl
  -- Helper: non-chosen w_{c,j} gets rank <= 2
  have hw_nonchosen_rk : ∀ (c : Fin φ.clauses.length) (j : Fin 3), j ≠ jc c →
      (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .w j))) (f (Sum.inl (Sum.inr (c, .w j)))) ≤ 2 := by
    intro c j hne
    by_cases hj2 : j = wNext (jc c)
    · subst hj2
      have hfx : f (Sum.inl (Sum.inr (c, .w (wNext (jc c))))) =
          Sum.inl (Sum.inr (c, .w (wPrev (jc c)))) := by
        simp only [f, wNext_ne, ↓reduceIte]
      rw [hfx]
      exact (rank_w_other φ hk c (wNext (jc c)) (wPrev (jc c)) (wNext_ne_wPrev (jc c)).symm).2
    · have hj3 : j = wPrev (jc c) := fin3_eq_wPrev_of_ne (jc c) j hne hj2
      have hfx : f (Sum.inl (Sum.inr (c, .w j))) = Sum.inl (Sum.inr (c, .w (wNext (jc c)))) := by
        simp only [f, hne, hj2, ↓reduceIte]
      rw [hfx]
      exact (rank_w_other φ hk c j (wNext (jc c)) (by rw [hj3]; exact wNext_ne_wPrev (jc c))).2
  -- Helper: chosen port portOf c (jc c) gets rank 1
  have hport_chosen_rk : ∀ c : Fin φ.clauses.length,
      (profileBdd φ hk).rank (Sum.inl (Sum.inl (portOf φ c (jc c))))
        (f (Sum.inl (Sum.inl (portOf φ c (jc c))))) = 1 := by
    intro c
    have hsat_c := hjc_sat c
    unfold evalLit at hsat_c
    have hα_eq : α (φ.clauses[c] (jc c)).1 = (φ.clauses[c] (jc c)).2 := by simpa using hsat_c
    rcases hp : portOf φ c (jc c) with ⟨v, i, pol⟩
    have hv_eq : v = (φ.clauses[c] (jc c)).1 := by
      have : (portOf φ c (jc c)).1 = (φ.clauses[c] (jc c)).1 := rfl
      rw [hp] at this; exact this
    have hpol_eq : pol = (φ.clauses[c] (jc c)).2 := by
      have : (portOf φ c (jc c)).2.2 = (φ.clauses[c] (jc c)).2 := rfl
      rw [hp] at this; exact this
    rw [← hv_eq, ← hpol_eq] at hα_eq
    cases pol
    · simp only [f, hα_eq, Bool.false_eq_true, ↓reduceIte]
      exact (rank_v_unext φ hk v i).2
    · simp only [f, hα_eq, ↓reduceIte]
      exact (rank_u_v φ hk v i).2
  -- Helper: acceptability of μ (every vertex is matched to a neighbor)
  have hacc : ∀ x : VBdd φ k, μ.1 x = x ∨ (graphBdd φ hk).Adj x (μ.1 x) := by
    intro x
    right
    rw [hmu]
    rcases x with u | ⟨u, p⟩
    · rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
      · cases pol
        · by_cases hv : α v
          · simp only [f, hv, ↓reduceIte]; exact (rank_v_u φ hk v i).1
          · simp only [f, hv]; exact (rank_v_unext φ hk v i).1
        · by_cases hv : α v
          · simp only [f, hv, ↓reduceIte]; exact (rank_u_v φ hk v i).1
          · simp only [f, hv]; exact (rank_u_vprev φ hk v i).1
      · cases nd with
        | b => exact (rank_b_c φ hk c).1
        | c => exact (rank_c_b φ hk c).1
        | d => exact (rank_d_w φ hk c (jc c)).1
        | w j =>
          by_cases hj1 : j = jc c
          · subst hj1; simp only [f, ↓reduceIte]; exact (rank_w_d φ hk c (jc c)).1
          · by_cases hj2 : j = wNext (jc c)
            · subst hj2; simp only [f, wNext_ne, ↓reduceIte]
              exact (rank_w_other φ hk c (wNext (jc c)) (wPrev (jc c)) (wNext_ne_wPrev _).symm).1
            · have hj3 : j = wPrev (jc c) := fin3_eq_wPrev_of_ne (jc c) j hj1 hj2
              simp only [f, hj1, hj2, ↓reduceIte]
              exact (rank_w_other φ hk c j (wNext (jc c)) (by rw [hj3]; exact wNext_ne_wPrev _)).1
    · exact pad_mate_adj φ hk u p
  -- Helper: no k-blocking pair
  refine ⟨μ, hacc, fun x y hb => ?_⟩
  rcases hb with ⟨hadj, hne, hgain_x, hgain_y⟩
  have hpos_x : 1 ≤ (profileBdd φ hk).rank x y := (profileBdd φ hk).rank_pos x y hadj
  have hpos_y : 1 ≤ (profileBdd φ hk).rank y x := (profileBdd φ hk).rank_pos y x ((graphBdd φ hk).symm hadj)
  rw [hmu] at hne hgain_x hgain_y
  rcases x with u | ⟨u, p⟩
  · rcases y with w | ⟨w, q⟩
    · -- Real-real edge: Sum.inl w ∈ prefBdd φ hk (Sum.inl u)
      have hmem : Sum.inl w ∈ prefBdd φ hk (Sum.inl u) := hadj
      rcases u with ⟨v, i, pol⟩ | ⟨c, nd⟩
      · cases pol
        · -- u = v_{v,i}
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_mem_privPads_inl, mem_occWList_iff, Sum.inl.injEq] at hmem
          rcases hmem with (rfl | ⟨c, j, hocc, rfl⟩) | rfl
          · by_cases hv : α v
            · have hfy : (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩))
                  (f (Sum.inl (Sum.inl ⟨v, cycNext (two_le_varLen φ v) i, true⟩))) = 1 := by
                simp only [f, hv, ↓reduceIte]; exact (rank_u_v φ hk v _).2
              omega
            · apply hne; simp [f, hv]
          · by_cases hj : j = jc c
            · subst hj
              have hp : portOf φ c (jc c) = ⟨v, i, false⟩ := portOf_occOf φ _ c (jc c) hocc
              have hfx := hport_chosen_rk c
              rw [hp] at hfx; omega
            · have hfy := hw_nonchosen_rk c j hj; omega
          · by_cases hv : α v
            · apply hne; simp [f, hv]
            · have hfx : (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, false⟩))
                  (f (Sum.inl (Sum.inl ⟨v, i, false⟩))) = 1 := by
                simp only [f, hv]; exact (rank_v_unext φ hk v i).2
              omega
        · -- u = u_{v,i}
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_mem_privPads_inl, mem_occWList_iff, Sum.inl.injEq] at hmem
          rcases hmem with (rfl | ⟨c, j, hocc, rfl⟩) | rfl
          · by_cases hv : α v
            · apply hne; simp [f, hv]
            · have hfy : (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, false⟩))
                  (f (Sum.inl (Sum.inl ⟨v, i, false⟩))) = 1 := by
                simp only [f, hv]; exact (rank_v_unext φ hk v i).2
              omega
          · by_cases hj : j = jc c
            · subst hj
              have hp : portOf φ c (jc c) = ⟨v, i, true⟩ := portOf_occOf φ _ c (jc c) hocc
              have hfx := hport_chosen_rk c
              rw [hp] at hfx; omega
            · have hfy := hw_nonchosen_rk c j hj; omega
          · by_cases hv : α v
            · have hfx : (profileBdd φ hk).rank (Sum.inl (Sum.inl ⟨v, i, true⟩))
                  (f (Sum.inl (Sum.inl ⟨v, i, true⟩))) = 1 := by
                simp only [f, hv, ↓reduceIte]; exact (rank_u_v φ hk v i).2
              omega
            · apply hne; simp [f, hv]
      · cases nd with
        | b =>
          have hfx : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .b)))
              (f (Sum.inl (Sum.inr (c, .b)))) = 1 := (rank_b_c φ hk c).2
          omega
        | c =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_mem_privPads_inl, Sum.inl.injEq] at hmem
          rcases hmem with rfl | rfl
          · have hfy : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d)))
                (f (Sum.inl (Sum.inr (c, .d)))) ≤ 3 := (rank_d_w φ hk c (jc c)).2
            have hyx : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d)))
                (Sum.inl (Sum.inr (c, .c))) = 2 * k + 3 := (rank_d_c φ hk c).2
            omega
          · exact hne rfl
        | d =>
          simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            not_mem_privPads_inl, Sum.inl.injEq] at hmem
          rcases hmem with (((rfl | rfl | rfl) | rfl) | rfl)
          · by_cases h0 : (0 : Fin 3) = jc c
            · exact hne (by simp [f, h0])
            · have := hw_nonchosen_rk c 0 h0; omega
          · by_cases h1 : (1 : Fin 3) = jc c
            · exact hne (by simp [f, h1])
            · have := hw_nonchosen_rk c 1 h1; omega
          · by_cases h2 : (2 : Fin 3) = jc c
            · exact hne (by simp [f, h2])
            · have := hw_nonchosen_rk c 2 h2; omega
          · have hfy : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .b)))
                (f (Sum.inl (Sum.inr (c, .b)))) = 1 := (rank_b_c φ hk c).2
            omega
          · have hfx : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d)))
                (f (Sum.inl (Sum.inr (c, .d)))) ≤ 3 := (rank_d_w φ hk c (jc c)).2
            have hxy : (profileBdd φ hk).rank (Sum.inl (Sum.inr (c, .d)))
                (Sum.inl (Sum.inr (c, .c))) = 2 * k + 3 := (rank_d_c φ hk c).2
            omega
        | w j =>
          by_cases hj : j = jc c
          · subst hj
            simp only [prefBdd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              not_mem_privPads_inl, Sum.inl.injEq] at hmem
            rcases hmem with (((rfl | rfl) | rfl) | rfl)
            · have := hw_nonchosen_rk c (wNext (jc c)) (wNext_ne (jc c)); omega
            · have := hw_nonchosen_rk c (wPrev (jc c)) (wPrev_ne (jc c)); omega
            · have := hport_chosen_rk c; omega
            · exact hne (by simp [f])
          · have := hw_nonchosen_rk c j hj; omega
    · -- y is a pad: gets rank 1
      have hfy : (profileBdd φ hk).rank (Sum.inr (w, q)) (f (Sum.inr (w, q))) = 1 :=
        pad_mate_rank φ hk w q
      omega
  · -- x is a pad: gets rank 1
    have hfx : (profileBdd φ hk).rank (Sum.inr (u, p)) (f (Sum.inr (u, p))) = 1 :=
      pad_mate_rank φ hk u p
    omega

/-- Main Bounded-Degree T1 Equivalence (`Δ ≤ 3k + 2`, every fixed `k ≥ 2`):
`φ` is satisfiable iff `(graphBdd φ hk, profileBdd φ hk)` admits a `k`-stable matching. -/
theorem exists_isKStable_bounded_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (VBdd φ k), IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ) ↔
      φ.Satisfiable :=
  ⟨fun ⟨μ, hstab⟩ => soundness_bdd φ hk μ hstab, completeness_bdd φ hk⟩

/-- `k = 2` specialization (`Δ ≤ 8`). -/
theorem exists_is2Stable_bounded_iff (φ : Formula) :
    (∃ μ : Matching (VBdd φ 2),
      IsKStable (graphBdd φ (by omega)) (profileBdd φ (by omega)).rank 2 μ) ↔ φ.Satisfiable :=
  exists_isKStable_bounded_iff φ (by omega)

end Roommates.Complexity.Bounded
