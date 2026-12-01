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
# NP-Completeness of `k`-Stable Matching for Every Fixed `k ≥ 2`

For every integer `k ≥ 2`, we give an explicit linear-size reduction from 3-SAT (`Formula.Satisfiable`)
to the existence of a `k`-stable matching in the rank-improvement model (`RoommatesGraph.Defs`,
`RoommatesEven.Upstream`), covering BOTH:
1. **T1 (Incomplete preference lists)**: `exists_isKStable_incomplete_iff` using
   `graphInc φ _` and `profileInc φ _ : GraphProfile (graphInc φ _)` (plus `k = 2` specialization
   `exists_is2Stable_incomplete_iff`). Note: in `graphInc`, each real vertex lists all `4k - 2` pads
   and each pad lists all real vertices, so degrees grow with `|V|`; bounded-degree T1 (`Δ ≤ 3k + 2`)
   is treated separately.
2. **T2 (Complete preference lists, `G = K_N`)**: `exists_isKStable_complete_iff` using
   `profileComp φ _ : GraphProfile ⊤`, and `exists_isKStable_completeProfile_iff` using
   `completeProfileOfFormula φ _ : CompleteProfile (Fintype.card (V φ k))` (plus `k = 2`
   specialization `exists_is2Stable_completeProfile_iff`).

The vertex set `V φ k` has exact cardinality `card_V_eq : Fintype.card (V φ k) =
4 * φ.numVars + 12 * φ.clauses.length + (4 * k - 2)` (and `card_V_le`).

External facts not formalized in Lean (needed to conclude NP-completeness):
(i) 3-SAT is NP-complete (external theorem);
(ii) the reduction map `φ ↦ (graphInc/profileInc, profileComp)` is computable in polynomial time
     (by inspection of the explicit constructive lists and linear size `card_V_eq`);
(iii) `k-STABLE` belongs to NP (by inspection: checking `IsKStable` takes `O(|V|^2)` time).
-/

namespace Roommates.Complexity

/-! ## Section 1: Preference-List Profile Builder and CompleteProfile Bridge -/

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
      rw [listRank_of_mem pref hirrefl h]
      omega)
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
      rw [← hg1, ← hg2]
      simp only [hidx])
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

/-- Build a `GraphProfile ⊤` directly from complete nodup irreflexive preference lists. -/
def completeListProfile [Fintype α] [DecidableEq α] (pref : α → List α)
    (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x)
    (hcomp : ∀ x y, y ≠ x → y ∈ pref x) :
    GraphProfile (⊤ : SimpleGraph α) :=
  GraphProfile.ofSurj (listRank pref)
    (fun x => by simp [listRank_self])
    (fun x y h => by
      have hm : y ∈ pref x := hcomp x y (Ne.symm h)
      rw [listRank_of_mem pref hirrefl hm]; omega)
    (fun x y h => by
      have hm : y ∈ pref x := hcomp x y (Ne.symm h)
      rw [listRank_of_mem pref hirrefl hm, listRank_self]
      have hlt : (pref x).idxOf y < (pref x).length := List.idxOf_lt_length_iff.mpr hm
      omega)
    (fun x y y' hy hy' heq => by
      have hmy : y ∈ pref x := hcomp x y (Ne.symm hy)
      have hmy' : y' ∈ pref x := hcomp x y' (Ne.symm hy')
      rw [listRank_of_mem pref hirrefl hmy, listRank_of_mem pref hirrefl hmy'] at heq
      have hidx : (pref x).idxOf y = (pref x).idxOf y' := by omega
      have hlt1 : (pref x).idxOf y < (pref x).length := List.idxOf_lt_length_iff.mpr hmy
      have hlt2 : (pref x).idxOf y' < (pref x).length := List.idxOf_lt_length_iff.mpr hmy'
      have hg1 : (pref x)[(pref x).idxOf y]'hlt1 = y := List.getElem_idxOf hlt1
      have hg2 : (pref x)[(pref x).idxOf y']'hlt2 = y' := List.getElem_idxOf hlt2
      rw [← hg1, ← hg2]
      simp only [hidx])
    (fun x r h1 h2 => by
      rw [listRank_self] at h2
      have hr : r - 1 < (pref x).length := by omega
      have hmem : (pref x)[r - 1]'hr ∈ pref x := List.getElem_mem hr
      have hne : x ≠ (pref x)[r - 1]'hr := fun heq => by
        rw [← heq] at hmem; exact hirrefl x hmem
      refine ⟨(pref x)[r - 1]'hr, hne, ?_⟩
      rw [listRank_of_mem pref hirrefl hmem]
      have hidx : (pref x).idxOf ((pref x)[r - 1]'hr) = r - 1 :=
        nodup_idxOf_getElem (hnodup x) (r - 1) hr
      omega)

@[simp] theorem completeListProfile_rank [Fintype α] [DecidableEq α] (pref : α → List α)
    (hnodup : ∀ x, (pref x).Nodup)
    (hirrefl : ∀ x, x ∉ pref x)
    (hcomp : ∀ x y, y ≠ x → y ∈ pref x) :
    (completeListProfile pref hnodup hirrefl hcomp).rank = listRank pref := rfl

theorem idxOf_append_left [DecidableEq α] {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a :=
  List.idxOf_append_of_mem h

theorem idxOf_append_right [DecidableEq α] {a : α} {l₁ l₂ : List α} (h : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a :=
  List.idxOf_append_of_notMem h

theorem idxOf_lt_of_mem_left [DecidableEq α] {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a < l₁.length := by
  rw [List.idxOf_append_of_mem h]
  exact List.idxOf_lt_length_iff.mpr h

theorem le_idxOf_of_notMem_left [DecidableEq α] {b : α} {l₁ l₂ : List α} (h : b ∉ l₁) :
    l₁.length ≤ (l₁ ++ l₂).idxOf b := by
  rw [List.idxOf_append_of_notMem h]
  omega

private theorem top_degree_eq [Fintype α] [DecidableEq α] (x : α) :
    (⊤ : SimpleGraph α).degree x = Fintype.card α - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (⊤ : SimpleGraph α).neighborFinset x = Finset.univ.erase x := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- Convert any `GraphProfile (⊤ : SimpleGraph α)` to an upstream `CompleteProfile (Fintype.card α)`
along an equivalence `e : Fin (Fintype.card α) ≃ α`, preserving `IsKStable`. -/
noncomputable def graphProfileTopToComplete [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α))
    (e : Fin (Fintype.card α) ≃ α) : CompleteProfile (Fintype.card α) where
  rank i :=
    Equiv.ofBijective
      (fun j => ⟨p.rank (e i) (e j) - 1, by
        have hdeg : (⊤ : SimpleGraph α).degree (e i) = Fintype.card α - 1 := top_degree_eq (e i)
        have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e i⟩
        by_cases h : e i = e j
        · rw [← h, p.rank_self, hdeg]; omega
        · have hle := p.rank_le (e i) (e j) h
          have hpos := p.rank_pos (e i) (e j) h
          omega⟩)
      ((Finite.injective_iff_bijective).mp fun j₁ j₂ heq => by
        have hv : p.rank (e i) (e j₁) - 1 = p.rank (e i) (e j₂) - 1 :=
          congrArg Fin.val heq
        have hpos1 : 1 ≤ p.rank (e i) (e j₁) := by
          by_cases h : e i = e j₁
          · rw [← h, p.rank_self]; omega
          · exact p.rank_pos (e i) (e j₁) h
        have hpos2 : 1 ≤ p.rank (e i) (e j₂) := by
          by_cases h : e i = e j₂
          · rw [← h, p.rank_self]; omega
          · exact p.rank_pos (e i) (e j₂) h
        have hr : p.rank (e i) (e j₁) = p.rank (e i) (e j₂) := by omega
        apply e.injective
        by_cases h1 : e i = e j₁ <;> by_cases h2 : e i = e j₂
        · rw [← h1, ← h2]
        · rw [← h1, p.rank_self] at hr
          have := p.rank_le (e i) (e j₂) h2; omega
        · rw [← h2, p.rank_self] at hr
          have := p.rank_le (e i) (e j₁) h1; omega
        · exact p.rank_inj (e i) (e j₁) (e j₂) h1 h2 hr)
  self_last i := by
    have hdeg : (⊤ : SimpleGraph α).degree (e i) = Fintype.card α - 1 := top_degree_eq (e i)
    have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e i⟩
    show p.rank (e i) (e i) - 1 + 1 = Fintype.card α
    rw [p.rank_self, hdeg]
    omega

theorem graphProfileTopToComplete_partnerRank [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α))
    (e : Fin (Fintype.card α) ≃ α) (i j : Fin (Fintype.card α)) :
    (graphProfileTopToComplete p e).partnerRank i j = p.rank (e i) (e j) := by
  unfold CompleteProfile.partnerRank graphProfileTopToComplete
  dsimp only [Equiv.ofBijective_apply]
  have hpos : 1 ≤ p.rank (e i) (e j) := by
    by_cases h : e i = e j
    · rw [← h, p.rank_self]; omega
    · exact p.rank_pos (e i) (e j) h
  omega

/-- Transport existence of a `k`-stable matching between `GraphProfile ⊤` and `CompleteProfile`. -/
theorem exists_isKStable_completeProfile_iff_top [Fintype α] [DecidableEq α]
    (p : GraphProfile (⊤ : SimpleGraph α))
    (e : Fin (Fintype.card α) ≃ α) (k : ℕ) :
    (∃ μ : Matching (Fin (Fintype.card α)),
        IsKStable ⊤ (graphProfileTopToComplete p e).partnerRank k μ) ↔
      (∃ μ : Matching α, IsKStable ⊤ p.rank k μ) := by
  constructor
  · rintro ⟨μ, _, hnb⟩
    let μ' : Matching α := ⟨e.symm.trans (μ.val.trans e), fun x => by
      simp only [Equiv.trans_apply]
      rw [e.symm_apply_apply, μ.property, e.apply_symm_apply]⟩
    refine ⟨μ', fun x => by
      by_cases h : μ'.val x = x
      · exact Or.inl h
      · exact Or.inr (Ne.symm h), ?_⟩
    intro x y ⟨hxy, hne, h1, h2⟩
    apply hnb (e.symm x) (e.symm y)
    refine ⟨fun heq => hxy (e.symm.injective heq), ?_, ?_, ?_⟩
    · intro heq
      apply hne
      show e (μ.val (e.symm x)) = y
      rw [heq, e.apply_symm_apply]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
        e.apply_symm_apply, e.apply_symm_apply]
      exact h1
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank,
        e.apply_symm_apply, e.apply_symm_apply]
      exact h2
  · rintro ⟨μ, _, hnb⟩
    let μ' : Matching (Fin (Fintype.card α)) := ⟨e.trans (μ.val.trans e.symm), fun i => by
      simp only [Equiv.trans_apply]
      rw [e.apply_symm_apply, μ.property, e.symm_apply_apply]⟩
    refine ⟨μ', fun i => by
      by_cases h : μ'.val i = i
      · exact Or.inl h
      · exact Or.inr (Ne.symm h), ?_⟩
    intro i j ⟨hij, hne, h1, h2⟩
    apply hnb (e i) (e j)
    refine ⟨fun heq => hij (e.injective heq), ?_, ?_, ?_⟩
    · intro heq
      apply hne
      show e.symm (μ.val (e i)) = j
      rw [heq, e.symm_apply_apply]
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h1
      simpa [μ', Equiv.trans_apply] using h1
    · rw [graphProfileTopToComplete_partnerRank, graphProfileTopToComplete_partnerRank] at h2
      simpa [μ', Equiv.trans_apply] using h2

end ListProfile

/-! ## Section 2: 3-SAT Formulas and the Reduction Vertex Set -/

/-- A 3-CNF formula with `numVars` variables and a list of 3-literal clauses.
Each literal `(v, pol)` represents `x_v` when `pol = true` and `¬ x_v` when `pol = false`. -/
structure Formula where
  numVars : ℕ
  clauses : List (Fin 3 → Fin numVars × Bool)

/-- A 3-CNF formula is satisfiable if some truth assignment makes at least one literal true in every clause. -/
def Formula.Satisfiable (φ : Formula) : Prop :=
  ∃ α : Fin φ.numVars → Bool,
    ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, α (φ.clauses[c] j).1 = (φ.clauses[c] j).2

/-- All `(clause, slot)` occurrences in `φ`, in deterministic duplicate-free order. -/
def allOccs (φ : Formula) : List (Fin φ.clauses.length × Fin 3) :=
  (List.finRange φ.clauses.length).flatMap fun c => (List.finRange 3).map (c, ·)

theorem mem_allOccs (φ : Formula) (p : Fin φ.clauses.length × Fin 3) :
    p ∈ allOccs φ := by
  unfold allOccs
  rw [List.mem_flatMap]
  refine ⟨p.1, List.mem_finRange p.1, ?_⟩
  rw [List.mem_map]
  exact ⟨p.2, List.mem_finRange p.2, rfl⟩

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

/-- Cycle half-length for variable `v`: at least `2` and strictly greater than both occurrence counts. -/
def varLen (φ : Formula) (v : Fin φ.numVars) : ℕ :=
  (litOccs φ v true).length + (litOccs φ v false).length + 2

theorem two_le_varLen (φ : Formula) (v : Fin φ.numVars) : 2 ≤ varLen φ v := by
  unfold varLen; omega

/-- Sum of `varLen φ v` over all variables equals `3 * clauses.length + 2 * numVars`. -/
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
      congr 1
      ext p
      simp [mem_litOccs]
    simp_rw [hcard]
    rw [← Finset.card_biUnion]
    · have huniv :
          (Finset.univ.biUnion fun x : Fin φ.numVars × Bool =>
            Finset.univ.filter fun p : Fin φ.clauses.length × Fin 3 => φ.clauses[p.1] p.2 = x) =
          Finset.univ := by
        ext p
        simp
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        length_allOccs]
      omega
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

/-- Pad bank vertices `P_k = Fin (2 * k - 1) × Bool`. -/
abbrev PadV (k : ℕ) := Fin (2 * k - 1) × Bool

/-- Variable cycle vertices `X_v = Fin (varLen φ v) × Bool` (`true` = `u_{v,i}`, `false` = `v_{v,i}`). -/
abbrev VarV (φ : Formula) := Σ v : Fin φ.numVars, Fin (varLen φ v) × Bool

/-- Clause gadget vertices `G_c` for `c : Fin φ.clauses.length`. -/
abbrev ClauseV (φ : Formula) := Fin φ.clauses.length × ClauseNode

/-- Vertex set of the reduction `reduce φ k` (shared by both T1 incomplete and T2 complete). -/
abbrev V (φ : Formula) (k : ℕ) := PadV k ⊕ VarV φ ⊕ ClauseV φ

/-- Exact vertex count of `V φ k`. -/
theorem card_V_eq (φ : Formula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (V φ k) = 4 * φ.numVars + 12 * φ.clauses.length + 4 * k - 2 := by
  simp only [V, PadV, VarV, ClauseV, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, Fintype.card_bool, card_ClauseNode]
  have hvar : ∑ v : Fin φ.numVars, varLen φ v * 2 = (∑ v : Fin φ.numVars, varLen φ v) * 2 := by
    rw [Finset.sum_mul]
  rw [hvar, sum_varLen]
  omega

/-- Linear size bound on the reduction. -/
theorem card_V_le (φ : Formula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (V φ k) ≤ 4 * φ.numVars + 12 * φ.clauses.length + 4 * k := by
  rw [card_V_eq φ k hk]
  omega

/-! ## Section 3: Port Bijection, `ValidRank`, and Unified Proof (Lemmas 1–5) -/

/-- Mate involution on the pad bank `P_k`. -/
def padMate {k : ℕ} (p : PadV k) : PadV k := (p.1, !p.2)

@[simp] theorem padMate_padMate {k : ℕ} (p : PadV k) : padMate (padMate p) = p := by
  rcases p with ⟨r, e⟩; simp [padMate]

theorem padMate_ne {k : ℕ} (p : PadV k) : padMate p ≠ p := by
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
    rw [h1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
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
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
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

/-- Inverse lookup: clause occurrence assigned to variable-cycle vertex `x`, if any. -/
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

theorem portOf_of_occOf_eq_some (φ : Formula) {x : VarV φ} {c : Fin φ.clauses.length} {j : Fin 3}
    (h : occOf φ x = some (c, j)) : portOf φ c j = x := by
  rcases x with ⟨v, i, pol⟩
  unfold occOf at h
  dsimp only at h
  have hlt : i.val < (litOccs φ v pol).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at h
    exact Option.noConfusion h
  rw [List.getElem?_eq_getElem hlt] at h
  have hget : (litOccs φ v pol)[i.val]'hlt = (c, j) := Option.some.inj h
  have hmem : (c, j) ∈ litOccs φ v pol := hget ▸ List.getElem_mem hlt
  have hlit : φ.clauses[c] j = (v, pol) := (mem_litOccs φ v pol (c, j)).mp hmem
  have hidx : (litOccs φ v pol).idxOf (c, j) = i.val := by
    rw [← hget]
    exact nodup_idxOf_getElem (nodup_litOccs φ v pol) i.val hlt
  have hv : (φ.clauses[c] j).1 = v := congrArg Prod.fst hlit
  have hp : (φ.clauses[c] j).2 = pol := congrArg Prod.snd hlit
  have h1 : (portOf φ c j).1 = v := hv
  refine Sigma.ext h1 ?_
  dsimp only [portOf]
  generalize_proofs hlt'
  cases hv
  simp only [heq_eq_eq]
  apply Prod.ext
  · apply Fin.ext
    show (litOccs φ (φ.clauses[c] j).1 (φ.clauses[c] j).2).idxOf (c, j) = i.val
    rw [hp]
    exact hidx
  · exact hp

theorem portOf_inj (φ : Formula) {c₁ c₂ : Fin φ.clauses.length} {j₁ j₂ : Fin 3}
    (h : portOf φ c₁ j₁ = portOf φ c₂ j₂) : c₁ = c₂ ∧ j₁ = j₂ := by
  have h1 := congrArg (occOf φ) h
  rw [occOf_portOf, occOf_portOf] at h1
  exact Prod.mk.inj (Option.some.inj h1)

/-- Convenience vertex constructors. -/
abbrev mkPad {φ : Formula} {k : ℕ} (p : PadV k) : V φ k := Sum.inl p
abbrev mkVar {φ : Formula} {k : ℕ} (x : VarV φ) : V φ k := Sum.inr (Sum.inl x)
abbrev mkU {φ : Formula} {k : ℕ} (v : Fin φ.numVars) (i : Fin (varLen φ v)) : V φ k :=
  Sum.inr (Sum.inl ⟨v, i, true⟩)
abbrev mkV {φ : Formula} {k : ℕ} (v : Fin φ.numVars) (i : Fin (varLen φ v)) : V φ k :=
  Sum.inr (Sum.inl ⟨v, i, false⟩)
abbrev mkClause {φ : Formula} {k : ℕ} (c : Fin φ.clauses.length) (nd : ClauseNode) : V φ k :=
  Sum.inr (Sum.inr (c, nd))

/-- Abstract specification satisfied by BOTH the incomplete-list profile (T1) and the complete-list
profile (T2). Every condition on an arbitrary target `z` is guarded by `z = x ∨ G.Adj x z` (for
matching partners `z = μ x`) or `G.Adj x z` (for candidate blocking edges). -/
structure ValidRank (φ : Formula) (k : ℕ) (G : SimpleGraph (V φ k))
    (rank : V φ k → V φ k → ℕ) : Prop where
  rank_pos : ∀ x y : V φ k, G.Adj x y → 1 ≤ rank x y
  -- Pad bank (P1, P2)
  pad_mate_adj : ∀ p : PadV k, G.Adj (mkPad p) (mkPad (padMate p))
  pad_mate_rank : ∀ p : PadV k, rank (mkPad p) (mkPad (padMate p)) = 1
  pad_self_gt : ∀ p : PadV k, k < rank (mkPad p) (mkPad p)
  pad_top_k : ∀ (p : PadV k) (y : V φ k),
    G.Adj (mkPad p) y → y ≠ mkPad (padMate p) → rank (mkPad p) y ≤ k →
      ∃ q : PadV k, y = mkPad q ∧ k < rank (mkPad q) (mkPad p)
  -- Clause gadget adjacencies
  adj_d_w : ∀ (c : Fin φ.clauses.length) (j : Fin 3),
    G.Adj (mkClause c .d) (mkClause c (.w j))
  adj_d_b : ∀ c : Fin φ.clauses.length, G.Adj (mkClause c .d) (mkClause c .b)
  adj_d_c : ∀ c : Fin φ.clauses.length, G.Adj (mkClause c .d) (mkClause c .c)
  adj_b_c : ∀ c : Fin φ.clauses.length, G.Adj (mkClause c .b) (mkClause c .c)
  adj_w_w : ∀ (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    G.Adj (mkClause c (.w j₁)) (mkClause c (.w j₂))
  adj_w_port : ∀ (c : Fin φ.clauses.length) (j : Fin 3),
    G.Adj (mkClause c (.w j)) (mkVar (portOf φ c j))
  -- Exact ranks / gaps for `d_c, b_c, c_c`
  d_w_lt_other : ∀ (c : Fin φ.clauses.length) (j : Fin 3) (y : V φ k),
    G.Adj (mkClause c .d) y → (∀ j' : Fin 3, y ≠ mkClause c (.w j')) →
      rank (mkClause c .d) (mkClause c (.w j)) < rank (mkClause c .d) y
  d_b_c_gap : ∀ c : Fin φ.clauses.length,
    rank (mkClause c .d) (mkClause c .b) + k ≤ rank (mkClause c .d) (mkClause c .c)
  d_c_out_gap : ∀ (c : Fin φ.clauses.length) (z : V φ k),
    (z = mkClause c .d ∨ G.Adj (mkClause c .d) z) →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ j : Fin 3, z ≠ mkClause c (.w j)) →
    z ≠ mkClause c .b → z ≠ mkClause c .c →
      rank (mkClause c .d) (mkClause c .c) + k ≤ rank (mkClause c .d) z
  b_c_rank_one : ∀ c : Fin φ.clauses.length, rank (mkClause c .b) (mkClause c .c) = 1
  b_c_d_gap : ∀ c : Fin φ.clauses.length,
    rank (mkClause c .b) (mkClause c .c) + k ≤ rank (mkClause c .b) (mkClause c .d)
  b_d_out_gap : ∀ (c : Fin φ.clauses.length) (z : V φ k),
    (z = mkClause c .b ∨ G.Adj (mkClause c .b) z) →
    (∀ p : PadV k, z ≠ mkPad p) → z ≠ mkClause c .c → z ≠ mkClause c .d →
      rank (mkClause c .b) (mkClause c .d) + k ≤ rank (mkClause c .b) z
  c_d_rank_one : ∀ c : Fin φ.clauses.length, rank (mkClause c .c) (mkClause c .d) = 1
  c_d_b_gap : ∀ c : Fin φ.clauses.length,
    rank (mkClause c .c) (mkClause c .d) + k ≤ rank (mkClause c .c) (mkClause c .b)
  c_b_out_gap : ∀ (c : Fin φ.clauses.length) (z : V φ k),
    (z = mkClause c .c ∨ G.Adj (mkClause c .c) z) →
    (∀ p : PadV k, z ≠ mkPad p) → z ≠ mkClause c .d → z ≠ mkClause c .b →
      rank (mkClause c .c) (mkClause c .b) + k ≤ rank (mkClause c .c) z
  -- Exact ranks / gaps for `w_{c, j}`
  w_top_le_two : ∀ (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    rank (mkClause c (.w j₁)) (mkClause c (.w j₂)) ≤ 2
  w_top_gap : ∀ (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3) (z : V φ k),
    j₁ ≠ j₂ → (z = mkClause c (.w j₁) ∨ G.Adj (mkClause c (.w j₁)) z) →
    (∀ p : PadV k, z ≠ mkPad p) → (∀ j₃ : Fin 3, j₃ ≠ j₁ → z ≠ mkClause c (.w j₃)) →
      rank (mkClause c (.w j₁)) (mkClause c (.w j₂)) + k ≤ rank (mkClause c (.w j₁)) z
  w_port_d_gap : ∀ (c : Fin φ.clauses.length) (j : Fin 3),
    rank (mkClause c (.w j)) (mkVar (portOf φ c j)) + k ≤
      rank (mkClause c (.w j)) (mkClause c .d)
  w_d_lt_unacc : ∀ (c : Fin φ.clauses.length) (j : Fin 3) (z : V φ k),
    G.Adj (mkClause c (.w j)) z →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ j' : Fin 3, z ≠ mkClause c (.w j')) →
    z ≠ mkVar (portOf φ c j) → z ≠ mkClause c .d →
      rank (mkClause c (.w j)) (mkClause c .d) < rank (mkClause c (.w j)) z
  -- Variable cycles `u_{v,i}, v_{v,i}` adjacencies and rank gaps
  adj_u_v : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    G.Adj (mkU v i) (mkV v i)
  adj_v_u_next : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    G.Adj (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i))
  u_v_rank_one : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    rank (mkU v i) (mkV v i) = 1
  u_v_vprev_gap : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    rank (mkU v i) (mkV v i) + k ≤ rank (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i))
  u_w_vprev_gap : ∀ (c : Fin φ.clauses.length) (j : Fin 3)
      (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    portOf φ c j = ⟨v, i, true⟩ →
      rank (mkU v i) (mkClause c (.w j)) + k ≤
        rank (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i))
  u_vprev_out_gap : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k),
    (z = mkU v i ∨ G.Adj (mkU v i) z) →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ c : Fin φ.clauses.length, ∀ nd : ClauseNode, z ≠ mkClause c nd) →
    z ≠ mkV v i → z ≠ mkV v (cycPrev (two_le_varLen φ v) i) →
      rank (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) + k ≤ rank (mkU v i) z
  v_unext_rank_one : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    rank (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i)) = 1
  v_unext_u_gap : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    rank (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i)) + k ≤ rank (mkV v i) (mkU v i)
  v_w_u_gap : ∀ (c : Fin φ.clauses.length) (j : Fin 3)
      (v : Fin φ.numVars) (i : Fin (varLen φ v)),
    portOf φ c j = ⟨v, i, false⟩ →
      rank (mkV v i) (mkClause c (.w j)) + k ≤ rank (mkV v i) (mkU v i)
  v_u_out_gap : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k),
    (z = mkV v i ∨ G.Adj (mkV v i) z) →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ c : Fin φ.clauses.length, ∀ nd : ClauseNode, z ≠ mkClause c nd) →
    z ≠ mkU v (cycNext (two_le_varLen φ v) i) → z ≠ mkU v i →
      rank (mkV v i) (mkU v i) + k ≤ rank (mkV v i) z
  -- Non-blocking of unacceptable edges (for forward direction in T2)
  u_vprev_lt_other : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k),
    G.Adj (mkU v i) z →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ c j, portOf φ c j = ⟨v, i, true⟩ → z ≠ mkClause c (.w j)) →
    z ≠ mkV v i → z ≠ mkV v (cycPrev (two_le_varLen φ v) i) →
      rank (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) < rank (mkU v i) z
  v_u_lt_other : ∀ (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k),
    G.Adj (mkV v i) z →
    (∀ p : PadV k, z ≠ mkPad p) →
    (∀ c j, portOf φ c j = ⟨v, i, false⟩ → z ≠ mkClause c (.w j)) →
    z ≠ mkU v (cycNext (two_le_varLen φ v) i) → z ≠ mkU v i →
      rank (mkV v i) (mkU v i) < rank (mkV v i) z
  c_b_lt_other : ∀ (c : Fin φ.clauses.length) (z : V φ k),
    G.Adj (mkClause c .c) z →
    (∀ p : PadV k, z ≠ mkPad p) → z ≠ mkClause c .d → z ≠ mkClause c .b →
      rank (mkClause c .c) (mkClause c .b) < rank (mkClause c .c) z

/-! ### Lemma 1: Pad Containment -/

private theorem card_pair_bound {α : Type*} [DecidableEq α]
    (D G : Finset α) (f : α → α)
    (hinv : ∀ x ∈ D, f (f x) = x)
    (hcover : ∀ x ∈ D, x ∈ G ∨ f x ∈ G) :
    D.card ≤ 2 * G.card := by
  have h1 : D ⊆ G ∪ G.image f := by
    intro x hx
    rcases hcover x hx with hxg | hfxg
    · exact Finset.mem_union_left _ hxg
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f x, hfxg, hinv x hx⟩)
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_union_le G (G.image f)
  have h4 := Finset.card_image_le (s := G) (f := f)
  omega

/-- **Lemma 1 (Pad Containment)**: in any `k`-stable matching `μ`, every pad is matched to a pad. -/
theorem lemma_pad_containment {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ) :
    ∀ p : PadV k, ∃ q : PadV k, μ.val (mkPad p) = mkPad q := by
  classical
  let D : Finset (PadV k) := Finset.univ.filter fun p => μ.val (mkPad p) ≠ mkPad (padMate p)
  let Good : Finset (PadV k) := D.filter fun p => rank (mkPad p) (μ.val (mkPad p)) ≤ k
  have hD_mate : ∀ p ∈ D, padMate p ∈ D := by
    intro p hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro h
    apply hp
    have := congrArg μ.val h
    rw [μ.property, padMate_padMate] at this
    exact this.symm
  have hcover : ∀ p ∈ D, p ∈ Good ∨ padMate p ∈ Good := by
    intro p hp
    by_contra h
    push_neg at h
    rcases h with ⟨hp1, hp2⟩
    have hgt1 : k < rank (mkPad p) (μ.val (mkPad p)) := by
      by_contra hle; exact hp1 (Finset.mem_filter.mpr ⟨hp, Nat.not_lt.mp hle⟩)
    have hgt2 : k < rank (mkPad (padMate p)) (μ.val (mkPad (padMate p))) := by
      by_contra hle; exact hp2 (Finset.mem_filter.mpr ⟨hD_mate p hp, Nat.not_lt.mp hle⟩)
    have hne : μ.val (mkPad p) ≠ mkPad (padMate p) := (Finset.mem_filter.mp hp).2
    apply hμ.2 (mkPad p) (mkPad (padMate p))
    refine ⟨hv.pad_mate_adj p, hne, ?_, ?_⟩
    · rw [hv.pad_mate_rank p]; omega
    · have hm : rank (mkPad (padMate p)) (mkPad p) = 1 := by
        simpa [padMate_padMate] using hv.pad_mate_rank (padMate p)
      rw [hm]; omega
  have hle1 : D.card ≤ 2 * Good.card :=
    card_pair_bound D Good padMate (fun p _ => padMate_padMate p) hcover
  have hgood_img : ∀ p ∈ Good, ∃ q ∈ D \ Good, μ.val (mkPad p) = mkPad q := by
    intro p hp
    have hpD : p ∈ D := (Finset.mem_filter.mp hp).1
    have hple : rank (mkPad p) (μ.val (mkPad p)) ≤ k := (Finset.mem_filter.mp hp).2
    have hne_mate : μ.val (mkPad p) ≠ mkPad (padMate p) := (Finset.mem_filter.mp hpD).2
    have hne_self : μ.val (mkPad p) ≠ mkPad p := by
      intro heq; rw [heq] at hple; have := hv.pad_self_gt p; omega
    have hadj : G.Adj (mkPad p) (μ.val (mkPad p)) :=
      (hμ.1 (mkPad p)).resolve_left hne_self
    obtain ⟨q, hq_eq, hq_gt⟩ := hv.pad_top_k p (μ.val (mkPad p)) hadj hne_mate hple
    refine ⟨q, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hq_eq⟩
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hqm
      have h1 : μ.val (mkPad q) = mkPad p := by rw [← hq_eq, μ.property]
      rw [h1] at hqm
      have hr : rank (mkPad q) (mkPad p) = 1 := by rw [hqm]; exact hv.pad_mate_rank q
      omega
    · intro hqG
      have hle_q := (Finset.mem_filter.mp hqG).2
      have h1 : μ.val (mkPad q) = mkPad p := by rw [← hq_eq, μ.property]
      rw [h1] at hle_q
      omega
  let f : PadV k → V φ k := fun p => μ.val (mkPad p)
  have hsub_img : Good.image f ⊆ (D \ Good).image mkPad := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hfeq⟩ := hgood_img p hp
    exact Finset.mem_image.mpr ⟨q, hq, hfeq.symm⟩
  have hcard_good : (Good.image f).card = Good.card :=
    Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => Sum.inl.inj (μ.val.injective heq)
  have hcard_sdiff : ((D \ Good).image (mkPad (φ := φ))).card = (D \ Good).card :=
    Finset.card_image_of_injOn fun q₁ _ q₂ _ heq => Sum.inl.inj heq
  have hle2 : Good.card ≤ (D \ Good).card := by
    have := Finset.card_le_card hsub_img
    rw [hcard_good, hcard_sdiff] at this; exact this
  have hsdiff_card : (D \ Good).card + Good.card = D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have heq_img : Good.image f = (D \ Good).image mkPad :=
    Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard_good, hcard_sdiff]; omega)
  intro p
  by_cases hpD : p ∈ D
  · by_cases hpG : p ∈ Good
    · obtain ⟨q, _, hq⟩ := hgood_img p hpG; exact ⟨q, hq⟩
    · have hmem : mkPad (φ := φ) p ∈ (D \ Good).image (mkPad (φ := φ)) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpD, hpG⟩, rfl⟩
      rw [← heq_img] at hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      refine ⟨q, ?_⟩
      have h1 := congrArg μ.val hq; rw [μ.property] at h1; exact h1.symm
  · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hpD
    exact ⟨padMate p, hpD⟩

/-- Corollary of Lemma 1: no real vertex is matched to a pad. -/
theorem real_not_matched_pad {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ)
    {x : V φ k} (hx : ∀ p : PadV k, x ≠ mkPad p) :
    ∀ p : PadV k, μ.val x ≠ mkPad p := by
  intro p heq
  obtain ⟨q, hq⟩ := lemma_pad_containment hk hv hμ p
  have h1 : μ.val (mkPad p) = x := by rw [← heq, μ.property]
  rw [h1] at hq
  exact hx q hq

/-! ### Lemma 2: Clause Gadget Rigidity -/

private theorem fin3_other_ne {j : Fin 3} :
    j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

private theorem fin3_exhaustive (j j' : Fin 3) :
    j' = j ∨ j' = j + 1 ∨ j' = j + 2 := by
  fin_cases j <;> fin_cases j' <;> decide

/-- **Lemma 2 (Clause Gadget Rigidity)**: in any `k`-stable matching `μ`, for every clause `c`,
`μ(d_c) = w_{c, j}` for some `j`, `μ(b_c) = c_c`, and `μ(w_{c, j+1}) = w_{c, j+2}`. -/
theorem lemma_clause_rigidity {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ)
    (c : Fin φ.clauses.length) :
    ∃ j : Fin 3,
      μ.val (mkClause c .d) = mkClause c (.w j) ∧
      μ.val (mkClause c .b) = mkClause c .c ∧
      μ.val (mkClause c (.w (j + 1))) = mkClause c (.w (j + 2)) := by
  have hnp_d : ∀ p, μ.val (mkClause c .d) ≠ mkPad p :=
    real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
  have hnp_b : ∀ p, μ.val (mkClause c .b) ≠ mkPad p :=
    real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
  have hnp_c : ∀ p, μ.val (mkClause c .c) ≠ mkPad p :=
    real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
  have hacc_d := hμ.1 (mkClause c .d)
  have hacc_b := hμ.1 (mkClause c .b)
  have hacc_c := hμ.1 (mkClause c .c)
  have hd_w : ∃ j : Fin 3, μ.val (mkClause c .d) = mkClause c (.w j) := by
    by_contra hno
    push_neg at hno
    by_cases hdb : μ.val (mkClause c .d) = mkClause c .b
    · have hbd : μ.val (mkClause c .b) = mkClause c .d := by rw [← hdb, μ.property]
      have hcb : μ.val (mkClause c .c) ≠ mkClause c .b := by
        intro h; have := congrArg μ.val h; rw [μ.property, hbd] at this
        exact absurd this (by intro heq; cases heq)
      have hcd : μ.val (mkClause c .c) ≠ mkClause c .d := by
        intro h; have := congrArg μ.val h; rw [μ.property, hdb] at this
        exact absurd this (by intro heq; cases heq)
      apply hμ.2 (mkClause c .b) (mkClause c .c)
      refine ⟨hv.adj_b_c c, (by rw [hbd]; intro heq; cases heq), ?_, ?_⟩
      · rw [hbd]; exact hv.b_c_d_gap c
      · exact hv.c_b_out_gap c (μ.val (mkClause c .c)) hacc_c hnp_c hcd hcb
    · by_cases hdc : μ.val (mkClause c .d) = mkClause c .c
      · have hcd : μ.val (mkClause c .c) = mkClause c .d := by rw [← hdc, μ.property]
        have hbc : μ.val (mkClause c .b) ≠ mkClause c .c := by
          intro h; have := congrArg μ.val h; rw [μ.property, hcd] at this
          exact absurd this (by intro heq; cases heq)
        have hbd : μ.val (mkClause c .b) ≠ mkClause c .d := by
          intro h; have := congrArg μ.val h; rw [μ.property, hdc] at this
          exact absurd this (by intro heq; cases heq)
        apply hμ.2 (mkClause c .d) (mkClause c .b)
        refine ⟨hv.adj_d_b c, hdb, ?_, ?_⟩
        · rw [hdc]; exact hv.d_b_c_gap c
        · exact hv.b_d_out_gap c (μ.val (mkClause c .b)) hacc_b hnp_b hbc hbd
      · have hd_out := hv.d_c_out_gap c (μ.val (mkClause c .d)) hacc_d hnp_d hno hdb hdc
        by_cases hbc : μ.val (mkClause c .b) = mkClause c .c
        · have hcb : μ.val (mkClause c .c) = mkClause c .b := by rw [← hbc, μ.property]
          apply hμ.2 (mkClause c .d) (mkClause c .c)
          refine ⟨hv.adj_d_c c, hdc, hd_out, ?_⟩
          rw [hcb]; exact hv.c_d_b_gap c
        · have hbd : μ.val (mkClause c .b) ≠ mkClause c .d := by
            intro h; have := congrArg μ.val h; rw [μ.property] at this; exact hdb this.symm
          apply hμ.2 (mkClause c .d) (mkClause c .b)
          refine ⟨hv.adj_d_b c, hdb, ?_, ?_⟩
          · have := hv.d_b_c_gap c; omega
          · exact hv.b_d_out_gap c (μ.val (mkClause c .b)) hacc_b hnp_b hbc hbd
  obtain ⟨j, hj⟩ := hd_w
  have hbc : μ.val (mkClause c .b) = mkClause c .c := by
    by_contra hne
    have hbd : μ.val (mkClause c .b) ≠ mkClause c .d := by
      intro h; have := congrArg μ.val h; rw [μ.property, hj] at this
      exact absurd this (by intro heq; cases heq)
    have hcd : μ.val (mkClause c .c) ≠ mkClause c .d := by
      intro h; have := congrArg μ.val h; rw [μ.property, hj] at this
      exact absurd this (by intro heq; cases heq)
    have hcb : μ.val (mkClause c .c) ≠ mkClause c .b := by
      intro h; have := congrArg μ.val h; rw [μ.property] at this; exact hne this.symm
    apply hμ.2 (mkClause c .b) (mkClause c .c)
    refine ⟨hv.adj_b_c c, hne, ?_, ?_⟩
    · have h1 := hv.b_c_d_gap c
      have h2 := hv.b_d_out_gap c (μ.val (mkClause c .b)) hacc_b hnp_b hne hbd
      omega
    · exact hv.c_b_out_gap c (μ.val (mkClause c .c)) hacc_c hnp_c hcd hcb
  have hww : μ.val (mkClause c (.w (j + 1))) = mkClause c (.w (j + 2)) := by
    by_contra hne
    have hne12 : (j + 1 : Fin 3) ≠ j + 2 := (fin3_other_ne (j := j)).2.2
    have hnp1 : ∀ p, μ.val (mkClause c (.w (j + 1))) ≠ mkPad p :=
      real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
    have hnp2 : ∀ p, μ.val (mkClause c (.w (j + 2))) ≠ mkPad p :=
      real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
    have hwj : μ.val (mkClause c (.w j)) = mkClause c .d := by rw [← hj, μ.property]
    have hnotw1 : ∀ j₃ : Fin 3, j₃ ≠ j + 1 → μ.val (mkClause c (.w (j + 1))) ≠ mkClause c (.w j₃) := by
      intro j₃ hj₃ h
      rcases fin3_exhaustive j j₃ with rfl | rfl | rfl
      · have h1 := congrArg μ.val h; rw [μ.property, hwj] at h1; cases h1
      · exact absurd rfl hj₃
      · exact hne h
    have hnotw2 : ∀ j₃ : Fin 3, j₃ ≠ j + 2 → μ.val (mkClause c (.w (j + 2))) ≠ mkClause c (.w j₃) := by
      intro j₃ hj₃ h
      rcases fin3_exhaustive j j₃ with rfl | rfl | rfl
      · have h1 := congrArg μ.val h; rw [μ.property, hwj] at h1; cases h1
      · have h1 := congrArg μ.val h; rw [μ.property] at h1; exact hne h1.symm
      · exact absurd rfl hj₃
    apply hμ.2 (mkClause c (.w (j + 1))) (mkClause c (.w (j + 2)))
    refine ⟨hv.adj_w_w c (j + 1) (j + 2) hne12, hne, ?_, ?_⟩
    · exact hv.w_top_gap c (j + 1) (j + 2) (μ.val (mkClause c (.w (j + 1)))) hne12
        (hμ.1 _) hnp1 hnotw1
    · exact hv.w_top_gap c (j + 2) (j + 1) (μ.val (mkClause c (.w (j + 2)))) hne12.symm
        (hμ.1 _) hnp2 hnotw2
  exact ⟨j, hj, hbc, hww⟩

/-- Corollary of Lemma 2: no variable-cycle vertex is matched to any clause vertex. -/
theorem var_not_matched_clause {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ)
    (x : VarV φ) (c : Fin φ.clauses.length) (nd : ClauseNode) :
    μ.val (mkVar x) ≠ mkClause c nd := by
  intro h
  have h1 : μ.val (mkClause c nd) = mkVar x := by rw [← h, μ.property]
  obtain ⟨j, hj, hbc, hww⟩ := lemma_clause_rigidity hk hv hμ c
  cases nd with
  | d => rw [hj] at h1; cases h1
  | b => rw [hbc] at h1; cases h1
  | c =>
    have hcb : μ.val (mkClause c .c) = mkClause c .b := by rw [← hbc, μ.property]
    rw [hcb] at h1; cases h1
  | w j' =>
    have hwj : μ.val (mkClause c (.w j)) = mkClause c .d := by rw [← hj, μ.property]
    have hw2 : μ.val (mkClause c (.w (j + 2))) = mkClause c (.w (j + 1)) := by
      rw [← hww, μ.property]
    rcases fin3_exhaustive j j' with hjeq | hjeq | hjeq <;> rw [hjeq] at h1
    · rw [hwj] at h1; cases h1
    · rw [hww] at h1; cases h1
    · rw [hw2] at h1; cases h1

/-! ### Lemma 3: Variable Cycle Rigidity -/

/-- **Lemma 3 (Variable Cycle Rigidity)**: in any `k`-stable matching `μ`, each variable cycle
`X_v` is locked into either `M_T` (`μ(u_{v,i}) = v_{v,i}`) or `M_F` (`μ(v_{v,i}) = u_{v,i+1}`). -/
theorem lemma_var_rigidity {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ)
    (v : Fin φ.numVars) :
    (∀ i : Fin (varLen φ v), μ.val (mkU v i) = mkV v i) ∨
    (∀ i : Fin (varLen φ v), μ.val (mkV v i) = mkU v (cycNext (two_le_varLen φ v) i)) := by
  let hm := two_le_varLen φ v
  have hnp_u : ∀ i p, μ.val (mkU v i) ≠ mkPad p := fun i =>
    real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
  have hnp_v : ∀ i p, μ.val (mkV v i) ≠ mkPad p := fun i =>
    real_not_matched_pad hk hv hμ (fun _ h => Sum.noConfusion h)
  have hnc_u : ∀ i c nd, μ.val (mkU v i) ≠ mkClause c nd := fun i =>
    var_not_matched_clause hk hv hμ ⟨v, i, true⟩
  have hnc_v : ∀ i c nd, μ.val (mkV v i) ≠ mkClause c nd := fun i =>
    var_not_matched_clause hk hv hμ ⟨v, i, false⟩
  -- Helper: if `μ(u_{v,i}) ≠ v_{v,i}`, then `rank(u_{v,i}, v_{v,i}) + k ≤ rank(u_{v,i}, μ(u_{v,i}))`.
  have hu_gain : ∀ i : Fin (varLen φ v), μ.val (mkU v i) ≠ mkV v i →
      rank (mkU v i) (mkV v i) + k ≤ rank (mkU v i) (μ.val (mkU v i)) := by
    intro i hne
    by_cases hp : μ.val (mkU v i) = mkV v (cycPrev hm i)
    · rw [hp]; exact hv.u_v_vprev_gap v i
    · have h1 := hv.u_v_vprev_gap v i
      have h2 := hv.u_vprev_out_gap v i (μ.val (mkU v i)) (hμ.1 _) (hnp_u i) (hnc_u i) hne hp
      omega
  -- Step 1: every `v_{v,i}` matches either `u_{v,i}` or `u_{v,i+1}`.
  have hv_mem : ∀ i : Fin (varLen φ v),
      μ.val (mkV v i) = mkU v i ∨ μ.val (mkV v i) = mkU v (cycNext hm i) := by
    intro i
    by_contra h
    push_neg at h
    rcases h with ⟨hne1, hne2⟩
    have hun : μ.val (mkU v i) ≠ mkV v i := by
      intro heq; have := congrArg μ.val heq; rw [μ.property] at this; exact hne1 this.symm
    apply hμ.2 (mkU v i) (mkV v i)
    refine ⟨hv.adj_u_v v i, hun, hu_gain i hun, ?_⟩
    exact hv.v_u_out_gap v i (μ.val (mkV v i)) (hμ.1 _) (hnp_v i) (hnc_v i) hne2 hne1
  -- Propagation step: `μ(u_{v,i}) ≠ v_{v,i} → μ(v_{v,i}) = u_{v,i+1} ∧ μ(u_{v,i+1}) ≠ v_{v,i+1}`.
  have hprop : ∀ i : Fin (varLen φ v), μ.val (mkU v i) ≠ mkV v i →
      μ.val (mkV v i) = mkU v (cycNext hm i) ∧
      μ.val (mkU v (cycNext hm i)) ≠ mkV v (cycNext hm i) := by
    intro i hne
    have hvi : μ.val (mkV v i) = mkU v (cycNext hm i) := by
      rcases hv_mem i with h1 | h2
      · exfalso; apply hne; have := congrArg μ.val h1; rw [μ.property] at this; exact this.symm
      · exact h2
    refine ⟨hvi, ?_⟩
    have hun : μ.val (mkU v (cycNext hm i)) = mkV v i := by rw [← hvi, μ.property]
    rw [hun]
    intro heq
    have hfin : i = cycNext hm i := by
      have := congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val
        | _ => 0) heq
      exact Fin.ext this
    exact cycNext_ne hm i hfin.symm
  -- Propagate around the whole cycle from any `i₀` with `μ(u_{v,i₀}) ≠ v_{v,i₀}`.
  have hcycle : ∀ i₀ : Fin (varLen φ v), μ.val (mkU v i₀) ≠ mkV v i₀ →
      ∀ i : Fin (varLen φ v), μ.val (mkV v i) = mkU v (cycNext hm i) := by
    intro i₀ hne₀
    have hind : ∀ t : ℕ, μ.val (mkU v (cycAdd hm i₀ t)) ≠ mkV v (cycAdd hm i₀ t) ∧
        μ.val (mkV v (cycAdd hm i₀ t)) = mkU v (cycNext hm (cycAdd hm i₀ t)) := by
      intro t
      induction t with
      | zero => exact ⟨hne₀, (hprop i₀ hne₀).1⟩
      | succ t ih =>
        have hne_next := (hprop (cycAdd hm i₀ t) ih.1).2
        exact ⟨hne_next, (hprop _ hne_next).1⟩
    intro i
    let t := (i.val + varLen φ v - i₀.val) % varLen φ v
    have ht : cycAdd hm i₀ t = i := by
      apply Fin.ext
      rw [cycAdd_val]
      have hi := i.isLt
      have hi0 := i₀.isLt
      dsimp only [t]
      rw [Nat.add_mod_mod]
      have h1 : i₀.val + (i.val + varLen φ v - i₀.val) = i.val + varLen φ v := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [← ht]
    exact (hind t).2
  by_cases hall : ∀ i : Fin (varLen φ v), μ.val (mkU v i) = mkV v i
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Or.inr (hcycle i₀ hi₀)

/-! ### Lemmas 4 & 5 and Unified Main Equivalence -/

/-- **Lemma 4 (Backward Soundness)**: any `k`-stable matching yields a satisfying assignment. -/
theorem validRank_sound {φ : Formula} {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) {μ : Matching (V φ k)} (hμ : IsKStable G rank k μ) :
    φ.Satisfiable := by
  classical
  refine ⟨fun v => decide (∀ i : Fin (varLen φ v), μ.val (mkU v i) = mkV v i), ?_⟩
  intro c
  obtain ⟨j, hj, _, _⟩ := lemma_clause_rigidity hk hv hμ c
  refine ⟨j, ?_⟩
  set lit := φ.clauses[c] j with hlit_def
  set v := lit.1
  set pol := lit.2
  have hport_eq : ∃ i : Fin (varLen φ v), portOf φ c j = ⟨v, i, pol⟩ := by
    refine ⟨(portOf φ c j).2.1, ?_⟩
    rfl
  obtain ⟨i, hi⟩ := hport_eq
  have hwj : μ.val (mkClause c (.w j)) = mkClause c .d := by rw [← hj, μ.property]
  have hw_gain : rank (mkClause c (.w j)) (mkVar (portOf φ c j)) + k ≤
      rank (mkClause c (.w j)) (μ.val (mkClause c (.w j))) := by
    rw [hwj]; exact hv.w_port_d_gap c j
  rcases lemma_var_rigidity hk hv hμ v with hT | hF
  · have hval : decide (∀ i', μ.val (mkU v i') = mkV v i') = true := decide_eq_true hT
    dsimp only
    rw [hval]
    cases hpol : pol
    · exfalso
      rw [hpol] at hi
      have hvi : μ.val (mkV v i) = mkU v i := by rw [← hT i, μ.property]
      apply hμ.2 (mkClause c (.w j)) (mkV v i)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hi] using hv.adj_w_port c j
      · rw [hwj]; intro heq; cases heq
      · simpa [hi] using hw_gain
      · rw [hvi]; exact hv.v_w_u_gap c j v i hi
    · rfl
  · have hnotT : ¬ (∀ i', μ.val (mkU v i') = mkV v i') := by
      intro hT
      have h0 : Fin (varLen φ v) := ⟨0, by have := two_le_varLen φ v; omega⟩
      have h1 := hT h0
      have h2 := hF h0
      have h3 : μ.val (mkV v h0) = mkU v h0 := by rw [← h1, μ.property]
      rw [h3] at h2
      have hfin : h0 = cycNext (two_le_varLen φ v) h0 := by
        have := congrArg (fun z : V φ k => match z with
          | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val
          | _ => 0) h2
        exact Fin.ext this
      exact cycNext_ne (two_le_varLen φ v) h0 hfin.symm
    have hval : decide (∀ i', μ.val (mkU v i') = mkV v i') = false := decide_eq_false hnotT
    dsimp only
    rw [hval]
    cases hpol : pol
    · rfl
    · exfalso
      rw [hpol] at hi
      have hm := two_le_varLen φ v
      have hui : μ.val (mkU v i) = mkV v (cycPrev hm i) := by
        have h1 := hF (cycPrev hm i)
        rw [cycNext_cycPrev] at h1
        rw [← h1, μ.property]
      apply hμ.2 (mkClause c (.w j)) (mkU v i)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hi] using hv.adj_w_port c j
      · rw [hwj]; intro heq; cases heq
      · simpa [hi] using hw_gain
      · rw [hui]; exact hv.u_w_vprev_gap c j v i hi

private theorem fin3_ne_add_one (j : Fin 3) : j ≠ j + 1 := by fin_cases j <;> decide
private theorem fin3_ne_add_two (j : Fin 3) : j ≠ j + 2 := by fin_cases j <;> decide
private theorem fin3_add_one_ne_add_two (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide

/-- **Lemma 5 (Forward Completeness)**: for `k ≥ 2`, any satisfying assignment yields a
`k`-stable matching `μ_α`. -/
theorem validRank_complete {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) (hsat : φ.Satisfiable) :
    ∃ μ : Matching (V φ k), IsKStable G rank k μ := by
  classical
  obtain ⟨α, hα⟩ := hsat
  -- For each clause `c`, choose a satisfied literal index `jc c : Fin 3`.
  let jc : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hjc : ∀ c : Fin φ.clauses.length,
      α (φ.clauses[c] (jc c)).1 = (φ.clauses[c] (jc c)).2 :=
    fun c => Classical.choose_spec (hα c)
  -- Define the involution `f : V φ k → V φ k`.
  let f : V φ k → V φ k := fun x =>
    match x with
    | Sum.inl p => mkPad (padMate p)
    | Sum.inr (Sum.inl ⟨v, i, b⟩) =>
      if α v then
        if b then mkV v i else mkU v i
      else
        if b then mkV v (cycPrev (two_le_varLen φ v) i)
        else mkU v (cycNext (two_le_varLen φ v) i)
    | Sum.inr (Sum.inr (c, nd)) =>
      match nd with
      | .d => mkClause c (.w (jc c))
      | .b => mkClause c .c
      | .c => mkClause c .b
      | .w j =>
        if j = jc c then mkClause c .d
        else if j = jc c + 1 then mkClause c (.w (jc c + 2))
        else mkClause c (.w (jc c + 1))
  have hf_inv : Function.Involutive f := by
    intro x
    match x with
    | Sum.inl p => simp [f, padMate_padMate]
    | Sum.inr (Sum.inl ⟨v, i, b⟩) =>
      cases hαv : α v <;> cases b <;>
        simp [f, hαv, cycNext_cycPrev, cycPrev_cycNext]
    | Sum.inr (Sum.inr (c, nd)) =>
      cases nd with
      | d => simp [f]
      | b => simp [f]
      | c => simp [f]
      | w j =>
        rcases fin3_exhaustive (jc c) j with rfl | rfl | rfl
        · simp [f]
        · have h1 : jc c + 1 ≠ jc c := by
            intro h; have := fin3_ne_add_one (jc c); exact this h.symm
          have h2 : jc c + 2 ≠ jc c := by
            intro h; have := fin3_ne_add_two (jc c); exact this h.symm
          have h3 : jc c + 2 ≠ jc c + 1 := by
            intro h; have := fin3_add_one_ne_add_two (jc c); exact this h.symm
          simp [f, h1, h2, h3]
        · have h1 : jc c + 1 ≠ jc c := by
            intro h; have := fin3_ne_add_one (jc c); exact this h.symm
          have h2 : jc c + 2 ≠ jc c := by
            intro h; have := fin3_ne_add_two (jc c); exact this h.symm
          have h3 : jc c + 2 ≠ jc c + 1 := by
            intro h; have := fin3_add_one_ne_add_two (jc c); exact this h.symm
          simp [f, h1, h2, h3]
  let μ : Matching (V φ k) := ⟨Equiv.ofBijective f hf_inv.bijective, hf_inv⟩
  have hμ_apply : ∀ x, μ.val x = f x := fun _ => rfl
  refine ⟨μ, ?_, ?_⟩
  -- Part 1: every matched edge lies in `G`.
  · intro x
    right
    rw [hμ_apply]
    match x with
    | Sum.inl p => exact hv.pad_mate_adj p
    | Sum.inr (Sum.inl ⟨v, i, b⟩) =>
      cases hαv : α v <;> cases b <;> simp only [f, hαv, Bool.false_eq_true, ↓reduceIte]
      · exact hv.adj_v_u_next v i
      · have h := hv.adj_v_u_next v (cycPrev (two_le_varLen φ v) i)
        rw [cycNext_cycPrev] at h
        exact h.symm
      · exact (hv.adj_u_v v i).symm
      · exact hv.adj_u_v v i
    | Sum.inr (Sum.inr (c, nd)) =>
      cases nd with
      | d => exact hv.adj_d_w c (jc c)
      | b => exact hv.adj_b_c c
      | c => exact (hv.adj_b_c c).symm
      | w j =>
        rcases fin3_exhaustive (jc c) j with rfl | rfl | rfl
        · simp only [f, ↓reduceIte]; exact (hv.adj_d_w c (jc c)).symm
        · have h1 : jc c + 1 ≠ jc c := (fin3_ne_add_one (jc c)).symm
          simp only [f, h1, ↓reduceIte]
          exact hv.adj_w_w c (jc c + 1) (jc c + 2) (fin3_add_one_ne_add_two (jc c))
        · have h2 : jc c + 2 ≠ jc c := (fin3_ne_add_two (jc c)).symm
          have h3 : jc c + 2 ≠ jc c + 1 := (fin3_add_one_ne_add_two (jc c)).symm
          simp only [f, h2, h3, ↓reduceIte]
          exact hv.adj_w_w c (jc c + 2) (jc c + 1) h3
  -- Part 2: no `k`-blocking edge.
  · -- Helper: any vertex with `rank z (μ z) ≤ 2` cannot improve by `k ≥ 2`.
    have hno_imp : ∀ z y : V φ k, G.Adj z y → rank z (μ.val z) ≤ 2 →
        ¬ (rank z y + k ≤ rank z (μ.val z)) := by
      intro z y hadj hle hgain
      have hpos := hv.rank_pos z y hadj
      omega
    -- Rank bounds for vertices matched at rank ≤ 2.
    have hr_pad : ∀ p : PadV k, rank (mkPad p) (μ.val (mkPad p)) ≤ 2 := by
      intro p; rw [hμ_apply]; dsimp [f]; rw [hv.pad_mate_rank p]; omega
    have hr_uT : ∀ v i, α v = true → rank (mkU v i) (μ.val (mkU v i)) ≤ 2 := by
      intro v i hαv; rw [hμ_apply]; simp [f, hαv, hv.u_v_rank_one]
    have hr_vF : ∀ v i, α v = false → rank (mkV v i) (μ.val (mkV v i)) ≤ 2 := by
      intro v i hαv; rw [hμ_apply]; simp [f, hαv, hv.v_unext_rank_one]
    have hr_b : ∀ c, rank (mkClause c .b) (μ.val (mkClause c .b)) ≤ 2 := by
      intro c; rw [hμ_apply]; dsimp [f]; rw [hv.b_c_rank_one]; omega
    have hr_w_other : ∀ c j, j ≠ jc c →
        rank (mkClause c (.w j)) (μ.val (mkClause c (.w j))) ≤ 2 := by
      intro c j hj
      rw [hμ_apply]; dsimp [f]
      rcases fin3_exhaustive (jc c) j with rfl | rfl | rfl
      · exact absurd rfl hj
      · simp only [hj, ↓reduceIte]
        exact hv.w_top_le_two c (jc c + 1) (jc c + 2) (fin3_add_one_ne_add_two (jc c))
      · have h3 : jc c + 2 ≠ jc c + 1 := (fin3_add_one_ne_add_two (jc c)).symm
        simp only [hj, h3, ↓reduceIte]
        exact hv.w_top_le_two c (jc c + 2) (jc c + 1) h3
    intro x y ⟨hadj, hne, hgx, hgy⟩
    match x with
    | Sum.inl p => exact hno_imp (mkPad p) y hadj (hr_pad p) hgx
    | Sum.inr (Sum.inl ⟨v, i, true⟩) =>
      cases hαv : α v
      · -- `mkU v i` with `α v = false`: matched to `mkV v (cycPrev i)`.
        have hμx : μ.val (mkU v i) = mkV v (cycPrev (two_le_varLen φ v) i) := by
          rw [hμ_apply]; simp [f, hαv]
        by_cases hp : ∃ p : PadV k, y = mkPad p
        · obtain ⟨p, rfl⟩ := hp; exact hno_imp (mkPad p) _ hadj.symm (hr_pad p) hgy
        · by_cases hv1 : y = mkV v i
          · subst hv1; exact hno_imp (mkV v i) _ hadj.symm (hr_vF v i hαv) hgy
          · by_cases hv2 : y = mkV v (cycPrev (two_le_varLen φ v) i)
            · exact hne (hμx.trans hv2.symm)
            · by_cases hw : ∃ c j, portOf φ c j = ⟨v, i, true⟩ ∧ y = mkClause c (.w j)
              · obtain ⟨c, j, hport, rfl⟩ := hw
                have hjne : j ≠ jc c := by
                  intro heq
                  subst heq
                  have hsat_c := hjc c
                  have hlit : (φ.clauses[c] (jc c)).1 = v ∧ (φ.clauses[c] (jc c)).2 = true := by
                    have h1 := congrArg Sigma.fst hport
                    have h2 : (portOf φ c (jc c)).2.2 = true := by rw [hport]
                    exact ⟨h1, h2⟩
                  rw [hlit.1, hlit.2, hαv] at hsat_c
                  cases hsat_c
                exact hno_imp (mkClause c (.w j)) _ hadj.symm (hr_w_other c j hjne) hgy
              · push_neg at hp hw
                have hlt := hv.u_vprev_lt_other v i y hadj hp hw hv1 hv2
                rw [hμx] at hgx
                dsimp only [mkU, mkV] at hlt hgx; omega
      · exact hno_imp (mkU v i) y hadj (hr_uT v i hαv) hgx
    | Sum.inr (Sum.inl ⟨v, i, false⟩) =>
      cases hαv : α v
      · exact hno_imp (mkV v i) y hadj (hr_vF v i hαv) hgx
      · -- `mkV v i` with `α v = true`: matched to `mkU v i`.
        have hμx : μ.val (mkV v i) = mkU v i := by rw [hμ_apply]; simp [f, hαv]
        by_cases hp : ∃ p : PadV k, y = mkPad p
        · obtain ⟨p, rfl⟩ := hp; exact hno_imp (mkPad p) _ hadj.symm (hr_pad p) hgy
        · by_cases hu1 : y = mkU v (cycNext (two_le_varLen φ v) i)
          · subst hu1; exact hno_imp (mkU v _) _ hadj.symm (hr_uT v _ hαv) hgy
          · by_cases hu2 : y = mkU v i
            · exact hne (hμx.trans hu2.symm)
            · by_cases hw : ∃ c j, portOf φ c j = ⟨v, i, false⟩ ∧ y = mkClause c (.w j)
              · obtain ⟨c, j, hport, rfl⟩ := hw
                have hjne : j ≠ jc c := by
                  intro heq
                  subst heq
                  have hsat_c := hjc c
                  have hlit : (φ.clauses[c] (jc c)).1 = v ∧ (φ.clauses[c] (jc c)).2 = false := by
                    have h1 := congrArg Sigma.fst hport
                    have h2 : (portOf φ c (jc c)).2.2 = false := by rw [hport]
                    exact ⟨h1, h2⟩
                  rw [hlit.1, hlit.2, hαv] at hsat_c
                  cases hsat_c
                exact hno_imp (mkClause c (.w j)) _ hadj.symm (hr_w_other c j hjne) hgy
              · push_neg at hp hw
                have hlt := hv.v_u_lt_other v i y hadj hp hw hu1 hu2
                rw [hμx] at hgx
                dsimp only [mkU, mkV] at hlt hgx; omega
    | Sum.inr (Sum.inr (c, .b)) =>
      exact hno_imp (mkClause c .b) y hadj (hr_b c) hgx
    | Sum.inr (Sum.inr (c, .d)) =>
      have hμx : μ.val (mkClause c .d) = mkClause c (.w (jc c)) := rfl
      by_cases hw : ∃ j', y = mkClause c (.w j')
      · obtain ⟨j', rfl⟩ := hw
        by_cases hj' : j' = jc c
        · subst hj'; exact hne hμx
        · exact hno_imp (mkClause c (.w j')) _ hadj.symm (hr_w_other c j' hj') hgy
      · push_neg at hw
        have hlt := hv.d_w_lt_other c (jc c) y hadj hw
        rw [hμx] at hgx
        dsimp only [mkClause] at hlt hgx; omega
    | Sum.inr (Sum.inr (c, .c)) =>
      have hμx : μ.val (mkClause c .c) = mkClause c .b := rfl
      by_cases hp : ∃ p : PadV k, y = mkPad p
      · obtain ⟨p, rfl⟩ := hp; exact hno_imp (mkPad p) _ hadj.symm (hr_pad p) hgy
      · by_cases hd : y = mkClause c .d
        · subst hd
          have hμy : μ.val (mkClause c .d) = mkClause c (.w (jc c)) := rfl
          have hlt := hv.d_w_lt_other c (jc c) (mkClause c .c) hadj.symm
            (fun j' h => by cases h)
          dsimp only [mkClause] at hlt hμy hgy
          rw [hμy] at hgy; omega
        · by_cases hb : y = mkClause c .b
          · exact hne (hμx.trans hb.symm)
          · push_neg at hp
            have hlt := hv.c_b_lt_other c y hadj hp hd hb
            rw [hμx] at hgx
            dsimp only [mkClause] at hlt hgx; omega
    | Sum.inr (Sum.inr (c, .w j)) =>
      by_cases hj : j = jc c
      · subst hj
        have hμx : μ.val (mkClause c (.w (jc c))) = mkClause c .d := by
          rw [hμ_apply]; simp [f]
        by_cases hp : ∃ p : PadV k, y = mkPad p
        · obtain ⟨p, rfl⟩ := hp; exact hno_imp (mkPad p) _ hadj.symm (hr_pad p) hgy
        · by_cases hw : ∃ j' : Fin 3, y = mkClause c (.w j')
          · obtain ⟨j', rfl⟩ := hw
            by_cases hj' : j' = jc c
            · subst hj'; exact hadj.ne rfl
            · exact hno_imp (mkClause c (.w j')) _ hadj.symm (hr_w_other c j' hj') hgy
          · by_cases hport : y = mkVar (portOf φ c (jc c))
            · subst hport
              have hsat_c := hjc c
              set v := (φ.clauses[c] (jc c)).1
              set pol := (φ.clauses[c] (jc c)).2
              set i := (portOf φ c (jc c)).2.1
              have hpeq : portOf φ c (jc c) = ⟨v, i, pol⟩ := rfl
              cases hpol : pol
              · rw [hpol] at hsat_c hpeq
                rw [hpeq] at hadj hgy
                exact hno_imp (mkV v i) _ hadj.symm (hr_vF v i hsat_c) hgy
              · rw [hpol] at hsat_c hpeq
                rw [hpeq] at hadj hgy
                exact hno_imp (mkU v i) _ hadj.symm (hr_uT v i hsat_c) hgy
            · by_cases hd : y = mkClause c .d
              · exact hne (hμx.trans hd.symm)
              · push_neg at hp hw
                have hlt := hv.w_d_lt_unacc c (jc c) y hadj hp hw hport hd
                rw [hμx] at hgx
                dsimp only [mkClause] at hlt hgx; omega
      · exact hno_imp (mkClause c (.w j)) y hadj (hr_w_other c j hj) hgx

/-- **Unified Reduction Equivalence**: for any `k ≥ 2`, any graph and ranking satisfying
`ValidRank φ k G rank` has a `k`-stable matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_iff_of_validRank {φ : Formula} {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (V φ k)} {rank : V φ k → V φ k → ℕ}
    (hv : ValidRank φ k G rank) :
    (∃ μ : Matching (V φ k), IsKStable G rank k μ) ↔ φ.Satisfiable :=
  ⟨fun ⟨_, hμ⟩ => validRank_sound (by omega) hv hμ, validRank_complete hk hv⟩

/-! ## Section 4: Concrete Preference Lists for T1 (Incomplete) and T2 (Complete) -/

/-! ### Generic `idxOf` helpers for segmented lists -/

private theorem le_idxOf_append_right {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a : α}
    (ha : a ∉ l₁) : l₁.length ≤ (l₁ ++ l₂).idxOf a := by
  rw [idxOf_append_right ha]; omega

private theorem idxOf_singleton_self {α : Type*} [DecidableEq α] (a : α) :
    ([a] : List α).idxOf a = 0 := by
  simp

private theorem idxOf_append_singleton {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a : α}
    (ha : a ∉ l₁) : (l₁ ++ [a] ++ l₂).idxOf a = l₁.length := by
  rw [List.append_assoc, idxOf_append_right ha, List.singleton_append, List.idxOf_cons]
  simp

private theorem idxOf_lt_length_of_mem {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) : l.idxOf a < l.length :=
  List.idxOf_lt_length_of_mem ha

/-! ### Enumerations of `PadV`, `VarV`, `ClauseV`, `V` -/

/-- Canonical duplicate-free list of all pad vertices (`4k - 2` elements). -/
def allPads (k : ℕ) : List (PadV k) :=
  (List.finRange (2 * k - 1)).flatMap fun r => [(r, false), (r, true)]

theorem allPads_nodup (k : ℕ) : (allPads k).Nodup := by
  unfold allPads
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => by simp, ?_⟩
  exact (List.nodup_finRange (2 * k - 1)).imp (fun {r₁ r₂} hne => by
    intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hne (Prod.mk.inj h).1)

theorem mem_allPads (k : ℕ) (p : PadV k) : p ∈ allPads k := by
  rcases p with ⟨r, b⟩
  unfold allPads
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_finRange r, ?_⟩
  cases b <;> simp

theorem allPads_length (k : ℕ) : (allPads k).length = 4 * k - 2 := by
  unfold allPads
  rw [List.length_flatMap]
  have h1 : ((List.finRange (2 * k - 1)).map fun r => ([(r, false), (r, true)] : List (PadV k)).length) =
      List.replicate (2 * k - 1) 2 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [h1, List.sum_replicate, smul_eq_mul]
  omega

/-- All pads embedded into `V φ k`. -/
def padList (φ : Formula) (k : ℕ) : List (V φ k) :=
  (allPads k).map mkPad

theorem padList_nodup (φ : Formula) (k : ℕ) : (padList φ k).Nodup :=
  (allPads_nodup k).map fun _ _ h => Sum.inl.inj h

theorem mem_padList_iff (φ : Formula) (k : ℕ) (z : V φ k) :
    z ∈ padList φ k ↔ ∃ p : PadV k, z = mkPad p := by
  unfold padList
  rw [List.mem_map]
  constructor
  · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨p, mem_allPads k p, rfl⟩

theorem padList_length (φ : Formula) (k : ℕ) : (padList φ k).length = 4 * k - 2 := by
  simp [padList, allPads_length]

/-- Three-way partition of `padList φ k` into `P0` (`k-1`), `P1` (`k-1`), `P2` (`2k`). -/
def padP0 (φ : Formula) (k : ℕ) : List (V φ k) := (padList φ k).take (k - 1)
def padP1 (φ : Formula) (k : ℕ) : List (V φ k) := ((padList φ k).drop (k - 1)).take (k - 1)
def padP2 (φ : Formula) (k : ℕ) : List (V φ k) := (padList φ k).drop (2 * (k - 1))

theorem padP_append (φ : Formula) (k : ℕ) :
    padP0 φ k ++ padP1 φ k ++ padP2 φ k = padList φ k := by
  unfold padP0 padP1 padP2
  rw [List.append_assoc]
  have h1 : ((padList φ k).drop (k - 1)).take (k - 1) ++ (padList φ k).drop (2 * (k - 1)) =
      (padList φ k).drop (k - 1) := by
    have h2 : 2 * (k - 1) = (k - 1) + (k - 1) := by omega
    rw [h2, ← List.drop_drop, List.take_append_drop]
  rw [h1, List.take_append_drop]

theorem padP0_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (padP0 φ k).length = k - 1 := by
  simp [padP0, padList_length]; omega

theorem padP1_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (padP1 φ k).length = k - 1 := by
  simp [padP1, padList_length]; omega

theorem padP2_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : (padP2 φ k).length = 2 * k := by
  simp [padP2, padList_length]; omega

theorem padP0_nodup (φ : Formula) (k : ℕ) : (padP0 φ k).Nodup :=
  (padList_nodup φ k).take

theorem padP1_nodup (φ : Formula) (k : ℕ) : (padP1 φ k).Nodup :=
  (padList_nodup φ k).drop.take

theorem padP2_nodup (φ : Formula) (k : ℕ) : (padP2 φ k).Nodup :=
  (padList_nodup φ k).drop

theorem padP_mem_iff (φ : Formula) (k : ℕ) (z : V φ k) :
    (z ∈ padP0 φ k ∨ z ∈ padP1 φ k ∨ z ∈ padP2 φ k) ↔ ∃ p : PadV k, z = mkPad p := by
  have h := padP_append φ k
  rw [← mem_padList_iff φ k z, ← h]
  simp

theorem padP_disjoint_01 (φ : Formula) (k : ℕ) :
    ∀ a ∈ padP0 φ k, ∀ b ∈ padP1 φ k, a ≠ b := by
  have h := padList_nodup φ k
  rw [← padP_append φ k, List.nodup_append, List.nodup_append] at h
  exact h.1.2.2

theorem padP_disjoint_02 (φ : Formula) (k : ℕ) :
    ∀ a ∈ padP0 φ k, ∀ b ∈ padP2 φ k, a ≠ b := by
  have h := padList_nodup φ k
  rw [← padP_append φ k, List.nodup_append] at h
  intro a ha b hb
  exact h.2.2 a (List.mem_append_left _ ha) b hb

theorem padP_disjoint_12 (φ : Formula) (k : ℕ) :
    ∀ a ∈ padP1 φ k, ∀ b ∈ padP2 φ k, a ≠ b := by
  have h := padList_nodup φ k
  rw [← padP_append φ k, List.nodup_append] at h
  intro a ha b hb
  exact h.2.2 a (List.mem_append_right _ ha) b hb

theorem mem_padP0_isPad {φ : Formula} {k : ℕ} {z : V φ k} (h : z ∈ padP0 φ k) :
    ∃ p : PadV k, z = mkPad p :=
  (padP_mem_iff φ k z).mp (Or.inl h)

theorem mem_padP1_isPad {φ : Formula} {k : ℕ} {z : V φ k} (h : z ∈ padP1 φ k) :
    ∃ p : PadV k, z = mkPad p :=
  (padP_mem_iff φ k z).mp (Or.inr (Or.inl h))

theorem mem_padP2_isPad {φ : Formula} {k : ℕ} {z : V φ k} (h : z ∈ padP2 φ k) :
    ∃ p : PadV k, z = mkPad p :=
  (padP_mem_iff φ k z).mp (Or.inr (Or.inr h))

/-- Canonical duplicate-free list of all variable-cycle vertices. -/
def allVars (φ : Formula) : List (VarV φ) :=
  (List.finRange φ.numVars).flatMap fun v =>
    (List.finRange (varLen φ v)).flatMap fun i => [⟨v, i, true⟩, ⟨v, i, false⟩]

theorem allVars_nodup (φ : Formula) : (allVars φ).Nodup := by
  unfold allVars
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, ?_⟩
    exact (List.nodup_finRange (varLen φ v)).imp (fun {i₁ i₂} hne => by
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · cases h; exact hne rfl
      · cases h
      · cases h
      · cases h; exact hne rfl)
  · exact (List.nodup_finRange φ.numVars).imp (fun {v₁ v₂} hne => by
      intro x hx1 hx2
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl | rfl⟩ <;> rcases hx2 with ⟨_, _, h | h⟩
      · cases h; exact hne rfl
      · cases h
      · cases h
      · cases h; exact hne rfl)

theorem mem_allVars (φ : Formula) (x : VarV φ) : x ∈ allVars φ := by
  rcases x with ⟨v, i, b⟩
  unfold allVars
  rw [List.mem_flatMap]
  refine ⟨v, List.mem_finRange v, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  cases b <;> simp

/-- Canonical duplicate-free list of all clause-gadget vertices. -/
def allClauseNodes : List ClauseNode := [.w 0, .w 1, .w 2, .d, .b, .c]

theorem allClauseNodes_nodup : allClauseNodes.Nodup := by decide

theorem mem_allClauseNodes (nd : ClauseNode) : nd ∈ allClauseNodes := by
  cases nd with
  | w j => fin_cases j <;> decide
  | d => decide
  | b => decide
  | c => decide

def allClauses (φ : Formula) : List (ClauseV φ) :=
  (List.finRange φ.clauses.length).flatMap fun c =>
    allClauseNodes.map fun nd => (c, nd)

theorem allClauses_nodup (φ : Formula) : (allClauses φ).Nodup := by
  unfold allClauses
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => allClauseNodes_nodup.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange φ.clauses.length).imp (fun {c₁ c₂} hne => by
    intro x hx1 hx2
    simp only [List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm)

theorem mem_allClauses (φ : Formula) (x : ClauseV φ) : x ∈ allClauses φ := by
  rcases x with ⟨c, nd⟩
  unfold allClauses
  rw [List.mem_flatMap]
  exact ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨nd, mem_allClauseNodes nd, rfl⟩⟩

/-- Canonical duplicate-free list of all real (non-pad) vertices in `V φ k`. -/
def allReals (φ : Formula) (k : ℕ) : List (V φ k) :=
  (allVars φ).map mkVar ++ (allClauses φ).map (fun cn => mkClause cn.1 cn.2)

theorem allReals_nodup (φ : Formula) (k : ℕ) : (allReals φ k).Nodup := by
  unfold allReals
  rw [List.nodup_append]
  refine ⟨(allVars_nodup φ).map (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
    (allClauses_nodup φ).map (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)), ?_⟩
  intro a ha b hb heq
  subst heq
  simp only [List.mem_map] at ha hb
  rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, h⟩; cases h

theorem mem_allReals_iff (φ : Formula) (k : ℕ) (z : V φ k) :
    z ∈ allReals φ k ↔ ∀ p : PadV k, z ≠ mkPad p := by
  unfold allReals
  rw [List.mem_append, List.mem_map, List.mem_map]
  match z with
  | Sum.inl p =>
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
    · intro h; exact absurd rfl (h p)
  | Sum.inr (Sum.inl x) =>
    exact ⟨(fun _ _ h => by cases h), fun _ => Or.inl ⟨x, mem_allVars φ x, rfl⟩⟩
  | Sum.inr (Sum.inr cn) =>
    exact ⟨(fun _ _ h => by cases h), fun _ => Or.inr ⟨cn, mem_allClauses φ cn, rfl⟩⟩

/-- Canonical duplicate-free list of ALL vertices of `V φ k`. -/
def allV (φ : Formula) (k : ℕ) : List (V φ k) :=
  padList φ k ++ allReals φ k

theorem allV_nodup (φ : Formula) (k : ℕ) : (allV φ k).Nodup := by
  unfold allV
  rw [List.nodup_append]
  refine ⟨padList_nodup φ k, allReals_nodup φ k, ?_⟩
  intro a ha b hb heq
  subst heq
  obtain ⟨p, rfl⟩ := (mem_padList_iff φ k a).mp ha
  exact (mem_allReals_iff φ k _).mp hb p rfl

theorem mem_allV (φ : Formula) (k : ℕ) (z : V φ k) : z ∈ allV φ k := by
  unfold allV
  rw [List.mem_append]
  match z with
  | Sum.inl p => exact Or.inl ((mem_padList_iff φ k _).mpr ⟨p, rfl⟩)
  | Sum.inr _ => exact Or.inr ((mem_allReals_iff φ k _).mpr fun _ h => by cases h)

/-! ### Base preference lists `basePref` (T1) and completed preference lists `prefComp` (T2) -/

/-- The `k - 1` cyclic tournament winners for pad `p = (r, e)`. -/
def padTourWin (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) : List (V φ k) :=
  (List.finRange (k - 1)).map fun t =>
    mkPad (⟨(p.1.val + t.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, p.2)

theorem padTourWin_length (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (padTourWin φ hk p).length = k - 1 := by
  simp [padTourWin]

theorem padTourWin_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    (padTourWin φ hk p).Nodup := by
  unfold padTourWin
  refine (List.nodup_finRange (k - 1)).map ?_
  intro t₁ t₂ heq
  have h1 : (p.1.val + t₁.val + 1) % (2 * k - 1) = (p.1.val + t₂.val + 1) % (2 * k - 1) := by
    have := congrArg (fun z : V φ k => match z with | Sum.inl q => q.1.val | _ => 0) heq
    exact this
  have hr := p.1.isLt
  have ht1 := t₁.isLt
  have ht2 := t₂.isLt
  apply Fin.ext
  by_cases hlt1 : p.1.val + t₁.val + 1 < 2 * k - 1 <;>
  by_cases hlt2 : p.1.val + t₂.val + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2 : (p.1.val + t₂.val + 1) % (2 * k - 1) = p.1.val + t₂.val + 1 - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
  · have h2 : (p.1.val + t₁.val + 1) % (2 * k - 1) = p.1.val + t₁.val + 1 - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have h2a : (p.1.val + t₁.val + 1) % (2 * k - 1) = p.1.val + t₁.val + 1 - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (p.1.val + t₂.val + 1) % (2 * k - 1) = p.1.val + t₂.val + 1 - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

theorem padTourWin_not_mem_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    mkPad p ∉ padTourWin φ hk p := by
  unfold padTourWin
  rw [List.mem_map]
  rintro ⟨t, _, heq⟩
  have h1 : (p.1.val + t.val + 1) % (2 * k - 1) = p.1.val := by
    have := congrArg (fun z : V φ k => match z with | Sum.inl q => q.1.val | _ => 0) heq
    exact this
  have hr := p.1.isLt
  have ht := t.isLt
  by_cases hlt : p.1.val + t.val + 1 < 2 * k - 1
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have h2 : (p.1.val + t.val + 1) % (2 * k - 1) = p.1.val + t.val + 1 - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2] at h1; omega

theorem padTourWin_not_mem_mate (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) :
    mkPad (padMate p) ∉ padTourWin φ hk p := by
  unfold padTourWin
  rw [List.mem_map]
  rintro ⟨t, _, heq⟩
  have h1 : p.2 = !p.2 := by
    have := congrArg (fun z : V φ k => match z with | Sum.inl q => q.2 | _ => false) heq
    exact this
  cases hb : p.2 <;> simp [hb] at h1

theorem padTourWin_asymm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {p q : PadV k}
    (hq : mkPad q ∈ padTourWin φ hk p) :
    mkPad p ∉ padTourWin φ hk q := by
  unfold padTourWin at hq ⊢
  rw [List.mem_map] at hq ⊢
  obtain ⟨t, _, hqt⟩ := hq
  rintro ⟨s, _, hps⟩
  have h1 : q.1.val = (p.1.val + t.val + 1) % (2 * k - 1) := by
    have := congrArg (fun z : V φ k => match z with | Sum.inl r => r.1.val | _ => 0) hqt
    exact this.symm
  have h2 : p.1.val = (q.1.val + s.val + 1) % (2 * k - 1) := by
    have := congrArg (fun z : V φ k => match z with | Sum.inl r => r.1.val | _ => 0) hps
    exact this.symm
  have h3 : (p.1.val + (t.val + s.val + 2)) % (2 * k - 1) = p.1.val := by
    have ha : (p.1.val + t.val + 1 + (s.val + 1)) % (2 * k - 1) =
        ((p.1.val + t.val + 1) % (2 * k - 1) + (s.val + 1)) % (2 * k - 1) := by
      rw [Nat.mod_add_mod]
    have hb : p.1.val + (t.val + s.val + 2) = p.1.val + t.val + 1 + (s.val + 1) := by omega
    rw [hb, ha, ← h1]
    exact h2.symm
  have hr := p.1.isLt
  have ht := t.isLt
  have hs := s.isLt
  by_cases hlt : p.1.val + (t.val + s.val + 2) < 2 * k - 1
  · rw [Nat.mod_eq_of_lt hlt] at h3; omega
  · have h4 : (p.1.val + (t.val + s.val + 2)) % (2 * k - 1) =
        p.1.val + (t.val + s.val + 2) - (2 * k - 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h4] at h3; omega

/-- Optional clause vertex assigned to variable-cycle vertex `x`. -/
def occW (φ : Formula) (k : ℕ) (x : VarV φ) : List (V φ k) :=
  match occOf φ x with
  | none => []
  | some (c, j) => [mkClause c (.w j)]

/-- Decidable membership test using `DecidableEq` directly (avoids `BEq` instance ambiguity). -/
def memB {α : Type*} [DecidableEq α] (a : α) (l : List α) : Bool :=
  l.any fun w => decide (w = a)

private theorem not_memB_eq_true_iff {α : Type*} [DecidableEq α] {a : α} {l : List α} :
    (!memB a l) = true ↔ a ∉ l := by
  simp only [memB, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  exact ⟨fun h hm => h a hm rfl, fun h x hx heq => h (heq ▸ hx)⟩

/-- Base preference list for every vertex `x : V φ k` (used directly for T1 incomplete lists,
and extended by remaining vertices for T2 complete lists). -/
def basePref (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : V φ k → List (V φ k)
  | Sum.inl p =>
    [mkPad (padMate p)] ++ padTourWin φ hk p ++
      (padList φ k).filter (fun z =>
        decide (z ≠ mkPad p) && decide (z ≠ mkPad (padMate p)) &&
          !memB z (padTourWin φ hk p)) ++
      allReals φ k
  | Sum.inr (Sum.inl ⟨v, i, true⟩) =>
    [mkV v i] ++ padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k ++
      [mkV v (cycPrev (two_le_varLen φ v) i)] ++ padP2 φ k
  | Sum.inr (Sum.inl ⟨v, i, false⟩) =>
    [mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k ++ occW φ k ⟨v, i, false⟩ ++ padP1 φ k ++
      [mkU v i] ++ padP2 φ k
  | Sum.inr (Sum.inr (c, .d)) =>
    [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
      [mkClause c .b] ++ padP1 φ k ++ [mkClause c .c] ++ padP2 φ k
  | Sum.inr (Sum.inr (c, .b)) =>
    [mkClause c .c] ++ padP0 φ k ++ [mkClause c .d] ++ padP1 φ k ++ padP2 φ k
  | Sum.inr (Sum.inr (c, .c)) =>
    [mkClause c .d] ++ padP0 φ k ++ [mkClause c .b] ++ padP1 φ k ++ padP2 φ k
  | Sum.inr (Sum.inr (c, .w j)) =>
    [mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k ++
      [mkVar (portOf φ c j)] ++ padP1 φ k ++ [mkClause c .d] ++ padP2 φ k

/-- Completed preference list for T2 (complete graph `K_N`). -/
def prefComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) : List (V φ k) :=
  basePref φ hk x ++ (allV φ k).filter fun z =>
    decide (z ≠ x) && !memB z (basePref φ hk x)

/-! ### Structural properties of `basePref` and `prefComp` -/

theorem mem_occW_iff {φ : Formula} {k : ℕ} {x : VarV φ} {z : V φ k} :
    z ∈ occW φ k x ↔ ∃ c j, occOf φ x = some (c, j) ∧ z = mkClause c (.w j) := by
  unfold occW
  cases h : occOf φ x with
  | none => simp
  | some cj =>
    rcases cj with ⟨c, j⟩
    simp

theorem occW_nodup (φ : Formula) (k : ℕ) (x : VarV φ) : (occW φ k x).Nodup := by
  unfold occW
  cases occOf φ x <;> simp

theorem basePref_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) :
    (basePref φ hk x).Nodup := by
  -- Helper: a list built as `A ++ padP0 ++ B ++ padP1 ++ C ++ padP2` is `Nodup` if `A, B, C`
  -- contain no pads and `A ++ B ++ C` is `Nodup`.
  have hreal_nodup : ∀ (A B C : List (V φ k)),
      (∀ z ∈ A, ∀ p : PadV k, z ≠ mkPad p) →
      (∀ z ∈ B, ∀ p : PadV k, z ≠ mkPad p) →
      (∀ z ∈ C, ∀ p : PadV k, z ≠ mkPad p) →
      (A ++ B ++ C).Nodup →
      (A ++ padP0 φ k ++ B ++ padP1 φ k ++ C ++ padP2 φ k).Nodup := by
    intro A B C hA hB hC hABC
    rw [List.nodup_append, List.nodup_append] at hABC
    rcases hABC with ⟨⟨hAnd, hBnd, hAB⟩, hCnd, hABC_disj⟩
    have hAC : ∀ a ∈ A, ∀ c ∈ C, a ≠ c := fun a ha c hc => hABC_disj a (List.mem_append_left _ ha) c hc
    have hBC : ∀ b ∈ B, ∀ c ∈ C, b ≠ c := fun b hb c hc => hABC_disj b (List.mem_append_right _ hb) c hc
    have h01 := padP_disjoint_01 φ k
    have h02 := padP_disjoint_02 φ k
    have h12 := padP_disjoint_12 φ k
    repeat rw [List.nodup_append]
    refine ⟨⟨⟨⟨⟨hAnd, padP0_nodup φ k, fun a ha b hb heq => by
      subst heq; obtain ⟨p, rfl⟩ := mem_padP0_isPad hb; exact hA _ ha p rfl⟩,
      hBnd, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at ha
        rcases ha with ha | ha
        · exact hAB _ ha _ hb rfl
        · obtain ⟨p, rfl⟩ := mem_padP0_isPad ha; exact hB _ hb p rfl⟩,
      padP1_nodup φ k, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at ha
        obtain ⟨p, rfl⟩ := mem_padP1_isPad hb
        rcases ha with (ha | ha) | ha
        · exact hA _ ha p rfl
        · exact h01 _ ha _ hb rfl
        · exact hB _ ha p rfl⟩,
      hCnd, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at ha
        rcases ha with ((ha | ha) | ha) | ha
        · exact hAC _ ha _ hb rfl
        · obtain ⟨p, rfl⟩ := mem_padP0_isPad ha; exact hC _ hb p rfl
        · exact hBC _ ha _ hb rfl
        · obtain ⟨p, rfl⟩ := mem_padP1_isPad ha; exact hC _ hb p rfl⟩,
      padP2_nodup φ k, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at ha
        obtain ⟨p, rfl⟩ := mem_padP2_isPad hb
        rcases ha with (((ha | ha) | ha) | ha) | ha
        · exact hA _ ha p rfl
        · exact h02 _ ha _ hb rfl
        · exact hB _ ha p rfl
        · exact h12 _ ha _ hb rfl
        · exact hC _ ha p rfl⟩
  match x with
  | Sum.inl p =>
    dsimp only [basePref]
    repeat rw [List.nodup_append]
    refine ⟨⟨⟨List.nodup_singleton _, padTourWin_nodup φ hk p, fun a ha b hb heq => by
      subst heq; simp only [List.mem_singleton] at ha; subst ha
      exact padTourWin_not_mem_mate φ hk p hb⟩,
      (padList_nodup φ k).filter _, fun a ha b hb heq => by
        subst heq
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          not_memB_eq_true_iff] at hb
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with rfl | ha
        · exact hb.2.1.2 rfl
        · exact hb.2.2 ha⟩,
      allReals_nodup φ k, fun a ha b hb heq => by
        subst heq
        have hnotpad := (mem_allReals_iff φ k a).mp hb
        simp only [List.mem_append, List.mem_singleton, List.mem_filter] at ha
        rcases ha with (rfl | ha) | ⟨ha, _⟩
        · exact hnotpad _ rfl
        · unfold padTourWin at ha; rw [List.mem_map] at ha
          obtain ⟨_, _, rfl⟩ := ha; exact hnotpad _ rfl
        · obtain ⟨q, rfl⟩ := (mem_padList_iff φ k a).mp ha; exact hnotpad q rfl⟩
  | Sum.inr (Sum.inl ⟨v, i, true⟩) =>
    apply hreal_nodup
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · intro z hz p heq; obtain ⟨_, _, _, rfl⟩ := mem_occW_iff.mp hz; cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_singleton _, occW_nodup φ k _, fun a ha b hb heq => by
        subst heq; simp only [List.mem_singleton] at ha; subst ha
        obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp hb; cases h⟩,
        List.nodup_singleton _, fun a ha b hb heq => by
          subst heq; simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with h | h
          · have hfin : i = cycPrev (two_le_varLen φ v) i := by
              have := congrArg (fun z : V φ k => match z with
                | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val | _ => 0) h.symm
              exact Fin.ext this
            exact cycPrev_ne (two_le_varLen φ v) i hfin.symm
          · obtain ⟨_, _, _, hc⟩ := mem_occW_iff.mp h; cases hc⟩
  | Sum.inr (Sum.inl ⟨v, i, false⟩) =>
    apply hreal_nodup
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · intro z hz p heq; obtain ⟨_, _, _, rfl⟩ := mem_occW_iff.mp hz; cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_singleton _, occW_nodup φ k _, fun a ha b hb heq => by
        subst heq; simp only [List.mem_singleton] at ha; subst ha
        obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp hb; cases h⟩,
        List.nodup_singleton _, fun a ha b hb heq => by
          subst heq; simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with h | h
          · have hfin : cycNext (two_le_varLen φ v) i = i := by
              have := congrArg (fun z : V φ k => match z with
                | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val | _ => 0) h.symm
              exact Fin.ext this
            exact cycNext_ne (two_le_varLen φ v) i hfin
          · obtain ⟨_, _, _, hc⟩ := mem_occW_iff.mp h; cases hc⟩
  | Sum.inr (Sum.inr (c, .d)) =>
    apply hreal_nodup
    · intro z hz p heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · change ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2),
        mkClause c .b, mkClause c .c] : List (V φ k)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (h | h | h | h) <;> cases h
      · rintro (h | h | h) <;> cases h
      · rintro (h | h) <;> cases h
      · exact ⟨(fun h => by cases h), not_false⟩
  | Sum.inr (Sum.inr (c, .b)) =>
    have h := hreal_nodup [mkClause c .c] [mkClause c .d] []
      (fun z hz p heq => by simp at hz; subst hz; cases heq)
      (fun z hz p heq => by simp at hz; subst hz; cases heq)
      (fun _ hz => by cases hz)
      (by simp)
    simpa only [basePref, List.append_nil] using h
  | Sum.inr (Sum.inr (c, .c)) =>
    have h := hreal_nodup [mkClause c .d] [mkClause c .b] []
      (fun z hz p heq => by simp at hz; subst hz; cases heq)
      (fun z hz p heq => by simp at hz; subst hz; cases heq)
      (fun _ hz => by cases hz)
      (by simp)
    simpa only [basePref, List.append_nil] using h
  | Sum.inr (Sum.inr (c, .w j)) =>
    apply hreal_nodup
    · intro z hz p heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · intro z hz p heq; simp only [List.mem_singleton] at hz; subst hz; cases heq
    · change ([mkClause c (.w (j + 1)), mkClause c (.w (j + 2)),
        mkVar (portOf φ c j), mkClause c .d] : List (V φ k)).Nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h | h)
        · exact fin3_add_one_ne_add_two j (by
            have := congrArg (fun z : V φ k => match z with
              | Sum.inr (Sum.inr (_, .w idx)) => idx | _ => 0) h
            exact this)
        · cases h
        · cases h
      · rintro (h | h) <;> cases h
      · exact ⟨(fun h => by cases h), not_false⟩

theorem not_mem_basePref_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) :
    x ∉ basePref φ hk x := by
  match x with
  | Sum.inl p =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, not_memB_eq_true_iff]
    rintro (((h | h) | ⟨_, ⟨h, _⟩, _⟩) | h)
    · exact padMate_ne p (Sum.inl.inj h).symm
    · exact padTourWin_not_mem_self φ hk p h
    · exact h rfl
    · exact (mem_allReals_iff φ k _).mp h p rfl
  | Sum.inr (Sum.inl ⟨v, i, true⟩) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · have hb : true = false := congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inl ⟨_, _, b⟩) => b | _ => false) h
      cases hb
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inl ⟨v, i, false⟩) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · have hb : false = true := congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inl ⟨_, _, b⟩) => b | _ => true) h
      cases hb
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inr (c, .d)) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((((h | h | h) | h) | h) | h) | h) | h)
    · cases h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inr (c, .b)) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton]
    rintro ((((h | h) | h) | h) | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inr (c, .c)) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton]
    rintro ((((h | h) | h) | h) | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inr (c, .w j)) =>
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((((h | h) | h) | h) | h) | h) | h)
    · exact fin3_ne_add_one j (congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inr (_, .w idx)) => idx | _ => 0) h)
    · exact fin3_ne_add_two j (congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inr (_, .w idx)) => idx | _ => 0) h)
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h

theorem mem_basePref_pad_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (p : PadV k) (y : V φ k) :
    y ∈ basePref φ hk (mkPad p) ↔ y ≠ mkPad p := by
  constructor
  · intro hy heq; subst heq; exact not_mem_basePref_self φ hk _ hy
  · intro hne
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_singleton, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, not_memB_eq_true_iff]
    match y with
    | Sum.inl q =>
      by_cases hm : mkPad (φ := φ) q = mkPad (padMate p)
      · exact Or.inl (Or.inl (Or.inl hm))
      · by_cases ht : mkPad (φ := φ) q ∈ padTourWin φ hk p
        · exact Or.inl (Or.inl (Or.inr ht))
        · exact Or.inl (Or.inr ⟨(mem_padList_iff φ k _).mpr ⟨q, rfl⟩, ⟨hne, hm⟩, ht⟩)
    | Sum.inr _ =>
      exact Or.inr ((mem_allReals_iff φ k _).mpr fun _ h => by cases h)

theorem mem_basePref_of_pad (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) (p : PadV k)
    (hne : mkPad p ≠ x) : mkPad p ∈ basePref φ hk x := by
  have hmem : mkPad (φ := φ) p ∈ padP0 φ k ∨ mkPad (φ := φ) p ∈ padP1 φ k ∨
      mkPad (φ := φ) p ∈ padP2 φ k := (padP_mem_iff φ k _).mpr ⟨p, rfl⟩
  match x with
  | Sum.inl q => exact (mem_basePref_pad_iff φ hk q _).mpr hne
  | Sum.inr (Sum.inl ⟨_, _, true⟩) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto
  | Sum.inr (Sum.inl ⟨_, _, false⟩) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto
  | Sum.inr (Sum.inr (_, .d)) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto
  | Sum.inr (Sum.inr (_, .b)) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto
  | Sum.inr (Sum.inr (_, .c)) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto
  | Sum.inr (Sum.inr (_, .w _)) =>
    dsimp only [basePref]; simp only [List.mem_append]; tauto

theorem mem_basePref_symm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {x y : V φ k} :
    y ∈ basePref φ hk x → x ∈ basePref φ hk y := by
  intro hxy
  have hne : y ≠ x := fun h => by subst h; exact not_mem_basePref_self φ hk _ hxy
  match x, y with
  | Sum.inl p, _ => exact mem_basePref_of_pad φ hk _ p hne.symm
  | _, Sum.inl q => exact (mem_basePref_pad_iff φ hk q _).mpr hne.symm
  | Sum.inr (Sum.inl ⟨v, i, true⟩), Sum.inr (Sum.inl ⟨v', i', b'⟩) =>
    dsimp only [basePref] at hxy
    simp only [List.mem_append, List.mem_singleton] at hxy
    rcases hxy with (((((h | h) | h) | h) | h) | h)
    · cases h
      dsimp only [basePref]; simp
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · cases h
      dsimp only [basePref]; simp [cycNext_cycPrev]
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inl ⟨v, i, false⟩), Sum.inr (Sum.inl ⟨v', i', b'⟩) =>
    dsimp only [basePref] at hxy
    simp only [List.mem_append, List.mem_singleton] at hxy
    rcases hxy with (((((h | h) | h) | h) | h) | h)
    · cases h
      dsimp only [basePref]; simp [cycPrev_cycNext]
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
    · cases h
      dsimp only [basePref]; simp
    · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inl ⟨v, i, b⟩), Sum.inr (Sum.inr (c, nd)) =>
    cases b <;> (
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with (((((h | h) | h) | h) | h) | h)
      · cases h
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · obtain ⟨c', j', hocc, heq⟩ := mem_occW_iff.mp h
        cases heq
        have hport := portOf_of_occOf_eq_some φ hocc
        dsimp only [basePref]
        simp [hport]
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h)
  | Sum.inr (Sum.inr (c, nd)), Sum.inr (Sum.inl xv) =>
    cases nd with
    | d =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with ((((((h | h | h) | h) | h) | h) | h) | h)
      · cases h
      · cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | b =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with ((((h | h) | h) | h) | h)
      · cases h
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | c =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with ((((h | h) | h) | h) | h)
      · cases h
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | w j =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with ((((((h | h) | h) | h) | h) | h) | h)
      · cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · have hxveq : xv = portOf φ c j := Sum.inl.inj (Sum.inr.inj h)
        subst hxveq
        rcases hport : portOf φ c j with ⟨v, i, b⟩
        have hocc : occOf φ ⟨v, i, b⟩ = some (c, j) := by
          rw [← hport]; exact occOf_portOf φ c j
        cases b <;> (dsimp only [basePref]; simp [mem_occW_iff, hocc])
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
  | Sum.inr (Sum.inr (c, nd)), Sum.inr (Sum.inr (c', nd')) =>
    cases nd with
    | d =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with ((((((h | h | h) | h) | h) | h) | h) | h)
      · cases h; dsimp only [basePref]; simp
      · cases h; dsimp only [basePref]; simp
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | b =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with ((((h | h) | h) | h) | h)
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | c =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with ((((h | h) | h) | h) | h)
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h; dsimp only [basePref]; simp
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h
    | w j =>
      dsimp only [basePref] at hxy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with ((((((h | h) | h) | h) | h) | h) | h)
      · cases h; dsimp only [basePref]
        have h1 : j + 1 + 2 = j := by fin_cases j <;> decide
        simp [h1]
      · cases h; dsimp only [basePref]
        have h1 : j + 2 + 1 = j := by fin_cases j <;> decide
        simp [h1]
      · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
      · cases h
      · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
      · cases h; dsimp only [basePref]
        fin_cases j <;> simp
      · obtain ⟨_, h⟩ := mem_padP2_isPad h; cases h

theorem prefComp_nodup (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) :
    (prefComp φ hk x).Nodup := by
  unfold prefComp
  rw [List.nodup_append]
  refine ⟨basePref_nodup φ hk x, (allV_nodup φ k).filter _, fun a ha b hb heq => by
    subst heq
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      not_memB_eq_true_iff] at hb
    exact hb.2.2 ha⟩

theorem mem_prefComp_iff (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x y : V φ k) :
    y ∈ prefComp φ hk x ↔ y ≠ x := by
  unfold prefComp
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    not_memB_eq_true_iff]
  constructor
  · rintro (h | ⟨_, hne, _⟩)
    · intro heq; subst heq; exact not_mem_basePref_self φ hk _ h
    · exact hne
  · intro hne
    by_cases h : y ∈ basePref φ hk x
    · exact Or.inl h
    · exact Or.inr ⟨mem_allV φ k y, hne, h⟩

theorem not_mem_prefComp_self (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : V φ k) :
    x ∉ prefComp φ hk x := by
  rw [mem_prefComp_iff]; exact fun h => h rfl

theorem mem_prefComp_symm (φ : Formula) {k : ℕ} (hk : 1 ≤ k) {x y : V φ k} :
    y ∈ prefComp φ hk x → x ∈ prefComp φ hk y := by
  rw [mem_prefComp_iff, mem_prefComp_iff]; exact Ne.symm

theorem listGraph_prefComp_eq_top (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    listGraph (prefComp φ hk) (not_mem_prefComp_self φ hk)
      (fun _ _ => mem_prefComp_symm φ hk) = ⊤ := by
  ext x y
  simp only [listGraph, SimpleGraph.top_adj, mem_prefComp_iff]
  constructor
  · exact fun h => h.symm
  · exact fun h => h.symm

/-! ### Step 4B: `ValidRank` for any `pref` extending `basePref` (covers both T1 and T2) -/

section ValidRankExt

variable {φ : Formula} {k : ℕ} {hk : 1 ≤ k}
variable {pref : V φ k → List (V φ k)}
variable (hirrefl : ∀ x, x ∉ pref x)
variable (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
variable (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)

private theorem ext_adj_of_mem_base (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    {x y : V φ k} (h : y ∈ basePref φ hk x) :
    (listGraph pref hirrefl hsymm).Adj x y := by
  obtain ⟨tail, ht⟩ := hext x
  show y ∈ pref x
  rw [ht]
  exact List.mem_append_left tail h

private theorem ext_rank_pos {x y : V φ k} (h : (listGraph pref hirrefl hsymm).Adj x y) :
    1 ≤ listRank pref x y := by
  rw [listRank_of_mem pref hirrefl h]; omega

private theorem listRank_eq_of_split {α : Type*} [DecidableEq α]
    {pref : α → List α} (hirrefl : ∀ x, x ∉ pref x)
    {x y : α} {P Q : List α} (hsplit : pref x = P ++ [y] ++ Q) (hnot : y ∉ P) :
    listRank pref x y = P.length + 1 := by
  have hmem : y ∈ pref x := by rw [hsplit]; simp
  rw [listRank_of_mem pref hirrefl hmem, hsplit, idxOf_append_singleton hnot]

private theorem ext_rank_ge_of_notMem_prefix
    {x z : V φ k} {P Q : List (V φ k)}
    (hsplit : pref x = P ++ Q)
    (hz : z = x ∨ (listGraph pref hirrefl hsymm).Adj x z)
    (hnot : z ∉ P) :
    P.length + 1 ≤ listRank pref x z := by
  rcases hz with rfl | hadj
  · rw [listRank_self, hsplit, List.length_append]; omega
  · rw [listRank_of_mem pref hirrefl hadj, hsplit]
    have hle := le_idxOf_append_right (l₂ := Q) hnot
    omega

private theorem ext_pad_mate_adj (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (p : PadV k) :
    (listGraph pref hirrefl hsymm).Adj (mkPad p) (mkPad (padMate p)) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_pad_mate_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (p : PadV k) :
    listRank pref (mkPad p) (mkPad (padMate p)) = 1 := by
  obtain ⟨tail, ht⟩ := hext (mkPad p)
  have hsplit : pref (mkPad p) = [] ++ [mkPad (padMate p)] ++
      (padTourWin φ hk p ++ (padList φ k).filter (fun z =>
        decide (z ≠ mkPad p) && decide (z ≠ mkPad (padMate p)) && !memB z (padTourWin φ hk p)) ++
        allReals φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  simpa using listRank_eq_of_split hirrefl hsplit (by simp)

private theorem ext_pad_self_gt (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (p : PadV k) :
    k < listRank pref (mkPad p) (mkPad p) := by
  obtain ⟨tail, ht⟩ := hext (mkPad p)
  rw [listRank_self, ht]
  dsimp only [basePref]
  simp only [List.length_append, List.length_singleton, padTourWin_length]
  omega

private theorem ext_pad_top_k (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (p : PadV k) (y : V φ k)
    (hadj : (listGraph pref hirrefl hsymm).Adj (mkPad p) y)
    (hne : y ≠ mkPad (padMate p))
    (hle : listRank pref (mkPad p) y ≤ k) :
    ∃ q : PadV k, y = mkPad q ∧ k < listRank pref (mkPad q) (mkPad p) := by
  obtain ⟨tailp, htp⟩ := hext (mkPad p)
  let Pp : List (V φ k) := [mkPad (padMate p)] ++ padTourWin φ hk p
  have hPp_len : Pp.length = k := by simp [Pp, padTourWin_length]; omega
  have hsplitp : pref (mkPad p) = Pp ++ ((padList φ k).filter (fun z =>
      decide (z ≠ mkPad p) && decide (z ≠ mkPad (padMate p)) && !memB z (padTourWin φ hk p)) ++
      allReals φ k ++ tailp) := by
    rw [htp]; dsimp only [basePref, Pp]; simp [List.append_assoc]
  have hyP : y ∈ Pp := by
    by_contra hnot
    have hge := ext_rank_ge_of_notMem_prefix hirrefl hsymm hsplitp (Or.inr hadj) hnot
    omega
  have hy_tw : y ∈ padTourWin φ hk p := by
    simp only [Pp, List.mem_append, List.mem_singleton] at hyP
    exact hyP.resolve_left hne
  have hy_tw' := hy_tw
  unfold padTourWin at hy_tw'
  rw [List.mem_map] at hy_tw'
  obtain ⟨t, _, rfl⟩ := hy_tw'
  set q : PadV k := (⟨(p.1.val + t.val + 1) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, p.2)
  refine ⟨q, rfl, ?_⟩
  obtain ⟨tailq, htq⟩ := hext (mkPad q)
  let Pq : List (V φ k) := [mkPad (padMate q)] ++ padTourWin φ hk q
  have hPq_len : Pq.length = k := by simp [Pq, padTourWin_length]; omega
  have hsplitq : pref (mkPad q) = Pq ++ ((padList φ k).filter (fun z =>
      decide (z ≠ mkPad q) && decide (z ≠ mkPad (padMate q)) && !memB z (padTourWin φ hk q)) ++
      allReals φ k ++ tailq) := by
    rw [htq]; dsimp only [basePref, Pq]; simp [List.append_assoc]
  have hp_not_Pq : mkPad (φ := φ) p ∉ Pq := by
    simp only [Pq, List.mem_append, List.mem_singleton]
    rintro (heq | htw)
    · have hb : p.2 = !q.2 := congrArg (fun z : V φ k => match z with | Sum.inl r => r.2 | _ => false) heq
      dsimp only [q] at hb
      cases hp2 : p.2 <;> simp [hp2] at hb
    · exact padTourWin_asymm φ hk hy_tw htw
  have hge := ext_rank_ge_of_notMem_prefix hirrefl hsymm hsplitq (Or.inr hadj.symm) hp_not_Pq
  omega

private theorem ext_adj_d_w (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c .d) (mkClause c (.w j)) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; fin_cases j <;> simp

private theorem ext_adj_d_b (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c .d) (mkClause c .b) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_adj_d_c (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c .d) (mkClause c .c) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_adj_b_c (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c .b) (mkClause c .c) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_adj_w_w (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c (.w j₁)) (mkClause c (.w j₂)) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]
  rcases fin3_exhaustive j₁ j₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · simp
  · simp

private theorem ext_adj_w_port (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    (listGraph pref hirrefl hsymm).Adj (mkClause c (.w j)) (mkVar (portOf φ c j)) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_adj_u_v (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (listGraph pref hirrefl hsymm).Adj (mkU v i) (mkV v i) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_adj_v_u_next (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    (listGraph pref hirrefl hsymm).Adj (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i)) := by
  apply ext_adj_of_mem_base hirrefl hsymm hext
  dsimp only [basePref]; simp

private theorem ext_d_w_lt_other (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) (y : V φ k)
    (hadj : (listGraph pref hirrefl hsymm).Adj (mkClause c .d) y)
    (hne : ∀ j' : Fin 3, y ≠ mkClause c (.w j')) :
    listRank pref (mkClause c .d) (mkClause c (.w j)) < listRank pref (mkClause c .d) y := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .d)
  have h1 : listRank pref (mkClause c .d) (mkClause c (.w j)) ≤ 3 := by
    fin_cases j
    · have hs : pref (mkClause c .d) = [] ++ [mkClause c (.w 0)] ++
          ([mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++ [mkClause c .b] ++
            padP1 φ k ++ [mkClause c .c] ++ padP2 φ k ++ tail) := by
        rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
      have h0 := listRank_eq_of_split hirrefl hs (by simp)
      dsimp only; change listRank pref (mkClause c .d) (mkClause c (.w 0)) ≤ 3; rw [h0]; simp
    · have hs : pref (mkClause c .d) = [mkClause c (.w 0)] ++ [mkClause c (.w 1)] ++
          ([mkClause c (.w 2)] ++ padP0 φ k ++ [mkClause c .b] ++
            padP1 φ k ++ [mkClause c .c] ++ padP2 φ k ++ tail) := by
        rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
      have h0 := listRank_eq_of_split hirrefl hs (by intro h; simp at h)
      dsimp only; change listRank pref (mkClause c .d) (mkClause c (.w 1)) ≤ 3; rw [h0]; simp
    · have hs : pref (mkClause c .d) = [mkClause c (.w 0), mkClause c (.w 1)] ++
          [mkClause c (.w 2)] ++ (padP0 φ k ++ [mkClause c .b] ++
            padP1 φ k ++ [mkClause c .c] ++ padP2 φ k ++ tail) := by
        rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
      have h0 := listRank_eq_of_split hirrefl hs (by simp)
      dsimp only; change listRank pref (mkClause c .d) (mkClause c (.w 2)) ≤ 3; rw [h0]; simp
  have hsP : pref (mkClause c .d) = [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++
      (padP0 φ k ++ [mkClause c .b] ++ padP1 φ k ++ [mkClause c .c] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : y ∉ [mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact hne 0 rfl
    · exact hne 1 rfl
    · exact hne 2 rfl
  have h2 := ext_rank_ge_of_notMem_prefix hirrefl hsymm hsP (Or.inr hadj) hnot
  simp only [List.length_cons, List.length_nil] at h2
  omega

private theorem ext_d_b_c_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .d) (mkClause c .b) + k ≤
      listRank pref (mkClause c .d) (mkClause c .c) := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .d)
  have hsb : pref (mkClause c .d) =
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k) ++
      [mkClause c .b] ++ (padP1 φ k ++ [mkClause c .c] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnotb : mkClause c .b ∉
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((h | h | h) | h)
    · cases h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  have hrb := listRank_eq_of_split hirrefl hsb hnotb
  have hsc : pref (mkClause c .d) =
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
        [mkClause c .b] ++ padP1 φ k) ++ [mkClause c .c] ++ (padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnotc : mkClause c .c ∉
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
        [mkClause c .b] ++ padP1 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((h | h | h) | h) | h) | h)
    · cases h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
  have hrc := listRank_eq_of_split hirrefl hsc hnotc
  rw [hrb, hrc]
  simp only [List.length_append, List.length_cons, List.length_nil, padP0_length φ hk,
    padP1_length φ hk]
  omega

private theorem ext_d_c_out_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (z : V φ k)
    (hz : z = mkClause c .d ∨ (listGraph pref hirrefl hsymm).Adj (mkClause c .d) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnw : ∀ j : Fin 3, z ≠ mkClause c (.w j))
    (hnb : z ≠ mkClause c .b) (hnc : z ≠ mkClause c .c) :
    listRank pref (mkClause c .d) (mkClause c .c) + k ≤ listRank pref (mkClause c .d) z := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .d)
  have hsc : pref (mkClause c .d) =
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
        [mkClause c .b] ++ padP1 φ k) ++ [mkClause c .c] ++ (padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnotc : mkClause c .c ∉
      ([mkClause c (.w 0), mkClause c (.w 1), mkClause c (.w 2)] ++ padP0 φ k ++
        [mkClause c .b] ++ padP1 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((h | h | h) | h) | h) | h)
    · cases h
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
  have hrc := listRank_eq_of_split hirrefl hsc hnotc
  have hnotz : z ∉ basePref φ hk (mkClause c .d) := by
    dsimp only [basePref]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((((h | h | h) | h) | h) | h) | h) | h)
    · exact hnw 0 h
    · exact hnw 1 h
    · exact hnw 2 h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · exact hnb h
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnc h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht hz hnotz
  rw [hrc]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_cons, List.length_nil,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz ⊢
  omega

private theorem ext_b_c_rank_one (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .b) (mkClause c .c) = 1 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .b)
  have hs : pref (mkClause c .b) = [] ++ [mkClause c .c] ++
      (padP0 φ k ++ [mkClause c .d] ++ padP1 φ k ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  simpa using listRank_eq_of_split hirrefl hs (by simp)

private theorem ext_b_d_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .b) (mkClause c .d) = k + 1 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .b)
  have hs : pref (mkClause c .b) = ([mkClause c .c] ++ padP0 φ k) ++ [mkClause c .d] ++
      (padP1 φ k ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkClause c .d ∉ ([mkClause c .c] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot]
  simp only [List.length_append, List.length_singleton, padP0_length φ hk]; omega

private theorem ext_b_c_d_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .b) (mkClause c .c) + k ≤
      listRank pref (mkClause c .b) (mkClause c .d) := by
  rw [ext_b_c_rank_one hirrefl hext c, ext_b_d_rank hirrefl hext c]; omega

private theorem ext_b_d_out_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (z : V φ k)
    (hz : z = mkClause c .b ∨ (listGraph pref hirrefl hsymm).Adj (mkClause c .b) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnc : z ≠ mkClause c .c) (hnd : z ≠ mkClause c .d) :
    listRank pref (mkClause c .b) (mkClause c .d) + k ≤ listRank pref (mkClause c .b) z := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .b)
  have hnotz : z ∉ basePref φ hk (mkClause c .b) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro ((((h | h) | h) | h) | h)
    · exact hnc h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · exact hnd h
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht hz hnotz
  rw [ext_b_d_rank hirrefl hext c]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_c_d_rank_one (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .c) (mkClause c .d) = 1 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .c)
  have hs : pref (mkClause c .c) = [] ++ [mkClause c .d] ++
      (padP0 φ k ++ [mkClause c .b] ++ padP1 φ k ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  simpa using listRank_eq_of_split hirrefl hs (by simp)

private theorem ext_c_b_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .c) (mkClause c .b) = k + 1 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .c)
  have hs : pref (mkClause c .c) = ([mkClause c .d] ++ padP0 φ k) ++ [mkClause c .b] ++
      (padP1 φ k ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkClause c .b ∉ ([mkClause c .d] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot]
  simp only [List.length_append, List.length_singleton, padP0_length φ hk]; omega

private theorem ext_c_d_b_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) :
    listRank pref (mkClause c .c) (mkClause c .d) + k ≤
      listRank pref (mkClause c .c) (mkClause c .b) := by
  rw [ext_c_d_rank_one hirrefl hext c, ext_c_b_rank hirrefl hext c]; omega

private theorem ext_c_b_out_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (z : V φ k)
    (hz : z = mkClause c .c ∨ (listGraph pref hirrefl hsymm).Adj (mkClause c .c) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnd : z ≠ mkClause c .d) (hnb : z ≠ mkClause c .b) :
    listRank pref (mkClause c .c) (mkClause c .b) + k ≤ listRank pref (mkClause c .c) z := by
  obtain ⟨tail, ht⟩ := hext (mkClause c .c)
  have hnotz : z ∉ basePref φ hk (mkClause c .c) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro ((((h | h) | h) | h) | h)
    · exact hnd h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · exact hnb h
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht hz hnotz
  rw [ext_c_b_rank hirrefl hext c]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_w_top_le_two (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3) (hne : j₁ ≠ j₂) :
    listRank pref (mkClause c (.w j₁)) (mkClause c (.w j₂)) ≤ 2 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c (.w j₁))
  rcases fin3_exhaustive j₁ j₂ with rfl | rfl | rfl
  · exact absurd rfl hne
  · have hs : pref (mkClause c (.w j₁)) = [] ++ [mkClause c (.w (j₁ + 1))] ++
        ([mkClause c (.w (j₁ + 2))] ++ padP0 φ k ++ [mkVar (portOf φ c j₁)] ++
          padP1 φ k ++ [mkClause c .d] ++ padP2 φ k ++ tail) := by
      rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
    rw [listRank_eq_of_split hirrefl hs (by simp)]; simp
  · have hs : pref (mkClause c (.w j₁)) = [mkClause c (.w (j₁ + 1))] ++
        [mkClause c (.w (j₁ + 2))] ++ (padP0 φ k ++ [mkVar (portOf φ c j₁)] ++
          padP1 φ k ++ [mkClause c .d] ++ padP2 φ k ++ tail) := by
      rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
    have hnot : mkClause c (.w (j₁ + 2)) ∉ ([mkClause c (.w (j₁ + 1))] : List (V φ k)) := by
      simp only [List.mem_singleton]
      intro h
      exact fin3_add_one_ne_add_two j₁ (congrArg (fun z : V φ k => match z with
        | Sum.inr (Sum.inr (_, .w idx)) => idx | _ => 0) h).symm
    rw [listRank_eq_of_split hirrefl hs hnot]; simp

private theorem ext_w_top_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j₁ j₂ : Fin 3) (z : V φ k)
    (hne : j₁ ≠ j₂)
    (hz : z = mkClause c (.w j₁) ∨ (listGraph pref hirrefl hsymm).Adj (mkClause c (.w j₁)) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnw : ∀ j₃ : Fin 3, j₃ ≠ j₁ → z ≠ mkClause c (.w j₃)) :
    listRank pref (mkClause c (.w j₁)) (mkClause c (.w j₂)) + k ≤
      listRank pref (mkClause c (.w j₁)) z := by
  obtain ⟨tail, ht⟩ := hext (mkClause c (.w j₁))
  have h1 := ext_w_top_le_two hirrefl hext c j₁ j₂ hne
  have hs : pref (mkClause c (.w j₁)) =
      ([mkClause c (.w (j₁ + 1)), mkClause c (.w (j₁ + 2))] ++ padP0 φ k) ++
      ([mkVar (portOf φ c j₁)] ++ padP1 φ k ++ [mkClause c .d] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : z ∉ ([mkClause c (.w (j₁ + 1)), mkClause c (.w (j₁ + 2))] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((h | h) | h)
    · exact hnw (j₁ + 1) (fin3_ne_add_one j₁).symm h
    · exact hnw (j₁ + 2) (fin3_ne_add_two j₁).symm h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
  have h2 := ext_rank_ge_of_notMem_prefix hirrefl hsymm hs hz hnot
  simp only [List.length_append, List.length_cons, List.length_nil, padP0_length φ hk] at h2
  omega

private theorem ext_w_d_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    listRank pref (mkClause c (.w j)) (mkClause c .d) = 2 * k + 2 := by
  obtain ⟨tail, ht⟩ := hext (mkClause c (.w j))
  have hs : pref (mkClause c (.w j)) =
      ([mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k ++
        [mkVar (portOf φ c j)] ++ padP1 φ k) ++ [mkClause c .d] ++ (padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkClause c .d ∉
      ([mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k ++
        [mkVar (portOf φ c j)] ++ padP1 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((h | h) | h) | h) | h)
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot]
  simp only [List.length_append, List.length_cons, List.length_nil,
    padP0_length φ hk, padP1_length φ hk]
  omega

private theorem ext_w_port_d_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) :
    listRank pref (mkClause c (.w j)) (mkVar (portOf φ c j)) + k ≤
      listRank pref (mkClause c (.w j)) (mkClause c .d) := by
  obtain ⟨tail, ht⟩ := hext (mkClause c (.w j))
  have hs : pref (mkClause c (.w j)) =
      ([mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k) ++
      [mkVar (portOf φ c j)] ++ (padP1 φ k ++ [mkClause c .d] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkVar (portOf φ c j) ∉
      ([mkClause c (.w (j + 1)), mkClause c (.w (j + 2))] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((h | h) | h)
    · cases h
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot, ext_w_d_rank hirrefl hext c j]
  simp only [List.length_append, List.length_cons, List.length_nil, padP0_length φ hk]
  omega

private theorem ext_w_d_lt_unacc (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) (z : V φ k)
    (hadj : (listGraph pref hirrefl hsymm).Adj (mkClause c (.w j)) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnw : ∀ j' : Fin 3, z ≠ mkClause c (.w j'))
    (hnport : z ≠ mkVar (portOf φ c j)) (hnd : z ≠ mkClause c .d) :
    listRank pref (mkClause c (.w j)) (mkClause c .d) < listRank pref (mkClause c (.w j)) z := by
  obtain ⟨tail, ht⟩ := hext (mkClause c (.w j))
  have hnotz : z ∉ basePref φ hk (mkClause c (.w j)) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((((((h | h) | h) | h) | h) | h) | h)
    · exact hnw (j + 1) h
    · exact hnw (j + 2) h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · exact hnport h
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnd h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht (Or.inr hadj) hnotz
  rw [ext_w_d_rank hirrefl hext c j]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_cons, List.length_nil,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_u_v_rank_one (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkU v i) (mkV v i) = 1 := by
  obtain ⟨tail, ht⟩ := hext (mkU v i)
  have hs : pref (mkU v i) = [] ++ [mkV v i] ++
      (padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k ++
        [mkV v (cycPrev (two_le_varLen φ v) i)] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  simpa using listRank_eq_of_split hirrefl hs (by simp)

private theorem ext_u_vprev_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) =
      2 * k + (occW φ k ⟨v, i, true⟩).length := by
  obtain ⟨tail, ht⟩ := hext (mkU v i)
  have hs : pref (mkU v i) =
      ([mkV v i] ++ padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k) ++
      [mkV v (cycPrev (two_le_varLen φ v) i)] ++ (padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkV v (cycPrev (two_le_varLen φ v) i) ∉
      ([mkV v i] ++ padP0 φ k ++ occW φ k ⟨v, i, true⟩ ++ padP1 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (((h | h) | h) | h)
    · have hfin : cycPrev (two_le_varLen φ v) i = i := by
        have := congrArg (fun z : V φ k => match z with
          | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val | _ => 0) h
        exact Fin.ext this
      exact cycPrev_ne (two_le_varLen φ v) i hfin
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot]
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk]
  omega

private theorem ext_u_v_vprev_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkU v i) (mkV v i) + k ≤
      listRank pref (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) := by
  rw [ext_u_v_rank_one hirrefl hext v i, ext_u_vprev_rank hirrefl hext v i]; omega

private theorem ext_u_w_vprev_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) (v : Fin φ.numVars) (i : Fin (varLen φ v))
    (hport : portOf φ c j = ⟨v, i, true⟩) :
    listRank pref (mkU v i) (mkClause c (.w j)) + k ≤
      listRank pref (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) := by
  have hocc : occOf φ ⟨v, i, true⟩ = some (c, j) := by
    rw [← hport]; exact occOf_portOf φ c j
  have hoccW : occW φ k ⟨v, i, true⟩ = [mkClause c (.w j)] := by
    simp [occW, hocc]
  obtain ⟨tail, ht⟩ := hext (mkU v i)
  have hs : pref (mkU v i) = ([mkV v i] ++ padP0 φ k) ++ [mkClause c (.w j)] ++
      (padP1 φ k ++ [mkV v (cycPrev (two_le_varLen φ v) i)] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; rw [hoccW]; simp [List.append_assoc]
  have hnot : mkClause c (.w j) ∉ ([mkV v i] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot, ext_u_vprev_rank hirrefl hext v i, hoccW]
  simp only [List.length_append, List.length_singleton, padP0_length φ hk]; omega

private theorem ext_u_vprev_out_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k)
    (hz : z = mkU v i ∨ (listGraph pref hirrefl hsymm).Adj (mkU v i) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnc : ∀ c : Fin φ.clauses.length, ∀ nd : ClauseNode, z ≠ mkClause c nd)
    (hnv1 : z ≠ mkV v i) (hnv2 : z ≠ mkV v (cycPrev (two_le_varLen φ v) i)) :
    listRank pref (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) + k ≤
      listRank pref (mkU v i) z := by
  obtain ⟨tail, ht⟩ := hext (mkU v i)
  have hnotz : z ∉ basePref φ hk (mkU v i) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · exact hnv1 h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · obtain ⟨c, j, _, rfl⟩ := mem_occW_iff.mp h; exact hnc c (.w j) rfl
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnv2 h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht hz hnotz
  rw [ext_u_vprev_rank hirrefl hext v i]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_u_vprev_lt_other (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k)
    (hadj : (listGraph pref hirrefl hsymm).Adj (mkU v i) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnw : ∀ c j, portOf φ c j = ⟨v, i, true⟩ → z ≠ mkClause c (.w j))
    (hnv1 : z ≠ mkV v i) (hnv2 : z ≠ mkV v (cycPrev (two_le_varLen φ v) i)) :
    listRank pref (mkU v i) (mkV v (cycPrev (two_le_varLen φ v) i)) <
      listRank pref (mkU v i) z := by
  obtain ⟨tail, ht⟩ := hext (mkU v i)
  have hnotz : z ∉ basePref φ hk (mkU v i) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · exact hnv1 h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · obtain ⟨c, j, hocc, rfl⟩ := mem_occW_iff.mp h
      exact hnw c j (portOf_of_occOf_eq_some φ hocc) rfl
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnv2 h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht (Or.inr hadj) hnotz
  rw [ext_u_vprev_rank hirrefl hext v i]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_v_unext_rank_one (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i)) = 1 := by
  obtain ⟨tail, ht⟩ := hext (mkV v i)
  have hs : pref (mkV v i) = [] ++ [mkU v (cycNext (two_le_varLen φ v) i)] ++
      (padP0 φ k ++ occW φ k ⟨v, i, false⟩ ++ padP1 φ k ++
        [mkU v i] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  simpa using listRank_eq_of_split hirrefl hs (by simp)

private theorem ext_v_u_rank (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkV v i) (mkU v i) = 2 * k + (occW φ k ⟨v, i, false⟩).length := by
  obtain ⟨tail, ht⟩ := hext (mkV v i)
  have hs : pref (mkV v i) =
      ([mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k ++ occW φ k ⟨v, i, false⟩ ++ padP1 φ k) ++
      [mkU v i] ++ (padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; simp [List.append_assoc]
  have hnot : mkU v i ∉
      ([mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k ++ occW φ k ⟨v, i, false⟩ ++ padP1 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (((h | h) | h) | h)
    · have hfin : cycNext (two_le_varLen φ v) i = i := by
        have := congrArg (fun z : V φ k => match z with
          | Sum.inr (Sum.inl ⟨_, idx, _⟩) => idx.val | _ => 0) h.symm
        exact Fin.ext this
      exact cycNext_ne (two_le_varLen φ v) i hfin
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
    · obtain ⟨_, _, _, h⟩ := mem_occW_iff.mp h; cases h
    · obtain ⟨_, h⟩ := mem_padP1_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot]
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk]
  omega

private theorem ext_v_unext_u_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) :
    listRank pref (mkV v i) (mkU v (cycNext (two_le_varLen φ v) i)) + k ≤
      listRank pref (mkV v i) (mkU v i) := by
  rw [ext_v_unext_rank_one hirrefl hext v i, ext_v_u_rank hirrefl hext v i]; omega

private theorem ext_v_w_u_gap (hirrefl : ∀ x, x ∉ pref x)
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (c : Fin φ.clauses.length) (j : Fin 3) (v : Fin φ.numVars) (i : Fin (varLen φ v))
    (hport : portOf φ c j = ⟨v, i, false⟩) :
    listRank pref (mkV v i) (mkClause c (.w j)) + k ≤
      listRank pref (mkV v i) (mkU v i) := by
  have hocc : occOf φ ⟨v, i, false⟩ = some (c, j) := by
    rw [← hport]; exact occOf_portOf φ c j
  have hoccW : occW φ k ⟨v, i, false⟩ = [mkClause c (.w j)] := by
    simp [occW, hocc]
  obtain ⟨tail, ht⟩ := hext (mkV v i)
  have hs : pref (mkV v i) = ([mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k) ++
      [mkClause c (.w j)] ++ (padP1 φ k ++ [mkU v i] ++ padP2 φ k ++ tail) := by
    rw [ht]; dsimp only [basePref]; rw [hoccW]; simp [List.append_assoc]
  have hnot : mkClause c (.w j) ∉ ([mkU v (cycNext (two_le_varLen φ v) i)] ++ padP0 φ k) := by
    simp only [List.mem_append, List.mem_singleton]
    rintro (h | h)
    · cases h
    · obtain ⟨_, h⟩ := mem_padP0_isPad h; cases h
  rw [listRank_eq_of_split hirrefl hs hnot, ext_v_u_rank hirrefl hext v i, hoccW]
  simp only [List.length_append, List.length_singleton, padP0_length φ hk]; omega

private theorem ext_v_u_out_gap (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k)
    (hz : z = mkV v i ∨ (listGraph pref hirrefl hsymm).Adj (mkV v i) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnc : ∀ c : Fin φ.clauses.length, ∀ nd : ClauseNode, z ≠ mkClause c nd)
    (hnu1 : z ≠ mkU v (cycNext (two_le_varLen φ v) i)) (hnu2 : z ≠ mkU v i) :
    listRank pref (mkV v i) (mkU v i) + k ≤ listRank pref (mkV v i) z := by
  obtain ⟨tail, ht⟩ := hext (mkV v i)
  have hnotz : z ∉ basePref φ hk (mkV v i) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · exact hnu1 h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · obtain ⟨c, j, _, rfl⟩ := mem_occW_iff.mp h; exact hnc c (.w j) rfl
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnu2 h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht hz hnotz
  rw [ext_v_u_rank hirrefl hext v i]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

private theorem ext_v_u_lt_other (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail)
    (v : Fin φ.numVars) (i : Fin (varLen φ v)) (z : V φ k)
    (hadj : (listGraph pref hirrefl hsymm).Adj (mkV v i) z)
    (hnp : ∀ p : PadV k, z ≠ mkPad p)
    (hnw : ∀ c j, portOf φ c j = ⟨v, i, false⟩ → z ≠ mkClause c (.w j))
    (hnu1 : z ≠ mkU v (cycNext (two_le_varLen φ v) i)) (hnu2 : z ≠ mkU v i) :
    listRank pref (mkV v i) (mkU v i) < listRank pref (mkV v i) z := by
  obtain ⟨tail, ht⟩ := hext (mkV v i)
  have hnotz : z ∉ basePref φ hk (mkV v i) := by
    dsimp only [basePref]; simp only [List.mem_append, List.mem_singleton]
    rintro (((((h | h) | h) | h) | h) | h)
    · exact hnu1 h
    · obtain ⟨p, rfl⟩ := mem_padP0_isPad h; exact hnp p rfl
    · obtain ⟨c, j, hocc, rfl⟩ := mem_occW_iff.mp h
      exact hnw c j (portOf_of_occOf_eq_some φ hocc) rfl
    · obtain ⟨p, rfl⟩ := mem_padP1_isPad h; exact hnp p rfl
    · exact hnu2 h
    · obtain ⟨p, rfl⟩ := mem_padP2_isPad h; exact hnp p rfl
  have hrz := ext_rank_ge_of_notMem_prefix hirrefl hsymm ht (Or.inr hadj) hnotz
  rw [ext_v_u_rank hirrefl hext v i]
  dsimp only [basePref] at hrz
  simp only [List.length_append, List.length_singleton,
    padP0_length φ hk, padP1_length φ hk, padP2_length φ hk] at hrz
  omega

/-- Unified `ValidRank` instance for ANY irreflexive symmetric preference list `pref`
that extends `basePref φ hk` as a prefix (instantiated below for both T1 and T2). -/
theorem validRank_of_extends_basePref
    (hext : ∀ x, ∃ tail, pref x = basePref φ hk x ++ tail) :
    ValidRank φ k (listGraph pref hirrefl hsymm) (listRank pref) where
  rank_pos _ _ h := ext_rank_pos hirrefl hsymm h
  pad_mate_adj := ext_pad_mate_adj hirrefl hsymm hext
  pad_mate_rank := ext_pad_mate_rank hirrefl hext
  pad_self_gt := ext_pad_self_gt hext
  pad_top_k := ext_pad_top_k hirrefl hsymm hext
  adj_d_w := ext_adj_d_w hirrefl hsymm hext
  adj_d_b := ext_adj_d_b hirrefl hsymm hext
  adj_d_c := ext_adj_d_c hirrefl hsymm hext
  adj_b_c := ext_adj_b_c hirrefl hsymm hext
  adj_w_w := ext_adj_w_w hirrefl hsymm hext
  adj_w_port := ext_adj_w_port hirrefl hsymm hext
  d_w_lt_other := ext_d_w_lt_other hirrefl hsymm hext
  d_b_c_gap := ext_d_b_c_gap hirrefl hext
  d_c_out_gap := ext_d_c_out_gap hirrefl hsymm hext
  b_c_rank_one := ext_b_c_rank_one hirrefl hext
  b_c_d_gap := ext_b_c_d_gap hirrefl hext
  b_d_out_gap := ext_b_d_out_gap hirrefl hsymm hext
  c_d_rank_one := ext_c_d_rank_one hirrefl hext
  c_d_b_gap := ext_c_d_b_gap hirrefl hext
  c_b_out_gap := ext_c_b_out_gap hirrefl hsymm hext
  w_top_le_two := ext_w_top_le_two hirrefl hext
  w_top_gap := ext_w_top_gap hirrefl hsymm hext
  w_port_d_gap := ext_w_port_d_gap hirrefl hext
  w_d_lt_unacc := ext_w_d_lt_unacc hirrefl hsymm hext
  adj_u_v := ext_adj_u_v hirrefl hsymm hext
  adj_v_u_next := ext_adj_v_u_next hirrefl hsymm hext
  u_v_rank_one := ext_u_v_rank_one hirrefl hext
  u_v_vprev_gap := ext_u_v_vprev_gap hirrefl hext
  u_w_vprev_gap := ext_u_w_vprev_gap hirrefl hext
  u_vprev_out_gap := ext_u_vprev_out_gap hirrefl hsymm hext
  v_unext_rank_one := ext_v_unext_rank_one hirrefl hext
  v_unext_u_gap := ext_v_unext_u_gap hirrefl hext
  v_w_u_gap := ext_v_w_u_gap hirrefl hext
  v_u_out_gap := ext_v_u_out_gap hirrefl hsymm hext
  u_vprev_lt_other := ext_u_vprev_lt_other hirrefl hsymm hext
  v_u_lt_other := ext_v_u_lt_other hirrefl hsymm hext
  c_b_lt_other c z hadj hnp hnd hnb := by
    have hgap := ext_c_b_out_gap hirrefl hsymm hext c z (Or.inr hadj) hnp hnd hnb
    omega

end ValidRankExt

/-! ## Section 5: Main NP-Completeness Reduction Theorems (T1 Incomplete & T2 Complete)

Note on scope: polynomial-time computability is not formalized via Turing machines; the explicit
construction (`graphInc`, `profileInc`, `profileComp`, `completeProfileOfFormula`) and the exact
linear vertex count `card_V_eq : Fintype.card (V φ k) = 4 * φ.numVars + 12 * φ.clauses.length + (4 * k - 2)`
stand for it.
-/

/-- **T1 Acceptability Graph** (incomplete preference lists) for 3-SAT formula `φ` and parameter `k ≥ 1`. -/
abbrev graphInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : SimpleGraph (V φ k) :=
  listGraph (basePref φ hk) (not_mem_basePref_self φ hk) (fun _ _ => mem_basePref_symm φ hk)

instance instDecidableRelGraphInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    DecidableRel (graphInc φ hk).Adj :=
  listGraphDecidable (basePref φ hk) (not_mem_basePref_self φ hk) (fun _ _ => mem_basePref_symm φ hk)

instance instDecidableRelTopV (φ : Formula) (k : ℕ) :
    DecidableRel (⊤ : SimpleGraph (V φ k)).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y))

/-- **T1 Preference Profile** (`GraphProfile (graphInc φ hk)`) with incomplete lists. -/
def profileInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (graphInc φ hk) :=
  listProfile (basePref φ hk) (basePref_nodup φ hk) (not_mem_basePref_self φ hk)
    (fun _ _ => mem_basePref_symm φ hk)

/-- Concrete `ValidRank` instance for T1 (`profileInc`). -/
theorem validRank_profileInc (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ValidRank φ k (graphInc φ hk) (profileInc φ hk).rank :=
  validRank_of_extends_basePref (hk := hk) (not_mem_basePref_self φ hk)
    (fun _ _ => mem_basePref_symm φ hk) (fun x => ⟨[], by simp⟩)

/-- **Main Theorem T1 (Incomplete Lists, all `k ≥ 2`)**: for every 3-SAT formula `φ` and every
`k ≥ 2`, the constructed incomplete-list instance `(graphInc φ _, profileInc φ _)` on
`4 * φ.numVars + 12 * φ.clauses.length + (4 * k - 2)` vertices admits a `k`-stable matching
if and only if `φ` is satisfiable. -/
theorem exists_isKStable_incomplete_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (V φ k),
        IsKStable (graphInc φ (by omega)) (profileInc φ (by omega)).rank k μ) ↔
      φ.Satisfiable :=
  exists_isKStable_iff_of_validRank hk (validRank_profileInc φ (by omega))

/-- **T2 Preference Profile** (`GraphProfile ⊤`) with complete lists (`G = K_N`). -/
def profileComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) : GraphProfile (⊤ : SimpleGraph (V φ k)) :=
  completeListProfile (prefComp φ hk) (prefComp_nodup φ hk) (not_mem_prefComp_self φ hk)
    (fun x y hne => (mem_prefComp_iff φ hk x y).mpr hne)

/-- Concrete `ValidRank` instance for T2 (`profileComp` on `⊤ : SimpleGraph (V φ k)`). -/
theorem validRank_profileComp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    ValidRank φ k ⊤ (profileComp φ hk).rank := by
  have hG := listGraph_prefComp_eq_top φ hk
  have hv := validRank_of_extends_basePref (φ := φ) (hk := hk)
    (pref := prefComp φ hk) (not_mem_prefComp_self φ hk)
    (fun _ _ => mem_prefComp_symm φ hk)
    (fun x => ⟨(allV φ k).filter fun z => decide (z ≠ x) && !memB z (basePref φ hk x), rfl⟩)
  rw [hG] at hv
  exact hv

/-- **Main Theorem T2a (Complete Lists, `GraphProfile ⊤`, all `k ≥ 2`)**: for every 3-SAT formula `φ`
and every `k ≥ 2`, the constructed complete-list instance `(⊤, profileComp φ _)` on
`4 * φ.numVars + 12 * φ.clauses.length + (4 * k - 2)` vertices admits a `k`-stable matching
if and only if `φ` is satisfiable. -/
theorem exists_isKStable_complete_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (V φ k), IsKStable ⊤ (profileComp φ (by omega)).rank k μ) ↔
      φ.Satisfiable :=
  exists_isKStable_iff_of_validRank hk (validRank_profileComp φ (by omega))

/-- **T2 Upstream `CompleteProfile`** on `Fin (Fintype.card (V φ k))` (matching `RoommatesEven/Upstream.lean`). -/
noncomputable def completeProfileOfFormula (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    CompleteProfile (Fintype.card (V φ k)) :=
  graphProfileTopToComplete (profileComp φ hk) (Fintype.equivFin (V φ k)).symm

/-- **Main Theorem T2b (Complete Lists, `CompleteProfile`, all `k ≥ 2`)**: for every 3-SAT formula
`φ` and every `k ≥ 2`, the upstream `CompleteProfile` on `4n + 12m + (4k - 2)` agents admits a
`k`-stable matching if and only if `φ` is satisfiable. -/
theorem exists_isKStable_completeProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Fin (Fintype.card (V φ k))),
        IsKStable ⊤ (completeProfileOfFormula φ (by omega)).partnerRank k μ) ↔
      φ.Satisfiable := by
  rw [completeProfileOfFormula, exists_isKStable_completeProfile_iff_top]
  exact exists_isKStable_complete_iff φ hk

/-- **Specialization to `k = 2` (Incomplete Lists)** — `2-STABLE` on incomplete lists. -/
theorem exists_is2Stable_incomplete_iff (φ : Formula) :
    (∃ μ : Matching (V φ 2),
        IsKStable (graphInc φ (by omega)) (profileInc φ (by omega)).rank 2 μ) ↔
      φ.Satisfiable :=
  exists_isKStable_incomplete_iff φ (by omega)

/-- **Specialization to `k = 2` (Complete Lists, `CompleteProfile`)** — `2-STABLE` on complete lists. -/
theorem exists_is2Stable_completeProfile_iff (φ : Formula) :
    (∃ μ : Matching (Fin (Fintype.card (V φ 2))),
        IsKStable ⊤ (completeProfileOfFormula φ (by omega)).partnerRank 2 μ) ↔
      φ.Satisfiable :=
  exists_isKStable_completeProfile_iff φ (by omega)

end Roommates.Complexity
