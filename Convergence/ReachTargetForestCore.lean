import Convergence.Defs
import Complexity.NPComplete
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Core Construction for Target Reachability with Independent High-Degree Vertices (`k ≥ 2`)

Defines `ForestV φ k`, the bipartite acceptability graph `forestGraph φ hk`, the strict preference
profile `forestProfile φ hk`, the acceptable start matching `forestStart φ k`, and the acceptable
`k`-stable target matching `forestTarget φ k` directly from a 3-CNF formula `φ : Formula`.

The graph `forestGraph φ hk` itself contains 4-cycles (variable gadgets) and 6-cycles (clause
gadgets) and is not a forest; only its high-degree induced subgraph `{v | deg(v) ≥ 2 * k}` is
edgeless (an independent set, hence acyclic), because every color-`true` vertex has degree
`≤ k + 1 < 2 * k`.

Relation to prior work: the 4-vertex variable gadgets and single-sided clause-incidence edges ranked
below the initial crossed edge follow the central construction of Hoefer and Wagner (WINE 2014,
arXiv:1409.4304, Appendix A.5; also Hoefer, Vaz and Wagner, "Dynamics in matching and coalition
formation games with structural constraints", Theorem 3),
adapted here to rank-gap `k`-blocking dynamics (`k ≥ 2`, Fanelli and Moscardelli, ECAI 2025) by
inserting frozen 2-vertex pad chains and using a 6-vertex 3-cycle clause gadget of degree `k + 1`.
-/

namespace Roommates.Convergence.ReachTargetForest

open Roommates
open Roommates.Convergence
open Roommates.Complexity

/-- Core vertices: variable vertices `(v, pol, s)` and clause vertices `(c, isY, j)`. -/
abbrev CoreV (φ : Formula) :=
  (Fin φ.numVars × Bool × Bool) ⊕ (Fin φ.clauses.length × Bool × Fin 3)

/-- Pad pair identifiers: variable base pads, occurrence pads, clause-X pads, clause-Y pads. -/
abbrev PadId (φ : Formula) (k : ℕ) :=
  ((Fin φ.numVars × Bool × Bool) × Fin (k - 1)) ⊕
  ((Fin φ.clauses.length × Fin 3) × Fin (k - 1)) ⊕
  ((Fin φ.clauses.length × Fin 3) × Fin (k - 2)) ⊕
  ((Fin φ.clauses.length × Fin 3) × Fin (k - 1))

/-- Full vertex type: core vertices plus private 2-vertex pad chains `(pA, pB)`. -/
abbrev ForestV (φ : Formula) (k : ℕ) := CoreV φ ⊕ (PadId φ k × Bool)

instance (φ : Formula) : DecidableEq (CoreV φ) :=
  instDecidableEqSum

instance (φ : Formula) (k : ℕ) : DecidableEq (PadId φ k) :=
  instDecidableEqSum

instance (φ : Formula) (k : ℕ) : DecidableEq (ForestV φ k) :=
  instDecidableEqSum

theorem card_ForestV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (ForestV φ k) =
      (8 * k - 4) * φ.numVars + (18 * k - 18) * φ.clauses.length := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [ForestV, CoreV, PadId, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  have h3 : 8 * (m + 2) - 4 = 8 * m + 12 := by omega
  have h4 : 18 * (m + 2) - 18 = 18 * m + 18 := by omega
  rw [h1, h2, h3, h4]
  ring

/-- Cyclic successor on `Fin 3`: `0 ↦ 1 ↦ 2 ↦ 0`. -/
def next3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩

/-- Cyclic predecessor on `Fin 3`: `0 ↦ 2 ↦ 1 ↦ 0`. -/
def prev3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

theorem prev3_next3 (j : Fin 3) : prev3 (next3 j) = j := by fin_cases j <;> decide
theorem next3_prev3 (j : Fin 3) : next3 (prev3 j) = j := by fin_cases j <;> decide
theorem next3_ne (j : Fin 3) : next3 j ≠ j := by fin_cases j <;> decide
theorem prev3_ne (j : Fin 3) : prev3 j ≠ j := by fin_cases j <;> decide

/-- All occurrences `(c, j)` of literal `(v, pol)` in `φ`, in deterministic duplicate-free order. -/
def litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool) : List (Fin φ.clauses.length × Fin 3) :=
  (allOccs φ).filter fun o => decide (φ.clauses[o.1] o.2 = (v, pol))

theorem mem_litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool)
    (o : Fin φ.clauses.length × Fin 3) :
    o ∈ litOccs φ v pol ↔ φ.clauses[o.1] o.2 = (v, pol) := by
  simp [litOccs, mem_allOccs]

theorem nodup_litOccs (φ : Formula) (v : Fin φ.numVars) (pol : Bool) :
    (litOccs φ v pol).Nodup :=
  (nodup_allOccs φ).filter _

/-- Core vertex owning pad pair `pid`. -/
def padOwner (φ : Formula) {k : ℕ} : PadId φ k → CoreV φ
  | .inl (p, _) => .inl p
  | .inr (.inl ((c, j), _)) => .inl ((φ.clauses[c] j).1, (φ.clauses[c] j).2, false)
  | .inr (.inr (.inl ((c, j), _))) => .inr (c, false, j)
  | .inr (.inr (.inr ((c, j), _))) => .inr (c, true, j)

/-- Bipartition color of a core vertex: `var _ _ s ↦ s`, `clX ↦ true`, `clY ↦ false`. -/
def coreColor (φ : Formula) : CoreV φ → Bool
  | .inl (_, _, s) => s
  | .inr (_, isY, _) => !isY

/-- Bipartition color of every vertex in `ForestV φ k`. -/
def forestColor (φ : Formula) {k : ℕ} : ForestV φ k → Bool
  | .inl u => coreColor φ u
  | .inr (pid, false) => !(coreColor φ (padOwner φ pid))
  | .inr (pid, true) => coreColor φ (padOwner φ pid)

/-- Strict preference list of every vertex in `ForestV φ k`. -/
def forestList (φ : Formula) (k : ℕ) : ForestV φ k → List (ForestV φ k)
  | .inl (.inl (v, pol, true)) =>
      [.inl (.inl (v, pol, false))] ++
      (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, true), t), false)) ++
      [.inl (.inl (v, !pol, false))]
  | .inl (.inl (v, pol, false)) =>
      [.inl (.inl (v, pol, true))] ++
      (List.finRange (k - 1)).map (fun t => .inr (.inl ((v, pol, false), t), false)) ++
      [.inl (.inl (v, !pol, true))] ++
      (litOccs φ v pol).flatMap (fun o =>
        [.inl (.inr (o.1, false, o.2))] ++
        (List.finRange (k - 1)).map (fun t => .inr (.inr (.inl (o, t)), false)))
  | .inl (.inr (c, false, j)) =>
      let lit := φ.clauses[c] j
      [.inl (.inl (lit.1, lit.2, false)), .inl (.inr (c, true, next3 j))] ++
      (List.finRange (k - 2)).map (fun t => .inr (.inr (.inr (.inl ((c, j), t))), false)) ++
      [.inl (.inr (c, true, j))]
  | .inl (.inr (c, true, j)) =>
      [.inl (.inr (c, false, prev3 j))] ++
      (List.finRange (k - 1)).map (fun t => .inr (.inr (.inr (.inr ((c, j), t))), false)) ++
      [.inl (.inr (c, false, j))]
  | .inr (pid, false) => [.inr (pid, true), .inl (padOwner φ pid)]
  | .inr (pid, true) => [.inr (pid, false)]

/-- Computable 0-based index of `a` in `l`. -/
def idxOfDec {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else idxOfDec a xs + 1

theorem idxOfDec_lt_length_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → idxOfDec a l < l.length
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [idxOfDec]
      split_ifs with hx
      · simp
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hx
        · have := idxOfDec_lt_length_of_mem hmem; simp; omega

theorem getElem_idxOfDec {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α} (h : a ∈ l), l[idxOfDec a l]'(idxOfDec_lt_length_of_mem h) = a
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [idxOfDec]
      split_ifs with hx
      · simpa using hx
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hx
        · simpa using getElem_idxOfDec hmem

theorem idxOfDec_append_of_mem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → idxOfDec a (l₁ ++ l₂) = idxOfDec a l₁
  | [], _, h => by simp at h
  | x :: xs, l₂, h => by
      simp only [List.cons_append, idxOfDec]
      split_ifs with hx
      · rfl
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hx
        · rw [idxOfDec_append_of_mem hmem]

theorem idxOfDec_append_of_notMem {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l₁ l₂ : List α}, a ∉ l₁ → idxOfDec a (l₁ ++ l₂) = l₁.length + idxOfDec a l₂
  | [], _, _ => by simp
  | x :: xs, l₂, h => by
      rw [List.mem_cons, not_or] at h
      simp only [List.cons_append, idxOfDec, if_neg (Ne.symm h.1), List.length_cons]
      rw [idxOfDec_append_of_notMem h.2]; omega

private theorem nodup_occBlocks (φ : Formula) (k : ℕ) (v : Fin φ.numVars) (pol : Bool) :
    ((litOccs φ v pol).flatMap fun o =>
      [.inl (.inr (o.1, false, o.2))] ++
      (List.finRange (k - 1)).map (fun t =>
        (Sum.inr (.inr (.inl (o, t)), false) : ForestV φ k))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro o _
    rw [List.nodup_append]
    refine ⟨List.nodup_singleton _, (List.nodup_finRange _).map (by intro a b h; simpa using h), ?_⟩
    intro a ha b hb heq
    simp only [List.mem_singleton, List.mem_map] at ha hb
    rcases hb with ⟨_, _, rfl⟩
    rw [ha] at heq; cases heq
  · refine (nodup_litOccs φ v pol).imp_of_mem ?_
    intro o₁ _ o₂ _ hne a ha₁ ha₂
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha₁ ha₂
    rcases ha₁ with rfl | ⟨t₁, _, rfl⟩
    · rcases ha₂ with h | ⟨_, _, h⟩
      · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        exact hne (Prod.ext h.1 h.2.2)
      · cases h
    · rcases ha₂ with h | ⟨t₂, _, h⟩
      · cases h
      · simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
        exact hne h.1.1.symm

private theorem forestList_nodup (φ : Formula) (k : ℕ) (u : ForestV φ k) :
    (forestList φ k u).Nodup := by
  have hnd : ∀ {n : ℕ} {f : Fin n → ForestV φ k}, Function.Injective f →
      ((List.finRange n).map f).Nodup := fun hf => (List.nodup_finRange _).map hf
  rcases u with (⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
  · cases s
    · simp only [forestList, List.nodup_append, List.nodup_singleton, true_and, nodup_occBlocks]
      refine ⟨⟨⟨hnd (fun _ _ h => by simpa using h), ?_⟩, ?_⟩, ?_⟩
      · intro a ha b hb heq; simp at ha hb; rcases hb with ⟨_, rfl⟩; subst ha; cases heq
      · intro a ha b hb heq
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
        subst hb; rcases ha with rfl | ⟨_, _, rfl⟩
        · cases pol <;> simp at heq
        · cases heq
      · intro a ha b hb heq
        simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at ha hb
        rcases hb with ⟨o, _, rfl | ⟨_, _, rfl⟩⟩ <;>
          (rcases ha with ((rfl | ⟨_, _, rfl⟩) | rfl) <;> cases heq)
    · simp only [forestList, List.nodup_append, List.nodup_singleton, true_and]
      refine ⟨⟨hnd (fun _ _ h => by simpa using h), ?_⟩, ?_⟩
      · intro a ha b hb heq; simp at ha hb; rcases hb with ⟨_, rfl⟩; subst ha; cases heq
      · intro a ha b hb heq
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
        subst hb; rcases ha with rfl | ⟨_, _, rfl⟩
        · cases pol <;> simp at heq
        · cases heq
  · cases isY
    · dsimp only [forestList]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨?_, hnd (fun _ _ h => by simpa using h), ?_⟩, List.nodup_singleton _, ?_⟩
      · simp
      · intro a ha b hb heq
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ha hb
        rcases hb with ⟨_, _, rfl⟩; rcases ha with rfl | rfl <;> cases heq
      · intro a ha b hb heq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map] at ha hb
        subst hb; rcases ha with (rfl | rfl) | ⟨_, _, rfl⟩
        · cases heq
        · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at heq
          exact next3_ne j heq.2.2
        · cases heq
    · simp only [forestList, List.nodup_append, List.nodup_singleton, true_and]
      refine ⟨⟨hnd (fun _ _ h => by simpa using h), ?_⟩, ?_⟩
      · intro a ha b hb heq; simp at ha hb; rcases hb with ⟨_, rfl⟩; subst ha; cases heq
      · intro a ha b hb heq
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha hb
        subst hb; rcases ha with rfl | ⟨_, _, rfl⟩
        · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at heq
          exact prev3_ne j heq.2.2
        · cases heq
  · cases b <;> simp [forestList]

theorem forestList_color_ne (φ : Formula) (k : ℕ) {u v : ForestV φ k}
    (h : v ∈ forestList φ k u) : forestColor φ u ≠ forestColor φ v := by
  rcases u with (⟨w, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
  · cases s
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_flatMap] at h
      rcases h with (((rfl | ⟨t, _, rfl⟩) | rfl) | ⟨o, ho, rfl | ⟨t, _, rfl⟩⟩)
      all_goals simp [forestColor, coreColor, padOwner]
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at h
      rcases h with (rfl | ⟨t, _, rfl⟩) | rfl <;> simp [forestColor, coreColor, padOwner]
  · cases isY
    · simp only [forestList, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with ((rfl | rfl) | ⟨t, _, rfl⟩) | rfl <;> simp [forestColor, coreColor, padOwner]
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at h
      rcases h with (rfl | ⟨t, _, rfl⟩) | rfl <;> simp [forestColor, coreColor, padOwner]
  · cases b
    · simp only [forestList, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases coreColor φ (padOwner φ pid) <;> simp [forestColor]
    · simp only [forestList, List.mem_singleton] at h
      subst h; cases coreColor φ (padOwner φ pid) <;> simp [forestColor]

theorem forestList_mem_symm (φ : Formula) (k : ℕ) {u v : ForestV φ k}
    (h : v ∈ forestList φ k u) : u ∈ forestList φ k v := by
  rcases u with (⟨w, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
  · cases s
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_flatMap] at h
      rcases h with (((rfl | ⟨t, ht, rfl⟩) | rfl) | ⟨o, ho, rfl | ⟨t, ht, rfl⟩⟩)
      · simp [forestList]
      · simp [forestList, padOwner]
      · simp [forestList]
      · have heq := (mem_litOccs φ w pol o).mp ho
        simp [forestList, heq]
      · have heq := (mem_litOccs φ w pol o).mp ho
        simp [forestList, padOwner, heq]
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at h
      rcases h with (rfl | ⟨t, ht, rfl⟩) | rfl <;> simp [forestList, padOwner]
  · cases isY
    · simp only [forestList, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at h
      rcases h with ((rfl | rfl) | ⟨t, ht, rfl⟩) | rfl
      · simp only [forestList, List.mem_append, List.mem_flatMap]
        right; refine ⟨(c, j), (mem_litOccs φ _ _ (c, j)).2 rfl, ?_⟩; simp
      · simp [forestList, prev3_next3]
      · simp [forestList, padOwner]
      · simp [forestList]
    · simp only [forestList, List.mem_append, List.mem_singleton, List.mem_map] at h
      rcases h with (rfl | ⟨t, ht, rfl⟩) | rfl
      · simp [forestList, next3_prev3]
      · simp [forestList, padOwner]
      · simp [forestList]
  · cases b
    · simp only [forestList, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp [forestList]
      · rcases pid with ⟨⟨w, pol, s⟩, t⟩ | (⟨⟨c, j⟩, t⟩ | (⟨⟨c, j⟩, t⟩ | ⟨⟨c, j⟩, t⟩))
        · cases s <;> simp [padOwner, forestList, List.mem_finRange]
        · simp only [padOwner, forestList, List.mem_append, List.mem_flatMap]
          right; refine ⟨(c, j), (mem_litOccs φ _ _ (c, j)).2 rfl, ?_⟩
          simp [List.mem_finRange]
        · simp [padOwner, forestList, List.mem_finRange]
        · simp [padOwner, forestList, List.mem_finRange]
    · simp only [forestList, List.mem_singleton] at h
      subst h; simp [forestList]

/-- Computable list membership decision procedure. -/
def decListMem {α : Type*} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then isTrue (by simp [h])
      else match decListMem a xs with
        | isTrue hm => isTrue (by simp [hm])
        | isFalse hm => isFalse (by simp [h, hm])

/-- Acceptability graph `forestGraph φ hk`: edges are given by `forestList φ k`. -/
def forestGraph (φ : Formula) {k : ℕ} (_ : 2 ≤ k) : SimpleGraph (ForestV φ k) where
  Adj u v := v ∈ forestList φ k u
  symm _ _ h := forestList_mem_symm φ k h
  loopless _ h := forestList_color_ne φ k h rfl

instance (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : DecidableRel (forestGraph φ hk).Adj :=
  fun u v => decListMem v (forestList φ k u)

theorem forestGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : ForestV φ k)
    (h : (forestGraph φ hk).Adj u v) : forestColor φ u ≠ forestColor φ v :=
  forestList_color_ne φ k h

theorem forestGraph_degree_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : ForestV φ k) :
    (forestGraph φ hk).degree u = (forestList φ k u).length := by
  rw [SimpleGraph.degree, ← List.toFinset_card_of_nodup (forestList_nodup φ k u)]
  congr 1; ext v; simp [SimpleGraph.neighborFinset, forestGraph]

theorem forestList_length_lt_of_color_true (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u : ForestV φ k) (hc : forestColor φ u = true) :
    (forestList φ k u).length < 2 * k := by
  rcases u with (⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
  · cases s
    · simp [forestColor, coreColor] at hc
    · simp [forestList]; omega
  · cases isY
    · simp [forestList]; omega
    · simp [forestColor, coreColor] at hc
  · cases b <;> simp [forestList] <;> omega

theorem forestGraph_degree_lt_of_color_true (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u : ForestV φ k) (hc : forestColor φ u = true) :
    (forestGraph φ hk).degree u < 2 * k := by
  rw [forestGraph_degree_eq φ hk u]
  exact forestList_length_lt_of_color_true φ hk u hc

/-- No two high-degree vertices (`deg ≥ 2 * k`) are adjacent in `forestGraph φ hk`. -/
theorem forestGraph_high_indep (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : ForestV φ k)
    (hu : 2 * k ≤ (forestGraph φ hk).degree u) (hv : 2 * k ≤ (forestGraph φ hk).degree v) :
    ¬ (forestGraph φ hk).Adj u v := by
  intro hadj
  have hcu : forestColor φ u = false := by
    cases h : forestColor φ u
    · rfl
    · exact absurd (forestGraph_degree_lt_of_color_true φ hk u h) (by omega)
  have hcv : forestColor φ v = false := by
    cases h : forestColor φ v
    · rfl
    · exact absurd (forestGraph_degree_lt_of_color_true φ hk v h) (by omega)
  exact forestGraph_bipartite φ hk u v hadj (by rw [hcu, hcv])

/-- The subgraph of `forestGraph φ hk` induced by vertices of degree `≥ 2 * k` is acyclic. -/
theorem forestGraph_high_isAcyclic (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ((forestGraph φ hk).induce {v : ForestV φ k | 2 * k ≤ (forestGraph φ hk).degree v}).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj _ =>
    exact forestGraph_high_indep φ hk v.1 w.1 v.2 w.2 hadj

/-- Strict preference profile `forestProfile φ hk` on `forestGraph φ hk`. -/
def forestProfile (φ : Formula) {k : ℕ} (hk : 2 ≤ k) : GraphProfile (forestGraph φ hk) where
  rank u v :=
    haveI : Decidable (v ∈ forestList φ k u) := decListMem v (forestList φ k u)
    if v ∈ forestList φ k u then idxOfDec v (forestList φ k u) + 1
    else (forestList φ k u).length + 1
  rank_pos u v _ := by split_ifs <;> omega
  rank_le u v hadj := by
    have hmem : v ∈ forestList φ k u := hadj
    rw [forestGraph_degree_eq φ hk u, if_pos hmem]
    exact idxOfDec_lt_length_of_mem hmem
  rank_inj u v₁ v₂ h₁ h₂ heq := by
    have hm₁ : v₁ ∈ forestList φ k u := h₁
    have hm₂ : v₂ ∈ forestList φ k u := h₂
    rw [if_pos hm₁, if_pos hm₂] at heq
    have hidx : idxOfDec v₁ (forestList φ k u) = idxOfDec v₂ (forestList φ k u) := by omega
    rw [← getElem_idxOfDec hm₁, ← getElem_idxOfDec hm₂]
    congr 1
  rank_self u := by
    have hnot : u ∉ forestList φ k u := fun h => forestList_color_ne φ k h rfl
    rw [forestGraph_degree_eq φ hk u, if_neg hnot]

theorem rank_eq_idxOfDec_add_one (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    {u v : ForestV φ k} (h : v ∈ forestList φ k u) :
    (forestProfile φ hk).rank u v = idxOfDec v (forestList φ k u) + 1 := by
  simp only [forestProfile, if_pos h]

/-- Start matching raw involution: vars crossed, clauses `clX c j ↔ clY c j`, pads `pA ↔ pB`. -/
def forestStartFun (φ : Formula) (k : ℕ) : ForestV φ k → ForestV φ k
  | .inl (.inl (v, pol, s)) => .inl (.inl (v, !pol, !s))
  | .inl (.inr (c, isY, j)) => .inl (.inr (c, !isY, j))
  | .inr (pid, b) => .inr (pid, !b)

private theorem forestStartFun_involutive (φ : Formula) (k : ℕ) :
    Function.Involutive (forestStartFun φ k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩) <;> simp [forestStartFun]

/-- Acceptable starting matching `μ₀`. -/
def forestStart (φ : Formula) (k : ℕ) : Matching (ForestV φ k) :=
  ⟨(forestStartFun_involutive φ k).toPerm _, forestStartFun_involutive φ k⟩

@[simp] theorem forestStart_apply (φ : Formula) (k : ℕ) (x : ForestV φ k) :
    (forestStart φ k).val x = forestStartFun φ k x := rfl

/-- Target matching raw involution: vars parallel, clauses `clX c j ↔ clY c (next3 j)`, pads `pA ↔ pB`. -/
def forestTargetFun (φ : Formula) (k : ℕ) : ForestV φ k → ForestV φ k
  | .inl (.inl (v, pol, s)) => .inl (.inl (v, pol, !s))
  | .inl (.inr (c, false, j)) => .inl (.inr (c, true, next3 j))
  | .inl (.inr (c, true, j)) => .inl (.inr (c, false, prev3 j))
  | .inr (pid, b) => .inr (pid, !b)

private theorem forestTargetFun_involutive (φ : Formula) (k : ℕ) :
    Function.Involutive (forestTargetFun φ k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩)
  · simp [forestTargetFun]
  · cases isY <;> simp [forestTargetFun, prev3_next3, next3_prev3]
  · simp [forestTargetFun]

/-- Acceptable `k`-stable target matching `μ*`. -/
def forestTarget (φ : Formula) (k : ℕ) : Matching (ForestV φ k) :=
  ⟨(forestTargetFun_involutive φ k).toPerm _, forestTargetFun_involutive φ k⟩

@[simp] theorem forestTarget_apply (φ : Formula) (k : ℕ) (x : ForestV φ k) :
    (forestTarget φ k).val x = forestTargetFun φ k x := rfl

theorem forestStart_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (forestGraph φ hk) (forestStart φ k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩)
  · right; cases s <;> simp [forestGraph, forestStartFun, forestList]
  · right; cases isY <;> simp [forestGraph, forestStartFun, forestList]
  · right; cases b <;> simp [forestGraph, forestStartFun, forestList]

theorem forestTarget_isAcceptable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (forestGraph φ hk) (forestTarget φ k) := by
  rintro ((⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩)
  · right; cases s <;> simp [forestGraph, forestTargetFun, forestList]
  · right; cases isY <;> simp [forestGraph, forestTargetFun, forestList]
  · right; cases b <;> simp [forestGraph, forestTargetFun, forestList]

private theorem forestTarget_rank_one_of_not_clX (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u : ForestV φ k) (hnotx : ∀ c j, u ≠ .inl (.inr (c, false, j))) :
    (forestProfile φ hk).rank u ((forestTarget φ k).val u) = 1 := by
  rcases u with (⟨v, pol, s⟩ | ⟨c, isY, j⟩) | ⟨pid, b⟩
  · cases s
    · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestTargetFun, forestList])]
      simp [forestTargetFun, forestList, idxOfDec]
    · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestTargetFun, forestList])]
      simp [forestTargetFun, forestList, idxOfDec]
  · cases isY
    · exact absurd rfl (hnotx c j)
    · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestTargetFun, forestList])]
      simp [forestTargetFun, forestList, idxOfDec]
  · cases b
    · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestTargetFun, forestList])]
      simp [forestTargetFun, forestList, idxOfDec]
    · rw [rank_eq_idxOfDec_add_one φ hk (by simp [forestTargetFun, forestList])]
      simp [forestTargetFun, forestList, idxOfDec]

/-- `forestTarget φ k` is `k`-stable for every 3-CNF formula `φ` and every `k ≥ 2`. -/
theorem forestTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (forestGraph φ hk) (forestProfile φ hk).rank k (forestTarget φ k) := by
  refine ⟨forestTarget_isAcceptable φ hk, ?_⟩
  intro u v ⟨hadj, _, hu, hv⟩
  by_cases hux : ∃ c j, u = .inl (.inr (c, false, j))
  · by_cases hvx : ∃ c j, v = .inl (.inr (c, false, j))
    · rcases hux with ⟨c₁, j₁, rfl⟩; rcases hvx with ⟨c₂, j₂, rfl⟩
      exact forestGraph_bipartite φ hk _ _ hadj (by simp [forestColor, coreColor])
    · push_neg at hvx
      have hr := forestTarget_rank_one_of_not_clX φ hk v hvx
      have hpos := (forestProfile φ hk).rank_pos v u hadj.symm
      omega
  · push_neg at hux
    have hr := forestTarget_rank_one_of_not_clX φ hk u hux
    have hpos := (forestProfile φ hk).rank_pos u v hadj
    omega

end Roommates.Convergence.ReachTargetForest
