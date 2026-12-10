import Complexity.NPComplete
import Convergence.K1CompleteTargetProj

/-!
# Incomplete-List 3-SAT Reduction for `k = 1` Target Reachability

Proves again in Lean the known incomplete-list 3-SAT reduction of Hoefer and Wagner
("Matching dynamics with constraints", `arXiv:1409.4304`, Theorem 3 of Section 2.2, case 5,
and Appendix A.5; also Hoefer, Vaz, and Wagner, "Dynamics in matching and coalition formation
games with structural constraints", Theorem 3, case 6) on balanced sides `K1Side φ ⊕ K1Side φ`
(`|K1Side φ| = 2 * φ.numVars + 2 * φ.clauses.length`), with acceptable initial matching
`k1Start φ` (in which every vertex is matched) and acceptable perfect target matching
`k1Target φ` that is `1`-stable for each formula `φ`.
-/

namespace Roommates.Convergence.K1CompleteTarget

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ReachTargetBip
open Roommates.Convergence.ReachTargetBipComplete

/-- One side of the balanced bipartite reduction instance for a 3-CNF formula `φ`. -/
abbrev K1Side (φ : Formula) := (Fin φ.numVars × Bool) ⊕ (Fin φ.clauses.length × Bool)

/-- Full vertex type `K1Side φ ⊕ K1Side φ`. -/
abbrev K1V (φ : Formula) := K1Side φ ⊕ K1Side φ

theorem card_k1Side_eq (φ : Formula) :
    Fintype.card (K1Side φ) = 2 * φ.numVars + 2 * φ.clauses.length := by
  simp [K1Side, Fintype.card_sum, Fintype.card_prod]
  omega

/-- Left variable vertex `u_{x_i}` (`b = true`) or `u_{¬x_i}` (`b = false`). -/
abbrev uLit (φ : Formula) (i : Fin φ.numVars) (b : Bool) : K1V φ := .inl (.inl (i, b))
/-- Left clause vertex `v_{C_c}`. -/
abbrev vCl (φ : Formula) (c : Fin φ.clauses.length) : K1V φ := .inl (.inr (c, false))
/-- Left clause auxiliary vertex `v'_{C_c}`. -/
abbrev vpCl (φ : Formula) (c : Fin φ.clauses.length) : K1V φ := .inl (.inr (c, true))
/-- Right variable vertex `w_{x_i}` (`b = true`) or `w_{¬x_i}` (`b = false`). -/
abbrev wLit (φ : Formula) (i : Fin φ.numVars) (b : Bool) : K1V φ := .inr (.inl (i, b))
/-- Right clause vertex `y_{C_c}`. -/
abbrev yCl (φ : Formula) (c : Fin φ.clauses.length) : K1V φ := .inr (.inr (c, false))
/-- Right clause auxiliary vertex `y'_{C_c}`. -/
abbrev ypCl (φ : Formula) (c : Fin φ.clauses.length) : K1V φ := .inr (.inr (c, true))

/-- Bipartition coloring on `K1V φ`. -/
def k1Color (φ : Formula) : K1V φ → Bool := Sum.isRight

/-- Decidable check whether literal `lit` appears in clause `c` of `φ`. -/
def litInClause (φ : Formula) (c : Fin φ.clauses.length) (lit : Fin φ.numVars × Bool) : Bool :=
  (List.finRange 3).any (fun j => decide (φ.clauses[c] j = lit))

theorem litInClause_eq_true (φ : Formula) (c : Fin φ.clauses.length) (lit : Fin φ.numVars × Bool) :
    litInClause φ c lit = true ↔ ∃ j : Fin 3, φ.clauses[c] j = lit := by
  simp [litInClause, List.any_eq_true]

/-- Duplicate-free canonical list of all literals `(i, b)`. -/
def allLits (φ : Formula) : List (Fin φ.numVars × Bool) :=
  (List.finRange φ.numVars).flatMap (fun i => [(i, true), (i, false)])

theorem mem_allLits (φ : Formula) (p : Fin φ.numVars × Bool) : p ∈ allLits φ := by
  simp only [allLits, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases p with ⟨i, b⟩; cases b <;> exact ⟨i, by simp⟩

theorem allLits_nodup (φ : Formula) : (allLits φ).Nodup := by
  unfold allLits
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, ?_⟩
  refine (List.nodup_finRange φ.numVars).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
  intro x hx₁ hx₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (Prod.mk.inj h).1

/-- Incident right literal vertices of clause `c`. -/
def clLits (φ : Formula) (c : Fin φ.clauses.length) : List (K1V φ) :=
  ((allLits φ).filter (litInClause φ c)).map (fun p => wLit φ p.1 p.2)

/-- Incident left clause vertices of literal `lit`, in decreasing clause-index order. -/
def litClauses (φ : Formula) (lit : Fin φ.numVars × Bool) : List (K1V φ) :=
  (((List.finRange φ.clauses.length).reverse).filter (fun c => litInClause φ c lit)).map (vCl φ)

theorem mem_clLits {φ : Formula} {c : Fin φ.clauses.length} {x : K1V φ} :
    x ∈ clLits φ c ↔ ∃ i b, x = wLit φ i b ∧ litInClause φ c (i, b) = true := by
  simp only [clLits, List.mem_map, List.mem_filter, mem_allLits, true_and]
  constructor
  · rintro ⟨⟨i, b⟩, hlit, rfl⟩; exact ⟨i, b, rfl, hlit⟩
  · rintro ⟨i, b, rfl, hlit⟩; exact ⟨(i, b), hlit, rfl⟩

theorem clLits_nodup (φ : Formula) (c : Fin φ.clauses.length) : (clLits φ c).Nodup := by
  refine ((allLits_nodup φ).filter _).map ?_
  intro p₁ p₂ h
  rcases p₁ with ⟨i₁, b₁⟩; rcases p₂ with ⟨i₂, b₂⟩
  have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  exact Prod.ext this.1 this.2

theorem mem_litClauses {φ : Formula} {lit : Fin φ.numVars × Bool} {x : K1V φ} :
    x ∈ litClauses φ lit ↔ ∃ c, x = vCl φ c ∧ litInClause φ c lit = true := by
  simp only [litClauses, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨c, hlit, rfl⟩; exact ⟨c, rfl, hlit⟩
  · rintro ⟨c, rfl, hlit⟩; exact ⟨c, hlit, rfl⟩

theorem litClauses_nodup (φ : Formula) (lit : Fin φ.numVars × Bool) : (litClauses φ lit).Nodup := by
  refine ((List.nodup_reverse.mpr (List.nodup_finRange _)).filter _).map ?_
  intro c₁ c₂ h
  exact (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).1

/-- Incomplete strict preference lists for the `k = 1` 3-SAT reduction. -/
def k1Pref (φ : Formula) : K1V φ → List (K1V φ)
  | .inl (.inl (i, b)) => [wLit φ i b, wLit φ i (!b)]
  | .inl (.inr (c, false)) => clLits φ c ++ [yCl φ c, ypCl φ c]
  | .inl (.inr (c, true)) => [ypCl φ c, yCl φ c]
  | .inr (.inl (i, b)) => [uLit φ i b, uLit φ i (!b)] ++ litClauses φ (i, b)
  | .inr (.inr (c, false)) => [vpCl φ c, vCl φ c]
  | .inr (.inr (c, true)) => [vCl φ c, vpCl φ c]

theorem k1Pref_nodup (φ : Formula) (u : K1V φ) : (k1Pref φ u).Nodup := by
  rcases u with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · simp [k1Pref]
  · simp only [k1Pref, List.nodup_append]
    refine ⟨clLits_nodup φ c, by simp, fun x hx y hy hxy => ?_⟩
    subst hxy; rcases mem_clLits.mp hx with ⟨i, b, rfl, _⟩; simp at hy
  · simp [k1Pref]
  · simp only [k1Pref, List.nodup_append]
    refine ⟨by simp, litClauses_nodup φ (i, b), fun x hx y hy hxy => ?_⟩
    subst hxy; rcases mem_litClauses.mp hy with ⟨c, rfl, _⟩; simp at hx
  · simp [k1Pref]
  · simp [k1Pref]

theorem k1Pref_color (φ : Formula) (u v : K1V φ) (hv : v ∈ k1Pref φ u) :
    k1Color φ u ≠ k1Color φ v := by
  rcases u with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Color]
  · simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | rfl | rfl
    · rcases mem_clLits.mp h with ⟨i, b, rfl, _⟩; simp [k1Color]
    · simp [k1Color]
    · simp [k1Color]
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Color]
  · simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | h
    · simp [k1Color]
    · simp [k1Color]
    · rcases mem_litClauses.mp h with ⟨c, rfl, _⟩; simp [k1Color]
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Color]
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Color]

theorem k1Pref_symm (φ : Formula) (u v : K1V φ) (hv : v ∈ k1Pref φ u) :
    u ∈ k1Pref φ v := by
  rcases u with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Pref]
  · simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | rfl | rfl
    · rcases mem_clLits.mp h with ⟨i, b, rfl, hlit⟩
      simp only [k1Pref, List.mem_append]; exact Or.inr (mem_litClauses.mpr ⟨c, rfl, hlit⟩)
    · simp [k1Pref]
    · simp [k1Pref]
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Pref]
  · simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | h
    · simp [k1Pref]
    · simp [k1Pref]
    · rcases mem_litClauses.mp h with ⟨c, rfl, hlit⟩
      simp only [k1Pref, List.mem_append]; exact Or.inl (mem_clLits.mpr ⟨i, b, rfl, hlit⟩)
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Pref]
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [k1Pref]

/-- Incomplete acceptability graph of the `k = 1` 3-SAT reduction. -/
abbrev k1IncGraph (φ : Formula) : SimpleGraph (K1V φ) :=
  bipListGraph (k1Pref φ) (k1Color φ) (k1Pref_color φ) (k1Pref_symm φ)

/-- Incomplete preference profile of the `k = 1` 3-SAT reduction. -/
def k1IncProfile (φ : Formula) : GraphProfile (k1IncGraph φ) :=
  bipListProfile (k1Pref φ) (k1Color φ) (k1Pref_nodup φ) (k1Pref_color φ) (k1Pref_symm φ)

/-- Initial matching `M_0`: `uLit i b ↔ wLit i (!b)`, `vCl c ↔ yCl c`, `vpCl c ↔ ypCl c`. -/
def k1StartFun (φ : Formula) : K1V φ → K1V φ
  | .inl (.inl (i, b)) => wLit φ i (!b)
  | .inl (.inr (c, false)) => yCl φ c
  | .inl (.inr (c, true)) => ypCl φ c
  | .inr (.inl (i, b)) => uLit φ i (!b)
  | .inr (.inr (c, false)) => vCl φ c
  | .inr (.inr (c, true)) => vpCl φ c

theorem k1StartFun_involutive (φ : Formula) : Function.Involutive (k1StartFun φ) := by
  intro x; rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;> simp [k1StartFun]

/-- Perfect initial matching `μ₀` of the `k = 1` 3-SAT reduction. -/
def k1Start (φ : Formula) : Matching (K1V φ) :=
  ⟨(k1StartFun_involutive φ).toPerm _, k1StartFun_involutive φ⟩

theorem k1Start_isAcceptable (φ : Formula) : IsAcceptable (k1IncGraph φ) (k1Start φ) := by
  intro x; right
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;>
    simp [k1Start, k1StartFun, k1IncGraph, bipListGraph, k1Pref]

/-- Target matching `M^*`: `uLit i b ↔ wLit i b`, `vCl c ↔ ypCl c`, `vpCl c ↔ yCl c`. -/
def k1TargetFun (φ : Formula) : K1V φ → K1V φ
  | .inl (.inl (i, b)) => wLit φ i b
  | .inl (.inr (c, false)) => ypCl φ c
  | .inl (.inr (c, true)) => yCl φ c
  | .inr (.inl (i, b)) => uLit φ i b
  | .inr (.inr (c, false)) => vpCl φ c
  | .inr (.inr (c, true)) => vCl φ c

theorem k1TargetFun_involutive (φ : Formula) : Function.Involutive (k1TargetFun φ) := by
  intro x; rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;> simp [k1TargetFun]

/-- Perfect `1`-stable target matching `μ` of the `k = 1` 3-SAT reduction. -/
def k1Target (φ : Formula) : Matching (K1V φ) :=
  ⟨(k1TargetFun_involutive φ).toPerm _, k1TargetFun_involutive φ⟩

theorem k1Target_isAcceptable (φ : Formula) : IsAcceptable (k1IncGraph φ) (k1Target φ) := by
  intro x; right
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;>
    simp [k1Target, k1TargetFun, k1IncGraph, bipListGraph, k1Pref]

theorem k1Target_perfect (φ : Formula) : ∀ u : K1V φ, (k1Target φ).val u ≠ u := by
  intro u; rcases u with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;>
    simp [k1Target, k1TargetFun]

private theorem rk_pos {α : Type*} [DecidableEq α] (pref : α → List α) (u v : α) :
    1 ≤ bipListRank pref u v := by
  unfold bipListRank; split_ifs <;> omega

private theorem rk_head_eq_one {α : Type*} [DecidableEq α] {pref : α → List α}
    {u a : α} {t : List α} (h : pref u = a :: t) :
    bipListRank pref u a = 1 := by
  unfold bipListRank; rw [h, if_pos List.mem_cons_self]; simp [idxOfDec]

private theorem not_strict_better_of_rk_one {α : Type*} [DecidableEq α]
    {pref : α → List α} {u v z : α} (hz : bipListRank pref u z = 1) :
    ¬ (bipListRank pref u v + 1 ≤ bipListRank pref u z) := by
  have := rk_pos pref u v; omega

theorem k1Target_isKStable_inc (φ : Formula) :
    IsKStable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Target φ) := by
  refine ⟨k1Target_isAcceptable φ, fun u v ⟨huv, _, hu, hv⟩ => ?_⟩
  have hmem : v ∈ k1Pref φ u := huv
  change bipListRank (k1Pref φ) u v + 1 ≤ bipListRank (k1Pref φ) u ((k1Target φ).val u) at hu
  change bipListRank (k1Pref φ) v u + 1 ≤ bipListRank (k1Pref φ) v ((k1Target φ).val v) at hv
  rcases u with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu
  · simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hcl | rfl | rfl
    · rcases mem_clLits.mp hcl with ⟨i, b, rfl, _⟩
      exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv
    · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv
    · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv
  · simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv
    · simp [k1Target, k1TargetFun] at hu
  · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu
  · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu
  · exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu

private theorem blockingMove_apply_of_ne {α : Type*} [DecidableEq α] (μ : Matching α)
    {u v : α} (huv : u ≠ v) (hnm : μ.val u ≠ v) {p : α}
    (hpu : p ≠ u) (hpv : p ≠ v) (hmpu : μ.val p ≠ u) (hmpv : μ.val p ≠ v) :
    (blockingMove μ huv hnm).val p = μ.val p := by
  have h1 : p ≠ μ.val u := fun h => hmpu (by rw [h, μ.2 u])
  have h2 : p ≠ μ.val v := fun h => hmpv (by rw [h, μ.2 v])
  exact blockingMove_apply_other μ huv hnm hpu hpv h1 h2

private theorem rk_second_eq_two {α : Type*} [DecidableEq α] {pref : α → List α}
    {u a b : α} {t : List α} (h : pref u = a :: b :: t) (hab : a ≠ b) :
    bipListRank pref u b = 2 := by
  have hmem : b ∈ a :: b :: t := List.mem_cons_of_mem a List.mem_cons_self
  unfold bipListRank; rw [h, if_pos hmem]
  simp [idxOfDec, hab]

private theorem rk_tail_ge_three {α : Type*} [DecidableEq α] {pref : α → List α}
    {u a b v : α} {t : List α} (h : pref u = a :: b :: t) (hva : v ≠ a) (hvb : v ≠ b) :
    3 ≤ bipListRank pref u v := by
  unfold bipListRank; rw [h]
  split_ifs with hm
  · simp [idxOfDec, Ne.symm hva, Ne.symm hvb]
  · simp

private theorem rk_vCl_y_lt_yp (φ : Formula) (c : Fin φ.clauses.length) :
    bipListRank (k1Pref φ) (vCl φ c) (yCl φ c) <
      bipListRank (k1Pref φ) (vCl φ c) (ypCl φ c) := by
  have hy_n : yCl φ c ∉ clLits φ c := by
    intro h; rcases mem_clLits.mp h with ⟨_, _, heq, _⟩; cases heq
  have hyp_n : ypCl φ c ∉ clLits φ c := by
    intro h; rcases mem_clLits.mp h with ⟨_, _, heq, _⟩; cases heq
  have hy_m : yCl φ c ∈ k1Pref φ (vCl φ c) := by simp [k1Pref]
  have hyp_m : ypCl φ c ∈ k1Pref φ (vCl φ c) := by simp [k1Pref]
  unfold bipListRank; rw [if_pos hy_m, if_pos hyp_m]
  simp only [k1Pref, idxOfDec_append_of_notMem hy_n, idxOfDec_append_of_notMem hyp_n, idxOfDec,
    ↓reduceIte]
  have hne : yCl φ c ≠ ypCl φ c := by simp [yCl, ypCl]
  rw [if_neg hne]; omega

/-- Soundness invariant on matchings reachable from `k1Start φ`. -/
private def SoundInv (φ : Formula) (μ : Matching (K1V φ)) : Prop :=
  ∃ val : Fin φ.numVars → Option Bool,
    (∀ i, val i = none →
      μ.val (uLit φ i true) = wLit φ i false ∧
      μ.val (uLit φ i false) = wLit φ i true) ∧
    (∀ i b, val i = some b →
      μ.val (uLit φ i (!b)) = wLit φ i (!b)) ∧
    (∀ c, (μ.val (vCl φ c) ≠ yCl φ c ∨ μ.val (vpCl φ c) ≠ ypCl φ c) →
      ∃ j : Fin 3, val (φ.clauses[c] j).1 = some (φ.clauses[c] j).2)

private theorem soundInv_start (φ : Formula) : SoundInv φ (k1Start φ) := by
  refine ⟨fun _ => none, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro _ _ h; cases h
  · intro _ h; exact h.elim (fun h => (h rfl).elim) (fun h => (h rfl).elim)

private theorem soundInv_wLit_ne_of_none {φ : Formula} {μ : Matching (K1V φ)}
    {val : Fin φ.numVars → Option Bool}
    (hnone : ∀ i, val i = none →
      μ.val (uLit φ i true) = wLit φ i false ∧ μ.val (uLit φ i false) = wLit φ i true)
    {i : Fin φ.numVars} (b : Bool) (hvi : val i = none) :
    μ.val (uLit φ i b) = wLit φ i (!b) ∧ μ.val (wLit φ i b) = uLit φ i (!b) := by
  have ⟨ht, hf⟩ := hnone i hvi
  cases b
  · exact ⟨hf, by simpa using (congrArg μ.val ht).symm.trans (μ.2 _)⟩
  · exact ⟨ht, by simpa using (congrArg μ.val hf).symm.trans (μ.2 _)⟩

private theorem soundInv_preserve {φ : Formula} {μ : Matching (K1V φ)}
    {val : Fin φ.numVars → Option Bool}
    (hI1n : ∀ i, val i = none →
      μ.val (uLit φ i true) = wLit φ i false ∧ μ.val (uLit φ i false) = wLit φ i true)
    (hI1s : ∀ i b, val i = some b → μ.val (uLit φ i (!b)) = wLit φ i (!b))
    (hI2 : ∀ c, (μ.val (vCl φ c) ≠ yCl φ c ∨ μ.val (vpCl φ c) ≠ ypCl φ c) →
      ∃ j : Fin 3, val (φ.clauses[c] j).1 = some (φ.clauses[c] j).2)
    {a b : K1Side φ} (hnm : μ.val (.inl a) ≠ .inr b)
    (hn : ∀ i, val i = none →
      (.inl a : K1V φ) ≠ uLit φ i true ∧ (.inl a : K1V φ) ≠ uLit φ i false ∧
      (.inr b : K1V φ) ≠ wLit φ i true ∧ (.inr b : K1V φ) ≠ wLit φ i false)
    (hs : ∀ i bv, val i = some bv →
      (.inl a : K1V φ) ≠ uLit φ i (!bv) ∧ (.inr b : K1V φ) ≠ wLit φ i (!bv))
    (hc : ∀ c, μ.val (vCl φ c) = yCl φ c → μ.val (vpCl φ c) = ypCl φ c →
      ((.inl a : K1V φ) ≠ vCl φ c ∧ (.inl a : K1V φ) ≠ vpCl φ c ∧
       (.inr b : K1V φ) ≠ yCl φ c ∧ (.inr b : K1V φ) ≠ ypCl φ c) ∨
      ∃ j : Fin 3, val (φ.clauses[c] j).1 = some (φ.clauses[c] j).2) :
    SoundInv φ (blockingMove μ (by simp) hnm) := by
  have hne : (Sum.inl a : K1V φ) ≠ Sum.inr b := by simp
  refine ⟨val, ?_, ?_, ?_⟩
  · intro i hi
    have ⟨ht, hf⟩ := hI1n i hi
    have ⟨h1, h2, h3, h4⟩ := hn i hi
    refine ⟨?_, ?_⟩
    · rw [blockingMove_apply_of_ne _ hne hnm h1.symm (by simp) (by rw [ht]; simp) (by rw [ht]; exact h4.symm), ht]
    · rw [blockingMove_apply_of_ne _ hne hnm h2.symm (by simp) (by rw [hf]; simp) (by rw [hf]; exact h3.symm), hf]
  · intro i bv hi
    have hlock := hI1s i bv hi
    have ⟨h1, h2⟩ := hs i bv hi
    rw [blockingMove_apply_of_ne _ hne hnm h1.symm (by simp) (by rw [hlock]; simp) (by rw [hlock]; exact h2.symm), hlock]
  · intro c hchg
    by_cases horig : μ.val (vCl φ c) = yCl φ c ∧ μ.val (vpCl φ c) = ypCl φ c
    · rcases hc c horig.1 horig.2 with ⟨h1, h2, h3, h4⟩ | hsat
      · exfalso
        have hv1 : (blockingMove μ hne hnm).val (vCl φ c) = yCl φ c := by
          rw [blockingMove_apply_of_ne _ hne hnm h1.symm (by simp) (by rw [horig.1]; simp) (by rw [horig.1]; exact h3.symm), horig.1]
        have hv2 : (blockingMove μ hne hnm).val (vpCl φ c) = ypCl φ c := by
          rw [blockingMove_apply_of_ne _ hne hnm h2.symm (by simp) (by rw [horig.2]; simp) (by rw [horig.2]; exact h4.symm), horig.2]
        exact hchg.elim (fun h => h hv1) (fun h => h hv2)
      · exact hsat
    · apply hI2 c
      by_contra hnot; push_neg at hnot; exact horig hnot

private theorem soundInv_step_left (φ : Formula) {μ : Matching (K1V φ)} (hinv : SoundInv φ μ)
    {a b : K1Side φ}
    (hb : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1 μ (.inl a) (.inr b)) :
    SoundInv φ (blockingMove μ (by simp) hb.2.1) := by
  rcases hinv with ⟨val, hI1n, hI1s, hI2⟩
  rcases hb with ⟨hadj, hnm, hu, hv⟩
  have hmem : Sum.inr b ∈ k1Pref φ (Sum.inl a) := hadj
  change bipListRank (k1Pref φ) (.inl a) (.inr b) + 1 ≤
    bipListRank (k1Pref φ) (.inl a) (μ.val (.inl a)) at hu
  change bipListRank (k1Pref φ) (.inr b) (.inl a) + 1 ≤
    bipListRank (k1Pref φ) (.inr b) (μ.val (.inr b)) at hv
  have hne : (Sum.inl a : K1V φ) ≠ Sum.inr b := by simp
  rcases a with ⟨i, bu⟩ | ⟨c, ⟨⟩⟩
  · -- Case 1: `u = uLit φ i bu`
    simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hv_eq : (Sum.inr b : K1V φ) = wLit φ i bu := by
      rcases hmem with h | h
      · exact h
      · exfalso
        cases hvi : val i with
        | none => exact hnm ((soundInv_wLit_ne_of_none hI1n bu hvi).1.trans h.symm)
        | some bv =>
          have hlock := hI1s i bv hvi
          by_cases hbb : bu = !bv
          · subst hbb; rw [hlock] at hu
            exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu
          · have hbu_eq : bu = bv := by cases bu <;> cases bv <;> simp_all
            subst hbu_eq; rw [h] at hv
            have hmw : μ.val (wLit φ i (!bu)) = uLit φ i (!bu) := by rw [← hlock, μ.2]
            rw [hmw] at hv
            exact not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv
    cases hvi : val i with
    | none =>
      refine ⟨Function.update val i (some (!bu)), ?_, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := fun h => by subst h; simp at hj
        have ⟨ht, hf⟩ := hI1n j (by simpa [Function.update, hji] using hj)
        refine ⟨?_, ?_⟩
        · rw [blockingMove_apply_of_ne _ hne hnm (by simp [uLit, hji]) (by simp)
            (by rw [ht]; simp) (by rw [ht, hv_eq]; simp [wLit, hji]), ht]
        · rw [blockingMove_apply_of_ne _ hne hnm (by simp [uLit, hji]) (by simp)
            (by rw [hf]; simp) (by rw [hf, hv_eq]; simp [wLit, hji]), hf]
      · intro j bj hj
        by_cases hji : j = i
        · subst hji
          have hbj_eq : some (!bu) = some bj := by simpa [Function.update] using hj
          have hbj : bj = !bu := (Option.some.inj hbj_eq).symm
          subst hbj; simp only [Bool.not_not]; rw [blockingMove_apply_left, hv_eq]
        · have hlock := hI1s j bj (by simpa [Function.update, hji] using hj)
          rw [blockingMove_apply_of_ne _ hne hnm (by simp [uLit, hji]) (by simp)
            (by rw [hlock]; simp) (by rw [hlock, hv_eq]; simp [wLit, hji]), hlock]
      · intro c hchg
        have horig : μ.val (vCl φ c) ≠ yCl φ c ∨ μ.val (vpCl φ c) ≠ ypCl φ c := by
          by_contra hnot; push_neg at hnot
          have hv1 : (blockingMove μ hne hnm).val (vCl φ c) = yCl φ c := by
            rw [blockingMove_apply_of_ne _ hne hnm (by simp [vCl]) (by simp)
              (by rw [hnot.1]; simp) (by rw [hnot.1, hv_eq]; simp [yCl, wLit]), hnot.1]
          have hv2 : (blockingMove μ hne hnm).val (vpCl φ c) = ypCl φ c := by
            rw [blockingMove_apply_of_ne _ hne hnm (by simp [vpCl]) (by simp)
              (by rw [hnot.2]; simp) (by rw [hnot.2, hv_eq]; simp [ypCl, wLit]), hnot.2]
          exact hchg.elim (fun h => h hv1) (fun h => h hv2)
        rcases hI2 c horig with ⟨j, hj⟩
        have hji : (φ.clauses[c] j).1 ≠ i := fun h => by rw [h, hvi] at hj; cases hj
        exact ⟨j, by rw [Function.update_of_ne hji]; exact hj⟩
    | some bv =>
      have hbu_eq : bu = bv := by
        by_contra hne_b
        have hbb : bu = !bv := by cases bu <;> cases bv <;> simp_all
        subst hbb; exact hnm ((hI1s i bv hvi).trans hv_eq.symm)
      subst hbu_eq
      refine soundInv_preserve hI1n hI1s hI2 hnm ?_ ?_ ?_
      · intro j hj; have hji : j ≠ i := fun h => by subst h; rw [hvi] at hj; cases hj
        refine ⟨by simp [uLit, Ne.symm hji], by simp [uLit, Ne.symm hji],
          by rw [hv_eq]; simp [wLit, Ne.symm hji], by rw [hv_eq]; simp [wLit, Ne.symm hji]⟩
      · intro j bj hj
        by_cases hji : j = i
        · subst hji; have hbj : bj = bu := Option.some.inj (hj.symm.trans hvi); subst hbj
          refine ⟨by simp [uLit], by rw [hv_eq]; simp [wLit]⟩
        · refine ⟨by simp [uLit, Ne.symm hji], by rw [hv_eq]; simp [wLit, Ne.symm hji]⟩
      · intro c _ _; left
        exact ⟨by simp [vCl], by simp [vpCl], by rw [hv_eq]; simp [wLit, yCl], by rw [hv_eq]; simp [wLit, ypCl]⟩
  · -- Case 2: `u = vCl φ c`
    simp only [k1Pref, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hcl | hv_eq | hv_eq
    · rcases mem_clLits.mp hcl with ⟨i, bv, hv_eq, hlit⟩
      have hvi : val i = some bv := by
        cases hval : val i with
        | none =>
          have hmw := (soundInv_wLit_ne_of_none hI1n bv hval).2
          rw [hv_eq, hmw] at hv
          have hrk2 : bipListRank (k1Pref φ) (wLit φ i bv) (uLit φ i (!bv)) = 2 :=
            rk_second_eq_two (by rfl) (by simp [uLit])
          have hrk3 : 3 ≤ bipListRank (k1Pref φ) (wLit φ i bv) (vCl φ c) :=
            rk_tail_ge_three (by rfl) (by simp [vCl, uLit]) (by simp [vCl, uLit])
          change bipListRank (k1Pref φ) (wLit φ i bv) (vCl φ c) + 1 ≤
            bipListRank (k1Pref φ) (wLit φ i bv) (uLit φ i (!bv)) at hv
          rw [hrk2] at hv; omega
        | some b' =>
          by_cases hbb : b' = bv
          · subst hbb; rfl
          · have hnb : (!b') = bv := by cases b' <;> cases bv <;> simp_all
            have hlock := hI1s i b' hval
            rw [hnb] at hlock
            have hmw : μ.val (wLit φ i bv) = uLit φ i bv := by rw [← hlock, μ.2]
            rw [hv_eq, hmw] at hv
            exact (not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hv).elim
      refine soundInv_preserve hI1n hI1s hI2 hnm ?_ ?_ ?_
      · intro j hj; have hji : j ≠ i := fun h => by subst h; rw [hvi] at hj; cases hj
        refine ⟨by simp [uLit], by simp [uLit],
          by rw [hv_eq]; simp [wLit, Ne.symm hji], by rw [hv_eq]; simp [wLit, Ne.symm hji]⟩
      · intro j bj hj
        by_cases hji : j = i
        · subst hji; have hbj : bj = bv := Option.some.inj (hj.symm.trans hvi); subst hbj
          refine ⟨by simp [uLit], by rw [hv_eq]; simp [wLit]⟩
        · refine ⟨by simp [uLit], by rw [hv_eq]; simp [wLit, Ne.symm hji]⟩
      · intro c' _ _
        by_cases hcc : c' = c
        · subst hcc; right
          rcases (litInClause_eq_true φ c' (i, bv)).mp hlit with ⟨j, hj⟩
          exact ⟨j, by rw [hj]; exact hvi⟩
        · left; refine ⟨by simp [vCl, Ne.symm hcc], by simp [vpCl],
            by rw [hv_eq]; simp [wLit, yCl], by rw [hv_eq]; simp [wLit, ypCl]⟩
    · refine soundInv_preserve hI1n hI1s hI2 hnm
        (fun _ _ => ⟨by simp [uLit], by simp [uLit], by rw [hv_eq]; simp [yCl, wLit], by rw [hv_eq]; simp [yCl, wLit]⟩)
        (fun _ _ _ => ⟨by simp [uLit], by rw [hv_eq]; simp [yCl, wLit]⟩)
        (fun c' hy _ => by
          by_cases hcc : c' = c
          · subst hcc; exact (hnm (hy.trans hv_eq.symm)).elim
          · left; exact ⟨by simp [vCl, Ne.symm hcc], by simp [vpCl], by rw [hv_eq]; simp [yCl, Ne.symm hcc], by rw [hv_eq]; simp [yCl, ypCl]⟩)
    · refine soundInv_preserve hI1n hI1s hI2 hnm
        (fun _ _ => ⟨by simp [uLit], by simp [uLit], by rw [hv_eq]; simp [ypCl, wLit], by rw [hv_eq]; simp [ypCl, wLit]⟩)
        (fun _ _ _ => ⟨by simp [uLit], by rw [hv_eq]; simp [ypCl, wLit]⟩)
        (fun c' hy _ => by
          by_cases hcc : c' = c
          · subst hcc; rw [hv_eq, hy] at hu
            change bipListRank (k1Pref φ) (vCl φ c') (ypCl φ c') + 1 ≤
              bipListRank (k1Pref φ) (vCl φ c') (yCl φ c') at hu
            have := rk_vCl_y_lt_yp φ c'; omega
          · left; exact ⟨by simp [vCl, Ne.symm hcc], by simp [vpCl], by rw [hv_eq]; simp [ypCl, yCl], by rw [hv_eq]; simp [ypCl, Ne.symm hcc]⟩)
  · -- Case 3: `u = vpCl φ c`
    simp only [k1Pref, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hdisj : ∀ c' ≠ c,
        (vpCl φ c : K1V φ) ≠ vCl φ c' ∧ (vpCl φ c : K1V φ) ≠ vpCl φ c' ∧
        (Sum.inr b : K1V φ) ≠ yCl φ c' ∧ (Sum.inr b : K1V φ) ≠ ypCl φ c' := by
      intro c' hcc
      rcases hmem with hv_eq | hv_eq <;> rw [hv_eq] <;>
        exact ⟨by simp [vpCl, vCl], by simp [vpCl, hcc.symm], by simp [ypCl, yCl, hcc.symm], by simp [ypCl, yCl, hcc.symm]⟩
    refine soundInv_preserve hI1n hI1s hI2 hnm ?_ ?_ ?_
    · intro j _; rcases hmem with hv_eq | hv_eq <;> rw [hv_eq] <;>
        exact ⟨by simp [uLit], by simp [uLit], by simp [ypCl, yCl, wLit], by simp [ypCl, yCl, wLit]⟩
    · intro j bj _; rcases hmem with hv_eq | hv_eq <;> rw [hv_eq] <;>
        exact ⟨by simp [uLit], by simp [ypCl, yCl, wLit]⟩
    · intro c' _ hyp
      by_cases hcc : c' = c
      · subst hcc; rw [hyp] at hu
        exact (not_strict_better_of_rk_one (rk_head_eq_one (by rfl)) hu).elim
      · exact Or.inl (hdisj c' hcc)

private theorem blockingMove_comm {α : Type*} [DecidableEq α] (μ : Matching α)
    {u v : α} (huv : u ≠ v) (hnm : μ.val u ≠ v)
    (hnm' : μ.val v ≠ u) :
    blockingMove μ huv hnm = blockingMove μ huv.symm hnm' := by
  ext x
  change blockingMoveFun μ u v x = blockingMoveFun μ v u x
  unfold blockingMoveFun
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  by_cases hxv : x = v
  · subst hxv; simp [Ne.symm huv]
  by_cases hxmu : x = μ.val u
  · subst hxmu; simp [hxu, hxv]
  by_cases hxmv : x = μ.val v
  · subst hxmv; simp [hxu, hxv]
  · simp [hxu, hxv, hxmu, hxmv]

private theorem soundInv_step (φ : Formula) {μ μ' : Matching (K1V φ)} (hinv : SoundInv φ μ)
    (hstep : KBlockingStep (k1IncGraph φ) (k1IncProfile φ).rank 1 μ μ') :
    SoundInv φ μ' := by
  rcases hstep with ⟨_, u, v, hb, rfl⟩
  have hcol := k1Pref_color φ u v hb.1
  rcases u with a | b <;> rcases v with a' | b'
  · exact (hcol rfl).elim
  · exact soundInv_step_left φ hinv hb
  · have hnm' : μ.val (.inl a') ≠ .inr b := fun h =>
      hb.2.1 (by rw [← h, μ.2])
    have hb' : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1 μ (.inl a') (.inr b) :=
      ⟨(k1IncGraph φ).symm hb.1, hnm', hb.2.2.2, hb.2.2.1⟩
    rw [blockingMove_comm μ (by simp) hb.2.1 hnm']
    exact soundInv_step_left φ hinv hb'
  · exact (hcol rfl).elim

/-- Soundness of the incomplete `k = 1` 3-SAT reduction. -/
theorem k1_sound (φ : Formula)
    (hr : KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Start φ) (k1Target φ)) :
    φ.Satisfiable := by
  have htr : ∀ {ν : Matching (K1V φ)},
      KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Start φ) ν → SoundInv φ ν := by
    intro ν hrv
    induction hrv with
    | refl => exact soundInv_start φ
    | tail _ hs ih => exact soundInv_step φ ih hs
  rcases htr hr with ⟨val, _, _, hI2⟩
  refine ⟨fun i => (val i).getD false, fun c => ?_⟩
  have hne : (k1Target φ).val (vCl φ c) ≠ yCl φ c := by simp [k1Target, k1TargetFun, ypCl, yCl]
  rcases hI2 c (Or.inl hne) with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  change (val (φ.clauses[c] j).1).getD false = (φ.clauses[c] j).2
  rw [hj]; rfl

private theorem rk_lt_of_mem_self {α : Type*} [DecidableEq α] {pref : α → List α}
    {color : α → Bool} (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    {u v : α} (hv : v ∈ pref u) :
    bipListRank pref u v + 1 ≤ bipListRank pref u u := by
  have hu_n : u ∉ pref u := fun h => hcol u u h rfl
  unfold bipListRank; rw [if_pos hv, if_neg hu_n]
  have := idxOfDec_lt_length_of_mem hv; omega

private theorem rk_vCl_clLit_lt_y (φ : Formula) {c : Fin φ.clauses.length}
    {x : K1V φ} (hx : x ∈ clLits φ c) :
    bipListRank (k1Pref φ) (vCl φ c) x + 1 ≤
      bipListRank (k1Pref φ) (vCl φ c) (yCl φ c) := by
  have hy_n : yCl φ c ∉ clLits φ c := by
    intro h; rcases mem_clLits.mp h with ⟨_, _, heq, _⟩; cases heq
  have hx_m : x ∈ k1Pref φ (vCl φ c) := by simp [k1Pref, hx]
  have hy_m : yCl φ c ∈ k1Pref φ (vCl φ c) := by simp [k1Pref]
  unfold bipListRank; rw [if_pos hx_m, if_pos hy_m]
  simp only [k1Pref, idxOfDec_append_of_mem hx, idxOfDec_append_of_notMem hy_n, idxOfDec,
    ↓reduceIte]
  have := idxOfDec_lt_length_of_mem hx; omega

private theorem idxOfDec_lt_of_pairwise {α : Type*} [DecidableEq α]
    {R : α → α → Prop} {l : List α} (hp : l.Pairwise R) (hirr : ∀ x, ¬ R x x)
    (hasym : ∀ x y, R x y → ¬ R y x) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : R a b) :
    idxOfDec a l < idxOfDec b l := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | hat
    · have hne : a ≠ b := fun h => by subst h; exact hirr a hab
      simp [idxOfDec, hne]
    · rcases hb with rfl | hbt
      · exact (hasym a b hab (hp.1 a hat)).elim
      · have hxa : x ≠ a := fun h => by subst h; exact hirr x (hp.1 x hat)
        have hxb : x ≠ b := fun h => by subst h; exact hirr x (hp.1 x hbt)
        simp only [idxOfDec, if_neg hxa, if_neg hxb]
        exact Nat.succ_lt_succ (ih hp.2 hat hbt)

private theorem rk_wLit_vCl_lt_of_gt (φ : Formula) {i : Fin φ.numVars} {b : Bool}
    {c₀ c : Fin φ.clauses.length} (hlt : c₀.val < c.val)
    (h0 : litInClause φ c₀ (i, b) = true) (h1 : litInClause φ c (i, b) = true) :
    bipListRank (k1Pref φ) (wLit φ i b) (vCl φ c) + 1 ≤
      bipListRank (k1Pref φ) (wLit φ i b) (vCl φ c₀) := by
  have hm0 : vCl φ c₀ ∈ k1Pref φ (wLit φ i b) := by
    simp only [k1Pref, List.mem_append]; exact Or.inr (mem_litClauses.mpr ⟨c₀, rfl, h0⟩)
  have hm1 : vCl φ c ∈ k1Pref φ (wLit φ i b) := by
    simp only [k1Pref, List.mem_append]; exact Or.inr (mem_litClauses.mpr ⟨c, rfl, h1⟩)
  unfold bipListRank; rw [if_pos hm1, if_pos hm0]
  have hpref : k1Pref φ (wLit φ i b) = uLit φ i b :: uLit φ i (!b) :: litClauses φ (i, b) := rfl
  rw [hpref]
  have hne1 : uLit φ i b ≠ vCl φ c := by simp [uLit, vCl]
  have hne2 : uLit φ i (!b) ≠ vCl φ c := by simp [uLit, vCl]
  have hne3 : uLit φ i b ≠ vCl φ c₀ := by simp [uLit, vCl]
  have hne4 : uLit φ i (!b) ≠ vCl φ c₀ := by simp [uLit, vCl]
  simp only [idxOfDec, if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
  have hp_fin : (List.finRange φ.clauses.length).Pairwise (fun x y : Fin φ.clauses.length => x.val < y.val) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab; simpa using hab
  have hp_rev : ((List.finRange φ.clauses.length).reverse).Pairwise
      (fun x y : Fin φ.clauses.length => y.val < x.val) :=
    List.pairwise_reverse.mpr hp_fin
  have hp_filt := hp_rev.filter (fun d => litInClause φ d (i, b))
  have hlt_idx : idxOfDec c (((List.finRange φ.clauses.length).reverse).filter (fun d => litInClause φ d (i, b))) <
      idxOfDec c₀ (((List.finRange φ.clauses.length).reverse).filter (fun d => litInClause φ d (i, b))) :=
    idxOfDec_lt_of_pairwise hp_filt (fun _ => Nat.lt_irrefl _) (fun _ _ => Nat.lt_asymm)
      (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange c), h1⟩)
      (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange c₀), h0⟩) hlt
  have hinj : Function.Injective (vCl φ) := fun d₁ d₂ h =>
    (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).1
  unfold litClauses
  rw [idxOfDec_map hinj, idxOfDec_map hinj]; omega

/-- Phase 1 matching after flipping the initial `m` variables (`0 ≤ m ≤ φ.numVars`). -/
private def p1MatchFun (φ : Formula) (α : Fin φ.numVars → Bool) (m : Nat) : K1V φ → K1V φ
  | .inl (.inl (i, b)) =>
      if i.val < m then (if b = α i then uLit φ i b else wLit φ i b) else wLit φ i (!b)
  | .inl (.inr (c, false)) => yCl φ c
  | .inl (.inr (c, true)) => ypCl φ c
  | .inr (.inl (i, b)) =>
      if i.val < m then (if b = α i then wLit φ i b else uLit φ i b) else uLit φ i (!b)
  | .inr (.inr (c, false)) => vCl φ c
  | .inr (.inr (c, true)) => vpCl φ c

private theorem p1MatchFun_involutive (φ : Formula) (α : Fin φ.numVars → Bool) (m : Nat) :
    Function.Involutive (p1MatchFun φ α m) := by
  intro x
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;> simp only [p1MatchFun]
  · by_cases h1 : i.val < m
    · by_cases h2 : b = α i <;> simp [h1, h2]
    · simp [h1]
  · by_cases h1 : i.val < m
    · by_cases h2 : b = α i <;> simp [h1, h2]
    · simp [h1]

private def p1Match (φ : Formula) (α : Fin φ.numVars → Bool) (m : Nat) : Matching (K1V φ) :=
  ⟨(p1MatchFun_involutive φ α m).toPerm _, p1MatchFun_involutive φ α m⟩

private theorem p1Match_apply (φ : Formula) (α : Fin φ.numVars → Bool) (m : Nat) (x : K1V φ) :
    (p1Match φ α m).val x = p1MatchFun φ α m x := rfl

private theorem p1Match_isAcceptable (φ : Formula) (α : Fin φ.numVars → Bool) (m : Nat) :
    IsAcceptable (k1IncGraph φ) (p1Match φ α m) := by
  intro x
  rw [p1Match_apply]
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · simp only [p1MatchFun]
    split_ifs
    · exact Or.inl rfl
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p1MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p1MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · simp only [p1MatchFun]
    split_ifs
    · exact Or.inl rfl
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p1MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p1MatchFun, k1IncGraph, bipListGraph, k1Pref]

private theorem p1_reach (φ : Formula) (α : Fin φ.numVars → Bool) :
    ∀ m ≤ φ.numVars, KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1
      (k1Start φ) (p1Match φ α m) := by
  intro m hm
  induction m with
  | zero =>
    have heq : k1Start φ = p1Match φ α 0 := by
      ext x; rw [p1Match_apply]
      rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;>
        simp [k1Start, k1StartFun, p1MatchFun]
    rw [heq]; exact .refl
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    let i : Fin φ.numVars := ⟨m, hm⟩
    let u := uLit φ i (!(α i))
    let v := wLit φ i (!(α i))
    have hmu : (p1Match φ α m).val u = wLit φ i (α i) := by
      rw [p1Match_apply]; simp [u, i, p1MatchFun]
    have hmv : (p1Match φ α m).val v = uLit φ i (α i) := by
      rw [p1Match_apply]; simp [v, i, p1MatchFun]
    have hnm : (p1Match φ α m).val u ≠ v := by rw [hmu]; simp [v, wLit]
    have hb : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1 (p1Match φ α m) u v := by
      refine ⟨by simp [u, v, k1IncGraph, bipListGraph, k1Pref], hnm, ?_, ?_⟩
      · change bipListRank (k1Pref φ) u v + 1 ≤ bipListRank (k1Pref φ) u ((p1Match φ α m).val u)
        rw [hmu, rk_head_eq_one (by simp [u, v, k1Pref] : k1Pref φ u = v :: [wLit φ i (α i)])]
        have h2 : bipListRank (k1Pref φ) u (wLit φ i (α i)) = 2 :=
          rk_second_eq_two (a := v) (t := []) (by simp [u, v, k1Pref]) (by simp [v, wLit])
        omega
      · change bipListRank (k1Pref φ) v u + 1 ≤ bipListRank (k1Pref φ) v ((p1Match φ α m).val v)
        rw [hmv, rk_head_eq_one (by simp [u, v, k1Pref] : k1Pref φ v = u :: uLit φ i (α i) :: litClauses φ (i, !(α i)))]
        have h2 : bipListRank (k1Pref φ) v (uLit φ i (α i)) = 2 :=
          rk_second_eq_two (a := u) (t := litClauses φ (i, !(α i))) (by simp [u, v, k1Pref]) (by simp [u, uLit])
        omega
    have heq : p1Match φ α (m + 1) = blockingMove (p1Match φ α m) (by simp [u, v]) hnm := by
      ext x
      change p1MatchFun φ α (m + 1) x = blockingMoveFun (p1Match φ α m) u v x
      unfold blockingMoveFun
      rw [hmu, hmv, p1Match_apply]
      rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩))
      · by_cases hjm : j.val = m
        · have hj : j = i := Fin.ext hjm; subst hj
          cases b <;> cases hα : α i <;> simp [u, v, uLit, wLit, i, hα, p1MatchFun]
        · have hlt_iff : (j.val < m + 1) ↔ (j.val < m) := by omega
          have hji : j ≠ i := fun h => hjm (congrArg Fin.val h)
          simp [u, v, uLit, wLit, hji, hlt_iff, p1MatchFun]
      · simp [u, v, uLit, wLit, yCl, p1MatchFun]
      · simp [u, v, uLit, wLit, ypCl, p1MatchFun]
      · by_cases hjm : j.val = m
        · have hj : j = i := Fin.ext hjm; subst hj
          cases b <;> cases hα : α i <;> simp [u, v, uLit, wLit, i, hα, p1MatchFun]
        · have hlt_iff : (j.val < m + 1) ↔ (j.val < m) := by omega
          have hji : j ≠ i := fun h => hjm (congrArg Fin.val h)
          simp [u, v, uLit, wLit, hji, hlt_iff, p1MatchFun]
      · simp [u, v, uLit, wLit, vCl, p1MatchFun]
      · simp [u, v, uLit, wLit, vpCl, p1MatchFun]
    exact ihm.tail ⟨p1Match_isAcceptable φ α m, u, v, hb, heq⟩

/-- Phase 3 matching after flipping the initial `m` clauses (`0 ≤ m ≤ φ.clauses.length`). -/
private def p3MatchFun (φ : Formula) (m : Nat) : K1V φ → K1V φ
  | .inl (.inl (i, b)) => wLit φ i b
  | .inl (.inr (c, false)) => if c.val < m then ypCl φ c else vCl φ c
  | .inl (.inr (c, true)) => if c.val < m then yCl φ c else ypCl φ c
  | .inr (.inl (i, b)) => uLit φ i b
  | .inr (.inr (c, false)) => if c.val < m then vpCl φ c else yCl φ c
  | .inr (.inr (c, true)) => if c.val < m then vCl φ c else vpCl φ c

private theorem p3MatchFun_involutive (φ : Formula) (m : Nat) :
    Function.Involutive (p3MatchFun φ m) := by
  intro x
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩)) <;> simp only [p3MatchFun]
  · by_cases hc : c.val < m <;> simp [hc]
  · by_cases hc : c.val < m <;> simp [hc]
  · by_cases hc : c.val < m <;> simp [hc]
  · by_cases hc : c.val < m <;> simp [hc]

private def p3Match (φ : Formula) (m : Nat) : Matching (K1V φ) :=
  ⟨(p3MatchFun_involutive φ m).toPerm _, p3MatchFun_involutive φ m⟩

private theorem p3Match_apply (φ : Formula) (m : Nat) (x : K1V φ) :
    (p3Match φ m).val x = p3MatchFun φ m x := rfl

private theorem p3Match_isAcceptable (φ : Formula) (m : Nat) :
    IsAcceptable (k1IncGraph φ) (p3Match φ m) := by
  intro x; rw [p3Match_apply]
  rcases x with ((⟨i, b⟩ | ⟨c, ⟨⟩⟩) | (⟨i, b⟩ | ⟨c, ⟨⟩⟩))
  · right; simp [p3MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · by_cases hc : c.val < m
    · right; simp [p3MatchFun, hc, k1IncGraph, bipListGraph, k1Pref]
    · left; simp [p3MatchFun, hc]
  · right; by_cases hc : c.val < m <;> simp [p3MatchFun, hc, k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p3MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · by_cases hc : c.val < m
    · right; simp [p3MatchFun, hc, k1IncGraph, bipListGraph, k1Pref]
    · left; simp [p3MatchFun, hc]
  · right; by_cases hc : c.val < m <;> simp [p3MatchFun, hc, k1IncGraph, bipListGraph, k1Pref]

private theorem isAcceptable_blockingMove {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {μ : Matching α} (hacc : IsAcceptable G μ) {u v : α} (hadj : G.Adj u v) (hnm : μ.val u ≠ v) :
    IsAcceptable G (blockingMove μ (G.ne_of_adj hadj) hnm) := by
  intro x
  by_cases h1 : x = u
  · subst h1; right; rw [blockingMove_apply_left]; exact hadj
  by_cases h2 : x = v
  · subst h2; right; rw [blockingMove_apply_right]; exact G.symm hadj
  by_cases h3 : x = μ.val u
  · subst h3; left; change blockingMoveFun μ u v (μ.val u) = μ.val u
    unfold blockingMoveFun; simp [h1, h2]
  by_cases h4 : x = μ.val v
  · subst h4; left; change blockingMoveFun μ u v (μ.val v) = μ.val v
    unfold blockingMoveFun; simp [h1, h2]
  · rw [blockingMove_apply_other μ (G.ne_of_adj hadj) hnm h1 h2 h3 h4]; exact hacc x

private theorem p3_reach (φ : Formula) :
    ∀ m ≤ φ.clauses.length, KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1
      (p3Match φ 0) (p3Match φ m) := by
  intro m hm
  induction m with
  | zero => exact .refl
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    let c : Fin φ.clauses.length := ⟨m, hm⟩
    have hmu1 : (p3Match φ m).val (vCl φ c) = vCl φ c := by rw [p3Match_apply]; simp [p3MatchFun, c]
    have hmv1 : (p3Match φ m).val (ypCl φ c) = vpCl φ c := by rw [p3Match_apply]; simp [p3MatchFun, c]
    have hnm1 : (p3Match φ m).val (vCl φ c) ≠ ypCl φ c := by rw [hmu1]; simp [vCl, ypCl]
    have hadj1 : (k1IncGraph φ).Adj (vCl φ c) (ypCl φ c) := by simp [k1IncGraph, bipListGraph, k1Pref]
    have hb1 : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1
        (p3Match φ m) (vCl φ c) (ypCl φ c) := by
      refine ⟨hadj1, hnm1, ?_, ?_⟩
      · change bipListRank (k1Pref φ) (vCl φ c) (ypCl φ c) + 1 ≤
          bipListRank (k1Pref φ) (vCl φ c) ((p3Match φ m).val (vCl φ c))
        rw [hmu1]; exact rk_lt_of_mem_self (k1Pref_color φ) (by simp [k1Pref])
      · change bipListRank (k1Pref φ) (ypCl φ c) (vCl φ c) + 1 ≤
          bipListRank (k1Pref φ) (ypCl φ c) ((p3Match φ m).val (ypCl φ c))
        rw [hmv1, rk_head_eq_one (by rfl : k1Pref φ (ypCl φ c) = vCl φ c :: [vpCl φ c])]
        have h2 : bipListRank (k1Pref φ) (ypCl φ c) (vpCl φ c) = 2 :=
          rk_second_eq_two (a := vCl φ c) (t := []) (by rfl) (by simp [vCl, vpCl])
        omega
    let μ1 := blockingMove (p3Match φ m) ((k1IncGraph φ).ne_of_adj hadj1) hnm1
    have hst1 : KBlockingStep (k1IncGraph φ) (k1IncProfile φ).rank 1 (p3Match φ m) μ1 :=
      ⟨p3Match_isAcceptable φ m, vCl φ c, ypCl φ c, hb1, rfl⟩
    have hacc1 : IsAcceptable (k1IncGraph φ) μ1 :=
      isAcceptable_blockingMove (p3Match_isAcceptable φ m) hadj1 hnm1
    have hmu2 : μ1.val (vpCl φ c) = vpCl φ c := by
      change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (vpCl φ c) = vpCl φ c
      unfold blockingMoveFun; rw [hmu1, hmv1]; simp [vpCl, vCl, ypCl]
    have hmv2 : μ1.val (yCl φ c) = yCl φ c := by
      change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (yCl φ c) = yCl φ c
      unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [p3MatchFun, c, yCl, vCl, ypCl, vpCl]
    have hnm2 : μ1.val (vpCl φ c) ≠ yCl φ c := by rw [hmu2]; simp [vpCl, yCl]
    have hb2 : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1 μ1 (vpCl φ c) (yCl φ c) := by
      refine ⟨by simp [k1IncGraph, bipListGraph, k1Pref], hnm2, ?_, ?_⟩
      · change bipListRank (k1Pref φ) (vpCl φ c) (yCl φ c) + 1 ≤
          bipListRank (k1Pref φ) (vpCl φ c) (μ1.val (vpCl φ c))
        rw [hmu2]; exact rk_lt_of_mem_self (k1Pref_color φ) (by simp [k1Pref])
      · change bipListRank (k1Pref φ) (yCl φ c) (vpCl φ c) + 1 ≤
          bipListRank (k1Pref φ) (yCl φ c) (μ1.val (yCl φ c))
        rw [hmv2]; exact rk_lt_of_mem_self (k1Pref_color φ) (by simp [k1Pref])
    have heq2 : p3Match φ (m + 1) = blockingMove μ1 (by simp [vpCl, yCl]) hnm2 := by
      ext x
      change p3MatchFun φ (m + 1) x = blockingMoveFun μ1 (vpCl φ c) (yCl φ c) x
      unfold blockingMoveFun; rw [hmu2, hmv2]
      rcases x with ((⟨j, b⟩ | ⟨d, ⟨⟩⟩) | (⟨j, b⟩ | ⟨d, ⟨⟩⟩))
      · have : μ1.val (uLit φ j b) = wLit φ j b := by
          change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (uLit φ j b) = _
          unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [p3MatchFun, uLit, vCl, ypCl, vpCl]
        simp [p3MatchFun, vpCl, yCl, this]
      · by_cases hdm : d.val = m
        · have hd : d = c := Fin.ext hdm; subst hd
          have : μ1.val (vCl φ c) = ypCl φ c := blockingMove_apply_left _ _ _
          simp [p3MatchFun, c, vpCl, yCl, this]
        · have hlt : (d.val < m + 1) ↔ (d.val < m) := by omega
          have hdc : d ≠ c := fun h => hdm (congrArg Fin.val h)
          have : μ1.val (vCl φ d) = p3MatchFun φ m (vCl φ d) := by
            change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (vCl φ d) = _
            unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [hdc, vCl, ypCl, vpCl]
          simp [p3MatchFun, hlt, vpCl, yCl, this]
      · by_cases hdm : d.val = m
        · have hd : d = c := Fin.ext hdm; subst hd; simp [p3MatchFun, c, vpCl, yCl]
        · have hlt : (d.val < m + 1) ↔ (d.val < m) := by omega
          have hdc : d ≠ c := fun h => hdm (congrArg Fin.val h)
          have : μ1.val (vpCl φ d) = p3MatchFun φ m (vpCl φ d) := by
            change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (vpCl φ d) = _
            unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [hdc, vCl, ypCl, vpCl]
          simp [p3MatchFun, hlt, hdc, vpCl, yCl, this]
      · have : μ1.val (wLit φ j b) = uLit φ j b := by
          change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (wLit φ j b) = _
          unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [p3MatchFun, wLit, vCl, ypCl, vpCl]
        simp [p3MatchFun, vpCl, yCl, this]
      · by_cases hdm : d.val = m
        · have hd : d = c := Fin.ext hdm; subst hd; simp [p3MatchFun, c, vpCl, yCl]
        · have hlt : (d.val < m + 1) ↔ (d.val < m) := by omega
          have hdc : d ≠ c := fun h => hdm (congrArg Fin.val h)
          have : μ1.val (yCl φ d) = p3MatchFun φ m (yCl φ d) := by
            change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (yCl φ d) = _
            unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [hdc, vCl, ypCl, vpCl]
          simp [p3MatchFun, hlt, hdc, vpCl, yCl, this]
      · by_cases hdm : d.val = m
        · have hd : d = c := Fin.ext hdm; subst hd
          have : μ1.val (ypCl φ c) = vCl φ c := blockingMove_apply_right _ _ _
          simp [p3MatchFun, c, vpCl, yCl, this]
        · have hlt : (d.val < m + 1) ↔ (d.val < m) := by omega
          have hdc : d ≠ c := fun h => hdm (congrArg Fin.val h)
          have : μ1.val (ypCl φ d) = p3MatchFun φ m (ypCl φ d) := by
            change blockingMoveFun (p3Match φ m) (vCl φ c) (ypCl φ c) (ypCl φ d) = _
            unfold blockingMoveFun; rw [hmu1, hmv1, p3Match_apply]; simp [hdc, vCl, ypCl, vpCl]
          simp [p3MatchFun, hlt, vpCl, yCl, this]
    exact (ihm.tail hst1).tail ⟨hacc1, vpCl φ c, yCl φ c, hb2, heq2⟩

private def witVar (φ : Formula) (wit : Fin φ.clauses.length → Fin 3)
    (c : Fin φ.clauses.length) : Fin φ.numVars :=
  (φ.clauses[c] (wit c)).1

private theorem wit_litInClause {φ : Formula} {α : Fin φ.numVars → Bool}
    {wit : Fin φ.clauses.length → Fin 3}
    (hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2)
    (c : Fin φ.clauses.length) :
    litInClause φ c (witVar φ wit c, α (witVar φ wit c)) = true := by
  rw [litInClause_eq_true]
  exact ⟨wit c, Prod.ext rfl (hwit c).symm⟩

/-- Largest clause index `< k` whose witness variable has index `m`, if any. -/
private def lastWitCl (φ : Formula) (wit : Fin φ.clauses.length → Fin 3) (m : Nat) :
    Nat → Option (Fin φ.clauses.length)
  | 0 => none
  | k + 1 =>
      if hk : k < φ.clauses.length then
        if (witVar φ wit ⟨k, hk⟩).val = m then some ⟨k, hk⟩ else lastWitCl φ wit m k
      else lastWitCl φ wit m k

private theorem lastWitCl_spec {φ : Formula} {wit : Fin φ.clauses.length → Fin 3}
    {m k : Nat} {c : Fin φ.clauses.length} (h : lastWitCl φ wit m k = some c) :
    c.val < k ∧ (witVar φ wit c).val = m := by
  induction k with
  | zero => cases h
  | succ k ih =>
    unfold lastWitCl at h
    by_cases hk : k < φ.clauses.length
    · rw [dif_pos hk] at h
      by_cases hm : (witVar φ wit ⟨k, hk⟩).val = m
      · rw [if_pos hm] at h
        have hc : c = ⟨k, hk⟩ := (Option.some.inj h).symm
        subst hc; exact ⟨Nat.lt_succ_self k, hm⟩
      · rw [if_neg hm] at h
        have ⟨h1, h2⟩ := ih h; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rw [dif_neg hk] at h
      have ⟨h1, h2⟩ := ih h; exact ⟨Nat.lt_succ_of_lt h1, h2⟩

/-- Phase 2 matching at variable index `m` and clause index `k`. -/
private def p2MatchFun (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) (m k : Nat) : K1V φ → K1V φ
  | .inl (.inl (j, b)) =>
      if j.val < m then wLit φ j b
      else if b = α j then uLit φ j b else wLit φ j b
  | .inl (.inr (c, false)) =>
      if (witVar φ wit c).val < m then vCl φ c
      else if (witVar φ wit c).val = m ∧ c.val < k then
        if lastWitCl φ wit m k = some c then wLit φ (witVar φ wit c) (α (witVar φ wit c))
        else vCl φ c
      else yCl φ c
  | .inl (.inr (c, true)) => ypCl φ c
  | .inr (.inl (j, b)) =>
      if j.val < m then uLit φ j b
      else if b = α j then
        if j.val = m then
          match lastWitCl φ wit m k with
          | some c₀ => vCl φ c₀
          | none => wLit φ j b
        else wLit φ j b
      else uLit φ j b
  | .inr (.inr (c, false)) =>
      if (witVar φ wit c).val < m ∨ ((witVar φ wit c).val = m ∧ c.val < k) then yCl φ c
      else vCl φ c
  | .inr (.inr (c, true)) => vpCl φ c

private theorem p2MatchFun_involutive (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) (m k : Nat) :
    Function.Involutive (p2MatchFun φ α wit m k) := by
  intro x
  rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩))
  · simp only [p2MatchFun]
    by_cases h1 : j.val < m
    · simp [h1]
    · by_cases h2 : b = α j <;> simp [h1, h2]
  · simp only [p2MatchFun]
    by_cases h1 : (witVar φ wit c).val < m
    · simp [h1]
    · by_cases h2 : (witVar φ wit c).val = m ∧ c.val < k
      · by_cases h3 : lastWitCl φ wit m k = some c
        · simp [h2, h3]
        · simp [h2, h3]
      · simp [h1, h2]
  · rfl
  · simp only [p2MatchFun]
    by_cases h1 : j.val < m
    · simp [h1]
    · by_cases h2 : b = α j
      · by_cases h3 : j.val = m
        · cases hl : lastWitCl φ wit m k with
          | none => simp [h2, h3]
          | some c₀ =>
            have ⟨hc1, hc2⟩ := lastWitCl_spec hl
            have hwj : witVar φ wit c₀ = j := Fin.ext (hc2.trans h3.symm)
            simp [h2, h3, hc1, hwj]
        · simp [h1, h2, h3]
      · simp [h1, h2]
  · simp only [p2MatchFun]
    by_cases h1 : (witVar φ wit c).val < m
    · simp [h1]
    · by_cases h2 : (witVar φ wit c).val = m ∧ c.val < k <;> simp [h1, h2]
  · rfl

private def p2Match (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) (m k : Nat) : Matching (K1V φ) :=
  ⟨(p2MatchFun_involutive φ α wit m k).toPerm _, p2MatchFun_involutive φ α wit m k⟩

private theorem p2Match_apply (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) (m k : Nat) (x : K1V φ) :
    (p2Match φ α wit m k).val x = p2MatchFun φ α wit m k x := rfl

private theorem p2Match_isAcceptable {φ : Formula} {α : Fin φ.numVars → Bool}
    {wit : Fin φ.clauses.length → Fin 3}
    (hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2) (m k : Nat) :
    IsAcceptable (k1IncGraph φ) (p2Match φ α wit m k) := by
  intro x; rw [p2Match_apply]
  rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩))
  · simp only [p2MatchFun]; split_ifs
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
    · exact Or.inl rfl
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
  · simp only [p2MatchFun]; split_ifs
    · exact Or.inl rfl
    · right; simp only [k1IncGraph, bipListGraph, k1Pref, List.mem_append]
      exact Or.inl (mem_clLits.mpr ⟨witVar φ wit c, α (witVar φ wit c), rfl, wit_litInClause hwit c⟩)
    · exact Or.inl rfl
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p2MatchFun, k1IncGraph, bipListGraph, k1Pref]
  · simp only [p2MatchFun]
    by_cases h1 : j.val < m
    · rw [if_pos h1]; right; simp [k1IncGraph, bipListGraph, k1Pref]
    · rw [if_neg h1]
      by_cases h2 : b = α j
      · rw [if_pos h2]
        by_cases h3 : j.val = m
        · rw [if_pos h3]
          cases hl : lastWitCl φ wit m k with
          | none => exact Or.inl rfl
          | some c₀ =>
            right
            have ⟨_, hc2⟩ := lastWitCl_spec hl
            have hwj : witVar φ wit c₀ = j := Fin.ext (hc2.trans h3.symm)
            simp only [k1IncGraph, bipListGraph, k1Pref, List.mem_append]
            refine Or.inr (mem_litClauses.mpr ⟨c₀, rfl, ?_⟩)
            rw [h2, ← hwj]; exact wit_litInClause hwit c₀
        · rw [if_neg h3]; exact Or.inl rfl
      · rw [if_neg h2]; right; simp [k1IncGraph, bipListGraph, k1Pref]
  · simp only [p2MatchFun]; split_ifs
    · exact Or.inl rfl
    · right; simp [k1IncGraph, bipListGraph, k1Pref]
  · right; simp [p2MatchFun, k1IncGraph, bipListGraph, k1Pref]

private theorem p2Match_start_eq (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) :
    p1Match φ α φ.numVars = p2Match φ α wit 0 0 := by
  ext x; rw [p1Match_apply, p2Match_apply]
  rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩)) <;>
    simp [p1MatchFun, p2MatchFun, lastWitCl]

private theorem p2Match_end_eq (φ : Formula) (α : Fin φ.numVars → Bool)
    (wit : Fin φ.clauses.length → Fin 3) :
    p2Match φ α wit φ.numVars 0 = p3Match φ 0 := by
  ext x; rw [p2Match_apply, p3Match_apply]
  rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩)) <;>
    simp [p2MatchFun, p3MatchFun]

private theorem p2_inner_reach {φ : Formula} {α : Fin φ.numVars → Bool}
    {wit : Fin φ.clauses.length → Fin 3}
    (hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2)
    {m : Nat} (hm : m < φ.numVars) :
    ∀ k ≤ φ.clauses.length, KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1
      (p2Match φ α wit m 0) (p2Match φ α wit m k) := by
  intro k hk
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    let c : Fin φ.clauses.length := ⟨k, hk⟩
    let i : Fin φ.numVars := ⟨m, hm⟩
    by_cases hcm : (witVar φ wit c).val = m
    · have hwi : witVar φ wit c = i := Fin.ext hcm
      have hlit_c : litInClause φ c (i, α i) = true := by rw [← hwi]; exact wit_litInClause hwit c
      have hl_succ : lastWitCl φ wit m (k + 1) = some c := by
        unfold lastWitCl; rw [dif_pos (Nat.lt_of_succ_le hk), if_pos hcm]
      let u := vCl φ c
      let v := wLit φ i (α i)
      have hmu : (p2Match φ α wit m k).val u = yCl φ c := by
        rw [p2Match_apply]; simp [u, c, p2MatchFun, hcm]
      have hmv : (p2Match φ α wit m k).val v =
          match lastWitCl φ wit m k with | some c₀ => vCl φ c₀ | none => v := by
        rw [p2Match_apply]; simp [v, i, p2MatchFun]
      have hnm : (p2Match φ α wit m k).val u ≠ v := by rw [hmu]; simp [v, yCl, wLit]
      have huv_m : v ∈ clLits φ c := mem_clLits.mpr ⟨i, α i, rfl, hlit_c⟩
      have hb : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1
          (p2Match φ α wit m k) u v := by
        refine ⟨by simp [u, k1IncGraph, bipListGraph, k1Pref, huv_m], hnm, ?_, ?_⟩
        · change bipListRank (k1Pref φ) u v + 1 ≤
            bipListRank (k1Pref φ) u ((p2Match φ α wit m k).val u)
          rw [hmu]; exact rk_vCl_clLit_lt_y φ huv_m
        · change bipListRank (k1Pref φ) v u + 1 ≤
            bipListRank (k1Pref φ) v ((p2Match φ α wit m k).val v)
          rw [hmv]
          cases hl : lastWitCl φ wit m k with
          | none =>
            have hmem_v : u ∈ k1Pref φ v := by
              simp only [v, k1Pref, List.mem_append]
              exact Or.inr (mem_litClauses.mpr ⟨c, rfl, hlit_c⟩)
            exact rk_lt_of_mem_self (k1Pref_color φ) hmem_v
          | some c₀ =>
            have ⟨hc0_lt, hc0_m⟩ := lastWitCl_spec hl
            have hw0 : witVar φ wit c₀ = i := Fin.ext hc0_m
            have hlit0 : litInClause φ c₀ (i, α i) = true := by
              rw [← hw0]; exact wit_litInClause hwit c₀
            exact rk_wLit_vCl_lt_of_gt φ (show c₀.val < c.val from hc0_lt) hlit0 hlit_c
      have heq : p2Match φ α wit m (k + 1) = blockingMove (p2Match φ α wit m k) (by simp [u, v]) hnm := by
        ext x
        change p2MatchFun φ α wit m (k + 1) x = blockingMoveFun (p2Match φ α wit m k) u v x
        unfold blockingMoveFun; rw [hmu, hmv, p2Match_apply]
        rcases x with ((⟨j, b⟩ | ⟨d, ⟨⟩⟩) | (⟨j, b⟩ | ⟨d, ⟨⟩⟩))
        · cases hl : lastWitCl φ wit m k <;> simp [p2MatchFun, u, v, uLit, vCl, wLit, yCl]
        · by_cases hdc : d = c
          · subst hdc; simp [p2MatchFun, hl_succ, hwi, u, v, c, i]
          · have hlt : (d.val < k + 1) ↔ (d.val < k) := by
              have hne : d.val ≠ k := fun h => hdc (Fin.ext h)
              omega
            have hne_c : (some c = some d) ↔ False := by simp [Ne.symm hdc]
            cases hl : lastWitCl φ wit m k with
            | none => simp [p2MatchFun, hl_succ, hl, hlt, hdc, hne_c, u, v, vCl, wLit, yCl]
            | some c₀ =>
              by_cases hdc0 : d = c₀
              · subst hdc0
                have ⟨hc0_lt, hc0_m⟩ := lastWitCl_spec hl
                simp [p2MatchFun, hl_succ, Nat.lt_succ_of_lt hc0_lt, hc0_m, hdc, hne_c, u, v, vCl, wLit, yCl]
              · simp [p2MatchFun, hl_succ, hl, hlt, hdc, hdc0, Ne.symm hdc0, hne_c, u, v, vCl, wLit, yCl]
        · cases hl : lastWitCl φ wit m k <;> simp [p2MatchFun, u, v, vCl, wLit, yCl]
        · by_cases hjb : j = i ∧ b = α i
          · rcases hjb with ⟨rfl, rfl⟩
            simp [p2MatchFun, hl_succ, i, u, v]
          · have hnev : wLit φ j b ≠ v := by
              intro h; apply hjb
              have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact this
            cases hl : lastWitCl φ wit m k with
            | none =>
              by_cases hjm : j.val = m
              · have hj : j = i := Fin.ext hjm; subst hj
                have hbne : b ≠ α i := fun h => hjb ⟨rfl, h⟩
                simp [p2MatchFun, hnev, hbne, u, v, vCl, yCl]
              · simp [p2MatchFun, hnev, hjm, u, v, vCl, yCl]
            | some c₀ =>
              by_cases hjm : j.val = m
              · have hj : j = i := Fin.ext hjm; subst hj
                have hbne : b ≠ α i := fun h => hjb ⟨rfl, h⟩
                simp [p2MatchFun, hnev, hbne, u, v, vCl, yCl]
              · simp [p2MatchFun, hnev, hjm, u, v, vCl, yCl]
        · by_cases hdc : d = c
          · subst hdc; simp [p2MatchFun, hcm, u, v, c, vCl, wLit, yCl]
          · have hlt : (d.val < k + 1) ↔ (d.val < k) := by
              have hne : d.val ≠ k := fun h => hdc (Fin.ext h)
              omega
            cases hl : lastWitCl φ wit m k <;> simp [p2MatchFun, hlt, hdc, u, v, vCl, wLit, yCl]
        · cases hl : lastWitCl φ wit m k <;> simp [p2MatchFun, u, v, vCl, wLit, yCl]
      exact ihk.tail ⟨p2Match_isAcceptable hwit m k, u, v, hb, heq⟩
    · have hl_eq : lastWitCl φ wit m (k + 1) = lastWitCl φ wit m k := by
        simp only [lastWitCl, Nat.lt_of_succ_le hk, ↓reduceDIte]
        exact if_neg hcm
      have heq : p2Match φ α wit m (k + 1) = p2Match φ α wit m k := by
        ext x; rw [p2Match_apply, p2Match_apply]
        rcases x with ((⟨j, b⟩ | ⟨d, ⟨⟩⟩) | (⟨j, b⟩ | ⟨d, ⟨⟩⟩))
        · rfl
        · have hiff : ((witVar φ wit d).val = m ∧ d.val < k + 1) ↔
              ((witVar φ wit d).val = m ∧ d.val < k) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              have hne : d.val ≠ k := fun h => hcm (by rw [show c = d from Fin.ext h.symm]; exact h1)
              omega
            · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
          simp only [p2MatchFun, hl_eq, hiff]
        · rfl
        · simp only [p2MatchFun, hl_eq]
        · have hiff : ((witVar φ wit d).val = m ∧ d.val < k + 1) ↔
              ((witVar φ wit d).val = m ∧ d.val < k) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨h1, ?_⟩
              have hne : d.val ≠ k := fun h => hcm (by rw [show c = d from Fin.ext h.symm]; exact h1)
              omega
            · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_succ_of_lt h2⟩
          simp only [p2MatchFun, hiff]
        · rfl
      rwa [heq]

private theorem p2_close_var {φ : Formula} {α : Fin φ.numVars → Bool}
    {wit : Fin φ.clauses.length → Fin 3}
    (hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2)
    {m : Nat} (hm : m < φ.numVars) :
    KBlockingStep (k1IncGraph φ) (k1IncProfile φ).rank 1
      (p2Match φ α wit m φ.clauses.length) (p2Match φ α wit (m + 1) 0) := by
  let i : Fin φ.numVars := ⟨m, hm⟩
  let u := uLit φ i (α i)
  let v := wLit φ i (α i)
  have hmu : (p2Match φ α wit m φ.clauses.length).val u = u := by
    rw [p2Match_apply]; simp [u, i, p2MatchFun]
  have hmv : (p2Match φ α wit m φ.clauses.length).val v =
      match lastWitCl φ wit m φ.clauses.length with | some c₀ => vCl φ c₀ | none => v := by
    rw [p2Match_apply]; simp [v, i, p2MatchFun]
  have hnm : (p2Match φ α wit m φ.clauses.length).val u ≠ v := by rw [hmu]; simp [u, v, uLit, wLit]
  have hb : IsKBlockingPair (k1IncGraph φ) (k1IncProfile φ).rank 1
      (p2Match φ α wit m φ.clauses.length) u v := by
    refine ⟨by simp [u, v, k1IncGraph, bipListGraph, k1Pref], hnm, ?_, ?_⟩
    · change bipListRank (k1Pref φ) u v + 1 ≤
        bipListRank (k1Pref φ) u ((p2Match φ α wit m φ.clauses.length).val u)
      rw [hmu]; exact rk_lt_of_mem_self (k1Pref_color φ) (by simp [u, v, k1Pref])
    · change bipListRank (k1Pref φ) v u + 1 ≤
        bipListRank (k1Pref φ) v ((p2Match φ α wit m φ.clauses.length).val v)
      rw [hmv]
      cases hl : lastWitCl φ wit m φ.clauses.length with
      | none => exact rk_lt_of_mem_self (k1Pref_color φ) (by simp [u, v, k1Pref])
      | some c₀ =>
        rw [rk_head_eq_one (by rfl : k1Pref φ v = u :: uLit φ i (!(α i)) :: litClauses φ (i, α i))]
        have h3 : 3 ≤ bipListRank (k1Pref φ) v (vCl φ c₀) :=
          rk_tail_ge_three (by rfl) (by simp [vCl, uLit]) (by simp [vCl, uLit])
        dsimp only; omega
  have heq : p2Match φ α wit (m + 1) 0 =
      blockingMove (p2Match φ α wit m φ.clauses.length) (by simp [u, v]) hnm := by
    ext x
    change p2MatchFun φ α wit (m + 1) 0 x =
      blockingMoveFun (p2Match φ α wit m φ.clauses.length) u v x
    unfold blockingMoveFun; rw [hmu, hmv, p2Match_apply]
    rcases x with ((⟨j, b⟩ | ⟨d, ⟨⟩⟩) | (⟨j, b⟩ | ⟨d, ⟨⟩⟩))
    · by_cases hjm : j.val = m
      · have hj : j = i := Fin.ext hjm; subst hj
        cases hl : lastWitCl φ wit m φ.clauses.length <;>
          by_cases hba : b = α i <;> simp [p2MatchFun, i, u, v, uLit, wLit, vCl, hba]
      · have hlt : (j.val < m + 1) ↔ (j.val < m) := by omega
        have hji : j ≠ i := fun h => hjm (congrArg Fin.val h)
        cases hl : lastWitCl φ wit m φ.clauses.length <;>
          simp [p2MatchFun, hlt, hji, u, v, uLit, wLit, vCl]
    · by_cases hdm : (witVar φ wit d).val = m
      · cases hl : lastWitCl φ wit m φ.clauses.length with
        | none => simp [p2MatchFun, hdm, hl, u, v, uLit, wLit, vCl, d.isLt]
        | some c₀ =>
          by_cases hdc0 : d = c₀
          · subst hdc0; simp [p2MatchFun, hdm, u, v, uLit, wLit, vCl]
          · simp [p2MatchFun, hdm, hl, hdc0, Ne.symm hdc0, u, v, uLit, wLit, vCl, d.isLt]
      · have hlt : ((witVar φ wit d).val < m + 1) ↔ ((witVar φ wit d).val < m) := by omega
        cases hl : lastWitCl φ wit m φ.clauses.length with
        | none => simp [p2MatchFun, hlt, hdm, u, v, uLit, wLit, vCl]
        | some c₀ =>
          have hdc0 : d ≠ c₀ := fun h => hdm (by rw [h]; exact (lastWitCl_spec hl).2)
          simp [p2MatchFun, hlt, hdm, hdc0, u, v, uLit, wLit, vCl]
    · cases hl : lastWitCl φ wit m φ.clauses.length <;>
        simp [p2MatchFun, u, v, uLit, wLit, vCl]
    · by_cases hjm : j.val = m
      · have hj : j = i := Fin.ext hjm; subst hj
        cases hl : lastWitCl φ wit m φ.clauses.length <;>
          by_cases hba : b = α i <;> simp [p2MatchFun, i, u, v, uLit, wLit, vCl, hba]
      · have hlt : (j.val < m + 1) ↔ (j.val < m) := by omega
        have hji : j ≠ i := fun h => hjm (congrArg Fin.val h)
        cases hl : lastWitCl φ wit m φ.clauses.length <;>
          simp [p2MatchFun, hlt, hjm, hji, lastWitCl, u, v, uLit, wLit, vCl]
    · by_cases hdm : (witVar φ wit d).val = m
      · cases hl : lastWitCl φ wit m φ.clauses.length <;>
          simp [p2MatchFun, hdm, d.isLt, u, v, uLit, wLit, vCl, yCl]
      · have hlt : ((witVar φ wit d).val < m + 1) ↔ ((witVar φ wit d).val < m) := by omega
        cases hl : lastWitCl φ wit m φ.clauses.length <;>
          simp [p2MatchFun, hlt, hdm, u, v, uLit, wLit, vCl, yCl]
    · cases hl : lastWitCl φ wit m φ.clauses.length <;>
        simp [p2MatchFun, u, v, uLit, wLit, vCl]
  exact ⟨p2Match_isAcceptable hwit m φ.clauses.length, u, v, hb, heq⟩

private theorem p2_reach {φ : Formula} {α : Fin φ.numVars → Bool}
    {wit : Fin φ.clauses.length → Fin 3}
    (hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2) :
    ∀ m ≤ φ.numVars, KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1
      (p2Match φ α wit 0 0) (p2Match φ α wit m 0) := by
  intro m hm
  induction m with
  | zero => exact .refl
  | succ m ih =>
    have hm_lt : m < φ.numVars := hm
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := p2_inner_reach hwit hm_lt φ.clauses.length le_rfl
    have h3 := p2_close_var hwit hm_lt
    exact (h1.trans h2).tail h3

/-- Completeness of the incomplete `k = 1` 3-SAT reduction. -/
theorem k1_complete (φ : Formula) (hsat : φ.Satisfiable) :
    KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Start φ) (k1Target φ) := by
  rcases hsat with ⟨α, hα⟩
  let wit : Fin φ.clauses.length → Fin 3 := fun c => Classical.choose (hα c)
  have hwit : ∀ c : Fin φ.clauses.length, α (φ.clauses[c] (wit c)).1 = (φ.clauses[c] (wit c)).2 :=
    fun c => Classical.choose_spec (hα c)
  have h1 := p1_reach φ α φ.numVars le_rfl
  rw [p2Match_start_eq φ α wit] at h1
  have h2 := p2_reach hwit φ.numVars le_rfl
  rw [p2Match_end_eq φ α wit] at h2
  have h3 := p3_reach φ φ.clauses.length le_rfl
  have hend : p3Match φ φ.clauses.length = k1Target φ := by
    ext x; rw [p3Match_apply]
    rcases x with ((⟨j, b⟩ | ⟨c, ⟨⟩⟩) | (⟨j, b⟩ | ⟨c, ⟨⟩⟩)) <;>
      simp [p3MatchFun, k1Target, k1TargetFun]
  rw [hend] at h3
  exact (h1.trans h2).trans h3

/-- Full equivalence for the incomplete `k = 1` 3-SAT reduction. -/
theorem k1_reach_inc_iff (φ : Formula) :
    KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Start φ) (k1Target φ) ↔
    φ.Satisfiable :=
  ⟨k1_sound φ, k1_complete φ⟩

end Roommates.Convergence.K1CompleteTarget
