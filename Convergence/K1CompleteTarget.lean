import Convergence.K1CompleteTargetRed

/-!
Target Reachability to a Given `1`-Stable Matching on Complete Bipartite Graphs
with Complete Strict Preferences via 3-SAT

Known results:
- Incomplete strict preference lists: Hoefer and Wagner ("Matching dynamics with constraints",
  `arXiv:1409.4304`, Theorem 3 of Section 2.2, case 5, and Appendix A.5) and Hoefer, Vaz, and
  Wagner ("Dynamics in matching and coalition formation games with structural constraints",
  Theorem 3, case 6) give a 3-SAT reduction showing that
  deciding whether a given initial matching reaches a given `1`-stable matching under ordinary
  (`k = 1`) blocking-pair dynamics in ordinary two-sided stable marriage with incomplete strict
  preference lists is NP-hard (not in Lean; the polynomial path-length bound of the second
  text, its Theorem 2, is for correlated preferences, not non-correlated strict preferences).
- Complete strict preference lists: Roth and Vande Vate (Econometrica 58(6), November 1990,
  pp. 1475-1480) prove that from any matching some `1`-stable matching is reachable, and from
  the empty matching any `1`-stable matching is reachable; Ackermann, Goldberg, Mirrokni, Röglin
  and Vöcking (SIAM J. Comput. 40, 2011, Theorem 4) bound the length to some `1`-stable matching
  by `2 * n * m` best responses
  (`Convergence.BipartiteShort` formalizes `Fintype.card α ^ 2 / 2`); Rudov ("Fragile Stable Matchings", `arXiv:2403.12183`, August 5,
  2024 working paper, Theorem 1) characterizes when every unstable matching reaches every
  `1`-stable matching in balanced complete strict markets (if and only if there is no
  non-trivial fragment); `Convergence.BipartiteK1Target` characterizes reachability from any
  submatching of a `1`-stable matching and proves a `3 * n ^ 2 / 4 + n` bound under
  `NoLockedFragment`.

What is proved in Lean:
1. General tail-completion lemma (`Convergence.K1CompleteTargetProj`): for any finite bipartite
   strict preference-list system `pref` and any completion order `master`, the involutive
   projection `projInc` deleting non-`pref` edges maps each complete `1`-blocking step to `0`
   or `1` incomplete `1`-blocking steps while each incomplete `1`-blocking step lifts directly.
   Hence `kReachable_k1_bipComplete_iff` equates `1`-blocking reachability between any two
   `bipListGraph`-acceptable matchings in `bipCompleteProfile` and `bipListProfile`, and
   `isKStable_k1_bipComplete_iff_of_perfect` equates `1`-stability on every perfect
   `bipListGraph`-acceptable matching.
2. Known incomplete-list reduction proved again in Lean (`Convergence.K1CompleteTargetRed`):
   for each 3-CNF formula `φ : Roommates.Complexity.Formula`, constructs balanced sides
   `K1Side φ ⊕ K1Side φ` of cardinality `2 * φ.numVars + 2 * φ.clauses.length` each, incomplete
   strict profile `k1IncProfile φ`, acceptable initial matching `k1Start φ` (in which every
   vertex is matched), and acceptable perfect target matching `k1Target φ` that is `1`-stable
   for each formula `φ`, and proves `k1_reach_inc_iff`.
3. Complete-list equivalence (this file): completes `k1Pref φ` using the canonical master order
   `k1Master φ`, transports the profile to `completeBipSumGraph (K1Side φ) (K1Side φ)` as
   `k1CompSumProfile φ` (every agent strictly ranks all opposite-side agents above being
   single), proves `k1Target φ` is `1`-stable for each formula `φ` (`k1Target_isKStable_compSum`),
   and proves `reach_target_k1_completeBip_iff`:
   `KReachable (completeBipSumGraph (K1Side φ) (K1Side φ)) (k1CompSumProfile φ).rank 1 (k1Start φ) (k1Target φ) ↔ φ.Satisfiable`
   together with the existential summary `exists_completeBip_balanced_reach_target_k1_iff_sat`.

Complexity consequence (facts not in Lean):
Combined with two facts not in Lean:
1. Deciding satisfiability of a 3-CNF formula (`φ.Satisfiable`) is NP-complete (not in Lean).
2. For each 3-CNF formula `φ`, the balanced complete bipartite instance `(K1Side φ, K1Side φ)`,
   complete strict preference profile `k1CompSumProfile φ`, start matching `k1Start φ`, and
   target matching `k1Target φ` are computable in polynomial time in
   `φ.numVars + φ.clauses.length` (not in Lean).
`reach_target_k1_completeBip_iff` implies that deciding `k = 1` blocking-pair reachability from
a given acceptable matching to a given `1`-stable target matching on balanced complete bipartite
graphs with complete strict preferences is NP-hard (not in Lean).
Membership in NP for complete-list (or non-correlated strict incomplete-list) `k = 1` target
reachability is not proved in Lean, and no general polynomial bound on the length of blocking-pair
sequences between two given matchings at `k = 1` is known from the references above.

Limits:
- ONE given `1`-stable target from ONE given acceptable start (not existential reachability to
  some `1`-stable matching, which always holds on bipartite graphs).
- `k = 1` only (`k ≥ 2` is handled in `Convergence.ReachTargetBipComplete`).
- Two sides only (bipartite marriage model, not non-bipartite roommates instances).
-/

namespace Roommates.Convergence.K1CompleteTarget

open Roommates
open Roommates.Convergence
open Roommates.Complexity
open Roommates.Convergence.ReachTargetBip
open Roommates.Convergence.ReachTargetBipComplete

/-- Canonical duplicate-free list covering `K1Side φ`. -/
def allK1Side (φ : Formula) : List (K1Side φ) :=
  (allLits φ).map Sum.inl ++
  ((List.finRange φ.clauses.length).flatMap fun c => [(c, false), (c, true)]).map Sum.inr

private theorem mem_allK1Side (φ : Formula) (s : K1Side φ) : s ∈ allK1Side φ := by
  rcases s with ⟨i, b⟩ | ⟨c, b⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨(i, b), mem_allLits φ (i, b), rfl⟩)
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨(c, b), ?_, rfl⟩)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    cases b <;> exact ⟨c, by simp⟩

private theorem allK1Side_nodup (φ : Formula) : (allK1Side φ).Nodup := by
  unfold allK1Side
  rw [List.nodup_append]
  refine ⟨(allLits_nodup φ).map (fun _ _ h => Sum.inl.inj h), ?_, ?_⟩
  · refine (List.nodup_flatMap.mpr ⟨fun _ _ => by simp, ?_⟩).map (fun _ _ h => Sum.inr.inj h)
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun c₁ _ c₂ _ hne => ?_
    intro x hx₁ hx₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (Prod.mk.inj h).1
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, h⟩
    cases h

/-- Canonical duplicate-free master order covering `K1V φ`. -/
def k1Master (φ : Formula) : List (K1V φ) :=
  (allK1Side φ).map Sum.inl ++ (allK1Side φ).map Sum.inr

theorem mem_k1Master (φ : Formula) (x : K1V φ) : x ∈ k1Master φ := by
  rcases x with a | b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, mem_allK1Side φ a, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, mem_allK1Side φ b, rfl⟩)

theorem k1Master_nodup (φ : Formula) : (k1Master φ).Nodup := by
  unfold k1Master
  rw [List.nodup_append]
  refine ⟨(allK1Side_nodup φ).map (fun _ _ h => Sum.inl.inj h),
    (allK1Side_nodup φ).map (fun _ _ h => Sum.inr.inj h), ?_⟩
  intro x hx y hy hxy; subst hxy
  rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hy with ⟨_, _, h⟩
  cases h

/-- Complete bipartite graph on `K1V φ` induced by `k1Color φ`. -/
abbrev k1CompGraph (φ : Formula) : SimpleGraph (K1V φ) :=
  completeBipGraph (k1Color φ)

/-- Complete strict preference profile on `k1CompGraph φ`. -/
def k1CompProfile (φ : Formula) : GraphProfile (k1CompGraph φ) :=
  bipCompleteProfile (k1Pref φ) (k1Color φ) (k1Master φ)
    (k1Pref_nodup φ) (k1Pref_color φ) (k1Master_nodup φ) (mem_k1Master φ)

/-- Identity graph isomorphism between `completeBipSumGraph (K1Side φ) (K1Side φ)` and `k1CompGraph φ`. -/
def k1CompIso (φ : Formula) :
    completeBipSumGraph (K1Side φ) (K1Side φ) ≃g k1CompGraph φ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [completeBipSumGraph, k1CompGraph, completeBipGraph, k1Color]

private theorem conjMatching_k1CompIso (φ : Formula) (μ : Matching (K1V φ)) :
    conjMatching (k1CompIso φ).toEquiv μ = μ := by
  ext x; rfl

/-- Complete strict preference profile on `completeBipSumGraph (K1Side φ) (K1Side φ)`. -/
def k1CompSumProfile (φ : Formula) :
    GraphProfile (completeBipSumGraph (K1Side φ) (K1Side φ)) :=
  conjGraphProfile (k1CompIso φ) (k1CompProfile φ)

/-- Acceptability of `k1Start φ` on `completeBipSumGraph (K1Side φ) (K1Side φ)`. -/
theorem k1Start_isAcceptable_compSum (φ : Formula) :
    IsAcceptable (completeBipSumGraph (K1Side φ) (K1Side φ)) (k1Start φ) := by
  rw [← conjMatching_k1CompIso φ (k1Start φ)]
  refine (isAcceptable_conj_iff (k1CompIso φ) (k1Start φ)).2 ?_
  intro x
  exact (k1Start_isAcceptable φ x).elim Or.inl (fun h => Or.inr (k1Pref_color φ x _ h))

/-- Acceptability of `k1Target φ` on `completeBipSumGraph (K1Side φ) (K1Side φ)`. -/
theorem k1Target_isAcceptable_compSum (φ : Formula) :
    IsAcceptable (completeBipSumGraph (K1Side φ) (K1Side φ)) (k1Target φ) := by
  rw [← conjMatching_k1CompIso φ (k1Target φ)]
  refine (isAcceptable_conj_iff (k1CompIso φ) (k1Target φ)).2 ?_
  intro x
  exact (k1Target_isAcceptable φ x).elim Or.inl (fun h => Or.inr (k1Pref_color φ x _ h))

/-- For each 3-CNF formula `φ`, `k1Target φ` is `1`-stable in `k1CompSumProfile φ`. -/
theorem k1Target_isKStable_compSum (φ : Formula) :
    IsKStable (completeBipSumGraph (K1Side φ) (K1Side φ))
      (k1CompSumProfile φ).rank 1 (k1Target φ) := by
  rw [← conjMatching_k1CompIso φ (k1Target φ)]
  refine (isKStable_conj_iff (k1CompIso φ) (k1CompProfile φ) 1 (k1Target φ)).2 ?_
  exact (isKStable_k1_bipComplete_iff_of_perfect (k1Pref_nodup φ) (k1Pref_color φ) (k1Pref_symm φ)
    (k1Master_nodup φ) (mem_k1Master φ) (k1Target_isAcceptable φ) (k1Target_perfect φ)).2
    (k1Target_isKStable_inc φ)

/-- Target reachability via ordinary (`k = 1`) blocking pairs on `completeBipSumGraph (K1Side φ) (K1Side φ)`
with complete strict preferences `k1CompSumProfile φ` equals `φ.Satisfiable`. -/
theorem reach_target_k1_completeBip_iff (φ : Formula) :
    KReachable (completeBipSumGraph (K1Side φ) (K1Side φ))
      (k1CompSumProfile φ).rank 1 (k1Start φ) (k1Target φ) ↔
    φ.Satisfiable := by
  have hconj := kReachable_conj_iff (k1CompIso φ) (k1CompProfile φ) 1 (k1Start φ) (k1Target φ)
  rw [conjMatching_k1CompIso, conjMatching_k1CompIso] at hconj
  have hproj := kReachable_k1_bipComplete_iff (k1Pref_nodup φ) (k1Pref_color φ) (k1Pref_symm φ)
    (k1Master_nodup φ) (mem_k1Master φ) (k1Start_isAcceptable φ) (k1Target_isAcceptable φ)
  exact hconj.trans (hproj.trans (k1_reach_inc_iff φ))

/-- Existential summary on two equal-size finite sides `A, B` (`|A| = |B| = 2 * φ.numVars + 2 * φ.clauses.length`):
complete bipartite graph `completeBipSumGraph A B`, complete strict preference profile `p`,
acceptable initial matching `μ₀`, acceptable target matching `μ` that is `1`-stable for each formula `φ`,
and `KReachable (completeBipSumGraph A B) p.rank 1 μ₀ μ ↔ φ.Satisfiable`. -/
theorem exists_completeBip_balanced_reach_target_k1_iff_sat (φ : Formula) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
      (p : GraphProfile (completeBipSumGraph A B)) (μ₀ μ : Matching (A ⊕ B)),
      Fintype.card A = Fintype.card B ∧
      Fintype.card A = 2 * φ.numVars + 2 * φ.clauses.length ∧
      IsAcceptable (completeBipSumGraph A B) μ₀ ∧
      IsAcceptable (completeBipSumGraph A B) μ ∧
      IsKStable (completeBipSumGraph A B) p.rank 1 μ ∧
      (KReachable (completeBipSumGraph A B) p.rank 1 μ₀ μ ↔ φ.Satisfiable) :=
  ⟨K1Side φ, K1Side φ, inferInstance, inferInstance, inferInstance, inferInstance,
    k1CompSumProfile φ, k1Start φ, k1Target φ,
    rfl, card_k1Side_eq φ,
    k1Start_isAcceptable_compSum φ, k1Target_isAcceptable_compSum φ,
    k1Target_isKStable_compSum φ, reach_target_k1_completeBip_iff φ⟩

end Roommates.Convergence.K1CompleteTarget
