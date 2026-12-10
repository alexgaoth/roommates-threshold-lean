import Convergence.RoommatesTestCore
import Convergence.RoommatesTestPhase1
import Convergence.RoommatesAnyEx

/-!
# Decidable test for roommates universal reachability without listing all stable matchings

## What is known

- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem":
  some stable matching is always reached by blocking-pair moves; and, at the end of Section 2,
  a marriage example with 3 men and 3 women and incomplete preference lists shows that not every
  stable matching need be reached.
- K. Rudov, "Fragile Stable Matchings" (`arXiv:2403.12183`, Theorem 1): in balanced complete
  two-sided marriage markets, every unstable matching reaches every stable matching iff there
  is no non-trivial fragment.
- R. W. Irving, Journal of Algorithms 6, 577-595 (1985): an `O(n^2)` algorithm to decide whether
  a complete roommates instance has a stable matching and find one when it exists.
- T. Fleiner, R. W. Irving and D. F. Manlove, "Efficient algorithms for generalized Stable
  Marriage and Roommates problems", Theoretical Computer Science 381(1-3), 162-176 (2007): its
  introduction recalls an `O(m)` algorithm that finds a stable matching or reports that none
  exists when lists are not complete, and an `O(nm)` algorithm of T. Feder for all pairs that
  are in some stable matching (and hence for the fixed and the non-fixed agents).
- In this library (`RoommatesAnyConv.lean`, `RoommatesShort.lean`, `RoommatesAnyEx.lean`),
  universal `1`-blocking reachability on any finite simple graph is equivalent to the absence of
  `HasRoommatesFragment`, and concrete non-bipartite 6-agent and 7-agent profiles illustrate both
  strict and guarded obstructions.
- `RoommatesTestCore.lean` and `RoommatesTestPhase1.lean` formalize the per-matching Booleans and
  the stable-matching-invariant Phase-1 Boolean `hasRoommatesFragmentPhase1Bool`.

## What is in Lean

- `all_stable_reached_iff_phase1Bool_false`: universal `1`-blocking reachability on any finite
  simple graph holds iff `hasRoommatesFragmentPhase1Bool G p μ₀ NF = false` at any single
  `1`-stable matching `μ₀` and non-fixed set `NF` satisfying `∀ x, x ∈ NF ↔ IsNonFixed G p x`.
- `decidableAllStableReachedOfWitness`: computable `Decidable` instance for universal
  `1`-blocking reachability given one `1`-stable matching `μ₀` and `NF` with its specification
  (no search over move sequences and no enumeration of stable matchings).
- `decidableAllStableReached`: computable `Decidable` instance for universal `1`-blocking
  reachability on any finite simple graph, backed by `nonFixedFinset` and `hasRoommatesAtBool`
  over all `Matching α` (no search over move sequences, but enumerates `Matching α`).
- `exVar6Profile` and `exVar6_perMatching_varies_phase1_agrees`: kernel-verified 6-agent complete
  roommates instance where `hasStrictAtBool` and `hasGuardedAtBool` are `false` at `exVar6μ₁` and
  `true` at `exVar6μ₂`, while `hasRoommatesFragmentPhase1Bool` is `true` at both.
- `exVar6_not_all_stable_reached`: kernel-verified negative reachability on `exVar6Profile` via
  `decidableAllStableReachedOfWitness`.
- `ex6_ex7_phase1Bool_values`: kernel-verified evaluations of `hasStrictPhase1Bool` and
  `hasGuardedPhase1Bool` on the 6-agent and 7-agent profiles of `RoommatesAnyEx.lean` at the
  hardcoded sets `ex6NF` and `ex7NF` (equality with `IsNonFixed` for those four profiles is not
  proved in Lean).

## What is not in Lean

- COMPUTED (not in Lean): on 18,216 different instances with two or more `1`-stable matchings on
  4 to 8 agents (all 216 such instances on 4 agents and 4,500 each on 5 to 8 agents, 97.7 percent
  not bipartite), `hasRoommatesFragmentPhase1Bool` agrees with the existential per-matching
  obstructions on every instance (0 discrepancies) and is constant over all `1`-stable matchings
  of each instance, whereas the per-matching Booleans vary on 1,608, 1,722, and 1,747 of the
  18,216 instances; exact reachability search agreed on 346 of those instances (all 216 on 4
  agents, 100 on 5, and 30 on 6). On 3,500 additional instances on 8 to 10 agents,
  `hasStrictPhase1Bool` agreed with the existential strict obstruction (0 discrepancies).
- Computing `μ₀` and `NF` in polynomial time (known: the papers above) is not in Lean.
  COMPUTED (not in Lean): the first phase alone does not find all fixed pairs (an instance on
  6 agents).
- Running-time bounds are not in Lean (by a hand argument, not in Lean,
  `hasRoommatesFragmentPhase1Bool` runs in polynomial time given `μ₀` and `NF`, whereas
  `decidableAllStableReached` searches over all finite `Matching α`).

## Limits

- `decidableAllStableReachedOfWitness` uses only `μ₀` and `NF` (with `hNF`) without enumerating
  stable matchings. The instance `decidableAllStableReached` does not use
  `hasRoommatesFragmentPhase1Bool`: it computes `nonFixedFinset` and evaluates
  `hasRoommatesAtBool` over all finite `Matching α` (no search over move sequences, so it does
  not decide faster than enumerating matchings), because polynomial-time solvers for `μ₀` and
  `NF` are not formalized in Lean.
-/

namespace Roommates.Convergence.RoommatesTest

open Roommates Roommates.Convergence Roommates.Convergence.RoommatesAny
open Roommates.Convergence.RoommatesShort Roommates.Convergence.FragmentGenConv

section MainDecision

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Universal `1`-blocking reachability from acceptable unstable matchings to `1`-stable
matchings holds on a finite simple graph iff the Phase-1 Boolean test evaluated at any single
`1`-stable matching `μ₀` and the set `NF` of non-fixed agents returns `false`. -/
theorem all_stable_reached_iff_phase1Bool_false {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      hasRoommatesFragmentPhase1Bool G p μ₀ NF = false := by
  rw [all_stable_reached_iff_not_hasRoommatesFragment p,
    hasRoommatesFragment_iff_phase1Bool p hstab hNF, Bool.not_eq_true]

/-- Computable `Decidable` instance for universal `1`-blocking reachability on any finite simple
graph given one `1`-stable matching `μ₀` and the set `NF` of non-fixed agents, backed by the
Phase-1 Boolean test `hasRoommatesFragmentPhase1Bool`. -/
def decidableAllStableReachedOfWitness {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    Decidable (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) :=
  decidable_of_iff (hasRoommatesFragmentPhase1Bool G p μ₀ NF = false)
    (all_stable_reached_iff_phase1Bool_false p hstab hNF).symm

/-- Computable `Decidable` instance on `Function.Involutive` for permutations on a finite type. -/
local instance instDecidableInvolutive (μ : Equiv.Perm α) : Decidable (Function.Involutive μ) := by
  unfold Function.Involutive; exact inferInstance

/-- Computable `Fintype` instance on `Matching α` derived from `Equiv.Perm α`. -/
local instance instFintypeMatching : Fintype (Matching α) :=
  Subtype.fintype (fun μ : Equiv.Perm α => Function.Involutive μ)

/-- Computable `Decidable` instance on `IsKStable G p.rank 1 μ`. -/
local instance instDecidableIsKStable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) : Decidable (IsKStable G p.rank 1 μ) := by
  unfold IsKStable IsAcceptable IsKBlockingPair
  exact inferInstance

/-- Computable `Finset` of non-fixed agents of `(G, p)`. -/
def nonFixedFinset (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) : Finset α :=
  Finset.univ.filter fun x =>
    ∃ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧ μ₁.val x ≠ μ₂.val x

/-- Computable `Decidable` instance for universal `1`-blocking reachability on any
finite simple graph, backed by `nonFixedFinset` and `hasRoommatesAtBool` over all `Matching α`
(no search over move sequences; enumerates `Matching α`). -/
def decidableAllStableReached {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    Decidable (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) :=
  decidable_of_iff
    (∀ μ : Matching α, IsKStable G p.rank 1 μ →
      hasRoommatesAtBool G p μ (nonFixedFinset G p) = false)
    (all_stable_reached_iff_forall_atBool_false p (fun x => by
      simp only [nonFixedFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsNonFixed])).symm

end MainDecision

section ConcreteExamples

private def exVar6Rank : Fin 6 → Fin 6 → ℕ
  | 0, 3 => 1 | 0, 1 => 2 | 0, 5 => 3 | 0, 2 => 4 | 0, 4 => 5 | 0, 0 => 6
  | 1, 5 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 0 => 4 | 1, 4 => 5 | 1, 1 => 6
  | 2, 0 => 1 | 2, 3 => 2 | 2, 4 => 3 | 2, 1 => 4 | 2, 5 => 5 | 2, 2 => 6
  | 3, 4 => 1 | 3, 0 => 2 | 3, 2 => 3 | 3, 1 => 4 | 3, 5 => 5 | 3, 3 => 6
  | 4, 2 => 1 | 4, 0 => 2 | 4, 1 => 3 | 4, 5 => 4 | 4, 3 => 5 | 4, 4 => 6
  | 5, 1 => 1 | 5, 2 => 2 | 5, 0 => 3 | 5, 3 => 4 | 5, 4 => 5 | 5, 5 => 6

/-- Complete 6-agent preference profile on `K₆` where per-matching closure and guard tests
differ between its two `1`-stable matchings. -/
def exVar6Profile : GraphProfile (⊤ : SimpleGraph (Fin 6)) where
  rank := exVar6Rank
  rank_pos := by decide
  rank_le := by decide
  rank_inj := by decide
  rank_self := by decide

private def exVar6μ₁Fun : Fin 6 → Fin 6
  | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | 5 => 1

private def exVar6μ₂Fun : Fin 6 → Fin 6
  | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1

private theorem exVar6μ₁_inv : Function.Involutive exVar6μ₁Fun := by
  intro x; fin_cases x <;> rfl

private theorem exVar6μ₂_inv : Function.Involutive exVar6μ₂Fun := by
  intro x; fin_cases x <;> rfl

/-- One `1`-stable matching of `exVar6Profile`: `{0,2}, {1,5}, {3,4}`. -/
def exVar6μ₁ : Matching (Fin 6) := ⟨exVar6μ₁_inv.toPerm _, exVar6μ₁_inv⟩

/-- Another `1`-stable matching of `exVar6Profile`: `{0,3}, {1,5}, {2,4}`. -/
def exVar6μ₂ : Matching (Fin 6) := ⟨exVar6μ₂_inv.toPerm _, exVar6μ₂_inv⟩

/-- Non-fixed vertices of `exVar6Profile`: `{0, 2, 3, 4}`. -/
def exVar6NF : Finset (Fin 6) := {0, 2, 3, 4}

private theorem exVar6μ₁_stable : IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 exVar6μ₁ := by
  unfold IsKStable IsAcceptable IsKBlockingPair; decide

private theorem exVar6μ₂_stable : IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 exVar6μ₂ := by
  unfold IsKStable IsAcceptable IsKBlockingPair; decide

private theorem exVar6_pair15_fixed {μ : Matching (Fin 6)}
    (hstab : IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 μ) :
    μ.val 1 = 5 ∧ μ.val 5 = 1 := by
  have h15 : μ.val 1 = 5 := by
    by_contra hne
    have hlt1 : exVar6Profile.rank 1 5 + 1 ≤ exVar6Profile.rank 1 (μ.val 1) := by
      have : ∀ x : Fin 6, x ≠ 5 → exVar6Profile.rank 1 5 + 1 ≤ exVar6Profile.rank 1 x := by decide
      exact this (μ.val 1) hne
    have hne5 : μ.val 5 ≠ 1 := fun h => hne (by rw [← h, μ.prop 5])
    have hlt5 : exVar6Profile.rank 5 1 + 1 ≤ exVar6Profile.rank 5 (μ.val 5) := by
      have : ∀ x : Fin 6, x ≠ 1 → exVar6Profile.rank 5 1 + 1 ≤ exVar6Profile.rank 5 x := by decide
      exact this (μ.val 5) hne5
    exact hstab.2 1 5 ⟨by decide, hne, hlt1, hlt5⟩
  exact ⟨h15, by rw [← h15, μ.prop 1]⟩

private theorem exVar6NF_spec :
    ∀ x : Fin 6, x ∈ exVar6NF ↔ IsNonFixed (⊤ : SimpleGraph (Fin 6)) exVar6Profile x := by
  intro x
  constructor
  · intro hx
    refine ⟨exVar6μ₁, exVar6μ₂, exVar6μ₁_stable, exVar6μ₂_stable, ?_⟩
    revert x hx; decide
  · rintro ⟨μ₁, μ₂, h1, h2, hdiff⟩
    fin_cases x
    · decide
    · exact absurd ((exVar6_pair15_fixed h1).1.trans (exVar6_pair15_fixed h2).1.symm) hdiff
    · decide
    · decide
    · decide
    · exact absurd ((exVar6_pair15_fixed h1).2.trans (exVar6_pair15_fixed h2).2.symm) hdiff

/-- On `exVar6Profile`, the per-matching strict and guarded Boolean tests are `false` at `exVar6μ₁`
and `true` at `exVar6μ₂`, while the Phase-1 Boolean test is `true` at both. -/
theorem exVar6_perMatching_varies_phase1_agrees :
    hasStrictAtBool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₁ exVar6NF = false ∧
    hasStrictAtBool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₂ exVar6NF = true ∧
    hasGuardedAtBool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₁ exVar6NF = false ∧
    hasGuardedAtBool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₂ exVar6NF = true ∧
    hasRoommatesFragmentPhase1Bool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₁ exVar6NF = true ∧
    hasRoommatesFragmentPhase1Bool (⊤ : SimpleGraph (Fin 6)) exVar6Profile exVar6μ₂ exVar6NF = true := by
  decide

local instance : Decidable (∀ lam mu : Matching (Fin 6),
    IsAcceptable (⊤ : SimpleGraph (Fin 6)) lam →
    ¬ IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 lam →
    IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 mu →
    KReachable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 lam mu) :=
  decidableAllStableReachedOfWitness exVar6Profile exVar6μ₁_stable exVar6NF_spec

/-- On `exVar6Profile`, universal `1`-blocking reachability fails, certified by kernel `decide`
through `decidableAllStableReachedOfWitness` using only `exVar6μ₁` and `exVar6NF`. -/
theorem exVar6_not_all_stable_reached :
    ¬ (∀ lam mu : Matching (Fin 6),
      IsAcceptable (⊤ : SimpleGraph (Fin 6)) lam →
      ¬ IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 lam →
      IsKStable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 mu →
      KReachable (⊤ : SimpleGraph (Fin 6)) exVar6Profile.rank 1 lam mu) := by
  decide

/-- Hardcoded vertex set `{0, 1, 2, 3}` used for the 6-agent non-bipartite profiles in
`RoommatesAnyEx.lean` (equality with `IsNonFixed` is not proved in Lean). -/
def ex6NF : Finset (Fin 6) := {0, 1, 2, 3}

/-- Hardcoded vertex set `{0, 1, 2, 3}` used for the 7-agent non-bipartite profiles in
`RoommatesAnyEx.lean` (equality with `IsNonFixed` is not proved in Lean). -/
def ex7NF : Finset (Fin 7) := {0, 1, 2, 3}

/-- Kernel-verified values of `hasStrictPhase1Bool` and `hasGuardedPhase1Bool` at `ex6NF` and
`ex7NF` on the 6-agent and 7-agent non-bipartite profiles of `RoommatesAnyEx.lean` (positive,
strict-and-guarded, guarded-only, and broken-triangle positive). -/
theorem ex6_ex7_phase1Bool_values :
    hasStrictPhase1Bool ex6Graph ex6PosProfile ex6μ₁ ex6NF = false ∧
    hasGuardedPhase1Bool ex6Graph ex6PosProfile ex6μ₁ ex6NF = false ∧
    hasStrictPhase1Bool ex6Graph ex6NegProfile ex6μ₁ ex6NF = true ∧
    hasGuardedPhase1Bool ex6Graph ex6NegProfile ex6μ₁ ex6NF = true ∧
    hasStrictPhase1Bool ex7Graph ex7NegProfile ex7μ₁ ex7NF = false ∧
    hasGuardedPhase1Bool ex7Graph ex7NegProfile ex7μ₁ ex7NF = true ∧
    hasStrictPhase1Bool ex7Graph ex7PosProfile ex7μ₁ ex7NF = false ∧
    hasGuardedPhase1Bool ex7Graph ex7PosProfile ex7μ₁ ex7NF = false := by
  decide

end ConcreteExamples

end Roommates.Convergence.RoommatesTest
