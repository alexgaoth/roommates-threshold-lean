import Convergence.Defs
import Convergence.FragmentGenSound

/-!
# Best-blocking-pair dynamics: definitions and soundness

## What is known
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`): a blocking pair is a best blocking
  pair for an agent when the agent likes its partner in it more than each other partner with
  whom it could form a blocking pair; the paper says before its Theorem 1 that the theorem
  holds also when only best blocking pairs move (same number of firms and workers, complete
  lists).
- The online appendix of that paper, Proposition 4: dynamics that match, whenever possible, a
  pair in which each is the other's favorite blocking partner do not always reach a stable
  matching. So "best for both" is another, stronger notion than the one of this file.
- `Convergence.Defs`: `IsKBlockingPair`, `blockingMove`, `KBlockingStep`, `KReachable`,
  `IsAcceptable`, `IsKStable`.
- `Convergence.FragmentGenSound` (`not_any_of_hasGeneralizedFragment`): on any finite 2-colored
  graph with a strict profile, with a generalized fragment some `1`-stable matching is not
  reached from some acceptable unstable matching.

## What is in Lean
- `IsBestBlockingFor`, `IsBestBlockingPair`, `BestBlockingStep`, `BestReachable`: formalization
  of Rudov's two-sided best-blocking-pair dynamics on any simple graph `G` with any ranking
  function `rank : α → α → ℕ`.
- `IsBestBlockingPair.isKBlockingPair`, `IsBestBlockingPair.symm`, `BestBlockingStep.kBlockingStep`,
  `BestBlockingStep.isAcceptable_right`, `BestReachable.kReachable`.
- `not_any_best_of_hasGeneralizedFragment`: on any finite 2-colored graph with `GraphProfile G`,
  soundness of `HasGeneralizedFragment` against universal best-blocking reachability.

## What is not in Lean
- No explicit path-length bounds for `BestReachable`, and no formalization of one-sided
  active-only best-response dynamics or mutual-best dynamics.

## Limits
- Applies to `k = 1` two-sided agent-best blocking pairs on simple graphs (`GraphProfile G` and a
  2-coloring `hc` for `not_any_best_of_hasGeneralizedFragment`). Non-bipartite completeness, ties,
  `k ≥ 2`, one-sided active-only best responses, and mutual-best steps are outside this definition.
-/

namespace Roommates.Convergence.FragmentBest

open Roommates
open Roommates.Convergence
open Roommates.Convergence.FragmentGen

section Core

variable {α : Type*} [DecidableEq α]

/-- `(i, j)` is the best `1`-blocking pair for agent `i` at `μ` when `{i, j}` `1`-blocks `μ`
and `i` ranks `j` at least as well as any other `1`-blocking partner of `i` at `μ`. -/
def IsBestBlockingFor (G : SimpleGraph α) (rank : α → α → ℕ) (μ : Matching α) (i j : α) : Prop :=
  IsKBlockingPair G rank 1 μ i j ∧ ∀ w : α, IsKBlockingPair G rank 1 μ i w → rank i j ≤ rank i w

/-- A `1`-blocking pair `{i, j}` is a best blocking pair at `μ` when it is best for `i` or for `j`. -/
def IsBestBlockingPair (G : SimpleGraph α) (rank : α → α → ℕ) (μ : Matching α) (i j : α) : Prop :=
  IsBestBlockingFor G rank μ i j ∨ IsBestBlockingFor G rank μ j i

omit [DecidableEq α] in
theorem IsBestBlockingPair.isKBlockingPair {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ : Matching α} {i j : α} (h : IsBestBlockingPair G rank μ i j) :
    IsKBlockingPair G rank 1 μ i j := by
  rcases h with ⟨hb, _⟩ | ⟨hb, _⟩
  · exact hb
  · exact ⟨hb.1.symm, fun heq => hb.2.1 (by rw [← heq, μ.2 i]), hb.2.2.2, hb.2.2.1⟩

omit [DecidableEq α] in
theorem IsBestBlockingPair.symm {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ : Matching α} {i j : α} (h : IsBestBlockingPair G rank μ i j) :
    IsBestBlockingPair G rank μ j i :=
  Or.symm h

/-- One best-blocking-pair step from an acceptable matching `μ` to `μ'`. -/
def BestBlockingStep (G : SimpleGraph α) (rank : α → α → ℕ) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ (i j : α) (hb : IsBestBlockingPair G rank μ i j),
    μ' = blockingMove μ (G.ne_of_adj hb.isKBlockingPair.1) hb.isKBlockingPair.2.1

/-- Reachability by zero or more best-blocking-pair steps. -/
def BestReachable (G : SimpleGraph α) (rank : α → α → ℕ) : Matching α → Matching α → Prop :=
  Relation.ReflTransGen (BestBlockingStep G rank)

theorem BestBlockingStep.kBlockingStep {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ μ' : Matching α} (h : BestBlockingStep G rank μ μ') :
    KBlockingStep G rank 1 μ μ' := by
  rcases h with ⟨hacc, i, j, hb, rfl⟩
  exact ⟨hacc, i, j, hb.isKBlockingPair, rfl⟩

theorem BestBlockingStep.isAcceptable_right {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ μ' : Matching α} (h : BestBlockingStep G rank μ μ') :
    IsAcceptable G μ' :=
  h.kBlockingStep.isAcceptable_right

theorem BestReachable.kReachable {G : SimpleGraph α} {rank : α → α → ℕ}
    {μ μ' : Matching α} (h : BestReachable G rank μ μ') :
    KReachable G rank 1 μ μ' :=
  Relation.ReflTransGen.mono (fun _ _ hs => hs.kBlockingStep) h

/-- Soundness: on any finite 2-colored graph, a generalized non-trivial fragment rules out
universal best-blocking reachability from acceptable unstable matchings to `1`-stable matchings. -/
theorem not_any_best_of_hasGeneralizedFragment [Fintype α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    (hgen : HasGeneralizedFragment G c p) :
    ∃ lam mu : Matching α, IsAcceptable G lam ∧ ¬ IsKStable G p.rank 1 lam ∧
      IsKStable G p.rank 1 mu ∧ ¬ BestReachable G p.rank lam mu := by
  obtain ⟨lam, mu, hacc, hunstab, hstab, hnot⟩ := not_any_of_hasGeneralizedFragment hc hgen
  exact ⟨lam, mu, hacc, hunstab, hstab, fun hr => hnot hr.kReachable⟩

end Core

end Roommates.Convergence.FragmentBest
