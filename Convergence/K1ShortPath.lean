import Convergence.K1ShortPathNF
import Convergence.K1ShortPathDeg2LStep

/-!
# Locked-set reachability characterization and quadratic step bound for one-sided degree-at-most-2 bipartite graphs

Main results in this module and its imports:
1. `kReachable_iff_no_locked_of_degL_le_two`: on any finite bipartite graph `G` with proper
   2-coloring `c : α → Bool` and one-sided degree bound `∀ u, c u = true → G.degree u ≤ 2`,
   for any `GraphProfile G`, any acceptable start `μ₀`, and any `1`-stable target `μ`,
   `KReachable G p.rank 1 μ₀ μ ↔ ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W`.
2. `kReachable_short_of_degL_le_two` and `kReachable_quadratic_of_degL_le_two`: whenever
   `KReachable G p.rank 1 μ₀ μ` holds under the same hypotheses, there is a `1`-blocking
   dynamics from `μ₀` to `μ` of length at most `2 * nL c ^ 2 + 3 * nL c + Fintype.card α / 2`,
   and in particular at most `2 * Fintype.card α ^ 2 + 4 * Fintype.card α`.
3. `k1_normal_form` (re-exported from `Convergence.K1ShortPathNF`, independent of the degree-2
   proofs here): on any finite graph `G` and for any acceptable start `μ₀` and acceptable target
   `μ`, every `1`-blocking dynamics of length `L` rewrites into a two-phase dynamics of length
   `h₁ + h₂ ≤ L` whose Phase 1 uses no two-single moves and whose Phase 2 uses only two-single
   moves.

Prior work and relationship to the literature:
- Target reachability under strict preferences is NP-hard in general: Hoefer and Wagner
  ("Matching dynamics with constraints", arXiv:1409.4304, Theorem 3 of Section 2.2, case 5)
  and Hoefer, Vaz, and Wagner ("Dynamics in matching and coalition formation games with
  structural constraints", Theorem 3, case 6); that reduction is formalized in
  `Convergence.K1CompleteTargetRed` (in it both sides have vertices of degree above 2).
- `IsLocked` is the incomplete-graph, target-relative extension of a *fragment* from Kirill Rudov,
  "Fragile Stable Matchings" (working paper, arXiv:2403.12183 / Aug 2024, Section 3.1).
  `bijective_target_on_locked` corresponds to Rudov's Lemma 1 and `not_isLocked_of_kReachable` to
  the necessity direction of Rudov's Theorem 1. Rudov's Theorem 1 characterizes universal
  reachability (every unstable
  matching reaching every stable matching) on complete markets with no non-trivial fragments; it
  does not give per-pair `(μ₀, μ)` reachability or a polynomial path bound on one-sided degree-2
  incomplete bipartite graphs.
- Polynomial-length paths to *some* stable matching (rather than a fixed target `μ`) are known:
  Ackermann, Goldberg, Mirrokni, Röglin and Vöcking (SIAM J. Comput. 40, 2011, Theorem 4); in this
  library `Convergence.BipartiteShort` and `Convergence.NearestStable`.

Algorithmic note (not formalized in Lean):
- Clauses (1), (3), and (4) of `IsLocked` do not depend on `μ` and are closed under union, so
  testing `∃ W, IsLocked G c p μ₀ μ W` reduces to a polynomial-time greatest-fixed-point
  computation of the maximum frozen set `W*` followed by checking `∃ w ∈ W*, μ₀ w ≠ μ w`.
  This polynomial-time decision procedure is not formalized in Lean.

Limits:
- Requires `k = 1`, a bipartite graph with one side of degree at most 2, and a `1`-stable target
  `μ`. The locked-set characterization fails at one-sided degree 3 (computed, not in Lean: random
  instances have pairs that are not reached and have no locked set).
- The formalized length bound `2 * nL c ^ 2 + 3 * nL c + |V| / 2` is quadratic. In tests the least
  number of moves grows linearly in `nL`, and a hand argument with `sumR` alone gives a linear
  bound; neither is in Lean.
- Shortest-path length to a given reachable `1`-stable target on general graphs (or bipartite
  graphs with both sides of degree at least 3) remains open.
-/

namespace Roommates.Convergence.K1ShortPath

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

section Main

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- Any `h`-step `k`-dynamics from `μ₀` to `μ` yields `KReachable G rank k μ₀ μ`. -/
theorem kReachable_of_kReachableIn {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {μ₀ μ : Matching α} (hr : KReachableIn G rank k h μ₀ μ) :
    KReachable G rank k μ₀ μ := by
  induction h generalizing μ₀ with
  | zero =>
    rcases hr with ⟨σ, _, h0, hlast⟩
    have hEq : μ₀ = μ := h0.symm.trans hlast
    rw [hEq]
    exact Relation.ReflTransGen.refl
  | succ h ih =>
    rcases hr with ⟨σ, hdyn, h0, hlast⟩
    have hstep : KBlockingStep G rank k μ₀ (σ 1) := by
      have h0step := hdyn.2 ⟨0, Nat.succ_pos h⟩
      simpa [h0] using h0step
    have htail : KReachableIn G rank k h (σ 1) μ := by
      refine ⟨fun i => σ i.succ, ⟨hstep.isAcceptable_right, fun t => ?_⟩, rfl, ?_⟩
      · simpa using hdyn.2 t.succ
      · simpa [Fin.last] using hlast
    exact Relation.ReflTransGen.head hstep (ih htail)

/-- If `M` has no `μ`-locked set on a bipartite graph with `deg(L) ≤ 2`, then `μ` is reachable
from `M` in at most `pot p c M + Fintype.card α / 2` steps. -/
theorem kReachableIn_of_no_locked_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W) :
    ∃ h : ℕ, h ≤ pot p c μ₀ + Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h μ₀ μ := by
  have hgen : ∀ (q : ℕ) (M : Matching α),
      pot p c M ≤ q → IsAcceptable G M → (∀ W : Finset α, ¬ IsLocked G c p M μ W) →
      ∃ h : ℕ, h ≤ q + Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h M μ := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro M hq hM hnoM
      by_cases hbw : NoBWCycle p M μ
      · rcases acyclic_unraveling p hM hstab hbw with ⟨h, hh, hreach⟩
        exact ⟨h, by omega, hreach⟩
      · rcases exists_safe_mono_step_of_not_noBWCycle hc hdegL hM hstab hnoM hbw with
          ⟨u, v, hbp, hno', hlt⟩
        set M' := blockingMove M (G.ne_of_adj hbp.1) hbp.2.1
        have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hbp.1 hbp.2.1
        have hstep : KBlockingStep G p.rank 1 M M' := ⟨hM, u, v, hbp, rfl⟩
        rcases ih (pot p c M') (by omega) M' le_rfl hM' hno' with ⟨h', hh', hreach'⟩
        exact ⟨h' + 1, by omega, kReachableIn_head hstep hreach'⟩
  exact hgen (pot p c μ₀) μ₀ le_rfl hμ₀ hno

/-- Characterization of `1`-blocking reachability to any `1`-stable matching `μ` on any
finite bipartite graph with one-sided degree at most 2. -/
theorem kReachable_iff_no_locked_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ) :
    KReachable G p.rank 1 μ₀ μ ↔ ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W := by
  constructor
  · intro hreach W
    exact not_isLocked_of_kReachable hc hreach W
  · intro hno
    rcases kReachableIn_of_no_locked_of_degL_le_two hc hdegL hμ₀ hstab hno with ⟨_, _, hreach⟩
    exact kReachable_of_kReachableIn hreach

/-- Shortest-path upper bound in terms of `nL c` and `Fintype.card α` on any finite bipartite
graph with one-sided degree at most 2. -/
theorem kReachable_short_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ h : ℕ, h ≤ 2 * nL c * nL c + 3 * nL c + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h μ₀ μ := by
  have hno : ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W :=
    (kReachable_iff_no_locked_of_degL_le_two hc hdegL hμ₀ hstab).mp hreach
  rcases kReachableIn_of_no_locked_of_degL_le_two hc hdegL hμ₀ hstab hno with ⟨h, hh, hpath⟩
  have hpot := pot_le hc hdegL p hμ₀
  exact ⟨h, by omega, hpath⟩

/-- Quadratic shortest-path bound (`h ≤ 2 * |V|^2 + 4 * |V|`) in explicit `IsKDynamics` form
for every reachable `1`-stable target on any finite bipartite graph with one-sided degree at
most 2. -/
theorem kReachable_quadratic_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 2 * Fintype.card α ^ 2 + 4 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ := by
  rcases kReachable_short_of_degL_le_two hc hdegL hμ₀ hstab hreach with ⟨h, hh, ⟨σ, hdyn, h0, hlast⟩⟩
  have hnL : nL c ≤ Fintype.card α := by
    unfold nL
    exact Finset.card_le_univ _
  have hsq : nL c * nL c ≤ Fintype.card α ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hnL hnL
  have hmul2 : 2 * nL c * nL c = 2 * (nL c * nL c) := by ring
  exact ⟨h, σ, by omega, hdyn, h0, hlast⟩

end Main

end Roommates.Convergence.K1ShortPath
