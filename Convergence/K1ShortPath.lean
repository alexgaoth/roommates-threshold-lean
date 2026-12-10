import Convergence.K1ShortPathNF
import Convergence.K1ShortPathDeg2LStep

/-!
# Locked-set reachability characterization, fixed-point test, and linear step bound for one-sided degree-at-most-2 bipartite graphs

Main results in this module and its imports:
1. `kReachable_iff_no_locked_of_degL_le_two`: on any finite bipartite graph `G` with proper
   2-coloring `c : α → Bool` and one-sided degree bound `∀ u, c u = true → G.degree u ≤ 2`,
   for any `GraphProfile G`, any acceptable start `μ₀`, and any `1`-stable target `μ`,
   `KReachable G p.rank 1 μ₀ μ ↔ ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W`.
2. `kReachable_linear_of_degL_le_two`: whenever `KReachable G p.rank 1 μ₀ μ` holds under the same
   hypotheses, there is a `1`-blocking dynamics from `μ₀` to `μ` of length at most
   `2 * nL c + Fintype.card α / 2`, proved by strict decrease of `sumR` together with
   `sumR_le_two_mul_nL` and `acyclic_unraveling`. As corollaries, `kReachable_short_of_degL_le_two`
   (at most `2 * nL c ^ 2 + 3 * nL c + Fintype.card α / 2`) and
   `kReachable_quadratic_of_degL_le_two` (at most `2 * Fintype.card α ^ 2 + 4 * Fintype.card α`)
   follow directly.
3. `k1_normal_form` (re-exported from `Convergence.K1ShortPathNF`, independent of the degree-2
   proofs here): on any finite graph `G` and for any acceptable start `μ₀` and acceptable target
   `μ`, every `1`-blocking dynamics of length `L` rewrites into a two-phase dynamics of length
   `h₁ + h₂ ≤ L` whose Phase 1 uses no two-single moves and whose Phase 2 uses only two-single
   moves.
4. Fixed-point locked-set test (`IsPreLocked`, `lockStep`, `lockedCore`,
   `exists_round_le_card_lockStep`, `lockedCore_isFixedPoint`, `lockStep_iterate_eq_lockedCore`,
   `isPreLocked_lockedCore`, `subset_lockedCore_of_isPreLocked`, `exists_isLocked_iff_lockedCore`,
   `kReachable_iff_lockedCore_of_degL_le_two`, and `decidable_lockedCore_agree`): on every finite
   graph, iterating `lockStep` at most `Fintype.card α` rounds from `Finset.univ` reaches the
   greatest pre-locked set `lockedCore G c p M`, and a locked set exists if and only if `M` and
   `μ` disagree on `lockedCore G c p M`; under the one-sided degree-at-most-2 bipartite
   hypotheses, `KReachable G p.rank 1 μ₀ μ ↔ ∀ w ∈ lockedCore G c p μ₀, μ₀.val w = μ.val w`, with
   a computable `Decidable` instance.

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

Fixed-point test note:
- Clauses (1), (3), and (4) of `IsLocked` do not depend on `μ` and are closed under union.
  The computable pruning operator `lockStep` and greatest fixed point `lockedCore` formalize this
  test in Lean with the round bound `≤ Fintype.card α` (`exists_round_le_card_lockStep`) and the
  computable `Decidable` instance `decidable_lockedCore_agree`; running time is not in Lean.

Limits:
- Requires `k = 1`, a bipartite graph with one side of degree at most 2, and a `1`-stable target
  `μ`. The locked-set characterization fails at one-sided degree 3 (computed, not in Lean: random
  instances have pairs that are not reached and have no locked set).
- Running time (polynomial time) of the fixed-point test is not in Lean; Lean proves only the
  round bound `≤ Fintype.card α` and provides the computable `Decidable` instance.
- The formalized length bound `2 * nL c + Fintype.card α / 2` is linear in `nL c` and `|V|`
  (with `kReachable_short_of_degL_le_two` and `kReachable_quadratic_of_degL_le_two` kept as
  corollaries). Whether `2 * nL c + Fintype.card α / 2` is the least possible bound is not in Lean
  (computed, not in Lean: tested one-sided degree-2 instances attain shortest `1`-blocking path
  length `2 * nL c - 2`).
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

private theorem kReachableIn_sumR_of_no_locked_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α} (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W) :
    ∃ h : ℕ, h ≤ sumR p c μ₀ + Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h μ₀ μ := by
  have hgen : ∀ (q : ℕ) (M : Matching α),
      sumR p c M ≤ q → IsAcceptable G M → (∀ W : Finset α, ¬ IsLocked G c p M μ W) →
      ∃ h : ℕ, h ≤ q + Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h M μ := by
    intro q
    induction q using Nat.strongRecOn with
    | ind q ih =>
      intro M hq hM hnoM
      by_cases hbw : NoBWCycle p M μ
      · rcases acyclic_unraveling p hM hstab hbw with ⟨h, hh, hreach⟩
        exact ⟨h, by omega, hreach⟩
      · rcases exists_safe_sumR_step_of_not_noBWCycle hc hdegL hM hstab hnoM hbw with
          ⟨u, v, hbp, hno', hlt⟩
        set M' := blockingMove M (G.ne_of_adj hbp.1) hbp.2.1
        have hM' : IsAcceptable G M' := blockingMove_isAcceptable hM hbp.1 hbp.2.1
        have hstep : KBlockingStep G p.rank 1 M M' := ⟨hM, u, v, hbp, rfl⟩
        rcases ih (sumR p c M') (by omega) M' le_rfl hM' hno' with ⟨h', hh', hreach'⟩
        exact ⟨h' + 1, by omega, kReachableIn_head hstep hreach'⟩
  exact hgen (sumR p c μ₀) μ₀ le_rfl hμ₀ hno

/-- If `M` has no `μ`-locked set on a bipartite graph with `deg(L) ≤ 2`, then `μ` is reachable
from `M` in at most `pot p c M + Fintype.card α / 2` steps. -/
theorem kReachableIn_of_no_locked_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hno : ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W) :
    ∃ h : ℕ, h ≤ pot p c μ₀ + Fintype.card α / 2 ∧ KReachableIn G p.rank 1 h μ₀ μ := by
  rcases kReachableIn_sumR_of_no_locked_of_degL_le_two hc hdegL hμ₀ hstab hno with ⟨h, hh, hpath⟩
  exact ⟨h, by unfold pot; omega, hpath⟩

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
    rcases kReachableIn_sumR_of_no_locked_of_degL_le_two hc hdegL hμ₀ hstab hno with ⟨_, _, hreach⟩
    exact kReachable_of_kReachableIn hreach

/-- Linear shortest-path bound on any finite bipartite graph with one-sided degree at most 2:
from any acceptable start `μ₀`, every reachable `1`-stable target `μ` is reached in at most
`2 * nL c + Fintype.card α / 2` moves. -/
theorem kReachable_linear_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α} (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ h : ℕ, h ≤ 2 * nL c + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h μ₀ μ := by
  have hno : ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W :=
    (kReachable_iff_no_locked_of_degL_le_two hc hdegL hμ₀ hstab).mp hreach
  rcases kReachableIn_sumR_of_no_locked_of_degL_le_two hc hdegL hμ₀ hstab hno with ⟨h, hh, hpath⟩
  have hsum := sumR_le_two_mul_nL hc hdegL p hμ₀
  exact ⟨h, by omega, hpath⟩

/-- Shortest-path upper bound in terms of `nL c` and `Fintype.card α` on any finite bipartite
graph with one-sided degree at most 2 (corollary of `kReachable_linear_of_degL_le_two`). -/
theorem kReachable_short_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ h : ℕ, h ≤ 2 * nL c * nL c + 3 * nL c + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h μ₀ μ := by
  rcases kReachable_linear_of_degL_le_two hc hdegL hμ₀ hstab hreach with ⟨h, hh, hpath⟩
  exact ⟨h, by omega, hpath⟩

/-- Quadratic shortest-path bound (`h ≤ 2 * |V|^2 + 4 * |V|`) in explicit `IsKDynamics` form
for every reachable `1`-stable target on any finite bipartite graph with one-sided degree at
most 2 (corollary of `kReachable_linear_of_degL_le_two`). -/
theorem kReachable_quadratic_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 2 * Fintype.card α ^ 2 + 4 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ := by
  rcases kReachable_linear_of_degL_le_two hc hdegL hμ₀ hstab hreach with ⟨h, hh, ⟨σ, hdyn, h0, hlast⟩⟩
  have hnL : nL c ≤ Fintype.card α := Finset.card_le_univ _
  exact ⟨h, σ, by omega, hdyn, h0, hlast⟩

end Main

section FixedPoint

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Clauses (1), (3), and (4) of `IsLocked` (the target-independent part). -/
def IsPreLocked (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (M : Matching α) (W : Finset α) : Prop :=
  (∀ w ∈ W, c w = false ∧ M.val w ≠ w) ∧
  (∀ w ∈ W, ∀ u, G.Adj w u → p.rank w u < p.rank w (M.val w) → M.val u ≠ u ∧ M.val u ∈ W) ∧
  (∀ w ∈ W, ∀ w', G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
      w' ∈ W ∧ p.rank w' (M.val w') < p.rank w' (M.val w))

/-- One computable pruning round retaining vertices of `W` that satisfy clauses (1), (3), (4). -/
def lockStep (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (M : Matching α) (W : Finset α) : Finset α :=
  W.filter fun w =>
    c w = false ∧
    M.val w ≠ w ∧
    (∀ u : α, G.Adj w u → p.rank w u < p.rank w (M.val w) → M.val u ≠ u ∧ M.val u ∈ W) ∧
    (∀ w' : α, G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
        w' ∈ W ∧ p.rank w' (M.val w') < p.rank w' (M.val w))

/-- Computable greatest fixed point of `lockStep`, obtained by `Fintype.card α` pruning rounds. -/
def lockedCore (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (M : Matching α) : Finset α :=
  (lockStep G c p M)^[Fintype.card α] Finset.univ

/-- Computable decision instance for agreement of `μ₀` and `μ` on `lockedCore`. -/
instance decidable_lockedCore_agree (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ₀ μ : Matching α) :
    Decidable (∀ w ∈ lockedCore G c p μ₀, μ₀.val w = μ.val w) :=
  Finset.decidableDforallFinset

private theorem lockStep_subset (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) (W : Finset α) :
    lockStep G c p M W ⊆ W :=
  Finset.filter_subset _ W

private theorem lockStep_mono (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) {W₁ W₂ : Finset α}
    (hsub : W₁ ⊆ W₂) :
    lockStep G c p M W₁ ⊆ lockStep G c p M W₂ := by
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hw₁, hcw, hMw, h3, h4⟩
  refine Finset.mem_filter.mpr ⟨hsub hw₁, hcw, hMw, ?_, ?_⟩
  · intro u hadj hr
    have ⟨hMu, hmem⟩ := h3 u hadj hr
    exact ⟨hMu, hsub hmem⟩
  · intro w' hadj hr
    have ⟨hmem, hr'⟩ := h4 w' hadj hr
    exact ⟨hsub hmem, hr'⟩

private theorem lockStep_eq_self_iff (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) (W : Finset α) :
    lockStep G c p M W = W ↔ IsPreLocked G c p M W := by
  constructor
  · intro heq
    have hmem : ∀ w ∈ W, w ∈ lockStep G c p M W := fun w hw => heq.symm ▸ hw
    refine ⟨fun w hw => ?_, fun w hw u hadj hr => ?_, fun w hw w' hadj hr => ?_⟩
    · rcases Finset.mem_filter.mp (hmem w hw) with ⟨_, hcw, hMw, _, _⟩
      exact ⟨hcw, hMw⟩
    · rcases Finset.mem_filter.mp (hmem w hw) with ⟨_, _, _, h3, _⟩
      exact h3 u hadj hr
    · rcases Finset.mem_filter.mp (hmem w hw) with ⟨_, _, _, _, h4⟩
      exact h4 w' hadj hr
  · rintro ⟨h1, h3, h4⟩
    apply Finset.Subset.antisymm (lockStep_subset G c p M W)
    intro w hw
    exact Finset.mem_filter.mpr ⟨hw, (h1 w hw).1, (h1 w hw).2, h3 w hw, h4 w hw⟩

private theorem lockStep_iterate_fixed (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) {W : Finset α}
    (hfix : lockStep G c p M W = W) (m : ℕ) :
    (lockStep G c p M)^[m] W = W := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Iterating `lockStep` from `Finset.univ` reaches a fixed point equal to `lockedCore` in at most
`Fintype.card α` rounds. -/
theorem exists_round_le_card_lockStep (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) :
    ∃ r ≤ Fintype.card α,
      (lockStep G c p M)^[r] Finset.univ = lockedCore G c p M ∧
      lockStep G c p M ((lockStep G c p M)^[r] Finset.univ) =
        (lockStep G c p M)^[r] Finset.univ := by
  let f := lockStep G c p M
  have hex : ∃ r ≤ Fintype.card α, f (f^[r] Finset.univ) = f^[r] Finset.univ := by
    by_contra hno
    push_neg at hno
    have hdrop : ∀ m ≤ Fintype.card α + 1, (f^[m] Finset.univ).card + m ≤ Fintype.card α := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        have hsub : f (f^[m] Finset.univ) ⊆ f^[m] Finset.univ := lockStep_subset G c p M _
        have hne : f (f^[m] Finset.univ) ≠ f^[m] Finset.univ := hno m (by omega)
        have hlt : (f (f^[m] Finset.univ)).card < (f^[m] Finset.univ).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        rw [Function.iterate_succ_apply']
        omega
    have := hdrop (Fintype.card α + 1) le_rfl
    omega
  rcases hex with ⟨r, hr, hfix⟩
  refine ⟨r, hr, ?_, hfix⟩
  unfold lockedCore
  have hadd : (Fintype.card α - r) + r = Fintype.card α := Nat.sub_add_cancel hr
  rw [← hadd, Function.iterate_add_apply]
  exact (lockStep_iterate_fixed G c p M hfix (Fintype.card α - r)).symm

/-- `lockedCore G c p M` is a fixed point of `lockStep G c p M`. -/
theorem lockedCore_isFixedPoint (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) :
    lockStep G c p M (lockedCore G c p M) = lockedCore G c p M := by
  rcases exists_round_le_card_lockStep G c p M with ⟨r, _, hreq, hfix⟩
  rw [← hreq]
  exact hfix

/-- Iterating `lockStep` at least `Fintype.card α` times from `Finset.univ` yields `lockedCore`. -/
theorem lockStep_iterate_eq_lockedCore (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) {k : ℕ}
    (hk : Fintype.card α ≤ k) :
    (lockStep G c p M)^[k] Finset.univ = lockedCore G c p M := by
  have hadd : (k - Fintype.card α) + Fintype.card α = k := Nat.sub_add_cancel hk
  rw [← hadd, Function.iterate_add_apply]
  exact lockStep_iterate_fixed G c p M (lockedCore_isFixedPoint G c p M) (k - Fintype.card α)

/-- `lockedCore G c p M` satisfies clauses (1), (3), and (4) of `IsLocked`. -/
theorem isPreLocked_lockedCore (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) :
    IsPreLocked G c p M (lockedCore G c p M) :=
  (lockStep_eq_self_iff G c p M _).mp (lockedCore_isFixedPoint G c p M)

/-- Every set satisfying clauses (1), (3), and (4) of `IsLocked` is contained in `lockedCore`. -/
theorem subset_lockedCore_of_isPreLocked (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M : Matching α) {W : Finset α}
    (hW : IsPreLocked G c p M W) :
    W ⊆ lockedCore G c p M := by
  have hfix : lockStep G c p M W = W := (lockStep_eq_self_iff G c p M W).mpr hW
  have hiter : ∀ k : ℕ, W ⊆ (lockStep G c p M)^[k] Finset.univ := by
    intro k
    induction k with
    | zero => exact Finset.subset_univ W
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix]
      exact lockStep_mono G c p M ih
  exact hiter (Fintype.card α)

/-- On every finite graph (no 2-coloring or degree assumption), a locked set exists if and only if
`M` and `μ` disagree on some vertex of `lockedCore G c p M`. -/
theorem exists_isLocked_iff_lockedCore (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (M μ : Matching α) :
    (∃ W : Finset α, IsLocked G c p M μ W) ↔
      ∃ w ∈ lockedCore G c p M, M.val w ≠ μ.val w := by
  constructor
  · rintro ⟨W, h1, ⟨w, hwW, hne⟩, h3, h4⟩
    have hsub : W ⊆ lockedCore G c p M :=
      subset_lockedCore_of_isPreLocked G c p M ⟨h1, h3, h4⟩
    exact ⟨w, hsub hwW, hne⟩
  · rintro ⟨w, hwC, hne⟩
    have ⟨h1, h3, h4⟩ := isPreLocked_lockedCore G c p M
    exact ⟨lockedCore G c p M, h1, ⟨w, hwC, hne⟩, h3, h4⟩

/-- Computable reachability test on one-sided degree-at-most-2 bipartite graphs: for any
acceptable start `μ₀` and any `1`-stable target `μ`, `μ` is `1`-reachable from `μ₀` if and only
if `μ₀` and `μ` agree on `lockedCore G c p μ₀`. -/
theorem kReachable_iff_lockedCore_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ) :
    KReachable G p.rank 1 μ₀ μ ↔ ∀ w ∈ lockedCore G c p μ₀, μ₀.val w = μ.val w := by
  rw [kReachable_iff_no_locked_of_degL_le_two hc hdegL hμ₀ hstab]
  constructor
  · intro hno w hw
    by_contra hne
    have ⟨W, hW⟩ := (exists_isLocked_iff_lockedCore G c p μ₀ μ).mpr ⟨w, hw, hne⟩
    exact hno W hW
  · intro hag W hW
    have ⟨w, hw, hne⟩ := (exists_isLocked_iff_lockedCore G c p μ₀ μ).mp ⟨W, hW⟩
    exact hne (hag w hw)

end FixedPoint

end Roommates.Convergence.K1ShortPath
