import Convergence.TargetUpper
import Convergence.TargetLowerMore

/-!
# Exact worst-case length (3 / 2) * n - 4 from a submatching of a 1-stable matching (even n ≥ 12 and n = 4)

## What is known
- `Convergence.NearestStable`: on each finite simple graph that has a `1`-stable matching,
  some `1`-stable matching is reached from each acceptable matching in at most
  `Fintype.card α` moves.
- `Convergence.BipartiteK1Target` (`kReachable_iff_dReach_of_submatching_kStable`,
  `kReachable_short_of_submatching_kStable`): from a submatching `μ₀` of a `1`-stable matching
  `μ₁`, a `1`-stable matching `μ` is reached iff the `dReach` condition holds, in quadratically
  many moves.
- `Convergence.TargetLinearCore`
  (`Roommates.Convergence.TargetLinear.kReachable_linear_of_submatching_kStable`): upper bound
  of `2 * Fintype.card α` moves from a submatching `μ₀` of a `1`-stable matching `μ₁` to a
  reachable `1`-stable matching `μ`.
- `Convergence.TargetUpper` of this library
  (`Roommates.Convergence.TargetUpper.kReachable_three_halves_minus_four_of_submatching_kStable`):
  upper bound `2 * h' + 8 ≤ 3 * Fintype.card α` for `4 ≤ Fintype.card α` (also for `μ₁ ≠ μ`
  in `kReachable_three_halves_minus_four_of_submatching_kStable_ne`, and
  `h' ≤ 3 * Fintype.card α / 2` unconditionally in
  `kReachable_three_halves_of_submatching_kStable`).
- `Convergence.TargetLower` (`exists_two_colored_target_lower_bound`): a 2-colored family on
  `n = 2 * r + 4 ≥ 8` agents needing `3 * r + 1` moves, giving `(3 / 2) * n - 5` at `n = 8`
  and `n = 10` (one below `3 * n / 2 - 4`).
- `Convergence.TargetLowerMore` (`target_lower_more_family`,
  `exists_two_colored_target_lower_more`): a 2-colored family on `n = 2 * r + 8 ≥ 12` agents
  needing `3 * r + 8` moves (`3 * n / 2 - 4`).

## What is in Lean
- `leastMoves` and `leastMoves_spec`: the least length of a `1`-blocking dynamics from `μ₀`
  to `μ` (returning `0` if no dynamics exists), attained whenever a dynamics exists.
- `upper_bound_of_even` (for all `r : ℕ`), `lower_bound_of_even` (for `r ≥ 2`), and
  `exact_worst_case_of_even` (for `r ≥ 2`): every instance on `2 * r + 8` agents starting
  from a submatching of a `1`-stable matching reaches any reachable `1`-stable target in at
  most `3 * r + 8` moves, and for every `r ≥ 2` a 2-colored instance on `Fin (2 * r + 8)`
  reaches its target and requires at least `3 * r + 8` moves.
- `leastMoves_le_of_even` (for all `r : ℕ`), `leastMoves_targetLowerMore` (for `r ≥ 2`), and
  `exact_leastMoves_of_even` (for `r ≥ 2`): the same upper bound `≤ 3 * r + 8` and equality
  `= 3 * r + 8` expressed with `leastMoves`.
- `exact_worst_case_four`: at `4` agents every instance starting from a submatching of a
  `1`-stable matching reaches any reachable `1`-stable target in at most `2` moves
  (`leastMoves ≤ 2`), and a 2-colored instance on `Fin 4` reaches a distinct `1`-stable target
  from a submatching with every dynamics having length at least `2` and `leastMoves = 2`.

## What is not in Lean
- Whether the bound `2 * h' + 8 ≤ 3 * n` is met for odd `n ≥ 5` or for `n ∈ {6, 8, 10}` is
  not known here (not in Lean; `Convergence.TargetLower` gives `(3 / 2) * n - 5` at `n = 8`
  and `n = 10`, one below the bound; for `n < 4`, `Convergence.TargetUpper` of this library
  proves `h' ≤ 3 * n / 2` unconditionally).
- Starting matchings that are not submatchings of a `1`-stable matching, complete preference
  lists, weak preferences (ties), and thresholds `k ≥ 2`.

## Limits
- Applies to finite simple graphs with strict acceptable preference lists (`GraphProfile G`)
  and `1`-blocking dynamics (`k = 1`), from a submatching `μ₀` of a `1`-stable matching `μ₁`
  to a reachable `1`-stable matching `μ`.
-/

namespace Roommates.Convergence.TargetExact

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target

universe u

/-- The least length of a `1`-blocking dynamics from `μ₀` to `μ` (or `0` if none exists). -/
noncomputable def leastMoves {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (μ₀ μ : Matching α) : ℕ :=
  sInf { h : ℕ | ∃ σ : Fin (h + 1) → Matching α,
    IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ }

/-- Whenever a `1`-blocking dynamics from `μ₀` to `μ` exists, some dynamics attains length
`leastMoves G rank μ₀ μ`, and every dynamics from `μ₀` to `μ` has length at least
`leastMoves G rank μ₀ μ`. -/
theorem leastMoves_spec {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) {μ₀ μ : Matching α}
    (hex : ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ) :
    (∃ σ : Fin (leastMoves G rank μ₀ μ + 1) → Matching α,
      IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last (leastMoves G rank μ₀ μ)) = μ) ∧
    (∀ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsKDynamics G rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ →
      leastMoves G rank μ₀ μ ≤ h) := by
  exact ⟨Nat.sInf_mem hex, fun h σ hdyn h0 hlast => Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩⟩

private theorem leastMoves_eq_of_bounds {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {μ₀ μ : Matching α} {k : ℕ}
    (hreach : KReachableIn G rank 1 k μ₀ μ)
    (hlb : ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsKDynamics G rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → k ≤ h) :
    leastMoves G rank μ₀ μ = k :=
  le_antisymm (Nat.sInf_le hreach)
    (le_csInf ⟨k, hreach⟩ fun h ⟨τ, hτ, hτ0, hτl⟩ => hlb h τ hτ hτ0 hτl)

/-- Every instance on `2 * r + 8` agents starting from a submatching `μ₀` of a `1`-stable
matching `μ₁` reaches any reachable `1`-stable target `μ` in at most `3 * r + 8` moves. -/
theorem upper_bound_of_even {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α} {r : ℕ} (hcard : Fintype.card α = 2 * r + 8)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * r + 8 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
    TargetUpper.kReachable_three_halves_minus_four_of_submatching_kStable
      G p hstab₁ hstab hsub hreach (by omega)
  exact ⟨h', σ, by omega, hdyn, h0, hlast⟩

/-- For every `r ≥ 2`, there is a 2-colored instance on `Fin (2 * r + 8)` with `1`-stable
matchings `μ₁`, `μ` and a submatching `μ₀` of `μ₁` such that `μ` is reachable from `μ₀`
and every `1`-blocking dynamics from `μ₀` to `μ` has length at least `3 * r + 8`. -/
theorem lower_bound_of_even {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h) := by
  obtain ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub, _, ⟨σ, hdyn, h0, hlast⟩, hlb⟩ :=
    TargetLowerMore.exists_two_colored_target_lower_more hr
  exact ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub,
    kReachable_of_kReachableIn ⟨σ, hdyn, h0, hlast⟩, hlb⟩

/-- For every `r ≥ 2`, the worst-case least number of `1`-blocking moves on `2 * r + 8` agents
from a submatching of a `1`-stable matching to a reachable `1`-stable target is `3 * r + 8`:
every instance reaches its target in at most `3 * r + 8` moves, and a 2-colored instance on
`Fin (2 * r + 8)` reaches its target and requires at least `3 * r + 8` moves. -/
theorem exact_worst_case_of_even {r : ℕ} (hr : 2 ≤ r) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 2 * r + 8 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 3 * r + 8 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
    (∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h)) :=
  ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach =>
    upper_bound_of_even G p hcard hstab₁ hstab hsub hreach, lower_bound_of_even hr⟩

/-- On `2 * r + 8` agents, `leastMoves` from a submatching `μ₀` of a `1`-stable matching `μ₁`
to a reachable `1`-stable target `μ` is at most `3 * r + 8`. -/
theorem leastMoves_le_of_even {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α} {r : ℕ} (hcard : Fintype.card α = 2 * r + 8)
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ) :
    leastMoves G p.rank μ₀ μ ≤ 3 * r + 8 := by
  obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
    upper_bound_of_even G p hcard hstab₁ hstab hsub hreach
  exact le_trans (Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩) hb

/-- For every `r ≥ 2`, in the family of `Convergence.TargetLowerMore`, the least number of
moves from `mu0 r hr` to `mu r hr` equals `3 * r + 8`. -/
theorem leastMoves_targetLowerMore {r : ℕ} (hr : 2 ≤ r) :
    leastMoves (TargetLowerMore.G r hr) (TargetLowerMore.profile r hr).rank
      (TargetLowerMore.mu0 r hr) (TargetLowerMore.mu r hr) = 3 * r + 8 :=
  leastMoves_eq_of_bounds (TargetLowerMore.mu0_to_mu_exact hr)
    (fun _ σ hdyn h0 hlast => TargetLowerMore.lower_bound_of_dynamics hr σ hdyn h0 hlast)

/-- For every `r ≥ 2`, `leastMoves` from a submatching of a `1`-stable matching to a reachable
`1`-stable target on `2 * r + 8` agents is at most `3 * r + 8`, and equals `3 * r + 8` on a
2-colored instance on `Fin (2 * r + 8)`. -/
theorem exact_leastMoves_of_even {r : ℕ} (hr : 2 ≤ r) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 2 * r + 8 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      leastMoves G p.rank μ₀ μ ≤ 3 * r + 8) ∧
    (∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      leastMoves G p.rank μ₀ μ = 3 * r + 8) := by
  refine ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach =>
    leastMoves_le_of_even G p hcard hstab₁ hstab hsub hreach, ?_⟩
  obtain ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub, _, hreach, hlb⟩ :=
    TargetLowerMore.exists_two_colored_target_lower_more hr
  exact ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub,
    kReachable_of_kReachableIn hreach, leastMoves_eq_of_bounds hreach hlb⟩

private def col4 (x : Fin 4) : Bool := decide (2 ≤ x.val)

private def G4 : SimpleGraph (Fin 4) :=
  ⟨fun u v => col4 u ≠ col4 v, fun _ _ h => h.symm, fun _ h => h rfl⟩

private instance : DecidableRel G4.Adj :=
  fun u v => inferInstanceAs (Decidable (col4 u ≠ col4 v))

private def rank4 : Fin 4 → Fin 4 → ℕ
  | 0, 2 | 1, 3 | 2, 1 | 3, 0 => 1
  | 0, 3 | 1, 2 | 2, 0 | 3, 1 => 2
  | _, _ => 3

private def p4 : GraphProfile G4 :=
  GraphProfile.ofSurj rank4 (by decide) (by decide) (by decide) (by decide)
    (fun i r h1 h2 => by
      have hi : rank4 i i = 3 := by fin_cases i <;> rfl
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> (fin_cases i <;> decide))

private def mu1_4 : Matching (Fin 4) :=
  ⟨Function.Involutive.toPerm (fun x => ⟨(x.val + 2) % 4, by omega⟩) (by intro x; fin_cases x <;> rfl),
    by intro x; fin_cases x <;> rfl⟩

private def mu_4 : Matching (Fin 4) :=
  ⟨Function.Involutive.toPerm (fun x => ⟨3 - x.val, by omega⟩) (by intro x; fin_cases x <;> rfl),
    by intro x; fin_cases x <;> rfl⟩

/-- At `4` agents the bound `2 * h' + 8 ≤ 3 * n` gives `2` moves, and this bound is met on a
2-colored instance on `Fin 4`: every 4-agent instance reaches any reachable `1`-stable target
from a submatching of a `1`-stable matching in at most `2` moves (`leastMoves ≤ 2`), and a
2-colored instance on `Fin 4` reaches a distinct `1`-stable target from a submatching with
every dynamics having length at least `2` and `leastMoves = 2`. -/
theorem exact_worst_case_four :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 4 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 2 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ 2) ∧
    (∃ (G : SimpleGraph (Fin 4)) (inst : DecidableRel G.Adj)
      (c : Fin 4 → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin 4)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧ μ₁ ≠ μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 4)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 2) := by
  refine ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach => ?_, ?_⟩
  · obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
      TargetUpper.kReachable_three_halves_minus_four_of_submatching_kStable
        G p hstab₁ hstab hsub hreach (by omega)
    exact ⟨⟨h', σ, by omega, hdyn, h0, hlast⟩,
      le_trans (Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩) (by omega)⟩
  · have hstab₁ : IsKStable G4 p4.rank 1 mu1_4 := by
      refine ⟨fun x => Or.inr (by fin_cases x <;> decide), fun i j ⟨hadj, _, hi, hj⟩ => ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [G4, col4, p4, rank4, mu1_4]
    have hstab : IsKStable G4 p4.rank 1 mu_4 := by
      refine ⟨fun x => Or.inr (by fin_cases x <;> decide), fun i j ⟨hadj, _, hi, hj⟩ => ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [G4, col4, p4, rank4, mu_4]
    have hne : mu1_4 ≠ mu_4 := fun h =>
      absurd (congrArg (fun m : Matching (Fin 4) => m.val 0) h) (by decide)
    have hsub : IsSubmatching (emptyMatching (Fin 4)) mu1_4 := fun _ hu => absurd rfl hu
    have hb1 : IsKBlockingPair G4 p4.rank 1 (emptyMatching (Fin 4)) 0 3 :=
      ⟨by decide, by decide, by decide, by decide⟩
    let μmid := blockingMove (emptyMatching (Fin 4)) (G4.ne_of_adj hb1.1) hb1.2.1
    have hstep1 : KBlockingStep G4 p4.rank 1 (emptyMatching (Fin 4)) μmid :=
      ⟨fun _ => Or.inl rfl, 0, 3, hb1, rfl⟩
    have hmid1 : μmid.val 1 = 1 := by simp [μmid, blockingMove, blockingMoveFun, emptyMatching]
    have hmid2 : μmid.val 2 = 2 := by simp [μmid, blockingMove, blockingMoveFun, emptyMatching]
    have hb2 : IsKBlockingPair G4 p4.rank 1 μmid 1 2 :=
      ⟨by decide, by rw [hmid1]; decide, by rw [hmid1]; decide, by rw [hmid2]; decide⟩
    have hstep2 : KBlockingStep G4 p4.rank 1 μmid mu_4 := by
      refine ⟨hstep1.isAcceptable_right, 1, 2, hb2, ?_⟩
      ext x; fin_cases x <;> simp [μmid, mu_4, blockingMove, blockingMoveFun, emptyMatching]
    have hreach2 : KReachableIn G4 p4.rank 1 2 (emptyMatching (Fin 4)) mu_4 :=
      kReachableIn_head hstep1 (kReachableIn_single hstep2)
    have hlb : ∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 4)),
        IsKDynamics G4 p4.rank 1 σ → σ 0 = emptyMatching (Fin 4) →
        σ (Fin.last h) = mu_4 → 2 ≤ h := by
      intro h σ hdyn h0 hlast
      by_contra hlt
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
      · have heq : emptyMatching (Fin 4) = mu_4 := by rw [← h0, ← hlast]; rfl
        exact absurd (congrArg (fun m : Matching (Fin 4) => m.val 0) heq) (by decide)
      · have hstep : KBlockingStep G4 p4.rank 1 (emptyMatching (Fin 4)) mu_4 := by
          have hs := hdyn.2 ⟨0, by omega⟩
          rwa [show (⟨0, by omega⟩ : Fin 1).castSucc = 0 from rfl,
            show (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 from rfl, h0, hlast] at hs
        rcases hstep with ⟨_, i, j, hb, hmu⟩
        obtain ⟨x, hxi, hxj⟩ : ∃ x : Fin 4, x ≠ i ∧ x ≠ j := by
          fin_cases i <;> fin_cases j <;> decide
        have hx : mu_4.val x = x := by
          rw [hmu]
          exact blockingMove_apply_other (emptyMatching (Fin 4)) (G4.ne_of_adj hb.1) hb.2.1
            hxi hxj hxi hxj
        exact (by fin_cases x <;> decide : mu_4.val x ≠ x) hx
    exact ⟨G4, inferInstance, col4, p4, mu1_4, mu_4, emptyMatching (Fin 4),
      fun _ _ h => h, hstab₁, hstab, hne, hsub, kReachable_of_kReachableIn hreach2,
      hlb, leastMoves_eq_of_bounds hreach2 hlb⟩
end Roommates.Convergence.TargetExact
