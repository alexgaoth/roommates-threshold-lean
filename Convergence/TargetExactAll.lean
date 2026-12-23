import Convergence.TargetUpperMatched
import Convergence.TargetExact
import Convergence.TargetLower
import Convergence.TargetLowerMore

/-!
# Exact worst-case length to a target 1-stable matching from a submatching for every n ≥ 4

## What is known
- Papers bound the length of a blocking-pair path to some stable matching (`O(n^2)` in
  two-sided marriage: V. K. Garg and C. Hu, `arXiv:2007.07121`; see `Convergence.TargetUpper` for
  further references) and study whether a given stable matching is reached (M. Hoefer and
  L. Wagner, `arXiv:1409.4304`). No statement of the worst-case least number of `1`-blocking
  moves to a given reachable `1`-stable matching from a submatching of a `1`-stable matching
  was found in the searches made for this file (not in Lean).
- `Convergence.NearestStable`: on each finite simple graph that has a `1`-stable matching, some
  `1`-stable matching is reached from each acceptable matching in at most `Fintype.card α` moves.
- `Convergence.BipartiteK1Target`: from a submatching `μ₀` of a `1`-stable matching `μ₁`, a
  `1`-stable matching `μ` is reached iff the `dReach` condition holds.
- `Convergence.TargetLinearCore`: upper bound of `2 * Fintype.card α` moves.
- `Convergence.TargetUpper`: upper bound `2 * h' + 8 ≤ 3 * Fintype.card α` for `4 ≤ Fintype.card α`.
- `Convergence.TargetUpperMatched` of this library: upper bound `2 * h' + 8 ≤ 3 * (matchedVerts μ₁).card` (even),
  giving `h' ≤ 3 * (n / 2) - 4` for all `n ≥ 4` (even and odd) and `h' ≤ 3 * (n / 2) - 5` for
  all `6 ≤ n ≤ 11`.
- `Convergence.TargetLower`: 2-colored family on `2 * r + 4 ≥ 8` agents requiring `3 * r + 1`
  moves (`7` at `n = 8` and `10` at `n = 10`).
- `Convergence.TargetLowerMore`: 2-colored family on `2 * r + 8 ≥ 12` agents requiring `3 * r + 8`
  moves.
- `Convergence.TargetExact`: exact worst-case `3 * r + 8` for even `2 * r + 8 ≥ 12` and `2` for
  `n = 4`.

## What is in Lean
- `addIsolatedGraph`, `addIsolatedProfile`, `addIsolatedMatching`, `addIsolated_invariance`:
  adding one agent with no neighbour preserves `1`-stability, `IsSubmatching`, existence of a
  `1`-blocking dynamics of each length `h`, `KReachable`, and `TargetExact.leastMoves`.
- `lower_bound_of_odd_ge_thirteen`: 2-colored instances on `Fin (2 * r + 9)` (`r ≥ 2`) with
  `leastMoves = 3 * r + 8`.
- `exact_worst_case_ge_twelve`: for every `n ≥ 12` (even and odd), the worst-case least number
  of moves is `3 * (n / 2) - 4`.
- `exact_worst_case_four_five`: for `n = 4` and `n = 5`, the worst-case least number of moves
  is `2`.
- `graph6`, `rank6`, `profile6`, `mu1_6`, `mu0_6`, `mu_6`: 2-colored 6-agent witness with
  `leastMoves = 4`.
- `exact_worst_case_six_to_eleven`: for every `6 ≤ n ≤ 11`, the worst-case least number of moves
  is `3 * (n / 2) - 5`.
- `exactBound` and `exact_worst_case_all`: unified statement for every `n ≥ 4`.

## What is not in Lean
- Starting matchings that are not submatchings of a `1`-stable matching, lower bounds for
  complete preference lists (the upper bounds include complete lists as `G = ⊤`), weak
  preferences (ties), thresholds `k ≥ 2`, and `n < 4` (computed worst case `1` for `n = 2, 3`,
  not in Lean; `exactBound n = 0` for `n < 4` by natural subtraction).

## Limits
- Applies to finite simple graphs with strict acceptable preference lists (`GraphProfile G`,
  which includes complete preference lists as the case `G = ⊤`) and `1`-blocking dynamics
  (`k = 1`), from a submatching `μ₀` of a `1`-stable matching `μ₁` to a reachable `1`-stable
  matching `μ`.
-/

namespace Roommates.Convergence.TargetExactAll

open Roommates Roommates.Convergence Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.TargetExact

universe u

/-- Graph obtained from `G` on `α` by adding one isolated vertex `none : Option α`. -/
def addIsolatedGraph {α : Type*} (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj x y := match x, y with
    | some u, some v => G.Adj u v
    | _, _ => False
  symm x y h := by cases x <;> cases y <;> first | exact False.elim h | exact G.symm h
  loopless x h := by cases x with | none => exact h | some u => exact G.loopless u h

/-- Decidable adjacency on `addIsolatedGraph G`. -/
instance instDecidableRelAddIsolatedGraph {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj] :
    DecidableRel (addIsolatedGraph G).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [addIsolatedGraph] <;> infer_instance

/-- Strict preference profile on `addIsolatedGraph G` extending `p`, with `none` having degree 0. -/
def addIsolatedProfile {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    GraphProfile (addIsolatedGraph G) :=
  GraphProfile.ofSurj
    (fun x y => match x, y with
      | some u, some v => p.rank u v
      | none, none => 1
      | _, _ => 0)
    (fun x => by cases x with | none => exact le_refl 1 | some u => dsimp only; rw [p.rank_self u]; omega)
    (fun x y h => by cases x <;> cases y <;> first | exact False.elim h | exact p.rank_pos _ _ h)
    (fun x y h => by cases x <;> cases y <;> first | exact False.elim h | exact p.rank_lt_self h)
    (fun x y z hy hz heq => by
      cases x <;> cases y <;> cases z <;>
        first | exact False.elim hy | exact False.elim hz | exact congrArg some (p.rank_inj _ _ _ hy hz heq))
    (fun x r h1 hlt => by
      cases x with
      | none => dsimp only at hlt; omega
      | some u =>
        dsimp only at hlt
        rw [p.rank_self u] at hlt
        obtain ⟨v, hv, hvr⟩ := p.exists_rank_eq u h1 (by omega)
        exact ⟨some v, hv, hvr⟩)

/-- Matching on `Option α` extending `M` by leaving the isolated vertex `none` unmatched. -/
def addIsolatedMatching {α : Type*} (M : Matching α) : Matching (Option α) :=
  ⟨Equiv.optionCongr M.val, fun x => by cases x with | none => rfl | some u => exact congrArg some (M.2 u)⟩

/-- Exact worst-case least number of `1`-blocking moves on `n ≥ 4` agents:
`3 * (n / 2) - 5` for `6 ≤ n ≤ 11`, and `3 * (n / 2) - 4` for `n ∈ {4, 5}` and `n ≥ 12`
(for `n < 4`, natural subtraction returns `0`; `exact_worst_case_all` applies for `n ≥ 4`). -/
def exactBound (n : ℕ) : ℕ :=
  if 6 ≤ n ∧ n ≤ 11 then 3 * (n / 2) - 5 else 3 * (n / 2) - 4

private theorem addIsolated_apply_none {α : Type*} {G : SimpleGraph α}
    {M : Matching (Option α)} (hM : IsAcceptable (addIsolatedGraph G) M) :
    M.val none = none := by
  rcases hM none with h | h
  · exact h
  · exfalso; cases hm : M.val none <;> (rw [hm] at h; exact h)

private def restrictIsolatedFun {α : Type*} (M : Matching (Option α)) (u : α) : α :=
  match M.val (some u) with
  | some v => v
  | none => u

private theorem addIsolated_some_eq {α : Type*} {M : Matching (Option α)}
    (hnone : M.val none = none) (u : α) :
    M.val (some u) = some (restrictIsolatedFun M u) := by
  dsimp [restrictIsolatedFun]
  cases hm : M.val (some u) with
  | some v => rfl
  | none =>
    have h1 := congrArg M.val hm
    rw [M.2 (some u), hnone] at h1
    exact Option.noConfusion h1

private def restrictIsolatedMatching {α : Type*} {M : Matching (Option α)}
    (hnone : M.val none = none) : Matching α :=
  ⟨Function.Involutive.toPerm (restrictIsolatedFun M) (fun u => by
    have h1 := addIsolated_some_eq hnone u
    have h2 := addIsolated_some_eq hnone (restrictIsolatedFun M u)
    have h3 : some (restrictIsolatedFun M (restrictIsolatedFun M u)) = some u := by
      rw [← h2, ← h1, M.2]
    exact Option.some.inj h3),
   fun u => by
    have h1 := addIsolated_some_eq hnone u
    have h2 := addIsolated_some_eq hnone (restrictIsolatedFun M u)
    have h3 : some (restrictIsolatedFun M (restrictIsolatedFun M u)) = some u := by
      rw [← h2, ← h1, M.2]
    exact Option.some.inj h3⟩

private theorem addIsolated_restrict_eq {α : Type*} {M : Matching (Option α)}
    (hnone : M.val none = none) :
    addIsolatedMatching (restrictIsolatedMatching hnone) = M := by
  apply Subtype.ext; apply Equiv.ext; intro x
  cases x with
  | none => exact hnone.symm
  | some u => exact (addIsolated_some_eq hnone u).symm

private theorem restrict_addIsolated_eq {α : Type*} (M : Matching α) :
    restrictIsolatedMatching (M := addIsolatedMatching M) rfl = M := by
  apply Subtype.ext; apply Equiv.ext; intro u; rfl

private theorem addIsolated_isAcceptable_iff {α : Type*} {G : SimpleGraph α} (M : Matching α) :
    IsAcceptable (addIsolatedGraph G) (addIsolatedMatching M) ↔ IsAcceptable G M := by
  constructor
  · intro h u
    rcases h (some u) with h1 | h2
    · exact Or.inl (Option.some.inj h1)
    · exact Or.inr h2
  · intro h x
    cases x with
    | none => exact Or.inl rfl
    | some u =>
      rcases h u with h1 | h2
      · exact Or.inl (congrArg some h1)
      · exact Or.inr h2

private theorem addIsolated_blockingMove {α : Type*} [DecidableEq α] (M : Matching α)
    {u v : α} (huv : u ≠ v) (hne : M.val u ≠ v) :
    blockingMove (addIsolatedMatching M) (fun h => huv (Option.some.inj h))
      (fun h => hne (Option.some.inj h)) =
      addIsolatedMatching (blockingMove M huv hne) := by
  apply Subtype.ext; apply Equiv.ext; intro x
  cases x with
  | none => simp [blockingMove, blockingMoveFun, addIsolatedMatching]
  | some w =>
    change blockingMoveFun (addIsolatedMatching M) (some u) (some v) (some w) =
      some (blockingMoveFun M u v w)
    simp only [blockingMoveFun, addIsolatedMatching, Equiv.optionCongr_apply, Option.map_some]
    split_ifs <;> simp_all

private theorem addIsolated_blockingPair_iff {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) (M : Matching α) (u v : α) :
    IsKBlockingPair (addIsolatedGraph G) (addIsolatedProfile p).rank 1
      (addIsolatedMatching M) (some u) (some v) ↔
    IsKBlockingPair G p.rank 1 M u v := by
  simp only [IsKBlockingPair, addIsolatedGraph, addIsolatedProfile, GraphProfile.ofSurj_rank,
    addIsolatedMatching, Equiv.optionCongr_apply, Option.map_some]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, fun h => h2 (congrArg some h), h3, h4⟩
  · exact ⟨h1, fun h => h2 (Option.some.inj h), h3, h4⟩

private theorem addIsolated_step_fwd {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {M₁ M₂ : Matching α}
    (h : KBlockingStep G p.rank 1 M₁ M₂) :
    KBlockingStep (addIsolatedGraph G) (addIsolatedProfile p).rank 1
      (addIsolatedMatching M₁) (addIsolatedMatching M₂) := by
  rcases h with ⟨ha, u, v, hb, rfl⟩
  refine ⟨(addIsolated_isAcceptable_iff M₁).mpr ha, some u, some v,
    (addIsolated_blockingPair_iff p M₁ u v).mpr hb, ?_⟩
  exact (addIsolated_blockingMove M₁ (G.ne_of_adj hb.1) hb.2.1).symm

private theorem addIsolated_step_bwd_aux {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {M₁ : Matching α} {N₂ : Matching (Option α)}
    (h : KBlockingStep (addIsolatedGraph G) (addIsolatedProfile p).rank 1
      (addIsolatedMatching M₁) N₂) :
    ∃ (h2 : N₂.val none = none),
      KBlockingStep G p.rank 1 M₁ (restrictIsolatedMatching h2) := by
  have h2 : N₂.val none = none := addIsolated_apply_none h.isAcceptable_right
  refine ⟨h2, ?_⟩
  rcases h with ⟨ha, x, y, hb, hN2⟩
  cases x with
  | none => exact False.elim hb.1
  | some u =>
    cases y with
    | none => exact False.elim hb.1
    | some v =>
      have ha' : IsAcceptable G M₁ := (addIsolated_isAcceptable_iff _).mp ha
      have hb' : IsKBlockingPair G p.rank 1 M₁ u v := (addIsolated_blockingPair_iff p _ u v).mp hb
      refine ⟨ha', u, v, hb', ?_⟩
      have hbm := addIsolated_blockingMove M₁ (G.ne_of_adj hb'.1) hb'.2.1
      have hN2' : N₂ = addIsolatedMatching (blockingMove M₁ (G.ne_of_adj hb'.1) hb'.2.1) :=
        hN2.trans hbm
      apply Subtype.ext; apply Equiv.ext; intro w
      have hw := congrArg (fun M : Matching (Option α) => M.val (some w)) hN2'
      dsimp only at hw
      rw [addIsolated_some_eq h2 w] at hw
      exact Option.some.inj hw

private theorem addIsolated_step_bwd {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    {N₁ N₂ : Matching (Option α)}
    (h : KBlockingStep (addIsolatedGraph G) (addIsolatedProfile p).rank 1 N₁ N₂) :
    ∃ (h1 : N₁.val none = none) (h2 : N₂.val none = none),
      KBlockingStep G p.rank 1 (restrictIsolatedMatching h1) (restrictIsolatedMatching h2) := by
  have h1 : N₁.val none = none := addIsolated_apply_none h.1
  obtain ⟨h2, hstep⟩ := addIsolated_step_bwd_aux p ((addIsolated_restrict_eq h1).symm ▸ h)
  exact ⟨h1, h2, hstep⟩

/-- Adding one agent with no neighbour (`Option α`) preserves `1`-stability, `IsSubmatching`,
the existence of a `1`-blocking dynamics of any length `h`, `KReachable`, and `leastMoves`. -/
theorem addIsolated_invariance {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ μ₀ : Matching α) :
    (IsKStable (addIsolatedGraph G) (addIsolatedProfile p).rank 1 (addIsolatedMatching μ₁) ↔
      IsKStable G p.rank 1 μ₁) ∧
    (IsSubmatching (addIsolatedMatching μ₀) (addIsolatedMatching μ₁) ↔ IsSubmatching μ₀ μ₁) ∧
    (∀ h : ℕ,
      (∃ σ : Fin (h + 1) → Matching (Option α),
        IsKDynamics (addIsolatedGraph G) (addIsolatedProfile p).rank 1 σ ∧
        σ 0 = addIsolatedMatching μ₀ ∧ σ (Fin.last h) = addIsolatedMatching μ) ↔
      (∃ σ : Fin (h + 1) → Matching α,
        IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ)) ∧
    (KReachable (addIsolatedGraph G) (addIsolatedProfile p).rank 1
        (addIsolatedMatching μ₀) (addIsolatedMatching μ) ↔
      KReachable G p.rank 1 μ₀ μ) ∧
    leastMoves (addIsolatedGraph G) (addIsolatedProfile p).rank
        (addIsolatedMatching μ₀) (addIsolatedMatching μ) =
      leastMoves G p.rank μ₀ μ := by
  have hstab_iff : ∀ M : Matching α,
      IsKStable (addIsolatedGraph G) (addIsolatedProfile p).rank 1 (addIsolatedMatching M) ↔
        IsKStable G p.rank 1 M := fun M => by
    constructor
    · rintro ⟨ha, hnb⟩
      exact ⟨(addIsolated_isAcceptable_iff M).mp ha, fun u v hb =>
        hnb (some u) (some v) ((addIsolated_blockingPair_iff p M u v).mpr hb)⟩
    · rintro ⟨ha, hnb⟩
      refine ⟨(addIsolated_isAcceptable_iff M).mpr ha, fun x y hb => ?_⟩
      cases x with
      | none => exact hb.1
      | some u =>
        cases y with
        | none => exact hb.1
        | some v => exact hnb u v ((addIsolated_blockingPair_iff p M u v).mp hb)
  have hsub_iff : IsSubmatching (addIsolatedMatching μ₀) (addIsolatedMatching μ₁) ↔
      IsSubmatching μ₀ μ₁ := by
    constructor
    · intro h u hu
      exact Option.some.inj (h (some u) (fun heq => hu (Option.some.inj heq)))
    · intro h x hx
      cases x with
      | none => exact False.elim (hx rfl)
      | some u => exact congrArg some (h u (fun heq => hx (congrArg some heq)))
  have hdyn_iff : ∀ h : ℕ,
      (∃ σ : Fin (h + 1) → Matching (Option α),
        IsKDynamics (addIsolatedGraph G) (addIsolatedProfile p).rank 1 σ ∧
        σ 0 = addIsolatedMatching μ₀ ∧ σ (Fin.last h) = addIsolatedMatching μ) ↔
      (∃ σ : Fin (h + 1) → Matching α,
        IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ) := fun h => by
    constructor
    · rintro ⟨σ, hdyn, h0, hl⟩
      have hacc_all : ∀ t : Fin (h + 1), IsAcceptable (addIsolatedGraph G) (σ t) := fun t => by
        cases t with
        | mk k hk =>
          induction k with
          | zero => exact hdyn.1
          | succ k _ => exact (hdyn.2 ⟨k, by omega⟩).isAcceptable_right
      let hnone : ∀ t : Fin (h + 1), (σ t).val none = none := fun t =>
        addIsolated_apply_none (hacc_all t)
      refine ⟨fun t => restrictIsolatedMatching (hnone t), ⟨?_, ?_⟩, ?_, ?_⟩
      · have h0a := hdyn.1
        rw [← addIsolated_restrict_eq (hnone 0)] at h0a
        exact (addIsolated_isAcceptable_iff _).mp h0a
      · intro t
        obtain ⟨_, _, hstep⟩ := addIsolated_step_bwd p (hdyn.2 t)
        exact hstep
      · apply Subtype.ext; apply Equiv.ext; intro u
        have hu := congrArg (fun M : Matching (Option α) => M.val (some u)) h0
        dsimp only at hu
        rw [addIsolated_some_eq (hnone 0) u] at hu
        exact Option.some.inj hu
      · apply Subtype.ext; apply Equiv.ext; intro u
        have hu := congrArg (fun M : Matching (Option α) => M.val (some u)) hl
        dsimp only at hu
        rw [addIsolated_some_eq (hnone (Fin.last h)) u] at hu
        exact Option.some.inj hu
    · rintro ⟨σ, hdyn, h0, hl⟩
      refine ⟨fun t => addIsolatedMatching (σ t),
        ⟨(addIsolated_isAcceptable_iff _).mpr hdyn.1, fun t => addIsolated_step_fwd p (hdyn.2 t)⟩,
        by simp [h0], by simp [hl]⟩
  have hreach_iff : KReachable (addIsolatedGraph G) (addIsolatedProfile p).rank 1
      (addIsolatedMatching μ₀) (addIsolatedMatching μ) ↔ KReachable G p.rank 1 μ₀ μ := by
    constructor
    · intro hr
      have hgen : ∀ N, KReachable (addIsolatedGraph G) (addIsolatedProfile p).rank 1
          (addIsolatedMatching μ₀) N → ∀ hN : N.val none = none,
          KReachable G p.rank 1 μ₀ (restrictIsolatedMatching hN) := by
        intro N hNreach
        induction hNreach with
        | refl =>
          intro hN
          rw [restrict_addIsolated_eq]
          exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          intro hN
          obtain ⟨h1, h2, hstep'⟩ := addIsolated_step_bwd p hstep
          exact Relation.ReflTransGen.tail (ih h1) hstep'
      have hres := hgen (addIsolatedMatching μ) hr rfl
      rwa [restrict_addIsolated_eq] at hres
    · intro hr
      clear hdyn_iff
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (addIsolated_step_fwd p hstep)
  refine ⟨hstab_iff μ₁, hsub_iff, hdyn_iff, hreach_iff, ?_⟩
  simp only [leastMoves]
  congr 1; ext h; exact hdyn_iff h

private def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => Fin.last n
    | some i => i.castSucc
  invFun j := if h : j.val < n then some ⟨j.val, h⟩ else none
  left_inv x := by
    cases x with
    | none => simp [Fin.last]
    | some i => simp [Fin.castSucc, i.isLt]
  right_inv j := by
    by_cases h : j.val < n
    · simp [h, Fin.castSucc]
    · simp only [h, ↓reduceDIte]
      ext; dsimp [Fin.last]; omega

private def equivGraph {α β : Type*} (e : α ≃ β) (G : SimpleGraph α) : SimpleGraph β where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm _ _ h := G.symm h
  loopless _ h := G.loopless _ h

private def equivMatching {α β : Type*} (e : α ≃ β) (M : Matching α) : Matching β :=
  ⟨e.symm.trans (M.val.trans e), fun u => by simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; rw [M.2]; exact e.apply_symm_apply u⟩

private theorem equivMatching_blockingMove {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matching α) {x y : α} (hxy : x ≠ y) (hne : M.val x ≠ y) :
    blockingMove (equivMatching e M) (fun h => hxy (e.injective h))
      (fun h => hne (e.injective (by simpa [equivMatching] using h))) =
    equivMatching e (blockingMove M hxy hne) := by
  apply Subtype.ext; apply Equiv.ext; intro w
  change blockingMoveFun (equivMatching e M) (e x) (e y) w =
    e (blockingMoveFun M x y (e.symm w))
  simp only [blockingMoveFun, equivMatching, Equiv.trans_apply, Equiv.symm_apply_apply]
  have h1 : w = e x ↔ e.symm w = x := e.symm_apply_eq.symm
  have h2 : w = e y ↔ e.symm w = y := e.symm_apply_eq.symm
  have h3 : w = e (M.val x) ↔ e.symm w = M.val x := e.symm_apply_eq.symm
  have h4 : w = e (M.val y) ↔ e.symm w = M.val y := e.symm_apply_eq.symm
  simp only [h1, h2, h3, h4]
  split_ifs <;> simp

private theorem lift_two_colored_to_succ {n k : ℕ}
    (hex : ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → k ≤ h) ∧
      leastMoves G p.rank μ₀ μ = k) :
    ∃ (G : SimpleGraph (Fin (n + 1))) (inst : DecidableRel G.Adj)
      (c : Fin (n + 1) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (n + 1))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (n + 1))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → k ≤ h) ∧
      leastMoves G p.rank μ₀ μ = k := by
  rcases hex with ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub, hreach, hlb, hlm⟩
  letI := inst
  let G1 := addIsolatedGraph G
  let p1 := addIsolatedProfile p
  let c1 : Option (Fin n) → Bool := fun x => match x with | none => false | some u => c u
  let e : Option (Fin n) ≃ Fin (n + 1) := optionFinEquiv n
  let G2 : SimpleGraph (Fin (n + 1)) := equivGraph e G1
  letI inst2 : DecidableRel G2.Adj :=
    fun u v => inferInstanceAs (Decidable (G1.Adj (e.symm u) (e.symm v)))
  let p2 : GraphProfile G2 :=
    GraphProfile.ofSurj (fun u v => p1.rank (e.symm u) (e.symm v))
      (fun u => by dsimp only; rw [p1.rank_self (e.symm u)]; omega)
      (fun u v h => p1.rank_pos (e.symm u) (e.symm v) h)
      (fun u v h => p1.rank_lt_self h)
      (fun u v v' hv hv' heq => e.symm.injective (p1.rank_inj _ _ _ hv hv' heq))
      (fun u r h1 hlt => by
        dsimp only at hlt; rw [p1.rank_self (e.symm u)] at hlt
        obtain ⟨j, hj, hjk⟩ := p1.exists_rank_eq (e.symm u) h1 (by omega)
        exact ⟨e j, by simpa [G2, equivGraph] using hj, by simpa using hjk⟩)
  have hcancel_s : ∀ N : Matching (Fin (n + 1)), equivMatching e (equivMatching e.symm N) = N := by
    intro N; apply Subtype.ext; apply Equiv.ext; intro w; simp [equivMatching]
  have hcancel_m : ∀ M : Matching (Option (Fin n)), equivMatching e.symm (equivMatching e M) = M := by
    intro M; apply Subtype.ext; apply Equiv.ext; intro x; simp [equivMatching]
  have hacc_iff : ∀ M : Matching (Option (Fin n)),
      IsAcceptable G2 (equivMatching e M) ↔ IsAcceptable G1 M := fun M => by
    constructor
    · intro h u; rcases h (e u) with h1 | h2
      · exact Or.inl (e.injective (by simpa [equivMatching] using h1))
      · exact Or.inr (by simpa [G2, equivGraph, equivMatching] using h2)
    · intro h u; rcases h (e.symm u) with h1 | h2
      · exact Or.inl (by simp [equivMatching, h1])
      · exact Or.inr (by simpa [G2, equivGraph, equivMatching] using h2)
  have hbp_iff : ∀ (M : Matching (Option (Fin n))) (u v : Fin (n + 1)),
      IsKBlockingPair G2 p2.rank 1 (equivMatching e M) u v ↔
        IsKBlockingPair G1 p1.rank 1 M (e.symm u) (e.symm v) := fun M u v => by
    simp only [IsKBlockingPair, G2, equivGraph, p2, GraphProfile.ofSurj_rank, equivMatching,
      Equiv.trans_apply, Equiv.symm_apply_apply]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, fun h => h2 (by rw [h, e.apply_symm_apply]), h3, h4⟩
    · exact ⟨h1, fun h => h2 (e.injective (by simpa using h)), h3, h4⟩
  have hstep_fwd : ∀ {M₁ M₂ : Matching (Option (Fin n))},
      KBlockingStep G1 p1.rank 1 M₁ M₂ →
      KBlockingStep G2 p2.rank 1 (equivMatching e M₁) (equivMatching e M₂) := by
    rintro M₁ M₂ ⟨ha, x, y, hb, rfl⟩
    refine ⟨(hacc_iff M₁).mpr ha, e x, e y,
      (hbp_iff M₁ (e x) (e y)).mpr (by simpa using hb), ?_⟩
    exact (equivMatching_blockingMove e M₁ (G1.ne_of_adj hb.1) hb.2.1).symm
  have hstep_bwd : ∀ {N₁ N₂ : Matching (Fin (n + 1))},
      KBlockingStep G2 p2.rank 1 N₁ N₂ →
      KBlockingStep G1 p1.rank 1 (equivMatching e.symm N₁) (equivMatching e.symm N₂) := by
    rintro N₁ N₂ ⟨ha, u, v, hb, rfl⟩
    have ha' : IsAcceptable G1 (equivMatching e.symm N₁) :=
      (hacc_iff _).mp (by rw [hcancel_s]; exact ha)
    have hb' : IsKBlockingPair G1 p1.rank 1 (equivMatching e.symm N₁) (e.symm u) (e.symm v) :=
      (hbp_iff _ u v).mp (by rw [hcancel_s]; exact hb)
    refine ⟨ha', e.symm u, e.symm v, hb', ?_⟩
    exact (equivMatching_blockingMove e.symm N₁ (G2.ne_of_adj hb.1) hb.2.1).symm
  have hinv := addIsolated_invariance G p μ₁ μ μ₀
  have hinv_μ := addIsolated_invariance G p μ μ μ₀
  have hstab2_iff : ∀ M : Matching (Option (Fin n)),
      IsKStable G2 p2.rank 1 (equivMatching e M) ↔ IsKStable G1 p1.rank 1 M := fun M => by
    constructor
    · rintro ⟨ha, hnb⟩
      exact ⟨(hacc_iff M).mp ha, fun x y hb => hnb (e x) (e y) ((hbp_iff M (e x) (e y)).mpr (by simpa using hb))⟩
    · rintro ⟨ha, hnb⟩
      exact ⟨(hacc_iff M).mpr ha, fun u v hb => hnb (e.symm u) (e.symm v) ((hbp_iff M u v).mp hb)⟩
  have hdyn2_iff : ∀ h : ℕ,
      (∃ σ : Fin (h + 1) → Matching (Fin (n + 1)),
        IsKDynamics G2 p2.rank 1 σ ∧ σ 0 = equivMatching e (addIsolatedMatching μ₀) ∧
        σ (Fin.last h) = equivMatching e (addIsolatedMatching μ)) ↔
      (∃ σ : Fin (h + 1) → Matching (Option (Fin n)),
        IsKDynamics G1 p1.rank 1 σ ∧ σ 0 = addIsolatedMatching μ₀ ∧
        σ (Fin.last h) = addIsolatedMatching μ) := fun h => by
    constructor
    · rintro ⟨σ, hd, h0, hl⟩
      refine ⟨fun t => equivMatching e.symm (σ t),
        ⟨(hacc_iff _).mp (by rw [hcancel_s]; exact hd.1), fun t => hstep_bwd (hd.2 t)⟩,
        by dsimp only; rw [h0, hcancel_m], by dsimp only; rw [hl, hcancel_m]⟩
    · rintro ⟨σ, hd, h0, hl⟩
      exact ⟨fun t => equivMatching e (σ t),
        ⟨(hacc_iff _).mpr hd.1, fun t => hstep_fwd (hd.2 t)⟩, by simp [h0], by simp [hl]⟩
  have hreach_map : ∀ {A B : Matching (Option (Fin n))},
      KReachable G1 p1.rank 1 A B →
      KReachable G2 p2.rank 1 (equivMatching e A) (equivMatching e B) := by
    intro A B hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep_fwd hstep)
  refine ⟨G2, inst2, fun u => c1 (e.symm u), p2,
    equivMatching e (addIsolatedMatching μ₁), equivMatching e (addIsolatedMatching μ),
    equivMatching e (addIsolatedMatching μ₀),
    fun u v h => by
      dsimp only [G2, equivGraph] at h
      cases hu : e.symm u <;> cases hv : e.symm v <;> rw [hu, hv] at h
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
      · simp only [hu, hv, c1]; exact hcol _ _ h,
    (hstab2_iff _).mpr (hinv.1.mpr hstab₁),
    (hstab2_iff _).mpr (hinv_μ.1.mpr hstab),
    fun u hu => by
      have hu1 : (addIsolatedMatching μ₀).val (e.symm u) ≠ e.symm u :=
        fun h => hu (by simp [equivMatching, h])
      simpa [equivMatching] using congrArg e (hinv.2.1.mpr hsub (e.symm u) hu1),
    hreach_map (hinv.2.2.2.1.mpr hreach), ?_, ?_⟩
  · intro h σ hd h0 hl
    obtain ⟨τ, hτd, hτ0, hτl⟩ := (hinv.2.2.1 h).mp ((hdyn2_iff h).mp ⟨σ, hd, h0, hl⟩)
    exact hlb h τ hτd hτ0 hτl
  · have hlm2 : leastMoves G2 p2.rank
        (equivMatching e (addIsolatedMatching μ₀)) (equivMatching e (addIsolatedMatching μ)) =
        leastMoves G1 p1.rank (addIsolatedMatching μ₀) (addIsolatedMatching μ) := by
      simp only [leastMoves]; congr 1; ext h; exact hdyn2_iff h
    rw [hlm2, hinv.2.2.2.2, hlm]

private theorem leastMoves_eq_of_bounds {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {rank : α → α → ℕ} {μ₀ μ : Matching α} {k : ℕ}
    (hreach : KReachableIn G rank 1 k μ₀ μ)
    (hlb : ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      IsKDynamics G rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → k ≤ h) :
    leastMoves G rank μ₀ μ = k :=
  le_antisymm (Nat.sInf_le hreach)
    (le_csInf ⟨k, hreach⟩ fun h ⟨τ, hτ, hτ0, hτl⟩ => hlb h τ hτ hτ0 hτl)

private theorem lower_bound_of_even_ge_twelve {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 3 * r + 8 := by
  obtain ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub, _, hreach, hlb⟩ :=
    TargetLowerMore.exists_two_colored_target_lower_more hr
  exact ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub,
    kReachable_of_kReachableIn hreach, hlb, leastMoves_eq_of_bounds hreach hlb⟩

/-- For every `r ≥ 2`, there is a 2-colored instance on `Fin (2 * r + 9)` with `1`-stable
matchings `μ₁`, `μ` and a submatching `μ₀` of `μ₁` such that `μ` is reachable from `μ₀`,
every `1`-blocking dynamics from `μ₀` to `μ` has length at least `3 * r + 8`, and
`leastMoves = 3 * r + 8`. -/
theorem lower_bound_of_odd_ge_thirteen {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : SimpleGraph (Fin (2 * r + 9))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 9) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 9))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 9))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 3 * r + 8 :=
  lift_two_colored_to_succ (lower_bound_of_even_ge_twelve hr)

/-- For every `n ≥ 12` (even and odd), the worst-case least number of `1`-blocking moves on `n`
agents from a submatching of a `1`-stable matching to a reachable `1`-stable target is
`3 * (n / 2) - 4`: every instance reaches its target in at most `3 * (n / 2) - 4` moves, and a
2-colored instance on `Fin n` reaches its target with every dynamics of length at least
`3 * (n / 2) - 4` and `leastMoves = 3 * (n / 2) - 4`. -/
theorem exact_worst_case_ge_twelve {n : ℕ} (hn : 12 ≤ n) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = n →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 3 * (n / 2) - 4 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ 3 * (n / 2) - 4) ∧
    (∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * (n / 2) - 4 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 3 * (n / 2) - 4) := by
  refine ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach => ?_, ?_⟩
  · obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
      kReachable_three_halves_floor_minus_four G p hstab₁ hstab hsub hreach (by omega)
    rw [hcard] at hb
    exact ⟨⟨h', σ, hb, hdyn, h0, hlast⟩, le_trans (Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩) hb⟩
  · obtain ⟨r, hr, rfl | rfl⟩ : ∃ r, 2 ≤ r ∧ (n = 2 * r + 8 ∨ n = 2 * r + 9) :=
      ⟨n / 2 - 4, by omega, by omega⟩
    · have heq : 3 * ((2 * r + 8) / 2) - 4 = 3 * r + 8 := by omega
      rw [heq]; exact lower_bound_of_even_ge_twelve hr
    · have heq : 3 * ((2 * r + 9) / 2) - 4 = 3 * r + 8 := by omega
      rw [heq]; exact lower_bound_of_odd_ge_thirteen hr

/-- For `n = 4` and `n = 5`, the worst-case least number of `1`-blocking moves on `n` agents
from a submatching of a `1`-stable matching to a reachable `1`-stable target is `2`: every
instance reaches its target in at most `2` moves, and a 2-colored instance on `Fin n` reaches its
target with every dynamics of length at least `2` and `leastMoves = 2`. -/
theorem exact_worst_case_four_five {n : ℕ} (hn : n = 4 ∨ n = 5) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = n →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 2 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ 2) ∧
    (∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 2) := by
  refine ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach => ?_, ?_⟩
  · obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
      kReachable_three_halves_floor_minus_four G p hstab₁ hstab hsub hreach (by omega)
    have hb2 : h' ≤ 2 := by omega
    exact ⟨⟨h', σ, hb2, hdyn, h0, hlast⟩, le_trans (Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩) hb2⟩
  · have h4 : ∃ (G : SimpleGraph (Fin 4)) (inst : DecidableRel G.Adj)
        (c : Fin 4 → Bool) (p : @GraphProfile _ _ G inst)
        (μ₁ μ μ₀ : Matching (Fin 4)),
        (∀ u v, G.Adj u v → c u ≠ c v) ∧
        IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
        IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
        (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 4)),
          IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ≤ h) ∧
        leastMoves G p.rank μ₀ μ = 2 := by
      obtain ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hs1, hs, _, hsub, hreach, hlb, hlm⟩ :=
        TargetExact.exact_worst_case_four.{0}.2
      exact ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hs1, hs, hsub, hreach, hlb, hlm⟩
    rcases hn with rfl | rfl
    · exact h4
    · exact lift_two_colored_to_succ h4

private def col6 : Fin 6 → Bool
  | 0 | 3 | 5 => false
  | 1 | 2 | 4 => true

private def adj6 : Fin 6 → Fin 6 → Bool
  | 0, 2 | 2, 0 | 0, 4 | 4, 0 | 0, 1 | 1, 0 => true
  | 1, 3 | 3, 1 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- 2-colored acceptability graph on `Fin 6` used as the `n = 6` worst-case witness. -/
def graph6 : SimpleGraph (Fin 6) where
  Adj u v := adj6 u v = true
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

/-- Decidable adjacency on `graph6`. -/
instance instDecidableRelGraph6 : DecidableRel graph6.Adj :=
  fun u v => inferInstanceAs (Decidable (adj6 u v = true))

/-- Strict rank table for `graph6`: lists are `0:[2,4,1]`, `1:[0,3]`, `2:[3,0]`, `3:[1,2]`,
`4:[5,0]`, `5:[4]`. -/
def rank6 : Fin 6 → Fin 6 → ℕ
  | 0, 2 => 1
  | 0, 4 => 2
  | 0, 1 => 3
  | 0, _ => 4
  | 1, 0 => 1
  | 1, 3 => 2
  | 1, _ => 3
  | 2, 3 => 1
  | 2, 0 => 2
  | 2, _ => 3
  | 3, 1 => 1
  | 3, 2 => 2
  | 3, _ => 3
  | 4, 5 => 1
  | 4, 0 => 2
  | 4, _ => 3
  | 5, 4 => 1
  | 5, _ => 2

/-- Strict preference profile on `graph6` with rank function `rank6`. -/
def profile6 : GraphProfile graph6 :=
  GraphProfile.ofSurj rank6 (by decide) (by decide) (by decide) (by decide)
    (fun u r h1 hlt => by
      fin_cases u <;>
        (simp only [rank6] at hlt
         rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl <;>
           first | omega | decide))

private def mkMatch6 (f : Fin 6 → Fin 6) (hf : Function.Involutive f) : Matching (Fin 6) :=
  ⟨hf.toPerm, fun x => by simp [Function.Involutive.toPerm, hf x]⟩

/-- Initial `1`-stable matching `{(0,1), (2,3), (4,5)}` on `graph6`. -/
def mu1_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4) (by intro x; fin_cases x <;> rfl)

/-- Starting submatching `{(0,1), (2,3)}` of `mu1_6` on `graph6`. -/
def mu0_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5) (by intro x; fin_cases x <;> rfl)

/-- Target `1`-stable matching `{(0,2), (1,3), (4,5)}` on `graph6`. -/
def mu_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4) (by intro x; fin_cases x <;> rfl)

private def m1_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 4 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 5) (by intro x; fin_cases x <;> rfl)

private def m2a_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4) (by intro x; fin_cases x <;> rfl)

private def m2b_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 5) (by intro x; fin_cases x <;> rfl)

private def m3_6 : Matching (Fin 6) :=
  mkMatch6 (fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 5 | 5 => 4) (by intro x; fin_cases x <;> rfl)

private theorem blockingMove_new_edge {α : Type*} [DecidableEq α]
    (M : Matching α) {x y : α} (hxy : x ≠ y) (hne : M.val x ≠ y)
    {u v : α} (huv : u ≠ v) (hM : M.val u ≠ v)
    (hnew : (blockingMove M hxy hne).val u = v) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  change blockingMoveFun M x y u = v at hnew
  simp only [blockingMoveFun] at hnew
  split_ifs at hnew with h1 h2 h3
  · exact Or.inl ⟨h1, hnew.symm⟩
  · exact Or.inr ⟨h2, hnew.symm⟩
  · exact absurd hnew huv
  · exact absurd hnew hM

private theorem exists_two_colored_six :
    ∃ (G : SimpleGraph (Fin 6)) (inst : DecidableRel G.Adj)
      (c : Fin 6 → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin 6)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 6)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 4 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 4 := by
  have hrank : profile6.rank = rank6 := GraphProfile.ofSurj_rank _ _ _ _ _ _
  have hcol : ∀ u v, graph6.Adj u v → col6 u ≠ col6 v := by decide
  have hstab₁ : IsKStable graph6 profile6.rank 1 mu1_6 := by
    rw [hrank]
    refine ⟨fun x => Or.inr (by fin_cases x <;> decide), ?_⟩
    intro i j; simp only [IsKBlockingPair]; revert i j; decide
  have hstab : IsKStable graph6 profile6.rank 1 mu_6 := by
    rw [hrank]
    refine ⟨fun x => Or.inr (by fin_cases x <;> decide), ?_⟩
    intro i j; simp only [IsKBlockingPair]; revert i j; decide
  have hsub : IsSubmatching mu0_6 mu1_6 := by
    intro x hx; revert x hx; decide
  have hacc0 : IsAcceptable graph6 mu0_6 := fun x => by
    fin_cases x <;> (first | exact Or.inl rfl | exact Or.inr (by decide))
  have hb1 : IsKBlockingPair graph6 profile6.rank 1 mu0_6 0 4 := by
    rw [hrank]; simp only [IsKBlockingPair]; decide
  have hs1 : KBlockingStep graph6 profile6.rank 1 mu0_6 m1_6 := by
    refine ⟨hacc0, 0, 4, hb1, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro x
    change m1_6.val x = blockingMoveFun mu0_6 0 4 x; revert x; decide
  have hb2 : IsKBlockingPair graph6 profile6.rank 1 m1_6 4 5 := by
    rw [hrank]; simp only [IsKBlockingPair]; decide
  have hs2 : KBlockingStep graph6 profile6.rank 1 m1_6 m2a_6 := by
    refine ⟨hs1.isAcceptable_right, 4, 5, hb2, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro x
    change m2a_6.val x = blockingMoveFun m1_6 4 5 x; revert x; decide
  have hb3 : IsKBlockingPair graph6 profile6.rank 1 m2a_6 1 3 := by
    rw [hrank]; simp only [IsKBlockingPair]; decide
  have hs3 : KBlockingStep graph6 profile6.rank 1 m2a_6 m3_6 := by
    refine ⟨hs2.isAcceptable_right, 1, 3, hb3, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro x
    change m3_6.val x = blockingMoveFun m2a_6 1 3 x; revert x; decide
  have hb4 : IsKBlockingPair graph6 profile6.rank 1 m3_6 0 2 := by
    rw [hrank]; simp only [IsKBlockingPair]; decide
  have hs4 : KBlockingStep graph6 profile6.rank 1 m3_6 mu_6 := by
    refine ⟨hs3.isAcceptable_right, 0, 2, hb4, ?_⟩
    apply Subtype.ext; apply Equiv.ext; intro x
    change mu_6.val x = blockingMoveFun m3_6 0 2 x; revert x; decide
  have hreach4 : KReachableIn graph6 profile6.rank 1 4 mu0_6 mu_6 :=
    kReachableIn_head hs1 (kReachableIn_head hs2 (kReachableIn_head hs3 (kReachableIn_single hs4)))
  have hbp0 : ∀ i j : Fin 6, IsKBlockingPair graph6 rank6 1 mu0_6 i j →
      (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
    intro i j; simp only [IsKBlockingPair]; revert i j; decide
  have hbp1 : ∀ i j : Fin 6, IsKBlockingPair graph6 rank6 1 m1_6 i j →
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
    intro i j; simp only [IsKBlockingPair]; revert i j; decide
  have hlb : ∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 6)),
      IsKDynamics graph6 profile6.rank 1 σ → σ 0 = mu0_6 → σ (Fin.last h) = mu_6 → 4 ≤ h := by
    intro h σ hdyn h0 hlast
    by_contra hlt
    have hh1 : 1 ≤ h := by
      by_contra hh0
      have rfl0 : h = 0 := by omega
      subst rfl0
      have heq : mu0_6 = mu_6 := by rw [← h0, ← hlast]; rfl
      exact absurd (congrArg (fun m : Matching (Fin 6) => m.val 0) heq) (by decide)
    have hstep0 : KBlockingStep graph6 profile6.rank 1 mu0_6 (σ ⟨1, by omega⟩) := by
      have hs := hdyn.2 ⟨0, by omega⟩
      rwa [show (⟨0, by omega⟩ : Fin h).castSucc = 0 from rfl, h0] at hs
    have hσ1 : σ ⟨1, by omega⟩ = m1_6 ∨ σ ⟨1, by omega⟩ = mu1_6 := by
      rcases hstep0 with ⟨_, i, j, hb, heq⟩
      rw [hrank] at hb
      rcases hbp0 i j hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun mu0_6 0 4 x = m1_6.val x; revert x; decide
      · left; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun mu0_6 4 0 x = m1_6.val x; revert x; decide
      · right; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun mu0_6 4 5 x = mu1_6.val x; revert x; decide
      · right; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun mu0_6 5 4 x = mu1_6.val x; revert x; decide
    have hnot_mu1 : σ ⟨1, by omega⟩ ≠ mu1_6 := by
      intro h1
      by_cases hh2 : h = 1
      · subst hh2
        have heq : mu1_6 = mu_6 := by rw [← h1, ← hlast]; rfl
        exact absurd (congrArg (fun m : Matching (Fin 6) => m.val 0) heq) (by decide)
      · have hs := hdyn.2 ⟨1, by omega⟩
        rw [show (⟨1, by omega⟩ : Fin h).castSucc = ⟨1, by omega⟩ from rfl, h1] at hs
        rcases hs with ⟨_, i, j, hb, _⟩
        exact hstab₁.2 i j hb
    have hσ1_eq : σ ⟨1, by omega⟩ = m1_6 := hσ1.resolve_right hnot_mu1
    have hh2 : 2 ≤ h := by
      by_contra hlt2
      have rfl1 : h = 1 := by omega
      subst rfl1
      have heq : m1_6 = mu_6 := by rw [← hσ1_eq, ← hlast]; rfl
      exact absurd (congrArg (fun m : Matching (Fin 6) => m.val 0) heq) (by decide)
    have hstep1 : KBlockingStep graph6 profile6.rank 1 m1_6 (σ ⟨2, by omega⟩) := by
      have hs := hdyn.2 ⟨1, by omega⟩
      rwa [show (⟨1, by omega⟩ : Fin h).castSucc = ⟨1, by omega⟩ from rfl, hσ1_eq] at hs
    have hσ2 : σ ⟨2, by omega⟩ = m2b_6 ∨ σ ⟨2, by omega⟩ = m2a_6 := by
      rcases hstep1 with ⟨_, i, j, hb, heq⟩
      rw [hrank] at hb
      rcases hbp1 i j hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun m1_6 1 3 x = m2b_6.val x; revert x; decide
      · left; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun m1_6 3 1 x = m2b_6.val x; revert x; decide
      · right; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun m1_6 4 5 x = m2a_6.val x; revert x; decide
      · right; rw [heq]; apply Subtype.ext; apply Equiv.ext; intro x
        change blockingMoveFun m1_6 5 4 x = m2a_6.val x; revert x; decide
    rcases (show h = 2 ∨ h = 3 by omega) with rfl | rfl
    · rcases hσ2 with h2 | h2
      · have heq : m2b_6 = mu_6 := by rw [← h2, ← hlast]; rfl
        exact absurd (congrArg (fun m : Matching (Fin 6) => m.val 0) heq) (by decide)
      · have heq : m2a_6 = mu_6 := by rw [← h2, ← hlast]; rfl
        exact absurd (congrArg (fun m : Matching (Fin 6) => m.val 0) heq) (by decide)
    · have hstep2 : KBlockingStep graph6 profile6.rank 1 (σ ⟨2, by omega⟩) mu_6 := by
        have hs := hdyn.2 ⟨2, by omega⟩
        rwa [show (⟨2, by omega⟩ : Fin 3).castSucc = ⟨2, by omega⟩ from rfl,
          show (⟨2, by omega⟩ : Fin 3).succ = Fin.last 3 from rfl, hlast] at hs
      rcases hσ2 with h2 | h2
      · rw [h2] at hstep2
        rcases hstep2 with ⟨_, i, j, hb, hmu⟩
        have e1 := blockingMove_new_edge m2b_6 (graph6.ne_of_adj hb.1) hb.2.1
          (u := (0 : Fin 6)) (v := 2) (by decide) (by decide) (by rw [← hmu]; decide)
        have e2 := blockingMove_new_edge m2b_6 (graph6.ne_of_adj hb.1) hb.2.1
          (u := (4 : Fin 6)) (v := 5) (by decide) (by decide) (by rw [← hmu]; decide)
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨h', _⟩ | ⟨h', _⟩ <;>
          exact absurd h' (by decide)
      · rw [h2] at hstep2
        rcases hstep2 with ⟨_, i, j, hb, hmu⟩
        have e1 := blockingMove_new_edge m2a_6 (graph6.ne_of_adj hb.1) hb.2.1
          (u := (0 : Fin 6)) (v := 2) (by decide) (by decide) (by rw [← hmu]; decide)
        have e2 := blockingMove_new_edge m2a_6 (graph6.ne_of_adj hb.1) hb.2.1
          (u := (1 : Fin 6)) (v := 3) (by decide) (by decide) (by rw [← hmu]; decide)
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨h', _⟩ | ⟨h', _⟩ <;>
          exact absurd h' (by decide)
  exact ⟨graph6, inferInstance, col6, profile6, mu1_6, mu_6, mu0_6, hcol, hstab₁, hstab, hsub,
    kReachable_of_kReachableIn hreach4, hlb, leastMoves_eq_of_bounds hreach4 hlb⟩

private theorem lower_bound_of_targetLower {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : SimpleGraph (Fin (2 * r + 4))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 4) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 4))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 4))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 1 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 3 * r + 1 := by
  obtain ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub, _, hreach, hlb⟩ :=
    TargetLower.exists_two_colored_target_lower_bound hr
  exact ⟨G, inst, c, p, μ₁, μ, μ₀, hcol, hstab₁, hstab, hsub,
    kReachable_of_kReachableIn hreach, hlb, leastMoves_eq_of_bounds hreach hlb⟩

/-- For every `6 ≤ n ≤ 11`, the worst-case least number of `1`-blocking moves on `n` agents
from a submatching of a `1`-stable matching to a reachable `1`-stable target is
`3 * (n / 2) - 5`: every instance reaches its target in at most `3 * (n / 2) - 5` moves, and a
2-colored instance on `Fin n` reaches its target with every dynamics of length at least
`3 * (n / 2) - 5` and `leastMoves = 3 * (n / 2) - 5`. -/
theorem exact_worst_case_six_to_eleven {n : ℕ} (hn6 : 6 ≤ n) (hn11 : n ≤ 11) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = n →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 3 * (n / 2) - 5 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ 3 * (n / 2) - 5) ∧
    (∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * (n / 2) - 5 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 3 * (n / 2) - 5) := by
  refine ⟨fun _ _ _ G _ p _ _ _ hcard hstab₁ hstab hsub hreach => ?_, ?_⟩
  · obtain ⟨h', σ, hb, hdyn, h0, hlast⟩ :=
      kReachable_three_halves_floor_minus_five_small G p hstab₁ hstab hsub hreach
        (by omega) (by omega)
    rw [hcard] at hb
    exact ⟨⟨h', σ, hb, hdyn, h0, hlast⟩, le_trans (Nat.sInf_le ⟨σ, hdyn, h0, hlast⟩) hb⟩
  · rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_two_colored_six
    · exact lift_two_colored_to_succ exists_two_colored_six
    · exact lower_bound_of_targetLower (r := 2) (by omega)
    · exact lift_two_colored_to_succ (lower_bound_of_targetLower (r := 2) (by omega))
    · exact lower_bound_of_targetLower (r := 3) (by omega)
    · exact lift_two_colored_to_succ (lower_bound_of_targetLower (r := 3) (by omega))

/-- For every `n ≥ 4`, the worst-case least number of `1`-blocking moves on `n` agents from a
submatching of a `1`-stable matching to a reachable `1`-stable target equals `exactBound n`
(`3 * (n / 2) - 5` for `6 ≤ n ≤ 11`, and `3 * (n / 2) - 4` for `n ∈ {4, 5}` and `n ≥ 12`). -/
theorem exact_worst_case_all {n : ℕ} (hn : 4 ≤ n) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = n →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ exactBound n ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ exactBound n) ∧
    (∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → exactBound n ≤ h) ∧
      leastMoves G p.rank μ₀ μ = exactBound n) := by
  by_cases h5 : n ≤ 5
  · have hbe : exactBound n = 2 := by simp [exactBound, show ¬ (6 ≤ n) by omega]; omega
    rw [hbe]; exact exact_worst_case_four_five (by omega)
  · by_cases h11 : n ≤ 11
    · have hbe : exactBound n = 3 * (n / 2) - 5 := by simp [exactBound, show 6 ≤ n by omega, h11]
      rw [hbe]; exact exact_worst_case_six_to_eleven (by omega) h11
    · have hbe : exactBound n = 3 * (n / 2) - 4 := by simp [exactBound, h11]
      rw [hbe]; exact exact_worst_case_ge_twelve (by omega)

end Roommates.Convergence.TargetExactAll
