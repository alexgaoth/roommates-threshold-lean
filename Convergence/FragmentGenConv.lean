import Convergence.FragmentGenCore
import Convergence.FragmentGenSound
import Convergence.BipartiteK1Target
import Convergence.NearestStable
import Mathlib.GroupTheory.OrderOfElement

/-!
# Two sides of any sizes, lists complete or not: each unstable matching reaches each stable matching exactly when there is no generalized fragment

Write ANY for: each acceptable matching that is not stable reaches each stable matching by
blocking pairs (`KReachable G p.rank 1`).

## What is known
- A. E. Roth and J. H. Vande Vate, "Random paths to stability in two-sided matching"
  (Econometrica 58, 1990): from each matching SOME stable matching is reached; lists need
  not be complete. In this library with a count, for each graph with a stable matching:
  `Convergence.NearestStable` (its header names the source for one set of agents).
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Theorem 1: for the same number
  of firms and workers and complete lists, ANY holds exactly when no non-trivial fragment
  exists (in this library: `Convergence.FragmentDyn`). Its footnotes 17, 22 and 47 say that
  the definitions and results can be extended to agents that are not acceptable and to
  sides of different sizes, and Lemma 2 of its Appendix A is written for such markets. A
  definition of a fragment for such markets, and a proof for them, are not written out
  there. The condition of this file (`HasGeneralizedFragment`, of
  `Convergence.FragmentGenCore`) is one way to write it; it is not taken from the paper.
- The matched agents are the same in all stable matchings. For two sides: D. Gale and M.
  Sotomayor, "Some remarks on the stable matching problem" (Discrete Applied Mathematics
  11, 1985), Theorem 1. For one set of agents: E. Diamantoudi, E. Miyagawa and L. Xue,
  "Random paths to stability in the roommate problem", a footnote in the proof of its
  Theorem 1. `stable_matched_iff` proves this known statement again.
- The statements of this library that the proof rests on: `Convergence.NearestStable`
  (`k1Stable_reached_linear_of_two_coloring`: some `1`-stable matching is reached within
  `Fintype.card α` moves); `Convergence.BipartiteK1Target`
  (`kReachable_iff_dReach_of_submatching_kStable`, `kReachable_short_of_submatching_kStable`: from
  a part of a `1`-stable matching, a given `1`-stable matching is reached exactly when a
  reachability condition in a directed graph holds, and then by at most
  `Fintype.card α ^ 2 / 4 + Fintype.card α` moves; the directed graph follows the jealousy
  graph of M. Hoffman, D. Moeller and R. Paturi, "Jealousy graphs: structure and complexity
  of decentralized stable matching", Definition 10 and Lemma 16); `Convergence.FragmentGenCore`
  and `Convergence.FragmentGenSound` (the condition, and `not_any_of_hasGeneralizedFragment`:
  with the condition ANY fails).

## What is in Lean
- `all_stable_reached_iff_not_hasGeneralizedFragment`: for each finite 2-colored graph (sides
  of any sizes, lists complete or not), ANY holds exactly when `¬ HasGeneralizedFragment G c p`.
- `kReachable_short_of_not_hasGeneralizedFragment`, `kReachable_of_not_hasGeneralizedFragment`:
  with no generalized fragment, each acceptable unstable matching reaches each `1`-stable
  matching by at most `Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 1` moves. This is an upper
  bound: the sum of the two bounds of the library statements above, plus one. In tests the
  least number of moves is far below it (computed, not in Lean).
- `stable_matched_iff`: on each finite graph with a strict profile, two `1`-stable matchings
  have the same matched agents (`∀ u, μ₁.val u ≠ u ↔ μ₂.val u ≠ u`). A known statement.

## What is not in Lean
- In this file: a test for the condition (the computable Boolean is in
  `Convergence.FragmentGenAlgo`), and a running time.
- In this file: the dynamics with best blocking pairs (they are in `Convergence.FragmentBest`).
- A lower bound for the number of moves.

## Limits
- Finite 2-colored graphs with strict lists (`GraphProfile G`, no ties); ordinary stability
  (`IsKStable G p.rank 1`). For graphs that are not bipartite this file has only
  `stable_matched_iff`.
-/

namespace Roommates.Convergence.FragmentGenConv

open Roommates
open Roommates.Convergence
open Roommates.Convergence.BipartiteK1Target
open Roommates.Convergence.FragmentGen

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private theorem stable_better_step {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) {y : α}
    (hy : p.rank y (μ₁.val y) < p.rank y (μ₂.val y)) :
    p.rank (μ₂.val (μ₁.val y)) (μ₁.val (μ₂.val (μ₁.val y))) <
      p.rank (μ₂.val (μ₁.val y)) (μ₂.val (μ₂.val (μ₁.val y))) ∧
    μ₂.val (μ₂.val (μ₁.val y)) ≠ μ₂.val (μ₁.val y) := by
  have hr2_le : p.rank y (μ₂.val y) ≤ p.rank y y := by
    rcases h2.1 y with hfix | hadj
    · rw [hfix]
    · exact le_of_lt (p.rank_lt_self hadj)
  have hm1y : μ₁.val y ≠ y := fun h => by rw [h] at hy; omega
  have hadj1 : G.Adj y (μ₁.val y) := (h1.1 y).resolve_left hm1y
  have hne2 : μ₂.val y ≠ μ₁.val y := fun h => by rw [h] at hy; exact lt_irrefl _ hy
  set z := μ₁.val y
  have hz_le : p.rank z (μ₂.val z) ≤ p.rank z y := by
    by_contra hgt; push_neg at hgt
    exact h2.2 y z ⟨hadj1, hne2, by omega, by omega⟩
  set y' := μ₂.val z
  have hzy_self : p.rank z y < p.rank z z := p.rank_lt_self hadj1.symm
  have hm2z : y' ≠ z := fun h => by rw [h] at hz_le; omega
  have hadj2 : G.Adj z y' := (h2.1 z).resolve_left hm2z
  have hy'_ne_y : y' ≠ y := fun h => hne2 (by rw [← h, μ₂.2 z])
  have hz_lt : p.rank z y' < p.rank z y := by
    have hne_rk : p.rank z y' ≠ p.rank z y :=
      fun h => hy'_ne_y (p.rank_inj z y' y hadj2 hadj1.symm h)
    omega
  have hm1z : μ₁.val z = y := μ₁.2 y
  have hy'_le : p.rank y' (μ₁.val y') ≤ p.rank y' z := by
    by_contra hgt; push_neg at hgt
    exact h1.2 z y' ⟨hadj2, by rw [hm1z]; exact hy'_ne_y.symm, by rw [hm1z]; omega, by omega⟩
  have hy'z_self : p.rank y' z < p.rank y' y' := p.rank_lt_self hadj2.symm
  have hm1y' : μ₁.val y' ≠ y' := fun h => by rw [h] at hy'_le; omega
  have hadj1' : G.Adj y' (μ₁.val y') := (h1.1 y').resolve_left hm1y'
  have hm1y'_ne_z : μ₁.val y' ≠ z := fun h => hy'_ne_y (by rw [← hm1z, ← h, μ₁.2 y'])
  have hy'_lt : p.rank y' (μ₁.val y') < p.rank y' z := by
    have hne_rk : p.rank y' (μ₁.val y') ≠ p.rank y' z :=
      fun h => hm1y'_ne_z (p.rank_inj y' (μ₁.val y') z hadj1' hadj2.symm h)
    omega
  refine ⟨?_, ?_⟩
  · rwa [μ₂.2 z]
  · rw [μ₂.2 z]; exact hm2z.symm

omit [DecidableEq α] in
private theorem stable_matched_imp {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂)
    {u : α} (hu : μ₁.val u ≠ u) : μ₂.val u ≠ u := by
  intro hu2
  let g : Equiv.Perm α := μ₁.val.trans μ₂.val
  have hP0 : p.rank u (μ₁.val u) < p.rank u (μ₂.val u) := by
    rw [hu2]; exact p.rank_lt_self ((h1.1 u).resolve_left hu)
  have hPn : ∀ n : ℕ, p.rank ((g ^ n) u) (μ₁.val ((g ^ n) u)) <
      p.rank ((g ^ n) u) (μ₂.val ((g ^ n) u)) := by
    intro n
    induction n with
    | zero => simpa using hP0
    | succ k ih =>
      rw [pow_succ']
      exact (stable_better_step h1 h2 ih).1
  have hpos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  set k := orderOf g - 1
  have hk : k + 1 = orderOf g := Nat.sub_add_cancel hpos
  have hstep := (stable_better_step h1 h2 (hPn k)).2
  have hgx : μ₂.val (μ₁.val ((g ^ k) u)) = u := by
    change (g * g ^ k) u = u
    rw [← pow_succ', hk, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  rw [hgx] at hstep
  exact hstep hu2

omit [DecidableEq α] in
/-- The known matched-set theorem (see the header), proved again: on any finite
simple graph with a strict profile, any two `1`-stable matchings have the same set of matched
vertices. -/
theorem stable_matched_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) :
    ∀ u : α, μ₁.val u ≠ u ↔ μ₂.val u ≠ u :=
  fun _ => ⟨stable_matched_imp h1 h2, stable_matched_imp h2 h1⟩

omit [DecidableEq α] in
private theorem exists_other_diff_firm {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    {fStar : α} (hfStar : fStar ∈ firms c) (hmf : μ₁.val fStar ≠ fStar) :
    ∃ f ∈ firms c, μ₁.val f ≠ f ∧ f ≠ fStar ∧ μ₂.val f ≠ μ₁.val f := by
  by_contra hall
  push_neg at hall
  have hsame := stable_matched_iff h1 h2
  have hagree_fStar : μ₂.val fStar = μ₁.val fStar := by
    by_contra hdiff
    have hm2f : μ₂.val fStar ≠ fStar := (hsame fStar).mp hmf
    set w := μ₂.val fStar
    have hm2w : μ₂.val w ≠ w := fun h => hm2f (by rw [← h, μ₂.2 fStar])
    have hm1w : μ₁.val w ≠ w := (hsame w).mpr hm2w
    set f := μ₁.val w
    have hadj_wf : G.Adj w f := (h1.1 w).resolve_left hm1w
    have hadj_fw2 : G.Adj fStar w := (h2.1 fStar).resolve_left hm2f
    have hcw : c w = false := by
      have := hc fStar w hadj_fw2
      have hcf := mem_firms.mp hfStar
      cases hw : c w <;> simp_all
    have hcf : f ∈ firms c := by
      have := hc w f hadj_wf
      exact mem_firms.mpr (by cases hf : c f <;> simp_all)
    have hmf1 : μ₁.val f ≠ f := fun h => hm1w (by rw [← h, μ₁.2 w])
    have hfn : f ≠ fStar := fun h => hdiff (by rw [← h, μ₁.2 w])
    have heq := hall f hcf hmf1 hfn
    rw [μ₁.2 w] at heq
    exact hfn (by rw [← μ₂.2 f, heq, μ₂.2 fStar])
  have hagree_firms : ∀ f ∈ firms c, μ₂.val f = μ₁.val f := by
    intro f hf
    by_cases hfix : μ₁.val f = f
    · have hfix2 : μ₂.val f = f := by
        by_contra hm2; exact ((hsame f).mpr hm2) hfix
      rw [hfix, hfix2]
    · by_cases heq : f = fStar
      · subst heq; exact hagree_fStar
      · exact hall f hf hfix heq
  apply hne
  apply Subtype.ext; ext x
  cases hcx : c x
  · by_cases hfix : μ₁.val x = x
    · have hfix2 : μ₂.val x = x := by
        by_contra hm2; exact ((hsame x).mpr hm2) hfix
      rw [hfix, hfix2]
    · have hadj : G.Adj x (μ₁.val x) := (h1.1 x).resolve_left hfix
      have hfm : μ₁.val x ∈ firms c := by
        have := hc x (μ₁.val x) hadj
        exact mem_firms.mpr (by cases hf : c (μ₁.val x) <;> simp_all)
      have h := hagree_firms (μ₁.val x) hfm
      rw [μ₁.2 x] at h
      calc μ₁.val x = μ₂.val (μ₂.val (μ₁.val x)) := (μ₂.2 (μ₁.val x)).symm
        _ = μ₂.val x := by rw [h]
  · exact (hagree_firms x (mem_firms.mpr hcx)).symm

omit [Fintype α] in
private theorem blockingMove_apply_old_of_ne {μ : Matching α} {i j x : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j)
    (hold : x = μ.val i ∨ x = μ.val j) :
    (blockingMove μ hij hneq).val x = x := by
  simp [blockingMove, blockingMoveFun, hxi, hxj, hold]

private theorem two_step_escape_to_submatching {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ M_prev : Matching α} {a b v : α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hacc : IsAcceptable G M_prev)
    (hb : IsKBlockingPair G p.rank 1 M_prev a b)
    (hμ₁ : μ₁ = blockingMove M_prev (G.ne_of_adj hb.1) hb.2.1)
    (hv_m : μ₁.val v ≠ v) (hva : v ≠ a) (hvb : v ≠ b) (hadv : G.Adj v b)
    (hrv : p.rank v b < p.rank v (μ₁.val v))
    (hgb : M_prev.val b = b ∨ p.rank b v < p.rank b (M_prev.val b)) :
    ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 2 M_prev M₂ ∧
      IsSubmatching M₂ μ₁ ∧ (missingVerts μ₁ M₂).Nonempty := by
  have hab : a ≠ b := G.ne_of_adj hb.1
  have hnm : M_prev.val a ≠ b := hb.2.1
  have hμ₁_a : μ₁.val a = b := by rw [hμ₁]; exact blockingMove_apply_left M_prev hab hnm
  have hμ₁_b : μ₁.val b = a := by rw [hμ₁]; exact blockingMove_apply_right M_prev hab hnm
  have hv_ne_ma : v ≠ M_prev.val a := fun h => hv_m (by
    rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hnm hva hvb (Or.inl h))
  have hv_ne_mb : v ≠ M_prev.val b := fun h => hv_m (by
    rw [hμ₁]; exact blockingMove_apply_old_of_ne hab hnm hva hvb (Or.inr h))
  have hMp_v : M_prev.val v = μ₁.val v := by
    rw [hμ₁, blockingMove_apply_other M_prev hab hnm hva hvb hv_ne_ma hv_ne_mb]
  have hμ₁_v_ne_b : μ₁.val v ≠ b := fun h => hva (by rw [← hμ₁_b, ← h, μ₁.2 v])
  have hb1 : IsKBlockingPair G p.rank 1 M_prev v b := by
    refine ⟨hadv, by rw [hMp_v]; exact hμ₁_v_ne_b, by rw [hMp_v]; omega, ?_⟩
    rcases hgb with h | h
    · rw [h]; have := p.rank_lt_self hadv.symm; omega
    · omega
  let M₁ := blockingMove M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have hstep1 : KBlockingStep G p.rank 1 M_prev M₁ := ⟨hacc, v, b, hb1, rfl⟩
  have hM1_b : M₁.val b = v := blockingMove_apply_right M_prev (G.ne_of_adj hb1.1) hb1.2.1
  have hM1_a : M₁.val a = M_prev.val a := by
    have ha_ne_mv : a ≠ M_prev.val v := fun h => hvb (by
      rw [hMp_v] at h; rw [← hμ₁_a, h, μ₁.2 v])
    have ha_ne_mb : a ≠ M_prev.val b := fun h => hnm (by rw [h, M_prev.2 b])
    exact blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1
      hva.symm hab ha_ne_mv ha_ne_mb
  have hba_lt_bv : p.rank b a < p.rank b v := by
    have hle : p.rank b a ≤ p.rank b v := by
      by_contra hgt; push_neg at hgt
      exact hstab₁.2 v b ⟨hadv, hμ₁_v_ne_b, by omega, by rw [hμ₁_b]; omega⟩
    have hne_rk : p.rank b a ≠ p.rank b v :=
      fun h => hva.symm (p.rank_inj b a v hb.1.symm hadv.symm h)
    omega
  have hb2 : IsKBlockingPair G p.rank 1 M₁ a b :=
    ⟨hb.1, by rw [hM1_a]; exact hnm, by rw [hM1_a]; exact hb.2.2.1, by rw [hM1_b]; omega⟩
  let M₂ := blockingMove M₁ (G.ne_of_adj hb2.1) hb2.2.1
  have hstep2 : KBlockingStep G p.rank 1 M₁ M₂ := ⟨hstep1.isAcceptable_right, a, b, hb2, rfl⟩
  have hM2_v : M₂.val v = v :=
    blockingMove_apply_old_of_ne hab hb2.2.1 hva hvb (Or.inr hM1_b.symm)
  refine ⟨M₂, kReachableIn_head hstep1 (kReachableIn_single hstep2), ?_,
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_m, hM2_v⟩⟩⟩
  intro x hx
  by_cases hxa : x = a
  · subst hxa; rw [hμ₁_a]; exact blockingMove_apply_left M₁ hab hb2.2.1
  by_cases hxb : x = b
  · subst hxb; rw [hμ₁_b]; exact blockingMove_apply_right M₁ hab hb2.2.1
  have hx_ne_m1a : x ≠ M₁.val a := fun h =>
    hx (blockingMove_apply_old_of_ne hab hb2.2.1 hxa hxb (Or.inl h))
  have hx_ne_m1b : x ≠ M₁.val b := fun h =>
    hx (blockingMove_apply_old_of_ne hab hb2.2.1 hxa hxb (Or.inr h))
  have hM2_x : M₂.val x = M₁.val x :=
    blockingMove_apply_other M₁ hab hb2.2.1 hxa hxb hx_ne_m1a hx_ne_m1b
  have hx_ne_v : x ≠ v := by rwa [hM1_b] at hx_ne_m1b
  have hx_ne_ma : x ≠ M_prev.val a := by rwa [hM1_a] at hx_ne_m1a
  have hM1_x_ne : M₁.val x ≠ x := by rwa [← hM2_x]
  have hx_ne_mv : x ≠ M_prev.val v := fun h =>
    hM1_x_ne (blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb (Or.inl h))
  have hx_ne_mb : x ≠ M_prev.val b := fun h =>
    hM1_x_ne (blockingMove_apply_old_of_ne (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb (Or.inr h))
  rw [hM2_x, blockingMove_apply_other M_prev (G.ne_of_adj hb1.1) hb1.2.1 hx_ne_v hxb hx_ne_mv hx_ne_mb,
    hμ₁, blockingMove_apply_other M_prev hab hnm hxa hxb hx_ne_ma hx_ne_mb]
omit [Fintype α] in
private theorem blockingMove_symm (μ : Matching α) {i j : α}
    (hij : i ≠ j) (hneq : μ.val i ≠ j) :
    blockingMove μ hij hneq =
      blockingMove μ hij.symm (fun h => hneq (by rw [← h, μ.2 j])) := by
  apply Subtype.ext; ext x
  change blockingMoveFun μ i j x = blockingMoveFun μ j i x
  unfold blockingMoveFun
  by_cases hxi : x = i
  · subst hxi; simp [hij]
  by_cases hxj : x = j
  · subst hxj; simp [hij.symm]
  simp [hxi, hxj, or_comm]

omit [Fintype α] [DecidableEq α] in
private theorem isKBlockingPair_symm {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} {i j : α} (hb : IsKBlockingPair G rank k μ i j) :
    IsKBlockingPair G rank k μ j i :=
  ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2 j]), hb.2.2.2, hb.2.2.1⟩

private theorem pred_reach_submatching_of_not_guarded {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    (hnoG : ¬ HasNontrivialGuardedFragment G c p)
    {μ₁ μ₂ M_prev : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab₂ : IsKStable G p.rank 1 μ₂) (hne : μ₁ ≠ μ₂)
    (hstep : KBlockingStep G p.rank 1 M_prev μ₁) :
    ∃ M₂ : Matching α,
      KReachableIn G p.rank 1 2 M_prev M₂ ∧
      IsSubmatching M₂ μ₁ ∧ (missingVerts μ₁ M₂).Nonempty := by
  rcases hstep with ⟨hacc, i, j, hb, hμ₁⟩
  have horient : ∃ fStar wStar : α, fStar ∈ firms c ∧ wStar ∈ workers c ∧
      ∃ hbf : IsKBlockingPair G p.rank 1 M_prev fStar wStar,
        μ₁ = blockingMove M_prev (G.ne_of_adj hbf.1) hbf.2.1 := by
    cases hci : c i
    · have hcj : c j = true := by have := hc i j hb.1; cases h : c j <;> simp_all
      exact ⟨j, i, mem_firms.mpr hcj, mem_workers.mpr hci, isKBlockingPair_symm hb,
        hμ₁.trans (blockingMove_symm M_prev (G.ne_of_adj hb.1) hb.2.1)⟩
    · have hcj : c j = false := by have := hc i j hb.1; cases h : c j <;> simp_all
      exact ⟨i, j, mem_firms.mpr hci, mem_workers.mpr hcj, hb, hμ₁⟩
  rcases horient with ⟨fStar, wStar, hfStar, hwStar, hbf, hμ₁f⟩
  have hfw : fStar ≠ wStar := G.ne_of_adj hbf.1
  have hμ₁_f : μ₁.val fStar = wStar := by rw [hμ₁f]; exact blockingMove_apply_left M_prev hfw hbf.2.1
  have hμ₁_w : μ₁.val wStar = fStar := by rw [hμ₁f]; exact blockingMove_apply_right M_prev hfw hbf.2.1
  obtain ⟨f₀, hf₀, hmf₀, hfn₀, hdiff₀⟩ :=
    exists_other_diff_firm hc hstab₁ hstab₂ hne hfStar (by rw [hμ₁_f]; exact hfw.symm)
  set uW := M_prev.val fStar
  set uF := M_prev.val wStar
  have huF_g : uF = wStar ∨ (uF ∈ firms c ∧ μ₁.val uF = uF ∧ G.Adj uF wStar) := by
    by_cases h : uF = wStar
    · exact Or.inl h
    · right
      have hadj : G.Adj wStar uF := (hacc wStar).resolve_left h
      have hcf : uF ∈ firms c := by
        have := hc wStar uF hadj; have hcw := mem_workers.mp hwStar
        exact mem_firms.mpr (by cases hx : c uF <;> simp_all)
      have huF_ne_f : uF ≠ fStar := fun heq => hbf.2.1 (by rw [← heq, M_prev.2 wStar])
      have hfix : μ₁.val uF = uF := by
        rw [hμ₁f]; exact blockingMove_apply_old_of_ne hfw hbf.2.1 huF_ne_f h (Or.inr rfl)
      exact ⟨hcf, hfix, hadj.symm⟩
  have huW_g : uW = fStar ∨ (uW ∈ workers c ∧ μ₁.val uW = uW ∧ G.Adj fStar uW) := by
    by_cases h : uW = fStar
    · exact Or.inl h
    · right
      have hadj : G.Adj fStar uW := (hacc fStar).resolve_left h
      have hcw : uW ∈ workers c := by
        have := hc fStar uW hadj; have hcf := mem_firms.mp hfStar
        exact mem_workers.mpr (by cases hx : c uW <;> simp_all)
      have hfix : μ₁.val uW = uW := by
        rw [hμ₁f]; exact blockingMove_apply_old_of_ne hfw hbf.2.1 h hbf.2.1 (Or.inl rfl)
      exact ⟨hcw, hfix, hadj⟩
  have hnotG : ¬ IsGuardedFragment G c p μ₁ fStar wStar uF uW := fun hG =>
    hnoG ⟨μ₁, μ₂, fStar, wStar, uF, uW, hG, hstab₂, f₀, hf₀, hmf₀, hfn₀, hdiff₀⟩
  by_cases hfg : ∀ f ∈ firms c, μ₁.val f ≠ f → f ≠ fStar → G.Adj f wStar →
      p.rank f wStar < p.rank f (μ₁.val f) → uF ≠ wStar ∧ p.rank wStar uF < p.rank wStar f
  · have hnotw : ¬ ∀ w ∈ workers c, μ₁.val w ≠ w → w ≠ wStar → G.Adj fStar w →
        p.rank w fStar < p.rank w (μ₁.val w) → uW ≠ fStar ∧ p.rank fStar uW < p.rank fStar w :=
      fun hwg => hnotG ⟨hstab₁, hfStar, hwStar, hμ₁_f, ⟨f₀, hf₀, hmf₀, hfn₀⟩, huF_g, huW_g, hfg, hwg⟩
    push_neg at hnotw
    rcases hnotw with ⟨w, _, hmw, hwn, hadj, hrw, hfail⟩
    have hgb : M_prev.val fStar = fStar ∨ p.rank fStar w < p.rank fStar (M_prev.val fStar) := by
      rcases huW_g with h | ⟨_, hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_wu : w ≠ uW := fun heq => hmw (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq] at hfix; exact (by rw [hμ₁_f] at hfix; exact hfw.symm hfix))
        have hrne : p.rank fStar w ≠ p.rank fStar uW :=
          fun heq => hne_wu (p.rank_inj fStar w uW hadj hadj_u heq)
        change p.rank fStar w < p.rank fStar uW; omega
    exact two_step_escape_to_submatching hstab₁ hacc (isKBlockingPair_symm hbf)
      (hμ₁f.trans (blockingMove_symm M_prev hfw hbf.2.1))
      hmw hwn (G.ne_of_adj hadj).symm hadj.symm hrw hgb
  · push_neg at hfg
    rcases hfg with ⟨f, _, hmf, hfn, hadj, hrf, hfail⟩
    have hgb : M_prev.val wStar = wStar ∨ p.rank wStar f < p.rank wStar (M_prev.val wStar) := by
      rcases huF_g with h | ⟨_, hfix, hadj_u⟩
      · exact Or.inl h
      · right
        have hne_fu : f ≠ uF := fun heq => hmf (heq ▸ hfix)
        have hle := hfail (fun heq => by rw [heq] at hfix; exact hfw (hμ₁_w.symm.trans hfix))
        have hrne : p.rank wStar f ≠ p.rank wStar uF :=
          fun heq => hne_fu (p.rank_inj wStar f uF hadj.symm hadj_u.symm heq)
        change p.rank wStar f < p.rank wStar uF; omega
    exact two_step_escape_to_submatching hstab₁ hacc hbf hμ₁f hmf hfn (G.ne_of_adj hadj) hadj hrf hgb
private theorem not_dReach_dom {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hA : IsMatchInv μ₁ A)
    {u v : α} (hu_m : μ₁.val u ≠ u) (hu_nd : ¬ dReach G p μ₁ A u)
    (hadj : G.Adj u v) (hv_out : μ₁.val v = v ∨ dReach G p μ₁ A v) :
    p.rank u (μ₁.val u) < p.rank u v := by
  have hne_v : v ≠ μ₁.val u := by
    intro heq
    rcases hv_out with hfix | hvr
    · subst heq; rw [μ₁.2 u] at hfix; exact hu_m hfix.symm
    · exact hu_nd (by simpa [heq, μ₁.2 u] using dReach_partner hA hvr)
  have hadj_um : G.Adj u (μ₁.val u) := (hstab₁.1 u).resolve_left hu_m
  have hne_rk : p.rank u (μ₁.val u) ≠ p.rank u v :=
    fun h => hne_v (p.rank_inj u (μ₁.val u) v hadj_um hadj h).symm
  rcases lt_or_gt_of_ne hne_rk with hlt | hgt
  · exact hlt
  · exfalso
    by_cases hmv : μ₁.val v = v
    · exact hstab₁.2 u v ⟨hadj, hne_v.symm, by omega, by
        rw [hmv]; have := p.rank_lt_self hadj.symm; omega⟩
    · have hvr : dReach G p μ₁ A v := hv_out.resolve_left hmv
      rcases hvr with ⟨a, ha, hrt⟩
      exact hu_nd ⟨a, ha, Relation.ReflTransGen.tail hrt
        ⟨hmv, hu_m, G.ne_of_adj hadj, fun heq => hne_v (by rw [heq, μ₁.2 v]),
          v, Or.inl rfl, u, Or.inl rfl, hadj.symm, hgt⟩⟩

private theorem dReach_of_not_hasNontrivialStrictFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hnoS : ¬ HasNontrivialStrictFragment G c p)
    {μ₁ mu : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 mu)
    (hA : IsMatchInv μ₁ A) (hAne : A.Nonempty) :
    ∀ x : α, μ₁.val x ≠ x → μ₁.val x ≠ mu.val x → dReach G p μ₁ A x := by
  intro x hx_m hdiff
  by_contra hnotx
  classical
  set F' := (firms c).filter (fun f => μ₁.val f ≠ f ∧ ¬ dReach G p μ₁ A f)
  set W' := (workers c).filter (fun w => μ₁.val w ≠ w ∧ ¬ dReach G p μ₁ A w)
  have hmapsF : ∀ f ∈ F', μ₁.val f ∈ W' := fun f hf => by
    have hf' := Finset.mem_filter.mp hf
    have hadj := (hstab₁.1 f).resolve_left hf'.2.1
    have hcw : μ₁.val f ∈ workers c := by
      have := hc f (μ₁.val f) hadj; have hcf := mem_firms.mp hf'.1
      exact mem_workers.mpr (by cases h : c (μ₁.val f) <;> simp_all)
    exact Finset.mem_filter.mpr ⟨hcw, fun h => hf'.2.1 (by rw [← h, μ₁.2 f]),
      fun h => hf'.2.2 (by simpa [μ₁.2 f] using dReach_partner hA h)⟩
  have hmapsW : ∀ w ∈ W', μ₁.val w ∈ F' := fun w hw => by
    have hw' := Finset.mem_filter.mp hw
    have hadj := (hstab₁.1 w).resolve_left hw'.2.1
    have hcf : μ₁.val w ∈ firms c := by
      have := hc w (μ₁.val w) hadj; have hcw := mem_workers.mp hw'.1
      exact mem_firms.mpr (by cases h : c (μ₁.val w) <;> simp_all)
    exact Finset.mem_filter.mpr ⟨hcf, fun h => hw'.2.1 (by rw [← h, μ₁.2 w]),
      fun h => hw'.2.2 (by simpa [μ₁.2 w] using dReach_partner hA h)⟩
  have hFne : F'.Nonempty := by
    cases hcx : c x
    · exact ⟨μ₁.val x, hmapsW x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hx_m, hnotx⟩)⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hx_m, hnotx⟩⟩
  have hprop : ∃ f ∈ firms c, μ₁.val f ≠ f ∧ f ∉ F' := by
    obtain ⟨a, ha⟩ := hAne
    cases hca : c a
    · have hadj := (hstab₁.1 a).resolve_left (hA a ha).1
      have hcf : μ₁.val a ∈ firms c := by
        have := hc a (μ₁.val a) hadj
        exact mem_firms.mpr (by cases h : c (μ₁.val a) <;> simp_all)
      exact ⟨μ₁.val a, hcf, fun h => (hA a ha).1 (by rw [← h, μ₁.2 a]),
        fun h => (Finset.mem_filter.mp h).2.2 ⟨μ₁.val a, (hA a ha).2, .refl⟩⟩
    · exact ⟨a, mem_firms.mpr hca, (hA a ha).1,
        fun h => (Finset.mem_filter.mp h).2.2 ⟨a, ha, .refl⟩⟩
  have hS : IsStrictFragmentInducedBy G c p F' W' μ₁ := by
    refine ⟨hstab₁, Finset.filter_subset _ _, Finset.filter_subset _ _, hFne, hprop,
      hmapsF, hmapsW, ?_, ?_⟩
    · intro f hf w hw hadj hw_not
      have hf' := Finset.mem_filter.mp hf
      have hv_out : μ₁.val w = w ∨ dReach G p μ₁ A w := by
        by_contra h; push_neg at h
        exact hw_not (Finset.mem_filter.mpr ⟨hw, h.1, h.2⟩)
      exact not_dReach_dom hstab₁ hA hf'.2.1 hf'.2.2 hadj hv_out
    · intro w hw f hf hadj hf_not
      have hw' := Finset.mem_filter.mp hw
      have hv_out : μ₁.val f = f ∨ dReach G p μ₁ A f := by
        by_contra h; push_neg at h
        exact hf_not (Finset.mem_filter.mpr ⟨hf, h.1, h.2⟩)
      exact not_dReach_dom hstab₁ hA hw'.2.1 hw'.2.2 hadj hv_out
  apply hnoS
  refine ⟨F', W', ⟨μ₁, hS⟩, fun htriv => hdiff ?_⟩
  have hagree := htriv μ₁ mu hstab₁ hstab
  cases hcx : c x
  · exact hagree.2 x (Finset.mem_filter.mpr ⟨mem_workers.mpr hcx, hx_m, hnotx⟩)
  · exact hagree.1 x (Finset.mem_filter.mpr ⟨mem_firms.mpr hcx, hx_m, hnotx⟩)
/-- On any finite 2-colored graph with no generalized non-trivial fragment, every acceptable
unstable matching reaches every `1`-stable matching in at most
`Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 1` `1`-blocking moves (an upper bound). -/
theorem kReachable_short_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu := by
  have hnoS : ¬ HasNontrivialStrictFragment G c p := fun h => hno (Or.inl h)
  have hnoG : ¬ HasNontrivialGuardedFragment G c p := fun h => hno (Or.inr h)
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    NearestStable.k1Stable_reached_linear_of_two_coloring G p c hc hacc
  by_cases heq : σ₁ (Fin.last h₁) = mu
  · exact ⟨h₁, σ₁, by omega, hdyn₁, h0₁, heq⟩
  · cases h₁ with
    | zero =>
      have h0eq : σ₁ (Fin.last 0) = lam := by simpa [Fin.last] using h0₁
      rw [h0eq] at hstab₁
      exact False.elim (hunstab hstab₁)
    | succ h₁' =>
      let M_prev := σ₁ (Fin.last h₁').castSucc
      let μ₁ := σ₁ (Fin.last (h₁' + 1))
      have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
        have := hdyn₁.2 (Fin.last h₁')
        simpa [M_prev, μ₁, Fin.succ_last] using this
      have hpref : KReachableIn G p.rank 1 h₁' lam M_prev :=
        ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
      obtain ⟨M₂, hkr_esc, hsub, hAne⟩ :=
        pred_reach_submatching_of_not_guarded hc hnoG hstab₁ hstab heq hstep_last
      have hd := dReach_of_not_hasNontrivialStrictFragment hc p hnoS hstab₁ hstab
        (missingVerts_isMatchInv hsub) hAne
      have hreach₂ : KReachable G p.rank 1 M₂ mu :=
        (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mpr hd
      obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
        kReachable_short_of_submatching_kStable G p hstab₁ hstab hsub hreach₂
      have hkr_to_M₂ : KReachableIn G p.rank 1 (h₁' + 2) lam M₂ :=
        kReachableIn_trans hpref hkr_esc
      rcases kReachableIn_trans hkr_to_M₂ ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
      exact ⟨h₁' + 2 + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- On any finite 2-colored graph with no generalized non-trivial fragment, every acceptable
unstable matching reaches every `1`-stable matching by `1`-blocking moves. -/
theorem kReachable_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    KReachable G p.rank 1 lam mu := by
  obtain ⟨h, σ, _, hdyn, h0, hlast⟩ :=
    kReachable_short_of_not_hasGeneralizedFragment hc p hno hacc hunstab hstab
  exact kReachable_of_kReachableIn ⟨σ, hdyn, h0, hlast⟩

/-- Equivalence on any finite 2-colored graph (arbitrary side sizes, complete or incomplete lists):
every acceptable unstable matching reaches every `1`-stable matching by `1`-blocking steps iff no
generalized non-trivial fragment exists. -/
theorem all_stable_reached_iff_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasGeneralizedFragment G c p := by
  constructor
  · intro hall hgen
    obtain ⟨M₀, μ₂, hacc, hunstab, hstab, hnot⟩ := not_any_of_hasGeneralizedFragment hc hgen
    exact hnot (hall M₀ μ₂ hacc hunstab hstab)
  · intro hno lam mu hacc hunstab hstab
    exact kReachable_of_not_hasGeneralizedFragment hc p hno hacc hunstab hstab

end Roommates.Convergence.FragmentGenConv
