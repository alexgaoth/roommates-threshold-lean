import Convergence.BipartiteK1TargetCore
import Convergence.BipartiteK1TargetFire
import Convergence.BipartiteShort

/-
# Quadratic `1`-blocking paths to a target `1`-stable matching from stable submatchings and in fragment-free bipartite instances

For any finite simple graph `G` on `n = Fintype.card α` vertices and any strict preference profile
`p : GraphProfile G`, this module proves two classes of polynomial shortest-path bounds for
ordinary (`k = 1`) blocking-pair dynamics to a prescribed `1`-stable target matching `μ`:

1. **Submatchings of any `1`-stable matching on arbitrary graphs (`kReachable_iff_dReach_of_submatching_kStable`,
   `kReachable_short_of_submatching_kStable`)**:
   If `μ₁` and `μ` are `1`-stable matchings and `μ₀` is any submatching of `μ₁`
   (`∀ u, μ₀.val u ≠ u → μ₀.val u = μ₁.val u`), then `KReachable G p.rank 1 μ₀ μ` holds if and
   only if every matched vertex `x` of `μ₁` with `μ₁.val x ≠ μ.val x` is reachable in the
   edge-dependency digraph `D(μ₁)` from the missing vertices `missingVerts μ₁ μ₀`, and whenever
   reachable there is a `1`-dynamics from `μ₀` to `μ` of length at most `n ^ 2 / 4 + n`. No
   bipartiteness assumption is required.

2. **Arbitrary acceptable starts on bipartite graphs without locked fragments
   (`kReachable_short_of_bipartite_perfect_no_fragment`,
   `kReachable_short_of_complete_bipartite_no_fragment`)**:
   If `G` is bipartite, every `1`-stable matching `μ₁` is perfect (automatic on balanced complete
   bipartite graphs) and satisfies the target-specific condition `NoLockedFragment G p μ₁ μ`
   (every matched vertex of `μ₁` reaches in `D(μ₁)` every matched vertex `x` of `μ₁` with
   `μ₁.val x ≠ μ.val x`), then every acceptable start `μ₀` that can reach `μ` reaches `μ`
   in at most `3 * n ^ 2 / 4 + n` moves; every unstable acceptable start reaches `μ` unconditionally
   within the same bound.

## Proof summary
- **Necessity (`dReach_of_kReachable`)**: vertices of `μ₁` outside `dReach (missingVerts μ₁ μ₀)`
  form a locked fragment invariant under every `1`-blocking step.
- **Phase 1 (`phase1_cover_cycles_of_diff`)**: firing at a hole `a ∈ A` clones holes onto all
  outside `D(μ₁)`-neighbors `T` in `T.card / 2 + 1` moves via two rank-sorted star sweeps and
  a restoring move `(a, μ₁ a)`, preserving `D(μ₁)`-reachability and breaking every `B-W` cycle
  of `μ₁` relative to `μ` in at most `n ^ 2 / 4 + n / 2` moves.
- **Phase 2 (`acyclic_unraveling`)**: any acceptable `B-W`-acyclic matching reaches `μ` in at most
  `n / 2` pure `μ`-edge moves.
- **Bipartite no-fragment reduction**: `BipartiteShort.kStable_reached_short_of_two_coloring`
  reaches some `1`-stable `μ₁` in at most `n ^ 2 / 2` moves; stopping one step earlier yields a
  single-edge submatching `μ₁ \ {i, j}` when `μ₁` is perfect, from which the submatching bound
  reaches `μ`.

## Prior work
- Hoffman, Moeller, and Paturi (WINE 2013, LNCS 8289, pp. 263–276, Definition 10 and Lemma 16)
  introduced the jealousy graph `J_μ` of a stable matching `μ` on complete balanced bipartite
  markets (our `dEdgeStep` lifts `J_μ` to matched vertices on arbitrary graphs) and proved that
  no member of a downset of `J_μ` prefers any outsider to its `μ`-partner (the lock-in mechanism
  behind `locked_step_invariant` on complete bipartite markets).
- Ackermann, Goldberg, Mirrokni, Röglin, and Vöcking (SIAM J. Comput. 2011, Theorem 4) and
  `Convergence.BipartiteShort` reach some `1`-stable matching on bipartite graphs in `O(n ^ 2)`
  moves without prescribing `μ`; on general (roommates) graphs, Diamantoudi, Miyagawa, and Xue
  (GEB 2004) proved convergence to some stable matching and Biró and Norman (IJGT 2013) proved
  an `O(m n)` path bound.
- Hoefer and Wagner (WINE 2014, `arXiv:1409.4304`, Theorem 2.3(5); journal version Hoefer, Vaz,
  and Wagner, AIJ 262, 2018, Theorem 3(6)) proved NP-hardness of deciding target reachability
  from an arbitrary initial matching for ordinary bipartite `k = 1` matching with strict
  preferences, and proved a polynomial path-length bound only for correlated preferences
  (WINE 2014 Theorem 2.2 / AIJ 2018 Theorem 2).
- Rudov (2024, `arXiv:2403.12183`, Theorem 1) proved, in the two-sided model of that paper: each
  unstable matching reaches each stable matching by a finite sequence of blocking pairs exactly
  when there is no non-trivial fragment. The statement of that theorem has no bound on the number
  of moves. Here `kReachable_short_of_complete_bipartite_no_fragment` has the bound
  `3 * n ^ 2 / 4 + n` under the target-specific condition `NoLockedFragment G p μ₁ μ`, and
  `kReachable_short_of_bipartite_perfect_no_fragment` is for incomplete bipartite graphs whose
  `1`-stable matchings are perfect. The relation of `NoLockedFragment` to the non-trivial
  fragments of that paper is not proved in Lean.

## Scope and limits
- The submatching theorems apply to all finite simple graphs (bipartite and non-bipartite) under
  the hypothesis `IsSubmatching μ₀ μ₁` for some `1`-stable `μ₁`.
- The arbitrary-start bipartite theorems require perfect `1`-stable matchings (or balanced complete
  bipartite graphs) and `NoLockedFragment`. When the instance has a unique `1`-stable matching `μ`,
  `NoLockedFragment G p μ₁ μ` holds vacuously (`μ₁ = μ`), and the bound `3 * n ^ 2 / 4 + n` is
  strictly weaker than `Convergence.BipartiteShort` (`n ^ 2 / 2`).
- Makes no claim about unrestricted arbitrary-start target reachability when locked fragments exist.
- The bounds are upper bounds and are not claimed best possible: in searches on instances with at
  most 12 vertices the largest least number of moves from a submatching to a reached `1`-stable
  matching was 10 (computed, not a Lean statement).
- For `k = 1` and an arbitrary start, a polynomial bound on the number of moves to a given reached
  `1`-stable matching is open. For `k ≥ 2` a given reached `k`-stable matching can be exponentially
  far, also on a bipartite graph (`Convergence.ShortestPathExpBip`).
-/

namespace Roommates.Convergence.BipartiteK1Target

open Roommates Roommates.Convergence

section Target

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Short `1`-dynamics from a submatching `subMatching μ₁ hA` to `μ` under `D(μ₁)`-reachability. -/
private theorem short_of_dReach_subMatching
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₁ μ : Matching α} {A : Finset α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hA : IsMatchInv μ₁ A)
    (hd : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ A x) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = subMatching μ₁ hA ∧ σ (Fin.last h') = μ := by
  obtain ⟨A_fin, hA_fin, h₁, hh₁, hkr₁, hno⟩ :=
    phase1_cover_cycles_of_diff p hstab₁ hstab hA hd
  obtain ⟨h₂, hh₂, hkr₂⟩ :=
    acyclic_unraveling p (subMatching_isAcceptable hstab₁.1 hA_fin) hstab hno
  rcases kReachableIn_trans hkr₁ hkr₂ with ⟨σ, hdyn, h0, hlast⟩
  exact ⟨h₁ + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Exact characterization of `1`-blocking reachability from a submatching `μ₀` of a `1`-stable
matching `μ₁` to a `1`-stable matching `μ`, on any finite simple graph. -/
theorem kReachable_iff_dReach_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) :
    KReachable G p.rank 1 μ₀ μ ↔
      ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ (missingVerts μ₁ μ₀) x := by
  have hA := missingVerts_isMatchInv hsub
  have heq : subMatching μ₁ hA = μ₀ := subMatching_missingVerts hsub
  constructor
  · intro hreach
    rw [← heq] at hreach
    exact dReach_of_kReachable hstab₁ hA hreach
  · intro hd
    obtain ⟨h', σ, _, hdyn, h0, hlast⟩ := short_of_dReach_subMatching G p hstab₁ hstab hA hd
    rw [heq] at h0
    exact kReachable_of_kReachableIn ⟨σ, hdyn, h0, hlast⟩

/-- Quadratic shortest-path bound (`≤ n ^ 2 / 4 + n`) for `1`-blocking reachability from any
submatching `μ₀` of a `1`-stable matching `μ₁` to a `1`-stable target `μ`, on any finite graph. -/
theorem kReachable_short_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  have hA := missingVerts_isMatchInv hsub
  have heq : subMatching μ₁ hA = μ₀ := subMatching_missingVerts hsub
  have hd := (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mp hreach
  obtain ⟨h', σ, hh', hdyn, h0, hlast⟩ := short_of_dReach_subMatching G p hstab₁ hstab hA hd
  exact ⟨h', σ, hh', hdyn, by rw [h0, heq], hlast⟩

/-- Target-specific no-locked-fragment condition in `D(μ₁)`: every matched vertex `a` of `μ₁`
reaches in `D(μ₁)` every matched vertex `x` of `μ₁` with `μ₁.val x ≠ μ.val x`. When `μ₁ = μ`
there is nothing to check. The relation of this condition to the non-trivial fragments of
Rudov (2024) is not proved in Lean. -/
def NoLockedFragment (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (μ₁ μ : Matching α) : Prop :=
  ∀ a x : α, μ₁.val a ≠ a → μ₁.val x ≠ x → μ₁.val x ≠ μ.val x →
    Relation.ReflTransGen (dEdgeStep G p μ₁) a x

private theorem pred_isSubmatching_of_perfect {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {M μ₁ : Matching α}
    (hstep : KBlockingStep G p.rank 1 M μ₁) (hperf : ∀ u, μ₁.val u ≠ u) :
    IsSubmatching M μ₁ ∧ (missingVerts μ₁ M).Nonempty := by
  rcases hstep with ⟨_, i, j, hb, rfl⟩
  have hij : i ≠ j := G.ne_of_adj hb.1
  have hMi : M.val i = i := by
    by_contra hne
    have hneq_j : M.val i ≠ j := hb.2.1
    apply hperf (M.val i)
    change blockingMoveFun M i j (M.val i) = M.val i
    rw [blockingMoveFun, if_neg hne, if_neg hneq_j, if_pos (Or.inl rfl)]
  have hMj : M.val j = j := by
    by_contra hne
    have hneq_i : M.val j ≠ i := fun h => hb.2.1 (by rw [← h, M.2 j])
    apply hperf (M.val j)
    change blockingMoveFun M i j (M.val j) = M.val j
    rw [blockingMoveFun, if_neg hneq_i, if_neg hne, if_pos (Or.inr rfl)]
  refine ⟨fun x hx => ?_, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf i, hMi⟩⟩⟩
  have hxi : x ≠ i := fun h => hx (h ▸ hMi)
  have hxj : x ≠ j := fun h => hx (h ▸ hMj)
  rw [blockingMove_apply_other M hij hb.2.1 hxi hxj (by rwa [hMi]) (by rwa [hMj])]

omit [Fintype α] in
private theorem eq_of_kReachable_of_kStable {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ₀ μ : Matching α} (hstab : IsKStable G rank k μ₀) (hr : KReachable G rank k μ₀ μ) :
    μ₀ = μ := by
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, hstep, _⟩
  · rfl
  · rcases hstep with ⟨_, i, j, hb, _⟩
    exact False.elim (hstab.2 i j hb)

/-- Every unstable acceptable matching on a bipartite graph whose `1`-stable matchings are perfect
and have no locked fragment separating `μ` reaches `μ` in at most `3 * n ^ 2 / 4 + n` moves. -/
theorem exists_short_of_unstable_bipartite_perfect_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hunstab : ¬ IsKStable G p.rank 1 μ₀)
    (hstab : IsKStable G p.rank 1 μ)
    (hperf : ∀ μ₁, IsKStable G p.rank 1 μ₁ → ∀ u, μ₁.val u ≠ u)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  obtain ⟨h₁, σ₁, hh₁, hdyn₁, h0₁, hstab₁⟩ :=
    BipartiteShort.kStable_reached_short_of_two_coloring G p.rank (le_refl 1) c hc hacc
  cases h₁ with
  | zero =>
    have heq : σ₁ (Fin.last 0) = μ₀ := by simpa [Fin.last] using h0₁
    rw [heq] at hstab₁
    exact False.elim (hunstab hstab₁)
  | succ h₁' =>
    let M_prev := σ₁ (Fin.last h₁').castSucc
    let μ₁ := σ₁ (Fin.last (h₁' + 1))
    have hstep_last : KBlockingStep G p.rank 1 M_prev μ₁ := by
      have := hdyn₁.2 (Fin.last h₁')
      simpa [M_prev, μ₁, Fin.succ_last] using this
    have hpref : KReachableIn G p.rank 1 h₁' μ₀ M_prev :=
      ⟨fun i => σ₁ i.castSucc, ⟨hdyn₁.1, fun t => hdyn₁.2 t.castSucc⟩, h0₁, rfl⟩
    obtain ⟨hsub, ⟨a, ha⟩⟩ := pred_isSubmatching_of_perfect hstep_last (hperf μ₁ hstab₁)
    have ha_ns : μ₁.val a ≠ a := (Finset.mem_filter.mp ha).2.1
    have hd : ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x →
        dReach G p μ₁ (missingVerts μ₁ M_prev) x :=
      fun x hx hdiff => ⟨a, ha, hnofrag μ₁ hstab₁ a x ha_ns hx hdiff⟩
    have hreach_prev : KReachable G p.rank 1 M_prev μ :=
      (kReachable_iff_dReach_of_submatching_kStable G p hstab₁ hstab hsub).mpr hd
    obtain ⟨h₂, σ₂, hh₂, hdyn₂, h0₂, hlast₂⟩ :=
      kReachable_short_of_submatching_kStable G p hstab₁ hstab hsub hreach_prev
    rcases kReachableIn_trans hpref ⟨σ₂, hdyn₂, h0₂, hlast₂⟩ with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨h₁' + h₂, σ, by omega, hdyn, h0, hlast⟩

/-- Quadratic shortest-path bound (`≤ 3 * n ^ 2 / 4 + n`) for arbitrary acceptable starts on
bipartite graphs whose `1`-stable matchings are perfect and satisfy `NoLockedFragment` for `μ`
(`hreach` is used only when `μ₀` is `1`-stable, to force `μ₀ = μ`). -/
theorem kReachable_short_of_bipartite_perfect_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hperf : ∀ μ₁, IsKStable G p.rank 1 μ₁ → ∀ u, μ₁.val u ≠ u)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ := by
  by_cases hs : IsKStable G p.rank 1 μ₀
  · have heq := eq_of_kReachable_of_kStable hs hreach
    subst heq
    rcases kReachableIn_refl (rank := p.rank) (k := 1) hacc with ⟨σ, hdyn, h0, hlast⟩
    exact ⟨0, σ, Nat.zero_le _, hdyn, h0, hlast⟩
  · exact exists_short_of_unstable_bipartite_perfect_no_fragment G p c hc hacc hs hstab hperf hnofrag

private theorem perfect_of_complete_bipartite_balanced
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    {c : α → Bool} (hcomp : ∀ u v, G.Adj u v ↔ c u ≠ c v)
    (hbal : (Finset.univ.filter (fun u => c u = false)).card =
            (Finset.univ.filter (fun u => c u = true)).card)
    {μ₁ : Matching α} (hstab : IsKStable G p.rank 1 μ₁) :
    ∀ u : α, μ₁.val u ≠ u := by
  set L := Finset.univ.filter (fun u => c u = false)
  set R := Finset.univ.filter (fun u => c u = true)
  set Lm := L.filter (fun u => μ₁.val u ≠ u)
  set Rm := R.filter (fun u => μ₁.val u ≠ u)
  have hbij : Lm.card = Rm.card := by
    refine Finset.card_bij (fun u _ => μ₁.val u) ?_ ?_ ?_
    · intro u hu
      simp only [Lm, Rm, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hadj : G.Adj u (μ₁.val u) := (hstab.1 u).resolve_left hu.2
      have hne := (hcomp u (μ₁.val u)).mp hadj
      refine ⟨by cases hc1 : c (μ₁.val u) <;> simp_all, fun h => hu.2 (by rw [← h, μ₁.2 u])⟩
    · intro u₁ _ u₂ _ h; exact μ₁.val.injective h
    · intro v hv
      simp only [Lm, Rm, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hadj : G.Adj v (μ₁.val v) := (hstab.1 v).resolve_left hv.2
      have hne := (hcomp v (μ₁.val v)).mp hadj
      exact ⟨μ₁.val v, ⟨by cases hc1 : c (μ₁.val v) <;> simp_all,
        fun h => hv.2 (by rw [← h, μ₁.2 v])⟩, μ₁.2 v⟩
  set Ls := L.filter (fun u => μ₁.val u = u)
  set Rs := R.filter (fun u => μ₁.val u = u)
  have hLpart : Lm.card + Ls.card = L.card := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := L) (p := fun u => μ₁.val u = u)
    simpa [Lm, Ls, Nat.add_comm] using this
  have hRpart : Rm.card + Rs.card = R.card := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := R) (p := fun u => μ₁.val u = u)
    simpa [Rm, Rs, Nat.add_comm] using this
  have hs_eq : Ls.card = Rs.card := by omega
  intro u₀ hu₀
  have hne_both : Ls.Nonempty ∧ Rs.Nonempty := by
    cases hc0 : c u₀
    · have hLne : Ls.Nonempty := ⟨u₀, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, hu₀⟩⟩
      exact ⟨hLne, Finset.card_pos.mp (by rw [← hs_eq]; exact Finset.card_pos.mpr hLne)⟩
    · have hRne : Rs.Nonempty := ⟨u₀, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, hu₀⟩⟩
      exact ⟨Finset.card_pos.mp (by rw [hs_eq]; exact Finset.card_pos.mpr hRne), hRne⟩
  rcases hne_both with ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
  simp only [Ls, Rs, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
  have hadj : G.Adj l r := (hcomp l r).mpr (by rw [hl.1, hr.1]; decide)
  have hne : μ₁.val l ≠ r := by rw [hl.2]; exact G.ne_of_adj hadj
  have hlt1 := p.rank_lt_self hadj
  have hlt2 := p.rank_lt_self hadj.symm
  exact hstab.2 l r ⟨hadj, hne, by rw [hl.2]; omega, by rw [hr.2]; omega⟩

/-- Quadratic shortest-path bound (`≤ 3 * n ^ 2 / 4 + n`) for arbitrary acceptable starts on
balanced complete bipartite graphs whose `1`-stable matchings satisfy `NoLockedFragment` for `μ`
(`hreach` is used only when `μ₀` is `1`-stable, to force `μ₀ = μ`). -/
theorem kReachable_short_of_complete_bipartite_no_fragment
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (c : α → Bool) (hcomp : ∀ u v, G.Adj u v ↔ c u ≠ c v)
    (hbal : (Finset.univ.filter (fun u => c u = false)).card =
            (Finset.univ.filter (fun u => c u = true)).card)
    {μ₀ μ : Matching α} (hacc : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hnofrag : ∀ μ₁, IsKStable G p.rank 1 μ₁ → NoLockedFragment G p μ₁ μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ :=
  kReachable_short_of_bipartite_perfect_no_fragment G p c (fun u v h => (hcomp u v).mp h)
    hacc hstab (fun _ hs => perfect_of_complete_bipartite_balanced hcomp hbal hs) hnofrag hreach

end Target

end Roommates.Convergence.BipartiteK1Target
