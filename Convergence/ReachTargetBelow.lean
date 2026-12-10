import Convergence.ReachTargetBelowCore

/-
# Target Reachability Below Maximum Degree `2k`

## Statement
For a finite simple graph `G` (bipartite or non-bipartite) on `n = Fintype.card α` vertices, a
strict preference profile `p : GraphProfile G`, an integer `k ≥ 1` such that
`G.degree v ≤ 2 * k - 1` for every vertex `v`, an acceptable start matching `μ₀`, and an
acceptable target matching `μ` (in particular any `k`-stable matching `μ`):
- `KReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank (fun _ => k) μ₀ μ`
  (`kReachable_iff_reachBelowCond_of_degree_le`,
  `kReachable_iff_reachBelowCond_of_degree_le_kStable`).
- Every `k`-dynamics from `μ₀` to `μ` has length equal to `newEdgeCount μ₀ μ`, and
  `newEdgeCount μ₀ μ ≤ Fintype.card α / 2`
  (`length_eq_newEdgeCount_of_isKDynamics_of_degree_le`).
- For per-agent parameters `k : α → ℕ`, the same reachability equivalence holds whenever
  `NoActiveJump G p.rank k` holds (`vecKReachable_iff_reachBelowCond_of_noActiveJump`), and in
  particular whenever `G.degree v < 2 * k v` for every vertex `v`
  (`vecKReachable_iff_reachBelowCond_of_degree_lt`).
- `checkReachBelow` is a computable Boolean function proved equivalent to `ReachBelowCond`
  (`checkReachBelow_eq_true_iff_reachBelowCond`) and, under the degree bound, to `KReachable`
  (`checkReachBelow_iff_kReachable_of_degree_le`).

`ReachBelowCond G p.rank k μ₀ μ` has four clauses on `α`:
1. No edge of `μ₀ \ μ` has both endpoints single in `μ`.
2. Every endpoint `u` of an edge in `μ \ μ₀` satisfies `p.rank u (μ.val u) + k u ≤ G.degree u + 1`
   (so every edge of `μ \ μ₀` is active when `μ` is acceptable).
3. Every endpoint `u` of an edge in `μ \ μ₀` with `p.rank u (μ₀.val u) < p.rank u (μ.val u) + k u`
   has its initial partner `μ₀.val u` matched in `μ`.
4. The directed prerequisite relation `waitDep` on `α` (out-degree at most 2 per vertex) is acyclic.

The field `p.rank_inj` is not used in any proof of this file or `Convergence.ReachTargetBelowCore`.

## Complexity (not in Lean)
Given constant-time queries to `p.rank`, `μ₀`, and `μ` (with `G.degree u + 1 = p.rank u u` for a
`GraphProfile G`), a standard graph algorithm tests clauses 1 through 4 in `O(n)` time in the
unit-cost RAM model (clauses 1 through 3 scan `n` vertices, and `waitDep` has at most `2 * n`
directed edges, so cycle detection takes `O(n)` time), hence in polynomial time (not in Lean;
reading the full graph and preference lists takes `O(n + |E|)` time, not in Lean).
`checkReachBelow` is a computable Boolean specification proved correct in Lean; its runtime bound
is not in Lean.

## The case `k = 1`
When `k = 1`, the bound `G.degree v ≤ 2 * k - 1 = 1` restricts `G` to disjoint edges and isolated
vertices, where every edge is active and `KReachable G p.rank 1 μ₀ μ` holds if and only if every
edge of `μ₀` stays in `μ` (clauses 2 through 4 hold automatically). On strict profiles
(`GraphProfile G`) with uniform `k = 1`, `NoActiveJump G p.rank (fun _ => 1)` holds only when every
vertex has degree at most `1`; higher-degree instances of `NoActiveJump` require `k w ≥ 2` at some
vertices (not in Lean). For `k = 1` on bipartite graphs with incomplete
strict preferences and unbounded degree, deciding target reachability from an arbitrary start
matching to a given `1`-stable matching is known to be NP-hard (Hoefer and Wagner, WINE 2014,
`arXiv:1409.4304`, Theorem 2.3(5); not in Lean).

## Relation to public files and source paper
Under `G.degree v < 2 * k v`, permanence of formed moves and the `Fintype.card α / 2` upper bound
on dynamics length are proved in Fanelli and Moscardelli (ECAI 2025, `doi:10.3233/FAIA251234`,
Theorem 1; external reference, not in Lean). This file builds on `activeJumpRel` and `IsActiveEdge`
from `Convergence.SingleInstance`. At maximum degree `2 * k`, every reached matching is reached in
at most `n ^ 3` moves (`Convergence.ReachDeg2kShort`, placing target reachability in NP, not in
Lean), and on bipartite graphs, for `k ≥ 2`, target reachability to a given `k`-stable matching
has a reduction from 3-SAT (`Convergence.ReachTargetBip2k`). At maximum degree `2 * k + 1` on
bipartite graphs, target reachability to a given `k`-stable matching reduces from QBF
(`Convergence.ReachTargetBip`).

## What this file does not give
This file does not characterize target reachability when `NoActiveJump` fails (in particular on
graphs of maximum degree `2 * k` or more that admit an active jump), does not formalize runtime
bounds in a model of computation, does not decide whether some reachable `k`-stable matching
satisfies an additional property, and does not count or enumerate all reachable `k`-stable
matchings.
-/

namespace Roommates.Convergence.ReachTargetBelow

open SimpleGraph Roommates Roommates.Convergence Roommates.Convergence.SingleInstance

section Completeness

variable {α : Type*} [Fintype α] [DecidableEq α]

private def stageFun (μ₀ μ : Matching α) (S : Finset α) (x : α) : α :=
  if x ∈ S then μ.val x else if μ₀.val x ∈ S then x else μ₀.val x

omit [Fintype α] in
private theorem stageFun_involutive (μ₀ μ : Matching α) {S : Finset α}
    (hS : ∀ y ∈ S, μ.val y ∈ S) : Function.Involutive (stageFun μ₀ μ S) := by
  intro x
  unfold stageFun
  by_cases hx : x ∈ S
  · simp [hx, hS x hx, μ.2 x]
  · by_cases h0 : μ₀.val x ∈ S
    · simp [hx, h0]
    · simp [hx, h0, μ₀.2 x]

private def stageMatching (μ₀ μ : Matching α) {S : Finset α}
    (hS : ∀ y ∈ S, μ.val y ∈ S) : Matching α :=
  ⟨(stageFun_involutive μ₀ μ hS).toPerm _, stageFun_involutive μ₀ μ hS⟩

omit [Fintype α] in
private theorem stageMatching_isAcceptable {G : SimpleGraph α} {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ)
    {S : Finset α} (hS : ∀ y ∈ S, μ.val y ∈ S) :
    IsAcceptable G (stageMatching μ₀ μ hS) := by
  intro x
  change stageFun μ₀ μ S x = x ∨ G.Adj x (stageFun μ₀ μ S x)
  unfold stageFun
  split_ifs
  · exact hacc x
  · exact Or.inl rfl
  · exact hacc₀ x

omit [Fintype α] in
private theorem stageMatching_empty (μ₀ μ : Matching α) :
    stageMatching μ₀ μ (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) = μ₀ := by
  apply Subtype.ext; ext x
  change stageFun μ₀ μ ∅ x = μ₀.val x
  simp [stageFun]

private theorem stageMatching_allNew {μ₀ μ : Matching α}
    (hc1 : ∀ u : α, μ₀.val u ≠ u → μ₀.val u ≠ μ.val u → μ.val u ≠ u ∨ μ.val (μ₀.val u) ≠ μ₀.val u) :
    let V : Finset α := Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u)
    have hV : ∀ y ∈ V, μ.val y ∈ V := by
      intro y hy
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨fun h => hy.1 (by rw [← h, μ.2]),
        fun h => hy.2 (by
          have h' : y = μ₀.val (μ.val y) := by simpa [μ.2 y] using h
          have h2 := congrArg μ₀.val h'; rw [μ₀.2] at h2; exact h2.symm)⟩
    stageMatching μ₀ μ hV = μ := by
  intro V hV
  apply Subtype.ext; ext x
  change stageFun μ₀ μ V x = μ.val x
  unfold stageFun
  by_cases hx : x ∈ V
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hx' : μ.val x = x ∨ μ.val x = μ₀.val x := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hx
      exact hx
    by_cases h0 : μ₀.val x ∈ V
    · simp only [h0, ↓reduceIte]
      rcases hx' with h | h
      · exact h.symm
      · exfalso
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at h0
        exact h0.2 (by rw [← h, μ.2, h, μ₀.2])
    · simp only [h0, ↓reduceIte]
      rcases hx' with h | h
      · by_contra hne
        have h0x : μ₀.val x ≠ x := fun heq => hne (by rw [heq, h])
        have hdis := hc1 x h0x (by rw [h]; exact h0x)
        have hmw : μ.val (μ₀.val x) ≠ μ₀.val x := hdis.resolve_left (not_not.mpr h)
        have hmwx : μ.val (μ₀.val x) ≠ x := fun heq =>
          h0x (by have h2 := congrArg μ.val heq; rw [μ.2, h] at h2; exact h2)
        exact h0 (by simp [V, hmw, μ₀.2 x, hmwx])
      · exact h.symm

omit [Fintype α] in
private theorem blockingMove_stageMatching (μ₀ μ : Matching α) {S : Finset α}
    (hS : ∀ y ∈ S, μ.val y ∈ S) {u : α} (hu : IsNewVert μ₀ μ u) (huS : u ∉ S)
    (hneq : (stageMatching μ₀ μ hS).val u ≠ μ.val u) :
    have hS' : ∀ y ∈ insert u (insert (μ.val u) S), μ.val y ∈ insert u (insert (μ.val u) S) := by
      intro y hy
      simp only [Finset.mem_insert] at hy ⊢
      rcases hy with rfl | rfl | hyS
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (μ.2 u)
      · exact Or.inr (Or.inr (hS y hyS))
    blockingMove (stageMatching μ₀ μ hS) hu.1.symm hneq = stageMatching μ₀ μ hS' := by
  intro hS'
  have hvS : μ.val u ∉ S := fun hv => huS (by simpa [μ.2 u] using hS _ hv)
  apply Subtype.ext; ext x
  change blockingMoveFun (stageMatching μ₀ μ hS) u (μ.val u) x =
    stageFun μ₀ μ (insert u (insert (μ.val u) S)) x
  unfold blockingMoveFun stageFun
  by_cases hxu : x = u
  · subst hxu; simp
  by_cases hxv : x = μ.val u
  · subst hxv; simp [hu.1, μ.2 u]
  simp only [hxu, hxv, ↓reduceIte, Finset.mem_insert, false_or]
  by_cases hxS : x ∈ S
  · have hx1 : x ≠ stageFun μ₀ μ S u := by
      unfold stageFun; simp only [huS, ↓reduceIte]; split_ifs with h0
      · exact hxu
      · intro h; exact h0 (h ▸ hxS)
    have hx2 : x ≠ stageFun μ₀ μ S (μ.val u) := by
      unfold stageFun; simp only [hvS, ↓reduceIte]; split_ifs with h0
      · exact hxv
      · intro h; exact h0 (h ▸ hxS)
    have h1 : ¬ (x = (stageMatching μ₀ μ hS).val u ∨ x = (stageMatching μ₀ μ hS).val (μ.val u)) :=
      not_or.mpr ⟨hx1, hx2⟩
    simp only [hxS, h1, ↓reduceIte]; change stageFun μ₀ μ S x = _; simp [stageFun, hxS]
  · simp only [hxS, ↓reduceIte]
    have hiff : (x = (stageMatching μ₀ μ hS).val u ∨ x = (stageMatching μ₀ μ hS).val (μ.val u)) ↔
        (μ₀.val x = u ∨ μ₀.val x = μ.val u) := by
      change (x = stageFun μ₀ μ S u ∨ x = stageFun μ₀ μ S (μ.val u)) ↔ _
      unfold stageFun; simp only [huS, hvS, ↓reduceIte]
      constructor
      · rintro (h | h)
        · split_ifs at h with h0
          · exact absurd h hxu
          · exact Or.inl (by rw [h, μ₀.2])
        · split_ifs at h with h0
          · exact absurd h hxv
          · exact Or.inr (by rw [h, μ₀.2])
      · rintro (h | h)
        · have hx0 : μ₀.val u = x := by rw [← h, μ₀.2]
          left; simp [hx0, hxS]
        · have hx0 : μ₀.val (μ.val u) = x := by rw [← h, μ₀.2]
          right; simp [hx0, hxS]
    by_cases hmid : x = (stageMatching μ₀ μ hS).val u ∨ x = (stageMatching μ₀ μ hS).val (μ.val u)
    · have h0' : μ₀.val x = u ∨ μ₀.val x = μ.val u := hiff.mp hmid
      rcases h0' with h0' | h0' <;> simp [hmid, h0']
    · have h0' : μ₀.val x ≠ u ∧ μ₀.val x ≠ μ.val u := not_or.mp (mt hiff.mpr hmid)
      simp only [hmid, ↓reduceIte, h0'.1, h0'.2, false_or]
      change stageFun μ₀ μ S x = _
      simp [stageFun, hxS]

private theorem exists_sink_of_acyclic {R : α → α → Prop}
    (hacyc : ∀ u : α, ¬ Relation.TransGen R u u) {T : Finset α} (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ y ∈ T, ¬ R u y := by
  classical
  by_contra hno
  push_neg at hno
  have hnext : ∀ u : α, u ∈ T → ∃ y : α, y ∈ T ∧ R u y := hno
  obtain ⟨u₀, hu₀⟩ := hT
  let step : {x : α // x ∈ T} → {x : α // x ∈ T} := fun ⟨x, hx⟩ =>
    ⟨(hnext x hx).choose, (hnext x hx).choose_spec.1⟩
  have hrel : ∀ x : {x : α // x ∈ T}, R x.1 (step x).1 := fun ⟨x, hx⟩ =>
    (hnext x hx).choose_spec.2
  let f : Fin (Fintype.card α + 1) → α := fun i => (step^[i.val] ⟨u₀, hu₀⟩).1
  have hlt_card : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have hchain : ∀ (a d : ℕ), 0 < d →
      Relation.TransGen R (step^[a] ⟨u₀, hu₀⟩).1 (step^[a + d] ⟨u₀, hu₀⟩).1 := by
    intro a d hd
    induction d with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        rw [Nat.add_zero, Function.iterate_succ_apply']
        exact Relation.TransGen.single (hrel _)
      · have hprev := ih (by omega)
        rw [show a + (m + 1) = (a + m) + 1 by omega, Function.iterate_succ_apply']
        exact Relation.TransGen.tail hprev (hrel _)
  rcases Nat.lt_trichotomy i.val j.val with hlt | hval | hgt
  · have htg := hchain i.val (j.val - i.val) (by omega)
    rw [show i.val + (j.val - i.val) = j.val by omega] at htg
    exact hacyc (f i) (by simpa [f, heq] using htg)
  · exact hij (Fin.ext hval)
  · have htg := hchain j.val (i.val - j.val) (by omega)
    rw [show j.val + (i.val - j.val) = i.val by omega] at htg
    exact hacyc (f j) (by simpa [f, heq] using htg)

private theorem vecKReachable_of_reachBelowCond {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ)
    (hcond : ReachBelowCond G p.rank k μ₀ μ) :
    VecKReachable G p.rank k μ₀ μ := by
  rcases hcond with ⟨hc1, hc2, hc3, hc4⟩
  let V : Finset α := Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u)
  have hV_inv : ∀ y ∈ V, μ.val y ∈ V := by
    intro y hy
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨fun h => hy.1 (by rw [← h, μ.2]),
      fun h => hy.2 (by
        have h' : y = μ₀.val (μ.val y) := by simpa [μ.2 y] using h
        have h2 := congrArg μ₀.val h'; rw [μ₀.2] at h2; exact h2.symm)⟩
  have haux : ∀ (m : ℕ) (S : Finset α) (hS : ∀ y ∈ S, μ.val y ∈ S),
      S ⊆ V → (V \ S).card = m →
      (∀ x ∈ S, ∀ y : α, waitDep p.rank k μ₀ μ x y → y ∈ S) →
      VecKReachable G p.rank k (stageMatching μ₀ μ hS) μ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hS hSV hcard hdown
      by_cases hm : m = 0
      · subst hm
        have hSeq : S = V := by
          have hs0 : V \ S = ∅ := Finset.card_eq_zero.mp hcard
          exact Finset.Subset.antisymm hSV (Finset.sdiff_eq_empty_iff_subset.mp hs0)
        have hmeq : stageMatching μ₀ μ hS = μ := by
          subst hSeq
          exact stageMatching_allNew hc1
        rw [hmeq]; exact Relation.ReflTransGen.refl
      · have hne : (V \ S).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, huVS, husink⟩ := exists_sink_of_acyclic hc4 hne
        rw [Finset.mem_sdiff] at huVS
        obtain ⟨huV, huS⟩ := huVS
        have huNew : IsNewVert μ₀ μ u := by
          simpa [V, IsNewVert] using huV
        have hvV : μ.val u ∈ V := hV_inv u huV
        have hvS : μ.val u ∉ S := fun hv => huS (by simpa [μ.2 u] using hS _ hv)
        have hadj : G.Adj u (μ.val u) := (hacc u).resolve_left huNew.1
        have hneq_stage : (stageMatching μ₀ μ hS).val u ≠ μ.val u := by
          change stageFun μ₀ μ S u ≠ μ.val u
          unfold stageFun; simp only [huS, ↓reduceIte]
          split_ifs
          · exact huNew.1.symm
          · exact huNew.2.symm
        have hgain : ∀ z : α, (z = u ∨ z = μ.val u) →
            p.rank z (μ.val z) + k z ≤ p.rank z ((stageMatching μ₀ μ hS).val z) := by
          intro z hz
          have hzV : z ∈ V := by rcases hz with rfl | rfl <;> assumption
          have hzS : z ∉ S := by rcases hz with rfl | rfl <;> assumption
          have hzNew : IsNewVert μ₀ μ z := by simpa [V, IsNewVert] using hzV
          by_cases hdir : p.rank z (μ.val z) + k z ≤ p.rank z (μ₀.val z)
          · have hle : p.rank z (μ₀.val z) ≤ p.rank z ((stageMatching μ₀ μ hS).val z) := by
              change p.rank z (μ₀.val z) ≤ p.rank z (stageFun μ₀ μ S z)
              unfold stageFun; simp only [hzS, ↓reduceIte]
              split_ifs
              · rcases hacc₀ z with hfix | hadj0
                · rw [hfix]
                · exact Nat.le_of_lt (p.rank_lt_self hadj0)
              · exact le_rfl
            exact le_trans hdir hle
          · push_neg at hdir
            have hwdep : waitDep p.rank k μ₀ μ u (μ₀.val z) := ⟨z, hz, hzNew, hdir, rfl⟩
            have hmw : μ.val (μ₀.val z) ≠ μ₀.val z := hc3 z hzNew hdir
            have hmwz : μ.val (μ₀.val z) ≠ z := fun h =>
              hzNew.2 (by have h2 := congrArg μ.val h; rw [μ.2] at h2; exact h2.symm)
            have hwV : μ₀.val z ∈ V := by simp [V, hmw, μ₀.2 z, hmwz]
            have hwS : μ₀.val z ∈ S := by
              by_contra hwNS
              exact husink (μ₀.val z) (Finset.mem_sdiff.mpr ⟨hwV, hwNS⟩) hwdep
            have hsingle : (stageMatching μ₀ μ hS).val z = z := by
              change stageFun μ₀ μ S z = z
              simp [stageFun, hzS, hwS]
            rw [hsingle, p.rank_self]
            exact hc2 z hzNew
        have hbp : IsVecKBlockingPair G p.rank k (stageMatching μ₀ μ hS) u (μ.val u) :=
          ⟨hadj, hneq_stage, hgain u (Or.inl rfl),
            by simpa [μ.2 u] using hgain (μ.val u) (Or.inr rfl)⟩
        let S' : Finset α := insert u (insert (μ.val u) S)
        have hS' : ∀ y ∈ S', μ.val y ∈ S' := by
          intro y hy
          simp only [S', Finset.mem_insert] at hy ⊢
          rcases hy with rfl | rfl | hyS
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (μ.2 u)
          · exact Or.inr (Or.inr (hS y hyS))
        have hstep : VecKBlockingStep G p.rank k (stageMatching μ₀ μ hS) (stageMatching μ₀ μ hS') :=
          ⟨stageMatching_isAcceptable hacc₀ hacc hS, u, μ.val u, hbp,
            (blockingMove_stageMatching μ₀ μ hS huNew huS hneq_stage).symm⟩
        have hS'V : S' ⊆ V := by
          intro y hy; simp only [S', Finset.mem_insert] at hy
          rcases hy with rfl | rfl | hyS
          · exact huV
          · exact hvV
          · exact hSV hyS
        have hdown' : ∀ x ∈ S', ∀ y : α, waitDep p.rank k μ₀ μ x y → y ∈ S' := by
          intro x hx y hxy
          have hmemS : y ∈ S → y ∈ S' := fun h =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
          simp only [S', Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxS
          · rcases hxy with ⟨z, hz, hzNew, hblk, rfl⟩
            have hmw : μ.val (μ₀.val z) ≠ μ₀.val z := hc3 z hzNew hblk
            have hmwz : μ.val (μ₀.val z) ≠ z := fun h =>
              hzNew.2 (by have h2 := congrArg μ.val h; rw [μ.2] at h2; exact h2.symm)
            have hwV : μ₀.val z ∈ V := by simp [V, hmw, μ₀.2 z, hmwz]
            apply hmemS
            by_contra hwNS
            exact husink (μ₀.val z) (Finset.mem_sdiff.mpr ⟨hwV, hwNS⟩) ⟨z, hz, hzNew, hblk, rfl⟩
          · rcases hxy with ⟨z, hz, hzNew, hblk, rfl⟩
            have hzu : z = u ∨ z = μ.val u := by
              rcases hz with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (μ.2 u)
            have hmw : μ.val (μ₀.val z) ≠ μ₀.val z := hc3 z hzNew hblk
            have hmwz : μ.val (μ₀.val z) ≠ z := fun h =>
              hzNew.2 (by have h2 := congrArg μ.val h; rw [μ.2] at h2; exact h2.symm)
            have hwV : μ₀.val z ∈ V := by simp [V, hmw, μ₀.2 z, hmwz]
            apply hmemS
            by_contra hwNS
            exact husink (μ₀.val z) (Finset.mem_sdiff.mpr ⟨hwV, hwNS⟩) ⟨z, hzu, hzNew, hblk, rfl⟩
          · exact hmemS (hdown x hxS y hxy)
        have hlt_m : (V \ S').card < m := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => ?_, fun heq => ?_⟩
          · rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨hy.1, fun hyS => hy.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyS))⟩
          · have hu_in : u ∈ V \ S' := heq ▸ Finset.mem_sdiff.mpr ⟨huV, huS⟩
            exact (Finset.mem_sdiff.mp hu_in).2 (Finset.mem_insert_self u _)
        exact Relation.ReflTransGen.head hstep (ih (V \ S').card hlt_m S' hS' hS'V rfl hdown')
  have hres := haux V.card ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    (Finset.empty_subset V) (by simp) (fun _ h => absurd h (Finset.notMem_empty _))
  rwa [stageMatching_empty] at hres

end Completeness
section PublicEnd

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- One step of `Finset` reachability along a Boolean adjacency relation on `α`. -/
def reachStep (adj : α → α → Bool) (S : Finset α) : Finset α :=
  S ∪ Finset.univ.filter (fun y => ∃ x ∈ S, adj x y = true)

/-- Vertices reachable in one or more `adj`-steps from `a` (iterated `|α|` times). -/
def reachFrom (adj : α → α → Bool) (a : α) : Finset α :=
  (reachStep adj)^[Fintype.card α] (Finset.univ.filter (fun y => adj a y))

/-- Computable Boolean adjacency predicate for `waitDep`. -/
def waitDepBool (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) (x y : α) : Bool :=
  let checkZ := fun z : α =>
    decide (μ.val z ≠ z ∧ μ.val z ≠ μ₀.val z ∧
      rank z (μ₀.val z) < rank z (μ.val z) + k z ∧ y = μ₀.val z)
  checkZ x || checkZ (μ.val x)

/-- Computable Boolean decision specification for `ReachBelowCond`. -/
def checkReachBelow (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) : Bool :=
  let adj := waitDepBool rank k μ₀ μ
  decide (∀ u : α, μ₀.val u ≠ u → μ₀.val u ≠ μ.val u → μ.val u ≠ u ∨ μ.val (μ₀.val u) ≠ μ₀.val u) &&
  decide (∀ u : α, μ.val u ≠ u → μ.val u ≠ μ₀.val u → rank u (μ.val u) + k u ≤ G.degree u + 1) &&
  decide (∀ u : α, μ.val u ≠ u → μ.val u ≠ μ₀.val u →
    rank u (μ₀.val u) < rank u (μ.val u) + k u → μ.val (μ₀.val u) ≠ μ₀.val u) &&
  decide (∀ u : α, u ∉ reachFrom adj u)

private theorem reachStep_subset (adj : α → α → Bool) (S : Finset α) :
    S ⊆ reachStep adj S :=
  Finset.subset_union_left

private theorem reachIter_mono (adj : α → α → Bool) (S : Finset α) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (reachStep adj)^[m₁] S ⊆ (reachStep adj)^[m₂] S := by
  intro m₁ m₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (reachStep_subset adj _)

private theorem mem_reachFrom_iff_transGen (adj : α → α → Bool) (a y : α) :
    y ∈ reachFrom adj a ↔ Relation.TransGen (fun u v => adj u v = true) a y := by
  let S0 : Finset α := Finset.univ.filter (fun z => adj a z = true)
  let S : ℕ → Finset α := fun m => (reachStep adj)^[m] S0
  constructor
  · intro hy
    change y ∈ S (Fintype.card α) at hy
    suffices ∀ m : ℕ, ∀ z ∈ S m, Relation.TransGen (fun u v => adj u v = true) a z from
      this (Fintype.card α) y hy
    intro m
    induction m with
    | zero =>
      intro z hz
      simp only [S, S0, Function.iterate_zero_apply, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz
      exact Relation.TransGen.single hz
    | succ k ih =>
      intro z hz
      dsimp only [S] at hz
      rw [Function.iterate_succ_apply'] at hz
      unfold reachStep at hz
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact ih z hz
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨x, hx, hxz⟩ := hz
        exact Relation.TransGen.tail (ih x hx) hxz
  · intro htg
    have hS0_pos : 1 ≤ S0.card := by
      have hex : ∃ b : α, adj a b = true := by
        induction htg with
        | single h => exact ⟨_, h⟩
        | tail _ _ ih => exact ih
      obtain ⟨b, hb⟩ := hex
      exact Finset.card_pos.mpr ⟨b, by simp [S0, hb]⟩
    have hex_fix : ∃ m : ℕ, m ≤ Fintype.card α ∧ reachStep adj (S m) = S m := by
      by_contra hno
      push_neg at hno
      have hgrow : ∀ m : ℕ, m ≤ Fintype.card α → S0.card + m ≤ (S m).card := by
        intro m
        induction m with
        | zero => intro _; simp [S]
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hss : S k ⊂ reachStep adj (S k) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨reachStep_subset adj _, (hno k (by omega)).symm⟩
          have hlt : (S k).card < (S (k + 1)).card := by
            dsimp only [S]
            rw [Function.iterate_succ_apply']
            exact Finset.card_lt_card hss
          omega
      have hbig := hgrow (Fintype.card α) le_rfl
      have hle : (S (Fintype.card α)).card ≤ Fintype.card α := Finset.card_le_univ _
      omega
    obtain ⟨m, hm, hfix⟩ := hex_fix
    have hclosed : ∀ x ∈ S m, ∀ z : α, adj x z = true → z ∈ S m := by
      intro x hx z hxz
      rw [← hfix]
      unfold reachStep
      exact Finset.mem_union_right _ (by simp; exact ⟨x, hx, hxz⟩)
    have hySm : y ∈ S m := by
      induction htg with
      | single h =>
        exact reachIter_mono adj S0 (Nat.zero_le m) (by simp [S0, h])
      | tail _ hbc ih =>
        exact hclosed _ ih _ hbc
    exact reachIter_mono adj S0 hm hySm

omit [Fintype α] in
private theorem waitDepBool_eq_true (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α)
    (x y : α) :
    waitDepBool rank k μ₀ μ x y = true ↔ waitDep rank k μ₀ μ x y := by
  unfold waitDepBool waitDep IsNewVert
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact ⟨x, Or.inl rfl, ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
    · exact ⟨μ.val x, Or.inr rfl, ⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
  · rintro ⟨z, rfl | rfl, ⟨h1, h2⟩, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4⟩

/-- Correctness of the computable Boolean decision specification `checkReachBelow`. -/
theorem checkReachBelow_eq_true_iff_reachBelowCond {G : SimpleGraph α} [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) :
    checkReachBelow G rank k μ₀ μ = true ↔ ReachBelowCond G rank k μ₀ μ := by
  unfold checkReachBelow ReachBelowCond IsNewVert
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hrel : (fun u v : α => waitDepBool rank k μ₀ μ u v = true) = waitDep rank k μ₀ μ := by
    funext u v; exact propext (waitDepBool_eq_true rank k μ₀ μ u v)
  have h4 : (∀ u : α, u ∉ reachFrom (waitDepBool rank k μ₀ μ) u) ↔
      (∀ u : α, ¬ Relation.TransGen (waitDep rank k μ₀ μ) u u) := by
    constructor <;> intro h u <;> simpa [mem_reachFrom_iff_transGen, hrel] using h u
  constructor
  · rintro ⟨h1, h2, h3, h4'⟩
    exact ⟨h1, fun u hu => h2 u hu.1 hu.2, fun u hu => h3 u hu.1 hu.2, h4.mp h4'⟩
  · rintro ⟨h1, h2, h3, h4'⟩
    exact ⟨h1, fun u h1' h2' => h2 u ⟨h1', h2'⟩, fun u h1' h2' => h3 u ⟨h1', h2'⟩, h4.mpr h4'⟩

/-- Exact characterization of vector-`k`-blocking target reachability on any instance with no
active jump (`NoActiveJump`), for arbitrary acceptable start `μ₀` and acceptable target `μ`. -/
theorem vecKReachable_iff_reachBelowCond_of_noActiveJump
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ}
    (hno : NoActiveJump G p.rank k) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    VecKReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank k μ₀ μ :=
  ⟨reachBelowCond_of_vecKReachable p hno hacc₀, vecKReachable_of_reachBelowCond p hacc₀ hacc⟩

/-- Exact characterization of vector-`k`-blocking target reachability whenever every vertex `v`
satisfies `G.degree v < 2 * k v`. -/
theorem vecKReachable_iff_reachBelowCond_of_degree_lt
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ}
    (hdeg : ∀ v : α, G.degree v < 2 * k v) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    VecKReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank k μ₀ μ :=
  vecKReachable_iff_reachBelowCond_of_noActiveJump p
    (noActiveJump_of_degree_lt_two_mul p hdeg) hacc₀ hacc
/-- Exact characterization of `k`-blocking target reachability on every finite simple graph of
maximum degree at most `2 * k - 1` (`k ≥ 1`), for arbitrary acceptable `μ₀` and `μ`. -/
theorem kReachable_iff_reachBelowCond_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    KReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank (fun _ => k) μ₀ μ := by
  rw [kReachable_iff_vec]
  exact vecKReachable_iff_reachBelowCond_of_noActiveJump p
    (noActiveJump_of_degree_lt_two_mul p (fun v => by have := hdeg v; omega)) hacc₀ hacc

/-- Specialization of `kReachable_iff_reachBelowCond_of_degree_le` to a `k`-stable target `μ`. -/
theorem kReachable_iff_reachBelowCond_of_degree_le_kStable
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank k μ) :
    KReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank (fun _ => k) μ₀ μ :=
  kReachable_iff_reachBelowCond_of_degree_le p hk hdeg hacc₀ hstab.1

/-- Every `k`-dynamics from `μ₀` to `μ` on a graph of maximum degree at most `2 * k - 1` (`k ≥ 1`)
has length equal to `newEdgeCount μ₀ μ`, which is at most `Fintype.card α / 2`. -/
theorem length_eq_newEdgeCount_of_isKDynamics_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ) :
    h = newEdgeCount μ₀ μ ∧ newEdgeCount μ₀ μ ≤ Fintype.card α / 2 := by
  have hno : NoActiveJump G p.rank (fun _ => k) :=
    noActiveJump_of_degree_lt_two_mul p (fun v => by have := hdeg v; omega)
  have hlen := length_eq_newEdgeCount_of_isVecKDynamics p hno
    ((isKDynamics_iff_vec).mp hdyn) h0 hlast
  refine ⟨hlen, Nat.div_le_div_right (Finset.card_le_univ _)⟩

/-- Correctness of the computable Boolean decision function `checkReachBelow` for `KReachable`
at maximum degree at most `2 * k - 1` (`k ≥ 1`). -/
theorem checkReachBelow_iff_kReachable_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    checkReachBelow G p.rank (fun _ => k) μ₀ μ = true ↔ KReachable G p.rank k μ₀ μ := by
  rw [checkReachBelow_eq_true_iff_reachBelowCond,
    kReachable_iff_reachBelowCond_of_degree_le p hk hdeg hacc₀ hacc]

end PublicEnd

end Roommates.Convergence.ReachTargetBelow
