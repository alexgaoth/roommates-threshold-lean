import Convergence.Defs
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-
# Short `k`-blocking sequences to a `k`-stable matching on bipartite graphs

For every finite simple graph `G` with a proper 2-coloring (and hence every finite bipartite graph
`G.IsBipartite`), every function `rank : α → α → ℕ` (with no strictness or no-ties hypothesis),
every `k ≥ 1`, and every acceptable start matching `μ₀`, there exists a `k`-dynamics starting at
`μ₀` and ending at some `k`-stable matching of length at most `Fintype.card α ^ 2 / 2`.

## Proof method

Instead of the incremental-set argument of `Convergence.BipartiteWeak`, the proof uses a two-phase
sequence modeled on Ackermann, Goldberg, Mirrokni, Röglin, and Vöcking (SIAM J. Comput. 40(1),
2011, Theorem 4), adapted to arbitrary `k ≥ 1` and arbitrary `rank : α → α → ℕ` via opposite-side
count potentials (`betterOpp`):
- Phase 1 resolves `k`-blocking pairs involving matched left-side vertices (at most `|L| * |R|`
  moves), reaching a matching where no matched left-side vertex belongs to a `k`-blocking pair.
- Phase 2 repeatedly matches a single left-side vertex to a `k`-blocking partner minimizing its
  rank (at most `|L| * |R|` moves), preserving the Phase 1 invariant and strictly reducing the
  right-side potential.
The conversion from `G.IsBipartite` to a Boolean 2-coloring in
`kStable_reached_short_of_isBipartite` follows `BipartiteWeak.weakConverges_of_isBipartite`.

## Relation to other modules

- `Convergence.BipartiteWeak`: mathematically this length bound implies `WeakConverges G rank k`
  (every `IsKDynamics` of length `h` yields `KReachable` by induction on `h`), though this file
  does not import `Convergence.BipartiteWeak` and `Convergence.Defs` does not export a public
  `kReachable_of_isKDynamics` lemma.
- `Convergence.ReachDeg2kShort`: at maximum degree at most `2 * k` (`1 ≤ k`) on arbitrary graphs
  with strict profiles (`GraphProfile G`), every reachable matching is reached in at most `n ^ 3`
  moves; here the graph is bipartite with no degree bound and arbitrary `rank`, and the bound
  `n ^ 2 / 2` applies to reaching some `k`-stable matching.
- `Convergence.ShortestPathExp`, `Convergence.ShortestPathExpDeg`, `Convergence.ShortestPathExpLow`,
  and `Convergence.ShortestPathExpAny`: on non-bipartite graphs for `k ≥ 2`, the shortest
  `k`-blocking sequence to any `k`-stable matching can be exponentially long (even at maximum
  degree `2 * k + 1` or on complete lists).

## Closest earlier work

- For `k = 1` with strict preferences, the two-phase method and `2 * |L| * |R| ≤ n ^ 2 / 2` bound
  are Theorem 4 of H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin, and B. Vöcking,
  "Uncoordinated two-sided matching markets", SIAM J. Comput. 40(1) (2011), 92-106 (with the
  better-response Phase 1 variant noted by Á. Cseh and M. Skutella, IJGT 2019, arXiv:1211.2169).
- For `k = 1` with general incomplete preference lists and ties, the same two-phase
  better-response / best-response algorithm and `2 * |L| * |R|` bound appear in Theorem 3.1 of
  M. Hoefer and L. Wagner, "Matching Dynamics with Constraints", WINE 2014 / arXiv:1409.4304
  (journal version with D. Vaz in Artificial Intelligence 262, 2018, setting the social network
  `L = E`).
- Other `k = 1` bounds: A. E. Roth and J. H. Vande Vate (Econometrica 1990) proved finite
  sequences (allowing ties with arbitrary tie-breaking, without an explicit length bound; extended
  to weak preferences without odd rings by K.-S. Chung, GEB 2000), P. Biró and G. Norman (IJGT
  2013, Section 2) gave an `m * n` bound for `n` vertices and `m` edges, and V. K. Garg and C. Hu
  (SSS 2023, arXiv:2007.07121) gave an `O(m ^ 2)` proposal-vector lattice traversal.
- The `k`-blocking model comes from A. Fanelli and L. Moscardelli, "Approximately Stable Matching",
  ECAI 2025 (`doi:10.3233/FAIA251234`), which does not prove a weak-convergence or bipartite
  path-length bound for `k ≥ 2`. This file adds the Lean formalization and extends the
  `2 * |L| * |R| ≤ n ^ 2 / 2` bound to every `k ≥ 1` (including `k ≥ 2` additive rank-gap
  blocking pairs, where the improvement relation is a semiorder rather than a weak order) and
  arbitrary `rank : α → α → ℕ`.

## Scope and limits

- Guarantees that from each acceptable start matching `μ₀`, some `k`-stable matching is reached
  within `Fintype.card α ^ 2 / 2` moves; it does not bound the distance to a prescribed reachable
  `k`-stable matching.
- Requires `1 ≤ k`, a proper 2-coloring (or `G.IsBipartite`), and `IsAcceptable G μ₀`.
- Gives only an upper bound on sequence length; it makes no claim about worst-case or random
  dynamics length, no claim of optimality of the constant `1 / 2`, and no statement about the
  complexity of any decision problem.
-/

namespace Roommates.Convergence.BipartiteShort

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Existence of a `k`-dynamics of exact length `h` from `μ` to `μ'`. -/
private def KReachableIn (G : SimpleGraph α) (rank : α → α → ℕ) (k h : ℕ)
    (μ μ' : Matching α) : Prop :=
  ∃ σ : Fin (h + 1) → Matching α, IsKDynamics G rank k σ ∧ σ 0 = μ ∧ σ (Fin.last h) = μ'

/-- Number of vertices of color `col` strictly preferred by `u` over its current partner `μ u`. -/
private def betterOpp (c : α → Bool) (col : Bool) (rank : α → α → ℕ) (μ : Matching α)
    (u : α) : ℕ :=
  (Finset.univ.filter (fun v => c v = col ∧ rank u v < rank u (μ.val u))).card

/-- Phase 1 potential: sum of `betterOpp` over matched left-side (`c u = false`) vertices. -/
private def phase1Pot (c : α → Bool) (rank : α → α → ℕ) (μ : Matching α) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u => c u = false ∧ μ.val u ≠ u), betterOpp c true rank μ u

/-- Phase 2 potential: sum of `betterOpp` over all right-side (`c r = true`) vertices. -/
private def phase2Pot (c : α → Bool) (rank : α → α → ℕ) (μ : Matching α) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r => c r = true), betterOpp c false rank μ r

/-- Phase 2 invariant: no matched left-side vertex belongs to a `k`-blocking pair. -/
private def NoMatchedLeftBlocks (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (c : α → Bool) (μ : Matching α) : Prop :=
  ∀ w : α, c w = false → μ.val w ≠ w → ∀ r : α, ¬ IsKBlockingPair G rank k μ w r

omit [Fintype α] in
private theorem kReachableIn_refl {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ}
    {μ : Matching α} (hacc : IsAcceptable G μ) :
    KReachableIn G rank k 0 μ μ :=
  ⟨fun _ => μ, ⟨hacc, fun t => Fin.elim0 t⟩, rfl, rfl⟩

omit [Fintype α] in
private theorem kReachableIn_head {G : SimpleGraph α} {rank : α → α → ℕ} {k h : ℕ}
    {μ μ₁ μ' : Matching α} (hstep : KBlockingStep G rank k μ μ₁)
    (hreach : KReachableIn G rank k h μ₁ μ') :
    KReachableIn G rank k (h + 1) μ μ' := by
  obtain ⟨σ, ⟨_, hsteps⟩, h0, hlast⟩ := hreach
  refine ⟨Fin.cons μ σ, ⟨hstep.1, fun t => ?_⟩, rfl, by simpa [Fin.last] using hlast⟩
  refine Fin.cases ?_ (fun i => ?_) t
  · simpa [h0] using hstep
  · simpa [Fin.cons_succ] using hsteps i

omit [Fintype α] in
private theorem kReachableIn_trans {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    ∀ {h₁ h₂ : ℕ} {μ₀ μ₁ μ₂ : Matching α},
      KReachableIn G rank k h₁ μ₀ μ₁ →
      KReachableIn G rank k h₂ μ₁ μ₂ →
      KReachableIn G rank k (h₁ + h₂) μ₀ μ₂
  | 0, h₂, μ₀, μ₁, μ₂, h1, h2 => by
      obtain ⟨σ₁, _, h0, hlast⟩ := h1
      have heq : μ₀ = μ₁ := h0.symm.trans (by simpa using hlast)
      subst heq
      simpa using h2
  | h₁ + 1, h₂, μ₀, μ₁, μ₂, h1, h2 => by
      obtain ⟨σ₁, ⟨_, hsteps⟩, h0, hlast⟩ := h1
      have hstep0 : KBlockingStep G rank k μ₀ (σ₁ (1 : Fin (h₁ + 2))) := by
        simpa [h0] using hsteps 0
      have htail : KReachableIn G rank k h₁ (σ₁ (1 : Fin (h₁ + 2))) μ₁ := by
        refine ⟨fun i => σ₁ i.succ, ⟨hstep0.isAcceptable_right, fun t => ?_⟩, rfl, ?_⟩
        · simpa using hsteps t.succ
        · simpa using hlast
      have hrest := kReachableIn_trans htail h2
      have hcomb := kReachableIn_head hstep0 hrest
      rwa [Nat.succ_add]
private theorem two_mul_prod_le_sq_div_two (a b : ℕ) : 2 * (a * b) ≤ (a + b) ^ 2 / 2 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  have haux : ∀ x d : ℕ, 4 * ((x + d) * x) ≤ (x + d + x) ^ 2 := by
    intro x d
    rw [Nat.pow_two]
    have h1 : (x + d + x) * (x + d + x) =
        4 * (x * x) + 4 * (d * x) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm x d]
      omega
    have h2 : 4 * ((x + d) * x) = 4 * (x * x) + 4 * (d * x) := by
      rw [Nat.add_mul, Nat.mul_add]
    omega
  by_cases hab : b ≤ a
  · have h := haux b (a - b)
    rw [Nat.add_sub_of_le hab] at h
    omega
  · have hba : a ≤ b := by omega
    have h := haux a (b - a)
    rw [Nat.add_sub_of_le hba] at h
    rw [Nat.mul_comm a b, Nat.add_comm a b]
    omega

omit [DecidableEq α] in
private theorem card_false_add_card_true (c : α → Bool) :
    (Finset.univ.filter (fun u => c u = false)).card +
      (Finset.univ.filter (fun v => c v = true)).card = Fintype.card α := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
    (p := fun u => c u = false)
  have htrue : (Finset.univ.filter (fun v => ¬ c v = false)) =
      Finset.univ.filter (fun v => c v = true) := by
    ext v; cases c v <;> simp
  rw [htrue, Finset.card_univ] at h
  exact h

omit [DecidableEq α] in
private theorem betterOpp_lt_of_improve {c : α → Bool} {col : Bool} {rank : α → α → ℕ}
    {k : ℕ} (hk : 1 ≤ k) {μ μ' : Matching α} {u v : α}
    (hcv : c v = col) (hμ' : μ'.val u = v) (himp : rank u v + k ≤ rank u (μ.val u)) :
    betterOpp c col rank μ' u < betterOpp c col rank μ u := by
  unfold betterOpp
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [hμ'] at hz
    exact ⟨hz.1, by omega⟩
  · intro heq
    have hmem : v ∈ Finset.univ.filter (fun z => c z = col ∧ rank u z < rank u (μ.val u)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcv, by omega⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hμ'] at hmem
    exact Nat.lt_irrefl _ hmem.2

omit [DecidableEq α] in
private theorem betterOpp_le_card_color (c : α → Bool) (col : Bool) (rank : α → α → ℕ)
    (μ : Matching α) (u : α) :
    betterOpp c col rank μ u ≤ (Finset.univ.filter (fun v => c v = col)).card := by
  unfold betterOpp
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.1

private theorem phase1Pot_le (c : α → Bool) (rank : α → α → ℕ) (μ : Matching α) :
    phase1Pot c rank μ ≤
      (Finset.univ.filter (fun u => c u = false)).card *
        (Finset.univ.filter (fun v => c v = true)).card := by
  unfold phase1Pot
  calc ∑ u ∈ Finset.univ.filter (fun u => c u = false ∧ μ.val u ≠ u), betterOpp c true rank μ u
      ≤ ∑ _u ∈ Finset.univ.filter (fun u => c u = false ∧ μ.val u ≠ u),
          (Finset.univ.filter (fun v => c v = true)).card :=
        Finset.sum_le_sum fun u _ => betterOpp_le_card_color c true rank μ u
    _ = (Finset.univ.filter (fun u => c u = false ∧ μ.val u ≠ u)).card *
          (Finset.univ.filter (fun v => c v = true)).card := by
        simp [Finset.sum_const]
    _ ≤ (Finset.univ.filter (fun u => c u = false)).card *
          (Finset.univ.filter (fun v => c v = true)).card := by
        refine Nat.mul_le_mul_right _ (Finset.card_le_card fun u hu => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.1

omit [DecidableEq α] in
private theorem phase2Pot_le (c : α → Bool) (rank : α → α → ℕ) (μ : Matching α) :
    phase2Pot c rank μ ≤
      (Finset.univ.filter (fun u => c u = false)).card *
        (Finset.univ.filter (fun v => c v = true)).card := by
  unfold phase2Pot
  calc ∑ r ∈ Finset.univ.filter (fun r => c r = true), betterOpp c false rank μ r
      ≤ ∑ _r ∈ Finset.univ.filter (fun r => c r = true),
          (Finset.univ.filter (fun u => c u = false)).card :=
        Finset.sum_le_sum fun r _ => betterOpp_le_card_color c false rank μ r
    _ = (Finset.univ.filter (fun r => c r = true)).card *
          (Finset.univ.filter (fun u => c u = false)).card := by
        simp [Finset.sum_const]
    _ = (Finset.univ.filter (fun u => c u = false)).card *
          (Finset.univ.filter (fun v => c v = true)).card := Nat.mul_comm _ _

private theorem phase1_step {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ : Matching α} (hacc : IsAcceptable G μ)
    (hnot : ¬ NoMatchedLeftBlocks G rank k c μ) :
    ∃ μ₁ : Matching α, KBlockingStep G rank k μ μ₁ ∧
      phase1Pot c rank μ₁ < phase1Pot c rank μ := by
  unfold NoMatchedLeftBlocks at hnot
  push_neg at hnot
  obtain ⟨w, hcw, hwmatch, m, hblk⟩ := hnot
  have hadj : G.Adj w m := hblk.1
  have hneq : μ.val w ≠ m := hblk.2.1
  have hwm_ne : w ≠ m := G.ne_of_adj hadj
  have hcm : c m = true := by
    have hne := hc w m hadj
    cases h : c m <;> simp_all
  have hcμw : c (μ.val w) = true := by
    have hadj' : G.Adj w (μ.val w) := (hacc w).resolve_left hwmatch
    have hne := hc w (μ.val w) hadj'
    cases h : c (μ.val w) <;> simp_all
  let μ₁ := blockingMove μ hwm_ne hneq
  have hstep : KBlockingStep G rank k μ μ₁ := ⟨hacc, w, m, hblk, rfl⟩
  have hμ₁_w : μ₁.val w = m := blockingMove_apply_left μ hwm_ne hneq
  have hother : ∀ {u : α}, c u = false → μ₁.val u ≠ u → u ≠ w → μ₁.val u = μ.val u := by
    intro u hcu hu1 huw
    have hum : u ≠ m := fun h => by rw [h, hcm] at hcu; cases hcu
    have huμw : u ≠ μ.val w := fun h => by rw [h, hcμw] at hcu; cases hcu
    have huμm : u ≠ μ.val m := by
      intro h
      apply hu1
      change blockingMoveFun μ w m u = u
      rw [blockingMoveFun, if_neg huw, if_neg hum, if_pos (Or.inr h)]
    exact blockingMove_apply_other μ hwm_ne hneq huw hum huμw huμm
  refine ⟨μ₁, hstep, ?_⟩
  unfold phase1Pot
  let S := Finset.univ.filter (fun u => c u = false ∧ μ.val u ≠ u)
  let S₁ := Finset.univ.filter (fun u => c u = false ∧ μ₁.val u ≠ u)
  have hw_in : w ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, hμ₁_w]
    exact ⟨hcw, hwm_ne.symm⟩
  have hsub : S₁ ⊆ S := by
    intro u hu
    simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huw : u = w
    · subst huw; exact ⟨hcw, hwmatch⟩
    · refine ⟨hu.1, ?_⟩
      rw [← hother hu.1 hu.2 huw]
      exact hu.2
  have hlt1 : ∑ u ∈ S₁, betterOpp c true rank μ₁ u < ∑ u ∈ S₁, betterOpp c true rank μ u := by
    refine Finset.sum_lt_sum (fun u hu => ?_) ⟨w, hw_in, ?_⟩
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      by_cases huw : u = w
      · subst huw
        exact Nat.le_of_lt (betterOpp_lt_of_improve hk hcm hμ₁_w hblk.2.2.1)
      · unfold betterOpp
        rw [hother hu.1 hu.2 huw]
    · exact betterOpp_lt_of_improve hk hcm hμ₁_w hblk.2.2.1
  exact lt_of_lt_of_le hlt1 (Finset.sum_le_sum_of_subset hsub)

private theorem phase1_run {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ (m : ℕ) (μ : Matching α), phase1Pot c rank μ = m → IsAcceptable G μ →
      ∃ (h : ℕ) (μ' : Matching α), h ≤ m ∧ KReachableIn G rank k h μ μ' ∧
        IsAcceptable G μ' ∧ NoMatchedLeftBlocks G rank k c μ' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro μ hm hacc
    by_cases hinv : NoMatchedLeftBlocks G rank k c μ
    · exact ⟨0, μ, Nat.zero_le _, kReachableIn_refl hacc, hacc, hinv⟩
    · obtain ⟨μ₁, hstep, hlt⟩ := phase1_step hk hc hacc hinv
      have hlt' : phase1Pot c rank μ₁ < m := hm ▸ hlt
      obtain ⟨h', μ', hle, hreach, hacc', hinv'⟩ :=
        ih (phase1Pot c rank μ₁) hlt' μ₁ rfl hstep.isAcceptable_right
      exact ⟨h' + 1, μ', by omega, kReachableIn_head hstep hreach, hacc', hinv'⟩

private theorem phase2_step {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ : Matching α} (hacc : IsAcceptable G μ)
    (hinv : NoMatchedLeftBlocks G rank k c μ)
    (hnot : ¬ IsKStable G rank k μ) :
    ∃ μ₁ : Matching α, KBlockingStep G rank k μ μ₁ ∧
      NoMatchedLeftBlocks G rank k c μ₁ ∧
      phase2Pot c rank μ₁ < phase2Pot c rank μ := by
  classical
  have hex : ∃ u v, IsKBlockingPair G rank k μ u v := by
    by_contra h; push_neg at h; exact hnot ⟨hacc, h⟩
  obtain ⟨u₀, v₀, hblk0⟩ := hex
  have hexL : ∃ w m, c w = false ∧ IsKBlockingPair G rank k μ w m := by
    have hne := hc u₀ v₀ hblk0.1
    cases hcu : c u₀
    · exact ⟨u₀, v₀, hcu, hblk0⟩
    · have hcv : c v₀ = false := by cases hv : c v₀ <;> simp_all
      exact ⟨v₀, u₀, hcv, hblk0.1.symm, fun h => hblk0.2.1 (by rw [← h, μ.2]),
        hblk0.2.2.2, hblk0.2.2.1⟩
  obtain ⟨w, m₀, hcw, hblkm₀⟩ := hexL
  have hwsing : μ.val w = w := by
    by_contra h; exact hinv w hcw h m₀ hblkm₀
  let B := Finset.univ.filter (fun r => IsKBlockingPair G rank k μ w r)
  have hBne : B.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblkm₀⟩⟩
  obtain ⟨mstar, hmstar_mem, hmstar_min⟩ := Finset.exists_min_image B (fun r => rank w r) hBne
  have hblk : IsKBlockingPair G rank k μ w mstar := (Finset.mem_filter.mp hmstar_mem).2
  have hadj : G.Adj w mstar := hblk.1
  have hneq : μ.val w ≠ mstar := hblk.2.1
  have hwm_ne : w ≠ mstar := G.ne_of_adj hadj
  have hcm : c mstar = true := by
    have hne := hc w mstar hadj
    cases h : c mstar <;> simp_all
  let μ₁ := blockingMove μ hwm_ne hneq
  have hstep : KBlockingStep G rank k μ μ₁ := ⟨hacc, w, mstar, hblk, rfl⟩
  have hμ₁_w : μ₁.val w = mstar := blockingMove_apply_left μ hwm_ne hneq
  have hμ₁_m : μ₁.val mstar = w := blockingMove_apply_right μ hwm_ne hneq
  have hright_other : ∀ {r : α}, c r = true → r ≠ mstar → μ₁.val r = μ.val r := by
    intro r hcr hrm
    have hrw : r ≠ w := fun h => by rw [h, hcw] at hcr; cases hcr
    have hrμw : r ≠ μ.val w := by rwa [hwsing]
    have hrμm : r ≠ μ.val mstar := by
      by_cases hms : μ.val mstar = mstar
      · rwa [hms]
      · have hadj' : G.Adj mstar (μ.val mstar) := (hacc mstar).resolve_left hms
        have hne := hc mstar (μ.val mstar) hadj'
        intro h; rw [← h] at hne; exact hne (by rw [hcm, hcr])
    exact blockingMove_apply_other μ hwm_ne hneq hrw hrm hrμw hrμm
  have hinv₁ : NoMatchedLeftBlocks G rank k c μ₁ := by
    intro u hcu hu1 r huv
    have hcr : c r = true := by
      have hne := hc u r huv.1
      cases h : c r <;> simp_all
    by_cases huw : u = w
    · subst huw
      have hrm : r ≠ mstar := fun h => huv.2.1 (by rw [hμ₁_w, h])
      have hμ₁r : μ₁.val r = μ.val r := hright_other hcr hrm
      have hblk_wr : IsKBlockingPair G rank k μ u r := by
        refine ⟨huv.1, ?_, ?_, ?_⟩
        · rw [hwsing]; exact G.ne_of_adj huv.1
        · have h1 := huv.2.2.1; rw [hμ₁_w] at h1; have h2 := hblk.2.2.1; omega
        · have h1 := huv.2.2.2; rwa [hμ₁r] at h1
      have hmin := hmstar_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_wr⟩)
      have h1 := huv.2.2.1; rw [hμ₁_w] at h1; omega
    · have hum : u ≠ mstar := fun h => by rw [h, hcm] at hcu; cases hcu
      have huμw : u ≠ μ.val w := by rwa [hwsing]
      have huμm : u ≠ μ.val mstar := by
        intro h; apply hu1
        change blockingMoveFun μ w mstar u = u
        rw [blockingMoveFun, if_neg huw, if_neg hum, if_pos (Or.inr h)]
      have hμ₁u : μ₁.val u = μ.val u := blockingMove_apply_other μ hwm_ne hneq huw hum huμw huμm
      have hu_match : μ.val u ≠ u := by rwa [← hμ₁u]
      by_cases hrm : r = mstar
      · subst hrm
        have hμu_ne : μ.val u ≠ r := fun h => huμm (by rw [← h, μ.2 u])
        exact hinv u hcu hu_match r ⟨huv.1, hμu_ne,
          by have h1 := huv.2.2.1; rwa [hμ₁u] at h1,
          by have h1 := huv.2.2.2; rw [hμ₁_m] at h1; have h2 := hblk.2.2.2; omega⟩
      · have hμ₁r : μ₁.val r = μ.val r := hright_other hcr hrm
        exact hinv u hcu hu_match r ⟨huv.1, by rw [← hμ₁u]; exact huv.2.1,
          by have h1 := huv.2.2.1; rwa [hμ₁u] at h1,
          by have h1 := huv.2.2.2; rwa [hμ₁r] at h1⟩
  refine ⟨μ₁, hstep, hinv₁, ?_⟩
  unfold phase2Pot
  refine Finset.sum_lt_sum (fun r hr => ?_)
    ⟨mstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm⟩,
      betterOpp_lt_of_improve hk hcw hμ₁_m hblk.2.2.2⟩
  have hcr : c r = true := (Finset.mem_filter.mp hr).2
  by_cases hrm : r = mstar
  · subst hrm; exact Nat.le_of_lt (betterOpp_lt_of_improve hk hcw hμ₁_m hblk.2.2.2)
  · unfold betterOpp; rw [hright_other hcr hrm]

private theorem phase2_run {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ (m : ℕ) (μ : Matching α), phase2Pot c rank μ = m → IsAcceptable G μ →
      NoMatchedLeftBlocks G rank k c μ →
      ∃ (h : ℕ) (μ' : Matching α), h ≤ m ∧ KReachableIn G rank k h μ μ' ∧
        IsKStable G rank k μ' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro μ hm hacc hinv
    by_cases hstab : IsKStable G rank k μ
    · exact ⟨0, μ, Nat.zero_le _, kReachableIn_refl hacc, hstab⟩
    · obtain ⟨μ₁, hstep, hinv₁, hlt⟩ := phase2_step hk hc hacc hinv hstab
      have hlt' : phase2Pot c rank μ₁ < m := hm ▸ hlt
      obtain ⟨h', μ', hle, hreach, hstab'⟩ :=
        ih (phase2Pot c rank μ₁) hlt' μ₁ rfl hstep.isAcceptable_right hinv₁
      exact ⟨h' + 1, μ', by omega, kReachableIn_head hstep hreach, hstab'⟩

/-- On any finite simple graph `G` with a proper 2-coloring `c`, for every `rank : α → α → ℕ`,
every `k ≥ 1`, and every acceptable start matching `μ₀`, there exists a `k`-dynamics of length at
most `Fintype.card α ^ 2 / 2` starting at `μ₀` and ending at a `k`-stable matching. -/
theorem kStable_reached_short_of_two_coloring (G : SimpleGraph α) (rank : α → α → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (c : α → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 2 ∧ IsKDynamics G rank k σ ∧ σ 0 = μ₀ ∧
      IsKStable G rank k (σ (Fin.last h)) := by
  obtain ⟨h₁, μ₁, hh₁, hreach₁, hacc₁, hinv₁⟩ := phase1_run hk hc _ μ₀ rfl hacc
  obtain ⟨h₂, μ₂, hh₂, hreach₂, hstab₂⟩ := phase2_run hk hc _ μ₁ rfl hacc₁ hinv₁
  obtain ⟨σ, hdyn, h0, hlast⟩ := kReachableIn_trans hreach₁ hreach₂
  have hp1 := phase1Pot_le c rank μ₀
  have hp2 := phase2Pot_le c rank μ₁
  have hsum := card_false_add_card_true c
  have hprod := two_mul_prod_le_sq_div_two
    (Finset.univ.filter (fun u => c u = false)).card
    (Finset.univ.filter (fun v => c v = true)).card
  rw [hsum] at hprod
  refine ⟨h₁ + h₂, σ, by omega, hdyn, h0, hlast.symm ▸ hstab₂⟩

/-- On any finite bipartite simple graph `G`, for every `rank : α → α → ℕ`, every `k ≥ 1`, and
every acceptable start matching `μ₀`, there exists a `k`-dynamics of length at most
`Fintype.card α ^ 2 / 2` starting at `μ₀` and ending at a `k`-stable matching. -/
theorem kStable_reached_short_of_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 2 ∧ IsKDynamics G rank k σ ∧ σ 0 = μ₀ ∧
      IsKStable G rank k (σ (Fin.last h)) := by
  obtain ⟨col⟩ := hbip
  refine kStable_reached_short_of_two_coloring G rank hk (fun v => decide ((col v).val = 1))
    (fun u v hadj => ?_) hacc
  have hne : col u ≠ col v := col.valid hadj
  have hu := (col u).isLt
  have hv := (col v).isLt
  intro hceq
  apply hne
  apply Fin.ext
  have hiff : (col u).val = 1 ↔ (col v).val = 1 := by
    have := congrArg (fun b => b = true) hceq
    simpa [decide_eq_true_eq] using this
  by_cases h1 : (col u).val = 1
  · have h2 := hiff.mp h1; omega
  · have h2 : (col v).val ≠ 1 := fun h => h1 (hiff.mpr h)
    omega

end Roommates.Convergence.BipartiteShort
