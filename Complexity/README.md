# Complexity: for each fixed `k ≥ 2`, a `k`-stable matching is NP-complete to decide

Added on 2026-12-01 (`NPComplete.lean`, `NPCompleteBounded.lean`); a second set was added on
2026-12-02 (`DegreeBoundary.lean`, `Inapprox.lean`). The first set uses only the definitions of
`RoommatesGraph/Defs.lean` and `RoommatesEven/Upstream.lean`. The second set imports Parts 1
and 2 (`RoommatesGraph.Main`, `RoommatesGraph.HighDegSharp`, `RoommatesEven.Main`). A third set
was added on 2026-12-03 (`DegreeRestrictions.lean`, `DegreeGap.lean`, `CompleteWindow.lean`,
`DegreeBoundaryGap.lean`); it imports Part 2 and the second set. `Parameterized.lean` was added
on 2026-12-04; it imports only Part 2. `FixedWindow.lean` was added on the same day; it imports
`CompleteWindow.lean` and Part 2. `FixedWindowExtremal.lean` was added on the same day; it
imports `FixedWindow.lean` and Mathlib's Tutte theorem. `FixedWindowStructure.lean` was added on
the same day; it imports `FixedWindowExtremal.lean`.

## The problem

Fanelli and Moscardelli (*Approximately Stable Matching*, ECAI 2025,
[doi:10.3233/FAIA251234](https://doi.org/10.3233/FAIA251234)) call a matching `k`-stable when no
two agents can both gain at least `k` rank positions by leaving their partners for each other.
A single agent has the rank after the last entry of its list. For `k = 1` this is the stable
roommates problem, for which Irving (1985) gave a polynomial-time algorithm.

The decision problem: given a strict preference profile, is there a `k`-stable matching? The
last section of the paper lists its complexity as an open problem.

## What is proved in Lean

For each fixed `k ≥ 2` there is a reduction from 3-SAT: a formula `φ` with `n` variables and `m`
clauses gives an instance that has a `k`-stable matching exactly when `φ` is satisfiable. There
are three versions.

```lean
namespace Roommates.Complexity

-- Incomplete lists (an acceptability graph).
theorem exists_isKStable_incomplete_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (V φ k),
        IsKStable (graphInc φ (by omega)) (profileInc φ (by omega)).rank k μ) ↔
      φ.Satisfiable

-- Complete lists (the complete graph), with the `CompleteProfile` of Part 1.
theorem exists_isKStable_completeProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Fin (Fintype.card (V φ k))),
        IsKStable ⊤ (completeProfileOfFormula φ (by omega)).partnerRank k μ) ↔
      φ.Satisfiable

-- The size of both instances.
theorem card_V_eq (φ : Formula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (V φ k) = 4 * φ.numVars + 12 * φ.clauses.length + 4 * k - 2

end Roommates.Complexity

namespace Roommates.Complexity.Bounded

-- Incomplete lists with maximum degree at most `3k + 2` (at most 8 for `k = 2`).
theorem exists_isKStable_bounded_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (VBdd φ k), IsKStable (graphBdd φ hk) (profileBdd φ hk).rank k μ) ↔
      φ.Satisfiable

theorem graphBdd_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (x : VBdd φ k) :
    (graphBdd φ hk).degree x ≤ 3 * k + 2

theorem card_VBdd_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (VBdd φ k) = (4 * k - 1) * (4 * φ.numVars + 12 * φ.clauses.length)

end Roommates.Complexity.Bounded
```

`Formula` is a 3-CNF formula: a number of variables and a list of clauses with three literals
each. `Formula.Satisfiable` is the usual definition. Each file defines the same `Formula` in
its own namespace, because the files do not import each other.

## Second set: the degree boundary, and `k` linear in `N`

**Maximum degree `2k` is the boundary.** With maximum degree at most `2k - 1` a `k`-stable
matching always exists (the degree theorem of Part 2). With maximum degree at most `2k` there
is a reduction from 3-SAT for each `k ≥ 2`; for `k = 2` the degree is 4. The first set has
`3k + 2`.

```lean
namespace Roommates.Complexity.DegreeBoundary

theorem degree_dichotomy_below {k : ℕ} (hk : 1 ≤ k) {α : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (hΔ : ∀ v, G.degree v ≤ 2 * k - 1) :
    ∃ μ : Matching α, IsKStable G p.rank k μ

theorem exists_isKStable_deg2k_iff {k : ℕ} (hk : 2 ≤ k) (φ : Formula) :
    (∃ μ : Matching (VDeg2k φ k), IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) ↔
      φ.Satisfiable

theorem deg2kGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : VDeg2k φ k) :
    (deg2kGraph φ k).degree v ≤ 2 * k

theorem card_VDeg2k_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (VDeg2k φ k) ≤ 27 * φ.clauses.length * (1 + (2 * k - 2) * (2 * k))

end Roommates.Complexity.DegreeBoundary
```

**Complete lists: a gap between 2 and `g`, and `k` linear in `N`.** For a formula with `m`
clauses and each `g ≥ 2` there is a complete profile on `N = 2g + 27m` agents with: if the
formula is satisfiable, a 2-stable matching exists; if a `g`-stable matching exists, the
formula is satisfiable. With `g` chosen linear in `m`, this gives the reduction for
`k = ⌊aN/b⌋` for each rational `a/b < 1/2`, on the instances of the construction. `1/2` is the
limit: `k = (N - 1) / 2` is always sufficient for `N ≥ 7` (Part 1).

```lean
namespace Roommates.Complexity.Inapprox

theorem inapprox_gap (φ : Formula) {g : ℕ} (hg : 2 ≤ g) :
    (φ.Satisfiable →
      ∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
        IsKStable ⊤ (inapproxProfile φ hg).partnerRank 2 μ) ∧
    ((∃ μ : Matching (Fin (2 * g + 27 * φ.clauses.length)),
        IsKStable ⊤ (inapproxProfile φ hg).partnerRank g μ) →
      φ.Satisfiable)

-- linearG a b m = b + 2 + 27 * a * m
theorem linear_threshold_iff (φ : Formula) {a b : ℕ} (ha : 0 < a) (hab : 2 * a < b) :
    let g := linearG a b φ.clauses.length
    let N := 2 * g + 27 * φ.clauses.length
    (∃ μ : Matching (Fin N),
      IsKStable ⊤ (inapproxProfile φ (linearG_ge_two a b φ.clauses.length)).partnerRank
        ((a * N) / b) μ) ↔
    φ.Satisfiable

theorem always_yes_at_half {N : ℕ} (hN : 7 ≤ N) (p : CompleteProfile N) :
    ∃ μ : Matching (Fin N), IsKStable ⊤ p.partnerRank ((N - 1) / 2) μ

end Roommates.Complexity.Inapprox
```

What follows from the gap, with the three facts of the next section and the assumption
P ≠ NP: no polynomial-time algorithm separates the instances where `k = 2` is sufficient from
the instances where no `k ≤ cN` is sufficient, for each fixed rational `c < 1/2`. So the least
sufficient `k` of an instance cannot be approximated within a factor `(1/4 - ε)N`.

## Third set: graph classes at the degree boundary, and a window below `(N - 1) / 2`

Added on 2026-12-03. 22 statements in the audit file.

**Triangle-free and 3-colourable graphs (`DegreeRestrictions.lean`).** The reduction at maximum
degree `2k` holds on graphs that have no triangle and a proper colouring with 3 colours.

```lean
namespace Roommates.Complexity.DegreeRestrictions

theorem exists_isKStable_triFree_iff {k : ℕ} (hk : 2 ≤ k) (φ : Formula) :
    (∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) ↔ φ.Satisfiable

theorem triFreeGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (v : VTriFree φ k) :
    (triFreeGraph φ k).degree v ≤ 2 * k

theorem triFreeGraph_triangle_free (φ : Formula) (k : ℕ) :
    ∀ a b c : VTriFree φ k,
      ¬ ((triFreeGraph φ k).Adj a b ∧ (triFreeGraph φ k).Adj b c ∧ (triFreeGraph φ k).Adj c a)

-- `triFreeColor : VTriFree φ k → Fin 3`
theorem triFreeGraph_three_colorable (φ : Formula) (k : ℕ) :
    ∀ u v : VTriFree φ k, (triFreeGraph φ k).Adj u v → triFreeColor u ≠ triFreeColor v

theorem card_VTriFree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (VTriFree φ k) ≤ 35 * φ.clauses.length * (1 + (2 * k - 2) * (6 * k - 6))
```

With 2 colours the answer is always yes, by Part 2: `exists_isKStable_of_bipartite` (each
bipartite graph, each `k ≥ 1`) and `exists_isKStable_of_maxDeg_bipartite` (maximum degree at
most `2k`, and the vertices of degree `2k` span a bipartite graph). So at maximum degree `2k`:
with 2 colours a `k`-stable matching always exists; with 3 colours and no triangle the
decision problem is NP-complete, given the three facts of the next section.

**The gap on these graphs (`DegreeGap.lean`).** On the same instances a satisfiable formula
gives a 2-stable matching, and an unsatisfiable formula gives an instance with no `k`-stable
matching and with a `(k + 1)`-stable matching.

```lean
namespace Roommates.Complexity.DegreeGap

theorem exists_isKStable_deg2kGap_iff (φ : Formula) {k r : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hrk : r ≤ k) :
    (∃ μ : Matching (VTriFree φ k),
      IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank r μ) ↔ φ.Satisfiable

theorem deg2k_unsat_exact_ceiling (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    (¬ ∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank k μ) ∧
    (∃ μ : Matching (VTriFree φ k),
        IsKStable (triFreeGraph φ k) (triFreeProfile φ hk).rank (k + 1) μ)
```

With the three facts and P ≠ NP: on these graphs no polynomial-time algorithm separates the
instances where `k = 2` is sufficient from those where the least sufficient `k` is
`k + 1 = (Δ + 2) / 2`.

**The same gap with no graph restriction (`DegreeBoundaryGap.lean`).** The instance of
`DegreeBoundary.lean` (second set) has the same gap: this file adds the 2-stable matching for a
satisfiable formula; the other half was in the second set.

```lean
namespace Roommates.Complexity.DegreeBoundaryGap

theorem exists_isKStable_deg2k_range_iff (φ : Formula) {k r : ℕ}
    (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hrk : r ≤ k) :
    (∃ μ : Matching (VDeg2k φ k),
      IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank r μ) ↔ φ.Satisfiable

theorem deg2k_boundary_unsat_exact_ceiling (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hunsat : ¬ φ.Satisfiable) :
    (¬ ∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank k μ) ∧
    (∃ μ : Matching (VDeg2k φ k),
        IsKStable (deg2kGraph φ k) (deg2kProfile φ hk).rank (k + 1) μ)
```

**A window below `(N - 1) / 2` for complete lists (`CompleteWindow.lean`): a corollary.** This
part is a short arithmetic corollary of `inapprox_gap` and `always_yes_at_half` of the second
set. It has no new gadget.

```lean
namespace Roommates.Complexity.CompleteWindow

theorem exists_isKStable_sublinear_window_iff (φ : Formula) {d : ℕ} (hd : 2 ≤ d) :
    let φ' := padOddFormula φ
    let T := windowT φ
    let g := windowG φ d
    let N := 2 * g + 27 * φ'.clauses.length
    let hg := windowG_ge_two φ hd
    (T ^ d ≤ N ∧ N < (T + 1) ^ d ∧ N ≤ (14 * (φ.clauses.length + 1)) ^ d + 1) ∧
    ((∃ μ : Matching (Fin N),
      IsKStable ⊤ (inapproxProfile φ' hg).partnerRank ((N - 1) / 2 - T) μ) ↔
      φ.Satisfiable)
```

In words: for each fixed `d ≥ 2`, the reduction reaches `k = (N - 1) / 2 - T` with
`T^d ≤ N < (T + 1)^d`, a distance of about `N^(1/d)` below the value `(N - 1) / 2` at which
the answer is always yes. Its limits: it reaches only the sizes `N` in `{T^d, T^d + 1}` with
`T = (27m' - 1) / 2` (for `d = 2`: 169, 1601, 4489, …), not each `N`; and the case of a fixed
distance (`k = (N - 1) / 2 - t` for a constant `t ≥ 1`) is open (the section on
`FixedWindow.lean` below limits the instances with the answer "no" there).

The file also has two sufficient conditions for complete lists
(`exists_isKStable_of_mutualTopK_cover`, `exists_isKStable_of_bottomAvoid`; both are close to
lemmas of other authors and of Part 1, with credits in the module comment) and
`padBank_card_ge_two_mul`, which is a limit of one proof method and not a statement on the
complexity of the problem.

## A core for a small vertex cover (`Parameterized.lean`)

Added on 2026-12-04. 5 statements in the audit file. The problem is NP-complete for each fixed
`k ≥ 2` (above). This file shows what a small vertex cover gives.

Let `S` be a vertex cover of `G` with `τ` vertices. `vcCore G p k S` takes, for each `s` in `S`,
the first `τ` neighbours of `s` outside `S` in the list of `s`, and the first `τ + 1` neighbours
`u` of `s` outside `S` that gain at least `k` positions when they leave the single state for `s`.

```lean
namespace Roommates.Complexity.Parameterized

theorem card_vcCore_le (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (S : Finset α) :
    (vcCore G p k S).card ≤ 2 * S.card ^ 2 + S.card

theorem exists_isKStable_iff_vcCore {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) :
    let C := S ∪ vcCore G p k S
    (∃ μ : Matching α, IsKStable G p.rank k μ) ↔
    (∃ μ : Matching α,
      (∀ x, x ∉ C → μ.1 x = x) ∧
      (∀ x, μ.1 x = x ∨ G.Adj x (μ.1 x)) ∧
      (∀ i ∈ C, ∀ j ∈ C, ¬ IsKBlockingPair G p.rank k μ i j))

theorem vc_always_yes_of_le_k {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (S : Finset α) (hI : ∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) (hcard : S.card ≤ k) :
    ∃ μ : Matching α, IsKStable G p.rank k μ
```

In words: a `k`-stable matching exists exactly when some matching that uses only the at most
`2τ² + 2τ` vertices of `C = S ∪ vcCore` has no `k`-blocking pair inside `C`. The bound does not
depend on `k` or on the degrees. `vc_always_yes_of_le_k` (the answer is yes when `τ ≤ k`) is a
corollary of Part 2 (`RoommatesGraph/VertexCoverGeneral.lean`).

What this is not:

- It is not a kernel in the sense of parameterized complexity. The right side is a condition on
  the ORIGINAL instance (its ranks and degrees), not a smaller instance of the same problem.
  The audit has an instance (17 vertices, `τ = 5`, `k = 2`) where the instance induced on `C`,
  with the lists shortened, has the other answer.
- "The problem is fixed-parameter tractable in `τ`" is a remark, not a Lean statement. It needs
  steps outside Lean: a vertex cover, the computation of `C` (the definitions here are
  `noncomputable`), and a search over the matchings on `C`.
- The constant is not the best one: a Lean probe of the audit shows that `τ` in place of
  `τ + 1` is sufficient (`2τ²` vertices outside the cover). That version is not in this file.

The file also has `padBank_sum_deg_ge`: in a graph with a perfect matching of mutual first
choices, minimum degree at least `k` and one more hypothesis on the ranks, the degree sum is
at least `(2k − 1)|V|`. With Euler's formula (not in Lean) no planar graph has this structure
for `k ≥ 4`. This is a limit of one proof method (the pad banks of the reductions above), not a
statement on the complexity of the problem on planar graphs.

## Complete lists at a fixed distance below the threshold (`FixedWindow.lean`)

Added on 2026-12-04. 14 statements in the audit file. The subject is complete lists on
`N = 2k + 1 + b` agents with a fixed `b ≥ 2`. This is `k = ⌊(N − 1)/2⌋ − t` with `b = 2t` for
odd `N` and `b = 2t + 1` for even `N`. For `t = 0` and `N ≥ 7` each instance has a `k`-stable
matching (Parts 1 and 2). For a fixed `t ≥ 1` instances with the answer "no" exist, and the complexity
of the decision problem is open. This file does not decide it. It limits the instances that
can have the answer "no" when `k` is large.

`G_k` is the graph of the pairs of agents that rank each other in their first `k` positions.
Take a maximal matching `μ₀` of `G_k`. `W` is the set of agents that `μ₀` leaves single.

```lean
namespace Roommates.Complexity.FixedWindow

def fixedWindowThreshold (b δ : ℕ) : ℕ :=
  let C := 2 * δ * b + 1
  let F := 2 * δ * b + 2 * δ * C * (b + 1) + C + C * (b + 1)
  2 * δ * (F + b + 1) + 1

theorem exists_isKStable_of_large_uncovered {k b δ : ℕ}
    (hb : 2 ≤ b) (hδ : 2 ≤ δ) (hk : fixedWindowThreshold b δ ≤ k)
    (p : CompleteProfile (2 * k + 1 + b))
    (μ₀ : Matching (Fin (2 * k + 1 + b)))
    (hgood : ∀ x : Fin (2 * k + 1 + b), μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (hmax : ∀ x y : Fin (2 * k + 1 + b), x ≠ y → μ₀.val x = x → μ₀.val y = y →
      ¬ (p.partnerRank x y ≤ k ∧ p.partnerRank y x ≤ k))
    (hWsize : δ * k ≤ (δ - 1) * (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card) :
    ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ

theorem no_instance_mutualTopK_sandwich {k b δ : ℕ}
    (hb : 2 ≤ b) (hδ : 2 ≤ δ) (hk : fixedWindowThreshold b δ ≤ k)
    (p : CompleteProfile (2 * k + 1 + b))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 1 + b)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 1 + b)))
    (hgood : ∀ x : Fin (2 * k + 1 + b), μ₀.val x ≠ x → p.partnerRank x (μ₀.val x) ≤ k)
    (hmax : ∀ x y : Fin (2 * k + 1 + b), x ≠ y → μ₀.val x = x → μ₀.val y = y →
      ¬ (p.partnerRank x y ≤ k ∧ p.partnerRank y x ≤ k)) :
    3 ≤ (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card ∧
    (δ - 1) * (Finset.univ.filter fun x : Fin (2 * k + 1 + b) => μ₀.val x = x).card < δ * k

theorem exists_no_isKStable_empty_Gk_seven :
    ∃ p : CompleteProfile 7,
      (∀ x y : Fin 7, x ≠ y → ¬ (p.partnerRank x y ≤ 2 ∧ p.partnerRank y x ≤ 2)) ∧
      (¬ ∃ μ : Matching (Fin 7), IsKStable ⊤ p.partnerRank 2 μ)
```

In words: let `k ≥ fixedWindowThreshold b δ`. An instance in which one maximal matching of
`G_k` leaves at least `δk / (δ − 1)` agents single has a `k`-stable matching. An instance with
no mutual top-`k` pair is the case `δ = 2` (`exists_isKStable_of_empty_mutualTopK`). So in each
instance with the answer "no", each maximal matching of `G_k` leaves at least 3 and fewer than
`δk / (δ − 1)` agents single. The lower limit 3 is from `CompleteWindow.lean`. The threshold is
a polynomial in `b` and `δ`. Its smallest value is `fixedWindowThreshold 2 2 = 621`
(`N = 1245`).

What this is not:

- It is not a statement on the complexity of the problem for a fixed `t`. That stays open.
- The threshold is not the least possible one. Some lower limit on `k` is necessary:
  `exists_no_isKStable_empty_Gk_seven` is a profile on 7 agents (`k = 2`, `b = 2`) with no
  mutual top-2 pair and no 2-stable matching.
- The four statements `exists_no_isKStable_fixed_offset`, `exists_no_isKStable_t1_odd`,
  `exists_no_isKStable_t1_even` and `exists_no_isKStable_fixed_t` (an instance with the answer
  "no" exists for each `k ≥ 1` and `b ≥ 2`) are corollaries of Part 2
  (`RoommatesGraph/CompleteLower.lean`, the construction of Y. Chen), in 1 to 9 lines each.
- `exists_perfect_matching_of_dirac` is a call of `Roommates.exists_pm_of_minDeg_half` of
  Part 2. It is the elementary lemma on minimum degree and perfect matchings, which is weaker
  than Dirac's theorem.

The file also has `mutualTopK_excess_lower_bound`, a counting inequality for each set `M` of
agents with complement `W`: `|M|·|W|` is at most the number of ordered mutual top-`k` pairs in
`M`, plus two times the number of top-`k` choices from `M` into `W`, plus `|M|·b`. A test
program of the worker found equality on the profile of Chen's construction for `b = 2, …, 6`;
the program is not in this repository.

## A second family on `2k + 3` agents, and the regular case (`FixedWindowExtremal.lean`)

Added on 2026-12-04. 6 statements in the audit file. Complete lists on `2k + 3` agents: this is
the first case below the threshold (`t = 1`, `b = 2` in the section above). The file does not
decide the complexity there. It has one new family of profiles with no `k`-stable matching and
one theorem on a special class of profiles.

`mutualTopKOn p k M` is the mutual top-`k` graph on a set `M` of agents.

```lean
namespace Roommates.Complexity.FixedWindowExtremal

def IsCompleteBipartiteKK {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A.card = k ∧ B.card = k ∧
    ∀ u v, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

def mutualTopKOn {N : ℕ} (p : CompleteProfile N) (k : ℕ) (M : Finset (Fin N)) :
    SimpleGraph {x : Fin N // x ∈ M} where
  Adj u v := u ≠ v ∧ p.partnerRank u.val v.val ≤ k ∧ p.partnerRank v.val u.val ≤ k
  -- (the proofs of `symm` and `loopless` are in the file)

theorem exists_isKStable_of_kRegular_not_completeBipartite {k : ℕ} (hk : 6 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (M : Finset (Fin (2 * k + 3))) (hMcard : M.card = 2 * k)
    (hreg : ∀ u : {x : Fin (2 * k + 3) // x ∈ M},
      (Finset.univ.filter ((mutualTopKOn p k M).Adj u)).card = k)
    (hnotKkk : ¬ IsCompleteBipartiteKK (mutualTopKOn p k M) k) :
    ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ

theorem bipartiteChenProfile_no_isKStable {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ μ : Matching (Fin (2 * k + 3)),
      IsKStable ⊤ (bipartiteChenProfile k hk).partnerRank k μ

theorem kRegular_t1_uniqueness_dichotomy {k : ℕ} (hk : 6 ≤ k)
    (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin (2 * k), (Finset.univ.filter (G.Adj v)).card = k) :
    (∃ (p : CompleteProfile (2 * k + 3)) (M : Finset (Fin (2 * k + 3))),
      M.card = 2 * k ∧
      Nonempty (G ≃g mutualTopKOn p k M) ∧
      ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ) ↔
    IsCompleteBipartiteKK G k
```

In words:

- `bipartiteChenProfile k` is an explicit profile on `2k + 3` agents with no `k`-stable
  matching, for each `k ≥ 1`. On its `2k` core agents the mutual top-`k` graph is `K_{k,k}`
  (`bipartiteChenProfile_kRegular_Kkk`). The construction of Y. Chen in Part 2 has `k` disjoint
  edges there, so this is a different family.
- Take a profile on `2k + 3` agents, `k ≥ 6`, and a set `M` of `2k` agents on which the mutual
  top-`k` graph is `k`-regular. If that graph is not `K_{k,k}`, the profile has a `k`-stable
  matching. So among the `k`-regular graphs on `2k` vertices only `K_{k,k}` occurs in a
  profile with no `k`-stable matching (`kRegular_t1_uniqueness_dichotomy`).

What this is not:

- The regularity hypothesis is strong: it holds only if no agent of `M` has one of the three
  other agents among its first `k` choices, and each top-`k` choice inside `M` is returned.
  Chen's profile does not satisfy it for `k ≥ 2`. The theorem says nothing on the other
  profiles, and nothing on the complexity of the problem on `2k + 3` agents.
- The bound `k ≥ 6` comes from a counting step of the proof. A SAT check of the audit found no
  counterexample for `k = 3`, for `k = 4`, and on 20 graphs for `k = 5`; this is not in Lean.
- `kRegular_hasIndep_iff_completeBipartite` and `kRegular_delete_two_hasPerfectMatching` (a
  `k`-regular graph on `2k` vertices is `K_{k,k}`, or each two vertices can be deleted and a
  perfect matching stays) are an elementary corollary of Tutte's theorem. They are lemmas
  here, not new results.

## Profiles on `2k + 3` agents with no `k`-stable matching: structure (`FixedWindowStructure.lean`)

Added on 2026-12-04. 30 statements in the audit file. Complete lists on `2k + 3` agents, the
first case below the threshold. The file does not decide the complexity there (see "What is
not proved in Lean"). It proves what a profile with no `k`-stable matching must look like.

`mutualTopKGraph p k` (`G_k`) joins two agents that rank each other in their first `k` places. A
matching of `G_k` is a matching `μ₀` with `IsMutualTopKMatching p k μ₀`.

```lean
namespace Roommates.Complexity.FixedWindowStructure

def mutualTopKGraph {N : ℕ} (p : CompleteProfile N) (k : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ p.partnerRank u v ≤ k ∧ p.partnerRank v u ≤ k
  -- (the proofs of `symm` and `loopless` are in the file)

def uncoveredSet {N : ℕ} (μ : Matching (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun x : Fin N => μ.val x = x

def IsMutualTopKMatching {N : ℕ} (p : CompleteProfile N) (k : ℕ) (μ : Matching (Fin N)) : Prop :=
  ∀ x : Fin N, μ.val x ≠ x → p.partnerRank x (μ.val x) ≤ k

def IsDirectedCycle3 {N : ℕ} (p : CompleteProfile N) (k : ℕ) (c₀ c₁ c₂ : Fin N) : Prop :=
  c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₀ ∧
  (p.partnerRank c₀ c₁ + k ≤ p.partnerRank c₀ c₂ ∧
    p.partnerRank c₀ c₁ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₀ c₂ ∧ p.partnerRank c₀ c₂ ≤ k + 3) ∧
  (p.partnerRank c₁ c₂ + k ≤ p.partnerRank c₁ c₀ ∧
    p.partnerRank c₁ c₂ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₁ c₀ ∧ p.partnerRank c₁ c₀ ≤ k + 3) ∧
  (p.partnerRank c₂ c₀ + k ≤ p.partnerRank c₂ c₁ ∧
    p.partnerRank c₂ c₀ ≤ 3 ∧ k + 1 ≤ p.partnerRank c₂ c₁ ∧ p.partnerRank c₂ c₁ ≤ k + 3)

theorem uncovered_triple_directed_cycle {k : ℕ} (hk : 1 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (μ₀ : Matching (Fin (2 * k + 3))) (hgood : IsMutualTopKMatching p k μ₀)
    {a b c : Fin (2 * k + 3)} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hW : uncoveredSet μ₀ = {a, b, c}) :
    (IsDirectedCycle3 p k a b c ∨ IsDirectedCycle3 p k a c b) ∧
    (∀ x ∈ uncoveredSet μ₀, ∀ y ∈ uncoveredSet μ₀, ¬ (mutualTopKGraph p k).Adj x y)

theorem edge_bound_t1 {k : ℕ} (hk : 3 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ) :
    (mutualTopKGraph p k).edgeFinset.card ≤ k * k

-- `deficiencyFinset p`: the agents that some matching of `G_k` with exactly three single
-- agents leaves single. `mutualTopKOn p k M` is `G_k` on a set `M` of agents (section above).
theorem extremal_core_kRegular_t1 {k : ℕ} (hk : 4 ≤ k)
    (p : CompleteProfile (2 * k + 3))
    (hno : ¬ ∃ μ : Matching (Fin (2 * k + 3)), IsKStable ⊤ p.partnerRank k μ)
    (heq : (mutualTopKGraph p k).edgeFinset.card = k * k) :
    ∃ W : Finset (Fin (2 * k + 3)),
      W.card = 3 ∧
      deficiencyFinset p = W ∧
      (∀ c ∈ W, ∀ z : Fin (2 * k + 3), ¬ (mutualTopKGraph p k).Adj c z) ∧
      (Finset.univ \ W).card = 2 * k ∧
      (∀ u : {x : Fin (2 * k + 3) // x ∈ Finset.univ \ W},
        (Finset.univ.filter ((mutualTopKOn p k (Finset.univ \ W)).Adj u)).card = k)
```

In words, for a profile on `2k + 3` agents with no `k`-stable matching:

- Each matching of `G_k` leaves at least 3 agents single, and an odd number
  (`uncoveredSet_card_ge_three`, `k ≥ 1`). This follows at once from the public
  `exists_isKStable_of_mutualTopK_cover` of `CompleteWindow.lean`.
- If a matching of `G_k` leaves exactly three agents single, no two of them are adjacent in
  `G_k`, and they form a directed 3-cycle (in one of the two directions): each ranks the next
  one in its first 3 places and
  the third one between places `k + 1` and `k + 3`, at least `k` places lower
  (`uncovered_triple_directed_cycle`, `k ≥ 1`).
- `G_k` has at most `k²` edges (`edge_bound_t1`, `k ≥ 3`).
- With exactly `k²` edges (`k ≥ 4`): three agents are isolated in `G_k`, and `G_k` is
  `k`-regular on the other `2k` agents (`extremal_core_kRegular_t1`). For `k ≥ 6` the graph on
  the `2k` agents is then `K_{k,k}` (`extremal_uniqueness_t1`). `bipartiteChenProfile` of the
  section above reaches `k²` edges for each `k ≥ 1` (`bipartiteChenProfile_edge_card`).
- When the largest matching of `G_k` has `k` edges and `k ≥ 3`: the set of agents that some
  such matching leaves single has at most 6 elements (`card_deficiency_le_six`), each of
  them has degree at most 2 in `G_k`, and the file has more statements on its three
  "replacement classes".

What is known, and what is a short corollary:

- Sections 8 and 9 of the file formalize KNOWN results on graphs as helper lemmas: the cut of
  Berge (1958) from Mathlib's Tutte theorem, and the edge bound for graphs on `2k + 3`
  vertices with maximum degree `k` and no matching of `k` edges (Chvátal and Hanson 1976;
  Balachandran and Khare 2009).
- `uncoveredSet_card_ge_three` is a short corollary of a public lemma (see above).
  `extremal_uniqueness_t1` is a short corollary of `extremal_core_kRegular_t1` and the public
  theorem on the regular case in `FixedWindowExtremal.lean`.

What this is not:

- Not a decision procedure: the statements are necessary conditions. The complexity of the
  decision problem on `2k + 3` agents is open here.
- The thresholds on `k` come from the proofs. Computed, not in Lean: the edge bound holds for
  `k = 2` too (for `k = 1` it is immediate by hand); at `k = 2` the equality statement fails
  (3 of the 4 graphs with 4 edges have no isolated triple). The equality statement for
  `k = 3`, and `K_{k,k}` for `k = 4, 5`, are not proved.
- The edge bound is a statement on profiles, not on graphs alone: for an even `k`, two copies
  of `K_{k+1}` and one more vertex are a graph on `2k + 3` vertices with maximum degree `k`,
  a largest matching of `k` edges, and `k² + k` edges.

## What is not proved in Lean

The Lean theorems are the two directions of each reduction. To conclude "NP-complete" you also
need three standard facts, which are not formalized here:

1. 3-SAT is NP-complete (Cook, Levin, Karp).
2. The map from `φ` to the instance can be computed in polynomial time. The preference lists are
   explicit (`basePref`, `prefComp`, `prefBdd`; in the second set `deg2kProfile` and
   `inapproxProfile`; in the third set `triFreeProfile`, with the sizes `card_VTriFree_le` and
   `N ≤ (14(m + 1))^d + 1`) and the sizes are linear in the formula for fixed `k`, and for fixed
   `a, b` (`card_V_eq`, `card_VBdd_eq`, `card_VDeg2k_le`, `N = 2g + 27m`), but no machine model
   is formalized. `completeProfileOfFormula` moves the
   explicit profile `profileComp` to `Fin n` with a bijection that Lean marks `noncomputable`.
3. The problem is in NP: a matching can be checked against all pairs in time `O(|V|²)`.

## Check it

```bash
lake exe cache get
lake build Complexity
lake env lean Complexity/Audit.lean
```

`Complexity/Audit.lean` prints the axioms of 102 statements. Each one shows only `propext`,
`Classical.choice`, `Quot.sound`. The CI runs the same commands.

## Earlier work

No earlier result found for this decision problem. The search was automatic (23 queries on
2026-11-30 and 2026-12-01) and is not proof that no earlier result exists. The closest results
that the search found are on other models: near-stability in two-sided markets with an added
constraint (Chen, Skowron and Sorge, 2019), a global budget of swaps in stable roommates (Chen
and Schlotter, 2025), and two-sided markets with partial or weighted preferences (Drummond and
Boutilier, 2013; Pini, Rossi, Venable and Walsh, 2013). The same question is asked for rank
gaps in a MathOverflow question of Hegarty (2013) and in the remarks of Arkin, Bae, Efrat,
Okamoto, Mitchell and Polishchuk (2009). If you know earlier work, please open an issue.

For the second set: no earlier result found in 113 automatic queries of the third audit on
2026-12-01. Hardness results exist for other measures of instability in stable roommates (for
example the least number of blocking pairs: Abraham, Biró and Manlove, 2005); the least
sufficient `k` is a different measure. The audit also tested that the second set does not
follow from the first set by a simple padding argument.

For the third set: no earlier result found for the reduction on triangle-free 3-colourable
graphs of maximum degree `2k` and for the gap on these graphs (151 automatic queries of the
fourth audit on 2026-12-02; it also tested that the statement does not follow from
`DegreeBoundary.lean` by a subdivision of the triangles). The window statement is a short
corollary of the second set, as said above.

For `Parameterized.lean`: no earlier result found for `k ≥ 2` (the seventh audit, 31 minutes of
search, sources read). For `k = 1` the idea "keep the best neighbours of each cover vertex" is
in Adil, Gupta, Roy, Saurabh and Zehavi (*Parameterized algorithms for stable matching with
ties and incomplete lists*, Theor. Comput. Sci. 723 (2018)), who give a kernel for a stable
roommates problem with ties by the size of a maximum matching. For `k ≥ 2` their deletion of
vertices does not work (it changes rank gaps), so the statement here keeps the original
ranks.

For `FixedWindow.lean`: no earlier result found for the two existence statements at `b ≥ 2`.
This search was short (the eighth audit: about 5 minutes, the repositories and preprints of
November 2026 on the threshold, and 5 queries). The four statements on instances with the
answer "no" are short corollaries of Part 2, as said above. The cyclic profile on 7 agents is
a computed witness for `K(7) ≥ 3` in the repository `Heman10x-NGU/solved-conjectures-H`; this
file proves in Lean that it has no 2-stable matching and no mutual top-2 pair.

For `FixedWindowExtremal.lean`: no earlier result found for the family with `K_{k,k}` and for
the theorem on the regular case (the eleventh audit: the five repositories of November 2026
on the threshold, the public files of this repository, and the earlier papers on rank-gap
stability; it also tried to prove the theorem from the public lemmas and needed about 230
lines of Lean). The lemma on `k`-regular graphs is not in the sources that the audit read in
this form; it follows from Tutte's theorem (Lovász and Plummer, *Matching Theory*, 1986,
Theorem 5.2.5) by a count of 6 to 8 lines.

For `FixedWindowStructure.lean`: no earlier result found for the directed 3-cycle of the three
single agents, for the edge bound `k²`, and for the regular core in the case of equality
(the twelfth audit: the five repositories of November 2026 on the threshold, the paper of
Fanelli and Moscardelli, MathOverflow question 149459, the public files of this repository).
The graph lemma of its sections 8 and 9 is known: it is the case `Δ = k`, `ν = k − 1` of V.
Chvátal and D. Hanson, *Degrees and matchings*, J. Combin. Theory Ser. B 20 (1976), and of N.
Balachandran and N. Khare, *Graphs with restricted valency and matching number*, Discrete
Math. 309 (2009); the cut is the formula of C. Berge (1958).

## Limits

- No person has refereed the reductions, and no person of the field has read this folder. The
  Lean kernel checks the statements above; it does not check this README.
- The descriptions of the papers in "Earlier work" come from the automatic search. A second AI
  session checked a sample of them; no person did.
- The proofs were written by AI agents (Factory Droid) and audited by a separate AI session
  with its own programs: the first set twice, the second set once (7 findings, in documents,
  test programs and docstrings; none in a Lean statement). The Lean files are the audited
  files, with these changes after the audits: six `#print axioms` lines and one empty line
  were removed from the end of `NPComplete.lean`; in `DegreeBoundary.lean` and `Inapprox.lean`
  the text of the module docstring changed (the note on the three facts above, and wording).
- The third set had two audits: the fourth audit judged each statement (5 findings: copied
  code and wording, none in a Lean statement); the fifth audit compared the files after the
  copies were replaced by imports (17 of 17 end statements the same; in
  `DegreeRestrictions.lean` the only change is that 8 helper declarations are no longer
  `private`). `DegreeRestrictions.lean` and `CompleteWindow.lean` are the files of the fifth
  audit. `DegreeGap.lean` differs from its audited file in two sentences of the module
  comment, which that audit asked to change (a reference to a file that was not public then,
  and the name of a private helper); the code is the same.
- `DegreeBoundaryGap.lean` had the sixth audit (3 notes, none in a Lean statement) and is the
  audited file. About 40 % of its code lines prove again nine helper declarations that
  `DegreeBoundary.lean` keeps `private` (the matching of the earlier proof). Its comments say
  "degree `2k`": the theorem of the second set is "maximum degree at most `2k`", with
  equality for each formula that has a clause.
- `Parameterized.lean` had the seventh audit: each statement holds (6,040 instances with both
  answers and 8,352 exhaustive instances, 0 failures; changed statements that fail); it found
  that the comments said "kernel", which is more than the statement gives. The public file
  has the comment text repaired as that audit asked; a program that removes comments found
  the code identical to the audited file. No audit read the repaired comments.
  In both cases the Lean code is the same as in the audited file.
- `FixedWindow.lean` had the eighth audit (each statement holds; 7 findings: 658 lines that
  proved public theorems again, and wording) and, after the repair, the tenth audit (the
  four own statements and the 7-agent example keep their proofs; the corollaries call the
  public theorems; 3 notes). The public file differs from the file of the tenth audit in
  seven places of comment text, which that audit asked to change; a program that removes
  comments found the code identical. No audit read these seven changes. The tenth audit
  also proposed to move two private declarations to another section; this is not done.
  A test program of the worker ran the construction of the proof on three profiles at the
  threshold (`N = 1245`, `N = 2318`); the program is not in this repository.
- `FixedWindowStructure.lean` had two audits. The twelfth judged the statements: each holds
  (its own SAT tests for `k = 1, 2, 3, 4`; the graph lemma on each graph for `k = 1, 2`;
  200 profiles with no `k`-stable matching for the directed 3-cycle; hypotheses removed
  one at a time). It found that the header said more than Lean proves, that one theorem
  name was wrong for its content, and that one hypothesis was stronger than needed. The
  file was repaired (a name, one hypothesis, comments). The thirteenth audit compared the
  code of the two versions (only these two code changes) and read each sentence of the
  new header against the Lean statements; it asked for other text in three header lines.
  The public file has the exact text that this audit gives for these lines; a program
  that removes comments found the code identical to the audited file. No audit read the
  file after that change.
- `FixedWindowExtremal.lean` had the eleventh audit: each statement holds (the lemma on each
  `k`-regular graph for `k ≤ 4`; the profile for `k = 1, …, 6` by a SAT solver and by
  exhaustive search for `k ≤ 3`; random and chosen profiles for the main theorem; changed
  inputs that fail); 5 findings, all in documents and notes. The public file has comment
  text changed in three places, as that audit asked; a program that removes comments found
  the code identical to the audited file. No audit read these three changes.
- The audit of the second set rebuilt both reductions from the Lean definitions and tested
  them on small formulas with a SAT solver. It also checked that, on unsatisfiable formulas,
  each sufficient condition of Part 2 for a `k`-stable matching at maximum degree `2k` is
  false on the instance (so the reduction does not contradict Part 2).
- The sentence on approximation above uses the assumption P ≠ NP and the three facts; it is
  not a Lean statement.
- SHA-256 at publication:
  `NPComplete.lean` `b5b7be7db86b74bc47230f91eb42f6b48e2924a9aae1e46dfeabc62341694296`,
  `NPCompleteBounded.lean` `cebcf537ae0a1215b4a83f14704bc7babcc5060a3b33f7e2599d0cca6f8fcd40`,
  `DegreeBoundary.lean` `62d88c06e2862bd61a6896000eaa95feb38fd59f98df4e5189a4333119a94971`,
  `Inapprox.lean` `0772db628e5664a15e15dedbf1e3d8aabf1a1bd96319140803f2e707c58f1a49`.
