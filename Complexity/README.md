# Complexity: for each fixed `k ≥ 2`, a `k`-stable matching is NP-complete to decide

Added on 2026-12-01 (`NPComplete.lean`, `NPCompleteBounded.lean`); a second set was added on
2026-12-02 (`DegreeBoundary.lean`, `Inapprox.lean`). The first set uses only the definitions of
`RoommatesGraph/Defs.lean` and `RoommatesEven/Upstream.lean`. The second set imports Parts 1
and 2 (`RoommatesGraph.Main`, `RoommatesGraph.HighDegSharp`, `RoommatesEven.Main`).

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

## What is not proved in Lean

The Lean theorems are the two directions of each reduction. To conclude "NP-complete" you also
need three standard facts, which are not formalized here:

1. 3-SAT is NP-complete (Cook, Levin, Karp).
2. The map from `φ` to the instance can be computed in polynomial time. The preference lists are
   explicit (`basePref`, `prefComp`, `prefBdd`; in the second set `deg2kProfile` and
   `inapproxProfile`) and the sizes are linear in the formula for fixed `k`, and for fixed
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

`Complexity/Audit.lean` prints the axioms of 25 statements. Each one shows only `propext`,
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
  In both cases the Lean code is the same as in the audited file.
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
