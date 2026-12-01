# Complexity: for each fixed `k ≥ 2`, a `k`-stable matching is NP-complete to decide

Added on 2026-12-01. This folder is separate from Parts 1 and 2 of the repository: it uses only
the definitions of `RoommatesGraph/Defs.lean` and `RoommatesEven/Upstream.lean`.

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
each. `Formula.Satisfiable` is the usual definition. The two files define the same `Formula` in
two namespaces, because they do not import each other.

## What is not proved in Lean

The Lean theorems are the two directions of each reduction. To conclude "NP-complete" you also
need three standard facts, which are not formalized here:

1. 3-SAT is NP-complete (Cook, Levin, Karp).
2. The map from `φ` to the instance can be computed in polynomial time. The preference lists are
   explicit (`basePref`, `prefComp`, `prefBdd`) and the sizes are linear (`card_V_eq`,
   `card_VBdd_eq`), but no machine model is formalized. `completeProfileOfFormula` moves the
   explicit profile `profileComp` to `Fin n` with a bijection that Lean marks `noncomputable`.
3. The problem is in NP: a matching can be checked against all pairs in time `O(|V|²)`.

## Check it

```bash
lake exe cache get
lake build Complexity
lake env lean Complexity/Audit.lean
```

`Complexity/Audit.lean` prints the axioms of 12 statements. Each one shows only `propext`,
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

## Limits

- No person has refereed the reductions, and no person of the field has read this folder. The
  Lean kernel checks the statements above; it does not check this README.
- The descriptions of the papers in "Earlier work" come from the automatic search. A second AI
  session checked a sample of them; no person did.
- The proofs were written by AI agents (Factory Droid) and audited twice by a separate AI
  session with its own programs. The two Lean files are the audited files. After the second
  audit, six `#print axioms` lines and one empty line were removed from the end of
  `NPComplete.lean`; the audit file has those commands now.
- SHA-256 at publication:
  `NPComplete.lean` `b5b7be7db86b74bc47230f91eb42f6b48e2924a9aae1e46dfeabc62341694296`,
  `NPCompleteBounded.lean` `cebcf537ae0a1215b4a83f14704bc7babcc5060a3b33f7e2599d0cca6f8fcd40`.
