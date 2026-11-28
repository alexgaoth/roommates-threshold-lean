# The roommates stability threshold, for every `N ≥ 7`, in Lean 4

[![build](https://github.com/alexgaoth/roommates-threshold-lean/actions/workflows/build.yml/badge.svg)](https://github.com/alexgaoth/roommates-threshold-lean/actions/workflows/build.yml)

```lean
theorem Roommates.stabilityThreshold_le_half {N : ℕ} (hN : 7 ≤ N) :
    Roommates.stabilityThreshold N ≤ (N - 1) / 2
```

One proof for every `N ≥ 7`, odd and even. No SAT solver, no case enumeration, no
`native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

With the lower bound that other authors proved (see below), this gives the exact value of the
threshold for every `N`. The two sizes that were still open, `N = 10` and `N = 12`, are closed
here: `K(10) = 4` and `K(12) = 5`. With the lower bound of Y. Chen, the theorem above
proves the conjecture "Sharp Threshold for `N ≥ 7`" of Chen's preprint (2026):
`K(N) = ⌊(N − 1)/2⌋` for every `N ≥ 7`. The sizes other than 10 and 12 were known from the work
in the table below.

## The problem

`N` agents each rank all the others (the stable roommates problem, complete strict lists). A
matching pairs some agents; an agent with no partner is single, and single is the worst rank.
A pair of agents `k`-blocks a matching when each of the two would improve by at least `k` rank
positions if they left their partners for each other. A matching is `k`-stable when no pair
`k`-blocks it.

`K(N)` is the least `k ≥ 1` such that every preference profile on `N` agents has a `k`-stable
matching.

A. Fanelli and L. Moscardelli (*Approximately Stable Matching*, ECAI 2025,
[doi:10.3233/FAIA251234](https://doi.org/10.3233/FAIA251234)) proved `K(N) ≤ ⌈N/2⌉` and
conjectured `K(N) = ⌈N/2⌉` for all large `N`. The conjecture is
`FanelliMoscardelli.stability_threshold_tight` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(issue #7848). This repository uses the same definitions (`RoommatesEven/Upstream.lean`).

## The result

**Theorem (this repository).** Let `m ≥ 3`. Every preference profile on `2m + 2` agents has an
`m`-stable perfect matching. Thus `K(N) ≤ ⌊(N − 1)/2⌋` for every `N ≥ 7`.

So the conjectured value `⌈N/2⌉` is too large at every `N ≥ 7`, not only for large odd `N`
(`stabilityThreshold_lt_ceil_half`).

**The complete answer (this theorem and the work of other authors).**

| `N` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | … |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `K(N)` | 1 | 1 | 2 | 2 | 3 | 3 | 3 | 3 | 4 | **4** | 5 | **5** | 6 | 6 | … |

`K(N) = ⌈N/2⌉` for `N ≤ 6`, and `K(N) = ⌈N/2⌉ − 1 = ⌊(N − 1)/2⌋` for every `N ≥ 7`.

## What is new here and what is not

| Part | Who | In this repository |
|---|---|---|
| Upper bound, odd `N ≥ 7` | [samuelburbulla](https://github.com/samuelburbulla/fanelli-moscardelli-disproof) (2026-11-24), [s66lem](https://github.com/s66lem/conjectures) (2026-11-25), [Heman10x-NGU](https://github.com/Heman10x-NGU/solved-conjectures-H) (2026-11-27) | proved again (`odd_case`), from the even case |
| Upper bound, `N = 8` | s66lem reports a DRAT-checked SAT computation; no certificate file was found in that repository | proved without a computer search (`stabilityThreshold_eight_le`) |
| Upper bound, `N = 10` and `N = 12` | no earlier public result found (see the search below) | **new** (`stabilityThreshold_ten_le`, `stabilityThreshold_twelve_le`) |
| Upper bound, even `N ≥ 14` | [Doooo4love](https://github.com/Doooo4love/fanelli-moscardelli-threshold) (2026-11-28) | proved independently, by a different method (`even_case`) |
| Lower bound `⌊(N − 1)/2⌋ ≤ K(N)`, `N ≥ 7` | [yingchen066](https://github.com/yingchen066/stable-roommates-threshold-lean) (2026-11-27); also Doooo4love | **not here** |
| `K(N)` for `N ≤ 6` | Fanelli and Moscardelli (as the later preprints report); in Lean: yingchen066 (all `N ≤ 6`), samuelburbulla (`N = 5, 6`) | not here |
| The conjecture is false | follows from the odd case (the first three groups above) | proved again (`not_stability_threshold_tight`) |

What this repository adds:

- the upper bound for `N = 10` and `N = 12`, the last two sizes for which `K(N)` was not known;
- one theorem and one argument for every `N ≥ 7`. The other proofs cover odd `N`, or even
  `N ≥ 14`, or one size by computer search.

What it does not add:

- The disproof of the conjecture is not new.
- The method is not independent of earlier work. Sections 3 to 7 of [PROOF.md](PROOF.md) adapt,
  step by step, the proof of s66lem for an odd number of agents. New in the proof: Lemma E1 (an
  agent matched to its last choice does the work of the single agent of the odd case), Lemma E2
  with structure F+, the exchange step, Corollary V, the second matching in Lemma B, and the
  last step of Section 7.
- The exact values use the lower bound of other authors. In Lean, the exact value is
  `stabilityThreshold_eq_of_lower`, with the lower bound as a hypothesis.

**Search for earlier work.** The search covered GitHub repositories and code, the open pull
requests of `formal-conjectures` (#8470, #8547), the Palomar registry, the `open-math-agents`
registry and the web. The last run was on 2026-11-28 at 18:09 UTC. It found no public
result for `N = 10` or `N = 12`. One item is near: the metadata of the Doooo4love repository
says that the cases `N = 3..12` were "verified separately via SAT/DRAT", with no values, files
or certificate, and the preprint of Y. Chen reports heuristic searches for `8 ≤ N ≤ 15`. The statements about the repositories in the table come from
their documentation; those repositories were not built here. If you know earlier work on
`N = 10` or `N = 12`, please open an issue.

## Check it

You need [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.24.0) and Mathlib
(`v4.24.0`) are pinned.

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of each end statement and of the main lemmas. The CI of this
repository runs the same three commands and fails if an axiom other than the three standard
ones appears.

## End statements

File [`RoommatesEven/Main.lean`](RoommatesEven/Main.lean), namespace `Roommates`.

```lean
theorem stabilityThreshold_le_half {N : ℕ} (hN : 7 ≤ N) : stabilityThreshold N ≤ (N - 1) / 2

theorem stabilityThreshold_lt_ceil_half {N : ℕ} (hN : 7 ≤ N) : stabilityThreshold N < (N + 1) / 2

theorem stabilityThreshold_eight_le : stabilityThreshold 8 ≤ 3
theorem stabilityThreshold_ten_le : stabilityThreshold 10 ≤ 4
theorem stabilityThreshold_twelve_le : stabilityThreshold 12 ≤ 5

theorem even_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 2)) :
    ∃ μ : Matching (Fin (2 * m + 2)), IsKStable ⊤ p.partnerRank m μ

theorem odd_case {m : ℕ} (hm : 3 ≤ m) (p : CompleteProfile (2 * m + 1)) :
    ∃ μ : Matching (Fin (2 * m + 1)), IsKStable ⊤ p.partnerRank m μ

theorem stabilityThreshold_eq_of_lower {N : ℕ} (hN : 7 ≤ N)
    (hlow : (N - 1) / 2 ≤ stabilityThreshold N) : stabilityThreshold N = (N - 1) / 2
```

The condition `m ≥ 3` is necessary: `K(6) = 3`.

## The proof in one page

The full hand proof is [PROOF.md](PROOF.md). There are `2m + 2` agents.

1. **The graph.** `G` has an edge `ij` when each of `i`, `j` has the other in its first `m`
   choices. An agent whose partner is in its first `m` choices is in no blocking pair. Agent
   `i` is *content for* `j` when the partner of `i` is fewer than `m` positions below `j` in the
   list of `i`.
2. **Lemma E1.** A perfect matching is `m`-stable if and only if (a) each edge `ij` of `G`
   outside the matching has an endpoint that is content for the other endpoint, and (b) for
   each agent `i` that is matched to its last choice, the agent at rank `m + 1` in the list of
   `i` is content for `i`.
3. **Lemma E2.** Take a maximal matching of `G` and pair the agents that it does not cover. Some
   pairing gives an `m`-stable matching, or the uncovered set has a rigid form (structure F+:
   one centre that all the others rank last, and a cyclic pattern on the others). The Lean proof
   uses an elementary lemma on pairings (`pairing_dichotomy`) and not Tutte's theorem.
4. **Exchange step.** If an uncovered agent has a neighbour in `G`, change one edge of the
   maximal matching. The new uncovered set cannot have structure F+. So in a counterexample the
   uncovered agents are exactly the isolated agents of `G` (the residual case).
5. **Sections 2 to 6.** In the residual case, a sequence of explicit matchings forces more and
   more structure. A count of pairs of agents in different components of `G` then leaves one
   shape: three isolated agents other than the centre, and all other agents in pairs of mutual
   first choices. The Lean proof bounds the size of a component by a short direct lemma
   (`Residual.near`) and not by Sumner's theorem on randomly matchable graphs.
6. **Section 7.** For `m ≥ 3` this last shape also has an `m`-stable matching. Contradiction.

Odd `N = 2m + 1`: add one agent that all others rank last, use the even case, delete the agent.

| Section of PROOF.md | Lean module | Main declarations |
|---|---|---|
| 0 | `Defs` | `mstable_of` (Lemma E1) |
| 1 | `Pairing`, `Matching`, `SmallCases`, `FullStar`, `E2` | `pairing_dichotomy`, `stable_of_pairing`, `lemma_E2` |
| 1 | `FPlusBasic`, `Reduction` | `FPlus.not_exchange`, `exists_residual` |
| 1 (matchings) | `ResidualBasic` | `Residual.stable_build` |
| 2, 3 | `Sec23` | `Residual.corV`, `lemmaRB`, `star` |
| 4 | `SecB`, `Sec4` | `Residual.lemmaB`, `lemmaGA`, `lemmaK2J`, `corS` |
| 5 | `Sec4` | `Residual.mutual_deg_one`, `mutual_x`, `mutual_not_K` |
| 6 | `Comp`, `Sec6` | `Residual.near`, `Residual.sec6` |
| 7 | `Sec7` | `Residual.false` |
| Corollaries | `Main` | `stabilityThreshold_le_half` |

17 files, about 4,500 lines.

## Limits

- No person has refereed the proof. The Lean kernel checks the formal statements above; it does
  not check this README.
- The lower bound is not in this repository, so the exact values depend on the repositories of
  other authors, which use other Lean versions.
- The definitions in `Upstream.lean` are restated from `formal-conjectures` (commit `f606af1`)
  for Lean 4.24. The Lean 4.33 keywords `module` and `public import` are removed; the
  declarations are otherwise the same text.
- The proof search and the formalization were done with AI agents (Claude Code).

## License

Apache License 2.0. `RoommatesEven/Upstream.lean` restates definitions from
`google-deepmind/formal-conjectures`, Copyright 2026 The Formal Conjectures Authors, Apache
License 2.0.
