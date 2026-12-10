import Convergence.FragmentGenStrictSound

/-!
# A fragment condition for two-sided markets of any sizes, with lists complete or not: definitions, "the condition stops the dynamics", an example, and a sound computable test

Write ANY for: each acceptable matching that is not stable reaches each stable matching by
blocking pairs (`KReachable G p.rank 1`).

## What is known
- A. E. Roth and J. H. Vande Vate, "Random paths to stability in two-sided matching"
  (Econometrica 58, 1990): from each matching some stable matching is reached by blocking
  pairs. In their model the lists need not be complete and an agent can be single.
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Section 3.1, Lemma 1 and Theorem 1:
  for the same number of firms and workers and complete lists, ANY holds exactly when no
  non-trivial fragment exists (in this library: `Convergence.Fragment` and
  `Convergence.FragmentDyn`). Its footnotes 17, 22 and 47 say that the definitions and results can
  be extended to agents that are not acceptable and to sides of different sizes, and Lemma 2
  of its Appendix A is written for such markets. A definition of a fragment for such markets
  is not written out there. The definitions of this module are one way to write a condition
  for such markets; they are not taken from the paper.
- M. Hoffman, D. Moeller and R. Paturi, "Jealousy graphs: structure and complexity of
  decentralized stable matching", Lemmas 16 to 18 (same number of agents on the two sides,
  complete lists): the agents of a downset of the jealousy graph of a stable matching like
  their partners more than each agent outside. The floor sets of this module follow that
  idea and the idea of a fragment.
- In this library, `Convergence.K1ShortPathDeg2LCore` has locked sets (`IsLocked`) for one start
  and one target.

## What is in Lean
- On each finite graph (`Convergence.FragmentGenCore`): `IsFloorSet G p S M₀` and
  `not_kReachable_of_isFloorSet`: when `S` is a floor set of the matching `M₀`, each matching
  that is reached from `M₀` gives each agent of `S` a partner that is at least as good as in
  `M₀` (`isFloorSet_step_inv`, `isFloorSet_reachable`).
- For each 2-colored graph (sides of any sizes, lists complete or not): the definitions
  `IsStrictFragmentInducedBy`, `IsStrictFragment`, `IsNontrivialStrictFragment`,
  `HasNontrivialStrictFragment`, `IsGuardedFragment`, `HasNontrivialGuardedFragment` and
  `HasGeneralizedFragment` (strict or guarded). For complete lists and equal sides
  (`IsMarriageMarket`) the condition is the one of `Convergence.Fragment`:
  `isStrictFragment_iff_isFragment`, `hasNontrivialStrictFragment_iff`,
  `hasGeneralizedFragment_iff_hasNontrivialFragment`.
- The condition stops the dynamics (`Convergence.FragmentGenSound`):
  `not_any_of_hasGeneralizedFragment`: with a generalized fragment there are an acceptable
  matching that is not stable and a stable matching that is not reached from it
  (`isFloorSet_guardedStart`, `not_kReachable_of_guardedFragment`,
  `not_kReachable_of_strictFragment`).
- An example (`Convergence.FragmentGenEx`): 4 firms and 3 workers with complete lists, on `Fin 7`:
  two stable matchings and no other (`ex43_stable_eq_mu1_or_mu2`); a start that is acceptable
  and not stable (`ex43_start_acceptable`, `ex43_start_not_stable`) and does not reach one of
  them (`ex43_not_kReachable`); no non-trivial strict fragment
  (`ex43_no_strict_nontrivial_fragment`); a generalized fragment (`ex43_hasGeneralizedFragment`).
- Computable tests (`Convergence.FragmentGenAlgo`, `Convergence.FragmentGenAlgoSound`,
  `Convergence.FragmentGenStrictSound`): `hasStrictFragmentGenBool`, `hasGuardedFragmentBool` and
  `hasGeneralizedFragmentBool`, with no search over subsets and no search over all stable
  matchings, each proved sound (`hasStrictFragmentGenBool_sound`, `hasGuardedFragmentBool_sound`,
  `hasGeneralizedFragmentBool_sound`, `not_any_of_hasGuardedFragmentBool`,
  `not_any_of_hasGeneralizedFragmentBool`) and evaluated on the example by `decide`
  (`ex43_strict_algo_false`, `ex43_guarded_algo_true`, `ex43_gen_algo_true`).

## What is not in Lean (in these seven files)
- The other direction: "no generalized fragment, then ANY". Computed, not in Lean: on 13,176
  different markets with at most 5 agents on a side (all 288 complete markets with 3 firms
  and 2 workers, all 288 with 2 and 3, and samples with lists complete and not) the
  condition holds exactly when ANY fails.
- That each Boolean is `true` when its condition holds. Computed, not in Lean: on the same
  13,176 markets each of the two Booleans is `true` exactly when its condition holds.
- A running time of the Booleans.

## Limits
- One direction only: these files do not prove in Lean when ANY holds for sides of different
  sizes or for lists that are not complete.
- The theorem that each stable matching has the same matched agents is not proved and not
  used here: each definition names one stable matching `μ`.
- Two sides; ordinary stability (`IsKStable G p.rank 1`); each blocking pair can move (no
  statement for the dynamics with best blocking pairs, and no bound on the number of moves).
-/

namespace Roommates.Convergence.FragmentGen

end Roommates.Convergence.FragmentGen
