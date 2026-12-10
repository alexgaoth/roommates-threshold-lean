import Convergence.RoommatesAnyCore
import Convergence.RoommatesAnySound
import Convergence.RoommatesAnyConv
import Convergence.RoommatesAnyEx

/-!
# One set of agents (the stable roommates problem, lists complete or not): each unstable matching reaches each stable matching exactly when there is no roommates fragment

Write ANY for: each acceptable matching that is not stable reaches each stable matching by
blocking pairs (`KReachable G p.rank 1`). The agents are the vertices of any finite graph;
each has a strict list of its neighbours.

## What is known
- E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate problem"
  (working-paper version; the header of `Convergence.NearestStable` names the source):
  Theorem 1: with strict lists and a stable matching, from each matching SOME stable matching
  is reached by blocking pairs. A footnote in its proof: the single agents are the same in
  all stable matchings. A remark at the end of its Section 2: not each stable matching need
  be reached, with a marriage example of 3 men and 3 women with lists that are not
  complete, in which a matching has one blocking pair only and that pair leads to one of
  the two stable matchings. That example is a case of the guarded part of the condition
  of this module.
- K. Rudov, "Fragile stable matchings" (`arXiv:2403.12183`), Theorem 1: for two sides with the
  same number of agents and complete lists, ANY holds exactly when no non-trivial fragment
  exists (in this library: `Convergence.FragmentDyn`; for two sides of any sizes:
  `Convergence.FragmentGenConv`).
- The statements of this library that the proofs rest on, each stated for each finite
  graph: `Convergence.NearestStable` (`k1Stable_reached_linear`: some `1`-stable matching is
  reached within `Fintype.card α` moves); `Convergence.BipartiteK1Target`
  (`kReachable_iff_dReach_of_submatching_kStable`, `kReachable_short_of_submatching_kStable`);
  `Convergence.FragmentGenCore` (`IsFloorSet`, `not_kReachable_of_isFloorSet`);
  `Convergence.FragmentGenConv` (`stable_matched_iff`). The 2-colored condition
  `HasGeneralizedFragment` is used only in the agreement theorems of
  `Convergence.RoommatesAnyCore`.

## What is in Lean
- `Convergence.RoommatesAnyCore`: the definitions `IsStrictRoommatesFragmentInducedBy`,
  `HasNontrivialStrictRoommatesFragment`, `IsGuardedRoommatesFragment`,
  `HasNontrivialGuardedRoommatesFragment` and `HasRoommatesFragment` (strict or guarded), for
  each finite graph; `hasRoommatesFragment_iff_hasGeneralizedFragment`: for a 2-colored graph
  the condition is the two-sided one.
- `Convergence.RoommatesAnySound`: `not_any_of_hasRoommatesFragment`: with a roommates fragment
  there are an acceptable matching that is not stable and a `1`-stable matching that is not
  reached from it.
- `Convergence.RoommatesAnyConv`: `all_stable_reached_iff_not_hasRoommatesFragment`: for each
  finite graph, ANY holds exactly when `¬ HasRoommatesFragment G p`;
  `kReachable_short_of_not_hasRoommatesFragment`: then by at most
  `Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 2` moves (an upper bound).
- `Convergence.RoommatesAnyEx`: graphs that are not bipartite, on `Fin 6` and `Fin 7`, each with
  two `1`-stable matchings: one profile with ANY (`ex6Pos_any`) and one without
  (`ex6Neg_not_any`); one with a guarded fragment and no strict one (`ex7Neg_no_strict`,
  `ex7Neg_not_any`), and the same graph with one list changed, with ANY (`ex7Pos_any`).

## What is not in Lean
- A computed test for `HasRoommatesFragment`, and a running time.
- The dynamics with best blocking pairs; ties; thresholds `k ≥ 2`.
- Checked outside these files (not in Lean here): the field `guards_ne` of
  `IsGuardedRoommatesFragment` follows from its other fields. Computed, not in Lean: the
  guarded part holds exactly when there are two or more stable matchings and some acceptable
  matching has one blocking pair only, which leads to a stable matching.

## Limits
- Finite graphs with strict lists (`GraphProfile G`, no ties); ordinary stability
  (`IsKStable G p.rank 1`).
- With no `1`-stable matching both sides of the equivalence hold for an empty reason. With
  one `1`-stable matching there is no roommates fragment, and the equivalence says that each
  acceptable unstable matching reaches it: the known theorem, with a bound.
-/

namespace Roommates.Convergence.RoommatesAny

end Roommates.Convergence.RoommatesAny
