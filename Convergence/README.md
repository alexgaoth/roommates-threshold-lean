# Convergence: when do `k`-blocking moves stop?

Added on 2026-12-03; fourteen files were added on 2026-12-04, twenty on 2026-12-05, three on
2026-12-06, twenty on 2026-12-09, seventy-seven on 2026-12-10, four on 2026-12-12, three on 2026-12-23. One hundred and fifty-two Lean files (211,651 lines, 2,733 public theorems). They import
Part 2 (`RoommatesGraph.Defs`;
`WeakThresholds.lean` also imports `RoommatesGraph.CompleteLower`). `WeakHardness.lean` also
imports the formula type of `Complexity/NPComplete.lean`; `WeakProfileDeg2k.lean` imports
`Complexity/DegreeBoundary.lean` and `Complexity/DegreeRestrictions.lean`;
`WeakProfileEachStart.lean` uses the instance of `Complexity/NPComplete.lean`;
`WeakProfileCoNP.lean` uses its formula type; `WeakProfileSum.lean` imports these two files;
`WeakProfileDegNP.lean` uses the instance of `Complexity/NPComplete.lean`;
`WeakProfilePi2.lean` imports `WeakProfileEachStart.lean`; `WeakProfileDegCoNP.lean` imports
`WeakProfileDegNP.lean` and `Complexity/DegreeRestrictions.lean`; `WeakProfileDegDP.lean`
imports `WeakProfileSum.lean`, `WeakProfileDegNP.lean` and `WeakProfileDegCoNP.lean`;
`WeakProfileCoNPComp.lean` imports `WeakProfileCoNP.lean` and `Complexity/NPComplete.lean`;
`WeakProfilePi2Comp.lean` imports `WeakProfilePi2.lean` and `WeakProfileCoNPComp.lean`;
`ShortestPathExp.lean` imports `Defs.lean` and the list tools of `Complexity/NPComplete.lean`;
`WeakProfileDegPi2.lean` imports `WeakProfileDegNP.lean` and `WeakProfilePi2.lean`;
`WeakProfileEachDeg.lean` imports `BipartiteWeak.lean`, `WeakProfileDegNP.lean`,
`WeakProfileDegCoNP.lean` and `Complexity/DegreeRestrictions.lean`; the seven files
`ReachQBF….lean` are a chain (`ReachQBFDefs.lean` imports `WeakProfilePi2.lean` for one check
of its formula type; each other one imports the one before it); `ReachQBFComplete.lean`
imports `ReachQBFIff.lean` and `WeakProfileCoNPComp.lean`; `ReachQBFDeg.lean` imports
`ReachQBFIff.lean`; `WeakProfileDeg3kNP.lean` imports `WeakProfileDegNP.lean`,
`WeakProfileDegCoNP.lean`, `WeakProfileEachDeg.lean`, `WeakProfileSum.lean` and
`Complexity/DegreeRestrictions.lean`; `WeakProfileDeg3kPi2.lean` imports
`WeakProfileDeg3kNP.lean` and `WeakProfilePi2.lean`; `ReachQBFLowSplit.lean` imports
`ReachQBFDeg.lean`, `ReachQBFLowInst.lean` imports it and `ReachQBFIff.lean`, and
`ReachQBFLow.lean` imports `ReachQBFLowInst.lean` and `ReachQBFDeg.lean`;
`ReachDeg2kShort.lean` imports `Defs.lean` and Mathlib only; `ShortestPathExpDeg.lean`
imports `ShortestPathExp.lean`; `ShortestPathExpLow.lean` imports `Defs.lean` and Mathlib
only; `ShortestPathExpAnyDefs.lean` imports `Defs.lean` and Mathlib only, and each of
`ShortestPathExpAnyDead.lean`, `ShortestPathExpAnyCfg.lean`, `ShortestPathExpAnyStep.lean`,
`ShortestPathExpAny.lean` imports the one before it; `BipartiteShort.lean` imports
`Defs.lean` and Mathlib only; `ShortestPathExpBipCore.lean` imports `Defs.lean` and Mathlib
only, each of `ShortestPathExpBipDead.lean`, `ShortestPathExpBipCfg.lean`,
`ShortestPathExpBipSteps1.lean` imports the one before it, `ShortestPathExpBipRet.lean` and
`ShortestPathExpBipFlip.lean` import `ShortestPathExpBipSteps1.lean`, and
`ShortestPathExpBip.lean` imports these two; `ReachQBFLowerHT.lean` imports
`ReachQBFDeg.lean`, `ReachQBFLowerDefs.lean` imports it, `ReachQBFLowerComp.lean` and
`ReachQBFLowerCallAuto.lean` import `ReachQBFLowerDefs.lean`, each of
`ReachQBFLowerSoundCall.lean`, `ReachQBFLowerSoundBit.lean`, `ReachQBFLowerSound.lean`
imports the one before it (the first of them `ReachQBFLowerCallAuto.lean`), and
`ReachQBFLower.lean` imports `ReachQBFLowerComp.lean` and `ReachQBFLowerSound.lean`;
`BipartiteK1TargetCore.lean` imports `Defs.lean` and Mathlib only,
`BipartiteK1TargetFire.lean` imports it, and `BipartiteK1Target.lean` imports these two
and `BipartiteShort.lean`; `ReachTargetBipCore.lean` imports `Defs.lean` and Mathlib only,
`ReachTargetBipDefs.lean` imports it and `ReachQBFDefs.lean`, each of
`ReachTargetBipBit.lean`, `ReachTargetBipComp.lean`, `ReachTargetBipFrozen.lean`,
`ReachTargetBipFlip.lean`, `ReachTargetBipSound.lean` imports the one before it, and
`ReachTargetBip.lean` imports `ReachTargetBipComp.lean` and `ReachTargetBipSound.lean`;
`ReachTargetBip2kCore.lean` imports `Defs.lean` and Mathlib only, `ReachTargetBip2kDyn.lean`
imports it, and `ReachTargetBip2k.lean` imports `ReachTargetBip2kDyn.lean` and
`Complexity/NPComplete.lean` (the 3-SAT type); `ReachTargetBelowCore.lean` imports
`Defs.lean` and `SingleInstance.lean`, and `ReachTargetBelow.lean` imports it;
`NearestStable.lean` imports `Defs.lean` and `BipartiteShort.lean`;
`ReachTargetBipCompleteCore.lean` imports `ReachTargetBipCore.lean`, and
`ReachTargetBipComplete.lean` imports it and `ReachTargetBip.lean`;
`ReachTargetForestCore.lean` imports `Defs.lean`, `Complexity/NPComplete.lean` (the 3-SAT
type) and Mathlib, `ReachTargetForestDyn.lean` imports it, and `ReachTargetForest.lean`
imports `ReachTargetForestDyn.lean` and `StrongChar.lean`; `ReachTargetIndep2kCore.lean`
imports `Defs.lean`, `Complexity/NPComplete.lean` and Mathlib, `ReachTargetIndep2kSound.lean`
and `ReachTargetIndep2kComp.lean` import it, and `ReachTargetIndep2k.lean` imports the
three and `AcyclicHighDegLength.lean`; `K1CompleteTargetProj.lean` imports
`ReachTargetBipCompleteCore.lean`, `K1CompleteTargetRed.lean` imports it and
`Complexity/NPComplete.lean`, and `K1CompleteTarget.lean` imports `K1CompleteTargetRed.lean`;
`K1ShortPathNF.lean` and `K1ShortPathDeg2LCore.lean` import `BipartiteK1TargetCore.lean`,
`K1ShortPathDeg2LStep.lean` imports `K1ShortPathDeg2LCore.lean`, and `K1ShortPath.lean` imports
`K1ShortPathNF.lean` and `K1ShortPathDeg2LStep.lean`; `K1TargetDeg3Core.lean` imports `Defs.lean`,
`Complexity/NPComplete.lean` and `ReachTargetIndep2kCore.lean`, `K1TargetDeg3Sound.lean` imports
it, `K1TargetDeg3Comp.lean` imports the two, and `K1TargetDeg3.lean` imports
`K1TargetDeg3Sound.lean` and `K1TargetDeg3Comp.lean`; `FragmentDefs.lean` imports
`RoommatesGraph/Defs.lean` and Mathlib (not `Defs.lean`: it has no moves),
`FragmentGS.lean` imports it, `FragmentCore.lean` imports `FragmentGS.lean`, and
`Fragment.lean` imports `FragmentCore.lean`; `FragmentDyn.lean` imports `Fragment.lean`,
`BipartiteK1Target.lean` and `NearestStable.lean`; `FragmentGenCore.lean` imports `Defs.lean` and
`Fragment.lean`, and `FragmentGenSound.lean`, `FragmentGenEx.lean`, `FragmentGenAlgo.lean`,
`FragmentGenAlgoSound.lean`, `FragmentGenStrictSound.lean`, `FragmentGen.lean` each import the one
before; `FragmentGenTest.lean` imports `FragmentGenStrictSound.lean`; `FragmentGenConv.lean`
imports `FragmentGenCore.lean`, `FragmentGenSound.lean`, `BipartiteK1Target.lean` and
`NearestStable.lean`; `RoommatesAnyCore.lean` imports `Defs.lean` and `FragmentGenCore.lean`,
`RoommatesAnySound.lean` and `RoommatesAnyConv.lean` import it and `FragmentGenConv.lean` (and
`BipartiteK1Target.lean`, `NearestStable.lean`), `RoommatesAnyEx.lean` imports the three, and
`RoommatesAny.lean` imports the four; `FragmentGenDecide.lean` imports `FragmentGenTest.lean` and
`FragmentGenConv.lean`; `FragmentBestCore.lean` imports `Defs.lean` and `FragmentGenSound.lean`,
`FragmentBestWeak.lean`, `FragmentBestBreak.lean` and `FragmentBestMarriage.lean` import it (the last
two also `FragmentGenConv.lean`), and `FragmentBest.lean` imports the four and
`FragmentGenDecide.lean`; `TargetLinearCore.lean` imports the three files of
`BipartiteK1Target.lean`, and `TargetLinear.lean` imports it, `NearestStable.lean`, `FragmentDyn.lean`,
`FragmentGenConv.lean` and `RoommatesAnyConv.lean`; `RoommatesShort.lean` imports
`RoommatesAnyCore.lean`, `RoommatesAnyConv.lean`, `RoommatesAnyEx.lean`, `FragmentGenConv.lean` and
`BipartiteK1Target.lean`; `TargetLowerDef.lean` imports `Defs.lean` and `BipartiteK1TargetCore.lean`, and
`TargetLower.lean` imports it; `RoommatesTestCore.lean` imports `Defs.lean`, `FragmentGenConv.lean`,
`RoommatesAnyCore.lean`, `RoommatesAnyConv.lean` and `RoommatesShort.lean`, `RoommatesTestPhase1.lean` imports it,
and `RoommatesTest.lean` imports the two and `RoommatesAnyEx.lean`; `TargetLowerMoreDef.lean` imports `Defs.lean`
and `BipartiteK1TargetCore.lean`, and `TargetLowerMore.lean` imports it; `BestPairsSeparation.lean` imports
`FragmentBestCore.lean`; `TargetUpperDecomp.lean` imports `BipartiteK1TargetCore.lean` and `BipartiteK1Target.lean`,
`TargetUpperMoves.lean` imports it, and `TargetUpper.lean` imports the two; `TargetExact.lean` imports `TargetUpper.lean`
and `TargetLowerMore.lean`; `TargetUpperMatchedCore.lean` imports `TargetUpperDecomp.lean` and `TargetUpperMoves.lean`,
`TargetUpperMatched.lean` imports it and `FragmentGenConv.lean`, and `TargetExactAll.lean` imports `TargetUpperMatched.lean`,
`TargetExact.lean`, `TargetLower.lean` and `TargetLowerMore.lean`.

| File | Content |
|---|---|
| `Defs.lean` | The move, a dynamics, strong and weak convergence; the equivalence with "no cyclic dynamics" |
| `StrongChar.lean` | Theorem 1: the graphs on which each profile converges |
| `ForestLength.lean` | Theorem 2: the number of moves on a forest |
| `BipartiteWeak.lean` | Theorem 3: a path to a `k`-stable matching on a bipartite graph |
| `BipartiteShort.lean` | Theorem 3 with a bound: on a bipartite graph, for each rank function and each `k ≥ 1`, a `k`-stable matching is reached from each acceptable matching by at most `n² / 2` moves (`kStable_reached_short_of_isBipartite`); for `k = 1` this is a known theorem, and the proof is the known proof with `k` added |
| `NearestStable.lean` | Ordinary blocking pairs (`k = 1`), a KNOWN theorem with a count: on each graph with a stable matching, SOME stable matching is reached from each acceptable matching by at most `n` moves (`k1Stable_reached_linear`); on a bipartite graph with no hypothesis (`k1Stable_reached_linear_of_isBipartite`) |
| `K1CompleteTarget.lean` (with its parts `K1CompleteTargetProj.lean`, `K1CompleteTargetRed.lean`) | Ordinary blocking pairs (`k = 1`), the marriage model with COMPLETE strict lists and two sides of the same size, the question "is this GIVEN stable matching reached from this matching": a KNOWN reduction from 3-SAT for incomplete lists (Hoefer and Wagner) proved again in Lean (`k1_reach_inc_iff`), a general lemma (for `k = 1`, lists made complete at their end reach the same acceptable matchings: `kReachable_k1_bipComplete_iff`), and with the two the statement for complete lists (`reach_target_k1_completeBip_iff`; sides of size `2n + 2m`) |
| `K1ShortPath.lean` (with its parts `K1ShortPathNF.lean`, `K1ShortPathDeg2LCore.lean`, `K1ShortPathDeg2LStep.lean`) | Ordinary blocking pairs (`k = 1`). On each graph: a normal form (a sequence of `L` moves to a matching can be changed, with at most `L` moves, into one in which the moves of two single agents come last: `k1_normal_form`). On a bipartite graph in which EACH agent of ONE side has degree at most 2: a given stable matching is reached exactly when no "locked set" exists (`kReachable_iff_no_locked_of_degL_le_two`), and then by at most `2 nL² + 3 nL + n / 2` moves (`kReachable_short_of_degL_le_two`); the locked sets follow the fragments of Rudov's paper |
| `K1TargetDeg3.lean` (with its parts `K1TargetDeg3Core.lean`, `K1TargetDeg3Sound.lean`, `K1TargetDeg3Comp.lean`) | Ordinary blocking pairs (`k = 1`), bipartite graphs in which EACH agent has degree at most 3: for each 3-CNF formula an instance with `4 numVars + 12 m` agents, a perfect start and a perfect 1-stable target that is reached exactly when the formula is satisfiable (`deg3_reach_iff`); the agents of a variable are those of the known instance of Hoefer and Wagner, the clause gadget and the chain of splitters are other ones |
| `Fragment.lean` (with its parts `FragmentDefs.lean`, `FragmentGS.lean`, `FragmentCore.lean`) | Complete lists, as many firms as workers. "A non-trivial fragment exists" (the notion of Rudov's paper; by his Theorem 1, which is NOT in Lean, the same as "some stable matching is not reached from some unstable matching") holds exactly when a computed Boolean is true (`hasNontrivialFragment_iff_algo`); the Boolean uses Gale-Shapley runs and no list of all stable matchings. The structure statements of the file are known ones, proved again |
| `FragmentDyn.lean` | Complete lists, as many firms as workers. A KNOWN theorem (Theorem 1 of Rudov's paper, for ordinary blocking pairs), proved again by another route: each matching that is not stable reaches each stable matching exactly when there is no non-trivial fragment (`all_stable_reached_iff_not_hasNontrivialFragment`), so exactly when the computed Boolean of `Fragment.lean` is `false` (`all_stable_reached_iff_algo_false`); then by at most `n² / 4 + 2 n` moves for `n` agents |
| `FragmentGen.lean` (with its parts `FragmentGenCore.lean`, `FragmentGenSound.lean`, `FragmentGenEx.lean`, `FragmentGenAlgo.lean`, `FragmentGenAlgoSound.lean`, `FragmentGenStrictSound.lean`) | Two sides of ANY sizes, lists complete or not. A written-out fragment condition (`HasGeneralizedFragment`: a strict fragment inside the matched agents, or one matched pair with single "guards"); it is the known condition for complete lists and equal sides (`hasGeneralizedFragment_iff_hasNontrivialFragment`); with it some stable matching is not reached from some unstable matching (`not_any_of_hasGeneralizedFragment`; by floor sets, which are for each graph: `not_kReachable_of_isFloorSet`); an example with 4 firms and 3 workers that has no strict fragment (`ex43_not_kReachable`, `ex43_no_strict_nontrivial_fragment`); a computed Boolean that is sound (`hasGeneralizedFragmentBool_sound`). ONE direction only |
| `FragmentGenTest.lean` | Two sides of ANY sizes, lists complete or not. The computed Boolean of `FragmentGenAlgo.lean` is `true` exactly when a generalized fragment exists (`hasGeneralizedFragment_iff_algo`). With two KNOWN textbook facts proved again for this: all stable matchings have the same matched agents (`rural_hospitals`); an agent has one partner in all stable matchings exactly when it has the same partner in the two extremal ones (`fixed_iff_extremal_eq_gen`) |
| `FragmentGenConv.lean` | Two sides of ANY sizes, lists complete or not. Each matching that is not stable reaches each stable matching exactly when there is no generalized fragment (`all_stable_reached_iff_not_hasGeneralizedFragment`), and then by at most `n² / 4 + 2 n + 1` moves for `n` agents (`kReachable_short_of_not_hasGeneralizedFragment`). For complete lists and equal sides this is the KNOWN theorem of Rudov's paper. With a KNOWN statement proved again, for each graph: all stable matchings have the same matched agents (`stable_matched_iff`) |
| `RoommatesAny.lean` (with its parts `RoommatesAnyCore.lean`, `RoommatesAnySound.lean`, `RoommatesAnyConv.lean`, `RoommatesAnyEx.lean`) | ONE set of agents, each graph (the stable roommates problem, lists complete or not). Each matching that is not stable reaches each stable matching exactly when there is no "roommates fragment" (`all_stable_reached_iff_not_hasRoommatesFragment`), and then by at most `n² / 4 + 2 n + 2` moves; for a 2-coloured graph the condition is the two-sided one (`hasRoommatesFragment_iff_hasGeneralizedFragment`); examples on 6 and 7 agents that are not bipartite. That SOME stable matching is reached, and that not each one need be, are KNOWN (Diamantoudi, Miyagawa and Xue) |
| `RoommatesShort.lean` | SHORT forms of the condition of `RoommatesAny.lean` (each graph; other forms of a public theorem). Each matching that is not stable reaches each stable matching exactly when (1) no acceptable matching has exactly one blocking pair that leads to a stable matching while two stable matchings exist, and (2) no proper part of a stable matching has all its blocking pairs between single agents while another stable matching differs on a matched agent (`all_stable_reached_iff_one_step`). (1) is the guarded part (`hasNontrivialGuardedRoommatesFragment_iff`): the phenomenon of the KNOWN example of Diamantoudi, Miyagawa and Xue. With the redundant clauses as theorems |
| `RoommatesTest.lean` (with its parts `RoommatesTestCore.lean`, `RoommatesTestPhase1.lean`) | A TEST for the condition of `RoommatesAny.lean` (one set of agents, each graph): GIVEN one stable matching `μ₀` and the set `NF` of the agents whose partner is not the same in all stable matchings, each unstable matching reaches each stable matching exactly when a computed Boolean of the lists, `μ₀` and `NF` is false (`all_stable_reached_iff_phase1Bool_false`). The Boolean prunes lists in the manner of the first phase of Irving's algorithm; it has the same value at each stable matching. NOT in Lean: how `μ₀` and `NF` are found (KNOWN algorithms), and any running time |
| `FragmentBest.lean` (with its parts `FragmentBestCore.lean`, `FragmentBestWeak.lean`, `FragmentBestBreak.lean`, `FragmentBestMarriage.lean`) | Two sides of ANY sizes, lists complete or not, moves by BEST blocking pairs only (a blocking pair that is the best one for one of its two agents). Each matching that is not stable reaches each stable matching by best moves exactly when there is no generalized fragment (`all_stable_bestReached_iff_not_hasGeneralizedFragment`): the same condition as for all blocking pairs (`all_stable_bestReached_iff_all_stable_reached`). For complete lists and equal sides KNOWN (Rudov). With a KNOWN theorem proved again: some stable matching is reached by best moves (`bestReachable_k1Stable`) |
| `BestPairsSeparation.lean` | Two EXAMPLES: a stable matching that is reached from a given matching by blocking pairs and NOT by best blocking pairs; after each best move it is lost. One with two sides, 4 + 4 agents and COMPLETE lists (`exists_complete_bipartite_4_4_separation`); one on one set of 8 agents (`exists_nonbipartite_fin8_separation`). The theorems of `FragmentBest.lean` say that for ALL starts and ALL stable matchings at once the two kinds of moves do the same; these examples show that for ONE start and ONE stable matching they do not |
| `FragmentGenDecide.lean` | Two sides of ANY sizes. One statement that joins two public theorems: each matching that is not stable reaches each stable matching exactly when the computed Boolean is `false` (`all_stable_reached_iff_algo_false`), with a `Decidable` definition |
| `TargetLinear.lean` (with its part `TargetLinearCore.lean`) | LINEAR bounds on the number of moves to a GIVEN stable matching, in place of the quadratic bounds of this library, with the same hypotheses: from a part of a stable matching to a stable matching that is reached, at most `2 n` moves on each graph (`kReachable_linear_of_submatching_kStable`); when each unstable matching reaches a stable matching, at most `3 n + 5` moves (`kReachable_linear_of_universal_kStable`; `3 n + 1` for two sides); and linear forms of the bounds of `FragmentDyn.lean`, `FragmentGenConv.lean`, `RoommatesAnyConv.lean`, `BipartiteK1Target.lean`. Upper bounds; the order `n` is right (COMPUTED: a family with `(3/2) n − 5` moves) |
| `TargetLower.lean` (with its part `TargetLowerDef.lean`) | A LOWER bound for the same question: for each `r ≥ 2` a 2-coloured instance on `n = 2 r + 4` agents (each with at most 3 neighbours), a part of a stable matching and a stable matching that is reached from it by `3 r + 1 = (3/2) n − 5` moves and by NO FEWER (`lower_bound_of_dynamics`, `mu0_to_mu_exact`, `exists_two_colored_target_lower_bound`). With the upper bound `2 n` of `TargetLinear.lean`: the largest least number of moves is between `(3/2) n − 5` and `2 n` (since 2026-12-12: at most `(3/2) n − 4`, `TargetUpper.lean`). The family is not the largest case (COMPUTED: 14 moves at 12 agents) |
| `TargetLowerMore.lean` (with its part `TargetLowerMoreDef.lean`) | A SECOND family for the same lower bound, with ONE move more: for each `r ≥ 2` a 2-coloured instance on `n = 2 r + 8` agents (each with at most 3 neighbours), a part of a stable matching and a stable matching that is reached from it by `3 r + 8 = (3/2) n − 4` moves and by no fewer (`lower_bound_of_dynamics`, `mu0_to_mu_exact`, `exists_two_colored_target_lower_more`). It makes the computed 12-agent instance with 14 moves a theorem for each even `n ≥ 12`. NOT proved in this file: that no instance needs more (in Lean since 2026-12-12: `TargetUpper.lean`) |
| `TargetUpper.lean` (with its parts `TargetUpperDecomp.lean`, `TargetUpperMoves.lean`) | An UPPER bound for the same question, on each graph, with the hypotheses of the `2 n` bound of `TargetLinear.lean`: from a part of a stable matching to a stable matching that is reached there is a sequence of at most `(3/2) n − 4` moves when `n ≥ 4` or the two stable matchings differ (`kReachable_three_halves_minus_four_of_submatching_kStable`, `…_ne`), and of at most `3 n / 2` moves always (`kReachable_three_halves_of_submatching_kStable`). With the family of `TargetLowerMore.lean`: for each even `n ≥ 12` the largest least number of moves is `(3/2) n − 4`. Open when these files were added: odd `n`, and `n` = 6, 8, 10 (one move between the bounds); decided on 2026-12-23 in `TargetExactAll.lean` |
| `TargetExact.lean` | The upper bound of `TargetUpper.lean` and the family of `TargetLowerMore.lean` as ONE statement: for each `r ≥ 2`, on EACH set of `n = 2 r + 8` agents a stable matching that is reached from a part of a stable matching is reached by at most `3 r + 8 = (3/2) n − 4` moves, and on one 2-coloured instance with `n` agents no fewer moves do it (`exact_worst_case_of_even`); the same with the function `leastMoves` (`exact_leastMoves_of_even`); and 4 agents: the value is 2 (`exact_worst_case_four`). A short file: for `n ≥ 12` each proof applies the two public theorems |
| `TargetExactAll.lean` (with its parts `TargetUpperMatched.lean`, `TargetUpperMatchedCore.lean`) | The value for EACH number of agents `n ≥ 4` (`exact_worst_case_all`): each instance on `n` agents has a sequence of at most `exactBound n` moves from a part of a stable matching to a stable matching that is reached, and one 2-coloured instance needs that many; `exactBound n` is `3 ⌊n/2⌋ − 4`, and one less for `6 ≤ n ≤ 11` (2, 2, 4, 4, 7, 7, 10, 10, 14, 14, 17 for `n` = 4 … 14). Parts: the upper bound with the number of agents that have a partner (`kReachable_three_halves_minus_four_matched_ne`; it gives odd `n`); one move less for 6 to 11 agents; an agent with no neighbour changes nothing (`addIsolated_invariance`); a 6-agent instance with 4 moves. 1,403 lines of the two parts are a COPY of lines of `TargetUpper.lean` (said in the headers and in the section below) |
| `BipartiteK1Target.lean` (with its parts `BipartiteK1TargetCore.lean`, `BipartiteK1TargetFire.lean`) | Ordinary blocking pairs (`k = 1`), a GIVEN stable target, on each graph: from a start that is a part of a stable matching, the target is reached exactly when a condition on a digraph of that stable matching holds (`kReachable_iff_dReach_of_submatching_kStable`), and then by at most `n² / 4 + n` moves (`kReachable_short_of_submatching_kStable`); on a bipartite graph, with two more hypotheses, from each unstable start by at most `3n² / 4 + n` moves. The digraph is the jealousy graph of Hoffman, Moeller and Paturi (2013); the question for each start stays open |
| `NonMonotone.lean` | Theorem 4: weak convergence is not monotone in `k` |
| `WeakThresholds.lean` | Thresholds for weak convergence on cycles and complete graphs |
| `SingleInstance.lean` | Theorem 5: which single instances converge (second pull request, same day) |
| `AcyclicHighDegLength.lean` | At most `n²` moves on the graphs of Theorem 1 (close to the paper's own proofs) |
| `ExponentialLength.lean` | One convergent instance with exponentially many moves (known for `k = 1`) |
| `StrongCharFromSingle.lean` | Theorem 1 proved again, from Theorem 5 |
| `PolyDecision.lean` | A computable function that decides Theorem 5, with a bound on its tally of steps |
| `WeakGeneral.lean` | Weak convergence on graphs that are not bipartite: a sufficient condition (a corollary of Theorem 3) and two examples |
| `WeakChar.lean` | Weak convergence: a wider sufficient condition (Theorem 10), an obstruction (Theorem 11), a 6-vertex example (Theorem 12) |
| `WeakExact.lean` | Theorem 13: for degrees below `3k`, the obstruction of Theorem 11 is the exact condition; Theorem 14: `k = 1` |
| `WeakEmptyExact.lean` | Theorem 15: the start from the empty matching, for degrees below `3k` (a sufficient condition; exact in one case) |
| `WeakHardness.lean` | A reduction from 3-SAT: to decide weak convergence of each profile is coNP-hard for `k = 2` and maximum degree 5 |
| `WeakHardnessK.lean` | The same reduction for each `k ≥ 2`, with maximum degree `2k + 1` |
| `WeakHardnessDeg4.lean` | For `k = 2`: the reduction with maximum degree 4; each degree below `2k` gives weak convergence |
| `WeakEmptyHardness.lean` | For `k = 2`: the start from the empty matching is hard too (maximum degree 4; one graph for both starts) |
| `WeakEmptyHardnessK.lean` | Each `k ≥ 2`: one graph of maximum degree `2k` for both starts; it covers the hard side of the four files above |
| `WeakEmptyExact2.lean` | The start from the empty matching: which matchings can be reached (a lemma), and a wider obstruction (Theorem 21a); not an exact condition |
| `WeakProfileDeg2k.lean` | ONE profile from the empty matching: a reduction from 3-SAT at maximum degree `2k` (no triangle, 3 colours); each degree below `2k` and each bipartite graph give yes |
| `WeakProfileEachStart.lean` | ONE profile from EACH start: a reduction from 3-SAT (incomplete lists with no degree bound, and complete lists); the instance of `WeakProfileDeg2k.lean` has a start that reaches no `k`-stable matching |
| `WeakProfileCoNP.lean` | ONE profile from EACH start, the other direction: a reduction from 3-SAT where a `k`-stable matching always exists and the empty start always converges, and each start converges exactly when the formula is NOT satisfiable (incomplete lists) |
| `WeakProfileSum.lean` | The disjoint sum of two profiles converges weakly exactly when both do; with the two files above, one profile for a pair of formulas: "the first is satisfiable and the second is not" |
| `WeakProfileDegNP.lean` | ONE profile from EACH start at a bounded degree: a reduction from 3-SAT at maximum degree `4k + 3` (11 for `k = 2`; incomplete lists) |
| `WeakProfilePi2.lean` | ONE profile from EACH start, formulas with two groups of variables: each start converges exactly when for EACH value of the first group SOME value of the second makes the formula true (a problem that is complete for `Π₂ᵖ`; incomplete lists, no degree bound) |
| `WeakProfileDegCoNP.lean` | ONE profile from EACH start at a bounded degree, the other direction: at maximum degree `3k + 2` (8 for `k = 2`) a `k`-stable matching always exists, the empty start always converges, and each start converges exactly when the formula is NOT satisfiable |
| `WeakProfileDegDP.lean` | The disjoint sum of the two bounded-degree instances: at maximum degree `4k + 3`, one profile for a pair of formulas: "the first is satisfiable and the second is not" |
| `WeakProfileCoNPComp.lean` | From incomplete lists to complete lists by one fixed order behind each list: weak convergence is kept under two conditions; with it, for COMPLETE lists, one profile from EACH start converges exactly when the formula is NOT satisfiable |
| `WeakProfilePi2Comp.lean` | For COMPLETE lists: each start converges exactly when for EACH value of the first group of variables SOME value of the second makes the formula true (a corollary of `WeakProfilePi2.lean` and `WeakProfileCoNPComp.lean`) |
| `ShortestPathExp.lean` | The SHORTEST path can be exponentially long: for each `k ≥ 2`, complete lists on `14m + 4k + 5` agents and a start from which a `k`-stable matching is reached, and each sequence of `k`-blocking moves that reaches one has at least `4 · 2^m` moves |
| `WeakProfileDegPi2.lean` | ONE profile from EACH start at a bounded degree, two groups of variables: at maximum degree `4k + 3` (11 for `k = 2`) each start converges exactly when for EACH value of the first group SOME value of the second makes the formula true |
| `WeakProfileEachDeg.lean` | ONE profile from EACH start at maximum degree `2k` (4 for `k = 2`): a `k`-stable matching always exists, the empty start always converges, and each start converges exactly when the formula is NOT satisfiable, for each `k ≥ 2`; below maximum degree `2k` each profile converges from each start (`WeakHardnessDeg4.lean`) |
| `ReachQBFDefs.lean` | ONE profile from a GIVEN start, file 1 of 7: quantified Boolean formulas (`QBF`, `QBF.eval`), the instance (`QBFV`, `qbfGraph`, `qbfProfile`, `qbfStart`) and its count |
| `ReachQBF.lean` | file 2: lists and ranks; if the formula is true, a `k`-stable matching is reached from the start (`reach_qbf_complete`) |
| `ReachQBFSoundInv.lean` | file 3: a set `Inv` of matchings given by local states; it holds at the start and has exactly one single agent |
| `ReachQBFSound.lean` | file 4: a matching of `Inv` with no `k`-blocking pair gives a true formula; no move makes two agents single; the moves at a variable, at a port and in the return phase stay in `Inv` |
| `ReachQBFSoundAct.lean` | file 5: the moves in the forward phase of each module and at the root stay in `Inv` |
| `ReachQBFSoundEnd.lean` | file 6: each move stays in `Inv` (`inv_step`); if a `k`-stable matching is reached from the start, the formula is true (`reach_qbf_sound'`) |
| `ReachQBFIff.lean` | file 7: with incomplete lists and each `k ≥ 2`, a `k`-stable matching is reached from the given start exactly when the quantified formula is true (`reach_qbf_iff`) |
| `ReachQBFComplete.lean` | ONE profile from a GIVEN start with COMPLETE lists: a general lemma (a matching with one single agent has the same `k`-blocking pairs after its lists are made complete, under a condition on the end of the list of the single agent), and with it the statement of `ReachQBFIff.lean` for complete lists (`reach_qbfComp_iff`) |
| `ReachQBFDeg.lean` | ONE profile from a GIVEN start at maximum degree `4k + 2` (10 for `k = 2`): a general lemma (shared padding agents can be replaced by private ones for each agent), and with it the statement of `ReachQBFIff.lean` on graphs of maximum degree `4k + 2` (`reach_qbfDeg_iff`, `qbfDegGraph_degree_le`) |
| `ReachQBFLowSplit.lean`, `ReachQBFLowInst.lean`, `ReachQBFLow.lean` | ONE profile from a GIVEN start at maximum degree `3k` (6 for `k = 2`): a general lemma (under an invariant, an agent with too many neighbours can be replaced by a chain of vertices), its conditions for the instance of the seven files, and with it the statement of `ReachQBFIff.lean` on graphs of maximum degree `3k` (`reach_qbfLow_iff`, `qbfLowGraph_degree_le`) |
| `ReachQBFLower.lean` (with its parts `ReachQBFLowerHT.lean`, `ReachQBFLowerDefs.lean`, `ReachQBFLowerComp.lean`, `ReachQBFLowerCallAuto.lean`, `ReachQBFLowerSoundCall.lean`, `ReachQBFLowerSoundBit.lean`, `ReachQBFLowerSound.lean`) | ONE profile from a GIVEN start at maximum degree `2k + 1` (5 for `k = 2`): an instance of its own, in which each core agent has at most 2 "in" and 2 "out" neighbours, with at most `(2k − 1) · 350 · Φ.size` vertices; a `k`-stable matching is reached from its start exactly when the formula is true (`reach_qbfLower_iff`, `qbfLowerGraph_degree_le`). At maximum degree `2k` each reached matching is reached by at most `n³` moves (`ReachDeg2kShort.lean`) |
| `ReachDeg2kShort.lean` | An UPPER bound at maximum degree `2k`, for each `k ≥ 1`: each matching that `k`-blocking moves reach from an acceptable start is reached by at most `n³` moves (`kReachable_short_of_degree_le_two_mul`) |
| `ShortestPathExpDeg.lean` | The SHORTEST path can be exponentially long at a bounded degree: for each `k ≥ 2`, incomplete lists of maximum degree `4k` (8 for `k = 2`) on `(14m + 3)(4k + 3)` agents and a start from which a `k`-stable matching is reached and each sequence to one has at least `4 · 2^m` moves (a corollary of `ShortestPathExp.lean`) |
| `ShortestPathExpLow.lean` | The bound of `ReachDeg2kShort.lean` does not hold at one more degree: for each `k ≥ 2`, incomplete lists of maximum degree `2k + 1` (5 for `k = 2`) on `(12m + 7)(2k − 1)` agents, a start and ONE `k`-stable matching that is reached from it, with at least `2^m` moves in each sequence between the two (`exists_deg_two_mul_add_one_exp_shortest_path`) |
| `ShortestPathExpAny.lean` (with its parts `ShortestPathExpAnyDefs.lean`, `ShortestPathExpAnyDead.lean`, `ShortestPathExpAnyCfg.lean`, `ShortestPathExpAnyStep.lean`) | At maximum degree `2k + 1` the nearest `k`-stable matching can be exponentially far: for each `k ≥ 2`, incomplete lists of maximum degree `2k + 1` (5 for `k = 2`) on `(52m + 7)(2k − 1)` agents and a start from which a `k`-stable matching is reached and each sequence to ANY `k`-stable matching has at least `2^m` moves (`exists_deg_two_mul_add_one_exp_shortest_path_any`) |
| `ShortestPathExpBip.lean` (with its parts `ShortestPathExpBipCore.lean`, `ShortestPathExpBipDead.lean`, `ShortestPathExpBipCfg.lean`, `ShortestPathExpBipSteps1.lean`, `ShortestPathExpBipRet.lean`, `ShortestPathExpBipFlip.lean`) | On a BIPARTITE graph of maximum degree `2k + 1` ONE given `k`-stable matching can be exponentially far: for each `k ≥ 2`, a graph with a 2-colouring on `(18m + 6)(4k − 3)` agents, a start and one reached `k`-stable matching with exactly `28 · 2^m − 2m − 26` moves in each sequence between them (`exists_bipartite_deg_two_mul_add_one_exp_shortest_path`, `length_eq_of_dynamics_to_bipTarget`); another `k`-stable matching is near |
| `ReachTargetBip.lean` (with its parts `ReachTargetBipCore.lean`, `ReachTargetBipDefs.lean`, `ReachTargetBipBit.lean`, `ReachTargetBipComp.lean`, `ReachTargetBipFrozen.lean`, `ReachTargetBipFlip.lean`, `ReachTargetBipSound.lean`) | On a BIPARTITE graph of maximum degree `2k + 1`, the question "is this GIVEN `k`-stable matching reached from this start": for each quantified Boolean formula and each `k ≥ 2`, a graph with a 2-colouring on at most `(4k − 3) · 42 · Φ.size` vertices, a start, and a target that is `k`-stable for each formula and is reached exactly when the formula is true (`reach_target_bip_iff`, `bipQBFTarget_isKStable`, `bipQBFGraph_degree_le`) |
| `ReachTargetBipComplete.lean` (with its part `ReachTargetBipCompleteCore.lean`) | The statement of `ReachTargetBip.lean` with COMPLETE lists: on the complete bipartite graph between two sides of the same size (at most `(4k − 3) · 21 · Φ.size` agents on each side; each agent ranks each agent of the other side), for each quantified Boolean formula and each `k ≥ 2`, a start and a target that is `k`-stable for each formula and is reached exactly when the formula is true (`reach_target_bipCompSum_iff`, `bipQBFTargetSum_isKStable`); the same agents, start and target as in `ReachTargetBip.lean`, each list made complete in one fixed order; with a general lemma for such completions (`kReachable_bipComplete_iff_of_inv`) |
| `ReachTargetBip2k.lean` (with its parts `ReachTargetBip2kCore.lean`, `ReachTargetBip2kDyn.lean`) | On a BIPARTITE graph of maximum degree `2k`, the question "is this GIVEN `k`-stable matching reached from this start": for each 3-SAT formula with `m` clauses and each `k ≥ 2`, a graph with a 2-colouring on `(4k − 3) · 28m` vertices, a start, and a target that is `k`-stable for each formula and is reached exactly when the formula is satisfiable (`reach_target_bip2k_iff`, `bip2kTarget_isKStable`, `bip2kGraph_degree_le`); the gadgets follow a known reduction for `k = 1` |
| `ReachTargetBelow.lean` (with its part `ReachTargetBelowCore.lean`) | At maximum degree BELOW `2k` (each graph, each `k ≥ 1`), the question "is this matching reached from this start": an exact condition with four clauses that a program can test (`kReachable_iff_reachBelowCond_of_degree_le`), and each sequence between the two matchings has the same number of moves, at most `n / 2` (`length_eq_newEdgeCount_of_isKDynamics_of_degree_le`); that each agent moves at most once there is Theorem 1 of the source paper |
| `ReachTargetForest.lean` (with its parts `ReachTargetForestCore.lean`, `ReachTargetForestDyn.lean`) | On a BIPARTITE graph in which NO two vertices of degree at least `2k` are neighbours (so each profile on it converges, by `StrongChar.lean`), the question "is this GIVEN `k`-stable matching reached from this start": for each 3-SAT formula and each `k ≥ 2`, a graph on `(8k − 4) n + (18k − 18) m` vertices, a start, and a target that is `k`-stable for each formula and is reached exactly when the formula is satisfiable (`reach_target_forest_iff`, `forestGraph_high_indep`, `forestGraph_strongConverges`); an ADAPTATION of the known reduction for `k = 1` (Hoefer and Wagner); the degree of the high vertices is not bounded |
| `ReachTargetIndep2k.lean` (with its parts `ReachTargetIndep2kCore.lean`, `ReachTargetIndep2kSound.lean`, `ReachTargetIndep2kComp.lean`) | On a BIPARTITE graph of maximum degree `2k` in which NO two vertices of degree `2k` are neighbours, the question "is this GIVEN `k`-stable matching reached from this start": for each 3-SAT formula and each `k ≥ 2`, a graph on `(4k − 5)(4n + 24m)` vertices, a start, and a target that is `k`-stable for each formula and is reached exactly when the formula is satisfiable (`reach_target_indep2k_iff`, `indepGraph_degree_le`, `indepGraph_high_indep`); a STRONGER statement than those of `ReachTargetBip2k.lean` and `ReachTargetForest.lean`; the variable gadget follows the known reduction for `k = 1` (Hoefer and Wagner), the chain of splitters is added |
| `WeakProfileDeg3kNP.lean` | ONE profile from EACH start at maximum degree `3k` (6 for `k = 2`): each start converges exactly when the formula is satisfiable (the instance of `WeakProfileDegNP.lean` has maximum degree `4k + 3`); and, with the instance of `WeakProfileEachDeg.lean`, the pair statement (the first formula satisfiable and the second not) at maximum degree `3k` |
| `WeakProfileDeg3kPi2.lean` | ONE profile from EACH start at maximum degree `3k` (6 for `k = 2`), two groups of variables: each start converges exactly when for EACH value of the first group SOME value of the second makes the formula true, for each formula (the instance of `WeakProfileDegPi2.lean` has maximum degree `4k + 3` and needs a normal form) |

## The question

Fanelli and Moscardelli (*Approximately Stable Matching*, ECAI 2025,
[doi:10.3233/FAIA251234](https://doi.org/10.3233/FAIA251234)) study a dynamics. A pair
`{i, j}` of neighbours `k`-blocks a matching when both agents gain at least `k` rank
positions. The move matches `i` with `j`; their old partners become single. A single agent has
the rank `degree + 1`. An instance is `k`-convergent when no sequence of `k`-blocking moves
visits one matching two times.

The paper proves: an instance converges when `k_i ≥ ⌈(δ_i + 1)/2⌉` for each agent (its
Theorem 1); on complete graphs with `n ≥ 5` agents some instance does not converge at
`⌈n/2⌉ - 1` (its Theorem 2); on an acyclic graph each instance converges at `k = 1`, in at most
`|N|³/8` moves (its Theorem 4 and the remark after its Theorem 5). These theorems of the paper
are not formalized here as stated. The statements below contain the convergence part of the
first and of the third as special cases (not the paper's bound on the number of moves in its
Theorem 1).

## Definitions (`Defs.lean`, `namespace Roommates.Convergence`)

`IsKBlockingPair` and `IsKStable` are those of Part 2 (`RoommatesGraph/Defs.lean`).

- `KBlockingStep G rank k μ μ'`: `μ` is acceptable and `μ'` is `μ` after the move of one
  `k`-blocking pair.
- `IsKDynamics G rank k σ`: `σ 0` is acceptable and each `σ t → σ (t + 1)` is a
  `KBlockingStep`.
- `StrongConverges G rank k`: the step relation is well-founded (no infinite sequence of
  moves). `StrongConvergesFromEmpty`: the same for the matchings that the empty matching can
  reach. `StrongConvergesIn G rank k h`: each dynamics has at most `h` moves.
- `WeakConverges G rank k`: from each acceptable matching some sequence of `k`-blocking moves
  reaches a `k`-stable matching. `WeakConvergesFromEmpty`: the same from the empty matching
  only.
- Each notion also has a form with one threshold for each agent (`k : α → ℕ`, names with
  `Vec`); the scalar form is the constant vector (`Iff.rfl`).

On a finite set of agents, `StrongConverges` is the paper's notion:

```lean
theorem strongConverges_iff_no_cycle [Fintype α] {G : SimpleGraph α} {rank : α → α → ℕ} {k : ℕ} :
    StrongConverges G rank k ↔
      ∀ (h : ℕ) (σ : Fin (h + 1) → Matching α), IsKDynamics G rank k σ → Function.Injective σ
```

## Statements

**Theorem 1 (`StrongChar.lean`).** Each strict profile on `G` converges for `k` exactly when
the vertices of degree at least `2k` span a forest.

```lean
theorem strongConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic

-- One threshold for each agent.
theorem vecStrongConvBound_iff_highDeg_acyclic (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    (∀ p : GraphProfile G, VecStrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic

-- Start from the empty matching or from each matching: the same graphs.
theorem strongConvBound_iff_strongEmptyConvBound (G : SimpleGraph α) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (∀ p : GraphProfile G, StrongConvergesFromEmpty G p.rank k)

theorem strongConvBound_one_iff_isAcyclic (G : SimpleGraph α) [DecidableRel G.Adj] :
    (∀ p : GraphProfile G, StrongConverges G p.rank 1) ↔ G.IsAcyclic

theorem strongConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    strongConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2
```

The paper's Theorem 1 with one `k` for all agents is the case where no vertex has degree at
least `2k`. Its Theorem 4 is the case `k = 1` on a forest. The statement adds the converse and
each graph between these cases.

**Theorem 2 (`ForestLength.lean`).** On a forest with a proper 2-colouring with classes `A`
and `B`, each dynamics has at most `|A| · |B| ≤ ⌊n²/4⌋` moves, for each `rank` function and
each `k ≥ 1`. On the path with `n` vertices a strict profile and a dynamics from the empty
matching with exactly `⌊n²/4⌋` moves exist.

```lean
theorem strongConvergesIn_of_isAcyclic_bipartition (T : SimpleGraph α) (hT : T.IsAcyclic)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (c : α → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v) :
    StrongConvergesIn T rank k
      ((Finset.univ.filter (fun x => c x = false)).card *
       (Finset.univ.filter (fun x => c x = true)).card)

theorem strongConvergesIn_of_isAcyclic (T : SimpleGraph α) (hT : T.IsAcyclic)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    StrongConvergesIn T rank k ((Fintype.card α) ^ 2 / 4)

theorem exists_dynamics_path_eq_sq_div_four (n : ℕ) :
    ∃ (p : GraphProfile (pathGraph n)) (σ : Fin (n ^ 2 / 4 + 1) → Matching (Fin n)),
      IsKDynamics (pathGraph n) p.rank 1 σ ∧ σ ⟨0, by omega⟩ = emptyMatching (Fin n)
```

The bound `⌊n²/4⌋` is attained on paths. For other trees the largest number of moves can be
smaller; no exact formula for each tree is proved here.

**Theorem 3 (`BipartiteWeak.lean`).** On a bipartite graph, for each `rank` function and each
`k ≥ 1`, from each acceptable matching some sequence of `k`-blocking moves reaches a
`k`-stable matching.

```lean
theorem weakConverges_of_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    WeakConverges G rank k
```

For `k = 1` this is the theorem of Roth and Vande Vate (1990). The statement for `k ≥ 2` is
the addition.

**Theorem 3 with a bound on the number of moves (`BipartiteShort.lean`, added on 2026-12-09).**
On a bipartite graph, for each `rank` function, each `k ≥ 1` and each acceptable matching
`μ₀`, some sequence of at most `n² / 2` `k`-blocking moves from `μ₀` ends in a `k`-stable
matching (`n` is the number of vertices).

```lean
namespace Roommates.Convergence.BipartiteShort

theorem kStable_reached_short_of_isBipartite (G : SimpleGraph α) (hbip : G.IsBipartite)
    (rank : α → α → ℕ) {k : ℕ} (hk : 1 ≤ k) {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 2 ∧ IsKDynamics G rank k σ ∧ σ 0 = μ₀ ∧
      IsKStable G rank k (σ (Fin.last h))
```

What this is, and what it is not (the judgments of the audit of this file, and what the
supervisor read):

- **For `k = 1` this is a known theorem.** H. Ackermann, P. W. Goldberg, V. S. Mirrokni,
  H. Röglin and B. Vöcking, "Uncoordinated two-sided matching markets", SIAM J. Comput.
  40 (2011), Theorem 4: from each matching a sequence of at most `2nm` best responses
  (`n` women, `m` men; strict lists) leads to a stable matching; the proof has two
  phases. M. Hoefer and L. Wagner, "Matching dynamics with constraints", WINE 2014
  (arXiv:1409.4304), Theorem 3.1, use the same two phases for incomplete lists with
  ties (at most `|U| · |W|` moves in each phase, in the proof of that theorem).
- **The file is that proof with `k` added**: the same two phases for `k`-blocking pairs
  and for each rank function. In each phase the quantity that goes down is a count of
  the agents of the other colour with a strictly smaller rank than the partner. No
  earlier statement found for `k ≥ 2` in the audit's search; the step from `k = 1` is
  small. It is not a corollary of the theorem with ties by a change of the lists: for
  `k ≥ 2`, "at least `k` ranks better" is not a weak order.
- It gives Theorem 3 (`BipartiteWeak.lean`) with a bound. The two files have different
  proofs; no Lean lemma derives one statement from the other.
- SOME `k`-stable matching, not a given one (ONE given reached `k`-stable matching can
  be exponentially far for `k ≥ 2`: `ShortestPathExpBip.lean`, below, added later on the
  same day). Only an upper bound, and not claimed best
  possible: in the audit's searches the sequence of the two phases has at most 34 moves
  at `n = 14` (the bound is 98), and the least number of moves is at most 7 for `n ≤ 12`
  (COMPUTED).
- Nothing on EACH sequence of moves: for `k = 1`, random moves need exponentially many
  steps with high probability on some instances (Ackermann et al., Theorems 2 and 6).
- With `ShortestPathExpAny.lean` (below), each half a Lean statement: on a bipartite
  graph the nearest `k`-stable matching is at most `n² / 2` moves from each acceptable
  matching (`k ≥ 1`); on a graph that is not bipartite, of maximum degree `2k + 1`, it
  can be `2^m` moves away (`k ≥ 2`, `(52m + 7)(2k − 1)` vertices).
- No statement on the complexity of a decision problem.

**Ordinary blocking pairs (`k = 1`), the marriage model with COMPLETE lists: "is this GIVEN stable matching reached from this matching?" as a reduction from 3-SAT (`K1CompleteTarget.lean` and two files with its parts, added on 2026-12-10).**
First what is known. (1) With INCOMPLETE strict lists the question is NP-hard: M. Hoefer
and L. Wagner, "Matching dynamics with constraints" (arXiv:1409.4304), Theorem 3 of
Section 2.2, case 5 (numbered 2.3 in the arXiv HTML form), proof in appendix A.5.
`K1CompleteTargetRed.lean` proves THAT theorem again in Lean, with their instance: the
audit built the instance from the paper for 13 formulas and found the same vertices,
edges, start and target. It is not a result of this library. (2) With complete lists
and two sides of the same size (the model of these files): A. Roth and J. Vande Vate
(Econometrica 58, 1990): each matching reaches SOME stable matching, and each stable
matching is reached from the empty matching. K. Rudov, "Fragile stable matchings"
(arXiv:2403.12183), Theorem 1: EACH unstable matching reaches EACH stable matching
exactly when the market has no non-trivial fragment (the supervisor read the model and
the theorem in the paper). That theorem does not say, for a market WITH such a
fragment, which pairs of a start and a stable matching are reached.

What is added: a general lemma (`K1CompleteTargetProj.lean`). For `k = 1`, when each list
is made complete by adding the other agents of the other side at its END, in any fixed
order, the matchings of acceptable pairs that are reached from a matching of acceptable
pairs are the same as before. With it the known reduction gives the statement for
complete lists. The lemma has a short proof (a move with the complete lists becomes one
move or no move when the pairs that are not acceptable are taken away). In the audit's
search (35 minutes) no earlier statement of the lemma or of the statement for complete
lists was found; a person of the field may see the lemma as a simple step. The three
files import `ReachTargetBipCompleteCore.lean`, `Complexity/NPComplete.lean` and, through
them, Mathlib.

```lean
namespace Roommates.Convergence.K1CompleteTarget

-- `KReachable`, `IsKStable`, `IsAcceptable` are in `Defs.lean`; `bipListGraph`, `bipListProfile` (the
-- graph and the profile of the lists `pref`), `completeBipGraph`, `bipCompleteProfile` (each list
-- `pref u`, then the other vertices of the other colour in the order `master`) and
-- `completeBipSumGraph` are in `ReachTargetBipCompleteCore.lean`. `α` is a finite type.
theorem kReachable_k1_bipComplete_iff [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ₀ μ' : Matching α}
    (hacc0 : IsAcceptable (bipListGraph pref color hcol hsymm) μ₀)
    (hacc' : IsAcceptable (bipListGraph pref color hcol hsymm) μ') :
    KReachable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ₀ μ' ↔
    KReachable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1 μ₀ μ'

theorem isKStable_k1_bipComplete_iff_of_perfect [Fintype α]
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {μ : Matching α}
    (hacc : IsAcceptable (bipListGraph pref color hcol hsymm) μ)
    (hperf : ∀ u : α, μ.val u ≠ u) :
    IsKStable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank 1 μ ↔
    IsKStable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank 1 μ

-- The known reduction (incomplete lists), proved again:
theorem k1_reach_inc_iff (φ : Formula) :
    KReachable (k1IncGraph φ) (k1IncProfile φ).rank 1 (k1Start φ) (k1Target φ) ↔
    φ.Satisfiable

-- Complete lists:
theorem card_k1Side_eq (φ : Formula) :
    Fintype.card (K1Side φ) = 2 * φ.numVars + 2 * φ.clauses.length

theorem k1Target_isKStable_compSum (φ : Formula) :
    IsKStable (completeBipSumGraph (K1Side φ) (K1Side φ))
      (k1CompSumProfile φ).rank 1 (k1Target φ)

theorem reach_target_k1_completeBip_iff (φ : Formula) :
    KReachable (completeBipSumGraph (K1Side φ) (K1Side φ))
      (k1CompSumProfile φ).rank 1 (k1Start φ) (k1Target φ) ↔
    φ.Satisfiable
```

In words (`n` variables, `m` clauses):

- `kReachable_k1_bipComplete_iff` (the general lemma): lists `pref` on a finite set with
  two colours (no repeat, symmetric, each entry of the other colour), any order `master`
  of all vertices, and two matchings that are acceptable for the lists `pref`: one is
  reached from the other with the complete lists exactly when it is reached with the
  lists `pref`. No other hypothesis: the two sides may have different sizes and a list
  may be empty. For `k = 2` the statement is false (the audit: 747 of 800 random
  instances; the smallest has two agents on each side), which is why the file for
  `k ≥ 2`, `ReachTargetBipComplete.lean`, needs an invariant.
- `isKStable_k1_bipComplete_iff_of_perfect`: for a PERFECT matching of acceptable pairs,
  "1-stable" is the same with the complete lists and with the lists `pref`. Without
  "perfect" it is false (two single agents of different sides block with complete
  lists).
- `k1_reach_inc_iff`: the known theorem. Sides of size `2n + 2m`; the target is reached
  from the start exactly when the formula is satisfiable (incomplete lists).
- `reach_target_k1_completeBip_iff`: on the complete bipartite graph between the two
  sides, with the profile `k1CompSumProfile φ` (each agent ranks each agent of the other
  side), the matching `k1Target φ` is reached from `k1Start φ` exactly when the formula is
  satisfiable. `k1Target φ` is 1-stable for each formula (`k1Target_isKStable_compSum`). In
  `k1Start φ` each agent is matched (by its definition; not a theorem of the files).

With the facts that are NOT in Lean (3-SAT is NP-complete; the instance is computed in
polynomial time), the question "is this given stable matching reached from this given
matching by blocking pairs" is NP-hard in the marriage model with complete strict lists
and two sides of the same size. The word "NP-complete" is NOT used here: this project
knows no polynomial bound on the length of a shortest sequence between two given
matchings for general strict lists (the bound in the text of Hoefer, Vaz and Wagner,
its Theorem 2, is for correlated preferences).

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the first paragraph): the reduction is a known theorem, proved again
  in Lean with the instance of its authors. Added: the lemma, and with it the statement
  for complete lists. Do not read it as a reduction of this library.
- Next to Rudov's theorem: each tested instance with a clause has a non-trivial fragment
  in the sense of that paper (COMPUTED by the audit, 11 of 11 instances). So the
  instances are markets in which not each pair is reached, and the statement says that
  to decide which pairs are reached is NP-hard there (with the facts not in Lean).
- ONE given target. In each tested instance SOME stable matching is `2n` moves from the
  start, and the target, when it is reached, is `2n + 3m` moves from the start (COMPUTED
  by the audit, 146 formulas).
- `k = 1` only. For `k ≥ 2` with complete lists: `ReachTargetBipComplete.lean` (quantified
  Boolean formulas).
- Two sides (the marriage model), not one set of agents (roommates).
- The lemma is a statement on WHICH matchings are reached. That it also keeps the least
  number of moves follows from its two step lemmas (and agrees with a test of the
  worker), but is not a Lean statement.
- 17 of the 35 public theorems are helper lemmas and 11 are small lemmas on the
  instance (code, not changed).
- What was read: by the record of its session the audit opened each of the 1,885 lines
  that it judged. The Lean kernel checks each proof.
- Open: is the question in NP (a polynomial bound on the least number of moves between
  two given matchings, for general strict lists)? For the class "one side of degree at
  most 2" see `K1ShortPath.lean`, below (added later on 2026-12-10).

**The value for EACH number of agents `n ≥ 4`: the largest least number of moves from a part of a stable matching to a stable matching that is reached is `3 ⌊n/2⌋ − 4`, and one less for 6 to 11 agents (`TargetExactAll.lean`, `TargetUpperMatched.lean`, `TargetUpperMatchedCore.lean`, added on 2026-12-23).**
First what is known. The public files of 2026-12-12: the upper bound `(3/2) n − 4` on each
graph (`TargetUpper.lean`), and the value `(3/2) n − 4` for each even `n ≥ 12` and 2 for `n` = 4
(`TargetExact.lean`). Open there: odd `n`, and `n` = 6, 8, 10, where the families of this
library need one move less than the bound. For the earlier work on bounds see the
section on `TargetUpper.lean` below. **These files decide those cases: one theorem gives
the value for each `n ≥ 4`.**

```lean
namespace Roommates.Convergence.TargetExactAll

-- `IsKStable`, `KReachable`, `IsKDynamics` are in `Defs.lean`; `IsSubmatching` in `BipartiteK1TargetCore.lean`;
-- `leastMoves` in `TargetExact.lean`.
def exactBound (n : ℕ) : ℕ :=
  if 6 ≤ n ∧ n ≤ 11 then 3 * (n / 2) - 5 else 3 * (n / 2) - 4

theorem exact_worst_case_all {n : ℕ} (hn : 4 ≤ n) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = n →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ exactBound n ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ exactBound n) ∧
    (∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj)
      (c : Fin n → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin n)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin n)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → exactBound n ≤ h) ∧
      leastMoves G p.rank μ₀ μ = exactBound n)

-- `TargetUpperMatchedCore.lean`, `TargetUpperMatched.lean`: the count with the agents that have a partner.
def matchedVerts {α : Type*} [Fintype α] [DecidableEq α] (μ₁ : Matching α) : Finset α :=
  Finset.univ.filter (fun x => μ₁.val x ≠ x)

theorem kReachable_three_halves_minus_four_matched_ne
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) (hreach : KReachable G p.rank 1 μ₀ μ)
    (hne : μ₁ ≠ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      2 * h' + 8 ≤ 3 * (matchedVerts μ₁).card ∧
      Even (matchedVerts μ₁).card ∧
      (matchedVerts μ₁).card = (matchedVerts μ).card ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ
```

In words:

- `exactBound n` is `3 ⌊n/2⌋ − 5` for `6 ≤ n ≤ 11` and `3 ⌊n/2⌋ − 4` for the other `n`. Its values
  for `n` = 4 … 16: 2, 2, 4, 4, 7, 7, 10, 10, 14, 14, 17, 17, 20.
- `exact_worst_case_all`: let `n ≥ 4`. First part: for EACH type with `n` agents, each graph
  on it (two sides or one set of agents; lists complete or not), each strict profile,
  each stable matching `μ₁`, each part `μ₀` of `μ₁` and each stable matching `μ` that is
  reached from `μ₀`, there is a sequence of at most `exactBound n` moves from `μ₀` to `μ`
  (and `leastMoves ≤ exactBound n`). Second part: there is ONE instance on `Fin n`,
  2-coloured, with such `μ₁`, `μ₀`, `μ`, in which each sequence of moves from `μ₀` to `μ` has at
  least `exactBound n` moves (and `leastMoves = exactBound n`).
- `kReachable_three_halves_minus_four_matched_ne`: the upper bound with the number `m` of
  agents that have a partner in `μ₁` in place of the number of all agents:
  `2 h' + 8 ≤ 3 m`. The number `m` is even, and it is the same for each stable matching.
  For odd `n` this gives one move less than the bound of `TargetUpper.lean`.
- Why one move less for 6 to 11 agents (the audit's reading; the Lean proof is the
  files): the proof of `TargetUpper.lean` handles the agents on which `μ₁` and `μ` differ
  tree by tree, and a tree with `L` pairs costs at most `3 L − 4` moves. These files show
  that a tree with 3, 4 or 5 pairs costs at most `3 L − 5`. With 6 to 10 agents that
  have a partner, each case (two or more trees; one tree and pairs outside it; one
  small tree; one tree with 3 to 5 pairs) then gives `2 h' + 10 ≤ 3 m`; with fewer, the
  bound of `TargetUpper.lean` is enough.
- `addIsolated_invariance`: one more agent with no neighbour changes nothing: stable,
  part of, reached, the sequences of each length and `leastMoves` are the same before
  and after. This gives the instance for each odd `n` from the instance for `n − 1`.
- The instances: 4 agents: `TargetExact.lean`; 6 agents: an instance of this file (lists
  `0: 2, 4, 1`; `1: 0, 3`; `2: 3, 0`; `3: 1, 2`; `4: 5, 0`; `5: 4`; from `{0,1}, {2,3}` to
  `{0,2}, {1,3}, {4,5}` in 4 moves and in no fewer; checked by the kernel with `decide`); 8
  and 10 agents: the family of `TargetLower.lean`; each even `n ≥ 12`: the family of
  `TargetLowerMore.lean`; each odd `n`: one more agent with no neighbour.
- The file also has the statement by ranges of `n`, each with its formula written out
  (`exact_worst_case_four_five`, `exact_worst_case_six_to_eleven`, `exact_worst_case_ge_twelve`,
  `lower_bound_of_odd_ge_thirteen`), and the two upper bounds with `Fintype.card α`
  (`kReachable_three_halves_floor_minus_four`, `kReachable_three_halves_floor_minus_five_small`, in
  `TargetUpperMatched.lean`).

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **The value for each `n ≥ 4`, for one kind of start.** The start is a part of a stable
  matching (each of its pairs is a pair of one stable matching). The value is a
  maximum over all graphs, all strict lists, all such starts and all stable matchings
  that are reached. For other starts nothing is decided (with ANY acceptable start, 4
  agents can need 3 moves: COMPUTED, see the note on `TargetExact.lean`).
- **A large COPY of a public file.** 1,148 of the 1,306 lines of `TargetUpperMatchedCore.lean`
  that are not blank, and 255 of the 427 of `TargetUpperMatched.lean`, are lines of the
  public `TargetUpper.lean` (1,403 lines in all; counts on the files that the audit
  judged). The reason: the tree lemmas of `TargetUpper.lean` are private, and one of them
  needed a stronger conclusion (the cost `3 L − 5` above). **The audit recommended to
  change `TargetUpper.lean` first and to publish no copy. The files are published with
  the copy; that change is not done.** If it is done later, `TargetUpperMatchedCore.lean` goes
  away, with its three public declarations `compEntry1`, `compEntry2`, `proc_root_matched`
  (they exist only for the cut between the two files: do not build on them); the
  statements of `TargetUpperMatched.lean` and `TargetExactAll.lean` can stay as they are (the
  audit's judgment).
- **What is not a copy** (1,232 lines by the audit's count): the cost `3 L − 5` for trees
  with 3 to 5 pairs; the count with the agents that have a partner, and its parity;
  the agent with no neighbour; the move of an instance to `Fin (n + 1)`; the 6-agent
  instance. The audit: not a short corollary of the public files.
- **Not in Lean.** `n < 4`: the values are 1 and 1 for `n` = 2 and 3 (COMPUTED); `exactBound` is
  0 there, so the theorem asks for `4 ≤ n`. A lower bound with COMPLETE lists for
  `n ≥ 5`: the first part holds for complete lists too, but each instance of the
  second part has at most 3 neighbours for an agent (only the 4-agent instance, two
  sides with 2 + 2 agents, has complete lists). COMPUTED by the supervisor (searches,
  not a proof): with complete lists the largest values found at 6, 8, 10 agents are
  the same numbers 4, 7, 10 (see the note below). Starts that are not a part of a
  stable matching; lists with ties; `k ≥ 2`.
- **Earlier work.** The search of the audit (10 minutes, 11 queries, 4 texts opened; it
  also read the search records of the audits of `TargetUpper.lean` and `TargetExact.lean`) found
  no earlier statement of these values. No person of the field has read these files.
- Of the 10 public theorems 1 is the end statement, 4 are parts of it by ranges of `n`, 3
  are upper bounds, 1 is the statement on the agent with no neighbour, and 1
  (`proc_root_matched`) is there only for the cut between two files; 61 theorems are
  private.
- What was read: by the record of its session the audit opened each of the 2,777
  lines that it judged. The Lean kernel checks each proof.

**The largest least number of moves to a GIVEN stable matching from a part of a stable matching, as ONE Lean statement: `(3/2) n − 4` for each even `n ≥ 12`, and 2 for `n = 4` (`TargetExact.lean`, added on 2026-12-12).**
First what is known. The two halves are public theorems of this library: the upper
bound `(3/2) n − 4` on each graph (`TargetUpper.lean`, 2026-12-12; see the next section for the
earlier work on bounds) and a family of instances that needs that many moves for
each even `n ≥ 12` (`TargetLowerMore.lean`, 2026-12-10). **This file puts the two halves
into one statement, with the same number in both parts, and adds the case of 4
agents. It is a short file: for `n ≥ 12` each proof applies the two theorems.**

```lean
namespace Roommates.Convergence.TargetExact

-- `IsKStable`, `KReachable`, `IsKDynamics` are in `Defs.lean`; `IsSubmatching` in `BipartiteK1TargetCore.lean`.
theorem exact_worst_case_of_even {r : ℕ} (hr : 2 ≤ r) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 2 * r + 8 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 3 * r + 8 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
    (∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h))

noncomputable def leastMoves {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (μ₀ μ : Matching α) : ℕ :=
  sInf { h : ℕ | ∃ σ : Fin (h + 1) → Matching α,
    IsKDynamics G rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h) = μ }

theorem exact_leastMoves_of_even {r : ℕ} (hr : 2 ≤ r) :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 2 * r + 8 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      leastMoves G p.rank μ₀ μ ≤ 3 * r + 8) ∧
    (∃ (G : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      leastMoves G p.rank μ₀ μ = 3 * r + 8)

theorem exact_worst_case_four :
    (∀ (α : Type u) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (p : GraphProfile G) (μ₀ μ₁ μ : Matching α),
      Fintype.card α = 4 →
      IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ →
      IsSubmatching μ₀ μ₁ → KReachable G p.rank 1 μ₀ μ →
      (∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
        h' ≤ 2 ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ) ∧
      leastMoves G p.rank μ₀ μ ≤ 2) ∧
    (∃ (G : SimpleGraph (Fin 4)) (inst : DecidableRel G.Adj)
      (c : Fin 4 → Bool) (p : @GraphProfile _ _ G inst)
      (μ₁ μ μ₀ : Matching (Fin 4)),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ ∧ μ₁ ≠ μ ∧
      IsSubmatching μ₀ μ₁ ∧ KReachable G p.rank 1 μ₀ μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin 4)),
        IsKDynamics G p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ≤ h) ∧
      leastMoves G p.rank μ₀ μ = 2)
```

In words:

- `exact_worst_case_of_even`: let `r ≥ 2` and `n = 2 r + 8`, so `3 r + 8 = (3/2) n − 4`. First
  part: for EACH type with `n` agents, each graph on it, each strict profile, each
  stable matching `μ₁`, each part `μ₀` of `μ₁` and each stable matching `μ` that is reached
  from `μ₀`, there is a sequence of at most `3 r + 8` moves from `μ₀` to `μ`. Second part:
  there is ONE instance on `Fin n`, 2-coloured, with such `μ₁`, `μ₀`, `μ`, in which each
  sequence of moves from `μ₀` to `μ` has at least `3 r + 8` moves.
- `leastMoves G rank μ₀ μ`: the least length of a sequence of moves from `μ₀` to `μ` (an
  infimum of natural numbers; it is 0 when there is no sequence).
  `leastMoves_spec` (in the file): when a sequence exists, one of length `leastMoves`
  exists and none is shorter.
- `exact_leastMoves_of_even`: the same statement with this function: `leastMoves ≤ 3 r + 8`
  for each instance with `n` agents, and `leastMoves = 3 r + 8` on one 2-coloured
  instance.
- `exact_worst_case_four`: with 4 agents: at most 2 moves for each instance, and one
  2-coloured instance on `Fin 4`, with two different stable matchings, that needs 2.
- The file also has the two parts by themselves (`upper_bound_of_even`, which holds for
  each `r`, so for each even `n ≥ 8`; `lower_bound_of_even`) and the value on the family
  itself (`leastMoves_targetLowerMore`).

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **An exact value, for one kind of start.** The start is a part of a stable matching
  (each of its pairs is a pair of one stable matching). The value is a maximum over
  all graphs (two sides or one set of agents), all strict lists (complete or not),
  all such starts and all stable matchings that are reached. COMPUTED by the audit
  (complete search, 4 agents): with ANY acceptable start, 3 moves can be needed, so
  the hypothesis on the start is needed for the value 2 at 4 agents.
- **What is NOT decided.** Odd `n ≥ 5`; `n` = 6, 8, 10 (the upper bound of
  `upper_bound_of_even` holds for 8 and 10; the largest values known are one below it:
  see the next section). The largest least number of moves for a start that is not a
  part of a stable matching.
  (Added later on 2026-12-23: `TargetExactAll.lean` decides odd `n ≥ 5` and `n` = 6, 8, 10: it has the
  value for each `n ≥ 4`. Still not decided: starts that are not a part of a stable
  matching.)
- **The mathematics is in the two halves.** For `n ≥ 12` this file has no argument of
  its own beyond moving the family to `Fin n` by a bijection. The audit took the two
  halves as given; each has an audit of its own.
- **Earlier work.** The search of the audit of this file (12 minutes, 35 entries of
  queries, 22 texts) found no earlier statement of this value. No person of the field
  has read this file.
- Of the 8 public theorems 3 are the end statements above; 5 are the property of
  `leastMoves`, the two parts by themselves, the upper part with `leastMoves`, and the
  value on the family; 1 theorem is private.
- What was read: by the record of its session the audit opened each of the 292 lines
  that it judged. The Lean kernel checks each proof.

**An UPPER bound on the number of moves to a GIVEN stable matching: at most `(3/2) n − 4` from a part of a stable matching, on each graph; with `TargetLowerMore.lean` this is the largest least number of moves for each even `n ≥ 12` (`TargetUpper.lean`, `TargetUpperDecomp.lean`, `TargetUpperMoves.lean`, added on 2026-12-12).**
First what is known. To SOME stable matching: A. E. Roth and J. H. Vande Vate, "Random
paths to stability in two-sided matching" (two sides: a finite sequence of blocking
pairs); E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the
roommate problem", Theorem 1 (one set of agents, strict lists, when a stable matching
exists; the paper states no bound on the length; in this library at most `n` moves:
`NearestStable.lean`). Bounds on the length for two sides: `m n` blocking pairs (P. Biró
and G. Norman, "Analysis of stochastic matching markets"), `O(n²)` (V. K. Garg and C. Hu,
arXiv:2007.07121), `2 n m` best responses (H. Ackermann and others, "Uncoordinated
two-sided matching markets", Theorem 4). To a GIVEN stable matching: not each stable
matching is reached (the 3 × 3 example at the end of Section 2 of the paper of
Diamantoudi, Miyagawa and Xue), and to decide whether a given one is reached is
NP-complete (M. Hoefer and L. Wagner, "Matching dynamics with constraints",
arXiv:1409.4304, Theorem 3). In this library, from a part of a stable matching to a
stable matching that is reached: at most `2 n` moves (`TargetLinear.lean`), and families
that need `(3/2) n − 5` and `(3/2) n − 4` moves (`TargetLower.lean`, `TargetLowerMore.lean`).
**These files prove the upper bound `(3/2) n − 4`, with the same hypotheses as the `2 n`
bound. So for each even `n ≥ 12` the largest least number of moves is `(3/2) n − 4`: no
instance needs more (these files) and one instance needs that many
(`TargetLowerMore.lean`).**

```lean
namespace Roommates.Convergence.TargetUpper

-- `IsKStable`, `KReachable`, `IsKDynamics` are in `Defs.lean`; `IsSubmatching` (each pair of `μ₀` is a pair of `μ₁`) in
-- `BipartiteK1TargetCore.lean`. The hypotheses are those of `kReachable_linear_of_submatching_kStable`.
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem kReachable_three_halves_minus_four_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ)
    (hn : 4 ≤ Fintype.card α) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      2 * h' + 8 ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ

theorem kReachable_three_halves_minus_four_of_submatching_kStable_ne
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ)
    (hne : μ₁ ≠ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      2 * h' + 8 ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ

theorem kReachable_three_halves_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 3 * Fintype.card α / 2 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ
```

In words:

- `kReachable_three_halves_minus_four_of_submatching_kStable`: a graph `G` on `n ≥ 4` agents with
  strict lists; `μ₁` and `μ` are stable matchings; `μ₀` is a part of `μ₁` (each pair of `μ₀` is
  a pair of `μ₁`); `μ` is reached from `μ₀` by moves of blocking pairs. Then there is a
  sequence of `h'` moves from `μ₀` to `μ` with `2 h' + 8 ≤ 3 n`, that is, `h' ≤ (3/2) n − 4`.
- `kReachable_three_halves_minus_four_of_submatching_kStable_ne`: the same bound for each number
  of agents when `μ₁ ≠ μ`.
- `kReachable_three_halves_of_submatching_kStable`: with no further condition, `h' ≤ 3 n / 2`
  (rounded down). The condition `n ≥ 4` or `μ₁ ≠ μ` is needed for `− 4`: with 2 agents and
  `μ₁ = μ` one move can be needed.
- The graph is any finite simple graph (two sides or one set of agents; lists complete
  or not).
- How the proof goes (the audit's reading; the Lean proof is the three files): the
  agents on which `μ₁` and `μ` differ fall into cycles on which the two matchings
  alternate; these cycles and the pairs that the two matchings share hang on a forest
  that starts at the missing pairs; each tree with `2 L` agents is done in at most
  `3 L − 4` moves; each pair that only has to come back costs one move.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **For each even `n ≥ 12`: the largest least number of moves, from a part of a stable
  matching to a stable matching that is reached, is `(3/2) n − 4`.** Two public theorems
  give this together: the bound of these files, and the family of `TargetLowerMore.lean`
  (2-coloured, each agent with at most 3 neighbours). One Lean statement that has both
  parts is NOT in these files.
  (Added later on the same day: `TargetExact.lean` has it, and the case of 4 agents.)
- **What these files do NOT decide.** Odd `n`: the bound of these files is `(3 n − 9) / 2`
  there; a hand argument on parity (not in Lean) gives one less. `n` = 6, 8, 10: the
  largest values known are 4, 7 and 10 (for 8 and 10: `TargetLower.lean`, in Lean; for 6:
  COMPUTED), one below the bound. `n` = 4: the bound 2 is reached (COMPUTED, complete
  search). For 5 to 11 agents the complete searches go up to 5 agents, and to 6 agents
  with each degree at most 3 (sizes in the note below).
  (Added later on 2026-12-23: `TargetExactAll.lean` has the value for each `n ≥ 4`. Against the
  bound of these files, rounded down: the same for `n` = 4 and each even `n ≥ 12`; one
  less for `n` = 5, 6, 8, 10 and each odd `n ≥ 13`; two less for `n` = 7, 9, 11.)
- **Only for a start that is a part of a stable matching.** For other starts the public
  bounds are those of `TargetLinear.lean` (`3 n + 5` when each unstable matching reaches
  a stable matching) and the quadratic bounds.
- **Earlier work.** The search of the audit (22 minutes, 16 queries, 7 texts opened; it
  also read the search records of three earlier audits) found no earlier linear upper
  bound on the least number of moves to a GIVEN stable matching. No person of the
  field has read these files.
- A hand argument for this bound was judged a sketch with gaps on 2026-12-10 (see the
  section on `TargetLowerMore.lean`). The audit of these files finds each of those gaps
  closed in the Lean proof.
- Of the 28 public theorems 3 are the end statements; 25 are statements on the cycles,
  the forest and single moves that the proof uses (2 of them only inside their own
  file); 60 theorems are private.
- What was read: by the record of its session the audit opened each of the 4,658
  lines that it judged. The Lean kernel checks each proof.

**Best blocking pairs against all blocking pairs, for ONE start and ONE stable matching: two EXAMPLES (`BestPairsSeparation.lean`, added on 2026-12-10).**
First what is known. For two sides, some stable matching is reached by best blocking
pairs (best responses: H. Ackermann and others, "Uncoordinated two-sided matching
markets"; in this library `FragmentBest.lean`, proved again). K. Rudov, "Fragile stable
matchings" (arXiv:2403.12183), Theorem 1, holds for best blocking pairs too: for
complete lists and as many firms as workers, "EACH unstable matching reaches EACH
stable matching" is true for best blocking pairs exactly when it is true for all
blocking pairs (in this library for each 2-coloured graph: `FragmentBest.lean`). **So for
all starts and all stable matchings at once the two kinds of moves do the same. These
examples show that for ONE start and ONE stable matching they do not, in the setting
of that theorem (two sides, 4 + 4 agents, complete lists).**

```lean
namespace Roommates.Convergence.BestPairsSeparation

-- `IsAcceptable`, `IsKStable`, `KReachable` are in `Defs.lean`; `BestBlockingStep`, `BestReachable` in `FragmentBestCore.lean`.
theorem exists_complete_bipartite_4_4_separation :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (c : Fin 8 → Bool) (p : GraphProfile G)
      (lam mu : Matching (Fin 8)),
      (Finset.univ.filter (fun u : Fin 8 => c u = true)).card = 4 ∧
      (Finset.univ.filter (fun u : Fin 8 => c u = false)).card = 4 ∧
      (∀ u v : Fin 8, G.Adj u v ↔ c u ≠ c v) ∧
      IsAcceptable G lam ∧ IsKStable G p.rank 1 mu ∧
      KReachable G p.rank 1 lam mu ∧ ¬ BestReachable G p.rank lam mu ∧
      ∀ μ', BestBlockingStep G p.rank lam μ' → ¬ KReachable G p.rank 1 μ' mu

theorem exists_nonbipartite_fin8_separation :
    ∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj) (p : GraphProfile G)
      (lam mu : Matching (Fin 8)),
      (¬ ∃ c : Fin 8 → Bool, ∀ u v : Fin 8, G.Adj u v → c u ≠ c v) ∧
      IsAcceptable G lam ∧ IsKStable G p.rank 1 mu ∧
      KReachable G p.rank 1 lam mu ∧ ¬ BestReachable G p.rank lam mu ∧
      ∀ μ', BestBlockingStep G p.rank lam μ' → ¬ KReachable G p.rank 1 μ' mu
```

In words:

- `exists_complete_bipartite_4_4_separation`: there are 4 firms and 4 workers with complete
  strict lists, an acceptable matching `lam` and a STABLE matching `mu`, such that `mu` is
  reached from `lam` by moves of blocking pairs, `mu` is NOT reached from `lam` by moves of
  best blocking pairs (a blocking pair is best when one of its two agents has no
  better blocking partner), and after EACH best move from `lam` the matching `mu` is not
  reached even with all blocking pairs.
- `exists_nonbipartite_fin8_separation`: the same on one set of 8 agents (a graph with a
  triangle).
- The file also has the two instances by name (`k44Graph`, `k44Prof`, `k44Lam`, `k44Mu`;
  `ex8Graph`, `ex8Prof`, `ex8Lam`, `ex8Mu`) with the statements for them.

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **Two examples, each checked by the Lean kernel.** They answer one plain question with
  "no": "is a stable matching that is reached by blocking pairs also reached by best
  blocking pairs?". They do NOT answer the two open questions for one set of agents:
  whether best moves always reach SOME stable matching, and whether "each reaches
  each" is the same for both kinds of moves there.
- In both examples each matching does reach SOME stable matching by best moves, and
  "each reaches each" is false for both kinds of moves (COMPUTED by the supervisor).
- **Is 8 the least number of agents? COMPUTED, not in Lean.** Complete searches found no
  example with two sides and at most 7 agents, and none on one set of at most 5 agents
  (sizes in the note below). For one set of 6 or 7 agents no complete search was made.
- **Earlier work.** Two searches (94 queries, then 33 more; 15 and 11 texts opened) found
  no earlier example of this kind. The known theorems are about all starts and all
  stable matchings at once, or about best responses of one side from the empty
  matching. No person of the field has read this file.
- Where the examples come from: a worker session tested the statement "reached by
  blocking pairs, so reached by best blocking pairs" on 1,753,087 pairs and found 5
  failures; the supervisor's own test of 8,000 instances had found none. The two-sided
  example with complete lists was found by the audit of that session's files.
- Of the 8 public theorems 2 are the end statements, 4 are the same for the named
  instances, 2 are facts on the two graphs; 14 theorems are private.
- What was read: by the record of its session the audit opened each of the 403 lines
  that it judged. The Lean kernel checks each proof.

**A SECOND lower-bound family: `(3/2) n − 4` moves to a given stable matching, for each even `n ≥ 12` (`TargetLowerMore.lean`, `TargetLowerMoreDef.lean`, added on 2026-12-10).**
First what is known. The public bounds of this library: at most `2 n` moves from a part
of a stable matching to a stable matching that is reached (`TargetLinear.lean`); a family
with exactly `(3/2) n − 5` moves for each even `n ≥ 8` (`TargetLower.lean`); and, COMPUTED, a
12-agent instance with 14 moves, one more than that family has at 12 agents. **These
files make that one extra move a theorem for each even `n ≥ 12`. The gain against the
earlier family is ONE move at the same slope 3/2.**

```lean
namespace Roommates.Convergence.TargetLowerMore

-- `V r`: the `2 * r + 8` agents; `G r hr`, `profile r hr`: the graph and the lists; `mu1 r`, `mu r hr`:
-- two stable matchings; `mu0 r hr`: `mu1 r` without one pair (all in `TargetLowerMoreDef.lean`).
theorem lower_bound_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * r + 8 ≤ h

theorem mu0_to_mu_exact {r : ℕ} (hr : 2 ≤ r) :
    ∃ σ : Fin ((3 * r + 8) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 8)) = mu r hr

theorem exists_two_colored_target_lower_more {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G' : SimpleGraph (Fin (2 * r + 8))) (inst : DecidableRel G'.Adj)
      (c : Fin (2 * r + 8) → Bool) (p : @GraphProfile _ _ G' inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 8))),
      (∀ u v, G'.Adj u v → c u ≠ c v) ∧
      IsKStable G' p.rank 1 μ₁ ∧
      IsKStable G' p.rank 1 μ ∧
      BipartiteK1Target.IsSubmatching μ₀ μ₁ ∧
      ¬ IsKStable G' p.rank 1 μ₀ ∧
      (∃ σ : Fin ((3 * r + 8) + 1) → Matching (Fin (2 * r + 8)),
        IsKDynamics G' p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last (3 * r + 8)) = μ) ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 8))),
        IsKDynamics G' p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 8 ≤ h)
```

In words:

- For each `r ≥ 2` there is a 2-coloured instance on `n = 2 r + 8` agents (a cycle of
  length `2 r`, two cycles of length 4, and two edges that join them in a row; each
  agent has at most 3 neighbours; strict lists), a stable matching `μ₁`, a part `μ₀` of it
  (one pair is missing) and a stable matching `μ`, such that `μ` is reached from `μ₀` by
  `3 r + 8` moves (`mu0_to_mu_exact`) and EACH sequence of moves from `μ₀` to `μ` has at least
  `3 r + 8 = (3/2) n − 4` moves (`lower_bound_of_dynamics`).
- `exists_two_colored_target_lower_more`: the same as one statement on `Fin (2 * r + 8)`.
- With the upper bound `2 n`: for each even `n ≥ 12` the largest least number of moves is
  between `(3/2) n − 4` and `2 n`.
  (Added later on 2026-12-12: `TargetUpper.lean` proves the upper bound `(3/2) n − 4`, so for
  each even `n ≥ 12` the largest least number of moves is `(3/2) n − 4`.)

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **One move more than `TargetLower.lean`, for `n ≥ 12`.** It does not replace that file
  (which has `n` = 8 and 10, where no larger value was found). About 790 of the 1,900
  judged lines are declarations with the same names as in the earlier family; the part
  of the proof that is not there is about 550 lines (the audit's counts).
- **Is `(3/2) n − 4` the largest value? NOT proved.** The worker of these files has an
  argument by hand that no instance needs more; the audit judged it a SKETCH WITH GAPS
  and names the gaps. Searches of the audit and of the supervisor found no instance
  above `(3/2) n − 4` (sizes in the note below); today a search of that kind missed an
  instance once, so this is weak evidence. The upper bound in Lean is `2 n`.
  (Added later on 2026-12-12: proved in Lean in `TargetUpper.lean`; the audit of those files
  finds the gaps closed.)
- **Earlier work.** The search of the audit (16 minutes, 65 queries, 14 texts opened)
  found no earlier lower bound above `n` on the least number of moves to a given stable
  matching that is reached. No person of the field has read these files.
- NOT in Lean: odd numbers of agents; complete lists; starts that are not a part of a
  stable matching; that `μ` is reached from EACH unstable matching of this family.
- Of the 20 public theorems 3 are `simp` rules, 5 are index lemmas and 7 are small facts
  on the family.
- What was read: by the record of its session the audit opened each of the 1,900 lines
  that it judged. The Lean kernel checks each proof.

**ONE set of agents, each graph: a TEST for the condition, given one stable matching and the set of non-fixed agents (`RoommatesTest.lean` with two parts, added on 2026-12-10).**
First what is known. For one set of agents a stable matching is found, or shown not to
exist, by Irving's algorithm (R. W. Irving, Journal of Algorithms 6, 1985); its first
phase rejects only pairs that are in no stable matching (its Lemma 1). The pairs that
are in SOME stable matching are found in polynomial time too (an algorithm of T.
Feder, as the introduction of T. Fleiner, R. W. Irving and D. F. Manlove, Theoretical
Computer Science 381, 2007, recalls); from them one has the agents whose partner is the
same in all stable matchings (FIXED) and the others (NON-FIXED). The supervisor read
these places. **None of these algorithms is in Lean here. What is in Lean: GIVEN one
stable matching and the set of non-fixed agents, the condition of `RoommatesAny.lean` is
a computed Boolean.**

```lean
namespace Roommates.Convergence.RoommatesTest

-- `IsKStable`, `KReachable`, `IsAcceptable` are in `Defs.lean`. `hasRoommatesFragmentPhase1Bool G p μ₀ NF : Bool`
-- is defined in `RoommatesTestPhase1.lean` (a pruning of lists; no sequence of moves, no list of stable matchings).
def IsNonFixed (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) (x : α) : Prop :=
  ∃ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧
    μ₁.val x ≠ μ₂.val x

theorem all_stable_reached_iff_phase1Bool_false {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₀ : Matching α} (hstab : IsKStable G p.rank 1 μ₀)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      hasRoommatesFragmentPhase1Bool G p μ₀ NF = false

theorem hasRoommatesFragmentPhase1Bool_eq_of_stable {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂)
    {NF : Finset α} (hNF : ∀ x, x ∈ NF ↔ IsNonFixed G p x) :
    hasRoommatesFragmentPhase1Bool G p μ₁ NF = hasRoommatesFragmentPhase1Bool G p μ₂ NF
```

In words (each finite graph, strict lists, ordinary blocking pairs):

- `IsNonFixed G p x`: two stable matchings give `x` different partners.
- `all_stable_reached_iff_phase1Bool_false`: let `μ₀` be ONE stable matching, and let `NF` be
  exactly the set of non-fixed agents. Then EACH acceptable matching that is not stable
  reaches EACH stable matching, exactly when the Boolean
  `hasRoommatesFragmentPhase1Bool G p μ₀ NF` is `false`.
- The Boolean has two parts, as the condition has (`RoommatesShort.lean`). The strict
  part: take one matched agent away; among the others keep the pairs in which each
  agent ranks the other above all its neighbours outside the set; prune the lists as
  the first phase of Irving's algorithm does (an agent keeps no one worse than an agent
  that has it first); drop the agents whose list is empty; repeat. The part holds when
  some agent of `NF` stays. The guarded part: for a pair `{a, b}` of `μ₀` with `a` fixed and
  two guards, the same pruning on the other matched agents must leave no empty list.
- `hasRoommatesFragmentPhase1Bool_eq_of_stable`: the Boolean has the same value at each
  stable matching. (The plain checks "at one stable matching" of `RoommatesTestCore.lean` do
  NOT: `exVar6_perMatching_varies_phase1_agrees` is an example on 6 agents.)
- `RoommatesTestCore.lean`: for a GIVEN stable matching, the two short forms as Booleans
  (a least closed set; a pair with two guards), and the condition as "for each stable
  matching the Boolean is false".

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **The test is GIVEN `μ₀` and `NF`.** To find them is a known task with known polynomial
  algorithms; none is in Lean. The hypothesis on `NF` is needed: with a wrong set the
  Boolean can be wrong in both directions (the audit: two instances on 6 agents).
- **No running time is in Lean.** By hand: the Boolean is a fixed number of nested loops
  over agents and pairs, so its number of steps is polynomial in the number of agents.
- `decidableAllStableReached` (an instance of `Decidable` with no input but the lists) goes
  through ALL matchings; it does not use the test. `decidableAllStableReachedOfWitness`
  uses the test, with `μ₀` and `NF` given.
- **Not a short step from the known facts** (the audit): the pairs that are in some
  stable matching do not decide the condition, and the first phase alone gives no
  stable matching on a part of the agents. The proof builds a stable matching from the
  pruned lists and from `μ₀` itself; the second phase of Irving's algorithm is not used.
- **Earlier work.** The search of the audit (16 minutes, 48 queries, 13 texts opened)
  found no earlier test for "each unstable matching reaches each stable matching" on
  one set of agents. The parts are classical. No person of the field has read these
  files.
- Of the 14 public theorems 3 are examples and 1 is a helper statement; two sets `NF` of
  one example theorem are written by hand and are not proved in Lean to be the sets of
  non-fixed agents (the audit's program finds them right).
- What was read: by the record of its session the audit opened each of the 1,599 lines
  that it judged. The Lean kernel checks each proof.

**A LOWER bound on the number of moves to a GIVEN stable matching: a family that needs `(3/2) n − 5` moves (`TargetLower.lean`, `TargetLowerDef.lean`, added on 2026-12-10).**
First what is known. The upper bound of this library (`TargetLinear.lean`): from a part
of a stable matching to a stable matching that is reached, at most `2 n` moves. The
lower bounds in the papers that the supervisor read are for RANDOM sequences of moves
(H. Ackermann and others, "Uncoordinated two-sided matching markets", Theorems 2 and
6; K. Rudov, "Fragile stable matchings", arXiv:2403.12183, Theorem 2: exponentially
many steps); they do not bound the LEAST number of moves. **The family of these files
was found by the audit of the linear upper bounds, by computation; these files prove
its lower bound in Lean for each size.**

```lean
namespace Roommates.Convergence.TargetLower

-- `V r`: the `2 * r + 4` agents; `G r hr`, `profile r hr`: the graph and the lists; `mu1 r`, `mu r hr`:
-- two stable matchings; `mu0 r hr`: `mu1 r` without one pair (all in `TargetLowerDef.lean`).
theorem lower_bound_of_dynamics {r : ℕ} (hr : 2 ≤ r) {h : ℕ}
    (σ : Fin (h + 1) → Matching (V r))
    (hdyn : IsKDynamics (G r hr) (profile r hr).rank 1 σ)
    (h0 : σ 0 = mu0 r hr) (hend : σ (Fin.last h) = mu r hr) :
    3 * r + 1 ≤ h

theorem mu0_to_mu_exact {r : ℕ} (hr : 2 ≤ r) :
    ∃ σ : Fin ((3 * r + 1) + 1) → Matching (V r),
      IsKDynamics (G r hr) (profile r hr).rank 1 σ ∧
      σ 0 = mu0 r hr ∧ σ (Fin.last (3 * r + 1)) = mu r hr

theorem exists_two_colored_target_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G' : SimpleGraph (Fin (2 * r + 4))) (inst : DecidableRel G'.Adj)
      (c : Fin (2 * r + 4) → Bool) (p : @GraphProfile _ _ G' inst)
      (μ₁ μ μ₀ : Matching (Fin (2 * r + 4))),
      (∀ u v, G'.Adj u v → c u ≠ c v) ∧
      IsKStable G' p.rank 1 μ₁ ∧
      IsKStable G' p.rank 1 μ ∧
      BipartiteK1Target.IsSubmatching μ₀ μ₁ ∧
      ¬ IsKStable G' p.rank 1 μ₀ ∧
      (∃ σ : Fin ((3 * r + 1) + 1) → Matching (Fin (2 * r + 4)),
        IsKDynamics G' p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last (3 * r + 1)) = μ) ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (2 * r + 4))),
        IsKDynamics G' p.rank 1 σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 3 * r + 1 ≤ h)
```

In words:

- For each `r ≥ 2` there is a 2-coloured instance on `n = 2 r + 4` agents (a cycle of
  length `2 r`, a cycle of length 4, and one edge between them; each agent has at most
  3 neighbours; strict lists), a stable matching `μ₁`, a part `μ₀` of it (one pair is
  missing) and a stable matching `μ`, such that `μ` is reached from `μ₀` by `3 r + 1` moves
  (`mu0_to_mu_exact`) and EACH sequence of moves from `μ₀` to `μ` has at least
  `3 r + 1 = (3/2) n − 5` moves (`lower_bound_of_dynamics`).
- `exists_two_colored_target_lower_bound`: the same as one statement on `Fin (2 * r + 4)`, with
  no definition of these files in it.
- With the upper bound `2 n`: the largest least number of moves from a part of a stable
  matching to a stable matching that is reached, as a function of the number `n` of
  agents, is between `(3/2) n − 5` and `2 n`.
  (Added later: a family with `(3/2) n − 4` moves for even `n ≥ 12`, `TargetLowerMore.lean`;
  on 2026-12-12 the upper bound `(3/2) n − 4`, `TargetUpper.lean`.)
- Why so many moves (the audit's reading of the proof): the short cycle can change only
  after the edge between the cycles is used, and that needs the last agent of the long
  cycle single; the agents of the long cycle become single one after the other, and
  for each of them one pair is played twice.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **A lower bound for ONE family. The best constant is OPEN between `3/2` and `2`.**
- **The family is NOT the largest case (COMPUTED by the supervisor, not in Lean).** A
  2-coloured instance on 12 agents (22 edges, 6 stable matchings) has a part of a stable
  matching at a least number of 14 moves from a stable matching; the family has 13 at 12
  agents. Two programs written apart agree, and one replays a shortest sequence. The
  hill climbing of the worker of these files and of the audit found no such instance;
  the supervisor's found it. So a search that finds nothing is weak evidence here.
  (Added later on 2026-12-10: a family with `(3/2) n − 4` moves for each even `n ≥ 12` is in
  Lean: `TargetLowerMore.lean`.)
- **Not a short step from earlier results** (the audit): the count of the pairs that the
  start does not have gives `n / 2` only.
- **Earlier work.** The search of the audit (15 minutes, 53 queries, 15 texts opened)
  found no earlier lower bound above `n` on the least number of moves to a given stable
  matching that is reached. No person of the field has read these files.
- NOT in Lean: odd numbers of agents; complete lists; starts that are not a part of a
  stable matching; that `μ` is reached from EACH unstable matching of this family; the
  12-agent instance.
- Of the 16 public theorems 3 are `simp` rules for the three matchings and 7 are small
  facts on the family (the number of agents, the colouring, the two stable matchings,
  the start).
- What was read: by the record of its session the audit opened each of the 1,541 lines
  that it judged. The Lean kernel checks each proof.

**ONE set of agents, each graph: SHORT forms of the condition, and the main theorem in them (`RoommatesShort.lean`, added on 2026-12-10).**
First what is known. E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability
in the roommate problem", end of Section 2: a marriage example of 3 men and 3 women
with lists that are not complete, in which a matching has ONE blocking pair only and
that pair leads to one of the two stable matchings, so the other one is not reached.
K. Rudov, "Fragile stable matchings" (arXiv:2403.12183), Theorem 1 (complete lists, as
many firms as workers): "each unstable matching reaches each stable matching" is the
same as "each almost stable matching (one blocking pair away from a stable matching)
reaches each stable matching" and as "no non-trivial fragment" (the supervisor read
both). **This
file is another FORM of the public theorem of `RoommatesAny.lean`: it has no new
equivalence between the dynamics and a condition. Its use: a statement that a reader
can take in.**

```lean
namespace Roommates.Convergence.RoommatesShort

-- `IsKBlockingPair`, `blockingMove`, `KReachable`, `IsKStable`, `IsAcceptable` are in `Defs.lean`;
-- `IsSubmatching` in `BipartiteK1TargetCore.lean`; the two parts of the condition in `RoommatesAnyCore.lean`.
def HasUniqueBlockingPred (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) : Prop :=
  (∃ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ ∧ IsKStable G p.rank 1 μ₂ ∧ μ₁ ≠ μ₂) ∧
  ∃ (M₀ : Matching α) (a b : α) (hb : IsKBlockingPair G p.rank 1 M₀ a b),
    IsAcceptable G M₀ ∧
    (∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) ∧
    IsKStable G p.rank 1 (blockingMove M₀ (G.ne_of_adj hb.1) hb.2.1)

def HasStrictBlockedSubmatching (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ M₀ : Matching α,
    IsKStable G p.rank 1 μ ∧ IsKStable G p.rank 1 μ₂ ∧
    BipartiteK1Target.IsSubmatching M₀ μ ∧ M₀ ≠ μ ∧
    (∀ i j : α, IsKBlockingPair G p.rank 1 M₀ i j → M₀.val i = i ∧ M₀.val j = j) ∧
    ∃ x : α, M₀.val x ≠ x ∧ μ₂.val x ≠ M₀.val x

theorem all_stable_reached_iff_one_step
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasStrictBlockedSubmatching G p ∧ ¬ HasUniqueBlockingPred G p

theorem hasNontrivialGuardedRoommatesFragment_iff
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialGuardedRoommatesFragment G p ↔ HasUniqueBlockingPred G p

theorem hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    HasNontrivialStrictRoommatesFragment G p ↔ HasStrictBlockedSubmatching G p

theorem all_stable_reached_iff_short_bipartite
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v : α, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ FragmentGen.HasNontrivialStrictFragment G c p ∧ ¬ HasUniqueBlockingPred G p
```

In words (each finite graph; a matching can have single agents):

- `HasUniqueBlockingPred` (U): there are two stable matchings that differ, and some
  acceptable matching has EXACTLY ONE blocking pair (as a pair of agents), and the
  move of that pair gives a stable matching. Then that matching reaches one stable
  matching only. The example of the paper above is of this kind.
- `HasStrictBlockedSubmatching` (B): there are a stable matching `μ` and a proper part `M₀`
  of it (some pairs of `μ`, at least one missing) such that each blocking pair of `M₀`
  is between two agents that are single in `M₀`, and some agent that is matched in `M₀`
  has another partner in another stable matching. (No set of agents and no sequence
  of moves in the definition.)
- `all_stable_reached_iff_one_step`: from EACH acceptable matching that is not stable
  EACH stable matching is reached, exactly when neither U nor B holds.
- `hasNontrivialGuardedRoommatesFragment_iff`: U is the guarded part of the condition of
  `RoommatesAny.lean` (a structure with eleven fields).
  `hasNontrivialStrictRoommatesFragment_iff_strictBlockedSubmatching`: B is its strict part.
- `all_stable_reached_iff_short_bipartite`: for a 2-coloured graph, with the strict part of
  `FragmentGen.lean`.
- Also in the file: two more forms of the strict part that use the reachability
  relation again (`HasFrozenProperSubmatching`, `HasUnreachableFromProperSubmatching`: "some
  proper part of a stable matching does not reach some stable matching"); the
  redundant clauses as theorems (`guards_ne` follows from the other fields; three
  more clauses follow inside "a fragment exists"); five examples on the profiles of
  `RoommatesAnyEx.lean`.

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **Other forms of a public theorem.** PARTLY KNOWN (the audit): the phenomenon of U is
  the known example; for complete lists and equal sides the form with almost stable
  matchings is in Rudov's Theorem 1, and his statement is the stronger one there (one
  missing pair is enough; the forms here take each proper part of a stable matching).
  The search of the audit (15 minutes, 33 queries)
  found no earlier statement that U and B together are the exact condition, for one
  set of agents or for lists that are not complete. No person of the field has read
  this file.
- The direction "U gives the guarded part" is short; the other direction needs a
  choice of the best guards (the audit).
- U and B are apart in both directions (COMPUTED by the audit: 7 instances with U
  only, 16 with B only, on 6 to 8 agents). No example in Lean has B without U.
- NOT in Lean: a computed test for U or B for one set of agents; best blocking pairs
  for one set of agents. (Added later on 2026-12-10: a test for U and for B, GIVEN one
  stable matching and the set of non-fixed agents, is in Lean: `RoommatesTest.lean`.)
- Of the 17 public theorems 5 are examples and 4 are on redundant clauses; 20
  theorems are private; 16 public theorems have no docstring.
- What was read: by the record of its session the audit opened each of the 1,017
  lines that it judged. The Lean kernel checks each proof.

**A LINEAR bound on the number of moves to a GIVEN stable matching, in place of the quadratic bounds of this library (`TargetLinear.lean`, `TargetLinearCore.lean`, added on 2026-12-10).**
First what is known. That SOME stable matching is reached within a linear number of
moves is known (the theorem of Diamantoudi, Miyagawa and Xue by counting; in Lean
`NearestStable.lean`, whose section lists the known bounds). For a GIVEN stable
matching the earlier bounds of this library are quadratic (`BipartiteK1Target.lean`:
`n² / 4 + n` from a part of a stable matching; `FragmentDyn.lean`, `FragmentGenConv.lean`,
`RoommatesAnyConv.lean`: `n² / 4 + 2 n` and a constant). M. Hoefer and L. Wagner, "Matching
dynamics with constraints" (arXiv:1409.4304) have a polynomial bound to each state
that is reached for correlated preferences only. Rudov's Theorem 1 states no bound.
**These files change no condition and no equivalence: they improve bounds of this
library.**

What these files do. The public proof of `BipartiteK1Target.lean` passes over a directed
graph of the stable matching once for each cycle, which gives the square. The file
`TargetLinearCore.lean` passes over it once, with a potential, and gets at most
`3 n / 2` moves for that phase and `2 n` in all. `TargetLinear.lean` puts this into the
theorems on "each reaches each".

```lean
namespace Roommates.Convergence.TargetLinear

-- `IsSubmatching` is in `BipartiteK1TargetCore.lean`; `KReachable`, `IsKDynamics`, `IsKStable`, `IsAcceptable`
-- in `Defs.lean`; the conditions in `FragmentGenCore.lean`, `RoommatesAnyCore.lean`, `FragmentDefs.lean`.
theorem kReachable_linear_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ 2 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ

theorem kReachable_linear_of_universal_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu)
    (huniv : ∀ M : Matching α, IsAcceptable G M → ¬ IsKStable G p.rank 1 M →
      KReachable G p.rank 1 M mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 5 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem kReachable_linear_of_universal_kStable_of_two_coloring
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu)
    (huniv : ∀ M : Matching α, IsAcceptable G M → ¬ IsKStable G p.rank 1 M →
      KReachable G p.rank 1 M mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem kReachable_linear_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem kReachable_linear_of_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hno : ¬ RoommatesAny.HasRoommatesFragment G p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α + 5 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem kReachable_linear_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ 3 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu
```

In words (`n` is the number of agents, `Fintype.card α`):

- `kReachable_linear_of_submatching_kStable`: on each graph, from a part `μ₀` of a stable
  matching `μ₁` (some of its pairs, the other agents single) to a stable matching `μ`
  that is reached: a sequence of at most `2 n` moves. The public
  `kReachable_short_of_submatching_kStable` has the same hypotheses and `n² / 4 + n`.
- `kReachable_linear_of_universal_kStable`: on each graph, when EACH acceptable matching
  that is not stable reaches the stable matching `mu`, each of them reaches it by at
  most `3 n + 5` moves; `…_of_two_coloring`: `3 n + 1` on a 2-coloured graph.
- `kReachable_linear_of_not_hasGeneralizedFragment` (`3 n + 1`),
  `kReachable_linear_of_not_hasRoommatesFragment` (`3 n + 5`),
  `kReachable_linear_of_not_hasNontrivialFragment` (`3 n`): the bounds of
  `FragmentGenConv.lean`, `RoommatesAnyConv.lean` and `FragmentDyn.lean` in linear form; three
  more theorems do the same for the perfect and complete bipartite cases of
  `BipartiteK1Target.lean`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **Better bounds for this library's own theorems, with the same hypotheses** (the
  audit compared each of the 8 pairs by a program). The old theorems stay public.
- **The order `n` is right (COMPUTED by the audit, not in Lean).** A family of 2-coloured
  instances on `n = 2 r + 4` agents needs exactly `(3/2) n − 5` moves, for `n` from 8 to
  18. So the best constant is between `3/2` and `2` for the first statement (and `3` for
  the second). (Added later on 2026-12-10: the family is in Lean for each `r ≥ 2`,
  `TargetLower.lean`; and it is not the largest case: COMPUTED, 14 moves at 12 agents.) Random instances do not show this: in 20,000 instances of the
  supervisor the least number of moves was never above `n`.
- **Earlier work.** The search of the audit (22 minutes, 18 queries, 17 texts opened)
  found no earlier linear bound on the number of moves to a GIVEN stable matching.
  No person of the field has read these files.
- NOT in Lean: a linear bound for a start that does not reach each stable matching and
  is not a part of a stable matching (COMPUTED by the audit on 1,323,337 pairs: never
  more than `2 n`; not a theorem); a lower bound; best blocking pairs.
  (Added later: lower bounds are in `TargetLower.lean` and `TargetLowerMore.lean`; for a
  start that is a part of a stable matching, `TargetUpper.lean` (2026-12-12) has the bound
  `(3/2) n − 4` in place of `2 n`.)
- Of the 10 public theorems 3 are forms for special bipartite cases and 1 is the
  phase-1 statement; 30 theorems are private.
- What was read: by the record of its session the audit opened each of the 1,711
  lines that it judged. The Lean kernel checks each proof.

**Two sides of any sizes, lists complete or not, moves by BEST blocking pairs only: the same condition; and one statement "each reaches each exactly when the computed Boolean is false" (`FragmentBest.lean` with four parts, `FragmentGenDecide.lean`, added on 2026-12-10).**
First what is known. K. Rudov, "Fragile stable matchings" (arXiv:2403.12183): a blocking
pair is a best blocking pair for an agent when the agent likes its partner in it more
than each other partner with whom it could form a blocking pair; the paper says before
its Theorem 1 that the theorem holds also when only best blocking pairs move (complete
lists, as many firms as workers); Lemma 2 of its Appendix A gives the "breakmarriage"
step by best blocking pairs for sides of any sizes (the supervisor read these places).
That SOME stable matching is reached by best moves is a known theorem: H. Ackermann,
P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated two-sided
matching markets" (SIAM J. Comput. 40(1), 2011), Theorem 4; for bipartite graphs (lists
that need not be complete) Á. Cseh and M. Skutella, "Paths to stable allocations"
(arXiv:1211.2169), Theorem 4.3 (the supervisor read both statements). **So for complete
lists and equal sides the main statement of these files is KNOWN, and
`bestReachable_k1Stable` is not a discovery.**

What these files do. For the condition `HasGeneralizedFragment` of `FragmentGen.lean` and
2-coloured graphs of each shape they prove that the dynamics with best moves only has
the SAME condition as the dynamics with all blocking pairs (`FragmentGenConv.lean`): fewer
moves are allowed, and still each stable matching is reached from each unstable
matching exactly when there is no generalized fragment. `FragmentGenDecide.lean` is small:
it joins two public theorems into one statement with the computed Boolean.

```lean
namespace Roommates.Convergence.FragmentBest

-- `IsKBlockingPair`, `blockingMove`, `KReachable`, `IsKStable`, `IsAcceptable` are in `Defs.lean`;
-- `HasGeneralizedFragment` and `hasGeneralizedFragmentBool` in the files of `FragmentGen.lean`.
def IsBestBlockingFor (G : SimpleGraph α) (rank : α → α → ℕ) (μ : Matching α) (i j : α) : Prop :=
  IsKBlockingPair G rank 1 μ i j ∧ ∀ w : α, IsKBlockingPair G rank 1 μ i w → rank i j ≤ rank i w

def IsBestBlockingPair (G : SimpleGraph α) (rank : α → α → ℕ) (μ : Matching α) (i j : α) : Prop :=
  IsBestBlockingFor G rank μ i j ∨ IsBestBlockingFor G rank μ j i

def BestBlockingStep (G : SimpleGraph α) (rank : α → α → ℕ) (μ μ' : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∃ (i j : α) (hb : IsBestBlockingPair G rank μ i j),
    μ' = blockingMove μ (G.ne_of_adj hb.isKBlockingPair.1) hb.isKBlockingPair.2.1

def BestReachable (G : SimpleGraph α) (rank : α → α → ℕ) : Matching α → Matching α → Prop :=
  Relation.ReflTransGen (BestBlockingStep G rank)

theorem all_stable_bestReached_iff_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
      ¬ HasGeneralizedFragment G c p

theorem all_stable_bestReached_iff_all_stable_reached
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu)

theorem all_stable_bestReached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → BestReachable G p.rank lam mu) ↔
      hasGeneralizedFragmentBool hc p = false

theorem bestReachable_k1Stable {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    {lam : Matching α} (hacc : IsAcceptable G lam) :
    ∃ μ₁ : Matching α, BestReachable G p.rank lam μ₁ ∧ IsKStable G p.rank 1 μ₁

end Roommates.Convergence.FragmentBest

namespace Roommates.Convergence.FragmentGenDecide

theorem all_stable_reached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      hasGeneralizedFragmentBool hc p = false

def decidableAllStableReached
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    Decidable (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) :=
  decidable_of_iff (hasGeneralizedFragmentBool hc p = false)
    (all_stable_reached_iff_algo_false hc p).symm

theorem ex43_not_all_stable_reached :
    ¬ (∀ lam mu : Matching (Fin 7), IsAcceptable G43 lam →
      ¬ IsKStable G43 p43.rank 1 lam → IsKStable G43 p43.rank 1 mu →
      KReachable G43 p43.rank 1 lam mu)
```

In words:

- A best move: a blocking pair `i`, `j` such that `i` likes `j` at least as much as each
  other agent with whom `i` forms a blocking pair, or the same for `j` (`IsBestBlockingPair`);
  the pair is matched and their old partners become single (`BestBlockingStep`). With
  strict lists "the best" is one agent.
- `all_stable_bestReached_iff_not_hasGeneralizedFragment`: from EACH acceptable matching
  that is not stable EACH stable matching is reached by best moves, exactly when there
  is no generalized fragment.
- `all_stable_bestReached_iff_all_stable_reached`: that holds exactly when the same holds
  with all blocking pairs. This is a statement on "each reaches each" only: for ONE
  start and ONE stable matching, "reached by blocking pairs" does not give "reached by
  best moves" (COMPUTED by the audit: an instance with 4 firms and 4 workers).
- `all_stable_bestReached_iff_algo_false`, `all_stable_reached_iff_algo_false`: exactly when
  the computed Boolean `hasGeneralizedFragmentBool` is `false`; `decidableAllStableReached`
  makes the statement decidable by that computation.
- `bestReachable_k1Stable`: from each acceptable matching SOME stable matching is reached
  by best moves (the known theorem; the proof has two phases with best moves of the
  firms).
- The proof of the hard direction: some stable matching `μ₁` is reached by best moves;
  with no guarded fragment, two best moves lead from the matching before it to `μ₁`
  with one pair broken; a broken pair is moved along the directed graph of
  `BipartiteK1Target.lean` by two best moves for each edge; the "breakmarriage" step by
  best moves then goes from stable matching to stable matching, down to the
  worker-optimal one, and, with the two sides exchanged, to the target.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **Earlier work.** For complete lists and equal sides the equivalence with best
  blocking pairs is KNOWN (Rudov). "Some stable matching is reached by best moves" is
  KNOWN (Ackermann and others; Cseh and Skutella). For sides of different sizes or
  lists that are not complete the search of the audit (25 minutes, 81 queries, 17
  texts opened) found no earlier proof of the equivalence with best moves. **No person
  of the field has read these files.**
- `FragmentGenDecide.lean` is a short corollary of two public theorems (the audit).
- Which notion of "best" (COMPUTED by the audit): with "best for the firm only" the
  equivalence fails; with "best for both" already "some stable matching is reached"
  fails (Proposition 4 of the paper's online appendix says this for such dynamics).
- NOT in Lean: a bound on the number of best moves; a running time of the Boolean; one
  set of agents (the roommates case) with best moves.
  (Added later on 2026-12-10: `BestPairsSeparation.lean` has examples in which ONE stable
  matching is reached from ONE matching by blocking pairs and not by best blocking
  pairs, with two sides and complete lists too. For one set of agents it is still
  open whether best moves always reach SOME stable matching.)
- Of the 18 public theorems 5 are small facts on the definitions; 25 theorems are
  private.
- What was read: by the record of its session the audit opened each of the 1,807
  lines that it judged. The Lean kernel checks each proof.

**ONE set of agents, each graph (the stable roommates problem, lists complete or not): each unstable matching reaches each stable matching exactly when there is no "roommates fragment", with a bound and examples (`RoommatesAny.lean` with four parts, added on 2026-12-10).**
First what is known. E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability
in the roommate problem": with strict lists and a stable matching, from each matching
SOME stable matching is reached by blocking pairs (their Theorem 1; in Lean with a
count: `NearestStable.lean`). At the end of their Section 2 they note that NOT each
stable matching need be reached, with a marriage example of 3 men and 3 women with
lists that are not complete: a matching that has one blocking pair only, and that
pair leads to one of the two stable matchings (the supervisor read these places in
the working-paper version). For two sides the exact condition is in
`FragmentGenConv.lean` (the next section; for complete lists and equal sides it is the
theorem of K. Rudov). **That some stable matching is reached, and that not each one
need be, are not discoveries.**

What these files do. They write out a condition for EACH finite graph
(`HasRoommatesFragment`: a strict part and a guarded part; the definitions are of this
library) and prove in Lean that each acceptable matching that is not stable reaches
each stable matching exactly when the condition does not hold, with a bound on the
number of moves. For a 2-coloured graph the condition is the two-sided one. A graph
that is not bipartite is the roommates case; there a stable matching need not
exist, and then both sides of the equivalence hold for an empty reason.

```lean
namespace Roommates.Convergence.RoommatesAny

-- `KReachable`, `IsKDynamics`, `IsKStable`, `IsAcceptable` are in `Defs.lean`; `HasGeneralizedFragment`
-- in `FragmentGenCore.lean`.
structure IsStrictRoommatesFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  nonempty : S.Nonempty
  proper_matched : ∃ y : α, μ.val y ≠ y ∧ y ∉ S
  maps_closed : ∀ x ∈ S, μ.val x ≠ x ∧ μ.val x ∈ S
  dom : ∀ x ∈ S, ∀ y : α, G.Adj x y → y ∉ S → p.rank x (μ.val x) < p.rank x y

def IsStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  ∃ μ : Matching α, IsStrictRoommatesFragmentInducedBy G p S μ

def IsTrivialRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
    ∀ x ∈ S, μ₁.val x = μ₂.val x

def IsNontrivialStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (S : Finset α) : Prop :=
  IsStrictRoommatesFragment G p S ∧ ¬ IsTrivialRoommatesFragment G p S

def HasNontrivialStrictRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ S : Finset α, IsNontrivialStrictRoommatesFragment G p S

structure IsGuardedRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (μ : Matching α) (a b uA uB : α) : Prop where
  stable : IsKStable G p.rank 1 μ
  ne_pair : a ≠ b
  matched : μ.val a = b
  other_matched : ∃ x : α, μ.val x ≠ x ∧ x ≠ a ∧ x ≠ b
  uA_guard : uA = a ∨ (μ.val uA = uA ∧ G.Adj a uA)
  uB_guard : uB = b ∨ (μ.val uB = uB ∧ G.Adj b uB)
  guards_ne : uA ≠ a → uB ≠ b → uA ≠ uB
  a_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x a →
    p.rank x a < p.rank x (μ.val x) → uA ≠ a ∧ p.rank a uA < p.rank a x
  b_guarded : ∀ x : α, μ.val x ≠ x → x ≠ a → x ≠ b → G.Adj x b →
    p.rank x b < p.rank x (μ.val x) → uB ≠ b ∧ p.rank b uB < p.rank b x
  uA_tri : uA ≠ a → G.Adj uA b → p.rank uA b < p.rank uA a →
    uB ≠ b ∧ p.rank b uB < p.rank b uA
  uB_tri : uB ≠ b → G.Adj uB a → p.rank uB a < p.rank uB b →
    uA ≠ a ∧ p.rank a uA < p.rank a uB

def HasNontrivialGuardedRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ : Matching α, ∃ a b uA uB : α,
    IsGuardedRoommatesFragment G p μ a b uA uB ∧
    IsKStable G p.rank 1 μ₂ ∧
    ∃ x : α, μ.val x ≠ x ∧ x ≠ a ∧ x ≠ b ∧ μ₂.val x ≠ μ.val x

def HasRoommatesFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) : Prop :=
  HasNontrivialStrictRoommatesFragment G p ∨ HasNontrivialGuardedRoommatesFragment G p

theorem all_stable_reached_iff_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasRoommatesFragment G p

theorem kReachable_short_of_not_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G)
    (hno : ¬ HasRoommatesFragment G p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 2 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem not_any_of_hasRoommatesFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : GraphProfile G}
    (hR : HasRoommatesFragment G p) :
    ∃ M₀ μ₂ : Matching α, IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂

theorem hasRoommatesFragment_iff_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasRoommatesFragment G p ↔ HasGeneralizedFragment G c p
```

In words:

- The agents are the vertices of a graph; each has a strict list of its neighbours
  (`GraphProfile`). A matching is a set of disjoint pairs of neighbours; agents can be
  single. "Unstable": not `IsKStable G p.rank 1`. A move: one blocking pair is matched,
  their old partners become single.
- The strict part: a set `S` that is a union of pairs of a stable matching `μ`, not
  empty, with a matched agent outside, in which each agent likes its partner more
  than each neighbour outside; and two stable matchings differ on `S`.
- The guarded part: ONE pair `a`, `b` of a stable matching `μ`, with two guards: `uA` is
  `a` itself or a single neighbour of `a`; `uB` is `b` itself or a single neighbour of
  `b`. Each other matched agent that likes `a` more than its partner must have a real
  guard `uA` that `a` likes more (`a_guarded`; the same for `b`). The two "triangle"
  clauses are for graphs that are not bipartite: a guard `uA` that is also a
  neighbour of `b` and likes `b` more than `a` must be liked by `b` less than `uB`
  (`uA_tri`; the same for `uB`). And some stable matching differs from `μ` on a matched
  agent outside the pair. The start that does not reach it: `μ` with `a` moved to `uA`
  and `b` moved to `uB`.
- `all_stable_reached_iff_not_hasRoommatesFragment`: for each finite graph, from EACH
  acceptable matching that is not stable EACH stable matching is reached, exactly
  when there is no roommates fragment.
- `kReachable_short_of_not_hasRoommatesFragment`: then by at most `card² / 4 + 2 card + 2`
  moves.
- `not_any_of_hasRoommatesFragment`: with the condition there are an acceptable matching
  that is not stable and a stable matching that it does not reach (by floor sets:
  `FragmentGenCore.lean`).
- `hasRoommatesFragment_iff_hasGeneralizedFragment`: for a 2-coloured graph the condition
  is the one of `FragmentGen.lean`.
- The examples (`RoommatesAnyEx.lean`): a graph on 6 agents with triangles and two stable
  matchings, with one profile in which each reaches each (`ex6Pos_any`) and one in
  which not (`ex6Neg_not_any`); a graph on 7 agents with a profile that has a guarded
  fragment and no strict one (`ex7Neg_no_strict`, `ex7Neg_not_any`), and the same
  profile with the list of one agent changed, in which each reaches each
  (`ex7Pos_any`): the triangle clause at work.
- The proof of the hard direction is the one of `FragmentGenConv.lean`, with one more
  case: when a triangle clause fails at the matching one move before the stable
  matching `μ₁`, one more move comes first (so `+ 2` in the bound, not `+ 1`).

What this is, and what it is not (the judgments of the audit of these files, and
what the supervisor checked):

- **Earlier work.** That some stable matching is reached, and the example in which
  not each one is, are known (above). For the exact condition and the equivalence
  the search of the audit (40 minutes, 68 queries, 26 texts opened) found no earlier
  result. By its own list the audit saw only the abstracts of several papers on the
  roommates problem (among them the ones on absorbing sets), so this judgment is
  weaker than it looks. **No person of the field has read these files.**
- The guarded part is less than it looks (COMPUTED by the audit on 7,500 instances;
  added later on 2026-12-10: in Lean, `RoommatesShort.lean`): it holds exactly when there are two or more stable matchings and
  some acceptable matching has one blocking pair only, which leads to a stable
  matching. That such a matching stops the dynamics is plain; the content of the
  theorem is the other direction.
- Not all clauses are needed (the audit): `guards_ne` and `other_matched` of the guarded
  part and two clauses of the strict part follow from the others. The definitions
  are public as they were judged. (Added later on 2026-12-10: in Lean, `RoommatesShort.lean`.)
- The statement does not follow from the two-sided one by the usual doubling of the
  instance (COMPUTED by the audit: 7 of 400 instances differ; the smallest has 4
  agents).
- The bound is an upper bound only: the largest least number of moves that the audit
  saw with no condition is 11 for 10 agents, where the bound is 47 (COMPUTED).
  (Added later on 2026-12-10: a LINEAR bound for the same statement is in `TargetLinear.lean`.)
- NOT in Lean: a computed test for the condition (for two sides there is one:
  `FragmentGenTest.lean`); a running time; the dynamics with best blocking pairs.
  (Added later on 2026-12-10: a test, GIVEN one stable matching and the set of non-fixed
  agents, is in Lean: `RoommatesTest.lean`.)
- Of the 31 public theorems 13 are helper statements (the audit's count); 31 theorems
  are private.
- What was read: by the record of its session the audit opened each of the 2,020
  lines that it judged. The Lean kernel checks each proof.

**Two sides of any sizes, lists complete or not: each unstable matching reaches each stable matching exactly when there is no generalized fragment, with a bound on the number of moves (`FragmentGenConv.lean`, added on 2026-12-10).**
First what is known. K. Rudov, "Fragile stable matchings" (arXiv:2403.12183), Theorem 1:
for complete lists and as many firms as workers, each unstable matching reaches each
stable matching exactly when no non-trivial fragment exists (in Lean:
`FragmentDyn.lean`). Its footnotes 17, 22 and 47 say that its definitions and results can
be extended to agents that are not acceptable and to sides of different sizes; a
definition of a fragment and a proof for such markets are not written out there (the
supervisor read these places). A. E. Roth and J. H. Vande Vate (Econometrica, 1990):
SOME stable matching is always reached. The matched agents are the same in all stable
matchings: for two sides D. Gale and M. Sotomayor (1985), Theorem 1; for one set of
agents a footnote of E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to
stability in the roommate problem" (the supervisor read both). **`stable_matched_iff` is
not a discovery.**

What the file does. For the condition `HasGeneralizedFragment` of `FragmentGen.lean` (the
section after the next one; a condition of this library, written for 2-coloured graphs
of each shape; for complete lists and equal sides it is the paper's "a non-trivial
fragment exists") it proves the direction that was missing, with a bound, and so the
equivalence:

```lean
namespace Roommates.Convergence.FragmentGenConv

-- `HasGeneralizedFragment` is in `FragmentGenCore.lean`; `KReachable`, `IsKDynamics`, `IsKStable`,
-- `IsAcceptable` in `Defs.lean`.
theorem all_stable_reached_iff_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
      ¬ HasGeneralizedFragment G c p

theorem kReachable_short_of_not_hasGeneralizedFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (hno : ¬ HasGeneralizedFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α + 1 ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem stable_matched_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {μ₁ μ₂ : Matching α}
    (h1 : IsKStable G p.rank 1 μ₁) (h2 : IsKStable G p.rank 1 μ₂) :
    ∀ u : α, μ₁.val u ≠ u ↔ μ₂.val u ≠ u
```

In words:

- A matching here is any set of disjoint pairs of neighbours: agents can be single
  (`IsAcceptable`). "Unstable": not `IsKStable G p.rank 1`. A move: one blocking pair is
  matched, their old partners become single (`KBlockingStep … 1`). `hc` says that `c` is a
  2-colouring: firms and workers; lists hold the neighbours only, so they need not be
  complete, and the two sides can have different sizes.
- `all_stable_reached_iff_not_hasGeneralizedFragment`: from EACH acceptable matching that
  is not stable EACH stable matching is reached, exactly when there is no generalized
  fragment (no strict fragment inside the matched agents on which two stable
  matchings differ, and no guarded pair; the definitions are in the section of
  `FragmentGen.lean`).
- `kReachable_short_of_not_hasGeneralizedFragment`: then by at most `card² / 4 + 2 card + 1`
  moves, where `card` is the number of agents.
- `stable_matched_iff`: on each graph (two sides or not), two stable matchings have the
  same matched agents.
- With `FragmentGenTest.lean` (the section below): "each unstable matching reaches each
  stable matching" holds exactly when the computed Boolean `hasGeneralizedFragmentBool` is
  `false` (two theorems; added later on 2026-12-10: one statement, `FragmentGenDecide.lean`).
- The proof of the hard direction: the start reaches SOME stable matching `μ₁`
  (`NearestStable.lean`); the matching one move before it is `μ₁` with one pair changed;
  "no guarded fragment" gives two more moves to a part of `μ₁`; if the target were not
  reached from there, the agents that the directed graph of `μ₁` does not reach
  (`BipartiteK1Target.lean`) would be a strict fragment on which `μ₁` and the target
  differ.

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **Earlier work.** For complete lists and equal sides this is the KNOWN theorem of
  Rudov. For sides of different sizes or lists that are not complete the search of
  the audit (30 minutes, 164 queries) found no earlier written-out condition, no
  earlier proof of the equivalence, and no earlier bound on the number of moves to a
  GIVEN stable matching. The paper says that its results can be extended to such
  markets: this library makes no statement that the paper is wrong; it gives one
  written form of the condition and proves the equivalence for it. **No person of the
  field has read this file.**
- The statement does not follow from the known theorem by the usual steps (COMPUTED by
  the audit): adding a worker to make the sides equal changes the answer in 30 of 500
  markets with 4 firms and 3 workers; making lists complete with dummy agents changes
  it in 9 of 300 markets with 2 firms and 2 workers.
- The parts of the proof are public theorems of this library (some stable matching is
  reached within `n` moves: a known theorem with a count; the theorem on the directed
  graph of a stable matching, after the jealousy graph of Hoffman, Moeller and
  Paturi) and one closed-set argument, as in `FragmentDyn.lean`.
- The bound is an upper bound only: the sum of two bounds of the library, plus one.
  The largest least number of moves that the audit saw with no generalized fragment
  is 9 for 9 agents and 10 for 11 agents, where the bounds are 39 and 53 (COMPUTED).
  (Added later on 2026-12-10: a LINEAR bound for the same statement is in `TargetLinear.lean`.)
- NOT in Lean: a running time of the test. (The dynamics with "best" blocking pairs:
  added later on 2026-12-10, `FragmentBest.lean`.)
- Two sides only. For one set of agents (the stable roommates problem) this file has
  only the matched-set statement. (Added later on 2026-12-10: for one set of agents see
  `RoommatesAny.lean`, the section above.)
- Of the 4 public theorems 1 is a short form of another; 10 theorems are private.
- What was read: by the record of its session the audit opened each of the 540 lines
  that it judged. The Lean kernel checks each proof.

**Two sides of any sizes, lists complete or not: the computed test for a generalized fragment is complete, with two known textbook facts proved again (`FragmentGenTest.lean`, added on 2026-12-10).**
First what is known: two textbook facts that the file proves again for its own use. D.
Gale and M. Sotomayor, "Some remarks on the stable matching problem" (Discrete Applied
Mathematics 11, 1985), for two sides and lists that need not be complete: Theorem 1:
the single agents are the same in all stable matchings (the "rural hospitals" theorem
for one-to-one matching); Corollaries 1 and 3: on stable matchings the two sides have
opposite interests, and there are a stable matching that is the best one for each firm
and one that is the best one for each worker (the supervisor read these statements).
**`rural_hospitals` and `fixed_iff_extremal_eq_gen` are not discoveries.** By the notes of
the audit, formalizations of the first one exist in Lean 4 and in Isabelle outside
this library (the supervisor did not open them).

What the file adds: the three Booleans of `FragmentGenAlgo.lean` (no search over subsets
and none over all stable matchings; proved SOUND in the files of `FragmentGen.lean`) are
also COMPLETE: each is `true` exactly when its condition holds. So for each 2-coloured
graph "a generalized fragment exists" is decided by a computation with Gale-Shapley
runs. With the section below: when the Boolean is `true`, some stable matching is not
reached from some unstable matching (in Lean). When it is `false`, "each unstable
matching reaches each stable matching" (added later on 2026-12-10: in Lean, in
`FragmentGenConv.lean`, the section above).

```lean
namespace Roommates.Convergence.FragmentGenTest

-- `HasNontrivialStrictFragment`, `HasNontrivialGuardedFragment`, `HasGeneralizedFragment` and the Booleans
-- are in the files of `FragmentGen.lean`; `IsKStable` in `Defs.lean`.
theorem rural_hospitals {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) {p : GraphProfile G}
    {μ₁ μ₂ : Matching α} (h₁ : IsKStable G p.rank 1 μ₁) (h₂ : IsKStable G p.rank 1 μ₂) :
    ∀ u : α, μ₁.val u ≠ u ↔ μ₂.val u ≠ u

theorem fixed_iff_extremal_eq_gen {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) (u : α) :
    (firmOptimalGen hc p).val u = (workerOptimalGen hc p).val u ↔
      ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
        μ₁.val u = μ₂.val u

theorem hasStrictFragmentGenBool_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialStrictFragment G c p ↔ hasStrictFragmentGenBool hc p = true

theorem hasGuardedFragmentBool_iff {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasNontrivialGuardedFragment G c p ↔ hasGuardedFragmentBool hc p = true

theorem hasGeneralizedFragment_iff_algo {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G) :
    HasGeneralizedFragment G c p ↔ hasGeneralizedFragmentBool hc p = true
```

In words:

- `rural_hospitals`: on a graph with a 2-colouring, two stable matchings have the same
  matched agents. (The file also has it for a bipartite subgraph given by a Boolean
  relation: `rural_hospitals_subGraph`.)
- `fixed_iff_extremal_eq_gen`: an agent has the same partner in the firm-optimal and the
  worker-optimal stable matching exactly when it has the same partner in all stable
  matchings (for firms and workers, matched or single).
- `hasStrictFragmentGenBool_iff`, `hasGuardedFragmentBool_iff`,
  `hasGeneralizedFragment_iff_algo`: the strict part, the guarded part and the whole
  condition hold exactly when the Boolean for it is `true`.
- How completeness is proved: each strict fragment that avoids a matched firm `fStar`
  stays inside the sets of the iteration that starts from the matched firms without
  `fStar` (`strictFragment_subset_fragIterGen`); for the guarded part, a guarded fragment
  gives a stable matching of the truncated graph that matches each other matched
  firm, and by the matched-set statement the Gale-Shapley matching of that graph
  matches them also.

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **Two of the statements are KNOWN textbook facts, proved again.** The completeness
  of the test is for a condition of this library: the audit found no earlier result
  for it (15 minutes, 62 queries), which is no surprise.
- The audit's judgment on worth: YES as a part of the `FragmentGen` files, not alone.
  8 of the 11 public theorems are helper statements; 4 theorems are private.
- NOT in Lean: a running time of the Booleans.
- The file rests on the seven files of `FragmentGen.lean` (the definitions, the
  Booleans, their soundness).
- What was read: by the record of its session the audit opened each of the 619 lines
  that it judged. The Lean kernel checks each proof.

**Two sides of any sizes, lists complete or not: a written-out fragment condition that stops the dynamics (one direction), an example with 4 firms and 3 workers, and a sound computed test (`FragmentGen.lean` with six parts, added on 2026-12-10).**
First what is known. K. Rudov, "Fragile stable matchings" (arXiv:2403.12183), Theorem 1:
for complete lists and as many firms as workers, each unstable matching reaches each
stable matching exactly when no non-trivial fragment exists (in Lean: `FragmentDyn.lean`,
the next section). Footnotes 17, 22 and 47 of the paper say that its definitions and
results can be extended to agents that are not acceptable and to sides of different
sizes, and Lemma 2 of its Appendix A is written for such markets; a definition of a
fragment for such markets is not written out there (the supervisor read these
places). A. E. Roth and J. H. Vande Vate (Econometrica, 1990): some stable matching is
reached from each matching, also when lists are not complete. M. Hoffman, D. Moeller
and R. Paturi, "Jealousy graphs: structure and complexity of decentralized stable
matching", Lemmas 16 to 18: the closed sets of a stable matching (as many agents on
the two sides, complete lists).

What these files do. They write out ONE condition for 2-coloured graphs of each shape
(`HasGeneralizedFragment`; the definitions are of this library, not taken from the
paper) and prove in Lean: (1) for complete lists and equal sides it is the paper's
"a non-trivial fragment exists"; (2) **one direction:** with the condition, some
acceptable matching that is not stable does not reach some stable matching; (3) the
tool for (2), for EACH graph (also not bipartite): a "floor set" of a start, whose
agents never get a worse partner than in the start; (4) a concrete market with 4
firms, 3 workers and complete lists that has the condition and has no strict
fragment; (5) three computed Booleans, with no search over subsets and none over all
stable matchings, that are SOUND for the condition. **The other direction ("no
generalized fragment, then each unstable matching reaches each stable matching") and
"the Boolean is `true` whenever the condition holds" are NOT in these files: COMPUTED
only.** (Added later on 2026-12-10: the second one is proved in `FragmentGenTest.lean` and the
first one in `FragmentGenConv.lean`, the two sections above.)

```lean
namespace Roommates.Convergence.FragmentGen

-- `KBlockingStep`, `KReachable`, `IsKStable`, `IsAcceptable` are in `Defs.lean`; `firms`, `workers`,
-- `IsMarriageMarket`, `IsTrivialFragment`, `HasNontrivialFragment` in the files of `Fragment.lean`.
def IsFloorSet (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (S : Finset α) (M₀ : Matching α) : Prop :=
  (∀ u ∈ S, M₀.val u ≠ u) ∧
  (∀ u ∈ S, ∀ v, G.Adj u v → p.rank u v ≤ p.rank u (M₀.val u) →
    (v ∈ S ∧ p.rank v (M₀.val v) < p.rank v u) ∨
    (∀ w, G.Adj v w → p.rank v w < p.rank v u →
      w ∈ S ∧ p.rank w (M₀.val w) ≤ p.rank w v))

theorem not_kReachable_of_isFloorSet {G : SimpleGraph α} [DecidableRel G.Adj]
    {p : GraphProfile G} {S : Finset α} {M₀ μ : Matching α}
    (hF : IsFloorSet G p S M₀)
    (hworse : ∃ u ∈ S, p.rank u (M₀.val u) < p.rank u (μ.val u)) :
    ¬ KReachable G p.rank 1 M₀ μ

structure IsStrictFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) (μ : Matching α) : Prop where
  stable : IsKStable G p.rank 1 μ
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  nonempty : F'.Nonempty
  proper_matched : ∃ f ∈ firms c, μ.val f ≠ f ∧ f ∉ F'
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, G.Adj f w → w ∉ W' →
    p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, G.Adj w f → f ∉ F' →
    p.rank w (μ.val w) < p.rank w f

def IsStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∃ μ : Matching α, IsStrictFragmentInducedBy G c p F' W' μ

def IsNontrivialStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  IsStrictFragment G c p F' W' ∧ ¬ IsTrivialFragment G p F' W'

def HasNontrivialStrictFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ F' W' : Finset α, IsNontrivialStrictFragment G c p F' W'

structure IsGuardedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G)
    (μ : Matching α) (fStar wStar uF uW : α) : Prop where
  stable : IsKStable G p.rank 1 μ
  fStar_firm : fStar ∈ firms c
  wStar_worker : wStar ∈ workers c
  matched : μ.val fStar = wStar
  other_matched : ∃ f ∈ firms c, μ.val f ≠ f ∧ f ≠ fStar
  uF_guard : uF = wStar ∨ (uF ∈ firms c ∧ μ.val uF = uF ∧ G.Adj uF wStar)
  uW_guard : uW = fStar ∨ (uW ∈ workers c ∧ μ.val uW = uW ∧ G.Adj fStar uW)
  firm_guarded : ∀ f ∈ firms c, μ.val f ≠ f → f ≠ fStar →
    G.Adj f wStar → p.rank f wStar < p.rank f (μ.val f) →
    uF ≠ wStar ∧ p.rank wStar uF < p.rank wStar f
  worker_guarded : ∀ w ∈ workers c, μ.val w ≠ w → w ≠ wStar →
    G.Adj fStar w → p.rank w fStar < p.rank w (μ.val w) →
    uW ≠ fStar ∧ p.rank fStar uW < p.rank fStar w

def HasNontrivialGuardedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ μ μ₂ : Matching α, ∃ fStar wStar uF uW : α,
    IsGuardedFragment G c p μ fStar wStar uF uW ∧
    IsKStable G p.rank 1 μ₂ ∧
    ∃ f ∈ firms c, μ.val f ≠ f ∧ f ≠ fStar ∧ μ₂.val f ≠ μ.val f

def HasGeneralizedFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  HasNontrivialStrictFragment G c p ∨ HasNontrivialGuardedFragment G c p

theorem hasGeneralizedFragment_iff_hasNontrivialFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    HasGeneralizedFragment G c p ↔ HasNontrivialFragment G c p

theorem not_any_of_hasGeneralizedFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} (hGen : HasGeneralizedFragment G c p) :
    ∃ M₀ μ₂ : Matching α,
      IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂

theorem ex43_not_kReachable : ¬ KReachable G43 p43.rank 1 start_43 mu2_43

theorem ex43_no_strict_nontrivial_fragment : ¬ HasNontrivialStrictFragment G43 c43 p43

theorem ex43_hasGeneralizedFragment : HasGeneralizedFragment G43 c43 p43

theorem hasGeneralizedFragmentBool_sound {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGeneralizedFragmentBool hc p = true) :
    HasGeneralizedFragment G c p

theorem not_any_of_hasGeneralizedFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v) (p : GraphProfile G)
    (h : hasGeneralizedFragmentBool hc p = true) :
    ∃ M₀ μ₂ : Matching α,
      IsAcceptable G M₀ ∧ ¬ IsKStable G p.rank 1 M₀ ∧
      IsKStable G p.rank 1 μ₂ ∧ ¬ KReachable G p.rank 1 M₀ μ₂
```

In words:

- A matching here is any set of disjoint pairs of neighbours: agents can be single
  (`IsAcceptable`). "Unstable": not `IsKStable G p.rank 1`. A move: one blocking pair is
  matched, their old partners become single (`KBlockingStep … 1`). `c` colours the
  agents: firms and workers; lists hold the neighbours only, so they need not be
  complete, and the two sides can have different sizes.
- `IsFloorSet G p S M₀` (each graph): each agent `u` of `S` is matched in `M₀`, and for each
  neighbour `v` that `u` likes at least as much as its partner: `v` is in `S` and likes
  its own partner more than `u`; or each neighbour `w` that `v` likes more than `u` is in
  `S` and likes its partner at least as much as `v`. `not_kReachable_of_isFloorSet`: then
  a matching in which an agent of `S` has a worse partner than in `M₀` is not reached
  from `M₀`.
- The strict part (`IsStrictFragmentInducedBy`, `HasNontrivialStrictFragment`): sets `F'`,
  `W'` of firms and workers that a stable matching `μ` maps onto each other; `F'` is not
  empty and some firm that `μ` matches is outside; each agent of the sets likes its
  partner more than each neighbour outside; and some stable matching differs from `μ`
  on them.
- The guarded part (`IsGuardedFragment`, `HasNontrivialGuardedFragment`): ONE pair
  `(fStar, wStar)` of a stable matching `μ`, with two guards: `uF` is `wStar` itself or a
  single firm next to `wStar`; `uW` is `fStar` itself or a single worker next to `fStar`.
  Each other matched firm that likes `wStar` more than its partner must have a real
  guard `uF` that `wStar` likes more; the same for the workers with `fStar` and `uW`. And
  some stable matching differs from `μ` on a matched firm other than `fStar`. The start
  that does not reach it: `μ` with `fStar` moved to `uW` and `wStar` moved to `uF`.
- `hasGeneralizedFragment_iff_hasNontrivialFragment`: for `IsMarriageMarket` (complete lists,
  equal sides) the condition is `HasNontrivialFragment` of `Fragment.lean`.
- `not_any_of_hasGeneralizedFragment`: for each graph with a 2-colouring, the condition
  gives an acceptable matching that is not stable and a stable matching that it does
  not reach.
- The example (`Fin 7`; firms 0 to 3, workers 4 to 6; lists `0: 5 4 6`, `1: 6 4 5`,
  `2: 6 5 4`, `3: 6 5 4`, `4: 1 0 2 3`, `5: 1 3 2 0`, `6: 0 1 3 2`): two stable matchings
  and no other; the start `0-4, 1-6, 2-5` does not reach the second one
  (`ex43_not_kReachable`); there is no non-trivial strict fragment
  (`ex43_no_strict_nontrivial_fragment`); the guarded part holds
  (`ex43_hasGeneralizedFragment`).
- `hasGeneralizedFragmentBool_sound`, `not_any_of_hasGeneralizedFragmentBool`: when the
  computed Boolean is `true`, the condition holds, and so some stable matching is not
  reached from some unstable matching.

What this is, and what it is not (the judgments of the audit of these files, and
what the supervisor checked):

- **ONE direction, in Lean, in these seven files.** (Added later on 2026-12-10: the
  completeness of the Booleans is in Lean in `FragmentGenTest.lean` and the other
  direction in `FragmentGenConv.lean`, the two sections above.) The other direction and the
  completeness of the Booleans
  are COMPUTED only here: on 13,176 different markets of the audit and on 12,676
  different instances of the supervisor (at most 5 agents on a side; lists complete
  and not) the condition holds exactly when some stable matching is not reached from
  some unstable matching; on the audit's markets each of the two Booleans is `true`
  exactly when its part of the condition holds.
- **Earlier work.** For complete lists and equal sides the condition is the known one
  (Rudov). For other shapes the search of the audit (40 minutes, 130 queries) found
  no earlier text that writes a fragment condition out, no earlier floor-set
  statement for each graph, and no earlier example of this kind.
  (CORRECTION, added later on 2026-12-10: an earlier example of a stable matching that is
  not reached exists. E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability
  in the roommate problem", note at the end of their Section 2 that not each stable
  matching is reached, with a marriage example of 3 men and 3 women with lists that
  are not complete: a matching with one blocking pair only, which leads to one of the
  two stable matchings. It is a case of the guarded part. The audit's search did not
  name it; the supervisor read it. The example of these files has complete lists and
  sides of different sizes.)
  The paper says that
  its definitions and results can be extended to such markets: this library makes no
  statement that the paper is wrong; it gives one written form and proves one
  direction for it. No person of the field has read these files.
- Both parts are needed in the tests: of the supervisor's 415 instances in which some
  stable matching is not reached, 73 have a guarded fragment and no strict one, and 1
  has a strict one and no guarded one (COMPUTED).
- NOT in Lean: a running time of the Booleans; the dynamics with "best" blocking
  pairs; a bound on the number of moves. (Added later on 2026-12-10: best blocking pairs
  are in `FragmentBest.lean`; a bound for all blocking pairs is in `FragmentGenConv.lean`.)
- The theorem that all stable matchings have the same matched agents is not used:
  each definition names one stable matching.
- Of the 44 public theorems 18 are helper statements (the audit's count); 12 theorems
  are private.
- What was read: by the record of its session the audit opened each of the 2,094
  lines that it judged. The Lean kernel checks each proof.

**Complete lists, as many firms as workers: a KNOWN theorem in Lean (Theorem 1 of Rudov: each unstable matching reaches each stable matching exactly when there is no non-trivial fragment), joined to the computed Boolean of `Fragment.lean`, with a bound on the number of moves (`FragmentDyn.lean`, added on 2026-12-10).**
First what is known: the theorem. K. Rudov, "Fragile stable matchings"
(arXiv:2403.12183), Theorem 1: for complete strict lists and as many firms as workers,
these are the same: (i) from each unstable matching each stable matching is reached by
a sequence of blocking pairs; (ii) the same from each "almost stable" matching (one
move away from a stable matching); (iii) there is no non-trivial fragment. The paper
proves the hard direction by induction on the size of the market, with its Lemma 2,
its Lemma 3 and the "breakmarriage" operation of McVitie and Wilson (the supervisor
saw these in the text). **This file is not a discovery: it proves that theorem again,**
for ordinary blocking pairs, by another route, through public theorems of this
library: some stable matching is reached within `n` moves (`NearestStable.lean`: a known
theorem with a count); from a part of a stable matching, a given stable matching is
reached exactly when a reachability condition in a directed graph holds
(`BipartiteK1Target.lean`: this library's theorem on the jealousy graph of Hoffman,
Moeller and Paturi); a fragment is a closed set of a stable matching (`Fragment.lean`:
known). What the file adds to the public library: the Boolean of `Fragment.lean` now
decides, in Lean, a statement on the dynamics; and a bound on the number of moves, for
which the search of the audit of this file (20 minutes, 64 queries) found no earlier
statement (the known bounds are to SOME stable matching, or for other processes).
The file imports `Fragment.lean`, `BipartiteK1Target.lean`, `NearestStable.lean`.

```lean
namespace Roommates.Convergence.FragmentDyn

-- `IsMarriageMarket`, `HasNontrivialFragment`, `hasNontrivialFragmentBool` are in the files of
-- `Fragment.lean`; `KBlockingStep`, `KReachable`, `IsKDynamics`, `IsKStable`, `IsAcceptable` in `Defs.lean`.
def IsAlmostStable (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ) (lam : Matching α) : Prop :=
  ∃ μ₁ : Matching α, KBlockingStep G rank k lam μ₁ ∧ IsKStable G rank k μ₁

theorem exists_almostStable_unreachable_of_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hfrag : HasNontrivialFragment G c p) :
    ∃ lam mu : Matching α, IsAcceptable G lam ∧ IsAlmostStable G p.rank 1 lam ∧
      ¬ IsKStable G p.rank 1 lam ∧ IsKStable G p.rank 1 mu ∧
      ¬ KReachable G p.rank 1 lam mu

theorem kReachable_short_of_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (hno : ¬ HasNontrivialFragment G c p)
    {lam mu : Matching α} (hacc : IsAcceptable G lam)
    (hunstab : ¬ IsKStable G p.rank 1 lam) (hstab : IsKStable G p.rank 1 mu) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ^ 2 / 4 + 2 * Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = lam ∧ σ (Fin.last h) = mu

theorem all_stable_reached_iff_not_hasNontrivialFragment
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    ¬ HasNontrivialFragment G c p

theorem all_stable_reached_iff_almostStable
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    (∀ lam mu : Matching α, IsAcceptable G lam → IsAlmostStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu)

theorem all_stable_reached_iff_algo_false
    {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    (∀ lam mu : Matching α, IsAcceptable G lam → ¬ IsKStable G p.rank 1 lam →
      IsKStable G p.rank 1 mu → KReachable G p.rank 1 lam mu) ↔
    hasNontrivialFragmentBool hM p = false
```

In words:

- A matching here is any set of disjoint firm-worker pairs: agents can be single
  (`IsAcceptable`). "Unstable": not `IsKStable G p.rank 1`. A move: one blocking pair is
  matched, their old partners become single (`KBlockingStep … 1`).
- `exists_almostStable_unreachable_of_hasNontrivialFragment`: with a non-trivial fragment
  there is an almost stable start (the inducing matching on the fragment, a stable
  matching outside with ONE pair taken away) and a stable matching that it does not
  reach: no blocking pair ever touches the pairs of the fragment.
- `kReachable_short_of_not_hasNontrivialFragment`: with no non-trivial fragment, each
  matching that is not stable reaches each stable matching by at most
  `card² / 4 + 2 card` moves, where `card` is the number of agents (twice the number of
  firms).
- `all_stable_reached_iff_not_hasNontrivialFragment`, `all_stable_reached_iff_almostStable`:
  the three statements of the theorem.
- `all_stable_reached_iff_algo_false`: "each matching that is not stable reaches each
  stable matching" holds exactly when `hasNontrivialFragmentBool hM p = false`.
- The proof of the hard direction: the start reaches SOME stable matching `μ₁`; the
  matching one move before it is `μ₁` without one pair; if the target were not reached
  from there, the agents that the directed graph of `μ₁` does not reach from the
  missing pair would be a proper closed set of `μ₁` on which `μ₁` and the target differ:
  a non-trivial fragment.

What this is, and what it is not (the judgments of the audit of this file, and what
the supervisor checked):

- **A KNOWN theorem, proved again.** The route is another one than the paper's; its
  parts are known or are public theorems of this library (PARTLY KNOWN, by the audit).
- The bound `card² / 4 + 2 card` is the sum of two bounds of the library. It is an upper
  bound only: the largest least number of moves that the audit and the supervisor saw
  with no non-trivial fragment is 9 for 10 agents, where the bound is 45 (COMPUTED).
  (Added later on 2026-12-10: a LINEAR bound for the same statement is in `TargetLinear.lean`.)
- NOT in Lean: the form of the theorem with "best" blocking pairs (the paper has it);
  a running time of the Boolean. (Added later on 2026-12-10: the form with best blocking
  pairs is in `FragmentBest.lean`, for sides of any sizes.)
- Starts with single agents are needed: with starts that match everyone only, the
  statement is false (COMPUTED by the audit: a market of the paper's online appendix
  has a non-trivial fragment although each such start reaches each stable matching).
- Complete lists and as many firms as workers only. For other shapes the equivalence
  with the definition as it stands fails on small markets (COMPUTED by the audit and
  by the supervisor); the file does not claim it. (Added later on 2026-12-10: for a
  condition for other shapes, with one direction in Lean, see `FragmentGen.lean`, the
  section above.)
- Of the 7 public theorems 3 are short forms of the others; 4 theorems are private.
- What was read: by the record of its session the audit opened each of the 414 lines
  that it judged, and the statements (not the proofs) of the 33 public theorems that
  the file calls. The Lean kernel checks each proof.

**Complete lists, as many firms as workers: "is there a non-trivial fragment" decided by a computed Boolean with Gale-Shapley runs (`Fragment.lean` and three files with its parts, added on 2026-12-10).**
First what is known. K. Rudov, "Fragile stable matchings" (arXiv:2403.12183), Section
3.1: proper subsets of the firms and of the workers of the same size are a FRAGMENT
when the market restricted to them has a stable matching in which each of their
agents likes its partner more than each agent outside; a fragment is TRIVIAL when all
stable matchings of the whole market are the same on its agents. His Lemma 1: each
stable matching maps the firms of a fragment onto its workers. His Theorem 1: from
EACH unstable matching EACH stable matching is reached by blocking-pair moves exactly
when there is no non-trivial fragment. His online appendix, Lemma 4: a matching that
induces a fragment agrees on it with a stable matching of the whole market. His last
section names the algorithmic side of fragments as later work, in general words. M.
Hoffman, D. Moeller and R. Paturi, "Jealousy graphs: structure and complexity of
decentralized stable matching", Lemmas 16 to 18: the same closed sets for ONE stable
matching (the downsets of its "jealousy graph"), the common part of two such sets for
two stable matchings, and the stable matching made of one stable matching on such a
set and another one outside. (The supervisor read these places in the two papers and
in the appendix.) Gale-Shapley and the two extremal stable matchings are textbook
facts.

**PARTLY KNOWN.** The structure statements of these files (`rudov_lemma1`,
`isFragment_iff_exists_stable_closed`, `fragment_proper_union`) are known or follow from
the lemmas above; they are proved again. What the search of the audit of these files
(40 minutes, 140 queries) did not find earlier: a test for "a non-trivial fragment
exists" that does not go through all stable matchings (a market can have a number
of stable matchings that is exponential in its size). The four files import
`RoommatesGraph/Defs.lean` and Mathlib.

```lean
namespace Roommates.Convergence

-- `GraphProfile`, `Matching`, `IsKStable` are in `RoommatesGraph/Defs.lean` and the files that it
-- imports; `IsKStable G p.rank 1`: no blocking pair. `firms c`, `workers c`: the agents of colour
-- `true`, `false`.
structure IsMarriageMarket (G : SimpleGraph α) (c : α → Bool) : Prop where
  complete : ∀ u v, G.Adj u v ↔ c u ≠ c v
  balanced : (firms c).card = (workers c).card

-- The definition of Section 3.1 of Rudov's paper (the matching of the small market is written
-- as a matching of all agents that leaves the other agents single):
structure IsFragmentInducedBy (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) (μ : Matching α) : Prop where
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  nonempty : F'.Nonempty
  card_eq : F'.card = W'.card
  proper : F'.card < (firms c).card
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  fixed_out : ∀ x, x ∉ F' → x ∉ W' → μ.val x = x
  internal_stable : ∀ f ∈ F', ∀ w ∈ W', μ.val f ≠ w →
    ¬ (p.rank f w < p.rank f (μ.val f) ∧ p.rank w f < p.rank w (μ.val w))
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, w ∉ W' → p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, f ∉ F' → p.rank w (μ.val w) < p.rank w f

def IsFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∃ μ : Matching α, IsFragmentInducedBy G c p F' W' μ

def IsTrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
    (∀ f ∈ F', μ₁.val f = μ₂.val f) ∧ (∀ w ∈ W', μ₁.val w = μ₂.val w)

def IsNontrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (F' W' : Finset α) : Prop :=
  IsFragment G c p F' W' ∧ ¬ IsTrivialFragment G p F' W'

def HasNontrivialFragment (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) : Prop :=
  ∃ F' W' : Finset α, IsNontrivialFragment G c p F' W'

-- The test. `gsBipartite c p acc …` (in `FragmentGS.lean`) is the Gale-Shapley matching of the
-- pairs `acc`, the agents of colour `true` proposing; `prunedGS hM p F_in W_in` is that matching
-- for the pairs `prunedAcc c p F_in W_in`; `firmOptimal`, `workerOptimal`: for all pairs.
def prunedAcc {G : SimpleGraph α} [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (F_in W_in : Finset α) (u v : α) : Bool :=
  decide (G.Adj u v ∧
    ((u ∈ F_in ∧ v ∈ W_in ∧
      (∀ w' ∈ workers c, w' ∉ W_in → p.rank u v < p.rank u w') ∧
      (∀ f' ∈ firms c, f' ∉ F_in → p.rank v u < p.rank v f')) ∨
     (v ∈ F_in ∧ u ∈ W_in ∧
      (∀ w' ∈ workers c, w' ∉ W_in → p.rank v u < p.rank v w') ∧
      (∀ f' ∈ firms c, f' ∉ F_in → p.rank u v < p.rank u f'))))

def fragStep {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (st : Finset α × Finset α) :
    Finset α × Finset α :=
  let τ := prunedGS hM p st.1 st.2
  (st.1.filter fun f => τ.val f ≠ f, st.2.filter fun w => τ.val w ≠ w)

def fragIter {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    ℕ → Finset α × Finset α → Finset α × Finset α
  | 0, st => st
  | k + 1, st =>
    let st' := fragStep hM p st
    if st' = st then st else fragIter hM p k st'

def maxFragAvoiding {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (fStar : α) : Finset α × Finset α :=
  fragIter hM p (Fintype.card α) ((firms c).erase fStar, workers c)

def hasNontrivialFragmentBool {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) : Bool :=
  let μF := firmOptimal hM p
  let μW := workerOptimal hM p
  decide (∃ fStar ∈ firms c, ∃ f ∈ (maxFragAvoiding hM p fStar).1, μF.val f ≠ μW.val f)

theorem hasNontrivialFragment_iff_algo {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G) :
    HasNontrivialFragment G c p ↔ hasNontrivialFragmentBool hM p = true

theorem maxFragAvoiding_eq_iterate {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) (fStar : α) :
    maxFragAvoiding hM p fStar = (fragStep hM p)^[Fintype.card α] ((firms c).erase fStar, workers c)

theorem fragment_subset_maxFragAvoiding {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {F' W' : Finset α} (hfrag : IsFragment G c p F' W') {fStar : α} (hnot : fStar ∉ F') :
    F' ⊆ (maxFragAvoiding hM p fStar).1 ∧ W' ⊆ (maxFragAvoiding hM p fStar).2

theorem maxFragAvoiding_isFragment {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {fStar : α} (hfStar : fStar ∈ firms c) (hne : (maxFragAvoiding hM p fStar).1.Nonempty) :
    IsFragment G c p (maxFragAvoiding hM p fStar).1 (maxFragAvoiding hM p fStar).2

theorem fixed_iff_extremal_eq {G : SimpleGraph α} [DecidableRel G.Adj] {c : α → Bool}
    (hM : IsMarriageMarket G c) (p : GraphProfile G) {f : α} (hf : f ∈ firms c) :
    (firmOptimal hM p).val f = (workerOptimal hM p).val f ↔
      ∀ μ₁ μ₂ : Matching α, IsKStable G p.rank 1 μ₁ → IsKStable G p.rank 1 μ₂ →
        μ₁.val f = μ₂.val f

-- Known statements, proved again:
theorem rudov_lemma1 {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) {p : GraphProfile G}
    {F' W' : Finset α} (hfrag : IsFragment G c p F' W')
    {μ : Matching α} (hμ : IsKStable G p.rank 1 μ) :
    (∀ f ∈ F', μ.val f ∈ W') ∧ (∀ w ∈ W', μ.val w ∈ F')

structure IsMuClosed (G : SimpleGraph α) [DecidableRel G.Adj]
    (c : α → Bool) (p : GraphProfile G) (μ : Matching α) (F' W' : Finset α) : Prop where
  sub_firms : F' ⊆ firms c
  sub_workers : W' ⊆ workers c
  maps_firms : ∀ f ∈ F', μ.val f ∈ W'
  maps_workers : ∀ w ∈ W', μ.val w ∈ F'
  firm_dom : ∀ f ∈ F', ∀ w ∈ workers c, w ∉ W' → p.rank f (μ.val f) < p.rank f w
  worker_dom : ∀ w ∈ W', ∀ f ∈ firms c, f ∉ F' → p.rank w (μ.val w) < p.rank w f

theorem isFragment_iff_exists_stable_closed {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    (F' W' : Finset α) :
    IsFragment G c p F' W' ↔
      F'.Nonempty ∧ F'.card < (firms c).card ∧
        ∃ μ : Matching α, IsKStable G p.rank 1 μ ∧ IsMuClosed G c p μ F' W'

theorem fragment_proper_union {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hM : IsMarriageMarket G c) (p : GraphProfile G)
    {F₁ W₁ F₂ W₂ : Finset α}
    (h1 : IsFragment G c p F₁ W₁) (h2 : IsFragment G c p F₂ W₂)
    (hprop : (F₁ ∪ F₂).card < (firms c).card) :
    IsFragment G c p (F₁ ∪ F₂) (W₁ ∪ W₂)
```

In words:

- `IsMarriageMarket G c`: each firm (colour `true`) and each worker (colour `false`) are
  neighbours, no two agents of one colour are, and there are as many firms as workers.
  The lists are those of a `GraphProfile`: strict and complete.
- `HasNontrivialFragment G c p`: there are sets `F'`, `W'` and a matching as in Section
  3.1 of Rudov's paper, and two stable matchings of the whole market that differ on
  an agent of the sets.
- The test `hasNontrivialFragmentBool`. For each firm `fStar`: start with all firms but
  `fStar` and all workers; a round keeps the pairs in which each of the two likes the
  other more than each agent outside the present sets (`prunedAcc`), runs
  Gale-Shapley on these pairs, and keeps the agents that are matched (`fragStep`); the
  rounds go on until nothing changes (`maxFragAvoiding`: the number of agents is
  enough rounds). The Boolean is `true` when, for some `fStar`, a firm of the result
  has different partners in the firm-optimal and in the worker-optimal matching.
- `hasNontrivialFragment_iff_algo`: for each such market,
  `HasNontrivialFragment G c p ↔ hasNontrivialFragmentBool hM p = true`.
- Why it is right: `fragment_subset_maxFragAvoiding` (each fragment that avoids `fStar`
  is inside the result: the matching of the fragment is stable in the pruned graph,
  and Gale-Shapley matches each agent that some stable matching of that graph
  matches), `maxFragAvoiding_isFragment` (the result is a fragment when it has a firm:
  at a fixed point each agent of the sets is matched inside and likes its partner
  more than each agent outside), and `fixed_iff_extremal_eq` (a firm has the same
  partner in all stable matchings exactly when it has the same partner in the two
  extremal ones).

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the second paragraph). The structure statements are not results
  of this library.
- **The running time is NOT in Lean.** In Lean: the Boolean is a computable function
  (Lean runs it by `#eval`), with no search over subsets and none over all stable
  matchings, and the number of rounds is at most the number of agents. By a hand
  count the number of rank comparisons is polynomial in the number of agents.
- **The link to the dynamics is NOT in these four files.** (Added later on 2026-12-10: it is
  proved again in `FragmentDyn.lean`, the section above.) It is Theorem 1 of Rudov. COMPUTED: on
  3,150 different markets with 2 to 5 firms (the supervisor) and on 2,016 with 2 to 4
  firms (the audit), "each unstable matching reaches each stable matching by
  blocking-pair moves" holds exactly when the Boolean is `false`.
- Complete lists and as many firms as workers only. For lists that are not complete
  this library has the locked sets of `K1ShortPath.lean` (ONE given start and ONE
  given target): another statement.
- The two extremal matchings are not enough: a test that looks only at the closed
  sets of the firm-optimal and of the worker-optimal matching gives a wrong answer
  on 1 of 2,500 markets of the audit; the audit has a market with 4 firms and 3 stable
  matchings in which only the middle one has a non-trivial closed set (COMPUTED).
- How often: 569 of 6,000 different random markets with 2 to 5 firms of the
  supervisor's test have a non-trivial fragment (COMPUTED; mostly 3 to 5 firms).
- No theorem of the four files is private: most of the 50 public theorems are helper
  statements, and the names are directly in `Roommates.Convergence` (code, not changed).
- What was read: by the record of its session the audit opened each of the 1,329 lines
  that it judged. The Lean kernel checks each proof.

**Ordinary blocking pairs (`k = 1`), bipartite graphs of maximum degree 3: "is this GIVEN stable matching reached" as a reduction from 3-SAT (`K1TargetDeg3.lean` and three files with its parts, added on 2026-12-10).**
First what is known. With no bound on the degree the question is NP-hard: Hoefer and
Wagner (arXiv:1409.4304, Theorem 3 of Section 2.2, case 5, with the proof in appendix
A.5; stated there as NP-complete), proved again in `K1CompleteTargetRed.lean` (a section
below). In that instance a clause agent has 5 neighbours, and the agent of a literal
has 2 neighbours and one more for each clause of the literal. When EACH agent of ONE
side has degree at most 2, `K1ShortPath.lean` (the next section) has an equivalence
with "no locked set". These four files: a reduction in which EACH agent, on both
sides, has degree at most 3.

**PARTLY KNOWN.** The four agents of a variable (start "crossed", target "parallel"; the
first move of a variable fixes one of its two literals) are those of the known
instance. The clause gadget on six agents is the design that the audit of
`K1ShortPath.lean` tested on 6 formulas. Added here: a chain of "splitters" of two
agents for the places of a literal, in place of the edges from the agent of a literal
to each of its clauses, and the Lean proof. The search of the audit of these files (30
minutes, 54 queries, 8 texts opened) found no earlier statement with a bound on the
degree. The four files import `Defs.lean`, `Complexity/NPComplete.lean`,
`ReachTargetIndep2kCore.lean` and Mathlib.

```lean
namespace Roommates.Convergence.K1TargetDeg3

-- `Formula`, `Formula.Satisfiable` are in `Complexity/NPComplete.lean`; `KReachable`, `IsKStable`,
-- `IsAcceptable` are in `Defs.lean`; `firstOcc`, `nextInChain`, `next3`, `prev3` (the places of a
-- literal, in a chain) are in the public `ReachTargetIndep2kCore.lean`.
-- The agents: `dVar v pol isW` (variable `v`, literal `pol`: `u` for `isW = false`, `w` for `true`),
-- `dSp c j isOne` (the splitter of place `j` of clause `c`: `sp0`, `sp1`), `dCl c j isB` (the six
-- agents `a`, `b` of clause `c`).
abbrev Deg3V (φ : Formula) :=
  (Fin φ.numVars × Bool × Bool) ⊕
  ((Fin φ.clauses.length × Fin 3) × Bool) ⊕
  ((Fin φ.clauses.length × Fin 3) × Bool)

-- The strict list of each agent (the graph is "membership in the list"):
def deg3Pref (φ : Formula) : Deg3V φ → List (Deg3V φ)
  | .inl (v, pol, false) => [dVar v pol true, dVar v (!pol) true]
  | .inl (v, pol, true) =>
      match firstOcc φ v pol with
      | some (c, j) => [dVar v pol false, dVar v (!pol) false, dSp c j false]
      | none => [dVar v pol false, dVar v (!pol) false]
  | .inr (.inl ((c, j), false)) => [dSpIn φ c j, dSp c j true]
  | .inr (.inl ((c, j), true)) =>
      match nextInChain φ (c, j) with
      | some (c', j') => [dSp c j false, dCl c j false, dSp c' j' false]
      | none => [dSp c j false, dCl c j false]
  | .inr (.inr ((c, j), false)) => [dSp c j true, dCl c j true, dCl c (next3 j) true]
  | .inr (.inr ((c, j), true)) => [dCl c (prev3 j) false, dCl c j false]

theorem card_Deg3V_eq (φ : Formula) :
    Fintype.card (Deg3V φ) = 4 * φ.numVars + 12 * φ.clauses.length

theorem deg3Graph_color_ne (φ : Formula) {x y : Deg3V φ} (h : (deg3Graph φ).Adj x y) :
    deg3Color x ≠ deg3Color y

theorem deg3Graph_degree_le (φ : Formula) (x : Deg3V φ) : (deg3Graph φ).degree x ≤ 3

theorem deg3Target_isKStable (φ : Formula) :
    IsKStable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Target φ)

theorem deg3_reach_iff (φ : Formula) :
    KReachable (deg3Graph φ) (deg3Profile φ).rank 1 (deg3Start φ) (deg3Target φ) ↔
      φ.Satisfiable

theorem exists_bipartite_deg3_k1_reach_target_iff_3sat (φ : Formula) :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (col : V → Bool) (p : GraphProfile G) (μ₀ μ : Matching V),
      Fintype.card V = 4 * φ.numVars + 12 * φ.clauses.length ∧
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ v, G.degree v ≤ 3) ∧
      IsAcceptable G μ₀ ∧
      (∀ v, μ₀.val v ≠ v) ∧
      IsAcceptable G μ ∧
      (∀ v, μ.val v ≠ v) ∧
      IsKStable G p.rank 1 μ ∧
      (KReachable G p.rank 1 μ₀ μ ↔ φ.Satisfiable)
```

In words:

- The instance of a formula with `m` clauses: for each variable four agents (`u`, `w` for
  each of its two literals); for each place `(c, j)` of a literal in a clause a
  "splitter" of two agents `sp0`, `sp1`; for each clause six agents `a(c, 0..2)`,
  `b(c, 0..2)` on a cycle. `4 numVars + 12 m` agents (`card_Deg3V_eq`); each list has at
  most 3 entries (`deg3Graph_degree_le`); the colour `deg3Color` (`u`, `sp0`, `a`: `false`;
  `w`, `sp1`, `b`: `true`) is a 2-colouring (`deg3Graph_color_ne`).
- The places of a literal form a chain: the agent `w` of the literal has, after its two
  `u`, the `sp0` of the first place; the `sp1` of a place has, after its own `sp0` and the
  clause agent `a` of the place, the `sp0` of the next place.
- Start `deg3Start`: the pairs `u(v, pol)`–`w(v, not pol)`, each pair `sp0`–`sp1`, each pair
  `a(c, j)`–`b(c, j)`. Target `deg3Target`: the pairs `u(v, pol)`–`w(v, pol)`, the SAME
  splitter pairs, and the pairs `a(c, j)`–`b(c, j + 1)`. Both are perfect
  (`deg3Start_perfect`, `deg3Target_perfect`). The target has no blocking pair, for each
  formula (`deg3Target_isKStable`: each agent of colour `true` has its first choice).
- `deg3_reach_iff`: the target is reached from the start by blocking-pair moves exactly
  when the formula is satisfiable. `exists_bipartite_deg3_k1_reach_target_iff_3sat` is
  the same with each property of the instance in one statement.
- The proof. "Reached ⇒ satisfiable" (`deg3_sound`): the first move of a variable makes
  a pair `u(v, b)`–`w(v, b)` in which each has its first choice, so the pair stays; for
  the other literal of `v` the agent `w` then never meets its first splitter
  (`exists_varLockedOn`); along the chain of such a literal each splitter pair stays
  (`sp_frozen_of_varLocked`); a clause with three such places keeps its start pairs
  (`clause_frozen_of_all_sp_frozen`), which are not the pairs of the target. So each
  clause has a place on a literal that was freed: an assignment. "Satisfiable ⇒
  reached" (`deg3_complete`): variable by variable, a signal goes down the chain of the
  true literal, and on the way back each splitter returns to its start pair; at one
  place of each clause (chosen once) the clause is turned by three moves.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the second paragraph).
- "NP-hard" needs facts that are NOT in Lean: 3-SAT is NP-hard; the instance is
  computed from the formula in polynomial time (it has `4 numVars + 12 m` agents and
  lists of length at most 3; each definition is a plain function of the formula, with
  no use of satisfiability). NOT "NP-complete": no bound on the least number of moves
  is in Lean for these graphs, so "in NP" stays open.
- Degree 2 against degree 3. By `K1ShortPath.lean`, when one side has degree at most 2,
  "reached" is the same as "no locked set". IF P ≠ NP, and IF that condition has a
  polynomial test (one was computed; it is NOT in Lean), a family of instances on which
  the question is NP-hard needs agents of degree at least 3 on both sides. The
  instances of these files have exactly `3 m` agents of degree 3 of each colour
  (COMPUTED by the audit and by the supervisor, on each formula of their tests).
- In this instance each of the 8 kinds of edge at an agent of degree 3 is needed:
  without it a check fails (COMPUTED by the audit). This says nothing on other
  instances.
- No locked set exists in the instances that the audit tested for it (4 formulas that
  are not satisfiable, 2 that are): the reason for "not reached" is not a locked set
  (COMPUTED).
- ONE given target, `k = 1`, strict lists that are not complete.
- The sequence of moves of the proof has at most `2 numVars + 10 m` moves by a hand
  count (NOT in Lean; in the supervisor's searches the least number of moves is never
  more).
- The audit names NP-hardness results with short lists for OTHER processes (agents that
  arrive one by one: a paper of C. Cheng; "divorce" operations: a paper of J. Chen,
  arXiv:1906.12274). The supervisor did not open these two texts; by the audit's
  account they are not about sequences of blocking pairs from a given start.
- 55 helper statements of the two proof files are written with the word `lemma` and are
  public (code, not changed). They are not in the count of public theorems;
  `Convergence/Audit.lean` prints the axioms of the 23 theorems, which use them.
- What was read: by the record of its session the audit opened each of the 1,769 lines
  that it judged. The Lean kernel checks each proof.

**Ordinary blocking pairs (`k = 1`): a normal form for sequences of moves; and, when ONE side has degree at most 2, an equivalence for "is this GIVEN stable matching reached" with a quadratic bound (`K1ShortPath.lean` and three files with its parts, added on 2026-12-10).**
First what is known. For general strict lists the question is NP-hard (the section above),
and this project knows no polynomial bound on the least number of moves to a reached
stable matching. For complete lists and two sides of the same size, K. Rudov, "Fragile
stable matchings" (arXiv:2403.12183), defines a "fragment" (Section 3.1) and proves
(Lemma 1) that each stable matching maps the firms of a fragment onto its workers, and
(Theorem 1) that EACH unstable matching reaches EACH stable matching exactly when no
non-trivial fragment exists (the supervisor read these three places in the paper). The
"locked set" of these files is that notion for incomplete lists and ONE given target;
`bijective_target_on_locked` corresponds to his Lemma 1 and `not_isLocked_of_kReachable`
("reached ⇒ no locked set") to the necessity direction of his Theorem 1. So that part is
PARTLY KNOWN. What the audit's search (25 minutes, 45 queries) did not find earlier: the
other direction on a class ("no locked set ⇒ reached", when one side has degree at most
2), a polynomial bound on that class, and the normal form. The four files import
`BipartiteK1TargetCore.lean` and Mathlib.

```lean
namespace Roommates.Convergence.K1ShortPath

-- `KReachable`, `IsKStable`, `IsAcceptable`, `IsKBlockingPair` are in `Defs.lean`; `KReachableIn` (a
-- sequence of exactly `h` moves), `IsSubmatching` and `blockingMove` are in the public
-- `BipartiteK1TargetCore.lean`; `ReachableInStep R h M M'`: `h` steps of the relation `R`.
-- The normal form (each finite graph):
def NonTwoSingleStep (G : SimpleGraph α) (rank : α → α → ℕ) (M M' : Matching α) : Prop :=
  IsAcceptable G M ∧ ∃ (i j : α) (hb : IsKBlockingPair G rank 1 M i j),
    (M.val i ≠ i ∨ M.val j ≠ j) ∧ M' = blockingMove M (G.ne_of_adj hb.1) hb.2.1

def TwoSingleStep (G : SimpleGraph α) (rank : α → α → ℕ) (M M' : Matching α) : Prop :=
  IsAcceptable G M ∧ ∃ (i j : α) (hb : IsKBlockingPair G rank 1 M i j),
    (M.val i = i ∧ M.val j = j) ∧ M' = blockingMove M (G.ne_of_adj hb.1) hb.2.1

theorem k1_normal_form {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {L : ℕ} {μ₀ μ : Matching α}
    (hreach : KReachableIn G p.rank 1 L μ₀ μ) :
    ∃ (S : Matching α) (h₁ h₂ : ℕ),
      IsAcceptable G S ∧ IsSubmatching S μ ∧ h₁ + h₂ ≤ L ∧
      ReachableInStep (NonTwoSingleStep G p.rank) h₁ μ₀ S ∧
      ReachableInStep (TwoSingleStep G p.rank) h₂ S μ

-- The class (`c` a 2-colouring; `nL c` the number of agents of colour `true`):
def IsLocked (G : SimpleGraph α) [DecidableRel G.Adj] (c : α → Bool) (p : GraphProfile G)
    (M μ : Matching α) (W : Finset α) : Prop :=
  (∀ w ∈ W, c w = false ∧ M.val w ≠ w) ∧
  (∃ w ∈ W, M.val w ≠ μ.val w) ∧
  (∀ w ∈ W, ∀ u, G.Adj w u → p.rank w u < p.rank w (M.val w) → M.val u ≠ u ∧ M.val u ∈ W) ∧
  (∀ w ∈ W, ∀ w', G.Adj (M.val w) w' → p.rank (M.val w) w' < p.rank (M.val w) w →
      w' ∈ W ∧ p.rank w' (M.val w') < p.rank w' (M.val w))

theorem not_isLocked_of_kReachable {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {p : GraphProfile G} {M μ : Matching α}
    (hreach : KReachable G p.rank 1 M μ) :
    ∀ W : Finset α, ¬ IsLocked G c p M μ W

theorem kReachable_iff_no_locked_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ) :
    KReachable G p.rank 1 μ₀ μ ↔ ∀ W : Finset α, ¬ IsLocked G c p μ₀ μ W

theorem kReachable_short_of_degL_le_two {G : SimpleGraph α} [DecidableRel G.Adj]
    {c : α → Bool} (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hdegL : ∀ u, c u = true → G.degree u ≤ 2)
    {p : GraphProfile G} {μ₀ μ : Matching α}
    (hμ₀ : IsAcceptable G μ₀) (hstab : IsKStable G p.rank 1 μ)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ h : ℕ, h ≤ 2 * nL c * nL c + 3 * nL c + Fintype.card α / 2 ∧
      KReachableIn G p.rank 1 h μ₀ μ
```

In words:

- `k1_normal_form` (each finite graph, bipartite or not; the target is any acceptable
  matching): from a sequence of `L` moves from `μ₀` to `μ` one gets a matching `S` that is a
  part of `μ` (each pair of `S` is a pair of `μ`) and `h₁ + h₂ ≤ L`, with `h₁` moves from `μ₀`
  to `S` in each of which at least one agent of the pair has a partner, and then `h₂`
  moves of two single agents from `S` to `μ` (they make the pairs of `μ` that `S` does not
  have). It is not a bound on `L`. For `k = 2` the second phase fails already on a graph
  with one edge (COMPUTED by the audit).
- `IsLocked G c p M μ W`: `W` is a set of agents of colour `false`, each with a partner in
  `M`; `M` and `μ` differ on an agent of `W`; each neighbour that an agent of `W` prefers to
  its partner is matched to an agent of `W`; and the partner of an agent `w` of `W`
  prefers to `w` only agents `w'` of `W` that like their own partner better. In words: no
  blocking pair can ever open the pairs of `W`, and they are not the pairs of the target.
- `not_isLocked_of_kReachable` (a 2-coloured graph, NO degree bound, any target): when `μ`
  is reached from `M`, no set is locked.
- `kReachable_iff_no_locked_of_degL_le_two`: when EACH agent of colour `true` has degree at
  most 2 (the agents of the other colour: any degree; the sides may have different
  sizes), for an acceptable start and a 1-stable target: reached exactly when no set is
  locked.
- `kReachable_short_of_degL_le_two`: then a sequence of at most `2 nL² + 3 nL + n / 2` moves
  exists (`nL` the number of agents of colour `true`, `n` the number of agents);
  `kReachable_quadratic_of_degL_le_two` is the form with `2 n² + 4 n` and an explicit
  sequence.
- The proof of the class statement: a potential (`pot`: the number of matched agents of
  colour `true`, with weight `2 nL + 1`, plus the sum of the ranks on the other side);
  with no locked set a move that makes it smaller and keeps "no locked set" exists
  (`exists_safe_mono_step_of_not_noBWCycle`), until the public `acyclic_unraveling` of
  `BipartiteK1Target.lean` applies.

With a fact that is NOT in Lean (the audit's test, equal to the search over all subsets
on each of its 1,036,835 pairs: clauses 1, 3 and 4 of `IsLocked` do not use `μ` and are kept
by unions, so there is a largest set with them, found by taking agents away one by one;
a locked set exists exactly when `M` and `μ` differ on that set), the question "is this
given stable matching reached" is decided in polynomial time on this class.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the first paragraph): the locked sets and the direction "reached ⇒ no
  locked set" follow Rudov's paper.
- A CLASS, not the general question. "In NP" for general strict lists stays open. In
  the known NP-hard instance (`K1CompleteTargetRed.lean`) both sides have agents of
  degree above 2.
- The class has content: in the audit's 25,000 random instances 3,741 of 1,031,092 pairs
  (start, stable target) are not reached, 2,759 of them from a start that is not stable;
  the smallest instance with a locked set has two agents on each side (COMPUTED).
- The degree bound is needed for the equivalence: with degree at most 3 on that side,
  pairs that are not reached and have no locked set exist (COMPUTED: the audit, 20 pairs
  in 2,500 random instances, the smallest with 6 agents; the supervisor, 52 pairs in
  2,000).
- The bound is probably far from the least number of moves: the largest that the audit
  saw is 8 moves, where the bound is 70; the audit has a hand argument for a linear
  bound (NOT in Lean).
- Open: one side of degree at most 3. The audit has a design for a reduction from 3-SAT
  there (the known reduction with another clause gadget), tested on 6 formulas: NOT in
  Lean, not judged by a second reader. (Added later on 2026-12-10: `K1TargetDeg3.lean`, the
  section above, has a reduction in Lean with degree at most 3 on BOTH sides; it uses
  that clause gadget.)
- The equivalence is for stable targets; the normal form is for any target.
- No theorem of the four files is private: most of the 38 public theorems are helper
  lemmas (code, not changed).
- What was read: by the record of its session the audit opened each of the 2,100 lines
  that it judged. The Lean kernel checks each proof.

**Ordinary blocking pairs (`k = 1`): on each graph with a stable matching, SOME stable matching is reached by at most `n` moves (`NearestStable.lean`, added on 2026-12-10).**
First what is known. The statement "if a stable matching exists, some stable matching is
reached from each matching" (graphs with odd cycles, strict lists) is the theorem of E.
Diamantoudi, E. Miyagawa and L. Xue ("Random paths to stability in the roommate problem",
Games and Economic Behavior 48, 2004, Theorem 1). Its proof fixes a stable matching and
raises the number of pairs (with singletons) that the matching has in common with it by
at least 1 with 1, 2 or 3 moves, so a number of moves LINEAR in `n` follows by counting:
at most `3n`, and `3n / 2` when the stable matching is perfect. The paper states no number
(the audit of this file and the supervisor read the steps of the proof). The numbers
that papers state are larger: `2nm` best responses in a two-sided market with `n` women
and `m` men (Ackermann, Goldberg, Mirrokni, Röglin and Vöcking, SIAM J. Comput. 40, 2011,
Theorem 4), and `mn` blocking pairs for a roommates instance with a stable matching (Biró
and Norman, Int. J. Game Theory 42, 2013, Corollary 1; by the audit's reading `m` is the
number of edges and `n` the number of agents); the supervisor read these two statements.
**So the statement is known, and the linear growth
is in the known proof. The file is a Lean proof of that theorem with the number `n`.**
It imports `Defs.lean`, `BipartiteShort.lean` and Mathlib only.

```lean
namespace Roommates.Convergence.NearestStable

theorem k1Stable_reached_linear (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μStar μ₀ : Matching α}
    (hstabS : IsKStable G p.rank 1 μStar) (hacc₀ : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G p.rank 1 (σ (Fin.last h))

theorem k1Stable_reached_linear_of_isBipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (p : GraphProfile G)
    {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    ∃ (h : ℕ) (σ : Fin (h + 1) → Matching α),
      h ≤ Fintype.card α ∧ IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧
      IsKStable G p.rank 1 (σ (Fin.last h))
```

In words:

- `k1Stable_reached_linear`: a graph, a strict profile, a 1-stable matching `μStar` (so one
  exists) and an acceptable start `μ₀`: a sequence of at most `n` moves from `μ₀` to a
  1-stable matching (not to `μStar` itself). `k1Stable_reached_linear_of_strict` is the same
  for a rank function with two hypotheses (each neighbour is better than "single"; no two
  neighbours of an agent have the same rank).
- On a graph with a 2-colouring no hypothesis is needed: a stable matching exists by
  `BipartiteShort.lean` (`k1Stable_reached_linear_of_isBipartite`,
  `k1Stable_reached_linear_of_two_coloring`). For `k = 1` this is `n` in place of the `n² / 2`
  of that file, which is for each `k` and each rank function.
- The proof. For the fixed `μStar`, count the agents that have their partner of `μStar`.
  From each acceptable matching that is not stable, 1, 2 or 4 moves raise that count by
  at least the number of moves. By the audit it follows the 2004 proof in part (the
  same two sets of agents and the bijection between them); the count of agents in place
  of pairs and one case with 4 moves in place of 3 give the constant 1.

What this is, and what it is not (the judgments of the audit of this file, and what the
supervisor checked):

- **A known theorem with a smaller constant**, not a statement of a kind that was not
  there (the first paragraph). The audit's search for a STATED linear number of moves
  (30 minutes, 32 queries, 16 texts opened) found none.
- `k = 1` only. For `k ≥ 2` on a graph with odd cycles the shortest sequence to a `k`-stable
  matching can be exponentially long (`ShortestPathExpAny.lean`).
- SOME stable matching, not a given one. To decide if a GIVEN stable matching is reached
  is NP-hard for `k = 1` (see `BipartiteK1Target.lean`, below), and it is open whether each
  reached stable matching is reached by a polynomial number of moves.
- `n` is an upper bound and is not claimed best possible. In complete searches of the
  audit and of the supervisor (all matchings of each instance as starts) the largest
  least number of moves is 3, 3, 4, 4, 6, 6, 7 for `n = 4, …, 10`. The audit has an instance
  with 4 vertices that needs 3 moves, so disjoint copies of it need `3n / 4` (COMPUTED for
  the instance): the best constant is between `3/4` and 1.
- Strict lists are needed: with a tie among neighbours the audit has an instance with 5
  vertices where a start reaches no stable matching.
- What was read: by the record of its session the audit opened each of the 1,029 lines.
  The Lean kernel checks each proof.

**Ordinary blocking pairs (`k = 1`): reaching a GIVEN stable matching from a part of a stable matching (`BipartiteK1Target.lean` and two files with its parts, added on 2026-12-10).**
For `k = 1` only. The first two theorems are for each graph (no 2-colouring); the name of
the files comes from the last theorems.

```lean
namespace Roommates.Convergence.BipartiteK1Target

-- `IsSubmatching`, `missingVerts`, `dEdgeStep` and `dReach` are defined in `BipartiteK1TargetCore.lean`,
-- `NoLockedFragment` in `BipartiteK1Target.lean` (in words below).
theorem kReachable_iff_dReach_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁) :
    KReachable G p.rank 1 μ₀ μ ↔
      ∀ x, μ₁.val x ≠ x → μ₁.val x ≠ μ.val x → dReach G p μ₁ (missingVerts μ₁ μ₀) x

theorem kReachable_short_of_submatching_kStable
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    {μ₀ μ₁ μ : Matching α}
    (hstab₁ : IsKStable G p.rank 1 μ₁) (hstab : IsKStable G p.rank 1 μ)
    (hsub : IsSubmatching μ₀ μ₁)
    (hreach : KReachable G p.rank 1 μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α),
      h' ≤ Fintype.card α ^ 2 / 4 + Fintype.card α ∧
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ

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
      IsKDynamics G p.rank 1 σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ
```

In words:

- `IsSubmatching μ₀ μ₁`: each pair of `μ₀` is a pair of `μ₁` (so `μ₀` is `μ₁` with some pairs
  taken away; the empty matching and `μ₁` are two cases). `missingVerts μ₁ μ₀`: the agents
  that have a partner in `μ₁` and are single in `μ₀`.
- `dEdgeStep G p μ₁ a b` (a digraph on the agents that have a partner in `μ₁`): `b` is not
  `a` and not the partner of `a`, and an agent of the pair of `b` is adjacent to an agent
  of the pair of `a` and likes it more than its own partner in `μ₁`. `dReach G p μ₁ A x`:
  `x` is reached from an agent of `A` along this digraph (in zero or more steps).
- `kReachable_iff_dReach_of_submatching_kStable`: for 1-stable `μ₁` and `μ` and a start `μ₀`
  that is a part of `μ₁`: `μ` is reached from `μ₀` by blocking pairs exactly when each agent
  whose partner in `μ₁` is not its partner in `μ` is reached, in the digraph, from the
  agents that `μ₀` leaves single. (The condition is a search in a digraph.)
- `kReachable_short_of_submatching_kStable`: when `μ` is reached, some sequence has at most
  `n² / 4 + n` moves.
- `NoLockedFragment G p μ₁ μ`: EACH agent with a partner in `μ₁` reaches, in the digraph,
  each agent whose partner in `μ₁` is not its partner in `μ`.
  `kReachable_short_of_bipartite_perfect_no_fragment` and
  `exists_short_of_unstable_bipartite_perfect_no_fragment`: on a graph with a 2-colouring,
  when EACH 1-stable matching has no single agent and has `NoLockedFragment` for the target
  `μ`, each acceptable matching that is not 1-stable reaches `μ` by at most `3n² / 4 + n`
  moves. `kReachable_short_of_complete_bipartite_no_fragment`: the same on a complete
  bipartite graph with two sides of equal size (there each 1-stable matching has no
  single agent).
- The proof: the agents that are not reached keep their partners in each move (the "only
  if" half). For the other half, single agents are moved along the digraph until no
  cycle of a certain kind is left between the matching and `μ`; then at most `n / 2` moves
  that each make a pair of `μ` reach `μ`. The bipartite statements use
  `BipartiteShort.lean` to reach some 1-stable `μ₁`; the matching one move before it is `μ₁`
  without one pair.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor read):

- **Partly known.** The digraph is the "jealousy graph" of M. Hoffman, D. Moeller and
  R. Paturi, "Jealousy graphs: structure and complexity of decentralized stable matching",
  WINE 2013 (Definition 10: its vertices are the pairs of a stable matching of a two-sided
  market), and the "only if" half rests on the fact of their Lemma 16 (an agent of a
  strongly connected part of that graph prefers its stable partner to each agent outside
  the downset of the part).
  For the bipartite statements the closest text is K. Rudov, "Fragile stable matchings"
  (arXiv:2403.12183), Theorem 1: each unstable matching reaches each stable matching
  exactly when there is no non-trivial fragment; that statement has no bound on the
  number of moves. No earlier statement found, in the audit's search, of the equivalence
  for starts that are a part of a stable matching on all graphs, or of the two bounds.
  The relation of `NoLockedFragment` to the fragments of Rudov's paper is not proved in
  Lean.
- **Not the open question.** The question "for `k = 1`, is EACH reached stable matching
  reached by a polynomial number of moves from EACH start" stays open (for bipartite
  graphs too). A start that is a part of a stable matching is a special start: in the
  audit's instances such matchings are 61.71% of the acceptable matchings at `n = 4` and
  3.09% at `n = 10` (complete bipartite graphs).
- For a start that is not of this kind the equivalence can fail in each direction (the
  audit has instances). It is known to be NP-hard to decide if a given stable matching is
  reached from a given matching (Hoefer and Wagner, arXiv:1409.4304, Theorem 2.3, for
  two-sided markets with strict preferences).
- The bipartite statements have strong hypotheses (EACH stable matching with no single
  agent; `NoLockedFragment` for EACH stable matching). With ONE stable matching they say
  less than `BipartiteShort.lean` (the bound `3n² / 4 + n` is above `n² / 2`). They are a
  short step from the first two theorems and `BipartiteShort.lean`.
- Only upper bounds, not claimed best possible: in the searches the largest least number
  of moves from a part of a stable matching is 10 (at `n = 10`, where the bound is 35).
- For `k ≥ 2` a given reached `k`-stable matching can be exponentially far, also on a
  bipartite graph (`ShortestPathExpBip.lean`).
- No statement on the complexity of a decision problem.
- 5 of the 27 public theorems are used in their own file only (code, not changed).

**Theorem 4 (`NonMonotone.lean`).** Strong convergence is monotone in `k`. Weak convergence
is not: a larger `k` can remove the moves that leave a cycle.

```lean
theorem exists_nonmonotone_weakConverges :
    ∃ p : GraphProfile (⊤ : SimpleGraph (Fin 6)),
      WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 1 ∧
      ¬ WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 2 ∧
      WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 3

theorem exists_nonmonotone_weakConvergesFromEmpty :
    ∃ p : GraphProfile (⊤ : SimpleGraph (Fin 8)),
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 1 ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 2 ∧
      (∃ μ : Matching (Fin 8), IsKStable (⊤ : SimpleGraph (Fin 8)) p.rank 3 μ) ∧
      ¬ WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 3 ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 4
```

The two profiles are explicit. The proofs use kernel `decide` on the matchings of `K_6` and
`K_8` (no `native_decide`).

**Theorem 5 (`SingleInstance.lean`).** One instance: a graph, a strict profile `p`, and one
threshold `k v ≥ 1` for each agent. An edge `{u, v}` is *active* when each end ranks the other
at least its threshold above the single state (`rank u v + k u ≤ deg u + 1`, and the same for
`v`). There is a *jump* from an active edge `{x, y₁}` to an active edge `{x, y₂}` when `x`
gains at least `k x` positions by the change (`rank x y₂ + k x ≤ rank x y₁`). The instance
converges exactly when the jump relation has no directed cycle. The same condition decides
convergence from the empty matching, so the two notions agree for each instance.

```lean
theorem vecStrongConverges_iff_activeJumpAcyclic {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    VecStrongConverges G p.rank k ↔ ActiveJumpAcyclic G p.rank k

theorem vecStrongConverges_iff_vecStrongConvergesFromEmpty {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    VecStrongConverges G p.rank k ↔ VecStrongConvergesFromEmpty G p.rank k

theorem checkStrongConverges_iff_vecStrongConverges {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v) :
    checkStrongConverges G p.rank k = true ↔ VecStrongConverges G p.rank k
```

Three cautions. (1) This statement is stronger than Theorem 1: the second audit showed that
Theorem 1 follows from it in a few lines. `StrongChar.lean` keeps its own proof. (2)
`checkStrongConverges` is a Boolean function with a Lean proof that it is correct. As written
it is a recursion with no memory and is not efficient (the audit counted `2^(n-1) + n(n-1)/2`
calls on a star with `n` vertices). That a cycle test on the jump relation takes polynomial
time is a remark; it is not a Lean statement. (3) The hypothesis `1 ≤ k v` is necessary, and
the statement is for strict profiles of the graph (the single state has rank `deg + 1`); the
audit has small examples where the equivalence fails without these.

**The number of moves (`AcyclicHighDegLength.lean`, `ExponentialLength.lean`).** Two facts on
the length of a dynamics. Neither is a new kind of result; the text says what was known.

On each graph of Theorem 1 the number of moves is polynomial, from each start matching:

```lean
theorem strongConvergesIn_of_highDeg_acyclic_sq {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hH : (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic) :
    StrongConvergesIn G p.rank k (Fintype.card α * Fintype.card α)

-- One threshold for each agent.
theorem vecStrongConvergesIn_of_highDeg_acyclic_edges {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : GraphProfile G) {k : α → ℕ} (hk : ∀ v, 1 ≤ k v)
    (hH : (G.induce {v : α | 2 * k v ≤ G.degree v}).IsAcyclic) :
    VecStrongConvergesIn G p.rank k
      ((Fintype.card α / 2) * (1 + 2 * G.edgeFinset.card))
```

This is close to the paper. When the high-degree vertices span a forest, the paper's proof of
its Theorem 1 (on the other vertices) and the claims in the proof of its Theorem 4 (on the
forest) give `n · |E|` and `2n²` moves in about 20 lines; the fourth audit wrote this argument
and tested it. The Lean proof has the constant 1 in `n²`. Theorem 2 and this statement do not
contain each other: Theorem 2 has the smaller bound `|A| · |B|` and each `rank` function, on
forests only. The forest value `⌊n²/4⌋` does not hold on the larger class: the audit computed
a family with more moves (a ratio toward `2/7`), and `Ω(n³)` moves with thresholds for each
agent. These two lower bounds are computed; they are not in Lean.

One convergent instance can need exponentially many moves (this is on the LONGEST
sequence; for instances where each sequence to a `k`-stable matching is long see
`ShortestPathExp.lean`, below):

```lean
theorem exists_exp_dynamics_bipartite_ladder (m : ℕ) :
    (∀ u v, (ladderGraph m).Adj u v → ladderColor u.val ≠ ladderColor v.val) ∧
    ActiveJumpAcyclic (ladderGraph m) (ladderProfile m).rank (fun _ => 1) ∧
    StrongConverges (ladderGraph m) (ladderProfile m).rank 1 ∧
    ∃ σ : Fin (2 ^ (m + 2) - 3 + 1) → Matching (Fin (2 * m + 2)),
      IsKDynamics (ladderGraph m) (ladderProfile m).rank 1 σ ∧
      σ 0 = emptyMatching (Fin (2 * m + 2))

theorem ladderGraph_degree_le_four (m : ℕ) (v : Fin (2 * m + 2)) :
    (ladderGraph m).degree v ≤ 4
```

In words: a bipartite graph with `2m + 2` vertices and maximum degree at most 4, with
preferences from one ranking of the edges; the instance converges; a dynamics from the empty
matching with `2^(m+2) - 3` moves exists. The number is a lower bound on the longest
dynamics, not its exact value. `exists_exp_dynamics_for_any_k` gives the same number of moves
for each `k ≥ 1` on a graph with at most `(2m + 2)(1 + 4(k - 1))` vertices (leaves added to
each vertex). **For `k = 1` this is known:** Mathieu (SSS 2007, Theorem 4) has `Ω(μ^N)` moves
with `μ ≈ 1.68` for preferences from one ranking on a complete graph, and the bipartite case
with maximum degree 4 is a short corollary of Hoefer (ICALP 2011; Inf. Comput. 222 (2013),
Theorem 2), on `3b + 2` vertices. What this file adds: `2m + 2` vertices for that case, the
Lean proof, and each `k ≥ 2` (no earlier result found for `k ≥ 2`; the step from `k = 1` is
elementary).

**Theorem 1 from Theorem 5 (`StrongCharFromSingle.lean`).** The three statements of Theorem 1
(one threshold for each agent; from the empty matching; one `k`), proved from Theorem 5 with no
import of `StrongChar.lean`. The fifth audit compared the statements with those of
`StrongChar.lean`: the same. About 50 of the 483 lines are the deduction; most of the other
lines convert between two forms of a cycle and build a profile.

```lean
theorem strongConvBound_iff_highDeg_acyclic_of_singleInstance
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : GraphProfile G, StrongConverges G p.rank k) ↔
      (G.induce {v : α | 2 * k ≤ G.degree v}).IsAcyclic
```

**A decision function for Theorem 5 (`PolyDecision.lean`).** For graphs on `Fin n`: a
computable Boolean function (no `Classical.choice` in it) that removes, round after round, each
active edge with no jump to an edge that is left. It answers `true` exactly when the instance
converges.

```lean
theorem decideStrongConvergesWithSteps_spec
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : GraphProfile G)
    {k : Fin n → ℕ} (hk : ∀ v, 1 ≤ k v) :
    let res := decideStrongConvergesWithSteps G p.rank k
    (res.1 = true ↔ VecStrongConverges G p.rank k) ∧
    res.2 ≤ 2 * n ^ 2 + (activeEdgeList G p.rank k).length ^ 3 ∧
    res.2 ≤ 2 * n ^ 2 + n ^ 6
```

What the second component is: a number that the function adds up itself, `2n²` plus the
square of the number of edges that are left in each round. It is an upper bound for the jump
tests of the function; it is not a count of all operations (list operations and calls of
`rank` are not in it). Lean has no cost model, so "the function runs in polynomial time" is a
remark and not a Lean statement. A graph on another finite type needs a computable numbering
of its vertices before the function can run. The older `checkStrongConverges` of
`SingleInstance.lean` is correct too, and is exponential as written.

**Weak convergence on general graphs (`WeakGeneral.lean`).** A sufficient condition and two
examples. The condition is not a characterization.

```lean
-- If the vertices of degree at least `k + 1` span a bipartite graph, each strict profile
-- converges weakly for `k`.
theorem weakConvBound_of_multiActive_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k)
    (hbip : (G.induce {v : α | k + 1 ≤ G.degree v}).IsBipartite) :
    WeakConvBound G k

-- The degree `k + 1` cannot be `k + 2`.
theorem sharpGraph_summary {k : ℕ} (hk : 2 ≤ k) :
    ((sharpGraph k).induce {v : SharpVert k | k + 2 ≤ (sharpGraph k).degree v}).IsBipartite ∧
    ((sharpGraph k).induce {v : SharpVert k | 2 * k ≤ (sharpGraph k).degree v}).IsBipartite ∧
    ¬ WeakEmptyConvBound (sharpGraph k) k ∧
    WeakConvBound (sharpGraph k) (k + 1)

-- Six vertices: a 2-stable matching always exists, and some profile has no path to one.
theorem sunTriangleGraph_thresholds :
    graphThreshold sunTriangleGraph = 2 ∧
    weakEmptyConvergenceThreshold sunTriangleGraph = 3 ∧
    weakConvergenceThreshold sunTriangleGraph = 3 ∧
    StrongChar.strongConvergenceThreshold sunTriangleGraph = 3
```

The first statement is a short corollary of Theorem 3: with strict lists a vertex of degree at
most `k` has at most one edge that can take part in a `k`-blocking move, so these edges form a
bipartite graph, and Theorem 3 applies to it. The sixth audit wrote this short proof in Lean.
The statement needs strict lists (the audit has an instance with one tie where it fails);
Theorem 3 does not. The condition is not necessary: on the graphs with at most 6 vertices the
audit counted 100 pairs `(G, k)` where each profile converges weakly and the condition fails.
The second statement shows only that `k + 1` cannot be `k + 2`. For the third: the audit
checked each graph with at most 5 vertices; 6 is the least number of vertices for "existence
threshold below the weak threshold from the empty matching" (`K_7` was the example of
`WeakThresholds.lean`).

**Weak convergence: a wider condition, an obstruction, an example (`WeakChar.lean`).** Three
results. The labels "Theorem 10, 11, 12" are those of the Lean file (they continue the labels
of `WeakGeneral.lean`). Together they are not a characterization for all graphs; for graphs
with each degree below `3k` the obstruction of Theorem 11 is exact (`WeakExact.lean`, below).

```lean
namespace Roommates.Convergence.WeakChar

def coreGraph (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : SimpleGraph α where
  Adj u v := G.Adj u v ∧
    ((2 * k ≤ G.degree u ∧ 2 * k ≤ G.degree v) ∨
     (3 * k ≤ G.degree u ∧ k + 1 ≤ G.degree v) ∨
     (3 * k ≤ G.degree v ∧ k + 1 ≤ G.degree u))
  -- (the proofs of `symm` and `loopless` are in the file)

theorem weakConvBound_of_coreGraph_bipartite {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hbip : (coreGraph G k).IsBipartite) :
    WeakConvBound G k

theorem not_weakConvBound_of_cutCover_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (v : Fin m → α) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, G.Adj (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hv_induced : ∀ i j : Fin m, G.Adj (v i) (v j) →
      j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
    (hv_heavy : ∀ i : Fin m, 2 * k ≤ G.degree (v i))
    (M : Matching α) (hM_acc : IsAcceptable G M) (hM_disj : ∀ i : Fin m, M.val (v i) = v i)
    (cutToC : α → α → Prop)
    (hcapC : ∀ i : Fin m,
      (open Classical in
        ((G.neighborFinset (v i)).filter fun w =>
          (∀ j : Fin m, v j ≠ w) ∧ M.val w = w ∧ k ≤ G.degree w ∧ cutToC (v i) w).card) ≤
      max (k - 1) (G.degree (v i) - 2 * k))
    (hcapR : ∀ w : α, (∀ j : Fin m, v j ≠ w) → M.val w = w → k ≤ G.degree w →
      (open Classical in
        ((G.neighborFinset w).filter fun u =>
          (∃ j : Fin m, v j = u) ∧ ¬ cutToC u w).card) ≤ k - 1) :
    ¬ WeakConvBound G k

theorem sep6Graph_thresholds :
    weakEmptyConvergenceThreshold sep6Graph = 2 ∧
    weakConvergenceThreshold sep6Graph = 3 ∧
    strongConvergenceThreshold sep6Graph = 3
```

Theorem 10 in words: take the edges of `G` between two vertices of degree at least `2k`, and
the edges between a vertex of degree at least `3k` and a vertex of degree at least `k + 1`. If
these edges form a bipartite graph, each strict profile converges weakly for `k`. The condition
of `WeakGeneral.lean` (the vertices of degree at least `k + 1` span a bipartite graph) is a
special case; the seventh audit gives a graph with 7 vertices where only the new condition
holds. The statement is for one threshold `k` for all agents. For `k = 1` the condition is "`G`
is bipartite" and the statement is the known one (Roth and Vande Vate 1990). The file has two
corollaries with simpler hypotheses (`weakConvBound_of_maxDegree_lt_three_mul_and_heavy_bipartite`,
`weakConvBound_of_heavy_bipartite_no_ultra_mid`).

Theorem 11 in words: `v` is an induced odd cycle of vertices of degree at least `2k`, and `M` is
an acceptable matching that does not touch the cycle. Look at the edges between the cycle and
the single vertices `w` outside it with `deg w ≥ k`. If these edges can be shared out so that
each cycle vertex `u` gets at most `max (k - 1) (deg u - 2k)` of them and each outside vertex
gets at most `k - 1`, then some strict profile has no sequence of `k`-blocking moves from `M` to
a `k`-stable matching. The file has the form with one threshold for each agent
(`exists_profile_not_reachable_stable_of_cutCover_oddCycle`) and the form for the empty
matching (`not_weakEmptyConvBound_of_cutCover_oddCycle`). This is a sufficient condition for NO
weak convergence. It is not necessary: `sharpGraph 2` above has no weak convergence, and its
vertices of degree at least 4 span a 4-cycle. For `k = 1` each odd cycle gives a profile with no
stable matching (Abeledo and Isaak 1991, by the audit's reading), with no condition on the
other edges.

Theorem 12: `sep6Graph` has 6 vertices, 11 edges and the degrees `[5, 4, 4, 3, 3, 3]`. For
`k = 2` each profile reaches a 2-stable matching from the empty matching, and some profile
does not reach one from the matching `{3, 4}`.

Computed by the seventh audit, not in Lean (its own programs on each graph with at most 6
vertices, `k = 1, 2, 3`; exhaustive over the strict profiles where the two theorems do not
decide): of the 624 pairs `(G, k)`, Theorem 10 or Theorem 11 decides 618. The other 6 are `k = 2` with `K_5` minus one edge and five graphs with
6 vertices; each of them converges weakly. No graph with at most 5 vertices has a
weak-from-empty threshold below its weak threshold, and `sep6Graph` is the only graph with 6
vertices that has one.

**Weak convergence, exact for degrees below `3k` (`WeakExact.lean`).** A *cut-cover odd
cycle* of `G` for `k` is what Theorem 11 needs: an induced odd cycle of vertices of degree at
least `2k`, an acceptable matching that does not touch it, and an assignment of the edges
between the cycle and the single vertices `w` outside it with `deg w ≥ k`, with at most
`max (k - 1) (deg u - 2k)` edges at each cycle vertex `u` and at most `k - 1` at each outside
vertex. Theorem 11 says: if one exists, some profile does not converge weakly.

```lean
namespace Roommates.Convergence.WeakExact

-- `VecCutCoverOddCycle G k` is the statement "the hypotheses of Theorem 11 hold for some
-- induced odd cycle, matching and assignment of the cut edges" (line 75 of the file).
def CutCoverOddCycle (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  VecCutCoverOddCycle G (fun _ => k)

theorem vecWeakConvBound_iff_not_vecCutCoverOddCycle_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hk : ∀ v, 1 ≤ k v) (hdeg : ∀ v, G.degree v < 3 * k v) :
    VecWeakConvBound G k ↔ ¬ VecCutCoverOddCycle G k

theorem weakConvBound_iff_not_cutCoverOddCycle_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v < 3 * k) :
    WeakConvBound G k ↔ ¬ CutCoverOddCycle G k

theorem sharpGraph_not_cutCoverOddCycle_and_not_weakConvBound {k : ℕ} (hk : 2 ≤ k) :
    (∀ v : SharpVert k, (sharpGraph k).degree v ≤ 3 * k) ∧
    ¬ CutCoverOddCycle (sharpGraph k) k ∧
    ¬ WeakConvBound (sharpGraph k) k ∧
    ¬ WeakEmptyConvBound (sharpGraph k) k

theorem weakConvBound_one_iff_isBipartite
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    WeakConvBound G 1 ↔ G.IsBipartite
```

Theorem 13 in words: when each vertex has degree below `3k`, each strict profile on `G`
converges weakly for `k` (from each acceptable matching) exactly when `G` has no cut-cover odd
cycle. The first statement is the same with one threshold `k v` for each agent. In both, the
hypothesis `1 ≤ k` follows from the degree hypothesis; it is kept for readability.

What is known and what is not:

- The direction "a cut-cover odd cycle gives a profile that does not converge" is Theorem 11.
  The other direction, for `k ≥ 2` and for one threshold for each agent, is the content of
  this file; it is about 1,400 lines.
- `k = 1` (the last statement, with no degree hypothesis: "exactly the bipartite graphs") is
  known (Roth and Vande Vate 1990; Abeledo and Isaak 1991), and here it is a short corollary of
  Theorem 3 and Theorem 11.
- `sharpGraph_not_cutCoverOddCycle_and_not_weakConvBound` (the degree bound cannot be `≤ 3k`)
  is a short corollary of `WeakGeneral.lean`.
- The theorem says nothing on a graph with one vertex of degree `3k` or more. There the
  condition is not exact (`sharpGraph k`), and no exact condition is known.
- The file also has `vecCutCoverOddCycle_of_oddCycle_cutCover`: an odd cycle that is not
  induced, with the same data, gives an induced one.
- A remark, not a Lean statement: a cut-cover odd cycle can be checked in polynomial time when
  it is given, so under the degree bound "each profile converges weakly" is a problem in coNP.

**The start from the empty matching, for degrees below `3k` (`WeakEmptyExact.lean`).**
`WeakEmptyConvBound G k` asks for a path of `k`-blocking moves to a `k`-stable matching from
the EMPTY matching only. Theorem 13 does not decide it: `sep6Graph` has a cut-cover odd cycle
and converges from the empty matching.

```lean
namespace Roommates.Convergence.WeakEmptyExact

-- `CutCoverHeavyM G k`: a cut-cover odd cycle in which each edge of the matching has an end of
-- degree at least `2k`. `CutCoverEmptyOddCycle G k`: one with the empty matching.
theorem weakEmptyConvBound_of_not_cutCoverHeavyM_of_deg_lt_three_mul
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k)
    (hncc : ¬ CutCoverHeavyM G k) :
    WeakEmptyConvBound G k

theorem weakEmptyConvBound_iff_not_cutCoverEmptyOddCycle_of_heavy_eq_oddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v < 3 * k)
    {m₀ : ℕ} (hm₀ : 3 ≤ m₀) (v₀ : Fin m₀ → α) (hv₀_inj : Function.Injective v₀)
    (hv₀_ind : ∀ i j : Fin m₀, G.Adj (v₀ i) (v₀ j) →
      j = ⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + m₀ - 1) % m₀, Nat.mod_lt _ (by omega)⟩)
    (hH_eq : ∀ u : α, 2 * k ≤ G.degree u ↔ ∃ i : Fin m₀, v₀ i = u) :
    WeakEmptyConvBound G k ↔ ¬ CutCoverEmptyOddCycle G k

theorem not_weakEmptyConvBound_of_cutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hcc : CutCoverEmptyOddCycle G k) : ¬ WeakEmptyConvBound G k
```

In words:

- Theorem 15 (the first statement): when each degree is below `3k` and no cut-cover odd cycle
  has a matching whose edges each touch a vertex of degree at least `2k`, each strict profile
  converges weakly from the empty matching. This is one direction only.
- Theorem 15b (the second statement): when also the vertices of degree at least `2k` are
  exactly the entries of a list in which only cyclic neighbours can be adjacent (an induced
  odd cycle is the main case), the exact condition is "no cut-cover odd cycle with the empty
  matching". `weakEmptyConvBound_sep6Graph_two'` proves the fact on `sep6Graph` again from it.
- The third statement is Theorem 11 for the empty matching.
- Both theorems have a form with one threshold for each agent.

Computed by the ninth audit, not in Lean: on each of the 840 connected graphs with at most 7
vertices and maximum degree at most 5, for `k = 2`, the condition of Theorem 15 is exact. The
worker's data has 11 graphs with 8 vertices where it is not (a cut-cover odd cycle of that
kind exists and each profile converges from the empty matching); the audit did not check
these 11. Theorem 15 decides 31 graphs with at most 7 vertices that Theorem 10 does not.

**The start from the empty matching: reachable matchings, and a wider obstruction
(`WeakEmptyExact2.lean`).** Two additions to `WeakEmptyExact.lean`. Neither is an exact condition
for `WeakEmptyConvBound`.

```lean
namespace Roommates.Convergence.WeakEmptyExact2

-- `IsActiveEdge G rank k e` (`SingleInstance.lean`): the two ends of `e` are adjacent and
-- `rank u v + k u ≤ G.degree u + 1` holds for each end `u` with the other end `v`.
theorem vecKReachable_empty_iff_all_active
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : α → ℕ} {μ : Matching α} :
    VecKReachable G p.rank k (emptyMatching α) μ ↔
      ∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank k s(x, μ.val x)

theorem weakConvergesFromEmpty_iff_exists_active_stable
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} :
    WeakConvergesFromEmpty G p.rank k ↔
      ∃ μ : Matching α,
        (∀ x : α, μ.val x ≠ x → IsActiveEdge G p.rank (fun _ => k) s(x, μ.val x)) ∧
        IsKStable G p.rank k μ

-- `VecCutCoverEmptyChain G k`: the definition is in the file; see the text below.
theorem not_vecWeakEmptyConvBound_of_vecCutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ} (hk : ∀ x, 1 ≤ k x)
    (hcc : VecCutCoverEmptyChain G k) : ¬ VecWeakEmptyConvBound G k

theorem vecCutCoverEmptyChain_of_vecCutCoverEmptyOddCycle
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (hdeg : ∀ v, G.degree v < 3 * k v)
    (h : VecCutCoverEmptyOddCycle G k) : VecCutCoverEmptyChain G k

theorem vecCutCoverHeavyM_of_vecCutCoverEmptyChain
    {G : SimpleGraph α} [DecidableRel G.Adj] {k : α → ℕ}
    (h : VecCutCoverEmptyChain G k) : VecCutCoverHeavyM G k
```

In words:

- The lemma (the first two statements): an edge is *active* when its two ends `k`-block the
  empty matching. A matching can be reached from the empty matching by `k`-blocking moves
  exactly when each of its edges is active. So one profile converges weakly from the empty
  matching exactly when it has a `k`-stable matching with active edges only. There is no
  degree bound, and the first form has one threshold for each agent.
- Theorem 21a (the third statement; each `k ≥ 1`, no degree bound): the *chain condition*
  `VecCutCoverEmptyChain G k` gives a strict profile with no path of `k`-blocking moves from
  the empty matching to a `k`-stable matching. The condition: an induced odd cycle `C` of
  vertices of degree at least `2k`; an acceptable matching `M` away from `C` in which each
  matched vertex has degree at least `k` and each edge has an end of degree at least `2k`
  (a heavy end); and a relation `kill` on adjacent vertices with five properties. (K1) A
  vertex of degree at least `k` kills at most `k − 1` neighbours. (K2) No edge of `C` or `M`
  is killed. (K3) Each edge between `C` and a vertex of degree at least `k` that is not on
  `C` and not matched by `M` is killed from one end at least. (K4) Each edge from a light
  end of `M` to a neighbour of degree at least `k` that is not a heavy end of `M` is killed
  from one end at least. (K5) Each heavy end `h` of `M` has at least `k − 1` neighbours,
  other than its partner, that `h` does not kill and that are safe (the exact meaning of
  "safe" is the last clause of the definition).
- The two inclusions: with each degree below `3k`, a cut-cover odd cycle with the empty
  matching gives the chain condition; the chain condition gives a cut-cover odd cycle with a
  heavy matching. So the chain condition lies between the two conditions of
  `WeakEmptyExact.lean`.

What this is, and what it is not (the judgments of the fifteenth audit):

- The lemma is a short corollary inside this library: `WeakChar.lean` already has the
  backward direction for one `k` (`kReachable_from_empty_of_all_active`) and uses the forward
  direction inside a proof. The file states both as one equivalence.
- For Theorem 21a the audit found no short derivation from the public files (the argument
  with an alternating chain of heavy and light vertices is not in them). With the empty
  matching as `M` it does not replace Theorem 11, which allows more cuts at a cycle vertex
  of degree `3k` or more.
- Computed, not in Lean, for `k = 2` and maximum degree at most 5. Of the 840 connected
  graphs with at most 7 vertices, 47 lie between the two older conditions; the chain
  condition holds on 46 of them (the audit's own census). The 47th is `K_6`, which does not
  converge from the empty matching (the audit refers to `weakEmptyConvergenceThreshold_top`
  of `WeakThresholds.lean`): so the chain condition is NOT necessary. With at most 8
  vertices: 287 graphs lie between the two older conditions; 276 do not converge from the
  empty matching and 11 do (the worker's exact computation; the audit confirmed the 11 with
  its own SAT encoding); the chain condition holds on 274 of the 276 and on none of the 11.
  With 9 vertices: on 1,158 of 1,214 and on none of 82 (the worker's computation; for these
  the audit compared only the conditions with its own solver, 0 differences on 1,296
  graphs).
- Strictness of the two inclusions is computed, not in Lean (`K_5`, and `K_6` with the 11
  graphs above).
- The audited file had a third part for `k = 2` only (two more cases, 2,000 lines). The
  audit advised to cut it: it is not exact either (a graph with 30 vertices), and one of
  its cases adds only `K_6` among the graphs with at most 9 vertices. The public file is
  the cut file of the audit.
- An exact condition for the start from the empty matching, and the complexity of the
  chain condition, are not in this file.

**To decide weak convergence is hard (`WeakHardness.lean`).** For each 3-CNF formula `φ`
with at least one variable the file builds a graph `hardGraph φ` and proves:

```lean
namespace Roommates.Convergence.WeakHardness

-- `Formula` and `Formula.Satisfiable` are those of `Complexity/NPComplete.lean` (3-CNF:
-- three literal slots in each clause). `hardGraph φ hvars` is a graph on the type
-- `HardVert φ`; its adjacency has a `DecidableRel` instance.
theorem card_hardVert_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert φ) = 13 * φ.numVars + 13 * φ.clauses.length + 3

theorem hardGraph_degree_le_five (φ : Formula) (hvars : 0 < φ.numVars) :
    ∀ v : HardVert φ, (hardGraph φ hvars).degree v ≤ 5

theorem cutCoverOddCycle_hardGraph_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraph φ hvars) 2 ↔ φ.Satisfiable

theorem not_weakConvBound_hardGraph_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraph φ hvars) 2 ↔ φ.Satisfiable
```

In words: the graph has `13n + 13m + 3` vertices for `n` variables and `m` clauses, each degree
is at most 5, and the formula is satisfiable exactly when some strict profile on the graph
does NOT converge weakly for `k = 2`. The second-last statement is the same for "the graph has
a cut-cover odd cycle"; the last one follows from it with Theorem 13 (each degree is below
`3k = 6`).

The graph is a ring of one gadget for each variable: an entry vertex, two parallel branches
(one for each truth value) and an exit vertex; link vertices join the gadgets. A branch has
two vertices for each occurrence of its literal in a clause. These two share two "drain"
neighbours of degree 2, and the first of them is adjacent to the vertex of the clause. The
remaining vertices are leaves. From a satisfying assignment the file builds a cycle that takes
one branch in each gadget (`assignCycleList`); the other direction is
`satisfiable_of_cutCoverOddCycle_hardGraph`.

What this gives, and what stays outside Lean:

- With two standard facts that are not formalized (3-SAT is NP-hard; the map from `φ` to the
  graph can be computed in polynomial time), the statements read: for `k = 2` and graphs of
  maximum degree at most 5, "does each strict profile converge weakly?" is coNP-hard, and
  "does the graph have a cut-cover odd cycle?" is NP-hard. A third fact, by hand only: a
  cut-cover odd cycle can be checked in polynomial time when it is given, so the two problems
  are in coNP and in NP on these graphs (for the first one this uses Theorem 13). For
  contrast: the same question for strong convergence is a forest test (Theorem 1), and for
  `k = 1` it is "bipartite" (Theorem 14).
- This file has `k = 2` only; `WeakHardnessK.lean` (below) has each `k ≥ 2`. Nothing on the
  start from the empty matching (see `WeakEmptyHardness.lean`, below).
- The hypothesis `0 < φ.numVars` excludes only the formula with no variable, which has no
  clause.

**The reduction for each `k ≥ 2` (`WeakHardnessK.lean`).** The same statements for each
`k ≥ 2`, with a graph `hardGraphK k φ` of maximum degree at most `2k + 1`:

```lean
namespace Roommates.Convergence.WeakHardnessK

theorem card_hardVertK_eq (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVertK k φ) =
      (10 * k - 7) * φ.numVars + (12 * k - 11) * φ.clauses.length + (2 * k - 1)

theorem hardGraphK_degree_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : HardVertK k φ) :
    (hardGraphK k φ hvars).degree v ≤ 2 * k + 1

theorem cutCoverOddCycle_hardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraphK k φ hvars) k ↔ φ.Satisfiable

theorem not_weakConvBound_hardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraphK k φ hvars) k ↔ φ.Satisfiable

-- For `k = 2` the graph is the graph of `WeakHardness.lean` (the fields of the isomorphism
-- are in the file):
def hardGraphKTwoIso (φ : Formula) (hvars : 0 < φ.numVars) :
    hardGraphK 2 φ hvars ≃g hardGraph φ hvars
```

Against `hardGraph`: each ring vertex gets more leaves (its degree is `2k`); each literal
occurrence is a path of `2k − 2` vertices that forms a complete bipartite graph
`K_{2k−2,2k−2}` with `2k − 2` drain vertices; a clause vertex is adjacent to `⌊k/2⌋` vertices of
each of its three occurrences.

What this gives, and what stays outside Lean:

- With the same two facts as above (3-SAT is NP-hard; the graph can be computed in time
  polynomial in `k` and the size of `φ`): for each fixed `k ≥ 2`, "does each strict profile
  converge weakly for `k`?" is coNP-hard on graphs of maximum degree at most `2k + 1`, and
  "does the graph have a cut-cover odd cycle for `k`?" is NP-hard there. Membership is by
  hand, and for weak convergence it uses Theorem 13 (each degree below `3k`).
- `k` is fixed. The file proves that the graph has at most `12k(n + m)` vertices
  (`card_hardGraphK_le`); the number of edges grows with `k²`. Nothing follows when `k` is a
  part of the input written in binary.
- The hypothesis `2 ≤ k` is needed: for `k = 1` weak convergence of each profile is
  "bipartite" (Theorem 14). The eleventh audit proved in Lean that the statements fail at
  `k = 1` for a formula with one clause.
- The degree: with each degree below `2k`, each profile converges weakly (no vertex of degree
  `2k` exists, so the condition of Theorem 10 holds). The file has maximum degree `2k + 1`.
  Maximum degree exactly `2k` is in `WeakEmptyHardnessK.lean` (below) for each `k ≥ 2`.
- Nothing on the start from the empty matching (for `k = 2` see `WeakEmptyHardness.lean`,
  below).

**Maximum degree 4 at `k = 2` (`WeakHardnessDeg4.lean`).** A tightening of `WeakHardness.lean`:
the same reduction with a graph of maximum degree 4, and the easy side of the degree
threshold.

```lean
namespace Roommates.Convergence.WeakHardnessDeg4

theorem weakConvBound_of_degree_lt_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 2 * k) :
    WeakConvBound G k

theorem card_hardVert4_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (HardVert4 φ) = 13 * φ.numVars + 25 * φ.clauses.length + 3

theorem hardGraph4_degree_le_four (φ : Formula) (hvars : 0 < φ.numVars) (v : HardVert4 φ) :
    (hardGraph4 φ hvars).degree v ≤ 4

theorem cutCoverOddCycle_hardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverOddCycle (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable

theorem not_weakConvBound_hardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (hardGraph4 φ hvars) 2 ↔ φ.Satisfiable
```

In words: with each degree below `2k`, each strict profile converges weakly (each `k`). For
`k = 2` and each 3-CNF formula with at least one variable, the graph `hardGraph4 φ` has
`13n + 25m + 3` vertices and each degree at most 4, and some strict profile on it does not
converge weakly exactly when the formula is satisfiable. So for `k = 2`, with the standard
facts that are not in Lean (see `WeakHardness.lean` above): with maximum degree at most 3 the
answer to "does each profile converge weakly?" is always yes; with maximum degree at most 4
the question is coNP-hard.

What this is, and what it is not:

- It is not a result of a new kind. The graph is `hardGraph` with each block of 4 vertices at
  a literal occurrence (one of them has degree 5) replaced by a block of 8 vertices of
  degree at most 4. The twelfth audit wrote a derivation of the degree-4 statement from the
  degree-5 statement by this local replacement (by hand, about 25 lines; its program checked
  it on 15 formulas and on 100 random graphs). That derivation is not in Lean. The Lean file
  proves the reduction again for the new graph (about 1,600 lines parallel to
  `WeakHardness.lean`).
- The first statement is a 10-line corollary of Theorem 10. For `k ≥ 1`, Theorem 1 gives more
  on these graphs: strong convergence (no vertex of degree `2k` exists).
- Only `k = 2`. For each `k ≥ 2` see `WeakEmptyHardnessK.lean` (below).
- Nothing on the start from the empty matching (for `k = 2` see `WeakEmptyHardness.lean`,
  below).

**The start from the empty matching is hard too (`WeakEmptyHardness.lean`).** For `k = 2`, one
graph of maximum degree 4 for both notions: weak convergence from each acceptable start, and
weak convergence from the empty matching.

```lean
namespace Roommates.Convergence.WeakEmptyHardness

theorem card_emptyVert4_eq (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVert4 φ) = 13 * φ.numVars + 14 * φ.clauses.length + 3

theorem emptyHardGraph4_degree_le_four (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVert4 φ) :
    (emptyHardGraph4 φ hvars).degree v ≤ 4

-- `CutCoverEmptyOddCycle` and `CutCoverHeavyM` are those of `WeakEmptyExact.lean`.
theorem cutCoverEmptyOddCycle_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverEmptyOddCycle (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable

theorem cutCoverHeavyM_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    CutCoverHeavyM (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable

theorem not_weakEmptyConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakEmptyConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable

theorem not_weakConvBound_emptyHardGraph4_iff (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (emptyHardGraph4 φ hvars) 2 ↔ φ.Satisfiable
```

In words: `emptyHardGraph4 φ` has `13n + 14m + 3` vertices and each degree at most 4. Some strict
profile on it does not converge weakly from the EMPTY matching exactly when `φ` is
satisfiable, and the same holds for convergence from each acceptable start. With the
standard facts that are not in Lean (see `WeakHardness.lean` above): for `k = 2` and graphs of
maximum degree at most 4, "does each strict profile converge weakly from the empty matching?"
is coNP-hard. With maximum degree at most 3 the answer is always yes (Theorem 1). The graph is
`hardGraph` with another clause gadget: no drain vertices, and two clause vertices that are
adjacent to the three occurrences of the clause (a `K_{3,2}`).

What is new here, and what is not:

- The statement for the empty start is of a new kind in this library, and the older graphs
  cannot give it. Computed by the thirteenth audit, not in Lean: on `hardGraph` and on
  `hardGraph4` a cut-cover odd cycle with the EMPTY matching exists exactly when the formula
  has an assignment with at least two true literals in each clause (16 of 16 formulas for
  each graph). That condition is a 2-SAT question and can be decided in polynomial time.
- The proof uses both directions of `WeakEmptyExact.lean`: a cut-cover odd cycle with the
  empty matching gives a profile that does not converge from the empty matching; no
  cut-cover odd cycle with a heavy matching gives convergence (Theorem 15; each degree is
  below 6). On this graph the three conditions (empty matching, heavy matching, any
  matching) are each equivalent to satisfiability, so the two directions meet.
- The statement for each start (`not_weakConvBound_emptyHardGraph4_iff`) covers the reduction
  of `WeakHardnessDeg4.lean` with a smaller graph (`14m` in place of `25m` vertices for the
  clauses).
- Given the new clause gadget, the long part of the proof is not needed in principle: the
  thirteenth audit wrote a local translation of about 30 lines from the statement on
  `hardGraph` (by hand; its program checked it on 16 formulas and on 100 random graphs).
  That translation is not in Lean. The Lean file proves the reduction again (about 1,300
  lines).
- Only `k = 2` (each `k ≥ 2`: `WeakEmptyHardnessK.lean`, below). Membership is not shown for
  the empty start (no exact condition is known
  there), so the text says "coNP-hard" and not "coNP-complete".

**Each `k ≥ 2`, maximum degree `2k`, both starts (`WeakEmptyHardnessK.lean`).** One graph for
each `k ≥ 2` and each 3-CNF formula; it has the statements of the four files above with a
degree bound that is at least as good.

```lean
namespace Roommates.Convergence.WeakEmptyHardnessK

theorem card_emptyVertK_eq (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    Fintype.card (EmptyVertK k φ) =
      (10 * k - 7) * φ.numVars +
      (6 * k - 7 + 3 * ((k - 1) % 2) * (2 * k - 1)) * φ.clauses.length +
      (2 * k - 1)

theorem emptyHardGraphK_degree_le (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars)
    (v : EmptyVertK k φ) :
    (emptyHardGraphK k φ hvars).degree v ≤ 2 * k

theorem not_weakEmptyConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakEmptyConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable

theorem not_weakConvBound_emptyHardGraphK_iff
    (k : ℕ) (hk : 2 ≤ k) (φ : Formula) (hvars : 0 < φ.numVars) :
    ¬ WeakConvBound (emptyHardGraphK k φ hvars) k ↔ φ.Satisfiable

-- For `k = 2` the graph is the graph of `WeakEmptyHardness.lean` (the fields of the
-- isomorphism are in the file):
def emptyHardGraphKTwoIso (φ : Formula) (hvars : 0 < φ.numVars) :
    emptyHardGraphK 2 φ hvars ≃g emptyHardGraph4 φ hvars
```

In words: for each `k ≥ 2` the graph `emptyHardGraphK k φ` has each degree at most `2k`; some
strict profile on it does not converge weakly from the EMPTY matching exactly when `φ` is
satisfiable, and the same holds for convergence from each acceptable start. The file also
proves that each of the three cut-cover conditions (empty matching, heavy matching, any
matching) for `k` holds exactly when `φ` is satisfiable. The clause gadget is a bipartite
graph between `3(k − 1)` occurrence vertices and `3k − 4` clause vertices; there are no drain
vertices; for an even `k` each literal occurrence has one more vertex with `2k − 2` leaves (a
parity pad: the term with `(k − 1) % 2` in the vertex count).

What this gives, with the two facts that are not in Lean (3-SAT is NP-hard; the graph can be
computed in time polynomial in `k` and the size of `φ`):

- **The degree threshold is `2k`, for both notions, for each fixed `k ≥ 2`.** With each degree
  below `2k`, each strict profile converges (`weakConvBound_of_degree_lt_two_mul` of
  `WeakHardnessDeg4.lean`; Theorem 1 gives strong convergence there). With maximum degree at
  most `2k`, "does each strict profile converge weakly?" is coNP-hard, from each start and
  from the empty matching.
- Against the four older files (the fourteenth audit made the table): the statement for
  each start covers the reductions of `WeakHardness.lean` (`k = 2`, degree 5),
  `WeakHardnessK.lean` (degree `2k + 1`) and `WeakHardnessDeg4.lean` (`k = 2`, degree 4, with
  fewer vertices); the statement for the empty start covers `WeakEmptyHardness.lean`. It does
  NOT replace what these files prove on their own graphs, and it does not prove the easy
  side: that theorem is in `WeakHardnessDeg4.lean`.

What stays outside:

- `k` is fixed (or written in unary): the graph has at most `12k(n + m)` vertices
  (`card_emptyVertK_le`). The hypothesis `2 ≤ k` is needed (the fourteenth audit proved in
  Lean that the statements fail at `k = 1`).
- Membership: by hand, and for weak convergence from each start only on graphs with each
  degree below `3k` (Theorem 13). For the empty start no exact condition is known, so
  membership is not shown there.
- Computed by the fourteenth audit, not in Lean: on the older graph `hardGraphK` the
  condition with the empty matching is equivalent to satisfiability for an odd `k` (`k = 3,
  5`: 13 of 13 formulas) and to a 2-SAT question for an even `k` (`k = 2, 4`: 13 of 13). So
  for an odd `k ≥ 3` the older file would give the empty start too, at maximum degree
  `2k + 1`; the new file gives each `k` at maximum degree `2k`.

**One profile from the empty matching: the degree threshold `2k` (`WeakProfileDeg2k.lean`).**
The hardness statements above are on a graph ("does EACH profile on `G` converge weakly?").
This file is on ONE profile. `WeakConvergesFromEmpty G p.rank k` says: some sequence of
`k`-blocking moves from the empty matching reaches a `k`-stable matching. By the lemma of
`WeakEmptyExact2.lean` this holds exactly when the profile has a `k`-stable matching with
active edges only.

```lean
namespace Roommates.Convergence.WeakProfileDeg2k

theorem weakConvergesFromEmpty_of_degree_lt_two_mul
    (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v < 2 * k) (p : GraphProfile G) :
    WeakConvergesFromEmpty G p.rank k

theorem weakConvergesFromEmpty_of_isBipartite_strict
    (G : SimpleGraph α) [DecidableRel G.Adj] (hbip : G.IsBipartite) {k : ℕ} (hk : 1 ≤ k)
    (p : GraphProfile G) :
    WeakConvergesFromEmpty G p.rank k

-- `Formula` is the 3-CNF type of `Complexity/DegreeRestrictions.lean`. The graph
-- `activeDeg2kGraph φ k`, the profile `activeDeg2kProfile φ hk` and the colouring
-- `activeDeg2kColor` are defined in the file.
theorem weakConvergesFromEmpty_activeDeg2k_packed (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (∀ u : VActiveDeg2k φ k, (activeDeg2kGraph φ k).degree u ≤ 2 * k) ∧
    Fintype.card (VActiveDeg2k φ k) ≤ 82 * k * φ.clauses.length ∧
    (∀ a b c : VActiveDeg2k φ k,
      ¬ ((activeDeg2kGraph φ k).Adj a b ∧ (activeDeg2kGraph φ k).Adj b c ∧
        (activeDeg2kGraph φ k).Adj c a)) ∧
    (∀ u v : VActiveDeg2k φ k, (activeDeg2kGraph φ k).Adj u v →
      activeDeg2kColor u ≠ activeDeg2kColor v) ∧
    (WeakConvergesFromEmpty (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k ↔
      φ.Satisfiable)

-- The two PUBLIC instances at maximum degree `2k` (the graphs of
-- `Complexity/DegreeBoundary.lean` and `Complexity/DegreeRestrictions.lean`):
theorem not_weakConvergesFromEmpty_deg2k
    (φ : Roommates.Complexity.DegreeBoundary.Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConvergesFromEmpty
        (Roommates.Complexity.DegreeBoundary.deg2kGraph φ k)
        (Roommates.Complexity.DegreeBoundary.deg2kProfile φ hk).rank k

theorem not_weakConvergesFromEmpty_triFree
    (φ : Roommates.Complexity.DegreeRestrictions.Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConvergesFromEmpty
        (Roommates.Complexity.DegreeRestrictions.triFreeGraph φ k)
        (Roommates.Complexity.DegreeRestrictions.triFreeProfile φ hk).rank k
```

In words:

- The first two statements are the easy sides, for one profile: with each degree below `2k`
  the answer is yes, and on a bipartite graph the answer is yes for each `k ≥ 1`. Both are
  one-line specializations of public theorems (`weakConvBound_of_degree_lt_two_mul`,
  `weakConvergesFromEmpty_of_isBipartite`).
- The third statement: for each `k ≥ 2` and each 3-CNF formula `φ` with `m` clauses there is a
  graph with a strict profile such that each degree is at most `2k`, the graph has at most
  `82km` vertices, no triangle and a proper colouring with 3 colours, and a sequence of
  `k`-blocking moves from the empty matching reaches a `k`-stable matching exactly when `φ` is
  satisfiable.
- The instance: `4m` clause gadgets (the `m` clauses and `3m` consistency clauses), each a
  5-cycle; for each of the `3m` literal occurrences a path on 7 vertices; `9m` edges between
  paths and cycles. Each of these `41m` vertices gets leaves (new vertices of degree 1)
  until its degree is exactly `2k`. Each edge between two of the `41m` vertices is active. No
  edge to a leaf is active, and no edge to a leaf can `k`-block.
- The last two statements: on the two public instances for "a `k`-stable matching exists"
  at maximum degree `2k`, a formula with a clause NEVER gives convergence from the empty
  matching, satisfiable or not (each edge that leaves a clause cycle is not active). So
  these public reductions are not reductions to the question on one profile.

What this gives, with three facts that are not in Lean (3-SAT is NP-hard; for a fixed `k`,
or `k` written in unary, the instance can be computed in polynomial time; a `k`-stable
matching with active edges only is a certificate that can be checked in polynomial time):

- For each fixed `k ≥ 2`: "does this profile converge weakly from the empty matching?" is
  NP-complete on graphs of maximum degree `2k`, and with each degree below `2k` the answer
  is always yes. On graphs with a proper 2-colouring the answer is always yes; on
  triangle-free graphs with a proper 3-colouring the question is NP-complete.
- For STRONG convergence of one instance the library has a polynomial procedure
  (`PolyDecision.lean`).

What this is, and what it is not (the judgments of the seventeenth audit):

- The audit found no short derivation from the public reductions. The variable gadget is
  another one (a path on 7 vertices in place of a fork on 5 vertices), leaves take the
  place of the blocker gadgets, and the audit measured an overlap of 3.4% of the lines with
  `Complexity/DegreeRestrictions.lean`.
- Computed by the audit, not in Lean: on the new instance each unsatisfiable formula that it
  tested still has a `k`-stable matching (18 of 18 cases; it uses edges to leaves, which
  cannot be reached from the empty matching). So on this instance "a `k`-stable matching
  exists" and "one can be reached from the empty matching" are different questions. The
  exact vertex count is `(82k − 53)·m` (computed for `m = 1` and `k = 2, 3, 4`); Lean has the
  bound `82km`.
- The hypothesis `2 ≤ k` is needed. For `k = 1` the question is polynomial on each graph:
  a path from the empty matching to a stable matching exists exactly when a stable matching
  exists (known: Diamantoudi, Miyagawa and Xue 2004; the decision is by Irving 1985 and, for
  incomplete lists, Gusfield and Irving 1989). That is not in this file.
- Not in this file: a start that is not the empty matching (there membership in NP is open:
  a path can be long); weak convergence of one profile from EACH start and complete lists
  (for both see `WeakProfileEachStart.lean`, below); `k` as a part of the input in binary.

**One profile from each start (`WeakProfileEachStart.lean`).** `WeakConverges G p.rank k` says:
from EACH acceptable matching, some sequence of `k`-blocking moves reaches a `k`-stable
matching. `WeakProfileDeg2k.lean` (above) is on the empty start only.

```lean
namespace Roommates.Convergence.WeakProfileEachStart

-- The instance of `WeakProfileDeg2k.lean` (above; `Formula` of
-- `Complexity/DegreeRestrictions.lean`) does not work for this question:
theorem not_weakConverges_activeDeg2k (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (hm : 0 < φ.clauses.length) :
    ¬ WeakConverges (activeDeg2kGraph φ k) (activeDeg2kProfile φ hk).rank k

-- From here on `Formula` is the 3-CNF type of `Complexity/NPComplete.lean` and `V φ k` is the
-- vertex type of its instance. `CleanV φ k = Fin 4 ⊕ V φ k`; the graph `cleanGraphInc`, the
-- profiles `cleanProfileInc`, `cleanProfileComp` and `cleanCompleteProfile` are defined in
-- the file.
theorem card_CleanV_eq (φ : Formula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (CleanV φ k) = 4 * φ.numVars + 12 * φ.clauses.length + 4 * k + 2

theorem weakConverges_cleanInc_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable

theorem weakConverges_cleanComp_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (CleanV φ k)) (cleanProfileComp φ (by omega)).rank k ↔
      φ.Satisfiable

theorem weakConverges_cleanCompleteProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CleanV φ k))))
      (cleanCompleteProfile φ (by omega)).partnerRank k ↔ φ.Satisfiable

theorem cleanInc_all_equiv (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    (WeakConverges (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable) ∧
    (WeakConvergesFromEmpty (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k ↔
      φ.Satisfiable) ∧
    ((∃ μ : Matching (CleanV φ k),
        IsKStable (cleanGraphInc φ (k := k) (by omega)) (cleanProfileInc φ (k := k) (by omega)).rank k μ) ↔
      φ.Satisfiable)
```

In words:

- The first statement: on the instance of `WeakProfileDeg2k.lean`, for each `k ≥ 2` and each
  formula with a clause, some start reaches no `k`-stable matching, satisfiable or not. The
  start matches the pairs `a₀ b₀`, `a₁ b₁`, `a₂ b₂` of each literal occurrence. Each is a pair
  of mutual first choices, and such an edge is never left. Then no edge leaves the 5-cycle
  of the first clause, one of its 5 vertices is single in each reachable matching, and
  that vertex `k`-blocks with a neighbour on the cycle. So the reduction for the empty
  start is not a reduction for each start.
- The new instance: the instance of `Complexity/NPComplete.lean` (variable and clause
  gadgets and `4k − 2` pad vertices) with four more vertices `r₀, r₁, r₂, r₃` (a 4-cycle with
  the chord `r₀ r₂`) and changed lists. The old list of a gadget vertex ends with `2k` pads.
  Its new list is: `r₀`, then `k − 1` of these pads, then the old list up to these pads, then
  `r₁`, then the other `k + 1` pads. The instance has `4n + 12m + 4k + 2` vertices (`n`
  variables, `m` clauses).
- The end statements: for each `k ≥ 2` and each 3-CNF formula `φ`, this profile converges
  weakly from EACH start exactly when `φ` is satisfiable. Three forms: incomplete lists
  (`cleanGraphInc`), the complete graph on `CleanV φ k`, and the type `CompleteProfile` of
  Part 1 on `Fin N`. On these profiles the three questions "from each start", "from the
  empty matching" and "a `k`-stable matching exists" have the same answer
  (`cleanInc_all_equiv`; `cleanCompleteProfile_all_equiv` for complete lists).
- The proof. "Only if" is short: the empty matching is one start, and a `k`-stable matching
  of the instance gives a satisfying assignment (the public `validRank_sound`). "If" has
  four stages from an arbitrary start: (1) moves of pads until each pad has a pad as
  partner and no pad can move again; (2) moves of the four vertices until `r₀` and `r₁` are
  single and `r₂ r₃` is matched (or a `k`-stable matching is reached before that); (3) while
  a gadget vertex is matched: `r₀` takes it, and four more moves of the four vertices make
  that vertex and its old partner single; (4) the `k`-stable matching of a satisfying
  assignment is built edge by edge, then `r₀ r₁`.

What this gives, with two facts that are not in Lean (3-SAT is NP-hard; for a fixed `k`, or
`k` written in unary, the instance can be computed in polynomial time):

- For each fixed `k ≥ 2`: "does this profile converge weakly from each start?" is NP-hard,
  with incomplete lists and with complete lists.
- A remark of the eighteenth audit, not a statement of the file: with the lemma of
  `WeakEmptyExact2.lean` and a third fact that is not in Lean (a `k`-stable matching with
  active edges only is a certificate that can be checked in polynomial time), the
  question for the empty start is NP-complete on complete lists too.

What this is, and what it is not (the judgments of the eighteenth audit):

- "NP-hard", not "NP-complete": no upper bound is shown. The question has the form "for
  each start a path exists". Whether it is in NP, in `Π₂ᵖ` or harder was open at this
  audit; for `Π₂ᵖ`-hardness with incomplete lists see `WeakProfilePi2.lean` (below).
- No degree bound. In `cleanGraphInc`, `r₀` and each pad are adjacent to each other vertex
  (degree `N − 1`), and `r₁` to each vertex but `r₃`. "Incomplete lists" here says only that
  some pairs are not acceptable. Whether the question for each start is hard at maximum
  degree `2k` is open; for maximum degree `4k + 3` see `WeakProfileDegNP.lean` (below).
- On this family the answer is the same as "a `k`-stable matching exists". So the file says
  nothing on instances that are known to have a `k`-stable matching, and it gives no
  coNP-hardness. For both see `WeakProfileCoNP.lean` (the next section).
- The audit found no short derivation from public theorems. The public instances have
  traps: the first statement, and (computed by the audit, not in Lean) the instance
  `profileInc` of `NPComplete.lean` for a satisfiable formula with two clauses (`k = 2, 3`:
  616 matchings can be reached from one start, none is `k`-stable).
- A note of the audit: stages 1 to 3 do not use the formula. So a general statement seems
  possible (for an arbitrary profile, the same four vertices and pads give a profile that
  converges weakly from each start exactly when the first one has a suitable `k`-stable
  matching). That statement is NOT proved, by hand or in Lean; the file has the special
  case only.
- The hypothesis `2 ≤ k` is needed in stage 4 only (the public `validRank_complete`). For
  `k = 1` the question is polynomial: from each acceptable matching a path to a stable
  matching exists exactly when a stable matching exists (known: Diamantoudi, Miyagawa and
  Xue 2004; the decision is by Irving 1985 and, for incomplete lists, Gusfield and Irving
  1989).
- In the comments of the file, `RoommatesEven.Upstream.CompleteProfile` is the structure
  `Roommates.CompleteProfile` of the module `RoommatesEven/Upstream.lean`.

**One profile from each start: the other direction, and both together (`WeakProfileCoNP.lean`,
`WeakProfileSum.lean`).** On the family of `WeakProfileEachStart.lean` (above) the question
"from each start" has the same answer as "a `k`-stable matching exists". The family of
`WeakProfileCoNP.lean` always has a `k`-stable matching, and the answer still depends on the
formula.

```lean
namespace Roommates.Convergence.WeakProfileCoNP

-- `Formula` is the 3-CNF type of `Complexity/NPComplete.lean`. `normFormula φ` is `φ`, or the
-- formula with the one clause `(x₀ ∨ x₀ ∨ x₀)` when `φ` has no clause. `conpNormGraph φ hk`,
-- `conpNormProfile φ hk` are the instance of `normFormula φ` (defined in the file).
theorem weakConvergesFromEmpty_conp (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (conpNormGraph φ hk) (conpNormProfile φ hk).rank k

theorem weakConverges_conp_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (conpNormGraph φ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (conpNormProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      ¬ φ.Satisfiable

theorem exists_profile_weakConverges_iff_not_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (p : GraphProfile G),
      Fintype.card V ≤ 3 * φ.numVars + 8 * φ.clauses.length + 4 * k + 16 ∧
      WeakConvergesFromEmpty G p.rank k ∧
      (∃ μ : Matching V, IsKStable G p.rank k μ) ∧
      (WeakConverges G p.rank k ↔ ¬ φ.Satisfiable)
```

```lean
namespace Roommates.Convergence.WeakProfileSum

-- `sumGraph G₁ G₂` on `α ⊕ β` has the edges of `G₁` and of `G₂` and no edge between the
-- parts; in `sumProfile p₁ p₂` each vertex keeps its list.
theorem weakConverges_sum_iff [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p₁ : GraphProfile G₁) (p₂ : GraphProfile G₂) (k : ℕ) :
    WeakConverges (sumGraph G₁ G₂) (sumProfile p₁ p₂).rank k ↔
      WeakConverges G₁ p₁.rank k ∧ WeakConverges G₂ p₂.rank k

-- `dpGraph φ ψ` is the sum of `cleanGraphInc φ` (`WeakProfileEachStart.lean`) and
-- `conpNormGraph ψ`; `dpProfile φ ψ` is the sum of the two profiles.
theorem weakConverges_dp_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (dpGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (dpProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable

theorem weakConvergesFromEmpty_dp_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (dpGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (dpProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable
```

In words:

- The instance of `WeakProfileCoNP.lean`, for a formula with `n` variables and `m ≥ 1` clauses
  (`3n + 8m + 4k + 5` vertices, `card_CoNPV_eq`; incomplete lists): four vertices `r₀ … r₃`; a
  3-cycle `c₀ c₁ c₂`; `4k − 2` pads; three vertices `x, t, f` for each variable; eight vertices
  for each clause (`e`, a chain `d, d1, d2, d3`, and one vertex `L` for each of its three
  literals). A formula with no clause is replaced by one with one clause (`normFormula`), so
  the end statements are for each formula of the type.
- `weakConvergesFromEmpty_conp`: from the empty matching a `k`-stable matching is reached, for
  each formula and each `k ≥ 1`. So a `k`-stable matching always exists
  (`exists_isKStable_conp`).
- `weakConverges_conp_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when the formula is NOT satisfiable.
- The proof. Satisfiable: a start matches each `x` with `t` or `f` by a satisfying
  assignment, each pad with its first choice, and in each clause the chain from `e` to the
  vertex `L` of one true literal. No move removes one of these edges. Then `c₀` cannot leave
  the 3-cycle through a vertex `e`, the seven vertices `c₀, c₁, c₂, r₀, …, r₃` are matched
  among themselves in each reachable matching, and one of two odd cycles has a single
  vertex in a `k`-blocking pair. Not satisfiable, from an arbitrary start: the pads move
  until no pad can move again; the matching gives a value to each variable (`x` is matched
  to `t`, or not), and some clause is false for these values; the four vertices free each
  literal vertex of that clause that is matched to a vertex `L` (they cannot free one that
  is matched to its `x`); the chain of that clause opens step by step until its `e` is
  single; `c₀` leaves the 3-cycle through that `e`; the rest is a bipartite graph, where the
  public theorem of `BipartiteWeak.lean` gives a path to a `k`-stable matching.
- `weakConverges_sum_iff`: for two graphs with strict profiles and each `k`, the disjoint sum
  converges weakly from each start exactly when both parts do (a matching of the sum is a
  pair of matchings, and a move is a move in one part). The file has the same statement
  for the empty start and for "a `k`-stable matching exists".
- `weakConverges_dp_iff`: the sum of the instance of `WeakProfileEachStart.lean` for `φ` and
  the instance of this section for `ψ` converges weakly from each start exactly when `φ` is
  satisfiable and `ψ` is not (at most `4n₁ + 12m₁ + 3n₂ + 8m₂ + 8k + 18` vertices). From the
  empty matching it converges exactly when `φ` is satisfiable.

What this gives, with facts that are not in Lean (3-SAT is NP-hard; for a fixed `k`, or `k`
written in unary, the instances can be computed in polynomial time; for the last item: the
problem "the first formula is satisfiable and the second is not" is complete for the class
DP, Papadimitriou and Yannakakis 1984):

- For each fixed `k ≥ 2` and incomplete lists: "does this profile converge weakly from each
  start?" is coNP-hard, also on instances that have a `k`-stable matching and converge from
  the empty matching.
- With `WeakProfileEachStart.lean`: the question is NP-hard and coNP-hard.
- With `WeakProfileSum.lean`: the question is DP-hard.

What this is, and what it is not (the judgments of the nineteenth audit):

- No upper bound. Whether the question is in `Π₂ᵖ`, or harder, is open (a path can be long).
- Incomplete lists only. The sum of two profiles is never complete, and no complete form
  of the instance of `WeakProfileCoNP.lean` is given (for a complete form see
  `WeakProfileCoNPComp.lean`, below).
- No degree bound: each pad of `conpNormGraph` has degree `N − (2k − 1)`. For maximum degree
  `3k + 2` see `WeakProfileDegCoNP.lean` (below).
- `WeakProfileCoNP.lean`: the audit found no short derivation from public theorems. The file
  does not import `WeakProfileEachStart.lean`.
- `WeakProfileSum.lean`: the audit rates the sum lemma as routine and `weakConverges_dp_iff` as
  a three-line corollary of it and of the two reductions. A disjoint union of an NP-hard
  and a coNP-hard instance is a standard way to DP-hardness.
- The hypothesis `2 ≤ k` is needed for the satisfiable direction (`not_weakConverges_of_sat`).
  For `k = 1` the question is polynomial (see the section above); the audit's program finds
  that for `k = 1` the start of the proof reaches a stable matching in 9 moves on its
  smallest instance.

**One profile from each start at a bounded degree (`WeakProfileDegNP.lean`).** The instance of
`WeakProfileEachStart.lean` has vertices of degree `N − 1`. This file has an instance of
maximum degree `4k + 3` for the same question.

```lean
namespace Roommates.Convergence.WeakProfileDegNP

-- `Formula`, `VarV φ`, `ClauseV φ` are the 3-CNF type and the gadget vertices of
-- `Complexity/NPComplete.lean`. The vertex type `DegNPV φ k`, the graph `degNPGraph` and the
-- profile `degNPProfile` are defined in the file.
theorem card_DegNPV_eq (φ : Formula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DegNPV φ k) =
      (4 * k - 1) * 5 * (Fintype.card (VarV φ) + Fintype.card (ClauseV φ))

theorem degNPGraph_degree_le (φ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegNPV φ k) :
    ((degNPGraph φ hk).neighborFinset x).card ≤ 4 * k + 3

theorem weakConverges_degNP_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degNPGraph φ (by omega : 1 ≤ k)) (degNPProfile φ (by omega : 1 ≤ k)).rank k ↔
    φ.Satisfiable
```

In words:

- The instance. Let `R` be the number of gadget vertices of the instance of
  `Complexity/NPComplete.lean` (`R = |VarV φ| + |ClauseV φ|`). Each gadget vertex gets its
  own group of four vertices `r₀, r₁, r₂, r₃` (a 4-cycle with the chord `r₀ r₂`, as in
  `WeakProfileEachStart.lean`), and the `R` groups are joined in a ring (`r₀` of a group is
  adjacent to `r₁` of the next one). Each of these `5R` vertices gets its own `4k − 2` pads,
  a complete bipartite graph `K_{2k−1,2k−1}`. That is `(4k − 1) · 5 · R` vertices.
- `degNPGraph_degree_le`: each vertex has degree at most `4k + 3` (`degNPGraph_k2_degree_le`: at
  most 11 for `k = 2`). The audit's program finds the value `4k + 3` at a clause vertex when
  the formula has a clause, and the minimum degree `2k − 1`.
- `weakConverges_degNP_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when the formula is satisfiable.
- The proof. "Only if" (`exists_isKStable_degNP_sound`, for each `k ≥ 1`): in a `k`-stable
  matching the pads of each vertex are matched among themselves, no gadget vertex is
  matched to a vertex of its group, and the rank of a gadget vertex for a gadget vertex is
  its rank in the public instance plus `k`; so the matching gives a `k`-stable matching of
  the public instance, and the formula is satisfiable (the public `validRank_sound`). "If"
  has four stages from an arbitrary start: (1) in each set of pads, moves until the pads
  are matched among themselves (the public theorem of `BipartiteWeak.lean`); (2) each group
  of four reaches one of two states, one group becomes active from a single gadget
  vertex, and the active state goes round the ring from group to group; (3) each group
  frees its gadget vertex; (4) the `k`-stable matching of a satisfying assignment is built
  edge by edge (the public `validRank_complete`), and each group closes.

What this gives, with two facts that are not in Lean (3-SAT is NP-hard; for a fixed `k`, or
`k` written in unary, the instance can be computed in polynomial time): for each fixed
`k ≥ 2`, "does this profile converge weakly from each start?" is NP-hard on graphs of
maximum degree `4k + 3`.

What this is, and what it is not (the judgments of the twentieth audit):

- The file also has "the empty start converges exactly when the formula is satisfiable"
  and "a `k`-stable matching exists exactly when the formula is satisfiable" for this
  instance. Both are WEAKER than public statements at maximum degree `2k`
  (`WeakProfileDeg2k.lean`; `Complexity/DegreeBoundary.lean`). Only the statement for each
  start is not already in this library at a bounded degree.
- For this statement (the answer "satisfiable") at maximum degree `3k` see
  `WeakProfileDeg3kNP.lean`, below (added on 2026-12-06). Open: maximum degree `2k` to
  `3k − 1` (for the answer "NOT satisfiable" at maximum degree `2k` see
  `WeakProfileEachDeg.lean`, below). Below `2k` each profile converges weakly from each
  start (the public `weakConvBound_of_degree_lt_two_mul` of `WeakHardnessDeg4.lean`). The
  value `4k + 3` comes from one clause vertex of the public instance (5 gadget neighbours,
  2 vertices of its group, `4(k − 1)` pads).
- No upper bound. No coNP-hardness at a bounded degree: on this family the answer is the
  same as "a `k`-stable matching exists" (for coNP-hardness at maximum degree `3k + 2` see
  `WeakProfileDegCoNP.lean`, below). Incomplete lists (a bounded degree excludes complete
  lists).
- The audit found no short derivation from public theorems (the public instance of
  maximum degree `2k` has a start that reaches no `k`-stable matching,
  `not_weakConverges_activeDeg2k`). The file does not import `WeakProfileEachStart.lean`.
- The hypothesis `2 ≤ k` is needed in stage 4 only. For `k = 1` the audit's program finds
  that the instance of the satisfiable formula `(x ∨ x ∨ x)` has no stable matching (a SAT
  solver, 240 vertices).
- The file has 93 public theorems; about 53 of them are helper lemmas on lists and ranks.

**One profile from each start, for each `x` some `y` (`WeakProfilePi2.lean`).** The files above
have reductions from "the formula is satisfiable", from "the formula is not satisfiable"
and from the pair of both. This file has a reduction from formulas with two groups of
variables: "for EACH value of the first group, SOME value of the second makes the formula
true".

```lean
namespace Roommates.Convergence.WeakProfilePi2

-- A 3-CNF formula with two groups of variables: `Sum.inl` is a variable of the first
-- group (`x`), `Sum.inr` one of the second group (`y`); the `Bool` is the sign of a literal.
structure QFormula where
  numX : ℕ
  numY : ℕ
  clauses : List (Fin 3 → (Fin numX ⊕ Fin numY) × Bool)

def QFormula.Holds (φ : QFormula) (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool) : Prop :=
  ∀ c : Fin φ.clauses.length, ∃ j : Fin 3, Sum.elim x y (φ.clauses[c] j).1 = (φ.clauses[c] j).2

def QFormula.ForallExists (φ : QFormula) : Prop :=
  ∀ x : Fin φ.numX → Bool, ∃ y : Fin φ.numY → Bool, φ.Holds x y

def QFormula.Satisfiable (φ : QFormula) : Prop :=
  ∃ (x : Fin φ.numX → Bool) (y : Fin φ.numY → Bool), φ.Holds x y

-- The vertex type `Pi2V φ k`, the graph `pi2Graph` and the profile `pi2Profile` are defined
-- in the file.
theorem card_Pi2V_le (φ : QFormula) (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Pi2V φ k) ≤
      3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2

theorem weakConverges_pi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (pi2Graph φ (k := k) (by omega)) (pi2Profile φ (k := k) (by omega)).rank k ↔
      φ.ForallExists

theorem exists_isKStable_pi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Pi2V φ k),
      IsKStable (pi2Graph φ (by omega)) (pi2Profile φ (by omega)).rank k μ) ↔
      φ.Satisfiable
```

In words:

- `QFormula`, `Holds`, `ForallExists`: a 3-CNF formula over `numX` variables `x` and `numY`
  variables `y`; `Holds φ x y` says that each clause has a true literal; `ForallExists φ` says
  that for each `x` some `y` gives `Holds φ x y`. Theorems that fix what the definitions say:
  with no variable `x`, `ForallExists` is the public `Formula.Satisfiable` of the same clauses
  (`qFormula_forallExists_numX_zero`); with no variable `y` it says that each `x` makes each
  clause true (`qFormula_forallExists_numY_zero`); `(x ∨ y ∨ y) ∧ (¬x ∨ ¬y ∨ ¬y)` has
  `ForallExists` (`qFormula_true_example`); `(x ∨ y ∨ y) ∧ (x ∨ ¬y ∨ ¬y)` is satisfiable and
  does not have `ForallExists` (`qFormula_false_example`, `qFormula_false_example_satisfiable`).
- The instance. For the variables `y` and the clauses: the instance of
  `WeakProfileEachStart.lean` (four vertices `r₀, r₁, r₂, r₃`, `4k − 2` pads, a cycle for each
  variable `y`, six vertices for each clause). For each variable `x_v`: three vertices
  `p_v, t_v, f_v`. The list of `p_v` is `t_v`, `f_v`, then the pads. The lists of `t_v` and `f_v`
  start with `p_v`, then `k − 1` pads, then the clause vertices of the occurrences of the
  literal `x_v` (for `t_v`) or `¬x_v` (for `f_v`), then the other pads. These three vertices
  are not adjacent to `r₀, …, r₃`. `card_Pi2V_le`: at most
  `3·numX + 4·numY + 12·(number of clauses) + 4k + 2` vertices (`card_Pi2V_eq` has the exact
  number).
- A start can fix a value of `x_v` for ever. `p_v` has `t_v` at rank 1 and `f_v` at rank 2;
  `t_v` and `f_v` have `p_v` at rank 1. A `k`-blocking move needs a gain of at least `k ≥ 2`
  ranks for both agents, so no move takes an agent away from a partner at rank at most
  `k`. `pi2_pin_locked`: when `p_v` is matched to `t_v` or to `f_v`, each matching that is
  reached later has the same edge.
- `weakConverges_pi2_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when `ForallExists φ`.
- The proof. "Only if" (`not_weakConverges_pi2_of_not_forallExists`): take an `x` for which
  no `y` works. The start matches each `p_v` to `t_v` or to `f_v` as `x` says and leaves each
  other vertex single. These edges stay. `pi2_isKStable_sound`: in a `k`-stable matching
  each `p_v` is matched to `t_v` or `f_v`, and for the `x` that these edges give some `y` has
  `Holds φ x y`. So no `k`-stable matching is reached from this start. "If"
  (`weakConverges_pi2_of_forallExists`): for a start `μ₀`, let `x_v` be true exactly when
  `p_v` is matched to `t_v` in `μ₀`, and take `y` with `Holds φ x y`. Four phases follow, and
  each keeps the matched `p_v` as `x` says (`PinAgrees`): the pads are matched among
  themselves (`pi2_stage1_pads`); the four vertices `r₀, …, r₃` reach a fixed state, or the
  matching is `k`-stable already (`pi2_stage2_reset`); each cycle vertex and each clause
  vertex becomes single (`pi2_stage3_clear`); each single `p_v` is matched as `x` says, the
  `k`-stable matching of `(x, y)` is built edge by edge, and `r₀ r₁` close
  (`pi2_stage4_rebuild`).
- `exists_isKStable_pi2_iff`: a `k`-stable matching exists exactly when the formula is
  satisfiable (some `x` and some `y`); `weakConvergesFromEmpty_pi2_iff`: the same for a path
  from the empty matching. `qFormulaFalseEx_separates_convergence`: for the second example
  formula above and each `k ≥ 2`, a `k`-stable matching exists and the profile does not
  converge weakly from each start.

What this gives, with two facts that are not in Lean: (1) to decide "for each `x` some `y`
makes the formula true" for 3-CNF formulas is complete for the class `Π₂ᵖ` of the
polynomial hierarchy (L. J. Stockmeyer, Theoret. Comput. Sci. 3 (1976), 1–22; C. Wrathall,
Theoret. Comput. Sci. 3 (1976), 23–33); (2) for a fixed `k`, or `k` written in unary, the
instance can be computed in polynomial time (each list is an explicit expression). Then:
for each fixed `k ≥ 2`, "does this profile converge weakly from each start?" is
`Π₂ᵖ`-hard. The classes NP, coNP and DP are inside `Π₂ᵖ`, so for incomplete lists with no
degree bound this gives the NP-, coNP- and DP-hardness statements of the files above
again. Those files have what this one does not: complete lists
(`WeakProfileEachStart.lean`), instances on which a `k`-stable matching always exists
(`WeakProfileCoNP.lean`), a bounded degree (`WeakProfileDegNP.lean`).

What this is, and what it is not (the judgments of the audit of this file):

- "`Π₂ᵖ`-hard", not "`Π₂ᵖ`-complete": no upper bound is shown. The question is in PSPACE (a
  search over matchings; not in Lean). It is in `Π₂ᵖ` if a path of polynomial length exists
  whenever a path exists; that is not known.
- Incomplete lists (for complete lists see `WeakProfilePi2Comp.lean`, below). No degree
  bound: each pad is adjacent to each other vertex (for maximum degree `4k + 3` see
  `WeakProfileDegPi2.lean`, below).
- With no variable `x` the instance is the instance of `WeakProfileEachStart.lean` with
  other names of vertices (the audit compared the lists: 80 of 80 equal for `k = 2, 3`),
  and the statement is the statement of that file.
- On this family a `k`-stable matching exists exactly when the formula is satisfiable.
- The audit found no short derivation from public theorems: a sum or a product of the
  public instances does not give a statement of the form "for each `x` some `y`". The file
  uses 56 declarations of `Complexity/NPComplete.lean` and 6 of `WeakProfileEachStart.lean`
  (pads, clause vertices, lists). It proves the four phases again for its vertex type and
  does not call the public phase lemmas, because the vertices `p_v, t_v, f_v` and the
  condition `PinAgrees` are in each phase.
- The hypothesis `2 ≤ k` is needed: for `k = 1` the edge `p_v f_v` is not kept (`p_v` and `t_v`
  block it), and the audit's program finds that the instance of the first example formula
  has no stable matching at all (a SAT solver).
- The file has 36 public theorems; about 20 of them are helper lemmas on lists and the
  phase lemmas.

**One profile from each start at a bounded degree: "not satisfiable", and the pair
(`WeakProfileDegCoNP.lean`, `WeakProfileDegDP.lean`).** The instance of `WeakProfileCoNP.lean` has
pads of degree `N − (2k − 1)`. The first file has an instance of maximum degree `3k + 2` for
the same three statements: a `k`-stable matching always exists, the empty start always
converges, and each start converges exactly when the formula is not satisfiable. The
second file is the disjoint sum of that instance and the instance of
`WeakProfileDegNP.lean`.

```lean
namespace Roommates.Convergence.WeakProfileDegCoNP

-- `normDRFormula φ` is a formula in the form of `Complexity/DegreeRestrictions.lean` with the
-- same answer. The vertex type `DegCoNPV`, the graph `degCoNPNormGraph` and the profile
-- `degCoNPNormProfile` are defined in the file.
theorem degCoNPNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k)
    (v : DegCoNPV (normDRFormula φ) k) :
    ((degCoNPNormGraph φ hk).neighborFinset v).card ≤ 3 * k + 2

theorem weakConvergesFromEmpty_degCoNP (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 1 ≤ k) :
    WeakConvergesFromEmpty (degCoNPNormGraph φ hk) (degCoNPNormProfile φ hk).rank k

theorem weakConverges_degCoNP_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degCoNPNormGraph φ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degCoNPNormProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      ¬ φ.Satisfiable

namespace Roommates.Convergence.WeakProfileDegDP

-- `degDPGraph φ ψ` is the disjoint sum of `degNPGraph φ` (`WeakProfileDegNP.lean`) and
-- `degCoNPNormGraph ψ`; `Formula` is the 3-CNF type of `Complexity/NPComplete.lean`.
theorem degDPGraph_degree_le (φ ψ : Formula) {k : ℕ} (hk : 1 ≤ k) (x : DegDPV φ ψ k) :
    ((degDPGraph φ ψ hk).neighborFinset x).card ≤ 4 * k + 3

theorem weakConverges_degDP_iff (φ ψ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degDPGraph φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk))
      (degDPProfile φ ψ (Nat.le_trans (by decide : 1 ≤ 2) hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable
```

In words:

- The formula. `normDRFormula φ` has at least one clause and at most one clause more than
  `φ`, and it is satisfiable exactly when `φ` is (`normDRFormula_satisfiable_iff`). The
  public `Exact21Satisfiable` of `Complexity/DegreeRestrictions.lean` then gives a formula in
  which each variable occurs two times with one sign and one time with the other
  (`normDRFormula_exact21_iff`). Let `m₀` be the number of clauses of `normDRFormula φ`.
- The instance has `70 · m₀ + 5` vertices that are not pads: three vertices `c₀, c₁, c₂` in a
  3-cycle; `1 + 6m₀` groups of four vertices (a 4-cycle with a chord, as in
  `WeakProfileEachStart.lean`) joined in a chain, one for the 3-cycle and one for each
  literal; `3m₀` variable vertices and `6m₀` literal vertices; five vertices for each of the
  `4m₀` clauses and one vertex for each of the `9m₀` places of a literal in a clause; a
  chain of `4m₀ − 1` gates of two vertices that joins the clause outputs, and whose last
  vertex is adjacent to `c₀`. Each of these vertices has its own `4k − 2` pads, a complete
  bipartite graph `K_{2k−1,2k−1}` (the pad lemmas of `WeakProfileDegNP.lean`). That is
  `(4k − 1) · (70 · m₀ + 5)` vertices (`card_DegCoNPV_eq`).
- `degCoNPNormGraph_degree_le`: each vertex has degree at most `3k + 2`
  (`degCoNPNormGraph_k2_degree_le`: at most 8 for `k = 2`). The audit's program finds the
  value `3k + 2` at vertices of the groups of four, and the minimum degree 3 for `k = 2`
  and 4 for `k = 3`.
- `weakConvergesFromEmpty_degCoNP`, `exists_isKStable_degCoNP`: for each formula and each
  `k ≥ 1`, a `k`-stable matching is reached from the empty matching.
- `weakConverges_degCoNP_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when the formula is NOT satisfiable.
- The proof. Satisfiable (`not_weakConverges_of_exact21Sat`): a start matches the pads in
  their groups, each variable vertex to the literal vertex that a satisfying assignment
  gives, one path in each clause gadget, and each gate. Each matched vertex is at rank at
  most `k`, or each neighbour that it likes more is at rank at most `k`; a move needs a gain
  of `k` ranks for both. So this set of matchings is closed under moves, and in it the
  three vertices `c₀, c₁, c₂` are never at rest: no `k`-stable matching is reached. Not
  satisfiable (`weakConverges_of_not_exact21Sat`, for each `k ≥ 1`): from an arbitrary start
  the pads are matched in their groups; the chain of groups of four frees literal
  vertices; the matched variable vertices give an assignment, some clause is false for
  it, its gadget is freed, and the change goes along the chain of gates until `c₀` is
  matched to the last gate vertex; the rest is the public theorem of `BipartiteWeak.lean`.
- `weakConverges_degDP_iff`: for each `k ≥ 2`, the sum profile converges weakly from each
  start exactly when `φ` is satisfiable and `ψ` is not; `degDPGraph_degree_le`: maximum
  degree at most `4k + 3` (`degDPGraph_k2_degree_le`: 11 for `k = 2`); `card_DegDPV_le`: at most
  `(4k − 1) · (20·numVars(φ) + 60·clauses(φ) + 70·(clauses(ψ) + 1) + 5)` vertices.

What this gives, with facts that are not in Lean (UNSAT is coNP-complete; SAT-UNSAT is
complete for DP, Papadimitriou and Yannakakis 1984; for a fixed `k`, or `k` written in
unary, the instances can be computed in polynomial time): for each fixed `k ≥ 2`, "does
this profile converge weakly from each start?" is coNP-hard on graphs of maximum degree
`3k + 2`, also on instances that have a `k`-stable matching, and DP-hard on graphs of
maximum degree `4k + 3`.

What this is, and what it is not (the judgments of the twenty-first audit):

- `WeakProfileDegCoNP.lean`: the audit found no short derivation from public theorems. The
  public instance of `WeakProfileCoNP.lean` has one set of pads for all vertices, variables
  with any number of occurrences, one vertex adjacent to each clause output and one
  group of four adjacent to each literal; each of the four gives an unbounded degree.
  The file has no run of 5 or more lines equal to `WeakProfileCoNP.lean` or
  `WeakProfileDegNP.lean`; it uses 19 declarations of `WeakProfileDegNP.lean`.
- `WeakProfileDegDP.lean`: the audit rates it a short corollary (211 lines): the public sum
  lemma of `WeakProfileSum.lean`, the two instances, and a degree lemma of 38 lines.
- Maximum degree `2k` to `3k + 1` for the answer "NOT satisfiable": `WeakProfileEachDeg.lean`,
  below, has an instance of maximum degree `2k` (added later on 2026-12-05). NP-hardness
  and DP-hardness at maximum degree `3k`: `WeakProfileDeg3kNP.lean`, below (added on
  2026-12-06). Open: these two at maximum degree `2k` to `3k − 1`. Below `2k` each profile
  converges weakly from each start (`weakConvBound_of_degree_lt_two_mul`).
- No upper bound. Incomplete lists.
- The hypothesis `2 ≤ k` is needed for the satisfiable direction. For `k = 1` the audit's
  program finds that 20 of 20 random walks leave the closed set of the proof on its
  smallest instance.
- The first file has 22 public theorems and 132 private ones.

**From incomplete lists to complete lists; "not satisfiable" for complete lists
(`WeakProfileCoNPComp.lean`).** Section 1 is a lemma for ANY instance with incomplete lists.
Sections 2 to 4 use it for the instance of `WeakProfileCoNP.lean`.

```lean
namespace Roommates.Convergence.WeakProfileCoNPComp

-- `listGraph`, `listRank`: the graph and the ranks of a family of lists
-- (`Complexity/NPComplete.lean`). `masterCompleteProfile` is the profile of the lists below.
def masterCompletePref (pref : α → List α) (master : List α) (x : α) : List α :=
  pref x ++ master.filter (fun z => decide (z ≠ x ∧ z ∉ pref x))

theorem weakConverges_masterComplete_of_inc [Fintype α]
    {pref : α → List α} {master : List α}
    (hnodup_p : ∀ x, (pref x).Nodup) (hirrefl : ∀ x, x ∉ pref x)
    (hsymm : ∀ x y, y ∈ pref x → x ∈ pref y)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} (hk : 1 ≤ k)
    (hwc : WeakConverges (listGraph pref hirrefl hsymm) (listRank pref) k)
    (hno_single : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val b = b →
        listRank pref a (ν.val a) < listRank pref a b + k)
    (hindep : ∀ ν : Matching α, IsKStable (listGraph pref hirrefl hsymm) (listRank pref) k ν →
      ∀ a b, (listGraph pref hirrefl hsymm).Adj a b → ν.val a = a → ν.val b = b → False) :
    WeakConverges (⊤ : SimpleGraph α)
      (masterCompleteProfile pref master hnodup_p hirrefl hnodup_m hmem).rank k

-- `CompleteProfile N`: complete lists on `Fin N` (`Complexity/NPComplete.lean`), as in
-- `WeakProfileEachStart.lean`. `conpCompleteProfile φ` is defined in the file.
theorem weakConverges_conpCompleteProfile_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (CoNPV (normFormula φ) k))))
      (conpCompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ↔
      ¬ φ.Satisfiable

theorem exists_completeProfile_weakConverges_iff_not_sat (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (p : CompleteProfile N),
      N ≤ 3 * φ.numVars + 8 * φ.clauses.length + (4 * k + 16) ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin N)) p.partnerRank k ∧
      (WeakConverges (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ ¬ φ.Satisfiable)
```

In words:

- `masterCompletePref pref master x`: the list of `x`, and behind it each other agent that
  is not in the list, in the order of `master` (ONE order for all agents).
  `masterCompleteProfile` is the profile of these lists on the complete graph.
- `weakConverges_masterComplete_of_inc` (`k ≥ 1`): let the instance with the lists `pref`
  converge weakly from each start, and let each of its `k`-stable matchings `ν` have two
  properties: (H1, `hno_single`) no agent `a` would gain `k` ranks by a move to a neighbour
  `b` that is single in `ν`; (H2, `hindep`) no two neighbours are both single in `ν`. Then
  the instance with the complete lists converges weakly from each start. The same for a
  path from the empty matching (`weakConvergesFromEmpty_masterComplete_of_inc`), and under
  (H1) and (H2) a `k`-stable matching exists in one instance exactly when one exists in
  the other (`exists_isKStable_masterComplete_iff_inc`).
- `isKStable_restrG_of_top` (no condition): a `k`-stable matching of the complete instance,
  with the pairs that are not edges of the graph removed, is `k`-stable in the incomplete
  instance.
- The proof of the lemma: remove from the start the pairs that are not edges; the path of
  the incomplete instance from that matching is also a path of the complete instance;
  at its end only single agents can still move, and a potential on the set of single
  agents (in the order of `master`) goes down until a `k`-stable matching.
- `conpCompleteProfile φ`: the lists of `WeakProfileCoNP.lean` made complete, as a
  `CompleteProfile N` with `N ≤ 3·numVars + 8·clauses + 4k + 16`.
  `weakConvergesFromEmpty_conpCompleteProfile`, `exists_isKStable_conpCompleteProfile`: for
  each formula and each `k ≥ 1`, a `k`-stable matching is reached from the empty matching.
  `weakConverges_conpCompleteProfile_iff`: for each `k ≥ 2`, a `k`-stable matching is reached
  from EACH matching exactly when the formula is NOT satisfiable. "If" is the lemma with
  the public statement for incomplete lists. "Only if" (`not_weakConverges_conpComp_of_sat`)
  is proved again on the complete graph: the closed set of matchings of the public proof
  stays closed, because a pair that is not an edge of the graph can gain `k` ranks for
  both only when both agents have no partner among their neighbours.

What this gives, with two facts that are not in Lean (UNSAT is coNP-complete; for a fixed
`k`, or `k` written in unary, the instance can be computed in polynomial time): for each
fixed `k ≥ 2`, "does this profile converge weakly from each start?" is coNP-hard for
COMPLETE lists, also on instances that have a `k`-stable matching. With the NP-hardness
for complete lists of `WeakProfileEachStart.lean`: NP-hard and coNP-hard for complete
lists.

What this is, and what it is not (the judgments of the twenty-second audit):

- The lemma has ONE direction. The audit's program finds an instance with 6 agents and
  `k = 2` where (H1) and (H2) hold and the complete instance converges weakly from each
  start, and the incomplete one does not (5 of its 43 matchings reach no `2`-stable
  matching).
- (H1) is needed: an instance with 5 agents and `k = 2` converges weakly, has (H2) and not
  (H1), and its complete form does not converge (5 of 26 matchings reach no `2`-stable
  matching). (H2) was not needed in the audit's tests (1,983 of 1,983 small instances
  with (H1) and without (H2) keep weak convergence); the Lean statement has it as a
  hypothesis.
- The audit rates the lemma as another argument than the one of `WeakProfileEachStart.lean`
  (which goes through its own four stages again for complete lists), and estimates that
  the public complete-list statement of that file would follow from the lemma in about
  15 lines; that derivation is not in the file. By the audit's reading (H1) and (H2) hold
  for the instance of `WeakProfilePi2.lean`; that is proved in `WeakProfilePi2Comp.lean`
  (the next section).
- About 740 of the 2,026 lines repeat public arguments: the transport to `CompleteProfile`
  of `WeakProfileEachStart.lean` (about 170 lines) and two private lemmas of
  `WeakProfileCoNP.lean` (about 570 lines), which a file cannot import.
- No upper bound. No DP-hardness for complete lists (for `Π₂ᵖ`-hardness see the next
  section).
- The hypothesis `2 ≤ k` is needed for the satisfiable direction: for `k = 1` the audit's
  program finds that the start of the proof reaches a stable matching in 23 moves on the
  smallest instance. `N` is odd for some formulas; no statement needs an even `N`.

**For each `x` some `y`, for complete lists (`WeakProfilePi2Comp.lean`).** A corollary of
`WeakProfilePi2.lean` and of the lemma of `WeakProfileCoNPComp.lean`: the lists of the first
file are made complete by one fixed order of the vertices.

```lean
namespace Roommates.Convergence.WeakProfilePi2Comp

-- `QFormula`, `ForallExists`, `Satisfiable`, `Pi2V` are the ones of `WeakProfilePi2.lean`;
-- `CompleteProfile N`: complete lists on `Fin N`. `pi2CompleteProfile φ` is defined in the file.
theorem weakConverges_pi2CompleteProfile_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (⊤ : SimpleGraph (Fin (Fintype.card (Pi2V φ k))))
      (pi2CompleteProfile φ (Nat.le_trans (by decide : 1 ≤ 2) hk)).partnerRank k ↔
      φ.ForallExists

theorem exists_completeProfile_weakConverges_iff_forallExists (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (p : CompleteProfile N),
      N ≤ 3 * φ.numX + 4 * φ.numY + 12 * φ.clauses.length + 4 * k + 2 ∧
      (WeakConverges (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ φ.ForallExists) ∧
      (WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin N)) p.partnerRank k ↔ φ.Satisfiable) ∧
      ((∃ μ : Matching (Fin N), IsKStable (⊤ : SimpleGraph (Fin N)) p.partnerRank k μ) ↔ φ.Satisfiable)
```

In words:

- `weakConverges_pi2CompleteProfile_iff`: for each `k ≥ 2`, the complete profile converges
  weakly from EACH matching exactly when for each `x` some `y` makes the formula true.
  The number of agents is the one of `WeakProfilePi2.lean`.
- "If" is the lemma with the public statement for incomplete lists. Its two conditions
  are proved for each `k`-stable matching of the incomplete instance (for each `k ≥ 1`):
  each pad is matched to a pad; each vertex that is not a pad has at least `k` pads
  behind each of its other neighbours, so it would not gain `k` ranks with a single
  neighbour (H1), and two neighbours that are both single would block (H2).
- "Only if": the start matches each `p_v` to `t_v` or `f_v` by a bad `x` and leaves each
  other agent single. The ranks on these edges are the ranks of the incomplete lists (1
  or 2), so the edges stay also on the complete graph
  (`kReachable_preserves_top_k_edge`). A `k`-stable matching that is reached, with the
  pairs that are not edges removed, is `k`-stable in the incomplete instance
  (`isKStable_restrG_of_top`) and has the same pin edges; the public `pi2_isKStable_sound`
  then gives a `y`, which does not exist.
- `exists_isKStable_pi2CompleteProfile_iff`, `weakConvergesFromEmpty_pi2CompleteProfile_iff`:
  a `k`-stable matching exists, and is reached from the empty matching, exactly when the
  formula is satisfiable. `qFormulaFalseEx_complete_separates_convergence`: one formula for
  which the empty start converges and some start does not.

What this gives, with the two facts of `WeakProfilePi2.lean` that are not in Lean (the
problem "for each `x` some `y`" for 3-CNF is complete for `Π₂ᵖ`; polynomial-time instance
for a fixed `k`): for each fixed `k ≥ 2`, "does this profile converge weakly from each
start?" is `Π₂ᵖ`-hard also for COMPLETE lists. No upper bound is shown.

What this is, and what it is not (the judgments of the audit of this file):

- A short corollary of the two files, as it is meant to be: 645 lines, of which about 190
  prove again two facts that are private in `WeakProfilePi2.lean` (the pads in a `k`-stable
  matching; the start of the "only if" direction).
- The audit's complete search on the complete graph for `(x ∨ x ∨ x)` with `k = 2` (19
  agents) from the start of the Lean proof was stopped at 250,000 matchings (none
  `k`-stable); with the pads matched in pairs first it is complete: 18,516 matchings,
  none `k`-stable.
- `2 ≤ k` is needed for the edges `p_v f_v` (rank 2) and for the public statements. For
  `k = 1` the audit's program finds no stable matching at all on the complete instance
  of `(x ∨ x ∨ x)`.

**The shortest path to a `k`-stable matching can be exponentially long
(`ShortestPathExp.lean`).** For `k = 1`, when a stable matching exists, each matching has a
path of polynomial length to one (Diamantoudi, Miyagawa and Xue 2004; for marriage Roth and
Vande Vate 1990). For each `k ≥ 2` that fails, also for complete lists:

```lean
namespace Roommates.Convergence.ShortestPathExp

-- `CompleteProfile N`: complete lists on `Fin N`; `IsKDynamics … σ`: the matchings `σ 0, …, σ h`
-- are a sequence of `h` `k`-blocking moves (`Convergence/Defs.lean`).
theorem exists_completeProfile_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (p : CompleteProfile (14 * m + 4 * k + 5)) (μ₀ : Matching (Fin (14 * m + 4 * k + 5))),
      (∃ μ', KReachable ⊤ p.partnerRank k μ₀ μ' ∧ IsKStable ⊤ p.partnerRank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin (14 * m + 4 * k + 5))),
        IsKDynamics ⊤ p.partnerRank k σ → σ 0 = μ₀ →
          IsKStable ⊤ p.partnerRank k (σ (Fin.last h)) → 4 * 2 ^ m ≤ h)
```

In words:

- For each `m ≥ 1` and `k ≥ 2`: complete lists on `N = 14m + 4k + 5` agents and a matching
  `μ₀` such that (a) some `k`-stable matching is reached from `μ₀`, and (b) each sequence of
  `k`-blocking moves from `μ₀` that ends in a `k`-stable matching has at least `4 · 2^m`
  moves. For a fixed `k` that is exponential in `N`.
- The instance (`ExpV`, `expPref`, `expStart`; the statements on this vertex type are
  `exists_kStable_reachable_succ` and `exp_le_length_of_dynamics_to_kStable_succ`): `m`
  gadgets of 9 or 14 agents that work as the bits of a counter (a 6-cycle with two
  states, three agents of a wire to the next gadget, and from the second gadget on an
  entry agent and four agents with a 3-cycle), a top gadget of 7 agents, one more agent,
  and `4k + 2` padding agents in pairs that are each other's first choice. In the start
  exactly one agent is single, and the set of the proof keeps this: a move matches the
  single agent and makes one other agent single, so the place of the single agent works
  as a program counter.
- The proof of (b). A set of matchings is given by a local state for each gadget, with
  one single agent. A potential `Phi` is 0 at the start, grows by at most 1 with each
  move inside the set, and has the value `4 · 2^m` at the only state from which the top
  gadget lets the path go on to its end. A move that leaves the set in another way
  leads into one of three regions from which no `k`-stable matching is reached
  (`Dead_not_reach_kStable`), and no matching of the set is `k`-stable.
- The proof of (a) is an explicit path (the counter counts up, the top gadget changes its
  state, and a second pass reaches the end).

What this is, and what it is not (the judgments of the audit of this file):

- A lower bound. The exact least number of moves is not in Lean. Computed by complete
  searches, not in Lean: `26 · 2^(m−1) + 8m − 10` moves for `k = 2` and `m = 1, …, 12` (24, 58,
  118, 230, 446, …, 53,334), and the same values for `k = 3, 4, 5, 10` with small `m`.
- ONE start. For `m ≥ 2` a search finds matchings of this instance from which no `k`-stable
  matching is reached (25 of the 108 matchings reached for `m = 2`); the file does not
  prove that, and it says nothing on profiles that converge weakly from each start.
  So it does not decide whether "does this profile converge weakly from each start?" is
  in `Π₂ᵖ`; it shows that a path is not a short certificate for "from THIS start a
  `k`-stable matching is reached".
- Nothing for `k = 1` (the lists need `k ≥ 2`; a search finds no stable matching at all for
  `k = 1` on these lists, `m ≤ 4`). Nothing for `m = 0`. No statement on the complexity of
  a decision problem (for the question "from THIS start" see `ReachQBFIff.lean`, below).
- Not a corollary of `ExponentialLength.lean`: by the audit's search each matching of that
  instance has a path of at most `m + 1` moves to a stable matching (`m ≤ 5`).
- The file has 35 public theorems; 5 are the statements above and the count, 30 are
  helper lemmas (lists, ranks, 11 lemmas on levels) that could be private.

**For each `x` some `y`, at a bounded degree (`WeakProfileDegPi2.lean`).** The instance of
`WeakProfilePi2.lean` has pads that are adjacent to each vertex, and a vertex `t_v` or `f_v`
with one neighbour for each occurrence of its literal. This file has an instance of
maximum degree `4k + 3` for the same statement.

```lean
namespace Roommates.Convergence.WeakProfileDegPi2

-- `QFormula`, `ForallExists` are the ones of `WeakProfilePi2.lean`. `normBddX φ` is a formula of
-- the same type in which each literal of a variable `x` occurs one time.
theorem normBddX_forallExists (φ : QFormula) :
    (normBddX φ).ForallExists ↔ φ.ForallExists

-- The vertex type `DegPi2NormV φ k`, the graph `degPi2NormGraph` and the profile
-- `degPi2NormProfile` are defined in the file (the instance of `normBddX φ`).
theorem degPi2NormGraph_degree_le (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) (x : DegPi2NormV φ k) :
    ((degPi2NormGraph φ hk).neighborFinset x).card ≤ 4 * k + 3

theorem weakConverges_degPi2Norm_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (degPi2NormGraph φ (k := k) (by omega))
      (degPi2NormProfile φ (k := k) (by omega)).rank k ↔ φ.ForallExists
```

In words:

- The formula. `normBddX φ` keeps the variables `x`. For each `x_v` it has one more variable
  `z_v` of the second group, puts `z_v` in the place of each occurrence of `x_v` in a clause
  of `φ`, and adds the two clauses `(¬x_v ∨ z_v ∨ z_v)` and `(x_v ∨ ¬z_v ∨ ¬z_v)`, which say
  `z_v = x_v`. So each literal of an `x_v` occurs one time (`normBddX_xOccs_length_le_one`),
  the number of clauses grows by `2·numX` (`normBddX_clauses_length`), and
  `normBddX_forallExists`, `normBddX_satisfiable`: the formula keeps "for each `x` some `y`"
  and "satisfiable". (One more variable of the second group that is in no clause keeps
  the instance from being empty.)
- The instance: the three vertices `p_v, t_v, f_v` of `WeakProfilePi2.lean` for each `x_v`, with
  the instance of `WeakProfileDegNP.lean` for the second group and the clauses (a ring of
  groups of four vertices, one for each cycle or clause vertex), and for EACH vertex its
  own `4k − 2` pads `K_{2k−1,2k−1}`. `p_v` has degree `k + 1`; `t_v` and `f_v` have degree at
  most `2k` (`p_v`, one clause vertex, pads).
- `degPi2NormGraph_degree_le`: each vertex has degree at most `4k + 3`
  (`degPi2NormGraph_k2_degree_le`: at most 11 for `k = 2`). `card_DegPi2NormV_le`: at most
  `(4k − 1)·(143·numX + 20·numY + 60·clauses + 20)` vertices.
- `weakConverges_degPi2Norm_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when for each `x` some `y` makes the ORIGINAL formula true.
  `exists_isKStable_degPi2Norm_iff`, `weakConvergesFromEmpty_degPi2Norm_iff`: a `k`-stable
  matching exists, and is reached from the empty matching, exactly when the formula is
  satisfiable.
- The proof. "Only if" (`not_weakConverges_degPi2_of_not_forallExists`): as in
  `WeakProfilePi2.lean`, a start fixes a bad `x` with edges `p_v t_v` or `p_v f_v`, which no
  move removes (ranks 1 and 2), and `degPi2_isKStable_sound` reads a `y` from a `k`-stable
  matching. "If" (`weakConverges_degPi2_of_forallExists`): the pads are matched in their
  own groups; each single `p_v` is matched; the ring of groups of four becomes active,
  with the matched pins kept; each cycle and clause vertex becomes single; then the `x`
  of the pins gives a `y`, the `k`-stable matching of `(x, y)` is built, and the ring closes.

What this gives, with the facts of `WeakProfilePi2.lean` that are not in Lean (the problem
"for each `x` some `y`" for 3-CNF is complete for `Π₂ᵖ`; polynomial-time instance for a
fixed `k`): for each fixed `k ≥ 2`, "does this profile converge weakly from each start?"
is `Π₂ᵖ`-hard on graphs of maximum degree `4k + 3`. No upper bound is shown.

What this is, and what it is not (the judgments of the twenty-fourth audit):

- The audit found no short derivation from public theorems: the public `Π₂ᵖ` instance has
  no degree bound, and the public instance of maximum degree `4k + 3` has no vertices
  `p_v, t_v, f_v`. The file uses 14 theorems of `WeakProfileDegNP.lean` and 6 of
  `WeakProfilePi2.lean`; few lines are equal to lines of those files (60 and 170 of 4,038).
- For this statement at maximum degree `3k` see `WeakProfileDeg3kPi2.lean`, below (added
  on 2026-12-09). Open: maximum degree `2k` to `3k − 1` (always yes below `2k`; for the
  answer "NOT satisfiable" at maximum degree `2k` see `WeakProfileEachDeg.lean`, below).
  The audit's program finds
  the value `4k + 3` at one vertex of a clause gadget, as in `WeakProfileDegNP.lean`.
- Incomplete lists. `2 ≤ k` is needed for the edges `p_v f_v`.
- The file proves again (45 lines) a fact that is public in `WeakProfilePi2.lean`
  (`kReachable_preserves_top_k_edge`), and one of its imports is not used; 9 of the 31
  public theorems are helper lemmas.

**ONE profile from EACH start at maximum degree `2k` (`WeakProfileEachDeg.lean`).** Below
maximum degree `2k` each profile converges weakly from each start (`WeakHardnessDeg4.lean`),
and the instance of `WeakProfileDegCoNP.lean` has maximum degree `3k + 2`. This file has an
instance of maximum degree `2k` for the statement of `WeakProfileDegCoNP.lean`.

```lean
namespace Roommates.Convergence.WeakProfileEachDeg

-- `Formula`, `Satisfiable` are the ones of `Complexity/NPComplete.lean`; `normDRFormula φ` is the
-- normal form of `WeakProfileDegCoNP.lean`. The vertex type `Deg2kEachV`, the graph
-- `deg2kEachNormGraph` and the profile `deg2kEachNormProfile` are defined in the file.
theorem deg2kEachNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg2kEachV (normDRFormula φ) k) :
    ((deg2kEachNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 2 * k

theorem weakConverges_deg2kEach_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔
      ¬ φ.Satisfiable

theorem weakConvergesFromEmpty_deg2kEach (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConvergesFromEmpty (deg2kEachNormGraph φ (Nat.le_of_succ_le hk))
      (deg2kEachNormProfile φ (Nat.le_of_succ_le hk)).rank k
```

In words:

- The instance, for `m` clauses of the normal form: `53m + 1` gadget vertices (paths of 7
  vertices for the occurrences of the variables, clause vertices, a chain of AND gates,
  and ONE 3-cycle), and for EACH gadget vertex its own `4k − 2` pads `K_{2k−1,2k−1}`:
  `(4k − 1)(53m + 1)` vertices (`card_Deg2kEachNormV_eq`). The gadget part without the
  3-cycle has a colouring with 2 colours; ONE edge, with ranks 2 and 2, joins it to the
  3-cycle. There is no group of vertices that makes other vertices single (each other
  file of this library for each start has such groups).
- `deg2kEachNormGraph_degree_le`: each vertex has degree at most `2k`
  (`deg2kEachNormGraph_k2_degree_le`: at most 4 for `k = 2`).
- `weakConverges_deg2kEach_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when the ORIGINAL formula is NOT satisfiable.
  `weakConvergesFromEmpty_deg2kEach`, `exists_isKStable_deg2kEach`: for EACH formula the
  empty matching reaches a `k`-stable matching, and one exists.
- The proof. "Satisfiable ⇒ some start reaches none" (`not_weakConverges_of_exact21Sat`): for
  a satisfying assignment the file gives a start; the audit's complete search from that
  start finds 4 matchings, none of them `k`-stable. "Not satisfiable ⇒ each start
  converges" (`weakConverges_of_not_exact21Sat`): the file uses the public theorem for
  graphs with 2 colours (`weakConverges_of_two_coloring` of `BipartiteWeak.lean`) on the
  part with 2 colours, and the public pad lemma `padPool_stage1_lock` of
  `WeakProfileDegNP.lean`.

What this gives, with facts that are not in Lean ("is this 3-CNF formula NOT satisfiable"
is complete for coNP; polynomial-time instance for a fixed `k`): for each fixed `k ≥ 2`,
"does this profile converge weakly from each start?" is coNP-hard on graphs of maximum
degree `2k`, and the answer is always yes on graphs of maximum degree below `2k`. No upper
bound is shown.

What this is, and what it is not (the judgments of the twenty-fifth audit):

- The audit found no short derivation from public theorems: the public instance of maximum
  degree `3k + 2` has groups of four vertices that make other vertices single, and the
  public instance of maximum degree `2k` for the empty start has a start that reaches no
  `k`-stable matching (`WeakProfileEachStart.lean`). 356 of 2,757 lines are equal to lines
  of `WeakProfileDegNP.lean` or `WeakProfileDegCoNP.lean` (pad lemmas and wrappers).
- `2 ≤ k` is needed: at `k = 1` the audit's program finds a vertex of degree 3 and a
  satisfiable instance whose start converges.
- Open: the exact class at maximum degree `2k` (no upper bound better than PSPACE);
  NP-hardness, DP-hardness and `Π₂ᵖ`-hardness at maximum degree `2k` to `3k − 1` (at `3k`:
  `WeakProfileDeg3kNP.lean` and `WeakProfileDeg3kPi2.lean`, below).
- Incomplete lists. 10 of the 18 public theorems are helper lemmas.

**ONE profile from EACH start at maximum degree `3k`, the answer "satisfiable" (`WeakProfileDeg3kNP.lean`).**
The instance of `WeakProfileDegNP.lean` has maximum degree `4k + 3`: it has, for EACH vertex,
a group of four vertices that can make that vertex single. This file has an instance of
maximum degree `3k` for the same statement, with ONE group of 7 vertices and a chain.

```lean
namespace Roommates.Convergence.WeakProfileDeg3kNP

-- `Formula`, `Satisfiable` are the ones of `Complexity/NPComplete.lean`; `normDRFormula φ` is the
-- normal form of `WeakProfileDegCoNP.lean`. The vertex type `Deg3kV`, the graph `deg3kNPNormGraph`
-- and the profile `deg3kNPNormProfile` are defined in the file.
theorem deg3kNPNormGraph_degree_le (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg3kV (normDRFormula φ) k) :
    ((deg3kNPNormGraph φ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k

theorem weakConverges_deg3kNPNorm_iff (φ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kNPNormGraph φ (Nat.le_of_succ_le hk))
      (deg3kNPNormProfile φ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable

-- The pair: `deg3kDPGraph φ ψ` is the disjoint sum of this instance for `φ` and the instance of
-- `WeakProfileEachDeg.lean` for `ψ`.
theorem deg3kDPGraph_degree_le (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k)
    (v : Deg3kDPV φ ψ k) :
    ((deg3kDPGraph φ ψ (Nat.le_of_succ_le hk)).neighborFinset v).card ≤ 3 * k

theorem weakConverges_deg3kDP_iff (φ ψ : Roommates.Complexity.Formula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kDPGraph φ ψ (Nat.le_of_succ_le hk))
      (deg3kDPProfile φ ψ (Nat.le_of_succ_le hk)).rank k ↔
      φ.Satisfiable ∧ ¬ ψ.Satisfiable
```

In words:

- The instance, for `m` clauses of the normal form: a formula part that has a colouring
  with 2 colours (paths of 7 vertices for the occurrences of the variables, pairs of wire
  vertices, clause vertices, a chain of AND gates, one vertex `inv`); a core of 7 vertices
  (a 3-cycle `cyc 0, 1, 2` and four vertices `trig 0, …, 3`); a chain of `28m − 1` pairs
  `cy j, cx j` that starts at the core, where `cx j` is the first choice of one vertex of
  the formula part (its target); for each of these `121m + 4` vertices its own `4k − 2`
  pads `K_{2k−1,2k−1}`, and one more group of pads for `trig 0`:
  `(4k − 1)(121m + 4) + (4k − 2)` vertices (`card_Deg3kNPNormV_eq`).
- How a vertex is made single: the core frees the first pair of the chain (8 moves); the
  free pair goes along the chain to the place `j` (2 moves for each step); there `cx j`
  takes its target, and the partner of the target becomes single; then the chain closes
  again. No edge between two vertices that are not pads has both ranks at most `k` (the
  audit's program on the Lean lists), so no start can fix a wrong assignment for ever.
- `deg3kNPNormGraph_degree_le`: each vertex has degree at most `3k`
  (`deg3kNPNormGraph_k2_degree_le`: at most 6 for `k = 2`). On the Lean lists only `trig 0`
  has degree `3k`, each other vertex that is not a pad has degree at most `2k + 1`, and a
  pad at most `2k` (the audit's program; these finer bounds are not theorems).
- `weakConverges_deg3kNPNorm_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from EACH
  acceptable matching exactly when the ORIGINAL formula is satisfiable.
  `exists_isKStable_deg3kNPNorm_iff`, `weakConvergesFromEmpty_deg3kNPNorm_iff`: a `k`-stable
  matching exists, and is reached from the empty matching, exactly when the formula is
  satisfiable.
- The proof. "Only if": a `k`-stable matching gives a satisfying assignment; so with no
  satisfying assignment there is no `k`-stable matching and no start converges. "If", in
  stages: the pads are matched in their own groups; the chain closes; the core comes to
  its working state, or the matching is `k`-stable already; each target is made single
  in turn, so the formula part becomes empty; the `k`-stable matching of a satisfying
  assignment is built; the core and the chain come to rest.
- The pair (`deg3kDPGraph`, `deg3kDPProfile`): the disjoint sum of this instance for `φ` and
  the instance of `WeakProfileEachDeg.lean` for `ψ` (maximum degree `2k`), with the sum
  lemma of `WeakProfileSum.lean`. `weakConverges_deg3kDP_iff`: each start converges exactly
  when `φ` is satisfiable and `ψ` is not; `deg3kDPGraph_degree_le`: maximum degree `3k`.

What this gives, with facts that are not in Lean (3-SAT is NP-complete; the pair problem
is complete for the class DP: Papadimitriou and Yannakakis 1984; polynomial-time
instances for a fixed `k`): for each fixed `k ≥ 2`, "does this profile converge weakly
from each start?" is NP-hard and DP-hard on graphs of maximum degree `3k` (6 for `k = 2`).
It is coNP-hard at maximum degree `2k` (`WeakProfileEachDeg.lean`), and the answer is
always yes below `2k`. No upper bound is shown.

What this is, and what it is not (the judgments of the twenty-ninth audit):

- The statement for "satisfiable" is not a short corollary of public theorems (the audit
  found no derivation): the public instance for it has a group of four vertices for each
  vertex. The pair statement IS a short corollary (one line from the sum lemma). 1,341
  of the 6,972 lines are in declarations that are close to `WeakProfileEachDeg.lean` (the
  formula part).
- `2 ≤ k` is needed: at `k = 1` one vertex has degree 4, and satisfiable instances have no
  1-stable matching (the audit's program).
- Open: the same two statements at maximum degree `2k` to `3k − 1`; the exact class (no
  upper bound better than PSPACE). For `Π₂ᵖ`-hardness at maximum degree `3k` see
  `WeakProfileDeg3kPi2.lean`, below (added on 2026-12-09).
- Incomplete lists. 7 of the 23 public theorems are helper lemmas; 4 small private lemmas
  repeat private lemmas of public files.
- The worker's own test program has another order of the targets along the chain than
  the Lean lists (420 of 28,842 vertices differ). The audit's tests are on the Lean
  lists.

**ONE profile from EACH start at maximum degree `3k`, the answer "for each value of the first group some value of the second" (`WeakProfileDeg3kPi2.lean`).**
The instance of `WeakProfileDegPi2.lean` has maximum degree `4k + 3` and needs a normal form
of the formula. This file has an instance of maximum degree `3k` for the same statement,
for each formula, built on the instance of `WeakProfileDeg3kNP.lean`.

```lean
namespace Roommates.Convergence.WeakProfileDeg3kPi2

-- `QFormula`, `ForallExists`, `Satisfiable` are the ones of `WeakProfilePi2.lean`. The vertex type
-- `Deg3kPi2V`, the graph `deg3kPi2Graph` and the profile `deg3kPi2Profile` are defined in the file.
theorem card_Deg3kPi2V_eq (φ : QFormula) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Deg3kPi2V φ k) =
      (4 * k - 1) * (121 * (2 * φ.numX + φ.clauses.length + 1) + 4 + 3 * φ.numX) +
      (4 * k - 2)

theorem deg3kPi2Graph_degree_le (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) (v : Deg3kPi2V φ k) :
    ((deg3kPi2Graph φ (by omega)).neighborFinset v).card ≤ 3 * k

theorem weakConverges_deg3kPi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    WeakConverges (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
      (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k ↔
      φ.ForallExists

theorem exists_isKStable_deg3kPi2_iff (φ : QFormula) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ : Matching (Deg3kPi2V φ k),
      IsKStable (deg3kPi2Graph φ (Nat.le_of_succ_le hk))
        (deg3kPi2Profile φ (Nat.le_of_succ_le hk)).rank k μ) ↔
      φ.Satisfiable
```

In words:

- The formula (`QFormula` of `WeakProfilePi2.lean`: `numX` variables `x` of the first group,
  `numY` variables `y` of the second group, clauses of 3 literals) is first changed
  (`qToDR`): each variable `x_v` gets a copy `z_v`; there is one more variable `d`; for each
  `v` there are the two clauses `(d ∨ z_v ∨ z_v)` and `(d ∨ ¬z_v ∨ ¬z_v)`; then each clause of
  the formula, with `z_v` in the place of `x_v`; then `(d ∨ d ∨ d)`.
- The instance: the instance of `WeakProfileDeg3kNP.lean` for the changed formula, and for
  each `v` three vertices `p_v, t_v, f_v` with their own pads. In the first clause of `v` the
  place of the literal `d` is given to `t_v`, and in the second clause to `f_v`.
  `card_Deg3kPi2V_eq`: `(4k − 1)(121(2·numX + m + 1) + 4 + 3·numX) + (4k − 2)` vertices, `m` =
  the number of clauses.
- How a start fixes `x`: `p_v` has `t_v` as its first choice and `f_v` as its second, and
  `t_v` and `f_v` have `p_v` as their first choice. So both ranks of the edge `p_v t_v`, and of
  the edge `p_v f_v`, are at most `k` (this needs `k ≥ 2`), and no move removes such an
  edge. With the edge `p_v t_v` the first clause of `v` cannot use the place of `d`, so
  `z_v` is true in each `k`-stable matching that is reached; with `p_v f_v`, `z_v` is false.
- `deg3kPi2Graph_degree_le`: each vertex has degree at most `3k` (`deg3kPi2Graph_k2_degree_le`:
  at most 6 for `k = 2`). On the Lean lists only `trig 0` has degree `3k`, `p_v` has degree
  `k + 1`, and `t_v` and `f_v` have degree `2k` (the audit's program; these finer values are
  not theorems).
- `weakConverges_deg3kPi2_iff`: for each `k ≥ 2` and each formula `φ` (no normal form is
  needed), a `k`-stable matching is reached from EACH acceptable matching exactly when for
  each assignment of `x` some assignment of `y` satisfies each clause (`φ.ForallExists`).
  `exists_isKStable_deg3kPi2_iff`: a `k`-stable matching exists exactly when the formula is
  satisfiable.
- The proof. "Only if": for an `x` with no `y`, the start that has only the pin edges of `x`
  reaches no `k`-stable matching: the pin edges stay, and a `k`-stable matching with them
  gives a `y`. "If", in stages: the pads are matched in their own groups; each `p_v` that is
  single takes `t_v` (the pin edges of the start stay, so `x` is fixed); the chain closes;
  the core comes to its working state, or the matching is `k`-stable already; each target
  is made single in turn; the `k`-stable matching of a `y` for this `x` is built; the core
  and the chain come to rest.

What this gives, with facts that are not in Lean (the problem "for each `x` some `y`" for
3-CNF formulas is complete for the class `Π₂ᵖ`: Stockmeyer 1976, Wrathall 1976;
polynomial-time instances for a fixed `k`): for each fixed `k ≥ 2`, "does this profile
converge weakly from each start?" is `Π₂ᵖ`-hard on graphs of maximum degree `3k` (6 for
`k = 2`). The instance of `WeakProfileDegPi2.lean` gave this at maximum degree `4k + 3`. No
upper bound better than PSPACE is shown, so the exact class is open. For `k = 1` the
question is polynomial.

What this is, and what it is not (the judgments of the thirtieth audit):

- The statement is not a short corollary of public theorems (the audit found no
  derivation): the pin vertices change lists inside the instance of
  `WeakProfileDeg3kNP.lean`, and the stages are proved again with the pin edges. 56 private
  lemmas (3,154 of the 7,216 lines of the audited file) are adaptations of private lemmas
  of that file; 1,079 of its 5,697 lines of more than 25 characters are equal word for
  word.
- `2 ≤ k` is needed: at `k = 1` a vertex has degree 4, the edge `p_v f_v` is not fixed, and
  the audit's instances have no 1-stable matching (the audit's program).
- With no variable in the first group the statement agrees with `WeakProfileDeg3kNP.lean`:
  both say "satisfiable".
- Open: `Π₂ᵖ`-hardness, NP-hardness and DP-hardness at maximum degree `2k` to `3k − 1`; the
  exact class (no upper bound better than PSPACE).
- Incomplete lists. The 8 public theorems are end statements; each helper lemma is private.

**ONE profile from a GIVEN start: quantified formulas (`ReachQBFDefs.lean` to `ReachQBFIff.lean`).**
`ShortestPathExp.lean` has a start whose shortest path to a `k`-stable matching is
exponentially long. These seven files have, for each quantified Boolean formula, a profile
and a start from which a `k`-stable matching is reached exactly when the formula is true.

```lean
namespace Roommates.Convergence.ReachQBF

/-- Quantifier kind in a prenex prefix. -/
inductive Quant where
  | all
  | ex
  deriving DecidableEq, Repr

/-- A quantified Boolean formula in prenex CNF: a list of quantifiers `qprefix` and a list of
clauses, each a list of literals `(var, polarity)`. -/
structure QBF where
  qprefix : List Quant
  clauses : List (List (Fin qprefix.length × Bool))

/-- Evaluate a single clause under a Boolean assignment. -/
def evalClause {n : ℕ} (a : Fin n → Bool) (cl : List (Fin n × Bool)) : Bool :=
  cl.any fun lit => a lit.1 == lit.2

/-- Evaluate a CNF matrix under a Boolean assignment. -/
def evalMatrix {n : ℕ} (a : Fin n → Bool) (cls : List (List (Fin n × Bool))) : Bool :=
  cls.all (evalClause a)

/-- Recursive evaluation over a quantifier prefix `qs`. -/
def evalPrefix : (qs : List Quant) → ((Fin qs.length → Bool) → Bool) → Bool
  | [], f => f (fun i => Fin.elim0 i)
  | .all :: qs, f =>
      evalPrefix qs (fun a => f (Fin.cases false a)) &&
      evalPrefix qs (fun a => f (Fin.cases true a))
  | .ex :: qs, f =>
      evalPrefix qs (fun a => f (Fin.cases false a)) ||
      evalPrefix qs (fun a => f (Fin.cases true a))

/-- Truth value of a quantified CNF formula `Φ : QBF`. -/
def QBF.eval (Φ : QBF) : Bool :=
  evalPrefix Φ.qprefix (fun a => evalMatrix a Φ.clauses)

-- `QBF.size Φ` is the number of variables + clauses + literals + 1. The vertex type `QBFV Φ k`,
-- the graph `qbfGraph`, the profile `qbfProfile` and the start `qbfStart` are defined in
-- `ReachQBFDefs.lean`.
theorem card_QBFV_le (Φ : QBF) (k : ℕ) :
    Fintype.card (QBFV Φ k) ≤ 104 * Φ.size + 4 * k

theorem qbfStart_isAcceptable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsAcceptable (qbfGraph Φ hk) (qbfStart Φ k)

-- `ReachQBFIff.lean`:
theorem reach_qbf_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ' ∧
           IsKStable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k μ') ↔ Φ.eval = true
```

In words:

- The formula: a prefix of quantifiers (the first one is the outer one) and a list of
  clauses. `eval` is its truth value (an empty clause is false; no clause is true). The
  first file has checks of `eval` on families of formulas and against the formula type of
  `WeakProfilePi2.lean` (`qbf_eval_qFormulaToQBF`).
- The instance is a machine with ONE single agent. The formula becomes a program
  (`compileProg`): for `∃x` a choice between two values; for `∀x` a module that runs its
  body with `x = 0`, changes `x`, and runs the body again with `x = 1`; a clause is a
  choice of one of its literals, which a port reads. A variable is an even cycle with two
  matchings (its two values); a port reads it or changes it. The place of the single
  agent is the program counter; a module has a forward phase and a return phase. A move
  that does not follow the program leads into a cycle of 4 agents (`SinkV`) in which the
  single agent turns with no end. `4(k − 1)` padding agents, in pairs that are each
  other's first choice, make the gaps of `k` ranks. In the start `qbfStart` each module
  and each variable is at rest and the first agent of the root is single.
- `card_QBFV_le`: at most `104 · size + 4k` agents. The construction is computable and does
  not use `eval`.
- `reach_qbf_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from `qbfStart` exactly
  when the formula is true (`reach_qbf_2_iff` for `k = 2`).
- The proof. "True ⇒ reached" (`reach_qbf_complete`, `ReachQBF.lean`): an explicit path by
  recursion on the program (`mod_exec_and_unwind`), which reads the values of the `∃`
  variables from `eval`; the end matching has no `k`-blocking pair (`root_fin_stable`).
  "Reached ⇒ true" (`reach_qbf_sound'`): a set `Inv` of matchings, given by a table of
  local states for each module, each variable and the root, with exactly one single
  agent (`inv_unique_single`); the start is in it (`inv_start`); no move makes two agents
  single (`inv_no_double_divorce`); each move stays in it (`inv_step`, with one lemma for
  each kind of place of the single agent); and a matching of the set with no
  `k`-blocking pair is the end of a run of the program that is correct for the formula
  (`inv_stable`, `modSound_compileProg_eval`).

What this gives, with facts that are not in Lean (the truth of quantified Boolean formulas
of this form is complete for PSPACE: Stockmeyer and Meyer 1973; the instance is built in
polynomial time for a fixed `k`): for each fixed `k ≥ 2`, the question "from THIS matching,
can `k`-blocking moves reach a `k`-stable matching?" is PSPACE-hard. It is in PSPACE by a
search in polynomial space (Savitch 1970; not in Lean), so with these facts it is complete
for PSPACE. For `k = 1` the question is polynomial (a path exists exactly when a stable
matching exists: Diamantoudi, Miyagawa and Xue 2004; Irving 1985).

What this is, and what it is not (the judgments of the two audits of these files):

- ONE start. The files say nothing on "from EACH start" (`WeakConverges`): that question
  stays `Π₂ᵖ`-hard and in PSPACE.
- Incomplete lists (for complete lists see `ReachQBFComplete.lean`, below). No bound on the
  degree: an agent that is not a padding agent has
  degree at most `4k + 2`, and the `4(k − 1)` padding agents are shared, so their degree
  grows with the formula (the audits' programs); for an instance of maximum degree
  `4k + 2` see `ReachQBFDeg.lean`, and for one of maximum degree `3k` see
  `ReachQBFLow.lean`, below.
- `2 ≤ k` is needed: at `k = 1` there is no padding agent and both directions fail on the
  audit's instances. `k` is fixed: the number of agents grows with `k`, so `k` written in
  binary is not covered.
- The audits found no short derivation from public theorems (`ShortestPathExp.lean` is one
  fixed counter with no formula). The files use 31 public constants.
- The existential form `exists_profile_start_reach_kStable_iff_qbf` alone does not say that
  the instance is computed from the formula; `reach_qbf_iff` names the instance.
- 369 theorems are public in the seven files: 7 end statements, 84 lemmas that another of
  the seven files uses, and 278 that only their own file uses and that could be private.

**ONE profile from a GIVEN start, COMPLETE lists (`ReachQBFComplete.lean`).** A corollary of
the seven files above. Each list of the instance is continued by the agents that are not
in it, in one fixed order (`masterCompleteProfile` of `WeakProfileCoNPComp.lean`); the start
is the same.

```lean
namespace Roommates.Convergence.ReachQBFComplete

-- `qbfCompProfile Φ hk` is the profile on `⊤` whose lists are the lists `qbfPref Φ k` of the seven
-- files, each continued by the other agents in the order `allQBFV Φ k`.
theorem kReachable_qbfComp_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (μ' : Matching (QBFV Φ k)) :
    KReachable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k (qbfStart Φ k) μ' ↔
    KReachable (qbfGraph Φ hk) (qbfProfile Φ hk).rank k (qbfStart Φ k) μ'

theorem reach_qbfComp_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k
             (qbfStart Φ k) μ' ∧
           IsKStable (⊤ : SimpleGraph (QBFV Φ k)) (qbfCompProfile Φ hk).rank k μ') ↔
      Φ.eval = true
```

In words:

- A general lemma (`isKBlockingPair_masterComplete_iff`), for lists with no repeat and their
  completion by a master list. Let a matching be acceptable for the incomplete lists,
  with at most one single agent `x`, such that each agent in the last `k − 1` places of the
  list of `x` has its partner at rank at most `k`. Then a pair is `k`-blocking in the
  complete profile exactly when it is `k`-blocking in the incomplete one. (An agent that
  is matched does not gain by an agent below its list. The rank of "single" goes from the
  length of the list + 1 to the number of agents, so the single agent gains more than
  before, but that matters only for the last `k − 1` agents of its list.) So one move, and
  "no `k`-blocking pair", are the same in both profiles (`kBlockingStep_masterComplete_iff`,
  `isKStable_masterComplete_iff`), and for a set of matchings that the incomplete moves
  keep, the same matchings are reached (`kReachable_masterComplete_iff_of_inv`,
  `reach_kStable_masterComplete_iff_of_inv`).
- The instance. The list of each agent that is not a padding agent ends with `k − 1`
  padding agents, and a matching of the set `Inv` of the seven files has one single agent
  and each padding agent with its mate at rank 1. So the lemma holds for each matching
  that is reached from the start.
- `kReachable_qbfComp_iff`: the set reached from the start is the same with complete lists
  and with the incomplete lists. `reach_qbfComp_iff`: for each `k ≥ 2`, a `k`-stable matching
  is reached from the start with COMPLETE lists exactly when the formula is true
  (`reach_qbfComp_2_iff` for `k = 2`). `reach_qbfCompleteProfile_iff`: the same on
  `CompleteProfile N`, `N` the number of agents (a copy along a numbering of the agents;
  that copy is not computable in Lean, the lists `qbfCompPref` are).

What this gives, with the facts named for the seven files: for each fixed `k ≥ 2`, "from
THIS matching, can `k`-blocking moves reach a `k`-stable matching?" is PSPACE-hard also
for complete lists.

What this is, and what it is not (the judgments of the audit of this file):

- A short corollary by design. The audit found no derivation from the public lemmas of
  `WeakProfileCoNPComp.lean` alone (they are for each start or the empty start, and in one
  direction).
- The condition on the last `k − 1` places is stronger than needed (the audit gives a
  weaker exact form); it is the form that the instance satisfies.
- ONE start; no bound on the degree (complete lists); `k` fixed.
- The existential form `exists_completeProfile_start_reach_kStable_iff_qbf` alone does not
  name the instance; `reach_qbfComp_iff` does.
- The file repeats private lemmas of `WeakProfileCoNPComp.lean` (about 130 lines): a private
  lemma cannot be imported.

**ONE profile from a GIVEN start at maximum degree `4k + 2` (`ReachQBFDeg.lean`).** A corollary
of the seven files. In their instance the `4(k − 1)` padding agents are in the lists of
many agents. Here each agent that is not a padding agent has its OWN `4(k − 1)` padding
agents.

```lean
namespace Roommates.Convergence.ReachQBFDeg

-- The vertex type `QBFDegV Φ k = CoreV Φ ⊕ (CoreV Φ × PadV k)`, the graph `qbfDegGraph`, the profile
-- `qbfDegProfile` and the start `qbfDegStart` are defined in the file.
theorem qbfDegGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFDegV Φ k) :
    (qbfDegGraph Φ hk).degree u ≤ 4 * k + 2

theorem card_QBFDegV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFDegV Φ k) ≤ (4 * k - 3) * 104 * Φ.size

theorem reach_qbfDeg_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k (qbfDegStart Φ k) μ' ∧
           IsKStable (qbfDegGraph Φ hk) (qbfDegProfile Φ hk).rank k μ') ↔ Φ.eval = true
```

In words:

- A general lemma (`reach_kStable_privPad_iff`), for lists on agents of two kinds, `C` and
  padding agents `P`, in which each padding agent has its mate first in its list. The
  second system has the agents of `C` and one copy `(c, p)` of each padding agent for each
  agent `c` of `C`: the list of `c` is its old list with each `p` replaced by `(c, p)`, and
  the list of `(c, p)` is its mate `(c, mate p)` and then `c` (when `p` is in the list of
  `c`). For `k ≥ 1` and a start in which each padding agent is with its mate, a `k`-stable
  matching is reached in the second system (from the start with the same pairs on `C`)
  exactly when one is reached in the first. (A padding agent that is with its first
  choice never moves, so each move is a pair of agents of `C`, and those see the same
  ranks in both systems.)
- The instance: the lists of the seven files with private padding agents; the start has
  the same pairs. `qbfDegGraph_degree_le`: each vertex has degree at most `4k + 2`
  (`qbfDegGraph_2_degree_le`: 10 for `k = 2`); a padding agent has degree 1 or 2.
  `card_QBFDegV_le`: at most `(4k − 3) · 104 · size` agents.
- `reach_qbfDeg_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from the start
  exactly when the formula is true (`reach_qbfDeg_2_iff` for `k = 2`).

What this gives, with the facts named for the seven files: for each fixed `k ≥ 2`, "from
THIS matching, can `k`-blocking moves reach a `k`-stable matching?" is PSPACE-hard already
on graphs of maximum degree `4k + 2` (10 for `k = 2`).

What this is, and what it is not (the judgments of the audit of this file):

- A short corollary by design; no part of it is in the other files of this library.
- The lemma is for ONE start that pairs each padding agent with its mate. It gives
  nothing for EACH start: a start can match a private padding agent to its owner and
  leave the mate single, and then no move changes that for `k ≥ 2` (the audit's example
  on 5 agents). The files for each start at a bounded degree have larger groups of
  padding agents for that reason.
- The value `4k + 2` is attained at one agent of the module of a `∀` variable; with no `∀`
  the maximum degree is at most `4k`.
- For maximum degree `3k` see `ReachQBFLow.lean`, below (added on 2026-12-09), and for
  maximum degree `2k + 1` see `ReachQBFLower.lean`, below (added on 2026-12-10). Below `2k`
  each profile converges weakly from each start; at `2k` see `ReachDeg2kShort.lean`,
  below. Open: `k` written in binary. Incomplete lists (complete lists and a bounded
  degree are not both possible).

**ONE profile from a GIVEN start at maximum degree `3k` (`ReachQBFLowSplit.lean`, `ReachQBFLowInst.lean`, `ReachQBFLow.lean`).**
In the instance of `ReachQBFDeg.lean`, 8 kinds of agent have a degree above `3k`. Here each
such agent becomes a chain: `r + 1` "piece" vertices with `r` "wire" vertices between them
(`r = 3` for one kind, `r = 1` for the seven others). Each neighbour of the old agent is in
the list of exactly one piece, in the old order, and has that piece in its own list in
the place of the old agent. The list of a wire vertex is: the piece before it, `k − 1`
padding agents, the piece after it, `k − 1` padding agents.

```lean
namespace Roommates.Convergence.ReachQBFLow

-- The vertex type `QBFLowV Φ k`, the graph `qbfLowGraph`, the profile `qbfLowProfile` and the start
-- `qbfLowStart` are defined in `ReachQBFLow.lean`.
theorem qbfLowGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFLowV Φ k) :
    (qbfLowGraph Φ hk).degree u ≤ 3 * k

theorem card_QBFLowV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFLowV Φ k) ≤ (4 * k - 3) * 728 * Φ.size

theorem reach_qbfLow_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k (qbfLowStart Φ hk) μ' ∧
           IsKStable (qbfLowGraph Φ hk) (qbfLowProfile Φ hk).rank k μ') ↔ Φ.eval = true
```

In words:

- A general lemma (`SplitSpec.reach_kStable_split_iff`, in `ReachQBFLowSplit.lean`), for
  lists on agents of two kinds, `C` and padding agents `P`, with `k ≥ 2`. The data
  `SplitSpec` (35 fields) say how each agent of `C` is cut: its number of wire vertices,
  the piece of each neighbour, the padding agents of the pieces and of the wire
  vertices, and conditions on the ranks. The hypothesis `SplitInv` is an invariant of the
  matchings that are reached from the start in the FIRST system: each is acceptable;
  exactly one agent of `C` is single; each padding agent is with its mate; no
  `k`-blocking pair has two matched agents; and a condition on the ranks of two
  neighbours in different pieces.
  Then a `k`-stable matching is reached in the cut system (from the start with the same
  pairs, the pieces and wire vertices of each chain paired along the chain) exactly
  when one is reached in the first system. In the proof a move of the first system
  becomes a short sequence of moves along a chain (the file calls the states in
  between "wave" matchings); in each state in between some pair is `k`-blocking, so the
  cut system cannot stop there (the audit's reading of the proof).
- `ReachQBFLowInst.lean`: the data for the instance of the seven files (`qbfSplitSpec`), and
  the invariant from the public invariant `Inv` of `ReachQBFSoundInv.lean` (`qbfSplitInv`).
  `qbfSplitCorePref_length_le`: each list of a piece, of a wire vertex and of an agent that
  is not cut has at most `3k` entries. `reach_qbfSplit_iff`: the statement for the cut
  system with shared padding agents.
- `ReachQBFLow.lean`: the private padding agents of `ReachQBFDeg.lean`
  (`reach_kStable_privPad_iff`) on the cut system. `qbfLowGraph_degree_le`: each vertex has
  degree at most `3k` (`qbfLowGraph_2_degree_le`: 6 for `k = 2`); a wire vertex has degree
  `2k`, a padding agent 1 or 2 (the audit's programs). `card_QBFLowV_le`: at most
  `(4k − 3) · 728 · size` vertices.
- `reach_qbfLow_iff`: for each `k ≥ 2`, a `k`-stable matching is reached from the start
  exactly when the formula is true (`reach_qbfLow_2_iff` for `k = 2`).

What this gives, with the facts named for the seven files: for each fixed `k ≥ 2`, "from
THIS matching, can `k`-blocking moves reach a `k`-stable matching?" is PSPACE-hard already
on graphs of maximum degree `3k` (6 for `k = 2`).

What this is, and what it is not (the judgments of the audit of these files):

- A result of its own, not a short corollary. It uses the instance and the start of
  the seven files, their invariant, `reach_qbf_iff` and `reach_kStable_privPad_iff`; the cut
  and its proof (6,039 lines in the two lower files) are in these files only.
- The general lemma is for systems in which one agent is single at a time and no
  `k`-blocking pair has two matched agents (the conditions of `SplitInv`). It is not a
  lemma for each list system.
- ONE start. The files say nothing on "from EACH start".
- 84 of the 92 public theorems are helper lemmas of the two lower files (code, not
  changed).
- The count is an upper bound with room: for the audit's 50 formulas at `k = 2` the
  bound is 15 to 112 times the true number of vertices. In the audit's 16 instances,
  one of the four groups of padding agents of each vertex is in no list of a piece, a
  wire vertex or an agent that is not cut (those padding agents have degree 1).
- The degree `3k` is attained in each tested instance. This cut does not go below `3k`:
  12 kinds of agent that are not cut, and the pieces in the middle of a chain, have
  three groups of neighbours, each with `k − 1` padding agents after it.
- `2 ≤ k` is needed: at `k = 1` there is no padding agent, and for the audit's false
  formula a 1-stable matching is reached.
- For maximum degree `2k + 1` see `ReachQBFLower.lean`, below (added on 2026-12-10; another
  instance, not a cut of this one). Below `2k` each profile converges weakly from each
  start; at `2k` see `ReachDeg2kShort.lean`, below. Open: `k` written in binary.
  Incomplete lists (complete lists and a bounded degree are not both possible).

**ONE profile from a GIVEN start at maximum degree `2k + 1` (`ReachQBFLower.lean` and seven files with its parts, added on 2026-12-10).**
The statement of `ReachQBFLow.lean` at maximum degree `2k + 1` (5 for `k = 2`). The instance
is not a cut of the instance of the files above: it is a circuit of its own, in which each
core agent has at most 2 "in" neighbours and at most 2 "out" neighbours.

```lean
namespace Roommates.Convergence.ReachQBFLower

-- The vertex type `QBFLowerV Φ k`, the graph `qbfLowerGraph`, the profile `qbfLowerProfile` and the
-- start `qbfLowerStart` are defined in `ReachQBFLower.lean`.
theorem qbfLowerGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : QBFLowerV Φ k) :
    (qbfLowerGraph Φ k).degree u ≤ 2 * k + 1

theorem card_QBFLowerV_le (Φ : QBF) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (QBFLowerV Φ k) ≤ (2 * k - 1) * 350 * Φ.size

theorem reach_qbfLower_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    (∃ μ', KReachable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k (qbfLowerStart Φ k) μ' ∧
           IsKStable (qbfLowerGraph Φ k) (qbfLowerProfile Φ k).rank k μ') ↔ Φ.eval = true
```

In words:

- A general construction (`ReachQBFLowerHT.lean`, `HTGraph`): each core agent has at most
  four core neighbours in four places, `si` and `wi` ("in"), `lo` and `hi` ("out"). Its list
  is `si, wi`, then `k − 1` padding agents (`k − 2` when `wi` and `lo` are both there), then
  `lo, hi`, then `k − 1` padding agents: at most `2k + 1` entries. For each `k ≥ 2` the
  `k`-blocking pairs of two core agents are given by ONE relation with no `k` in it
  (`HTWants`, `htWants_iff_listRank`). With the private padding agents of `ReachQBFDeg.lean`:
  `ht_reach_kStable_priv_iff`, `htPrivGraph_degree_le`.
- The circuit of a formula (`ReachQBFLowerDefs.lean`): the formula becomes a program (the
  type `Prog` of `ReachQBFDefs.lean`) by a recursion on its prefix and its clauses, and
  each part of the program becomes a gadget (a "call" gadget of 42 agents, a port of 8
  agents, a ring of agents for each variable, a controller for `∀`). In each reached
  matching ONE core agent is single; in a reached `k`-stable matching it is the agent
  `fin0`.
- `lower_completeness` (`ReachQBFLowerComp.lean`): for a true formula a `k`-stable matching
  is reached. `lower_soundness` (`ReachQBFLowerSound.lean`, with `ReachQBFLowerSoundCall.lean`
  and `ReachQBFLowerSoundBit.lean`): if a `k`-stable matching is reached, the formula is
  true. `ReachQBFLowerCallAuto.lean` is a table of the 162 states of the call gadget; a
  program wrote this file, and Lean checks each row of the table by `decide`.
- `qbfLowerGraph_degree_le`: each vertex has degree at most `2k + 1`. `card_QBFLowerV_le`: at
  most `(2k − 1) · 350 · Φ.size` vertices (the bound of the instance at `3k` is
  `(4k − 3) · 728 · Φ.size`).
- `reach_qbfLower_iff`: the equivalence. `exists_deg2k1_profile_start_reach_kStable_iff_qbf`:
  the count, the degree and the equivalence as one statement. The forms for `k = 2`
  (maximum degree 5, at most `1050 · Φ.size` vertices).

What the files give together, for ONE profile with a GIVEN start and each fixed `k ≥ 2`
(each part is a Lean statement): below maximum degree `2k` a `k`-stable matching is
reached from each start; at maximum degree `2k` each reached matching is reached by at
most `n³` moves (`ReachDeg2kShort.lean`), and there is a reduction from 3-SAT
(`WeakProfileDeg2k.lean`); at maximum degree `2k + 1` there is a reduction from quantified
Boolean formulas. With the facts that are NOT in Lean (the truth of a quantified Boolean
formula is PSPACE-complete: Stockmeyer and Meyer 1973; 3-SAT is NP-complete; each
instance is made in polynomial time for a fixed `k`; a sequence of moves is checked in
polynomial time; a search in polynomial space: Savitch 1970), the question "is a
`k`-stable matching reached from this matching?" is NP-complete at maximum degree `2k`
and PSPACE-complete at each maximum degree from `2k + 1`. So, unless NP = PSPACE, no such
reduction from quantified Boolean formulas exists at maximum degree `2k`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- ONE profile and ONE given start. Nothing for the question "from EACH start".
- Each fixed `k ≥ 2` (or `k` written in unary); `2 ≤ k` is a hypothesis. For `k = 1` the
  question is polynomial (the header of `ReachQBFLower.lean` names the sources).
  Incomplete lists.
- An instance of its own and a proof of its own: the eight files import `ReachQBFDeg.lean`
  (the types `QBF` and `Prog`, the private padding agents) and no file of the instance at
  `3k`.
- The instance does not use the truth of the formula: of the 220 definitions of the eight
  files, 2 have the evaluation of a formula in their text, and neither is among the 55
  definitions that the graph, the profile and the start use (a program of the
  supervisor; the two are tools of the proof).
- What was read: by the record of its session the audit opened 3,581 of the 22,230 lines
  (all of `ReachQBFLower.lean`, 832 of the 996 lines of the general construction, 907 of
  the 3,324 lines of the definitions; of the proofs of completeness and soundness 232 of
  3,954 and 633 of 8,624 lines). The Lean kernel checks each proof.
- Tests on the lists that Lean prints are in the audit record below. For some true
  formulas with two or three variables and a `∀`, no search ended (the reached sets are
  too large): for these the statement rests on the Lean proof alone.
- The worker's own model program is NOT the Lean instance (the audit found differences
  on 5 of 10 formulas), so its tests are not named here as support.
- No earlier statement of this kind found in the audit's search.
- 288 of the 328 public theorems are helper lemmas (code, not changed).

**ONE profile at maximum degree `2k`: each matching that is reached is reached by at most `n³` moves (`ReachDeg2kShort.lean`).**
An UPPER bound on the length of a shortest sequence of moves. The files above give
reductions and lower bounds.

```lean
namespace Roommates.Convergence.ReachDeg2kShort

theorem kReachable_short_of_degree_le_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) {μ₀ μ : Matching α}
    (hacc : IsAcceptable G μ₀) (h : KReachable G p.rank k μ₀ μ) :
    ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α), h' ≤ (Fintype.card α) ^ 3 ∧
      IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ σ (Fin.last h') = μ

theorem exists_kStable_reachable_iff_short_of_degree_le_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) {μ₀ : Matching α} (hacc : IsAcceptable G μ₀) :
    (∃ μ, KReachable G p.rank k μ₀ μ ∧ IsKStable G p.rank k μ) ↔
      ∃ (h' : ℕ) (σ : Fin (h' + 1) → Matching α), h' ≤ (Fintype.card α) ^ 3 ∧
        IsKDynamics G p.rank k σ ∧ σ 0 = μ₀ ∧ IsKStable G p.rank k (σ (Fin.last h'))
```

In words:

- `kReachable_short_of_degree_le_two_mul`: for each `k ≥ 1`, each graph in which each vertex
  has degree at most `2k`, each strict profile on it, each acceptable start `μ₀` and each
  matching `μ` that `k`-blocking moves reach from `μ₀`: some sequence of at most `n³` moves
  goes from `μ₀` to `μ` (`n` is the number of vertices; `IsKDynamics` is the sequence of
  `Defs.lean`).
- `exists_kStable_reachable_iff_short_of_degree_le_two_mul`: so a `k`-stable matching is
  reached from `μ₀` exactly when some sequence of at most `n³` moves from `μ₀` ends in one.
- The proof (private lemmas). Each pair `a, b` of neighbours gets a number: 5 when each
  of the two has the other among its first `k`; 2 when one of them has degree `2k` and
  has the other at rank `k + 1`, and the other has it at rank 1; 1 when both ranks are at
  most `k + 1`; 0 if not. The sum over the pairs of a matching never goes down, and it
  is bounded. A move that does not raise it moves one single vertex along two pairs of
  the second kind (a "token" move). These pairs make directed paths and directed
  cycles; on each of them a sequence of token moves is replaced by a short one with
  the same end (a cycle is unrolled to the integers).

What this gives, with facts that are not in Lean (a sequence of moves is checked in
polynomial time; the NP-completeness of 3-SAT):

- For a GIVEN start at maximum degree `2k`: "is a `k`-stable matching reached from this
  matching?" is in NP. For each fixed `k ≥ 2` it is NP-hard there, already for the empty
  start (`WeakProfileDeg2k.lean`), so it is NP-complete at maximum degree `2k`. At maximum
  degree `2k + 1` it is PSPACE-hard (`ReachQBFLower.lean`, above, added on 2026-12-10; at
  maximum degree `3k`: `ReachQBFLow.lean`).
- For EACH start at maximum degree `2k`: "does this profile converge weakly from each
  start?" is in `Π₂ᵖ` (it is coNP-hard there: `WeakProfileEachDeg.lean`). This consequence
  is a reading of the supervisor, not a judgment of the audit.

What this is, and what it is not (the judgments of the audit of this file):

- A result of its own. The public files for a degree below `2k` do not give it: at
  maximum degree `2k` a sequence of moves can go on with no end, and a start can reach
  no `k`-stable matching.
- Not a counting bound: the number of matchings that are reached from one start can be
  far above `n³` (see the audit record below).
- The start must be acceptable (a sequence of `Defs.lean` starts at an acceptable
  matching). `1 ≤ k` leaves out only `k = 0`, where the graph has no edge.
- The bound `n³` is not claimed best possible. COMPUTED, not in Lean (the audit's and
  the supervisor's programs): on a cycle family the largest distance is `n(n + 2) / 8`,
  so the growth is at least quadratic there.
- Only a bound on the length. It gives no polynomial-time algorithm for the question.
- Nothing at maximum degree `2k + 1` or more: there the sum of the proof can go down
  (the audit's example: `k = 1` on 4 vertices). For `k ≥ 2` the bound fails at maximum
  degree `2k + 1`: a start and a reached matching with only exponentially long
  sequences between them (`ShortestPathExpLow.lean`, below), and a start with only
  exponentially long sequences to ANY `k`-stable matching (`ShortestPathExpAny.lean`,
  below; at maximum degree `4k`: `ShortestPathExpDeg.lean`; with complete lists:
  `ShortestPathExp.lean`). A start and a reached matching of this kind exist on a
  bipartite graph too (`ShortestPathExpBip.lean`, below). Open: the case `k = 1`.

**An exponentially long SHORTEST path at maximum degree `4k` (`ShortestPathExpDeg.lean`).**
A corollary of `ShortestPathExp.lean`, whose lists are complete. Here each agent of the
counter keeps only the first part of its list (the part that the moves of the counter
use: at most `4k` entries) and has its OWN padding agents.

```lean
namespace Roommates.Convergence.ShortestPathExpDeg

-- The vertex type `ExpDegV r k`, the graph `expDegGraph`, the profile `expDegProfile` and the start
-- `expDegStart` are defined in the file (`m = r + 1` bits).
theorem expDegGraph_degree_le (r k : ℕ) (hk : 2 ≤ k) (u : ExpDegV r k) :
    (expDegGraph r k hk).degree u ≤ 4 * k

theorem exists_expDeg_kStable_reachable_succ (r k : ℕ) (hk : 2 ≤ k) :
    ∃ ν', KReachable (expDegGraph r k hk) (expDegProfile r k hk).rank k (expDegStart r k) ν' ∧
      IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k ν'

theorem expDeg_le_length_of_dynamics_to_kStable_succ (r k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (ExpDegV r k)) :
    IsKDynamics (expDegGraph r k hk) (expDegProfile r k hk).rank k σ →
      σ 0 = expDegStart r k →
      IsKStable (expDegGraph r k hk) (expDegProfile r k hk).rank k (σ (Fin.last h)) →
      4 * 2 ^ (r + 1) ≤ h

theorem exists_bounded_degree_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((14 * m + 3) * (4 * k + 3)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((14 * m + 3) * (4 * k + 3)))),
      (∀ v, G.degree v ≤ 4 * k) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((14 * m + 3) * (4 * k + 3)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ →
          IsKStable G p.rank k (σ (Fin.last h)) → 4 * 2 ^ m ≤ h)
```

In words:

- The instance: the `14m + 3` agents of the counter of `ShortestPathExp.lean` (`m` bits),
  each with `4k + 2` private padding agents: `(14m + 3)(4k + 3)` vertices (`card_ExpDegV`).
  The list of an agent of the counter is the first part of its public list, with each
  padding agent replaced by the private copy. A private padding agent has its mate
  first, and then its owner when the owner has it in its list. The start has the pairs
  of the public start, and each private padding agent is with its mate.
- `expDegGraph_degree_le`: each vertex has degree at most `4k` (8 for `k = 2`).
- `exists_expDeg_kStable_reachable_succ` and `expDeg_le_length_of_dynamics_to_kStable_succ`:
  some `k`-stable matching is reached from the start, and each sequence of moves from
  the start to a `k`-stable matching has at least `4 · 2^m` moves (`m = r + 1`).
- `exists_bounded_degree_exp_shortest_path`: the same as one statement on `Fin N`,
  `N = (14m + 3)(4k + 3)` (`exists_deg8_exp_shortest_path` for `k = 2`).
- The proof: in each matching that is reached in the public instance, each padding
  agent is with its mate, each other matched agent is with a neighbour from the first
  part of its list, and exactly one agent is single (`CoreInv`). Under this invariant
  the `k`-blocking pairs of the two instances are the same, so a sequence of one
  instance is a sequence of the other, of the same length.

What this is, and what it is not (the judgments of the audit of this file):

- A short corollary of `ShortestPathExp.lean` by design; no part of it is in the other
  files of this library.
- Only a LOWER bound on the length of the sequences that end in a `k`-stable matching,
  for ONE start. No statement on the complexity of a decision problem.
- With `ReachDeg2kShort.lean`: at maximum degree `2k` each matching that is reached is
  reached by at most `n³` moves; at maximum degree `4k` this start needs exponentially
  many moves to reach any `k`-stable matching. Since `ShortestPathExpAny.lean` (below,
  added later on the same day) the same is in Lean at maximum degree `2k + 1`, with
  the bound `2^m`.
- The degree `4k` is attained at one agent of bit 0; the next largest degree is
  `3k + 1` (`3k` for `m = 1`). In THIS instance that agent needs `4k` (the audit's test
  for `k = 2`: no shorter list of that agent keeps the bound). Another instance may
  need less.
- 13 of the 20 public theorems are helper lemmas (code, not changed).
- `2 ≤ k` and `m ≥ 1`, as in `ShortestPathExp.lean`.

**At maximum degree `2k + 1`: a start and a reached matching with only exponentially long sequences between them (`ShortestPathExpLow.lean`).**
The counterpart of `ReachDeg2kShort.lean` at one more degree. The file has its own
counter; it does not use the one of `ShortestPathExp.lean`.

```lean
namespace Roommates.Convergence.ShortestPathExpLow

-- The vertex type `LowV m k`, the graph `lowGraph`, the profile `lowProfile`, the start `lowStart`
-- and the target `lowTarget` are defined in the file.
theorem lowGraph_degree_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) (v : LowV m k) :
    (lowGraph m hm k hk).degree v ≤ 2 * k + 1

theorem lowTarget_kReachable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) :
    KReachable (lowGraph m hm k hk) (lowProfile m hm k hk).rank k
      (lowStart m hm k) (lowTarget m k)

theorem exp_le_length_of_dynamics_to_lowTarget (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (LowV m k))
    (hdyn : IsKDynamics (lowGraph m hm k hk) (lowProfile m hm k hk).rank k σ)
    (h0 : σ 0 = lowStart m hm k) (hlast : σ (Fin.last h) = lowTarget m k) :
    2 ^ m ≤ h

theorem exists_deg_two_mul_add_one_exp_shortest_path (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((12 * m + 7) * (2 * k - 1)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ μ : Matching (Fin ((12 * m + 7) * (2 * k - 1)))),
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      KReachable G p.rank k μ₀ μ ∧
      IsKStable G p.rank k μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((12 * m + 7) * (2 * k - 1)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ^ m ≤ h)
```

In words:

- The instance, for `m ≥ 1` and `k ≥ 2`: a counter of `m` bits (a driver of 4 vertices, 12
  vertices for each bit, a top of 3 vertices), each vertex with `2(k − 1)` private
  padding agents: `(12m + 7)(2k − 1)` vertices (`card_lowV`). A vertex of the counter has
  at most two neighbours before its first group of padding agents and at most two
  after it.
- `lowGraph_degree_le`: each vertex has degree at most `2k + 1` (5 for `k = 2`).
- `lowTarget_kReachable` and `lowTarget_isKStable`: the target is reached from the start,
  and it is `k`-stable.
- `exp_le_length_of_dynamics_to_lowTarget`: each sequence of moves from the start to the
  target has at least `2^m` moves.
- `exists_deg_two_mul_add_one_exp_shortest_path`: the same as one statement on `Fin N`,
  `N = (12m + 7)(2k − 1)`.
- The proof: a matching on a sequence to the target stands for a configuration of the
  counter (`Cfg`). A number of the configuration (`cfgPhi`) is 0 at the start and `2^m`
  at the target, and a move raises it by at most 1. A move that leaves the
  configurations leads to a matching from which the target is not reached.

What the two files give together, for each `k ≥ 2` (each part is a Lean statement): at
maximum degree `2k`, each matching that is reached from an acceptable start is reached
by at most `n³` moves; at maximum degree `2k + 1`, on `(12m + 7)(2k − 1)` vertices, there
are a start and a matching that is reached from it such that each sequence between
them has at least `2^m` moves. So for a fixed `k ≥ 2` no bound that is polynomial in the
number of vertices holds at maximum degree `2k + 1`.

What this is, and what it is not (the judgments of the audit of this file):

- A result of its own: the file imports `Defs.lean` and Mathlib only.
- ONE target. The file gives NO bound for the sequences to another `k`-stable matching:
  from this start another `k`-stable matching is reached after 7 moves (the audit's and
  the supervisor's searches, each `m` that was tried). For the sequences to ANY
  `k`-stable matching at maximum degree `2k + 1` see `ShortestPathExpAny.lean` (below,
  added later on the same day; it has more vertices, `(52m + 7)(2k − 1)`).
- ONE profile and ONE start. Only the lower bound `2^m`: in the searches the least
  number of moves is `24 · 2^m − 11m − 23` (COMPUTED for `m ≤ 7`; not in Lean).
- No statement on the complexity of a decision problem at maximum degree `2k + 1`.
- Not for `k = 1`: there the construction has degree 4.
- One of the 8 public theorems is a helper lemma (code, not changed).

**At maximum degree `2k + 1`: a start from which each sequence to ANY `k`-stable matching is exponentially long (`ShortestPathExpAny.lean` and four files with its parts).**
The statement of `ShortestPathExpDeg.lean` at the maximum degree of `ShortestPathExpLow.lean`.
The five files copy the counter of `ShortestPathExpLow.lean` and add parts to it; they do
not import that file.

```lean
namespace Roommates.Convergence.ShortestPathExpAny

-- The vertex type `AnyV m k`, the graph `anyGraph`, the profile `anyProfile`, the start `anyStart`
-- and the matching `anyTarget` are defined in `ShortestPathExpAnyDefs.lean`.
theorem anyGraph_degree_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k) (v : AnyV m k) :
    (anyGraph m hm k hk).degree v ≤ 2 * k + 1

theorem anyTarget_kReachable {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k
      (anyStart m hm k) (anyTarget m k)

theorem exp_le_length_of_dynamics_to_kStable (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (AnyV m k))
    (hdyn : IsKDynamics (anyGraph m hm k hk) (anyProfile m hm k hk).rank k σ)
    (h0 : σ 0 = anyStart m hm k)
    (hstab : IsKStable (anyGraph m hm k hk) (anyProfile m hm k hk).rank k (σ (Fin.last h))) :
    2 ^ m ≤ h

theorem exists_deg_two_mul_add_one_exp_shortest_path_any (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((52 * m + 7) * (2 * k - 1)))) (_ : DecidableRel G.Adj)
      (p : GraphProfile G) (μ₀ : Matching (Fin ((52 * m + 7) * (2 * k - 1)))),
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      (∃ μ', KReachable G p.rank k μ₀ μ' ∧ IsKStable G p.rank k μ') ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((52 * m + 7) * (2 * k - 1)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ →
          IsKStable G p.rank k (σ (Fin.last h)) → 2 ^ m ≤ h)
```

In words:

- The instance, for `m ≥ 1` and `k ≥ 2`: the counter of `ShortestPathExpLow.lean` (a driver
  of 4 vertices, 12 vertices for each bit, a top of 3 vertices) and, for each bit, 6
  "splitters" of 2 vertices and 7 "traps" of 4 vertices; each vertex with `2(k − 1)`
  private padding agents: `(52m + 7)(2k − 1)` vertices (`card_anyV`).
- `anyGraph_degree_le`: each vertex has degree at most `2k + 1` (5 for `k = 2`).
- `anyTarget_kReachable` and `anyTarget_isKStable`: a `k`-stable matching is reached from
  the start (`exists_any_kStable_reachable`).
- `exp_le_length_of_dynamics_to_kStable`: each sequence of moves from the start whose
  last matching is `k`-stable has at least `2^m` moves. A `k`-stable matching has no
  move, so this is the number of moves until a `k`-stable matching is met.
- `exists_deg_two_mul_add_one_exp_shortest_path_any`: the same as one statement on `Fin N`,
  `N = (52m + 7)(2k − 1)`. `exists_deg5_exp_shortest_path_any`: the case `k = 2` (maximum
  degree 5, `3(52m + 7)` vertices).
- The proof: as in `ShortestPathExpLow.lean`, a matching stands for a configuration of
  the counter (`Cfg`), and a number of the configuration (`cfgPhi`) is 0 at the start
  and `2^m` at the top, and a move raises it by at most 1 (`stepOrDead_all`). Here a
  move that leaves the configurations leads to a matching from which NO `k`-stable
  matching is reached (`NoKStableReachable`): the single agent enters a trap (a part
  with a cycle of 3 agents, which has no `k`-stable matching) or the matching is in
  one of four other sets that no move leaves (`ShortestPathExpAnyDead.lean`). A
  `k`-stable matching of a configuration has its single agent at the top
  (`kStable_single_eq_fin0`).

What the files give together, for each `k ≥ 2` (each part is a Lean statement): at
maximum degree `2k`, each matching that is reached from an acceptable start is reached
by at most `n³` moves (`ReachDeg2kShort.lean`); at maximum degree `2k + 1`, on
`(52m + 7)(2k − 1)` vertices, there is a start from which a `k`-stable matching is
reached and each sequence to any `k`-stable matching has at least `2^m` moves. So for a
fixed `k ≥ 2`, at maximum degree `2k + 1` no bound that is polynomial in the number of
vertices holds for the number of moves to the nearest `k`-stable matching.

What this is, and what it is not (the judgments of the audit of these files):

- The statement of `ShortestPathExpDeg.lean` with the maximum degree `2k + 1` in place of
  `4k`; that file keeps the larger bound `4 · 2^m` and has `(14m + 3)(4k + 3)` vertices.
  The degree of `ShortestPathExpLow.lean` with ANY `k`-stable matching in place of one
  target; that file has fewer vertices, `(12m + 7)(2k − 1)`.
- Not a corollary of a public file: the five files import `Defs.lean` and Mathlib only.
  A part of their text is the counter of `ShortestPathExpLow.lean`, copied (the audit's
  count of the lines that the two have in common is in the audit record below); the
  splitters, the traps and the sets that no move leaves are not in that file.
- ONE profile and ONE start. Nothing for another start of the same instance: in the
  audit's searches from random starts a `k`-stable matching is reached after a few
  moves from some starts, and none is reached from some others (the numbers are in the
  audit record below).
- Only the lower bound `2^m`. In the searches the target is the only `k`-stable matching
  that is reached, and the least number of moves to it is 23, 81, 211, 485, 1,047, 2,185,
  4,475, 9,069 for `m = 1, …, 8` (COMPUTED; not in Lean).
- No statement on the complexity of a decision problem. No statement on weak
  convergence from each start.
- Not for `k = 1`: there the construction has degree 4. Not for `m = 0`.
- 104 of the 113 public theorems are helper lemmas (code, not changed).

**On a BIPARTITE graph of maximum degree `2k + 1`: ONE reached `k`-stable matching that is exponentially far (`ShortestPathExpBip.lean` and six files with its parts, added on 2026-12-09).**
The statement of `ShortestPathExpLow.lean` on a graph with a 2-colouring. The seven files
import `Defs.lean` and Mathlib only.

```lean
namespace Roommates.Convergence.BipExp

-- The vertex type `BipV m k`, the sides `bipSide`, the graph `bipGraph` and the profile `bipProfile`
-- are defined in `ShortestPathExpBipCore.lean`, the matching `bipTarget` in
-- `ShortestPathExpBipDead.lean`, the start `bipStart` in `ShortestPathExpBipCfg.lean`.
theorem bipGraph_bipartite {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (u v : BipV m k)
    (h : (bipGraph m hm k).Adj u v) : bipSide u ≠ bipSide v

theorem bipGraph_degree_le {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) (v : BipV m k) :
    (bipGraph m hm k).degree v ≤ 2 * k + 1

end Roommates.Convergence.BipExp

namespace Roommates.Convergence.ShortestPathExpBip
open Roommates.Convergence.BipExp

theorem bipTarget_kReachable (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipGraph m hm k) (bipProfile m hm k).rank k
      (bipStart m hm k) (bipTarget m k)

theorem length_eq_of_dynamics_to_bipTarget (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    (h : ℕ) (σ : Fin (h + 1) → Matching (BipV m k))
    (hdyn : IsKDynamics (bipGraph m hm k) (bipProfile m hm k).rank k σ)
    (h0 : σ 0 = bipStart m hm k)
    (hlast : σ (Fin.last h) = bipTarget m k) :
    h = 28 * 2 ^ m - 2 * m - 26

theorem exists_bipartite_deg_two_mul_add_one_exp_shortest_path
    (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin ((18 * m + 6) * (4 * k - 3)))) (_ : DecidableRel G.Adj)
      (col : Fin ((18 * m + 6) * (4 * k - 3)) → Bool)
      (p : GraphProfile G)
      (μ₀ μ : Matching (Fin ((18 * m + 6) * (4 * k - 3)))),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧
      (∀ v, G.degree v ≤ 2 * k + 1) ∧
      IsAcceptable G μ₀ ∧
      KReachable G p.rank k μ₀ μ ∧
      IsKStable G p.rank k μ ∧
      (∀ (h : ℕ) (σ : Fin (h + 1) → Matching (Fin ((18 * m + 6) * (4 * k - 3)))),
        IsKDynamics G p.rank k σ → σ 0 = μ₀ → σ (Fin.last h) = μ → 2 ^ m ≤ h)
```

In words:

- The instance, for `m ≥ 1` and `k ≥ 2`: `m` bits of 18 vertices (9 on each side) and a
  top of 6 vertices; each of these `18m + 6` vertices has `2(k − 1)` private chains of 2
  padding vertices: `(18m + 6)(4k − 3)` vertices (`card_bipV`).
- `bipGraph_bipartite`: each edge joins the two sides. `bipGraph_degree_le`: each vertex
  has degree at most `2k + 1` (5 for `k = 2`).
- `bipTarget_isKStable` and `bipTarget_kReachable`: the matching `bipTarget` is `k`-stable
  and is reached from the start.
- `length_eq_of_dynamics_to_bipTarget`: EACH sequence of moves from the start to
  `bipTarget` has exactly `28 · 2^m − 2m − 26` moves, so at least `2^m`
  (`exp_le_length_of_dynamics_to_bipTarget`).
- `exists_bipartite_deg_two_mul_add_one_exp_shortest_path`: the same as one statement on
  `Fin N`, `N = (18m + 6)(4k − 3)`, with the 2-colouring as a function to `Bool`.
  `exists_bipartite_deg5_exp_shortest_path`: the case `k = 2` (maximum degree 5,
  `5(18m + 6)` vertices).
- The proof: on a bipartite graph, a move in which a single agent takes a partner leaves
  a single agent on the same side; so the counter has TWO single agents, one on each
  side. A matching of the proof stands for a configuration (`Cfg`); a number of the
  configuration (`cfgPhi`) is 0 at the start and `28 · 2^m − 2m − 26` at the target; each
  move from a matching of a configuration leads to a matching of a configuration with
  the number exactly 1 larger, or to a matching from which the target is NOT reached
  (`cfg_step`, `IsDead`).

What the files give together, on a bipartite graph, for each `k ≥ 2` (each part is a Lean
statement): SOME `k`-stable matching is reached from each acceptable matching by at most
`n² / 2` moves (`BipartiteShort.lean`); at maximum degree `2k`, EACH reached matching is
reached by at most `n³` moves (`ReachDeg2kShort.lean`); at maximum degree `2k + 1`, ONE
given reached `k`-stable matching can be `28 · 2^m − 2m − 26` moves away, on
`(18m + 6)(4k − 3)` vertices. So for a fixed `k ≥ 2`, on bipartite graphs of maximum
degree `2k + 1`, no bound that is polynomial in the number of vertices holds for the
number of moves to a GIVEN reached `k`-stable matching.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor read):

- ONE given target. Another `k`-stable matching is 1 move from the start (COMPUTED for
  `m = 1, …, 7`; not in Lean); by `BipartiteShort.lean` a statement on ANY `k`-stable
  matching is impossible on a bipartite graph.
- The statement of `ShortestPathExpLow.lean` with a 2-colouring; that file has fewer
  vertices, `(12m + 7)(2k − 1)`, and its graph has odd cycles. Not a corollary of it:
  the seven files import `Defs.lean` and Mathlib only, and the counter with two single
  agents, the chains of padding vertices and the sets that no move leaves are not in
  that file (the audit's count of the lines that the two have in common is in the audit
  record below).
- ONE profile and ONE start. Nothing for another start of the same instance (in the
  audit's searches from 400 random starts the target was reached from 1).
- Earlier work for ordinary blocking pairs (`k = 1`; the supervisor read these
  statements). M. Hoefer and L. Wagner, "Matching dynamics with constraints", WINE 2014
  (arXiv:1409.4304), Theorem 2.3: to decide if a GIVEN stable matching is reached from a
  given matching is NP-hard, also for ordinary two-sided stable matching with strict
  preferences (the theorem is stated as NP-completeness; its proof for this case is a
  reduction from 3SAT, and the bound on the number of moves, Theorem 2.2, is stated for
  correlated preferences). M. Hoefer and L. Wagner, "Locally stable marriage with strict
  preferences" (arXiv:1207.1265), Theorem 5: a bipartite instance in which each sequence
  from the empty matching to a locally stable matching is exponentially long, in a model
  with a visibility rule. No earlier statement found with `k ≥ 2`, or with no visibility
  rule, in the audit's search.
- Not for `k = 1`: each theorem has the hypothesis `2 ≤ k`. Open: with `k = 1`, is each
  reached stable matching reached by a polynomial number of moves (no bound found in the
  texts above for strict preferences that are not correlated; for a start that is a
  part of a stable matching see `BipartiteK1Target.lean`, above, added on 2026-12-10). Not
  for `m = 0`.
- No statement on the complexity of a decision problem (for the question "is this given
  `k`-stable matching reached" see `ReachTargetBip.lean`, below, added on 2026-12-10).
- 144 of the 154 public theorems are helper lemmas (code, not changed).

**On a BIPARTITE graph of maximum degree `2k + 1`: "is this GIVEN `k`-stable matching reached?" as a reduction from quantified Boolean formulas (`ReachTargetBip.lean` and seven files with its parts, added on 2026-12-10).**
On a bipartite graph SOME `k`-stable matching is reached from each start
(`BipartiteShort.lean`), so the question with a meaning there is about ONE given target.
The eight files import `Defs.lean`, `ReachQBFDefs.lean` (the type of the formulas) and
Mathlib only.

```lean
namespace Roommates.Convergence.ReachTargetBip

-- The vertex type `BipQBFV Φ k`, the graph `bipQBFGraph`, the colouring `bipQBFColor`, the profile
-- `bipQBFProfile`, the start `bipQBFStart` and the target `bipQBFTarget` are defined in `ReachTargetBip.lean`.
theorem bipQBFGraph_bipartite (Φ : QBF) (k : ℕ) (u v : BipQBFV Φ k)
    (h : (bipQBFGraph Φ k).Adj u v) :
    bipQBFColor Φ k u ≠ bipQBFColor Φ k v

theorem bipQBFGraph_degree_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) (u : BipQBFV Φ k) :
    (bipQBFGraph Φ k).degree u ≤ 2 * k + 1

theorem card_BipQBFV_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (BipQBFV Φ k) ≤ (4 * k - 3) * (42 * Φ.size)

theorem bipQBFTarget_isKStable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k (bipQBFTarget Φ k)

theorem reach_target_bip_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bipQBFGraph Φ k) (bipQBFProfile Φ k).rank k
      (bipQBFStart Φ k) (bipQBFTarget Φ k) ↔ Φ.eval = true
```

In words:

- The lift (`ReachTargetBipCore.lean`, a general construction): a core in which each vertex
  has a side and two lists `H u` and `L u` of at most 2 core neighbours; each core vertex
  gets `2(k − 1)` private chains of 2 padding vertices. For `k ≥ 2`, reaching and
  `k`-stability in the lifted instance are given by ONE core relation with no `k` in it
  (`kReachable_mkCoreMatching_iff`, `isKStable_mkCoreMatching_iff`); the lifted graph has
  a 2-colouring and maximum degree at most `2k + 1`. It is the lift of
  `ShortestPathExpBipCore.lean`, here for each such core.
- The circuit of a formula (`ReachTargetBipDefs.lean`): bits of 18 vertices (9 on each
  side) for the variables and for locks, wires, read slots and a top of 6 vertices; at
  most `42 · Φ.size` core vertices. The start and the target each have 2 single vertices,
  one on each side. The target is ONE matching, `k`-stable for EACH formula
  (`bipQBFTarget_isKStable`): the answer is not in the stability of the target.
- `core_complete` (`ReachTargetBipBit.lean`, `ReachTargetBipComp.lean`): for a true formula
  the target is reached. `core_sound` (`ReachTargetBipFrozen.lean`, `ReachTargetBipFlip.lean`,
  `ReachTargetBipSound.lean`): if the target is reached, the formula is true (by a
  condition `SoundInv` that each move keeps).
- `reach_target_bip_iff`: the equivalence.
  `exists_bipartite_deg2k1_reach_target_kStable_iff_qbf`: the count, the 2-colouring, the
  degree, the two acceptable matchings, the `k`-stability of the target and the
  equivalence as one statement. The forms for `k = 2` (maximum degree 5, at most
  `210 · Φ.size` vertices).

What the files give together, on a bipartite graph, for each fixed `k ≥ 2` (each part is a
Lean statement): SOME `k`-stable matching is reached from each acceptable start by at most
`n² / 2` moves (`BipartiteShort.lean`); at maximum degree `2k` each reached matching is
reached by at most `n³` moves (`ReachDeg2kShort.lean`); at maximum degree `2k + 1` the
question "is this GIVEN `k`-stable matching reached from this start" has a reduction from
quantified Boolean formulas. With the facts that are NOT in Lean (the truth of a
quantified Boolean formula is PSPACE-complete: Stockmeyer and Meyer 1973; the instance
and the two matchings are made in polynomial time for a fixed `k`; a search in polynomial
space: Savitch 1970; a sequence of moves is checked in polynomial time), that question is
PSPACE-complete on bipartite graphs of maximum degree `2k + 1`, and in NP at maximum
degree `2k`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- ONE profile, ONE start, ONE GIVEN target. Another `k`-stable matching is 1 move from the
  start in each tested case (COMPUTED): the files say nothing on reaching SOME `k`-stable
  matching, which is always possible on a bipartite graph.
- **For `k = 1` the same question is known to be NP-hard** (M. Hoefer and L. Wagner,
  "Matching dynamics with constraints", WINE 2014, arXiv:1409.4304, Theorem 2.3, for
  two-sided markets with strict preferences; the supervisor read the statement and the
  start of its proof). We know no upper bound below PSPACE for `k = 1` (their bound on the
  number of moves is for correlated preferences). So these files do NOT show that the
  question is harder for `k ≥ 2` than for `k = 1`.
- An instance of its own and a proof of its own: the eight files import neither
  `ReachQBFLower.lean` nor `ShortestPathExpBip.lean`. 144 lines of the lift are word for
  word in `ShortestPathExpBipCore.lean`.
- The instance does not use the truth of the formula (a program of the supervisor on the
  definitions; see the audit record below). No definition of the instance is
  `noncomputable`.
- What was read: by the record of its session the audit opened 2,940 of the 9,476 lines
  (all of the lift and of `ReachTargetBip.lean`; of the two files with the largest part of
  the proof of soundness 145 of 1,263 and 107 of 2,233 lines). The Lean kernel checks each
  proof.
- Tests on the lists that Lean prints: here each search is complete (the reached sets are
  small): 72 formulas in the audit and 40 in a test of the supervisor, each with the
  answer of the theorem (the audit record below).
- The worker's two model programs are NOT the Lean instance (they differ on 14 of 14 and
  on 8 of 14 formulas), so the worker's tests on them are not named here as support.
- `2 ≤ k` is a hypothesis. Each fixed `k` (or `k` in unary). Incomplete lists (for complete
  lists see `ReachTargetBipComplete.lean`, below, added on 2026-12-10).
- The same question at maximum degree `2k` on bipartite graphs: see `ReachTargetBip2k.lean`,
  below (added on 2026-12-10; a reduction from 3-SAT). Open: a start that is the empty
  matching.
- No earlier statement of this kind found in the audit's search.

**On a COMPLETE bipartite graph with two sides of the same size: "is this GIVEN `k`-stable matching reached?" as a reduction from quantified Boolean formulas (`ReachTargetBipComplete.lean` and `ReachTargetBipCompleteCore.lean`, added on 2026-12-10).**
First what this is: a step on top of `ReachTargetBip.lean` (the section above), not a
second reduction. The agents, the start and the target are the SAME; each list of
`ReachTargetBip.lean` is made complete by adding, after it, the other agents of the other
side in one fixed order. No agent is added. The work is the proof that the added pairs
do not change which matchings of the old instance are reached, and that the target stays
`k`-stable. The two files import `ReachTargetBip.lean` and `ReachTargetBipCore.lean` only.

```lean
namespace Roommates.Convergence.ReachTargetBipComplete

-- `KReachable`, `IsKStable`, `IsAcceptable` are in `Defs.lean`; `QBF`, `QBF.eval`, `QBF.size` in
-- `ReachQBFDefs.lean`; `BipQBFLeft Φ k` and `BipQBFRight Φ k` are the two colour classes of the
-- vertex type `BipQBFV Φ k` of `ReachTargetBip.lean`.
def completeBipSumGraph (A B : Type*) : SimpleGraph (A ⊕ B) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm _ _ h := h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
  loopless u h := by cases u <;> simp at h

theorem card_bipQBFLeft_eq_right (Φ : QBF) (k : ℕ) :
    Fintype.card (BipQBFLeft Φ k) = Fintype.card (BipQBFRight Φ k)

theorem card_bipQBFLeft_le (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (BipQBFLeft Φ k) ≤ (4 * k - 3) * (21 * Φ.size)

theorem bipQBFTargetSum_isKStable (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k))
      (bipQBFCompSumProfile Φ k).rank k (bipQBFTargetSum Φ k)

theorem reach_target_bipCompSum_iff (Φ : QBF) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (completeBipSumGraph (BipQBFLeft Φ k) (BipQBFRight Φ k))
      (bipQBFCompSumProfile Φ k).rank k (bipQBFStartSum Φ k) (bipQBFTargetSum Φ k) ↔
    Φ.eval = true

-- The general lemma (`α` is a finite type with decidable equality; `bipListGraph`,
-- `bipListProfile`: the graph and the profile of the lists `pref`; `bipCompleteProfile`: each
-- list `pref u`, then the other vertices of the other colour in the order `master`).
def bipCompletePref {α : Type*} [DecidableEq α] (pref : α → List α)
    (color : α → Bool) (master : List α) (u : α) : List α :=
  pref u ++ master.filter (fun v => decide (color u ≠ color v) && !decide (v ∈ pref u))

theorem kReachable_bipComplete_iff_of_inv
    {pref : α → List α} {color : α → Bool} {master : List α}
    (hnodup_p : ∀ u, (pref u).Nodup)
    (hcol : ∀ u v, v ∈ pref u → color u ≠ color v)
    (hsymm : ∀ u v, v ∈ pref u → u ∈ pref v)
    (hnodup_m : master.Nodup) (hmem : ∀ z, z ∈ master)
    {k : ℕ} {P : Matching α → Prop} {μ₀ μ' : Matching α}
    (hP0 : P μ₀) (hacc0 : IsAcceptable (bipListGraph pref color hcol hsymm) μ₀)
    (hacc' : IsAcceptable (bipListGraph pref color hcol hsymm) μ')
    (hside : ∀ μ, P μ → ∀ x y : α, μ.val x = x → μ.val y = y → color x = color y → x = y)
    (htail : ∀ μ, P μ → ∀ x y : α, μ.val x = x → y ∈ pref x →
      (pref x).length + 1 < bipListRank pref x y + k →
      μ.val y ≠ y ∧ bipListRank pref y (μ.val y) ≤ k)
    (hnoMM : ∀ μ, P μ → ∀ u v : α, IsKBlockingPair (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ u v → μ.val u = u ∨ μ.val v = v)
    (hstep : ∀ μ ν, P μ →
      KBlockingStep (bipListGraph pref color hcol hsymm)
        (bipListProfile pref color hnodup_p hcol hsymm).rank k μ ν → P ν) :
    KReachable (completeBipGraph color)
      (bipCompleteProfile pref color master hnodup_p hcol hnodup_m hmem).rank k μ₀ μ' ↔
    KReachable (bipListGraph pref color hcol hsymm)
      (bipListProfile pref color hnodup_p hcol hsymm).rank k μ₀ μ'
```

In words:

- `completeBipSumGraph A B` is the complete bipartite graph on `A ⊕ B`. A `GraphProfile` on
  it gives each agent of `A` a strict order of ALL agents of `B`, and each agent of `B` a
  strict order of all agents of `A` (the standard marriage model with complete lists; the
  rank of "single" is the size of the other side + 1).
- `reach_target_bipCompSum_iff`: for each quantified Boolean formula `Φ` and each `k ≥ 2`,
  the target `bipQBFTargetSum Φ k` is reached from the start `bipQBFStartSum Φ k` exactly
  when `Φ` is true. The two sides have the same size (`card_bipQBFLeft_eq_right`), at most
  `(4k − 3) · 21 · Φ.size` (`card_bipQBFLeft_le`; `105 · Φ.size` for `k = 2`).
- `bipQBFTargetSum_isKStable`: the target is `k`-stable for each formula, true or false.
- `kReachable_bipComplete_iff_of_inv` (the general lemma, for any lists `pref` on a
  2-coloured finite set and any order `master` of the vertices). Hypotheses: a property
  `P` of matchings that holds at the start and is kept by each move of the instance with
  the lists `pref`; in each matching with `P`: at most one single agent of each colour
  (`hside`), a condition on the ends of the lists of single agents (`htail`), and no
  `k`-blocking pair of two matched agents (`hnoMM`). Conclusion: a matching that is
  acceptable for the lists `pref` is reached with the complete lists exactly when it is
  reached with the lists `pref`.
- The idea of the proof. In a reached matching of the old instance, a `k`-blocking pair
  that is not an old edge can only be the pair of the two single agents (one of each
  side). The move of that pair gives a matching in which each `k`-blocking move leads
  back to a matching of the old instance. For the target
  (`isKStable_bipComplete_of_last`): its two single agents are not neighbours in the old
  instance, and one of them, `finB`, is the last agent of the completion order, so the
  other one gains only 1 rank from `finB`, and 1 is below `k` when `k ≥ 2`.
- `exists_completeBip_balanced_reach_target_kStable_iff_qbf`: the same as a statement of
  existence (two types of the same size, a profile on `completeBipSumGraph`, a start, a
  `k`-stable target). Read alone it says little, because it lets the instance depend on
  the truth of the formula; the content is in `reach_target_bipCompSum_iff`, whose
  definitions do not use the truth value.

With the facts that are NOT in Lean (true quantified Boolean formulas are PSPACE-complete;
the instance is computed in polynomial time for a fixed `k`; the question is in PSPACE),
the question "is this given `k`-stable matching reached from this start" is PSPACE-complete
in the marriage model with complete strict lists and two sides of the same size, for each
fixed `k ≥ 2`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- It is NOT a statement that `k ≥ 2` is harder than `k = 1`. For ordinary blocking pairs
  with INCOMPLETE strict lists the same question is known to be NP-hard (Hoefer and
  Wagner, arXiv:1409.4304, Theorem 3 of Section 2.2, case 5; numbered 2.3 in the arXiv
  HTML form). For `k = 1` with complete lists the search of the audit found no
  complexity result for a given start and target (since then the library has
  `K1CompleteTarget.lean`, added later on 2026-12-10: the known reduction and a lemma on
  lists made complete); Rudov (arXiv:2403.12183, Theorem 1)
  characterizes when EACH unstable matching reaches EACH stable matching. The instance
  of these files does not work for `k = 1`: its target has two 1-blocking pairs in the
  tests (COMPUTED).
- ONE given target. On each bipartite graph SOME `k`-stable matching is reached from each
  start by at most `n² / 2` moves (`BipartiteShort.lean`); in each tested instance of
  these files another `k`-stable matching is 1 move from the start (COMPUTED).
- A complete graph has no degree bound: no relation to the statements by maximum degree
  (`ReachTargetBelow.lean`, `ReachTargetBip2k.lean`, `ReachTargetBip.lean`).
- Two sides (the marriage model). For complete lists on ONE set of agents (roommates)
  the library has `ReachQBFComplete.lean`, which is on reaching SOME `k`-stable matching.
- `2 ≤ k` is a hypothesis; each fixed `k` (or `k` in unary).
- The completion order is one fixed order for all agents of a side ("master list"
  after the old list); with the last agent moved to the front of it the target is not
  `k`-stable in the tests of the audit.
- What was read: by the record of its session the audit opened each of the 1,595 lines
  that it judged. The Lean kernel checks each proof.
- No earlier statement of this kind found in the audit's search (20 minutes, 41 queries,
  10 texts opened).

**On a BIPARTITE graph of maximum degree `2k`: "is this GIVEN `k`-stable matching reached?" as a reduction from 3-SAT (`ReachTargetBip2k.lean` and two files with its parts, added on 2026-12-10).**
First what is known. For ordinary blocking pairs (`k = 1`) this question is NP-complete
on two-sided markets with strict preferences (M. Hoefer and L. Wagner, "Matching
dynamics with constraints", WINE 2014, arXiv:1409.4304; in the PDF of the preprint it is
Theorem 3 of Section 2.2, case 5; the HTML form of the preprint numbers the same theorem
2.3, and that is the number in the other sections of this README). **The two gadgets of
these files follow the proof of that theorem** (appendix A.5 of the preprint, read by the
supervisor): a variable gadget of four vertices, "crossed" in the start and "parallel" in
the target, and a clause gadget on a 4-cycle whose two perfect matchings are the start
and the target. The degrees of the instance of that proof are not bounded. What the
files add: gains of at least `k` ranks for each `k ≥ 2` (pad vertices), and maximum degree
`2k` (one copy of a variable for each literal place, with linking gadgets), where each
reached matching is reached by at most `n³` moves (`ReachDeg2kShort.lean`). The three
files import `Defs.lean`,
`Complexity/NPComplete.lean` (the 3-SAT type `Formula`) and Mathlib only.

```lean
namespace Roommates.Convergence.ReachTargetBip2k

-- The vertex type `Bip2kV φ k`, the graph `bip2kGraph`, the colouring `bip2kColor`, the profile
-- `bip2kProfile`, the start `bip2kStart` and the target `bip2kTarget` are defined in `ReachTargetBip2k.lean`;
-- `Formula` and `Formula.Satisfiable` are the 3-SAT type of `Complexity/NPCompleteBounded.lean`.
theorem card_Bip2kV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Bip2kV φ k) = (4 * k - 3) * (28 * φ.clauses.length)

theorem bip2kGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : Bip2kV φ k)
    (h : (bip2kGraph φ hk).Adj u v) : bip2kColor φ k u ≠ bip2kColor φ k v

theorem bip2kGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : Bip2kV φ k) :
    (bip2kGraph φ hk).degree u ≤ 2 * k

theorem bip2kTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (bip2kGraph φ hk) (bip2kProfile φ hk).rank k (bip2kTarget φ k)

theorem reach_target_bip2k_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (bip2kGraph φ hk) (bip2kProfile φ hk).rank k
      (bip2kStart φ k) (bip2kTarget φ k) ↔ φ.Satisfiable
```

In words:

- The core (`ReachTargetBip2kCore.lean`): a structure `Inst2P2N` (variables, clauses, a
  table of ports; each literal at most twice); 4 vertices for each variable and 4 for
  each clause (`x1, x2, y1, y2`); each core vertex with `2k − 2` pairs of pad vertices; the
  lists `liftList` (the graph is "is in the list", the rank is the place in the list); a
  2-colouring; maximum degree at most `2k`. The start has each variable gadget "crossed"
  and each clause gadget as `x1–y1`, `x2–y2`; the target has each variable gadget
  "parallel" and each clause gadget as `x1–y2`, `x2–y1`. The target is `k`-stable for EACH
  instance (`targetMatching_isKStable`): the answer is not in the stability of the target.
- `core_reach_iff` (`ReachTargetBip2kDyn.lean`): the target is reached from the start
  exactly when the instance is satisfiable. `core_sound`: a condition `SoundInv` that each
  move keeps (the pad pairs never move; a variable gadget is in its first state or has
  made its choice; a clause gadget with no chosen true literal is in its first state).
  `core_complete`: four phases of moves for a satisfying assignment.
- From a formula (`ReachTargetBip2k.lean`): `formulaToInst φ` has one copy of a variable for
  each of the `3m` literal places, a clause gadget for each of the `m` clauses, and `3m`
  clause gadgets that link the copies of one variable in a cycle;
  `formulaToInst_sat_iff`; `reach_target_bip2k_iff`: the equivalence, on
  `(4k − 3) · 28m` vertices (`140m` for `k = 2`, maximum degree 4);
  `exists_bipartite_deg2k_reach_target_kStable_iff_3sat`: all parts as one statement.

What the library has for the question "is this GIVEN `k`-stable matching reached from this
start" on a bipartite graph, for each fixed `k ≥ 2` (each part is a Lean statement): at
maximum degree `2k`, a reduction from 3-SAT (these files), and each reached matching is
reached by at most `n³` moves (`ReachDeg2kShort.lean`); at maximum degree `2k + 1`, a
reduction from quantified Boolean formulas (`ReachTargetBip.lean`, above). With the facts
that are NOT in Lean (3-SAT is NP-complete: Cook 1971, Karp 1972; the instance and the
two matchings are made in polynomial time for a fixed `k`; a sequence of moves is checked
in polynomial time; and the facts named in the section above), that question is
NP-complete at maximum degree `2k` and PSPACE-complete at maximum degree `2k + 1`. For
maximum degree below `2k` see `ReachTargetBelow.lean`, below (added on 2026-12-10).

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **An adaptation of a known reduction, and no claim that `k ≥ 2` is harder than `k = 1`**
  (see the first paragraph). The audit's search (23 minutes, 17 queries, 5 papers
  opened) found no earlier statement for gains of at least `k` ranks.
- ONE profile, ONE start, ONE GIVEN target. In the audit's searches another `k`-stable
  matching is 6 moves from the start for a formula with one clause (COMPUTED): the
  files say nothing on reaching SOME `k`-stable matching, which is always possible on a
  bipartite graph (`BipartiteShort.lean`).
- The instance does not use the answer (a program of the supervisor on the text of the
  definitions, and a check of the audit on the constants in Lean). No definition of the
  instance is `noncomputable`.
- What was read: by the record of its session the audit opened each of the 2,342 lines.
  The Lean kernel checks each proof.
- Tests on the lists that Lean prints (the audit record below). The reached sets are
  large: a formula with 2 clauses has about 50,000,000 reached matchings. For the
  formula `(x ∨ x ∨ x) ∧ (¬x ∨ ¬x ∨ ¬x)`, which is not satisfiable, the audit made a
  complete search with exact keys and the supervisor one with 64-bit fingerprints: each
  found 52,395,576 reached matchings and the target not among them, for `k = 2` and for
  `k = 3`. No complete search was made for an unsatisfiable formula with 3 or more
  clauses; there the tests are of the two halves (the core statement on small
  instances; the step from a formula to an instance).
- The worker's own complete searches were for formulas with at most one clause (each
  such formula is satisfiable) and for two hand-made instances of the core; its test
  "92 of 92" is of a draft construction, not of the Lean instance. They are not named
  here as support.
- `2 ≤ k` is a hypothesis, and it is needed for this instance: with the moves of `k = 1`
  on the instance built for `k = 2`, the target of the unsatisfiable formula above is
  reached by 28 moves (COMPUTED by the audit). Each fixed `k` (or `k` in unary).
  Incomplete lists.
- The same question at maximum degree below `2k`: see `ReachTargetBelow.lean`, below.
- A STRONGER statement at maximum degree `2k` (no two vertices of degree `2k` are
  neighbours; in these files they are on 4-cycles): `ReachTargetIndep2k.lean`, below
  (added on 2026-12-10). The instance of these files has `(4k − 3) · 28m` vertices, the
  one there `(4k − 5)(4n + 24m)`.

**Maximum degree BELOW `2k`: "is this matching reached from this start?" is decided by four conditions (`ReachTargetBelow.lean` and `ReachTargetBelowCore.lean`, added on 2026-12-10).**
First what is known. Theorem 1 of the source paper (Fanelli and Moscardelli, ECAI 2025):
when each agent `i` has a gap `k_i` with `k_i ≥ ⌈(δ_i + 1) / 2⌉` (its degree `δ_i` is below
`2 k_i`), each agent is in at most one move, so each sequence of moves has at most
`⌊n / 2⌋` moves (the supervisor read the statement and its proof of five lines). The two
files prove that fact again in Lean, in the form "a pair that a move makes stays for
ever", for each instance with no "active jump" (the relation `activeJumpRel` of
`SingleInstance.lean` is empty), and they add WHICH matchings are reached: an exact
condition, and the exact number of moves. The files import `Defs.lean`,
`SingleInstance.lean` and Mathlib only.

```lean
namespace Roommates.Convergence.ReachTargetBelow

-- `KReachable`, `IsKDynamics`, `IsAcceptable` are in `Defs.lean`; in these files the gap `k` is a
-- function of the agent (`k : α → ℕ`); the end statements take the constant function.
def IsNewVert (μ₀ μ : Matching α) (u : α) : Prop :=
  μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u

def waitDep (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) (x y : α) : Prop :=
  ∃ z : α, (z = x ∨ z = μ.val x) ∧ IsNewVert μ₀ μ z ∧
    rank z (μ₀.val z) < rank z (μ.val z) + k z ∧ y = μ₀.val z

def ReachBelowCond (G : SimpleGraph α) [DecidableRel G.Adj]
    (rank : α → α → ℕ) (k : α → ℕ) (μ₀ μ : Matching α) : Prop :=
  (∀ u : α, μ₀.val u ≠ u → μ₀.val u ≠ μ.val u → μ.val u ≠ u ∨ μ.val (μ₀.val u) ≠ μ₀.val u) ∧
  (∀ u : α, IsNewVert μ₀ μ u → rank u (μ.val u) + k u ≤ G.degree u + 1) ∧
  (∀ u : α, IsNewVert μ₀ μ u → rank u (μ₀.val u) < rank u (μ.val u) + k u →
    μ.val (μ₀.val u) ≠ μ₀.val u) ∧
  (∀ u : α, ¬ Relation.TransGen (waitDep rank k μ₀ μ) u u)

def newEdgeCount (μ₀ μ : Matching α) : ℕ :=
  (Finset.univ.filter (fun u : α => μ.val u ≠ u ∧ μ.val u ≠ μ₀.val u)).card / 2

theorem kReachable_iff_reachBelowCond_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    KReachable G p.rank k μ₀ μ ↔ ReachBelowCond G p.rank (fun _ => k) μ₀ μ

theorem length_eq_newEdgeCount_of_isKDynamics_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    {h : ℕ} {σ : Fin (h + 1) → Matching α}
    (hdyn : IsKDynamics G p.rank k σ) (h0 : σ 0 = μ₀) (hlast : σ (Fin.last h) = μ) :
    h = newEdgeCount μ₀ μ ∧ newEdgeCount μ₀ μ ≤ Fintype.card α / 2

theorem checkReachBelow_iff_kReachable_of_degree_le
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : GraphProfile G) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : α, G.degree v ≤ 2 * k - 1) {μ₀ μ : Matching α}
    (hacc₀ : IsAcceptable G μ₀) (hacc : IsAcceptable G μ) :
    checkReachBelow G p.rank (fun _ => k) μ₀ μ = true ↔ KReachable G p.rank k μ₀ μ
```

In words (`μ₀` the start, `μ` the target, both acceptable; a "new" agent is matched in `μ`
to a partner that it does not have in `μ₀`):

- `ReachBelowCond` has four clauses. (1) Each pair of `μ₀` that is not a pair of `μ` has an
  agent that is matched in `μ` (a pair cannot end: one of its agents must leave it for a
  new partner). (2) Each new agent `u` has `rank u (μ u) + k ≤ degree u + 1`: the pair of
  `μ` gains at least `k` ranks for `u` when `u` is single. (3) A new agent `u` that does not
  gain `k` ranks from its partner in `μ₀` to its partner in `μ` must be left first: its
  partner in `μ₀` is matched in `μ`. (4) The relation `waitDep` ("the pair of `x` in `μ` can
  be made only after `y` has left its partner") has no cycle.
- `kReachable_iff_reachBelowCond_of_degree_le`: for each graph of maximum degree at most
  `2k − 1`, each `k ≥ 1`, each strict profile and each two acceptable matchings: `μ` is
  reached from `μ₀` exactly when the four clauses hold. The target need not be `k`-stable
  (`kReachable_iff_reachBelowCond_of_degree_le_kStable` is the form for a `k`-stable one).
- `length_eq_newEdgeCount_of_isKDynamics_of_degree_le`: EACH sequence of moves from `μ₀` to
  `μ` has exactly `newEdgeCount μ₀ μ` moves (the number of pairs of `μ` that are not pairs
  of `μ₀`), at most `n / 2`.
- `checkReachBelow`: a Boolean function (it follows `waitDep` at most `n` times from each
  agent) with `checkReachBelow … = true ↔ KReachable …` under the degree bound
  (`checkReachBelow_iff_kReachable_of_degree_le`).
- The forms for a gap that depends on the agent:
  `vecKReachable_iff_reachBelowCond_of_degree_lt` (`degree v < 2 * k v` for each `v`) and
  `vecKReachable_iff_reachBelowCond_of_noActiveJump` (any degrees, with the hypothesis that
  no active jump exists).
- The proof. Reached ⇒ clauses: a pair that a move makes stays, so each new pair is made
  exactly once, and the moves give an order with no cycle. Clauses ⇒ reached: make the
  new pairs one by one, each time one whose agents wait for no pair that is not yet
  made (`exists_sink_of_acyclic`, `stageMatching`).

What the library has for the question "is this GIVEN matching reached from this start",
for each fixed `k ≥ 2`, by the maximum degree (each part is a Lean statement): below `2k`,
the four clauses (these files; each graph); at `2k`, a reduction from 3-SAT on bipartite
graphs (`ReachTargetBip2k.lean`) and at most `n³` moves (`ReachDeg2kShort.lean`); at
`2k + 1`, a reduction from quantified Boolean formulas on bipartite graphs
(`ReachTargetBip.lean`). With the facts that are NOT in Lean (the four clauses are tested
in polynomial time: clause 4 is a search for a cycle in a digraph in which each agent
has at most 2 arrows; and the facts named in the two sections above), the question is
decided in polynomial time below `2k`, is NP-complete at `2k` and is PSPACE-complete at
`2k + 1`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the first paragraph). By the audit: the statement on the number of
  moves is a short step from Theorem 1 of the source paper and from `SingleInstance.lean`;
  the equivalence with the four clauses is the part for which its search (20 minutes, 21
  queries, 7 papers opened) found no earlier statement.
- A short idea and a long proof: about 1,000 lines, most of them for the order of the
  moves.
- No statement on running time is in Lean: `checkReachBelow` is a function that is proved
  equal to the condition, not a program with a time bound.
- The degree bound is needed. At maximum degree `2k` the equivalence fails in tests of
  the audit and of the supervisor (the target is reached with a clause false; the
  smallest instance of the audit has 5 vertices), and two sequences between the same
  two matchings can have different lengths. In those tests the other direction (the
  four clauses hold and the target is not reached) did not occur: COMPUTED, not a
  theorem.
- Each of the four clauses is needed: the audit has, for each, an instance where the
  three others hold and the target is not reached (2, 4, 3 and 4 vertices).
- For `k = 1` the bound is maximum degree 1 (single edges): no relation to the NP-hardness
  for `k = 1` on graphs of larger degree.
- Instances with a vertex of degree `2k` or more and no active jump are covered by the
  general form, but they are rare in random instances (the audit record below).
- What was read: by the record of its session the audit opened each of the 1,055 lines.
  The Lean kernel checks each proof.
- Open: the instances that have an active jump (for example at maximum degree `2k`, where
  the question is NP-complete on bipartite graphs for `k ≥ 2`).

**On a BIPARTITE graph in which no two vertices of degree at least `2k` are neighbours: "is this GIVEN `k`-stable matching reached?" as a reduction from 3-SAT (`ReachTargetForest.lean` and two files with its parts, added on 2026-12-10).**
First what is known. For ordinary blocking pairs (`k = 1`) the question is NP-hard on
two-sided instances with strict incomplete lists: M. Hoefer and L. Wagner, "Matching
dynamics with constraints" (arXiv:1409.4304), Theorem 3 of Section 2.2, case 5 (numbered
2.3 in the arXiv HTML form), proof in appendix A.5. The instance of these files FOLLOWS
that proof (the supervisor read the construction in the paper): for each variable four
vertices, "crossed" in the start and "parallel" in the target; the clause edges are at ONE
vertex of each literal, below its two variable edges, so the degree of that vertex is
not bounded; a variable is "set" by the first of its two parallel pairs, and the free
vertex of the other literal then visits its clauses one after the other. Added in these
files: padding pairs, so that each move gains `k` ranks, and a clause gadget of six
vertices of degree `k + 1` (theirs for strict preferences has four vertices on a
4-cycle). With that gadget only the literal vertices can have degree `2k` or more, and
no two of them are neighbours. So this is an ADAPTATION of a known reduction, on a class
of graphs that has a meaning for the source paper: the graphs of Theorem 1 of this
library (`StrongChar.lean`: each profile converges exactly when the vertices of degree at
least `2k` induce a forest), on which each sequence of moves ends. The three files import
`Defs.lean`, `StrongChar.lean`, `Complexity/NPComplete.lean` and Mathlib only.

```lean
namespace Roommates.Convergence.ReachTargetForest

-- `KReachable`, `IsKStable`, `StrongConverges` are in `Defs.lean`; `Formula`, `Formula.Satisfiable`
-- in `Complexity/NPComplete.lean`. `forestGraph φ hk`: `v` is a neighbour of `u` when `v` is in the
-- list `forestList φ k u`; `forestProfile φ hk`: the rank is the place in that list.
theorem card_ForestV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (ForestV φ k) =
      (8 * k - 4) * φ.numVars + (18 * k - 18) * φ.clauses.length

theorem forestGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : ForestV φ k)
    (h : (forestGraph φ hk).Adj u v) : forestColor φ u ≠ forestColor φ v

theorem forestGraph_degree_lt_of_color_true (φ : Formula) {k : ℕ} (hk : 2 ≤ k)
    (u : ForestV φ k) (hc : forestColor φ u = true) :
    (forestGraph φ hk).degree u < 2 * k

theorem forestGraph_high_indep (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : ForestV φ k)
    (hu : 2 * k ≤ (forestGraph φ hk).degree u) (hv : 2 * k ≤ (forestGraph φ hk).degree v) :
    ¬ (forestGraph φ hk).Adj u v

theorem forestTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (forestGraph φ hk) (forestProfile φ hk).rank k (forestTarget φ k)

theorem reach_target_forest_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (forestGraph φ hk) (forestProfile φ hk).rank k
      (forestStart φ k) (forestTarget φ k) ↔ φ.Satisfiable

theorem forestGraph_strongConverges (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    ∀ p : GraphProfile (forestGraph φ hk), StrongConverges (forestGraph φ hk) p.rank k
```

In words (`n` variables, `m` clauses):

- The graph `forestGraph φ hk` has `(8k − 4) n + (18k − 18) m` vertices (`12n + 18m` for
  `k = 2`) and the 2-colouring `forestColor` (`forestGraph_bipartite`).
- `forestGraph_degree_lt_of_color_true`, `forestGraph_high_indep`: each vertex of colour
  `true` has degree below `2k`, so no two vertices of degree at least `2k` are neighbours.
  The graph itself is NOT a forest (it has 4-cycles and 6-cycles); the name of the files
  comes from the condition of `StrongChar.lean` ("the vertices of degree at least `2k`
  induce a forest"; here they induce a graph with no edge: `forestGraph_high_isAcyclic`).
- `forestGraph_strongConverges`: EACH strict profile on this graph converges strongly for
  `k` (no sequence of moves visits a matching two times). By `AcyclicHighDegLength.lean`
  each sequence then has at most `|V|²` moves (that file is not imported here).
- `forestTarget_isKStable`: the target is `k`-stable for each formula.
- `reach_target_forest_iff`: the target is reached from the start exactly when the
  formula is satisfiable.
- The degree of the vertex of a literal is `(occ + 1) · k + 1`, where `occ` is the number
  of places of the literal in the formula (`rank_self_var_false` gives its rank of
  "single", which is the degree + 1): it is not bounded.
- The proof. Reached ⇒ satisfiable: an invariant (`SoundInv`: the padding pairs never
  move; a variable is not yet set or one of its literals is locked; a clause gadget that
  has left its start position has a literal whose variable is set to it). Satisfiable ⇒
  reached: three phases (`2n + 4m` moves: lock one literal of each variable; visit the
  clauses and lock the other literal; finish each clause gadget by three moves).

With the facts that are NOT in Lean (3-SAT is NP-complete; the instance is computed in
polynomial time for a fixed `k`; a sequence of at most `|V|²` moves is a certificate, by
`AcyclicHighDegLength.lean`), the question "is this given `k`-stable matching reached from
this start" is NP-complete on the bipartite graphs in which no two vertices of degree at
least `2k` are neighbours, for each fixed `k ≥ 2`.

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN: an adaptation** (the first paragraph). No statement that `k ≥ 2` is
  harder than `k = 1`.
- What it adds to the library. By maximum degree the library has: below `2k` (no vertex
  of degree `2k` or more) an exact condition that a program can test
  (`ReachTargetBelow.lean`); at `2k` a reduction from 3-SAT (`ReachTargetBip2k.lean`; its
  clause gadgets are 4-cycles of vertices of degree `2k`); at `2k + 1` a reduction from
  quantified Boolean formulas (`ReachTargetBip.lean`). These files: when vertices of
  degree `2k` or more exist but no two of them are neighbours, the question is already
  as hard as 3-SAT, although each sequence of moves ends after at most `|V|²` moves. So
  a polynomial test like the one of `ReachTargetBelow.lean` exists for this class only if
  P = NP (not in Lean).
- The degree of the high vertices is NOT bounded. For the same class with maximum degree
  `2k` see `ReachTargetIndep2k.lean`, below (added on 2026-12-10, after these files):
  its statement is STRONGER than the one of these files. What these files
  still have: a smaller instance (`(8k − 4) n + (18k − 18) m` vertices in place of
  `(4k − 5)(4n + 24m)`), a shorter proof, and the statement on strong convergence for
  EACH profile on the graph as a theorem of the file.
- ONE given target. Each sequence of moves ends in a `k`-stable matching; in each tested
  instance some `k`-stable matching is `2n` moves from the start (COMPUTED).
- The instance is not a reduction for `k = 1`: with the moves of `k = 1` the target is
  reached for two tested formulas that are not satisfiable (COMPUTED by the audit).
- `2 ≤ k` is a hypothesis; each fixed `k` (or `k` in unary). Incomplete lists.
- 32 of the 49 public theorems are helper lemmas (code, not changed).
- What was read: by the record of its session the audit opened each of the 1,686 lines
  that it judged. The Lean kernel checks each proof.
- No earlier statement found for `k ≥ 2` with this condition on the degrees, in the
  audit's search (21 minutes, 35 queries, 5 papers opened).

**On a BIPARTITE graph of maximum degree `2k` in which no two vertices of degree `2k` are neighbours: "is this GIVEN `k`-stable matching reached?" as a reduction from 3-SAT (`ReachTargetIndep2k.lean` and three files with its parts, added on 2026-12-10).**
First what is known, and what this is next to the sections above. For ordinary blocking
pairs (`k = 1`) the question is NP-hard on two-sided instances with strict incomplete
lists (M. Hoefer and L. Wagner, arXiv:1409.4304, Theorem 3 of Section 2.2, case 5; proof
in appendix A.5). In that proof, and in `ReachTargetForest.lean`, ONE vertex of a literal
has an edge to each clause of the literal, so its degree is not bounded. The instance
of these files FOLLOWS that proof in the variable gadget (four vertices, "crossed" in
the start, "parallel" in the target) and in the order of the moves ("lock one literal;
the other one visits its clauses"), and it has the clause gadget of six vertices of
`ReachTargetForest.lean`. ADDED: the places of a literal form a CHAIN of "splitters" of
six vertices; a splitter takes the signal "this literal is free", gives it to its
clause and to the next splitter of the chain. With the chain each degree is at most
`2k`, and no two vertices of degree `2k` are neighbours. So the statement is STRONGER
than the statement of `ReachTargetBip2k.lean` (maximum degree `2k`; there the vertices of
degree `2k` are on 4-cycles) and than the one of `ReachTargetForest.lean` (no two high
vertices are neighbours; there the degree is not bounded): the graphs of these files
have both properties. The four files import `Defs.lean`, `AcyclicHighDegLength.lean`,
`Complexity/NPComplete.lean` and Mathlib only.

```lean
namespace Roommates.Convergence.ReachTargetIndep2k

-- `KReachable`, `IsKStable`, `StrongConvergesIn` are in `Defs.lean`; `Formula`, `Formula.Satisfiable`
-- in `Complexity/NPComplete.lean`. `indepGraph φ hk`: `v` is a neighbour of `u` when `v` is in the
-- list `indepList φ k u`; `indepProfile φ hk`: the rank is the place in that list.
theorem card_IndepV_eq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (IndepV φ k) = (4 * k - 5) * (4 * φ.numVars + 24 * φ.clauses.length)

theorem indepGraph_bipartite (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u v : IndepV φ k)
    (h : (indepGraph φ hk).Adj u v) : indepColor φ k u ≠ indepColor φ k v

theorem indepGraph_degree_le (φ : Formula) {k : ℕ} (hk : 2 ≤ k) (u : IndepV φ k) :
    (indepGraph φ hk).degree u ≤ 2 * k

theorem indepGraph_high_indep (φ : Formula) {k : ℕ} (hk : 2 ≤ k) {u v : IndepV φ k}
    (hadj : (indepGraph φ hk).Adj u v)
    (hu : 2 * k ≤ (indepGraph φ hk).degree u)
    (hv : 2 * k ≤ (indepGraph φ hk).degree v) : False

theorem indepTarget_isKStable (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    IsKStable (indepGraph φ hk) (indepProfile φ hk).rank k (indepTarget φ k)

theorem reach_target_indep2k_iff (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    KReachable (indepGraph φ hk) (indepProfile φ hk).rank k
      (indepStart φ k) (indepTarget φ k) ↔ φ.Satisfiable

theorem indep2k_strongConvergesIn_sq (φ : Formula) {k : ℕ} (hk : 2 ≤ k) :
    StrongConvergesIn (indepGraph φ hk) (indepProfile φ hk).rank k
      (Fintype.card (IndepV φ k) * Fintype.card (IndepV φ k))
```

In words (`n` variables, `m` clauses):

- The graph `indepGraph φ hk` has `(4k − 5)(4n + 24m)` vertices (`12n + 72m` for `k = 2`) and
  the 2-colouring `indepColor` (`indepGraph_bipartite`).
- `indepGraph_degree_le`: each degree is at most `2k`. `indepGraph_high_indep`: two
  neighbours do not both have degree `2k`. By the audit's count exactly `6m` vertices
  have degree `2k` (in the tests: 6, 12 or 18 for 1, 2 or 3 clauses).
- `indepTarget_isKStable`: the target is `k`-stable for each formula.
- `reach_target_indep2k_iff`: the target is reached from the start exactly when the
  formula is satisfiable.
- `indep2k_strongConvergesIn_sq`: with the profile of the instance, each sequence of moves
  has at most `|V|²` moves (by the public `AcyclicHighDegLength.lean`). For EACH profile on
  this graph the same follows from `indepGraph_high_isAcyclic` and that file; it is not
  a statement of these files.
- The proof. Reached ⇒ satisfiable (`ReachTargetIndep2kSound.lean`): an invariant
  (`SoundInv`: the padding pairs never move; a variable is not yet set or one of its
  literals is locked; a splitter is in one of four "safe" states or its literal is free;
  a clause gadget that has left its start position has a free literal). Satisfiable ⇒
  reached (`ReachTargetIndep2kComp.lean`): four phases (lock the false literal of each
  variable; move the splitters of the false literals; pass the signal of each true
  literal down its chain; finish each clause gadget by three moves).

With the facts that are NOT in Lean (3-SAT is NP-complete; the instance is computed in
polynomial time for a fixed `k`; a sequence of at most `|V|²` moves is a certificate, by
`AcyclicHighDegLength.lean`), the question "is this given `k`-stable matching reached from
this start" is NP-complete on the bipartite graphs of maximum degree `2k` in which no two
vertices of degree `2k` are neighbours, for each fixed `k ≥ 2`. The library then has, for
each fixed `k ≥ 2` and with the facts named in each section: maximum degree below `2k`: a
test (`ReachTargetBelow.lean`); maximum degree `2k`: NP-complete, also with no two
vertices of degree `2k` neighbours (these files; `ReachDeg2kShort.lean` for "in NP" on
each graph of maximum degree `2k`); maximum degree `2k + 1`: PSPACE-complete
(`ReachTargetBip.lean`).

What this is, and what it is not (the judgments of the audit of these files, and what
the supervisor checked):

- **PARTLY KNOWN** (the first paragraph): the variable gadget and the order of the moves
  follow the known reduction for `k = 1`; the chain of splitters is the added part. No
  statement that `k ≥ 2` is harder than `k = 1`.
- The condition of `ReachTargetBelow.lean` fails with ONE vertex of degree `2k`: the
  worker and the audit have an instance with 6 vertices, maximum degree 4 and one vertex
  of degree 4 on which the target is reached and the first clause of `ReachBelowCond` is
  false (COMPUTED).
- ONE given target. Each sequence of moves ends in a `k`-stable matching.
- The tests of formulas that are NOT satisfiable are complete searches for 2 clauses
  only (the audit: 14 formulas; the supervisor: 6). With 3 clauses a search does not
  end (more than 150,000,000 reached matchings in a search of the supervisor). For
  larger formulas the statement rests on the Lean proof, which the audit read in full.
- The instance is not a reduction for `k = 1`: with the moves of `k = 1` the target of a
  formula that is not satisfiable is reached after 26 moves (COMPUTED by the audit).
- `2 ≤ k` is a hypothesis; each fixed `k` (or `k` in unary). Incomplete lists.
- The two statements on the number of moves in `ReachTargetIndep2k.lean` are for the
  profile of the instance (see "In words").
- 68 of the 88 public theorems that the audit counted are helper lemmas; two of them
  are copies of two others (code, not changed). The count of this README (90) has two
  more, with an attribute.
- What was read: by the record of its session the audit opened each of the 3,396 lines
  that it judged. The Lean kernel checks each proof.
- Open: a start that is the empty matching.
- No earlier statement found for `k ≥ 2` with these two conditions on the degrees, in
  the audit's search (22 minutes, 22 queries, 6 texts opened).

**Thresholds for weak convergence (`WeakThresholds.lean`).** `weakConvergenceThreshold G` is
the least `k ≥ 1` such that each strict profile on `G` converges weakly for `k`;
`weakEmptyConvergenceThreshold G` is the same from the empty matching.

```lean
theorem oddCycle_all_thresholds_eq_two {m : ℕ} (hm : 1 ≤ m) :
    weakEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    weakConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    strongEmptyConvergenceThreshold (cycleGraph (2 * m + 1)) = 2 ∧
    strongConvergenceThreshold (cycleGraph (2 * m + 1)) = 2

theorem evenCycle_all_thresholds {m : ℕ} (hm : 2 ≤ m) :
    weakEmptyConvergenceThreshold (cycleGraph (2 * m)) = 1 ∧
    weakConvergenceThreshold (cycleGraph (2 * m)) = 1 ∧
    strongEmptyConvergenceThreshold (cycleGraph (2 * m)) = 2 ∧
    strongConvergenceThreshold (cycleGraph (2 * m)) = 2

theorem weakEmptyConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2

theorem weakConvergenceThreshold_top {N : ℕ} (hN : 1 ≤ N) :
    weakConvergenceThreshold (⊤ : SimpleGraph (Fin N)) = (N + 1) / 2

theorem graphThreshold_lt_weakEmptyConvergenceThreshold_top {N : ℕ} (hN : 7 ≤ N) :
    graphThreshold (⊤ : SimpleGraph (Fin N)) <
      weakEmptyConvergenceThreshold (⊤ : SimpleGraph (Fin N))
```

The last statement in words: for `N ≥ 7` and `k = (N - 1)/2`, each profile on `K_N` has a
`k`-stable matching (Part 1), and some profile has no sequence of `k`-blocking moves from the
empty matching to a `k`-stable matching.

A caution on the word "threshold". These numbers are a least `k` (`Nat.find`). Weak
convergence is not monotone in `k` for one profile (Theorem 4), so for a general graph "each
`k` above the threshold" does not follow from the definition. On complete graphs and on
cycles it holds, because strong convergence holds from that value on.

## Earlier work, and what has no earlier result found

Two audits by an independent AI session searched for earlier results (the first: 40 minutes,
235 queries; the second: 64 queries and 8 primary sources read). Their result, statement by
statement:

- Theorem 1: the paper's Theorems 1 and 4 are special cases. For the converse and for the
  graphs between these cases: no earlier result found.
- Theorem 2: the paper's bound is `|N|³/8`. For the bound `|A| · |B|` and the exact value on
  paths: no earlier result found.
- Theorem 3: `k = 1` is Roth and Vande Vate, *Random paths to stability in two-sided
  matching*, Econometrica 58 (1990). For `k ≥ 2`: no earlier result found.
- Theorem 4: no earlier result found.
- Theorem 5: for `k = 1` the jump relation is the digraph `P(G)` of Abraham, Levavi, Manlove
  and O'Malley (Internet Mathematics 5 (2008)). That acyclic preferences give convergence of
  blocking-pair dynamics is known (Lebedev, Mathieu, Viennot, Gai, Reynier and de
  Montgolfier, arXiv:cs/0612108; Ackermann, Goldberg, Mirrokni, Röglin and Vöcking, SIAM J.
  Comput. 40 (2011)); the converse for `k = 1` is a short corollary. For `k ≥ 2` and for one
  threshold for each agent: no earlier result found.
- The number of moves on the graphs of Theorem 1: a short corollary of the paper's Theorems
  1 and 4, as said above; the constant 1 is the addition.
- Exponentially many moves in a convergent instance: known for `k = 1` (Mathieu, *Upper
  bounds for stabilization in acyclic preference-based systems*, SSS 2007; Hoefer, *Local
  matching dynamics in social networks*, ICALP 2011 and Inf. Comput. 222 (2013)). For
  `k ≥ 2`: no earlier result found.
- Weak convergence on general graphs: the sufficient condition is a short corollary of
  Theorem 3 of this library (no outside paper with it was found). The two examples: no
  earlier result found.
- `WeakEmptyHardnessK.lean`: no earlier result found for a degree threshold `2k` of this kind,
  and no short derivation of the file's statements from the older public files (the
  fourteenth audit: 8 more queries, after the 84 queries and 6 sources of the four audits
  before it; padding the `k = 2` graph with leaves fails for `k = 3, 4`).
- `WeakEmptyHardness.lean`: no earlier result found for the hardness of weak convergence from
  the empty matching, for `k ≥ 2` (the thirteenth audit: 12 more queries, after the 72
  queries and 6 sources of the three audits before it).
- `WeakHardnessDeg4.lean`: no earlier result found for the hardness at maximum degree 4 (the
  twelfth audit: 8 more queries). Inside this repository it is a short corollary of
  `WeakHardness.lean` by hand (see its section). For other graph problems a threshold of
  the same kind (maximum degree 3 easy, maximum degree 4 hard) is known: the audit names
  the matching cut problem (Chvátal 1984) and bipartizing matchings (Lima and co-authors).
- `WeakHardnessK.lean`: no earlier result found for the hardness for a general `k`, and no
  short derivation of the statements for `k ≥ 3` from the `k = 2` file (the eleventh audit:
  14 more queries and one more paper, after the 50 queries of the tenth audit; padding the
  `k = 2` graph with leaves does not work, because the drain vertices lose their effect).
- `WeakHardness.lean`: no earlier result found for the hardness of "each profile on the graph
  converges weakly" or of the cut-cover condition, and no short proof from the papers read
  (the tenth audit: 50 queries and 6 documents read in source; papers on paths to stability,
  on graphs that ensure stable matchings, on hedonic games, and on induced odd cycles and
  matching cuts in graphs of bounded degree).
- `WeakProfilePi2.lean`: no earlier result found for `Π₂ᵖ`-hardness or PSPACE-hardness of
  weak convergence of one profile from each start, for matching with ordinal lists and
  moves of pairs (two audits: 54 queries and 5 sources read, then 32 more queries and 3
  sources read). The closest work that the audits name is in another model:
  V. S. Mirrokni and A. Skopalik, "On the complexity of Nash dynamics and sink
  equilibria" (EC 2009, arXiv:0902.0382). For classes of games that are given in a short
  form, among them many-to-one two-sided market games with utilities, where one player
  moves at a time, they show that to decide whether a sink equilibrium other than a
  pure Nash equilibrium exists is PSPACE-hard (their Theorem 11, as the audit read it;
  the abstract says PSPACE-complete for most of the problems that the paper treats).
  Their reduction uses weights and sets of markets as strategies; the audit found no
  way from it to one-to-one matching with ordinal lists.
- `WeakProfileDeg3kNP.lean`: the earlier work is the one named for `WeakProfileDegNP.lean`
  and `WeakProfileEachDeg.lean` (the audit of this file made no search of its own).
- `WeakProfileDeg3kPi2.lean`: the earlier work is the one named for `WeakProfilePi2.lean` and
  `WeakProfileDegPi2.lean` (the audit of this file made no search of its own).
- `ReachDeg2kShort.lean`: the audit of this file made a search of its own (129 queries,
  97 pages; 2026-12-09). No earlier result found for a polynomial bound on the length
  of a shortest sequence of `k`-blocking moves between two matchings at maximum degree
  `2k`. The closest work that it names: M. Hoefer and L. Wagner, "Locally stable
  marriage with strict preferences" (ICALP 2013; arXiv:1207.1265), in a model with a
  visibility rule: for CORRELATED preferences each matching that is reached is
  reached by `O(|E|³)` steps (their Theorem 4), and for general strict preferences
  some starts have only exponentially long sequences to a locally stable matching;
  and Fanelli and Moscardelli (2025), whose bounds are for a degree below `2k` and
  for forests. A search of this kind does not prove that no earlier result exists.
- `ReachQBFLower.lean` and its seven parts: the earlier work is the one named for
  `ReachQBFDefs.lean` to `ReachQBFIff.lean`. The audit of these files made a search of its
  own (15 minutes, 75 queries): no earlier statement on reaching a stable or `k`-stable
  matching by blocking pairs with a PSPACE-hardness result found; the closest texts that
  it names are on other models (reconfiguration of matchings with no preferences, token
  sliding, best responses in games).
- `ReachQBFLowSplit.lean`, `ReachQBFLowInst.lean`, `ReachQBFLow.lean`: the earlier work is the
  one named for `ReachQBFDefs.lean` to `ReachQBFIff.lean` (the audit of these files made no
  search of its own).
- `ReachQBFDeg.lean`: the earlier work is the one named for `ReachQBFDefs.lean` to
  `ReachQBFIff.lean` (the audit of this file made no search of its own).
- `ReachQBFComplete.lean`: the earlier work is the one named for `ReachQBFDefs.lean` to
  `ReachQBFIff.lean` (the audit of this file made no search of its own).
- `ReachQBFDefs.lean` to `ReachQBFIff.lean`: no earlier result found for PSPACE-hardness of
  "can this matching reach a stable matching" in a model of stable matching or roommates
  with ordinal lists (two audits: 40 and 15 queries; 5 papers read in full). The closest
  work that the audits name, each in another model: V. S. Mirrokni and A. Skopalik (EC
  2009, arXiv:0902.0382): for games in a short form, among them many-to-one two-sided
  markets with cardinal utilities and moves of ONE player, "is this state in a sink
  equilibrium" and "is there a sink equilibrium that is not a pure Nash equilibrium"
  are PSPACE-hard; A. Fabrikant, C. Papadimitriou and K. Talwar (STOC 2004): in
  congestion games, to find a Nash equilibrium that is reached from a given state is
  PSPACE-complete (there some equilibrium is always reached); M. Hoefer and L. Wagner
  (ICALP 2013, arXiv:1207.1265): for LOCALLY stable matching (`k = 1`; a pair can block
  only when the two agents are close in a network), "a locally stable matching is
  reached from this matching" is NP-hard, and each path can be exponentially long;
  M. Hoefer (ICALP 2011): starts from which no locally stable matching is reached, with
  no hardness of that question; H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin
  and B. Vöcking (EC 2008): in classical two-sided markets a short path to a stable
  matching exists from each matching.
- `WeakProfileEachDeg.lean`: no earlier result found for a change of the each-start question
  at maximum degree `2k` (12 queries and 2 sources of the audit of this file). Fanelli
  and Moscardelli 2025 has no statement on the maximum degree, as far as the audit could
  read it (the record and abstract page; it could not read the full text), and the
  later work that cites it treats the threshold `K(N)` of complete lists. Cseh, Irving
  and Manlove 2016 and Biró, Manlove and McDermid 2012 treat classical stable roommates
  (`k = 1`) with lists of bounded length (egalitarian matchings, ties, the least number
  of blocking pairs): other questions.
- `WeakProfileDegPi2.lean`: the earlier work is the one named for `WeakProfilePi2.lean` and
  `WeakProfileDegNP.lean` (the audit of this file made no search of its own; it notes
  that no earlier search used the words "bounded degree" and "`Π₂ᵖ`" together).
- `ReachTargetIndep2k.lean` and its three parts: the variable gadget and the order of the
  moves follow the reduction of Hoefer and Wagner for `k = 1` (arXiv:1409.4304, Theorem 3
  of Section 2.2, case 5; appendix A.5); the clause gadget is the one of
  `ReachTargetForest.lean`; the chain of splitters is added. No earlier statement found
  for `k ≥ 2` with maximum degree `2k` and no two vertices of degree `2k` neighbours, in
  the search of the audit of these files (22 minutes, 22 queries, 6 texts opened).
- `ReachTargetForest.lean` and its two parts: the variable gadget, the clause edges at one
  vertex of each literal and the order of the moves follow the reduction of Hoefer and
  Wagner for `k = 1` (arXiv:1409.4304, Theorem 3 of Section 2.2, case 5; appendix A.5); the
  padding pairs and the clause gadget of six vertices are added. No earlier statement
  found for `k ≥ 2` with this condition on the degrees, in the search of the audit of
  these files (21 minutes, 35 queries, 5 papers opened).
- `ReachTargetBelow.lean` and `ReachTargetBelowCore.lean`: Theorem 1 of the source paper (each
  agent is in at most one move when its degree is below `2k`; at most `⌊n / 2⌋` moves). No
  earlier statement found of the condition for WHICH matchings are reached, in the
  search of the audit of these files (20 minutes, 21 queries, 7 papers opened).
- `ReachTargetBip2k.lean` and its two parts: the variable gadget and the clause gadget follow
  the proof of Hoefer and Wagner for `k = 1` (arXiv:1409.4304, Theorem 3 of Section 2.2 in
  the PDF, Theorem 2.3 in the HTML form; appendix A.5). No earlier statement found for
  gains of at least `k` ranks with `k ≥ 2`, in the search of the audit of these files (23
  minutes, 17 queries, 5 papers opened).
- `ReachTargetBipComplete.lean` and `ReachTargetBipCompleteCore.lean`: for `k = 1` and
  INCOMPLETE lists the same question is NP-hard (Hoefer and Wagner, arXiv:1409.4304,
  Theorem 3 of Section 2.2, case 5; Hoefer, Vaz and Wagner, "Dynamics in matching and
  coalition formation games with structural constraints", Theorem 3, case 6); for
  `k = 1` in a two-sided model, Rudov (arXiv:2403.12183, Theorem 1) characterizes when
  each unstable matching reaches each stable matching. No earlier statement found for
  `k ≥ 2`, or of a PSPACE-hardness result with complete lists, in the search of the
  audit of these files (20 minutes, 41 queries, 10 texts opened).
- `ReachTargetBip.lean` and its seven parts: for `k = 1` the same question is NP-hard
  (Hoefer and Wagner, arXiv:1409.4304, Theorem 2.3). No earlier statement found for
  `k ≥ 2`, or with a PSPACE-hardness result for reaching a given matching by blocking
  pairs, in the search of the audit of these files (20 minutes, 18 queries, 5 papers
  opened).
- `TargetUpperMatchedCore.lean`, `TargetUpperMatched.lean`, `TargetExactAll.lean` (the value for each number
  of agents): they stand on `TargetUpper.lean`, `TargetExact.lean`, `TargetLower.lean` and
  `TargetLowerMore.lean` of this library. No earlier statement of these values found in
  the search of the audit of these files (10 minutes, 11 queries).
- `TargetExact.lean` (the largest least number of moves as one statement): its two halves
  are theorems of this library (`TargetUpper.lean`, `TargetLowerMore.lean`). No earlier
  statement of this value found in the search of the audit of this file (12 minutes,
  35 entries of queries).
- `TargetUpperDecomp.lean`, `TargetUpperMoves.lean`, `TargetUpper.lean` (an upper bound on the number of
  moves to a given stable matching): the known bounds are to SOME stable matching (A. E.
  Roth and J. H. Vande Vate, "Random paths to stability in two-sided matching"; P. Biró
  and G. Norman, "Analysis of stochastic matching markets"; V. K. Garg and C. Hu,
  arXiv:2007.07121; H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking,
  "Uncoordinated two-sided matching markets"; E. Diamantoudi, E. Miyagawa and L. Xue,
  "Random paths to stability in the roommate problem"). No earlier linear upper bound to
  a GIVEN stable matching found in the search of the audit of these files (22 minutes,
  16 queries).
- `BestPairsSeparation.lean` (best blocking pairs against all blocking pairs, for one start
  and one stable matching): the theorems for all starts at once are Theorem 1 of K.
  Rudov, "Fragile stable matchings" (arXiv:2403.12183), and, for some stable matching,
  H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated
  two-sided matching markets". No earlier example of this kind found in the searches
  of the two audits of this question (94 and 33 queries).
- `TargetLowerMoreDef.lean`, `TargetLowerMore.lean` (a second lower-bound family): it comes from
  the 12-agent instance with 14 moves that was computed in the check of the first
  family; it is not from a paper. No earlier lower bound above `n` on the least number
  of moves found in the search of the audit of these files (16 minutes, 65 queries).
- `RoommatesTestCore.lean`, `RoommatesTestPhase1.lean`, `RoommatesTest.lean` (a test for the roommates
  condition): the first phase of the algorithm of R. W. Irving, "An efficient algorithm
  for the 'stable roommates' problem", Journal of Algorithms 6 (1985), 577-595 (Lemma 1,
  Corollary 1.3); a version of it that marks pairs: J. Chen, D. Hermelin, M. Sorge and H.
  Yedidsion, "How hard is it to satisfy (almost) all roommates?" (arXiv:1707.04316,
  Algorithm 1, Proposition 1); algorithms for a stable matching with lists that are not
  complete and for all pairs that are in some stable matching, as recalled in the
  introduction of T. Fleiner, R. W. Irving and D. F. Manlove, "Efficient algorithms for
  generalized stable marriage and roommates problems", Theoretical Computer Science 381
  (2007), 162-176. No earlier test for "each unstable matching reaches each stable
  matching" on one set of agents found in the search of the audit of these files (16
  minutes, 48 queries).
- `TargetLowerDef.lean`, `TargetLower.lean` (a lower bound on the number of moves to a given
  stable matching): the family was found by computation in the check of the linear
  upper bounds of this library. The exponential lower bounds of H. Ackermann, P. W.
  Goldberg, V. S. Mirrokni, H. Röglin and B. Vöcking, "Uncoordinated two-sided matching
  markets" (Theorems 2 and 6) and of K. Rudov, "Fragile stable matchings"
  (arXiv:2403.12183, Theorem 2) are for random sequences of moves. No earlier lower
  bound above `n` on the least number of moves found in the search of the audit of
  these files (15 minutes, 53 queries).
- `RoommatesShort.lean` (short forms of the roommates condition): the example with one
  blocking pair is in E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability
  in the roommate problem" (end of Section 2); the form with almost stable matchings,
  for complete lists and equal sides, is in Theorem 1 of K. Rudov, "Fragile stable
  matchings" (arXiv:2403.12183). No earlier statement of the two short forms as the
  exact condition found in the search of the audit of this file (15 minutes, 33
  queries).
- `TargetLinear.lean`, `TargetLinearCore.lean` (linear bounds to a given stable matching): the
  known bounds are to SOME stable matching (see `NearestStable.lean`), or for correlated
  preferences (M. Hoefer and L. Wagner, "Matching dynamics with constraints",
  arXiv:1409.4304). No earlier linear bound to a GIVEN stable matching found in the
  search of the audit of these files (22 minutes, 18 queries).
- `FragmentBest.lean` and its four parts (best blocking pairs; sides of any sizes): for
  complete lists and equal sides the equivalence is in K. Rudov, "Fragile stable
  matchings" (arXiv:2403.12183; the sentence before Theorem 1). "Some stable matching is
  reached by best moves": H. Ackermann, P. W. Goldberg, V. S. Mirrokni, H. Röglin and B.
  Vöcking, "Uncoordinated two-sided matching markets", Theorem 4; Á. Cseh and M.
  Skutella, "Paths to stable allocations" (arXiv:1211.2169), Theorem 4.3. No earlier
  proof of the equivalence for other shapes found in the search of the audit of these
  files (25 minutes, 81 queries).
- `RoommatesAny.lean` and its four parts (one set of agents, each graph): E. Diamantoudi, E.
  Miyagawa and L. Xue, "Random paths to stability in the roommate problem": some stable
  matching is reached (Theorem 1); not each one need be (a remark with an example at
  the end of Section 2). No earlier exact condition or proof of the equivalence found
  in the search of the audit of these files (40 minutes, 68 queries; several papers
  on the roommates problem seen as abstracts only).
- `FragmentGenConv.lean` (sides of any sizes, lists complete or not): for complete lists and
  equal sides the theorem is Theorem 1 of K. Rudov, "Fragile stable matchings"
  (arXiv:2403.12183), whose footnotes say that the results can be extended. No earlier
  written-out condition, proof of the equivalence, or bound on the number of moves to
  a given stable matching for other shapes found in the search of the audit of this
  file (30 minutes, 164 queries). The matched-set statement is known (two sides: D.
  Gale and M. Sotomayor (1985), Theorem 1; one set of agents: a footnote of E.
  Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability in the roommate
  problem").
- `FragmentGenTest.lean`: the matched-set theorem and the two extremal stable matchings are
  textbook facts (D. Gale and M. Sotomayor, "Some remarks on the stable matching
  problem", Discrete Applied Mathematics 11 (1985), Theorem 1 and Corollaries 1 and 3).
  No earlier result found for the completeness of the test, which is for a condition
  of this library (search of the audit of this file: 15 minutes, 62 queries).
- `FragmentGen.lean` and its six parts (sides of any sizes, lists complete or not): for
  complete lists and equal sides the condition is the non-trivial fragment of K. Rudov,
  "Fragile stable matchings" (arXiv:2403.12183), whose footnotes 17, 22 and 47 say that
  the definitions and results can be extended to other markets and do not write the
  definition out. No earlier written-out condition for other shapes, no earlier
  floor-set statement for each graph and no earlier example of this kind found in the
  search of the audit of these files (40 minutes, 130 queries). One direction only is
  in Lean.
  (CORRECTION, added later on 2026-12-10: an earlier example of a stable matching that is
  not reached exists. E. Diamantoudi, E. Miyagawa and L. Xue, "Random paths to stability
  in the roommate problem", note at the end of their Section 2 that not each stable
  matching is reached, with a marriage example of 3 men and 3 women with lists that
  are not complete: a matching with one blocking pair only, which leads to one of the
  two stable matchings. It is a case of the guarded part. The audit's search did not
  name it; the supervisor read it. The example of these files has complete lists and
  sides of different sizes.)
- `FragmentDyn.lean` (complete lists): the theorem is Theorem 1 of K. Rudov, "Fragile stable
  matchings" (arXiv:2403.12183); the proof goes another way than the paper's. No earlier
  bound on the number of moves to a GIVEN stable matching in this setting found in the
  search of the audit of this file (20 minutes, 64 queries).
- `Fragment.lean` and its three parts (complete lists): fragments, Lemma 1 and Theorem 1
  are those of K. Rudov, "Fragile stable matchings" (arXiv:2403.12183, Section 3.1; the
  online appendix, Lemma 4); the closed sets of one stable matching and the splice of
  two stable matchings are in M. Hoffman, D. Moeller and R. Paturi, "Jealousy graphs:
  structure and complexity of decentralized stable matching" (Lemmas 16 to 18). No
  earlier statement found of a test for "a non-trivial fragment exists" without a list
  of all stable matchings, in the search of the audit of these files (40 minutes, 140
  queries).
- `K1TargetDeg3.lean` and its three parts (`k = 1`, each degree at most 3): NP-hardness with
  no bound on the degree, and the four agents of a variable, are those of Hoefer and
  Wagner (arXiv:1409.4304, Theorem 3 of Section 2.2, case 5, appendix A.5). No earlier
  statement found with a bound on the degree, in the search of the audit of these files
  (30 minutes, 54 queries, 8 texts opened). The audit names NP-hardness results with
  short lists for other processes (C. Cheng: agents that arrive one by one; J. Chen,
  arXiv:1906.12274: "divorce" operations); the supervisor did not open these two texts.
- `K1ShortPath.lean` and its three parts (`k = 1`): the locked sets follow the fragments of
  K. Rudov, "Fragile stable matchings" (arXiv:2403.12183, Section 3.1, Lemma 1, Theorem 1).
  No earlier statement found of the equivalence on the class "one side of degree at most
  2", of the bound there, or of the normal form, in the search of the audit of these
  files (25 minutes, 45 queries, at least 9 texts opened).
- `K1CompleteTarget.lean` and its two parts (`k = 1`): the reduction for incomplete lists is
  the theorem of Hoefer and Wagner (arXiv:1409.4304, Theorem 3 of Section 2.2, case 5;
  appendix A.5; also Theorem 3, case 6, of the text with Vaz), proved again in Lean. For
  complete lists: Roth and Vande Vate (Econometrica 58, 1990) and Rudov (arXiv:2403.12183,
  Theorem 1) are the closest statements that were read. No earlier statement found of
  the lemma on lists made complete at their end, or of the statement for complete
  lists, in the search of the audit of these files (35 minutes; 164 queries and
  look-ups of citing papers).
- `NearestStable.lean` (`k = 1`): the theorem of Diamantoudi, Miyagawa and Xue (Games and
  Economic Behavior 48, 2004, Theorem 1), whose proof gives at most `3n` moves by counting
  (not stated there). No earlier text found that STATES a linear number of moves, in the
  search of the audit of this file (30 minutes, 32 queries, 16 texts opened).
- `BipartiteK1Target.lean` and its two parts (`k = 1`): the digraph is the jealousy graph of
  Hoffman, Moeller and Paturi (WINE 2013, Definition 10), and one half of the equivalence
  rests on their Lemma 16; for the bipartite statements see Rudov (arXiv:2403.12183,
  Theorem 1). No earlier statement found of the equivalence for starts that are a part
  of a stable matching on all graphs, or of the bounds, in the search of the audit of
  these files (30 minutes, 139 queries and fetches, 8 papers read in full).
- `ShortestPathExpBip.lean` and its six parts: for `k = 1`, Hoefer and Wagner (arXiv:1409.4304,
  Theorem 2.3) show that it is NP-hard to decide if a given stable matching is reached in
  the two-sided case; their bound on the number of moves (Theorem 2.2) is for correlated
  preferences. With a visibility rule: Hoefer and Wagner, arXiv:1207.1265, Theorem 5. No
  earlier statement found for `k ≥ 2` in the search of the audit of these files (30
  minutes, 52 queries, 15 texts opened).
- `BipartiteShort.lean`: for `k = 1` the statement is known (Ackermann, Goldberg, Mirrokni,
  Röglin and Vöcking 2011, Theorem 4; with ties and incomplete lists: Hoefer and Wagner,
  arXiv:1409.4304, Theorem 3.1). No earlier statement found for `k ≥ 2` in the search of
  the audit of this file (30 minutes, 54 rounds: `k`-stability; ties, partial orders and
  semiorders; switching costs; the papers that cite the works above).
- `ShortestPathExpAny.lean` and its four parts: the earlier work is the one named for
  `ReachDeg2kShort.lean` and for `ShortestPathExp.lean` (the audit of these files made no
  search of its own).
- `ShortestPathExpLow.lean`: the earlier work is the one named for `ReachDeg2kShort.lean`
  and for `ShortestPathExp.lean` (the audit of this file made no search of its own).
- `ShortestPathExpDeg.lean`: the earlier work is the one named for `ShortestPathExp.lean`
  (the audit of this file read the paper of Hoefer and Wagner again and made no
  other search).
- `ShortestPathExp.lean`: no earlier result found for exponentially long SHORTEST paths
  to a stable matching in a model with ordinal lists and moves of pairs that can see
  each agent (an audit before the Lean file: 18 queries and 8 texts read). The closest
  work that the audits name: M. Hoefer and L. Wagner, "Locally stable marriage with
  strict preferences" (ICALP 2013, arXiv:1207.1265), Theorem 5: for LOCALLY stable
  matching, where a pair can block only when the two agents are close in a network,
  each sequence to a locally stable matching can have exponential length; A. Fabrikant,
  C. Papadimitriou and K. Talwar (STOC 2004) for congestion games; V. S. Mirrokni and
  A. Skopalik (2009, named above) for games in a short form. For `k = 1` and no
  network the path is short (Diamantoudi, Miyagawa and Xue 2004).
- `WeakProfilePi2Comp.lean`: the earlier work is the one named for `WeakProfilePi2.lean`
  and `WeakProfileCoNPComp.lean` (the audit of this file made no search of its own).
- `WeakProfileCoNPComp.lean`: no earlier result found for a lemma that keeps weak
  convergence when incomplete lists are made complete, or for coNP-hardness of weak
  convergence of one profile from each start on complete lists (the twenty-second
  audit: 12 more queries). To make lists complete with one fixed order is a usual
  step in hardness proofs for stable matching; the audit names, for lists that come
  from one order: R. W. Irving, D. F. Manlove and S. Scott, "The stable marriage problem
  with master preference lists" (Discrete Appl. Math., 2008), and R. Bredereck,
  K. Heeger, D. Knop and R. Niedermeier, "Multidimensional stable roommates with master
  list" (arXiv:2009.14191); both are on `k = 1` and on other questions.
- `WeakProfileDegCoNP.lean`, `WeakProfileDegDP.lean`: no earlier result found for
  coNP-hardness or DP-hardness of weak convergence of one profile from each start with
  `k ≥ 2` on graphs of bounded degree (the twenty-first audit: 14 more queries in 1
  minute, after the queries of the twentieth audit).
- `WeakProfileDegNP.lean`: no earlier result found for the hardness of weak convergence of
  one profile from each start with `k ≥ 2` on graphs of bounded degree (the twentieth
  audit: 22 more queries in 2 minutes and 4 sources read). The closest work that the
  audit names is on other questions: Á. Cseh, R. W. Irving and D. F. Manlove, "The stable
  roommates problem with short lists" (arXiv:1605.04609; `k = 1`, lists of bounded
  length, no moves); P. Biró, D. F. Manlove and E. J. McDermid, "Almost stable matchings
  in the roommates problem with bounded preference lists" (Theoret. Comput. Sci. 432
  (2012), 10–20; the least number of blocking pairs, no moves).
- `WeakProfileCoNP.lean`, `WeakProfileSum.lean`: no earlier result found for coNP-hardness,
  DP-hardness or a harder class for weak convergence of one profile from each start with
  `k ≥ 2` (the nineteenth audit: 24 more queries in 2 minutes and 3 sources read). The
  closest work that the audit names is on other models and other questions: F. Brandt,
  M. Bullinger and A. Wilczynski ("Reaching individually stable coalition structures",
  arXiv:2211.09571; hedonic games, from a GIVEN partition: "some sequence of deviations
  reaches a stable partition" is NP-hard and "each sequence ends" is coNP-hard);
  Fabrikant, Jaggard and Schapira (below; weakly acyclic games with moves of one player);
  Hoefer and Wagner (below). The class DP and its complete problem: C. H. Papadimitriou
  and M. Yannakakis, J. Comput. System Sci. 28 (1984), 244–259.
- `WeakProfileEachStart.lean`: no earlier result found for the complexity of weak convergence
  of one profile from each start with `k ≥ 2` (the eighteenth audit: 18 more queries in 2
  minutes and 3 sources read, after the 39 queries of the two audits before it). The case
  `k = 1` is known (see the section). The closest work that the audit names is on other
  models: Hoefer and Wagner (below; `k = 1`, a path from a given matching); for weakly
  acyclic games with moves of one player, K. R. Apt and S. Simon (arXiv:1206.0130) and
  A. Fabrikant, A. D. Jaggard and M. Schapira (arXiv:1108.2092).
- `WeakProfileDeg2k.lean`: no earlier result found for the complexity of weak convergence of
  one profile from the empty matching with `k ≥ 2` (the seventeenth audit, with the search
  of the audit before it: 39 queries, 5 sources read; papers on paths to stability, on
  better-response dynamics in matching markets and on reachability of stable matchings).
  The case `k = 1` is known (see the section). The closest work that the audit names is
  on another model: for locally stable matching in a social network (`k = 1`), M. Hoefer
  and L. Wagner (arXiv:1207.1265, arXiv:1409.4304) have NP-hardness results for reaching a
  stable matching.
- `WeakEmptyExact2.lean`: no earlier result found for the chain obstruction (the fifteenth
  audit: 12 more queries). Its lemma is a short corollary of `WeakChar.lean` (see its
  section).
- `WeakEmptyExact.lean`: no earlier result found for Theorems 15 and 15b with `k ≥ 2` (the
  ninth audit: nine groups of papers on paths to stability and on graphs that ensure stable
  matchings).
- `WeakExact.lean`: for the reverse direction of Theorem 13 with `k ≥ 2` or with one threshold
  for each agent: no earlier result found, and no short proof from the other files (the
  eighth audit: 42 minutes, 42 queries, 12 citation sweeps, 16 papers read in source; the
  graph `K_5` minus one edge at `k = 2` is outside each of the other convergence theorems of
  this library). `k = 1` is known, as said above.
- `WeakChar.lean`: for `k ≥ 2`, no earlier result found for Theorems 10, 11 and 12, and no
  short proof from the other files of this library (the seventh audit: 30 minutes, 14
  sources read or checked). For `k = 1`
  Theorem 10 is Roth and Vande Vate 1990 and Theorem 11 follows from Abeledo and Isaak,
  *A characterization of graphs that ensure the existence of stable matchings*, Math.
  Social Sciences 22 (1991); the audit wrote both reductions in Lean.
- Thresholds: `weakConvergenceThreshold_top` for `N ≥ 5` and the values on cycles are short
  corollaries of the paper's Theorems 1 and 2, of Roth and Vande Vate, and of the odd-cycle
  instance with no stable matching. For `weakEmptyConvergenceThreshold_top` and the strict
  inequality for `N ≥ 7`: no earlier result found. For `k = 1` no such gap exists: when a
  stable matching exists, a path to stability exists (Diamantoudi, Miyagawa and Xue, Games
  and Economic Behavior 48 (2004)).

"No earlier result found" is the result of these searches. It is not a claim that the
statement is new.

## Not in this version

- The largest number of moves on each tree; the exact largest number of moves on the graphs
  of Theorem 1 (between about `(2/7)n²` and `n²`). These are open here.
- A condition that is necessary and sufficient for weak convergence of each profile on a
  graph with a vertex of degree `3k` or more (`sharpGraph 2` shows that the condition of
  Theorem 13 is not exact there). Open here. The same question for the start from the
  empty matching is open too.
- For the start from the empty matching: membership in coNP (no exact condition for the
  empty start is known; Theorem 15 is one direction, and the chain condition of
  `WeakEmptyExact2.lean` is a wider obstruction that is not exact). Open here.
- The hardness statements when `k` is a part of the input written in binary (the graphs
  grow with `k`). Not treated.
- For ONE profile and each start (`WeakProfileEachStart.lean`, `WeakProfileCoNP.lean`,
  `WeakProfileSum.lean`, `WeakProfileDegNP.lean`, `WeakProfilePi2.lean`,
  `WeakProfileDegCoNP.lean`, `WeakProfileDegDP.lean`, `WeakProfileEachDeg.lean`,
  `WeakProfileDeg3kNP.lean`, `WeakProfileDeg3kPi2.lean`): an upper bound (the question is
  `Π₂ᵖ`-hard and in PSPACE; it is in `Π₂ᵖ` if, for each profile that converges weakly from
  each start, each start has a path of polynomial length, which is not known in
  general: `ShortestPathExp.lean` has starts with only long paths, on profiles that do
  not converge weakly from each start; at maximum degree `2k` each path can be made
  short, `ReachDeg2kShort.lean`, so there the question is in `Π₂ᵖ`); at a bounded degree
  (always yes below `2k`;
  coNP-hard at `2k`: `WeakProfileEachDeg.lean`; NP-hard and DP-hard at `3k`:
  `WeakProfileDeg3kNP.lean`; `Π₂ᵖ`-hard at `3k`: `WeakProfileDeg3kPi2.lean`): NP-hardness,
  DP-hardness and `Π₂ᵖ`-hardness at maximum degree `2k` to `3k − 1`; DP-hardness for
  complete lists (NP-hard,
  coNP-hard and `Π₂ᵖ`-hard there: `WeakProfileEachStart.lean`,
  `WeakProfileCoNPComp.lean`, `WeakProfilePi2Comp.lean`). For ONE profile and a given
  start (PSPACE-hard with incomplete lists: `ReachQBFIff.lean`; with complete lists:
  `ReachQBFComplete.lean`; at maximum degree `4k + 2`: `ReachQBFDeg.lean`; at maximum
  degree `3k`: `ReachQBFLow.lean`; at maximum degree `2k + 1`: `ReachQBFLower.lean`; in NP
  at maximum degree `2k`: `ReachDeg2kShort.lean`): the same statement for `k` written in
  binary. Open here.

## Check it

```bash
lake exe cache get
lake build Convergence
lake env lean Convergence/Audit.lean
```

`Convergence/Audit.lean` prints the axioms of the 2,733 public theorems. The CI runs it and fails
if an axiom other than `propext`, `Classical.choice`, `Quot.sound` appears.

## Limits

- No person of the field has read the statements or the proofs. The Lean kernel checks the
  formal statements; it does not check this README.
- The definitions are our formalization of Section 2 of the paper. An AI session compared
  them with the paper's text; no person did.
- The audits tested each statement with programs of their own on small cases (for example
  Theorem 1 on each graph with at most 5 vertices, with one threshold for each agent: 3,686
  graph-and-threshold pairs, 0 counterexamples, and changed statements that fail). These
  tests are not part of the proofs.
- `ForestLength.lean` differs from the audited file in two lines of its module comment (the
  sentence on the paper's bounds). `SingleInstance.lean` and `WeakThresholds.lean` differ from
  the audited files in comment text only: the second audit asked for these changes, and a
  program that removes the comments found the code identical. The other four files are the
  audited files.
- The three files of 2026-12-04 are the files of the fifth audit, byte for byte, except one
  title line in the module comment of `AcyclicHighDegLength.lean` (a working label was
  removed). The third
  and the fourth audit judged their statements and read the earlier work in source; the
  fifth audit checked the repaired comment text and the corollary file.
- `PolyDecision.lean`: the fifth audit judged its statements and found that its comments said
  more than Lean proves ("exact count", "polynomial time"). The public file has the
  comment text repaired as that audit asked; a program that removes comments found the code
  identical to the audited file. No audit read the repaired comments.
- `WeakGeneral.lean`: the sixth audit judged its statements (each holds) and found the first
  one to be a short corollary of Theorem 3, with comments that said more ("strictly
  generalizes", "two-sided theory"). The public file has the comment text repaired as that
  audit asked (and one working label is removed from its title); the code is identical to
  the audited file. About 350 of its lines repeat the
  argument of Theorem 3 where a call of Theorem 3 is sufficient. No audit read the
  repaired comments.
- `WeakChar.lean`: the seventh audit judged its statements (each holds; tests on each graph
  with at most 6 vertices, 200 random graphs with 7 and 8 vertices, 8 changed statements
  that fail) and found that the comments said more than Lean proves ("necessary",
  "minimum possible vertex count", theorem names that do not exist, two graphs with no
  theorem). The public file has the comment text repaired as that audit asked; a program
  that removes comments found the code identical to the audited file. No audit read the
  repaired comments. Two public theorems (`subgraph_rvv`,
  `kReachable_stable_of_monochromatic_low_deg`) have `private` definitions in their
  statements, so other files cannot unfold them; this is not changed. 131 lines of the file
  use kernel `decide` on the 6-vertex graph.
- `WeakExact.lean`: the eighth audit judged its statements. Each holds; the definition of a
  cut-cover odd cycle is the hypotheses of Theorem 11, term by term. Its own tests, with 0
  differences: each graph with at most 6 vertices for `k = 1, 2, 3`; for 7 vertices and
  maximum degree at most 5 at `k = 2`, the 274 connected graphs that Theorem 10 does not
  decide; for 8 vertices the 28 graphs that no other theorem decides and 200 more; 325
  cases with one threshold for each agent; two changed statements that fail (the degree
  bound `≤ 3k`; a capacity raised by one). 7 findings, in comments and in the worker's
  documents and test tool; none in a Lean statement. The public file has the comment text
  repaired as that audit asked; a program that removes comments found the code identical
  to the audited file. No audit read the repaired comments. The hypothesis `1 ≤ k` of
  Theorem 13 is redundant (the audit compiled the statement without it).
- `WeakEmptyExact.lean`: the ninth audit judged its statements. Each holds. Its own tests,
  with 0 violations: the 840 connected graphs with at most 7 vertices and maximum degree at
  most 5 for `k = 2`; 200 random cases with one threshold for each agent; two changed
  statements that fail (the degree bound `≤ 3k`; Theorem 15b without "only cyclic neighbours
  can be adjacent"). The audit found that two docstrings said less or more than the Lean
  statements (Theorem 15 needs no hypothesis `1 ≤ k`; Theorem 15b is proved for a wider
  hypothesis than "an induced odd cycle"). The public file has that comment text repaired;
  a program that removes comments found the code identical to the audited file. No audit
  read the repaired comments. Of the public declarations only one small lemma uses
  `WeakExact.lean`; Theorems 15 and 15b do not depend on Theorem 13.
- `WeakHardness.lean`: the tenth audit judged its statements. Each holds, and each uses the
  public definitions (`Formula`, `Formula.Satisfiable`, `WeakConvBound`). Its own tests: the
  graph built from the Lean definition by its own program for 15 formulas (the vertex
  count, the degrees, and "a cut-cover odd cycle exists" decided exactly against
  satisfiability: 15 of 15 agree; the largest graph has 146 vertices); 9 changed graphs (6
  change the answer; 3 do not, and the audit gives the reason); for three small satisfiable
  formulas (graphs with 16, 29 and 29 vertices) the profile of Theorem 11 and an exhaustive
  search over the moves from its matching: no 2-stable matching can be reached; for one
  unsatisfiable formula (42 vertices) 200 random profiles with random start matchings each
  reached one (a sample, not a proof). A second run of both test programs gave the same
  results. 2 findings: a count in a document, and one sentence of the header, which the
  public file has changed (a program that removes comments found the code identical to the
  audited file; no audit read the changed sentence). The reduction was first written by
  hand; the ninth audit found a gap in that text for a literal that occurs in no clause.
  The Lean file has its own construction, and the tests have formulas with no clause and
  with a variable that does not occur.
- `WeakHardnessK.lean`: the eleventh audit judged its statements. Each holds, and each uses
  the public definitions. Its own tests: the graph built from the Lean definition by its
  own program for `k = 2, 3, 4` and 11 formulas (33 of 33 agree on the vertex count, the
  degree bound and "a cut-cover odd cycle exists" against satisfiability; the largest
  graph has 402 vertices; for `k = 2` the graph is `hardGraph` under the map of the file in
  11 of 11 cases); 24 changed graphs, of which 13 change the answer (each of the three
  kinds of change does so for some `k`); for `k = 3`: on one satisfiable formula (28
  vertices) the profile of Theorem 11 and a complete search over the moves: no 3-stable
  matching can be reached; on a second one (53 vertices) the search stopped at 50,000
  matchings with none found (not complete); on one unsatisfiable formula (78 vertices) 100
  random profiles with random start matchings each reached a 3-stable matching (a sample,
  not a proof). A second run of two of its test programs gave the same results. 5
  findings: the header and two docstrings said "hardness" and "computable" without the
  facts that are not in Lean; the others are in documents. The public file has that
  comment text changed; a program that removes comments found the code identical to the
  audited file. No audit read the changed comments.
- `WeakHardnessDeg4.lean`: the twelfth audit judged its statements. Each holds, and each uses
  the public definitions. Its own tests: the graph built from the Lean definition by its
  own program for 15 formulas (15 of 15 agree on the vertex count, maximum degree 4 and
  "a cut-cover odd cycle exists" against satisfiability; the largest graph has 242
  vertices); 9 changed graphs, of which 6 change the answer; for 5 satisfiable formulas the
  profile of Theorem 11 and a complete search over the moves from its matching (up to
  24,476 matchings): no 2-stable matching can be reached; for one unsatisfiable formula (66
  vertices) 100 random profiles with random start matchings each reached one (a sample,
  not a proof); the easy side on each graph with at most 6 vertices and maximum degree at
  most 3 (103 graphs, 2,060 random profiles, each acceptable matching as a start). Its
  judgment on the worth of the file: marginal as a result of its own (a short corollary by
  hand, see the section); useful as the degree-4 form of the `k = 2` reduction. 5 findings:
  the first is this judgment; one names three comment passages (the public file has them
  changed; a program that removes comments found the code identical to the audited file;
  no audit read the changed comments); the others are in documents. A second run of two
  of its test programs gave the same results.
- `WeakEmptyHardness.lean`: the thirteenth audit judged its statements. Each holds, and each
  uses the public definitions; the hypotheses of the three public theorems that the file
  uses are met. Its own tests: the graph built from the Lean definition by its own program
  for 16 formulas (16 of 16 agree on the vertex count, maximum degree 4 and each of the
  three conditions against satisfiability; the largest graph has 154 vertices); 6 changed
  graphs, each changes an answer (two of them separate the condition with the empty
  matching from the other two); dynamics from the empty matching: for 4 satisfiable
  formulas the profile of Theorem 11 and a complete search over the moves (up to 308
  matchings): no 2-stable matching can be reached; for a fifth one (71 vertices) the
  search stopped at 50,000 matchings with none found (not complete); for one
  unsatisfiable formula (44 vertices) 100 random profiles each reached a 2-stable matching
  from the empty matching (a sample, not a proof). 4 findings: three passages of the
  header said more than Lean proves (the title; a claim on the older graphs with no label;
  the scope): the public file has the exact text that the audit gives for them (a program
  that removes comments found the code identical to the audited file; no audit read the
  file after that change); a count in documents; the note on the short translation; a
  note on the test tool of the worker. A second run of two of its test programs gave the
  same results.
- `WeakEmptyHardnessK.lean`: the fourteenth audit judged its statements. Each holds, and each
  uses the public definitions; `2 ≤ k` is needed and no statement holds for an empty
  reason at `k ≥ 2`. Its own tests: the graph built from the Lean definition by its own
  program for `k = 2, 3, 4` and 12 formulas (36 of 36 agree on the vertex count, maximum
  degree `2k` and each of the three conditions against satisfiability; the largest graph
  has 410 vertices; for `k = 2` the graph is `emptyHardGraph4` under the map of the file in
  12 of 12 cases); four kinds of changed graphs, each changes an answer; dynamics for
  `k = 3` from the empty matching: for 3 satisfiable formulas the profile of Theorem 11 and
  a complete search over the moves (up to 2,167 matchings): no 3-stable matching can be
  reached; for a fourth one the search stopped at 50,000 matchings with none found (not
  complete); for one unsatisfiable formula (50 vertices) 100 random profiles from the
  empty matching and 100 from random starts each reached a 3-stable matching (a sample,
  not a proof). 4 findings: one sentence of the header on the older graph was false for
  an odd `k`, and one docstring had a wrong remark: the public file has the exact text
  that the audit gives for both (a program that removes comments found the code identical
  to the audited file; no audit read the file after that change); names in a document;
  notes. A second run of three of its test programs gave the same results.
- `WeakEmptyExact2.lean`: the fifteenth audit judged a file of 3,069 lines with three parts.
  Each statement holds and uses the public definitions; no statement is empty. It rated
  the lemma and Theorem 21a worth a place and the third part (`k = 2` only) not; it cut
  the file after Theorem 21a (the first 1,067 lines and the line that closes the
  namespace), compiled the cut file and ran its axiom check on it. Its own tests: a
  program written from the Lean definitions; the census on the 840 graphs with at most 7
  vertices (see the section); a complete search over the moves from the empty matching
  on 20 graphs with one of the conditions (no 2-stable matching can be reached on 20 of
  20); on the 11 graphs with 8 vertices that converge: its own SAT encoding (no bad
  profile exists, 11 of 11) and 2,000 random profiles each (each converged; a sample).
  It found that the worker's test tool differs from the Lean definitions in two clauses
  of the part that was cut (two graphs separate them; on the 1,583 graphs of the data
  the answers agree). 6 findings: the header said that Theorem 11 needs a degree bound
  (false), said "strictly" for inclusions whose strictness is computed only, and did not
  say that the conditions are not exact; one docstring: the public file has the exact
  text that the audit gives for both passages (a program that removes comments found the
  code identical to the cut file of the audit; no audit read the file after that
  change); a wrong number and missing hypotheses in documents; the judgment on the third
  part. Not checked by the audit: the worker's search on the graphs with 9 vertices.
- `WeakProfileDeg2k.lean`: the seventeenth audit judged its statements. Each holds, and each
  uses the public definitions; of `WeakEmptyExact2.lean` the file uses only the lemma;
  `2 ≤ k` is needed; for a formula with no clause the vertex type is empty and both sides
  hold. Its own tests: the instance built from the Lean definitions by its own program
  for 12 formulas and `k = 2, 3, 4` (36 of 36 agree on the vertex bound, maximum degree
  `2k`, no triangle, the colouring, and "a `k`-stable matching with active edges only
  exists" against satisfiability; in the 18 satisfiable cases a sequence of `k`-blocking
  moves from the empty matching to a `k`-stable matching was replayed move by move, up to
  120 moves); for two unsatisfiable formulas a search over the moves from the empty
  matching stopped at 200,000 matchings with no `k`-stable matching found (not complete;
  the answer there is from its SAT encoding); four changed instances, each changes the
  answer; the two public instances for `k = 2` and 6 formulas (12 of 12: no `k`-stable
  matching with active edges only). 5 findings, none in a proof: the header said
  "settles" and "linear size" with no "for each fixed `k ≥ 2`" and did not say what the
  file does not prove; docstrings: the public file has the exact text that the audit
  gives for three passages (a program that removes comments found the code identical to
  the audited file; no audit read the file after that change); a wrong count and wrong
  citations in the worker's documents; a test tool of the worker that checks less than
  its docstring says. Not checked by the audit: `k ≥ 5`, formulas with 9 or more clauses.
  The audit counts 13 public theorems; the file has 14 (one `rfl` lemma has the attribute
  `simp`); its axiom check was on each of the 377 theorem declarations of the file.
- `WeakProfileEachStart.lean`: the eighteenth audit judged its statements. Each holds, and
  each uses the public definitions; the statements hold for each formula of the type (no
  clause; a variable with no occurrence); `2 ≤ k` is used in stage 4 only. Its own tests
  (programs written from the Lean definitions): 7 formulas, incomplete lists for
  `k = 2, 3` and complete lists for `k = 2` (18 cases, 10 to 62 vertices): the lists have
  no repeat and are symmetric in 18 of 18; in the 5 unsatisfiable cases a SAT solver finds
  no `k`-stable matching; in the 13 satisfiable cases, from each of 320 starts (4,160 in
  all: the empty matching, starts that are traps for the older instances, starts with
  edges to the four vertices and to pads, maximal and random matchings) a sequence of
  `k`-blocking moves to a `k`-stable matching was found and replayed move by move (at most
  102 moves); on the smallest instance (10 vertices, `k = 2`) a complete check: each of the
  8,732 acceptable matchings (incomplete lists) and each of the 9,496 matchings (complete
  lists) reaches the `k`-stable matching; four changed instances (no four vertices; no
  chord; the `k − 1` pads not moved; `r₀` not first), each has a `k`-stable matching and a
  start that reaches none; the first statement by a complete search (6 cases, `k = 2, 3`:
  14,641 matchings can be reached from the start, none is `k`-stable). 4 findings, none in
  a proof: the header and five docstrings said more than Lean proves or used working
  names (the public file has the exact text that the audit gives for seven passages; a
  program that removes comments found the code identical to the audited file; no audit
  read the file after that change); errors in the worker's documents and in one of its
  test tools; theorem numbers in the documents; the note on a general statement. The
  worker's file had one more line, an import that it did not use; the audit judged the
  file without that line. Not tested by the audit: complete lists for `k = 3`; `k ≥ 4`. A
  second run of its three test programs gave the same counts.
- `WeakProfileCoNP.lean`, `WeakProfileSum.lean`: the nineteenth audit judged their statements.
  Each holds, and each uses the public definitions. The instance of a formula with no
  clause, without `normFormula`, has no `k`-stable matching (a SAT solver, 16 vertices,
  `k = 2`); the end statements use `normFormula`. Its own tests (programs written from the
  Lean definitions): 9 formulas for `k = 2, 3` (18 cases): the vertex count; the lists have
  no repeat and are symmetric; from the empty matching a sequence of `k`-blocking moves
  to a `k`-stable matching, replayed move by move (11 to 119 moves); in each satisfiable
  case a complete search from the start of the proof (80 to 1,984 matchings can be
  reached, none is `k`-stable; for one formula from the start of each of its two
  satisfying assignments); in the 8 unsatisfiable cases, from each of 320 starts (2,560
  in all) a sequence to a `k`-stable matching was found and replayed (at most 347 moves);
  on the two smallest satisfiable instances with each pad matched to its first choice, a
  complete backward search (18,074 matchings: 17,594 reach one of the 8 `k`-stable ones
  and 480 do not; 19,834 matchings: 19,018 reach one of the 6 and 816 do not); four
  changed instances, each changes an answer as expected; the sum statements by a
  complete check of 13 pairs of small instances for `k = 1, 2, 3` (up to 19,600
  matchings), and one edge between the parts makes them false; two cases of the sum of
  the two reductions (34 and 42 vertices). 4 findings, none in a proof: the header of
  `WeakProfileCoNP.lean` named the instance without `normFormula` (the public file has the
  exact text that the audit gives for the header and for one docstring, and the section
  numbers that it asks for; a program that removes comments found the code identical to
  the audited file. After that, two private helper lemmas got the explicit binder
  `{α : Type*}`, because the public build does not allow a type variable with no binder;
  this is the one change of code, 3 lines. No audit read the file after these changes);
  the worker's own test
  tools and documents describe an older form of the instance (pads adjacent to each
  other pad), so they are not evidence for this file; errors in the worker's documents;
  the section numbers. `WeakProfileSum.lean` is the audited file, byte for byte. Not
  checked by the audit: a complete search for an unsatisfiable formula (1,123,144
  matchings in the smallest case with the pads fixed); `k ≥ 4`. A second run of its six
  test programs gave the same counts.
- `WeakProfileDegNP.lean`: the twentieth audit judged its statements. Each holds, and each
  uses the public definitions; the degree statement is on the graph of the end
  statements; the audit read the five sections and found no gap and no hypothesis that
  cannot hold. Its own tests (programs written from the Lean definitions): 8 formulas
  for `k = 2, 3` (140 to 2,640 vertices): the vertex count; the lists have no repeat and
  are symmetric; degrees 3 to 11 (`k = 2`) and 5 to 15 (`k = 3`) when the formula has a
  clause; in the 4 unsatisfiable cases a SAT solver finds no `k`-stable matching; in the
  10 satisfiable cases with a vertex, from each of 200 starts (2,000 in all: the empty
  matching, maximal and random matchings, pads matched to their vertices, gadget
  vertices with wrong partners, groups matched round the ring) a sequence of
  `k`-blocking moves to a `k`-stable matching was found by the four stages and replayed
  move by move (44 to 1,627 moves); three changed instances (one group removed from
  the ring; one pad removed; one chord removed), each breaks a step of the argument or
  changes an answer. A complete search over all matchings is not possible at these
  sizes. 4 findings, none in a proof: the header and four comments named NP-hardness
  with no word on the facts that are not in Lean, did not say that two of the three end
  statements are weaker than public ones, and one section comment said `k ≥ 2` where
  Lean has `k ≥ 1` (the public file has the text that the audit gives for seven
  passages, with one phrase changed after the audit: "is new at bounded degree" became
  "is not already in this library at bounded degree"; a program that removes comments
  found the code identical to the audited file; no audit read the file after that
  change); the worker's own test tool differs from the Lean file in two places, so it
  is not evidence for this file; the worker's documents; the number of public helper
  lemmas, and one helper lemma of 8 lines that repeats one of `Complexity/NPComplete.lean`.
  Not tested by the audit: `k ≥ 4`. A second run of its two test programs gave the same
  counts.
- `WeakProfilePi2.lean`: two audits. The first one was before the Lean file. It tested
  the claim with its own program for the instance, on 20 formulas for `k = 2, 3`: for
  each way to fix a part of the variables `x`, a SAT solver agrees with "a `k`-stable
  matching exists exactly when the rest is satisfiable" (204 of 204); for the 12 true
  formulas a path to a `k`-stable matching was found and replayed from each of 220
  starts (5,280 of 5,280); complete backward searches with the pads fixed (5,960 of
  5,960 and 24 of 24 matchings reach a `k`-stable one); for 2 false formulas a complete
  search from the start that fixes the bad `x` (2,276 and 2,620 matchings, none
  `k`-stable); the searches for the larger false formulas were stopped at 40,000
  matchings with none found. It found 4 gaps in the hand proof of that time and no
  counterexample. The second audit judged the Lean file. Each statement holds and
  uses the public definitions; `ForallExists` has the order "for each `x` some `y`"; no
  hypothesis that cannot hold. The lists of the Lean file (`#eval`) equal the lists of
  the first audit's program and of the worker's program on each of 582 vertices (9
  formulas, `k = 2, 3`), so the tests above are tests of this file. From the Lean lists:
  23 of 23 instances have lists with no repeat that are symmetric; for `(x ∨ x ∨ x)`
  with no variable `y` and `k = 2` (19 vertices) a `k`-stable matching exists, and a
  complete search from the start with `p` matched to `f` and the pads matched visits
  2,276 matchings, none `k`-stable. 3 findings, none in a proof: the header did not name
  the closest earlier work; ten comments had labels of a draft (the public file has
  the text that the audit gives for ten passages; a program that removes comments
  found the code identical to the audited file); one document of the worker was out of
  date. Not checked: a formal model of polynomial time; complete searches on the
  larger instances. A second run of the programs of both audits gave the same counts.
- `WeakProfileDegCoNP.lean`, `WeakProfileDegDP.lean`: the twenty-first audit judged their
  statements. Each holds and uses the public definitions; each degree statement is on
  the graph of the end statements; no hypothesis that cannot hold (a formula with no
  clause gets one clause, and the left side is false, as it must be). Its own tests
  (a program written from the Lean definitions): the lists of the Lean file (`#eval`)
  equal the lists of that program, and of the worker's test program, on each of 9,270
  vertices (5 formulas, `k = 2, 3`). For 7 satisfiable cases (525 to 1,595 vertices): a
  SAT solver finds a `k`-stable matching; a path from the empty matching to one was
  found and replayed (274 to 817 moves); the SAT solver finds no `k`-stable matching in
  the closed set of the proof; 200 random walks of 500 moves from the start of the
  proof never leave that set (700,000 moves in all). For 4 unsatisfiable cases (1,015
  to 2,365 vertices): from each of 120 starts (480 in all: the empty matching, random
  maximal matchings, pads matched outside their group, gates and groups of four in
  wrong states) a path to a `k`-stable matching was found and replayed move by move.
  Three changed instances (one group of four removed; one pad removed; one gate
  removed), each changes an answer. For the sum: the vertex counts and the maximum
  degrees (11 for `k = 2`, 15 for `k = 3`) of the four kinds of pairs. A complete search
  over all matchings is not possible at these sizes. 3 findings, none in a proof: two
  docstrings of the first file said a wrong thing ("tautological" for the clause
  `(x ∨ x ∨ x)`; a length `k` that is `k − 1`), six comments had labels of a draft and
  one a leftover note (the public file has the text that the audit gives for nine
  passages; it is the audit's own repaired file, which the audit compiled; a program
  that removes comments found the code identical to the audited file); the worker's
  documents were out of date. Not tested by the audit: `k ≥ 4`. A second run of its test
  programs, with the Lean lists printed again, gave the same counts.
- `WeakProfileCoNPComp.lean`: the twenty-second audit judged its statements. Each holds
  and uses the public definitions (`CompleteProfile` and `partnerRank` are the ones of
  the public complete-list statements). Its own tests (a program written from the Lean
  definitions): the lists of the Lean file (`#eval`) equal the lists of that program,
  and of the worker's test program, on each of 404 agents (6 formulas, `k = 2, 3`, `N`
  from 24 to 55, even and odd). For 8 satisfiable cases: a SAT solver finds a
  `k`-stable matching and none in the closed set of the proof; a path from the empty
  matching was found and replayed (47 to 385 moves); from the start of the Lean proof
  a COMPLETE search on the complete graph for the smaller cases (764 to 3,384
  matchings, each in the closed set, none `k`-stable), and 200 random walks of 500
  moves for the larger ones. For 4 unsatisfiable cases: from each of 120 starts (480
  in all; 62 % to 79 % of the pairs of a start are not edges of the incomplete graph)
  a path to a `k`-stable matching was found and replayed. Two changed instances: the
  order `master` reversed changes no answer (the lemma holds for each order); the
  agents that are not neighbours put at the FRONT of a list change an answer. The
  lemma alone: 195 of 195 random small instances with weak convergence, (H1) and (H2)
  have a complete form that converges weakly (complete searches). 4 findings, none in
  a proof: the worker's log and its test program disagree in three places (the
  worker's program is not evidence; the audit's own program is); one docstring was on
  the wrong declaration and five comments had loose wording (the public file is the
  audit's own repaired file, which the audit compiled; a program that removes
  comments found the code identical to the audited file); the notes on (H1), (H2) and
  the converse above; the worker's documents were out of date, and the repeated
  lines. A second run of the audit's test programs gave the same counts.
- `WeakProfilePi2Comp.lean`: an audit judged its statements. Each holds and uses the
  public definitions (the `QFormula` of `WeakProfilePi2.lean`, the `CompleteProfile` of
  the other complete-list statements; the incomplete lists inside are the public
  `pi2Pref`, not changed). It rates the file a short corollary and read each line. Its
  tests on the lists of the Lean file (`#eval`; 8 formulas, `k = 2, 3`): 507 of 507 lists
  are strict orders of all other agents; they equal the lists built from the earlier
  audit's program and the worker's program (492 of 492 each); a SAT solver finds a
  `k`-stable matching exactly when the formula is satisfiable (16 of 16); (H1) and (H2)
  hold on each of 59 `k`-stable matchings of 6 incomplete instances (all of them
  enumerated); for 4 true formulas, from each of 120 starts on the complete graph (53 %
  to 73 % of the pairs of a start are not edges of the incomplete graph) a path to a
  `k`-stable matching was found and replayed (480 of 480); the searches for the false
  formula above. 3 findings, none in a proof: the header did not say that the file is
  a corollary and did not name the closest earlier work (the public file is the
  audit's own repaired file, which the audit compiled; a program that removes
  comments found the code identical to the audited file); the repeated private facts;
  the worker's searches paired the pads, which the start of the Lean proof does not.
  A second run of the audit's test programs gave the same counts.
- `ShortestPathExp.lean`: two audits. The first one was before the Lean file: its own
  search on the lists of the worker's program confirmed the least number of moves for
  `k = 2`, `m = 1, …, 10` and for `k = 3, 4, 5, 10` with small `m`, and it found that the
  hand proof of that time was a sketch with gaps. The second one judged the Lean
  file. The end statement uses the public definitions only and is not true for an
  empty reason (part (a) gives a sequence that part (b) is about; the public
  `Defs.lean` turns a reachable matching into such a sequence). The lists and the
  start of the Lean file (`#eval`) equal the worker's program on 13 of 13 instances
  (`m = 1, …, 5`, `k = 2, 3, 4`); a search on the Lean lists gives 24, 58, 118, 230, 446
  moves for `m = 1, …, 5`; the conditions of the Lean proof (the set, the three regions,
  the potential), written again as a program, hold on each of 6,832 matchings
  reached; the path of the Lean proof was replayed move by move on the 13 instances.
  6 findings, none in a proof: the header named two theorems that the file does not
  have and stated "does not converge weakly for `m ≥ 2`" as if it were proved; five
  docstrings named things that the file does not have; draft labels; a document of
  the worker; the 30 public helper lemmas (the public file is the audit's own
  repaired file, which the audit compiled; a program that removes comments found the
  code identical to the audited file). Not checked: `m ≥ 6` on the Lean lists. A
  second run of the audit's test programs gave the same counts.
- `WeakProfileDegPi2.lean`: the twenty-fourth audit judged its statements. Each holds and
  uses the public definitions (the `QFormula` of `WeakProfilePi2.lean`); the degree
  statement is on the graph of the end statement. Its own tests (a program written
  from the Lean definitions): for 40 formulas `normBddX φ` keeps "for each `x` some `y`"
  and "satisfiable", and each literal of an `x` occurs one time; the lists of the Lean
  file (`#eval`) equal the lists of that program, and of the worker's test program, on
  each of 25,524 vertices (6 formulas, `k = 2, 3`); a SAT solver finds a `k`-stable
  matching exactly when the formula is satisfiable (16 of 16); for 3 formulas that
  are satisfiable and false in the "for each `x`" sense: no `k`-stable matching has the
  edges of the bad start (SAT solver), and 200 random walks of 500 moves keep these
  edges (300,000 moves in all); for true formulas, from each of 500 starts (the empty
  matching, pads matched to their vertices, groups of four in wrong states, a part
  of the pins matched, random maximal matchings) a path to a `k`-stable matching was
  found and replayed (236 to 4,027 moves); three changed instances (an edge `p f` at
  rank 3; one group of four removed; one pad removed), each changes an answer. A
  complete search is not possible at these sizes (1,421 vertices for one clause at
  `k = 2`). 5 findings, none in a proof: the header named a wrong file for the fact
  below degree `2k` and did not name the closest earlier work (the public file is the
  audit's own repaired file, which the audit compiled; a program that removes
  comments found the code identical to the audited file); the import that is not
  used, the repeated public fact and the 9 public helper lemmas (code, not changed).
  A second run of the audit's test programs gave the same counts.
- `WeakProfileEachDeg.lean`: the twenty-fifth audit judged its statements. Each holds and
  uses the public definitions; the statement is about the ORIGINAL formula (through the
  public `normDRFormula_exact21_iff`), and the degree statement is on the graph of the
  end statement, with the degree of the public theorem below `2k`. Its own tests (a
  program written from the Lean definitions before it read the worker's tools): the
  lists of the Lean file (`#eval`) equal the lists of that program, and of the worker's
  program, on each of 11,556 vertices (6 formulas, `k = 2, 3`); the maximum degree is
  `2k` and the minimum degree is 1 there; a SAT solver finds a `k`-stable matching and
  the empty start reaches one (20 of 20 instances, replayed); for 6 satisfiable
  formulas and EACH satisfying assignment (34 cases with `k = 2, 3`) a complete search
  from the start of the proof: 4 matchings, none `k`-stable; for 4 formulas that are
  not satisfiable, from each of 404 starts (the empty matching, the start of each
  assignment, random maximal matchings, random edges of rank at most `k`, pads matched
  outside their group) a path to a `k`-stable matching was found and replayed; three
  changed instances (two ranks of the 3-cycle swapped; one clause edge removed; one
  pad edge removed), each changes an answer; at `k = 1` the statement fails on its
  instances. 5 findings, none in a proof: the header said that `k = 1` is open (it is
  polynomial: Diamantoudi, Miyagawa and Xue 2004; Irving 1985), and docstrings named a
  wrong argument or lemma (the public file is the audited file with the seven comment
  passages of the audit; a program that removes comments found the code identical);
  10 of the 18 public theorems are helper lemmas (code, not changed). A second run of
  the audit's test programs gave the same counts, and the same tests at `k = 4, 5` on 4
  formulas passed (lists equal on 16,354 vertices; 6 of 6 complete searches with 4
  matchings; 136 of 136 starts).
- `ReachQBFDefs.lean` to `ReachQBFIff.lean`: two audits judged the seven files at the same
  time, with separate tasks. Both: each file compiles against the public library with
  the strict options and no output; each of the 2,636 theorems of the seven modules
  (with the generated ones) uses only the three standard axioms; the definitions of
  the moves and of stability are the public ones. The first (statements and instances;
  a program written from the Lean definitions before it read the worker's tools):
  `eval` equals its own evaluator on 68 formulas; the construction is computable and
  does not use `eval`; the lists of the Lean files (`#eval`) equal the lists of that
  program on each of 8,564 vertices (18 formulas, `k = 2, 3`); by a COMPLETE search of
  the set reached from the start, for 46 formulas with at most 3 variables (`k = 2, 3`,
  and `k = 4` for 6 of them), "a `k`-stable matching is reached" equals the truth in 98
  of 98 cases (reached sets of 6 to 3,364 matchings, least distance up to 1,081
  moves); for 6 false formulas a second search with another order gives the same
  closed set; the start is never `k`-stable; four changed instances (a rank in a port;
  an edge of the root; a `∀` module that tests one value; a padding agent removed),
  each changes an answer; at `k = 1` both directions fail. 4 notes, no error. The
  second (definitions and proofs; earlier work; wording): the definitions of `eval`, of
  the program, of a correct run (`ModSound`) and of the set `Inv` read line by line: a
  correct run cannot exist for a false formula; `Inv` holds at the start and has
  exactly one single agent; no hypothesis is impossible; `2 ≤ k` is used; the two gaps
  that an audit of the first proof by hand had found (ports outside the active
  modules; the states of active and returning modules) are in the Lean set; a program
  of the Lean set holds on 6,846 reached matchings; not a short corollary. 5 notes,
  none in a proof: comment wording, and the 278 helper lemmas (code, not changed). The
  public files are the audited files with the 12 comment edits of the second audit (a
  program that removes comments found the code of each file identical). NOT read line
  by line by an audit: the about 18,000 lines of proof steps, which the Lean kernel
  checks. A second run of the first audit's ten checks gave the same counts, and one
  more test on 120 random formulas with 3 to 5 variables (`k = 2`, and `k = 3, 5` for 24
  of them) agrees with the truth in 168 of 168 complete searches (up to 13,960
  matchings reached; least distance up to 3,193 moves).
- `ReachQBFComplete.lean`: the twenty-seventh audit judged its statements. Each holds and
  uses the public definitions; the profile is complete (each list has each other agent
  one time and starts with the list of the seven files: `#eval` on 4 instances); the
  copy to `CompleteProfile N` keeps the ranks. Its own tests: the general lemma on 7,500
  random cases with its three conditions (0 failures), and counterexamples with two
  single agents and with the third condition dropped; the complete lists of the Lean
  file equal its own completion on 1,296 vertices (207,244 entries); by a COMPLETE
  search for 50 formulas and `k = 2, 3, 4`, the reached set and the `k`-stable matchings
  in it are the same with complete and with incomplete lists, and "one is reached"
  equals the truth, in 150 of 150 cases (145,359 reached matchings, each with one
  single agent whose list ends with padding agents); two changed instances (the added
  agents above the list of one agent; a list whose last entry is not a padding agent),
  each breaks the equality. 5 notes, none in a proof (the public file is the audited
  file with the three header passages of the audit; a program that removes comments
  found the code identical). A second run of its tests gave the same counts, and one
  more test on 60 random formulas with 3 to 5 variables (`k = 2`, and `k = 5` for 15 of
  them) passes in 75 of 75 cases.
- `ReachQBFDeg.lean`: the twenty-eighth audit judged its statements. Each holds and uses
  the public definitions; the list of each agent that is not a padding agent is its
  public list with private copies in the same places; the degree statement is on the
  graph of the end statement, for each vertex. Its own tests (its own construction,
  written from the Lean file): the lists of the Lean file (`#eval`) equal its lists on
  18,676 vertices (8 formulas, `k = 2, 3`); the maximum degree is `4k + 2`, attained when
  the formula has a `∀`; the general lemma on 3,000 random list systems and 1,000 with
  a 3-cycle (0 failures: the same numbers of reached matchings, of moves and of
  `k`-stable matchings), with counterexamples when a padding agent does not have its
  mate first and when the start does not pair a padding agent with its mate; by a
  COMPLETE search for 50 formulas and `k = 2, 3, 4`: the same numbers of reached and of
  `k`-stable matchings as in the instance of the seven files, and "one is reached"
  equals the truth, in 150 of 150 cases (130,203 reached matchings, each padding agent
  with its mate in each one); changed instances (a private padding agent removed from
  one list; a padding agent with its owner first and its mate third) change an
  answer. 3 notes, no repair (the public file is the audited file, byte for byte). A
  second run of its tests gave the same counts, and one more test on 50 random
  formulas with 3 to 5 variables (`k = 2`, and `k = 5` for 10 of them) passes in 60 of
  60 cases.
- `WeakProfileDeg3kNP.lean`: the twenty-ninth audit judged its statements. Each holds and
  uses the public definitions (the sum of `WeakProfileSum.lean`, the instance of
  `WeakProfileEachDeg.lean`); the statement is about the ORIGINAL formula; each degree
  statement is on the graph of its end statement. Its own tests (a program written
  from the Lean definitions): the lists of the Lean file (`#eval`) equal its lists on
  33,645 vertices (6 formulas, `k = 1, 2, 3`); only one vertex has degree `3k`; a SAT
  solver finds a `k`-stable matching exactly when the formula is satisfiable (10
  formulas at `k = 2`, up to 6,810 vertices; 5 at `k = 3`); for 5 satisfiable formulas at
  `k = 2` and 3 at `k = 3`, from each of 350 starts (the empty matching; each wrong
  assignment with the core in 4 states; each of the 68 matchings of the core; pads
  matched outside their group; random maximal matchings) a path to a `k`-stable
  matching was found and replayed move by move: 2,800 of 2,800 (up to 40,763 moves);
  four changed instances, each changes an answer; five pairs of formulas for the pair
  statement; at `k = 1` the statement fails. A complete search is not possible at these
  sizes (881 vertices for one clause at `k = 2`). 4 findings, none in a proof: the
  header gave the finer degree bounds as if they were a theorem and named a vertex
  that the file does not have; headings and docstrings (the public file is the
  audit's own repaired file, which the audit compiled; each changed line is a line of
  the audit's report; a program that removes comments found the code identical); the
  order of the targets in the worker's test program; 7 public helper lemmas (code,
  not changed). A second run of the audit's tests gave the same counts, and the same
  tests at `k = 4, 5`: maximum degree `3k` at one vertex, "a `k`-stable matching exists"
  equal to "satisfiable" for 6 formulas, and 700 of 700 starts for two satisfiable
  formulas at `k = 4`.
- `WeakProfileDeg3kPi2.lean`: the thirtieth audit judged its statements. Each holds and
  uses the public definitions (`QFormula` and `ForallExists` of `WeakProfilePi2.lean`; the
  instance of `WeakProfileDeg3kNP.lean`); the statement is about the ORIGINAL formula,
  with no condition on it; the degree statement is on the graph of the end statement.
  Its own tests (a program written from the Lean definitions): the lists of the Lean
  file (`#eval`) equal its lists on 100,871 vertices (9 formulas at `k = 2, 3`, one at
  `k = 1`), and the lists of the worker's test program equal them too; only one vertex
  has degree `3k`; for each assignment of the first group (11 formulas, `k = 2, 3`: 56
  of 56) a SAT solver finds a `k`-stable matching with the pin edges of that assignment
  exactly when the formula with it is satisfiable; for the 12 assignments with no
  answer, the pin edges have both ranks at most `k` and no `k`-stable matching has them,
  so that start reaches none; for 6 true formulas, from each of 824 starts (the empty
  matching; each choice of pin edges; pin vertices matched to pads; a `k`-stable
  matching of another assignment with the pin edges changed; states of the core;
  random matchings) and from each of 256 states of the core, a path to a `k`-stable
  matching was found and replayed move by move: 1,080 of 1,080; four changed
  instances, each changes an answer; at `k = 1` the statement fails. A complete search
  is not possible at these sizes (3,443 vertices for one clause at `k = 2`). 4 findings,
  none in a proof: the header named the class `Π₂ᵖ` with no fact that is not in Lean
  and no limit (the public file is the audit's own repaired file, which the audit
  compiled; each changed line is a line of the audit's report; a program that removes
  comments found the code identical); section numbers in comments; lemmas that repeat
  private lemmas of a public file (code, not changed); a count of moves in the
  worker's test that depends on the hash seed of Python. A second run of the audit's
  tests gave the same counts. The same model at `k = 4, 5`, and for two more formulas
  with two variables in each group: the Lean lists equal it on 120,047 vertices;
  maximum degree `3k` at one vertex; 34 of 34 assignments of the first group agree
  with the SAT solver; 209 of 209 starts (two true formulas at `k = 4`, one at `k = 2`)
  have a replayed path.
- `ReachQBFLowSplit.lean`, `ReachQBFLowInst.lean`, `ReachQBFLow.lean`: the thirty-first
  audit judged their statements. Each holds and uses the public definitions (15 names, each
  checked equal to the public one); the degree statement is on the graph of the end
  statement, for each vertex; the conditions of the general lemma are proved for the
  instance, so they are not empty. Its own tests (the model of the seven files with its own
  cut and its own private padding agents, written from the Lean files): the lists and the
  start of the Lean files (`#eval`) equal its lists on 17,836 vertices (8 formulas,
  `k = 2, 3`), and the lists of the worker's test program equal them too; the maximum degree
  is `3k` in each case; by a COMPLETE search for 50 formulas and `k = 2, 3, 4`: "a
  `k`-stable matching is reached" equals the truth in 150 of 150 cases (54,554 reached
  matchings for each `k`; each padding agent with its mate in each one); 7 changed
  instances, of which 6 change an answer. 6 findings, none in a proof: the wording of the
  three headers and of four comments (the public files are the audit's own repaired files,
  which the audit compiled; each changed line is a line of the audit's report; a program
  that removes comments found the code identical); the worker had compared its model with
  the Lean lists by counts and sums only (the audit compared each list); the 84 public
  helper lemmas and the room in the count (code, not changed); the conditions of the general
  lemma; and gaps in a hand note of the worker that is not a part of this library. A second
  run of the audit's tests gave the same counts. One more test with no model: Lean printed
  the list of each vertex and the start, and a complete search on these lists agrees with
  the truth of the formula for 18 formulas with at most 3 variables at `k = 2, 3, 4` (54 of
  54; up to 6,669 vertices) and for 42 random formulas with 1 to 3 variables at `k = 2` (42
  of 42); for four false formulas at `k = 2`, a wire vertex with its padding agents removed
  changes the answer for 27 of 45 wire vertices (for none of the 7 of one formula, whose
  search stops after 8 matchings).
- `ReachDeg2kShort.lean`: the thirty-second audit judged its statements. Both hold and use
  the public definitions only (the two theorems are the only public declarations of the
  file). The statement is not empty and is not a counting bound (the audit's family: 161,051
  matchings are reached from one start on 25 vertices). The three gaps that the audit before
  had found in the hand argument are each closed by Lean lemmas (the audit read them). Its
  own tests (a program written from the Lean definitions): 6,000 random systems of maximum
  degree at most `2k` (`k = 1, 2, 3`; at most 9 vertices; 19,142 reached matchings; 25,369
  moves): no distance above `n³`, and the sum of the proof never goes down; on a cycle
  family for `k = 1` and for `k = 2` the largest distance is `n(n + 2) / 8` for
  `n = 8, 12, 16, 20, 24`, and `n² / 8` on a path family for `n = 8, 12, 16, 20`; at maximum
  degree `2k + 1` the sum of the proof goes down (923 of 36,010 moves for `k = 2`); the
  ranks and the moves that Lean computes (`#eval`) on one instance equal the ones of the
  worker's program. A search for earlier work of its own (129 queries, 97 pages). 4
  findings, none in a proof: the header named a weight that the code does not have (the
  public file is the audit's own repaired file, which the audit compiled; a program that
  removes comments found the code identical); one test program of the worker leaves out the
  degree condition of the token pairs, so its count is not evidence for vertices of degree
  below `2k` (the audit's program has the condition); a computed lower bound with no label;
  `1 ≤ k` is not needed for the truth of the statement. A second run of the audit's tests
  gave the same counts. One more test, a program of the supervisor: 12,000 random systems
  (`k = 1, 2, 3`; 2 to 10 vertices): no distance above `n³` (the largest is 9); the cycle
  family for `k = 2` and `n = 8, 10, 12, 14, 16, 18`: `n(n + 2) / 8` each time.
- `ShortestPathExpDeg.lean`: the thirty-third audit judged its statements. Each holds and
  uses the public definitions; the degree statement is on the graph of the end statements,
  for each vertex; the equality of the moves is proved on each matching that is reached, not
  only on the start. Its own tests (its own construction from the public lists): the lists
  and the start of the Lean file (`#eval`) equal its lists on 2,418 vertices (`m = 1, 2, 3`;
  `k = 2, 3`), and the lists of the worker's test program equal them too; by a COMPLETE
  search for `m = 1, …, 6` and `k = 2, 3`: the numbers of reached matchings, of moves and of
  `k`-stable matchings and the least distance to a `k`-stable matching are the same as in
  the instance of `ShortestPathExp.lean` (least distance 24, 58, 118, 230, 446, 870, against
  `4 · 2^m` = 8 to 256), and in each reached matching each padding agent is with its mate
  and exactly one agent is single; 4 changed instances (three change the least distance;
  one, with one more entry of the public list, changes only the maximum degree); each of the
  1,344 shorter lists of the one agent of degree `4k` (`k = 2`) gives a least distance of at
  most 9. 6 findings, all notes: the header did not say plainly that the file is a
  corollary, did not name `ReachDeg2kShort.lean` and did not say that only a lower bound is
  proved; one docstring (the public file is the frozen file with the audit's passages, equal
  to the audit's own repaired file, which the audit compiled; a program that removes
  comments found the code identical); 13 public helper lemmas and one private lemma that is
  not used (code, not changed). A second run of the audit's tests gave the same counts. One
  more test with no model: Lean printed the list of each vertex and the start, and a
  complete search on these lists gives the least distance 24, 58, 118, 230, 446, 870, 1,710
  for `m = 1, …, 7` at `k = 2`, the same values for `m ≤ 5` at `k = 3` and `m ≤ 4` at
  `k = 4` (16 of 16 cases; up to 1,121 vertices).
- `ShortestPathExpLow.lean`: the thirty-fourth audit judged its statements. Each holds and
  uses the public definitions; the degree statement, the start and the target are on the
  graph of the end statement; the statement is one start and one target, and the target is
  `k`-stable, so no sequence passes it. The audit read the structure of the proof (the list
  of the `k`-blocking pairs of a configuration, the dead matchings, which no move leaves,
  and the number of the proof, 0 at the start and `2^m` at the target); it did not read each
  line of the three longest case analyses, which the Lean kernel checks. Its own tests (a
  program written from the Lean file): the lists, the start and the target of the Lean file
  (`#eval`) equal its lists on 1,395 vertices (`m = 1, 2, 3`; `k = 2, 3, 4`), and the lists
  of the worker's test program equal them too; `9m` vertices have degree `2k + 1`; by a
  COMPLETE search for `m = 1, …, 6` and `k = 2, 3`: the target is reached, and the least
  number of moves to it is 14, 51, 136, 317, 690, 1,447; another `k`-stable matching is
  reached after 7 moves in each case; for `m ≤ 5` each move raises the number of the proof
  by at most 1 or leads to a matching from which the target is not reached; 5 changed
  instances, of which 4 change a number; the sum of the proof of `ReachDeg2kShort.lean` goes
  down on a move of this instance (from 220 to 218 at `m = 1`, `k = 2`); at `k = 1` the
  construction has degree 4. 4 findings, none in a proof: the header used words that say
  more than the file proves and did not give the limits (one target; nothing on a decision
  problem), and three docstrings had working labels or were not exact (the public file is
  the frozen file with the audit's passages, equal to the audit's own repaired file, which
  the audit compiled; a program that removes comments found the code identical); one public
  helper theorem (code, not changed); two small errors in the worker's hand notes, which are
  not a part of this library. A second run of the audit's tests gave the same output. One
  more test with no model: Lean printed the list of each vertex, the start and the target,
  and a complete search on these lists gives the least number of moves 14, 51, 136, 317,
  690, 1,447, 2,972 for `m = 1, …, 7` at `k = 2`, the same values for `m ≤ 6` at `k = 3` and
  `m ≤ 5` at `k = 4` (18 of 18 cases), each equal to `24 · 2^m − 11m − 23`.
- `ShortestPathExpAny.lean` and its four parts: the thirty-fifth audit judged their
  statements. Each holds and uses the public definitions; the degree statement, the start
  and the reached `k`-stable matching are on the graph of the end statement; the part "a
  `k`-stable matching is reached" is needed (without it the bound could hold because none is
  reached); a `k`-stable matching has no move, so a sequence cannot pass one. The audit read
  the sets that no move leaves in full, the trap, the configurations, the number of the
  proof, the end of the proof and 6 of the 10 case families of the step analysis; it did not
  read the other 4 (`step_up0`, `step_up0ToUnw`, `step_unw`, `step_unwUp`), which the Lean
  kernel checks (by the record of its session it opened 2,804 of the 5,821 lines). Its own
  tests (a program written from the Lean files): the lists, the start and the target of the
  Lean files (`#eval`) equal its lists on 4,995 vertices (`m = 1, 2, 3`; `k = 2, 3, 4`), and
  the lists of the worker's test program equal them too; `23m` vertices have degree
  `2k + 1`; by a COMPLETE search for `m = 1, …, 8` and `k = 2, 3` (for `m ≥ 4` on the
  counter with each padding agent kept with its partner, after the same result with all
  vertices for `m ≤ 3`): ONE `k`-stable matching is reached, the target, and the least
  number of moves to it is 23, 81, 211, 485, 1,047, 2,185, 4,475, 9,069 (up to 387,896
  reached matchings); on the public counter of `ShortestPathExpLow.lean` a `k`-stable
  matching is reached after 7 moves in each of 8 cases; for `m ≤ 5` each move raises the
  number of the proof by at most 1 or leads to a matching from which no `k`-stable matching
  is reached; 4 changed instances at `m = 2`, `k = 2` (one trap removed; one splitter
  removed; the cycle of one trap broken; another start), each of which changes the least
  number of moves (81 becomes 19, 13, 2, 59); from 600 random starts of the instance with
  `m = 2`, `k = 2`, a complete search ended for 18: a `k`-stable matching is reached from 10
  of them, after 4 to 11 moves, and none is reached from the other 8 (the other 582 searches
  stopped at a limit of 5,000 matchings), so the statement is for the start of the file
  only; `2^m` is above `n³` from `m = 38` at `k = 2` (5,949 vertices); 1,081 of the 4,906
  lines of 20 or more characters are word for word in `ShortestPathExpLow.lean`. 3 findings,
  none in a proof: the header of `ShortestPathExpAny.lean` used a word that says more than
  the files prove and did not give the limits, the other files and the earlier work; the
  four other files had no header, a docstring named a hypothesis that its theorem does not
  have, and the docstring of `Cfg` said "reachable" for a family that has a few more members
  (36 against 34 reached at `m = 1`); 104 of the 113 public theorems are helper lemmas
  (code, not changed). Each public file is the frozen file with the audit's passages, equal
  to the audit's own repaired file, which the audit compiled; a program that removes
  comments found the code identical. A rerun of the audit's programs and of the worker's two
  test programs gave the numbers of the audit's report. One more test with no model: Lean
  printed the list of each vertex, the start and the target, and a complete search on these
  lists with all vertices finds the target as the only reached `k`-stable matching, with the
  least number of moves 23, 81, 211, 485, 1,047, 2,185, 4,475, 9,069 for `m = 1, …, 8` at
  `k = 2`, the same values for `m ≤ 6` at `k = 3`, `m ≤ 4` at `k = 4` and `m ≤ 2` at `k = 5`
  (20 of 20 cases; up to 1,595 vertices).
- `BipartiteShort.lean`: the thirty-sixth audit judged its statements. Each holds and uses
  the public definitions; the statement is for each rank function (ties, and any rank for
  "single"), each `k ≥ 1` and each acceptable start, and it gives SOME `k`-stable matching.
  The audit read all 429 lines of the frozen file and the hand proof (two phases; in each, a
  count of the agents of the other colour with a strictly smaller rank than the partner goes
  down at each move). Its earlier-work search (30 minutes, 54 rounds; the papers that it
  opened are named in its record): for `k = 1` the statement is KNOWN (Ackermann, Goldberg,
  Mirrokni, Röglin and Vöcking 2011, Theorem 4, for strict lists; Hoefer and Wagner,
  arXiv:1409.4304, Theorem 3.1, for incomplete lists with ties, with the same two phases);
  no earlier result found for `k ≥ 2` in these queries (the literature on `k`-stability, on
  ties, partial orders and semiorders, and on switching costs); the proof is that known
  proof with `k` added. The supervisor opened the two named theorems and found them as the
  audit says. The audit's tests (its own program): 23,967 random bipartite instances
  (`n = 4, …, 12`; `k = 1, 2, 3`; strict lists, ties, arbitrary rank tables): a matching
  with no `k`-blocking pair is reached in each; the sequence of the two phases is a sequence
  of `k`-blocking moves that ends at such a matching, with at most 14 moves (bound 72 at
  `n = 12`), and the least number of moves is at most 7; hill climbing for a long two-phase
  sequence: 34 moves at `n = 14`, `k = 1` (bound 98), so the bound is not claimed best
  possible; changed procedures fail as they must (the worst partner in phase 2 breaks the
  invariant in 158 of 500 runs; phase 2 before phase 1 ends at a matching that is not
  `k`-stable in 227 of 500); on a triangle no `k`-stable matching is reached, and at `k = 0`
  none is reached on a path of 3 vertices with a constant rank, so the two hypotheses are
  needed; the theorem applied to two instances on 6 vertices compiles; the worker's program
  gives its numbers again (6,480 instances). 5 findings, none in a proof: the header was a
  working note and did not name the theorem of Hoefer and Wagner; the two public theorems
  had no docstring; three errors in the worker's notes on earlier work, which are not a part
  of this library; the worker's test used the bound `2|E|` and the file proves `2|L||R|`;
  the statement of `BipartiteWeak.lean` follows from this file but no Lean lemma says so.
  The public file is the audit's own repaired file, which the audit compiled, with one
  correction by the supervisor in a comment (the page range of one reference); a program
  that removes comments found the code identical to the frozen file. A second run of the
  audit's 8 programs gave the same output files. Tests of the supervisor with no model
  (complete searches, programs written from the definitions): 36,000 random bipartite
  instances with random rank tables (ties; any rank for "single"; `n ≤ 10`): a matching with
  no `k`-blocking pair is reached in each, by at most 4 moves (5 by hill climbing); 31,500
  with strict lists (`n ≤ 14`): at most 8 moves.
- `ShortestPathExpBip.lean` and its six parts: the thirty-seventh audit judged their
  statements. Each holds and uses the public definitions; the 2-colouring, the degree
  statement, the start and the target are on the graph of the end statement; the part "the
  target is reached" is needed (without it the bound could hold because the target is never
  reached). The report of the audit says that it read all lines; by the record of its
  session it opened 3,763 of the 4,716 lines (the Lean kernel checks each proof). Its own
  tests (a program written from the Lean files): the lists, the sides, the start and the
  target of the Lean files (`#eval`) equal its lists on 3,402 vertices (`m = 1, 2, 3`;
  `k = 2, 3, 4`), and the lists of the worker's test program equal them too; a 2-colouring
  of its own exists; `7m` vertices have degree `2k + 1`; by a COMPLETE search for
  `m = 1, …, 6` at `k = 2, 3` and `m = 7` at `k = 2`: the target is reached, the least and
  the largest number of moves to it are equal, 28, 82, 192, 414, 860, 1,754, 3,544
  `= 28 · 2^m − 2m − 26` (up to 11,736 reached matchings); 9, 26, 60, 128, 264, 536, 1,080
  reached matchings have no `k`-blocking pair, and the nearest of them is 1 move from the
  start; for `m ≤ 5` the matchings from which the target is reached are exactly the
  matchings of the valid configurations (46, 138, 329, 719, 1,508), and each move from one
  of them raises the number of the proof by exactly 1 or leads to a matching from which the
  target is not reached; 5 changed instances at `m = 2`, `k = 2` (one padding chain removed,
  one list changed, one carry edge removed: the target is not reached; the start one move
  later: 81 moves in place of 82; another reached `k`-stable matching as the target: 1 to
  86 moves); the construction with `k = 1` and `m = 1`: the target is not 1-stable; from 400
  random starts of the instances with `m = 2, 3`, `k = 2`, the target was reached from 1
  (302 of these searches stopped at a limit of 2,000 matchings), so the statement is for the
  start of the file only; on 2,500 random bipartite instances of maximum degree 4 with at
  most 12 vertices (`k = 2`) the largest least distance to a reached matching was 8 (the
  public bound `n³` at maximum degree `2k` holds there); `2^m` is above `n³` from `m = 35`
  at `k = 2` (3,180 vertices); 147 of the 4,716 lines are word for word in
  `ShortestPathExpLow.lean` (112 of them carry the instance to `Fin N`). A search for
  earlier work of 30 minutes (52 queries, 15 texts opened) found no earlier statement of
  this kind. 5 findings, none in a proof or a statement: a sentence of the worker's report
  (not a public text) used two words that say more than the files prove; six files had no
  header, and the header of `ShortestPathExpBip.lean` did not give the limits and the
  earlier work; 10 comments had a word or a mark that this library does not use; the
  worker's notes on earlier work had a wrong page range and a theorem number that does not
  exist, and did not name the paper of Hoefer and Wagner on reaching a given stable
  matching; the audit counted 148 public theorems and judged 138 of them helper lemmas. Its
  count (and the supervisor's first count) did not have 6 more public theorems of
  `ShortestPathExpBipCore.lean` that start with the attribute `@[simp]` on the same line,
  each a helper lemma: 144 of the 154 public theorems are helper lemmas (code, not changed).
  Each public file is the audit's own repaired file, which the audit compiled; for
  `ShortestPathExpBip.lean` with four corrections of the supervisor in the header comment
  (the entry on the source paper names no theorem number, because the supervisor did not
  read those theorems itself; "another `k`-stable matching after 1 move" and "the target is
  not 1-stable at `k = 1`" are said for the computed cases only; the entry on
  arXiv:1207.1265 names the end of the sequences). A program that removes comments found
  the code of each of the seven files identical to the frozen file. A rerun of the audit's
  16 programs from a copy gave the same 16 output files. One more test with no model: Lean
  printed the list and the side of each vertex, the start and the target, and a complete
  search on these lists finds the target after 28, 82, 192, 414 moves for `m = 1, …, 4` at
  `k = 2`, the same values for `m ≤ 3` at `k = 3`, `m ≤ 2` at `k = 4` and `m = 1` at `k = 5`
  (10 of 10 cases; up to 546 vertices); each move between two matchings from which the
  target is reached adds exactly 1 to the distance from the start; and with `k = 1`
  (`m = 1, 2, 3`) the target has a 1-blocking pair.
- `ReachQBFLower.lean` and its seven parts: the thirty-eighth audit judged their
  statements. Each of the 9 end statements holds and uses the public definitions; the
  degree statement is for each vertex of the graph of the equivalence. By the record of
  its session the audit opened 3,581 of the 22,230 lines (its report says 3,600): all of
  `ReachQBFLower.lean`, most of the general construction, the definitions of the vertex
  types and of the circuit, and the statements of the main lemmas; it did not read most of
  the proofs of completeness and soundness, which the Lean kernel checks. Its own tests
  are on the lists that Lean prints (a Lean program of the audit prints each list and the
  start for 52 formulas with at most 3 variables, 28 of them true, for `k = 2, 3`, and for
  `k = 4` for 10 of them; up to 6,175 vertices): in each of the 114 cases the lists have
  no repeat and are symmetric, the start is acceptable and the maximum degree is at most
  `2k + 1`. A COMPLETE search of the reached matchings ended for 29 formulas (65 cases, 7
  formulas also at `k = 4`; 7 true and 22 false formulas; up to 869,786 reached
  matchings): in each, a matching with no `k`-blocking pair is reached exactly when the
  formula is true, each padding agent stays with its mate, exactly one core agent is
  single, and in each reached `k`-stable matching it is `fin0`. For 12 more true formulas
  a sequence of moves to a `k`-stable matching was found and checked move by move on the
  padded lists. For 9 true formulas with a `∀` and two or three variables no search ended.
  6 of 6 changed instances (one sink removed; one padding block made shorter; `si` and
  `wi` exchanged; another start; one edge cut or one sink of a ring removed; the padding
  agents first in each list) change an answer or break a check. On 8 cases the core
  relation `HTStep` gives the same reached set as the padded lists.
  `ReachQBFLowerCallAuto.lean` is the output of the worker's generator program, byte for
  byte. 7 findings, none in a proof or a statement: one sentence of the header of
  `ReachQBFLower.lean` gave a wrong bound on the neighbours of a core agent (7,688 core
  agents of the 52 instances have 2 "in" and 2 "out" neighbours); the worker's model
  program is not the Lean instance (it differs on 5 of 10 formulas: it leaves out one call
  gadget and has one edge less), so the worker's own tests are not tests of these files;
  one test program of the worker does not run; a docstring had the names of two Lean
  options; comments with "!" and with notes of the work in five files; 288 of the 328
  public theorems are helper lemmas; three small points of the code (a condition with a
  part that is always true; a definition that is `noncomputable` for a branch that is
  never used; one generated lemma of a public definition, which makes no clash). Code not
  changed. A search for earlier work of 15 minutes (75 queries) found no earlier statement
  of this kind. Each public file is the audit's own repaired file, which the audit
  compiled (two files had no repair); two files have one comment correction of the
  supervisor each (one word of a docstring; the sentence on `k = 1` keeps the two sources
  of the public header of `ReachQBFLow.lean`, because the supervisor did not check a third
  source that the audit added). A program that removes comments found the code of each of
  the eight files identical to the frozen file. A rerun of the audit's 28 programs from a
  copy gave the same repaired files and the same results (25 output files are equal; in 3
  the difference is not in a result: the time and the order of one printed sample; one
  line that a separate command of the audit wrote; one program that takes its input from
  another file). Checks of the supervisor with no model: (1) the definitions that build
  the instance do not use the truth of the formula (2 of the 220 definitions of the eight
  files have the evaluation of a formula in their text; neither is among the 55 that the
  graph, the profile and the start use). (2) A Lean file with a computable copy of the
  lists, and a Lean proof that the copy is equal to the lists of the end statement,
  printed each list and the start; Lean checked the enumeration of the vertices against
  `Fintype.card`. On these lists a complete search ended in 27 cases (`k = 2, 3, 4`; 15 of
  them false formulas; up to 1,165,069 reached matchings): a matching with no `k`-blocking
  pair is reached exactly when the formula is true. In 3 more cases (true formulas) a
  depth-first search found one. In 2 cases (`∀x∃y (x ↔ y)` and `∀x∀y (x ∨ ¬x ∨ y)`, both
  true) it found none within 6,000,000 matchings; a later depth-first search of the
  supervisor with a compiled program (added on 2026-12-10) found one in each of the two (after
  846 and 1,318 moves along the found sequence), so each of the 32 cases has a
  test now.
- `BipartiteK1Target.lean` and its two parts (`k = 1`): the thirty-ninth audit judged
  their statements. Each of the 5 end statements holds and uses the public definitions. By
  the record of its session the audit opened all 1,990 lines. Earlier work that the
  worker's notes did not name: the digraph `dEdgeStep` is the "jealousy graph" of Hoffman,
  Moeller and Paturi (WINE 2013, Definition 10; there for two-sided markets, with the
  pairs of a stable matching as vertices), and the "only if" half of the equivalence rests
  on the fact of their Lemma 16 (an agent of a strongly connected part of that graph
  prefers its stable partner to each agent outside the downset of the part); for the
  bipartite statements the closest text is Theorem 1 of Rudov (2024). The audit's judgment
  for each claim: the equivalence is PARTLY KNOWN (the graph and this fact; no earlier
  statement found of the equivalence for the starts that are a part of a stable matching,
  on all graphs); for the bound `n² / 4 + n` no earlier statement found; the bipartite
  statements are PARTLY KNOWN (Rudov's theorem; no earlier bound found). Its search: 30
  minutes, 139 queries and fetches, 8 papers read in full, and the 158 works that cite 9
  of the papers looked at. The supervisor read Definition 10 and Lemma 16 of the 2013
  paper, Theorem 1 of Rudov's paper, Theorem 1 of Diamantoudi, Miyagawa and Xue (2004),
  Theorem 1 of Biró and Norman (in the working paper of 2011) and Theorems 2 and 3 of the
  journal form of the paper of Hoefer and Wagner. The audit's own tests (a program written
  from the Lean definitions; its digraph is equal to the one that Lean computes on a test
  instance): the equivalence on 86,370 triples (`μ₁`, `μ₀`, `μ`) of 5,940 instances with 4
  to 10 vertices: 0 mismatches (2,173 of the triples are "not reached"); 0 above `n² / 4 +
  n`; the largest least number of moves is 9 at `n = 10` in these, and 10 at `n = 10` in a
  hill climb up to `n = 12` (the bound is 35 at `n = 10`), so the bounds are far from the
  data. The matchings that are a part of a stable matching are a small share of the
  acceptable matchings (complete bipartite: 61.71% at `n = 4`, 3.09% at `n = 10`), so the
  first two theorems are about a small part of the starts. The bipartite statement on
  536,926 unstable starts: the target is reached from each, 0 above the bound, and 0 above
  `n² / 2`. Each hypothesis is needed: the audit has instances where the equivalence fails
  in each direction for a start that is not a part of a stable matching, and where the
  bipartite statement fails with a stable matching that is not perfect, and with a locked
  fragment. In a 6-agent example that the audit took from Rudov's paper, the condition
  `NoLockedFragment` holds for one of the two stable matchings as the target (each of the
  32 unstable matchings reaches it) and not for the other (3 of the 32 do not reach it). 5
  of 8 changed forms of the digraph give mismatches. 7 findings, none in a proof or a
  statement: the earlier work that was not named; the worker's report gave a count of
  tests to the wrong program and had no output file for one program; the worker's test of
  the bipartite statement tests a weaker condition; docstrings that were not exact, and no
  sentence that with ONE stable matching the bipartite statement is weaker than
  `BipartiteShort.lean`; one generated lemma outside the namespace; 5 of the 27 public
  theorems are used in their own file only; the two facts on the bounds and on the share
  of the starts. Code not changed. Each public file is the audit's own repaired file,
  which the audit compiled; `BipartiteK1Target.lean` has three comment corrections of the
  supervisor (the entry on Rudov's paper says only what the supervisor read; the relation
  of `NoLockedFragment` to the fragments of that paper is said to be not proved in Lean,
  where the repaired text said "equivalent", "strictly weaker" and "weakens"; two more
  lines on the bounds and on what is open). A program that removes comments found the code
  of each of the three files identical to the frozen file. A rerun of the audit's 12
  programs from a copy gave the same 12 output files. One more test of the supervisor,
  written from the definitions (no program of the worker or of the audit): the equivalence
  on 79,400 triples: 0 mismatches (2,380 "not reached"); the bipartite statement on
  277,813 unstable starts: the target is reached from each; the largest least number of
  moves is 7 at `n = 8`.
- `ReachTargetBip.lean` and its seven parts: the fortieth audit judged their statements.
  Each of the 13 end statements holds and uses the public definitions; the 2-colouring and
  the degree statement are for the graph of the equivalence; the target is `k`-stable for
  each formula; the equivalence is for reaching THE target. By the record of its session
  the audit opened 2,940 of the 9,476 lines: all of the lift and of `ReachTargetBip.lean`,
  the definitions of the vertex types and of the circuit, the end of the proof of
  completeness, and of the proof of soundness the invariant, its step lemma and one step
  lemma of a part in full; of the two other files of that half it opened 145 of 1,263 and
  107 of 2,233 lines. The Lean kernel checks each proof. Its own tests (a program written
  from the Lean definitions; equal to the lists, the sides, the start and the target that
  Lean prints in 42 of 42 cases, 14 formulas for `k = 1, 2, 3`): a COMPLETE search for 72
  formulas (each prefix of length at most 3 and four formulas with 4 variables; 32 true,
  40 false; `k = 2, 3`, and `k = 4` for 12; at most 8,453 reached matchings): the target
  is reached exactly when the formula is true in 72 of 72; the number of moves to the
  target for the true formulas is 32 to 936; the nearest other matching with no
  `k`-blocking pair is 1 move from the start in each case; the core relation and the
  lifted lists give the same reached sets in 28 of 28 cases; at `k = 1` (no padding
  vertices) the target has a 1-blocking pair in 14 of 14 cases, so `2 ≤ k` is needed;
  changed instances (one chain of padding vertices removed; the two lists of one vertex
  exchanged; another start; another reached `k`-stable matching as the target; one slot
  left out) each change an answer or break a condition; without the "bar" bit of the
  circuit none of the 40 false formulas changes its answer (a note, no change). 6
  findings, none in a proof or a statement: the header said that for `k = 1` the question
  is decided in polynomial time, which is false (it is NP-hard: Hoefer and Wagner 2014,
  Theorem 2.3; repaired); the worker's two model programs are not the Lean instance (one
  differs on 14 of 14 formulas, the other on 8 of 14), so the worker's tests on them are
  not tests of these files; two headers named lemmas that do not exist or left one out; a
  comment of a worker test said more than the test does, and the worker's log counted 11
  of the 13 end statements; bold marks and "!" in comments; the note on the "bar" bit.
  Code not changed. A search for earlier work of 20 minutes (18 queries, 5 papers opened)
  found no earlier statement of this kind. Each public file is the audit's own repaired
  file, which the audit compiled (three files had no repair); `ReachTargetBip.lean` has
  three comment corrections of the supervisor ("another `k`-stable matching after 1 move"
  and "the target is not 1-stable at `k = 1`" are said for the tested cases and marked as
  computed; a sentence on `ShortestPathExpBip.lean` named definitions that are not in that
  file). A program that removes comments found the code of each of the eight files
  identical to the frozen file. A rerun of the audit's programs from a copy gave the same
  output for 16 of 17 files; in the last one, three lines differ because one search tool
  of that script is not installed in the supervisor's shell (the hashes and the comparison
  with the public files in it are equal; the supervisor's own search for the forbidden
  words found none). Checks of the supervisor with no model: (1) the definitions that
  build the instance do not use the truth of the formula (of the 132 definitions of the
  eight files, those with the evaluation of a formula in their text are not among the 55
  that the graph, the colouring, the profile, the start and the target use; none of the 55
  is `noncomputable`). (2) Lean printed the list and the side of each vertex, the start
  and the target (the lists are `liftList`, of which the graph and the ranks of the end
  statement are made; Lean checked the enumeration of the vertices against
  `Fintype.card`); a complete search on these lists for 40 formulas with at most 3
  variables (17 false; `k = 2, 3, 4`; up to 2,304 vertices; at most 3,849 reached
  matchings): the target is reached exactly when the formula is true in 40 of 40; the
  target has no `k`-blocking pair in each; a 2-colouring exists; the number of moves to
  the target for the true formulas is 32 to 740.
- `ReachTargetBip2k.lean` and its two parts: the forty-second audit judged their
  statements. Each of the 13 end statements and the core statement `core_reach_iff` holds
  and uses the public definitions (`Formula`, `Formula.Satisfiable`, `KReachable`,
  `IsKStable`); the 2-colouring and the degree statement are for the graph of the
  equivalence; the target is `k`-stable for each formula; the equivalence is for reaching
  THE target. By the record of its session the audit opened each of the 2,342 lines. Its
  checks in Lean: the axioms of each of the 638 constants of the three modules (standard
  only); the definitions that build the instance do not use `Satisfiable` or a choice, and
  none is `noncomputable`. Its own tests (a program written from the Lean definitions;
  equal to the lists, the sides, the start and the target that Lean prints in 26 of 26
  cases, 14 formulas with 0 to 4 clauses, `k = 2, 3, 4`): complete searches for the
  formulas with one clause (the target is reached; 18 moves; another matching with no
  `k`-blocking pair is 6 moves from the start); for the formula `(x ∨ x ∨ x) ∧ (¬x ∨ ¬x ∨
  ¬x)`, which is not satisfiable, a complete search with exact keys: 52,395,576 reached
  matchings, the target is not among them, for `k = 2` and for `k = 3`; for two
  satisfiable formulas with 2 clauses the target is reached (55,481,926 and 55,534,267
  reached matchings); 26 instances of the core statement of its own, each checked by Lean
  (14 not satisfiable): the target is reached exactly when the instance is satisfiable;
  the step from a formula to an instance on 120 formulas (11 not satisfiable): 0
  mismatches; the same instance with the moves of `k = 1` reaches the target of the
  unsatisfiable formula (28 moves), and with the moves of `k + 1` the target of a
  satisfiable formula is not reached: so the statement is for the `k` of the instance; 6
  changed instances or programs, each found. 4 findings, none in a proof or a statement:
  the header said that for `k = 1` the question is decided in polynomial time, which is
  false (it is NP-complete: Hoefer and Wagner 2014; repaired); the worker's report called
  the class at maximum degree `2k` open, though the public `ReachDeg2kShort.lean` gives
  the certificate; the worker's report counted 21 of the 64 public theorems, and one of
  its programs is of a draft construction; bold marks and "unconditionally" in comments.
  Code not changed. A search for earlier work of 23 minutes (17 queries, 5 papers opened)
  found no earlier statement for gains of at least `k` ranks; it found that the variable
  gadget and the clause gadget follow the proof of Hoefer and Wagner for `k = 1` (the
  supervisor read that proof too, in the appendix of the preprint). Each public file is
  the audit's own repaired file, which the audit compiled; `ReachTargetBip2k.lean` has two
  comment corrections of the supervisor (the citation as the supervisor read it, with the
  sentence that the two gadgets follow that proof and that the files do not show `k ≥ 2`
  harder than `k = 1`; the limit "maximum degree below `2k` is not treated"). A program
  that removes comments found the code of each of the three files identical to the frozen
  file. A rerun of the audit's programs from a copy gave the same output for 17 of 18
  files; in the last one, one line lists the private constants of the frozen files, whose
  Lean names contain the name of the folder (the copy has another folder name); with that
  name rewritten the file is equal. Checks of the supervisor with no model, on the lists
  that Lean prints (its own enumeration of the vertices, its own moves): (1) the
  definitions that build the instance do not use the answer (of the 55 definitions of the
  three files, the 38 that the graph, the colouring, the profile, the start and the target
  use have no `Satisfiable` and no choice in their text). (2) Complete searches for the
  three formulas with one clause (6,770 and 7,146 reached matchings; 18 moves); for the
  unsatisfiable formula with 2 clauses a search with 64-bit fingerprints: 52,395,576
  reached matchings (the count of the audit's exact search), the target not among them,
  for `k = 2` and `k = 3`; two satisfiable formulas with 2 clauses: the target is reached.
  (3) The core statement on 166 different instances with port tables of the supervisor
  that Lean checks (17 hand-made, 149 random; 94 not satisfiable): the target is reached
  exactly when the instance is satisfiable. (4) With no search, for 227 different cases
  of a formula and a `k` (99 not satisfiable): the count of vertices, symmetric lists, the
  2-colouring, maximum degree at most `2k`, the target has no `k`-blocking pair, and the
  instance read back from the lists is satisfiable exactly when the formula is.
  (Corrected on 2026-12-10: an earlier text of this note counted repeated random cases as
  different ones: 167 instances; 250 formulas, 121 not satisfiable.)
- `ReachTargetBelow.lean` and `ReachTargetBelowCore.lean`: the forty-fourth audit judged
  their statements. Each of the 11 public theorems holds and uses the public definitions
  (`KReachable`, `IsKDynamics`, `IsAcceptable`; `activeJumpRel` of `SingleInstance.lean`);
  the equivalence is for acceptable matchings `μ₀` and `μ` (the target need not be
  `k`-stable); the length statement is for EACH sequence. By the record of its session the
  audit opened each of the 1,055 lines. Its judgment on earlier work: PARTLY KNOWN: that
  each agent is in at most one move when its degree is below `2k`, and the bound `⌊n/2⌋`
  on the number of moves, are Theorem 1 of the source paper (the supervisor read that
  theorem and its proof); the statement on the length is a short step from it; the
  equivalence with the four clauses is the part for which its search (20 minutes, 21
  queries, 7 papers opened) found no earlier statement. Its own tests (a program written
  from the Lean definitions): complete searches on 355 random instances with up to 9
  vertices and maximum degree `2k − 1`, `k = 2, 3, 4`, ALL pairs of acceptable matchings:
  8,687,024 pairs, 100,463 reached: "reached" equals the four clauses in each, and each
  sequence has `newEdgeCount` moves; each clause is needed: for each clause an instance
  where the three others hold and the target is not reached (2, 4, 3 and 4 vertices); the
  degree bound is needed: at maximum degree `2k` (`k = 2`) the target is reached with a
  clause false in 2,155 of 461,630 pairs (smallest: 5 vertices), and two sequences between
  the same two matchings can have 1 and 2 moves; in these pairs the other direction (the
  four clauses hold, the target is not reached) did not occur; instances of larger degree
  with no active jump are rare (at most 16% of random instances at maximum degree `2k`),
  and on 5 of them the equivalence held for 506,802 pairs; Lean's own `checkReachBelow`
  and `newEdgeCount` by `#eval` on 60 triples: equal to its program in 60; 7 changed
  programs, each found; in Lean, the field `rank_inj` of a profile is used by none of the
  11 theorems. 5 findings, none in a proof or a statement: the header did not name the
  source paper for the part that is known (repaired); a sentence on `k = 1` and instances
  of larger degree was misleading (with `k = 1` for each agent, no active jump means
  maximum degree 1; repaired); clause 2 was said as "the edge is active", which needs the
  target to be acceptable (repaired); the word "thresholds" and the order of the header
  (repaired); the note that the length statement is a short step. Code not changed. Each
  public file is the audit's own repaired file, which the audit compiled;
  `ReachTargetBelow.lean` has one comment correction of the supervisor (the sentence on
  maximum degree `2k` names `ReachTargetBip2k.lean`, which became public while the audit
  ran). A program that removes comments found the code of each of the two files identical
  to the frozen file. A rerun of the audit's programs from a copy gave the same output for
  10 of 13 files; of the three others, one is the audit's summary of its own rerun (the
  supervisor ran the 12 programs one by one), one differs in two time stamps, and the
  output of the integrity script differs in two places: one search tool of that script is
  not installed in the supervisor's shell (its list of declarations is not printed), and
  the public README changed after the audit began (the files of maximum degree `2k` were
  added); the hashes in it are equal, and the supervisor's own search for the forbidden
  words found none. Checks of the supervisor with no model (a program written from
  `Defs.lean` and the definitions of the four clauses): complete searches on 1,830 random
  instances with 4 to 8 vertices for each of `k = 1, 2, 3, 4` at maximum degree `2k − 1`,
  ALL pairs of acceptable matchings: 45,904,318 pairs, 523,876 reached: 0 pairs where
  "reached" differs from the four clauses, and the least and the largest number of moves
  equal `newEdgeCount` in each reached pair; at maximum degree `2k` (`k = 2, 3`): 14,680
  mismatches in 6,338,294 pairs; Lean's own `checkReachBelow` and `newEdgeCount` by
  `#eval` on 240 triples written by that program: equal to the program's clauses and count
  in 240, and equal to the complete search in the 160 triples below `2k`.
- `NearestStable.lean`: the forty-third audit judged its statements. Each of the 5 public
  theorems holds and uses the public definitions (`IsKDynamics`, `IsKStable`,
  `IsAcceptable`); the number `h` is the number of moves; the two hypotheses on the rank
  function hold for each `GraphProfile`; in the forms for a graph with a 2-colouring the
  stable matching comes from the public `BipartiteShort.lean`. By the record of its
  session the audit opened each of the 1,029 lines. Its judgment on earlier work: PARTLY
  KNOWN: the statement "some stable matching is reached" is the theorem of Diamantoudi,
  Miyagawa and Xue (2004); it read the whole proof of that theorem and counted its moves:
  1, 2 or 3 moves for each unit of the number of common pairs and singletons, so at most
  `3n` moves (`3n / 2` for a perfect stable matching), which the paper does not state (the
  supervisor read the same steps and found the same count); the proof of the file follows
  that proof in part (the same two sets of agents; a count of vertices; one case with 4
  moves in place of 3). Its search for a stated linear number of moves (30 minutes, 32
  queries, 16 texts opened) found none. Its own tests (a program written from the Lean
  definitions): complete searches on 28,200 random instances with 4 to 10 vertices (24,979
  with a stable matching), ALL matchings as starts (3,995,327): each reaches a stable
  matching by at most `n` moves; the largest least number of moves is 3, 3, 4, 4, 6, 6, 7
  for `n = 4, …, 10`; searches for instances that need many moves: `3n / 4` on disjoint
  copies of an instance with 4 vertices, and 8 moves at `n = 12` on a bipartite graph (so
  the best constant is at least `3/4`: COMPUTED); the procedure of the proof as a program
  on instances with up to 48 vertices (30,101 steps: each gains at least as many vertices
  as it has moves), next to the procedure of the 2004 proof on the same instances; each
  hypothesis is needed (no stable matching: 3 vertices; ties among neighbours: 5 vertices;
  a neighbour below "single": 4 vertices); values of the lists and matchings of 3
  instances from Lean by `#eval` equal to its program; 5 changed programs, each found. 5
  findings, none in a proof or a statement, each on the header: it said that the published
  bounds are quadratic and that the 2004 paper has no bound, with no word on the linear
  count of the 2004 proof (repaired); it named one paper whose steps are not blocking-pair
  moves, and two papers with no word on their models (repaired); the worker's search for
  earlier work took 2 minutes (a note); the proof has a finer bound (the number of
  vertices that do not yet have their partner of the stable matching) that the public
  theorems do not state (a note). Code not changed. The public file is the audit's own
  repaired file, which the audit compiled, with three comment corrections of the
  supervisor (a count of moves for a paper of 2008 and 2010 that the supervisor did not
  check is dropped; the sentence that compares the bounds follows; the bound of a preprint
  of 2014 is given as its theorem states it). A program that removes comments found the
  code identical to the frozen file. A rerun of the audit's programs from a copy gave the
  same output for 15 of 17 files; of the two others, one is the audit's summary of its own
  rerun (the supervisor ran the 14 programs one by one), and the output of the integrity
  script differs in two places: one search tool of that script is not installed in the
  supervisor's shell (its list of theorems is not printed), and the public README changed
  after the audit began; the hashes in it are equal, and the supervisor's own search for
  the forbidden words found none. Checks of the supervisor with no model (a program
  written from `Defs.lean` and the statement): complete searches on 82,500 random
  instances with 4 to 11 vertices, ALL matchings as starts (21,461,266): each reaches a
  stable matching by at most `n` moves; the largest least number of moves is 3, 3, 4, 4,
  6, 6, 7, 7 for `n = 4, …, 11`; and no start needs more moves than the number of vertices
  that do not yet have their partner of a stable matching, for EACH stable matching of the
  instance.
- `ReachTargetBipComplete.lean` and `ReachTargetBipCompleteCore.lean`: the forty-fifth
  audit judged their statements. Each of the 23 public theorems holds and uses the public
  definitions; the graph of the end statements is the complete bipartite graph between two
  sides of the same size, each agent ranks each agent of the other side, the target is
  `k`-stable for each formula, and the equivalence is for reaching THE target. By the
  record of its session the audit opened each of the 1,595 lines. The Lean kernel checks
  each proof. Its own tests (a program written from the Lean definitions, on the complete
  lists, the sides, the start and the target that Lean prints): 18 instances (14 formulas
  at `k = 2`, 4 at `k = 3`; 9 true, 9 false; at most 2,733 reached matchings) by a
  COMPLETE search: the two sides have the same size, each list has each agent of the other
  side and begins with the list of `ReachTargetBip.lean`, the target has no `k`-blocking
  pair, and the target is reached exactly when the formula is true in 18 of 18 (32 to 352
  moves for the true ones); the complete instance reaches MORE matchings than the instance
  of `ReachTargetBip.lean` in each case, and each extra matching was found by one move,
  from a matching of that instance, of two single agents that are not neighbours there;
  another matching with no `k`-blocking pair is 1 move from the start in each case; the
  form on the sum of the two sides in 2 of 2 cases; with the last agent of the completion
  order moved to the front of it the target has a `k`-blocking pair in 6 of 6 cases, with
  the moves of `k = 1` the target has two 1-blocking pairs in 6 of 6, and with the moves
  of `k + 1` the target is not reached for 3 of 3 true formulas; for the general lemma
  `kReachable_bipComplete_iff_of_inv`, an instance with 6 vertices where the hypothesis
  `htail` fails and the conclusion fails, and no failure in 3,772 random instances with
  `htail` and without the hypothesis `hside`; 7 of 7 changed instances caught; the
  worker's model check repeated (16 of 16). 4 findings, none in a proof or a statement:
  the header said for `k = 1` "known to be NP-complete" with no source and no word on
  incomplete lists (repaired); the word "unconditionally" in 5 places and the class word
  in the title (repaired); the two existence theorems, read alone, say little, because an
  instance may be chosen after the truth of the formula is known: the content is in the
  statements with explicit definitions (`reach_target_bipCompSum_iff`), whose definitions
  do not use the truth value (a note in the header); a test of the worker for `k = 1` used
  the instance built for `k = 2` (the audit tested both). Code not changed. A search for
  earlier work of 20 minutes (41 queries, 10 texts opened) found no earlier statement of
  this kind. `ReachTargetBipCompleteCore.lean` is the frozen file (no repair);
  `ReachTargetBipComplete.lean` is the audit's repaired file, which the audit compiled,
  with two comment corrections of the supervisor in one passage of the header (the known
  `k = 1` result is cited as the supervisor read it in the two texts: Theorem 3 of Section
  2.2, case 5, in arXiv:1409.4304, and Theorem 3, case 6, in the text with Vaz, both
  stated there as NP-complete; the sentence on Rudov's theorem has the words of
  `BipartiteK1Target.lean`, and the bound `n² / 2` is named as the one of
  `BipartiteShort.lean`). A program that removes comments found the code of each of the
  two files identical to the frozen file. A rerun of the audit's 11 programs from a copy
  gave the same output for 12 of 13 files (11 outputs and 2 data files that Lean writes);
  the last one differs in the time stamp of a file only. Checks of the supervisor with no
  model: Lean printed the complete list and the side of each vertex, the start and the
  target (Lean checked the enumeration of the vertices against `Fintype.card`); on these
  lists, for 20 formulas with at most 3 variables (7 false; `k = 2, 3`; up to 2,304
  vertices; at most 6,900 reached matchings): each agent ranks each agent of the other
  side and none of its own, the two sides have the same size, the target has no
  `k`-blocking pair, and by a complete search the target is reached exactly when the
  formula is true in 20 of 20 (32 to 740 moves for the true ones).
- `ReachTargetForest.lean` and its two parts: the forty-sixth audit judged their
  statements. Each of the 49 public theorems holds and uses the public definitions; the
  2-colouring, "no two vertices of degree at least `2k` are neighbours", the statement on
  strong convergence (for EACH profile on the graph) and the equivalence are for the same
  graph and the same `k`; the target is `k`-stable for each formula; the definitions do
  not use the answer. By the record of its session the audit opened each of the 1,686
  lines. The Lean kernel checks each proof. Its judgment on earlier work: PARTLY KNOWN.
  The variable gadget, the clause edges at one vertex of each literal and the order of the
  moves follow the reduction of Hoefer and Wagner for `k = 1` (the audit built their
  instance next to this one for 6 formulas); added are the padding pairs for `k ≥ 2` and
  another clause gadget, with which no two vertices of degree at least `2k` are
  neighbours. Its own tests (a program written from the Lean definitions; equal, vertex by
  vertex, to the lists, colours, start and target that Lean prints for 14 formulas, `k =
  2, 3, 4`, largest degree 40): a COMPLETE search for 70 formulas with at most 5 clauses
  (36 satisfiable, 34 not; 64 at `k = 2`, 6 at `k = 3`; at most 1,047,804 reached
  matchings): the target is reached exactly when the formula is satisfiable in 70 of 70;
  no sequence of moves returns to a matching, and the longest sequence has 31 moves; the
  least number of moves to the target is `2n + 4m` for each satisfiable formula (`n`
  variables, `m` clauses), and the least number of moves to SOME `k`-stable matching is
  `2n` for each formula; the target has no 1-blocking pair in 14 of 14 instances, and with
  the moves of `k = 1` the target is reached for 2 formulas that are NOT satisfiable (so
  the instance is not a reduction for `k = 1`); with the moves of `k + 1` the target is
  not reached for any formula with a variable; 6 of 6 changed instances caught; the
  worker's model check repeated (16 of 16). 5 findings, none in a proof or a statement:
  the header said that for `k = 1` the question is decided in polynomial time, with two
  sources that, by the audit, do not say so (false: it is NP-hard by Hoefer and Wagner;
  repaired); the headers did not name the reduction that the instance follows (repaired);
  "strongest", "unconditionally", bold marks, and no plain word that the degree of the
  high vertices is not bounded (repaired); the worker's axiom check covered 17 of the 49
  public theorems (the audit and the supervisor checked all 259 theorems of the three
  modules); 32 of the 49 public theorems are helper lemmas (code, not changed). A search
  for earlier work of 21 minutes (35 queries, 5 papers opened) found no earlier statement
  for `k ≥ 2` with this condition on the degrees. Each public file is the audit's own
  repaired file, which the audit compiled; two have comment corrections of the supervisor
  (the known `k = 1` result is cited as the supervisor read it in the two texts, with no
  journal volume; a computed remark on the clause gadget of that paper is removed; the
  last sentence of the header says "a polynomial test for this class exists only if P = NP
  (not in Lean)" in place of "the characterization does not extend"). A program that
  removes comments found the code of each of the three files identical to the frozen file.
  A rerun of the audit's 12 programs from a copy gave the same output for 10 of 12 files;
  of the two others, one compares a copy of this README with the public one, which changed
  after the audit began, and one prints the same lines in another order. Checks of the
  supervisor with no model: Lean printed the list, the colour, the start partner and the
  target partner of each vertex (the graph and the ranks of the end statement are made of
  these lists; the enumeration of the vertices was checked against `Fintype.card`); on
  these lists, for 804 different cases of a formula with at most 5 clauses and a `k` (125
  not satisfiable; `k = 2`: 462, `k = 3`: 246, `k = 4`: 96; largest degree 45; at most
  3,782,881 reached matchings; each search complete): the number of vertices is
  `(8k − 4) n + (18k − 18) m`, the lists are symmetric, the colours are a 2-colouring, each
  vertex of colour `true` has degree below `2k`, no two vertices of degree at least `2k`
  are neighbours, the target has no `k`-blocking pair, and the target is reached exactly
  when the formula is satisfiable in 804 of 804. (Corrected on 2026-12-10: an earlier text
  of this note counted repeated random cases as different ones: 850 formulas, 152 not
  satisfiable.)
- `ReachTargetIndep2k.lean` and its three parts: the forty-seventh audit judged their
  statements. Each end statement holds and uses the public definitions; the 2-colouring,
  the degree bound `2k`, "two neighbours do not both have degree `2k`" and the equivalence
  are for the same graph and the same `k`; the target is `k`-stable for each formula; the
  definitions do not use the answer; exactly `6m` vertices have degree `2k` (`m` clauses).
  By the record of its session the audit opened each of the 3,396 lines. The Lean kernel
  checks each proof. Its judgment on earlier work: PARTLY KNOWN (the variable gadget and
  "lock one literal, then the other one visits its clauses" follow the reduction of Hoefer
  and Wagner for `k = 1`; the clause gadget of six vertices is the one of
  `ReachTargetForest.lean`; the chain of splitters is the part that is added). Its
  judgment on the two public files of the same day: the statement of these files is
  stronger than the statement of `ReachTargetBip2k.lean` and than the one of
  `ReachTargetForest.lean`. Its own tests (a program written from the Lean definitions;
  equal, vertex by vertex, to the lists, colours, start and target that Lean prints for 14
  formulas, `k = 2, 3, 4`): a COMPLETE search by a compiled program for 46 formulas (`k =
  2, 3, 4`); it ended for 44 of them (30 satisfiable, 14 not; at most 1,733,874 reached
  matchings): the target is reached exactly when the formula is satisfiable in 44 of 44,
  and no sequence of moves returns to a matching; for the 2 others (3 clauses) the search
  stopped at its limit; the splitter alone has 4 reached states with no signal and passes
  the signal on with it (`k = 2, 3, 4`); with the moves of `k = 1` the target of a formula
  that is NOT satisfiable is reached after 26 moves (so the instance is not a reduction
  for `k = 1`), and with the moves of `k + 1` no move exists; an instance with 6 vertices,
  maximum degree 4 and ONE vertex of degree 4 on which the target is reached and the first
  clause of `ReachBelowCond` is false; 6 of 6 changed instances caught; the worker's check
  repeated (14, 8 and 8 cases). 7 findings, none in a proof or a statement: the header did
  not say which parts follow the known reduction (repaired); the class word stood in the
  title (repaired); the header did not name `ReachTargetForest.lean` and
  `ReachTargetBip.lean` (repaired); "3-cycle" for a cycle of six vertices,
  "unconditionally", a working name of the worker (repaired); the two statements on the
  number of moves are for the profile of the instance only (a note in the header: for each
  profile the statement follows from the public files); 68 of the 88 public theorems that
  the audit counted are helper lemmas, two of them copies of two others (code, not
  changed). A search for earlier work of 22 minutes (22 queries, 6 texts opened) found no
  earlier statement for `k ≥ 2` with these two conditions on the degrees. Each public file
  is the audit's own repaired file, which the audit compiled; `ReachTargetIndep2k.lean`
  has three comment corrections of the supervisor (the known `k = 1` result is cited as
  the supervisor read it in the two texts, with no journal volume or pages; "in NP" for
  the class is said with the public file `AcyclicHighDegLength.lean`, which gives the
  bound for each profile; "NP-hard, stated as NP-complete" for `k = 1`). A program that
  removes comments found the code of each of the four files identical to the frozen file.
  A rerun of the audit's 11 programs from a copy gave the same output for each of the 11
  files. Checks of the supervisor with no model: Lean printed the list, the colour, the
  start partner and the target partner of each vertex (the enumeration of the vertices was
  checked against `Fintype.card`); on these lists, for 70 different cases of a formula
  with 1 to 3 clauses and a `k` (`k = 2`: 34, `k = 3`: 18, `k = 4`: 18): the number of
  vertices is `(4k − 5)(4n + 24m)`, the lists are symmetric, the colours are a
  2-colouring, the largest degree is exactly `2k`, no two vertices of degree `2k` are
  neighbours, and the target has no `k`-blocking pair, in 70 of 70; a complete search
  ended for 56 of them (6 not satisfiable, each with 2 clauses; at most 1,759,555 reached
  matchings): the target is reached exactly when the formula is satisfiable in 56 of 56.
  For the 14 others the search stopped at 3,000,000 matchings; for a formula with 3
  clauses that is not satisfiable a compiled search of the supervisor stopped at
  150,000,000 matchings with the target not reached, which is no result. So the tests of
  formulas that are not satisfiable are for 2 clauses only; for larger formulas the
  statement rests on the Lean proof.
- `K1CompleteTarget.lean` and its two parts: the forty-eighth audit judged their
  statements. Each end statement holds and uses the public definitions; the graph of the
  end statement is the complete bipartite graph between two sides of the same size, each
  agent ranks each agent of the other side, the target is 1-stable for each formula, the
  start is a matching in which each agent is matched; the definitions do not use the
  answer. By the record of its session the audit opened each of the 1,885 lines. The Lean
  kernel checks each proof. Its judgment on earlier work, in three parts: the reduction
  with incomplete lists (`K1CompleteTargetRed.lean`) is KNOWN (the audit built the
  instance of appendix A.5 of Hoefer and Wagner from the paper for 13 formulas: the same
  vertices, edges, start and target; the order inside two blocks of the lists is fixed
  here in one way); for the general lemma on lists made complete at their end, and for the
  statement with complete lists, its search of 35 minutes (164 queries and look-ups of
  citing papers; the two texts of Hoefer, Wagner and Vaz, the paper of Rudov and others
  opened) found no earlier statement; the whole: PARTLY KNOWN. Its own tests (programs
  written from the Lean definitions): the general lemma on 3,500 random instances with
  incomplete lists (2,355 with sides of different size, 2,043 with an empty list):
  2,076,862 pairs (start, target), 0 with a different answer; 1,444 perfect matchings, 0
  with a different answer on 1-stability; of 47,876 matchings that are not perfect, 1,644
  differ; with the moves of `k = 2` the lemma fails on 747 of 800 instances (the smallest
  has two agents on each side); the instance for 146 formulas with 1 to 5 clauses (42 not
  satisfiable) by a COMPLETE search with the complete lists (at most 1,922,215 reached
  matchings): the target is reached exactly when the formula is satisfiable in 146 of 146;
  the least number of moves to the target is `2n + 3m` for each satisfiable formula and
  the least number of moves to SOME stable matching is `2n` for each formula; each tested
  instance with a clause has a non-trivial fragment in the sense of Rudov's paper (11 of
  11); the count for sides of size 3 (each of the 46,656 profiles: 4,104 pairs not
  reached); 7 of 7 changed instances or hypotheses caught. 6 findings, none in a proof or
  a statement: two sentences of the worker's notes are wrong (a journal for Rudov's
  working paper; "the incomplete lists are essential", which the worker's own lemma
  refutes); "unconditional" in 5 places, the class word in a title, the known theorem not
  named as known in the header (repaired); a conference and a journal volume that are not
  in the texts that the worker had (repaired); the worker's notes say that the lemma keeps
  the least number of moves, which is not a Lean statement; 17 of the 35 public theorems
  are helper lemmas and 11 are small lemmas on the instance (code, not changed). Each
  public file is the audit's own repaired file, which the audit compiled; two have comment
  corrections of the supervisor (the two texts of Hoefer, Wagner and Vaz are cited as the
  supervisor read them, with no journal volume, date or pages; the paper of Ackermann and
  others as in this README). A program that removes comments found the code of each of the
  three files identical to the frozen file. A rerun of the audit's 12 programs from a copy
  gave the same output for each of the 12 files. Checks of the supervisor with no model:
  (1) Lean printed the incomplete list, the complete list, the side, the start partner and
  the target partner of each vertex (the enumeration of the vertices was checked against
  `Fintype.card`); on these lists, for 223 different formulas with 1 to 4 clauses: each
  complete list has each agent of the other side once and begins with the incomplete list,
  start and target are perfect matchings of acceptable pairs, and the target has no
  1-blocking pair with the complete lists, in each; complete searches with the complete
  lists AND with the incomplete lists ended for 200 of them (98 not satisfiable; at most
  2,690,950 reached matchings with complete lists): the target is reached exactly when the
  formula is satisfiable, in both, and the acceptable matchings reached with the complete
  lists are exactly those reached with the incomplete lists, in 200 of 200; for 23
  satisfiable formulas with 4 clauses the search with complete lists stopped at 3,000,000
  matchings (the search with incomplete lists ended and is right for each). (2) The
  general lemma on 4,000 random instances of the supervisor (another seed): 2,233,184
  pairs, 0 with a different answer; 1,669 perfect matchings, 0 with a different answer on
  1-stability. (3) A count with no relation to the Lean files: each of the 46,656 profiles
  with sides of size 3: 4,104 of 1,961,172 pairs (a start that is not stable, a stable
  target) are not reached; the audit's count and the worker's count are the same.
- `K1ShortPath.lean` and its three parts: the fiftieth audit judged their statements. Each
  of the 38 public theorems holds and uses the public definitions; the equivalence is for
  a graph with a 2-colouring in which EACH agent of one colour has degree at most 2, any
  acceptable start and any 1-stable target; the two sides may have different sizes; the
  normal form is for each graph and any target. By the record of its session the audit
  opened each of the 2,100 lines. The Lean kernel checks each proof. Its judgment on
  earlier work, in two parts: the locked sets, the lemma `bijective_target_on_locked` and
  the direction "reached ⇒ no locked set" follow the fragments, Lemma 1 and the necessity
  direction of Theorem 1 of Rudov's paper (PARTLY KNOWN); for the other direction on the
  class, for the bound and for the normal form its search (25 minutes, 45 queries, at
  least 9 texts opened) found no earlier statement. Its own tests (programs written from
  the Lean definitions): the equivalence and the bound on ALL instances of the class with
  sides of size at most 3 up to renaming (509 instances, 5,743 pairs) and on 25,000
  different random instances with sides of size 2 to 6 (1,031,092 pairs of a start and a
  stable target; 3,741 not reached, 2,759 of them from a start that is not stable): no
  difference between "reached" and "no locked set", and the bound never passed (the
  largest least number of moves is 8, where the bound is 70); the smallest instance with a
  locked set has two agents on each side; with degree at most 3 on that side (not the
  theorem) 20 pairs of 2,500 random instances are not reached and have no locked set (the
  smallest instance has 6 agents), and no pair is reached with a locked set; the normal
  form on 3,000 different random instances on one set of 4 to 6 agents (2,489 not
  bipartite; 658,636 pairs) and on 145 random walks of 30 moves: no failure; for `k = 2`
  the second phase fails on a graph with one edge; 7 of 7 changed definitions or
  hypotheses caught; on the instance of `K1CompleteTargetRed.lean` for 6 formulas that are
  not satisfiable no locked set exists (the theorem does not apply there: both sides have
  agents of degree above 2). Not in Lean, by the audit: a test for "some locked set
  exists" that takes agents away one by one (equal to the search over all subsets on each
  of its pairs); a hand argument for a linear bound (tested on 21,300 pairs); a design for
  a reduction from 3-SAT with one side of degree 3 (tested on 6 formulas). 7 findings,
  none in a proof or a statement: the headers did not name Rudov's paper, of which the
  locked sets are a form (repaired); "Exact", "zero-overhead", plain comments in place of
  module docstrings, no limits in the main header (repaired); no test for locked sets is
  in Lean (said in the header); one docstring named a hypothesis that the theorem does not
  have (repaired); a test script of the worker was not kept (the audit wrote it again);
  two "open" remarks of the worker's report are answered by the audit (by hand and by
  tests, not in Lean); three small copies of lemmas (code, not changed). Each public file
  is the audit's own repaired file, which the audit compiled; three have comment
  corrections of the supervisor (the texts of Hoefer, Wagner and Vaz cited as the
  supervisor read them; a list of papers and a sentence on a degree border in another
  field, which the supervisor did not read, replaced or removed; "NP-hard at degree 3" and
  "a linear bound" are not said as facts: the header says "computed" or "a hand argument",
  "not in Lean"). A program that removes comments found the code of each of the four files
  identical to the frozen file. A rerun of the audit's 12 programs from a copy gave the
  same output for each of the 12 files. Checks of the supervisor with no model (a program
  written from `Defs.lean` and the four clauses of `IsLocked`; different instances only):
  the equivalence on 8,000 random instances of the class (220,312 pairs; 1,161 not
  reached): no difference, and the bound never passed (at most 4 moves where the bound is
  30: these random instances are easy, so this says little on the size of the bound); with
  degree at most 3 (2,000 instances): 52 pairs not reached with no locked set; the normal
  form on 500 instances (230,802 pairs): no failure.
- `K1TargetDeg3.lean` and its three parts: the fifty-first audit judged their statements.
  Each of the 23 public theorems and of the 55 public lemmas holds and uses the public
  definitions; the graph of the equivalence has the 2-colouring and the degree bound as
  Lean statements; the target is 1-stable for each formula; the instance is a plain
  function of the formula (no definition uses satisfiability). By the record of its
  session the audit opened each of the 1,769 lines. The Lean kernel checks each proof. Its
  judgment on earlier work: PARTLY KNOWN. NP-hardness with no degree bound and the four
  agents of a variable are the theorem and the instance of Hoefer and Wagner; in that
  instance a clause agent has degree 5 and the agent of a literal has 2 neighbours and one
  more for each of its clauses, so the same instance with a formula in which each literal
  has few clauses does not give degree 3; for a bound on the degree its search (30
  minutes, 54 queries, 8 texts opened) found no earlier statement. The audit names
  hardness results with short lists for two OTHER processes (agents that arrive one by
  one: a paper of C. Cheng; "divorce" operations: a paper of J. Chen, arXiv:1906.12274);
  the supervisor did not open these two texts. Its own tests (programs written from the
  Lean definitions, one of them in C): the lists, colours, start and target that Lean
  prints for 16 different formulas (no variable, no clause, a variable in no clause, a
  literal with 6 places) against its own construction: the same for each of the 532
  agents; complete searches on 500 different formulas with up to 7 clauses (349
  satisfiable, 151 not; 105 of them by the connected parts of the graph, each searched
  completely; 18 more formulas were too large and are not counted): the target is reached
  exactly when the formula is satisfiable, 0 differences; the least number of moves to the
  target is at most 62 there; the splitter chain alone (5 lengths); no locked set (the
  notion of `K1ShortPath.lean`) exists in the instances of 4 formulas that are not
  satisfiable and of 2 that are, so the reason for "not reached" is not a locked set (the
  public class statement does not apply: both sides have agents of degree 3); each of the
  8 kinds of edge at an agent of degree 3 is needed (without it a check fails); 8 of 8
  changed lists, starts or targets caught. 5 findings, none in a proof or a statement: the
  header said "the minimum maximum-degree regime where NP-hardness holds" with no
  condition (repaired: it needs P ≠ NP and a test for locked sets that is not in Lean);
  the header named a linear length of the sequence of the proof as if it were in Lean
  (repaired: a hand count, not in Lean); the citation and the words "maximum degree 3" for
  a formula with no clause (repaired: "degree at most 3"); the 55 helper lemmas are public
  (code, not changed); gaps in the worker's own tests (closed by the audit's tests). Each
  public file is the audit's own repaired file, which the audit compiled; two have comment
  corrections of the supervisor (the two texts of Hoefer, Wagner and Vaz cited as the
  supervisor read them, with no series or journal volume; the degrees of the known
  instance said for the form that `K1CompleteTargetRed.lean` proves again; the sentence on
  "degree 2 against degree 3" with its two conditions). A program that removes comments
  found the code of each of the four files identical to the frozen file. A rerun of the
  audit's 10 programs from a copy gave the same output for each of the 10 files. Checks of
  the supervisor with no model (the lists from Lean by `#eval` with its own enumeration of
  the agents; a program written from `Defs.lean`; different formulas only): 370 formulas
  with 1 to 4 clauses and 1 to 3 variables (16 to 56 agents): for each, the count of
  agents, the symmetry of the lists, the 2-colouring, the largest degree 3 with exactly `3
  m` agents of degree 3 of EACH colour, the two perfect matchings, the target with no
  blocking pair and the start with one; a complete search ended for 348 of them (195
  satisfiable, 153 not; at most 2,830,532 reached matchings): the target is reached
  exactly when the formula is satisfiable, 0 differences (8 to 32 moves, never more than
  the hand count of the header); 22 satisfiable formulas stopped at the limit of 3,000,000
  matchings (no result for them). Not covered by the supervisor's searches: a formula with
  4 clauses and 3 variables, or more than 4 clauses (too many reached matchings).
- `Fragment.lean` and its three parts: the fifty-third audit judged their statements. Each
  of the 50 public theorems holds; the definition of a fragment follows Section 3.1 of
  Rudov's paper clause by clause (two choices of form, with no effect: a matching of the
  small market is written as a matching of all agents that leaves the others single, and
  "not empty" is said); the Boolean of the end statement is a plain computation over
  agents (no search over subsets, none over all stable matchings); Lean runs it by
  `#eval`. By the record of its session the audit opened each of the 1,329 lines. The Lean
  kernel checks each proof. Its judgment on earlier work, in two parts. The structure
  statements are PARTLY KNOWN, and each is known or follows from known lemmas: Lemma 1
  and, in the online appendix, Lemma 4 of Rudov; Lemmas 16 to 18 of Hoffman, Moeller and
  Paturi ("Jealousy graphs"). For the test (the largest fragment that avoids one firm, by
  rounds of "prune, then Gale-Shapley"; the decision of "a non-trivial fragment exists"
  with no list of all stable matchings) its search (40 minutes, 140 queries; the versions
  of Rudov's paper, the papers that cite it and the jealousy-graph paper, a thesis of one
  of its authors) found no earlier statement. By the audit's reading, an earlier draft of
  Rudov's paper says that fragments can be found by a look at all stable matchings (the
  supervisor did not open that draft). Its own tests (programs written from the paper's
  definition and from the Lean definitions; a difference stops them): EACH market with 3
  firms up to renaming (1,300 classes, 66 with a non-trivial fragment), 7,516 different
  markets with 2 to 5 firms (892 with a non-trivial fragment) and 300 with 6 or 7 firms
  (62): the end statement, the largest-fragment statements, the Gale-Shapley statements,
  Lemma 1, the closed-set form and the union statement, no failure; the link to the
  dynamics (Theorem 1 of Rudov, NOT in Lean) on 2,016 different markets with 2 to 4 firms
  (177 with a non-trivial fragment): "each unstable matching reaches each stable matching"
  exactly when the Boolean is false, 0 failures; Lean `#eval` on 14 different markets: 14
  of 14 the same as its program; 12 changed algorithms on 2,500 different markets (274
  with a non-trivial fragment): 11 give a wrong answer on some market (the test with the
  closed sets of the two extremal matchings alone is wrong on 1 of the 2,500; with the
  firm-optimal one alone on 73), and 1 gives no wrong answer (Gale-Shapley with the
  workers as proposers inside the rounds: the same set of matched agents). 6 findings,
  none in a proof or a statement: "polynomial-time" said as a fact in docstrings
  (repaired: the running time is not in Lean); the headers did not name the paper of
  Hoffman, Moeller and Paturi and the online appendix of Rudov (repaired); names of
  private notes and of their sections in comments (repaired); a wrong size in the worker's
  notes (the two extremal matchings alone already fail with 4 firms; no effect on Lean);
  "word-for-word" (repaired: the two choices of form are said); a count of test markets of
  the worker that was made per program (removed). Each public file is the audit's own
  repaired file, which the audit compiled; three have comment corrections of the
  supervisor (the header of the main file in the order "known, in Lean, not in Lean,
  limits", with the sentence that Theorem 1 of Rudov is not in Lean and with no exponent
  for the running time; the jealousy-graph paper cited by its title and its lemmas, which
  the supervisor read, with no venue and no year, which are not in the text that the
  supervisor read). A program that removes comments found the code of each of the four
  files identical to the frozen file. A rerun of the audit's 10 programs from a copy gave
  the same output for 7 of 10 files; the 3 others differ only in elapsed times and in time
  stamps of files. Checks of the supervisor with no model (fragments by a complete search
  written from the text of the definition; the algorithm written from the Lean
  definitions; different markets only): 6,000 random markets and 3,000 made to have
  fragments, with 2 to 5 firms (1,228 with a non-trivial fragment): the Boolean against
  the complete search, and six more statements: 0 differences; the link to the dynamics on
  3,150 markets with 2 to 5 firms (352 with a non-trivial fragment): 0 differences; Lean
  `#eval` of the Boolean, of the two sets for EACH firm and of the two extremal matchings
  on 14 markets: 14 of 14 the same; the four files load together with the 105 modules of
  the library at that time (no clash of names, though the files put their names directly
  in `Roommates.Convergence`).
- `FragmentDyn.lean`: the fifty-fifth audit judged its statements. The theorem is KNOWN:
  it is Theorem 1 of Rudov's paper, for ordinary blocking pairs; the audit compared each
  term of the Lean statements with the paper (the market, matchings with single agents,
  the move, "almost stable", the fragment) and found them the same; the form of the
  theorem with "best" blocking pairs is not in Lean. Each of the 7 public theorems holds.
  By the record of its session the audit opened each of the 414 lines; it also read the
  statements of the 33 public theorems of this library that the file calls (not their
  proofs again). The Lean kernel checks each proof. Its judgment on earlier work, in three
  parts. The theorem: KNOWN; no proof in a proof assistant found. The route: PARTLY KNOWN;
  the paper goes by induction on the size of the market with the breakmarriage operation
  of McVitie and Wilson; this file goes through three public theorems of the library (some
  stable matching is reached within `n` moves: a known theorem; from a part of a stable
  matching, a given stable matching is reached exactly when a condition on a directed
  graph holds: this library's theorem, on the jealousy graph of Hoffman, Moeller and
  Paturi; a fragment is a closed set of a stable matching: known) and one closed-set
  argument; its search found no earlier proof by this route. The bound on the number of
  moves: no earlier bound found for a GIVEN stable target in this setting (20 minutes, 64
  queries; the known bounds are to SOME stable matching, or for other processes). Its own
  tests (programs written from `Defs.lean` and the paper): 3,266 different markets with 2
  to 5 firms (832 with a non-trivial fragment): the two equivalences, the form with the
  Boolean, the direction with an almost stable start and the bound: 0 differences; the
  largest least number of moves with no non-trivial fragment is 5, 7, 8 for 3, 4, 5 firms
  in that batch, and 9 for 5 firms in a further search (bounds 21, 32, 45): the bound is
  far from what is seen; 8 of 8 changed statements are false on some market (among them:
  starts with no single agent only: a market of the paper's online appendix has a
  non-trivial fragment although each PERFECT unstable matching reaches each stable
  matching; "some stable matching" in place of "each"; "one stable matching only" in place
  of "no non-trivial fragment"); for sides of different sizes or lists that are not
  complete the equivalence with the definition as it stands fails on small markets in both
  directions (the file does not claim it). 4 findings, none in a proof or a statement: the
  header was a plain comment, did not say that the proof goes another way than the
  paper's, did not name the earlier work behind the public theorems that it uses, and gave
  the bound without saying that it is an upper bound only (repaired); letters of the
  worker's plan in docstrings (repaired); a bound written with `n` not defined (repaired:
  `n` is the number of agents, twice the number of firms); wrong labels in a test file of
  the worker (no effect on Lean). The public file is the audit's own repaired file, which
  the audit compiled, with comment corrections of the supervisor (the sentence on the
  paper's proof keeps what the supervisor saw in the text: induction on the size of the
  market, its Lemma 2, its Lemma 3, breakmarriage; the jealousy-graph paper is cited with
  no venue and no year; two names of other papers are replaced by a pointer to the header
  of `NearestStable.lean`). A program that removes comments found the code identical to
  the frozen file. A rerun of the audit's 14 programs from a copy gave the same output for
  each of the 14 files (one of them as a sorted list: its lines come in the order of a
  hash table). Checks of the supervisor with no model (the moves from `Defs.lean`; the
  fragments by a complete search from the text of the definition; different markets only):
  3,100 markets with 2 to 5 firms (300 with a non-trivial fragment): the two equivalences,
  the direction with an almost stable start, and the bound: 0 differences; the largest
  least number of moves seen is 8 for 5 firms.
- `FragmentGen.lean` and its six parts (`FragmentGenCore.lean`, `FragmentGenSound.lean`,
  `FragmentGenEx.lean`, `FragmentGenAlgo.lean`, `FragmentGenAlgoSound.lean`,
  `FragmentGenStrictSound.lean`): the fifty-sixth audit judged their statements. Each of
  the 44 public theorems holds (the floor sets on each graph; the agreement with the
  fragments of `Fragment.lean` for complete lists and equal sides; "the condition stops
  the dynamics"; the example with 4 firms and 3 workers; the three Booleans are sound). By
  the record of its session the audit opened each of the 2,094 lines of the seven files.
  The Lean kernel checks each proof; the audit's axiom check of the 278 constants of the
  seven modules found the three standard axioms only. **The other direction ("no
  generalized fragment, then each unstable matching reaches each stable matching") is NOT
  in these files:** the worker's notes called a hand argument for it complete; the audit
  read it as a referee and found two gaps (one step reaches only the next stable matching,
  not each one; one case, a fragment on which all stable matchings agree, is not treated),
  so here it is COMPUTED only. Its judgment on earlier work (40 minutes, 130 queries; by
  its notes it opened three versions of Rudov's paper, its online appendix, the papers
  that cite it, and the jealousy-graph paper): no earlier result found for the floor-set
  statement on each graph, for a written-out fragment condition for sides of different
  sizes or lists that are not complete, and for the example; for complete lists and equal
  sides the condition is the known one. The paper's footnotes say that its definitions and
  results can be extended to such markets and do not write the definition out: the audit
  and this text make no statement that the paper is wrong. Its own tests (programs written
  from `Defs.lean` and the Lean definitions; the moves by a complete search): 13,176
  different markets with at most 5 agents on a side (all 288 complete markets with 3 firms
  and 2 workers and all 288 with 2 and 3; samples with lists complete and not): the
  condition holds in 600 and "some stable matching is not reached from some unstable
  matching" holds in the same 600 (455 with a strict and a guarded fragment, 141 with a
  guarded one only, 4 with a strict one only), and each of the two Booleans is `true`
  exactly when its condition holds; 2,070 more markets of three special kinds (single
  agents on both sides; two markets side by side; 6 firms and 4 workers, 5 and 5) and 974
  markets built to have two or more stable matchings: 0 differences; all 9,216 complete
  markets with 4 firms and 2 workers: the Boolean is `false` in each; the floor-set
  statement on 2,500 graphs that are not bipartite (13,990 reached matchings): 0 failures;
  Lean `#eval` of the three Booleans on 14 concrete markets against its complete search:
  14 of 14 the same; 7 of 7 changed definitions fail on some market (among them: no
  guarded part: the example; no strict part: a market with 4 firms and 4 workers; without
  "a matched firm outside": 27 markets get the condition although each stable matching is
  reached). 9 findings, none in a proof or a statement: the two gaps of the hand argument
  (not public); a count in the worker's notes that its program did not produce (the audit
  ran the complete count itself: the fact holds); headers with letters of the worker's
  plan, bold marks, "polynomial-time" with no bound in Lean, and names of private files
  (repaired); one header that named a proof which is in another file (repaired); 18 of the
  44 public theorems are helper statements (kept; code is not changed after an audit); one
  public file got a comment change after the freeze (the change of `Fragment.lean` in pull
  request 158). The public files are the audit's own repaired files, which the audit
  compiled, with comment corrections of the supervisor (the header of `FragmentGen.lean`
  is written again with only what the supervisor read in the three cited texts: the
  jealousy-graph paper with no venue and no year; for Rudov's paper its Theorem 1, its
  footnotes 17, 22 and 47 and Lemma 2 of its Appendix A; of the computed counts it keeps
  the scan of 13,176 markets; the short name ANY is written out in four docstrings). A
  program that removes comments found the code of each of the seven files identical to its
  frozen file. A rerun of the audit's 13 programs from a copy gave the same output for
  each of the 13 files. Checks of the supervisor with no model (the moves from
  `Defs.lean`; the strict and the guarded part by complete searches written from the Lean
  definitions; different instances only): 12,676 instances in 13 shapes (7,176 with
  complete lists, 5,500 with lists that are not complete): the condition and "each stable
  matching is reached" together: 0; neither: 0; some stable matching is not reached in 415
  (341 with a strict and a guarded fragment, 73 with a guarded one only, 1 with a strict
  one only).
- `FragmentGenTest.lean`: the fifty-seventh audit judged its statements. Each of the 11
  public theorems holds. By the record of its session the audit opened each of the 619
  lines; it did not judge again the seven files of the fifty-sixth audit that the file
  imports. The Lean kernel checks each proof; the audit's axiom check of the 66 constants
  of the module found the three standard axioms only. Its judgment on earlier work (15
  minutes, 62 queries): the matched-set theorem ("rural hospitals"; `rural_hospitals`) and
  the statement on the two extremal matchings (`fixed_iff_extremal_eq_gen`) are KNOWN
  textbook facts, proved again here; by its notes formalizations of the matched-set
  theorem exist in Lean 4 and in Isabelle outside this library (the supervisor did not
  open them); for "the Boolean is `true` exactly when a generalized fragment exists" it
  found no earlier result (the condition is of this library, so this is no surprise). Its
  judgment on worth: YES, as a part of the `FragmentGen` files and not alone; 8 of the 11
  public theorems are helper statements; it advises to keep only one matched-set statement
  in the public library when a second file has one for each graph (code is not changed
  after an audit: both stay). Its own tests (its own programs for the three Booleans,
  written from the Lean definitions, against complete searches): 6,981 different instances
  (997 with two or more stable matchings; 1,844 with single agents on both sides; the
  condition holds in 435: 258 with both parts, 151 with a strict fragment only, 26 with a
  guarded one only): the two known statements on 53,427 agents and the three equivalences:
  0 errors; Lean `#eval` of the three Booleans and of the two extremal matchings on 17
  concrete instances: 17 of 17 the same as its search; 10 of 10 changed Booleans or
  statements fail somewhere (without the guarded part: 26 misses; without the strict part:
  151 misses); the worker's own test from a copy: the same output (9,400 instances). 5
  findings, none in a proof or a statement: the worker's report called files "audited"
  that were in audit then; the header did not name the sources of the two textbook facts
  and described three helper statements loosely (repaired); the matched-set statement is
  proved twice in two files of that day; a fixed output path in a test program of the
  worker. The first form of the report had no line on worth, bold marks in the repaired
  header and theorem numbers of texts that the audit had not opened: the supervisor asked
  the same session for these three things, and it gave them (the worth line above; the
  bold marks and those numbers removed; the repaired file compiled again). The public file
  is that repaired file with one correction of the supervisor: the header is written again
  and names as known only what the supervisor read (D. Gale and M. Sotomayor, "Some
  remarks on the stable matching problem", Theorem 1 and Corollaries 1 and 3; Lemma 1 of
  Rudov's paper). A program that removes comments found the code identical to the frozen
  file. A rerun of the audit's 10 programs from a copy gave the same output for each of
  the 12 kept files (two of them as sorted lists: their lines come in the order of a hash
  table). Check of the supervisor with no model: Lean `#eval` of the three Booleans and of
  the two extremal matchings on 16 concrete instances of its own (7 with lists that are
  not complete, 10 with single agents in the stable matchings) against complete searches
  written from the Lean definitions of the condition: 16 of 16 the same. The supervisor
  did not write the Booleans again in a program of its own (the audit did).
- `FragmentGenConv.lean`: the fifty-eighth audit judged its statements. Each of the 4
  public theorems holds: for each 2-coloured graph, with no generalized fragment each
  acceptable matching that is not stable reaches each stable matching, by at most `card² /
  4 + 2 card + 1` moves; so "each reaches each" holds exactly when there is no generalized
  fragment; and, for each graph, two stable matchings have the same matched agents. By the
  record of its session the audit opened each of the 540 lines; it did not judge again the
  files of the fifty-sixth audit that the file imports (it uses their definitions and ONE
  of their theorems, for the other direction). The Lean kernel checks each proof; the
  audit's axiom check of the 36 constants of the module found the three standard axioms
  only. Its judgment on earlier work (30 minutes, 164 queries): the matched-set statement
  is KNOWN (proved again here); for the equivalence for sides of different sizes or lists
  that are not complete, and for a bound on the number of moves to a GIVEN stable matching
  there, it found no earlier result; Rudov's paper proves the equivalence for complete
  lists and equal sides and says in footnotes that its results can be extended (the audit
  and this text make no statement that the paper is wrong). It tried to get the statement
  from the known theorem by the usual steps and they fail on small markets (COMPUTED by
  the audit): adding a worker to make the sides equal changes the answer in 30 of 500
  markets with 4 firms and 3 workers; making lists complete with dummy agents changes it
  in 9 of 300 markets with 2 and 2 agents. Its own tests (programs written from
  `Defs.lean` and the Lean definitions; complete searches): 10,188 different instances in
  17 shapes with at most 5 agents on a side (1,174 with two or more stable matchings;
  1,219 with single agents on both sides): "each reaches each" and "no generalized
  fragment" agree in each (9,709 with both; 479 with neither), and the bound holds; 1,946
  more instances with 9 to 11 agents from a search that climbs towards counterexamples:
  none found; the largest least number of moves with no generalized fragment is 9 for 9
  agents and 10 for 11 agents (bounds 39 and 53): the bound is far from what is seen; the
  matched-set statement on 4,000 different graphs that are not bipartite: 0 failures; each
  of six steps of the proof on 1,500 instances: 0 failures; 9 of 9 changed statements are
  false on some instance (among them: no guarded part; no strict part; starts with no
  single agent only; no 2-colouring). 5 findings, none in a proof or a statement: the
  header used a process word, did not name the earlier work for the matched-set statement
  and for the library theorems that the proof uses, and did not say that the bound is an
  upper bound only (repaired); two wrong lines in the worker's own notes and check (no
  effect on Lean); the file needs the files of the fifty-sixth audit; the bound is far
  above the numbers seen. The public file is the audit's own repaired file, which the
  audit compiled, with comment corrections of the supervisor (the header is written again
  with only what the supervisor read: Roth and Vande Vate; Theorem 1, three footnotes and
  Lemma 2 of Appendix A of Rudov's paper; for the matched-set statement Theorem 1 of Gale
  and Sotomayor and a footnote of Diamantoudi, Miyagawa and Xue; a theorem number of a
  book that the supervisor did not open is removed). A program that removes comments found
  the code identical to the frozen file. A rerun of the audit's 13 programs from a copy
  gave the same output for each of the 13 files (one of them as a sorted list). Checks of
  the supervisor with no model (the moves from `Defs.lean`; the condition by complete
  searches written from the Lean definitions; different instances only): 9,968 instances
  in 12 shapes with at most 8 agents: with no generalized fragment (9,625) each pair is
  reached and never by more moves than the bound; with one (343) some pair is not reached;
  1,500 more instances with 9 and 10 agents (114 with a generalized fragment): the same,
  and the largest least number of moves is 9; 12,676 other instances: the condition
  against "each reaches each": 0 differences; the matched-set statement on 4,000 different
  graphs (3,478 not bipartite): 0 failures.
- `RoommatesAny.lean` and its four parts (`RoommatesAnyCore.lean`,
  `RoommatesAnySound.lean`, `RoommatesAnyConv.lean`, `RoommatesAnyEx.lean`): the
  fifty-ninth audit judged their statements. Each of the 31 public theorems holds: for
  2-coloured graphs the condition is the two-sided one; with the condition some stable
  matching is not reached; with no condition each acceptable matching that is not stable
  reaches each stable matching, by at most `card² / 4 + 2 card + 2` moves; the equivalence
  for EACH finite graph; the examples on 6 and 7 agents. By the record of its session the
  audit opened each of the 2,020 lines. The Lean kernel checks each proof; the audit's
  axiom check of the 251 constants of the five modules found the three standard axioms
  only. The audit checked by a program that each library theorem that the proofs call is
  stated for each graph (the files named "Bipartite…" have such theorems). What the
  statement says in special cases (the audit): with no stable matching both sides hold for
  an empty reason; with one stable matching it is the known theorem of Diamantoudi,
  Miyagawa and Xue with a bound. Its judgment on earlier work (40 minutes, 68 queries, 26
  texts opened; by its own list it saw only abstracts of several papers on the roommates
  problem, among them the ones on absorbing sets): no earlier result found for the
  equivalence, for the condition, and for the examples. **The supervisor adds what the
  audit did not name:** the paper of Diamantoudi, Miyagawa and Xue itself notes, with a
  marriage example of 3 men and 3 women with lists that are not complete, that not each
  stable matching is reached; that example is a case of the guarded part (a matching with
  one blocking pair only, which leads to a stable matching). The usual doubling of a
  roommates instance into a two-sided one does not give the statement (COMPUTED by the
  audit: in 7 of 400 instances the doubled instance has a fragment and the instance has
  none; the smallest has 4 agents). Clauses of the definitions (the audit took each one
  away): the fields `guards_ne` and `other_matched` of the guarded part and two clauses of
  the strict part follow from the others (for `guards_ne` the audit has a Lean proof; the
  others: 0 failures in 6,000 instances and a short argument); each other clause is needed
  (an instance for each; for the rank comparison in the two "triangle" clauses an instance
  on 8 agents). A shorter form of the guarded part (COMPUTED by the audit on 7,500
  instances, 190 with a guarded fragment; not in Lean): "there are two or more stable
  matchings, and some acceptable matching has one blocking pair only, which leads to a
  stable matching". Its own tests (programs written from `Defs.lean` and the Lean
  definitions; complete searches): all 1,296 profiles on the complete graph on 4 agents
  (150 with two or more stable matchings: the condition never holds there, and each
  reaches each); 19,348 different instances with a stable matching on 4 to 8 agents
  (18,363 not bipartite; 5,813 with two or more stable matchings; the condition holds in
  1,654: 54 with a strict fragment only, 120 with a guarded one only): the condition and
  "each reaches each" together: 0; neither: 0; the bound holds; 2,752 more with 9 and 10
  agents (946 with two or more stable matchings), also from a search that climbs towards
  counterexamples: none found; the largest least number of moves with no condition is 8
  for 9 agents and 11 for 10 agents (bounds 40 and 47); 2,500 different 2-coloured
  instances: the same answer as the two-sided condition. 7 findings, none in a proof or a
  statement: "polynomial-time" in a header with no test in Lean; "characterization" as a
  word of praise, an exclamation mark, letters of the worker's plan, a journal year that
  the worker's copy does not show (all repaired); the files needed two sets of files that
  were not public then (they are now); the redundant clauses; instances counted twice in a
  test of the worker and four broken downloads of the worker (no effect on Lean); 13 of
  the 31 public theorems are helper statements (kept; code is not changed after an audit).
  The public files are the audit's own repaired files, which the audit compiled, with one
  correction of the supervisor (the header of `RoommatesAny.lean` is written again with
  only what the supervisor read, and it names the remark and the example of the earlier
  paper). A program that removes comments found the code of each of the five files
  identical to its frozen file. A rerun of the audit's 13 programs from a copy gave the
  same output for 11 of the 13 files; the other two differ in one line each, which is the
  elapsed time. Checks of the supervisor with no model (the moves from `Defs.lean`; the
  strict and the guarded part by complete searches written from the Lean definitions;
  different instances only): 20,100 instances with a stable matching on 5 to 8 agents
  (18,719 not bipartite; 6,290 with two or more stable matchings; the condition holds in
  1,644) and 14,000 more with two or more stable matchings on 8 to 10 agents (13,682 not
  bipartite; the condition holds in 6,356): the condition and "each reaches each"
  together: 0; neither: 0; with no condition never more moves than the bound.
- `FragmentBest.lean` with its parts (`FragmentBestCore.lean`, `FragmentBestWeak.lean`,
  `FragmentBestBreak.lean`, `FragmentBestMarriage.lean`) and `FragmentGenDecide.lean`: the
  sixtieth audit judged their statements. Each of the 18 public theorems holds. By the
  record of its session the audit opened each of the 1,807 lines. The Lean kernel checks
  each proof; the audit's axiom check of the 161 constants of the six modules found the
  three standard axioms only. The definition: a move is a blocking pair that is the best
  one for at least one of its two agents; the audit compared it with the paper's sentence
  and found it the paper's notion. Its judgment on earlier work (25 minutes, 81 queries,
  17 texts opened), in three parts. "Some stable matching is reached by best moves"
  (`FragmentBestWeak.lean`): KNOWN (Ackermann, Goldberg, Mirrokni, Röglin and Vöcking,
  Theorem 4; for bipartite graphs with lists that are not complete: Cseh and Skutella,
  Theorem 4.3); proved again here. "Each reaches each by best moves exactly when there is
  no generalized fragment" (`FragmentBest.lean`): for complete lists and equal sides it is
  the form of Rudov's Theorem 1 with best blocking pairs, KNOWN; for other shapes it found
  no earlier result. The statement of `FragmentGenDecide.lean`: a short corollary of two
  public theorems. It tried to get the main statement from the public theorem for all
  blocking pairs as a black box, and from the known theorem by padding: both fail. Its own
  tests (programs written from `Defs.lean` and the Lean definitions; complete searches):
  15,686 different 2-coloured instances in 16 shapes (10,443 with two or more stable
  matchings; 6,200 with a generalized fragment; 7,602 with lists that are not complete;
  7,329 with sides of different sizes): "each reaches each" by best moves, by all blocking
  pairs, the condition and the Boolean agree in each, and some stable matching is always
  reached by best moves: 0 errors; 1,459 more instances with 9 to 11 agents (719 from a
  search that climbs towards counterexamples): 0 counterexamples; Lean evaluations on an
  instance of its own against its program: the same. Changed notions (the audit): with
  "best for the firm only" some stable matching is still reached but the equivalence
  fails; with "best for both" both fail (an instance with 3 firms and 3 workers; compare
  Proposition 4 of the paper's online appendix); for ONE pair of matchings "reached by
  best moves" and "reached by blocking pairs" can differ when a generalized fragment
  exists (an instance with 4 firms and 4 workers); on graphs that are not bipartite with a
  stable matching it found no start from which best moves reach no stable matching (12,435
  instances; computed only; not a theorem). 5 findings, none in a proof or a statement:
  the worker's header gave a count of its own tests that was 1,000 too high and counted 65
  instances twice (removed from the header); a header said that the worker extended the
  theorem of Ackermann and others to sides of different sizes and to lists that are not
  complete: both were known (repaired); names of private files in two headers (repaired);
  a stale title; no section "what is not in Lean" in the headers (added). The public files
  are the audit's own repaired files, which the audit compiled, with comment corrections
  of the supervisor (in five headers the part "what is known" is written again with only
  what the supervisor read: of Rudov's paper the sentence on best blocking pairs, the
  sentence before Theorem 1, Lemma 2 of Appendix A and Proposition 4 of the online
  appendix; Theorem 4 of Ackermann and others; Theorem 4.3 of Cseh and Skutella; page
  numbers, other venues and three papers that the supervisor did not open are removed). A
  program that removes comments found the code of each of the six files identical to its
  frozen file. A rerun of the audit's 16 programs from a copy gave the same output for 28
  of the 34 output files; of the other 6, two differ in the elapsed-time line only, three
  are the same after a list that comes in the order of a hash table is sorted (in two of
  these the generated name of two anonymous instances also carries the name of the folder
  of the copy), and one needed a second run (the supervisor's first run used `sh` for a
  `bash` script; with `bash` the output is the same). Check of the supervisor with no
  model (the moves from `Defs.lean`; a best move from the paper's sentence; the condition
  by complete searches): 20,976 different 2-coloured instances in 14 shapes (2,264 with
  two or more stable matchings; 791 with a generalized fragment): "each reaches each" by
  best moves and by all blocking pairs: the same in each instance; both the same as "no
  generalized fragment"; some stable matching is reached by best moves from each start.
- `TargetLinear.lean` and `TargetLinearCore.lean`: the sixty-first audit judged their
  statements. Each of the 10 public theorems holds: from a part of a stable matching to a
  stable matching that is reached, at most `2 card` moves, on each graph (phase 1 in at
  most `3 card / 2` moves); when each acceptable matching that is not stable reaches a
  stable matching, each does so by at most `3 card + 5` moves (`3 card + 1` on a
  2-coloured graph); and six theorems of the library with a linear bound in place of the
  quadratic one. The audit compared, by a program on the `#check` outputs, each of the 8
  pairs (old theorem, theorem of these files): the hypotheses and the conclusion are the
  same and only the bound differs. By the record of its session the audit opened each of
  the 1,711 lines (the potential argument of phase 1 line by line). The Lean kernel checks
  each proof; the audit's axiom check of the 146 constants of the two modules found the
  three standard axioms only. One theorem
  (`kReachable_linear_of_not_hasRoommatesFragment`) rests on `RoommatesAnyConv.lean`
  (public since pull request 162). Its judgment on earlier work (22 minutes, 18 queries,
  17 texts opened): no earlier linear bound on the number of moves to a GIVEN stable
  matching found (the known bounds are to SOME stable matching, or for correlated
  preferences). **Is the order right? COMPUTED by the audit, not in Lean: yes.** A family
  of 2-coloured instances on `n = 2 r + 4` agents (a cycle of length `2 r`, a cycle of
  length 4 and a bridge) has a least number of moves of exactly `3 r + 1 = (3/2) n − 5`
  for `n` from 8 to 18 (7, 10, 13, 16, 19, 22 moves), for the statement with a part of a
  stable matching and for the statement with "each reaches"; so the best constant is
  between `3/2` and `2` (and `3` for the second statement), and the worker's remark that
  the least number of moves is never above `n` is FALSE (12 moves for 10 agents on a
  bipartite instance; 13 for 12 agents on a complete instance with 6 and 6 agents); the
  remark was in a header and is removed. Its own tests (programs written from `Defs.lean`;
  complete searches): 9,000 different instances with 6 to 10 agents (5,103 not bipartite):
  458,618 pairs (part of a stable matching, reached stable matching): never more than `2
  n` moves; 13,917 stable matchings that each unstable matching reaches: never more than
  the bound; 1,323,337 pairs for stable matchings that NOT each start reaches: also never
  more than `2 n` or `3 n + 5` (that case is not a theorem of these files; computed only);
  changed statements that are false: the bounds with `n` in place of `2 n` and `3 n + 5`;
  the second statement without "each reaches"; a stable start. 6 findings, none in a proof
  or a statement: the false remark "never above `n`" and the word "optimal" in a header
  (removed); the name of a library theorem that does not exist in a header (the theorem
  that is used is `acyclic_unraveling`; repaired); two wrong attributions of bounds to
  papers (repaired: the bounds are of this library); process words and counts of the
  worker's own tests in headers (removed); a wrong line in the output of a test program of
  the worker (no effect on Lean); the import of the roommates file for one theorem. The
  public files are the audit's own repaired files, which the audit compiled, with comment
  corrections of the supervisor (in the two headers the part "what is known" is written
  again with only what the supervisor read; two papers that the supervisor did not open
  and the journal data of a third are removed). A program that removes comments found the
  code of each of the two files identical to its frozen file. A rerun of the audit's
  programs from a copy gave the same output for 22 of the 23 output files; 1 more as
  sorted lists. Check of the supervisor with no model (the moves from `Defs.lean`;
  complete searches; different instances only): 20,000 instances with two or more stable
  matchings on 6 to 10 agents (10,374 not bipartite): 995,273 pairs (part of a stable
  matching, reached stable matching): never more than `2 n` moves; 31,331 stable matchings
  that each unstable matching reaches: never more than the bound. The supervisor's random
  instances never needed more than `n` moves: the audit's family shows that random tests
  do not find the hard instances.
- `RoommatesShort.lean`: the sixty-third audit judged its statements. Each of the 17
  public theorems holds. The audit read each of the 10 new definitions against its plain
  sentence and found them the same ("exactly one blocking pair" is for the pair of agents
  in both orders; a "proper part" of a stable matching has at least one of its pairs
  missing; two of the forms of the strict part use the reachability relation again and so
  restate the question for fewer starts; `HasStrictBlockedSubmatching` does not). By the
  record of its session the audit opened each of the 1,017 lines. The Lean kernel checks
  each proof; the audit's axiom check of the 129 constants of the module found the three
  standard axioms only. Its judgment on earlier work (15 minutes, 33 queries, 8 texts
  opened): PARTLY KNOWN, twice. The phenomenon of the short form of the guarded part (a
  matching with one blocking pair only, which leads to a stable matching, so that another
  stable matching is not reached) is the example of Diamantoudi, Miyagawa and Xue; the
  audit found no earlier statement that this is the same as the guarded part, or that with
  the strict part it is the exact condition. For complete lists and equal sides, Rudov's
  Theorem 1 has the form "each almost stable matching (one blocking pair away from a
  stable matching) reaches each stable matching exactly when there is no non-trivial
  fragment": the two-sided case of the form with proper parts (and the stronger statement
  there: one missing pair is enough); the audit found no earlier form for one set of
  agents or for lists that are not complete, and no earlier form without the reachability
  relation. Its judgment on kind: these are other forms of a public theorem, no new
  equivalence between the dynamics and a condition; worth a place for the shorter
  statement (YES). Its own tests (programs written from `Defs.lean` and the Lean
  definitions; complete searches): 16,134 different instances (all 2,634 on 4 agents;
  4,000 for each of 5, 6, 7 agents; 1,500 on 8 agents; 11,508 not bipartite; 2,573 with
  two or more stable matchings; 1,522 with a guarded fragment, 1,531 with a strict one):
  each of 12 equivalences of the file: 0 errors; 57,690 tuples for the field `guards_ne`:
  it follows each time; 9 of 9 changed definitions differ on some instance (among them:
  without "two stable matchings"; "at most one blocking pair"; "some blocking pair leads
  to a stable matching"; a part that is not proper); Lean evaluations of two of the
  predicates on the four example profiles: the same as its program; the two parts are
  apart in both directions (7 instances with the first form only, 16 with the second only,
  on 6 to 8 agents). 5 findings, none in a proof or a statement: "characterization" and
  "shortest" as words of praise (repaired); two docstrings said "redundant field" where
  the field follows only inside the statement "a fragment exists" (repaired); two
  docstrings did not say that the definition uses the reachability relation (repaired);
  the header had a wrong section name and did not name Rudov's theorem (repaired); 16
  public theorems have no docstring, and no example in Lean has the second form without
  the first (kept; code is not changed after an audit). The public file is the audit's own
  repaired file, which the audit compiled, with two header lines changed by the supervisor
  after it read the header against its own copies of the two cited papers (page numbers
  that it could not check are removed; "almost stable" is given in the words of the
  paper's definition). The supervisor also checked by hand, from its copy of the example
  of the paper, that the example is a case of both short forms. A program that removes
  comments found the code identical to the frozen file. A rerun of the audit's programs
  from a copy gave the same output for 11 of the 15 output files; 1 more as a sorted list;
  the other 3 differ only in a line of elapsed time, in the order of the keys of one
  printed dictionary, and in the folder name and two time stamps of the copy. Check of the
  supervisor with no model (the moves from `Defs.lean`; the two main forms from the Lean
  definitions; the guarded and the strict part of the public condition by complete
  searches): 20,100 different instances with a stable matching on 5 to 8 agents (18,713
  not bipartite; 6,219 with two or more stable matchings): the form with one blocking pair
  holds in 1,584 and is the guarded part in each; the form with a blocked part holds in
  1,393 and is the strict part in each; "each reaches each" is "neither form holds" in
  each.
- `TargetLowerDef.lean`, `TargetLower.lean`: the sixty-second audit judged their
  statements. Each of the 16 public theorems holds. The audit read the statements against
  the plain sentence: for EACH `r ≥ 2` and EACH sequence of moves of each length from
  `mu0` to `mu`; that `mu0` is acceptable is not a clause of the two bundled statements
  and follows from the definition of a sequence of moves (two docstrings said it less
  exactly; repaired). By the record of its session the audit opened each of the 1,541
  lines. The Lean kernel checks each proof; the audit's axiom check of each constant of
  the two modules (396 and 271 constants) found the three standard axioms only. Is the
  family of the Lean files the family that was computed before? Yes (the audit: the
  instances that Lean evaluates, the program of the earlier audit and two programs of the
  worker agree for `r` = 2 to 8; the supervisor: the instances that Lean evaluates, for
  `r` = 2 to 6, have a least number of moves of 7, 10, 13, 16, 19 in a program with no
  model). Its own tests (programs written from `Defs.lean`; complete searches): least
  number of moves 7, 10, 13, 16, 19, 22, 25 for `r` = 2 to 8; the sequence of `3 r + 1`
  moves replayed step by step for `r` = 2 to 6; 8 changes of the family (a list, the
  bridge, the short cycle, the start, the target) at `r` = 3 and `r` = 4: each changes the
  value, so each part of the family is needed. Is the lower bound a short step from
  earlier results? No (the audit): the count of the pairs that the start does not have
  gives `n / 2` only; the proof needs the order in which the agents of the long cycle
  become single, and that one pair for each of them is played twice. Its judgment on
  earlier work (15 minutes, 53 queries, 15 texts opened): no earlier lower bound above `n`
  on the least number of moves to a given stable matching that is reached was found; the
  known exponential lower bounds are for random sequences. Its judgment on worth: YES.
  **Is the family the largest case? NO (COMPUTED by the supervisor, not in Lean).** The
  audit's own hill climbing (1,150 evaluations for each of 10 runs on 10 to 14 agents;
  1,276 for each of 6 runs from the family) found no instance above `(3/2) n − 5`, and
  neither did the worker's. The supervisor's hill climbing from the family found one at
  its step 550: a 2-coloured instance on 12 agents (22 edges, 1,660 matchings, 6 stable
  matchings) in which a part of a stable matching is at a least number of 14 moves from a
  stable matching (the family has 13 at 12 agents; the upper bound is 24). A second
  program, written apart, found the same value and replayed a shortest sequence of 14
  moves. So "no larger value found" by a search is weak evidence, and the constant is open
  between `3/2` and `2`. 5 findings, none in a proof or a statement: a wrong qualified
  name of a library theorem in the headers (repaired); the headers were plain comments
  with a wrong section name and without the origin of the family (repaired); two
  docstrings on acceptability (repaired); a fixed path and a wall-clock limit in two
  programs of the worker (not published); a note on the shape of the two files (no
  defect). The public files are the audit's own repaired files, which the audit compiled,
  with the block "What is known" of both headers written again by the supervisor with only
  what it read in its own copies of the papers (no journal data; one item on a paper that
  it has no copy of is removed), and one added line on the 12-agent instance. A program
  that removes comments found the code of both files identical to the frozen files. A
  rerun of the audit's programs from a copy gave the same output for each of the 19 output
  files.
- `RoommatesTestCore.lean`, `RoommatesTestPhase1.lean`, `RoommatesTest.lean`: the
  sixty-fifth audit judged their statements. Each of the 14 public theorems holds. The
  audit read each definition of the test against a plain sentence, and what the main
  theorem takes as given: ONE stable matching `μ₀`, and a set `NF` with the hypothesis
  that it is exactly the set of agents whose partner is not the same in all stable
  matchings. **The hypothesis on `NF` is needed** (the audit: an instance with a wrong set
  that gives "false" where the truth is "true", and one for the other direction). The test
  uses `μ₀` only through its set of matched agents and through the partners of the agents
  that are not in `NF`. The instance `decidableAllStableReached` does NOT use the test: it
  goes through all matchings (a docstring said less; repaired). By the record of its
  session the audit opened each of the 1,599 lines. The Lean kernel checks each proof; the
  audit's axiom check of the 256 constants of the three modules found the three standard
  axioms only. How the proof goes (the audit's reading): each pair of each stable matching
  stays in the pruned table; and from a table that the pruning leaves, a stable matching
  is built from the first and the last entries of the lists and from `μ₀` itself (the
  second phase of Irving's algorithm is not used and not needed, because `μ₀` is given).
  Is it a short step from known facts? No (the audit): the set of all pairs that are in
  some stable matching does not make the checks at one matching right (they have different
  values at two stable matchings of one instance), and the first phase alone gives no
  stable matching on a part of the agents. Its judgment on earlier work (16 minutes, 48
  queries, 13 texts opened): no earlier test for "each unstable matching reaches each
  stable matching" on one set of agents found; the parts are classical (the first phase of
  Irving's algorithm; algorithms for all pairs that are in some stable matching). Its
  judgment on worth: YES. Running time: NOT in Lean; by hand the test is a fixed number of
  nested loops over agents and pairs. Its own tests (programs written from `Defs.lean` and
  the Lean definitions; the truth by complete searches): all 2,634 instances on 4 agents,
  and 16,216 different instances with two or more stable matchings on 4 to 8 agents
  (15,924 not bipartite; "each reaches each" false in 2,239; the strict part true in
  1,896, the guarded part in 2,212): 33,039 pairs (instance, stable matching): 0 errors
  for each of 10 checks (the test against the truth, against each of the two short forms,
  its value at each stable matching, and the forms for a given matching); 9 changed
  definitions fail, each on an instance; Lean evaluations of the Booleans on the example
  profiles: the same as its program. COMPUTED by the audit: the first phase alone does not
  find all fixed pairs (81 of 521 complete instances with two or more stable matchings;
  the smallest on 6 agents). 5 findings, none in a proof or a statement: two headers said
  that the worker's data was compared with the truth on 18,216 instances, and it was on
  346 (the rest against the forms that Lean proves; repaired); the docstring of
  `decidableAllStableReached` (repaired); the headers named Irving's algorithm for the set
  `NF` too, and "Irving Phase 1" for a pruning that is in its manner (repaired); two sets
  `NF` of an example theorem are written by hand and not proved in Lean to be the sets of
  non-fixed agents (said in the header now; the audit's program finds them right); one
  clause of the guarded test is redundant when `NF` is right (kept: it guards against a
  wrong `NF`). The public files are the audit's own repaired files, which the audit
  compiled, with the citations of the headers corrected by the supervisor after it read
  the cited places in its own copies of the three papers (the property of the reduced
  lists is Corollary 1.3 of Irving's paper, not 1.1; the paper of Fleiner, Irving and
  Manlove is cited for what its introduction recalls, not for two theorem numbers that did
  not fit the claim; one date removed). A program that removes comments found the code of
  the three files identical to the frozen files. A rerun of the audit's programs from a
  copy gave the same output for each of the 13 output files. Check of the supervisor with
  no model (the Boolean written again from the Lean definitions; the truth by complete
  searches): 7,500 instances on 4 to 8 agents in 6 batches (7,033 not bipartite; 4,011
  with two or more stable matchings; "each reaches each" false in 903): 11,623 pairs
  (instance, stable matching): 0 differences, and the Boolean never differs between two
  stable matchings of one instance.
- `TargetLowerMoreDef.lean`, `TargetLowerMore.lean`: the sixty-sixth audit judged their
  statements. Each of the 20 public theorems holds: for EACH `r ≥ 2` and EACH sequence of
  moves from `mu0` to `mu`. By the record of its session the audit opened each of the
  1,900 lines. The Lean kernel checks each proof; the audit's axiom check of the 1,082
  constants of the two modules found the three standard axioms only. Is the family of the
  Lean files the one of the computations? Yes (the audit: least number of moves 14, 17,
  20, 23, 26, 29, 32 for `r` = 2 to 8 on the instances that Lean evaluates, and the
  sequence of `3 r + 8` moves replayed for `r` = 2 to 6; the supervisor: 14, 17, 20, 23,
  26 for `r` = 2 to 6 in a program with no model). Changed instances at `r` = 3 (a rank,
  each bridge, a cycle, the start): the value changes or the target is not reached, so
  each part is needed. **What this is worth, in the audit's words: one move more than the
  family of `TargetLower.lean`, at the same slope 3/2, for `n ≥ 12`; about 790 of the
  1,900 lines are declarations with the same names as in the earlier family (index lemmas,
  the transport to `Fin`); the part of the proof that is not in the earlier family (two
  bridges, a second place where a pair must be played again) is about 550 lines.** Its
  judgment on earlier work (16 minutes, 65 queries, 14 texts opened): no earlier lower
  bound above `n` found. Its judgment on worth: YES, with that limit. **The upper bound
  `(3/2) n − 4` is NOT proved.** The worker's argument by hand is a SKETCH WITH GAPS (the
  audit names the first gap: a count for one step of the public proof of `2 n` that is
  asserted and not derived; and: the argument for starts with two or more pairs missing
  uses a matching that is not stable; one of the worker's programs BUILDS a sequence of 18
  moves where the bound is 17, for a start with two pairs missing: that is the length of a
  built sequence, not a least number of moves). Searches for an instance above `(3/2) n −
  4`: the audit: 20,000 steps of hill climbing for each of 12 and 14 agents, 2-coloured
  and not (largest values 14 and 17); complete searches with each degree at most 3: 1,490
  profiles on 4 agents and 3,820 on 5 agents (largest value 2), 130,024 on 6 agents
  (largest value 4); the supervisor: 2,500 steps from the 12-agent instance of this family
  (2,355 different instances, largest value 14). None found; a search that finds nothing
  is weak evidence (see the note on `TargetLower.lean`). 6 findings, none in a proof or a
  statement: "matching upper bound" for a bound that is not proved (repaired); a wrong
  qualified name of a library theorem (repaired); headers without the origin of the family
  and with a wrong list of what is not in Lean (repaired); the hand argument (above); the
  repeated declarations (kept: code is not changed after an audit); fixed paths in two
  programs of the worker (not published). The public files are the audit's own repaired
  files, which the audit compiled, with two changes by the supervisor in the headers: the
  bullets on papers are those of the public `TargetLower.lean` (what the supervisor read;
  no journal data), and the line on the largest values says less. A program that removes
  comments found the code of both files identical to the frozen files. A rerun of the
  audit's programs from a copy gave the same output for 29 of the 31 output files; one
  more differs in elapsed times only; the last one is the output of the audit's own script
  that runs each of its programs once more, which the supervisor did not run.
- `BestPairsSeparation.lean`: the sixty-eighth audit judged its statements. Each of the 8
  public theorems holds and says what is claimed: the graph of the first example is the
  complete bipartite graph between two sets of 4 agents; `lam` is acceptable; `mu` is
  stable; `mu` is reached from `lam` by blocking pairs and not by best blocking pairs
  ("best" for one of the two agents, the public definition); and after EACH best move from
  `lam`, `mu` is not reached even by all moves. That `lam` is not stable is not a clause
  of the statements and follows. By the record of its session the audit opened each of the
  403 lines. The Lean kernel checks each proof ("not reached" is proved with a set of
  matchings that no move leaves); the audit's axiom check of the 86 constants of the
  module found the three standard axioms only. The file imports one public module; no
  public theorem and no public definition has a private name in its type (the two graphs
  and the two profiles are written with private helper functions, and the two instances of
  decidability have generated names, as in other public files; the two `exists_…`
  statements name no definition of the file). Its judgment on earlier work (10 minutes, 33
  queries, 11 texts opened, after the 94 queries of an earlier check of the same
  question): no earlier example found of a stable matching that is reached by blocking
  pairs and not by best blocking pairs from a given matching; the known theorems are about
  ALL starts and ALL stable matchings at once, or about best responses of one side from
  the empty matching. Its judgment on worth: YES. **Is 8 the least number of agents?
  COMPUTED, not in Lean:** complete searches (a program in C of an earlier check, run
  again by this audit and by the supervisor) found no example with two sides and at most 7
  agents (71 connected bipartite graphs, 20,582,213 profiles; with the symmetry of the
  larger side used for 3 + 4 agents) and none on one set of at most 5 agents (30 connected
  graphs, 8,552,513 profiles). For one set of 6 or 7 agents no complete search was made.
  The supervisor's own complete searches with another program: all 134,986 two-sided
  instances with at most 3 + 3 agents and all 2,634 instances on one set of at most 4
  agents: no example. Its own tests (programs written from `Defs.lean` and the public
  definition of best blocking pairs): the two instances as Lean evaluates them, each
  clause; 8 changed cases (a rank swapped so that `mu` IS reached by best moves; "best for
  both agents"; other starts and targets): each behaves as it should. 4 findings, none in
  a proof or a statement: the word "characterization" in the header (repaired); the header
  counted 74 bipartite graphs where 71 are different as graphs and 74 with the two sides
  named (repaired; no graph was missed); the two notes above (generated instance names;
  `lam` not stable). The public file is the audit's own repaired file, which the audit
  compiled, byte for byte. A program that removes comments found the code identical to the
  frozen file. A rerun of the audit's programs from a copy gave the same output for 10 of
  the 16 output files; 2 more as sorted lists; the other 4 differ in a line of elapsed
  time (and one in the folder name of the copy). Check of the supervisor with no model, on
  the instances that Lean evaluates: two sides: 4 + 4 agents, each list complete, 209
  matchings, 3 stable matchings, `mu` at a least number of 5 moves, 9 matchings reached by
  best moves; one set: 9 edges, a triangle, 48 matchings, 2 stable matchings, 6 moves, 3
  matchings; in both, each matching reaches SOME stable matching by best moves.
- `TargetUpperDecomp.lean`, `TargetUpperMoves.lean`, `TargetUpper.lean`: the sixty-ninth
  audit judged their statements. Each of the 28 public theorems holds. **The three end
  statements have the same hypotheses, word for word, as the public
  `kReachable_linear_of_submatching_kStable` (the audit printed both with each implicit
  argument and each full name: the same universe, the same instance arguments, the public
  `IsSubmatching`, `KReachable`, `IsKDynamics`, `IsKStable`); no `variable` line adds a
  hypothesis; the audit wrote the statements again in its own words and proved them by
  `exact`.** By the record of its session the audit opened each of the 4,658 lines. The
  Lean kernel checks each proof; the audit's axiom check of the 594 theorem constants of
  the three modules found the three standard axioms only. How the proof goes (the audit's
  reading): the agents on which `μ₁` and `μ` differ fall into cycles on which the two
  matchings alternate; the cycles and the pairs that stay hang on a forest that starts at
  the missing pairs; each tree with `2 L` agents is done in at most `3 L − 4` moves (a
  cycle with one open pair is unwound pair by pair); the pairs that only have to come back
  cost one move each. The sixty-sixth audit had judged a HAND argument for this bound a
  sketch with gaps (graphs that are not bipartite; the direction of the edges of the
  forest; that each move is a legal move; the count on chains of cycles; starts with two
  or more pairs missing): this audit finds each of these gaps CLOSED in the Lean proof.
  Its judgment on earlier work (22 minutes, 16 queries, 7 texts opened, after the searches
  of three earlier audits): no earlier linear upper bound on the least number of moves to
  a GIVEN stable matching found; the known bounds are to SOME stable matching (`m n`,
  `O(n²)`, `2 n m` best responses) or for random sequences. Its judgment on worth: YES.
  **A test of the MODEL** (a theorem that the kernel checks needs no test; an instance
  above the bound would mean that a definition is not what it should be): the audit:
  complete searches (a program in C; starts with one, two and three pairs missing; `μ₁ =
  μ` too): all 1,503 profiles on the 11 graphs with 4 agents: largest value 2 = the bound;
  all 34 graphs with 5 agents (486,861 profiles up to symmetry): largest value 2 (bound
  3); the 62 graphs with 6 agents and each degree at most 3 (56,086 profiles): largest
  value 4 (bound 5); 5,000 different random instances with 6 to 10 agents (69,456 triples
  of a start, a stable matching and a target): 0 above the bound. The supervisor, with a
  program of its own: all 2,634 instances on 4 agents (largest value 2), and 32,000,
  32,000, 20,000 and 8,000 different random instances on 5, 6, 7 and 8 agents (largest
  values 2, 4, 4, 7): 0 above the bound. **With the public family of
  `TargetLowerMore.lean`: for each even `n ≥ 12` the largest least number of moves is
  `(3/2) n − 4`** (no instance needs more: these files; one instance needs that many: that
  file; the audit: RIGHT; the supervisor wrote the two parts as Lean statements of its own
  and they compile with the standard axioms). What these files do NOT decide: odd `n` (the
  proof gives one less than the stated bound there, by a hand argument on parity, not in
  Lean); `n` = 6, 8, 10, where the largest value found is one below the bound; starts that
  are not a part of a stable matching. 5 findings, all notes, none in a proof or a
  statement: headers without the earlier bounds of the literature and without the open
  cases (repaired); two docstrings with a loose "exact" (repaired); two public helper
  theorems that only their own file uses (kept: code is not changed after an audit); the
  parity remark above; two line numbers. The public files are the audit's own repaired
  files, which the audit compiled, with three changes by the supervisor in the header of
  `TargetUpper.lean` after it read each cited place in its own copies of the papers (two
  bounds cited by the titles of the papers that it has; the line on Rudov's theorem in
  plain words; one word). A program that removes comments found the code of the three
  files identical to the frozen files. A rerun of the audit's programs from a copy gave
  the same output for 20 of the 21 output files; the other 1: the output of the audit's
  own rerun driver, which starts the other programs again; each of those programs was
  rerun here by itself.
- `TargetExact.lean`: the seventieth audit judged its statements. Each of the 8 public
  theorems holds, and the definition `leastMoves` says what its name says (the least
  length of a sequence of moves from `μ₀` to `μ`; it is 0 when there is no sequence, and
  each theorem that uses it has a hypothesis or a construction that gives a sequence).
  **The two parts of each end statement speak of the same number: the first part holds for
  each type of agents with that number of agents, each graph and each strict profile, with
  no hypothesis on colours; the second part gives one 2-coloured instance on `Fin n`.**
  The audit printed the 8 statements with their universes and full names: only public
  definitions (`IsKStable`, `IsKDynamics`, `KReachable`, `IsSubmatching`). Its axiom check
  of the 73 constants of the module found the three standard axioms only. By the record of
  its session the audit opened each of the 292 lines. What the proofs are: for `n ≥ 12`
  each is an application of the public upper bound (`TargetUpper.lean`) and of the public
  family (`TargetLowerMore.lean`, moved to `Fin n` by a bijection); the instance on 4
  agents is checked by `decide` and a short argument. The audit took the proofs of those
  two files as given (they have audits of their own). Tests of the audit: the 4-agent
  instance and the 12-agent instance of the family, printed by Lean and checked by a
  program that does not use Lean: least number of moves 2 and 14, as stated; 4 of 4
  deliberate errors detected for each. A complete search of all 2,634 profiles on the 64
  graphs with 4 agents (2,506 with a stable matching; 11,617 triples of a start that is a
  part of a stable matching, that stable matching and a target): largest value 2. **In the
  same search, with ANY acceptable start in place of a part of a stable matching, 3 moves
  are needed in 216 cases: the hypothesis on the start is needed for the value 2 at 4
  agents.** The supervisor: its own Lean statements of the two parts, written before this
  file existed, compile with the standard axioms; its own program found the largest value
  2 on all 2,634 profiles with 4 agents. The audit's judgment on earlier work (12 minutes
  of search, 35 entries of queries, 22 texts, after the searches of the audits of the two
  halves): no earlier statement of this value found. Its judgment on worth: YES. Of the 8
  public theorems the audit calls 5 the content (the property of `leastMoves`; the upper
  part; the lower part; the statement with `leastMoves`; 4 agents) and 3 restatements for
  convenience. 2 findings, none in a proof or a statement: one wording rule on how the
  upper-bound file is named in the header; loose words in the header and in two docstrings
  (both repaired). The public file is the audit's own repaired file, which the audit
  compiled; a program that removes comments found its code identical to the frozen file. A
  rerun of the audit's programs from a copy gave the same output for each of the 14 output
  files.
- `TargetUpperMatchedCore.lean`, `TargetUpperMatched.lean`, `TargetExactAll.lean`: the
  seventy-first audit judged their statements. Each of the 10 public theorems holds.
  **`exact_worst_case_all` says what is claimed: the first part is for each type with `n`
  agents, each graph and each strict profile, with no hypothesis on colours; the second
  part gives one 2-coloured instance on `Fin n`; both parts speak of the same number
  `exactBound n`; the definitions are the public ones (`IsKStable`, `IsSubmatching`,
  `KReachable`, `IsKDynamics`, `leastMoves`); no hidden hypothesis.** `exactBound` is the
  function of its docstring; for `n ≥ 4` no subtraction is cut off at 0 (below 4 it is,
  and the theorem asks for `4 ≤ n`). The audit wrote the end statement again with a
  function of its own and proved it from the judged theorem. By the record of its session
  the audit opened each of the 2,777 lines. The Lean kernel checks each proof; the audit's
  axiom check of the 369 theorem constants of the three modules found the three standard
  axioms only. **The copy.** 1,148 of the 1,306 lines of `TargetUpperMatchedCore.lean`
  that are not blank, and 255 of the 427 of `TargetUpperMatched.lean`, are lines of the
  public `TargetUpper.lean` (the audit's count and the supervisor's own count on the
  judged files; 1,403 lines in all). The reason: the tree lemmas of `TargetUpper.lean` are
  private, and one of them needed a stronger conclusion. **The audit's recommendation was:
  change `TargetUpper.lean` first (about 140 lines, each public statement kept) and
  publish no copy. The files are published with the copy; that change is not done.** The
  audit's judgment on a later change: the statements of `TargetUpperMatched.lean` and
  `TargetExactAll.lean` can stay as they are; `TargetUpperMatchedCore.lean` with
  `compEntry1`, `compEntry2` and `proc_root_matched` would go. The part that is not a copy
  (1,232 lines by the audit's count): the stronger count for trees with 3 to 5 pairs, the
  count with the matched agents and its parity, the agent with no neighbour, the lift to
  `Fin (n + 1)`, the 6-agent instance; the audit: not a short corollary of the public
  files. It read the case analysis for 6 to 11 agents against the worker's argument by
  hand: each case is in the Lean proof. **Tests of the MODEL** (a theorem that the kernel
  checks needs no test; an instance above the value would mean that a definition is not
  what it should be). The audit: the 6-agent instance printed by Lean: least number of
  moves 4; one more agent with no neighbour on 400 different random instances with 4 to 7
  agents (5,639 pairs of a start and a target): the least number of moves is the same in
  each; 20 of 20 deliberate errors detected; complete searches: all graphs with 2, 3 and 4
  agents (largest values 1, 1, 2); 24,000 different instances with 6 to 11 agents by
  random and climbing searches (18,597 not bipartite): largest values 4, 4, 7, 6, 10, 10;
  0 above `3 ⌊n/2⌋ − 5`. The supervisor: the claim written again in Lean with a function
  of its own, proved from the judged theorem (standard axioms); the 6-agent instance with
  its own move functions: 4 moves; climbing searches on any graph, 12 runs, 161,921
  different instances with 6 to 11 agents: largest values 4, 4, 7, 7, 10, 8; 0 above.
  **Complete lists (COMPUTED by the supervisor, not in Lean, not a proof):** climbing
  searches over complete strict lists, on the complete graph and on the complete bipartite
  graph with equal sides: largest values found 2, 4, 7, 10 at 4, 6, 8, 10 agents, the same
  as `exactBound`; at 12 agents with two sides a short search found 12 (`exactBound 12 =
  14`). The audit's judgment on earlier work (10 minutes, 11 queries, 4 texts opened,
  after the searches of the audits of `TargetUpper.lean` and `TargetExact.lean`): no
  earlier statement of these values found. Its judgment on worth: YES. 6 findings, none in
  a proof or a statement: a docstring that said "distinct target" where the statement has
  no such part (repaired); headers with wrong line ranges for the copy and without its
  size (repaired); "complete lists" named as not in Lean without the remark that the upper
  bounds hold for them (repaired); the copy (above); two docstrings at the wrong
  declaration (repaired); the title and the values of `exactBound` below 4 (repaired). The
  public files are the audit's own repaired files, which the audit compiled, with one
  change by the supervisor: the first item of "What is known" in `TargetExactAll.lean`
  named two papers that the supervisor has not read; it now names the two that it read. A
  program that removes comments found the code of the three files identical to the judged
  files. A rerun of the audit's programs from a copy gave the same output for 14 of the 17
  output files; 2 differ only in the measured seconds of compiles; 1 is the output of the
  audit's own rerun driver, whose programs were rerun one by one.
- The proof search and the formalization were done with AI agents (Factory Droid sessions;
  Claude Code as the supervisor).
