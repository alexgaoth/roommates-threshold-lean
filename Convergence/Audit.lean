import Convergence

/-! Axiom audit for the convergence library. Expected output for each theorem: `propext`,
`Classical.choice`, `Quot.sound` (or a subset). `sorryAx` must not appear.
Run: `lake env lean Convergence/Audit.lean`. -/

-- `Convergence/Defs.lean`
#print axioms Roommates.Convergence.blockingMoveFun_involutive
#print axioms Roommates.Convergence.blockingMove_apply_other
#print axioms Roommates.Convergence.blockingMove_isAcceptable
#print axioms Roommates.Convergence.VecKBlockingStep.isAcceptable_right
#print axioms Roommates.Convergence.VecKBlockingStep.ne
#print axioms Roommates.Convergence.VecKBlockingStep.mono
#print axioms Roommates.Convergence.isKBlockingPair_iff_vec
#print axioms Roommates.Convergence.isKStable_iff_vec
#print axioms Roommates.Convergence.kBlockingStep_iff_vec
#print axioms Roommates.Convergence.KBlockingStep.isAcceptable_right
#print axioms Roommates.Convergence.KBlockingStep.ne
#print axioms Roommates.Convergence.KBlockingStep.mono
#print axioms Roommates.Convergence.kReachable_iff_vec
#print axioms Roommates.Convergence.isKDynamics_iff_vec
#print axioms Roommates.Convergence.strongConverges_iff_vec
#print axioms Roommates.Convergence.strongConvergesFromEmpty_iff_vec
#print axioms Roommates.Convergence.weakConverges_iff_vec
#print axioms Roommates.Convergence.weakConvergesFromEmpty_iff_vec
#print axioms Roommates.Convergence.strongConvergesIn_iff_vec
#print axioms Roommates.Convergence.VecStrongConverges.toFromEmpty
#print axioms Roommates.Convergence.StrongConverges.toFromEmpty
#print axioms Roommates.Convergence.VecStrongConverges.mono
#print axioms Roommates.Convergence.StrongConverges.mono
#print axioms Roommates.Convergence.exists_vecKStable_of_acc
#print axioms Roommates.Convergence.VecStrongConverges.toWeak
#print axioms Roommates.Convergence.StrongConverges.toWeak
#print axioms Roommates.Convergence.VecWeakConverges.toFromEmpty
#print axioms Roommates.Convergence.WeakConverges.toFromEmpty
#print axioms Roommates.Convergence.VecStrongConvergesFromEmpty.toWeakFromEmpty
#print axioms Roommates.Convergence.StrongConvergesFromEmpty.toWeakFromEmpty
#print axioms Roommates.Convergence.VecWeakConvergesFromEmpty.toExistsStable
#print axioms Roommates.Convergence.WeakConvergesFromEmpty.toExistsStable
#print axioms Roommates.Convergence.vecStrongConverges_iff_no_cycle
#print axioms Roommates.Convergence.strongConverges_iff_no_cycle
#print axioms Roommates.Convergence.vecStrongConvergesFromEmpty_iff_no_cycle
#print axioms Roommates.Convergence.strongConvergesFromEmpty_iff_no_cycle
#print axioms Roommates.Convergence.VecStrongConvergesIn.toStrongConverges
#print axioms Roommates.Convergence.StrongConvergesIn.toStrongConverges

-- `Convergence/StrongChar.lean`
#print axioms Roommates.Convergence.StrongChar.isAcceptable_singleEdgeMatching
#print axioms Roommates.Convergence.StrongChar.blockingMove_emptyMatching
#print axioms Roommates.Convergence.StrongChar.blockingMove_singleEdgeMatching
#print axioms Roommates.Convergence.StrongChar.not_acc_of_cycle
#print axioms Roommates.Convergence.StrongChar.exists_not_vecStrongConvergesFromEmpty_of_highDeg_cycle
#print axioms Roommates.Convergence.StrongChar.exists_not_strongConvergesFromEmpty_of_highDeg_cycle
#print axioms Roommates.Convergence.StrongChar.wellFounded_of_no_cycle
#print axioms Roommates.Convergence.StrongChar.not_isAcyclic_of_fin_cycle
#print axioms Roommates.Convergence.StrongChar.wf_hiEdgeRel
#print axioms Roommates.Convergence.StrongChar.edgeWeight_nonactive
#print axioms Roommates.Convergence.StrongChar.edgeWeight_step_gt
#print axioms Roommates.Convergence.StrongChar.potential2_lt_of_step
#print axioms Roommates.Convergence.StrongChar.vecStrongConverges_of_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.strongConverges_of_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.exists_fin_cycle_of_not_isAcyclic
#print axioms Roommates.Convergence.StrongChar.vecStrongConvBound_iff_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.vecStrongEmptyConvBound_iff_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.vecStrongConvBound_iff_vecStrongEmptyConvBound
#print axioms Roommates.Convergence.StrongChar.strongConvBound_iff_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.strongEmptyConvBound_iff_highDeg_acyclic
#print axioms Roommates.Convergence.StrongChar.strongConvBound_iff_strongEmptyConvBound
#print axioms Roommates.Convergence.StrongChar.strongConvBound_one_iff_isAcyclic
#print axioms Roommates.Convergence.StrongChar.exists_strongConvBound
#print axioms Roommates.Convergence.StrongChar.exists_strongEmptyConvBound
#print axioms Roommates.Convergence.StrongChar.strongEmptyConvergenceThreshold_eq_strongConvergenceThreshold
#print axioms Roommates.Convergence.StrongChar.strongConvergenceThreshold_eq_one_iff_isAcyclic
#print axioms Roommates.Convergence.StrongChar.strongConvergenceThreshold_top

-- `Convergence/ForestLength.lean`
#print axioms Roommates.Convergence.ForestLength.exists_dynamics_path_eq_sq_div_four
#print axioms Roommates.Convergence.ForestLength.strongConvergesIn_of_isAcyclic_bipartition
#print axioms Roommates.Convergence.ForestLength.strongConvergesIn_of_isAcyclic

-- `Convergence/BipartiteWeak.lean`
#print axioms Roommates.Convergence.BipartiteWeak.weakConverges_of_two_coloring
#print axioms Roommates.Convergence.BipartiteWeak.weakConverges_of_isBipartite
#print axioms Roommates.Convergence.BipartiteWeak.weakConvergesFromEmpty_of_isBipartite

-- `Convergence/NonMonotone.lean`
#print axioms Roommates.Convergence.NonMonotone.weakConverges_p6_one
#print axioms Roommates.Convergence.NonMonotone.not_weakConverges_p6_two
#print axioms Roommates.Convergence.NonMonotone.weakConverges_p6_three
#print axioms Roommates.Convergence.NonMonotone.exists_nonmonotone_weakConverges
#print axioms Roommates.Convergence.NonMonotone.weakConvergesFromEmpty_p8_one
#print axioms Roommates.Convergence.NonMonotone.weakConvergesFromEmpty_p8_two
#print axioms Roommates.Convergence.NonMonotone.not_weakConvergesFromEmpty_p8_three
#print axioms Roommates.Convergence.NonMonotone.exists_kStable_p8_three
#print axioms Roommates.Convergence.NonMonotone.weakConvergesFromEmpty_p8_four
#print axioms Roommates.Convergence.NonMonotone.exists_nonmonotone_weakConvergesFromEmpty

-- `Convergence/WeakThresholds.lean`
#print axioms Roommates.Convergence.WeakThresholds.exists_weakConvBound
#print axioms Roommates.Convergence.WeakThresholds.exists_weakEmptyConvBound
#print axioms Roommates.Convergence.WeakThresholds.weakEmptyConvergenceThreshold_le_weak
#print axioms Roommates.Convergence.WeakThresholds.weakConvergenceThreshold_le_strong
#print axioms Roommates.Convergence.WeakThresholds.reachable_from_empty_active
#print axioms Roommates.Convergence.WeakThresholds.oddCycle_no_one_stable
#print axioms Roommates.Convergence.WeakThresholds.cycle_strongConvBound_two
#print axioms Roommates.Convergence.WeakThresholds.oddCycle_all_thresholds_eq_two
#print axioms Roommates.Convergence.WeakThresholds.evenCycle_all_thresholds
#print axioms Roommates.Convergence.WeakThresholds.graphThreshold_le_weakEmptyConvergenceThreshold
#print axioms Roommates.Convergence.WeakThresholds.weakEmptyConvergenceThreshold_top
#print axioms Roommates.Convergence.WeakThresholds.weakConvergenceThreshold_top
#print axioms Roommates.Convergence.WeakThresholds.graphThreshold_lt_weakEmptyConvergenceThreshold_top
