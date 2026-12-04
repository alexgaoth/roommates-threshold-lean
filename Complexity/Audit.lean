import Complexity

/-! Axiom audit for the complexity reductions. Expected output for each theorem: `propext`,
`Classical.choice`, `Quot.sound` (or a subset). `sorryAx` must not appear.
Run: `lake env lean Complexity/Audit.lean`. -/

-- Complete lists and incomplete lists (`Complexity/NPComplete.lean`).
#check @Roommates.Complexity.card_V_eq
#check @Roommates.Complexity.card_V_le
#check @Roommates.Complexity.exists_isKStable_incomplete_iff
#check @Roommates.Complexity.exists_isKStable_complete_iff
#check @Roommates.Complexity.exists_isKStable_completeProfile_iff
#check @Roommates.Complexity.exists_is2Stable_incomplete_iff
#check @Roommates.Complexity.exists_is2Stable_completeProfile_iff

#print axioms Roommates.Complexity.card_V_eq
#print axioms Roommates.Complexity.card_V_le
#print axioms Roommates.Complexity.exists_isKStable_incomplete_iff
#print axioms Roommates.Complexity.exists_isKStable_complete_iff
#print axioms Roommates.Complexity.exists_isKStable_completeProfile_iff
#print axioms Roommates.Complexity.exists_is2Stable_incomplete_iff
#print axioms Roommates.Complexity.exists_is2Stable_completeProfile_iff

-- Incomplete lists with bounded degree (`Complexity/NPCompleteBounded.lean`).
#check @Roommates.Complexity.Bounded.card_VBdd_eq
#check @Roommates.Complexity.Bounded.graphBdd_degree_le
#check @Roommates.Complexity.Bounded.graphBdd_degree_le_eight
#check @Roommates.Complexity.Bounded.exists_isKStable_bounded_iff
#check @Roommates.Complexity.Bounded.exists_is2Stable_bounded_iff

#print axioms Roommates.Complexity.Bounded.card_VBdd_eq
#print axioms Roommates.Complexity.Bounded.graphBdd_degree_le
#print axioms Roommates.Complexity.Bounded.graphBdd_degree_le_eight
#print axioms Roommates.Complexity.Bounded.exists_isKStable_bounded_iff
#print axioms Roommates.Complexity.Bounded.exists_is2Stable_bounded_iff

-- Maximum degree `2k` (`Complexity/DegreeBoundary.lean`).
#check @Roommates.Complexity.DegreeBoundary.degree_dichotomy_below
#check @Roommates.Complexity.DegreeBoundary.exists_isKStable_deg2k_iff
#check @Roommates.Complexity.DegreeBoundary.deg2kGraph_degree_le
#check @Roommates.Complexity.DegreeBoundary.card_VDeg2k_le
#check @Roommates.Complexity.DegreeBoundary.exists_is2Stable_deg4_iff
#check @Roommates.Complexity.DegreeBoundary.deg4Graph_degree_le

#print axioms Roommates.Complexity.DegreeBoundary.degree_dichotomy_below
#print axioms Roommates.Complexity.DegreeBoundary.exists_isKStable_deg2k_iff
#print axioms Roommates.Complexity.DegreeBoundary.deg2kGraph_degree_le
#print axioms Roommates.Complexity.DegreeBoundary.card_VDeg2k_le
#print axioms Roommates.Complexity.DegreeBoundary.exists_is2Stable_deg4_iff
#print axioms Roommates.Complexity.DegreeBoundary.deg4Graph_degree_le

-- Complete lists: the gap and `k` linear in `N` (`Complexity/Inapprox.lean`).
#check @Roommates.Complexity.Inapprox.inapprox_gap
#check @Roommates.Complexity.Inapprox.exists_isKStable_inapproxProfile_iff_sat
#check @Roommates.Complexity.Inapprox.linear_threshold_iff
#check @Roommates.Complexity.Inapprox.inapprox_ratio_gap
#check @Roommates.Complexity.Inapprox.always_yes_at_half
#check @Roommates.Complexity.Inapprox.sat_imp_is2Stable_inapprox
#check @Roommates.Complexity.Inapprox.isGStable_inapprox_imp_sat

#print axioms Roommates.Complexity.Inapprox.inapprox_gap
#print axioms Roommates.Complexity.Inapprox.exists_isKStable_inapproxProfile_iff_sat
#print axioms Roommates.Complexity.Inapprox.linear_threshold_iff
#print axioms Roommates.Complexity.Inapprox.inapprox_ratio_gap
#print axioms Roommates.Complexity.Inapprox.always_yes_at_half
#print axioms Roommates.Complexity.Inapprox.sat_imp_is2Stable_inapprox
#print axioms Roommates.Complexity.Inapprox.isGStable_inapprox_imp_sat

-- Triangle-free, 3-colourable graphs at maximum degree `2k` (`Complexity/DegreeRestrictions.lean`).
#check @Roommates.Complexity.DegreeRestrictions.exists_isKStable_triFree_iff
#check @Roommates.Complexity.DegreeRestrictions.triFreeGraph_degree_le
#check @Roommates.Complexity.DegreeRestrictions.triFreeGraph_triangle_free
#check @Roommates.Complexity.DegreeRestrictions.triFreeGraph_three_colorable
#check @Roommates.Complexity.DegreeRestrictions.card_VTriFree_le
#check @Roommates.Complexity.DegreeRestrictions.exists_isKStable_of_bipartite
#check @Roommates.Complexity.DegreeRestrictions.exists_isKStable_of_maxDeg_bipartite

#print axioms Roommates.Complexity.DegreeRestrictions.exists_isKStable_triFree_iff
#print axioms Roommates.Complexity.DegreeRestrictions.triFreeGraph_degree_le
#print axioms Roommates.Complexity.DegreeRestrictions.triFreeGraph_triangle_free
#print axioms Roommates.Complexity.DegreeRestrictions.triFreeGraph_three_colorable
#print axioms Roommates.Complexity.DegreeRestrictions.card_VTriFree_le
#print axioms Roommates.Complexity.DegreeRestrictions.exists_isKStable_of_bipartite
#print axioms Roommates.Complexity.DegreeRestrictions.exists_isKStable_of_maxDeg_bipartite

-- The gap on these graphs (`Complexity/DegreeGap.lean`).
#check @Roommates.Complexity.DegreeGap.sat_imp_exists_is2Stable_deg2kGap
#check @Roommates.Complexity.DegreeGap.exists_isKStable_deg2kGap_iff
#check @Roommates.Complexity.DegreeGap.deg2k_always_k_add_one
#check @Roommates.Complexity.DegreeGap.deg2k_inapprox_gap
#check @Roommates.Complexity.DegreeGap.deg2k_unsat_exact_ceiling

#print axioms Roommates.Complexity.DegreeGap.sat_imp_exists_is2Stable_deg2kGap
#print axioms Roommates.Complexity.DegreeGap.exists_isKStable_deg2kGap_iff
#print axioms Roommates.Complexity.DegreeGap.deg2k_always_k_add_one
#print axioms Roommates.Complexity.DegreeGap.deg2k_inapprox_gap
#print axioms Roommates.Complexity.DegreeGap.deg2k_unsat_exact_ceiling

-- A window below `(N - 1) / 2` for complete lists, a corollary (`Complexity/CompleteWindow.lean`).
#check @Roommates.Complexity.CompleteWindow.exists_isKStable_sublinear_window_iff
#check @Roommates.Complexity.CompleteWindow.sublinear_window_gap
#check @Roommates.Complexity.CompleteWindow.exists_isKStable_of_mutualTopK_cover
#check @Roommates.Complexity.CompleteWindow.exists_isKStable_of_bottomAvoid
#check @Roommates.Complexity.CompleteWindow.padBank_card_ge_two_mul

#print axioms Roommates.Complexity.CompleteWindow.exists_isKStable_sublinear_window_iff
#print axioms Roommates.Complexity.CompleteWindow.sublinear_window_gap
#print axioms Roommates.Complexity.CompleteWindow.exists_isKStable_of_mutualTopK_cover
#print axioms Roommates.Complexity.CompleteWindow.exists_isKStable_of_bottomAvoid
#print axioms Roommates.Complexity.CompleteWindow.padBank_card_ge_two_mul

-- The gap on the instance of `DegreeBoundary.lean` (`Complexity/DegreeBoundaryGap.lean`).
#check @Roommates.Complexity.DegreeBoundaryGap.sat_imp_exists_is2Stable_deg2k
#check @Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_always_k_add_one
#check @Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_inapprox_gap
#check @Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_unsat_exact_ceiling
#check @Roommates.Complexity.DegreeBoundaryGap.exists_isKStable_deg2k_range_iff

#print axioms Roommates.Complexity.DegreeBoundaryGap.sat_imp_exists_is2Stable_deg2k
#print axioms Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_always_k_add_one
#print axioms Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_inapprox_gap
#print axioms Roommates.Complexity.DegreeBoundaryGap.deg2k_boundary_unsat_exact_ceiling
#print axioms Roommates.Complexity.DegreeBoundaryGap.exists_isKStable_deg2k_range_iff

-- A core for a small vertex cover (`Complexity/Parameterized.lean`).
#check @Roommates.Complexity.Parameterized.vc_always_yes_of_le_k
#check @Roommates.Complexity.Parameterized.vcCore_disjoint_S
#check @Roommates.Complexity.Parameterized.card_vcCore_le
#check @Roommates.Complexity.Parameterized.exists_isKStable_iff_vcCore
#check @Roommates.Complexity.Parameterized.padBank_sum_deg_ge

#print axioms Roommates.Complexity.Parameterized.vc_always_yes_of_le_k
#print axioms Roommates.Complexity.Parameterized.vcCore_disjoint_S
#print axioms Roommates.Complexity.Parameterized.card_vcCore_le
#print axioms Roommates.Complexity.Parameterized.exists_isKStable_iff_vcCore
#print axioms Roommates.Complexity.Parameterized.padBank_sum_deg_ge

-- Complete lists at a fixed distance below the threshold (`Complexity/FixedWindow.lean`).
#check @Roommates.Complexity.FixedWindow.exists_isKStable_of_large_uncovered
#check @Roommates.Complexity.FixedWindow.exists_isKStable_of_empty_mutualTopK
#check @Roommates.Complexity.FixedWindow.no_instance_mutualTopK_sandwich
#check @Roommates.Complexity.FixedWindow.mutualTopK_excess_lower_bound
#check @Roommates.Complexity.FixedWindow.exists_no_isKStable_empty_Gk_seven

#print axioms Roommates.Complexity.FixedWindow.card_filter_rank_le
#print axioms Roommates.Complexity.FixedWindow.card_filter_rank_Icc
#print axioms Roommates.Complexity.FixedWindow.card_filter_rank_gt_ne
#print axioms Roommates.Complexity.FixedWindow.exists_perfect_matching_of_dirac
#print axioms Roommates.Complexity.FixedWindow.exists_greedy_indep_matching
#print axioms Roommates.Complexity.FixedWindow.exists_isKStable_of_large_uncovered
#print axioms Roommates.Complexity.FixedWindow.exists_isKStable_of_empty_mutualTopK
#print axioms Roommates.Complexity.FixedWindow.no_instance_mutualTopK_sandwich
#print axioms Roommates.Complexity.FixedWindow.mutualTopK_excess_lower_bound
#print axioms Roommates.Complexity.FixedWindow.exists_no_isKStable_fixed_offset
#print axioms Roommates.Complexity.FixedWindow.exists_no_isKStable_t1_odd
#print axioms Roommates.Complexity.FixedWindow.exists_no_isKStable_t1_even
#print axioms Roommates.Complexity.FixedWindow.exists_no_isKStable_fixed_t
#print axioms Roommates.Complexity.FixedWindow.exists_no_isKStable_empty_Gk_seven

-- A second family on `2k + 3` agents and the regular case (`Complexity/FixedWindowExtremal.lean`).
#check @Roommates.Complexity.FixedWindowExtremal.kRegular_hasIndep_iff_completeBipartite
#check @Roommates.Complexity.FixedWindowExtremal.kRegular_delete_two_hasPerfectMatching
#check @Roommates.Complexity.FixedWindowExtremal.exists_isKStable_of_kRegular_not_completeBipartite
#check @Roommates.Complexity.FixedWindowExtremal.bipartiteChenProfile_kRegular_Kkk
#check @Roommates.Complexity.FixedWindowExtremal.bipartiteChenProfile_no_isKStable
#check @Roommates.Complexity.FixedWindowExtremal.kRegular_t1_uniqueness_dichotomy

#print axioms Roommates.Complexity.FixedWindowExtremal.kRegular_hasIndep_iff_completeBipartite
#print axioms Roommates.Complexity.FixedWindowExtremal.kRegular_delete_two_hasPerfectMatching
#print axioms Roommates.Complexity.FixedWindowExtremal.exists_isKStable_of_kRegular_not_completeBipartite
#print axioms Roommates.Complexity.FixedWindowExtremal.bipartiteChenProfile_kRegular_Kkk
#print axioms Roommates.Complexity.FixedWindowExtremal.bipartiteChenProfile_no_isKStable
#print axioms Roommates.Complexity.FixedWindowExtremal.kRegular_t1_uniqueness_dichotomy
