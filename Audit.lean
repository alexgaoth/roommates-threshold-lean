import RoommatesEven
import RoommatesGraph

/-! Axiom audit. Expected output for each theorem: `propext`, `Classical.choice`, `Quot.sound`
(or a subset). `sorryAx` must not appear. Run: `lake env lean Audit.lean`. -/

-- End statements.
#check @Roommates.stabilityThreshold_le_half
#check @Roommates.stabilityThreshold_lt_ceil_half
#check @Roommates.stabilityThreshold_eight_le
#check @Roommates.stabilityThreshold_ten_le
#check @Roommates.stabilityThreshold_twelve_le
#check @Roommates.even_case
#check @Roommates.odd_case
#check @Roommates.Even.exists_mstable
#check @Roommates.not_stability_threshold_tight
#check @Roommates.stabilityThreshold_eq_of_lower

#print axioms Roommates.stabilityThreshold_le_half
#print axioms Roommates.stabilityThreshold_lt_ceil_half
#print axioms Roommates.stabilityThreshold_eight_le
#print axioms Roommates.stabilityThreshold_ten_le
#print axioms Roommates.stabilityThreshold_twelve_le
#print axioms Roommates.even_case
#print axioms Roommates.odd_case
#print axioms Roommates.Even.exists_mstable
#print axioms Roommates.not_stability_threshold_tight
#print axioms Roommates.stabilityThreshold_eq_of_lower

-- Sections 0 and 1 of `PROOF.md` (the reduction).
#print axioms Roommates.Even.mstable_of
#print axioms Roommates.Even.pairing_dichotomy
#print axioms Roommates.Even.lemma_E2
#print axioms Roommates.Even.FPlus.not_exchange
#print axioms Roommates.Even.exists_residual

-- Sections 2 to 7.
#print axioms Roommates.Even.Residual.corV
#print axioms Roommates.Even.Residual.lemmaRB
#print axioms Roommates.Even.Residual.star
#print axioms Roommates.Even.Residual.lemmaB
#print axioms Roommates.Even.Residual.lemmaGA
#print axioms Roommates.Even.Residual.lemmaK2J
#print axioms Roommates.Even.Residual.near
#print axioms Roommates.Even.Residual.sec6
#print axioms Roommates.Even.Residual.false

-- Part 2: acceptability graphs (`GRAPHS.md`, library `RoommatesGraph`).
#check @Roommates.degreeThreshold_eq
#check @Roommates.stabilityThreshold_lt_degreeThreshold
#check @Roommates.not_degreeBound
#check @Roommates.degreeBound_of_le
#check @Roommates.graphThreshold_mono
#check @Roommates.graphThreshold_le_of_injective
#check @Roommates.graphThreshold_disjointUnion
#check @Roommates.graphThreshold_le_of_degree
#check @Roommates.graphThreshold_le_of_card
#check @Roommates.graphThreshold_tight
#check @Roommates.graphThreshold_top
#check @Roommates.card_ge_of_no_stable
#check @Roommates.Tight.no_stable
#check @Roommates.Tight.degree_eq
#check @Roommates.Tight.card_V
#check @Roommates.card_ge_of_party_obstruction
#check @Roommates.graphBound_two_of_vertexCover_le_three
#check @Roommates.graphThreshold_le_two_of_vertexCover_le_three
#check @Roommates.two_le_graphThreshold_of_triangle
#check @Roommates.graphThreshold_completeMultipartite_eq_two
#check @Roommates.completeTripartite_degree
#check @Roommates.graphThreshold_completeTripartite_le
#check @Roommates.graphThreshold_completeTripartite_ge
#check @Roommates.graphBound_one_of_bipartite
#check @Roommates.graphThreshold_eq_one_of_bipartite
#check @Roommates.graphBound_of_two_high_degree
#check @Roommates.graphThreshold_le_of_two_high_degree
#check @Roommates.not_graphBound_top_two_mul_add_three
#check @Roommates.stabilityThreshold_mono
#check @Roommates.half_le_stabilityThreshold
#check @Roommates.stabilityThreshold_eq_half
#check @Roommates.stabilityThreshold_le_ceil_half
#check @Roommates.not_graphBound_top_three
#check @Roommates.not_graphBound_top_five
#check @Roommates.stabilityThreshold_one
#check @Roommates.stabilityThreshold_two
#check @Roommates.stabilityThreshold_three
#check @Roommates.stabilityThreshold_four
#check @Roommates.stabilityThreshold_five
#check @Roommates.stabilityThreshold_six
#check @Roommates.stabilityThreshold_eq_of_le_six
#check @Roommates.stabilityThreshold_eq
#check @Roommates.graphThreshold_top_eq
#check @Roommates.exists_max_good_matching
#check @Roommates.unionDisjoint_apply_of_moved
#check @Roommates.unionDisjoint_apply_of_fixed
#check @Roommates.isAcceptable_unionDisjoint
#check @Roommates.isKStable_union_of_covers_highDeg
#check @Roommates.no_isKStable_imp_exists_uncovered_max_good
#check @Roommates.no_isKStable_card_unmatched_eq_three
#check @Roommates.graphBound_of_even_minDegree_sub_two
#check @Roommates.graphThreshold_le_of_even_minDegree_sub_two
#check @Roommates.cocktailParty_degree
#check @Roommates.graphBound_cocktailParty
#check @Roommates.graphThreshold_cocktailParty_le
#check @Roommates.graphBound_of_highDeg_indep
#check @Roommates.graphThreshold_le_of_highDeg_indep
#check @Roommates.no_isKStable_card_unmatched_eq_three_pad_to_party
#check @Roommates.no_isKStable_card_unmatched_eq_three_pad_unique_party
#check @Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched
#check @Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul
#check @Roommates.no_isKStable_card_unmatched_eq_three_master_bound
#check @Roommates.card_ge_six_mul_sub_three_of_card_unmatched_eq_three
#check @Roommates.pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three
#check @Roommates.exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three
#check @Roommates.no_isKStable_even_card_unmatched_ge_four
#check @Roommates.exists_pm_of_minDeg_sub_three
#check @Roommates.graphBound_of_even_minDeg_sub_three
#check @Roommates.graphThreshold_le_of_even_minDeg_sub_three
#check @Roommates.graphThreshold_le_of_order_twoK_add_two
#check @Roommates.not_graphBound_twoTrianglesGraph_one
#check @Roommates.two_le_graphThreshold_twoTrianglesGraph
#check @Roommates.isKStable_union_nearPerfect
#check @Roommates.no_stable_nearPerfect_blocker
#check @Roommates.tri3_qEdge_pad_to_party
#check @Roommates.tri3_qEdge_same_party
#check @Roommates.tri3_qEdge_unique_party
#check @Roommates.exists_pm_of_minDeg_sub_three_alpha_le_two
#check @Roommates.exists_maximum_good_matching
#check @Roommates.IsMaximumGoodMatching.toMaxGood
#check @Roommates.dense_odd_unmatched_bijection
#check @Roommates.dense_alpha2_unmatched_bijection
#check @Roommates.dense_odd_unmatched_card_le
#check @Roommates.dense_odd_unmatched_quad_bound
#check @Roommates.dense_odd_unmatched_le_seven
#check @Roommates.dense_alpha2_unmatched_card_le
#check @Roommates.dense_alpha2_unmatched_quad_bound
#check @Roommates.dense_alpha2_unmatched_le_five
#check @Roommates.graphBound_of_even_multipartite
#check @Roommates.graphBound_completeMultipartite_of_even
#check @Roommates.graphThreshold_completeMultipartite_le_even
#check @Roommates.graphBound_completeTripartite_of_even
#check @Roommates.graphThreshold_completeTripartite_eq_even
#check @Roommates.graphThreshold_completeTripartite_four
#check @Roommates.exists_pm_of_minDeg_half
#check @Roommates.exists_pm_of_minDeg_sub_four
#check @Roommates.even_four_trichotomy
#check @Roommates.even_six_minDeg_two_trichotomy
#check @Roommates.even_minDeg_sub_four_unmatched_dichotomy
#check @Roommates.graphBound_of_even_minDeg_sub_four_clawFree
#check @Roommates.graphThreshold_le_of_even_minDeg_sub_four_clawFree
#check @Roommates.graphThreshold_le_of_order_twoK_add_four_clawFree
#check @Roommates.tri3_qReach_disjoint_party
#check @Roommates.tri3_qReach_disjoint_mates
#check @Roommates.tri3_mates_R_qIndep
#check @Roommates.tri3_card_qReach_le
#check @Roommates.tri3_sum_card_qReach_le
#check @Roommates.tri3_qDeg_le_of_mate_in_R
#check @Roommates.not_isKStable_of_traps
#check @Roommates.not_graphBound_of_traps
#check @Roommates.graphThreshold_eq_of_traps
#check @Roommates.SmallTight.card_V
#check @Roommates.SmallTight.degree_eq
#check @Roommates.SmallTight.not_graphBound
#check @Roommates.SmallTight.graphThreshold_eq
#check @Roommates.exists_regular_card_six_mul_sub_nine
#check @Roommates.exists_eight_regular_fifteen_threshold_five
#check @Roommates.card_ge_of_trap_obstruction
#check @Roommates.no_isKStable_card_unmatched_k3_k1
#check @Roommates.even_minDeg_sub_four_no_isKStable_reduction
#check @Roommates.even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction
#check @Roommates.graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction
#check @Roommates.even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw
#check @Roommates.graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw
#check @Roommates.graphBound_of_highDeg_bipartite_asym
#check @Roommates.graphThreshold_le_of_highDeg_bipartite_asym
#check @Roommates.graphBound_of_maxDeg_bipartite
#check @Roommates.graphThreshold_le_of_maxDeg_bipartite
#check @Roommates.completeMultipartite_degree
#check @Roommates.graphBound_completeMultipartite_of_two_large_parts
#check @Roommates.graphThreshold_completeMultipartite_le_of_two_large_parts
#check @Roommates.graphThreshold_completeTripartite_le_of_sum_le

#print axioms Roommates.degreeThreshold_eq
#print axioms Roommates.stabilityThreshold_lt_degreeThreshold
#print axioms Roommates.not_degreeBound
#print axioms Roommates.degreeBound_of_le
#print axioms Roommates.exists_isKStable_of_rank_self_le
#print axioms Roommates.not_isKStable_of_party
#print axioms Roommates.Tight.no_stable
#print axioms Roommates.Tight.degree_eq
#print axioms Roommates.Tight.card_V
#print axioms Roommates.GraphBound.mono
#print axioms Roommates.GraphBound.of_equiv
#print axioms Roommates.GraphBound.of_injective
#print axioms Roommates.GraphBound.disjointUnion
#print axioms Roommates.graphThreshold_mono
#print axioms Roommates.graphThreshold_le_of_injective
#print axioms Roommates.graphThreshold_disjointUnion
#print axioms Roommates.graphThreshold_le_of_degree
#print axioms Roommates.graphThreshold_le_of_card
#print axioms Roommates.graphThreshold_tight
#print axioms Roommates.graphThreshold_top
#print axioms Roommates.graphBound_top
#print axioms Roommates.graphBound_of_card
#print axioms Roommates.card_ge_of_no_stable
#print axioms Roommates.exists_degreeThreshold
#print axioms Roommates.exists_graphThreshold
#print axioms Roommates.card_ge_of_party_obstruction
#print axioms Roommates.graphBound_two_of_vertexCover_le_three
#print axioms Roommates.graphThreshold_le_two_of_vertexCover_le_three
#print axioms Roommates.two_le_graphThreshold_of_triangle
#print axioms Roommates.graphThreshold_completeMultipartite_eq_two
#print axioms Roommates.completeTripartite_degree
#print axioms Roommates.graphThreshold_completeTripartite_le
#print axioms Roommates.graphThreshold_completeTripartite_ge
#print axioms Roommates.graphBound_one_of_bipartite
#print axioms Roommates.graphThreshold_eq_one_of_bipartite
#print axioms Roommates.graphBound_of_two_high_degree
#print axioms Roommates.graphThreshold_le_of_two_high_degree
#print axioms Roommates.not_graphBound_top_two_mul_add_three
#print axioms Roommates.stabilityThreshold_mono
#print axioms Roommates.half_le_stabilityThreshold
#print axioms Roommates.stabilityThreshold_eq_half
#print axioms Roommates.stabilityThreshold_le_ceil_half
#print axioms Roommates.not_graphBound_top_three
#print axioms Roommates.not_graphBound_top_five
#print axioms Roommates.stabilityThreshold_one
#print axioms Roommates.stabilityThreshold_two
#print axioms Roommates.stabilityThreshold_three
#print axioms Roommates.stabilityThreshold_four
#print axioms Roommates.stabilityThreshold_five
#print axioms Roommates.stabilityThreshold_six
#print axioms Roommates.stabilityThreshold_eq_of_le_six
#print axioms Roommates.stabilityThreshold_eq
#print axioms Roommates.graphThreshold_top_eq
#print axioms Roommates.exists_max_good_matching
#print axioms Roommates.unionDisjoint_apply_of_moved
#print axioms Roommates.unionDisjoint_apply_of_fixed
#print axioms Roommates.isAcceptable_unionDisjoint
#print axioms Roommates.isKStable_union_of_covers_highDeg
#print axioms Roommates.no_isKStable_imp_exists_uncovered_max_good
#print axioms Roommates.no_isKStable_card_unmatched_eq_three
#print axioms Roommates.graphBound_of_even_minDegree_sub_two
#print axioms Roommates.graphThreshold_le_of_even_minDegree_sub_two
#print axioms Roommates.cocktailParty_degree
#print axioms Roommates.graphBound_cocktailParty
#print axioms Roommates.graphThreshold_cocktailParty_le
#print axioms Roommates.graphBound_of_highDeg_indep
#print axioms Roommates.graphThreshold_le_of_highDeg_indep
#print axioms Roommates.no_isKStable_card_unmatched_eq_three_pad_to_party
#print axioms Roommates.no_isKStable_card_unmatched_eq_three_pad_unique_party
#print axioms Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_matched
#print axioms Roommates.no_isKStable_card_unmatched_eq_three_pad_party_card_le_three_mul
#print axioms Roommates.no_isKStable_card_unmatched_eq_three_master_bound
#print axioms Roommates.card_ge_six_mul_sub_three_of_card_unmatched_eq_three
#print axioms Roommates.pad_top_party_and_nonMate_ge_of_card_eq_two_mul_add_three
#print axioms Roommates.exists_both_mates_rank_party_top_of_card_eq_two_mul_add_three
#print axioms Roommates.no_isKStable_even_card_unmatched_ge_four
#print axioms Roommates.exists_pm_of_minDeg_sub_three
#print axioms Roommates.graphBound_of_even_minDeg_sub_three
#print axioms Roommates.graphThreshold_le_of_even_minDeg_sub_three
#print axioms Roommates.graphThreshold_le_of_order_twoK_add_two
#print axioms Roommates.not_graphBound_twoTrianglesGraph_one
#print axioms Roommates.two_le_graphThreshold_twoTrianglesGraph
#print axioms Roommates.isKStable_union_nearPerfect
#print axioms Roommates.no_stable_nearPerfect_blocker
#print axioms Roommates.tri3_qEdge_pad_to_party
#print axioms Roommates.tri3_qEdge_same_party
#print axioms Roommates.tri3_qEdge_unique_party
#print axioms Roommates.exists_pm_of_minDeg_sub_three_alpha_le_two
#print axioms Roommates.exists_maximum_good_matching
#print axioms Roommates.IsMaximumGoodMatching.toMaxGood
#print axioms Roommates.dense_odd_unmatched_bijection
#print axioms Roommates.dense_alpha2_unmatched_bijection
#print axioms Roommates.dense_odd_unmatched_card_le
#print axioms Roommates.dense_odd_unmatched_quad_bound
#print axioms Roommates.dense_odd_unmatched_le_seven
#print axioms Roommates.dense_alpha2_unmatched_card_le
#print axioms Roommates.dense_alpha2_unmatched_quad_bound
#print axioms Roommates.dense_alpha2_unmatched_le_five
#print axioms Roommates.graphBound_of_even_multipartite
#print axioms Roommates.graphBound_completeMultipartite_of_even
#print axioms Roommates.graphThreshold_completeMultipartite_le_even
#print axioms Roommates.graphBound_completeTripartite_of_even
#print axioms Roommates.graphThreshold_completeTripartite_eq_even
#print axioms Roommates.graphThreshold_completeTripartite_four
#print axioms Roommates.exists_pm_of_minDeg_half
#print axioms Roommates.exists_pm_of_minDeg_sub_four
#print axioms Roommates.even_four_trichotomy
#print axioms Roommates.even_six_minDeg_two_trichotomy
#print axioms Roommates.even_minDeg_sub_four_unmatched_dichotomy
#print axioms Roommates.graphBound_of_even_minDeg_sub_four_clawFree
#print axioms Roommates.graphThreshold_le_of_even_minDeg_sub_four_clawFree
#print axioms Roommates.graphThreshold_le_of_order_twoK_add_four_clawFree
#print axioms Roommates.tri3_qReach_disjoint_party
#print axioms Roommates.tri3_qReach_disjoint_mates
#print axioms Roommates.tri3_mates_R_qIndep
#print axioms Roommates.tri3_card_qReach_le
#print axioms Roommates.tri3_sum_card_qReach_le
#print axioms Roommates.tri3_qDeg_le_of_mate_in_R
#print axioms Roommates.not_isKStable_of_traps
#print axioms Roommates.not_graphBound_of_traps
#print axioms Roommates.graphThreshold_eq_of_traps
#print axioms Roommates.SmallTight.card_V
#print axioms Roommates.SmallTight.degree_eq
#print axioms Roommates.SmallTight.not_graphBound
#print axioms Roommates.SmallTight.graphThreshold_eq
#print axioms Roommates.exists_regular_card_six_mul_sub_nine
#print axioms Roommates.exists_eight_regular_fifteen_threshold_five
#print axioms Roommates.card_ge_of_trap_obstruction
#print axioms Roommates.no_isKStable_card_unmatched_k3_k1
#print axioms Roommates.even_minDeg_sub_four_no_isKStable_reduction
#print axioms Roommates.even_minDeg_sub_four_exists_isKStable_of_no_maxDeg_obstruction
#print axioms Roommates.graphThreshold_le_of_even_minDeg_sub_four_no_maxDeg_obstruction
#print axioms Roommates.even_card_two_mul_add_two_exists_isKStable_of_no_isolated_claw
#print axioms Roommates.graphThreshold_le_of_card_two_mul_add_two_no_isolated_claw
#print axioms Roommates.graphBound_of_highDeg_bipartite_asym
#print axioms Roommates.graphThreshold_le_of_highDeg_bipartite_asym
#print axioms Roommates.graphBound_of_maxDeg_bipartite
#print axioms Roommates.graphThreshold_le_of_maxDeg_bipartite
#print axioms Roommates.completeMultipartite_degree
#print axioms Roommates.graphBound_completeMultipartite_of_two_large_parts
#print axioms Roommates.graphThreshold_completeMultipartite_le_of_two_large_parts
#print axioms Roommates.graphThreshold_completeTripartite_le_of_sum_le
