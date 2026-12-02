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
