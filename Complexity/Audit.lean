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
