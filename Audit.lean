import RoommatesEven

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
