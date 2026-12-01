import RoommatesGraph.TrapObstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Minimality of `SmallTight.G k` among multi-trap obstructions (Theorem 24)

Any finite simple graph `G` of maximum degree at most `2 * k` (`k ≥ 4`) admitting a preference
profile satisfying the hypotheses of the multi-trap obstruction lemma (`not_isKStable_of_traps`,
Theorem 22) has at least `6 * k - 9` vertices (`card_ge_of_trap_obstruction`).

Thus `SmallTight.G k` (`6 * k - 9` vertices, Theorem 23) achieves the exact minimum possible order
among all graphs of maximum degree at most `2 * k` admitting a Theorem 22 multi-trap obstruction
for every `k ≥ 4`.
-/

namespace Roommates

private theorem fin3_add_one_ne_self (r : Fin 3) : r + 1 ≠ r := by revert r; decide
private theorem fin3_add_two_ne_self (r : Fin 3) : r + 2 ≠ r := by revert r; decide
private theorem fin3_add_one_ne_add_two (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private theorem fin3_add_one_add_one' (r : Fin 3) : r + 1 + 1 = r + 2 := by revert r; decide
private theorem fin3_add_one_add_two' (r : Fin 3) : r + 1 + 2 = r := by revert r; decide
private theorem fin3_add_two_add_one' (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private theorem fin3_cases_ne (r s : Fin 3) (h : s ≠ r) : s = r + 1 ∨ s = r + 2 := by
  revert r s h; decide

/-- A fixed-point-free involution on a finite set forces even cardinality. -/
private theorem even_card_of_fpf_invol' {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : ∃ m, S.card = 2 * m := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hE : S = ∅
    · subst hE; simp at hn; exact ⟨0, by omega⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S' ⊆ S := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hcard_S' : S'.card + 2 = S.card := by
        have h1 : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have hc1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one h1
        have hc2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy1 : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy1).1
        have hyS : y ∈ S := (Finset.mem_erase.mp hy1).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h
          apply hy_ne_x
          have := congrArg f h
          rw [hinv y hyS, hinv x hx] at this
          exact this
        · intro h
          apply hy_ne_fx
          have := congrArg f h
          rw [hinv y hyS] at this
          exact this
      obtain ⟨m, hm⟩ :=
        ih S'.card (by omega) S' hmem' (fun y hy => hinv y (hsub hy))
          (fun y hy => hne y (hsub hy)) rfl
      exact ⟨m + 1, by omega⟩

/-! ### Pure arithmetic lower bound `3 * k - 6 ≤ m` -/

private theorem trap_u_ge_of_ge_four {k r t db u : ℕ}
    (hr : 4 ≤ r) (hrt : r ≤ t) (htk : t + r ≤ k)
    (hdeg : t * (k + 1) ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    2 * r ≤ u := by
  have h1 : (t : ℤ) * ((k : ℤ) - 2 - t) ≤ u := by
    zify at hdeg hdb; linarith
  have h2 : ((k : ℤ) - r) * ((r : ℤ) - 2) ≤ (t : ℤ) * ((k : ℤ) - 2 - t) := by
    have ha : (0 : ℤ) ≤ (t : ℤ) - r := by omega
    have hb : (0 : ℤ) ≤ (k : ℤ) - r - t := by omega
    have hc : (0 : ℤ) ≤ (k : ℤ) - 2 * r := by omega
    nlinarith
  have h3 : (2 : ℤ) * r ≤ ((k : ℤ) - r) * ((r : ℤ) - 2) := by
    have : (0 : ℤ) ≤ (k : ℤ) - 2 * r := by omega
    have : (4 : ℤ) ≤ r := by omega
    nlinarith
  omega

private theorem trap_u_ge_of_eq_three {k t db u : ℕ}
    (hrt : 3 ≤ t) (htk : t + 3 ≤ k)
    (hdeg : t * (k + 1) ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    k - 3 ≤ u := by
  have h1 : (t : ℤ) * ((k : ℤ) - 2 - t) ≤ u := by
    zify at hdeg hdb; linarith
  have h2 : (k : ℤ) - 3 ≤ (t : ℤ) * ((k : ℤ) - 2 - t) := by
    have ha : (0 : ℤ) ≤ (t : ℤ) - 3 := by omega
    have hb : (0 : ℤ) ≤ (k : ℤ) - 3 - t := by omega
    nlinarith
  omega

private theorem trap_u_ge_of_eq_two_top {k t rnext db u : ℕ}
    (hk : 4 ≤ k) (ht : t = k - 2) (hrn : 2 ≤ rnext)
    (hdeg : t * (k + 1) ≤ db + t * t + u) (hdb2 : db + rnext ≤ 2 * t + (k - 1)) :
    rnext - 1 ≤ u := by
  subst ht
  zify [show 2 ≤ k by omega, show 1 ≤ k by omega, show 1 ≤ rnext by omega] at hdeg hdb2 ⊢
  nlinarith

private theorem trap_u_ge_of_lt_sub_two {k t db u : ℕ}
    (hk : 4 ≤ k) (hrt : 1 ≤ t) (htk : t + 3 ≤ k)
    (hdeg : t * (k + 1) ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    k - 3 ≤ u := by
  have h1 : (t : ℤ) * ((k : ℤ) - 2 - t) ≤ u := by
    zify at hdeg hdb; linarith
  have h2 : (k : ℤ) - 3 ≤ (t : ℤ) * ((k : ℤ) - 2 - t) := by
    have ha : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
    have hb : (0 : ℤ) ≤ (k : ℤ) - 3 - t := by omega
    nlinarith
  omega

private theorem trap_cap_four {k r t db u : ℕ}
    (hp : 0 < r → r ≤ t ∧ t + r ≤ k)
    (hd : t * (k + 1) ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    2 * r ≤ u + 4 := by
  by_cases hr4 : 4 ≤ r
  · have := trap_u_ge_of_ge_four hr4 (hp (by omega)).1 (hp (by omega)).2 hd hdb; omega
  · by_cases hr3 : r = 3
    · subst hr3
      have h3 := hp (by omega)
      have := trap_u_ge_of_eq_three h3.1 h3.2 hd hdb
      omega
    · omega

private theorem trap_no_ge4 {k ra rb rc ta tb tc dba dbb dbc ua ub uc : ℕ}
    (hk : 4 ≤ k) (hra : 4 ≤ ra)
    (hpa : 0 < ra → ra ≤ ta ∧ ta + ra ≤ k)
    (hpb : 0 < rb → rb ≤ tb ∧ tb + rb ≤ k)
    (hpc : 0 < rc → rc ≤ tc ∧ tc + rc ≤ k)
    (hsu : ua + ub + uc + 8 ≤ 2 * (ra + rb + rc))
    (hda : ta * (k + 1) ≤ dba + ta * ta + ua)
    (hdb : tb * (k + 1) ≤ dbb + tb * tb + ub)
    (hdc : tc * (k + 1) ≤ dbc + tc * tc + uc)
    (hba : dba ≤ 3 * ta) (hbb : dbb ≤ 3 * tb) (hbc : dbc ≤ 3 * tc)
    (hbc2 : dbc + ra ≤ 2 * tc + (k - 1)) : False := by
  have hua := trap_u_ge_of_ge_four hra (hpa (by omega)).1 (hpa (by omega)).2 hda hba
  have hcb := trap_cap_four hpb hdb hbb
  have hcc := trap_cap_four hpc hdc hbc
  have h2ra : 2 * ra ≤ k := by have := hpa (by omega); omega
  have hrc_lt4 : rc < 4 := by
    by_contra h
    have := trap_u_ge_of_ge_four (by omega) (hpc (by omega)).1 (hpc (by omega)).2 hdc hbc
    omega
  have hrc_ne3 : rc ≠ 3 := by
    intro h3; subst h3
    have := trap_u_ge_of_eq_three (hpc (by omega)).1 (hpc (by omega)).2 hdc hbc
    omega
  have hrc2 : rc = 2 := by omega
  subst hrc2
  have huc0 : uc = 0 := by omega
  have htc := hpc (by omega)
  by_cases htop : tc = k - 2
  · have := trap_u_ge_of_eq_two_top hk htop (by omega : 2 ≤ ra) hdc hbc2; omega
  · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hdc hbc; omega

private theorem trap_no_eq3 {k m rb rc ta tb tc dba dbb dbc ua ub uc : ℕ}
    (hk : 4 ≤ k) (hm : m ≤ 3 * k - 7) (hrb : rb ≤ 3) (hrc : rc ≤ 3)
    (hst : ta + tb + tc ≤ m)
    (hpa : 3 ≤ ta ∧ ta + 3 ≤ k)
    (hpb : 0 < rb → rb ≤ tb ∧ tb + rb ≤ k)
    (hpc : 0 < rc → rc ≤ tc ∧ tc + rc ≤ k)
    (hsu : ua + ub + uc + 8 ≤ 2 * (3 + rb + rc))
    (hda : ta * (k + 1) ≤ dba + ta * ta + ua)
    (hdb : tb * (k + 1) ≤ dbb + tb * tb + ub)
    (hdc : tc * (k + 1) ≤ dbc + tc * tc + uc)
    (hba : dba ≤ 3 * ta) (hbb : dbb ≤ 3 * tb) (hbc : dbc ≤ 3 * tc)
    (hbc2 : dbc + 3 ≤ 2 * tc + (k - 1))
    (htot : dba + dbb + dbc + (3 + rb + rc) ≤ 6 * k - 6) : False := by
  have hk6 : 6 ≤ k := by omega
  have hua : k - 3 ≤ ua := trap_u_ge_of_eq_three hpa.1 hpa.2 hda hba
  have hrb_cap : 2 * rb ≤ ub + 4 := trap_cap_four hpb hdb hbb
  by_cases hk6_eq : k = 6
  · subst hk6_eq
    have hta3 : ta = 3 := by omega
    subst hta3
    interval_cases rb
    · interval_cases rc
      · omega
      · omega
      · have htc := hpc (by omega)
        by_cases htop : tc = 4
        · have := trap_u_ge_of_eq_two_top (by omega : 4 ≤ 6) htop (by omega : 2 ≤ 3) hdc hbc2; omega
        · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 6) (by omega) (by omega) hdc hbc; omega
      · have htc := hpc (by omega)
        have htc3 : tc = 3 := by omega
        subst htc3
        have := trap_u_ge_of_eq_three htc.1 htc.2 hdc hbc; omega
    · interval_cases rc
      · omega
      · omega
      · have htc := hpc (by omega)
        by_cases htop : tc = 4
        · have := trap_u_ge_of_eq_two_top (by omega : 4 ≤ 6) htop (by omega : 2 ≤ 3) hdc hbc2; omega
        · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 6) (by omega) (by omega) hdc hbc; omega
      · have htc := hpc (by omega)
        have htc3 : tc = 3 := by omega
        subst htc3
        have := trap_u_ge_of_eq_three htc.1 htc.2 hdc hbc; omega
    · have htb := hpb (by omega)
      have htb_lo : 2 ≤ tb := htb.1
      have htb_hi : tb ≤ 4 := by omega
      interval_cases rc
      · interval_cases tb <;> omega
      · have htc := hpc (by omega)
        have htc_lo : 1 ≤ tc := htc.1
        have htc_hi : tc ≤ 5 := by omega
        interval_cases tb <;> interval_cases tc <;> omega
      · have htc := hpc (by omega)
        have htc_lo : 2 ≤ tc := htc.1
        have htc_hi : tc ≤ 4 := by omega
        interval_cases tb <;> interval_cases tc <;> omega
      · have htc := hpc (by omega)
        have htc3 : tc = 3 := by omega
        subst htc3
        interval_cases tb <;> omega
    · have htb := hpb (by omega)
      have htb3 : tb = 3 := by omega
      subst htb3
      interval_cases rc
      · omega
      · have htc := hpc (by omega)
        have htc_lo : 1 ≤ tc := htc.1
        have htc_hi : tc ≤ 5 := by omega
        interval_cases tc <;> omega
      · have htc := hpc (by omega)
        have htc_lo : 2 ≤ tc := htc.1
        have htc_hi : tc ≤ 4 := by omega
        interval_cases tc <;> omega
      · have htc := hpc (by omega)
        have htc3 : tc = 3 := by omega
        subst htc3; omega
  · have hk7_lo : 7 ≤ k := by omega
    have hrc_cap : 2 * rc ≤ uc + 2 := by
      interval_cases rc
      · omega
      · omega
      · have htc := hpc (by omega)
        by_cases htop : tc = k - 2
        · have := trap_u_ge_of_eq_two_top hk htop (by omega : 2 ≤ 3) hdc hbc2; omega
        · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hdc hbc; omega
      · have htc := hpc (by omega)
        have := trap_u_ge_of_eq_three htc.1 htc.2 hdc hbc; omega
    have hk7 : k = 7 := by omega
    subst hk7
    have hua4 : ua = 4 := by omega
    have hrb2 : rb = 2 := by
      interval_cases rb
      · omega
      · omega
      · rfl
      · have htb := hpb (by omega)
        have := trap_u_ge_of_eq_three htb.1 htb.2 hdb hbb; omega
    subst hrb2
    have hub0 : ub = 0 := by omega
    have hta_lo : 3 ≤ ta := hpa.1
    have hta_hi : ta ≤ 4 := by omega
    have hta4 : ta = 4 := by
      interval_cases ta
      · omega
      · rfl
    subst hta4
    have htb := hpb (by omega)
    have htb5 : tb = 5 := by
      by_contra hne
      have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 7) (by omega) (by omega) hdb hbb; omega
    subst htb5
    interval_cases rc
    · omega
    · have htc := hpc (by omega)
      by_cases htc5 : tc = 5
      · subst htc5; omega
      · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 7) htc.1 (by omega) hdc hbc; omega
    · have htc := hpc (by omega)
      by_cases htc5 : tc = 5
      · subst htc5; omega
      · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 7) (by omega) (by omega) hdc hbc; omega
    · have htc := hpc (by omega)
      have htc_lo : 3 ≤ tc := htc.1
      have htc_hi : tc ≤ 4 := by omega
      interval_cases tc <;> omega

private theorem trap_no_220 {k ta dba ua ub uc : ℕ}
    (hk : 4 ≤ k)
    (hpa : 2 ≤ ta ∧ ta + 2 ≤ k)
    (hsu : ua + ub + uc + 8 ≤ 8)
    (hda : ta * (k + 1) ≤ dba + ta * ta + ua)
    (hba : dba ≤ 3 * ta) (hba2 : dba + 2 ≤ 2 * ta + (k - 1)) : False := by
  have hua0 : ua = 0 := by omega
  by_cases htop : ta = k - 2
  · have := trap_u_ge_of_eq_two_top hk htop (by omega : 2 ≤ 2) hda hba2; omega
  · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hda hba; omega

private theorem trap_no_211 {k m ta tb tc dba dbb dbc ua ub uc : ℕ}
    (hk : 4 ≤ k) (hm : m ≤ 3 * k - 7) (hst : ta + tb + tc ≤ m)
    (hpa : 2 ≤ ta ∧ ta + 2 ≤ k) (hpb : 1 ≤ tb ∧ tb + 1 ≤ k) (hpc : 1 ≤ tc ∧ tc + 1 ≤ k)
    (hsu : ua + ub + uc + 8 ≤ 8)
    (hda : ta * (k + 1) ≤ dba + ta * ta + ua)
    (hdb : tb * (k + 1) ≤ dbb + tb * tb + ub)
    (hdc : tc * (k + 1) ≤ dbc + tc * tc + uc)
    (hba : dba ≤ 3 * ta) (hbb : dbb ≤ 3 * tb) (hbc : dbc ≤ 3 * tc) : False := by
  have hta_ge : k - 2 ≤ ta := by
    by_cases hk4 : k = 4
    · omega
    · by_contra hlt; have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hda hba; omega
  have htb_ge : k - 2 ≤ tb := by
    by_contra hlt; have := trap_u_ge_of_lt_sub_two hk hpb.1 (by omega) hdb hbb; omega
  have htc_ge : k - 2 ≤ tc := by
    by_contra hlt; have := trap_u_ge_of_lt_sub_two hk hpc.1 (by omega) hdc hbc; omega
  omega

private theorem trap_no_221 {k m ta tb tc dba dbb dbc ua ub uc : ℕ}
    (hk : 4 ≤ k) (hm : m ≤ 3 * k - 7) (hst : ta + tb + tc ≤ m)
    (hpa : 2 ≤ ta ∧ ta + 2 ≤ k) (hpb : 2 ≤ tb ∧ tb + 2 ≤ k) (hpc : 1 ≤ tc ∧ tc + 1 ≤ k)
    (hsu : ua + ub + uc + 8 ≤ 10)
    (hda : ta * (k + 1) ≤ dba + ta * ta + ua)
    (hdb : tb * (k + 1) ≤ dbb + tb * tb + ub)
    (hdc : tc * (k + 1) ≤ dbc + tc * tc + uc)
    (hba : dba ≤ 3 * ta) (hbb : dbb ≤ 3 * tb) (hbc : dbc ≤ 3 * tc)
    (hba2 : dba + 2 ≤ 2 * ta + (k - 1))
    (hbc2 : dbc + 2 ≤ 2 * tc + (k - 1))
    (htot : dba + dbb + dbc + 5 ≤ 6 * k - 6) : False := by
  by_cases hk4 : k = 4
  · subst hk4
    have : ta = 2 := by omega
    have : tb = 2 := by omega
    have : tc = 1 := by omega
    subst_vars; omega
  · by_cases hk5 : k = 5
    · subst hk5
      have ha : ta = 2 ∨ ta = 3 := by omega
      have hb : tb = 2 ∨ tb = 3 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hda hba
        have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hdb hbb; omega
      · have hua2 := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hda hba
        have hc : tc = 1 ∨ tc = 2 ∨ tc = 3 := by omega
        rcases hc with rfl | rfl | rfl
        · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hdc hbc; omega
        · have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hdc hbc; omega
        · omega
      · have := trap_u_ge_of_eq_two_top (by omega : 4 ≤ 5) rfl (by omega : 2 ≤ 2) hda hba2
        have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) (by omega) (by omega) hdb hbb; omega
      · have := trap_u_ge_of_eq_two_top (by omega : 4 ≤ 5) rfl (by omega : 2 ≤ 2) hda hba2
        have := trap_u_ge_of_lt_sub_two (by omega : 4 ≤ 5) hpc.1 (by omega) hdc hbc; omega
    · have hta_eq : ta = k - 2 := by
        by_contra hne; have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hda hba; omega
      have htb_eq : tb = k - 2 := by
        by_contra hne; have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hdb hbb; omega
      have htc_ge : k - 2 ≤ tc := by
        by_contra hne; have := trap_u_ge_of_lt_sub_two hk hpc.1 (by omega) hdc hbc; omega
      omega

private theorem trap_no_222 {k m t0 t1 t2 db0 db1 db2 u0 u1 u2 : ℕ}
    (hk : 4 ≤ k) (hm : m ≤ 3 * k - 7) (hst : t0 + t1 + t2 ≤ m)
    (hp0 : 2 ≤ t0 ∧ t0 + 2 ≤ k) (hp1 : 2 ≤ t1 ∧ t1 + 2 ≤ k) (hp2 : 2 ≤ t2 ∧ t2 + 2 ≤ k)
    (hsu : u0 + u1 + u2 + 8 ≤ 12)
    (hd0 : t0 * (k + 1) ≤ db0 + t0 * t0 + u0)
    (hd1 : t1 * (k + 1) ≤ db1 + t1 * t1 + u1)
    (hd2 : t2 * (k + 1) ≤ db2 + t2 * t2 + u2)
    (hb0 : db0 ≤ 3 * t0) (hb1 : db1 ≤ 3 * t1) (hb2 : db2 ≤ 3 * t2)
    (hb02 : db0 + 2 ≤ 2 * t0 + (k - 1))
    (hb12 : db1 + 2 ≤ 2 * t1 + (k - 1))
    (hb22 : db2 + 2 ≤ 2 * t2 + (k - 1))
    (htot : db0 + db1 + db2 + 6 ≤ 6 * k - 6) : False := by
  by_cases hk4 : k = 4
  · omega
  · by_cases hk5 : k = 5
    · subst hk5
      have h0 : t0 = 2 ∨ t0 = 3 := by omega
      have h1 : t1 = 2 ∨ t1 = 3 := by omega
      have h2 : t2 = 2 ∨ t2 = 3 := by omega
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
    · have hu_ge1 : ∀ t db u : ℕ, 2 ≤ t → t + 2 ≤ k →
          t * (k + 1) ≤ db + t * t + u → db ≤ 3 * t → db + 2 ≤ 2 * t + (k - 1) → 1 ≤ u := by
        intro t db u hlo hhi hd hba hbb
        by_cases htop : t = k - 2
        · have := trap_u_ge_of_eq_two_top hk htop (by omega : 2 ≤ 2) hd hbb; omega
        · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hd hba; omega
      have h0_1 := hu_ge1 t0 db0 u0 hp0.1 hp0.2 hd0 hb0 hb02
      have h1_1 := hu_ge1 t1 db1 u1 hp1.1 hp1.2 hd1 hb1 hb12
      have h2_1 := hu_ge1 t2 db2 u2 hp2.1 hp2.2 hd2 hb2 hb22
      by_cases h0t : t0 = k - 2
      · by_cases h1t : t1 = k - 2
        · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hd2 hb2; omega
        · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hd1 hb1; omega
      · have := trap_u_ge_of_lt_sub_two hk (by omega) (by omega) hd0 hb0; omega

/-- Core cyclic arithmetic inequality: no multi-trap parameter tuple can achieve `m ≤ 3 * k - 7`
when `k ≥ 4`. -/
private theorem trap_arith_min
    (k m r0 r1 r2 t0 t1 t2 db0 db1 db2 u0 u1 u2 : ℕ)
    (hk : 4 ≤ k)
    (hm : m ≤ 3 * k - 7)
    (hsum_t : t0 + t1 + t2 ≤ m)
    (h0_p : 0 < r0 → r0 ≤ t0 ∧ t0 + r0 ≤ k)
    (h1_p : 0 < r1 → r1 ≤ t1 ∧ t1 + r1 ≤ k)
    (h2_p : 0 < r2 → r2 ≤ t2 ∧ t2 + r2 ≤ k)
    (hslack : 6 * k - 6 + (u0 + u1 + u2) ≤ 2 * m + 2 * (r0 + r1 + r2))
    (hd0 : t0 * (k + 1) ≤ db0 + t0 * t0 + u0)
    (hd1 : t1 * (k + 1) ≤ db1 + t1 * t1 + u1)
    (hd2 : t2 * (k + 1) ≤ db2 + t2 * t2 + u2)
    (hdb0_a : db0 ≤ 3 * t0) (hdb1_a : db1 ≤ 3 * t1) (hdb2_a : db2 ≤ 3 * t2)
    (hdb0_b : db0 + r1 ≤ 2 * t0 + (k - 1))
    (hdb1_b : db1 + r2 ≤ 2 * t1 + (k - 1))
    (hdb2_b : db2 + r0 ≤ 2 * t2 + (k - 1))
    (hdb_tot : db0 + db1 + db2 + (r0 + r1 + r2) ≤ 6 * k - 6) :
    False := by
  have hsu : u0 + u1 + u2 + 8 ≤ 2 * (r0 + r1 + r2) := by omega
  have hr0_le3 : r0 ≤ 3 := by
    by_contra h
    exact trap_no_ge4 hk (by omega) h0_p h1_p h2_p hsu hd0 hd1 hd2 hdb0_a hdb1_a hdb2_a hdb2_b
  have hr1_le3 : r1 ≤ 3 := by
    by_contra h
    exact trap_no_ge4 hk (by omega) h1_p h2_p h0_p (by omega) hd1 hd2 hd0 hdb1_a hdb2_a hdb0_a hdb0_b
  have hr2_le3 : r2 ≤ 3 := by
    by_contra h
    exact trap_no_ge4 hk (by omega) h2_p h0_p h1_p (by omega) hd2 hd0 hd1 hdb2_a hdb0_a hdb1_a hdb1_b
  have hr0_le2 : r0 ≤ 2 := by
    by_contra h
    have hr0 : r0 = 3 := by omega
    subst hr0
    exact trap_no_eq3 hk hm hr1_le3 hr2_le3 hsum_t (h0_p (by omega)) h1_p h2_p hsu
      hd0 hd1 hd2 hdb0_a hdb1_a hdb2_a hdb2_b hdb_tot
  have hr1_le2 : r1 ≤ 2 := by
    by_contra h
    have hr1 : r1 = 3 := by omega
    subst hr1
    exact trap_no_eq3 hk hm hr2_le3 hr0_le3 (by omega) (h1_p (by omega)) h2_p h0_p (by omega)
      hd1 hd2 hd0 hdb1_a hdb2_a hdb0_a hdb0_b (by omega)
  have hr2_le2 : r2 ≤ 2 := by
    by_contra h
    have hr2 : r2 = 3 := by omega
    subst hr2
    exact trap_no_eq3 hk hm hr0_le3 hr1_le3 (by omega) (h2_p (by omega)) h0_p h1_p (by omega)
      hd2 hd0 hd1 hdb2_a hdb0_a hdb1_a hdb1_b (by omega)
  interval_cases r0 <;> interval_cases r1 <;> interval_cases r2
  all_goals try omega
  · exact trap_no_220 hk (h1_p (by omega)) (show u1 + u2 + u0 + 8 ≤ 8 by omega) hd1 hdb1_a hdb1_b
  · exact trap_no_211 hk hm (by omega) (h2_p (by omega)) (h0_p (by omega)) (h1_p (by omega)) (show u2 + u0 + u1 + 8 ≤ 8 by omega)
      hd2 hd0 hd1 hdb2_a hdb0_a hdb1_a
  · exact trap_no_211 hk hm (by omega) (h1_p (by omega)) (h2_p (by omega)) (h0_p (by omega)) (show u1 + u2 + u0 + 8 ≤ 8 by omega)
      hd1 hd2 hd0 hdb1_a hdb2_a hdb0_a
  · exact trap_no_221 hk hm (by omega) (h1_p (by omega)) (h2_p (by omega)) (h0_p (by omega)) (show u1 + u2 + u0 + 8 ≤ 10 by omega)
      hd1 hd2 hd0 hdb1_a hdb2_a hdb0_a hdb1_b hdb0_b (by omega)
  · exact trap_no_220 hk (h2_p (by omega)) (show u2 + u0 + u1 + 8 ≤ 8 by omega) hd2 hdb2_a hdb2_b
  · exact trap_no_211 hk hm hsum_t (h0_p (by omega)) (h1_p (by omega)) (h2_p (by omega)) hsu
      hd0 hd1 hd2 hdb0_a hdb1_a hdb2_a
  · exact trap_no_221 hk hm (by omega) (h2_p (by omega)) (h0_p (by omega)) (h1_p (by omega)) (show u2 + u0 + u1 + 8 ≤ 10 by omega)
      hd2 hd0 hd1 hdb2_a hdb0_a hdb1_a hdb2_b hdb1_b (by omega)
  · exact trap_no_220 hk (h0_p (by omega)) hsu hd0 hdb0_a hdb0_b
  · exact trap_no_221 hk hm hsum_t (h0_p (by omega)) (h1_p (by omega)) (h2_p (by omega)) hsu
      hd0 hd1 hd2 hdb0_a hdb1_a hdb2_a hdb0_b hdb2_b hdb_tot
  · exact trap_no_222 hk hm hsum_t (h0_p (by omega)) (h1_p (by omega)) (h2_p (by omega)) hsu
      hd0 hd1 hd2 hdb0_a hdb1_a hdb2_a hdb0_b hdb1_b hdb2_b hdb_tot

/-! ### Main theorem: `6 * k - 9 ≤ Fintype.card α` for any Theorem 22 obstruction (`k ≥ 4`) -/

/-- **Vertex-order lower bound for multi-trap obstructions (Theorem 24).**
If a finite simple graph `G` with maximum degree at most `2 * k` (`k ≥ 4`) admits a preference
profile satisfying the hypotheses of `not_isKStable_of_traps` (Theorem 22), then
`6 * k - 9 ≤ Fintype.card α`. Thus `SmallTight.G k` (`6 * k - 9` vertices) attains the exact
minimum order among all such obstructions. -/
theorem card_ge_of_trap_obstruction {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (k : ℕ) (hk : 4 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + k ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → k < p.rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (hT_disj_mate : ∀ r s, ∀ a ∈ T r, mate a ∉ T s)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    6 * k - 9 ≤ Fintype.card α := by
  classical
  let B : Finset α := Finset.univ.image b
  let M : Finset α := Finset.univ.filter pad
  have hBcard : B.card = 3 := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  have hBM_disj : Disjoint B M := by
    rw [Finset.disjoint_left]
    intro x hxB hxM
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hxB
    exact hpb (b r) r (Finset.mem_filter.1 hxM).2 rfl
  -- `M.card = 2 * m` via the fixed-point-free involution `mate` on `M`.
  obtain ⟨m, hMcard⟩ : ∃ m, M.card = 2 * m := by
    refine even_card_of_fpf_invol' M mate ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hm x (Finset.mem_filter.1 hx).2).1⟩
    · intro x hx
      exact (hm x (Finset.mem_filter.1 hx).2).2.1
    · intro x hx hfx
      have hadj := (hm x (Finset.mem_filter.1 hx).2).2.2.1
      rw [hfx] at hadj
      exact G.loopless x hadj
  -- Shrink inactive traps to empty: `T' r := if (R r).Nonempty then T r else ∅`.
  let T' : Fin 3 → Finset α := fun r => if (R r).Nonempty then T r else ∅
  have hT'_sub_T : ∀ r, T' r ⊆ T r := fun r => by
    dsimp only [T']; split_ifs <;> simp
  have hT'_sub_M : ∀ r, T' r ⊆ M := fun r a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hT_pad r a (hT'_sub_T r ha)⟩
  have hT'_disj : ∀ r s, r ≠ s → Disjoint (T' r) (T' s) := fun r s hrs =>
    (hT_disj r s hrs).mono (hT'_sub_T r) (hT'_sub_T s)
  have hT'_disj_mate : ∀ r s, ∀ a ∈ T' r, mate a ∉ T' s := fun r s a ha hm' =>
    hT_disj_mate r s a (hT'_sub_T r ha) (hT'_sub_T s hm')
  have hR_sub_M : ∀ r, R r ⊆ M := fun r w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hR_sub r w hw).1⟩
  have hR_disj : ∀ r s, r ≠ s → Disjoint (R r) (R s) := by
    intro r s hrs
    rw [Finset.disjoint_left]
    intro w hwr hws
    exact Finset.disjoint_left.1 (hT_disj r s hrs) (hR_sub r w hwr).2 (hR_sub s w hws).2
  have hR_disj_T' : ∀ r s, Disjoint (R r) (T' s) := by
    intro r s
    rw [Finset.disjoint_left]
    intro w hwr hws
    have hmw : mate w ∈ T r := (hR_sub r w hwr).2
    exact hT_disj_mate s r w (hT'_sub_T s hws) hmw
  -- `mate` is injective on `M`.
  have hmate_inj : ∀ x ∈ M, ∀ y ∈ M, mate x = mate y → x = y := by
    intro x hx y hy hxy
    have hx' := (hm x (Finset.mem_filter.1 hx).2).2.1
    have hy' := (hm y (Finset.mem_filter.1 hy).2).2.1
    rw [← hx', hxy, hy']
  -- Step 1: `t0 + t1 + t2 ≤ m` via the 6 pairwise disjoint subsets `T' r` and `mate '' (T' r)` of `M`.
  let Tall : Finset α := T' 0 ∪ T' 1 ∪ T' 2
  have hTall_sub : Tall ⊆ M :=
    Finset.union_subset (Finset.union_subset (hT'_sub_M 0) (hT'_sub_M 1)) (hT'_sub_M 2)
  have hTall_card : Tall.card = (T' 0).card + (T' 1).card + (T' 2).card := by
    rw [Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.2 ⟨hT'_disj 0 2 (by decide), hT'_disj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hT'_disj 0 1 (by decide))]
  have hTall_disj_mate : Disjoint Tall (Tall.image mate) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx2
    have hmem : ∀ z ∈ Tall, ∃ r : Fin 3, z ∈ T' r := by
      intro z hz
      rcases Finset.mem_union.1 hz with h01 | h2
      · rcases Finset.mem_union.1 h01 with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    obtain ⟨r, hr⟩ := hmem y hy
    obtain ⟨s, hs⟩ := hmem (mate y) hx1
    exact hT'_disj_mate r s y hr hs
  have hsum_t : (T' 0).card + (T' 1).card + (T' 2).card ≤ m := by
    have hsub : Tall ∪ Tall.image mate ⊆ M := by
      refine Finset.union_subset hTall_sub ?_
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hm y (Finset.mem_filter.1 (hTall_sub hy)).2).1⟩
    have himg : (Tall.image mate).card = Tall.card :=
      Finset.card_image_of_injOn fun x hx y hy hxy => hmate_inj x (hTall_sub hx) y (hTall_sub hy) hxy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hTall_disj_mate, himg, hTall_card, hMcard] at hle
    omega
  -- Step 2: Party degrees and ranks: `G.degree (b r) = 2 * k`, `rank (b r) (b (r+1)) = 1`, `rank (b r) (b (r+2)) = k + 1`.
  have hbr_ranks : ∀ r : Fin 3,
      G.degree (b r) = 2 * k ∧
      p.rank (b r) (b (r + 1)) = 1 ∧
      p.rank (b r) (b (r + 2)) = k + 1 ∧
      (G.neighborFinset (b r) ∩ M).card = 2 * k - 2 := by
    intro r
    have hpos := p.rank_pos (b r) (b (r + 1)) (hbb r)
    have h1 := hb1 r
    have h2 := hb2 r
    have hself_b := p.rank_self (b r)
    have hdeg_le := hdeg (b r)
    have hdeg_eq : G.degree (b r) = 2 * k := by omega
    have hr1 : p.rank (b r) (b (r + 1)) = 1 := by omega
    have hr2 : p.rank (b r) (b (r + 2)) = k + 1 := by omega
    have hpart : G.neighborFinset (b r) =
        ({b (r + 1), b (r + 2)} : Finset α) ∪ (G.neighborFinset (b r) ∩ M) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        rcases hbn r y hadj with ⟨s, rfl⟩ | hpy
        · left
          have hne : s ≠ r := fun h => G.ne_of_adj hadj (by rw [h])
          rcases fin3_cases_ne r s hne with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact Or.inr ⟨hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpy⟩⟩
      · rintro ((rfl | rfl) | ⟨hadj, _⟩)
        · exact hbb r
        · have := hbb (r + 2)
          rw [fin3_add_two_add_one'] at this
          exact this.symm
        · exact hadj
    have hdisj_b : Disjoint ({b (r + 1), b (r + 2)} : Finset α) (G.neighborFinset (b r) ∩ M) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hpy : pad y := (Finset.mem_filter.1 (Finset.mem_inter.1 hy2).2).2
      rcases Finset.mem_insert.1 hy1 with rfl | hy2'
      · exact hpb _ _ hpy rfl
      · rw [Finset.mem_singleton] at hy2'; subst hy2'; exact hpb _ _ hpy rfl
    have hpair_card : ({b (r + 1), b (r + 2)} : Finset α).card = 2 :=
      Finset.card_pair fun h => fin3_add_one_ne_add_two r (hb h)
    have hc : (G.neighborFinset (b r)).card = 2 + (G.neighborFinset (b r) ∩ M).card := by
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint hdisj_b, hpair_card]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact ⟨hdeg_eq, hr1, hr2, by omega⟩
  -- Step 3: For each `r`, `R r ⊆ G.neighborFinset (b r)`, and if `(R r).Nonempty` then
  -- `T' r ⊆ G.neighborFinset (b r)`, with `rank (b r) a ∈ [2, k]` for `a ∈ T' r` and
  -- `rank (b r) w ∈ [k + 2, 2 * k]` for `w ∈ R r`, and `t r + r r ≤ k`.
  have hR_le_T' : ∀ r : Fin 3, (R r).card ≤ (T' r).card := by
    intro r
    by_cases hne : (R r).Nonempty
    · have hsub : (R r).image mate ⊆ T' r := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        dsimp only [T']; rw [if_pos hne]
        exact (hR_sub r w hw).2
      have himg : ((R r).image mate).card = (R r).card :=
        Finset.card_image_of_injOn fun x hx y hy hxy =>
          hmate_inj x (hR_sub_M r hx) y (hR_sub_M r hy) hxy
      have := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have htr_le_k : ∀ r : Fin 3, (R r).Nonempty → (T' r).card + (R r).card ≤ k := by
    intro r hne
    have hdeg_r := (hbr_ranks r).1
    have hr1_r := (hbr_ranks r).2.1
    have hr2_r := (hbr_ranks r).2.2.1
    have hself_br := p.rank_self (b r)
    obtain ⟨wMin, hwMin, hmin⟩ := (R r).exists_min_image (fun w => p.rank (b r) w) hne
    have hT_img : (T' r).image (p.rank (b r)) ⊆ Finset.Icc 2 (p.rank (b r) wMin - k) := by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
      have haT : a ∈ T r := hT'_sub_T r ha
      have hbl := hT_block r wMin hwMin a haT
      have hpos := p.rank_pos (b r) a hbl.1
      have hne1 : a ≠ b (r + 1) := hpb a (r + 1) (hT_pad r a haT)
      have hne_rk1 : p.rank (b r) a ≠ 1 := by
        intro heq
        exact hne1 (p.rank_inj (b r) a (b (r + 1)) hbl.1 (hbb r) (by omega))
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hR_img : (R r).image (p.rank (b r)) ⊆ Finset.Icc (p.rank (b r) wMin) (2 * k) := by
      intro n hn
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hn
      have hlt := p.rank_lt_self (hR_good r w hw).1.symm
      exact Finset.mem_Icc.2 ⟨hmin w hw, by omega⟩
    have hT_card : ((T' r).image (p.rank (b r))).card = (T' r).card :=
      Finset.card_image_of_injOn fun x hx y hy hxy =>
        p.rank_inj (b r) x y (hT_block r wMin hwMin x (hT'_sub_T r hx)).1
          (hT_block r wMin hwMin y (hT'_sub_T r hy)).1 hxy
    have hR_card : ((R r).image (p.rank (b r))).card = (R r).card :=
      Finset.card_image_of_injOn fun x hx y hy hxy =>
        p.rank_inj (b r) x y (hR_good r x hx).1.symm (hR_good r y hy).1.symm hxy
    have hleT := Finset.card_le_card hT_img
    have hleR := Finset.card_le_card hR_img
    rw [hT_card, Nat.card_Icc] at hleT
    rw [hR_card, Nat.card_Icc] at hleR
    have hwMin_lo := hR_low r wMin hwMin
    have hwMin_hi := p.rank_lt_self (hR_good r wMin hwMin).1.symm
    omega
  -- Step 4: Total degree inside `M` to `B` and trap degree/incoming-arc bounds.
  let degB : α → ℕ := fun x => (G.neighborFinset x ∩ B).card
  have hdegB_le3 : ∀ x, degB x ≤ 3 := fun x => by
    dsimp only [degB]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := B))
    omega
  -- Double counting edges between `B` and `M`: `∑ x ∈ M, degB x = 6 * k - 6`.
  have hsum_degB : ∑ x ∈ M, degB x = 6 * k - 6 := by
    have h1 : ∑ x ∈ M, degB x = ∑ y ∈ B, (G.neighborFinset y ∩ M).card := by
      simp only [degB, Finset.card_eq_sum_ones]
      trans (∑ x ∈ M, ∑ y ∈ B, if G.Adj x y then 1 else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
    rw [h1, show B = Finset.univ.image b from rfl, Finset.sum_image (fun i _ j _ h => hb h)]
    rw [Fin.sum_univ_three]
    have h0 := (hbr_ranks 0).2.2.2
    have h1' := (hbr_ranks 1).2.2.2
    have h2 := (hbr_ranks 2).2.2.2
    omega
  -- Step 4b: Oriented top-`k` non-mate pad-pad graph `(M, outM)` and vertex slack `s`.
  let Rall : Finset α := R 0 ∪ R 1 ∪ R 2
  let outM : α → Finset α := fun x =>
    (G.neighborFinset x ∩ M).filter fun y => y ≠ mate x ∧ p.rank x y ≤ k
  let inM : α → Finset α := fun x =>
    (G.neighborFinset x ∩ M).filter fun y => x ≠ mate y ∧ p.rank y x ≤ k
  -- Every `x ∈ M` has `k - 1` non-mate top-`k` neighbors total; if `x ∈ Rall` one is in `B`, else none.
  have houtM_card : ∀ x ∈ M, (outM x).card = if x ∈ Rall then k - 2 else k - 1 := by
    intro x hxM
    have hpx : pad x := (Finset.mem_filter.1 hxM).2
    have hmx := hm x hpx
    have hselfx := hself x hpx
    have hrk_self := p.rank_self x
    let topX : Finset α := (G.neighborFinset x).filter fun y => y ≠ mate x ∧ p.rank x y ≤ k
    have htopX_card : topX.card = k - 1 := by
      have himg : topX.image (p.rank x) = Finset.Icc 2 k := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          Finset.mem_Icc, topX]
        constructor
        · rintro ⟨y, ⟨hadj, hne, hle⟩, rfl⟩
          have hpos := p.rank_pos x y hadj
          have hne1 : p.rank x y ≠ 1 := fun h1 =>
            hne (p.rank_inj x y (mate x) hadj hmx.2.2.1 (by omega))
          exact ⟨by omega, hle⟩
        · rintro ⟨hn2, hnk⟩
          obtain ⟨y, hadj, hy⟩ := p.exists_rank_eq x (r := n) (by omega) (by omega)
          refine ⟨y, ⟨hadj, ?_, by omega⟩, hy⟩
          intro heq; rw [heq, hmx.2.2.2] at hy; omega
      have hinj : (topX.image (p.rank x)).card = topX.card :=
        Finset.card_image_of_injOn fun y hy z hz h =>
          p.rank_inj x y z
            ((SimpleGraph.mem_neighborFinset G x y).1 (Finset.mem_filter.1 hy).1)
            ((SimpleGraph.mem_neighborFinset G x z).1 (Finset.mem_filter.1 hz).1) h
      rw [← hinj, himg, Nat.card_Icc]; omega
    -- Split `topX` into `outM x` (in `M`) and `topX ∩ B` (by `hlow`, `topX \ outM x ⊆ B`).
    by_cases hxR : x ∈ Rall
    · rw [if_pos hxR]
      -- Find the unique `r` with `x ∈ R r`.
      obtain ⟨r, hr⟩ : ∃ r : Fin 3, x ∈ R r := by
        rcases Finset.mem_union.1 hxR with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      have htop_eq : topX = insert (b r) (outM x) := by
        ext y
        simp only [topX, outM, Finset.mem_insert, Finset.mem_filter, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hne, hle⟩
          rcases hlow x y hpx hadj hne hle with ⟨hpy, _⟩ | ⟨s, rfl, hxs⟩
          · right; exact ⟨⟨hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpy⟩⟩, hne, hle⟩
          · left
            have hrs : s = r := by
              by_contra hne_sr
              exact Finset.disjoint_left.1 (hR_disj s r hne_sr) hxs hr
            subst hrs; rfl
        · rintro (rfl | ⟨⟨hadj, _⟩, hne, hle⟩)
          · exact ⟨(hR_good r x hr).1, fun h => hpb (mate x) r hmx.1 h.symm, (hR_good r x hr).2⟩
          · exact ⟨hadj, hne, hle⟩
      have hnotmem : b r ∉ outM x := fun h =>
        hpb (b r) r (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_filter.1 h).1).2).2 rfl
      rw [htop_eq, Finset.card_insert_of_notMem hnotmem] at htopX_card
      omega
    · rw [if_neg hxR]
      have htop_eq : topX = outM x := by
        ext y
        simp only [topX, outM, Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hadj, hne, hle⟩
          rcases hlow x y hpx hadj hne hle with ⟨hpy, _⟩ | ⟨s, rfl, hxs⟩
          · exact ⟨⟨hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpy⟩⟩, hne, hle⟩
          · exfalso; apply hxR
            fin_cases s
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxs)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxs)
            · exact Finset.mem_union_right _ hxs
        · rintro ⟨⟨hadj, _⟩, hne, hle⟩
          exact ⟨hadj, hne, hle⟩
      rw [← htop_eq, htopX_card]
  -- For each `x ∈ M`, the four neighbor subsets `{mate x}`, `N(x) ∩ B`, `outM x`, `inM x` are
  -- pairwise disjoint subsets of `G.neighborFinset x`, so `1 + degB x + |outM x| + |inM x| ≤ 2 * k`.
  have hdeg_split : ∀ x ∈ M, 1 + degB x + (outM x).card + (inM x).card ≤ 2 * k := by
    intro x hxM
    have hpx : pad x := (Finset.mem_filter.1 hxM).2
    have hmx := hm x hpx
    have hsub : ({mate x} : Finset α) ∪ (G.neighborFinset x ∩ B) ∪ outM x ∪ inM x ⊆
        G.neighborFinset x := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      · intro y hy; rw [Finset.mem_singleton.1 hy]; exact (SimpleGraph.mem_neighborFinset G x (mate x)).2 hmx.2.2.1
      · exact Finset.inter_subset_left
      · exact fun y hy => (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1
      · exact fun y hy => (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1
    have hd1 : Disjoint ({mate x} : Finset α) (G.neighborFinset x ∩ B) := by
      rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨r, -, hr⟩ := Finset.mem_image.1 (Finset.mem_inter.1 h).2
      exact hpb (mate x) r hmx.1 hr.symm
    have hd2 : Disjoint (({mate x} : Finset α) ∪ (G.neighborFinset x ∩ B)) (outM x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy2).1).2
      have hne : y ≠ mate x := (Finset.mem_filter.1 hy2).2.1
      rcases Finset.mem_union.1 hy1 with h1 | h2
      · exact hne (Finset.mem_singleton.1 h1)
      · exact Finset.disjoint_left.1 hBM_disj (Finset.mem_inter.1 h2).2 hyM
    have hd3 : Disjoint (({mate x} : Finset α) ∪ (G.neighborFinset x ∩ B) ∪ outM x) (inM x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy2).1).2
      have hpy : pad y := (Finset.mem_filter.1 hyM).2
      have hne_my : x ≠ mate y := (Finset.mem_filter.1 hy2).2.1
      have hrk_yx : p.rank y x ≤ k := (Finset.mem_filter.1 hy2).2.2
      rcases Finset.mem_union.1 hy1 with h12 | hout
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · rw [Finset.mem_singleton.1 h1] at hne_my
          exact hne_my hmx.2.1.symm
        · exact Finset.disjoint_left.1 hBM_disj (Finset.mem_inter.1 h2).2 hyM
      · have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hout).1).1
        have hne_mx : y ≠ mate x := (Finset.mem_filter.1 hout).2.1
        have hrk_xy : p.rank x y ≤ k := (Finset.mem_filter.1 hout).2.2
        rcases hlow x y hpx hadj hne_mx hrk_xy with ⟨_, hgt⟩ | ⟨r, rfl, _⟩
        · omega
        · exact hpb (b r) r hpy rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hdeg x
    change 1 + degB x + (outM x).card + (inM x).card ≤ G.degree x at hcard
    omega
  -- Define slack `s x := 2 * k - (1 + degB x + |outM x| + |inM x|)` and `u r := ∑ a ∈ T' r, s a`, `db r := ∑ a ∈ T' r, degB a`.
  let s : α → ℕ := fun x => 2 * k - (1 + degB x + (outM x).card + (inM x).card)
  let u : Fin 3 → ℕ := fun r => ∑ a ∈ T' r, s a
  let db : Fin 3 → ℕ := fun r => ∑ a ∈ T' r, degB a
  -- Double counting `∑_{x ∈ M} |inM x| = ∑_{x ∈ M} |outM x|`.
  have hsum_in_eq_out : ∑ x ∈ M, (inM x).card = ∑ x ∈ M, (outM x).card := by
    simp only [inM, outM, Finset.card_eq_sum_ones]
    trans (∑ x ∈ M, ∑ y ∈ M, if G.Adj x y ∧ x ≠ mate y ∧ p.rank y x ≤ k then 1 else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [SimpleGraph.mem_neighborFinset]; tauto
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]; tauto
  have hRall_card : Rall.card = (R 0).card + (R 1).card + (R 2).card := by
    rw [Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.2 ⟨hR_disj 0 2 (by decide), hR_disj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hR_disj 0 1 (by decide))]
  have hRall_sub : Rall ⊆ M :=
    Finset.union_subset (Finset.union_subset (hR_sub_M 0) (hR_sub_M 1)) (hR_sub_M 2)
  have hsum_out : ∑ x ∈ M, (outM x).card + Rall.card = M.card * (k - 1) := by
    have h1 : ∑ x ∈ M, (outM x).card = ∑ x ∈ M, (if x ∈ Rall then k - 2 else k - 1) :=
      Finset.sum_congr rfl houtM_card
    have h2 : ∑ x ∈ M, ((if x ∈ Rall then k - 2 else k - 1) + (if x ∈ Rall then 1 else 0)) =
        ∑ _x ∈ M, (k - 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h2
    have h3 : (∑ x ∈ M, if x ∈ Rall then 1 else 0) = Rall.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hRall_sub h, h⟩⟩
    omega
  -- Slack sum bound: `6 * k - 6 + (u 0 + u 1 + u 2) ≤ 2 * m + 2 * (r0 + r1 + r2)`.
  have hslack : 6 * k - 6 + (u 0 + u 1 + u 2) ≤ 2 * m + 2 * ((R 0).card + (R 1).card + (R 2).card) := by
    have hsub_u : u 0 + u 1 + u 2 ≤ ∑ x ∈ M, s x := by
      have := Finset.sum_le_sum_of_subset (f := s) hTall_sub
      rw [Finset.sum_union
            (Finset.disjoint_union_left.2 ⟨hT'_disj 0 2 (by decide), hT'_disj 1 2 (by decide)⟩),
          Finset.sum_union (hT'_disj 0 1 (by decide))] at this
      exact this
    have htot : ∑ x ∈ M, s x + ∑ x ∈ M, (1 + degB x + (outM x).card + (inM x).card) =
        M.card * (2 * k) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x ∈ M, (s x + (1 + degB x + (outM x).card + (inM x).card))
          = ∑ _x ∈ M, (2 * k) := Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (hdeg_split x hx)
        _ = M.card * (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
    have hsplit_sum : ∑ x ∈ M, (1 + degB x + (outM x).card + (inM x).card) =
        M.card + ∑ x ∈ M, degB x + ∑ x ∈ M, (outM x).card + ∑ x ∈ M, (inM x).card := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hmul1 : M.card * (k - 1) + 2 * m = 2 * m * k := by
      rw [hMcard, Nat.mul_sub_left_distrib, mul_one]
      have hle : 2 * m ≤ 2 * m * k := Nat.le_mul_of_pos_right (2 * m) (by omega)
      omega
    have hmul2 : M.card * (2 * k) = 4 * (m * k) := by rw [hMcard]; linarith
    have hmul3 : 2 * m * k = 2 * (m * k) := by linarith
    omega
  -- Trap degree bound `hd r : t r * (k + 1) ≤ db r + t r * t r + u r`.
  have htrap_d : ∀ r : Fin 3, (T' r).card * (k + 1) ≤ db r + (T' r).card * (T' r).card + u r := by
    intro r
    have hpt : ∀ a ∈ T' r, k + 1 ≤ degB a + (T' r).card + s a := by
      intro a ha
      have haM : a ∈ M := hT'_sub_M r ha
      have haNotR : a ∉ Rall := by
        intro h
        rcases Finset.mem_union.1 h with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact Finset.disjoint_left.1 (hR_disj_T' 0 r) h0 ha
          · exact Finset.disjoint_left.1 (hR_disj_T' 1 r) h1 ha
        · exact Finset.disjoint_left.1 (hR_disj_T' 2 r) h2 ha
      have hout_a : (outM a).card = k - 1 := by rw [houtM_card a haM, if_neg haNotR]
      -- `inM a ⊆ ((T' r).erase a).image mate`, so `(inM a).card + 1 ≤ (T' r).card`.
      have hin_sub : inM a ⊆ ((T' r).erase a).image mate := by
        intro y hy
        have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
        have hpy : pad y := (Finset.mem_filter.1 hyM).2
        have hadj : G.Adj y a := ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
        have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
        have hne_ma : y ≠ mate a := fun h => hne_my (by rw [h, (hm a (hT_pad r a (hT'_sub_T r ha))).2.1])
        have hrk : p.rank y a ≤ k := (Finset.mem_filter.1 hy).2.2
        have hmyT : mate y ∈ T r := hT_closed r a (hT'_sub_T r ha) y hpy hne_ma hadj hrk
        have hneR : (R r).Nonempty := by
          by_contra h
          dsimp only [T'] at ha; rw [if_neg h] at ha; exact Finset.notMem_empty a ha
        have hmyT' : mate y ∈ T' r := by dsimp only [T']; rw [if_pos hneR]; exact hmyT
        exact Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩
      have hin_le : (inM a).card + 1 ≤ (T' r).card := by
        have h1 := Finset.card_le_card hin_sub
        have h2 : (((T' r).erase a).image mate).card ≤ ((T' r).erase a).card := Finset.card_image_le
        have h3 : ((T' r).erase a).card + 1 = (T' r).card := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega
        omega
      have hsp := hdeg_split a haM
      have hseq : s a + (1 + degB a + (outM a).card + (inM a).card) = 2 * k :=
        Nat.sub_add_cancel hsp
      omega
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    change (T' r).card * k + (T' r).card * 1 ≤ db r + (T' r).card * (T' r).card + u r at hsum
    linarith
  -- `db r ≤ 3 * (T' r).card`.
  have hdb_a : ∀ r : Fin 3, db r ≤ 3 * (T' r).card := fun r => by
    calc db r = ∑ a ∈ T' r, degB a := rfl
      _ ≤ ∑ _a ∈ T' r, 3 := Finset.sum_le_sum fun a _ => hdegB_le3 a
      _ = 3 * (T' r).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- `db r + (R (r + 1)).card ≤ 2 * (T' r).card + (k - 1)` via `hT_no_hijack` and `hR_low (r + 1)`.
  have hdb_b : ∀ r : Fin 3, db r + (R (r + 1)).card ≤ 2 * (T' r).card + (k - 1) := by
    intro r
    let S : Finset α := (G.neighborFinset (b (r + 1)) ∩ T' r) ∪ R (r + 1)
    have hdisjS : Disjoint (G.neighborFinset (b (r + 1)) ∩ T' r) (R (r + 1)) :=
      (hR_disj_T' (r + 1) r).symm.mono_left Finset.inter_subset_right
    have hS_img : S.image (p.rank (b (r + 1))) ⊆ Finset.Icc (k + 2) (2 * k) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
      have hdeg1 := (hbr_ranks (r + 1)).1
      have hr1 := (hbr_ranks (r + 1)).2.1
      have hr2 := (hbr_ranks (r + 1)).2.2.1
      have hself1 := p.rank_self (b (r + 1))
      have hadj2 : G.Adj (b (r + 1)) (b (r + 1 + 2)) := by
        have := hbb (r + 1 + 2)
        rw [fin3_add_two_add_one'] at this
        exact this.symm
      rcases Finset.mem_union.1 hx with hT | hR
      · have hadj : G.Adj (b (r + 1)) x := (SimpleGraph.mem_neighborFinset G (b (r + 1)) x).1 (Finset.mem_inter.1 hT).1
        have haT : x ∈ T r := hT'_sub_T r (Finset.mem_inter.1 hT).2
        have hlo := hT_no_hijack r x haT hadj
        have hhi := p.rank_lt_self hadj
        have hne : x ≠ b (r + 1 + 2) := hpb x (r + 1 + 2) (hT_pad r x haT)
        have hne_rk : p.rank (b (r + 1)) x ≠ k + 1 := fun heq =>
          hne (p.rank_inj (b (r + 1)) x (b (r + 1 + 2)) hadj hadj2 (by omega))
        rw [fin3_add_one_add_one'] at hr1
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · have hadj : G.Adj (b (r + 1)) x := (hR_good (r + 1) x hR).1.symm
        have hlo := hR_low (r + 1) x hR
        have hhi := p.rank_lt_self hadj
        have hne : x ≠ b (r + 1 + 2) := hpb x (r + 1 + 2) (hR_sub (r + 1) x hR).1
        have hne_rk : p.rank (b (r + 1)) x ≠ k + 1 := fun heq =>
          hne (p.rank_inj (b (r + 1)) x (b (r + 1 + 2)) hadj hadj2 (by omega))
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hS_inj : (S.image (p.rank (b (r + 1)))).card = S.card := by
      refine Finset.card_image_of_injOn fun x hx y hy h => p.rank_inj (b (r + 1)) x y ?_ ?_ h
      · rcases Finset.mem_union.1 hx with hT | hR
        · exact (SimpleGraph.mem_neighborFinset G (b (r + 1)) x).1 (Finset.mem_inter.1 hT).1
        · exact (hR_good (r + 1) x hR).1.symm
      · rcases Finset.mem_union.1 hy with hT | hR
        · exact (SimpleGraph.mem_neighborFinset G (b (r + 1)) y).1 (Finset.mem_inter.1 hT).1
        · exact (hR_good (r + 1) y hR).1.symm
    have hS_le : (G.neighborFinset (b (r + 1)) ∩ T' r).card + (R (r + 1)).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hS_img
      rw [hS_inj, Finset.card_union_of_disjoint hdisjS, Nat.card_Icc] at h1
      omega
    -- Bound `degB a ≤ 2 + (if G.Adj (b (r + 1)) a then 1 else 0)` for each `a ∈ T' r`.
    have hdeg_pt : ∀ a ∈ T' r, degB a ≤ 2 + if G.Adj (b (r + 1)) a then 1 else 0 := by
      intro a _
      by_cases hadj : G.Adj (b (r + 1)) a
      · rw [if_pos hadj]; have := hdegB_le3 a; omega
      · rw [if_neg hadj]
        have hsub : G.neighborFinset a ∩ B ⊆ B.erase (b (r + 1)) := by
          intro y hy
          refine Finset.mem_erase.2 ⟨?_, (Finset.mem_inter.1 hy).2⟩
          intro heq; subst heq
          exact hadj ((SimpleGraph.mem_neighborFinset G a (b (r + 1))).1 (Finset.mem_inter.1 hy).1).symm
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_image.2 ⟨r + 1, Finset.mem_univ _, rfl⟩), hBcard] at h1
        exact h1
    have hsum_db := Finset.sum_le_sum hdeg_pt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (T' r).card 2] at hsum_db
    have hcnt : (∑ a ∈ T' r, if G.Adj (b (r + 1)) a then 1 else 0) =
        (G.neighborFinset (b (r + 1)) ∩ T' r).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
    change db r ≤ 2 * (T' r).card + (∑ a ∈ T' r, if G.Adj (b (r + 1)) a then 1 else 0) at hsum_db
    omega
  -- Total `db0 + db1 + db2 + r0 + r1 + r2 ≤ 6 * k - 6`.
  have hdb_tot : db 0 + db 1 + db 2 + ((R 0).card + (R 1).card + (R 2).card) ≤ 6 * k - 6 := by
    have hdisj_TR : Disjoint Tall Rall := by
      rw [Finset.disjoint_left]
      intro x hxT hxR
      have hT_ex : ∃ r : Fin 3, x ∈ T' r := by
        rcases Finset.mem_union.1 hxT with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      have hR_ex : ∃ s : Fin 3, x ∈ R s := by
        rcases Finset.mem_union.1 hxR with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      obtain ⟨r, hr⟩ := hT_ex
      obtain ⟨s, hs⟩ := hR_ex
      exact Finset.disjoint_left.1 (hR_disj_T' s r) hs hr
    have hsub_all : Tall ∪ Rall ⊆ M := Finset.union_subset hTall_sub hRall_sub
    have h1 := Finset.sum_le_sum_of_subset (f := degB) hsub_all
    rw [Finset.sum_union hdisj_TR, hsum_degB] at h1
    have hT_sum : ∑ x ∈ Tall, degB x = db 0 + db 1 + db 2 := by
      rw [Finset.sum_union
            (Finset.disjoint_union_left.2 ⟨hT'_disj 0 2 (by decide), hT'_disj 1 2 (by decide)⟩),
          Finset.sum_union (hT'_disj 0 1 (by decide))]
    have hR_sum : Rall.card ≤ ∑ x ∈ Rall, degB x := by
      calc Rall.card = ∑ _x ∈ Rall, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ Rall, degB x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hR_ex : ∃ s : Fin 3, x ∈ R s := by
              rcases Finset.mem_union.1 hx with h01 | h2
              · rcases Finset.mem_union.1 h01 with h0 | h1
                · exact ⟨0, h0⟩
                · exact ⟨1, h1⟩
              · exact ⟨2, h2⟩
            obtain ⟨s, hs⟩ := hR_ex
            exact Finset.card_pos.2 ⟨b s, Finset.mem_inter.2
              ⟨(SimpleGraph.mem_neighborFinset G x (b s)).2 (hR_good s x hs).1,
               Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩⟩⟩
    omega
  -- Conclude `3 * k - 6 ≤ m`, hence `6 * k - 9 ≤ 3 + 2 * m = (B ∪ M).card ≤ Fintype.card α`.
  have hm_ge : 3 * k - 6 ≤ m := by
    by_contra hlt
    exact trap_arith_min k m (R 0).card (R 1).card (R 2).card
      (T' 0).card (T' 1).card (T' 2).card (db 0) (db 1) (db 2) (u 0) (u 1) (u 2)
      hk (by omega) hsum_t
      (fun h => ⟨hR_le_T' 0, htr_le_k 0 (Finset.card_pos.1 h)⟩)
      (fun h => ⟨hR_le_T' 1, htr_le_k 1 (Finset.card_pos.1 h)⟩)
      (fun h => ⟨hR_le_T' 2, htr_le_k 2 (Finset.card_pos.1 h)⟩)
      hslack (htrap_d 0) (htrap_d 1) (htrap_d 2)
      (hdb_a 0) (hdb_a 1) (hdb_a 2) (hdb_b 0) (hdb_b 1) (hdb_b 2) hdb_tot
  have hcard_le : (B ∪ M).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hBM_disj, hBcard, hMcard] at hcard_le
  omega

end Roommates
