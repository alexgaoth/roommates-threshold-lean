import RoommatesGraph.TrapObstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Minimality of `InterlockingTight.G k` among interlocking multi-trap obstructions

Any finite simple graph `G` of maximum degree at most `2 * k` (`k ≥ 4`) admitting a preference
profile satisfying the hypotheses of the interlocking multi-trap obstruction lemma
(`not_isKStable_of_interlocking_traps` in `RoommatesGraph.TrapObstruction`) has at least
`6 * k - 11` vertices (`card_ge_of_interlocking_trap_obstruction`), and at `k = 5` has at least
`21` vertices (`card_ge_of_interlocking_trap_obstruction_five`).

Unlike `TrapObstructionMin.lean` (Theorem 24, which requires `hT_disj_mate` and strict trap
closure `mate y ∈ T r` and proves `6 * k - 9 ≤ Fintype.card α`), here mate pairs may straddle
distinct traps (or lie inside a trap), traps `T r` may overlap `R s` (`s ≠ r`), and trap closure
allows the exceptional incoming arc `y = mate w` (`w ∈ R r`). Even with all of those relaxations:

1. For every `k ≥ 4`, any trap `r` with `2 ≤ |R r|` has two distinct vertices in `R r` and hence
   still satisfies strict trap closure `mate y ∈ T r`, while the overlap term `q r = |T' r ∩ Rall|`
   cancels between the trap degree bound and the no-hijack slot bound on `b (r + 1)`. This forces
   `2 * (|R 0| + |R 1| + |R 2|) ≤ u 0 + u 1 + u 2 + 9`, and hence `6 * k - 11 ≤ Fintype.card α`
   by parity.
2. At `k = 5`, combining the party-pad edge cap `db 0 + db 1 + db 2 + |Rall| ≤ 24 + (q 0 + q 1 + q 2)`
   with the exact `|R r| = 1` incoming-arc bound eliminates every `19`-vertex configuration except
   `(r, t) = ((2, 1, 1), (3, 4, 4))` (up to cyclic permutation) with zero slack; in that sole
   survivor, antisymmetry of top-`5` pad-pad arcs forces at most one vertex of the tight size-`4`
   trap `T' j` to have its mate in each of `M \ Tall`, `T' i0`, and `T' l`, contradicting `|T' j| = 4`.

Thus `InterlockingTight.G k` (`6 * k - 11` vertices, `k = 4` and `k ≥ 6`) and `SmallTight.G 5`
(`21` vertices, `k = 5`) attain the exact minimum possible order among all graphs of maximum
degree at most `2 * k` admitting an interlocking multi-trap obstruction for every `k ≥ 4`.
-/

namespace Roommates

private theorem fin3_add_one_ne_add_two' (r : Fin 3) : r + 1 ≠ r + 2 := by revert r; decide
private theorem fin3_add_one_add_one'' (r : Fin 3) : r + 1 + 1 = r + 2 := by revert r; decide
private theorem fin3_add_two_add_one'' (r : Fin 3) : r + 2 + 1 = r := by revert r; decide
private theorem fin3_cases_ne' (r s : Fin 3) (h : s ≠ r) : s = r + 1 ∨ s = r + 2 := by
  revert r s h; decide

/-- A fixed-point-free involution on a finite set forces even cardinality. -/
private theorem even_card_of_fpf_invol'' {α : Type*} [DecidableEq α] (S : Finset α)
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

/-! ### Pure arithmetic lower bound `3 * k - 7 ≤ m` -/

private theorem interlocking_u_ge_of_ge_four {k r t q db u : ℕ}
    (hr : 4 ≤ r) (hrt : r ≤ t) (htk : t + r ≤ k)
    (hdeg : t * (k + 1) + q ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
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

private theorem interlocking_u_ge_of_eq_three {k t q db u : ℕ}
    (hrt : 3 ≤ t) (htk : t + 3 ≤ k)
    (hdeg : t * (k + 1) + q ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    3 ≤ u := by
  have h1 : (t : ℤ) * ((k : ℤ) - 2 - t) ≤ u := by
    zify at hdeg hdb; linarith
  have h2 : (k : ℤ) - 3 ≤ (t : ℤ) * ((k : ℤ) - 2 - t) := by
    have ha : (0 : ℤ) ≤ (t : ℤ) - 3 := by omega
    have hb : (0 : ℤ) ≤ (k : ℤ) - 3 - t := by omega
    nlinarith
  omega

private theorem interlocking_u_ge_of_eq_two_top {k t q rnext db u : ℕ}
    (hk : 4 ≤ k) (ht : t = k - 2) (hrn : 2 ≤ rnext)
    (hdeg : t * (k + 1) + q ≤ db + t * t + u)
    (hdb2 : db + rnext ≤ 2 * t + (k - 1) + q) :
    1 ≤ u := by
  subst ht
  zify [show 2 ≤ k by omega, show 1 ≤ k by omega] at hdeg hdb2 ⊢
  nlinarith

private theorem interlocking_u_ge_of_eq_two_lt {k t q db u : ℕ}
    (hrt : 2 ≤ t) (htk : t + 3 ≤ k)
    (hdeg : t * (k + 1) + q ≤ db + t * t + u) (hdb : db ≤ 3 * t) :
    1 ≤ u := by
  have h1 : (t : ℤ) * ((k : ℤ) - 2 - t) ≤ u := by
    zify at hdeg hdb; linarith
  have h2 : (1 : ℤ) ≤ (t : ℤ) * ((k : ℤ) - 2 - t) := by
    have ha : (2 : ℤ) ≤ t := by omega
    have hb : (1 : ℤ) ≤ (k : ℤ) - 2 - t := by omega
    nlinarith
  omega

private theorem interlocking_cap_four {k r t q db u : ℕ}
    (hge2 : 2 ≤ r → r ≤ t ∧ t + r ≤ k ∧ t * (k + 1) + q ≤ db + t * t + u ∧ db ≤ 3 * t) :
    2 * r ≤ u + 4 := by
  by_cases hr4 : 4 ≤ r
  · obtain ⟨hrt, htk, hd, hdb⟩ := hge2 (by omega)
    have := interlocking_u_ge_of_ge_four hr4 hrt htk hd hdb
    omega
  · by_cases hr3 : r = 3
    · subst hr3
      obtain ⟨hrt, htk, hd, hdb⟩ := hge2 (by omega)
      have := interlocking_u_ge_of_eq_three hrt htk hd hdb
      omega
    · omega

private theorem interlocking_cap_three {k r rnext t q db u : ℕ}
    (hk : 4 ≤ k) (hr : 2 ≤ r) (hrn : 2 ≤ rnext)
    (hrt : r ≤ t) (htk : t + r ≤ k)
    (hd : t * (k + 1) + q ≤ db + t * t + u) (hdb : db ≤ 3 * t)
    (hdb2 : db + rnext ≤ 2 * t + (k - 1) + q) :
    2 * r ≤ u + 3 := by
  by_cases hr4 : 4 ≤ r
  · have := interlocking_u_ge_of_ge_four hr4 hrt htk hd hdb
    omega
  · by_cases hr3 : r = 3
    · subst hr3
      have := interlocking_u_ge_of_eq_three hrt htk hd hdb
      omega
    · have hr2 : r = 2 := by omega
      subst hr2
      by_cases htop : t = k - 2
      · have := interlocking_u_ge_of_eq_two_top hk htop hrn hd hdb2
        omega
      · have := interlocking_u_ge_of_eq_two_lt hrt (by omega) hd hdb
        omega

/-- Core cyclic arithmetic bound: any interlocking multi-trap parameter tuple satisfies
`2 * (r0 + r1 + r2) ≤ u0 + u1 + u2 + 9`, and hence `3 * k - 7 ≤ m` by parity. -/
private theorem interlocking_arith_min
    (k m r0 r1 r2 t0 t1 t2 q0 q1 q2 db0 db1 db2 u0 u1 u2 : ℕ)
    (hk : 4 ≤ k)
    (hslack : 6 * k - 6 + (u0 + u1 + u2) ≤ 2 * m + 2 * (r0 + r1 + r2))
    (h0 : 2 ≤ r0 → r0 ≤ t0 ∧ t0 + r0 ≤ k ∧ t0 * (k + 1) + q0 ≤ db0 + t0 * t0 + u0 ∧
      db0 ≤ 3 * t0 ∧ db0 + r1 ≤ 2 * t0 + (k - 1) + q0)
    (h1 : 2 ≤ r1 → r1 ≤ t1 ∧ t1 + r1 ≤ k ∧ t1 * (k + 1) + q1 ≤ db1 + t1 * t1 + u1 ∧
      db1 ≤ 3 * t1 ∧ db1 + r2 ≤ 2 * t1 + (k - 1) + q1)
    (h2 : 2 ≤ r2 → r2 ≤ t2 ∧ t2 + r2 ≤ k ∧ t2 * (k + 1) + q2 ≤ db2 + t2 * t2 + u2 ∧
      db2 ≤ 3 * t2 ∧ db2 + r0 ≤ 2 * t2 + (k - 1) + q2) :
    3 * k - 7 ≤ m := by
  have hc0_4 : 2 * r0 ≤ u0 + 4 :=
    interlocking_cap_four fun h => by obtain ⟨a, b, c, d, _⟩ := h0 h; exact ⟨a, b, c, d⟩
  have hc1_4 : 2 * r1 ≤ u1 + 4 :=
    interlocking_cap_four fun h => by obtain ⟨a, b, c, d, _⟩ := h1 h; exact ⟨a, b, c, d⟩
  have hc2_4 : 2 * r2 ≤ u2 + 4 :=
    interlocking_cap_four fun h => by obtain ⟨a, b, c, d, _⟩ := h2 h; exact ⟨a, b, c, d⟩
  have hsum9 : 2 * (r0 + r1 + r2) ≤ u0 + u1 + u2 + 9 := by
    by_cases hr0 : 2 ≤ r0 <;> by_cases hr1 : 2 ≤ r1 <;> by_cases hr2 : 2 ≤ r2
    · obtain ⟨a0, b0, c0, d0, e0⟩ := h0 hr0
      obtain ⟨a1, b1, c1, d1, e1⟩ := h1 hr1
      obtain ⟨a2, b2, c2, d2, e2⟩ := h2 hr2
      have := interlocking_cap_three hk hr0 hr1 a0 b0 c0 d0 e0
      have := interlocking_cap_three hk hr1 hr2 a1 b1 c1 d1 e1
      have := interlocking_cap_three hk hr2 hr0 a2 b2 c2 d2 e2
      omega
    · obtain ⟨a0, b0, c0, d0, e0⟩ := h0 hr0
      have := interlocking_cap_three hk hr0 hr1 a0 b0 c0 d0 e0
      omega
    · obtain ⟨a2, b2, c2, d2, e2⟩ := h2 hr2
      have := interlocking_cap_three hk hr2 hr0 a2 b2 c2 d2 e2
      omega
    · omega
    · obtain ⟨a1, b1, c1, d1, e1⟩ := h1 hr1
      have := interlocking_cap_three hk hr1 hr2 a1 b1 c1 d1 e1
      omega
    · omega
    · omega
    · omega
  omega

/-- At `k = 5`, `m = 8`, the only arithmetically surviving parameter tuples are cyclic rotations
of `(r, t) = ((2, 1, 1), (3, 4, 4))` with zero trap slack and `db_a = 9`, `q_a = 0`,
`db_b + db_c ≤ 11 + q_b + q_c`. -/
private theorem k5_m8_unique_params
    (r0 r1 r2 t0 t1 t2 q0 q1 q2 db0 db1 db2 u0 u1 u2 : ℕ)
    (hslack : 8 + (u0 + u1 + u2) ≤ 2 * (r0 + r1 + r2))
    (hdb_tot : db0 + db1 + db2 + (r0 + r1 + r2) ≤ 24 + (q0 + q1 + q2))
    (h0_r : 0 < r0 → r0 ≤ t0 ∧ t0 + r0 ≤ 5)
    (h1_r : 0 < r1 → r1 ≤ t1 ∧ t1 + r1 ≤ 5)
    (h2_r : 0 < r2 → r2 ≤ t2 ∧ t2 + r2 ≤ 5)
    (h0_d2 : 2 ≤ r0 → t0 * 6 + q0 ≤ db0 + t0 * t0 + u0 ∧ db0 + r1 ≤ 2 * t0 + 4 + q0)
    (h1_d2 : 2 ≤ r1 → t1 * 6 + q1 ≤ db1 + t1 * t1 + u1 ∧ db1 + r2 ≤ 2 * t1 + 4 + q1)
    (h2_d2 : 2 ≤ r2 → t2 * 6 + q2 ≤ db2 + t2 * t2 + u2 ∧ db2 + r0 ≤ 2 * t2 + 4 + q2)
    (h0_d1 : r0 = 1 → t0 * 5 + 1 + q0 ≤ db0 + t0 * t0 + u0)
    (h1_d1 : r1 = 1 → t1 * 5 + 1 + q1 ≤ db1 + t1 * t1 + u1)
    (h2_d1 : r2 = 1 → t2 * 5 + 1 + q2 ≤ db2 + t2 * t2 + u2)
    (hdb0 : db0 ≤ 3 * t0) (hdb1 : db1 ≤ 3 * t1) (hdb2 : db2 ≤ 3 * t2) :
    (r0 = 2 ∧ r1 = 1 ∧ r2 = 1 ∧ t0 = 3 ∧ t1 = 4 ∧ t2 = 4 ∧
      u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ db0 = 9 ∧ q0 = 0 ∧ db1 + db2 ≤ 11 + q1 + q2) ∨
    (r1 = 2 ∧ r2 = 1 ∧ r0 = 1 ∧ t1 = 3 ∧ t2 = 4 ∧ t0 = 4 ∧
      u1 = 0 ∧ u2 = 0 ∧ u0 = 0 ∧ db1 = 9 ∧ q1 = 0 ∧ db2 + db0 ≤ 11 + q2 + q0) ∨
    (r2 = 2 ∧ r0 = 1 ∧ r1 = 1 ∧ t2 = 3 ∧ t0 = 4 ∧ t1 = 4 ∧
      u2 = 0 ∧ u0 = 0 ∧ u1 = 0 ∧ db2 = 9 ∧ q2 = 0 ∧ db0 + db1 ≤ 11 + q0 + q1) := by
  have hr_le2 : ∀ r t, (0 < r → r ≤ t ∧ t + r ≤ 5) → r ≤ 2 := fun r t h => by
    by_contra hgt; have := h (by omega); omega
  have hr0 : r0 ≤ 2 := hr_le2 r0 t0 h0_r
  have hr1 : r1 ≤ 2 := hr_le2 r1 t1 h1_r
  have hr2 : r2 ≤ 2 := hr_le2 r2 t2 h2_r
  have hreq2 : ∀ r t q db u, r = 2 → (0 < r → r ≤ t ∧ t + r ≤ 5) →
      (2 ≤ r → t * 6 + q ≤ db + t * t + u ∧ db + 0 ≤ 2 * t + 4 + q) →
      db ≤ 3 * t → (8 + q ≤ db + u ∧ (t = 2 → 2 ≤ u) ∧ (t = 3 → 9 + q ≤ db + u)) := by
    intro r t q db u hr hrt hd hdb
    subst hr
    have htr := hrt (by omega)
    have hdd := (hd (by omega)).1
    have ht23 : t = 2 ∨ t = 3 := by omega
    rcases ht23 with rfl | rfl <;> refine ⟨by omega, fun _ => by omega, fun _ => by omega⟩
  have hreq1 : ∀ r t q db u, r = 1 → (0 < r → r ≤ t ∧ t + r ≤ 5) →
      (r = 1 → t * 5 + 1 + q ≤ db + t * t + u) → db ≤ 3 * t →
      (5 + q ≤ db + u ∧ (t ≤ 3 → u = 0 → 7 + q ≤ db)) := by
    intro r t q db u hr hrt hd hdb
    subst hr
    have htr := hrt (by omega)
    have hdd := hd rfl
    have ht14 : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht14 with rfl | rfl | rfl | rfl <;> exact ⟨by omega, fun _ _ => by omega⟩
  have h22_u : ∀ r rnext t q db u, r = 2 → rnext = 2 → (0 < r → r ≤ t ∧ t + r ≤ 5) →
      (2 ≤ r → t * 6 + q ≤ db + t * t + u ∧ db + rnext ≤ 2 * t + 4 + q) → db ≤ 3 * t →
      1 ≤ u := by
    intro r rnext t q db u hr hrn hrt hd hdb
    subst hr; subst hrn
    have htr := hrt (by omega)
    obtain ⟨hd1, hd2⟩ := hd (by omega)
    have ht23 : t = 2 ∨ t = 3 := by omega
    rcases ht23 with rfl | rfl <;> omega
  have hr0_cases : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
  have hr1_cases : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 := by omega
  have hr2_cases : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 := by omega
  rcases hr0_cases with rfl | rfl | rfl <;>
  rcases hr1_cases with rfl | rfl | rfl <;>
  rcases hr2_cases with rfl | rfl | rfl
  all_goals try omega
  · -- (0, 2, 2): `u1 ≥ 1`, contradicts `u0 + u1 + u2 = 0`.
    have := h22_u 2 2 t1 q1 db1 u1 rfl rfl h1_r h1_d2 hdb1; omega
  · -- (1, 1, 2)
    have hu0 : u0 = 0 := by omega
    have hu1 : u1 = 0 := by omega
    have hu2 : u2 = 0 := by omega
    have h0' := hreq1 1 t0 q0 db0 u0 rfl h0_r h0_d1 hdb0
    have h1' := hreq1 1 t1 q1 db1 u1 rfl h1_r h1_d1 hdb1
    have h2' := hreq2 2 t2 q2 db2 u2 rfl h2_r (fun h => ⟨(h2_d2 h).1, by have := (h2_d2 h).2; omega⟩) hdb2
    have ht2 : t2 = 3 := by have := h2_r (by omega); by_contra hne; have := h2'.2.1 (by omega); omega
    have hdb2_ge : 9 + q2 ≤ db2 := by have := h2'.2.2 ht2; omega
    have hdb2_eq : db2 = 9 := by omega
    have hq2_eq : q2 = 0 := by omega
    have ht0 : t0 = 4 := by have := h0_r (by omega); by_contra hne; have := h0'.2 (by omega) hu0; omega
    have ht1 : t1 = 4 := by have := h1_r (by omega); by_contra hne; have := h1'.2 (by omega) hu1; omega
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, ht2, ht0, ht1, hu2, hu0, hu1, hdb2_eq, hq2_eq, by omega⟩)
  · -- (1, 2, 1)
    have hu0 : u0 = 0 := by omega
    have hu1 : u1 = 0 := by omega
    have hu2 : u2 = 0 := by omega
    have h0' := hreq1 1 t0 q0 db0 u0 rfl h0_r h0_d1 hdb0
    have h1' := hreq2 2 t1 q1 db1 u1 rfl h1_r (fun h => ⟨(h1_d2 h).1, by have := (h1_d2 h).2; omega⟩) hdb1
    have h2' := hreq1 1 t2 q2 db2 u2 rfl h2_r h2_d1 hdb2
    have ht1 : t1 = 3 := by have := h1_r (by omega); by_contra hne; have := h1'.2.1 (by omega); omega
    have hdb1_ge : 9 + q1 ≤ db1 := by have := h1'.2.2 ht1; omega
    have hdb1_eq : db1 = 9 := by omega
    have hq1_eq : q1 = 0 := by omega
    have ht2 : t2 = 4 := by have := h2_r (by omega); by_contra hne; have := h2'.2 (by omega) hu2; omega
    have ht0 : t0 = 4 := by have := h0_r (by omega); by_contra hne; have := h0'.2 (by omega) hu0; omega
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, ht1, ht2, ht0, hu1, hu2, hu0, hdb1_eq, hq1_eq, by omega⟩)
  · -- (1, 2, 2): `db_sum + u_sum ≥ 5 + 8 + 8 + q`, and if both `t1 = t2 = 2` then `u1 + u2 ≥ 4 > 2`.
    have h0' := hreq1 1 t0 q0 db0 u0 rfl h0_r h0_d1 hdb0
    have h1' := hreq2 2 t1 q1 db1 u1 rfl h1_r (fun h => ⟨(h1_d2 h).1, by have := (h1_d2 h).2; omega⟩) hdb1
    have h2' := hreq2 2 t2 q2 db2 u2 rfl h2_r (fun h => ⟨(h2_d2 h).1, by have := (h2_d2 h).2; omega⟩) hdb2
    have ht1 : t1 = 2 ∨ t1 = 3 := by have := h1_r (by omega); omega
    have ht2 : t2 = 2 ∨ t2 = 3 := by have := h2_r (by omega); omega
    rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
    · have := h1'.2.1 rfl; have := h2'.2.1 rfl; omega
    · have := h2'.2.2 rfl; omega
    · have := h1'.2.2 rfl; omega
    · have := h1'.2.2 rfl; have := h2'.2.2 rfl; omega
  · -- (2, 0, 2): `u2 ≥ 1`, contradicts `u0 + u1 + u2 = 0`.
    have := h22_u 2 2 t2 q2 db2 u2 rfl rfl h2_r h2_d2 hdb2; omega
  · -- (2, 1, 1)
    have hu0 : u0 = 0 := by omega
    have hu1 : u1 = 0 := by omega
    have hu2 : u2 = 0 := by omega
    have h0' := hreq2 2 t0 q0 db0 u0 rfl h0_r (fun h => ⟨(h0_d2 h).1, by have := (h0_d2 h).2; omega⟩) hdb0
    have h1' := hreq1 1 t1 q1 db1 u1 rfl h1_r h1_d1 hdb1
    have h2' := hreq1 1 t2 q2 db2 u2 rfl h2_r h2_d1 hdb2
    have ht0 : t0 = 3 := by have := h0_r (by omega); by_contra hne; have := h0'.2.1 (by omega); omega
    have hdb0_ge : 9 + q0 ≤ db0 := by have := h0'.2.2 ht0; omega
    have hdb0_eq : db0 = 9 := by omega
    have hq0_eq : q0 = 0 := by omega
    have ht1 : t1 = 4 := by have := h1_r (by omega); by_contra hne; have := h1'.2 (by omega) hu1; omega
    have ht2 : t2 = 4 := by have := h2_r (by omega); by_contra hne; have := h2'.2 (by omega) hu2; omega
    exact Or.inl ⟨rfl, rfl, rfl, ht0, ht1, ht2, hu0, hu1, hu2, hdb0_eq, hq0_eq, by omega⟩
  · -- (2, 1, 2)
    have h0' := hreq2 2 t0 q0 db0 u0 rfl h0_r (fun h => ⟨(h0_d2 h).1, by have := (h0_d2 h).2; omega⟩) hdb0
    have h1' := hreq1 1 t1 q1 db1 u1 rfl h1_r h1_d1 hdb1
    have h2' := hreq2 2 t2 q2 db2 u2 rfl h2_r (fun h => ⟨(h2_d2 h).1, by have := (h2_d2 h).2; omega⟩) hdb2
    have ht0 : t0 = 2 ∨ t0 = 3 := by have := h0_r (by omega); omega
    have ht2 : t2 = 2 ∨ t2 = 3 := by have := h2_r (by omega); omega
    rcases ht0 with rfl | rfl <;> rcases ht2 with rfl | rfl
    · have := h0'.2.1 rfl; have := h2'.2.1 rfl; omega
    · have := h2'.2.2 rfl; omega
    · have := h0'.2.2 rfl; omega
    · have := h0'.2.2 rfl; have := h2'.2.2 rfl; omega
  · -- (2, 2, 0): `u0 ≥ 1`, contradicts `u0 + u1 + u2 = 0`.
    have := h22_u 2 2 t0 q0 db0 u0 rfl rfl h0_r h0_d2 hdb0; omega
  · -- (2, 2, 1)
    have h0' := hreq2 2 t0 q0 db0 u0 rfl h0_r (fun h => ⟨(h0_d2 h).1, by have := (h0_d2 h).2; omega⟩) hdb0
    have h1' := hreq2 2 t1 q1 db1 u1 rfl h1_r (fun h => ⟨(h1_d2 h).1, by have := (h1_d2 h).2; omega⟩) hdb1
    have h2' := hreq1 1 t2 q2 db2 u2 rfl h2_r h2_d1 hdb2
    have ht0 : t0 = 2 ∨ t0 = 3 := by have := h0_r (by omega); omega
    have ht1 : t1 = 2 ∨ t1 = 3 := by have := h1_r (by omega); omega
    rcases ht0 with rfl | rfl <;> rcases ht1 with rfl | rfl
    · have := h0'.2.1 rfl; have := h1'.2.1 rfl; omega
    · have := h1'.2.2 rfl; omega
    · have := h0'.2.2 rfl; omega
    · have := h0'.2.2 rfl; have := h1'.2.2 rfl; omega
  · -- (2, 2, 2): `db_sum + u_sum ≥ 8 + 8 + 8 + q = 24 + q > 18 + 4 + q = 22 + q`.
    have h0' := hreq2 2 t0 q0 db0 u0 rfl h0_r (fun h => ⟨(h0_d2 h).1, by have := (h0_d2 h).2; omega⟩) hdb0
    have h1' := hreq2 2 t1 q1 db1 u1 rfl h1_r (fun h => ⟨(h1_d2 h).1, by have := (h1_d2 h).2; omega⟩) hdb1
    have h2' := hreq2 2 t2 q2 db2 u2 rfl h2_r (fun h => ⟨(h2_d2 h).1, by have := (h2_d2 h).2; omega⟩) hdb2
    omega

private theorem fin3_perm_sum (i0 j l : Fin 3) (hij : i0 ≠ j) (hil : i0 ≠ l) (hjl : j ≠ l)
    (f : Fin 3 → ℕ) : f 0 + f 1 + f 2 = f i0 + f j + f l := by
  have hcase : (i0 = 0 ∧ j = 1 ∧ l = 2) ∨ (i0 = 0 ∧ j = 2 ∧ l = 1) ∨
      (i0 = 1 ∧ j = 0 ∧ l = 2) ∨ (i0 = 1 ∧ j = 2 ∧ l = 0) ∨
      (i0 = 2 ∧ j = 0 ∧ l = 1) ∨ (i0 = 2 ∧ j = 1 ∧ l = 0) := by
    revert i0 j l hij hil hjl; decide
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem fin3_exhaustive (i0 j l : Fin 3) (hij : i0 ≠ j) (hil : i0 ≠ l) (hjl : j ≠ l)
    (s : Fin 3) : s = i0 ∨ s = j ∨ s = l := by
  revert i0 j l hij hil hjl s; decide

/-- Eliminates the sole arithmetically surviving `k = 5, m = 8` parameter tuple
`(r, t) = ((2, 1, 1), (3, 4, 4))` with zero trap slack via antisymmetry of top-`5` pad-pad arcs. -/
private theorem k5_kill_211 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (pad : α → Prop) (mate : α → α) (T R : Fin 3 → Finset α)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ 5 →
      mate y ∈ T r ∨ y = mate w)
    (M : Finset α) (hM_mem : ∀ x, x ∈ M ↔ pad x) (hM16 : M.card = 16)
    (T' : Fin 3 → Finset α)
    (hT'_eq : ∀ r, (R r).Nonempty → T' r = T r)
    (hT'_sub_T : ∀ r, T' r ⊆ T r)
    (hT'_sub_M : ∀ r, T' r ⊆ M)
    (hT'_disj : ∀ r s, r ≠ s → Disjoint (T' r) (T' s))
    (Tall : Finset α) (hTall_def : Tall = T' 0 ∪ T' 1 ∪ T' 2)
    (hTall_sub : Tall ⊆ M) (hTall_card : Tall.card = (T' 0).card + (T' 1).card + (T' 2).card)
    (hT'_sub_Tall : ∀ r, T' r ⊆ Tall)
    (Rall : Finset α) (hRall_def : Rall = R 0 ∪ R 1 ∪ R 2)
    (hmate_inj : ∀ x ∈ M, ∀ y ∈ M, mate x = mate y → x = y)
    (outM inM : α → Finset α)
    (houtM_def : ∀ x, outM x = (G.neighborFinset x ∩ M).filter fun y => y ≠ mate x ∧ p.rank x y ≤ 5)
    (hinM_def : ∀ x, inM x = (G.neighborFinset x ∩ M).filter fun y => x ≠ mate y ∧ p.rank y x ≤ 5)
    (houtM_card : ∀ x ∈ M, (outM x).card = if x ∈ Rall then 3 else 4)
    (hinM_antisym : ∀ x ∈ M, ∀ y ∈ M, y ∈ inM x → x ∈ inM y → False)
    (hinM_sub_ge2 : ∀ r : Fin 3, 2 ≤ (R r).card → ∀ a ∈ T' r, inM a ⊆ ((T' r).erase a).image mate)
    (i0 j l : Fin 3) (hij : i0 ≠ j) (hil : i0 ≠ l) (hjl : j ≠ l)
    (hri0 : (R i0).card = 2) (hrj : (R j).card = 1) (hrl : (R l).card = 1)
    (hti0 : (T' i0).card = 3) (htj : (T' j).card = 4) (htl : (T' l).card = 4)
    (hsum_in0 : ∑ x ∈ T' i0, (inM x).card = 6)
    (hsum_inJ : ∑ a ∈ T' j, (inM a).card = 15)
    (hsum_inL : 14 ≤ ∑ a ∈ T' l, (inM a).card) : False := by
  classical
  have hTall_mem : ∀ x, x ∈ Tall ↔ x ∈ T' i0 ∨ x ∈ T' j ∨ x ∈ T' l := by
    intro x
    have hfin3 : ∀ s : Fin 3, s = i0 ∨ s = j ∨ s = l := fin3_exhaustive i0 j l hij hil hjl
    constructor
    · intro hx
      rw [hTall_def] at hx
      have hex : ∃ s : Fin 3, x ∈ T' s := by
        rcases Finset.mem_union.1 hx with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      obtain ⟨s, hs⟩ := hex
      rcases hfin3 s with rfl | rfl | rfl
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
    · rintro (h | h | h)
      · exact hT'_sub_Tall i0 h
      · exact hT'_sub_Tall j h
      · exact hT'_sub_Tall l h
  have hTall_11 : Tall.card = 11 := by
    have hfin_sum := fin3_perm_sum i0 j l hij hil hjl (fun s => (T' s).card)
    omega
  have hsdiff_5 : (M \ Tall).card = 5 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hTall_sub
    omega
  have hM_pad : ∀ x ∈ M, pad x := fun x hx => (hM_mem x).1 hx
  -- Step A: `T' j` is completely saturated (`∑ a ∈ T' j, |inM a| = 15`).
  obtain ⟨wj, hwj_eq⟩ := Finset.card_eq_one.1 hrj
  have hwjR : wj ∈ R j := by rw [hwj_eq]; exact Finset.mem_singleton_self wj
  have hmwjT' : mate wj ∈ T' j := by
    rw [hT'_eq j ⟨wj, hwjR⟩]; exact (hR_sub j wj hwjR).2
  let PossJ : α → Finset α := fun a =>
    if a = mate wj then ((T' j).erase a).image mate
    else insert (mate wj) (((T' j).erase a).image mate)
  have hinM_sub_PossJ : ∀ a ∈ T' j, inM a ⊆ PossJ a := by
    intro a ha y hy
    rw [hinM_def] at hy
    have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
    have hpy : pad y := hM_pad y hyM
    have hadj : G.Adj y a :=
      ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
    have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
    have hne_ma : y ≠ mate a := fun h =>
      hne_my (by rw [h, (hm a (hT_pad j a (hT'_sub_T j ha))).2.1])
    have hrk : p.rank y a ≤ 5 := (Finset.mem_filter.1 hy).2.2
    dsimp only [PossJ]
    split_ifs with haw
    · rcases hT_closed j wj hwjR a (hT'_sub_T j ha) y hpy hne_ma hadj hrk with hmyT | hyw
      · have hmyT' : mate y ∈ T' j := by rw [hT'_eq j ⟨wj, hwjR⟩]; exact hmyT
        exact Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩
      · exfalso; rw [hyw, ← haw] at hadj; exact G.loopless a hadj
    · rcases hT_closed j wj hwjR a (hT'_sub_T j ha) y hpy hne_ma hadj hrk with hmyT | hyw
      · have hmyT' : mate y ∈ T' j := by rw [hT'_eq j ⟨wj, hwjR⟩]; exact hmyT
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩)
      · rw [hyw]; exact Finset.mem_insert_self _ _
  have hPossJ_sum : ∑ a ∈ T' j, (PossJ a).card ≤ 15 := by
    have hpt : ∀ a ∈ T' j, (PossJ a).card ≤ if a = mate wj then 3 else 4 := by
      intro a ha; dsimp only [PossJ]
      have her : ((T' j).erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, htj]
      have himg : (((T' j).erase a).image mate).card ≤ 3 := Finset.card_image_le.trans (by omega)
      split_ifs
      · exact himg
      · exact (Finset.card_insert_le _ _).trans (by omega)
    have h2 : ∑ a ∈ T' j, (if a = mate wj then 3 else 4) = 15 := by
      rw [← Finset.add_sum_erase _ _ hmwjT', if_pos rfl]
      have h3 : ∑ a ∈ (T' j).erase (mate wj), (if a = mate wj then 3 else 4) =
          ∑ _a ∈ (T' j).erase (mate wj), 4 :=
        Finset.sum_congr rfl fun a ha => if_neg (Finset.mem_erase.1 ha).1
      rw [h3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmwjT', htj]
    exact (Finset.sum_le_sum hpt).trans h2.le
  have hinM_eq_PossJ : ∀ a ∈ T' j, inM a = PossJ a := by
    have hdiff_zero : ∑ a ∈ T' j, (PossJ a \ inM a).card = 0 := by
      have hadd : (∑ a ∈ T' j, (PossJ a \ inM a).card) + ∑ a ∈ T' j, (inM a).card =
          ∑ a ∈ T' j, (PossJ a).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a ha => Finset.card_sdiff_add_card_eq_card (hinM_sub_PossJ a ha)
      omega
    intro a ha
    have h0 : (PossJ a \ inM a).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hdiff_zero.le)
    exact Finset.Subset.antisymm (hinM_sub_PossJ a ha)
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0))
  have hJ_full : ∀ a ∈ T' j, ∀ b ∈ T' j, b ≠ a → mate b ∈ inM a := by
    intro a ha b hb hba
    rw [hinM_eq_PossJ a ha]
    have hmem : mate b ∈ ((T' j).erase a).image mate :=
      Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩
    dsimp only [PossJ]; split_ifs
    · exact hmem
    · exact Finset.mem_insert_of_mem hmem
  have hJ_no_int : ∀ a ∈ T' j, mate a ∉ T' j := by
    intro a ha hma
    have hne : mate a ≠ a := fun h => by
      have hadj := (hm a (hT_pad j a (hT'_sub_T j ha))).2.2.1
      rw [h] at hadj; exact G.loopless a hadj
    have hself_in : mate (mate a) ∈ inM a := hJ_full a ha (mate a) hma hne
    rw [(hm a (hT_pad j a (hT'_sub_T j ha))).2.1, hinM_def] at hself_in
    exact G.loopless a ((SimpleGraph.mem_neighborFinset G a a).1
      (Finset.mem_inter.1 (Finset.mem_filter.1 hself_in).1).1)
  -- Step B: `T' i0` is completely saturated (`∑ x ∈ T' i0, |inM x| = 6`).
  have hI0_full : ∀ x ∈ T' i0, ∀ y ∈ T' i0, y ≠ x → mate y ∈ inM x := by
    have hsub0 : ∀ x ∈ T' i0, inM x ⊆ ((T' i0).erase x).image mate := hinM_sub_ge2 i0 (by omega)
    have hsum_poss0 : ∑ x ∈ T' i0, (((T' i0).erase x).image mate).card ≤ 6 := by
      calc ∑ x ∈ T' i0, (((T' i0).erase x).image mate).card
          ≤ ∑ _x ∈ T' i0, 2 := Finset.sum_le_sum fun x hx => by
            have h1 : (((T' i0).erase x).image mate).card ≤ ((T' i0).erase x).card := Finset.card_image_le
            rw [Finset.card_erase_of_mem hx, hti0] at h1; exact h1
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hti0]
    have hdiff0 : ∑ x ∈ T' i0, ((((T' i0).erase x).image mate) \ inM x).card = 0 := by
      have hadd : (∑ x ∈ T' i0, ((((T' i0).erase x).image mate) \ inM x).card) +
          ∑ x ∈ T' i0, (inM x).card =
          ∑ x ∈ T' i0, (((T' i0).erase x).image mate).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x hx => Finset.card_sdiff_add_card_eq_card (hsub0 x hx)
      omega
    intro x hx y hy hyx
    have h0 : ((((T' i0).erase x).image mate) \ inM x).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hdiff0.le)
    exact (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0))
      (Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨hyx, hy⟩, rfl⟩)
  -- Step C: `T' l` has at most `1` missing incoming arc.
  obtain ⟨wl, hwl_eq⟩ := Finset.card_eq_one.1 hrl
  have hwlR : wl ∈ R l := by rw [hwl_eq]; exact Finset.mem_singleton_self wl
  have hmwlT' : mate wl ∈ T' l := by
    rw [hT'_eq l ⟨wl, hwlR⟩]; exact (hR_sub l wl hwlR).2
  let PossL : α → Finset α := fun a =>
    if a = mate wl then ((T' l).erase a).image mate
    else insert (mate wl) (((T' l).erase a).image mate)
  have hinM_sub_PossL : ∀ a ∈ T' l, inM a ⊆ PossL a := by
    intro a ha y hy
    rw [hinM_def] at hy
    have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
    have hpy : pad y := hM_pad y hyM
    have hadj : G.Adj y a :=
      ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
    have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
    have hne_ma : y ≠ mate a := fun h =>
      hne_my (by rw [h, (hm a (hT_pad l a (hT'_sub_T l ha))).2.1])
    have hrk : p.rank y a ≤ 5 := (Finset.mem_filter.1 hy).2.2
    dsimp only [PossL]
    split_ifs with haw
    · rcases hT_closed l wl hwlR a (hT'_sub_T l ha) y hpy hne_ma hadj hrk with hmyT | hyw
      · have hmyT' : mate y ∈ T' l := by rw [hT'_eq l ⟨wl, hwlR⟩]; exact hmyT
        exact Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩
      · exfalso; rw [hyw, ← haw] at hadj; exact G.loopless a hadj
    · rcases hT_closed l wl hwlR a (hT'_sub_T l ha) y hpy hne_ma hadj hrk with hmyT | hyw
      · have hmyT' : mate y ∈ T' l := by rw [hT'_eq l ⟨wl, hwlR⟩]; exact hmyT
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩)
      · rw [hyw]; exact Finset.mem_insert_self _ _
  have hPossL_sum : ∑ a ∈ T' l, (PossL a).card ≤ 15 := by
    have hpt : ∀ a ∈ T' l, (PossL a).card ≤ if a = mate wl then 3 else 4 := by
      intro a ha; dsimp only [PossL]
      have her : ((T' l).erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, htl]
      have himg : (((T' l).erase a).image mate).card ≤ 3 := Finset.card_image_le.trans (by omega)
      split_ifs
      · exact himg
      · exact (Finset.card_insert_le _ _).trans (by omega)
    have h2 : ∑ a ∈ T' l, (if a = mate wl then 3 else 4) = 15 := by
      rw [← Finset.add_sum_erase _ _ hmwlT', if_pos rfl]
      have h3 : ∑ a ∈ (T' l).erase (mate wl), (if a = mate wl then 3 else 4) =
          ∑ _a ∈ (T' l).erase (mate wl), 4 :=
        Finset.sum_congr rfl fun a ha => if_neg (Finset.mem_erase.1 ha).1
      rw [h3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmwlT', htl]
    exact (Finset.sum_le_sum hpt).trans h2.le
  have hL_miss_le1 : ∑ a ∈ T' l, (PossL a \ inM a).card ≤ 1 := by
    have hadd : (∑ a ∈ T' l, (PossL a \ inM a).card) + ∑ a ∈ T' l, (inM a).card =
        ∑ a ∈ T' l, (PossL a).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Finset.card_sdiff_add_card_eq_card (hinM_sub_PossL a ha)
    omega
  -- Step D: Partition `T' j` into `Uj`, `E0`, `El` and bound each by `1`.
  let Uj : Finset α := (T' j).filter (fun a => mate a ∉ Tall)
  let E0 : Finset α := (T' j).filter (fun a => mate a ∈ T' i0)
  let El : Finset α := (T' j).filter (fun a => mate a ∈ T' l)
  have hcover_Tj : T' j ⊆ Uj ∪ E0 ∪ El := by
    intro a ha
    by_cases hT : mate a ∈ Tall
    · rcases (hTall_mem (mate a)).1 hT with h0 | hj' | hl'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h0⟩))
      · exact absurd hj' (hJ_no_int a ha)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, hl'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, hT⟩))
  have hUj_le1 : Uj.card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < Uj.card)
    obtain ⟨a, haU, b, hbU, hab, ha_ne_mwj⟩ :
        ∃ a ∈ Uj, ∃ b ∈ Uj, a ≠ b ∧ a ≠ mate wj := by
      by_cases hxw : x = mate wj
      · exact ⟨y, hy, x, hx, hxy.symm, fun h => hxy (hxw.trans h.symm)⟩
      · exact ⟨x, hx, y, hy, hxy, hxw⟩
    have haT : a ∈ T' j := (Finset.mem_filter.1 haU).1
    have hma_notTall : mate a ∉ Tall := (Finset.mem_filter.1 haU).2
    have hbT : b ∈ T' j := (Finset.mem_filter.1 hbU).1
    have hmb_notTall : mate b ∉ Tall := (Finset.mem_filter.1 hbU).2
    have haM : a ∈ M := hT'_sub_M j haT
    have hbM : b ∈ M := hT'_sub_M j hbT
    have hmaM : mate a ∈ M := (hM_mem (mate a)).2 (hm a (hM_pad a haM)).1
    have hmbM : mate b ∈ M := (hM_mem (mate b)).2 (hm b (hM_pad b hbM)).1
    have ha_notR : a ∉ Rall := by
      intro haR
      rw [hRall_def] at haR
      obtain ⟨s, hs⟩ : ∃ s : Fin 3, a ∈ R s := by
        rcases Finset.mem_union.1 haR with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      have hmaTs : mate a ∈ T' s := by rw [hT'_eq s ⟨a, hs⟩]; exact (hR_sub s a hs).2
      exact hma_notTall (hT'_sub_Tall s hmaTs)
    have hout_card : (outM a).card = 4 := by rw [houtM_card a haM, if_neg ha_notR]
    have hout_sub : outM a ⊆ (M \ Tall).erase (mate a) := by
      intro z hz
      rw [houtM_def] at hz
      have hzM : z ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hz).1).2
      have hne_ma : z ≠ mate a := (Finset.mem_filter.1 hz).2.1
      have hadj : G.Adj a z :=
        (SimpleGraph.mem_neighborFinset G a z).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hz).1).1
      have hrk : p.rank a z ≤ 5 := (Finset.mem_filter.1 hz).2.2
      refine Finset.mem_erase.2 ⟨hne_ma, Finset.mem_sdiff.2 ⟨hzM, fun hzTall => ?_⟩⟩
      rcases (hTall_mem z).1 hzTall with hz0 | hzj | hzl
      · have ha_in : a ∈ inM z := by
          rw [hinM_def]
          exact Finset.mem_filter.2 ⟨Finset.mem_inter.2
            ⟨(SimpleGraph.mem_neighborFinset G z a).2 hadj.symm, haM⟩, hne_ma, hrk⟩
        have hma_in := hinM_sub_ge2 i0 (by omega) z hz0 ha_in
        obtain ⟨t, ht, hmt⟩ := Finset.mem_image.1 hma_in
        have hma_eq : mate a = t := by
          have := congrArg mate hmt
          rw [(hm t (hT_pad i0 t (hT'_sub_T i0 (Finset.mem_erase.1 ht).2))).2.1] at this
          exact this.symm
        exact hma_notTall (hT'_sub_Tall i0 (hma_eq ▸ (Finset.mem_erase.1 ht).2))
      · have hne_mz : a ≠ mate z := fun h =>
          hne_ma (by rw [h, (hm z (hT_pad j z (hT'_sub_T j hzj))).2.1])
        rcases hT_closed j wj hwjR z (hT'_sub_T j hzj) a (hM_pad a haM) hne_mz hadj hrk with hmaT | haw
        · have hmaT' : mate a ∈ T' j := by rw [hT'_eq j ⟨wj, hwjR⟩]; exact hmaT
          exact hma_notTall (hT'_sub_Tall j hmaT')
        · exact ha_ne_mwj haw
      · have hne_mz : a ≠ mate z := fun h =>
          hne_ma (by rw [h, (hm z (hT_pad l z (hT'_sub_T l hzl))).2.1])
        rcases hT_closed l wl hwlR z (hT'_sub_T l hzl) a (hM_pad a haM) hne_mz hadj hrk with hmaT | haw
        · have hmaT' : mate a ∈ T' l := by rw [hT'_eq l ⟨wl, hwlR⟩]; exact hmaT
          exact hma_notTall (hT'_sub_Tall l hmaT')
        · exact Finset.disjoint_left.1 (hT'_disj j l hjl) haT (haw ▸ hmwlT')
    have hout_eq : outM a = (M \ Tall).erase (mate a) := by
      apply Finset.eq_of_subset_of_card_le hout_sub
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hmaM, hma_notTall⟩), hsdiff_5, hout_card]
    have hmb_in_out : mate b ∈ outM a := by
      rw [hout_eq]
      exact Finset.mem_erase.2 ⟨fun h => hab (hmate_inj b hbM a haM h).symm,
        Finset.mem_sdiff.2 ⟨hmbM, hmb_notTall⟩⟩
    have ha_in_inMb : a ∈ inM (mate b) := by
      rw [houtM_def] at hmb_in_out
      rw [hinM_def]
      have h1 := Finset.mem_filter.1 hmb_in_out
      have h2 := Finset.mem_inter.1 h1.1
      exact Finset.mem_filter.2 ⟨Finset.mem_inter.2
        ⟨(SimpleGraph.mem_neighborFinset G (mate b) a).2
          ((SimpleGraph.mem_neighborFinset G a (mate b)).1 h2.1).symm, haM⟩,
        h1.2.1, h1.2.2⟩
    exact hinM_antisym a haM (mate b) hmbM (hJ_full a haT b hbT hab.symm) ha_in_inMb
  have hE0_le1 : E0.card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, haE, b, hbE, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < E0.card)
    have haT : a ∈ T' j := (Finset.mem_filter.1 haE).1
    have hma0 : mate a ∈ T' i0 := (Finset.mem_filter.1 haE).2
    have hbT : b ∈ T' j := (Finset.mem_filter.1 hbE).1
    have hmb0 : mate b ∈ T' i0 := (Finset.mem_filter.1 hbE).2
    have hma_ne_mb : mate a ≠ mate b := fun h =>
      hab (hmate_inj a (hT'_sub_M j haT) b (hT'_sub_M j hbT) h)
    have h1 : mate b ∈ inM a := hJ_full a haT b hbT hab.symm
    have h2 : mate (mate a) ∈ inM (mate b) := hI0_full (mate b) hmb0 (mate a) hma0 hma_ne_mb
    rw [(hm a (hT_pad j a (hT'_sub_T j haT))).2.1] at h2
    exact hinM_antisym a (hT'_sub_M j haT) (mate b) (hT'_sub_M i0 hmb0) h1 h2
  have hEl_le1 : El.card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, haE, b, hbE, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < El.card)
    have haT : a ∈ T' j := (Finset.mem_filter.1 haE).1
    have hmal : mate a ∈ T' l := (Finset.mem_filter.1 haE).2
    have hbT : b ∈ T' j := (Finset.mem_filter.1 hbE).1
    have hmbl : mate b ∈ T' l := (Finset.mem_filter.1 hbE).2
    have hma_ne_mb : mate a ≠ mate b := fun h =>
      hab (hmate_inj a (hT'_sub_M j haT) b (hT'_sub_M j hbT) h)
    have ha_not_in : a ∉ inM (mate b) := fun h =>
      hinM_antisym a (hT'_sub_M j haT) (mate b) (hT'_sub_M l hmbl) (hJ_full a haT b hbT hab.symm) h
    have hb_not_in : b ∉ inM (mate a) := fun h =>
      hinM_antisym b (hT'_sub_M j hbT) (mate a) (hT'_sub_M l hmal) (hJ_full b hbT a haT hab) h
    have ha_in_Poss : a ∈ PossL (mate b) := by
      have hmem : a ∈ ((T' l).erase (mate b)).image mate :=
        Finset.mem_image.2 ⟨mate a, Finset.mem_erase.2 ⟨hma_ne_mb, hmal⟩,
          (hm a (hT_pad j a (hT'_sub_T j haT))).2.1⟩
      dsimp only [PossL]; split_ifs
      · exact hmem
      · exact Finset.mem_insert_of_mem hmem
    have hb_in_Poss : b ∈ PossL (mate a) := by
      have hmem : b ∈ ((T' l).erase (mate a)).image mate :=
        Finset.mem_image.2 ⟨mate b, Finset.mem_erase.2 ⟨hma_ne_mb.symm, hmbl⟩,
          (hm b (hT_pad j b (hT'_sub_T j hbT))).2.1⟩
      dsimp only [PossL]; split_ifs
      · exact hmem
      · exact Finset.mem_insert_of_mem hmem
    have hc1 : 1 ≤ (PossL (mate b) \ inM (mate b)).card :=
      Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨ha_in_Poss, ha_not_in⟩⟩
    have hc2 : 1 ≤ (PossL (mate a) \ inM (mate a)).card :=
      Finset.card_pos.2 ⟨b, Finset.mem_sdiff.2 ⟨hb_in_Poss, hb_not_in⟩⟩
    have hpair_sub : ({mate b, mate a} : Finset α) ⊆ T' l := by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx2
      · exact hmbl
      · rw [Finset.mem_singleton.1 hx2]; exact hmal
    have h2_le := Finset.sum_le_sum_of_subset (f := fun x => (PossL x \ inM x).card) hpair_sub
    rw [Finset.sum_pair hma_ne_mb.symm] at h2_le
    dsimp only at h2_le
    omega
  have h4_le : (T' j).card ≤ Uj.card + E0.card + El.card := by
    calc (T' j).card
        ≤ (Uj ∪ E0 ∪ El).card := Finset.card_le_card hcover_Tj
      _ ≤ (Uj ∪ E0).card + El.card := Finset.card_union_le _ _
      _ ≤ Uj.card + E0.card + El.card := by have := Finset.card_union_le Uj E0; omega
  omega

/-! ### Shared structural analysis for `k ≥ 4` and the `k = 5` obstruction -/

private theorem card_ge_of_interlocking_trap_obstruction_aux {α : Type*} [Fintype α] [DecidableEq α]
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
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    6 * k - 11 ≤ Fintype.card α ∧ (k = 5 → 21 ≤ Fintype.card α) := by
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
    refine even_card_of_fpf_invol'' M mate ?_ ?_ ?_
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
  have hR_sub_M : ∀ r, R r ⊆ M := fun r w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hR_sub r w hw).1⟩
  have hR_disj : ∀ r s, r ≠ s → Disjoint (R r) (R s) := by
    intro r s hrs
    rw [Finset.disjoint_left]
    intro w hwr hws
    exact Finset.disjoint_left.1 (hT_disj r s hrs) (hR_sub r w hwr).2 (hR_sub s w hws).2
  have hmate_inj : ∀ x ∈ M, ∀ y ∈ M, mate x = mate y → x = y := by
    intro x hx y hy hxy
    have hx' := (hm x (Finset.mem_filter.1 hx).2).2.1
    have hy' := (hm y (Finset.mem_filter.1 hy).2).2.1
    rw [← hx', hxy, hy']
  let Tall : Finset α := T' 0 ∪ T' 1 ∪ T' 2
  have hTall_sub : Tall ⊆ M :=
    Finset.union_subset (Finset.union_subset (hT'_sub_M 0) (hT'_sub_M 1)) (hT'_sub_M 2)
  have hTall_card : Tall.card = (T' 0).card + (T' 1).card + (T' 2).card := by
    rw [Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.2 ⟨hT'_disj 0 2 (by decide), hT'_disj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hT'_disj 0 1 (by decide))]
  have hT'_sub_Tall : ∀ r : Fin 3, T' r ⊆ Tall := by
    intro r; fin_cases r
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  let Rall : Finset α := R 0 ∪ R 1 ∪ R 2
  have hRall_card : Rall.card = (R 0).card + (R 1).card + (R 2).card := by
    rw [Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.2 ⟨hR_disj 0 2 (by decide), hR_disj 1 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hR_disj 0 1 (by decide))]
  have hRall_sub : Rall ⊆ M :=
    Finset.union_subset (Finset.union_subset (hR_sub_M 0) (hR_sub_M 1)) (hR_sub_M 2)
  have hR_sub_Rall : ∀ r : Fin 3, R r ⊆ Rall := by
    intro r
    fin_cases r
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  -- Step 1: Party degrees and ranks.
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
          rcases fin3_cases_ne' r s hne with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact Or.inr ⟨hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpy⟩⟩
      · rintro ((rfl | rfl) | ⟨hadj, _⟩)
        · exact hbb r
        · have := hbb (r + 2)
          rw [fin3_add_two_add_one''] at this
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
      Finset.card_pair fun h => fin3_add_one_ne_add_two' r (hb h)
    have hc : (G.neighborFinset (b r)).card = 2 + (G.neighborFinset (b r) ∩ M).card := by
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint hdisj_b, hpair_card]
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact ⟨hdeg_eq, hr1, hr2, by omega⟩
  -- Step 2: `|R r| ≤ |T' r|` and `(R r).Nonempty → |T' r| + |R r| ≤ k`.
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
  -- Step 3: Party-pad edge count, oriented top-`k` pad-pad arcs, and slack identity.
  let degB : α → ℕ := fun x => (G.neighborFinset x ∩ B).card
  have hdegB_le3 : ∀ x, degB x ≤ 3 := fun x => by
    dsimp only [degB]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := B))
    omega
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
  let outM : α → Finset α := fun x =>
    (G.neighborFinset x ∩ M).filter fun y => y ≠ mate x ∧ p.rank x y ≤ k
  let inM : α → Finset α := fun x =>
    (G.neighborFinset x ∩ M).filter fun y => x ≠ mate y ∧ p.rank y x ≤ k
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
    by_cases hxR : x ∈ Rall
    · rw [if_pos hxR]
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
          · exfalso; exact hxR (hR_sub_Rall s hxs)
        · rintro ⟨⟨hadj, _⟩, hne, hle⟩
          exact ⟨hadj, hne, hle⟩
      rw [← htop_eq, htopX_card]
  have hdeg_split : ∀ x ∈ M, 1 + degB x + (outM x).card + (inM x).card ≤ 2 * k := by
    intro x hxM
    have hpx : pad x := (Finset.mem_filter.1 hxM).2
    have hmx := hm x hpx
    have hsub : ({mate x} : Finset α) ∪ (G.neighborFinset x ∩ B) ∪ outM x ∪ inM x ⊆
        G.neighborFinset x := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      · intro y hy; rw [Finset.mem_singleton.1 hy]
        exact (SimpleGraph.mem_neighborFinset G x (mate x)).2 hmx.2.2.1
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
      · have hadj : G.Adj x y :=
          (SimpleGraph.mem_neighborFinset G x y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hout).1).1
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
  -- Antisymmetry of `inM`: `y ∈ inM x → x ∈ inM y → False`.
  have hinM_antisym : ∀ x ∈ M, ∀ y ∈ M, y ∈ inM x → x ∈ inM y → False := by
    intro x hxM y hyM hyx hxy
    have hpx : pad x := (Finset.mem_filter.1 hxM).2
    have hpy : pad y := (Finset.mem_filter.1 hyM).2
    have hadj : G.Adj x y :=
      (SimpleGraph.mem_neighborFinset G x y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hyx).1).1
    have hne : y ≠ mate x := (Finset.mem_filter.1 hxy).2.1
    have hrx : p.rank x y ≤ k := (Finset.mem_filter.1 hxy).2.2
    have hry : p.rank y x ≤ k := (Finset.mem_filter.1 hyx).2.2
    rcases hlow x y hpx hadj hne hrx with ⟨_, hgt⟩ | ⟨r, rfl, _⟩
    · omega
    · exact hpb (b r) r hpy rfl
  let s : α → ℕ := fun x => 2 * k - (1 + degB x + (outM x).card + (inM x).card)
  let u : Fin 3 → ℕ := fun r => ∑ a ∈ T' r, s a
  let db : Fin 3 → ℕ := fun r => ∑ a ∈ T' r, degB a
  let q : Fin 3 → ℕ := fun r => (T' r ∩ Rall).card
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
  -- Exact trap balance: `u r + db r + ∑ a ∈ T' r, |inM a| = |T' r| * k + q r`.
  have htrap_eq : ∀ r : Fin 3,
      u r + db r + ∑ a ∈ T' r, (inM a).card = (T' r).card * k + q r := by
    intro r
    have hpt : ∀ a ∈ T' r, s a + degB a + (inM a).card = k + if a ∈ Rall then 1 else 0 := by
      intro a ha
      have haM : a ∈ M := hT'_sub_M r ha
      have hout_a := houtM_card a haM
      have hseq : s a + (1 + degB a + (outM a).card + (inM a).card) = 2 * k :=
        Nat.sub_add_cancel (hdeg_split a haM)
      split_ifs at hout_a ⊢ <;> omega
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hq_eq : (∑ a ∈ T' r, if a ∈ Rall then 1 else 0) = q r := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
    rw [hq_eq] at hsum
    exact hsum
  -- Step 4: Strict trap closure when `2 ≤ |R r|`.
  have hinM_sub_ge2 : ∀ r : Fin 3, 2 ≤ (R r).card → ∀ a ∈ T' r,
      inM a ⊆ ((T' r).erase a).image mate := by
    intro r hr2 a ha y hy
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.1 (by omega : 1 < (R r).card)
    have hmw12 : mate w1 ≠ mate w2 := fun h =>
      hw12 (hmate_inj w1 (hR_sub_M r hw1) w2 (hR_sub_M r hw2) h)
    have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
    have hpy : pad y := (Finset.mem_filter.1 hyM).2
    have hadj : G.Adj y a :=
      ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
    have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
    have hne_ma : y ≠ mate a := fun h =>
      hne_my (by rw [h, (hm a (hT_pad r a (hT'_sub_T r ha))).2.1])
    have hrk : p.rank y a ≤ k := (Finset.mem_filter.1 hy).2.2
    have hc1 := hT_closed r w1 hw1 a (hT'_sub_T r ha) y hpy hne_ma hadj hrk
    have hc2 := hT_closed r w2 hw2 a (hT'_sub_T r ha) y hpy hne_ma hadj hrk
    have hmyT : mate y ∈ T r := by
      rcases hc1 with h | h1
      · exact h
      · rcases hc2 with h | h2
        · exact h
        · exact absurd (h1.symm.trans h2) hmw12
    have hmyT' : mate y ∈ T' r := by dsimp only [T']; rw [if_pos ⟨w1, hw1⟩]; exact hmyT
    exact Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩
  have htrap_d : ∀ r : Fin 3, 2 ≤ (R r).card →
      (T' r).card * (k + 1) + q r ≤ db r + (T' r).card * (T' r).card + u r := by
    intro r hr2
    have hsum_in : ∑ a ∈ T' r, (inM a).card + (T' r).card ≤ (T' r).card * (T' r).card := by
      have hpt : ∀ a ∈ T' r, (inM a).card + 1 ≤ (T' r).card := fun a ha => by
        have h1 := Finset.card_le_card (hinM_sub_ge2 r hr2 a ha)
        have h2 : (((T' r).erase a).image mate).card ≤ ((T' r).erase a).card := Finset.card_image_le
        have h3 : ((T' r).erase a).card + 1 = (T' r).card := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega
        omega
      have h := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
      exact h
    have heq := htrap_eq r
    nlinarith
  -- Relaxed trap closure when `|R r| = 1`: `inM a ⊆ Poss r w a` and `∑ |inM a| ≤ |T' r|^2 - 1`.
  have htrap_d1 : ∀ r : Fin 3, (R r).card = 1 →
      (T' r).card * k + 1 + q r ≤ db r + (T' r).card * (T' r).card + u r := by
    intro r hr1
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.1 hr1
    have hwR : w ∈ R r := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hmwT' : mate w ∈ T' r := by
      dsimp only [T']; rw [if_pos ⟨w, hwR⟩]; exact (hR_sub r w hwR).2
    have hpt : ∀ a ∈ T' r, (inM a).card ≤
        if a = mate w then (T' r).card - 1 else (T' r).card := by
      intro a ha
      split_ifs with haw
      · have hsub : inM a ⊆ ((T' r).erase a).image mate := by
          intro y hy
          have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
          have hpy : pad y := (Finset.mem_filter.1 hyM).2
          have hadj : G.Adj y a :=
            ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
          have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
          have hne_ma : y ≠ mate a := fun h =>
            hne_my (by rw [h, (hm a (hT_pad r a (hT'_sub_T r ha))).2.1])
          have hrk : p.rank y a ≤ k := (Finset.mem_filter.1 hy).2.2
          rcases hT_closed r w hwR a (hT'_sub_T r ha) y hpy hne_ma hadj hrk with hmyT | hyw
          · have hmyT' : mate y ∈ T' r := by dsimp only [T']; rw [if_pos ⟨w, hwR⟩]; exact hmyT
            exact Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩
          · exfalso; rw [hyw, ← haw] at hadj; exact G.loopless a hadj
        have h1 := Finset.card_le_card hsub
        have h2 : (((T' r).erase a).image mate).card ≤ ((T' r).erase a).card := Finset.card_image_le
        rw [Finset.card_erase_of_mem ha] at h2
        omega
      · have hsub : inM a ⊆ insert (mate w) (((T' r).erase a).image mate) := by
          intro y hy
          have hyM : y ∈ M := (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).2
          have hpy : pad y := (Finset.mem_filter.1 hyM).2
          have hadj : G.Adj y a :=
            ((SimpleGraph.mem_neighborFinset G a y).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hy).1).1).symm
          have hne_my : a ≠ mate y := (Finset.mem_filter.1 hy).2.1
          have hne_ma : y ≠ mate a := fun h =>
            hne_my (by rw [h, (hm a (hT_pad r a (hT'_sub_T r ha))).2.1])
          have hrk : p.rank y a ≤ k := (Finset.mem_filter.1 hy).2.2
          rcases hT_closed r w hwR a (hT'_sub_T r ha) y hpy hne_ma hadj hrk with hmyT | hyw
          · have hmyT' : mate y ∈ T' r := by dsimp only [T']; rw [if_pos ⟨w, hwR⟩]; exact hmyT
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨mate y, Finset.mem_erase.2 ⟨hne_my.symm, hmyT'⟩, (hm y hpy).2.1⟩)
          · rw [hyw]; exact Finset.mem_insert_self _ _
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le (mate w) (((T' r).erase a).image mate)
        have h3 : (((T' r).erase a).image mate).card ≤ ((T' r).erase a).card := Finset.card_image_le
        have h4 : ((T' r).erase a).card + 1 = (T' r).card := by
          rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.2 ⟨a, ha⟩; omega
        omega
    have hsum := Finset.sum_le_sum hpt
    have hpos_t : 1 ≤ (T' r).card := Finset.card_pos.2 ⟨mate w, hmwT'⟩
    have hrhs : (∑ a ∈ T' r, if a = mate w then (T' r).card - 1 else (T' r).card) + 1 =
        (T' r).card * (T' r).card := by
      rw [← Finset.add_sum_erase _ _ hmwT', if_pos rfl]
      have hcongr : ∑ a ∈ (T' r).erase (mate w), (if a = mate w then (T' r).card - 1 else (T' r).card) =
          ∑ _a ∈ (T' r).erase (mate w), (T' r).card :=
        Finset.sum_congr rfl fun a ha => if_neg (Finset.mem_erase.1 ha).1
      rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmwT']
      have : ((T' r).card - 1) * (T' r).card + (T' r).card = (T' r).card * (T' r).card := by
        cases h : (T' r).card with
        | zero => omega
        | succ n => simp only [Nat.add_sub_cancel]; exact (Nat.succ_mul n (n + 1)).symm
      omega
    have heq := htrap_eq r
    omega
  have hdb_a : ∀ r : Fin 3, db r ≤ 3 * (T' r).card := fun r => by
    calc db r = ∑ a ∈ T' r, degB a := rfl
      _ ≤ ∑ _a ∈ T' r, 3 := Finset.sum_le_sum fun a _ => hdegB_le3 a
      _ = 3 * (T' r).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 5: No-hijack slot bound on `b (r + 1)` with overlap correction `q r`.
  have hdb_b : ∀ r : Fin 3, db r + (R (r + 1)).card ≤ 2 * (T' r).card + (k - 1) + q r := by
    intro r
    let A : Finset α := G.neighborFinset (b (r + 1)) ∩ T' r
    let C : Finset α := R (r + 1)
    let S : Finset α := A ∪ C
    have hS_img : S.image (p.rank (b (r + 1))) ⊆ Finset.Icc (k + 2) (2 * k) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
      have hdeg1 := (hbr_ranks (r + 1)).1
      have hr1 := (hbr_ranks (r + 1)).2.1
      have hr2 := (hbr_ranks (r + 1)).2.2.1
      have hself1 := p.rank_self (b (r + 1))
      have hadj2 : G.Adj (b (r + 1)) (b (r + 1 + 2)) := by
        have := hbb (r + 1 + 2)
        rw [fin3_add_two_add_one''] at this
        exact this.symm
      rcases Finset.mem_union.1 hx with hT | hR
      · have hadj : G.Adj (b (r + 1)) x :=
          (SimpleGraph.mem_neighborFinset G (b (r + 1)) x).1 (Finset.mem_inter.1 hT).1
        have haT : x ∈ T r := hT'_sub_T r (Finset.mem_inter.1 hT).2
        have hlo := hT_no_hijack r x haT hadj
        have hhi := p.rank_lt_self hadj
        have hne : x ≠ b (r + 1 + 2) := hpb x (r + 1 + 2) (hT_pad r x haT)
        have hne_rk : p.rank (b (r + 1)) x ≠ k + 1 := fun heq =>
          hne (p.rank_inj (b (r + 1)) x (b (r + 1 + 2)) hadj hadj2 (by omega))
        rw [fin3_add_one_add_one''] at hr1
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
    have hS_le : S.card ≤ k - 1 := by
      have h1 := Finset.card_le_card hS_img
      rw [hS_inj, Nat.card_Icc] at h1
      omega
    have hAC_inter_le : (A ∩ C).card ≤ q r := by
      refine Finset.card_le_card fun x hx => ?_
      have hxA : x ∈ A := (Finset.mem_inter.1 hx).1
      have hxC : x ∈ C := (Finset.mem_inter.1 hx).2
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hxA).2, hR_sub_Rall (r + 1) hxC⟩
    have hAC_le : A.card + (R (r + 1)).card ≤ (k - 1) + q r := by
      have hinc := Finset.card_union_add_card_inter A C
      change S.card + (A ∩ C).card = A.card + (R (r + 1)).card at hinc
      omega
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
    have hcnt : (∑ a ∈ T' r, if G.Adj (b (r + 1)) a then 1 else 0) = A.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext a; simp [A, SimpleGraph.mem_neighborFinset, and_comm]
    change db r ≤ 2 * (T' r).card + (∑ a ∈ T' r, if G.Adj (b (r + 1)) a then 1 else 0) at hsum_db
    omega
  -- Total party-pad edge bound with overlap correction:
  -- `db 0 + db 1 + db 2 + |Rall| ≤ 6 * k - 6 + (q 0 + q 1 + q 2)`.
  have hdb_tot : db 0 + db 1 + db 2 + ((R 0).card + (R 1).card + (R 2).card) ≤
      6 * k - 6 + (q 0 + q 1 + q 2) := by
    have hdisj : Disjoint Tall (Rall \ Tall) := Finset.disjoint_sdiff
    have hsub : Tall ∪ (Rall \ Tall) ⊆ M :=
      Finset.union_subset hTall_sub (Finset.sdiff_subset.trans hRall_sub)
    have h1 := Finset.sum_le_sum_of_subset (f := degB) hsub
    rw [Finset.sum_union hdisj, hsum_degB] at h1
    have hT_sum : ∑ x ∈ Tall, degB x = db 0 + db 1 + db 2 := by
      rw [Finset.sum_union
            (Finset.disjoint_union_left.2 ⟨hT'_disj 0 2 (by decide), hT'_disj 1 2 (by decide)⟩),
          Finset.sum_union (hT'_disj 0 1 (by decide))]
    have hR_sum : (Rall \ Tall).card ≤ ∑ x ∈ Rall \ Tall, degB x := by
      calc (Rall \ Tall).card = ∑ _x ∈ Rall \ Tall, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ Rall \ Tall, degB x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxR : x ∈ Rall := (Finset.mem_sdiff.1 hx).1
            obtain ⟨r, hr⟩ : ∃ r : Fin 3, x ∈ R r := by
              rcases Finset.mem_union.1 hxR with h01 | h2
              · rcases Finset.mem_union.1 h01 with h0 | h1
                · exact ⟨0, h0⟩
                · exact ⟨1, h1⟩
              · exact ⟨2, h2⟩
            exact Finset.card_pos.2 ⟨b r, Finset.mem_inter.2
              ⟨(SimpleGraph.mem_neighborFinset G x (b r)).2 (hR_good r x hr).1,
               Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩⟩⟩
    have hTR_inter : (Tall ∩ Rall).card = q 0 + q 1 + q 2 := by
      have heq : Tall ∩ Rall = (T' 0 ∩ Rall) ∪ (T' 1 ∩ Rall) ∪ (T' 2 ∩ Rall) := by
        simp only [Tall, Finset.union_inter_distrib_right]
      rw [heq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact (hT'_disj 0 1 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left
      · exact Finset.disjoint_union_left.2
          ⟨(hT'_disj 0 2 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left,
           (hT'_disj 1 2 (by decide)).mono Finset.inter_subset_left Finset.inter_subset_left⟩
    have hsdiff : (Rall \ Tall).card + (Rall ∩ Tall).card = Rall.card :=
      Finset.card_sdiff_add_card_inter Rall Tall
    rw [Finset.inter_comm] at hsdiff
    omega
  -- Part 1: `3 * k - 7 ≤ m`, hence `6 * k - 11 ≤ Fintype.card α`.
  have hm_ge : 3 * k - 7 ≤ m :=
    interlocking_arith_min k m (R 0).card (R 1).card (R 2).card
      (T' 0).card (T' 1).card (T' 2).card (q 0) (q 1) (q 2)
      (db 0) (db 1) (db 2) (u 0) (u 1) (u 2) hk hslack
      (fun h => ⟨hR_le_T' 0, htr_le_k 0 (Finset.card_pos.1 (by omega)), htrap_d 0 h, hdb_a 0, hdb_b 0⟩)
      (fun h => ⟨hR_le_T' 1, htr_le_k 1 (Finset.card_pos.1 (by omega)), htrap_d 1 h, hdb_a 1, hdb_b 1⟩)
      (fun h => ⟨hR_le_T' 2, htr_le_k 2 (Finset.card_pos.1 (by omega)), htrap_d 2 h, hdb_a 2, hdb_b 2⟩)
  have hcard_le : (B ∪ M).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hBM_disj, hBcard, hMcard] at hcard_le
  refine ⟨by omega, fun hk5 => ?_⟩
  -- Part 2 (`k = 5`): rule out `m = 8` (`|B ∪ M| = 19`), forcing `9 ≤ m` and `21 ≤ Fintype.card α`.
  by_contra hlt21
  subst hk5
  have hm8 : m = 8 := by omega
  have hM16 : M.card = 16 := by omega
  have hparams := k5_m8_unique_params
    (R 0).card (R 1).card (R 2).card (T' 0).card (T' 1).card (T' 2).card
    (q 0) (q 1) (q 2) (db 0) (db 1) (db 2) (u 0) (u 1) (u 2)
    (by omega) (by omega)
    (fun h => ⟨hR_le_T' 0, by have := htr_le_k 0 (Finset.card_pos.1 h); omega⟩)
    (fun h => ⟨hR_le_T' 1, by have := htr_le_k 1 (Finset.card_pos.1 h); omega⟩)
    (fun h => ⟨hR_le_T' 2, by have := htr_le_k 2 (Finset.card_pos.1 h); omega⟩)
    (fun h => ⟨by have := htrap_d 0 h; omega, by have := hdb_b 0; simp only [Fin.reduceAdd] at this; omega⟩)
    (fun h => ⟨by have := htrap_d 1 h; omega, by have := hdb_b 1; simp only [Fin.reduceAdd] at this; omega⟩)
    (fun h => ⟨by have := htrap_d 2 h; omega, by have := hdb_b 2; simp only [Fin.reduceAdd] at this; omega⟩)
    (fun h => by have := htrap_d1 0 h; omega)
    (fun h => by have := htrap_d1 1 h; omega)
    (fun h => by have := htrap_d1 2 h; omega)
    (hdb_a 0) (hdb_a 1) (hdb_a 2)
  have run_kill : ∀ (i0 j l : Fin 3), i0 ≠ j → i0 ≠ l → j ≠ l →
      (R i0).card = 2 → (R j).card = 1 → (R l).card = 1 →
      (T' i0).card = 3 → (T' j).card = 4 → (T' l).card = 4 →
      u i0 = 0 → u j = 0 → u l = 0 →
      db i0 = 9 → q i0 = 0 → db j = 5 + q j → db l ≤ 6 + q l → False := by
    intro i0 j l hij hil hjl hri0 hrj hrl hti0 htj htl hui0 huj hul hdbi0 hqi0 hdbj hdbl
    exact k5_kill_211 G p pad mate T R hm hT_pad hR_sub hT_closed
      M (fun x => by simp [M]) hM16 T' (fun r hr => by dsimp only [T']; rw [if_pos hr])
      hT'_sub_T hT'_sub_M hT'_disj Tall rfl hTall_sub hTall_card hT'_sub_Tall
      Rall rfl hmate_inj outM inM (fun _ => rfl) (fun _ => rfl) houtM_card hinM_antisym
      hinM_sub_ge2 i0 j l hij hil hjl hri0 hrj hrl hti0 htj htl
      (by have := htrap_eq i0; omega) (by have := htrap_eq j; omega) (by have := htrap_eq l; omega)
  rcases hparams with
    ⟨hr0, hr1, hr2, ht0, ht1, ht2, hu0, hu1, hu2, hdb0, hq0, hsum12⟩ |
    ⟨hr1, hr2, hr0, ht1, ht2, ht0, hu1, hu2, hu0, hdb1, hq1, hsum20⟩ |
    ⟨hr2, hr0, hr1, ht2, ht0, ht1, hu2, hu0, hu1, hdb2, hq2, hsum01⟩
  · have hd1 : 5 + q 1 ≤ db 1 := by have := htrap_d1 1 hr1; rw [ht1] at this; omega
    have hd2 : 5 + q 2 ≤ db 2 := by have := htrap_d1 2 hr2; rw [ht2] at this; omega
    by_cases h1 : db 1 = 5 + q 1
    · exact run_kill 0 1 2 (by decide) (by decide) (by decide)
        hr0 hr1 hr2 ht0 ht1 ht2 hu0 hu1 hu2 hdb0 hq0 h1 (by omega)
    · exact run_kill 0 2 1 (by decide) (by decide) (by decide)
        hr0 hr2 hr1 ht0 ht2 ht1 hu0 hu2 hu1 hdb0 hq0 (by omega) (by omega)
  · have hd2 : 5 + q 2 ≤ db 2 := by have := htrap_d1 2 hr2; rw [ht2] at this; omega
    have hd0 : 5 + q 0 ≤ db 0 := by have := htrap_d1 0 hr0; rw [ht0] at this; omega
    by_cases h2 : db 2 = 5 + q 2
    · exact run_kill 1 2 0 (by decide) (by decide) (by decide)
        hr1 hr2 hr0 ht1 ht2 ht0 hu1 hu2 hu0 hdb1 hq1 h2 (by omega)
    · exact run_kill 1 0 2 (by decide) (by decide) (by decide)
        hr1 hr0 hr2 ht1 ht0 ht2 hu1 hu0 hu2 hdb1 hq1 (by omega) (by omega)
  · have hd0 : 5 + q 0 ≤ db 0 := by have := htrap_d1 0 hr0; rw [ht0] at this; omega
    have hd1 : 5 + q 1 ≤ db 1 := by have := htrap_d1 1 hr1; rw [ht1] at this; omega
    by_cases h0 : db 0 = 5 + q 0
    · exact run_kill 2 0 1 (by decide) (by decide) (by decide)
        hr2 hr0 hr1 ht2 ht0 ht1 hu2 hu0 hu1 hdb2 hq2 h0 (by omega)
    · exact run_kill 2 1 0 (by decide) (by decide) (by decide)
        hr2 hr1 hr0 ht2 ht1 ht0 hu2 hu1 hu0 hdb2 hq2 (by omega) (by omega)

/-! ### Main theorems -/

/-- **Vertex-order lower bound for interlocking multi-trap obstructions.**
If a finite simple graph `G` with maximum degree at most `2 * k` (`k ≥ 4`) admits a preference
profile satisfying the hypotheses of `not_isKStable_of_interlocking_traps` (without `hT_disj_mate`
and with relaxed trap closure `mate y ∈ T r ∨ y = mate w`), then `6 * k - 11 ≤ Fintype.card α`.
Thus `InterlockingTight.G k` (`6 * k - 11` vertices, `k = 4` and `k ≥ 6`) attains the exact
minimum possible order among all such obstructions. -/
theorem card_ge_of_interlocking_trap_obstruction {α : Type*} [Fintype α] [DecidableEq α]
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
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ k)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + k ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ k →
      (pad y ∧ k < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + k ≤ p.rank (b r) w ∧ p.rank a (b r) + k ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ k →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + k ≤ p.rank (b (r + 1)) a) :
    6 * k - 11 ≤ Fintype.card α :=
  (card_ge_of_interlocking_trap_obstruction_aux G p k hk hdeg b hb pad mate T R
    hbb hb1 hb2 hbn hpb hm hself hT_pad hT_disj hR_sub hR_good hR_low hlow hT_block
    hT_closed hT_no_hijack).1

/-- **Exact `k = 5` obstruction for interlocking multi-trap profiles.**
No finite simple graph `G` with maximum degree at most `10` on fewer than `21` vertices admits a
preference profile satisfying `not_isKStable_of_interlocking_traps` at `k = 5`. Thus the omission
of `k = 5` from the `(6k - 11)`-vertex family `InterlockingTight.G k` is forced by the
interlocking multi-trap hypotheses, and `SmallTight.G 5` (`21` vertices) attains the exact minimum
possible order at `k = 5`. -/
theorem card_ge_of_interlocking_trap_obstruction_five {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G)
    (hdeg : ∀ v, G.degree v ≤ 10)
    (b : Fin 3 → α) (hb : Function.Injective b)
    (pad : α → Prop) (mate : α → α)
    (T R : Fin 3 → Finset α)
    (hbb : ∀ r, G.Adj (b r) (b (r + 1)))
    (hb1 : ∀ r, p.rank (b r) (b (r + 1)) + 5 ≤ p.rank (b r) (b (r + 2)))
    (hb2 : ∀ r, p.rank (b r) (b (r + 2)) + 5 ≤ p.rank (b r) (b r))
    (hbn : ∀ r y, G.Adj (b r) y → (∃ s, y = b s) ∨ pad y)
    (hpb : ∀ x r, pad x → x ≠ b r)
    (hm : ∀ x, pad x →
      pad (mate x) ∧ mate (mate x) = x ∧ G.Adj x (mate x) ∧ p.rank x (mate x) = 1)
    (hself : ∀ x, pad x → 5 < p.rank x x)
    (hT_pad : ∀ r, ∀ a ∈ T r, pad a)
    (hT_disj : ∀ r s, r ≠ s → Disjoint (T r) (T s))
    (hR_sub : ∀ r, ∀ w ∈ R r, pad w ∧ mate w ∈ T r)
    (hR_good : ∀ r, ∀ w ∈ R r, G.Adj w (b r) ∧ p.rank w (b r) ≤ 5)
    (hR_low : ∀ r, ∀ w ∈ R r, p.rank (b r) (b (r + 1)) + 5 ≤ p.rank (b r) w)
    (hlow : ∀ x y, pad x → G.Adj x y → y ≠ mate x → p.rank x y ≤ 5 →
      (pad y ∧ 5 < p.rank y x) ∨ (∃ r : Fin 3, y = b r ∧ x ∈ R r))
    (hT_block : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r,
      G.Adj (b r) a ∧ p.rank (b r) a + 5 ≤ p.rank (b r) w ∧ p.rank a (b r) + 5 ≤ p.rank a a)
    (hT_closed : ∀ r, ∀ w ∈ R r, ∀ a ∈ T r, ∀ y, pad y → y ≠ mate a → G.Adj y a → p.rank y a ≤ 5 →
      mate y ∈ T r ∨ y = mate w)
    (hT_no_hijack : ∀ r, ∀ a ∈ T r, G.Adj (b (r + 1)) a →
      p.rank (b (r + 1)) (b (r + 2)) + 5 ≤ p.rank (b (r + 1)) a) :
    21 ≤ Fintype.card α :=
  (card_ge_of_interlocking_trap_obstruction_aux G p 5 (by omega) hdeg b hb pad mate T R
    hbb hb1 hb2 hbn hpb hm hself hT_pad hT_disj hR_sub hR_good hR_low hlow hT_block
    hT_closed hT_no_hijack).2 rfl

end Roommates
