import Convergence.Defs
import Mathlib.Tactic.FinCases

/-!
# Strict non-monotonicity of weak `k`-convergence (Theorem 4)

Unlike strong `k`-convergence (which is monotone in `k` because every `(k+1)`-blocking step is
a `k`-blocking step), **weak `k`-convergence is NOT monotone in `k`**: increasing the switching
cost `k` can destroy escape moves out of a cycle and trap the dynamics!

We prove two strict non-monotonicity theorems with explicit, human-verifiable witnesses:
1. `exists_nonmonotone_weakConverges`: on `K_6`, there is a strict profile `p6` such that
   `WeakConverges ⊤ p6.rank 1`, `¬ WeakConverges ⊤ p6.rank 2`, and `WeakConverges ⊤ p6.rank 3`.
2. `exists_nonmonotone_weakConvergesFromEmpty`: on `K_8`, there is a strict profile `p8` such that
   `WeakConvergesFromEmpty ⊤ p8.rank 1`, `WeakConvergesFromEmpty ⊤ p8.rank 2`,
   `¬ WeakConvergesFromEmpty ⊤ p8.rank 3` (even though a `3`-stable matching exists!), and
   `WeakConvergesFromEmpty ⊤ p8.rank 4`.

Imports all core convergence definitions directly from `Convergence.Defs`.
-/

namespace Roommates.Convergence.NonMonotone

section Core

variable {α : Type*} [DecidableEq α]

private theorem isAcceptable_top {n : ℕ} (μ : Matching (Fin n)) :
    IsAcceptable (⊤ : SimpleGraph (Fin n)) μ := fun x => by
  by_cases h : μ.val x = x
  · exact Or.inl h
  · exact Or.inr (Ne.symm h)

private def matching_of_invol {n : ℕ} (f : Fin n → Fin n) (hf : Function.Involutive f) :
    Matching (Fin n) :=
  ⟨hf.toPerm f, hf⟩

end Core

section WitnessK6

/-- Rank table for the `K_6` non-monotonicity witness:
* `0: 1 > 3 > 2 > 4 > 5`
* `1: 2 > 4 > 0 > 3 > 5`
* `2: 0 > 4 > 1 > 3 > 5`
* `3: 0 > 4 > 5 > 1 > 2`
* `4: 3 > 5 > 0 > 1 > 2`
* `5: 4 > 3 > 0 > 1 > 2` -/
private def r6 : Fin 6 → Fin 6 → ℕ
  | ⟨0, _⟩, j => match j.val with | 0 => 6 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 5
  | ⟨1, _⟩, j => match j.val with | 0 => 3 | 1 => 6 | 2 => 1 | 3 => 4 | 4 => 2 | _ => 5
  | ⟨2, _⟩, j => match j.val with | 0 => 1 | 1 => 3 | 2 => 6 | 3 => 4 | 4 => 2 | _ => 5
  | ⟨3, _⟩, j => match j.val with | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 2 | _ => 3
  | ⟨4, _⟩, j => match j.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 1 | 4 => 6 | _ => 2
  | ⟨5, _⟩, j => match j.val with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 2 | 4 => 1 | _ => 6

private theorem deg_top_fin6 (i : Fin 6) : (⊤ : SimpleGraph (Fin 6)).degree i = 5 := by
  fin_cases i <;> decide

private def p6 : GraphProfile (⊤ : SimpleGraph (Fin 6)) where
  rank := r6
  rank_pos := fun i j _ => by fin_cases i <;> fin_cases j <;> decide
  rank_le := fun i j h => by
    rw [deg_top_fin6]; fin_cases i <;> fin_cases j <;> simp_all [r6]
  rank_inj := fun i j1 j2 h1 h2 heq => by
    fin_cases i <;> fin_cases j1 <;> fin_cases j2 <;> simp_all [r6]
  rank_self := fun i => by rw [deg_top_fin6]; fin_cases i <;> decide

/-- Target `1`-stable matching on `K_6`: `{0, 3}, {1, 2}, {4, 5}`. -/
private def target6Fun : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩
  | ⟨4, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩

private theorem target6Fun_invol : Function.Involutive target6Fun := by
  intro x; fin_cases x <;> rfl

private def target6 : Matching (Fin 6) := matching_of_invol target6Fun target6Fun_invol

private theorem target6_isKStable_one :
    IsKStable (⊤ : SimpleGraph (Fin 6)) p6.rank 1 target6 := by
  refine ⟨isAcceptable_top target6, fun i j hb => ?_⟩
  have h1 := hb.2.2.1; have h2 := hb.2.2.2; have hne := hb.1
  fin_cases i <;> fin_cases j <;>
    simp_all [p6, r6, target6, matching_of_invol, target6Fun]

/-- Case 1 for `K_6`, `k = 1`: from any matching with `μ 0 = 3`, reach `target6` in `≤ 2` moves. -/
private theorem k6_reach_of_m0_eq_3 (μ : Matching (Fin 6)) (h03 : μ.val 0 = 3) :
    KReachable (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ target6 := by
  -- Sub-helper: once `μ 0 = 3` and `μ 4 = 5`, `{1, 2}` either match or both single → `target6`
  have h_done : ∀ m : Matching (Fin 6), m.val 0 = 3 → m.val 4 = 5 →
      KReachable (⊤ : SimpleGraph (Fin 6)) p6.rank 1 m target6 := by
    intro m hm0 hm4
    have hm3 : m.val 3 = 0 := by rw [← hm0, m.2]
    have hm5 : m.val 5 = 4 := by rw [← hm4, m.2]
    have hm1_cases : m.val 1 = 1 ∨ m.val 1 = 2 := by
      have h10 : m.val 1 ≠ 0 := fun h => by have := congrArg m.val h; rw [m.2, hm0] at this; exact absurd this (by decide)
      have h13 : m.val 1 ≠ 3 := fun h => by have := congrArg m.val h; rw [m.2, hm3] at this; exact absurd this (by decide)
      have h14 : m.val 1 ≠ 4 := fun h => by have := congrArg m.val h; rw [m.2, hm4] at this; exact absurd this (by decide)
      have h15 : m.val 1 ≠ 5 := fun h => by have := congrArg m.val h; rw [m.2, hm5] at this; exact absurd this (by decide)
      generalize hv : m.val 1 = v at h10 h13 h14 h15; fin_cases v <;> simp_all
    rcases hm1_cases with hm1 | hm1
    · have hm2 : m.val 2 = 2 := by
        have h20 : m.val 2 ≠ 0 := fun h => by have := congrArg m.val h; rw [m.2, hm0] at this; exact absurd this (by decide)
        have h21 : m.val 2 ≠ 1 := fun h => by have := congrArg m.val h; rw [m.2, hm1] at this; exact absurd this (by decide)
        have h23 : m.val 2 ≠ 3 := fun h => by have := congrArg m.val h; rw [m.2, hm3] at this; exact absurd this (by decide)
        have h24 : m.val 2 ≠ 4 := fun h => by have := congrArg m.val h; rw [m.2, hm4] at this; exact absurd this (by decide)
        have h25 : m.val 2 ≠ 5 := fun h => by have := congrArg m.val h; rw [m.2, hm5] at this; exact absurd this (by decide)
        generalize hv : m.val 2 = v at h20 h21 h23 h24 h25; fin_cases v <;> simp_all
      have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 1 m 1 2 :=
        ⟨by decide, by rw [hm1]; decide, by rw [hm1]; decide, by rw [hm2]; decide⟩
      have heq : blockingMove m (by decide) hb.2.1 = target6 := by
        apply Subtype.ext; ext x
        fin_cases x <;>
          simp [blockingMove, blockingMoveFun, target6, matching_of_invol, target6Fun,
            hm0, hm1, hm2, hm3, hm4, hm5]
      exact Relation.ReflTransGen.single ⟨isAcceptable_top m, 1, 2, hb, heq.symm⟩
    · have hm2 : m.val 2 = 1 := by rw [← hm1, m.2]
      have heq : m = target6 := by
        apply Subtype.ext; ext x
        fin_cases x <;>
          simp [target6, matching_of_invol, target6Fun, hm0, hm1, hm2, hm3, hm4, hm5]
      rw [heq]; exact Relation.ReflTransGen.refl
  -- If `μ 4 = 5` we are done; otherwise move `{4, 5}` (valid since `μ 4 ≠ 3`)
  by_cases h45 : μ.val 4 = 5
  · exact h_done μ h03 h45
  · have hm3 : μ.val 3 = 0 := by rw [← h03, μ.2]
    have h43 : μ.val 4 ≠ 3 := fun h => by
      have := congrArg μ.val h; rw [μ.2, hm3] at this; exact absurd this (by decide)
    have h4_rk : 3 ≤ r6 4 (μ.val 4) := by
      generalize hx : μ.val 4 = x at h45 h43
      fin_cases x <;> simp_all [r6]
    have h5_rk : 2 ≤ r6 5 (μ.val 5) := by
      have h54 : μ.val 5 ≠ 4 := fun h => h45 (by rw [← h, μ.2])
      generalize hx : μ.val 5 = x at h54
      fin_cases x <;> simp_all [r6]
    have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ 4 5 :=
      ⟨by decide, h45, by change r6 4 5 + 1 ≤ r6 4 (μ.val 4); have : r6 4 5 = 2 := rfl; omega,
        by change r6 5 4 + 1 ≤ r6 5 (μ.val 5); have : r6 5 4 = 1 := rfl; omega⟩
    let μ₁ := blockingMove μ (by decide) hb.2.1
    have hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ μ₁ :=
      ⟨isAcceptable_top μ, 4, 5, hb, rfl⟩
    have hμ₁_0 : μ₁.val 0 = 3 := by
      have h0_ne_m4 : (0 : Fin 6) ≠ μ.val 4 := fun h => by
        have := congrArg μ.val h; rw [μ.2, h03] at this; exact absurd this (by decide)
      have h0_ne_m5 : (0 : Fin 6) ≠ μ.val 5 := fun h => by
        have := congrArg μ.val h; rw [μ.2, h03] at this; exact absurd this (by decide)
      change blockingMoveFun μ 4 5 0 = 3
      rw [blockingMoveFun, if_neg (by decide), if_neg (by decide),
        if_neg (by rintro (h | h); exact h0_ne_m4 h; exact h0_ne_m5 h), h03]
    have hμ₁_4 : μ₁.val 4 = 5 := by
      change blockingMoveFun μ 4 5 4 = 5; simp [blockingMoveFun]
    exact Relation.ReflTransGen.head hstep (h_done μ₁ hμ₁_0 hμ₁_4)

/-- Case 2 for `K_6`, `k = 1`: from any matching with `μ 0 ≠ 1`, reach `target6`. -/
private theorem k6_reach_of_m0_ne_1 (μ : Matching (Fin 6)) (h01 : μ.val 0 ≠ 1) :
    KReachable (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ target6 := by
  by_cases h03 : μ.val 0 = 3
  · exact k6_reach_of_m0_eq_3 μ h03
  · have h0_rk : 3 ≤ r6 0 (μ.val 0) := by
      generalize hx : μ.val 0 = x at h01 h03
      fin_cases x <;> simp_all [r6]
    have h3_rk : 2 ≤ r6 3 (μ.val 3) := by
      have h30 : μ.val 3 ≠ 0 := fun h => h03 (by rw [← h, μ.2])
      generalize hx : μ.val 3 = x at h30
      fin_cases x <;> simp_all [r6]
    have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ 0 3 :=
      ⟨by decide, h03, by change r6 0 3 + 1 ≤ r6 0 (μ.val 0); have : r6 0 3 = 2 := rfl; omega,
        by change r6 3 0 + 1 ≤ r6 3 (μ.val 3); have : r6 3 0 = 1 := rfl; omega⟩
    let μ₁ := blockingMove μ (by decide) hb.2.1
    have hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ μ₁ :=
      ⟨isAcceptable_top μ, 0, 3, hb, rfl⟩
    have hμ₁_0 : μ₁.val 0 = 3 := by
      change blockingMoveFun μ 0 3 0 = 3; simp [blockingMoveFun]
    exact Relation.ReflTransGen.head hstep (k6_reach_of_m0_eq_3 μ₁ hμ₁_0)

/-- `WeakConverges ⊤ p6.rank 1` holds: every matching reaches `target6` in at most 3 steps! -/
theorem weakConverges_p6_one : WeakConverges (⊤ : SimpleGraph (Fin 6)) p6.rank 1 := by
  intro μ _
  refine ⟨target6, ?_, target6_isKStable_one⟩
  by_cases h01 : μ.val 0 = 1
  · -- Sub-helper: if `μ 0 = 1` and `μ 2 ≠ 4`, move `{1, 2}` → `μ₁ 0 = 0 ≠ 1` → Case 2
    have h_m2_ne_4 : ∀ m : Matching (Fin 6), m.val 0 = 1 → m.val 2 ≠ 4 →
        KReachable (⊤ : SimpleGraph (Fin 6)) p6.rank 1 m target6 := by
      intro m hm0 hm24
      have hm1 : m.val 1 = 0 := by rw [← hm0, m.2]
      have hm20 : m.val 2 ≠ 0 := fun h => by
        have := congrArg m.val h; rw [m.2, hm0] at this; exact absurd this (by decide)
      have hm21 : m.val 2 ≠ 1 := fun h => by
        have := congrArg m.val h; rw [m.2, hm1] at this; exact absurd this (by decide)
      have h2_rk : 4 ≤ r6 2 (m.val 2) := by
        generalize hx : m.val 2 = x at hm20 hm21 hm24
        fin_cases x <;> simp_all [r6]
      have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 1 m 1 2 :=
        ⟨by decide, by rw [hm1]; decide, by rw [hm1]; decide,
          by change r6 2 1 + 1 ≤ r6 2 (m.val 2); have : r6 2 1 = 3 := rfl; omega⟩
      let m₁ := blockingMove m (by decide) hb.2.1
      have hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 1 m m₁ :=
        ⟨isAcceptable_top m, 1, 2, hb, rfl⟩
      have hm₁_0 : m₁.val 0 ≠ 1 := by
        have : m₁.val 0 = 0 := by
          change blockingMoveFun m 1 2 0 = 0
          rw [blockingMoveFun, if_neg (by decide), if_neg (by decide), if_pos (Or.inl hm1.symm)]
        rw [this]; decide
      exact Relation.ReflTransGen.head hstep (k6_reach_of_m0_ne_1 m₁ hm₁_0)
    by_cases h24 : μ.val 2 = 4
    · -- Move `{4, 5}` (valid since `μ 4 = 2`, `μ 5 ≠ 4`) → `μ₁ 0 = 1`, `μ₁ 2 = 2 ≠ 4`
      have h42 : μ.val 4 = 2 := by rw [← h24, μ.2]
      have h54 : μ.val 5 ≠ 4 := fun h => by
        have := congrArg μ.val h; rw [μ.2, h42] at this; exact absurd this (by decide)
      have h5_rk : 2 ≤ r6 5 (μ.val 5) := by
        generalize hx : μ.val 5 = x at h54
        fin_cases x <;> simp_all [r6]
      have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ 4 5 :=
        ⟨by decide, by rw [h42]; decide, by rw [h42]; decide,
          by change r6 5 4 + 1 ≤ r6 5 (μ.val 5); have : r6 5 4 = 1 := rfl; omega⟩
      let μ₁ := blockingMove μ (by decide) hb.2.1
      have hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 1 μ μ₁ :=
        ⟨isAcceptable_top μ, 4, 5, hb, rfl⟩
      have hμ₁_0 : μ₁.val 0 = 1 := by
        have h0_ne_m4 : (0 : Fin 6) ≠ μ.val 4 := by rw [h42]; decide
        have h0_ne_m5 : (0 : Fin 6) ≠ μ.val 5 := fun h => by
          have := congrArg μ.val h; rw [μ.2, h01] at this; exact absurd this (by decide)
        change blockingMoveFun μ 4 5 0 = 1
        rw [blockingMoveFun, if_neg (by decide), if_neg (by decide),
          if_neg (by rintro (h | h); exact h0_ne_m4 h; exact h0_ne_m5 h), h01]
      have hμ₁_2 : μ₁.val 2 ≠ 4 := by
        have : μ₁.val 2 = 2 := by
          change blockingMoveFun μ 4 5 2 = 2
          rw [blockingMoveFun, if_neg (by decide), if_neg (by decide), if_pos (Or.inl h42.symm)]
        rw [this]; decide
      exact Relation.ReflTransGen.head hstep (h_m2_ne_4 μ₁ hμ₁_0 hμ₁_2)
    · exact h_m2_ne_4 μ h01 h24
  · exact k6_reach_of_m0_ne_1 μ h01

/-- Trapped invariant for `K_6`, `k = 2`: `3 ↔ 4`, `5` single, and `{0, 1, 2}` closed. -/
private def TrapK6 (μ : Matching (Fin 6)) : Prop :=
  μ.val 3 = 4 ∧ μ.val 4 = 3 ∧ μ.val 5 = 5 ∧ ∀ x : Fin 6, x.val < 3 → (μ.val x).val < 3

private theorem trapK6_preserved {μ μ' : Matching (Fin 6)} (hT : TrapK6 μ)
    (hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 2 μ μ') : TrapK6 μ' := by
  obtain ⟨_, i, j, ⟨hij, hneq, hi, hj⟩, rfl⟩ := hstep
  obtain ⟨h3, h4, h5, hcl⟩ := hT
  -- Neither `i` nor `j` can be `3`, `4`, or `5`
  have hi_lt : i.val < 3 := by
    by_contra hge
    have : i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp_all
    rcases this with rfl | rfl | rfl
    · rw [h3] at hi; fin_cases j <;> simp_all [p6, r6]
    · rw [h4] at hi; fin_cases j <;> simp_all [p6, r6]
    · have hj_ge : ¬ j.val < 3 := by
        intro hjlt
        have hμj : (μ.val j).val < 3 := hcl j hjlt
        have hle6 : r6 j (μ.val j) ≤ 6 := by
          generalize hx : μ.val j = x; fin_cases j <;> fin_cases x <;> decide
        have h5j : r6 j 5 = 5 := by fin_cases j <;> simp_all [r6]
        change r6 j 5 + 2 ≤ r6 j (μ.val j) at hj
        omega
      have : j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
      rcases this with rfl | rfl | rfl
      · rw [h3] at hj; exact absurd hj (by decide)
      · rw [h4] at hj; exact absurd hj (by decide)
      · exact hij rfl
  have hj_lt : j.val < 3 := by
    by_contra hge
    have : j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp_all
    rcases this with rfl | rfl | rfl
    · rw [h3] at hj; fin_cases i <;> simp_all [p6, r6]
    · rw [h4] at hj; fin_cases i <;> simp_all [p6, r6]
    · have hle6 : r6 i (μ.val i) ≤ 6 := by
        generalize hx : μ.val i = x; fin_cases i <;> fin_cases x <;> decide
      have h5i : r6 i 5 = 5 := by fin_cases i <;> simp_all [r6]
      change r6 i 5 + 2 ≤ r6 i (μ.val i) at hi
      omega
  have hmi_lt : (μ.val i).val < 3 := hcl i hi_lt
  have hmj_lt : (μ.val j).val < 3 := hcl j hj_lt
  have hfix : ∀ z : Fin 6, 3 ≤ z.val → blockingMoveFun μ i j z = μ.val z := by
    intro z hz
    have hzm : ¬ (z = μ.val i ∨ z = μ.val j) := by
      rintro (h | h)
      · rw [h] at hz; omega
      · rw [h] at hz; omega
    rw [blockingMoveFun, if_neg (by intro h; subst h; omega),
      if_neg (by intro h; subst h; omega), if_neg hzm]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · change blockingMoveFun μ i j 3 = 4; rw [hfix 3 (by decide), h3]
  · change blockingMoveFun μ i j 4 = 3; rw [hfix 4 (by decide), h4]
  · change blockingMoveFun μ i j 5 = 5; rw [hfix 5 (by decide), h5]
  · change (blockingMoveFun μ i j x).val < 3
    unfold blockingMoveFun
    split_ifs
    · exact hj_lt
    · exact hi_lt
    · exact hx
    · exact hcl x hx

private theorem trapK6_not_stable {μ : Matching (Fin 6)} (hT : TrapK6 μ) :
    ¬ IsKStable (⊤ : SimpleGraph (Fin 6)) p6.rank 2 μ := by
  intro ⟨_, hnostab⟩
  have h0 := hT.2.2.2 0 (by decide)
  have h1 := hT.2.2.2 1 (by decide)
  have h2 := hT.2.2.2 2 (by decide)
  have hv0 : μ.val 0 = 0 ∨ μ.val 0 = 1 ∨ μ.val 0 = 2 := by
    generalize hx : μ.val 0 = x at h0; fin_cases x <;> simp_all
  rcases hv0 with hm0 | hm0 | hm0
  · have hv1 : μ.val 1 = 1 ∨ μ.val 1 = 2 := by
      have h10 : μ.val 1 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      generalize hx : μ.val 1 = x at h1 h10; fin_cases x <;> simp_all
    rcases hv1 with hm1 | hm1
    · -- `0, 1` single → `{0, 1}` is `2`-blocking
      exact hnostab 0 1 ⟨by decide, by rw [hm0]; decide, by rw [hm0]; decide, by rw [hm1]; decide⟩
    · -- `0` single, `1 ↔ 2` → `{2, 0}` is `2`-blocking
      have hm2 : μ.val 2 = 1 := by rw [← hm1, μ.2]
      exact hnostab 2 0 ⟨by decide, by rw [hm2]; decide, by rw [hm2]; decide, by rw [hm0]; decide⟩
  · -- `0 ↔ 1`, `2` single → `{1, 2}` is `2`-blocking
    have hm1 : μ.val 1 = 0 := by rw [← hm0, μ.2]
    have hm2 : μ.val 2 = 2 := by
      have h20 : μ.val 2 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      have h21 : μ.val 2 ≠ 1 := fun h => by have := congrArg μ.val h; rw [μ.2, hm1] at this; exact absurd this (by decide)
      generalize hx : μ.val 2 = x at h2 h20 h21; fin_cases x <;> simp_all
    exact hnostab 1 2 ⟨by decide, by rw [hm1]; decide, by rw [hm1]; decide, by rw [hm2]; decide⟩
  · -- `0 ↔ 2`, `1` single → `{0, 1}` is `2`-blocking
    have hm2 : μ.val 2 = 0 := by rw [← hm0, μ.2]
    have hm1 : μ.val 1 = 1 := by
      have h10 : μ.val 1 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      have h12 : μ.val 1 ≠ 2 := fun h => by have := congrArg μ.val h; rw [μ.2, hm2] at this; exact absurd this (by decide)
      generalize hx : μ.val 1 = x at h1 h10 h12; fin_cases x <;> simp_all
    exact hnostab 0 1 ⟨by decide, by rw [hm0]; decide, by rw [hm0]; decide, by rw [hm1]; decide⟩

private def trapStart6Fun : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨5, by omega⟩

private theorem trapStart6Fun_invol : Function.Involutive trapStart6Fun := by
  intro x; fin_cases x <;> rfl

/-- `¬ WeakConverges ⊤ p6.rank 2`: starting from `{0, 1}, {3, 4}`, no `2`-stable matching is reachable. -/
theorem not_weakConverges_p6_two : ¬ WeakConverges (⊤ : SimpleGraph (Fin 6)) p6.rank 2 := by
  intro hweak
  let μ0 : Matching (Fin 6) := matching_of_invol trapStart6Fun trapStart6Fun_invol
  have hT0 : TrapK6 μ0 := ⟨rfl, rfl, rfl, fun x hx => by fin_cases x <;> simp_all [μ0, matching_of_invol, trapStart6Fun]⟩
  obtain ⟨μ', hreach, hstab⟩ := hweak μ0 (isAcceptable_top μ0)
  have hT' : TrapK6 μ' := by
    clear hstab
    induction hreach with
    | refl => exact hT0
    | tail _ hstep ih => exact trapK6_preserved ih hstep
  exact trapK6_not_stable hT' hstab

/-- `WeakConverges ⊤ p6.rank 3`: on `K_6`, every `3`-blocking pair `{i, j}` satisfies
`rank i j ≤ 3 ∧ rank j i ≤ 3` (a "good" edge), and no agent in a good edge can ever switch
by `≥ 3` (since all ranks are `≥ 1`), so the number of agents in good edges strictly increases! -/
theorem weakConverges_p6_three : WeakConverges (⊤ : SimpleGraph (Fin 6)) p6.rank 3 := by
  let isGood : Matching (Fin 6) → Fin 6 → Prop := fun μ x =>
    μ.val x ≠ x ∧ p6.rank x (μ.val x) ≤ 3 ∧ p6.rank (μ.val x) x ≤ 3
  let goodSet : Matching (Fin 6) → Finset (Fin 6) := fun μ =>
    Finset.univ.filter (fun x => isGood μ x)
  have hrk_pos : ∀ x y : Fin 6, 1 ≤ p6.rank x y := fun x y => by
    fin_cases x <;> fin_cases y <;> decide
  have hrk_le6 : ∀ x y : Fin 6, p6.rank x y ≤ 6 := fun x y => by
    fin_cases x <;> fin_cases y <;> decide
  have hstep_inc : ∀ {μ μ' : Matching (Fin 6)},
      KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ μ' →
      (goodSet μ).card < (goodSet μ').card := by
    intro μ μ' ⟨_, i, j, ⟨hij, hneq, hi, hj⟩, hμ'⟩
    subst hμ'
    have hri_ge4 : 4 ≤ p6.rank i (μ.val i) := by have := hrk_pos i j; omega
    have hrj_ge4 : 4 ≤ p6.rank j (μ.val j) := by have := hrk_pos j i; omega
    have hrij : p6.rank i j ≤ 3 := by have := hrk_le6 i (μ.val i); omega
    have hrji : p6.rank j i ≤ 3 := by have := hrk_le6 j (μ.val j); omega
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · have hgx : isGood μ x := (Finset.mem_filter.mp hx).2
      have hxi : x ≠ i := fun h => by subst h; omega
      have hxj : x ≠ j := fun h => by subst h; omega
      have hxmi : x ≠ μ.val i := fun h => by
        have := hgx.2.2; rw [h, μ.2 i] at this; omega
      have hxmj : x ≠ μ.val j := fun h => by
        have := hgx.2.2; rw [h, μ.2 j] at this; omega
      have hval : (blockingMove μ hij hneq).val x = μ.val x := by
        change blockingMoveFun μ i j x = μ.val x
        rw [blockingMoveFun, if_neg hxi, if_neg hxj,
          if_neg (by rintro (h | h); exact hxmi h; exact hxmj h)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [isGood, hval] using hgx⟩
    · have hi_in : i ∈ goodSet (blockingMove μ hij hneq) := by
        have hvi : (blockingMove μ hij hneq).val i = j := by
          change blockingMoveFun μ i j i = j; simp [blockingMoveFun]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [isGood, hvi]; exact ⟨hij.symm, hrij, hrji⟩⟩
      have hi_old := (Finset.mem_filter.mp (hsub hi_in)).2
      omega
  have hind : ∀ (r : ℕ) (μ : Matching (Fin 6)), 6 - (goodSet μ).card = r →
      ∃ μ', KReachable (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ μ' ∧
        IsKStable (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ' := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro μ hr
      by_cases hst : IsKStable (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ
      · exact ⟨μ, Relation.ReflTransGen.refl, hst⟩
      · have hex : ∃ i j, IsKBlockingPair (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ i j := by
          by_contra hnone
          push_neg at hnone
          exact hst ⟨isAcceptable_top μ, hnone⟩
        obtain ⟨i, j, hb⟩ := hex
        let μ₁ := blockingMove μ hb.1 hb.2.1
        have hstep : KBlockingStep (⊤ : SimpleGraph (Fin 6)) p6.rank 3 μ μ₁ :=
          ⟨isAcceptable_top μ, i, j, hb, rfl⟩
        have hlt := hstep_inc hstep
        have hle6 : (goodSet μ₁).card ≤ 6 := Finset.card_le_univ _
        obtain ⟨μ', hreach, hstab'⟩ := ih (6 - (goodSet μ₁).card) (by omega) μ₁ rfl
        exact ⟨μ', Relation.ReflTransGen.head hstep hreach, hstab'⟩
  intro μ _
  exact hind (6 - (goodSet μ).card) μ rfl

/-- **Theorem 4, Part 1 (Non-Monotonicity of `WeakConverges`):**
On `K_6`, weak `k`-convergence is strictly non-monotone in `k`: `p6` weakly `1`-converges,
does NOT weakly `2`-converge, and weakly `3`-converges. -/
theorem exists_nonmonotone_weakConverges :
    ∃ p : GraphProfile (⊤ : SimpleGraph (Fin 6)),
      WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 1 ∧
      ¬ WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 2 ∧
      WeakConverges (⊤ : SimpleGraph (Fin 6)) p.rank 3 :=
  ⟨p6, weakConverges_p6_one, not_weakConverges_p6_two, weakConverges_p6_three⟩

end WitnessK6

section WitnessK8

/-- Rank table for the `K_8` non-monotonicity witness (`WeakConvergesFromEmpty`):
* `0: 1 > 7 > 3 > 2 > 4 > 5 > 6`
* `1: 2 > 5 > 6 > 0 > 4 > 3 > 7`
* `2: 0 > 3 > 5 > 1 > 6 > 4 > 7`
* `3: 4 > 5 > 6 > 7 > 1 > 0 > 2`
* `4: 3 > 5 > 6 > 7 > 2 > 0 > 1`
* `5: 6 > 3 > 4 > 7 > 0 > 1 > 2`
* `6: 5 > 3 > 4 > 7 > 0 > 1 > 2`
* `7: 3 > 4 > 5 > 6 > 1 > 0 > 2` -/
private def r8 : Fin 8 → Fin 8 → ℕ
  | ⟨0, _⟩, j => match j.val with | 0 => 8 | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 7 | _ => 2
  | ⟨1, _⟩, j => match j.val with | 0 => 4 | 1 => 8 | 2 => 1 | 3 => 6 | 4 => 5 | 5 => 2 | 6 => 3 | _ => 7
  | ⟨2, _⟩, j => match j.val with | 0 => 1 | 1 => 4 | 2 => 8 | 3 => 2 | 4 => 6 | 5 => 3 | 6 => 5 | _ => 7
  | ⟨3, _⟩, j => match j.val with | 0 => 6 | 1 => 5 | 2 => 7 | 3 => 8 | 4 => 1 | 5 => 2 | 6 => 3 | _ => 4
  | ⟨4, _⟩, j => match j.val with | 0 => 6 | 1 => 7 | 2 => 5 | 3 => 1 | 4 => 8 | 5 => 2 | 6 => 3 | _ => 4
  | ⟨5, _⟩, j => match j.val with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 2 | 4 => 3 | 5 => 8 | 6 => 1 | _ => 4
  | ⟨6, _⟩, j => match j.val with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 2 | 4 => 3 | 5 => 1 | 6 => 8 | _ => 4
  | ⟨7, _⟩, j => match j.val with | 0 => 6 | 1 => 5 | 2 => 7 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | _ => 8

private theorem deg_top_fin8 (i : Fin 8) : (⊤ : SimpleGraph (Fin 8)).degree i = 7 := by
  fin_cases i <;> decide

private theorem r8_pos : ∀ i j : Fin 8, 1 ≤ r8 i j := by decide
private theorem r8_le : ∀ i j : Fin 8, i ≠ j → r8 i j ≤ 7 := by decide
private theorem r8_inj : ∀ i j1 j2 : Fin 8, i ≠ j1 → i ≠ j2 → r8 i j1 = r8 i j2 → j1 = j2 := by decide
private theorem r8_self : ∀ i : Fin 8, r8 i i = 8 := by decide

private def p8 : GraphProfile (⊤ : SimpleGraph (Fin 8)) where
  rank := r8
  rank_pos := fun i j _ => r8_pos i j
  rank_le := fun i j h => by rw [deg_top_fin8]; exact r8_le i j h
  rank_inj := fun i j1 j2 h1 h2 heq => r8_inj i j1 j2 h1 h2 heq
  rank_self := fun i => by rw [deg_top_fin8]; exact r8_self i

/-- Helper: adding a single disjoint edge `{i, j}` between two currently single vertices is a
valid `k`-blocking step whenever `r8 i j + k ≤ 8 ∧ r8 j i + k ≤ 8`. -/
private theorem k8_step_single {k : ℕ} {μ μ' : Matching (Fin 8)} {i j : Fin 8}
    (hij : i ≠ j) (hi_single : μ.val i = i) (hj_single : μ.val j = j)
    (hri : r8 i j + k ≤ 8) (hrj : r8 j i + k ≤ 8)
    (hval : ∀ x : Fin 8, μ'.val x = blockingMoveFun μ i j x) :
    KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank k μ μ' := by
  have hb : IsKBlockingPair (⊤ : SimpleGraph (Fin 8)) p8.rank k μ i j :=
    ⟨hij, by rw [hi_single]; exact hij,
      by change r8 i j + k ≤ r8 i (μ.val i); rw [hi_single, r8_self]; exact hri,
      by change r8 j i + k ≤ r8 j (μ.val j); rw [hj_single, r8_self]; exact hrj⟩
  refine ⟨isAcceptable_top μ, i, j, hb, ?_⟩
  apply Subtype.ext; apply Equiv.ext; intro x
  exact hval x

/-- `WeakConvergesFromEmpty ⊤ p8.rank 1`: 4 steps `(0,7), (1,2), (3,4), (5,6)` from empty. -/
theorem weakConvergesFromEmpty_p8_one :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p8.rank 1 := by
  let m0 := emptyMatching (Fin 8)
  let f1 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 7 | 7 => 0 | _ => x
  let f2 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 7 | 7 => 0 | 1 => 2 | 2 => 1 | _ => x
  let f3 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 7 | 7 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | _ => x
  let f4 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 7 | 7 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | _ => 5
  let m1 : Matching (Fin 8) := matching_of_invol f1 (fun x => by fin_cases x <;> rfl)
  let m2 : Matching (Fin 8) := matching_of_invol f2 (fun x => by fin_cases x <;> rfl)
  let m3 : Matching (Fin 8) := matching_of_invol f3 (fun x => by fin_cases x <;> rfl)
  let m4 : Matching (Fin 8) := matching_of_invol f4 (fun x => by fin_cases x <;> rfl)
  have s1 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 1 m0 m1 :=
    k8_step_single (i := 0) (j := 7) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s2 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 1 m1 m2 :=
    k8_step_single (i := 1) (j := 2) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s3 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 1 m2 m3 :=
    k8_step_single (i := 3) (j := 4) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s4 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 1 m3 m4 :=
    k8_step_single (i := 5) (j := 6) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have hchk : ∀ i j : Fin 8, i ≠ j → ¬ (r8 i j + 1 ≤ r8 i (f4 i) ∧ r8 j i + 1 ≤ r8 j (f4 j)) := by decide
  refine ⟨m4, .head s1 (.head s2 (.head s3 (.single s4))), ⟨isAcceptable_top m4, fun i j hb => ?_⟩⟩
  exact hchk i j hb.1 ⟨hb.2.2.1, hb.2.2.2⟩

/-- `WeakConvergesFromEmpty ⊤ p8.rank 2`: 4 steps `(0,2), (1,6), (3,5), (4,7)` from empty. -/
theorem weakConvergesFromEmpty_p8_two :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p8.rank 2 := by
  let m0 := emptyMatching (Fin 8)
  let f1 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 2 | 2 => 0 | _ => x
  let f2 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 2 | 2 => 0 | 1 => 6 | 6 => 1 | _ => x
  let f3 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 2 | 2 => 0 | 1 => 6 | 6 => 1 | 3 => 5 | 5 => 3 | _ => x
  let f4 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 2 | 2 => 0 | 1 => 6 | 6 => 1 | 3 => 5 | 5 => 3 | 4 => 7 | _ => 4
  let m1 : Matching (Fin 8) := matching_of_invol f1 (fun x => by fin_cases x <;> rfl)
  let m2 : Matching (Fin 8) := matching_of_invol f2 (fun x => by fin_cases x <;> rfl)
  let m3 : Matching (Fin 8) := matching_of_invol f3 (fun x => by fin_cases x <;> rfl)
  let m4 : Matching (Fin 8) := matching_of_invol f4 (fun x => by fin_cases x <;> rfl)
  have s1 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 2 m0 m1 :=
    k8_step_single (i := 0) (j := 2) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s2 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 2 m1 m2 :=
    k8_step_single (i := 1) (j := 6) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s3 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 2 m2 m3 :=
    k8_step_single (i := 3) (j := 5) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s4 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 2 m3 m4 :=
    k8_step_single (i := 4) (j := 7) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have hchk : ∀ i j : Fin 8, i ≠ j → ¬ (r8 i j + 2 ≤ r8 i (f4 i) ∧ r8 j i + 2 ≤ r8 j (f4 j)) := by decide
  refine ⟨m4, .head s1 (.head s2 (.head s3 (.single s4))), ⟨isAcceptable_top m4, fun i j hb => ?_⟩⟩
  exact hchk i j hb.1 ⟨hb.2.2.1, hb.2.2.2⟩

/-- Trapped invariant for `K_8`, `k = 3`: no cross-edges between `{0, 1, 2}` and `{3, 4, 5, 6, 7}`. -/
private def TrapK8 (μ : Matching (Fin 8)) : Prop :=
  ∀ x : Fin 8, x.val < 3 → (μ.val x).val < 3

private theorem r8_le8 : ∀ a b : Fin 8, r8 a b ≤ 8 := by decide
private theorem r8_cross_ge6 : ∀ i j : Fin 8, i.val < 3 → 3 ≤ j.val → 6 ≤ r8 i j ∨ 6 ≤ r8 j i := by decide

/-- Key structural property of `p8`: for every cross-pair `i ∈ {0,1,2}`, `j ∈ {3..7}`,
at least one of `i, j` ranks the other `≥ 6`, so `{i, j}` can NEVER `3`-block ANY matching! -/
private theorem p8_no_cross_blocking (μ : Matching (Fin 8)) {i j : Fin 8}
    (hi : i.val < 3) (hj : 3 ≤ j.val) :
    ¬ IsKBlockingPair (⊤ : SimpleGraph (Fin 8)) p8.rank 3 μ i j := by
  intro ⟨_, _, hri, hrj⟩
  have hbig := r8_cross_ge6 i j hi hj
  change r8 i j + 3 ≤ r8 i (μ.val i) at hri
  change r8 j i + 3 ≤ r8 j (μ.val j) at hrj
  have := r8_le8 i (μ.val i); have := r8_le8 j (μ.val j)
  omega

private theorem trapK8_preserved {μ μ' : Matching (Fin 8)} (hT : TrapK8 μ)
    (hstep : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 3 μ μ') : TrapK8 μ' := by
  obtain ⟨_, i, j, hb, rfl⟩ := hstep
  have hsame : (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) := by
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · exact Or.inl ⟨hi, hj⟩
    · exact absurd hb (p8_no_cross_blocking μ hi (by omega))
    · exact absurd ⟨hb.1.symm, fun h => hb.2.1 (by rw [← h, μ.2]), hb.2.2.2, hb.2.2.1⟩
        (p8_no_cross_blocking μ hj (by omega))
    · exact Or.inr ⟨by omega, by omega⟩
  intro x hx
  change (blockingMoveFun μ i j x).val < 3
  rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · unfold blockingMoveFun
    split_ifs
    · exact hj
    · exact hi
    · exact hx
    · exact hT x hx
  · have hmi : 3 ≤ (μ.val i).val := by
      by_contra hlt
      have := hT (μ.val i) (by omega)
      rw [μ.2] at this; omega
    have hmj : 3 ≤ (μ.val j).val := by
      by_contra hlt
      have := hT (μ.val j) (by omega)
      rw [μ.2] at this; omega
    have hxi : x ≠ i := fun h => by subst h; omega
    have hxj : x ≠ j := fun h => by subst h; omega
    have hxmi : x ≠ μ.val i := fun h => by rw [h] at hx; omega
    have hxmj : x ≠ μ.val j := fun h => by rw [h] at hx; omega
    rw [blockingMoveFun, if_neg hxi, if_neg hxj,
      if_neg (by rintro (h | h); exact hxmi h; exact hxmj h)]
    exact hT x hx

private theorem trapK8_not_stable {μ : Matching (Fin 8)} (hT : TrapK8 μ) :
    ¬ IsKStable (⊤ : SimpleGraph (Fin 8)) p8.rank 3 μ := by
  intro ⟨_, hnostab⟩
  have h0 := hT 0 (by decide)
  have h1 := hT 1 (by decide)
  have h2 := hT 2 (by decide)
  have hv0 : μ.val 0 = 0 ∨ μ.val 0 = 1 ∨ μ.val 0 = 2 := by
    generalize hx : μ.val 0 = x at h0; fin_cases x <;> simp_all
  rcases hv0 with hm0 | hm0 | hm0
  · have hv1 : μ.val 1 = 1 ∨ μ.val 1 = 2 := by
      have h10 : μ.val 1 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      generalize hx : μ.val 1 = x at h1 h10; fin_cases x <;> simp_all
    rcases hv1 with hm1 | hm1
    · exact hnostab 0 1 ⟨by decide, by rw [hm0]; decide, by rw [hm0]; decide, by rw [hm1]; decide⟩
    · have hm2 : μ.val 2 = 1 := by rw [← hm1, μ.2]
      exact hnostab 2 0 ⟨by decide, by rw [hm2]; decide, by rw [hm2]; decide, by rw [hm0]; decide⟩
  · have hm1 : μ.val 1 = 0 := by rw [← hm0, μ.2]
    have hm2 : μ.val 2 = 2 := by
      have h20 : μ.val 2 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      have h21 : μ.val 2 ≠ 1 := fun h => by have := congrArg μ.val h; rw [μ.2, hm1] at this; exact absurd this (by decide)
      generalize hx : μ.val 2 = x at h2 h20 h21; fin_cases x <;> simp_all
    exact hnostab 1 2 ⟨by decide, by rw [hm1]; decide, by rw [hm1]; decide, by rw [hm2]; decide⟩
  · have hm2 : μ.val 2 = 0 := by rw [← hm0, μ.2]
    have hm1 : μ.val 1 = 1 := by
      have h10 : μ.val 1 ≠ 0 := fun h => by have := congrArg μ.val h; rw [μ.2, hm0] at this; exact absurd this (by decide)
      have h12 : μ.val 1 ≠ 2 := fun h => by have := congrArg μ.val h; rw [μ.2, hm2] at this; exact absurd this (by decide)
      generalize hx : μ.val 1 = x at h1 h10 h12; fin_cases x <;> simp_all
    exact hnostab 0 1 ⟨by decide, by rw [hm0]; decide, by rw [hm0]; decide, by rw [hm1]; decide⟩

/-- `¬ WeakConvergesFromEmpty ⊤ p8.rank 3`: every matching `3`-reachable from `emptyMatching`
has no cross-edges out of `{0, 1, 2}`, and `{0, 1, 2}` has no internal `3`-stable matching. -/
theorem not_weakConvergesFromEmpty_p8_three :
    ¬ WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p8.rank 3 := by
  rintro ⟨μ', hreach, hstab⟩
  have hT0 : TrapK8 (emptyMatching (Fin 8)) := fun x hx => hx
  have hT' : TrapK8 μ' := by
    clear hstab
    induction hreach with
    | refl => exact hT0
    | tail _ hstep ih => exact trapK8_preserved ih hstep
  exact trapK8_not_stable hT' hstab

/-- Yet `p8` DOES admit a `3`-stable matching `{0,1}, {2,3}, {4,6}, {5,7}`: failure of
`WeakConvergesFromEmpty` at `k = 3` is a genuine reachability trap, not non-existence! -/
theorem exists_kStable_p8_three :
    ∃ μ : Matching (Fin 8), IsKStable (⊤ : SimpleGraph (Fin 8)) p8.rank 3 μ := by
  let f : Fin 8 → Fin 8 := fun x =>
    match x.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 6 | 5 => 7 | 6 => 4 | _ => 5
  let m : Matching (Fin 8) := matching_of_invol f (fun x => by fin_cases x <;> rfl)
  have hchk : ∀ i j : Fin 8, i ≠ j → ¬ (r8 i j + 3 ≤ r8 i (f i) ∧ r8 j i + 3 ≤ r8 j (f j)) := by decide
  refine ⟨m, isAcceptable_top m, fun i j hb => ?_⟩
  exact hchk i j hb.1 ⟨hb.2.2.1, hb.2.2.2⟩

/-- `WeakConvergesFromEmpty ⊤ p8.rank 4`: 3 steps `(0,1), (3,4), (5,6)` from empty. -/
theorem weakConvergesFromEmpty_p8_four :
    WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p8.rank 4 := by
  let m0 := emptyMatching (Fin 8)
  let f1 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 1 | 1 => 0 | _ => x
  let f2 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 1 | 1 => 0 | 3 => 4 | 4 => 3 | _ => x
  let f3 : Fin 8 → Fin 8 := fun x => match x.val with | 0 => 1 | 1 => 0 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5 | _ => x
  let m1 : Matching (Fin 8) := matching_of_invol f1 (fun x => by fin_cases x <;> rfl)
  let m2 : Matching (Fin 8) := matching_of_invol f2 (fun x => by fin_cases x <;> rfl)
  let m3 : Matching (Fin 8) := matching_of_invol f3 (fun x => by fin_cases x <;> rfl)
  have s1 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 4 m0 m1 :=
    k8_step_single (i := 0) (j := 1) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s2 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 4 m1 m2 :=
    k8_step_single (i := 3) (j := 4) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have s3 : KBlockingStep (⊤ : SimpleGraph (Fin 8)) p8.rank 4 m2 m3 :=
    k8_step_single (i := 5) (j := 6) (by decide) rfl rfl (by decide) (by decide) (by decide)
  have hchk : ∀ i j : Fin 8, i ≠ j → ¬ (r8 i j + 4 ≤ r8 i (f3 i) ∧ r8 j i + 4 ≤ r8 j (f3 j)) := by decide
  refine ⟨m3, .head s1 (.head s2 (.single s3)), ⟨isAcceptable_top m3, fun i j hb => ?_⟩⟩
  exact hchk i j hb.1 ⟨hb.2.2.1, hb.2.2.2⟩

/-- **Theorem 4, Part 2 (Non-Monotonicity of `WeakConvergesFromEmpty`):**
On `K_8`, weak `k`-convergence from the empty matching is strictly non-monotone in `k`: `p8`
weakly converges from `emptyMatching` at `k = 1`, `k = 2`, and `k = 4`, yet FAILS to weakly
converge from `emptyMatching` at `k = 3` even though a `3`-stable matching exists! -/
theorem exists_nonmonotone_weakConvergesFromEmpty :
    ∃ p : GraphProfile (⊤ : SimpleGraph (Fin 8)),
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 1 ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 2 ∧
      (∃ μ : Matching (Fin 8), IsKStable (⊤ : SimpleGraph (Fin 8)) p.rank 3 μ) ∧
      ¬ WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 3 ∧
      WeakConvergesFromEmpty (⊤ : SimpleGraph (Fin 8)) p.rank 4 :=
  ⟨p8, weakConvergesFromEmpty_p8_one, weakConvergesFromEmpty_p8_two,
    exists_kStable_p8_three, not_weakConvergesFromEmpty_p8_three, weakConvergesFromEmpty_p8_four⟩

end WitnessK8

end Roommates.Convergence.NonMonotone
