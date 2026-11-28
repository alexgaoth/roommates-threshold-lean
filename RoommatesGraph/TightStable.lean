import RoommatesGraph.Tight
import RoommatesGraph.Obstruction

/-!
# The tight family has no `k`-stable matching

The party agents are `inl r`, the pads are `inr (c, i, e)`, and the mate of `(c, i, e)` is
`(c, i, !e)`. The hypotheses of `Roommates.not_isKStable_of_party` hold.
-/

namespace Roommates.Tight

private theorem fin3_succ_ne (c : Fin 3) : c + 1 ≠ c := by revert c; decide

private theorem fin3_two_ne (c : Fin 3) : c + 2 ≠ c := by revert c; decide

private theorem fin3_two_ne_succ (c : Fin 3) : c + 2 ≠ c + 1 := by revert c; decide

private theorem fin3_ne_succ (c : Fin 3) : c ≠ c + 1 := by revert c; decide

private theorem fin3_ne_succ_succ (c : Fin 3) : c ≠ c + 1 + 1 := by revert c; decide

/-- The mate of the pad `(c, i, e)` is `(c, i, !e)`. -/
private def mate (k : ℕ) : V k → V k
  | .inl r => .inl r
  | .inr (c, i, e) => .inr (c, i, !e)

/-- **The profile has no `k`-stable matching.** -/
theorem no_stable {k : ℕ} (hk : 1 ≤ k) (μ : Matching (V k)) : ¬ IsKStable (G k) (rank k) k μ := by
  refine not_isKStable_of_party (G k) (rank k) k (b := Sum.inl) Sum.inl_injective
    (pad := fun x => ∃ t, x = Sum.inr t) (mate := mate k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ μ
  · -- hbb
    intro r
    refine ⟨?_, ?_⟩
    · intro h
      exact fin3_ne_succ r (Sum.inl_injective h)
    · simp only [rank, fin3_succ_ne, if_false, if_true]
      omega
  · -- hb1
    intro r
    simp only [rank, fin3_succ_ne, fin3_two_ne, fin3_two_ne_succ, if_false, if_true]
    omega
  · -- hb2
    intro r
    simp only [rank, fin3_two_ne, fin3_two_ne_succ, if_false, if_true]
    omega
  · -- hbn
    intro r y _
    rcases y with s | t
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  · -- hpb
    rintro x r ⟨t, rfl⟩ h
    cases h
  · -- hm
    rintro x ⟨⟨c, i, e⟩, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp [mate]
    · simp [mate]
    · simp [mate, rank]
    · simp [mate, rank]
  · -- hself
    rintro x ⟨⟨c, i, e⟩, rfl⟩
    simp only [rank, if_true]
    omega
  · -- hlow
    rintro x y ⟨⟨c, i, e⟩, rfl⟩ hadj hne hle
    have hk2 : 2 ≤ k := by have := i.isLt; omega
    have h1 := hadj.1
    have h2 := hadj.2
    rcases y with r | ⟨c', j, e'⟩
    · exfalso
      simp only [rank] at h2 hle
      split_ifs at h2 hle <;> omega
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [rank] at h2 hle ⊢
      by_cases hc : c' = c
      · subst hc
        simp only [if_true] at h2 hle
        by_cases hj : j = i
        · subst hj
          by_cases he : e' = e
          · subst he
            exact absurd rfl h1
          · exfalso
            apply hne
            cases e <;> cases e' <;> simp_all [mate]
        · simp [hj] at h2
      · simp only [if_neg hc] at h2 hle
        by_cases he : e' = e
        · subst he
          simp only [if_true] at h2 hle
          by_cases hc1 : c' = c + 1
          · subst hc1
            simp only [fin3_ne_succ, fin3_ne_succ_succ, if_false, if_true]
            omega
          · simp only [if_neg hc1] at hle
            omega
        · simp [he] at h2

end Roommates.Tight
