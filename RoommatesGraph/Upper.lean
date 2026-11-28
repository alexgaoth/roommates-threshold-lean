import RoommatesGraph.Defs

/-!
# The degree bound (upper bound)

If being single has rank at most `2 * k` for each agent, a `k`-stable matching exists. This is the
existence part of Theorem 1 of Fanelli and Moscardelli (ECAI 2025) in the static form of
Y. Chen (preprint 2026, "General Graph Degree Bound"). Proof: take a matching that is maximal
among the matchings in which each matched agent has a partner of rank at most `k`.
-/

namespace Roommates

/-- **Degree bound.** If `rank i i ≤ 2 * k` for each agent `i` (degree at most `2 * k - 1`), a
`k`-stable matching exists. -/
theorem exists_isKStable_of_rank_self_le {α : Type*} [Finite α] (G : SimpleGraph α)
    (rank : α → α → ℕ) (k : ℕ) (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) : ∃ μ : Matching α, IsKStable G rank k μ := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  let Good : Matching α → Prop := fun μ ↦
    IsAcceptable G μ ∧ ∀ i, μ.val i ≠ i → rank i (μ.val i) ≤ k
  let f : Matching α → ℕ := fun μ ↦ (Finset.univ.filter fun i ↦ μ.val i ≠ i).card
  have hne : ((Finset.univ : Finset (Matching α)).filter Good).Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.2 ⟨Finset.mem_univ _, isAcceptable_emptyMatching G,
      fun i h ↦ absurd rfl h⟩⟩
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image _ f hne
  have hgood : Good μ := (Finset.mem_filter.1 hμ).2
  refine ⟨μ, hgood.1, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, -, hi, hj⟩ := hb
  have hfi : μ.val i = i := by
    by_contra h
    have h1 := hgood.2 i h
    have h2 := hpos i j hadj
    omega
  have hfj : μ.val j = j := by
    by_contra h
    have h1 := hgood.2 j h
    have h2 := hpos j i hadj.symm
    omega
  rw [hfi] at hi
  rw [hfj] at hj
  have hij : i ≠ j := G.ne_of_adj hadj
  have hrij : rank i j ≤ k := by
    have := hself i
    omega
  have hrji : rank j i ≤ k := by
    have := hself j
    omega
  have hinv : ∀ x, μ.val (μ.val x) = x := μ.2
  have hne' : ∀ x, x ≠ i → x ≠ j → μ.val x ≠ i ∧ μ.val x ≠ j := by
    intro x hxi hxj
    refine ⟨fun h ↦ hxi ?_, fun h ↦ hxj ?_⟩
    · have := hinv x
      rw [h, hfi] at this
      exact this.symm
    · have := hinv x
      rw [h, hfj] at this
      exact this.symm
  let ν : Equiv.Perm α := Equiv.swap i j * μ.val
  have hνi : ν i = j := by
    show Equiv.swap i j (μ.val i) = j
    rw [hfi, Equiv.swap_apply_left]
  have hνj : ν j = i := by
    show Equiv.swap i j (μ.val j) = i
    rw [hfj, Equiv.swap_apply_right]
  have hνx : ∀ x, x ≠ i → x ≠ j → ν x = μ.val x := by
    intro x hxi hxj
    show Equiv.swap i j (μ.val x) = μ.val x
    exact Equiv.swap_apply_of_ne_of_ne (hne' x hxi hxj).1 (hne' x hxi hxj).2
  have hνinv : Function.Involutive ν := by
    intro x
    by_cases hxi : x = i
    · rw [hxi, hνi, hνj]
    by_cases hxj : x = j
    · rw [hxj, hνj, hνi]
    rw [hνx x hxi hxj, hνx _ (hne' x hxi hxj).1 (hne' x hxi hxj).2, hinv]
  let μ' : Matching α := ⟨ν, hνinv⟩
  have hgood' : Good μ' := by
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · show ν x = x ∨ G.Adj x (ν x)
      by_cases hxi : x = i
      · right
        rw [hxi, hνi]
        exact hadj
      by_cases hxj : x = j
      · right
        rw [hxj, hνj]
        exact hadj.symm
      rw [hνx x hxi hxj]
      exact hgood.1 x
    · show rank x (ν x) ≤ k
      have hx' : ν x ≠ x := hx
      by_cases hxi : x = i
      · rw [hxi, hνi]
        exact hrij
      by_cases hxj : x = j
      · rw [hxj, hνj]
        exact hrji
      rw [hνx x hxi hxj] at hx' ⊢
      exact hgood.2 x hx'
  have hlt : f μ < f μ' := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show ν i ≠ i
        rw [hνi]
        exact hij.symm
      · rw [Finset.mem_filter]
        exact fun h ↦ h.2 hfi
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      show ν x ≠ x
      have hxi : x ≠ i := fun h ↦ hx.2 (by rw [h, hfi])
      have hxj : x ≠ j := fun h ↦ hx.2 (by rw [h, hfj])
      rw [hνx x hxi hxj]
      exact hx.2
  exact absurd (hmax μ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood'⟩)) (not_le.2 hlt)

end Roommates
