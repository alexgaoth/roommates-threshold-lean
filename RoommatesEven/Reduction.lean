import RoommatesEven.FPlusBasic

/-!
# Section 1: reduction to the residual case
-/

namespace Roommates.Even

variable {m : ℕ}

/-- Claim A (exchange step). If the profile has no `m`-stable perfect matching, then each agent
that a maximal matching of `G` does not cover is isolated in `G`. -/
private theorem red_iso_of_fixed (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)} (hbad : Bad p)
    {ν : Fin (2 * m + 2) → Fin (2 * m + 2)} (hν : Maximal p ν) {w : Fin (2 * m + 2)}
    (hw : ν w = w) : Iso p w := by
  intro y hadj
  obtain ⟨v, hv, hF⟩ := lemma_E2 hm hbad hν
  have hinv := hν.1.1
  have hyy : ν y ≠ y := fun e => hν.2 w y hw e hadj
  have hwy : w ≠ y := adj_ne hadj
  obtain ⟨z, hz⟩ : ∃ z, ν y = z := ⟨_, rfl⟩
  have hzy : z ≠ y := by
    rw [← hz]
    exact hyy
  have hνz : ν z = y := by
    rw [← hz]
    exact hinv y
  have hzw : z ≠ w := by
    intro e
    rw [e, hw] at hνz
    exact hwy hνz
  -- the matching `M1 = M0 - yz + yw`
  let ν1 : Fin (2 * m + 2) → Fin (2 * m + 2) :=
    fun k => if k = w then y else if k = y then w else if k = z then z else ν k
  have ν1w : ν1 w = y := by
    simp only [ν1, if_true]
  have ν1y : ν1 y = w := by
    simp only [ν1, if_neg hwy.symm, if_true]
  have ν1z : ν1 z = z := by
    simp only [ν1, if_neg hzw, if_neg hzy, if_true]
  have ν1o : ∀ k, k ≠ w → k ≠ y → k ≠ z → ν1 k = ν k := by
    intro k h1 h2 h3
    simp only [ν1, if_neg h1, if_neg h2, if_neg h3]
  have hGM1 : GM p ν1 := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases h1 : k = w
      · rw [h1, ν1w, ν1y]
      · by_cases h2 : k = y
        · rw [h2, ν1y, ν1w]
        · by_cases h3 : k = z
          · rw [h3, ν1z, ν1z]
          · rw [ν1o k h1 h2 h3]
            have a1 : ν k ≠ w := by
              intro e
              apply h1
              rw [← hinv k, e, hw]
            have a2 : ν k ≠ y := by
              intro e
              apply h3
              rw [← hinv k, e, hz]
            have a3 : ν k ≠ z := by
              intro e
              apply h2
              rw [← hinv k, e, hνz]
            rw [ν1o _ a1 a2 a3, hinv]
    · by_cases h1 : k = w
      · right
        rw [h1, ν1w]
        exact hadj
      · by_cases h2 : k = y
        · right
          rw [h2, ν1y]
          exact adj_symm hadj
        · by_cases h3 : k = z
          · left
            rw [h3, ν1z]
          · rw [ν1o k h1 h2 h3]
            exact hν.1.2 k
  obtain ⟨ν1', hmax1, hext⟩ := exists_maximal_extension hGM1
  obtain ⟨v1, hv1, hF1⟩ := lemma_E2 hm hbad hmax1
  have hinv1 := hmax1.1.1
  have hfix1 : ∀ k, ν1' k = k → ν1 k = k := by
    intro k hk
    by_contra hne
    exact hne ((hext k hne).symm.trans hk)
  have hfix1' : ∀ k, ν1 k = k → k ≠ w ∧ k ≠ y ∧ (k = z ∨ ν k = k) := by
    intro k hk
    have h1 : k ≠ w := by
      intro e
      rw [e, ν1w] at hk
      exact hwy hk.symm
    have h2 : k ≠ y := by
      intro e
      rw [e, ν1y] at hk
      exact hwy hk
    refine ⟨h1, h2, ?_⟩
    by_cases h3 : k = z
    · exact Or.inl h3
    · right
      rw [← ν1o k h1 h2 h3]
      exact hk
  apply FPlus.not_exchange hm hF hF1 (z := z) (w := w)
  · -- `W1 ⊆ W + z`
    rw [Finset.insert_erase hv1, Finset.insert_erase hv]
    intro k hk
    rw [mem_uncov] at hk
    obtain ⟨-, -, h3⟩ := hfix1' k (hfix1 k hk)
    rw [Finset.mem_insert, mem_uncov]
    exact h3
  · rw [Finset.insert_erase hv, mem_uncov]
    exact hw
  · rw [Finset.insert_erase hv1, mem_uncov]
    have hne : ν1 w ≠ w := by
      rw [ν1w]
      exact hwy.symm
    rw [hext w hne, ν1w]
    exact hwy.symm
  · -- `W \ W1 ⊆ {w, M1'(z)}`
    rw [Finset.insert_erase hv1, Finset.insert_erase hv]
    have hsub2 : uncov ν \ uncov ν1' ⊆ {w, ν1' z} := by
      intro k hk
      rw [Finset.mem_sdiff, mem_uncov, mem_uncov] at hk
      obtain ⟨hk1, hk2⟩ := hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hkw : k = w
      · exact Or.inl hkw
      · right
        have hky : k ≠ y := by
          intro e
          rw [e] at hk1
          exact hyy hk1
        have hkz : k ≠ z := by
          intro e
          rw [e, hνz] at hk1
          exact hzy hk1.symm
        have hν1k : ν1 k = k := by
          rw [ν1o k hkw hky hkz]
          exact hk1
        have hk'adj : adj p k (ν1' k) := (hmax1.1.2 k).resolve_left hk2
        have hν1k' : ν1 (ν1' k) = ν1' k := by
          by_contra hne
          have e1 : ν1' (ν1' k) = ν1 (ν1' k) := hext _ hne
          rw [hinv1 k] at e1
          have e2 : ν1 (ν1 (ν1' k)) = ν1' k := hGM1.1 _
          rw [← e1, hν1k] at e2
          exact hk2 e2.symm
        obtain ⟨-, -, h3⟩ := hfix1' _ hν1k'
        rcases h3 with h3 | h3
        · rw [← h3, hinv1]
        · exact absurd hk'adj (hν.2 k (ν1' k) hk1 h3)
    calc (uncov ν \ uncov ν1').card
        ≤ ({w, ν1' z} : Finset (Fin (2 * m + 2))).card := Finset.card_le_card hsub2
      _ ≤ 2 := Finset.card_le_two

/-- **Reduction (Section 1).** If the profile has no `m`-stable perfect matching, then it is
in the residual case: the isolated agents of `G` are `v` and the agents of a set `I'` with
structure F+, and each maximal matching of `G` covers exactly the other agents. -/
theorem exists_residual (hm : 1 ≤ m) {p : CompleteProfile (2 * m + 2)} (hbad : Bad p) :
    ∃ v I', Residual p v I' := by
  obtain ⟨ν0, hν0⟩ := exists_maximal p
  obtain ⟨v, hv, hF⟩ := lemma_E2 hm hbad hν0
  have hiso : ∀ ν, Maximal p ν → ∀ i, ν i = i ↔ Iso p i := by
    intro ν hν i
    constructor
    · exact fun h => red_iso_of_fixed hm hbad hν h
    · intro h
      rcases hν.1.2 i with e | e
      · exact e
      · exact absurd e (h _)
  have hv' : ν0 v = v := mem_uncov.1 hv
  have hmem : ∀ i, (i = v ∨ i ∈ (uncov ν0).erase v) ↔ ν0 i = i := by
    intro i
    rw [Finset.mem_erase, mem_uncov]
    constructor
    · intro h
      rcases h with e | ⟨-, h⟩
      · rw [e]
        exact hv'
      · exact h
    · intro h
      by_cases e : i = v
      · exact Or.inl e
      · exact Or.inr ⟨e, h⟩
  refine ⟨v, (uncov ν0).erase v, hbad, hF, fun i => ?_, fun ν hν i => ?_⟩
  · rw [hmem, hiso ν0 hν0]
  · rw [hmem, hiso ν hν, hiso ν0 hν0]

end Roommates.Even
