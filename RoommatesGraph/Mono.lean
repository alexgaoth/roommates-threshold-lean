import RoommatesGraph.Defs

/-!
# Monotonicity

If each profile on `H` has a `k`-stable matching and `G` is a subgraph of `H` on the same agents,
then each profile on `G` has a `k`-stable matching. Proof: extend a profile on `G` to `H` with
the new neighbours of each agent at the bottom of its list; in a `k`-stable matching of the
extension, delete the pairs that are not edges of `G`.
-/

namespace Roommates

section Mono

variable {α : Type*} [Fintype α] {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The neighbours of `i` in `H` that are not neighbours of `i` in `G`. -/
private def newNbrs (G H : SimpleGraph α) [DecidableRel G.Adj] [DecidableRel H.Adj] (i : α) :
    Finset α :=
  (H.neighborFinset i).filter fun j ↦ ¬ G.Adj i j

private theorem mem_newNbrs {i j : α} : j ∈ newNbrs G H i ↔ H.Adj i j ∧ ¬ G.Adj i j := by
  simp [newNbrs]

private theorem degree_add_card_newNbrs (hGH : G ≤ H) (i : α) :
    G.degree i + (newNbrs G H i).card = H.degree i := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := H.neighborFinset i)
    (fun j ↦ G.Adj i j)
  have h2 : (H.neighborFinset i).filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hGH h, h⟩⟩
  rw [h2, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

/-- The ranks of the extension of `p` to `H`: the neighbours in `G` keep their ranks, the new
neighbours follow in a fixed order, and being single is last. -/
private noncomputable def extRank (H : SimpleGraph α) [DecidableRel H.Adj] (p : GraphProfile G)
    (i j : α) : ℕ :=
  if G.Adj i j then p.rank i j
  else if hj : H.Adj i j ∧ ¬ G.Adj i j then
    G.degree i + ((newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 hj⟩).val + 1
  else H.degree i + 1

private theorem extRank_of_adj (H : SimpleGraph α) [DecidableRel H.Adj] (p : GraphProfile G)
    {i j : α} (h : G.Adj i j) : extRank H p i j = p.rank i j :=
  if_pos h

private theorem le_extRank_of_not_adj (hGH : G ≤ H) (p : GraphProfile G) {i j : α}
    (h : ¬ G.Adj i j) : G.degree i + 1 ≤ extRank H p i j := by
  have hc := degree_add_card_newNbrs hGH i
  unfold extRank
  rw [if_neg h]
  split_ifs with h2
  · omega
  · omega

/-- The extension of a profile on `G` to a profile on `H ≥ G`. -/
private noncomputable def extProfile (H : SimpleGraph α) [DecidableRel H.Adj] (hGH : G ≤ H)
    (p : GraphProfile G) : GraphProfile H where
  rank := extRank H p
  rank_pos i j _ := by
    unfold extRank
    split_ifs with h1 h2
    · exact p.rank_pos i j h1
    · omega
    · omega
  rank_le i j hH := by
    have hc := degree_add_card_newNbrs hGH i
    unfold extRank
    split_ifs with h1 h2
    · have := p.rank_le i j h1
      omega
    · have := ((newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 h2⟩).isLt
      omega
    · exact absurd ⟨hH, h1⟩ h2
  rank_inj i j j' hj hj' heq := by
    unfold extRank at heq
    by_cases h1 : G.Adj i j <;> by_cases h1' : G.Adj i j'
    · rw [if_pos h1, if_pos h1'] at heq
      exact p.rank_inj i j j' h1 h1' heq
    · have h2' : H.Adj i j' ∧ ¬ G.Adj i j' := ⟨hj', h1'⟩
      rw [if_pos h1, if_neg h1', dif_pos h2'] at heq
      have := p.rank_le i j h1
      omega
    · have h2 : H.Adj i j ∧ ¬ G.Adj i j := ⟨hj, h1⟩
      rw [if_neg h1, if_pos h1', dif_pos h2] at heq
      have := p.rank_le i j' h1'
      omega
    · have h2 : H.Adj i j ∧ ¬ G.Adj i j := ⟨hj, h1⟩
      have h2' : H.Adj i j' ∧ ¬ G.Adj i j' := ⟨hj', h1'⟩
      rw [if_neg h1, if_neg h1', dif_pos h2, dif_pos h2'] at heq
      have h3 : (newNbrs G H i).equivFin ⟨j, mem_newNbrs.2 h2⟩ =
          (newNbrs G H i).equivFin ⟨j', mem_newNbrs.2 h2'⟩ :=
        Fin.ext (by omega)
      exact congrArg Subtype.val ((newNbrs G H i).equivFin.injective h3)
  rank_self i := by
    have h1 : ¬ G.Adj i i := G.irrefl
    have h2 : ¬ (H.Adj i i ∧ ¬ G.Adj i i) := fun h ↦ H.irrefl h.1
    unfold extRank
    rw [if_neg h1, dif_neg h2]

end Mono

/-- **Monotonicity under subgraphs.** -/
theorem GraphBound.mono {α : Type*} [Fintype α] {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hGH : G ≤ H) {k : ℕ} (h : GraphBound H k) : GraphBound G k := by
  intro p
  obtain ⟨μ, hacc, hstab⟩ := h (extProfile H hGH p)
  have hinvμ : ∀ i, μ.val (μ.val i) = i := μ.property
  obtain ⟨m', hm'⟩ : ∃ m' : α → α, ∀ i, m' i = if G.Adj i (μ.val i) then μ.val i else i :=
    ⟨_, fun _ ↦ rfl⟩
  have hm'_pos : ∀ i, G.Adj i (μ.val i) → m' i = μ.val i := fun i hi ↦ by rw [hm', if_pos hi]
  have hm'_neg : ∀ i, ¬ G.Adj i (μ.val i) → m' i = i := fun i hi ↦ by rw [hm', if_neg hi]
  have hinv : Function.Involutive m' := by
    intro i
    by_cases hi : G.Adj i (μ.val i)
    · have hi' : G.Adj (μ.val i) (μ.val (μ.val i)) := by
        rw [hinvμ]
        exact hi.symm
      rw [hm'_pos i hi, hm'_pos _ hi', hinvμ]
    · rw [hm'_neg i hi, hm'_neg i hi]
  refine ⟨⟨hinv.toPerm m', hinv⟩, ?_, ?_⟩
  · intro i
    change m' i = i ∨ G.Adj i (m' i)
    by_cases hi : G.Adj i (μ.val i)
    · right
      rw [hm'_pos i hi]
      exact hi
    · left
      exact hm'_neg i hi
  · rintro i j ⟨hadj, hne, hri, hrj⟩
    change m' i ≠ j at hne
    change p.rank i j + k ≤ p.rank i (m' i) at hri
    change p.rank j i + k ≤ p.rank j (m' j) at hrj
    have key : ∀ a, p.rank a (m' a) ≤ extRank H p a (μ.val a) := by
      intro a
      by_cases ha : G.Adj a (μ.val a)
      · rw [hm'_pos a ha, extRank_of_adj H p ha]
      · rw [hm'_neg a ha, p.rank_self]
        exact le_extRank_of_not_adj hGH p ha
    refine hstab i j ⟨hGH hadj, ?_, ?_, ?_⟩
    · intro hmi
      apply hne
      have hi : G.Adj i (μ.val i) := by
        rw [hmi]
        exact hadj
      rw [hm'_pos i hi, hmi]
    · change extRank H p i j + k ≤ extRank H p i (μ.val i)
      rw [extRank_of_adj H p hadj]
      exact hri.trans (key i)
    · change extRank H p j i + k ≤ extRank H p j (μ.val j)
      rw [extRank_of_adj H p hadj.symm]
      exact hrj.trans (key j)

end Roommates
