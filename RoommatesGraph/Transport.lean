import RoommatesGraph.Defs

/-!
# Invariance under a bijection of the agents
-/

namespace Roommates

/-- Invariance under a bijection of the agents that preserves adjacency. -/
theorem GraphBound.of_equiv {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : α ≃ β)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) {k : ℕ} (h : GraphBound H k) :
    GraphBound G k := by
  intro p
  -- Adjacency in `H`, read through `e.symm`.
  have hadj : ∀ x y, H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
    intro x y
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  -- Degrees agree.
  have hdeg : ∀ x, H.degree x = G.degree (e.symm x) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      exact (hadj x y).1 hy
    · intro y _ y' _ hyy'
      exact e.symm.injective hyy'
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      refine ⟨e b, ?_, e.symm_apply_apply b⟩
      rw [SimpleGraph.mem_neighborFinset, hadj, e.symm_apply_apply]
      exact hb
  -- The profile on `H`.
  let q : GraphProfile H :=
    { rank := fun x y ↦ p.rank (e.symm x) (e.symm y)
      rank_pos := fun x y hxy ↦ p.rank_pos _ _ ((hadj x y).1 hxy)
      rank_le := fun x y hxy ↦ by
        rw [hdeg x]
        exact p.rank_le _ _ ((hadj x y).1 hxy)
      rank_inj := fun x y y' hxy hxy' hr ↦
        e.symm.injective (p.rank_inj _ _ _ ((hadj x y).1 hxy) ((hadj x y').1 hxy') hr)
      rank_self := fun x ↦ by
        rw [hdeg x]
        exact p.rank_self _ }
  obtain ⟨μ, hacc, hblock⟩ := h q
  have hμ : ∀ x, μ.val (μ.val x) = x := μ.property
  refine ⟨⟨(e.trans μ.val).trans e.symm, ?_⟩, ?_, ?_⟩
  · intro a
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hμ, e.symm_apply_apply]
  · intro a
    show e.symm (μ.val (e a)) = a ∨ G.Adj a (e.symm (μ.val (e a)))
    rcases hacc (e a) with h1 | h1
    · left
      rw [h1, e.symm_apply_apply]
    · right
      rw [he, e.apply_symm_apply]
      exact h1
  · rintro a b ⟨hab, hne, h1, h2⟩
    refine hblock (e a) (e b) ⟨(he a b).1 hab, ?_, ?_, ?_⟩
    · intro hEq
      apply hne
      show e.symm (μ.val (e a)) = b
      rw [hEq, e.symm_apply_apply]
    · show p.rank (e.symm (e a)) (e.symm (e b)) + k ≤
        p.rank (e.symm (e a)) (e.symm (μ.val (e a)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact h1
    · show p.rank (e.symm (e b)) (e.symm (e a)) + k ≤
        p.rank (e.symm (e b)) (e.symm (μ.val (e b)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact h2

end Roommates
