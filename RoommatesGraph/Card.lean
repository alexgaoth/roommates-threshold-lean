import RoommatesGraph.Complete
import RoommatesGraph.Mono
import RoommatesGraph.Transport
import RoommatesGraph.Upper

/-!
# A bound for each graph from the number of agents

With monotonicity and the theorem for complete graphs, each profile on each graph with `n ≥ 7`
agents has a `⌊(n - 1) / 2⌋`-stable matching. Thus a profile with no `k`-stable matching, `k ≥ 3`,
has at least `2 * k + 3` agents.
-/

namespace Roommates

/-- **Each graph with `n ≥ 7` agents:** each profile has a `⌊(n - 1) / 2⌋`-stable matching. -/
theorem graphBound_of_card {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card α) : GraphBound G ((Fintype.card α - 1) / 2) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let H : SimpleGraph (Fin (Fintype.card α)) := G.comap e.symm.toEmbedding
  have he : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b) := by
    intro a b
    simp [H]
  have h1 : GraphBound (⊤ : SimpleGraph (Fin (Fintype.card α))) ((Fintype.card α - 1) / 2) :=
    graphBound_top hn
  have h2 : GraphBound H ((Fintype.card α - 1) / 2) := GraphBound.mono le_top h1
  exact GraphBound.of_equiv e he h2

/-- A profile with no `k`-stable matching, `k ≥ 3`, has at least `2 * k + 3` agents. -/
theorem card_ge_of_no_stable {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : GraphProfile G) {k : ℕ} (hk : 3 ≤ k) (h : ∀ μ : Matching α, ¬ IsKStable G p.rank k μ) :
    2 * k + 3 ≤ Fintype.card α := by
  by_contra hlt
  rcases le_or_gt 7 (Fintype.card α) with h7 | h6
  · obtain ⟨μ, hμ⟩ := graphBound_of_card G h7 p
    exact h μ (hμ.mono (by omega))
  · obtain ⟨μ, hμ⟩ := exists_isKStable_of_rank_self_le G p.rank 3 p.rank_pos (fun i ↦ by
      have h1 := p.rank_self i
      have h2 := G.degree_lt_card_verts i
      omega)
    exact h μ (hμ.mono hk)

end Roommates
