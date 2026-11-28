import RoommatesGraph.Defs
import RoommatesEven.Main

/-!
# Complete graphs

A profile on the complete graph on `Fin n` is the same as a `CompleteProfile n` of the problem
statement. Thus the theorem for complete graphs (`Roommates.even_case`, `Roommates.odd_case`) is
a statement about `GraphBound ⊤`.
-/

namespace Roommates

/-- Each vertex of the complete graph on `Fin n` has degree `n - 1`. -/
private theorem degree_top_fin {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] (i : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree i = n - 1 := by
  have h := SimpleGraph.complete_graph_degree i
  rw [Fintype.card_fin] at h
  rw [← h]
  congr
  exact Subsingleton.elim _ _

/-- A profile on the complete graph gives a complete profile with the same ranks. -/
theorem exists_completeProfile {n : ℕ} (p : GraphProfile (⊤ : SimpleGraph (Fin n))) :
    ∃ q : CompleteProfile n, q.partnerRank = p.rank := by
  have hself : ∀ i : Fin n, p.rank i i = n := fun i => by
    have h1 := p.rank_self i
    have h2 := degree_top_fin i
    have h3 := i.pos
    omega
  have hpos : ∀ i j : Fin n, 1 ≤ p.rank i j := fun i j => by
    by_cases h : i = j
    · subst h
      rw [hself]
      exact i.pos
    · exact p.rank_pos i j ((SimpleGraph.top_adj i j).2 h)
  have hle : ∀ i j : Fin n, i ≠ j → p.rank i j ≤ n - 1 := fun i j h => by
    have h1 := p.rank_le i j ((SimpleGraph.top_adj i j).2 h)
    rwa [degree_top_fin] at h1
  have hlt : ∀ i j : Fin n, p.rank i j - 1 < n := fun i j => by
    by_cases h : i = j
    · subst h
      have h1 := hself i
      have h2 := i.pos
      omega
    · have h1 := hle i j h
      have h2 := i.pos
      omega
  let f : Fin n → Fin n → Fin n := fun i j => ⟨p.rank i j - 1, hlt i j⟩
  have hinj : ∀ i, Function.Injective (f i) := fun i j j' h => by
    have h' : p.rank i j - 1 = p.rank i j' - 1 := congrArg Fin.val h
    have h1 := hpos i j
    have h2 := hpos i j'
    have h3 : p.rank i j = p.rank i j' := by omega
    have h4 := hself i
    have h5 := i.pos
    by_cases hj : i = j
    · by_cases hj' : i = j'
      · exact hj.symm.trans hj'
      · exfalso
        have h6 := hle i j' hj'
        rw [← hj] at h3
        omega
    · by_cases hj' : i = j'
      · exfalso
        have h6 := hle i j hj
        rw [← hj'] at h3
        omega
      · exact p.rank_inj i j j' ((SimpleGraph.top_adj i j).2 hj)
          ((SimpleGraph.top_adj i j').2 hj') h3
  have hbij : ∀ i, Function.Bijective (f i) := fun i => Finite.injective_iff_bijective.1 (hinj i)
  refine ⟨⟨fun i => Equiv.ofBijective (f i) (hbij i), fun i => ?_⟩, ?_⟩
  · show p.rank i i - 1 + 1 = n
    have h1 := hself i
    have h2 := i.pos
    omega
  · funext i j
    show p.rank i j - 1 + 1 = p.rank i j
    have h1 := hpos i j
    omega

/-- A complete profile gives a profile on the complete graph with the same ranks. -/
theorem exists_graphProfile {n : ℕ} (q : CompleteProfile n) :
    ∃ p : GraphProfile (⊤ : SimpleGraph (Fin n)), p.rank = q.partnerRank := by
  refine ⟨⟨q.partnerRank, fun i j _ => Nat.succ_pos _, fun i j h => ?_, fun i j j' _ _ h => ?_,
    fun i => ?_⟩, rfl⟩
  · rw [degree_top_fin]
    have hne : i ≠ j := (SimpleGraph.top_adj i j).1 h
    have h1 := q.self_last i
    have h2 : (q.rank i j).val ≠ (q.rank i i).val := fun h' =>
      hne ((q.rank i).injective (Fin.ext h')).symm
    have h3 := (q.rank i j).isLt
    show (q.rank i j).val + 1 ≤ n - 1
    omega
  · have h' : (q.rank i j).val + 1 = (q.rank i j').val + 1 := h
    exact (q.rank i).injective (Fin.ext (by omega))
  · rw [degree_top_fin, CompleteProfile.partnerRank_self]
    have h1 := i.pos
    omega

theorem graphBound_top_iff (n k : ℕ) :
    GraphBound (⊤ : SimpleGraph (Fin n)) k ↔
      ∀ q : CompleteProfile n, ∃ μ : Matching (Fin n), IsKStable ⊤ q.partnerRank k μ := by
  constructor
  · intro h q
    obtain ⟨p, hp⟩ := exists_graphProfile q
    obtain ⟨μ, hμ⟩ := h p
    exact ⟨μ, hp ▸ hμ⟩
  · intro h p
    obtain ⟨q, hq⟩ := exists_completeProfile p
    obtain ⟨μ, hμ⟩ := h q
    exact ⟨μ, hq ▸ hμ⟩

/-- On complete graphs, `graphThreshold` is the threshold of the problem statement. -/
theorem graphThreshold_top (n : ℕ) :
    graphThreshold (⊤ : SimpleGraph (Fin n)) = stabilityThreshold n := by
  apply le_antisymm
  · exact graphThreshold_le (stabilityThreshold_spec n).1
      ((graphBound_top_iff n _).2 (stabilityThreshold_spec n).2)
  · exact stabilityThreshold_le (graphThreshold_spec _).1
      ((graphBound_top_iff n _).1 (graphThreshold_spec _).2)

/-- The theorem for complete graphs, as a statement about `GraphBound`. -/
theorem graphBound_top {n : ℕ} (hn : 7 ≤ n) :
    GraphBound (⊤ : SimpleGraph (Fin n)) ((n - 1) / 2) := by
  rw [graphBound_top_iff]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
  · have h : (2 * m + 2 - 1) / 2 = m := by omega
    rw [h]
    exact fun q => even_case (by omega) q
  · have h : (2 * m + 1 - 1) / 2 = m := by omega
    rw [h]
    exact fun q => odd_case (by omega) q

end Roommates
