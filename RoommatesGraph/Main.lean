import RoommatesGraph.Upper
import RoommatesGraph.CompleteLower
import RoommatesGraph.Bipartite
import RoommatesGraph.TightStable
import RoommatesGraph.Card
import RoommatesGraph.ObstructionMin
import RoommatesGraph.VertexCover
import RoommatesGraph.TwoHighDeg
import RoommatesGraph.Multipartite
import RoommatesGraph.MaxDegBound
import RoommatesGraph.Tri3Bound
import RoommatesGraph.DenseBound
import RoommatesGraph.OddDenseBound
import RoommatesGraph.EvenMultipartite
import RoommatesGraph.EvenDense4
import RoommatesGraph.Tri3QBound
import RoommatesGraph.TrapObstruction
import RoommatesGraph.SmallTight
import RoommatesGraph.TrapObstructionMin
import RoommatesGraph.EvenDense4Struct
import RoommatesGraph.EvenDense4MaxDeg
import RoommatesGraph.HighDegBipartite
import RoommatesGraph.EvenDense5
import RoommatesGraph.HighDegSharp
import RoommatesGraph.OddTripartiteThree
import RoommatesGraph.EvenBipartiteJoin
import RoommatesGraph.EvenAlphaTwo
import RoommatesGraph.CoreClique
import RoommatesGraph.VertexCoverGeneral
import RoommatesGraph.HighDegCapSharp
import RoommatesGraph.ApexTripartite
import RoommatesGraph.TwoDegenerateUnbounded
import RoommatesGraph.VertexCoverTight
import RoommatesGraph.ThreeColorableBound
import RoommatesGraph.ThreeColorableSharp
import RoommatesGraph.EvenTripartite
import RoommatesGraph.BalancedOrientation
import RoommatesGraph.RelaxedOrientation
import RoommatesGraph.VertexCoverSubTwo
import RoommatesGraph.HighGirthThreshold
import RoommatesGraph.MatchingNumber
import RoommatesGraph.BlockBound
import RoommatesGraph.TreewidthCodegree
import RoommatesGraph.OuterC4FreeK4
import RoommatesGraph.TwoCoreThreshold
import RoommatesGraph.FeedbackEdgeThreshold
import RoommatesGraph.SmallFeedbackEdge
import RoommatesGraph.FeedbackVertexSet
import RoommatesGraph.FeedbackVertexTight
import RoommatesGraph.EdgeBipartization
import RoommatesGraph.DegreeExceedance
import RoommatesGraph.TreedepthThreshold
import RoommatesGraph.TreedepthSix
import RoommatesGraph.PathwidthThreshold
import RoommatesGraph.FactorCriticalBound
import RoommatesGraph.InterlockingTight
import RoommatesGraph.InterlockingTrapMin
import RoommatesGraph.RelaxedTrapObstruction
import RoommatesGraph.CubicComplementBound

/-!
# End statements: the degree bound is attained for every maximum degree

`degreeThreshold Δ = ⌈(Δ + 1) / 2⌉` for every `Δ`. The upper bound is Theorem 1 of Fanelli and
Moscardelli (ECAI 2025). The lower bound is new for `Δ ≥ 6`: the complete graphs attain the
bound only for `Δ ≤ 5` (`stabilityThreshold_lt_degreeThreshold`), but the graphs `Tight.G k`
attain it for every `Δ`.
-/

namespace Roommates

/-- The degree bound (Fanelli–Moscardelli, Theorem 1): maximum degree `Δ ≤ 2 * k - 1`. -/
theorem degreeBound_of_le {Δ k : ℕ} (h : Δ + 1 ≤ 2 * k) : DegreeBound Δ k := by
  intro α _ G _ p hdeg
  refine exists_isKStable_of_rank_self_le G p.rank k p.rank_pos fun i ↦ ?_
  have h1 := p.rank_self i
  have h2 := hdeg i
  omega

/-- Maximum degree `2 * k` does not guarantee a `k`-stable matching. -/
theorem not_degreeBound {k : ℕ} (hk : 1 ≤ k) : ¬ DegreeBound (2 * k) k := by
  intro h
  obtain ⟨μ, hμ⟩ := h (Tight.V k) (Tight.G k) (Tight.profile k hk)
    fun v ↦ (Tight.degree_eq hk v).le
  exact Tight.no_stable hk μ hμ

/-- **The degree bound is attained for every maximum degree:**
`degreeThreshold Δ = ⌈(Δ + 1) / 2⌉`. -/
theorem degreeThreshold_eq (Δ : ℕ) : degreeThreshold Δ = (Δ + 2) / 2 := by
  apply le_antisymm
  · exact degreeThreshold_le (by omega) (degreeBound_of_le (by omega))
  · by_contra hlt
    obtain ⟨hpos, hbound⟩ := degreeThreshold_spec Δ
    exact not_degreeBound hpos (hbound.anti (by omega))

/-- **Complete graphs are not extremal from `Δ = 6`:** the threshold of the complete graph on
`Δ + 1` agents is less than the threshold of the graphs of maximum degree `Δ`. -/
theorem stabilityThreshold_lt_degreeThreshold {Δ : ℕ} (hΔ : 6 ≤ Δ) :
    stabilityThreshold (Δ + 1) < degreeThreshold Δ := by
  have h := stabilityThreshold_le_half (N := Δ + 1) (by omega)
  rw [degreeThreshold_eq]
  omega

section Graph

variable {α : Type*} [Fintype α]

/-- The degree bound for one graph. -/
theorem graphThreshold_le_of_degree (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ}
    (h : ∀ v, G.degree v ≤ Δ) : graphThreshold G ≤ (Δ + 2) / 2 := by
  refine graphThreshold_le (by omega) fun p ↦ ?_
  refine exists_isKStable_of_rank_self_le G p.rank _ p.rank_pos fun i ↦ ?_
  have h1 := p.rank_self i
  have h2 := h i
  omega

/-- **Monotonicity:** a subgraph on the same vertex set has a smaller or equal threshold. -/
theorem graphThreshold_mono {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) : graphThreshold G ≤ graphThreshold H :=
  graphThreshold_le (graphThreshold_spec H).1 ((graphThreshold_spec H).2.mono hGH)

/-- **General subgraph monotonicity (edge and vertex deletion):** an injective graph homomorphism
`G → H` implies `graphThreshold G ≤ graphThreshold H`. -/
theorem graphThreshold_le_of_injective {β : Type*} [Fintype β] {G : SimpleGraph α}
    {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α → β) (hf_inj : Function.Injective f) (hf_adj : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    graphThreshold G ≤ graphThreshold H :=
  graphThreshold_le (graphThreshold_spec H).1
    ((graphThreshold_spec H).2.of_injective f hf_inj hf_adj)

/-- **Disjoint-union decomposition:** `K(G ⊔ H) = max (K(G), K(H))`. -/
theorem graphThreshold_disjointUnion {β : Type*} [Fintype β] (G : SimpleGraph α)
    (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphThreshold (disjointUnion G H) = max (graphThreshold G) (graphThreshold H) := by
  apply le_antisymm
  · refine graphThreshold_le (lt_of_lt_of_le (graphThreshold_spec G).1 (le_max_left _ _)) ?_
    exact ((graphThreshold_spec G).2.of_le (le_max_left _ _)).disjointUnion
      ((graphThreshold_spec H).2.of_le (le_max_right _ _))
  · exact max_le
      (graphThreshold_le_of_injective Sum.inl Sum.inl_injective fun _ _ h ↦ h)
      (graphThreshold_le_of_injective Sum.inr Sum.inr_injective fun _ _ h ↦ h)

/-- **Each graph with `n ≥ 7` agents has threshold at most `⌊(n - 1) / 2⌋`.** -/
theorem graphThreshold_le_of_card (G : SimpleGraph α) [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card α) : graphThreshold G ≤ (Fintype.card α - 1) / 2 :=
  graphThreshold_le (by omega) (graphBound_of_card G hn)

end Graph

/-- The graph `Tight.G k` has maximum degree `2 * k` and threshold `k + 1`. -/
theorem graphThreshold_tight {k : ℕ} (hk : 1 ≤ k) : graphThreshold (Tight.G k) = k + 1 := by
  apply le_antisymm
  · have h := graphThreshold_le_of_degree (Tight.G k) (Δ := 2 * k)
      fun v ↦ (Tight.degree_eq hk v).le
    omega
  · by_contra hlt
    obtain ⟨hpos, hbound⟩ := graphThreshold_spec (Tight.G k)
    obtain ⟨μ, hμ⟩ := hbound.of_le (k' := k) (by omega) (Tight.profile k hk)
    exact Tight.no_stable hk μ hμ

end Roommates
