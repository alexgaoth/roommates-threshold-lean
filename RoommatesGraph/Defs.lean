import RoommatesEven.Upstream
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Approximate stability on an acceptability graph: definitions

Model of A. Fanelli and L. Moscardelli, *Approximately Stable Matching*, ECAI 2025, Section 2
(https://doi.org/10.3233/FAIA251234). The agents are the vertices of a finite graph `G`. Agent `i`
ranks its neighbours `1, …, deg i` without ties; being single has rank `deg i + 1`. A pair of
adjacent agents `k`-blocks a matching when each of the two gains at least `k` rank positions
(`Roommates.IsKBlockingPair`, from the problem statement in `formal-conjectures`).

* `GraphProfile G`: a strict preference profile on `G`.
* `GraphBound G k`: each profile on `G` has a `k`-stable matching. `graphThreshold G` is the
  least such `k ≥ 1`.
* `DegreeBound Δ k`: each profile on each finite graph of maximum degree at most `Δ` has a
  `k`-stable matching. `degreeThreshold Δ` is the least such `k ≥ 1`.
-/

namespace Roommates

/-- A strict preference profile on the acceptability graph `G`: agent `i` ranks its neighbours
`1, …, deg i` without ties, and being single has rank `deg i + 1`. The value `rank i j` for a
`j ≠ i` that is not a neighbour of `i` is not used. -/
structure GraphProfile {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] where
  /-- `rank i j` is the position of `j` in the list of `i` (`1` is the best); `rank i i` is the
  rank of being single. -/
  rank : α → α → ℕ
  rank_pos : ∀ i j, G.Adj i j → 1 ≤ rank i j
  rank_le : ∀ i j, G.Adj i j → rank i j ≤ G.degree i
  rank_inj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j'
  rank_self : ∀ i, rank i i = G.degree i + 1

namespace GraphProfile

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem rank_lt_self (p : GraphProfile G) {i j : α} (h : G.Adj i j) : p.rank i j < p.rank i i := by
  have h1 := p.rank_le i j h
  have h2 := p.rank_self i
  omega

/-- Each rank `1, …, deg i` is the rank of a neighbour of `i`. -/
theorem exists_rank_eq (p : GraphProfile G) (i : α) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ G.degree i) :
    ∃ j, G.Adj i j ∧ p.rank i j = r := by
  have hinj : Set.InjOn (fun j ↦ p.rank i j - 1) (G.neighborFinset i : Set α) := by
    intro j hj j' hj' h
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj hj'
    have hj1 := p.rank_pos i j hj
    have hj1' := p.rank_pos i j' hj'
    have h' : p.rank i j - 1 = p.rank i j' - 1 := h
    exact p.rank_inj i j j' hj hj' (by omega)
  have hsub : (G.neighborFinset i).image (fun j ↦ p.rank i j - 1) ⊆
      Finset.range (G.degree i) := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    rw [SimpleGraph.mem_neighborFinset] at hj
    have hj1 := p.rank_pos i j hj
    have hj2 := p.rank_le i j hj
    exact Finset.mem_range.mpr (by omega)
  have hcard : (Finset.range (G.degree i)).card ≤
      ((G.neighborFinset i).image (fun j ↦ p.rank i j - 1)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hr : r - 1 ∈ (G.neighborFinset i).image (fun j ↦ p.rank i j - 1) := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hr
  rw [SimpleGraph.mem_neighborFinset] at hj
  have hj1 := p.rank_pos i j hj
  have hjr' : p.rank i j - 1 = r - 1 := hjr
  exact ⟨j, hj, by omega⟩

/-- If the ranks of the neighbours of `i` are exactly `1, …, rank i i - 1`, then `i` has
`rank i i - 1` neighbours. -/
theorem degree_add_one_eq_of_surj (rank : α → α → ℕ) (i : α) (hself : 1 ≤ rank i i)
    (hpos : ∀ j, G.Adj i j → 1 ≤ rank i j) (hlt : ∀ j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    (hsurj : ∀ r, 1 ≤ r → r < rank i i → ∃ j, G.Adj i j ∧ rank i j = r) :
    G.degree i + 1 = rank i i := by
  have hcard : (G.neighborFinset i).card = (Finset.range (rank i i - 1)).card := by
    refine Finset.card_bij (fun j _ ↦ rank i j - 1) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      have h1 := hpos j hj
      have h2 := hlt j hj
      show rank i j - 1 ∈ Finset.range (rank i i - 1)
      exact Finset.mem_range.mpr (by omega)
    · intro j hj j' hj' h
      rw [SimpleGraph.mem_neighborFinset] at hj hj'
      have h1 := hpos j hj
      have h1' := hpos j' hj'
      have h' : rank i j - 1 = rank i j' - 1 := h
      exact hinj j j' hj hj' (by omega)
    · intro b hb
      rw [Finset.mem_range] at hb
      obtain ⟨j, hj, hjr⟩ := hsurj (b + 1) (by omega) (by omega)
      refine ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hj, ?_⟩
      show rank i j - 1 = b
      omega
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_range] at hcard
  omega

/-- A profile from a rank function that uses exactly the ranks `1, …, rank i i - 1` on the
neighbours of `i`. -/
def ofSurj (rank : α → α → ℕ) (hself : ∀ i, 1 ≤ rank i i)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j) (hlt : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    (hsurj : ∀ i r, 1 ≤ r → r < rank i i → ∃ j, G.Adj i j ∧ rank i j = r) : GraphProfile G where
  rank := rank
  rank_pos := hpos
  rank_le i j h := by
    have h1 := degree_add_one_eq_of_surj rank i (hself i) (hpos i) (hlt i) (hinj i) (hsurj i)
    have h2 := hlt i j h
    omega
  rank_inj := hinj
  rank_self i :=
    (degree_add_one_eq_of_surj rank i (hself i) (hpos i) (hlt i) (hinj i) (hsurj i)).symm

@[simp] theorem ofSurj_rank (rank : α → α → ℕ) (hself : ∀ i, 1 ≤ rank i i)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j) (hlt : ∀ i j, G.Adj i j → rank i j < rank i i)
    (hinj : ∀ i j j', G.Adj i j → G.Adj i j' → rank i j = rank i j' → j = j')
    (hsurj : ∀ i r, 1 ≤ r → r < rank i i → ∃ j, G.Adj i j ∧ rank i j = r) :
    (ofSurj (G := G) rank hself hpos hlt hinj hsurj).rank = rank := rfl

end GraphProfile

/-- A larger `k` is a weaker condition. -/
theorem IsKStable.mono {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ} {k k' : ℕ}
    {μ : Matching α} (h : IsKStable G rank k μ) (hk : k ≤ k') : IsKStable G rank k' μ := by
  refine ⟨h.1, fun i j hb ↦ h.2 i j ⟨hb.1, hb.2.1, ?_, ?_⟩⟩
  · have := hb.2.2.1
    omega
  · have := hb.2.2.2
    omega

section Graph

variable {α : Type*} [Fintype α]

/-- Each profile on `G` has a `k`-stable matching. -/
def GraphBound (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : GraphProfile G, ∃ μ : Matching α, IsKStable G p.rank k μ

theorem GraphBound.of_le {G : SimpleGraph α} [DecidableRel G.Adj] {k k' : ℕ}
    (h : GraphBound G k) (hk : k ≤ k') : GraphBound G k' := fun p ↦
  let ⟨μ, hμ⟩ := h p
  ⟨μ, hμ.mono hk⟩

/-- With `k` larger than the number of agents, the empty matching is `k`-stable. -/
theorem exists_graphThreshold (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 0 < k ∧ GraphBound G k := by
  refine ⟨Fintype.card α + 1, Nat.zero_lt_succ _, fun p ↦ ⟨emptyMatching _, ?_⟩⟩
  refine ⟨isAcceptable_emptyMatching _, fun i j h ↦ ?_⟩
  rcases h with ⟨hadj, _, hi, _⟩
  have h1 := p.rank_pos i j hadj
  have h2 : p.rank i ((emptyMatching α).val i) = G.degree i + 1 := p.rank_self i
  have h3 := G.degree_lt_card_verts i
  omega

open scoped Classical in
/-- The least `k ≥ 1` such that each profile on `G` has a `k`-stable matching. -/
noncomputable def graphThreshold (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Nat.find (exists_graphThreshold G)

theorem graphThreshold_spec (G : SimpleGraph α) [DecidableRel G.Adj] :
    0 < graphThreshold G ∧ GraphBound G (graphThreshold G) := by
  classical
  exact Nat.find_spec (exists_graphThreshold G)

theorem graphThreshold_le {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (h : GraphBound G k) : graphThreshold G ≤ k := by
  classical
  exact Nat.find_min' (exists_graphThreshold G) ⟨hk, h⟩

/-- If no profile-independent bound below `k` holds, the threshold is at least `k`. -/
theorem le_graphThreshold {G : SimpleGraph α} [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ j, 0 < j → GraphBound G j → k ≤ j) : k ≤ graphThreshold G :=
  h _ (graphThreshold_spec G).1 (graphThreshold_spec G).2

end Graph

/-- Each profile on each finite graph of maximum degree at most `Δ` has a `k`-stable matching. -/
def DegreeBound (Δ k : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (p : GraphProfile G),
    (∀ v, G.degree v ≤ Δ) → ∃ μ : Matching α, IsKStable G p.rank k μ

theorem DegreeBound.anti {Δ Δ' k : ℕ} (h : DegreeBound Δ k) (hΔ : Δ' ≤ Δ) : DegreeBound Δ' k :=
  fun α _ G _ p hdeg ↦ h α G p fun v ↦ (hdeg v).trans hΔ

theorem DegreeBound.of_le {Δ k k' : ℕ} (h : DegreeBound Δ k) (hk : k ≤ k') : DegreeBound Δ k' :=
  fun α _ G _ p hdeg ↦
    let ⟨μ, hμ⟩ := h α G p hdeg
    ⟨μ, hμ.mono hk⟩

/-- With `k = Δ + 1`, the empty matching is `k`-stable. -/
theorem exists_degreeThreshold (Δ : ℕ) : ∃ k : ℕ, 0 < k ∧ DegreeBound Δ k := by
  refine ⟨Δ + 1, Nat.zero_lt_succ _, fun α _ G _ p hdeg ↦ ⟨emptyMatching _, ?_⟩⟩
  refine ⟨isAcceptable_emptyMatching _, fun i j h ↦ ?_⟩
  rcases h with ⟨hadj, _, hi, _⟩
  have h1 := p.rank_pos i j hadj
  have h2 : p.rank i ((emptyMatching α).val i) = G.degree i + 1 := p.rank_self i
  have h3 := hdeg i
  omega

open scoped Classical in
/-- The least `k ≥ 1` such that each profile on each finite graph of maximum degree at most `Δ`
has a `k`-stable matching. -/
noncomputable def degreeThreshold (Δ : ℕ) : ℕ :=
  Nat.find (exists_degreeThreshold Δ)

theorem degreeThreshold_spec (Δ : ℕ) : 0 < degreeThreshold Δ ∧ DegreeBound Δ (degreeThreshold Δ) := by
  classical
  exact Nat.find_spec (exists_degreeThreshold Δ)

theorem degreeThreshold_le {Δ k : ℕ} (hk : 0 < k) (h : DegreeBound Δ k) : degreeThreshold Δ ≤ k := by
  classical
  exact Nat.find_min' (exists_degreeThreshold Δ) ⟨hk, h⟩

end Roommates
