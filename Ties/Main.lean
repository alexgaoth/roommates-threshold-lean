import RoommatesGraph.Main

/-!
# `k`-Stable Matchings with Ties (Open Problem 4 of Fanelli–Moscardelli, ECAI 2025)

Formalizes preference profiles with ties under four natural rank conventions:
* `dense`   — Convention (a): tie-class index ("1223"), single = `c_i + 1`.
* `comp`    — Convention (b): standard competition / min-rank ("1224"), single = `deg i + 1`.
* `maxRank` — Convention (c): modified competition / max-rank ("1334"), single = `deg i + 1`.
* `midRank` — Convention (d): fractional / mid-rank (doubled in `ℕ` with threshold `2 * k`).
-/

namespace Roommates.Ties

/-- A preference profile with ties on the acceptability graph `G`.
For each agent `i`, `tier i : α → ℕ` induces a weak order on `G.neighborFinset i`:
`i` strictly prefers `j` to `j'` iff `tier i j < tier i j'`, and is indifferent iff
`tier i j = tier i j'`. Being single (`i`) is strictly worse than every neighbor. -/
structure TieProfile {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] where
  tier : α → α → ℕ

/-- The four rank conventions for preference lists with ties. -/
inductive TieConvention : Type
  | dense
  | comp
  | maxRank
  | midRank
  deriving DecidableEq, Repr

namespace TieProfile

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Convention (a): dense / tie-class index (`1..c_i` on neighbors, `c_i + 1` for single). -/
def rankDense (p : TieProfile G) (i j : α) : ℕ :=
  if G.Adj i j then
    1 + (((G.neighborFinset i).filter fun w ↦ p.tier i w < p.tier i j).image (p.tier i)).card
  else
    1 + ((G.neighborFinset i).image (p.tier i)).card

/-- Convention (b): standard competition / min-rank (`1 + #{w : w ≻_i j}`, single `deg i + 1`). -/
def rankComp (p : TieProfile G) (i j : α) : ℕ :=
  if G.Adj i j then
    1 + ((G.neighborFinset i).filter fun w ↦ p.tier i w < p.tier i j).card
  else
    G.degree i + 1

/-- Convention (c): modified competition / max-rank (`#{w : w ⪰_i j}`, single `deg i + 1`). -/
def rankMax (p : TieProfile G) (i j : α) : ℕ :=
  if G.Adj i j then
    ((G.neighborFinset i).filter fun w ↦ p.tier i w ≤ p.tier i j).card
  else
    G.degree i + 1

/-- Convention (d): doubled fractional / mid-rank (`rankComp + rankMax`, single `2 * (deg i + 1)`). -/
def rankMid2 (p : TieProfile G) (i j : α) : ℕ :=
  p.rankComp i j + p.rankMax i j

/-- Rank function associated with convention `c` (doubled for `midRank`). -/
def rank (c : TieConvention) (p : TieProfile G) : α → α → ℕ :=
  match c with
  | .dense   => p.rankDense
  | .comp    => p.rankComp
  | .maxRank => p.rankMax
  | .midRank => p.rankMid2

/-- Effective rank-gain threshold for parameter `k` under convention `c`. -/
def scaleK (c : TieConvention) (k : ℕ) : ℕ :=
  match c with
  | .midRank => 2 * k
  | _        => k

/-- `k`-stability of a matching `μ` for a tie profile `p` under convention `c`. -/
def IsKStable (c : TieConvention) (p : TieProfile G) (k : ℕ) (μ : Matching α) : Prop :=
  Roommates.IsKStable G (p.rank c) (scaleK c k) μ

/-- Strict preference of `i` for `j` over `y` (where `j` is a neighbor and `y` is a neighbor or `i`). -/
def StrictPref (p : TieProfile G) (i j y : α) : Prop :=
  y = i ∨ (G.Adj i y ∧ p.tier i j < p.tier i y)

/-- Classical weak stability (`k = 1` with ties): acceptable and no mutually strictly improving pair. -/
def IsWeaklyStable (p : TieProfile G) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, G.Adj i j → μ.val i ≠ j →
    ¬ (p.StrictPref i j (μ.val i) ∧ p.StrictPref j i (μ.val j))

theorem rankDense_pos (p : TieProfile G) (i j : α) (_ : G.Adj i j) : 1 ≤ p.rankDense i j := by
  unfold rankDense; by_cases h : G.Adj i j <;> simp [h]

theorem rankComp_pos (p : TieProfile G) (i j : α) (_ : G.Adj i j) : 1 ≤ p.rankComp i j := by
  unfold rankComp; by_cases h : G.Adj i j <;> simp [h]

theorem rankMax_pos (p : TieProfile G) (i j : α) (h : G.Adj i j) : 1 ≤ p.rankMax i j := by
  unfold rankMax
  rw [if_pos h]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, le_rfl⟩⟩

theorem rankMid2_pos (p : TieProfile G) (i j : α) (h : G.Adj i j) : 2 ≤ p.rankMid2 i j := by
  have h1 := p.rankComp_pos i j h
  have h2 := p.rankMax_pos i j h
  unfold rankMid2; omega

theorem rank_pos (c : TieConvention) (p : TieProfile G) (i j : α) (h : G.Adj i j) :
    1 ≤ p.rank c i j := by
  cases c with
  | dense => exact p.rankDense_pos i j h
  | comp => exact p.rankComp_pos i j h
  | maxRank => exact p.rankMax_pos i j h
  | midRank =>
    dsimp [rank]
    have := p.rankMid2_pos i j h
    omega

theorem rankDense_self (p : TieProfile G) (i : α) :
    p.rankDense i i = 1 + ((G.neighborFinset i).image (p.tier i)).card := by
  unfold rankDense; rw [if_neg (G.loopless i)]

theorem rankDense_self_le (p : TieProfile G) (i : α) : p.rankDense i i ≤ G.degree i + 1 := by
  rw [rankDense_self]
  have h := Finset.card_image_le (f := p.tier i) (s := G.neighborFinset i)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

theorem rankComp_self (p : TieProfile G) (i : α) : p.rankComp i i = G.degree i + 1 := by
  unfold rankComp; rw [if_neg (G.loopless i)]

theorem rankMax_self (p : TieProfile G) (i : α) : p.rankMax i i = G.degree i + 1 := by
  unfold rankMax; rw [if_neg (G.loopless i)]

theorem rankMid2_self (p : TieProfile G) (i : α) : p.rankMid2 i i = 2 * (G.degree i + 1) := by
  unfold rankMid2; rw [rankComp_self, rankMax_self]; omega

theorem rank_self_le_scale (c : TieConvention) (p : TieProfile G) (i : α) :
    p.rank c i i ≤ scaleK c (G.degree i + 1) := by
  cases c with
  | dense => exact p.rankDense_self_le i
  | comp => simp [rank, scaleK, rankComp_self]
  | maxRank => simp [rank, scaleK, rankMax_self]
  | midRank => simp [rank, scaleK, rankMid2_self]

theorem IsKStable.mono {c : TieConvention} {p : TieProfile G} {k k' : ℕ} {μ : Matching α}
    (h : p.IsKStable c k μ) (hk : k ≤ k') : p.IsKStable c k' μ := by
  refine Roommates.IsKStable.mono h ?_
  cases c <;> simp [scaleK] <;> omega

/-- **Degree upper bound for all four tie conventions:** if `deg(i) + 1 ≤ 2 * k` for every agent,
then every tie profile on `G` admits a `k`-stable matching under convention `c`.
Uses `Roommates.exists_isKStable_of_rank_self_le` (which does not require injectivity of `rank`). -/
theorem exists_isKStable_of_degree_le (c : TieConvention) (p : TieProfile G) {k : ℕ}
    (hdeg : ∀ i, G.degree i + 1 ≤ 2 * k) : ∃ μ : Matching α, p.IsKStable c k μ := by
  refine Roommates.exists_isKStable_of_rank_self_le G (p.rank c) (scaleK c k)
    (p.rank_pos c) fun i ↦ ?_
  have h1 := p.rank_self_le_scale c i
  have h2 := hdeg i
  cases c <;> dsimp [scaleK] at h1 ⊢ <;> omega

end TieProfile

/-! ### Threshold definitions -/

section Thresholds

variable {α : Type*} [Fintype α]

/-- Every tie profile on `G` admits a `k`-stable matching under convention `c`. -/
def TieGraphBound (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : TieProfile G, ∃ μ : Matching α, p.IsKStable c k μ

theorem TieGraphBound.of_le {c : TieConvention} {G : SimpleGraph α} [DecidableRel G.Adj]
    {k k' : ℕ} (h : TieGraphBound c G k) (hk : k ≤ k') : TieGraphBound c G k' := fun p ↦
  let ⟨μ, hμ⟩ := h p
  ⟨μ, hμ.mono hk⟩

theorem exists_tiesGraphThreshold (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ k : ℕ, 0 < k ∧ TieGraphBound c G k := by
  refine ⟨Fintype.card α + 1, Nat.zero_lt_succ _, fun p ↦
    p.exists_isKStable_of_degree_le c fun i ↦ ?_⟩
  have h := G.degree_lt_card_verts i
  omega

open scoped Classical in
/-- The least `k ≥ 1` such that every tie profile on `G` has a `k`-stable matching under `c`. -/
noncomputable def tiesGraphThreshold (c : TieConvention) (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℕ :=
  Nat.find (exists_tiesGraphThreshold c G)

theorem tiesGraphThreshold_spec (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] :
    0 < tiesGraphThreshold c G ∧ TieGraphBound c G (tiesGraphThreshold c G) := by
  classical
  exact Nat.find_spec (exists_tiesGraphThreshold c G)

theorem tiesGraphThreshold_le {c : TieConvention} {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (h : TieGraphBound c G k) : tiesGraphThreshold c G ≤ k := by
  classical
  exact Nat.find_min' (exists_tiesGraphThreshold c G) ⟨hk, h⟩

theorem le_tiesGraphThreshold {c : TieConvention} {G : SimpleGraph α} [DecidableRel G.Adj]
    {k : ℕ} (h : ∀ j, 0 < j → TieGraphBound c G j → k ≤ j) : k ≤ tiesGraphThreshold c G :=
  h _ (tiesGraphThreshold_spec c G).1 (tiesGraphThreshold_spec c G).2

/-- Threshold on the complete graph `K_N` with ties under convention `c`. -/
noncomputable def tiesCompleteThreshold (c : TieConvention) (N : ℕ) : ℕ :=
  tiesGraphThreshold c (⊤ : SimpleGraph (Fin N))

theorem tiesGraphThreshold_le_of_degree (c : TieConvention) (G : SimpleGraph α)
    [DecidableRel G.Adj] {Δ : ℕ} (h : ∀ v, G.degree v ≤ Δ) :
    tiesGraphThreshold c G ≤ (Δ + 2) / 2 :=
  tiesGraphThreshold_le (by omega) fun p ↦ p.exists_isKStable_of_degree_le c fun i ↦ by
    have := h i; omega

end Thresholds

/-- Every tie profile on every finite graph of max degree `≤ Δ` has a `k`-stable matching. -/
def TieDegreeBound (c : TieConvention) (Δ k : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (p : TieProfile G),
    (∀ v, G.degree v ≤ Δ) → ∃ μ : Matching α, p.IsKStable c k μ

theorem TieDegreeBound.of_le {c : TieConvention} {Δ k k' : ℕ} (h : TieDegreeBound c Δ k)
    (hk : k ≤ k') : TieDegreeBound c Δ k' := fun α _ G _ p hdeg ↦
  let ⟨μ, hμ⟩ := h α G p hdeg
  ⟨μ, hμ.mono hk⟩

theorem exists_tiesDegreeThreshold (c : TieConvention) (Δ : ℕ) :
    ∃ k : ℕ, 0 < k ∧ TieDegreeBound c Δ k :=
  ⟨(Δ + 2) / 2, by omega, fun _ _ _ _ p hdeg ↦
    p.exists_isKStable_of_degree_le c fun i ↦ by have := hdeg i; omega⟩

open scoped Classical in
/-- The least `k ≥ 1` guaranteeing a `k`-stable matching with ties on every graph of max degree
at most `Δ` under convention `c`. -/
noncomputable def tiesDegreeThreshold (c : TieConvention) (Δ : ℕ) : ℕ :=
  Nat.find (exists_tiesDegreeThreshold c Δ)

theorem tiesDegreeThreshold_spec (c : TieConvention) (Δ : ℕ) :
    0 < tiesDegreeThreshold c Δ ∧ TieDegreeBound c Δ (tiesDegreeThreshold c Δ) := by
  classical
  exact Nat.find_spec (exists_tiesDegreeThreshold c Δ)

theorem tiesDegreeThreshold_le {c : TieConvention} {Δ k : ℕ} (hk : 0 < k)
    (h : TieDegreeBound c Δ k) : tiesDegreeThreshold c Δ ≤ k := by
  classical
  exact Nat.find_min' (exists_tiesDegreeThreshold c Δ) ⟨hk, h⟩

/-! ### Lemma E1: Strict profiles embed into `TieProfile` identically under all four conventions -/

section StrictEmbed

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- View a strict `GraphProfile G` as a `TieProfile G`. -/
def ofStrict (p : GraphProfile G) : TieProfile G := ⟨p.rank⟩

private theorem card_filter_lt_ofStrict (p : GraphProfile G) {i j : α} (hij : G.Adj i j) :
    ((G.neighborFinset i).filter fun w ↦ p.rank i w < p.rank i j).card = p.rank i j - 1 := by
  have h1 := p.rank_pos i j hij
  have h2 := p.rank_le i j hij
  refine Finset.card_bij (fun w _ ↦ p.rank i w - 1) ?_ ?_ ?_ |>.trans (Finset.card_range _)
  · intro w hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    have hw1 := p.rank_pos i w hw.1
    dsimp only
    exact Finset.mem_range.mpr (by omega)
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have h1' := p.rank_pos i w1 hw1.1
    have h2' := p.rank_pos i w2 hw2.1
    dsimp only at heq
    exact p.rank_inj i w1 w2 hw1.1 hw2.1 (by omega)
  · intro b hb
    rw [Finset.mem_range] at hb
    obtain ⟨w, hw, hwr⟩ := p.exists_rank_eq i (r := b + 1) (by omega) (by omega)
    refine ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, by omega⟩, ?_⟩
    dsimp only
    omega

private theorem card_filter_le_ofStrict (p : GraphProfile G) {i j : α} (hij : G.Adj i j) :
    ((G.neighborFinset i).filter fun w ↦ p.rank i w ≤ p.rank i j).card = p.rank i j := by
  have h1 := p.rank_pos i j hij
  have h2 := p.rank_le i j hij
  refine Finset.card_bij (fun w _ ↦ p.rank i w - 1) ?_ ?_ ?_ |>.trans (Finset.card_range _)
  · intro w hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    have hw1 := p.rank_pos i w hw.1
    dsimp only
    exact Finset.mem_range.mpr (by omega)
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have h1' := p.rank_pos i w1 hw1.1
    have h2' := p.rank_pos i w2 hw2.1
    dsimp only at heq
    exact p.rank_inj i w1 w2 hw1.1 hw2.1 (by omega)
  · intro b hb
    rw [Finset.mem_range] at hb
    obtain ⟨w, hw, hwr⟩ := p.exists_rank_eq i (r := b + 1) (by omega) (by omega)
    refine ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, by omega⟩, ?_⟩
    dsimp only
    omega

theorem ofStrict_rankDense (p : GraphProfile G) (i j : α) (hj : j = i ∨ G.Adj i j) :
    (ofStrict p).rankDense i j = p.rank i j := by
  unfold TieProfile.rankDense ofStrict
  rcases hj with hji | hij
  · rw [hji, if_neg (G.loopless i), p.rank_self i]
    have hinj : Set.InjOn (p.rank i) (G.neighborFinset i : Set α) := fun w1 hw1 w2 hw2 h ↦
      p.rank_inj i w1 w2 ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw2) h
    rw [Finset.card_image_of_injOn hinj, SimpleGraph.card_neighborFinset_eq_degree]; omega
  · rw [if_pos hij]
    have hinj : Set.InjOn (p.rank i)
        (((G.neighborFinset i).filter fun w ↦ p.rank i w < p.rank i j) : Set α) := by
      intro w1 hw1 w2 hw2 h
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw1 hw2
      exact p.rank_inj i w1 w2 hw1.1 hw2.1 h
    rw [Finset.card_image_of_injOn hinj, card_filter_lt_ofStrict p hij]
    have := p.rank_pos i j hij; omega

theorem ofStrict_rankComp (p : GraphProfile G) (i j : α) (hj : j = i ∨ G.Adj i j) :
    (ofStrict p).rankComp i j = p.rank i j := by
  unfold TieProfile.rankComp ofStrict
  rcases hj with hji | hij
  · rw [hji, if_neg (G.loopless i), p.rank_self i]
  · rw [if_pos hij, card_filter_lt_ofStrict p hij]
    have := p.rank_pos i j hij; omega

theorem ofStrict_rankMax (p : GraphProfile G) (i j : α) (hj : j = i ∨ G.Adj i j) :
    (ofStrict p).rankMax i j = p.rank i j := by
  unfold TieProfile.rankMax ofStrict
  rcases hj with hji | hij
  · rw [hji, if_neg (G.loopless i), p.rank_self i]
  · rw [if_pos hij, card_filter_le_ofStrict p hij]

theorem ofStrict_rankMid2 (p : GraphProfile G) (i j : α) (hj : j = i ∨ G.Adj i j) :
    (ofStrict p).rankMid2 i j = 2 * p.rank i j := by
  unfold TieProfile.rankMid2
  rw [ofStrict_rankComp p i j hj, ofStrict_rankMax p i j hj]; omega

theorem ofStrict_isKStable_iff (c : TieConvention) (p : GraphProfile G) (k : ℕ) (μ : Matching α) :
    (ofStrict p).IsKStable c k μ ↔ Roommates.IsKStable G p.rank k μ := by
  refine ⟨fun ⟨hacc, hblk⟩ ↦ ⟨hacc, fun i j hb ↦ hblk i j ?_⟩,
          fun ⟨hacc, hblk⟩ ↦ ⟨hacc, fun i j hb ↦ hblk i j ?_⟩⟩
  · rcases hb with ⟨hadj, hne, hi, hj⟩
    refine ⟨hadj, hne, ?_, ?_⟩
    · cases c with
      | dense => rw [TieProfile.rank, ofStrict_rankDense p i j (.inr hadj),
          ofStrict_rankDense p i (μ.val i) (hacc i)]; exact hi
      | comp => rw [TieProfile.rank, ofStrict_rankComp p i j (.inr hadj),
          ofStrict_rankComp p i (μ.val i) (hacc i)]; exact hi
      | maxRank => rw [TieProfile.rank, ofStrict_rankMax p i j (.inr hadj),
          ofStrict_rankMax p i (μ.val i) (hacc i)]; exact hi
      | midRank => rw [TieProfile.rank, TieProfile.scaleK, ofStrict_rankMid2 p i j (.inr hadj),
          ofStrict_rankMid2 p i (μ.val i) (hacc i)]; omega
    · cases c with
      | dense => rw [TieProfile.rank, ofStrict_rankDense p j i (.inr hadj.symm),
          ofStrict_rankDense p j (μ.val j) (hacc j)]; exact hj
      | comp => rw [TieProfile.rank, ofStrict_rankComp p j i (.inr hadj.symm),
          ofStrict_rankComp p j (μ.val j) (hacc j)]; exact hj
      | maxRank => rw [TieProfile.rank, ofStrict_rankMax p j i (.inr hadj.symm),
          ofStrict_rankMax p j (μ.val j) (hacc j)]; exact hj
      | midRank => rw [TieProfile.rank, TieProfile.scaleK, ofStrict_rankMid2 p j i (.inr hadj.symm),
          ofStrict_rankMid2 p j (μ.val j) (hacc j)]; omega
  · rcases hb with ⟨hadj, hne, hi, hj⟩
    refine ⟨hadj, hne, ?_, ?_⟩
    · cases c with
      | dense => rw [TieProfile.rank, ofStrict_rankDense p i j (.inr hadj),
          ofStrict_rankDense p i (μ.val i) (hacc i)] at hi; exact hi
      | comp => rw [TieProfile.rank, ofStrict_rankComp p i j (.inr hadj),
          ofStrict_rankComp p i (μ.val i) (hacc i)] at hi; exact hi
      | maxRank => rw [TieProfile.rank, ofStrict_rankMax p i j (.inr hadj),
          ofStrict_rankMax p i (μ.val i) (hacc i)] at hi; exact hi
      | midRank => rw [TieProfile.rank, TieProfile.scaleK, ofStrict_rankMid2 p i j (.inr hadj),
          ofStrict_rankMid2 p i (μ.val i) (hacc i)] at hi; omega
    · cases c with
      | dense => rw [TieProfile.rank, ofStrict_rankDense p j i (.inr hadj.symm),
          ofStrict_rankDense p j (μ.val j) (hacc j)] at hj; exact hj
      | comp => rw [TieProfile.rank, ofStrict_rankComp p j i (.inr hadj.symm),
          ofStrict_rankComp p j (μ.val j) (hacc j)] at hj; exact hj
      | maxRank => rw [TieProfile.rank, ofStrict_rankMax p j i (.inr hadj.symm),
          ofStrict_rankMax p j (μ.val j) (hacc j)] at hj; exact hj
      | midRank => rw [TieProfile.rank, TieProfile.scaleK, ofStrict_rankMid2 p j i (.inr hadj.symm),
          ofStrict_rankMid2 p j (μ.val j) (hacc j)] at hj; omega

theorem graphThreshold_le_tiesGraphThreshold (c : TieConvention) (G : SimpleGraph α)
    [DecidableRel G.Adj] : graphThreshold G ≤ tiesGraphThreshold c G := by
  obtain ⟨hpos, hbound⟩ := tiesGraphThreshold_spec c G
  refine graphThreshold_le hpos fun p ↦ ?_
  obtain ⟨μ, hμ⟩ := hbound (ofStrict p)
  exact ⟨μ, (ofStrict_isKStable_iff c p _ μ).mp hμ⟩

theorem degreeThreshold_le_tiesDegreeThreshold (c : TieConvention) (Δ : ℕ) :
    degreeThreshold Δ ≤ tiesDegreeThreshold c Δ := by
  obtain ⟨hpos, hbound⟩ := tiesDegreeThreshold_spec c Δ
  refine degreeThreshold_le hpos fun α _ G _ p hdeg ↦ ?_
  obtain ⟨μ, hμ⟩ := hbound α G (ofStrict p) hdeg
  exact ⟨μ, (ofStrict_isKStable_iff c p _ μ).mp hμ⟩

end StrictEmbed

/-- **Theorem T1.1 (Degree threshold with ties, all four conventions):**
`tiesDegreeThreshold c Δ = ⌈(Δ + 1) / 2⌉` for every convention `c` and every `Δ`. -/
theorem tiesDegreeThreshold_eq (c : TieConvention) (Δ : ℕ) :
    tiesDegreeThreshold c Δ = (Δ + 2) / 2 := by
  apply le_antisymm
  · exact tiesDegreeThreshold_le (by omega) fun _ _ _ _ p hdeg ↦
      p.exists_isKStable_of_degree_le c fun i ↦ by have := hdeg i; omega
  · calc (Δ + 2) / 2 = degreeThreshold Δ := (degreeThreshold_eq Δ).symm
      _ ≤ tiesDegreeThreshold c Δ := degreeThreshold_le_tiesDegreeThreshold c Δ

/-! ### Theorem T1.2: Convention (a) (`dense`) equals the strict threshold on every graph -/

section DenseEq

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Auxiliary strict tie-breaking of a `TieProfile G`, built by lexicographically ordering
`(p.tier i w, index w)` via `Fintype.equivFin α`. -/
private noncomputable def tieBreakKey (p : TieProfile G) (i w : α) : ℕ :=
  p.tier i w * (Fintype.card α + 1) + (Fintype.equivFin α w).val

private theorem tieBreakKey_inj (p : TieProfile G) (i : α) :
    Function.Injective (tieBreakKey p i) := by
  intro a b h
  unfold tieBreakKey at h
  have ha := (Fintype.equivFin α a).isLt
  have hb := (Fintype.equivFin α b).isLt
  have ht : p.tier i a = p.tier i b := by nlinarith
  have hval : (Fintype.equivFin α a).val = (Fintype.equivFin α b).val := by nlinarith
  exact (Fintype.equivFin α).injective (Fin.ext hval)

private theorem tieBreakKey_lt_of_tier_lt (p : TieProfile G) (i a b : α)
    (h : p.tier i a < p.tier i b) : tieBreakKey p i a < tieBreakKey p i b := by
  unfold tieBreakKey
  have ha := (Fintype.equivFin α a).isLt
  have hb := (Fintype.equivFin α b).isLt
  nlinarith

private noncomputable def tieBreakRank (p : TieProfile G) (i j : α) : ℕ :=
  if G.Adj i j then
    1 + ((G.neighborFinset i).filter fun w ↦ tieBreakKey p i w < tieBreakKey p i j).card
  else
    G.degree i + 1

private theorem tieBreakRank_strictMono_key (p : TieProfile G) {i j j' : α}
    (hj : G.Adj i j) (hj' : G.Adj i j') (hlt : tieBreakKey p i j < tieBreakKey p i j') :
    tieBreakRank p i j < tieBreakRank p i j' := by
  unfold tieBreakRank
  rw [if_pos hj, if_pos hj']
  have hsub : (G.neighborFinset i).filter (fun w ↦ tieBreakKey p i w < tieBreakKey p i j) ⊂
      (G.neighborFinset i).filter (fun w ↦ tieBreakKey p i w < tieBreakKey p i j') := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hj, hlt⟩,
        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 hlt⟩
  have hltc := Finset.card_lt_card hsub
  omega

/-- Strict tie-breaking profile `q : GraphProfile G` of `p : TieProfile G`. -/
private noncomputable def tieBreakProfile (p : TieProfile G) : GraphProfile G where
  rank := tieBreakRank p
  rank_pos i j h := by unfold tieBreakRank; rw [if_pos h]; omega
  rank_le i j h := by
    unfold tieBreakRank
    rw [if_pos h]
    have hss : (G.neighborFinset i).filter (fun w ↦ tieBreakKey p i w < tieBreakKey p i j) ⊂
        G.neighborFinset i := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr h,
          fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
      · exact Finset.filter_subset _ _
    have hc := Finset.card_lt_card hss
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    omega
  rank_inj i j j' hj hj' heq := by
    rcases lt_trichotomy (tieBreakKey p i j) (tieBreakKey p i j') with hlt | he | hgt
    · exact absurd heq (ne_of_lt (tieBreakRank_strictMono_key p hj hj' hlt))
    · exact tieBreakKey_inj p i he
    · exact absurd heq.symm (ne_of_lt (tieBreakRank_strictMono_key p hj' hj hgt))
  rank_self i := by unfold tieBreakRank; rw [if_neg (G.loopless i)]

/-- Key rank-gap domination for Convention (a): any dense-rank improvement `k ≥ 1` is at most
the rank improvement in `tieBreakProfile p`. -/
theorem rankDense_gap_le_tieBreak (p : TieProfile G) {i j y : α} {k : ℕ}
    (hk : 1 ≤ k) (hj : G.Adj i j) (hy : y = i ∨ G.Adj i y)
    (hgap : p.rankDense i j + k ≤ p.rankDense i y) :
    (tieBreakProfile p).rank i j + k ≤ (tieBreakProfile p).rank i y := by
  classical
  set N := G.neighborFinset i
  set f := p.tier i
  set key := tieBreakKey p i
  have hjN : j ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).mpr hj
  rcases hy with hyi | hyj
  · rw [hyi] at hgap ⊢
    have h_rk_j : p.rankDense i j = 1 + ((N.filter fun w ↦ f w < f j).image f).card := by
      unfold TieProfile.rankDense; rw [if_pos hj]
    have h_rk_i : p.rankDense i i = 1 + (N.image f).card := p.rankDense_self i
    have h_q_j : (tieBreakProfile p).rank i j = 1 + (N.filter fun w ↦ key w < key j).card := by
      change tieBreakRank p i j = _; unfold tieBreakRank; rw [if_pos hj]
    have h_q_i : (tieBreakProfile p).rank i i = N.card + 1 := by
      rw [(tieBreakProfile p).rank_self i, SimpleGraph.card_neighborFinset_eq_degree]
    set Skey := N.filter fun w ↦ key j ≤ key w
    have hpart_key : (N.filter fun w ↦ key w < key j).card + Skey.card = N.card := by
      simpa [Skey, not_lt] using Finset.filter_card_add_filter_neg_card_eq_card (s := N)
        (p := fun w ↦ key w < key j)
    have hsub_img : N.image f ⊆ ((N.filter fun w ↦ f w < f j).image f) ∪ Skey.image f := by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      by_cases hlt : f w < f j
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩, rfl⟩)
      · by_cases heq : f w = f j
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨hjN, le_rfl⟩, heq.symm⟩)
        · have hgt : f j < f w := by omega
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hw, le_of_lt (tieBreakKey_lt_of_tier_lt p i j w hgt)⟩, rfl⟩)
    have hcard_u := (Finset.card_le_card hsub_img).trans (Finset.card_union_le _ _)
    have hcard_s := Finset.card_image_le (f := f) (s := Skey)
    omega
  · have h_rk_j : p.rankDense i j = 1 + ((N.filter fun w ↦ f w < f j).image f).card := by
      unfold TieProfile.rankDense; rw [if_pos hj]
    have h_rk_y : p.rankDense i y = 1 + ((N.filter fun w ↦ f w < f y).image f).card := by
      unfold TieProfile.rankDense; rw [if_pos hyj]
    have hfjy : f j < f y := by
      by_contra hge
      push_neg at hge
      have hsub : (N.filter fun w ↦ f w < f y) ⊆ (N.filter fun w ↦ f w < f j) := fun w hw ↦ by
        rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, lt_of_lt_of_le hw.2 hge⟩
      have := Finset.card_le_card (Finset.image_subset_image (f := f) hsub)
      omega
    have hkey_jy : key j < key y := tieBreakKey_lt_of_tier_lt p i j y hfjy
    have h_q_j : (tieBreakProfile p).rank i j = 1 + (N.filter fun w ↦ key w < key j).card := by
      change tieBreakRank p i j = _; unfold tieBreakRank; rw [if_pos hj]
    have h_q_y : (tieBreakProfile p).rank i y = 1 + (N.filter fun w ↦ key w < key y).card := by
      change tieBreakRank p i y = _; unfold tieBreakRank; rw [if_pos hyj]
    set Akey := N.filter fun w ↦ key w < key j
    set Bkey := N.filter fun w ↦ key j ≤ key w ∧ key w < key y
    have hdisj : Disjoint Akey Bkey := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hunion : Akey ∪ Bkey = N.filter fun w ↦ key w < key y := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Akey, Bkey]
      constructor
      · rintro (⟨hN, h1⟩ | ⟨hN, _, h2⟩)
        · exact ⟨hN, lt_trans h1 hkey_jy⟩
        · exact ⟨hN, h2⟩
      · rintro ⟨hN, hlt⟩
        by_cases h1 : key w < key j
        · exact Or.inl ⟨hN, h1⟩
        · exact Or.inr ⟨hN, by omega, hlt⟩
    have hpart : Akey.card + Bkey.card = (N.filter fun w ↦ key w < key y).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsub_img : (N.filter fun w ↦ f w < f y).image f ⊆
        ((N.filter fun w ↦ f w < f j).image f) ∪ Bkey.image f := by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_filter] at hw
      by_cases hlt : f w < f j
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw.1, hlt⟩, rfl⟩)
      · by_cases heq : f w = f j
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨hjN, le_rfl, hkey_jy⟩, heq.symm⟩)
        · have hgt : f j < f w := by omega
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hw.1, le_of_lt (tieBreakKey_lt_of_tier_lt p i j w hgt),
              tieBreakKey_lt_of_tier_lt p i w y hw.2⟩, rfl⟩)
    have hcard_u := (Finset.card_le_card hsub_img).trans (Finset.card_union_le _ _)
    have hcard_b := Finset.card_image_le (f := f) (s := Bkey)
    omega

/-- **Lemma E3:** Any `k`-stable matching (`k ≥ 1`) of `tieBreakProfile p` is `k`-stable for `p`
under Convention (a) (`dense`). -/
theorem isKStable_dense_of_tieBreak (p : TieProfile G) {k : ℕ} (hk : 1 ≤ k) {μ : Matching α}
    (hμ : Roommates.IsKStable G (tieBreakProfile p).rank k μ) :
    p.IsKStable .dense k μ := by
  refine ⟨hμ.1, fun i j hb ↦ hμ.2 i j ?_⟩
  rcases hb with ⟨hadj, hne, hi, hj⟩
  exact ⟨hadj, hne,
    rankDense_gap_le_tieBreak p hk hadj (hμ.1 i) hi,
    rankDense_gap_le_tieBreak p hk hadj.symm (hμ.1 j) hj⟩

/-- **Theorem T1.2 (Convention (a) equals the strict threshold on EVERY finite graph `G`):** -/
theorem tiesGraphThreshold_dense_eq (G : SimpleGraph α) [DecidableRel G.Adj] :
    tiesGraphThreshold .dense G = graphThreshold G := by
  apply le_antisymm
  · obtain ⟨hpos, hbound⟩ := graphThreshold_spec G
    refine tiesGraphThreshold_le hpos fun p ↦ ?_
    obtain ⟨μ, hμ⟩ := hbound (tieBreakProfile p)
    exact ⟨μ, isKStable_dense_of_tieBreak p hpos hμ⟩
  · exact graphThreshold_le_tiesGraphThreshold .dense G

end DenseEq

/-- Corollary of T1.2 for complete graphs `N ≥ 7`: Convention (a) gives `⌊(N - 1) / 2⌋`. -/
theorem tiesCompleteThreshold_dense_of_ge_seven {N : ℕ} (hN : 7 ≤ N) :
    tiesCompleteThreshold .dense N = (N - 1) / 2 := by
  unfold tiesCompleteThreshold
  rw [tiesGraphThreshold_dense_eq, graphThreshold_top, stabilityThreshold_eq_half hN]

/-- Corollary of T1.2 for complete graphs `1 ≤ N ≤ 6`: Convention (a) gives `⌈N / 2⌉`. -/
theorem tiesCompleteThreshold_dense_of_le_six {N : ℕ} (h1 : 1 ≤ N) (h6 : N ≤ 6) :
    tiesCompleteThreshold .dense N = (N + 1) / 2 := by
  unfold tiesCompleteThreshold
  rw [tiesGraphThreshold_dense_eq, graphThreshold_top, stabilityThreshold_eq_of_le_six h1 h6]

/-! ### Helper: fixed-point-free involution on a finite set has even cardinality -/

section EvenInvol

/-- A finset closed under an involution with no fixed points in the finset has even cardinality. -/
theorem even_card_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hinv : ∀ x ∈ S, f (f x) = x) (hmem : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp at h; subst h; exact ⟨0, rfl⟩
    · have hfa : f a ∈ S := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      set S' := (S.erase a).erase (f a)
      have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hcard : S'.card + 2 = S.card := by
        have h1 : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
        have hc1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
        have hc2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        omega
      have hEven' : Even S'.card := by
        refine ih S'.card (by omega) S' ?_ ?_ ?_ rfl
        · intro x hx; exact hinv x (hS'_sub hx)
        · intro x hx
          have hxS := hS'_sub hx
          have hxf : x ≠ f a := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hxa ?_, Finset.mem_erase.mpr ⟨fun heq ↦ hxf ?_, hmem x hxS⟩⟩
          · have := congrArg f heq; rw [hinv x hxS, hinv a ha] at this; exact this
          · have := congrArg f heq; rw [hinv x hxS] at this; exact this
        · intro x hx; exact hne x (hS'_sub hx)
      rcases hEven' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

/-- On a finset `S` of odd cardinality, any involution `μ` has a vertex in `S` that is either
fixed by `μ` or mapped outside `S`. -/
theorem exists_unmatched_in_odd {α : Type*} [DecidableEq α] (S : Finset α) (hodd : Odd S.card)
    (μ : Matching α) : ∃ u ∈ S, μ.val u = u ∨ μ.val u ∉ S := by
  by_contra hall
  push_neg at hall
  have heven : Even S.card :=
    even_card_of_fpf_invol S μ.val (fun x _ ↦ μ.2 x) (fun x hx ↦ (hall x hx).2)
      (fun x hx ↦ (hall x hx).1)
  exact (Nat.not_even_iff_odd.mpr hodd) heven

end EvenInvol

/-! ### Theorem T1.3(b): Standard competition / min-rank (`comp`) on `K_N` -/

section CompComplete

/-- Circular distance `(j - i) mod M`. -/
private def circDist (M i j : ℕ) : ℕ := (j + M - i) % M

private theorem circDist_self {M a : ℕ} (ha : a < M) : circDist M a a = 0 := by
  unfold circDist
  have h : a + M - a = M := by omega
  rw [h, Nat.mod_self]

private theorem circDist_add_cancel {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a + circDist M a b) % M = b := by
  unfold circDist
  by_cases h : a ≤ b
  · have hm : (b + M - a) % M = b - a := by
      have h1 : b + M - a = (b - a) + M := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have h2 : a + (b - a) = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]
  · have hm : (b + M - a) % M = b + M - a := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have h2 : a + (b + M - a) = b + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem circDist_add_symm {M a b : ℕ} (ha : a < M) (hb : b < M) (hne : a ≠ b) :
    circDist M a b + circDist M b a = M := by
  unfold circDist
  by_cases h : a < b
  · have h1 : (b + M - a) % M = b - a := by
      have : b + M - a = (b - a) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a + M - b) % M = a + M - b := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (b + M - a) % M = b + M - a := Nat.mod_eq_of_lt (by omega)
    have h2 : (a + M - b) % M = a - b := by
      have : a + M - b = (a - b) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem circDist_step {M a r : ℕ} (ha : a < M) (hr : r < M) :
    circDist M a ((a + r) % M) = r := by
  unfold circDist
  by_cases h : a + r < M
  · rw [Nat.mod_eq_of_lt h]
    have : a + r + M - a = r + M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hmod : (a + r) % M = a + r - M := by
      have h1 : a + r = (a + r - M) + M := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : a + r - M + M - a = r := by omega
    rw [this, Nat.mod_eq_of_lt hr]

/-- The circular-tournament tie profile on `K_N` (`N ≥ 3`, `k = (N - 1) / 2`, `M = 2k + 1`). -/
private def compProfile (N : ℕ) : TieProfile (⊤ : SimpleGraph (Fin N)) where
  tier i j :=
    if i.val < 2 * ((N - 1) / 2) + 1 then
      if j.val < 2 * ((N - 1) / 2) + 1 then
        if 1 ≤ circDist (2 * ((N - 1) / 2) + 1) i.val j.val ∧
            circDist (2 * ((N - 1) / 2) + 1) i.val j.val ≤ (N - 1) / 2 then 0 else 1
      else 2
    else 0

private theorem compProfile_card_tier0 {N : ℕ} (hN : 3 ≤ N) (i : Fin N)
    (hi : i.val < 2 * ((N - 1) / 2) + 1) :
    (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      fun w ↦ (compProfile N).tier i w = 0).card = (N - 1) / 2 := by
  refine Finset.card_bij
    (fun w _ ↦ circDist (2 * ((N - 1) / 2) + 1) i.val w.val - 1) ?_ ?_ ?_ |>.trans
    (Finset.card_range ((N - 1) / 2))
  · intro w hw
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    have htier : (compProfile N).tier i w = 0 := hw.2
    unfold compProfile at htier; dsimp only at htier; rw [if_pos hi] at htier
    split_ifs at htier with hwM hcond
    dsimp only; exact Finset.mem_range.mpr (by omega)
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have ht1 : (compProfile N).tier i w1 = 0 := hw1.2
    have ht2 : (compProfile N).tier i w2 = 0 := hw2.2
    unfold compProfile at ht1 ht2; dsimp only at ht1 ht2 heq
    rw [if_pos hi] at ht1 ht2
    split_ifs at ht1 with hw1M hc1
    split_ifs at ht2 with hw2M hc2
    have hd : circDist (2 * ((N - 1) / 2) + 1) i.val w1.val =
        circDist (2 * ((N - 1) / 2) + 1) i.val w2.val := by omega
    have h1 := circDist_add_cancel hi hw1M
    have h2 := circDist_add_cancel hi hw2M
    exact Fin.ext (by rw [← h1, ← h2, hd])
  · intro r hr
    rw [Finset.mem_range] at hr
    have hMN : 2 * ((N - 1) / 2) + 1 ≤ N := by omega
    let w : Fin N := ⟨(i.val + (r + 1)) % (2 * ((N - 1) / 2) + 1),
      lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩
    have hwM : w.val < 2 * ((N - 1) / 2) + 1 := Nat.mod_lt _ (by omega)
    have hdist : circDist (2 * ((N - 1) / 2) + 1) i.val w.val = r + 1 :=
      circDist_step hi (by omega)
    have hne : i ≠ w := by
      intro heq
      have h0 := circDist_self hi
      rw [← congrArg Fin.val heq, h0] at hdist
      omega
    refine ⟨w, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hne), ?_⟩, ?_⟩
    · unfold compProfile; dsimp only
      rw [if_pos hi, if_pos hwM, if_pos (by omega)]
    · dsimp only; omega

private theorem compProfile_rankComp_eq {N : ℕ} (hN : 3 ≤ N) {i j : Fin N}
    (hi : i.val < 2 * ((N - 1) / 2) + 1) (hj : j.val < 2 * ((N - 1) / 2) + 1) (hne : i ≠ j) :
    (compProfile N).rankComp i j =
      if 1 ≤ circDist (2 * ((N - 1) / 2) + 1) i.val j.val ∧
          circDist (2 * ((N - 1) / 2) + 1) i.val j.val ≤ (N - 1) / 2
      then 1 else (N - 1) / 2 + 1 := by
  unfold TieProfile.rankComp
  rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
  split_ifs with hcond
  · have htier : (compProfile N).tier i j = 0 := by
      unfold compProfile; dsimp only; rw [if_pos hi, if_pos hj, if_pos hcond]
    have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (compProfile N).tier i w < (compProfile N).tier i j) = ∅ := by
      rw [htier]; ext w; simp
    rw [hemp]; simp
  · have htier : (compProfile N).tier i j = 1 := by
      unfold compProfile; dsimp only; rw [if_pos hi, if_pos hj, if_neg hcond]
    have hfilt : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (compProfile N).tier i w < (compProfile N).tier i j) =
        ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          (fun w ↦ (compProfile N).tier i w = 0) := by
      rw [htier]; ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hfilt, compProfile_card_tier0 hN i hi]; omega

private theorem compProfile_rankComp_ge_of_out {N : ℕ} {i y : Fin N}
    (hi : i.val < 2 * ((N - 1) / 2) + 1) (hy : y = i ∨ ¬ y.val < 2 * ((N - 1) / 2) + 1) :
    2 * ((N - 1) / 2) + 1 ≤ (compProfile N).rankComp i y := by
  rcases hy with rfl | hyM
  · rw [TieProfile.rankComp_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]
    omega
  · have hne : i ≠ y := fun h ↦ hyM (h ▸ hi)
    unfold TieProfile.rankComp
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have htier : (compProfile N).tier i y = 2 := by
      unfold compProfile; dsimp only; rw [if_pos hi, if_neg hyM]
    have hsub : (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1 ∧ w ≠ i) ⊆
        ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          fun w ↦ (compProfile N).tier i w < (compProfile N).tier i y := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.top_adj _ _).mpr hw.2.2.symm), ?_⟩
      rw [htier]; unfold compProfile; dsimp only; rw [if_pos hi, if_pos hw.2.1]
      split_ifs <;> omega
    have hcard_T : (Finset.univ.filter fun w : Fin N ↦
        w.val < 2 * ((N - 1) / 2) + 1 ∧ w ≠ i).card = 2 * ((N - 1) / 2) := by
      have hT : (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1).card =
          2 * ((N - 1) / 2) + 1 := by
        refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_ |>.trans (Finset.card_range _)
        · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb
          rw [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
      have heq : (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1 ∧ w ≠ i) =
          (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1).erase i := by
        ext w; simp [and_comm]
      have hiT : i ∈ Finset.univ.filter (fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [heq, Finset.card_erase_of_mem hiT, hT]
      omega
    have := Finset.card_le_card hsub
    omega

/-- No `k`-stable matching exists for `compProfile N` when `N ≥ 3` and `k = (N - 1) / 2`. -/
theorem compProfile_no_kStable {N : ℕ} (hN : 3 ≤ N) (μ : Matching (Fin N)) :
    ¬ (compProfile N).IsKStable .comp ((N - 1) / 2) μ := by
  intro hstab
  have hMN : 2 * ((N - 1) / 2) + 1 ≤ N := by omega
  let T : Finset (Fin N) := Finset.univ.filter fun w ↦ w.val < 2 * ((N - 1) / 2) + 1
  have hTcard : T.card = 2 * ((N - 1) / 2) + 1 := by
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_ |>.trans (Finset.card_range _)
    · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      rw [Finset.mem_range] at hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  obtain ⟨u, huT, hu_out⟩ := exists_unmatched_in_odd T ⟨(N - 1) / 2, hTcard⟩ μ
  have huM : u.val < 2 * ((N - 1) / 2) + 1 := (Finset.mem_filter.mp huT).2
  have hu_out' : μ.val u = u ∨ ¬ (μ.val u).val < 2 * ((N - 1) / 2) + 1 := by
    rcases hu_out with h | h
    · exact Or.inl h
    · right; intro hlt; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hru_mu : 2 * ((N - 1) / 2) + 1 ≤ (compProfile N).rankComp u (μ.val u) :=
    compProfile_rankComp_ge_of_out huM hu_out'
  -- Take v = (u + k + 1) mod (2k + 1)
  let v : Fin N := ⟨(u.val + ((N - 1) / 2 + 1)) % (2 * ((N - 1) / 2) + 1),
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩
  have hvM : v.val < 2 * ((N - 1) / 2) + 1 := Nat.mod_lt _ (by omega)
  have hduv : circDist (2 * ((N - 1) / 2) + 1) u.val v.val = (N - 1) / 2 + 1 :=
    circDist_step huM (by omega)
  have huv : u ≠ v := by
    intro heq
    have h0 := circDist_self huM
    rw [← congrArg Fin.val heq, h0] at hduv; omega
  have hdvu : circDist (2 * ((N - 1) / 2) + 1) v.val u.val = (N - 1) / 2 := by
    have := circDist_add_symm huM hvM (fun h ↦ huv (Fin.ext h)); omega
  have hru_v : (compProfile N).rankComp u v = (N - 1) / 2 + 1 := by
    rw [compProfile_rankComp_eq hN huM hvM huv, if_neg (by omega)]
  have hrv_u : (compProfile N).rankComp v u = 1 := by
    rw [compProfile_rankComp_eq hN hvM huM huv.symm, if_pos (by omega)]
  have hmu_u_ne_v : μ.val u ≠ v := by
    rcases hu_out' with h | h
    · rw [h]; exact huv
    · intro heq; exact h (heq ▸ hvM)
  have hrv_mu_lt : (compProfile N).rankComp v (μ.val v) < (N - 1) / 2 + 1 := by
    by_contra hge
    push_neg at hge
    exact hstab.2 u v ⟨(SimpleGraph.top_adj _ _).mpr huv, hmu_u_ne_v,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; omega,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; omega⟩
  set w := μ.val v
  have hwM : w.val < 2 * ((N - 1) / 2) + 1 := by
    by_contra hwge
    have := compProfile_rankComp_ge_of_out hvM (Or.inr hwge)
    omega
  have hvw : v ≠ w := by
    intro heq
    have := compProfile_rankComp_ge_of_out hvM (Or.inl heq.symm)
    omega
  have hvw_rank := compProfile_rankComp_eq hN hvM hwM hvw
  have hdvw_le : 1 ≤ circDist (2 * ((N - 1) / 2) + 1) v.val w.val ∧
      circDist (2 * ((N - 1) / 2) + 1) v.val w.val ≤ (N - 1) / 2 := by
    by_contra hc; rw [if_neg hc] at hvw_rank; omega
  have huw : u ≠ w := by
    intro heq
    have hμw : μ.val w = v := μ.2 v
    rw [← heq] at hμw; exact hmu_u_ne_v hμw
  have hdvw_lt : circDist (2 * ((N - 1) / 2) + 1) v.val w.val < (N - 1) / 2 := by
    by_contra hge
    have hdk : circDist (2 * ((N - 1) / 2) + 1) v.val w.val = (N - 1) / 2 := by omega
    have h1 := circDist_add_cancel hvM hwM
    have h2 := circDist_add_cancel hvM huM
    exact huw (Fin.ext (show u.val = w.val from by rw [← h1, ← h2, hdk, hdvu]))
  have hduw : circDist (2 * ((N - 1) / 2) + 1) u.val w.val =
      (N - 1) / 2 + 1 + circDist (2 * ((N - 1) / 2) + 1) v.val w.val := by
    set d := circDist (2 * ((N - 1) / 2) + 1) v.val w.val
    have hw_eq : w.val = (u.val + ((N - 1) / 2 + 1 + d)) % (2 * ((N - 1) / 2) + 1) := by
      have h1 : w.val = (v.val + d) % (2 * ((N - 1) / 2) + 1) :=
        (circDist_add_cancel hvM hwM).symm
      rw [h1]
      change (((u.val + ((N - 1) / 2 + 1)) % (2 * ((N - 1) / 2) + 1)) + d) % _ = _
      rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hw_eq]
    exact circDist_step huM (by omega)
  have hdwu : circDist (2 * ((N - 1) / 2) + 1) w.val u.val =
      (2 * ((N - 1) / 2) + 1) - circDist (2 * ((N - 1) / 2) + 1) u.val w.val := by
    have := circDist_add_symm huM hwM (fun h ↦ huw (Fin.ext h)); omega
  have hdwv : circDist (2 * ((N - 1) / 2) + 1) w.val v.val =
      (2 * ((N - 1) / 2) + 1) - circDist (2 * ((N - 1) / 2) + 1) v.val w.val := by
    have := circDist_add_symm hvM hwM (fun h ↦ hvw (Fin.ext h)); omega
  have hru_w : (compProfile N).rankComp u w = (N - 1) / 2 + 1 := by
    rw [compProfile_rankComp_eq hN huM hwM huw, if_neg (by omega)]
  have hrw_u : (compProfile N).rankComp w u = 1 := by
    rw [compProfile_rankComp_eq hN hwM huM huw.symm, if_pos (by omega)]
  have hrw_v : (compProfile N).rankComp w v = (N - 1) / 2 + 1 := by
    rw [compProfile_rankComp_eq hN hwM hvM hvw.symm, if_neg (by omega)]
  have hmu_w : μ.val w = v := μ.2 v
  have hmu_u_ne_w : μ.val u ≠ w := by
    rcases hu_out' with h | h
    · rw [h]; exact huw
    · intro heq; exact h (heq ▸ hwM)
  exact hstab.2 u w ⟨(SimpleGraph.top_adj _ _).mpr huw, hmu_u_ne_w,
    by dsimp [TieProfile.rank, TieProfile.scaleK]; omega,
    by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hmu_w]; omega⟩

/-- **Theorem T1.3(b): Under Convention (b) (`comp`), `K_ties(K_N) = ⌈N / 2⌉` for EVERY `N ≥ 1`.** -/
theorem tiesCompleteThreshold_comp {N : ℕ} (hN : 1 ≤ N) :
    tiesCompleteThreshold .comp N = (N + 1) / 2 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .comp (⊤ : SimpleGraph (Fin N)) (Δ := N - 1)
      fun v ↦ by rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    unfold tiesCompleteThreshold; omega
  · by_cases h3 : 3 ≤ N
    · by_contra hlt
      obtain ⟨hpos, hbound⟩ := tiesGraphThreshold_spec .comp (⊤ : SimpleGraph (Fin N))
      have hle : tiesCompleteThreshold .comp N ≤ (N - 1) / 2 := by
        unfold tiesCompleteThreshold at hlt ⊢; omega
      obtain ⟨μ, hμ⟩ := (hbound.of_le hle) (compProfile N)
      exact compProfile_no_kStable h3 μ hμ
    · have hpos := (tiesGraphThreshold_spec .comp (⊤ : SimpleGraph (Fin N))).1
      unfold tiesCompleteThreshold; omega

/-- Strict separation from the strict model for every `N ≥ 7` under Convention (b). -/
theorem stabilityThreshold_lt_tiesCompleteThreshold_comp {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N < tiesCompleteThreshold .comp N := by
  rw [stabilityThreshold_eq_half hN, tiesCompleteThreshold_comp (by omega)]
  omega

end CompComplete

/-! ### Theorem T1.3(c),(d): Max-rank (`maxRank`) and Mid-rank (`midRank`) on `K_N` -/

section MaxMidComplete

/-- Partner pairing on pad indices `3, 4, ..., 2k`: pairs `(3,4), (5,6), ...`. -/
private def padMateNat (j : ℕ) : ℕ := if j % 2 = 1 then j + 1 else j - 1

/-- The unified mate-paired pad tie profile on `K_N` (`N ≥ 3`, `k = (N - 1) / 2`).
Works simultaneously for Convention (c) (`maxRank`) and Convention (d) (`midRank`). -/
private def padProfile (N : ℕ) : TieProfile (⊤ : SimpleGraph (Fin N)) where
  tier i j :=
    if i.val < 3 then
      if j.val = (i.val + 1) % 3 then 0
      else if 3 ≤ j.val ∧ j.val < (N - 1) / 2 + 2 then 1
      else if j.val = (i.val + 2) % 3 then 2
      else if (N - 1) / 2 + 2 ≤ j.val ∧ j.val < 2 * ((N - 1) / 2) + 1 then 3
      else 4
    else if i.val < 2 * ((N - 1) / 2) + 1 then
      if j.val = padMateNat i.val then 0 else 1
    else 0

private theorem padProfile_pad_rank_mate {N : ℕ} {b m : Fin N}
    (hb3 : 3 ≤ b.val) (hbM : b.val < 2 * ((N - 1) / 2) + 1) (hm : m.val = padMateNat b.val) :
    (padProfile N).rankComp b m = 1 ∧ (padProfile N).rankMax b m = 1 := by
  have hne : b ≠ m := by
    intro h; rw [← h] at hm; unfold padMateNat at hm; split_ifs at hm <;> omega
  have htier_m : (padProfile N).tier b m = 0 := by
    unfold padProfile; dsimp only
    rw [if_neg (by omega), if_pos hbM, if_pos hm]
  constructor
  · unfold TieProfile.rankComp
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset b).filter
        (fun w ↦ (padProfile N).tier b w < (padProfile N).tier b m) = ∅ := by
      rw [htier_m]; ext w; simp
    rw [hemp]; simp
  · unfold TieProfile.rankMax
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have hsing : ((⊤ : SimpleGraph (Fin N)).neighborFinset b).filter
        (fun w ↦ (padProfile N).tier b w ≤ (padProfile N).tier b m) = {m} := by
      rw [htier_m]; ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_singleton]
      constructor
      · intro ⟨_, hle⟩
        unfold padProfile at hle; dsimp only at hle
        rw [if_neg (by omega), if_pos hbM] at hle
        split_ifs at hle with hw
        · exact Fin.ext (hw.trans hm.symm)
        · omega
      · rintro rfl
        exact ⟨hne, by rw [htier_m]⟩
    rw [hsing, Finset.card_singleton]

private theorem padProfile_pad_rank_other {N : ℕ} {b z : Fin N}
    (hb3 : 3 ≤ b.val) (hbM : b.val < 2 * ((N - 1) / 2) + 1) (hz : z.val ≠ padMateNat b.val) :
    2 ≤ (padProfile N).rankComp b z ∧ N - 1 ≤ (padProfile N).rankMax b z := by
  have hm_lt : padMateNat b.val < N := by
    unfold padMateNat; split_ifs <;> omega
  let m : Fin N := ⟨padMateNat b.val, hm_lt⟩
  have hbm : b ≠ m := by
    intro h; have := congrArg Fin.val h; dsimp [m] at this; unfold padMateNat at this
    split_ifs at this <;> omega
  by_cases hzb : z = b
  · subst hzb
    rw [TieProfile.rankComp_self, TieProfile.rankMax_self, SimpleGraph.complete_graph_degree,
      Fintype.card_fin]
    omega
  · have hbz : b ≠ z := Ne.symm hzb
    have htier_z : (padProfile N).tier b z = 1 := by
      unfold padProfile; dsimp only
      rw [if_neg (by omega), if_pos hbM, if_neg hz]
    have htier_m : (padProfile N).tier b m = 0 := by
      unfold padProfile; dsimp only
      rw [if_neg (by omega), if_pos hbM, if_pos rfl]
    constructor
    · unfold TieProfile.rankComp
      rw [if_pos ((SimpleGraph.top_adj _ _).mpr hbz)]
      have hm_mem : m ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset b).filter
          (fun w ↦ (padProfile N).tier b w < (padProfile N).tier b z) := by
        refine Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hbm), ?_⟩
        rw [htier_m, htier_z]; omega
      have hpos := Finset.card_pos.mpr ⟨m, hm_mem⟩
      omega
    · unfold TieProfile.rankMax
      rw [if_pos ((SimpleGraph.top_adj _ _).mpr hbz)]
      have hall : ((⊤ : SimpleGraph (Fin N)).neighborFinset b).filter
          (fun w ↦ (padProfile N).tier b w ≤ (padProfile N).tier b z) =
          (⊤ : SimpleGraph (Fin N)).neighborFinset b := by
        rw [htier_z]; ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        unfold padProfile; dsimp only; rw [if_neg (by omega), if_pos hbM]
        split_ifs <;> omega
      rw [hall, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree,
        Fintype.card_fin]

private theorem padProfile_party_rank_nxt {N : ℕ} {i j : Fin N}
    (hi : i.val < 3) (hj : j.val = (i.val + 1) % 3) :
    (padProfile N).rankComp i j = 1 ∧ (padProfile N).rankMax i j = 1 := by
  have hne : i ≠ j := by intro h; rw [← h] at hj; omega
  have htier_j : (padProfile N).tier i j = 0 := by
    unfold padProfile; dsimp only; rw [if_pos hi, if_pos hj]
  constructor
  · unfold TieProfile.rankComp
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (padProfile N).tier i w < (padProfile N).tier i j) = ∅ := by
      rw [htier_j]; ext w; simp
    rw [hemp]; simp
  · unfold TieProfile.rankMax
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have hsing : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (padProfile N).tier i w ≤ (padProfile N).tier i j) = {j} := by
      rw [htier_j]; ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_singleton]
      constructor
      · intro ⟨_, hle⟩
        unfold padProfile at hle; dsimp only at hle; rw [if_pos hi] at hle
        split_ifs at hle with hw
        · exact Fin.ext (hw.trans hj.symm)
        · omega
        · omega
        · omega
        · omega
      · rintro rfl; exact ⟨hne, by rw [htier_j]⟩
    rw [hsing, Finset.card_singleton]

private theorem padProfile_party_rank_prv {N : ℕ} (hN : 3 ≤ N) {i j : Fin N}
    (hi : i.val < 3) (hj : j.val = (i.val + 2) % 3) :
    (padProfile N).rankComp i j = (N - 1) / 2 + 1 ∧
      (padProfile N).rankMax i j = (N - 1) / 2 + 1 := by
  have hne : i ≠ j := by intro h; rw [← h] at hj; omega
  have htier_j : (padProfile N).tier i j = 2 := by
    unfold padProfile; dsimp only; rw [if_pos hi, if_neg (by omega), if_neg (by omega), if_pos hj]
  have hcard_lt : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      fun w ↦ (padProfile N).tier i w < 2).card = (N - 1) / 2 := by
    let S : Finset (Fin N) := Finset.univ.filter fun w ↦
      w.val = (i.val + 1) % 3 ∨ (3 ≤ w.val ∧ w.val < (N - 1) / 2 + 2)
    have hfilt : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (padProfile N).tier i w < 2) = S := by
      ext w
      simp only [S, Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_univ, true_and]
      unfold padProfile; dsimp only; rw [if_pos hi]
      constructor
      · intro ⟨_, hlt⟩
        split_ifs at hlt with h1 h2 h3 h4
        · exact Or.inl h1
        · exact Or.inr h2
        · omega
        · omega
        · omega
      · intro hor
        refine ⟨by intro heq; subst heq; omega, ?_⟩
        rcases hor with h1 | h2
        · rw [if_pos h1]; omega
        · rw [if_neg (by omega), if_pos h2]; omega
    rw [hfilt]
    refine Finset.card_bij
      (fun w _ ↦ if w.val = (i.val + 1) % 3 then 0 else w.val - 2) ?_ ?_ ?_ |>.trans
      (Finset.card_range ((N - 1) / 2))
    · intro w hw
      have hwS := (Finset.mem_filter.mp hw).2
      dsimp only; split_ifs with h1
      · exact Finset.mem_range.mpr (by omega)
      · rcases hwS with h | h
        · exact absurd h h1
        · exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb heq
      have haS := (Finset.mem_filter.mp ha).2
      have hbS := (Finset.mem_filter.mp hb).2
      dsimp only at heq
      split_ifs at heq with h1 h2
      · exact Fin.ext (h1.trans h2.symm)
      · rcases hbS with h | h <;> omega
      · rcases haS with h | h <;> omega
      · rcases haS with h | h <;> rcases hbS with h' | h' <;>
          first | exact absurd h h1 | exact absurd h' h2 | exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨⟨(i.val + 1) % 3, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
        simp
      · refine ⟨⟨r + 2, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨show 3 ≤ r + 2 by omega, show r + 2 < (N - 1) / 2 + 2 by omega⟩⟩, ?_⟩
        dsimp only; rw [if_neg (by omega)]; omega
  constructor
  · unfold TieProfile.rankComp
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne), htier_j, hcard_lt]; omega
  · unfold TieProfile.rankMax
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne), htier_j]
    have hsplit : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (padProfile N).tier i w ≤ 2) =
        insert j (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          fun w ↦ (padProfile N).tier i w < 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        SimpleGraph.top_adj]
      constructor
      · intro ⟨hwne, hle⟩
        by_cases hlt : (padProfile N).tier i w < 2
        · exact Or.inr ⟨hwne, hlt⟩
        · left
          unfold padProfile at hle hlt; dsimp only at hle hlt; rw [if_pos hi] at hle hlt
          split_ifs at hle hlt with h1 h2 h3 h4
          · omega
          · omega
          · exact Fin.ext (h3.trans hj.symm)
          · omega
          · omega
      · rintro (rfl | ⟨hwne, hlt⟩)
        · exact ⟨hne, le_of_eq htier_j⟩
        · exact ⟨hwne, by omega⟩
    have hj_not : j ∉ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (padProfile N).tier i w < 2) := by
      simp [htier_j]
    rw [hsplit, Finset.card_insert_of_notMem hj_not, hcard_lt]

private theorem padProfile_party_rank_out {N : ℕ} (hN : 3 ≤ N) {i y : Fin N}
    (hi : i.val < 3) (hy : y = i ∨ 2 * ((N - 1) / 2) + 1 ≤ y.val) :
    2 * ((N - 1) / 2) + 1 ≤ (padProfile N).rankComp i y ∧
      2 * ((N - 1) / 2) + 1 ≤ (padProfile N).rankMax i y := by
  have hcomp_le_max : (padProfile N).rankComp i y ≤ (padProfile N).rankMax i y := by
    by_cases hadj : (⊤ : SimpleGraph (Fin N)).Adj i y
    · unfold TieProfile.rankComp TieProfile.rankMax
      rw [if_pos hadj, if_pos hadj]
      have hsub : insert y (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          fun w ↦ (padProfile N).tier i w < (padProfile N).tier i y) ⊆
          ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
            fun w ↦ (padProfile N).tier i w ≤ (padProfile N).tier i y := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, le_rfl⟩
        · have ⟨h1, h2⟩ := Finset.mem_filter.mp hw'
          exact Finset.mem_filter.mpr ⟨h1, le_of_lt h2⟩
      have hnot : y ∉ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          fun w ↦ (padProfile N).tier i w < (padProfile N).tier i y := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
    · unfold TieProfile.rankComp TieProfile.rankMax
      rw [if_neg hadj, if_neg hadj]
  suffices hcomp : 2 * ((N - 1) / 2) + 1 ≤ (padProfile N).rankComp i y from
    ⟨hcomp, le_trans hcomp hcomp_le_max⟩
  rcases hy with rfl | hyM
  · rw [TieProfile.rankComp_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]
    omega
  · have hne : i ≠ y := by intro h; subst h; omega
    unfold TieProfile.rankComp
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
    have htier_y : (padProfile N).tier i y = 4 := by
      unfold padProfile; dsimp only
      rw [if_pos hi, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsub : (Finset.univ.filter fun w : Fin N ↦
        w.val < 2 * ((N - 1) / 2) + 1 ∧ w ≠ i) ⊆
        ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          fun w ↦ (padProfile N).tier i w < (padProfile N).tier i y := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.top_adj _ _).mpr hw.2.2.symm), ?_⟩
      rw [htier_y]; unfold padProfile; dsimp only; rw [if_pos hi]
      have hwne : w.val ≠ i.val := fun h ↦ hw.2.2 (Fin.ext h)
      split_ifs <;> omega
    have hT : (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1).card =
        2 * ((N - 1) / 2) + 1 := by
      refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_ |>.trans (Finset.card_range _)
      · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
      · intro a _ b _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    have heq : (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1 ∧ w ≠ i) =
        (Finset.univ.filter fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1).erase i := by
      ext w; simp [and_comm]
    have hiT : i ∈ Finset.univ.filter (fun w : Fin N ↦ w.val < 2 * ((N - 1) / 2) + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [heq, Finset.card_erase_of_mem hiT, hT] at hcard
    omega

/-- No `k`-stable matching exists for `padProfile N` under either `maxRank` or `midRank`
when `N ≥ 3` and `k = (N - 1) / 2`. -/
theorem padProfile_no_kStable {N : ℕ} (hN : 3 ≤ N) (c : TieConvention)
    (hc : c = .maxRank ∨ c = .midRank) (μ : Matching (Fin N)) :
    ¬ (padProfile N).IsKStable c ((N - 1) / 2) μ := by
  intro hstab
  -- Step 1: Every pad must be matched to its mate.
  have hpad : ∀ b : Fin N, 3 ≤ b.val → b.val < 2 * ((N - 1) / 2) + 1 →
      (μ.val b).val = padMateNat b.val := by
    intro b hb3 hbM
    by_contra hne_mu
    have hm_lt : padMateNat b.val < N := by unfold padMateNat; split_ifs <;> omega
    let m : Fin N := ⟨padMateNat b.val, hm_lt⟩
    have hm3 : 3 ≤ m.val := by dsimp [m]; unfold padMateNat; split_ifs <;> omega
    have hmM : m.val < 2 * ((N - 1) / 2) + 1 := by dsimp [m]; unfold padMateNat; split_ifs <;> omega
    have hbm_inv : b.val = padMateNat m.val := by dsimp [m]; unfold padMateNat; split_ifs <;> omega
    have hbm : b ≠ m := by
      intro h; have := congrArg Fin.val h; dsimp [m] at this; unfold padMateNat at this
      split_ifs at this <;> omega
    have hmu_b_ne_m : μ.val b ≠ m := fun h ↦ hne_mu (congrArg Fin.val h)
    have hmu_m_ne_b : (μ.val m).val ≠ padMateNat m.val := by
      rw [← hbm_inv]; intro h
      have h1 : μ.val m = b := Fin.ext h
      have h2 : μ.val b = m := by rw [← h1]; exact μ.2 m
      exact hmu_b_ne_m h2
    have ⟨hbc_m, hbx_m⟩ := padProfile_pad_rank_mate hb3 hbM (rfl : m.val = padMateNat b.val)
    have ⟨hmc_b, hmx_b⟩ := padProfile_pad_rank_mate hm3 hmM hbm_inv
    have ⟨hbc_z, hbx_z⟩ := padProfile_pad_rank_other hb3 hbM hne_mu
    have ⟨hmc_z, hmx_z⟩ := padProfile_pad_rank_other hm3 hmM hmu_m_ne_b
    rcases hc with rfl | rfl
    · exact hstab.2 b m ⟨(SimpleGraph.top_adj _ _).mpr hbm, hmu_b_ne_m,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; omega,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; omega⟩
    · exact hstab.2 b m ⟨(SimpleGraph.top_adj _ _).mpr hbm, hmu_b_ne_m,
        by dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega,
        by dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega⟩
  -- Step 2: No party vertex is matched to a pad.
  have hparty_no_pad : ∀ i : Fin N, i.val < 3 →
      ¬ (3 ≤ (μ.val i).val ∧ (μ.val i).val < 2 * ((N - 1) / 2) + 1) := by
    intro i hi ⟨h3, hM⟩
    have hm := hpad (μ.val i) h3 hM
    rw [μ.2 i] at hm
    unfold padMateNat at hm; split_ifs at hm <;> omega
  -- Step 3: Party P = {0, 1, 2} has odd cardinality 3, so some p ∈ P is not matched inside P.
  let P : Finset (Fin N) := Finset.univ.filter fun w ↦ w.val < 3
  have hPcard : P.card = 3 := by
    refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_ |>.trans (Finset.card_range 3)
    · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  obtain ⟨p, hpP, hp_out⟩ := exists_unmatched_in_odd P ⟨1, hPcard⟩ μ
  have hp3 : p.val < 3 := (Finset.mem_filter.mp hpP).2
  have hp_out' : μ.val p = p ∨ 2 * ((N - 1) / 2) + 1 ≤ (μ.val p).val := by
    rcases hp_out with h | h
    · exact Or.inl h
    · right
      have hge3 : ¬ (μ.val p).val < 3 := fun hlt ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hnp := hparty_no_pad p hp3
      omega
  -- Step 4: Take q = prev p; then (p, q) is a k-blocking pair!
  let q : Fin N := ⟨(p.val + 2) % 3, by omega⟩
  have hq3 : q.val < 3 := by dsimp [q]; omega
  have hp_is_nxt_q : p.val = (q.val + 1) % 3 := by dsimp [q]; omega
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; dsimp [q] at this; omega
  have hmu_p_ne_q : μ.val p ≠ q := by
    rcases hp_out' with h | h
    · rw [h]; exact hpq
    · intro heq; rw [heq] at h; omega
  have hmu_q_ne_p : μ.val q ≠ p := fun h ↦ hmu_p_ne_q (by rw [← h]; exact μ.2 q)
  have ⟨hpc_q, hpx_q⟩ := padProfile_party_rank_prv hN hp3 (rfl : q.val = (p.val + 2) % 3)
  have ⟨hqc_p, hqx_p⟩ := padProfile_party_rank_nxt hq3 hp_is_nxt_q
  have ⟨hpc_mu, hpx_mu⟩ := padProfile_party_rank_out hN hp3 hp_out'
  have ⟨hqc_mu, hqx_mu⟩ :
      (N - 1) / 2 + 1 ≤ (padProfile N).rankComp q (μ.val q) ∧
        (N - 1) / 2 + 1 ≤ (padProfile N).rankMax q (μ.val q) := by
    by_cases hq_out : μ.val q = q ∨ 2 * ((N - 1) / 2) + 1 ≤ (μ.val q).val
    · have ⟨h1, h2⟩ := padProfile_party_rank_out hN hq3 hq_out
      omega
    · push_neg at hq_out
      have hnp := hparty_no_pad q hq3
      have hmq3 : (μ.val q).val < 3 := by omega
      have hmq_ne_q : (μ.val q).val ≠ q.val := fun h ↦ hq_out.1 (Fin.ext h)
      have hmq_ne_p : (μ.val q).val ≠ p.val := fun h ↦ hmu_q_ne_p (Fin.ext h)
      have hmq_prv : (μ.val q).val = (q.val + 2) % 3 := by omega
      have ⟨h1, h2⟩ := padProfile_party_rank_prv hN hq3 hmq_prv
      omega
  rcases hc with rfl | rfl
  · exact hstab.2 p q ⟨(SimpleGraph.top_adj _ _).mpr hpq, hmu_p_ne_q,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; omega,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; omega⟩
  · exact hstab.2 p q ⟨(SimpleGraph.top_adj _ _).mpr hpq, hmu_p_ne_q,
      by dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega,
      by dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega⟩

/-- **Theorem T1.3(c): Under Convention (c) (`maxRank`), `K_ties(K_N) = ⌈N / 2⌉` for EVERY `N ≥ 1`.** -/
theorem tiesCompleteThreshold_maxRank {N : ℕ} (hN : 1 ≤ N) :
    tiesCompleteThreshold .maxRank N = (N + 1) / 2 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .maxRank (⊤ : SimpleGraph (Fin N)) (Δ := N - 1)
      fun v ↦ by rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    unfold tiesCompleteThreshold; omega
  · by_cases h3 : 3 ≤ N
    · by_contra hlt
      obtain ⟨_, hbound⟩ := tiesGraphThreshold_spec .maxRank (⊤ : SimpleGraph (Fin N))
      have hle : tiesCompleteThreshold .maxRank N ≤ (N - 1) / 2 := by
        unfold tiesCompleteThreshold at hlt ⊢; omega
      obtain ⟨μ, hμ⟩ := (hbound.of_le hle) (padProfile N)
      exact padProfile_no_kStable h3 .maxRank (Or.inl rfl) μ hμ
    · have hpos := (tiesGraphThreshold_spec .maxRank (⊤ : SimpleGraph (Fin N))).1
      unfold tiesCompleteThreshold; omega

/-- **Theorem T1.3(d): Under Convention (d) (`midRank`), `K_ties(K_N) = ⌈N / 2⌉` for EVERY `N ≥ 1`.** -/
theorem tiesCompleteThreshold_midRank {N : ℕ} (hN : 1 ≤ N) :
    tiesCompleteThreshold .midRank N = (N + 1) / 2 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .midRank (⊤ : SimpleGraph (Fin N)) (Δ := N - 1)
      fun v ↦ by rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    unfold tiesCompleteThreshold; omega
  · by_cases h3 : 3 ≤ N
    · by_contra hlt
      obtain ⟨_, hbound⟩ := tiesGraphThreshold_spec .midRank (⊤ : SimpleGraph (Fin N))
      have hle : tiesCompleteThreshold .midRank N ≤ (N - 1) / 2 := by
        unfold tiesCompleteThreshold at hlt ⊢; omega
      obtain ⟨μ, hμ⟩ := (hbound.of_le hle) (padProfile N)
      exact padProfile_no_kStable h3 .midRank (Or.inr rfl) μ hμ
    · have hpos := (tiesGraphThreshold_spec .midRank (⊤ : SimpleGraph (Fin N))).1
      unfold tiesCompleteThreshold; omega

/-- Strict separation from the strict model for every `N ≥ 7` under Convention (c) (`maxRank`). -/
theorem stabilityThreshold_lt_tiesCompleteThreshold_maxRank {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N < tiesCompleteThreshold .maxRank N := by
  rw [stabilityThreshold_eq_half hN, tiesCompleteThreshold_maxRank (by omega)]
  omega

/-- Strict separation from the strict model for every `N ≥ 7` under Convention (d) (`midRank`). -/
theorem stabilityThreshold_lt_tiesCompleteThreshold_midRank {N : ℕ} (hN : 7 ≤ N) :
    stabilityThreshold N < tiesCompleteThreshold .midRank N := by
  rw [stabilityThreshold_eq_half hN, tiesCompleteThreshold_midRank (by omega)]
  omega

end MaxMidComplete

/-! ### Lemma E2: Equivalence with classical weak stability at `k = 1` -/

section WeakStabilityEquiv

/-- Helper: strict preference in an acceptable matching is equivalent to a rank improvement of at
least `TieProfile.scaleK c 1` under EVERY rank convention `c`. -/
theorem rank_add_scaleK_one_le_iff {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (P : TieProfile G) (c : TieConvention)
    {u v y : α} (huv : G.Adj u v) (hy : y = u ∨ G.Adj u y) :
    P.rank c u v + TieProfile.scaleK c 1 ≤ P.rank c u y ↔ P.StrictPref u v y := by
  have hcomp_lt_self : P.rankComp u v < P.rankComp u u := by
    rw [TieProfile.rankComp_self]
    unfold TieProfile.rankComp; rw [if_pos huv]
    have hsub : (G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v) ⊆
        (G.neighborFinset u).erase v := by
      intro w hw
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, h1⟩
    have hv_mem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hpos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  have hmax_lt_self : P.rankMax u v < P.rankMax u u := by
    rw [TieProfile.rankMax_self]
    unfold TieProfile.rankMax; rw [if_pos huv]
    have hcard := Finset.card_le_card (Finset.filter_subset
      (fun w ↦ P.tier u w ≤ P.tier u v) (G.neighborFinset u))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
    omega
  have hdense_lt_self : P.rankDense u v < P.rankDense u u := by
    rw [TieProfile.rankDense_self]
    unfold TieProfile.rankDense; rw [if_pos huv]
    have hmem : P.tier u v ∈ (G.neighborFinset u).image (P.tier u) :=
      Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩
    have hsub : ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v)).image (P.tier u) ⊆
        ((G.neighborFinset u).image (P.tier u)).erase (P.tier u v) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_image.mpr ⟨w, h1, rfl⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at hcard
    have hpos := Finset.card_pos.mpr ⟨P.tier u v, hmem⟩
    omega
  rcases hy with rfl | huy
  · simp only [TieProfile.StrictPref, true_or, iff_true]
    cases c <;> dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2] <;> omega
  · have hne : y ≠ u := (G.ne_of_adj huy).symm
    have hsp : P.StrictPref u v y ↔ P.tier u v < P.tier u y := by
      unfold TieProfile.StrictPref; simp [hne, huy]
    rw [hsp]
    have hcomp_iff : P.rankComp u v + 1 ≤ P.rankComp u y ↔ P.tier u v < P.tier u y := by
      unfold TieProfile.rankComp; rw [if_pos huv, if_pos huy]
      constructor
      · intro h
        by_contra hle; push_neg at hle
        have hsub : (G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u y) ⊆
            (G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v) := by
          intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hle⟩
        have := Finset.card_le_card hsub; omega
      · intro hlt
        have hsub : insert v ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v)) ⊆
            (G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u y) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hlt⟩
          · have ⟨h1, h2⟩ := Finset.mem_filter.mp hw'
            exact Finset.mem_filter.mpr ⟨h1, lt_trans h2 hlt⟩
        have hnot : v ∉ (G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v) := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        omega
    have hmax_iff : P.rankMax u v + 1 ≤ P.rankMax u y ↔ P.tier u v < P.tier u y := by
      unfold TieProfile.rankMax; rw [if_pos huv, if_pos huy]
      constructor
      · intro h
        by_contra hle; push_neg at hle
        have hsub : (G.neighborFinset u).filter (fun w ↦ P.tier u w ≤ P.tier u y) ⊆
            (G.neighborFinset u).filter (fun w ↦ P.tier u w ≤ P.tier u v) := by
          intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨h1, le_trans h2 hle⟩
        have := Finset.card_le_card hsub; omega
      · intro hlt
        have hsub : insert y ((G.neighborFinset u).filter (fun w ↦ P.tier u w ≤ P.tier u v)) ⊆
            (G.neighborFinset u).filter (fun w ↦ P.tier u w ≤ P.tier u y) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huy, le_rfl⟩
          · have ⟨h1, h2⟩ := Finset.mem_filter.mp hw'
            exact Finset.mem_filter.mpr ⟨h1, le_trans h2 (le_of_lt hlt)⟩
        have hnot : y ∉ (G.neighborFinset u).filter (fun w ↦ P.tier u w ≤ P.tier u v) := by
          simp only [Finset.mem_filter, not_and]; intro _; omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        omega
    have hdense_iff : P.rankDense u v + 1 ≤ P.rankDense u y ↔ P.tier u v < P.tier u y := by
      unfold TieProfile.rankDense; rw [if_pos huv, if_pos huy]
      constructor
      · intro h
        by_contra hle; push_neg at hle
        have hsub : ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u y)).image (P.tier u) ⊆
            ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v)).image (P.tier u) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hle⟩, rfl⟩
        have := Finset.card_le_card hsub; omega
      · intro hlt
        have hsub : insert (P.tier u v)
              (((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v)).image (P.tier u)) ⊆
            ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u y)).image (P.tier u) := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hlt⟩, rfl⟩
          · rcases Finset.mem_image.mp ht' with ⟨w, hw, rfl⟩
            have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨h1, lt_trans h2 hlt⟩, rfl⟩
        have hnot : P.tier u v ∉
            ((G.neighborFinset u).filter (fun w ↦ P.tier u w < P.tier u v)).image (P.tier u) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨w, hw, heq⟩
          have hlt' := (Finset.mem_filter.mp hw).2
          omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        omega
    cases c
    · exact hdense_iff
    · exact hcomp_iff
    · exact hmax_iff
    · dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]
      constructor
      · intro h
        by_contra hle; push_neg at hle
        have h1 : ¬ P.rankComp u v + 1 ≤ P.rankComp u y := mt hcomp_iff.mp (by omega)
        have h2 : ¬ P.rankMax u v + 1 ≤ P.rankMax u y := mt hmax_iff.mp (by omega)
        omega
      · intro hlt
        have h1 := hcomp_iff.mpr hlt
        have h2 := hmax_iff.mpr hlt
        omega

/-- **Lemma E2:** At `k = 1`, `k`-stability coincides with classical weak stability (Irving 1994)
under EVERY rank convention `c ∈ {dense, comp, maxRank, midRank}`. -/
theorem isKStable_one_iff_isWeaklyStable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (P : TieProfile G) (c : TieConvention)
    (μ : Matching α) :
    P.IsKStable c 1 μ ↔ P.IsWeaklyStable μ := by
  constructor
  · rintro ⟨hgm, hnb⟩
    refine ⟨hgm, fun u v huv hne ⟨hu, hv⟩ ↦ hnb u v ⟨huv, hne, ?_, ?_⟩⟩
    · exact (rank_add_scaleK_one_le_iff P c huv (hgm u)).mpr hu
    · exact (rank_add_scaleK_one_le_iff P c huv.symm (hgm v)).mpr hv
  · rintro ⟨hgm, hnb⟩
    refine ⟨hgm, fun u v ⟨huv, hne, hu, hv⟩ ↦ hnb u v huv hne ⟨?_, ?_⟩⟩
    · exact (rank_add_scaleK_one_le_iff P c huv (hgm u)).mp hu
    · exact (rank_add_scaleK_one_le_iff P c huv.symm (hgm v)).mp hv

end WeakStabilityEquiv

/-! ### Theorem T3.1: Unconditional Polynomial-Size Reduction `1-STABLE-TIES → k-STABLE-TIES`

For every fixed `k ≥ 2`, every finite graph `G` on `α`, every tie profile `p : TieProfile G`,
and ALL FOUR rank conventions `c ∈ {dense, comp, maxRank, midRank}`, we construct an explicit
graph `padReduceGraph G k` on `α ⊕ (Fin |α| × Fin (2k - 1) × Fin 2)` (of size `|α| · (4k - 1)`)
and tie profile `padReduceProfile p k` such that:
  `(∃ μ, p.IsWeaklyStable μ) ↔ (∃ μ', (padReduceProfile p k).IsKStable c k μ')`.
Furthermore, if `G = ⊤` (complete graph), then `padReduceGraph G k = ⊤`. -/

section ComplexityReduction

/-- Pad vertex type: `|α|` blocks of `2 * (2k - 1) = 4k - 2` pads. -/
abbrev PadVertex (α : Type*) [Fintype α] (k : ℕ) :=
  Fin (Fintype.card α) × Fin (2 * k - 1) × Fin 2

/-- The reduced graph on `α ⊕ PadVertex α k`: induces `G` on `α`, a clique on pads, and
all cross-edges between `α` and pads. -/
def padReduceGraph {α : Type*} [Fintype α] (G : SimpleGraph α) (k : ℕ) :
    SimpleGraph (α ⊕ PadVertex α k) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr x, Sum.inr y => x ≠ y
  symm := by
    rintro (u | x) (v | y) h
    · exact G.symm h
    · trivial
    · trivial
    · exact h.symm
  loopless := by
    rintro (u | x) h
    · exact G.loopless u h
    · exact h rfl

instance padReduceGraph_decidableRel {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (padReduceGraph G k).Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [padReduceGraph] <;> infer_instance

/-- The reduction preserves complete graphs (`K_n ↦ K_{n · (4k - 1)}`). -/
theorem padReduceGraph_top {α : Type*} [Fintype α] (k : ℕ) :
    padReduceGraph (⊤ : SimpleGraph α) k = ⊤ := by
  ext (u | x) (v | y) <;> simp [padReduceGraph]

/-- Compressed dense tier index `0, 1, ..., c_u - 1` of neighbor `v` in `u`'s list. -/
def tierIdx {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (u v : α) : ℕ :=
  (((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u v).image (p.tier u)).card

private theorem tierIdx_lt_card {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} :
    tierIdx p u v < Fintype.card α := by
  unfold tierIdx
  have h1 := Finset.card_image_le (f := p.tier u)
    (s := (G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u v)
  have h2 := Finset.card_le_card (Finset.filter_subset
    (fun w ↦ p.tier u w < p.tier u v) (G.neighborFinset u))
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
      Finset.mem_univ w⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h3
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨u⟩
  omega

private theorem tierIdx_lt_iff {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v y : α}
    (huv : G.Adj u v) :
    tierIdx p u v < tierIdx p u y ↔ p.tier u v < p.tier u y := by
  unfold tierIdx
  constructor
  · intro h
    by_contra hle; push_neg at hle
    have hsub : ((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u y).image (p.tier u) ⊆
        ((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u v).image (p.tier u) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hle⟩, rfl⟩
    have := Finset.card_le_card hsub; omega
  · intro hlt
    have hsub : insert (p.tier u v)
          (((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u v).image (p.tier u)) ⊆
        ((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u y).image (p.tier u) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hlt⟩, rfl⟩
      · rcases Finset.mem_image.mp ht' with ⟨w, hw, rfl⟩
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨h1, lt_trans h2 hlt⟩, rfl⟩
    have hnot : p.tier u v ∉
        ((G.neighborFinset u).filter fun w ↦ p.tier u w < p.tier u v).image (p.tier u) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨w, hw, heq⟩
      have := (Finset.mem_filter.mp hw).2; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    omega

/-- The mate involution on `PadVertex α k`: flips the `Fin 2` coordinate. -/
def padMate {α : Type*} [Fintype α] {k : ℕ} (x : PadVertex α k) : PadVertex α k :=
  (x.1, x.2.1, ⟨1 - x.2.2.val, by omega⟩)

private theorem padMate_invol {α : Type*} [Fintype α] {k : ℕ} (x : PadVertex α k) :
    padMate (padMate x) = x := by
  rcases x with ⟨b, r, ⟨e, he⟩⟩
  unfold padMate; simp only [Prod.mk.injEq, Fin.mk.injEq, true_and]; omega

private theorem padMate_ne {α : Type*} [Fintype α] {k : ℕ} (x : PadVertex α k) :
    padMate x ≠ x := by
  rcases x with ⟨b, r, ⟨e, he⟩⟩
  intro h
  have := congrArg (fun z : PadVertex α k ↦ z.2.2.val) h
  dsimp [padMate] at this; omega

/-- Forward neighbor `(b, (r + s) mod (2k - 1), e)` inside the same pad block and half. -/
private def padFwd {α : Type*} [Fintype α] {k : ℕ} (hk : 2 ≤ k)
    (x : PadVertex α k) (s : ℕ) : PadVertex α k :=
  (x.1, ⟨(x.2.1.val + s) % (2 * k - 1), Nat.mod_lt _ (by omega)⟩, x.2.2)

/-- The reduced tie profile on `padReduceGraph G k`. -/
def padReduceProfile {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (k : ℕ) :
    TieProfile (padReduceGraph G k) where
  tier
    | Sum.inl u, Sum.inl v => tierIdx p u v * k
    | Sum.inl _, Sum.inr (b, r, e) =>
        if r.val < k - 1 ∧ e.val = 0 then b.val * k + 1 + r.val else Fintype.card α * k
    | Sum.inr x, Sum.inr y =>
        if y = padMate x then 0
        else if y.1 = x.1 ∧ y.2.2 = x.2.2 ∧
            1 ≤ circDist (2 * k - 1) x.2.1.val y.2.1.val ∧
            circDist (2 * k - 1) x.2.1.val y.2.1.val ≤ k - 1 then
          circDist (2 * k - 1) x.2.1.val y.2.1.val
        else k
    | Sum.inr _, Sum.inl _ => k

/-- General rank-gap helper: if `S` is a finset of `k - 1` neighbors of `u` whose tiers are
pairwise distinct and strictly above `q.tier u v` (and strictly below `q.tier u y` if `y ≠ u`),
then `rank c u v + scaleK c k ≤ rank c u y` under ALL four conventions `c`. -/
private theorem rank_add_scaleK_le_of_separator {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} [DecidableRel H.Adj] (q : TieProfile H) (c : TieConvention)
    {u v y : β} {k : ℕ} (hk : 1 ≤ k) (huv : H.Adj u v)
    (hy : y = u ∨ (H.Adj u y ∧ q.tier u v < q.tier u y))
    (S : Finset β) (hScard : S.card = k - 1) (hSadj : ∀ w ∈ S, H.Adj u w)
    (hSgt : ∀ w ∈ S, q.tier u v < q.tier u w)
    (hSinj : Set.InjOn (q.tier u) (S : Set β))
    (hSlt : y = u ∨ ∀ w ∈ S, q.tier u w < q.tier u y) :
    q.rank c u v + TieProfile.scaleK c k ≤ q.rank c u y := by
  have hv_notS : v ∉ S := fun hv ↦ lt_irrefl _ (hSgt v hv)
  have hcomp : q.rankComp u v + k ≤ q.rankComp u y := by
    have hdisj : Disjoint ((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v)
        (insert v S) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hlt := (Finset.mem_filter.mp hw1).2
      rcases Finset.mem_insert.mp hw2 with rfl | hwS
      · exact lt_irrefl _ hlt
      · exact absurd (lt_trans hlt (hSgt w hwS)) (lt_irrefl _)
    rcases hy with hyu | ⟨huy, hvy⟩
    · rw [hyu, TieProfile.rankComp_self]; unfold TieProfile.rankComp; rw [if_pos huv]
      have hsub : ((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v) ∪ insert v S ⊆
          H.neighborFinset u := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · rcases Finset.mem_insert.mp h2 with rfl | hwS
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w hwS)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hv_notS, hScard,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      omega
    · have hSlt' : ∀ w ∈ S, q.tier u w < q.tier u y := by
        rcases hSlt with hyu | h
        · rw [hyu] at huy; exact absurd huy (H.loopless u)
        · exact h
      unfold TieProfile.rankComp; rw [if_pos huv, if_pos huy]
      have hsub : ((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v) ∪ insert v S ⊆
          (H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u y := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · have ⟨ha, hb⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_filter.mpr ⟨ha, lt_trans hb hvy⟩
        · rcases Finset.mem_insert.mp h2 with rfl | hwS
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hvy⟩
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w hwS),
              hSlt' w hwS⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hv_notS, hScard] at hcard
      omega
  have hmax : q.rankMax u v + k ≤ q.rankMax u y := by
    rcases hy with hyu | ⟨huy, hvy⟩
    · rw [hyu, TieProfile.rankMax_self]; unfold TieProfile.rankMax; rw [if_pos huv]
      have hdisj : Disjoint ((H.neighborFinset u).filter fun w ↦ q.tier u w ≤ q.tier u v) S := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have := (Finset.mem_filter.mp hw1).2; have := hSgt w hw2; omega
      have hsub : ((H.neighborFinset u).filter fun w ↦ q.tier u w ≤ q.tier u v) ∪ S ⊆
          H.neighborFinset u := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w h2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hScard, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      omega
    · have hSlt' : ∀ w ∈ S, q.tier u w < q.tier u y := by
        rcases hSlt with hyu | h
        · rw [hyu] at huy; exact absurd huy (H.loopless u)
        · exact h
      have hy_notS : y ∉ S := fun hyS ↦ lt_irrefl _ (hSlt' y hyS)
      have hdisj : Disjoint ((H.neighborFinset u).filter fun w ↦ q.tier u w ≤ q.tier u v)
          (insert y S) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hle := (Finset.mem_filter.mp hw1).2
        rcases Finset.mem_insert.mp hw2 with rfl | hwS
        · omega
        · have := hSgt w hwS; omega
      unfold TieProfile.rankMax; rw [if_pos huv, if_pos huy]
      have hsub : ((H.neighborFinset u).filter fun w ↦ q.tier u w ≤ q.tier u v) ∪ insert y S ⊆
          (H.neighborFinset u).filter fun w ↦ q.tier u w ≤ q.tier u y := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · have ⟨ha, hb⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_filter.mpr ⟨ha, le_trans hb (le_of_lt hvy)⟩
        · rcases Finset.mem_insert.mp h2 with rfl | hwS
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huy, le_rfl⟩
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w hwS),
              le_of_lt (hSlt' w hwS)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hy_notS, hScard] at hcard
      omega
  have hdense : q.rankDense u v + k ≤ q.rankDense u y := by
    let T : Finset ℕ := insert (q.tier u v) (S.image (q.tier u))
    have htv_not : q.tier u v ∉ S.image (q.tier u) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨w, hwS, heq⟩
      have := hSgt w hwS; omega
    have hTcard : T.card = k := by
      rw [Finset.card_insert_of_notMem htv_not, Finset.card_image_of_injOn hSinj, hScard]; omega
    have hdisj : Disjoint
        (((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v).image (q.tier u)) T := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨w1, hw1, rfl⟩
      have h1 := (Finset.mem_filter.mp hw1).2
      rcases Finset.mem_insert.mp ht2 with heq | ht2'
      · omega
      · rcases Finset.mem_image.mp ht2' with ⟨w2, hw2, heq⟩
        have := hSgt w2 hw2; omega
    rcases hy with hyu | ⟨huy, hvy⟩
    · rw [hyu, TieProfile.rankDense_self]; unfold TieProfile.rankDense; rw [if_pos huv]
      have hsub : (((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v).image (q.tier u)) ∪ T ⊆
          (H.neighborFinset u).image (q.tier u) := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨w, hw, rfl⟩
          exact Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, rfl⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv, rfl⟩
          · rcases Finset.mem_image.mp h2' with ⟨w, hwS, rfl⟩
            exact Finset.mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w hwS), rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hTcard] at hcard
      omega
    · have hSlt' : ∀ w ∈ S, q.tier u w < q.tier u y := by
        rcases hSlt with hyu | h
        · rw [hyu] at huy; exact absurd huy (H.loopless u)
        · exact h
      unfold TieProfile.rankDense; rw [if_pos huv, if_pos huy]
      have hsub : (((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u v).image (q.tier u)) ∪ T ⊆
          ((H.neighborFinset u).filter fun w ↦ q.tier u w < q.tier u y).image (q.tier u) := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨w, hw, rfl⟩
          have ⟨ha, hb⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨ha, lt_trans hb hvy⟩, rfl⟩
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, hvy⟩, rfl⟩
          · rcases Finset.mem_image.mp h2' with ⟨w, hwS, rfl⟩
            exact Finset.mem_image.mpr
              ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hSadj w hwS),
                hSlt' w hwS⟩, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hTcard] at hcard
      omega
  cases c
  · exact hdense
  · exact hcomp
  · exact hmax
  · dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega

/-- Monotonicity of rank in tier: if `tier u y ≤ tier u v` for neighbors `v, y`,
then `rank c u y ≤ rank c u v` under all four conventions `c`. -/
private theorem rank_le_of_tier_le {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} [DecidableRel H.Adj] (q : TieProfile H) (c : TieConvention)
    {u v y : β} (huv : H.Adj u v) (huy : H.Adj u y) (hle : q.tier u y ≤ q.tier u v) :
    q.rank c u y ≤ q.rank c u v := by
  have hcomp : q.rankComp u y ≤ q.rankComp u v := by
    unfold TieProfile.rankComp; rw [if_pos huy, if_pos huv]
    have hsub : (H.neighborFinset u).filter (fun w ↦ q.tier u w < q.tier u y) ⊆
        (H.neighborFinset u).filter (fun w ↦ q.tier u w < q.tier u v) := by
      intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hle⟩
    have := Finset.card_le_card hsub; omega
  have hmax : q.rankMax u y ≤ q.rankMax u v := by
    unfold TieProfile.rankMax; rw [if_pos huy, if_pos huv]
    have hsub : (H.neighborFinset u).filter (fun w ↦ q.tier u w ≤ q.tier u y) ⊆
        (H.neighborFinset u).filter (fun w ↦ q.tier u w ≤ q.tier u v) := by
      intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨h1, le_trans h2 hle⟩
    exact Finset.card_le_card hsub
  have hdense : q.rankDense u y ≤ q.rankDense u v := by
    unfold TieProfile.rankDense; rw [if_pos huy, if_pos huv]
    have hsub : ((H.neighborFinset u).filter (fun w ↦ q.tier u w < q.tier u y)).image (q.tier u) ⊆
        ((H.neighborFinset u).filter (fun w ↦ q.tier u w < q.tier u v)).image (q.tier u) := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 hle⟩, rfl⟩
    have := Finset.card_le_card hsub; omega
  cases c
  · exact hdense
  · exact hcomp
  · exact hmax
  · dsimp [TieProfile.rank, TieProfile.rankMid2]; omega

/-- For any pad `x`, its mate has minimum possible rank (`scaleK c 1`) in `padReduceProfile p k`. -/
private theorem padReduceProfile_pad_mate_rank {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {k : ℕ} (hk : 2 ≤ k)
    (c : TieConvention) (x : PadVertex α k) :
    (padReduceProfile p k).rank c (Sum.inr x) (Sum.inr (padMate x)) = TieProfile.scaleK c 1 := by
  have hadj : (padReduceGraph G k).Adj (Sum.inr x) (Sum.inr (padMate x)) := (padMate_ne x).symm
  have ht0 : (padReduceProfile p k).tier (Sum.inr x) (Sum.inr (padMate x)) = 0 := by
    simp [padReduceProfile]
  have hcomp : (padReduceProfile p k).rankComp (Sum.inr x) (Sum.inr (padMate x)) = 1 := by
    unfold TieProfile.rankComp; rw [if_pos hadj, ht0]
    have hemp : ((padReduceGraph G k).neighborFinset (Sum.inr x)).filter
        (fun w ↦ (padReduceProfile p k).tier (Sum.inr x) w < 0) = ∅ := by ext w; simp
    rw [hemp]; simp
  have hdense : (padReduceProfile p k).rankDense (Sum.inr x) (Sum.inr (padMate x)) = 1 := by
    unfold TieProfile.rankDense; rw [if_pos hadj, ht0]
    have hemp : ((padReduceGraph G k).neighborFinset (Sum.inr x)).filter
        (fun w ↦ (padReduceProfile p k).tier (Sum.inr x) w < 0) = ∅ := by ext w; simp
    rw [hemp]; simp
  have hmax : (padReduceProfile p k).rankMax (Sum.inr x) (Sum.inr (padMate x)) = 1 := by
    unfold TieProfile.rankMax; rw [if_pos hadj, ht0]
    have hsing : ((padReduceGraph G k).neighborFinset (Sum.inr x)).filter
        (fun w ↦ (padReduceProfile p k).tier (Sum.inr x) w ≤ 0) = {Sum.inr (padMate x)} := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro ⟨_, hle⟩
        rcases w with u | y
        · dsimp [padReduceProfile] at hle; omega
        · dsimp [padReduceProfile] at hle
          split_ifs at hle with h1 h2
          · rw [h1]
          · omega
          · omega
      · rintro rfl; exact ⟨hadj, by rw [ht0]⟩
    rw [hsing, Finset.card_singleton]
  cases c
  · exact hdense
  · exact hcomp
  · exact hmax
  · dsimp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2]; omega

/-- If a pad `x` is matched to `z` which is neither its mate nor one of its `k - 1` forward
neighbors in its block/half, then `x` gains at least `scaleK c k` by switching to `padMate x`. -/
private theorem padReduceProfile_pad_gain {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {k : ℕ} (hk : 2 ≤ k)
    (c : TieConvention) (x : PadVertex α k) {z : α ⊕ PadVertex α k}
    (hz_not_mate : z ≠ Sum.inr (padMate x))
    (hz_not_fwd : ¬ ∃ s, 1 ≤ s ∧ s ≤ k - 1 ∧ z = Sum.inr (padFwd hk x s)) :
    (padReduceProfile p k).rank c (Sum.inr x) (Sum.inr (padMate x)) + TieProfile.scaleK c k ≤
      (padReduceProfile p k).rank c (Sum.inr x) z := by
  have hadj_m : (padReduceGraph G k).Adj (Sum.inr x) (Sum.inr (padMate x)) := (padMate_ne x).symm
  have ht_m : (padReduceProfile p k).tier (Sum.inr x) (Sum.inr (padMate x)) = 0 := by
    simp [padReduceProfile]
  have htier_fwd : ∀ s, 1 ≤ s → s ≤ k - 1 →
      (padReduceProfile p k).tier (Sum.inr x) (Sum.inr (padFwd hk x s)) = s := by
    intro s hs1 hs2
    have hne_mate : padFwd hk x s ≠ padMate x := by
      intro h
      have he := congrArg (fun z : PadVertex α k ↦ z.2.2.val) h
      dsimp [padFwd, padMate] at he; omega
    have hdist : circDist (2 * k - 1) x.2.1.val (padFwd hk x s).2.1.val = s :=
      circDist_step x.2.1.isLt (by omega)
    dsimp [padReduceProfile]
    rw [if_neg hne_mate, if_pos ⟨rfl, rfl, by omega, by omega⟩, hdist]
  have hadj_fwd : ∀ s, 1 ≤ s → s ≤ k - 1 →
      (padReduceGraph G k).Adj (Sum.inr x) (Sum.inr (padFwd hk x s)) := by
    intro s hs1 hs2
    dsimp [padReduceGraph]
    intro heq
    have hdist : circDist (2 * k - 1) x.2.1.val (padFwd hk x s).2.1.val = s :=
      circDist_step x.2.1.isLt (by omega)
    rw [← heq, circDist_self x.2.1.isLt] at hdist; omega
  have hz_tier : z = Sum.inr x ∨
      ((padReduceGraph G k).Adj (Sum.inr x) z ∧
        (padReduceProfile p k).tier (Sum.inr x) z = k) := by
    rcases z with u | y
    · exact Or.inr ⟨trivial, rfl⟩
    · by_cases hyx : y = x
      · exact Or.inl (by rw [hyx])
      · right
        refine ⟨Ne.symm hyx, ?_⟩
        have hy_nm : y ≠ padMate x := fun h ↦ hz_not_mate (by rw [h])
        dsimp [padReduceProfile]; rw [if_neg hy_nm]
        split_ifs with hcond
        · exfalso
          obtain ⟨h1, h2, hd1, hd2⟩ := hcond
          set d := circDist (2 * k - 1) x.2.1.val y.2.1.val
          refine hz_not_fwd ⟨d, hd1, hd2, congrArg Sum.inr ?_⟩
          rcases x with ⟨bx, rx, ex⟩; rcases y with ⟨by_, ry, ey⟩
          dsimp at h1 h2 d ⊢
          subst h1; subst h2
          unfold padFwd; dsimp
          refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
          exact (circDist_add_cancel rx.isLt ry.isLt).symm
        · rfl
  let S : Finset (α ⊕ PadVertex α k) :=
    (Finset.Icc 1 (k - 1)).image fun s ↦ Sum.inr (padFwd hk x s)
  have hScard : S.card = k - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hs1 hs2
      dsimp only at heq
      have h1 := htier_fwd s1 hs1.1 hs1.2
      have h2 := htier_fwd s2 hs2.1 hs2.2
      rw [heq] at h1; omega
  refine rank_add_scaleK_le_of_separator (padReduceProfile p k) c (by omega) hadj_m ?_ S hScard
    ?_ ?_ ?_ ?_
  · rcases hz_tier with rfl | ⟨hadj, htk⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hadj, by rw [ht_m, htk]; omega⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hs
    exact hadj_fwd s hs.1 hs.2
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hs
    rw [ht_m, htier_fwd s hs.1 hs.2]; omega
  · intro w1 hw1 w2 hw2 heq
    rcases Finset.mem_image.mp hw1 with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨s2, hs2, rfl⟩
    rw [Finset.mem_Icc] at hs1 hs2
    rw [htier_fwd s1 hs1.1 hs1.2, htier_fwd s2 hs2.1 hs2.2] at heq
    rw [heq]
  · rcases hz_tier with rfl | ⟨_, htk⟩
    · exact Or.inl rfl
    · right; intro w hw
      rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
      rw [Finset.mem_Icc] at hs
      rw [htier_fwd s hs.1 hs.2, htk]; omega

/-- **Theorem T3.1 (Unconditional Polynomial-Size Reduction `1-STABLE-TIES → k-STABLE-TIES`):**
For every fixed `k ≥ 2`, every finite graph `G`, every tie profile `p : TieProfile G`, and
every rank convention `c ∈ {dense, comp, maxRank, midRank}`, `p` admits a weakly stable matching
if and only if `padReduceProfile p k` (on `|α| · (4k - 1)` vertices) admits a `k`-stable matching
under convention `c`. -/
theorem padReduceProfile_exists_isKStable_iff {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {k : ℕ} (hk : 2 ≤ k)
    (c : TieConvention) :
    (∃ μ : Matching α, p.IsWeaklyStable μ) ↔
      (∃ μ' : Matching (α ⊕ PadVertex α k), (padReduceProfile p k).IsKStable c k μ') := by
  constructor
  · -- Forward direction: extend μ by matching each pad to its mate.
    rintro ⟨μ, hacc, hweak⟩
    let eMate : Equiv.Perm (PadVertex α k) := ⟨padMate, padMate, padMate_invol, padMate_invol⟩
    let μ' : Matching (α ⊕ PadVertex α k) :=
      ⟨Equiv.Perm.sumCongr μ.val eMate, by
        rintro (u | x)
        · exact congrArg Sum.inl (μ.2 u)
        · exact congrArg Sum.inr (padMate_invol x)⟩
    refine ⟨μ', ?_, ?_⟩
    · rintro (u | x)
      · rcases hacc u with hu | hu
        · left; exact congrArg Sum.inl hu
        · right; exact hu
      · right; exact (padMate_ne x).symm
    · intro a b ⟨hab, hne, ha_gain, hb_gain⟩
      have hpad_no_gain : ∀ (x : PadVertex α k) (z : α ⊕ PadVertex α k),
          (padReduceGraph G k).Adj (Sum.inr x) z →
          ¬ ((padReduceProfile p k).rank c (Sum.inr x) z + TieProfile.scaleK c k ≤
            (padReduceProfile p k).rank c (Sum.inr x) (Sum.inr (padMate x))) := by
        intro x z hxz hgain
        rw [padReduceProfile_pad_mate_rank p hk c x] at hgain
        have hpos : TieProfile.scaleK c 1 ≤ (padReduceProfile p k).rank c (Sum.inr x) z := by
          cases c
          · exact (padReduceProfile p k).rankDense_pos _ _ hxz
          · exact (padReduceProfile p k).rankComp_pos _ _ hxz
          · exact (padReduceProfile p k).rankMax_pos _ _ hxz
          · exact (padReduceProfile p k).rankMid2_pos _ _ hxz
        cases c <;> dsimp [TieProfile.scaleK] at hgain hpos <;> omega
      rcases a with u | x
      · rcases b with v | y
        · -- Both real vertices u, v
          have huv : G.Adj u v := hab
          have hmu_ne : μ.val u ≠ v := fun h ↦ hne (congrArg Sum.inl h)
          have hstrict : ∀ (w1 w2 : α), G.Adj w1 w2 →
              (padReduceProfile p k).rank c (Sum.inl w1) (Sum.inl w2) + TieProfile.scaleK c k ≤
                (padReduceProfile p k).rank c (Sum.inl w1) (Sum.inl (μ.val w1)) →
              p.StrictPref w1 w2 (μ.val w1) := by
            intro w1 w2 hw12 hgain
            rcases hacc w1 with hself | hadj_mu
            · exact Or.inl hself
            · right; refine ⟨hadj_mu, ?_⟩
              by_contra hle; push_neg at hle
              have hidx_le : tierIdx p w1 (μ.val w1) ≤ tierIdx p w1 w2 := by
                by_contra hlt; push_neg at hlt
                have := (tierIdx_lt_iff p hw12).mp hlt; omega
              have htier_le : (padReduceProfile p k).tier (Sum.inl w1) (Sum.inl (μ.val w1)) ≤
                  (padReduceProfile p k).tier (Sum.inl w1) (Sum.inl w2) := by
                dsimp [padReduceProfile]; exact Nat.mul_le_mul_right k hidx_le
              have hrle := rank_le_of_tier_le (padReduceProfile p k) c
                (show (padReduceGraph G k).Adj (Sum.inl w1) (Sum.inl w2) from hw12)
                (show (padReduceGraph G k).Adj (Sum.inl w1) (Sum.inl (μ.val w1)) from hadj_mu)
                htier_le
              cases c <;> dsimp [TieProfile.scaleK] at hgain <;> omega
          exact hweak u v huv hmu_ne
            ⟨hstrict u v huv ha_gain, hstrict v u huv.symm hb_gain⟩
        · exact hpad_no_gain y (Sum.inl u) hab.symm hb_gain
      · exact hpad_no_gain x b hab ha_gain
  · -- Backward direction: prove pads are matched within their own block, then restrict to α.
    rintro ⟨μ', hacc', hnb'⟩
    classical
    -- Step 1: Every pad is mapped to a pad in the same block.
    have hpad_closed : ∀ x : PadVertex α k, ∃ y : PadVertex α k, μ'.val (Sum.inr x) = Sum.inr y := by
      intro x0
      let b := x0.1
      let Pb : Finset (PadVertex α k) := Finset.univ.filter fun x ↦ x.1 = b
      let D : Finset (PadVertex α k) := Pb.filter fun x ↦ μ'.val (Sum.inr x) ≠ Sum.inr (padMate x)
      let Good : Finset (PadVertex α k) :=
        D.filter fun x ↦ ∃ s, 1 ≤ s ∧ s ≤ k - 1 ∧ μ'.val (Sum.inr x) = Sum.inr (padFwd hk x s)
      have hD_mate : ∀ x ∈ D, padMate x ∈ D := by
        intro x hx
        have ⟨hxPb, hxne⟩ := Finset.mem_filter.mp hx
        have hxb : x.1 = b := (Finset.mem_filter.mp hxPb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩, ?_⟩
        intro heq
        rw [padMate_invol] at heq
        have h1 := congrArg μ'.val heq
        rw [μ'.2 (Sum.inr (padMate x))] at h1
        exact hxne h1.symm
      -- Every x ∈ D \ Good has padMate x ∈ Good
      have hmate_into_Good : (D \ Good).image padMate ⊆ Good := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have ⟨hxD, hxNG⟩ := Finset.mem_sdiff.mp hx
        have hmD : padMate x ∈ D := hD_mate x hxD
        by_contra hmNG
        have hx_ne_mate : μ'.val (Sum.inr x) ≠ Sum.inr (padMate x) := (Finset.mem_filter.mp hxD).2
        have hm_ne_x : μ'.val (Sum.inr (padMate x)) ≠ Sum.inr (padMate (padMate x)) :=
          (Finset.mem_filter.mp hmD).2
        have hx_nfwd : ¬ ∃ s, 1 ≤ s ∧ s ≤ k - 1 ∧ μ'.val (Sum.inr x) = Sum.inr (padFwd hk x s) :=
          fun h ↦ hxNG (Finset.mem_filter.mpr ⟨hxD, h⟩)
        have hm_nfwd : ¬ ∃ s, 1 ≤ s ∧ s ≤ k - 1 ∧
            μ'.val (Sum.inr (padMate x)) = Sum.inr (padFwd hk (padMate x) s) :=
          fun h ↦ hmNG (Finset.mem_filter.mpr ⟨hmD, h⟩)
        have hg1 := padReduceProfile_pad_gain p hk c x hx_ne_mate hx_nfwd
        have hg2 := padReduceProfile_pad_gain p hk c (padMate x) hm_ne_x hm_nfwd
        rw [padMate_invol] at hg2
        exact hnb' (Sum.inr x) (Sum.inr (padMate x)) ⟨(padMate_ne x).symm, hx_ne_mate, hg1, hg2⟩
      have hcard_le1 : (D \ Good).card ≤ Good.card := by
        have h1 := Finset.card_le_card hmate_into_Good
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          have := congrArg padMate h; rwa [padMate_invol, padMate_invol] at this)] at h1
        exact h1
      -- For every x ∈ Good, μ'(inr x) = inr y with y ∈ D \ Good.
      have hgood_step : ∀ x ∈ Good, ∃ y ∈ D \ Good, μ'.val (Sum.inr x) = Sum.inr y := by
        intro x hx
        have ⟨hxD, s, hs1, hs2, hμx⟩ := Finset.mem_filter.mp hx
        have hxb : x.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hxD).1).2
        let y := padFwd hk x s
        have hμy : μ'.val (Sum.inr y) = Sum.inr x := by rw [← hμx, μ'.2]
        have hyPb : y ∈ Pb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
        have hy_ne_mate : μ'.val (Sum.inr y) ≠ Sum.inr (padMate y) := by
          rw [hμy]; intro h
          have he := congrArg (fun z : PadVertex α k ↦ z.2.2.val) (Sum.inr.inj h)
          dsimp [y, padFwd, padMate] at he; omega
        have hyD : y ∈ D := Finset.mem_filter.mpr ⟨hyPb, hy_ne_mate⟩
        have hyNG : y ∉ Good := by
          intro hyG
          obtain ⟨_, t, ht1, ht2, hμy'⟩ := Finset.mem_filter.mp hyG
          rw [hμy] at hμy'
          have hxeq : x = padFwd hk y t := Sum.inr.inj hμy'
          have hd_xy : circDist (2 * k - 1) x.2.1.val y.2.1.val = s :=
            circDist_step x.2.1.isLt (by omega)
          have hd_yx : circDist (2 * k - 1) y.2.1.val x.2.1.val = t := by
            conv_lhs => rw [hxeq]
            exact circDist_step y.2.1.isLt (by omega)
          have hne_r : x.2.1.val ≠ y.2.1.val := by
            intro heq; rw [← heq, circDist_self x.2.1.isLt] at hd_xy; omega
          have hsum := circDist_add_symm x.2.1.isLt y.2.1.isLt hne_r
          omega
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyD, hyNG⟩, hμx⟩
      -- Map Good into D \ Good via μ' (by decoding Sum.inr)
      let f : PadVertex α k → PadVertex α k := fun x ↦
        match μ'.val (Sum.inr x) with
        | Sum.inr y => y
        | Sum.inl _ => x
      have hf_mem : ∀ x ∈ Good, f x ∈ D \ Good ∧ μ'.val (Sum.inr x) = Sum.inr (f x) := by
        intro x hx
        obtain ⟨y, hy, hμx⟩ := hgood_step x hx
        have hfx : f x = y := by dsimp [f]; rw [hμx]
        rw [hfx]; exact ⟨hy, hμx⟩
      have hf_sub : Good.image f ⊆ D \ Good := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (hf_mem x hx).1
      have hf_inj : Set.InjOn f (Good : Set (PadVertex α k)) := by
        intro x1 hx1 x2 hx2 heq
        have h1 := (hf_mem x1 hx1).2
        have h2 := (hf_mem x2 hx2).2
        rw [heq] at h1
        have h3 : μ'.val (Sum.inr x1) = μ'.val (Sum.inr x2) := h1.trans h2.symm
        have h4 := congrArg μ'.val h3
        rw [μ'.2, μ'.2] at h4
        exact Sum.inr.inj h4
      have hcard_le2 : Good.card ≤ (D \ Good).card := by
        have h1 := Finset.card_le_card hf_sub
        rwa [Finset.card_image_of_injOn hf_inj] at h1
      have hf_eq : Good.image f = D \ Good :=
        Finset.eq_of_subset_of_card_le hf_sub (by rw [Finset.card_image_of_injOn hf_inj]; omega)
      -- Now deduce x0 ∈ Pb has μ'(inr x0) = inr y for some y!
      have hx0Pb : x0 ∈ Pb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      by_cases hx0D : x0 ∈ D
      · by_cases hx0G : x0 ∈ Good
        · exact ⟨f x0, (hf_mem x0 hx0G).2⟩
        · have hx0S : x0 ∈ Good.image f := by rw [hf_eq]; exact Finset.mem_sdiff.mpr ⟨hx0D, hx0G⟩
          rcases Finset.mem_image.mp hx0S with ⟨z, hzG, hfz⟩
          have hμz := (hf_mem z hzG).2
          rw [hfz] at hμz
          exact ⟨z, by rw [← hμz, μ'.2]⟩
      · have hne : ¬ (μ'.val (Sum.inr x0) ≠ Sum.inr (padMate x0)) :=
          fun h ↦ hx0D (Finset.mem_filter.mpr ⟨hx0Pb, h⟩)
        push_neg at hne
        exact ⟨padMate x0, hne⟩
    -- Step 2: Therefore μ' maps every real vertex Sum.inl u to some Sum.inl v.
    have hreal_closed : ∀ u : α, ∃ v : α, μ'.val (Sum.inl u) = Sum.inl v := by
      intro u
      cases h : μ'.val (Sum.inl u) with
      | inl v => exact ⟨v, rfl⟩
      | inr x =>
        obtain ⟨y, hy⟩ := hpad_closed x
        have h1 := congrArg μ'.val h
        rw [μ'.2, hy] at h1
        exact absurd h1 (by simp)
    -- Step 3: Restrict μ' to a matching μ on α.
    let fμ : α → α := fun u ↦ (hreal_closed u).choose
    have hfμ_spec : ∀ u : α, μ'.val (Sum.inl u) = Sum.inl (fμ u) := fun u ↦ (hreal_closed u).choose_spec
    have hfμ_inv : Function.Involutive fμ := fun u ↦ by
      have h1 := hfμ_spec (fμ u)
      rw [← hfμ_spec u, μ'.2] at h1
      exact Sum.inl.inj h1.symm
    let μ : Matching α := ⟨⟨fμ, fμ, hfμ_inv, hfμ_inv⟩, hfμ_inv⟩
    refine ⟨μ, ?_, ?_⟩
    · intro u
      rcases hacc' (Sum.inl u) with hself | hadj
      · left; rw [hfμ_spec u] at hself; exact Sum.inl.inj hself
      · right; rw [hfμ_spec u] at hadj; exact hadj
    · intro u v huv hmu_ne ⟨hsp_u, hsp_v⟩
      -- Build the k - 1 separator pads for any strictly improving real edge (w1, w2).
      have hreal_gain : ∀ (w1 w2 : α), G.Adj w1 w2 → p.StrictPref w1 w2 (μ.val w1) →
          (padReduceProfile p k).rank c (Sum.inl w1) (Sum.inl w2) + TieProfile.scaleK c k ≤
            (padReduceProfile p k).rank c (Sum.inl w1) (Sum.inl (μ.val w1)) := by
        intro w1 w2 hw12 hsp
        let g : Fin (Fintype.card α) := ⟨tierIdx p w1 w2, tierIdx_lt_card p⟩
        let S : Finset (α ⊕ PadVertex α k) :=
          (Finset.range (k - 1)).attach.image fun ⟨s, hs⟩ ↦
            Sum.inr (g, ⟨s, by rw [Finset.mem_range] at hs; omega⟩, (0 : Fin 2))
        have hScard : S.card = k - 1 := by
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · rintro ⟨s1, _⟩ ⟨s2, _⟩ heq
            have h1 := congrArg (fun z : PadVertex α k ↦ z.2.1.val) (Sum.inr.inj heq)
            exact Subtype.ext h1
        have htier_s : ∀ (s : ℕ) (hs : s ∈ Finset.range (k - 1)),
            (padReduceProfile p k).tier (Sum.inl w1)
              (Sum.inr (g, ⟨s, by rw [Finset.mem_range] at hs; omega⟩, (0 : Fin 2))) =
              g.val * k + 1 + s := by
          intro s hs
          rw [Finset.mem_range] at hs
          dsimp [padReduceProfile]; rw [if_pos ⟨hs, rfl⟩]
        refine rank_add_scaleK_le_of_separator (padReduceProfile p k) c (by omega) hw12 ?_
          S hScard ?_ ?_ ?_ ?_
        · rcases hsp with hself | ⟨hadj_mu, hlt⟩
          · exact Or.inl (by rw [hself])
          · right; refine ⟨hadj_mu, ?_⟩
            dsimp [padReduceProfile]
            have hidx_lt : tierIdx p w1 w2 < tierIdx p w1 (μ.val w1) :=
              (tierIdx_lt_iff p hw12).mpr hlt
            exact Nat.mul_lt_mul_of_pos_right hidx_lt (by omega)
        · intro w hw
          rcases Finset.mem_image.mp hw with ⟨⟨s, hs⟩, _, rfl⟩
          trivial
        · intro w hw
          rcases Finset.mem_image.mp hw with ⟨⟨s, hs⟩, _, rfl⟩
          rw [htier_s s hs]; dsimp [padReduceProfile, g]; omega
        · intro z1 hz1 z2 hz2 heq
          rcases Finset.mem_image.mp hz1 with ⟨⟨s1, hs1⟩, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨⟨s2, hs2⟩, _, rfl⟩
          rw [htier_s s1 hs1, htier_s s2 hs2] at heq
          have hs_eq : s1 = s2 := by omega
          subst hs_eq; rfl
        · rcases hsp with hself | ⟨_, hlt⟩
          · exact Or.inl (by rw [hself])
          · right; intro w hw
            rcases Finset.mem_image.mp hw with ⟨⟨s, hs⟩, _, rfl⟩
            rw [htier_s s hs]; dsimp [padReduceProfile, g]
            have hidx_lt : tierIdx p w1 w2 < tierIdx p w1 (μ.val w1) :=
              (tierIdx_lt_iff p hw12).mpr hlt
            rw [Finset.mem_range] at hs
            have h1 : (tierIdx p w1 w2 + 1) * k ≤ tierIdx p w1 (μ.val w1) * k :=
              Nat.mul_le_mul_right k hidx_lt
            have h2 : (tierIdx p w1 w2 + 1) * k = tierIdx p w1 w2 * k + k := by ring
            omega
      have hg_u := hreal_gain u v huv hsp_u
      have hg_v := hreal_gain v u huv.symm hsp_v
      change (padReduceProfile p k).rank c (Sum.inl u) (Sum.inl v) + TieProfile.scaleK c k ≤
        (padReduceProfile p k).rank c (Sum.inl u) (Sum.inl (fμ u)) at hg_u
      change (padReduceProfile p k).rank c (Sum.inl v) (Sum.inl u) + TieProfile.scaleK c k ≤
        (padReduceProfile p k).rank c (Sum.inl v) (Sum.inl (fμ v)) at hg_v
      rw [← hfμ_spec u] at hg_u
      rw [← hfμ_spec v] at hg_v
      exact hnb' (Sum.inl u) (Sum.inl v)
        ⟨huv, by rw [hfμ_spec u]; intro h; exact hmu_ne (Sum.inl.inj h), hg_u, hg_v⟩

end ComplexityReduction

/-! ### Theorem T4: Strong `k`-Stability and Super-Stability -/

section StrongAndSuper

namespace TieProfile

variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- A directed pair `(i, j)` strongly `k`-blocks `μ` under convention `c` if `i` gains at least
`scaleK c k` in rank and `j` does not worsen in rank. -/
def IsStrongKBlockingPair (c : TieConvention) (p : TieProfile G) (k : ℕ) (μ : Matching α)
    (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    p.rank c i j + scaleK c k ≤ p.rank c i (μ.val i) ∧
    p.rank c j i ≤ p.rank c j (μ.val j)

/-- Strong `k`-stability of `μ` for `p` under convention `c`. -/
def IsStrongKStable (c : TieConvention) (p : TieProfile G) (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ p.IsStrongKBlockingPair c k μ i j

theorem IsStrongKStable.mono {c : TieConvention} {p : TieProfile G} {k k' : ℕ} {μ : Matching α}
    (h : p.IsStrongKStable c k μ) (hk : k ≤ k') : p.IsStrongKStable c k' μ := by
  refine ⟨h.1, fun i j ⟨hadj, hne, hi, hj⟩ ↦ h.2 i j ⟨hadj, hne, ?_, hj⟩⟩
  have hsc : scaleK c k ≤ scaleK c k' := by cases c <;> simp [scaleK] <;> omega
  omega

/-- Super-blocking pair: neither agent worsens in rank. -/
def IsSuperBlockingPair (c : TieConvention) (p : TieProfile G) (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    p.rank c i j ≤ p.rank c i (μ.val i) ∧
    p.rank c j i ≤ p.rank c j (μ.val j)

/-- Super-stability of `μ` for `p` under convention `c`. -/
def IsSuperStable (c : TieConvention) (p : TieProfile G) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ p.IsSuperBlockingPair c μ i j

end TieProfile

/-- Graph-level strong `k`-stability upper bound. -/
def IsStrongGraphBound {α : Type*} [Fintype α] [DecidableEq α] (c : TieConvention)
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ p : TieProfile G, ∃ μ : Matching α, p.IsStrongKStable c k μ

theorem IsStrongGraphBound.of_le {α : Type*} [Fintype α] [DecidableEq α] {c : TieConvention}
    {G : SimpleGraph α} [DecidableRel G.Adj] {k k' : ℕ}
    (h : IsStrongGraphBound c G k) (hle : k ≤ k') : IsStrongGraphBound c G k' :=
  fun p ↦ let ⟨μ, hμ⟩ := h p; ⟨μ, hμ.mono hle⟩

/-- Empty matching is strongly `(Δ + 1)`-stable whenever `G.degree i ≤ Δ` for all `i`. -/
theorem emptyMatching_isStrongKStable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) (p : TieProfile G)
    {Δ : ℕ} (hdeg : ∀ i, G.degree i ≤ Δ) :
    p.IsStrongKStable c (Δ + 1) ⟨Equiv.refl α, fun _ ↦ rfl⟩ := by
  refine ⟨fun i ↦ Or.inl rfl, fun i j ⟨hij, _, hi, _⟩ ↦ ?_⟩
  have hself := p.rank_self_le_scale c i
  have hpos : TieProfile.scaleK c 1 ≤ p.rank c i j := by
    cases c
    · exact p.rankDense_pos i j hij
    · exact p.rankComp_pos i j hij
    · exact p.rankMax_pos i j hij
    · exact p.rankMid2_pos i j hij
  have hdi := hdeg i
  cases c <;> dsimp [TieProfile.scaleK] at hi hself hpos <;> omega

/-- Exact strong `k`-stability threshold of a finite graph `G` under convention `c`. -/
noncomputable def strongGraphThreshold {α : Type*} [Fintype α] [DecidableEq α]
    (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card α + 1, ⟨by omega, fun p ↦
    ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩,
      emptyMatching_isStrongKStable c p (fun i ↦ le_of_lt (SimpleGraph.degree_lt_card_verts G i))⟩⟩⟩ :
    ∃ k, 1 ≤ k ∧ IsStrongGraphBound c G k)

theorem strongGraphThreshold_spec {α : Type*} [Fintype α] [DecidableEq α]
    (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] :
    1 ≤ strongGraphThreshold c G ∧ IsStrongGraphBound c G (strongGraphThreshold c G) := by
  classical
  exact Nat.find_spec (⟨Fintype.card α + 1, ⟨by omega, fun p ↦
    ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩,
      emptyMatching_isStrongKStable c p (fun i ↦ le_of_lt (SimpleGraph.degree_lt_card_verts G i))⟩⟩⟩ :
    ∃ k, 1 ≤ k ∧ IsStrongGraphBound c G k)

theorem strongGraphThreshold_le {α : Type*} [Fintype α] [DecidableEq α]
    (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hb : IsStrongGraphBound c G k) : strongGraphThreshold c G ≤ k := by
  classical
  exact Nat.find_min' _ ⟨hk, hb⟩

/-- Strong `k`-stability threshold on the complete graph `K_N`. -/
noncomputable def strongCompleteThreshold (c : TieConvention) (N : ℕ) : ℕ :=
  strongGraphThreshold c (⊤ : SimpleGraph (Fin N))

/-- **Theorem T4.4 (Non-existence of super-stable matchings for Δ ≥ 2):**
If `G` has a vertex `b` with two distinct neighbors `a` and `d`, then the all-tied profile
admits NO super-stable matching under ANY rank convention `c`. -/
theorem not_exists_isSuperStable_of_two_neighbors {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention)
    {b a d : α} (hba : G.Adj b a) (hbd : G.Adj b d) (had : a ≠ d) :
    ∃ p : TieProfile G, ∀ μ : Matching α, ¬ p.IsSuperStable c μ := by
  let p : TieProfile G := ⟨fun _ _ ↦ 0⟩
  refine ⟨p, fun μ ⟨hacc, hnb⟩ ↦ ?_⟩
  have hrank_min : ∀ x y z : α, G.Adj x y → (z = x ∨ G.Adj x z) →
      p.rank c x y ≤ p.rank c x z := by
    intro x y z hxy hz
    rcases hz with rfl | hxz
    · have := (rank_add_scaleK_one_le_iff p c hxy (Or.inl rfl)).mpr (Or.inl rfl)
      omega
    · exact rank_le_of_tier_le p c hxz hxy le_rfl
  by_cases hμba : μ.val b = a
  · have hμbd : μ.val b ≠ d := by rw [hμba]; exact had
    exact hnb b d ⟨hbd, hμbd, hrank_min b d (μ.val b) hbd (hacc b),
      hrank_min d b (μ.val d) hbd.symm (hacc d)⟩
  · exact hnb b a ⟨hba, hμba, hrank_min b a (μ.val b) hba (hacc b),
      hrank_min a b (μ.val a) hba.symm (hacc a)⟩

/-- Helper: on `Fin N` with `N` even, there exists a fixed-point-free matching (perfect matching). -/
private theorem exists_perfect_matching_fin {N : ℕ} (heven : Even N) :
    ∃ μ : Matching (Fin N), ∀ i : Fin N, μ.val i ≠ i := by
  let f : Fin N → Fin N := fun i ↦
    if h : i.val % 2 = 0 then ⟨i.val + 1, by rcases heven with ⟨m, rfl⟩; omega⟩
    else ⟨i.val - 1, by omega⟩
  have hinv : Function.Involutive f := by
    intro i; dsimp [f]
    split_ifs with h1 h2 h3
    · exfalso; dsimp only at h2; omega
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
    · exfalso; dsimp only at h3; omega
  refine ⟨⟨⟨f, f, hinv, hinv⟩, hinv⟩, fun i ↦ ?_⟩
  intro h
  have hv := congrArg Fin.val h
  change (f i).val = i.val at hv
  dsimp [f] at hv; split_ifs at hv <;> dsimp only at hv <;> omega

/-- Any fixed-point-free matching on `K_N` (`N ≥ 2`) is strongly `(N - 1)`-stable under EVERY
rank convention `c`. -/
private theorem perfect_matching_isStrongKStable {N : ℕ} (c : TieConvention)
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) (μ : Matching (Fin N))
    (hfpf : ∀ i, μ.val i ≠ i) :
    p.IsStrongKStable c (N - 1) μ := by
  refine ⟨fun i ↦ Or.inr ((SimpleGraph.top_adj _ _).mpr (hfpf i).symm),
    fun i j ⟨hij, _, hi, _⟩ ↦ ?_⟩
  have hμ_adj : (⊤ : SimpleGraph (Fin N)).Adj i (μ.val i) :=
    (SimpleGraph.top_adj _ _).mpr (hfpf i).symm
  have hlt : p.rank c i (μ.val i) + TieProfile.scaleK c 1 ≤ p.rank c i i :=
    (rank_add_scaleK_one_le_iff p c hμ_adj (Or.inl rfl)).mpr (Or.inl rfl)
  have hself := p.rank_self_le_scale c i
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hself
  have hpos : TieProfile.scaleK c 1 ≤ p.rank c i j := by
    cases c
    · exact p.rankDense_pos i j hij
    · exact p.rankComp_pos i j hij
    · exact p.rankMax_pos i j hij
    · exact p.rankMid2_pos i j hij
  cases c <;> dsimp [TieProfile.scaleK] at hi hlt hself hpos <;> omega

/-- **Theorem T4.1 (Strong `k`-stability on `K_N` under Convention (b) `comp`):**
* `N = 1, 2`: threshold is `1`.
* `N ≥ 3` odd: threshold is `N`.
* `N ≥ 4` even: threshold is `N - 1`. -/
theorem strongCompleteThreshold_comp_le_two {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 2) :
    strongCompleteThreshold .comp N = 1 := by
  apply le_antisymm
  · refine strongGraphThreshold_le .comp (⊤ : SimpleGraph (Fin N)) le_rfl fun p ↦ ?_
    by_cases h1 : N = 1
    · subst h1
      exact ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩,
        emptyMatching_isStrongKStable .comp p (fun i ↦ by
          rw [SimpleGraph.complete_graph_degree, Fintype.card_fin])⟩
    · have h2 : N = 2 := by omega
      subst h2
      obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin ⟨1, rfl⟩
      exact ⟨μ, perfect_matching_isStrongKStable .comp p μ hfpf⟩
  · exact (strongGraphThreshold_spec .comp (⊤ : SimpleGraph (Fin N))).1

theorem strongCompleteThreshold_comp_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    strongCompleteThreshold .comp N = N := by
  apply le_antisymm
  · refine strongGraphThreshold_le .comp (⊤ : SimpleGraph (Fin N)) (by omega) fun p ↦
      ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩, ?_⟩
    have h := emptyMatching_isStrongKStable .comp p (Δ := N - 1) (fun i ↦ by
      rw [SimpleGraph.complete_graph_degree, Fintype.card_fin])
    have heq : N - 1 + 1 = N := by omega
    rwa [heq] at h
  · by_contra hlt
    have hle : strongCompleteThreshold .comp N ≤ N - 1 := by omega
    let p : TieProfile (⊤ : SimpleGraph (Fin N)) := ⟨fun _ _ ↦ 0⟩
    obtain ⟨μ, hμ⟩ := ((strongGraphThreshold_spec .comp (⊤ : SimpleGraph (Fin N))).2.of_le hle) p
    have huniv : Odd (Finset.univ : Finset (Fin N)).card := by simpa using hodd
    obtain ⟨u, _, hu⟩ := exists_unmatched_in_odd Finset.univ huniv μ
    have hu_self : μ.val u = u := by
      rcases hu with h | h
      · exact h
      · exact absurd (Finset.mem_univ _) h
    let v : Fin N := ⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    have huv : u ≠ v := by
      intro h; have hv := congrArg Fin.val h; dsimp [v] at hv
      have huN := u.isLt
      by_cases h1 : u.val + 1 < N
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have h2 : u.val + 1 = N := by omega
        rw [h2, Nat.mod_self] at hv; omega
    have hr_uv : p.rankComp u v = 1 := by
      unfold TieProfile.rankComp; rw [if_pos ((SimpleGraph.top_adj _ _).mpr huv)]
      have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset u).filter (fun _ ↦ 0 < 0) = ∅ := by
        ext w; simp
      dsimp [p]; rw [hemp]; simp
    have hr_vu : p.rankComp v u = 1 := by
      unfold TieProfile.rankComp; rw [if_pos ((SimpleGraph.top_adj _ _).mpr huv.symm)]
      have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset v).filter (fun _ ↦ 0 < 0) = ∅ := by
        ext w; simp
      dsimp [p]; rw [hemp]; simp
    have hr_uu : p.rankComp u u = N := by
      rw [TieProfile.rankComp_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
    have hr_v_pos : 1 ≤ p.rankComp v (μ.val v) := by
      by_cases hvv : μ.val v = v
      · rw [hvv, TieProfile.rankComp_self]; omega
      · exact p.rankComp_pos v (μ.val v) ((SimpleGraph.top_adj _ _).mpr (Ne.symm hvv))
    exact hμ.2 u v ⟨(SimpleGraph.top_adj _ _).mpr huv, by rw [hu_self]; exact huv,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hu_self, hr_uu, hr_uv]; omega,
      by dsimp [TieProfile.rank]; rw [hr_vu]; exact hr_v_pos⟩

theorem strongCompleteThreshold_comp_even {N : ℕ} (hN : 4 ≤ N) (heven : Even N) :
    strongCompleteThreshold .comp N = N - 1 := by
  apply le_antisymm
  · refine strongGraphThreshold_le .comp (⊤ : SimpleGraph (Fin N)) (by omega) fun p ↦ ?_
    obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin heven
    exact ⟨μ, perfect_matching_isStrongKStable .comp p μ hfpf⟩
  · by_contra hlt
    have hle : strongCompleteThreshold .comp N ≤ N - 2 := by omega
    let p : TieProfile (⊤ : SimpleGraph (Fin N)) :=
      ⟨fun i j ↦ if i.val < N - 1 then (if j.val < N - 1 then 0 else 1) else 0⟩
    obtain ⟨μ, hμ⟩ := ((strongGraphThreshold_spec .comp (⊤ : SimpleGraph (Fin N))).2.of_le hle) p
    let A : Finset (Fin N) := Finset.univ.filter fun w ↦ w.val < N - 1
    have hAcard : A.card = N - 1 := by
      refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_ |>.trans (Finset.card_range (N - 1))
      · intro w hw; exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2
      · intro a _ b _ h; exact Fin.ext h
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    have hAodd : Odd A.card := by
      rw [hAcard]; rcases heven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨u, huA, hu_out⟩ := exists_unmatched_in_odd A hAodd μ
    have hu_lt : u.val < N - 1 := (Finset.mem_filter.mp huA).2
    let v : Fin N := ⟨(u.val + 1) % (N - 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    have hv_lt : v.val < N - 1 := Nat.mod_lt _ (by omega)
    have huv : u ≠ v := by
      intro h; have hv := congrArg Fin.val h; dsimp [v] at hv
      by_cases h1 : u.val + 1 < N - 1
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have h2 : u.val + 1 = N - 1 := by omega
        rw [h2, Nat.mod_self] at hv; omega
    have hmu_u_ne_v : μ.val u ≠ v := by
      rcases hu_out with h | h
      · rw [h]; exact huv
      · intro heq; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hv_lt⟩)
    have hr_uv : p.rankComp u v = 1 := by
      unfold TieProfile.rankComp; rw [if_pos ((SimpleGraph.top_adj _ _).mpr huv)]
      have ht : p.tier u v = 0 := by dsimp [p]; rw [if_pos hu_lt, if_pos hv_lt]
      have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset u).filter
          (fun w ↦ p.tier u w < p.tier u v) = ∅ := by rw [ht]; ext w; simp
      rw [hemp]; simp
    have hr_vu : p.rankComp v u = 1 := by
      unfold TieProfile.rankComp; rw [if_pos ((SimpleGraph.top_adj _ _).mpr huv.symm)]
      have ht : p.tier v u = 0 := by dsimp [p]; rw [if_pos hv_lt, if_pos hu_lt]
      have hemp : ((⊤ : SimpleGraph (Fin N)).neighborFinset v).filter
          (fun w ↦ p.tier v w < p.tier v u) = ∅ := by rw [ht]; ext w; simp
      rw [hemp]; simp
    have hr_u_mu : N - 1 ≤ p.rankComp u (μ.val u) := by
      rcases hu_out with h | h
      · rw [h, TieProfile.rankComp_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
      · have hnot : ¬ (μ.val u).val < N - 1 :=
          fun hlt' ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
        have hne : u ≠ μ.val u := fun heq ↦ hnot (heq ▸ hu_lt)
        unfold TieProfile.rankComp; rw [if_pos ((SimpleGraph.top_adj _ _).mpr hne)]
        have ht : p.tier u (μ.val u) = 1 := by dsimp [p]; rw [if_pos hu_lt, if_neg hnot]
        have hsub : A.erase u ⊆ ((⊤ : SimpleGraph (Fin N)).neighborFinset u).filter
            fun w ↦ p.tier u w < p.tier u (μ.val u) := by
          intro w hw
          have ⟨hwne, hwA⟩ := Finset.mem_erase.mp hw
          have hw_lt : w.val < N - 1 := (Finset.mem_filter.mp hwA).2
          refine Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hwne.symm), ?_⟩
          rw [ht]; dsimp [p]; rw [if_pos hu_lt, if_pos hw_lt]; omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem huA, hAcard] at hcard; omega
    have hr_v_pos : 1 ≤ p.rankComp v (μ.val v) := by
      by_cases hvv : μ.val v = v
      · rw [hvv, TieProfile.rankComp_self]; omega
      · exact p.rankComp_pos v (μ.val v) ((SimpleGraph.top_adj _ _).mpr (Ne.symm hvv))
    exact hμ.2 u v ⟨(SimpleGraph.top_adj _ _).mpr huv, hmu_u_ne_v,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hr_uv]; omega,
      by dsimp [TieProfile.rank]; rw [hr_vu]; exact hr_v_pos⟩

/-- Helper: every finset of even cardinality admits a fixed-point-free involution supported on it. -/
private theorem exists_fpf_invol_on_even {α : Type*} [DecidableEq α] (S : Finset α)
    (heven : Even S.card) :
    ∃ μ : Matching α, (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x) ∧ (∀ x ∉ S, μ.val x = x) := by
  classical
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩, fun x hx ↦ absurd hx (Finset.notMem_empty x),
        fun _ _ ↦ rfl⟩
    · have hS2 : 2 ≤ S.card := by
        rcases heven with ⟨m, hm⟩
        have hpos := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hne_er : (S.erase a).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem ha]; omega)
      obtain ⟨b, hb_er⟩ := hne_er
      have ⟨hba, hb⟩ := Finset.mem_erase.mp hb_er
      set S' := (S.erase a).erase b
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_er
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        omega
      have heven' : Even S'.card := by
        rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := ih S'.card (by omega) S' heven' rfl
      let swap : Equiv.Perm α := Equiv.swap a b
      let f : Equiv.Perm α := swap * μ'.val
      have ha_not : a ∉ S' := fun h' ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h').2).1 rfl
      have hb_not : b ∉ S' := fun h' ↦ (Finset.mem_erase.mp h').1 rfl
      have hμ'a : μ'.val a = a := hμ'_out a ha_not
      have hμ'b : μ'.val b = b := hμ'_out b hb_not
      have hcomm : ∀ x, f x = if x = a then b else if x = b then a else μ'.val x := by
        intro x
        change swap (μ'.val x) = _
        by_cases hxa : x = a
        · rw [hxa, hμ'a, if_pos rfl]; exact Equiv.swap_apply_left a b
        · rw [if_neg hxa]
          by_cases hxb : x = b
          · rw [hxb, hμ'b, if_pos rfl]; exact Equiv.swap_apply_right a b
          · rw [if_neg hxb]
            have hμx_ne_a : μ'.val x ≠ a := fun heq ↦ hxa (by
              have := congrArg μ'.val heq; rwa [μ'.2, hμ'a] at this)
            have hμx_ne_b : μ'.val x ≠ b := fun heq ↦ hxb (by
              have := congrArg μ'.val heq; rwa [μ'.2, hμ'b] at this)
            exact Equiv.swap_apply_of_ne_of_ne hμx_ne_a hμx_ne_b
      have hfinv : Function.Involutive f := by
        intro x
        rw [hcomm x]
        by_cases hxa : x = a
        · subst hxa; rw [if_pos rfl, hcomm b, if_neg hba, if_pos rfl]
        · rw [if_neg hxa]
          by_cases hxb : x = b
          · subst hxb; rw [if_pos rfl, hcomm a, if_pos rfl]
          · rw [if_neg hxb]
            have hμx_ne_a : μ'.val x ≠ a := fun heq ↦ hxa (by
              have := congrArg μ'.val heq; rwa [μ'.2, hμ'a] at this)
            have hμx_ne_b : μ'.val x ≠ b := fun heq ↦ hxb (by
              have := congrArg μ'.val heq; rwa [μ'.2, hμ'b] at this)
            rw [hcomm (μ'.val x), if_neg hμx_ne_a, if_neg hμx_ne_b, μ'.2 x]
      refine ⟨⟨f, hfinv⟩, ?_, ?_⟩
      · intro x hx
        change f x ∈ S ∧ f x ≠ x
        rw [hcomm x]
        by_cases hxa : x = a
        · subst hxa; rw [if_pos rfl]; exact ⟨hb, hba⟩
        · rw [if_neg hxa]
          by_cases hxb : x = b
          · subst hxb; rw [if_pos rfl]; exact ⟨ha, hba.symm⟩
          · rw [if_neg hxb]
            have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            have ⟨h1, h2⟩ := hμ'_in x hxS'
            exact ⟨Finset.erase_subset _ _ (Finset.erase_subset _ _ h1), h2⟩
      · intro x hx
        change f x = x
        have hxa : x ≠ a := fun h' ↦ hx (h' ▸ ha)
        have hxb : x ≠ b := fun h' ↦ hx (h' ▸ hb)
        have hxS' : x ∉ S' := fun h' ↦ hx (Finset.erase_subset _ _ (Finset.erase_subset _ _ h'))
        rw [hcomm x, if_neg hxa, if_neg hxb, hμ'_out x hxS']

/-- **Theorem T4.2 (Strong `k`-stability on `K_N` under Convention (c) `maxRank`):**
* `N = 1, 2`: threshold is `1`.
* `N ≥ 3`: threshold is `N - 1` (for BOTH odd and even `N`!). -/
theorem strongCompleteThreshold_maxRank_le_two {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 2) :
    strongCompleteThreshold .maxRank N = 1 := by
  apply le_antisymm
  · refine strongGraphThreshold_le .maxRank (⊤ : SimpleGraph (Fin N)) le_rfl fun p ↦ ?_
    by_cases h1 : N = 1
    · subst h1
      exact ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩,
        emptyMatching_isStrongKStable .maxRank p (fun i ↦ by
          rw [SimpleGraph.complete_graph_degree, Fintype.card_fin])⟩
    · have h2 : N = 2 := by omega
      subst h2
      obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin ⟨1, rfl⟩
      exact ⟨μ, perfect_matching_isStrongKStable .maxRank p μ hfpf⟩
  · exact (strongGraphThreshold_spec .maxRank (⊤ : SimpleGraph (Fin N))).1

theorem strongCompleteThreshold_maxRank_of_ge_three {N : ℕ} (hN : 3 ≤ N) :
    strongCompleteThreshold .maxRank N = N - 1 := by
  apply le_antisymm
  · -- Upper bound: ≤ N - 1
    refine strongGraphThreshold_le .maxRank (⊤ : SimpleGraph (Fin N)) (by omega) fun p ↦ ?_
    rcases Nat.even_or_odd N with heven | hodd
    · obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin heven
      exact ⟨μ, perfect_matching_isStrongKStable .maxRank p μ hfpf⟩
    · -- Helper: if rankMax x y = 1, then every other neighbor z ≠ y has rankMax x z ≥ 2.
      have hge2_of_ne_top : ∀ (x y z : Fin N), x ≠ y → x ≠ z → y ≠ z →
          p.rankMax x y = 1 → 2 ≤ p.rankMax x z := by
        intro x y z hxy hxz hyz hr1
        unfold TieProfile.rankMax at hr1 ⊢
        rw [if_pos ((SimpleGraph.top_adj _ _).mpr hxy)] at hr1
        rw [if_pos ((SimpleGraph.top_adj _ _).mpr hxz)]
        have hy_mem : y ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
            fun w ↦ p.tier x w ≤ p.tier x y :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((SimpleGraph.top_adj _ _).mpr hxy), le_rfl⟩
        have hz_gt : p.tier x y < p.tier x z := by
          by_contra hle; push_neg at hle
          have hz_mem : z ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
              fun w ↦ p.tier x w ≤ p.tier x y :=
            Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.top_adj _ _).mpr hxz), hle⟩
          have hpair : ({y, z} : Finset (Fin N)) ⊆
              ((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
                fun w ↦ p.tier x w ≤ p.tier x y := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hy_mem
            · rw [Finset.mem_singleton.mp hw']; exact hz_mem
          have hcard := Finset.card_le_card hpair
          rw [Finset.card_pair hyz] at hcard; omega
        have hpair : ({y, z} : Finset (Fin N)) ⊆
            ((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
              fun w ↦ p.tier x w ≤ p.tier x z := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.top_adj _ _).mpr hxy), le_of_lt hz_gt⟩
          · rw [Finset.mem_singleton.mp hw']
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((SimpleGraph.top_adj _ _).mpr hxz), le_rfl⟩
        have hcard := Finset.card_le_card hpair
        rwa [Finset.card_pair hyz] at hcard
      -- Any matched vertex x has rankMax x (μ x) ≤ N - 1, so cannot gain N - 1.
      have hmatched_no_block : ∀ (μ : Matching (Fin N)) (i j : Fin N),
          μ.val i ≠ i → ¬ p.IsStrongKBlockingPair .maxRank (N - 1) μ i j := by
        intro μ i j hmi ⟨hij, _, hi, _⟩
        have hlt : p.rankMax i (μ.val i) < p.rankMax i i := by
          have := (rank_add_scaleK_one_le_iff p .maxRank
            ((SimpleGraph.top_adj _ _).mpr hmi.symm) (Or.inl rfl)).mpr (Or.inl rfl)
          dsimp [TieProfile.rank, TieProfile.scaleK] at this; omega
        have hself : p.rankMax i i = N := by
          rw [TieProfile.rankMax_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
        have hpos := p.rankMax_pos i j hij
        dsimp [TieProfile.rank, TieProfile.scaleK] at hi; omega
      by_cases hnotop : ∃ u : Fin N, ∀ v : Fin N, v ≠ u → 2 ≤ p.rankMax u v
      · obtain ⟨u, hu⟩ := hnotop
        let S : Finset (Fin N) := Finset.univ.erase u
        have hSeven : Even S.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
        obtain ⟨μ, hμ_in, hμ_out⟩ := exists_fpf_invol_on_even S hSeven
        refine ⟨μ, fun i ↦ by
          by_cases hiu : i = u
          · subst hiu; exact Or.inl (hμ_out i (Finset.notMem_erase _ _))
          · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩
            exact Or.inr ((SimpleGraph.top_adj _ _).mpr (hμ_in i hiS).2.symm),
          fun i j hblk ↦ ?_⟩
        by_cases hiu : i = u
        · subst hiu
          obtain ⟨hij, _, hi, _⟩ := hblk
          have hji : j ≠ i := ((SimpleGraph.top_adj _ _).mp hij).symm
          have hge2 := hu j hji
          have hself : p.rankMax i (μ.val i) = N := by
            rw [hμ_out i (Finset.notMem_erase _ _), TieProfile.rankMax_self,
              SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
          dsimp [TieProfile.rank, TieProfile.scaleK] at hi; omega
        · exact hmatched_no_block μ i j (hμ_in i (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩)).2 hblk
      · push_neg at hnotop
        have hall : ∀ u : Fin N, ∃ v : Fin N, v ≠ u ∧ p.rankMax u v = 1 := by
          intro u
          obtain ⟨v, hvu, hlt⟩ := hnotop u
          have hpos := p.rankMax_pos u v ((SimpleGraph.top_adj _ _).mpr hvu.symm)
          exact ⟨v, hvu, by omega⟩
        let t : Fin N → Fin N := fun u ↦ (hall u).choose
        have ht_ne : ∀ u, t u ≠ u := fun u ↦ (hall u).choose_spec.1
        have ht_rk : ∀ u, p.rankMax u (t u) = 1 := fun u ↦ (hall u).choose_spec.2
        have hex_not_inv : ∃ u : Fin N, t (t u) ≠ u := by
          by_contra hall_inv; push_neg at hall_inv
          have hev : Even (Finset.univ : Finset (Fin N)).card :=
            even_card_of_fpf_invol Finset.univ t (fun x _ ↦ hall_inv x)
              (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ ht_ne x)
          rw [Finset.card_univ, Fintype.card_fin] at hev
          exact (Nat.not_even_iff_odd.mpr hodd) hev
        obtain ⟨u, hu_ninv⟩ := hex_not_inv
        set v := t u
        set w := t v
        have hvu : v ≠ u := ht_ne u
        have hwv : w ≠ v := ht_ne v
        have hwu : w ≠ u := hu_ninv
        let S : Finset (Fin N) := ((Finset.univ.erase u).erase v).erase w
        have hSeven : Even S.card := by
          have hv1 : v ∈ (Finset.univ : Finset (Fin N)).erase u :=
            Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩
          have hw1 : w ∈ ((Finset.univ : Finset (Fin N)).erase u).erase v :=
            Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩
          rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hv1,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          rcases hodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
        obtain ⟨μ', hμ'_in, hμ'_out⟩ := exists_fpf_invol_on_even S hSeven
        have hu_notS : u ∉ S := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
        have hv_notS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hw_notS : w ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
        let swap : Equiv.Perm (Fin N) := Equiv.swap v w
        let f : Equiv.Perm (Fin N) := swap * μ'.val
        have hcomm : ∀ x, f x = if x = v then w else if x = w then v else μ'.val x := by
          intro x; change swap (μ'.val x) = _
          by_cases hxv : x = v
          · subst hxv; rw [hμ'_out v hv_notS, if_pos rfl]; exact Equiv.swap_apply_left v w
          · rw [if_neg hxv]
            by_cases hxw : x = w
            · subst hxw; rw [hμ'_out w hw_notS, if_pos rfl]; exact Equiv.swap_apply_right v w
            · rw [if_neg hxw]
              have h1 : μ'.val x ≠ v := fun h ↦ hxv (by
                have := congrArg μ'.val h; rwa [μ'.2, hμ'_out v hv_notS] at this)
              have h2 : μ'.val x ≠ w := fun h ↦ hxw (by
                have := congrArg μ'.val h; rwa [μ'.2, hμ'_out w hw_notS] at this)
              exact Equiv.swap_apply_of_ne_of_ne h1 h2
        have hfinv : Function.Involutive f := by
          intro x; rw [hcomm x]
          by_cases hxv : x = v
          · subst hxv; rw [if_pos rfl, hcomm w, if_neg hwv, if_pos rfl]
          · rw [if_neg hxv]
            by_cases hxw : x = w
            · subst hxw; rw [if_pos rfl, hcomm v, if_pos rfl]
            · rw [if_neg hxw]
              have h1 : μ'.val x ≠ v := fun h ↦ hxv (by
                have := congrArg μ'.val h; rwa [μ'.2, hμ'_out v hv_notS] at this)
              have h2 : μ'.val x ≠ w := fun h ↦ hxw (by
                have := congrArg μ'.val h; rwa [μ'.2, hμ'_out w hw_notS] at this)
              rw [hcomm (μ'.val x), if_neg h1, if_neg h2, μ'.2 x]
        let μ : Matching (Fin N) := ⟨f, hfinv⟩
        have hμ_u : μ.val u = u := by
          change f u = u; rw [hcomm u, if_neg hvu.symm, if_neg hwu.symm, hμ'_out u hu_notS]
        have hμ_v : μ.val v = w := by change f v = w; rw [hcomm v, if_pos rfl]
        have hμ_w : μ.val w = v := by change f w = v; rw [hcomm w, if_neg hwv, if_pos rfl]
        have hμ_ne_self : ∀ x : Fin N, x ≠ u → μ.val x ≠ x := by
          intro x hxu
          by_cases hxv : x = v
          · subst hxv; rw [hμ_v]; exact hwv
          · by_cases hxw : x = w
            · subst hxw; rw [hμ_w]; exact hwv.symm
            · change f x ≠ x; rw [hcomm x, if_neg hxv, if_neg hxw]
              have hxS : x ∈ S := Finset.mem_erase.mpr
                ⟨hxw, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩⟩⟩
              exact (hμ'_in x hxS).2
        refine ⟨μ, fun i ↦ by
          by_cases hiu : i = u
          · subst hiu; exact Or.inl hμ_u
          · exact Or.inr ((SimpleGraph.top_adj _ _).mpr (hμ_ne_self i hiu).symm),
          fun i j hblk ↦ ?_⟩
        by_cases hiu : i = u
        · subst hiu
          obtain ⟨hij, _, hi, hj⟩ := hblk
          by_cases hjv : j = v
          · subst hjv
            have hrv_w : p.rankMax v (μ.val v) = 1 := by rw [hμ_v]; exact ht_rk v
            have hrv_u : 2 ≤ p.rankMax v i :=
              hge2_of_ne_top v w i hwv.symm hvu hwu (ht_rk v)
            dsimp [TieProfile.rank] at hj; omega
          · have hru_j : 2 ≤ p.rankMax i j :=
              hge2_of_ne_top i v j hvu.symm ((SimpleGraph.top_adj _ _).mp hij) (Ne.symm hjv)
                (ht_rk i)
            have hru_self : p.rankMax i (μ.val i) = N := by
              rw [hμ_u, TieProfile.rankMax_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]
              omega
            dsimp [TieProfile.rank, TieProfile.scaleK] at hi; omega
        · exact hmatched_no_block μ i j (hμ_ne_self i hiu) hblk
  · -- Lower bound: ≥ N - 1 via cyclic unique-top-choice profile on odd M = 2*((N-1)/2) + 1.
    by_contra hlt
    have hle : strongCompleteThreshold .maxRank N ≤ N - 2 := by omega
    set M := 2 * ((N - 1) / 2) + 1
    have hM3 : 3 ≤ M := by omega
    have hMN : M ≤ N := by omega
    let p : TieProfile (⊤ : SimpleGraph (Fin N)) :=
      ⟨fun i j ↦ if i.val < M then (if j.val = (i.val + 1) % M then 0 else 1) else 0⟩
    obtain ⟨μ, hμ⟩ :=
      ((strongGraphThreshold_spec .maxRank (⊤ : SimpleGraph (Fin N))).2.of_le hle) p
    let nxt : ∀ i : Fin N, Fin N := fun i ↦
      ⟨(i.val + 1) % M, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩
    have hnxt_lt : ∀ i : Fin N, (nxt i).val < M := fun i ↦ Nat.mod_lt _ (by omega)
    have hnxt_ne : ∀ i : Fin N, i.val < M → i ≠ nxt i := by
      intro i hi h; have hv := congrArg Fin.val h; dsimp [nxt] at hv
      by_cases h1 : i.val + 1 < M
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have h2 : i.val + 1 = M := by omega
        rw [h2, Nat.mod_self] at hv; omega
    have hnxt_rk1 : ∀ i : Fin N, i.val < M → p.rankMax i (nxt i) = 1 := by
      intro i hi
      unfold TieProfile.rankMax; rw [if_pos ((SimpleGraph.top_adj _ _).mpr (hnxt_ne i hi))]
      have ht : p.tier i (nxt i) = 0 := by dsimp [p, nxt]; rw [if_pos hi, if_pos rfl]
      have hsing : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
          (fun w ↦ p.tier i w ≤ p.tier i (nxt i)) = {nxt i} := by
        rw [ht]; ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
          Finset.mem_singleton]
        constructor
        · intro ⟨_, hle'⟩
          dsimp [p] at hle'; rw [if_pos hi] at hle'
          split_ifs at hle' with hw
          · exact Fin.ext hw
          · omega
        · rintro rfl; exact ⟨hnxt_ne i hi, by rw [ht]⟩
      rw [hsing, Finset.card_singleton]
    have hother_rk : ∀ i z : Fin N, i.val < M → z ≠ nxt i → N - 1 ≤ p.rankMax i z := by
      intro i z hi hz
      by_cases hzi : z = i
      · subst hzi; rw [TieProfile.rankMax_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]
        omega
      · unfold TieProfile.rankMax; rw [if_pos ((SimpleGraph.top_adj _ _).mpr (Ne.symm hzi))]
        have hzv : z.val ≠ (i.val + 1) % M := fun h ↦ hz (Fin.ext h)
        have ht : p.tier i z = 1 := by dsimp [p]; rw [if_pos hi, if_neg hzv]
        have hall : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
            (fun w ↦ p.tier i w ≤ p.tier i z) = (⊤ : SimpleGraph (Fin N)).neighborFinset i := by
          rw [ht]; ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _; dsimp [p]; rw [if_pos hi]; split_ifs <;> omega
        rw [hall, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree,
          Fintype.card_fin]
    have hstep : ∀ i : Fin N, i.val < M → μ.val i ≠ nxt i → μ.val (nxt i) = nxt (nxt i) := by
      intro i hi hne
      by_contra hne2
      have hi_gain : p.rankMax i (nxt i) + (N - 2) ≤ p.rankMax i (μ.val i) := by
        have h1 := hnxt_rk1 i hi
        have h2 := hother_rk i (μ.val i) hi hne
        omega
      have hj_le : p.rankMax (nxt i) i ≤ p.rankMax (nxt i) (μ.val (nxt i)) := by
        have h1 : p.rankMax (nxt i) i ≤ N - 1 := by
          have hlt := (rank_add_scaleK_one_le_iff p .maxRank
            ((SimpleGraph.top_adj _ _).mpr (hnxt_ne i hi).symm) (Or.inl rfl)).mpr (Or.inl rfl)
          have hself : p.rankMax (nxt i) (nxt i) = N := by
            rw [TieProfile.rankMax_self, SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
          dsimp [TieProfile.rank, TieProfile.scaleK] at hlt; omega
        have h2 := hother_rk (nxt i) (μ.val (nxt i)) (hnxt_lt i) hne2
        omega
      exact hμ.2 i (nxt i) ⟨(SimpleGraph.top_adj _ _).mpr (hnxt_ne i hi), hne, hi_gain, hj_le⟩
    -- Obtain a starting index a with a.val < M and μ a = nxt a.
    have hex_start : ∃ a : Fin N, a.val < M ∧ μ.val a = nxt a := by
      let z0 : Fin N := ⟨0, by omega⟩
      by_cases h0 : μ.val z0 = nxt z0
      · exact ⟨z0, by dsimp [z0]; omega, h0⟩
      · exact ⟨nxt z0, hnxt_lt z0, hstep z0 (by dsimp [z0]; omega) h0⟩
    obtain ⟨a, haM, ha_eq⟩ := hex_start
    -- By induction on s: μ (a + 2s mod M) = a + 2s + 1 mod M.
    let vAt : ℕ → Fin N := fun t ↦ ⟨(a.val + t) % M, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hMN⟩
    have hvAt_nxt : ∀ t, nxt (vAt t) = vAt (t + 1) := by
      intro t; apply Fin.ext; dsimp [nxt, vAt]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hvAt_lt : ∀ t, (vAt t).val < M := fun t ↦ Nat.mod_lt _ (by omega)
    have hind : ∀ s : ℕ, μ.val (vAt (2 * s)) = vAt (2 * s + 1) := by
      intro s
      induction s with
      | zero =>
        have h0 : vAt 0 = a := Fin.ext (by dsimp [vAt]; exact Nat.mod_eq_of_lt haM)
        have h1 : vAt 1 = nxt a := by rw [← hvAt_nxt 0, h0]
        simpa [h0, h1] using ha_eq
      | succ s ih =>
        have hμb : μ.val (vAt (2 * s + 1)) = vAt (2 * s) := by rw [← ih, μ.2]
        have hne_c : vAt (2 * s) ≠ vAt (2 * s + 2) := by
          intro h
          have hv := congrArg Fin.val h; dsimp [vAt] at hv
          have hd1 := circDist_step (hvAt_lt (2 * s)) (show 2 < M by omega)
          have hstep2 : ((vAt (2 * s)).val + 2) % M = (vAt (2 * s + 2)).val := by
            dsimp [vAt]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [hstep2, ← congrArg Fin.val h, circDist_self (hvAt_lt (2 * s))] at hd1; omega
        have hne_nxt : μ.val (vAt (2 * s + 1)) ≠ nxt (vAt (2 * s + 1)) := by
          rw [hμb, hvAt_nxt]; exact hne_c
        have hres := hstep (vAt (2 * s + 1)) (hvAt_lt (2 * s + 1)) hne_nxt
        rw [hvAt_nxt, hvAt_nxt] at hres
        simpa [Nat.mul_succ, Nat.add_assoc] using hres
    -- Instantiate at s = (N - 1) / 2, where 2 * s = M - 1!
    have hfinal := hind ((N - 1) / 2)
    have h2s : 2 * ((N - 1) / 2) = M - 1 := by omega
    have h2s1 : M - 1 + 1 = M := by omega
    rw [h2s, h2s1] at hfinal
    have hvM : vAt M = a := Fin.ext (by
      dsimp [vAt]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt haM])
    rw [hvM] at hfinal
    have hμa_eq : μ.val a = vAt (M - 1) := by rw [← hfinal, μ.2]
    have hcontr : nxt a = vAt (M - 1) := ha_eq.symm.trans hμa_eq
    have h1 : nxt a = vAt 1 := by
      have h0 : vAt 0 = a := Fin.ext (by dsimp [vAt]; exact Nat.mod_eq_of_lt haM)
      rw [← hvAt_nxt 0, h0]
    rw [h1] at hcontr
    have hd1 := circDist_step haM (show 1 < M by omega)
    have hd2 := circDist_step haM (show M - 1 < M by omega)
    have hv := congrArg Fin.val hcontr; dsimp [vAt] at hv
    rw [hv] at hd1; omega

/-- Strict separation between Convention (b) (`comp`) and Convention (c) (`maxRank`) for strong
`k`-stability on every odd complete graph `K_N` (`N ≥ 3`). -/
theorem strongCompleteThreshold_maxRank_lt_comp_odd {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    strongCompleteThreshold .maxRank N < strongCompleteThreshold .comp N := by
  rw [strongCompleteThreshold_maxRank_of_ge_three hN, strongCompleteThreshold_comp_odd hN hodd]
  omega

end StrongAndSuper

/-! ### Theorem T4.3(a): Strong `k`-Stability Degree Threshold (`comp` and `maxRank`) -/

section StrongDegree

/-- Degree-level strong `k`-stability upper bound. -/
def IsStrongDegreeBound (c : TieConvention) (Δ k : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (p : TieProfile G), (∀ v, G.degree v ≤ Δ) → ∃ μ : Matching α, p.IsStrongKStable c k μ

theorem IsStrongDegreeBound.of_le {c : TieConvention} {Δ k k' : ℕ}
    (h : IsStrongDegreeBound c Δ k) (hle : k ≤ k') : IsStrongDegreeBound c Δ k' :=
  fun α _ _ G _ p hdeg ↦ let ⟨μ, hμ⟩ := h α G p hdeg; ⟨μ, hμ.mono hle⟩

/-- Exact strong `k`-stability degree threshold under convention `c`. -/
noncomputable def strongDegreeThreshold (c : TieConvention) (Δ : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨Δ + 1, ⟨by omega, fun α _ _ G _ p hdeg ↦
    ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩, emptyMatching_isStrongKStable c p hdeg⟩⟩⟩ :
    ∃ k, 1 ≤ k ∧ IsStrongDegreeBound c Δ k)

theorem strongDegreeThreshold_spec (c : TieConvention) (Δ : ℕ) :
    1 ≤ strongDegreeThreshold c Δ ∧ IsStrongDegreeBound c Δ (strongDegreeThreshold c Δ) := by
  classical
  exact Nat.find_spec (⟨Δ + 1, ⟨by omega, fun α _ _ G _ p hdeg ↦
    ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩, emptyMatching_isStrongKStable c p hdeg⟩⟩⟩ :
    ∃ k, 1 ≤ k ∧ IsStrongDegreeBound c Δ k)

theorem strongDegreeThreshold_le (c : TieConvention) (Δ : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hb : IsStrongDegreeBound c Δ k) : strongDegreeThreshold c Δ ≤ k := by
  classical
  exact Nat.find_min' _ ⟨hk, hb⟩

theorem strongDegreeThreshold_le_succ (c : TieConvention) (Δ : ℕ) :
    strongDegreeThreshold c Δ ≤ Δ + 1 :=
  strongDegreeThreshold_le c Δ (by omega) fun _ _ _ _ _ p hdeg ↦
    ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩, emptyMatching_isStrongKStable c p hdeg⟩

theorem strongGraphThreshold_le_strongDegreeThreshold {α : Type} [Fintype α] [DecidableEq α]
    (c : TieConvention) (G : SimpleGraph α) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ v, G.degree v ≤ Δ) :
    strongGraphThreshold c G ≤ strongDegreeThreshold c Δ :=
  strongGraphThreshold_le c G (strongDegreeThreshold_spec c Δ).1
    fun p ↦ (strongDegreeThreshold_spec c Δ).2 α G p hdeg

/-- For `Δ ≤ 1`, every graph of max degree `≤ 1` admits a strongly `1`-stable matching under
EVERY convention `c` (match every edge). -/
theorem strongDegreeThreshold_le_one (c : TieConvention) {Δ : ℕ} (hΔ : Δ ≤ 1) :
    strongDegreeThreshold c Δ = 1 := by
  apply le_antisymm
  · refine strongDegreeThreshold_le c Δ le_rfl fun α _ _ G _ p hdeg ↦ ?_
    classical
    let f : α → α := fun v ↦ if h : (G.neighborFinset v).Nonempty then h.choose else v
    have hf_adj : ∀ v, (G.neighborFinset v).Nonempty → G.Adj v (f v) := by
      intro v hv
      have hmem : f v ∈ G.neighborFinset v := by dsimp [f]; rw [dif_pos hv]; exact hv.choose_spec
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hmem
    have hf_uniq : ∀ v w, G.Adj v w → f v = w := by
      intro v w hvw
      have hv : (G.neighborFinset v).Nonempty :=
        ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
      have h1 : f v ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hf_adj v hv)
      have h2 : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
      have hcard : (G.neighborFinset v).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega
      exact Finset.card_le_one.mp hcard (f v) h1 w h2
    have hinv : Function.Involutive f := by
      intro v
      by_cases hv : (G.neighborFinset v).Nonempty
      · exact hf_uniq (f v) v (hf_adj v hv).symm
      · dsimp [f]; rw [dif_neg hv, dif_neg hv]
    let μ : Matching α := ⟨⟨f, f, hinv, hinv⟩, hinv⟩
    refine ⟨μ, fun v ↦ ?_, fun i j ⟨hij, hne, _, _⟩ ↦ ?_⟩
    · by_cases hv : (G.neighborFinset v).Nonempty
      · exact Or.inr (hf_adj v hv)
      · left; change f v = v; dsimp [f]; rw [dif_neg hv]
    · exact hne (hf_uniq i j hij)
  · exact (strongDegreeThreshold_spec c Δ).1

/-- Vertex type for the `(2Δ + 5)`-vertex 2-lobe graph for odd `Δ = 2 * m + 1` (`m ≥ 1`). -/
abbrev OddLobeV (m : ℕ) := Unit ⊕ (Fin 2 × (Unit ⊕ (Fin (m + 1) × Fin 2)))

/-- The `(4m + 7)`-vertex 2-lobe graph of maximum degree `Δ = 2m + 1` (`m ≥ 1`). -/
def oddLobeGraph (m : ℕ) : SimpleGraph (OddLobeV m) where
  Adj
    | Sum.inl (), Sum.inr (_, Sum.inl ()) => True
    | Sum.inr (_, Sum.inl ()), Sum.inl () => True
    | Sum.inr (r1, Sum.inl ()), Sum.inr (r2, Sum.inr (t, _)) => r1 = r2 ∧ 0 < t.val
    | Sum.inr (r1, Sum.inr (t, _)), Sum.inr (r2, Sum.inl ()) => r1 = r2 ∧ 0 < t.val
    | Sum.inr (r1, Sum.inr (t1, e1)), Sum.inr (r2, Sum.inr (t2, e2)) =>
        r1 = r2 ∧ (t1, e1) ≠ (t2, e2) ∧ ¬ (t1 = t2 ∧ 0 < t1.val)
    | _, _ => False
  symm := by
    rintro (_ | ⟨r1, _ | ⟨t1, e1⟩⟩) (_ | ⟨r2, _ | ⟨t2, e2⟩⟩) h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2⟩
    · exact h
    · exact ⟨h.1.symm, h.2⟩
    · refine ⟨h.1.symm, Ne.symm h.2.1, fun ⟨ht, hpos⟩ ↦ h.2.2 ⟨ht.symm, ht ▸ hpos⟩⟩
  loopless := by
    rintro (_ | ⟨r, _ | ⟨t, e⟩⟩) h
    · exact h
    · exact h
    · exact h.2.1 rfl

instance oddLobeGraph_decidableRel (m : ℕ) : DecidableRel (oddLobeGraph m).Adj := by
  intro a b
  rcases a with _ | ⟨r1, _ | ⟨t1, e1⟩⟩ <;> rcases b with _ | ⟨r2, _ | ⟨t2, e2⟩⟩ <;>
    dsimp [oddLobeGraph] <;> infer_instance

private theorem oddLobeGraph_degree_center (m : ℕ) :
    (oddLobeGraph m).degree (Sum.inl ()) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (oddLobeGraph m).neighborFinset (Sum.inl ()) =
      {Sum.inr (0, Sum.inl ()), Sum.inr (1, Sum.inl ())} := by
    ext w
    rcases w with _ | ⟨r, _ | ⟨t, e⟩⟩ <;> simp [oddLobeGraph]
    fin_cases r <;> simp
  rw [h, Finset.card_pair (by intro heq; simp at heq)]

private theorem oddLobeGraph_degree_lobe {m : ℕ} (_hm : 1 ≤ m)
    (r : Fin 2) (u : Unit ⊕ (Fin (m + 1) × Fin 2)) :
    (oddLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases u with ⟨⟩ | ⟨t, e⟩
  · have hbij : ((oddLobeGraph m).neighborFinset (Sum.inr (r, Sum.inl ()))).card =
        (Finset.univ : Finset (Unit ⊕ (Fin m × Fin 2))).card := by
      refine Finset.card_bij
        (fun w hw ↦ match w with
          | Sum.inl () => Sum.inl ()
          | Sum.inr (_, Sum.inr (t, e)) =>
              Sum.inr (⟨t.val - 1, by
                have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
                dsimp [oddLobeGraph] at hadj; omega⟩, e)
          | Sum.inr (_, Sum.inl ()) => Sum.inl ()) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 hw1 w2 hw2 heq
        have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
        have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
        rcases w1 with _ | ⟨r1, _ | ⟨t1, e1⟩⟩ <;> rcases w2 with _ | ⟨r2, _ | ⟨t2, e2⟩⟩
        all_goals dsimp [oddLobeGraph] at h1 h2 heq
        all_goals try contradiction
        · rfl
        · have ⟨hr1, ht1⟩ := h1; have ⟨hr2, ht2⟩ := h2
          have hpair := Sum.inr.inj heq
          have ht_eq : t1 = t2 := Fin.ext (by
            have := congrArg (fun z : Fin m × Fin 2 ↦ z.1.val) hpair; dsimp at this; omega)
          have he_eq : e1 = e2 := congrArg Prod.snd hpair
          subst hr1; subst hr2; subst ht_eq; subst he_eq; rfl
      · intro y _
        rcases y with ⟨⟩ | ⟨t, e⟩
        · exact ⟨Sum.inl (), (SimpleGraph.mem_neighborFinset _ _ _).mpr trivial, rfl⟩
        · refine ⟨Sum.inr (r, Sum.inr (⟨t.val + 1, by omega⟩, e)),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, show 0 < t.val + 1 by omega⟩, ?_⟩
          simp
    rw [hbij]; simp; omega
  · by_cases ht0 : t.val = 0
    · have hcard : ((oddLobeGraph m).neighborFinset (Sum.inr (r, Sum.inr (t, e)))).card =
          ((Finset.univ : Finset (Fin (m + 1) × Fin 2)).erase (t, e)).card := by
        refine Finset.card_bij
          (fun w _ ↦ match w with
            | Sum.inr (_, Sum.inr te) => te
            | _ => (t, e)) ?_ ?_ ?_
        · intro w hw
          have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases w with _ | ⟨r2, _ | ⟨t2, e2⟩⟩ <;> dsimp [oddLobeGraph] at h1
          · omega
          · exact Finset.mem_erase.mpr ⟨Ne.symm h1.2.1, Finset.mem_univ _⟩
        · intro w1 hw1 w2 hw2 heq
          have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
          have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
          rcases w1 with _ | ⟨r1, _ | ⟨t1, e1⟩⟩ <;> rcases w2 with _ | ⟨r2, _ | ⟨t2, e2⟩⟩
          all_goals dsimp [oddLobeGraph] at h1 h2 heq
          all_goals first | exact False.elim h1 | exact False.elim h2 | omega | rw [← h1.1, ← h2.1, heq]
        · intro te hte
          have hne := (Finset.mem_erase.mp hte).1
          refine ⟨Sum.inr (r, Sum.inr te),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, hne.symm, fun ⟨_, hpos⟩ ↦ by omega⟩,
            rfl⟩
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp; omega
    · have hcard : ((oddLobeGraph m).neighborFinset (Sum.inr (r, Sum.inr (t, e)))).card =
          (Finset.univ.filter fun w : Unit ⊕ (Fin (m + 1) × Fin 2) ↦
            match w with
            | Sum.inl () => True
            | Sum.inr (t2, _) => t2 ≠ t).card := by
        refine Finset.card_bij
          (fun w _ ↦ match w with
            | Sum.inr (_, u2) => u2
            | Sum.inl () => Sum.inl ()) ?_ ?_ ?_
        · intro w hw
          have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases w with _ | ⟨r2, _ | ⟨t2, e2⟩⟩ <;> dsimp [oddLobeGraph] at h1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro heq; exact h1.2.2 ⟨heq.symm, by omega⟩
        · intro w1 hw1 w2 hw2 heq
          have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
          have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
          rcases w1 with _ | ⟨r1, _ | ⟨t1, e1⟩⟩ <;> rcases w2 with _ | ⟨r2, _ | ⟨t2, e2⟩⟩
          all_goals dsimp [oddLobeGraph] at h1 h2 heq
          all_goals try contradiction
          · rw [← h1.1, ← h2.1]
          · rw [← h1.1, ← h2.1]; exact congrArg (fun z ↦ Sum.inr (r, z)) heq
        · intro u2 hu2
          have hp := (Finset.mem_filter.mp hu2).2
          rcases u2 with ⟨⟩ | ⟨t2, e2⟩
          · exact ⟨Sum.inr (r, Sum.inl ()),
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, by omega⟩, rfl⟩
          · refine ⟨Sum.inr (r, Sum.inr (t2, e2)),
              (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ⟨rfl, fun h ↦ hp (congrArg Prod.fst h).symm, fun ⟨heq, _⟩ ↦ hp heq.symm⟩, rfl⟩
      rw [hcard]
      have htot : (Finset.univ.filter fun w : Unit ⊕ (Fin (m + 1) × Fin 2) ↦
          match w with
          | Sum.inl () => True
          | Sum.inr (t2, _) => t2 ≠ t) =
          (Finset.univ.erase (Sum.inr (t, (0 : Fin 2)))).erase (Sum.inr (t, (1 : Fin 2))) := by
        ext w
        rcases w with ⟨⟩ | ⟨t2, e2⟩
        · simp
        · fin_cases e2 <;> simp [Fin.ext_iff]
      rw [htot,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by intro h; simp at h, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp; omega

private theorem oddLobeGraph_degree_le {m : ℕ} (hm : 1 ≤ m) (v : OddLobeV m) :
    (oddLobeGraph m).degree v ≤ 2 * m + 1 := by
  rcases v with ⟨⟩ | ⟨r, u⟩
  · rw [oddLobeGraph_degree_center]; omega
  · rw [oddLobeGraph_degree_lobe hm r u]

/-- Helper: in any acceptable matching `μ` on `oddLobeGraph m`, there exists a lobe `r ∈ Fin 2`
with no edge to the center and an unmatched vertex `u` inside lobe `r`. -/
private theorem oddLobeGraph_exists_unmatched_lobe {m : ℕ} {μ : Matching (OddLobeV m)}
    (hacc : IsAcceptable (oddLobeGraph m) μ) :
    ∃ (r : Fin 2) (u : Unit ⊕ (Fin (m + 1) × Fin 2)),
      (∀ w, μ.val (Sum.inr (r, w)) ≠ Sum.inl ()) ∧
      μ.val (Sum.inr (r, u)) = Sum.inr (r, u) := by
  classical
  let r : Fin 2 := match μ.val (Sum.inl ()) with
    | Sum.inr (r0, _) => ⟨1 - r0.val, by omega⟩
    | Sum.inl () => 0
  have hno_x : ∀ w, μ.val (Sum.inr (r, w)) ≠ Sum.inl () := by
    intro w heq
    have h1 : μ.val (Sum.inl ()) = Sum.inr (r, w) := by rw [← heq, μ.2]
    dsimp [r] at h1
    cases hμx : μ.val (Sum.inl ()) with
    | inl u0 => rw [hμx] at h1; exact absurd h1 (by simp)
    | inr p0 =>
      rw [hμx] at h1
      have hr := congrArg (fun z : Fin 2 × _ ↦ z.1.val) (Sum.inr.inj h1)
      dsimp at hr; omega
  let Lr : Finset (OddLobeV m) := Finset.univ.filter fun v ↦
    match v with
    | Sum.inr (r', _) => r' = r
    | Sum.inl () => False
  have hLrcard : Lr.card = 2 * m + 3 := by
    have hbij : Lr.card = (Finset.univ : Finset (Unit ⊕ (Fin (m + 1) × Fin 2))).card := by
      refine Finset.card_bij
        (fun v _ ↦ match v with | Sum.inr (_, u) => u | Sum.inl () => Sum.inl ()) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rcases a with _ | ⟨r1, u1⟩ <;> rcases b with _ | ⟨r2, u2⟩
        all_goals dsimp at ha' hb' heq
        subst ha'; subst hb'; rw [heq]
      · intro u _
        exact ⟨Sum.inr (r, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij]; simp; omega
  obtain ⟨v, hvLr, hv_out⟩ := exists_unmatched_in_odd Lr ⟨m + 1, by omega⟩ μ
  rcases v with ⟨⟩ | ⟨r', u⟩
  · exact absurd (Finset.mem_filter.mp hvLr).2 (by simp)
  · have hr' : r' = r := (Finset.mem_filter.mp hvLr).2
    subst hr'
    refine ⟨r, u, hno_x, ?_⟩
    rcases hv_out with hself | hout
    · exact hself
    · exfalso
      rcases hacc (Sum.inr (r, u)) with hself | hadj
      · exact hout (by rw [hself]; exact hvLr)
      · cases hμv : μ.val (Sum.inr (r, u)) with
        | inl u0 => exact hno_x u (by rcases u0 with ⟨⟩; exact hμv)
        | inr p2 =>
          rw [hμv] at hadj hout
          rcases p2 with ⟨r2, u2⟩
          have hr2 : r = r2 := by
            rcases u with ⟨⟩ | ⟨t1, e1⟩ <;> rcases u2 with ⟨⟩ | ⟨t2, e2⟩ <;>
              dsimp [oddLobeGraph] at hadj
            · exact hadj.1
            · exact hadj.1
            · exact hadj.1
          exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.symm⟩)

/-- **Theorem T4.3(a): Exact strong `k`-stability degree threshold under Convention (b) (`comp`):**
`strongDegreeThreshold .comp Δ = if Δ ≤ 1 then 1 else Δ + 1`. -/
theorem strongDegreeThreshold_comp (Δ : ℕ) :
    strongDegreeThreshold .comp Δ = if Δ ≤ 1 then 1 else Δ + 1 := by
  split_ifs with h1
  · exact strongDegreeThreshold_le_one .comp h1
  · apply le_antisymm (strongDegreeThreshold_le_succ .comp Δ)
    rcases Nat.even_or_odd Δ with heven | hodd
    · -- Even Δ ≥ 2: K_{Δ + 1} has odd order ≥ 3, so threshold ≥ Δ + 1!
      have hK := strongCompleteThreshold_comp_odd (N := Δ + 1) (by omega)
        (by rcases heven with ⟨m, rfl⟩; exact ⟨m, by omega⟩)
      have hle := strongGraphThreshold_le_strongDegreeThreshold .comp
        (⊤ : SimpleGraph (Fin (Δ + 1))) (Δ := Δ) fun v ↦ by
          rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
      unfold strongCompleteThreshold at hK; omega
    · -- Odd Δ = 2*m + 1 ≥ 3: oddLobeGraph m with all-tied profile!
      rcases hodd with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      by_contra hlt
      have hle : strongDegreeThreshold .comp (2 * m + 1) ≤ 2 * m + 1 := by omega
      let p : TieProfile (oddLobeGraph m) := ⟨fun _ _ ↦ 0⟩
      obtain ⟨μ, hacc, hnb⟩ :=
        ((strongDegreeThreshold_spec .comp (2 * m + 1)).2.of_le hle)
          (OddLobeV m) (oddLobeGraph m) p (oddLobeGraph_degree_le hm)
      obtain ⟨r, u, _, hμu⟩ := oddLobeGraph_exists_unmatched_lobe hacc
      have hdeg_u : (oddLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 1 :=
        oddLobeGraph_degree_lobe hm r u
      have hne_nbr : ((oddLobeGraph m).neighborFinset (Sum.inr (r, u))).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]; omega)
      obtain ⟨v, hv⟩ := hne_nbr
      have huv : (oddLobeGraph m).Adj (Sum.inr (r, u)) v :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      have hru_v : p.rankComp (Sum.inr (r, u)) v = 1 := by
        unfold TieProfile.rankComp; rw [if_pos huv]
        have hemp : ((oddLobeGraph m).neighborFinset (Sum.inr (r, u))).filter
            (fun _ ↦ 0 < 0) = ∅ := by ext w; simp
        dsimp [p]; rw [hemp]; simp
      have hrv_u : p.rankComp v (Sum.inr (r, u)) = 1 := by
        unfold TieProfile.rankComp; rw [if_pos huv.symm]
        have hemp : ((oddLobeGraph m).neighborFinset v).filter (fun _ ↦ 0 < 0) = ∅ := by
          ext w; simp
        dsimp [p]; rw [hemp]; simp
      have hru_self : p.rankComp (Sum.inr (r, u)) (Sum.inr (r, u)) = 2 * m + 2 := by
        rw [TieProfile.rankComp_self, hdeg_u]
      have hrv_pos : 1 ≤ p.rankComp v (μ.val v) := by
        rcases hacc v with hself | hadj
        · rw [hself, TieProfile.rankComp_self]; omega
        · exact p.rankComp_pos v (μ.val v) hadj
      exact hnb (Sum.inr (r, u)) v
        ⟨huv, by rw [hμu]; exact (oddLobeGraph m).ne_of_adj huv,
          by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
          by dsimp [TieProfile.rank]; rw [hrv_u]; exact hrv_pos⟩

/-- Mutual top-choice involution on `Fin (m + 1) × Fin 2` for `oddLobeGraph m`. -/
private def oddLobeMate {m : ℕ} : Fin (m + 1) × Fin 2 → Fin (m + 1) × Fin 2
  | (t, ⟨0, _⟩) => (⟨(t.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, 1)
  | (t, ⟨1, _⟩) => (⟨(t.val + m) % (m + 1), Nat.mod_lt _ (by omega)⟩, 0)

private theorem oddLobeMate_involutive {m : ℕ} (te : Fin (m + 1) × Fin 2) :
    oddLobeMate (oddLobeMate te) = te := by
  rcases te with ⟨t, e⟩
  fin_cases e
  · dsimp [oddLobeMate]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp
    have h1 : ((t.val + 1) % (m + 1) + m) % (m + 1) = (t.val + (m + 1)) % (m + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.val + 1 + m = t.val + (m + 1) by omega]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  · dsimp [oddLobeMate]
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp
    have h1 : ((t.val + m) % (m + 1) + 1) % (m + 1) = (t.val + (m + 1)) % (m + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show t.val + m + 1 = t.val + (m + 1) by omega]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]

private theorem oddLobeMate_fst_ne {m : ℕ} (hm : 1 ≤ m) (te : Fin (m + 1) × Fin 2) :
    (oddLobeMate te).1 ≠ te.1 := by
  rcases te with ⟨t, e⟩
  fin_cases e
  · dsimp [oddLobeMate]
    intro h
    have hv := congrArg Fin.val h; dsimp at hv
    by_cases hlt : t.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : t.val + 1 = m + 1 := by omega
      rw [this, Nat.mod_self] at hv; omega
  · dsimp [oddLobeMate]
    intro h
    have hv := congrArg Fin.val h; dsimp at hv
    by_cases h0 : t.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hmod : (t.val + m) % (m + 1) = t.val - 1 := by
        have h1 : t.val + m = (t.val - 1) + (m + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega

private theorem oddLobeGraph_adj_mate {m : ℕ} (hm : 1 ≤ m) (r : Fin 2)
    (te : Fin (m + 1) × Fin 2) :
    (oddLobeGraph m).Adj (Sum.inr (r, Sum.inr te)) (Sum.inr (r, Sum.inr (oddLobeMate te))) := by
  have hne := oddLobeMate_fst_ne hm te
  rcases te with ⟨t, e⟩
  dsimp [oddLobeGraph]
  refine ⟨rfl, fun h ↦ hne (congrArg Prod.fst h).symm, fun ⟨ht, _⟩ ↦ hne ht.symm⟩

private def oddLobeMaxProfile (m : ℕ) : TieProfile (oddLobeGraph m) where
  tier
    | Sum.inl (), _ => 0
    | Sum.inr (_, Sum.inl ()), Sum.inl () => 0
    | Sum.inr (_, Sum.inl ()), _ => 1
    | Sum.inr (r1, Sum.inr te1), Sum.inr (r2, Sum.inr te2) =>
        if r1 = r2 ∧ te2 = oddLobeMate te1 then 0 else 1
    | Sum.inr (_, Sum.inr _), _ => 1

private theorem rankMax_eq_one_of_unique_tier_zero {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u w : α}
    (huw : G.Adj u w) (h0 : p.tier u w = 0)
    (huniq : ∀ z, G.Adj u z → p.tier u z ≤ 0 → z = w) :
    p.rankMax u w = 1 := by
  unfold TieProfile.rankMax
  rw [if_pos huw]
  have hsub : (G.neighborFinset u).filter (fun z ↦ p.tier u z ≤ p.tier u w) = {w} := by
    ext z
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, h0]
    exact ⟨fun ⟨hadj, hle⟩ ↦ huniq z hadj hle, fun heq ↦ heq ▸ ⟨huw, h0.le⟩⟩
  rw [hsub, Finset.card_singleton]

private theorem strongDegreeThreshold_maxRank_odd {m : ℕ} (hm : 1 ≤ m) :
    2 * m + 2 ≤ strongDegreeThreshold .maxRank (2 * m + 1) := by
  by_contra hlt
  have hle : strongDegreeThreshold .maxRank (2 * m + 1) ≤ 2 * m + 1 := by omega
  let p := oddLobeMaxProfile m
  obtain ⟨μ, hacc, hnb⟩ :=
    ((strongDegreeThreshold_spec .maxRank (2 * m + 1)).2.of_le hle)
      (OddLobeV m) (oddLobeGraph m) p (oddLobeGraph_degree_le hm)
  obtain ⟨r, u, _, hμu⟩ := oddLobeGraph_exists_unmatched_lobe hacc
  have hdeg_u : (oddLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 1 :=
    oddLobeGraph_degree_lobe hm r u
  have hru_self : p.rankMax (Sum.inr (r, u)) (Sum.inr (r, u)) = 2 * m + 2 := by
    rw [TieProfile.rankMax_self, hdeg_u]
  rcases u with ⟨⟩ | te
  · have hadj : (oddLobeGraph m).Adj (Sum.inr (r, Sum.inl ())) (Sum.inl ()) := trivial
    have hrz : p.rankMax (Sum.inr (r, Sum.inl ())) (Sum.inl ()) = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj rfl ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, u2⟩
      · rfl
      · dsimp [p, oddLobeMaxProfile] at hle0; omega
    have hrx_z : p.rankMax (Sum.inl ()) (Sum.inr (r, Sum.inl ())) = 2 := by
      unfold TieProfile.rankMax; rw [if_pos hadj.symm]
      have hfilt : ((oddLobeGraph m).neighborFinset (Sum.inl ())).filter
          (fun z ↦ p.tier (Sum.inl ()) z ≤ p.tier (Sum.inl ()) (Sum.inr (r, Sum.inl ()))) =
          (oddLobeGraph m).neighborFinset (Sum.inl ()) := by
        ext z; simp [p, oddLobeMaxProfile]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, oddLobeGraph_degree_center]
    have hrx_le : p.rankMax (Sum.inl ()) (Sum.inr (r, Sum.inl ())) ≤
        p.rankMax (Sum.inl ()) (μ.val (Sum.inl ())) := by
      rw [hrx_z]
      rcases hacc (Sum.inl ()) with hself | hadj'
      · rw [hself, TieProfile.rankMax_self, oddLobeGraph_degree_center]; omega
      · unfold TieProfile.rankMax; rw [if_pos hadj']
        have hfilt : ((oddLobeGraph m).neighborFinset (Sum.inl ())).filter
            (fun z ↦ p.tier (Sum.inl ()) z ≤ p.tier (Sum.inl ()) (μ.val (Sum.inl ()))) =
            (oddLobeGraph m).neighborFinset (Sum.inl ()) := by
          ext z; simp [p, oddLobeMaxProfile]
        rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, oddLobeGraph_degree_center]
    exact hnb (Sum.inr (r, Sum.inl ())) (Sum.inl ())
      ⟨hadj, by rw [hμu]; intro h; simp at h,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hrz]; omega,
        hrx_le⟩
  · let v : OddLobeV m := Sum.inr (r, Sum.inr (oddLobeMate te))
    have hadj : (oddLobeGraph m).Adj (Sum.inr (r, Sum.inr te)) v :=
      oddLobeGraph_adj_mate hm r te
    have hru_v : p.rankMax (Sum.inr (r, Sum.inr te)) v = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj (by simp [p, oddLobeMaxProfile, v]) ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, ⟨⟩ | te2⟩ <;> dsimp [p, oddLobeMaxProfile] at hle0
      · omega
      · omega
      · split_ifs at hle0 with hc
        · dsimp [v]; rw [← hc.1, hc.2]
        · omega
    have hrv_u : p.rankMax v (Sum.inr (r, Sum.inr te)) = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj.symm
        (by simp [p, oddLobeMaxProfile, v, oddLobeMate_involutive]) ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, ⟨⟩ | te2⟩ <;> dsimp [p, oddLobeMaxProfile, v] at hle0
      · omega
      · omega
      · split_ifs at hle0 with hc
        · rw [← hc.1, hc.2, oddLobeMate_involutive]
        · omega
    have hrv_pos : 1 ≤ p.rankMax v (μ.val v) := by
      rcases hacc v with hself | hadj'
      · rw [hself, TieProfile.rankMax_self]; omega
      · exact p.rankMax_pos v (μ.val v) hadj'
    exact hnb (Sum.inr (r, Sum.inr te)) v
      ⟨hadj, by rw [hμu]; exact (oddLobeGraph m).ne_of_adj hadj,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        by dsimp [TieProfile.rank]; rw [hrv_u]; exact hrv_pos⟩

/-- Vertex type for the `(2Δ + 3)`-vertex 2-lobe graph for even `Δ = 2 * m + 2` (`m ≥ 1`). -/
abbrev EvenLobeU (m : ℕ) := Fin 2 ⊕ (Unit ⊕ (Fin m × Fin 2))
abbrev EvenLobeV (m : ℕ) := Unit ⊕ (Fin 2 × EvenLobeU m)

/-- The `(4m + 7)`-vertex 2-lobe graph of maximum degree `Δ = 2m + 2` (`m ≥ 1`):
center `x` joined to `{z_0, z'_0, z_1, z'_1}`; each lobe `r` is `K_{2m+3}` minus `{z_r, z'_r}`. -/
def evenLobeGraph (m : ℕ) : SimpleGraph (EvenLobeV m) where
  Adj
    | Sum.inl (), Sum.inr (_, Sum.inl _) => True
    | Sum.inr (_, Sum.inl _), Sum.inl () => True
    | Sum.inr (r1, Sum.inl _), Sum.inr (r2, Sum.inr _) => r1 = r2
    | Sum.inr (r1, Sum.inr _), Sum.inr (r2, Sum.inl _) => r1 = r2
    | Sum.inr (r1, Sum.inr b1), Sum.inr (r2, Sum.inr b2) => r1 = r2 ∧ b1 ≠ b2
    | _, _ => False
  symm := by
    rintro (_ | ⟨r1, a1 | b1⟩) (_ | ⟨r2, a2 | b2⟩) h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h.symm
    · exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    rintro (_ | ⟨r, a | b⟩) h
    · exact h
    · exact h
    · exact h.2 rfl

instance evenLobeGraph_decidableRel (m : ℕ) : DecidableRel (evenLobeGraph m).Adj := by
  intro a b
  rcases a with _ | ⟨r1, a1 | b1⟩ <;> rcases b with _ | ⟨r2, a2 | b2⟩ <;>
    dsimp [evenLobeGraph] <;> infer_instance

private theorem evenLobeGraph_degree_center (m : ℕ) :
    (evenLobeGraph m).degree (Sum.inl ()) = 4 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((evenLobeGraph m).neighborFinset (Sum.inl ())).card =
      (Finset.univ : Finset (Fin 2 × Fin 2)).card := by
    refine Finset.card_bij
      (fun w _ ↦ match w with
        | Sum.inr (r, Sum.inl a) => (r, a)
        | _ => (0, 0)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w1 hw1 w2 hw2 heq
      have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
      have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
      rcases w1 with _ | ⟨r1, a1 | b1⟩ <;> rcases w2 with _ | ⟨r2, a2 | b2⟩
      all_goals dsimp [evenLobeGraph] at h1 h2 heq
      cases heq; rfl
    · intro ra _
      exact ⟨Sum.inr (ra.1, Sum.inl ra.2),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr trivial, rfl⟩
  rw [hbij]; simp

private theorem evenLobeGraph_degree_lobe (m : ℕ) (r : Fin 2) (u : EvenLobeU m) :
    (evenLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases u with a | b
  · have hbij : ((evenLobeGraph m).neighborFinset (Sum.inr (r, Sum.inl a))).card =
        (Finset.univ : Finset (Unit ⊕ (Unit ⊕ (Fin m × Fin 2)))).card := by
      refine Finset.card_bij
        (fun w _ ↦ match w with
          | Sum.inl () => Sum.inl ()
          | Sum.inr (_, Sum.inr b') => Sum.inr b'
          | _ => Sum.inl ()) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 hw1 w2 hw2 heq
        have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
        have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
        rcases w1 with _ | ⟨r1, a1 | b1⟩ <;> rcases w2 with _ | ⟨r2, a2 | b2⟩
        all_goals dsimp [evenLobeGraph] at h1 h2 heq
        · rfl
        · exfalso; simp at heq
        · exfalso; simp at heq
        · rw [← h1, ← h2, Sum.inr.inj heq]
      · intro y _
        rcases y with ⟨⟩ | b'
        · exact ⟨Sum.inl (), (SimpleGraph.mem_neighborFinset _ _ _).mpr trivial, rfl⟩
        · exact ⟨Sum.inr (r, Sum.inr b'), (SimpleGraph.mem_neighborFinset _ _ _).mpr rfl, rfl⟩
    rw [hbij]; simp; omega
  · have hbij : ((evenLobeGraph m).neighborFinset (Sum.inr (r, Sum.inr b))).card =
        ((Finset.univ : Finset (EvenLobeU m)).erase (Sum.inr b)).card := by
      refine Finset.card_bij
        (fun w _ ↦ match w with
          | Sum.inr (_, u2) => u2
          | Sum.inl () => Sum.inr b) ?_ ?_ ?_
      · intro w hw
        have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        rcases w with _ | ⟨r2, a2 | b2⟩ <;> dsimp [evenLobeGraph] at h1
        · exact Finset.mem_erase.mpr ⟨by intro h; simp at h, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun h ↦ h1.2 (Sum.inr.inj h).symm, Finset.mem_univ _⟩
      · intro w1 hw1 w2 hw2 heq
        have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
        have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2
        rcases w1 with _ | ⟨r1, a1 | b1⟩ <;> rcases w2 with _ | ⟨r2, a2 | b2⟩
        all_goals dsimp [evenLobeGraph] at h1 h2 heq
        · rw [← h1, ← h2, heq]
        · exfalso; simp at heq
        · exfalso; simp at heq
        · rw [← h1.1, ← h2.1, heq]
      · intro u2 hu2
        have hne := (Finset.mem_erase.mp hu2).1
        rcases u2 with a2 | b2
        · exact ⟨Sum.inr (r, Sum.inl a2), (SimpleGraph.mem_neighborFinset _ _ _).mpr rfl, rfl⟩
        · exact ⟨Sum.inr (r, Sum.inr b2),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ⟨rfl, fun h ↦ hne (congrArg Sum.inr h.symm)⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [EvenLobeU]; omega

private theorem evenLobeGraph_degree_le {m : ℕ} (hm : 1 ≤ m) (v : EvenLobeV m) :
    (evenLobeGraph m).degree v ≤ 2 * m + 2 := by
  rcases v with ⟨⟩ | ⟨r, u⟩
  · rw [evenLobeGraph_degree_center]; omega
  · rw [evenLobeGraph_degree_lobe]

private theorem evenLobeGraph_exists_unmatched_lobe {m : ℕ} {μ : Matching (EvenLobeV m)}
    (hacc : IsAcceptable (evenLobeGraph m) μ) :
    ∃ (r : Fin 2) (u : EvenLobeU m),
      (∀ w, μ.val (Sum.inr (r, w)) ≠ Sum.inl ()) ∧
      μ.val (Sum.inr (r, u)) = Sum.inr (r, u) := by
  classical
  let r : Fin 2 := match μ.val (Sum.inl ()) with
    | Sum.inr (r0, _) => ⟨1 - r0.val, by omega⟩
    | Sum.inl () => 0
  have hno_x : ∀ w, μ.val (Sum.inr (r, w)) ≠ Sum.inl () := by
    intro w heq
    have h1 : μ.val (Sum.inl ()) = Sum.inr (r, w) := by rw [← heq, μ.2]
    dsimp [r] at h1
    cases hμx : μ.val (Sum.inl ()) with
    | inl u0 => rw [hμx] at h1; exact absurd h1 (by simp)
    | inr p0 =>
      rw [hμx] at h1
      have hr := congrArg (fun z : Fin 2 × _ ↦ z.1.val) (Sum.inr.inj h1)
      dsimp at hr; omega
  let Lr : Finset (EvenLobeV m) := Finset.univ.filter fun v ↦
    match v with
    | Sum.inr (r', _) => r' = r
    | Sum.inl () => False
  have hLrcard : Lr.card = 2 * m + 3 := by
    have hbij : Lr.card = (Finset.univ : Finset (EvenLobeU m)).card := by
      refine Finset.card_bij
        (fun v _ ↦ match v with | Sum.inr (_, u) => u | Sum.inl () => Sum.inl 0) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rcases a with _ | ⟨r1, u1⟩ <;> rcases b with _ | ⟨r2, u2⟩
        all_goals dsimp at ha' hb' heq
        subst ha'; subst hb'; rw [heq]
      · intro u _
        exact ⟨Sum.inr (r, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij]; simp [EvenLobeU]; omega
  obtain ⟨v, hvLr, hv_out⟩ := exists_unmatched_in_odd Lr ⟨m + 1, by omega⟩ μ
  rcases v with ⟨⟩ | ⟨r', u⟩
  · exact absurd (Finset.mem_filter.mp hvLr).2 (by simp)
  · have hr' : r' = r := (Finset.mem_filter.mp hvLr).2
    subst hr'
    refine ⟨r, u, hno_x, ?_⟩
    rcases hv_out with hself | hout
    · exact hself
    · exfalso
      rcases hacc (Sum.inr (r, u)) with hself | hadj
      · exact hout (by rw [hself]; exact hvLr)
      · cases hμv : μ.val (Sum.inr (r, u)) with
        | inl u0 => exact hno_x u (by rcases u0 with ⟨⟩; exact hμv)
        | inr p2 =>
          rw [hμv] at hadj hout
          rcases p2 with ⟨r2, u2⟩
          have hr2 : r = r2 := by
            rcases u with a1 | b1 <;> rcases u2 with a2 | b2 <;> dsimp [evenLobeGraph] at hadj
            · exact hadj
            · exact hadj
            · exact hadj.1
          exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.symm⟩)

private def evenLobeMaxProfile (m : ℕ) : TieProfile (evenLobeGraph m) where
  tier
    | Sum.inl (), _ => 0
    | Sum.inr (_, Sum.inl _), Sum.inl () => 0
    | Sum.inr (_, Sum.inl _), _ => 1
    | Sum.inr (r1, Sum.inr (Sum.inl ())), Sum.inr (r2, Sum.inl ⟨0, _⟩) =>
        if r1 = r2 then 0 else 1
    | Sum.inr (_, Sum.inr (Sum.inl ())), _ => 1
    | Sum.inr (r1, Sum.inr (Sum.inr (t1, e1))), Sum.inr (r2, Sum.inr (Sum.inr (t2, e2))) =>
        if r1 = r2 ∧ t1 = t2 ∧ e1 ≠ e2 then 0 else 1
    | Sum.inr (_, Sum.inr (Sum.inr _)), _ => 1

private theorem strongDegreeThreshold_maxRank_even {m : ℕ} (hm : 1 ≤ m) :
    2 * m + 3 ≤ strongDegreeThreshold .maxRank (2 * m + 2) := by
  by_contra hlt
  have hle : strongDegreeThreshold .maxRank (2 * m + 2) ≤ 2 * m + 2 := by omega
  let p := evenLobeMaxProfile m
  obtain ⟨μ, hacc, hnb⟩ :=
    ((strongDegreeThreshold_spec .maxRank (2 * m + 2)).2.of_le hle)
      (EvenLobeV m) (evenLobeGraph m) p (evenLobeGraph_degree_le hm)
  obtain ⟨r, u, hno_x, hμu⟩ := evenLobeGraph_exists_unmatched_lobe hacc
  have hdeg_u : (evenLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 2 :=
    evenLobeGraph_degree_lobe m r u
  have hru_self : p.rankMax (Sum.inr (r, u)) (Sum.inr (r, u)) = 2 * m + 3 := by
    rw [TieProfile.rankMax_self, hdeg_u]
  rcases u with a | ⟨⟩ | ⟨t, e⟩
  · have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inl a)) (Sum.inl ()) := trivial
    have hru : p.rankMax (Sum.inr (r, Sum.inl a)) (Sum.inl ()) = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj rfl ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, u2⟩
      · rfl
      · dsimp [p, evenLobeMaxProfile] at hle0; omega
    have hrx_a : p.rankMax (Sum.inl ()) (Sum.inr (r, Sum.inl a)) = 4 := by
      unfold TieProfile.rankMax; rw [if_pos hadj.symm]
      have hfilt : ((evenLobeGraph m).neighborFinset (Sum.inl ())).filter
          (fun z ↦ p.tier (Sum.inl ()) z ≤ p.tier (Sum.inl ()) (Sum.inr (r, Sum.inl a))) =
          (evenLobeGraph m).neighborFinset (Sum.inl ()) := by
        ext z; simp [p, evenLobeMaxProfile]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, evenLobeGraph_degree_center]
    have hrx_le : p.rankMax (Sum.inl ()) (Sum.inr (r, Sum.inl a)) ≤
        p.rankMax (Sum.inl ()) (μ.val (Sum.inl ())) := by
      rw [hrx_a]
      rcases hacc (Sum.inl ()) with hself | hadj'
      · rw [hself, TieProfile.rankMax_self, evenLobeGraph_degree_center]; omega
      · unfold TieProfile.rankMax; rw [if_pos hadj']
        have hfilt : ((evenLobeGraph m).neighborFinset (Sum.inl ())).filter
            (fun z ↦ p.tier (Sum.inl ()) z ≤ p.tier (Sum.inl ()) (μ.val (Sum.inl ()))) =
            (evenLobeGraph m).neighborFinset (Sum.inl ()) := by
          ext z; simp [p, evenLobeMaxProfile]
        rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, evenLobeGraph_degree_center]
    exact hnb (Sum.inr (r, Sum.inl a)) (Sum.inl ())
      ⟨hadj, by rw [hμu]; intro h; simp at h,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru]; omega,
        hrx_le⟩
  · let zr : EvenLobeV m := Sum.inr (r, Sum.inl 0)
    have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inr (Sum.inl ()))) zr := rfl
    have hrw_z : p.rankMax (Sum.inr (r, Sum.inr (Sum.inl ()))) zr = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj (by simp [p, evenLobeMaxProfile, zr]) ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, a2 | b2⟩
      · dsimp [p, evenLobeMaxProfile] at hle0; omega
      · fin_cases a2
        · dsimp [p, evenLobeMaxProfile] at hle0
          split_ifs at hle0 with hr2
          · dsimp [zr]; rw [← hr2]
          · omega
        · dsimp [p, evenLobeMaxProfile] at hle0; omega
      · dsimp [p, evenLobeMaxProfile] at hle0; omega
    have hrz_w : p.rankMax zr (Sum.inr (r, Sum.inr (Sum.inl ()))) = 2 * m + 2 := by
      unfold TieProfile.rankMax; rw [if_pos hadj.symm]
      have hfilt : ((evenLobeGraph m).neighborFinset zr).filter
          (fun z ↦ p.tier zr z ≤ p.tier zr (Sum.inr (r, Sum.inr (Sum.inl ())))) =
          (evenLobeGraph m).neighborFinset zr := by
        ext z
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _
        rcases z with ⟨⟩ | ⟨r2, u2⟩ <;> dsimp [p, evenLobeMaxProfile, zr] <;> omega
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, evenLobeGraph_degree_lobe]
    have hrz_le : p.rankMax zr (Sum.inr (r, Sum.inr (Sum.inl ()))) ≤
        p.rankMax zr (μ.val zr) := by
      rw [hrz_w]
      rcases hacc zr with hself | hadj'
      · rw [hself, TieProfile.rankMax_self, evenLobeGraph_degree_lobe]; omega
      · have hne_x : μ.val zr ≠ Sum.inl () := hno_x (Sum.inl 0)
        unfold TieProfile.rankMax; rw [if_pos hadj']
        have htier1 : p.tier zr (μ.val zr) = 1 := by
          cases hμz : μ.val zr with
          | inl u0 => rcases u0 with ⟨⟩; exact absurd hμz hne_x
          | inr _ => rfl
        have hfilt : ((evenLobeGraph m).neighborFinset zr).filter
            (fun z ↦ p.tier zr z ≤ p.tier zr (μ.val zr)) =
            (evenLobeGraph m).neighborFinset zr := by
          ext z
          simp only [Finset.mem_filter, and_iff_left_iff_imp, htier1]
          intro _
          rcases z with ⟨⟩ | ⟨r2, u2⟩ <;> dsimp [p, evenLobeMaxProfile, zr] <;> omega
        rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, evenLobeGraph_degree_lobe]
    exact hnb (Sum.inr (r, Sum.inr (Sum.inl ()))) zr
      ⟨hadj, by rw [hμu]; intro h; have := congrArg Prod.snd (Sum.inr.inj h); exact absurd this (by simp),
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hrw_z]; omega,
        hrz_le⟩
  · let e' : Fin 2 := ⟨1 - e.val, by omega⟩
    have hee' : e ≠ e' := by intro h; have := congrArg Fin.val h; dsimp [e'] at this; omega
    let v : EvenLobeV m := Sum.inr (r, Sum.inr (Sum.inr (t, e')))
    have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v :=
      ⟨rfl, fun h ↦ hee' (congrArg Prod.snd (Sum.inr.inj h))⟩
    have hru_v : p.rankMax (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj
        (by simp [p, evenLobeMaxProfile, v, hee']) ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, a2 | ⟨⟩ | ⟨t2, e2⟩⟩ <;> dsimp [p, evenLobeMaxProfile] at hle0
      all_goals try omega
      split_ifs at hle0 with hc
      · have he2 : e2 = e' := Fin.ext (by
          have : e.val ≠ e2.val := fun hv ↦ hc.2.2 (Fin.ext hv)
          dsimp [e']; omega)
        dsimp [v]; rw [← hc.1, ← hc.2.1, he2]
      · omega
    have hrv_u : p.rankMax v (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) = 1 := by
      refine rankMax_eq_one_of_unique_tier_zero p hadj.symm
        (by simp [p, evenLobeMaxProfile, v, hee'.symm]) ?_
      intro z _ hle0
      rcases z with ⟨⟩ | ⟨r2, a2 | ⟨⟩ | ⟨t2, e2⟩⟩ <;> dsimp [p, evenLobeMaxProfile, v] at hle0
      all_goals try omega
      split_ifs at hle0 with hc
      · have he2 : e2 = e := Fin.ext (by
          have : e'.val ≠ e2.val := fun hv ↦ hc.2.2 (Fin.ext hv)
          dsimp [e'] at this; omega)
        rw [← hc.1, ← hc.2.1, he2]
      · omega
    have hrv_pos : 1 ≤ p.rankMax v (μ.val v) := by
      rcases hacc v with hself | hadj'
      · rw [hself, TieProfile.rankMax_self]; omega
      · exact p.rankMax_pos v (μ.val v) hadj'
    exact hnb (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v
      ⟨hadj, by rw [hμu]; exact (evenLobeGraph m).ne_of_adj hadj,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        by dsimp [TieProfile.rank]; rw [hrv_u]; exact hrv_pos⟩

/-- For all `Δ ≥ 3`, `strongDegreeThreshold .maxRank Δ = Δ + 1`. -/
theorem strongDegreeThreshold_maxRank_of_ge_three {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    strongDegreeThreshold .maxRank Δ = Δ + 1 := by
  apply le_antisymm (strongDegreeThreshold_le_succ .maxRank Δ)
  rcases Nat.even_or_odd Δ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : 1 ≤ m - 1 := by omega
    have hΔeq : Δ = 2 * (m - 1) + 2 := by omega
    rw [hΔeq]; exact strongDegreeThreshold_maxRank_even hm'
  · have hm' : 1 ≤ m := by omega
    rw [hm]; exact strongDegreeThreshold_maxRank_odd hm'
private theorem rankMax_le_degree {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} (h : G.Adj u v) :
    p.rankMax u v ≤ G.degree u := by
  unfold TieProfile.rankMax; rw [if_pos h]
  calc ((G.neighborFinset u).filter _).card ≤ (G.neighborFinset u).card := Finset.card_filter_le _ _
    _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree _ _

/-- Helper: in any graph of max degree `≤ 2`, a strong `2`-blocking pair `(i, j)` under `maxRank`
requires `i` to be unmatched, `G.degree i = 2`, and `p.rankMax i j = 1`. -/
private theorem strong2Block_maxRank_deg_le_two {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {p : TieProfile G} {μ : Matching α}
    (hdeg : ∀ v, G.degree v ≤ 2) (hacc : IsAcceptable G μ) {i j : α}
    (hb : p.IsStrongKBlockingPair .maxRank 2 μ i j) :
    μ.val i = i ∧ G.degree i = 2 ∧ p.rankMax i j = 1 := by
  have h1 : p.rankMax i j + 2 ≤ p.rankMax i (μ.val i) := hb.2.2.1
  have hpos : 1 ≤ p.rankMax i j := p.rankMax_pos i j hb.1
  have hle_deg : G.degree i ≤ 2 := hdeg i
  rcases hacc i with hself | hadj
  · rw [hself, TieProfile.rankMax_self] at h1
    exact ⟨hself, by omega, by omega⟩
  · have hle : p.rankMax i (μ.val i) ≤ G.degree i := rankMax_le_degree p hadj
    omega

/-- Helper: on a single cycle `Fin L` (`L ≥ 3`) embedded as a `2`-regular connected component,
there is a matching on `Fin L` with no strong `2`-blocking pair under `maxRank`. -/
private theorem exists_cycle_strong2Stable_maxRank {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G)
    {L : ℕ} (hL : 3 ≤ L) (f : Fin L → α) (hinj : Function.Injective f)
    (hadj : ∀ r : Fin L, G.Adj (f r) (f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hdegC : ∀ r : Fin L, G.degree (f r) = 2) :
    ∃ τ : Matching (Fin L),
      (∀ r : Fin L, τ.val r = r ∨ G.Adj (f r) (f (τ.val r))) ∧
      (∀ r s : Fin L, G.Adj (f r) (f s) → τ.val r ≠ s →
        p.rankMax (f r) (f s) + 2 ≤ p.rankMax (f r) (f (τ.val r)) →
        p.rankMax (f s) (f r) ≤ p.rankMax (f s) (f (τ.val s)) → False) := by
  classical
  let nxt (r : Fin L) : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prv (r : Fin L) : Fin L := ⟨(r.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ r : Fin L, nxt (prv r) = r := by
    intro r; apply Fin.ext; dsimp [nxt, prv]
    have h1 : ((r.val + (L - 1)) % L + 1) % L = (r.val + L) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.val + (L - 1) + 1 = r.val + L by omega]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hprv_nxt : ∀ r : Fin L, prv (nxt r) = r := by
    intro r; apply Fin.ext; dsimp [nxt, prv]
    have h1 : ((r.val + 1) % L + (L - 1)) % L = (r.val + L) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.val + 1 + (L - 1) = r.val + L by omega]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  have hadj_nxt : ∀ r : Fin L, G.Adj (f r) (f (nxt r)) := hadj
  have hadj_prv : ∀ r : Fin L, G.Adj (f r) (f (prv r)) := by
    intro r; have h := hadj_nxt (prv r); rw [hnxt_prv] at h; exact h.symm
  have hnxt_ne_prv : ∀ r : Fin L, nxt r ≠ prv r := by
    intro r h
    have hv := congrArg Fin.val h; dsimp [nxt, prv] at hv
    have h2 : (r.val + 2) % L = r.val := by
      have ha : ((r.val + 1) % L + 1) % L = (r.val + 2) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hb : ((r.val + (L - 1)) % L + 1) % L = r.val := by
        have := congrArg Fin.val (hnxt_prv r); dsimp [nxt, prv] at this; exact this
      rw [← ha, hv, hb]
    by_cases hlt : r.val + 2 < L
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have hmod : (r.val + 2) % L = r.val + 2 - L := by
        have hlt2 : r.val + 2 - L < L := by omega
        have heq : r.val + 2 = (r.val + 2 - L) + L := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at h2; omega
  have hnbr_eq : ∀ r : Fin L, G.neighborFinset (f r) = {f (nxt r), f (prv r)} := by
    intro r
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj_nxt r)
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj_prv r)
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hdegC r,
        Finset.card_pair (fun h ↦ hnxt_ne_prv r (hinj h))]
  have hrank_eq2 : ∀ r s : Fin L, s = nxt r ∨ s = prv r →
      (s = nxt r → p.tier (f r) (f (prv r)) ≤ p.tier (f r) (f (nxt r))) →
      (s = prv r → p.tier (f r) (f (nxt r)) ≤ p.tier (f r) (f (prv r))) →
      p.rankMax (f r) (f s) = 2 := by
    intro r s hs h1 h2
    have hadj_rs : G.Adj (f r) (f s) := by rcases hs with rfl | rfl; exact hadj_nxt r; exact hadj_prv r
    unfold TieProfile.rankMax; rw [if_pos hadj_rs, hnbr_eq r]
    have hfilt : ({f (nxt r), f (prv r)} : Finset α).filter
        (fun w ↦ p.tier (f r) w ≤ p.tier (f r) (f s)) = {f (nxt r), f (prv r)} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hw
      rcases hs with rfl | rfl <;> rcases hw with rfl | rfl
      · exact le_rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact le_rfl
    rw [hfilt, Finset.card_pair (fun h ↦ hnxt_ne_prv r (hinj h))]
  have hrank_eq1 : ∀ r s : Fin L,
      (s = nxt r ∧ p.tier (f r) (f (nxt r)) < p.tier (f r) (f (prv r))) ∨
      (s = prv r ∧ p.tier (f r) (f (prv r)) < p.tier (f r) (f (nxt r))) →
      p.rankMax (f r) (f s) = 1 := by
    intro r s h
    have hadj_rs : G.Adj (f r) (f s) := by
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hadj_nxt r; exact hadj_prv r
    unfold TieProfile.rankMax; rw [if_pos hadj_rs, hnbr_eq r]
    rcases h with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
    · have hfilt : ({f (nxt r), f (prv r)} : Finset α).filter
          (fun w ↦ p.tier (f r) w ≤ p.tier (f r) (f (nxt r))) = {f (nxt r)} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩; rfl; omega
        · rintro rfl; exact ⟨Or.inl rfl, le_rfl⟩
      rw [hfilt, Finset.card_singleton]
    · have hfilt : ({f (nxt r), f (prv r)} : Finset α).filter
          (fun w ↦ p.tier (f r) w ≤ p.tier (f r) (f (prv r))) = {f (prv r)} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hle⟩; omega; rfl
        · rintro rfl; exact ⟨Or.inr rfl, le_rfl⟩
      rw [hfilt, Finset.card_singleton]
  rcases Nat.even_or_odd L with ⟨m, hLm⟩ | ⟨m, hLm⟩
  · -- Even cycle: perfect matching!
    let g : Fin L → Fin L := fun r ↦ if r.val % 2 = 0 then nxt r else prv r
    have hinv : Function.Involutive g := by
      intro r
      by_cases hp : r.val % 2 = 0
      · have hnxt_lt : r.val + 1 < L := by omega
        have hnxt_val : (nxt r).val = r.val + 1 := Nat.mod_eq_of_lt hnxt_lt
        have hodd : (nxt r).val % 2 ≠ 0 := by omega
        dsimp [g]; rw [if_pos hp, if_neg hodd, hprv_nxt]
      · have hprv_val : (prv r).val = r.val - 1 := by
          dsimp [prv]
          have h1 : r.val + (L - 1) = (r.val - 1) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hev : (prv r).val % 2 = 0 := by omega
        dsimp [g]; rw [if_neg hp, if_pos hev, hnxt_prv]
    refine ⟨⟨⟨g, g, hinv, hinv⟩, hinv⟩, fun r ↦ Or.inr ?_, fun r s hrs _ h1 _ ↦ ?_⟩
    · change G.Adj (f r) (f (g r))
      dsimp [g]; split_ifs; exact hadj_nxt r; exact hadj_prv r
    · have hadj_rg : G.Adj (f r) (f (g r)) := by dsimp [g]; split_ifs; exact hadj_nxt r; exact hadj_prv r
      have hpos : 1 ≤ p.rankMax (f r) (f s) := p.rankMax_pos _ _ hrs
      have hle : p.rankMax (f r) (f (g r)) ≤ G.degree (f r) := rankMax_le_degree p hadj_rg
      have hd := hdegC r
      change p.rankMax (f r) (f s) + 2 ≤ p.rankMax (f r) (f (g r)) at h1
      omega
  · -- Odd cycle `L = 2*m + 1`
    let leaveOne (r0 : Fin L) : Matching (Fin L) := by
      let dist (r : Fin L) : ℕ := (r.val + L - r0.val) % L
      let g (r : Fin L) : Fin L :=
        if dist r = 0 then r else if dist r % 2 = 1 then nxt r else prv r
      have hdist_nxt : ∀ r : Fin L, dist (nxt r) = (dist r + 1) % L := by
        intro r; dsimp [dist, nxt]
        have h1 : (r.val + 1) % L + L - r0.val = (r.val + 1) % L + (L - r0.val) := by omega
        have h2 : r.val + L - r0.val = r.val + (L - r0.val) := by omega
        rw [h1, h2]
        have hL1 : ((r.val + 1) % L + (L - r0.val)) % L = (r.val + 1 + (L - r0.val)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hR1 : ((r.val + (L - r0.val)) % L + 1) % L = (r.val + (L - r0.val) + 1) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hL1, hR1, show r.val + 1 + (L - r0.val) = r.val + (L - r0.val) + 1 by omega]
      have hdist_prv : ∀ r : Fin L, dist (prv r) = (dist r + (L - 1)) % L := by
        intro r; dsimp [dist, prv]
        have h1 : (r.val + (L - 1)) % L + L - r0.val = (r.val + (L - 1)) % L + (L - r0.val) := by omega
        have h2 : r.val + L - r0.val = r.val + (L - r0.val) := by omega
        rw [h1, h2]
        have hL1 : ((r.val + (L - 1)) % L + (L - r0.val)) % L = (r.val + (L - 1) + (L - r0.val)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hR1 : ((r.val + (L - r0.val)) % L + (L - 1)) % L = (r.val + (L - r0.val) + (L - 1)) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hL1, hR1, show r.val + (L - 1) + (L - r0.val) = r.val + (L - r0.val) + (L - 1) by omega]
      have hinv : Function.Involutive g := by
        intro r
        have hdl : dist r < L := Nat.mod_lt _ (by omega)
        by_cases h0 : dist r = 0
        · dsimp [g]; rw [if_pos h0, if_pos h0]
        · by_cases h1 : dist r % 2 = 1
          · have hdn : dist (nxt r) = dist r + 1 := by
              rw [hdist_nxt, Nat.mod_eq_of_lt (by omega)]
            dsimp [g]; rw [if_neg h0, if_pos h1, if_neg (by omega), if_neg (by omega), hprv_nxt]
          · have hdp : dist (prv r) = dist r - 1 := by
              rw [hdist_prv]
              have : dist r + (L - 1) = (dist r - 1) + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp [g]; rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos (by omega), hnxt_prv]
      exact ⟨⟨g, g, hinv, hinv⟩, hinv⟩
    have hleave_acc : ∀ r0 r : Fin L,
        (leaveOne r0).val r = r ∨ G.Adj (f r) (f ((leaveOne r0).val r)) := by
      intro r0 r
      change (if (r.val + L - r0.val) % L = 0 then r
        else if (r.val + L - r0.val) % L % 2 = 1 then nxt r else prv r) = r ∨
        G.Adj (f r) (f (if (r.val + L - r0.val) % L = 0 then r
          else if (r.val + L - r0.val) % L % 2 = 1 then nxt r else prv r))
      split_ifs
      · left; rfl
      · right; exact hadj_nxt r
      · right; exact hadj_prv r
    have hleave_fix : ∀ r0 r : Fin L, (leaveOne r0).val r = r → r = r0 := by
      intro r0 r hfix
      change (if (r.val + L - r0.val) % L = 0 then r
        else if (r.val + L - r0.val) % L % 2 = 1 then nxt r else prv r) = r at hfix
      by_cases h0 : (r.val + L - r0.val) % L = 0
      · apply Fin.ext
        by_cases hge : r0.val ≤ r.val
        · have : r.val + L - r0.val = (r.val - r0.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [if_neg h0] at hfix
        split_ifs at hfix
        · have h' := hadj_nxt r; rw [hfix] at h'; exact absurd h' (G.loopless _)
        · have h' := hadj_prv r; rw [hfix] at h'; exact absurd h' (G.loopless _)
    have hleave_nxt : ∀ r0 : Fin L, (leaveOne r0).val (nxt r0) = nxt (nxt r0) := by
      intro r0
      have hd : ((nxt r0).val + L - r0.val) % L = 1 := by
        dsimp [nxt]
        have h1 : (r0.val + 1) % L + L - r0.val = (r0.val + 1) % L + (L - r0.val) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r0.val + 1 + (L - r0.val) = 1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change (if ((nxt r0).val + L - r0.val) % L = 0 then nxt r0
        else if ((nxt r0).val + L - r0.val) % L % 2 = 1 then nxt (nxt r0) else prv (nxt r0)) = _
      rw [hd]; simp
    have hleave_prv : ∀ r0 : Fin L, (leaveOne r0).val (prv r0) = prv (prv r0) := by
      intro r0
      have hd : ((prv r0).val + L - r0.val) % L = L - 1 := by
        dsimp [prv]
        have h1 : (r0.val + (L - 1)) % L + L - r0.val = (r0.val + (L - 1)) % L + (L - r0.val) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r0.val + (L - 1) + (L - r0.val) = (L - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change (if ((prv r0).val + L - r0.val) % L = 0 then prv r0
        else if ((prv r0).val + L - r0.val) % L % 2 = 1 then nxt (prv r0) else prv (prv r0)) = _
      rw [hd, if_neg (by omega), if_neg (by omega)]
    have hblock_only_r0 : ∀ r0 r s : Fin L, G.Adj (f r) (f s) →
        p.rankMax (f r) (f s) + 2 ≤ p.rankMax (f r) (f ((leaveOne r0).val r)) →
        r = r0 ∧ p.rankMax (f r0) (f s) = 1 := by
      intro r0 r s hrs h1
      have hpos : 1 ≤ p.rankMax (f r) (f s) := p.rankMax_pos _ _ hrs
      rcases hleave_acc r0 r with hfix | hadj_r
      · have hr : r = r0 := hleave_fix r0 r hfix
        subst hr
        rw [hfix, TieProfile.rankMax_self, hdegC r] at h1
        exact ⟨rfl, by omega⟩
      · have hle : p.rankMax (f r) (f ((leaveOne r0).val r)) ≤ G.degree (f r) :=
          rankMax_le_degree p hadj_r
        have := hdegC r; omega
    -- Subcase 2a: some vertex ties its two neighbors.
    by_cases htie : ∃ r0 : Fin L, p.tier (f r0) (f (nxt r0)) = p.tier (f r0) (f (prv r0))
    · obtain ⟨r0, hteq⟩ := htie
      refine ⟨leaveOne r0, hleave_acc r0, fun r s hrs _ h1 _ ↦ ?_⟩
      obtain ⟨rfl, hr1⟩ := hblock_only_r0 r0 r s hrs h1
      have hs_mem : f s ∈ ({f (nxt r), f (prv r)} : Finset α) := by
        rw [← hnbr_eq r]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hrs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      have hs_cases : s = nxt r ∨ s = prv r := hs_mem.imp (fun h ↦ hinj h) (fun h ↦ hinj h)
      have hr2 := hrank_eq2 r s hs_cases (fun _ ↦ hteq.symm.le) (fun _ ↦ hteq.le)
      omega
    · -- Subcase 2b: every vertex strictly prefers either `nxt` or `prv`.
      push_neg at htie
      let prefNext (r : Fin L) : Prop := p.tier (f r) (f (nxt r)) < p.tier (f r) (f (prv r))
      have hex_same : ∃ r0 : Fin L, prefNext r0 ↔ prefNext (nxt r0) := by
        by_contra hall
        push_neg at hall
        have halt : ∀ k : ℕ,
            prefNext ⟨k % L, Nat.mod_lt _ (by omega)⟩ ↔
              if k % 2 = 0 then prefNext ⟨0, by omega⟩ else ¬ prefNext ⟨0, by omega⟩ := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hstep : (⟨(k + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                nxt ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp [nxt]
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hstep]
            have hflip := hall ⟨k % L, Nat.mod_lt _ (by omega)⟩
            have hiff : prefNext (nxt ⟨k % L, Nat.mod_lt _ (by omega)⟩) ↔
                ¬ prefNext ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by tauto
            rw [hiff, ih]
            by_cases hk : k % 2 = 0
            · rw [if_pos hk, if_neg (by omega)]
            · rw [if_neg hk, if_pos (by omega)]; tauto
        have hLstep := halt L
        have hmodL : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
          apply Fin.ext; simp
        rw [hmodL, if_neg (by omega)] at hLstep
        tauto
      obtain ⟨r0, hsame⟩ := hex_same
      by_cases hp0 : prefNext r0
      · have hp1 : prefNext (nxt r0) := hsame.mp hp0
        refine ⟨leaveOne r0, hleave_acc r0, fun r s hrs _ h1 h2 ↦ ?_⟩
        obtain ⟨rfl, hr1⟩ := hblock_only_r0 r0 r s hrs h1
        have hs_mem : f s ∈ ({f (nxt r), f (prv r)} : Finset α) := by
          rw [← hnbr_eq r]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hrs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        rcases hs_mem.imp (fun h ↦ hinj h) (fun h ↦ hinj h) with rfl | rfl
        · rw [hleave_nxt r] at h2
          have h1' : p.rankMax (f (nxt r)) (f (nxt (nxt r))) = 1 :=
            hrank_eq1 (nxt r) (nxt (nxt r)) (Or.inl ⟨rfl, hp1⟩)
          have h2' : p.rankMax (f (nxt r)) (f r) = 2 := by
            have h := hrank_eq2 (nxt r) (prv (nxt r)) (Or.inr rfl)
              (fun h ↦ absurd h.symm (hnxt_ne_prv (nxt r))) (fun _ ↦ hp1.le)
            rw [hprv_nxt] at h; exact h
          omega
        · have hr2 := hrank_eq2 r (prv r) (Or.inr rfl)
            (fun h ↦ absurd h.symm (hnxt_ne_prv r)) (fun _ ↦ hp0.le)
          omega
      · have hp0' : p.tier (f r0) (f (prv r0)) < p.tier (f r0) (f (nxt r0)) := by
          have := htie r0; dsimp [prefNext] at hp0; omega
        have hp1 : ¬ prefNext (nxt r0) := fun h ↦ hp0 (hsame.mpr h)
        have hp1' : p.tier (f (nxt r0)) (f (prv (nxt r0))) <
            p.tier (f (nxt r0)) (f (nxt (nxt r0))) := by
          have := htie (nxt r0); dsimp [prefNext] at hp1; omega
        refine ⟨leaveOne (nxt r0), hleave_acc (nxt r0), fun r s hrs _ h1 h2 ↦ ?_⟩
        obtain ⟨rfl, hr1⟩ := hblock_only_r0 (nxt r0) r s hrs h1
        have hs_mem : f s ∈ ({f (nxt (nxt r0)), f (prv (nxt r0))} : Finset α) := by
          rw [← hnbr_eq (nxt r0)]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hrs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
        rcases hs_mem.imp (fun h ↦ hinj h) (fun h ↦ hinj h) with rfl | rfl
        · have hr2 := hrank_eq2 (nxt r0) (nxt (nxt r0)) (Or.inl rfl)
            (fun _ ↦ hp1'.le) (fun h ↦ absurd h (hnxt_ne_prv (nxt r0)))
          omega
        · rw [hleave_prv (nxt r0), hprv_nxt r0] at h2
          have h1' : p.rankMax (f r0) (f (prv r0)) = 1 :=
            hrank_eq1 r0 (prv r0) (Or.inr ⟨rfl, hp0'⟩)
          have h2' : p.rankMax (f r0) (f (nxt r0)) = 2 :=
            hrank_eq2 r0 (nxt r0) (Or.inl rfl) (fun _ ↦ hp0'.le)
              (fun h ↦ absurd h (hnxt_ne_prv r0))
          omega
/-- Helper: in any nonempty finite `2`-regular graph, there exists a simple cycle `f : Fin L → α`
of length `L ≥ 3`. -/
private theorem exists_isolated_cycle_of_two_regular {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hne : Nonempty α) (hreg : ∀ v, G.degree v = 2) :
    ∃ (L : ℕ) (_ : 3 ≤ L) (f : Fin L → α), Function.Injective f ∧
      ∀ r : Fin L, G.Adj (f r) (f ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  classical
  -- For any vertex v and neighbor u, pick the unique OTHER neighbor of v.
  have hother : ∀ (v u : α), G.Adj v u → ∃ w, G.Adj v w ∧ w ≠ u := by
    intro v u hvu
    have hcard : ((G.neighborFinset v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvu),
        SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase u).card)
    have ⟨hne_u, hmem⟩ := Finset.mem_erase.mp hw
    exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hmem, hne_u⟩
  let v0 : α := Classical.arbitrary α
  have hv0_ne : (G.neighborFinset v0).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v0]; omega)
  let v1 : α := hv0_ne.choose
  have hv01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hv0_ne.choose_spec
  -- Build a non-backtracking walk `walk : ℕ → {p : α × α // G.Adj p.1 p.2}`.
  let nextPair : {p : α × α // G.Adj p.1 p.2} → {p : α × α // G.Adj p.1 p.2} := fun p ↦
    let h := hother p.1.2 p.1.1 p.2.symm
    ⟨(p.1.2, h.choose), h.choose_spec.1⟩
  let walk (n : ℕ) : {p : α × α // G.Adj p.1 p.2} := nextPair^[n] ⟨(v0, v1), hv01⟩
  have hwalk_succ : ∀ n, walk (n + 1) = nextPair (walk n) :=
    fun n ↦ Function.iterate_succ_apply' nextPair n ⟨(v0, v1), hv01⟩
  let seq (n : ℕ) : α := (walk n).1.1
  have hseq_succ : ∀ n, (walk n).1.2 = seq (n + 1) := fun n ↦ by
    dsimp [seq]; rw [hwalk_succ n]
  have hseq_adj : ∀ n, G.Adj (seq n) (seq (n + 1)) := fun n ↦ by
    rw [← hseq_succ n]; exact (walk n).2
  have hseq_noback : ∀ n, seq (n + 2) ≠ seq n := fun n ↦ by
    dsimp [seq]; rw [hwalk_succ (n + 1), hwalk_succ n]
    exact (hother (walk n).1.2 (walk n).1.1 (walk n).2.symm).choose_spec.2
  -- By Pigeonhole on `seq`, there exists `t` with `∃ s < t, seq s = seq t`.
  have hex_rep : ∃ t : ℕ, ∃ s < t, seq s = seq t := by
    by_contra hno
    push_neg at hno
    have hinj : Function.Injective seq := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact absurd hab (hno b a hlt)
      · exact heq
      · exact absurd hab.symm (hno a b hgt)
    have hle := Finset.card_le_univ ((Finset.range (Fintype.card α + 1)).image seq)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hle
    omega
  let L : ℕ := Nat.find hex_rep
  have hL_spec : ∃ s < L, seq s = seq L := Nat.find_spec hex_rep
  have hL_min : ∀ t < L, ∀ s < t, seq s ≠ seq t := by
    intro t ht s hs heq
    exact Nat.find_min hex_rep ht ⟨s, hs, heq⟩
  obtain ⟨s, hsL, hseq_eq⟩ := hL_spec
  -- Show `s = 0`: if `s > 0`, then `seq s` has 3 distinct neighbors `seq (s-1), seq (s+1), seq (L-1)`.
  have hs0 : s = 0 := by
    by_contra hspos
    have h1 : G.Adj (seq s) (seq (s - 1)) := by
      have := hseq_adj (s - 1); rw [show s - 1 + 1 = s by omega] at this; exact this.symm
    have h2 : G.Adj (seq s) (seq (s + 1)) := hseq_adj s
    have h3 : G.Adj (seq s) (seq (L - 1)) := by
      rw [hseq_eq]
      have := hseq_adj (L - 1); rw [show L - 1 + 1 = L by omega] at this; exact this.symm
    have hne12 : seq (s - 1) ≠ seq (s + 1) := by
      have := hseq_noback (s - 1); rw [show s - 1 + 2 = s + 1 by omega] at this; exact this.symm
    have hne13 : seq (s - 1) ≠ seq (L - 1) := hL_min (L - 1) (by omega) (s - 1) (by omega)
    have hne23 : seq (s + 1) ≠ seq (L - 1) := by
      by_cases hLs : L = s + 2
      · have hnb := hseq_noback s; rw [← hLs] at hnb; exact absurd hseq_eq.symm hnb
      · by_cases hLs1 : L = s + 1
        · exact absurd (hseq_adj s) (by rw [← hLs1, ← hseq_eq]; exact G.loopless _)
        · exact hL_min (L - 1) (by omega) (s + 1) (by omega)
    have hsub : ({seq (s - 1), seq (s + 1), seq (L - 1)} : Finset α) ⊆ G.neighborFinset (seq s) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h2
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h3
    have hcard3 : ({seq (s - 1), seq (s + 1), seq (L - 1)} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    have hle := Finset.card_le_card hsub
    rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree, hreg (seq s)] at hle
    omega
  subst hs0
  have hL3 : 3 ≤ L := by
    by_contra hlt
    rcases (by omega : L = 1 ∨ L = 2) with hL1 | hL2
    · rw [hL1] at hseq_eq
      exact G.loopless (seq 0) (by have := hseq_adj 0; rw [← hseq_eq] at this; exact this)
    · rw [hL2] at hseq_eq
      exact hseq_noback 0 hseq_eq.symm
  refine ⟨L, hL3, fun r ↦ seq r.val, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact absurd hab (hL_min b.val b.isLt a.val hlt)
    · exact heq
    · exact absurd hab.symm (hL_min a.val a.isLt b.val hgt)
  · intro r
    by_cases hlast : r.val + 1 < L
    · simp only [Nat.mod_eq_of_lt hlast]; exact hseq_adj r.val
    · have hrL : r.val + 1 = L := by omega
      simp only [hrL, Nat.mod_self, hseq_eq]
      have h := hseq_adj r.val; rw [hrL] at h; exact h
/-- Helper: strong `2`-stability under `maxRank` for every finite graph of max degree `≤ 2`. -/
private theorem exists_strong2Stable_maxRank_of_deg_le_two :
    ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ (G : SimpleGraph α) [DecidableRel G.Adj] (p : TieProfile G),
      (∀ v, G.degree v ≤ 2) → ∃ μ : Matching α, p.IsStrongKStable .maxRank 2 μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard G _ p hdeg
    classical
    by_cases hemp : IsEmpty α
    · refine ⟨⟨Equiv.refl α, fun _ ↦ rfl⟩, fun v ↦ hemp.elim v, fun i ↦ hemp.elim i⟩
    haveI : Nonempty α := not_isEmpty_iff.mp hemp
    -- Subcase A: there exists a vertex `v` of degree `≤ 1`.
    by_cases hlow : ∃ v : α, G.degree v ≤ 1
    · obtain ⟨v, hv_deg⟩ := hlow
      let β := {w : α // w ≠ v}
      let G' : SimpleGraph β := {
        Adj := fun a b ↦ G.Adj a.val b.val
        symm := fun _ _ h ↦ h.symm
        loopless := fun a h ↦ G.loopless a.val h
      }
      let p' : TieProfile G' := ⟨fun a b ↦ p.tier a.val b.val⟩
      have hcard_lt : Fintype.card β < n := by
        rw [← hcard]
        have h1 : Fintype.card β = (Finset.univ.erase v).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a _; exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro w hw; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        have : 0 < Fintype.card α := Fintype.card_pos
        omega
      have hdeg' : ∀ w : β, G'.degree w ≤ 2 := by
        intro w
        have hle : G'.degree w ≤ G.degree w.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hsub : (G'.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.val := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact (SimpleGraph.mem_neighborFinset G _ _).mpr
              ((SimpleGraph.mem_neighborFinset G' _ _).mp hy)
          calc (G'.neighborFinset w).card
              = ((G'.neighborFinset w).image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (G.neighborFinset w.val).card := Finset.card_le_card hsub
        exact hle.trans (hdeg w.val)
      -- For any `w : β` not adjacent to `v`, `G'` and `G` give identical degree and `rankMax`.
      have hrank_eq : ∀ w : β, ¬ G.Adj w.val v →
          G'.degree w = G.degree w.val ∧
          ∀ z : β, p'.rankMax w z = p.rankMax w.val z.val := by
        intro w hwnv
        have hdeg_eq : G'.degree w = G.degree w.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a ha; exact (SimpleGraph.mem_neighborFinset G _ _).mpr
              ((SimpleGraph.mem_neighborFinset G' _ _).mp ha)
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            have hwx := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
            have hxv : x ≠ v := fun h ↦ hwnv (h ▸ hwx)
            exact ⟨⟨x, hxv⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, rfl⟩
        refine ⟨hdeg_eq, fun z ↦ ?_⟩
        unfold TieProfile.rankMax
        by_cases hadj : G.Adj w.val z.val
        · rw [if_pos hadj, if_pos hadj]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a ha
            have ⟨hm, ht⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G' _ _).mp hm), ht⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            have ⟨hm, ht⟩ := Finset.mem_filter.mp hx
            have hwx := (SimpleGraph.mem_neighborFinset _ _ _).mp hm
            have hxv : x ≠ v := fun h ↦ hwnv (h ▸ hwx)
            exact ⟨⟨x, hxv⟩, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, ht⟩, rfl⟩
        · rw [if_neg hadj, if_neg hadj, hdeg_eq]
      obtain ⟨μ', hacc', hnb'⟩ := ih (Fintype.card β) hcard_lt β rfl G' p' hdeg'
      -- Case A1: `v` has degree 0 (isolated vertex).
      by_cases hv0 : G.degree v = 0
      · have hno_v : ∀ x, ¬ G.Adj v x := by
          intro x hvx
          have hpos : 0 < G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).mpr hvx⟩
          omega
        let g : α → α := fun x ↦ if h : x = v then v else (μ'.val ⟨x, h⟩).val
        have hinv : Function.Involutive g := by
          intro x
          by_cases hx : x = v
          · dsimp [g]; rw [dif_pos hx, dif_pos rfl]; exact hx.symm
          · have hne : (μ'.val ⟨x, hx⟩).val ≠ v := (μ'.val ⟨x, hx⟩).2
            dsimp [g]; rw [dif_neg hx, dif_neg hne]
            have := μ'.2 ⟨x, hx⟩; exact congrArg Subtype.val this
        let μ : Matching α := ⟨⟨g, g, hinv, hinv⟩, hinv⟩
        refine ⟨μ, fun x ↦ ?_, fun i j hb ↦ ?_⟩
        · by_cases hx : x = v
          · left; change g x = x; dsimp [g]; rw [dif_pos hx, hx]
          · rcases hacc' ⟨x, hx⟩ with hself | hadj
            · left; change g x = x; dsimp [g]; rw [dif_neg hx]; exact congrArg Subtype.val hself
            · right; change G.Adj x (g x); dsimp [g]; rw [dif_neg hx]; exact hadj
        · have hi : i ≠ v := fun h ↦ hno_v j (h ▸ hb.1)
          have hj : j ≠ v := fun h ↦ hno_v i (h ▸ hb.1.symm)
          have hgi : μ.val i = (μ'.val ⟨i, hi⟩).val := by change g i = _; dsimp [g]; rw [dif_neg hi]
          have hgj : μ.val j = (μ'.val ⟨j, hj⟩).val := by change g j = _; dsimp [g]; rw [dif_neg hj]
          have hri := (hrank_eq ⟨i, hi⟩ (fun h ↦ hno_v i h.symm)).2
          have hrj := (hrank_eq ⟨j, hj⟩ (fun h ↦ hno_v j h.symm)).2
          refine hnb' ⟨i, hi⟩ ⟨j, hj⟩ ⟨hb.1, ?_, ?_, ?_⟩
          · intro h; exact hb.2.1 (by rw [hgi]; exact congrArg Subtype.val h)
          · change p'.rankMax ⟨i, hi⟩ ⟨j, hj⟩ + 2 ≤ p'.rankMax ⟨i, hi⟩ (μ'.val ⟨i, hi⟩)
            rw [hri ⟨j, hj⟩, hri (μ'.val ⟨i, hi⟩), ← hgi]; exact hb.2.2.1
          · change p'.rankMax ⟨j, hj⟩ ⟨i, hi⟩ ≤ p'.rankMax ⟨j, hj⟩ (μ'.val ⟨j, hj⟩)
            rw [hrj ⟨i, hi⟩, hrj (μ'.val ⟨j, hj⟩), ← hgj]; exact hb.2.2.2
      · -- Case A2: `v` has degree 1 with unique neighbor `u`.
        have hv1 : G.degree v = 1 := by omega
        have hne_v : (G.neighborFinset v).Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv1]; omega)
        let u : α := hne_v.choose
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hne_v.choose_spec
        have huv_ne : u ≠ v := (G.ne_of_adj hvu).symm
        have hv_uniq : ∀ x, G.Adj v x → x = u := by
          intro x hvx
          have hcard1 : (G.neighborFinset v).card ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hv1]
          exact Finset.card_le_one.mp hcard1
            x ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvx)
            u ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvu)
        let u' : β := ⟨u, huv_ne⟩
        by_cases hu_match : μ'.val u' ≠ u'
        · -- Subcase A2a: `u` is matched in `μ'`: extend `μ'` fixing `v`!
          let g : α → α := fun x ↦ if h : x = v then v else (μ'.val ⟨x, h⟩).val
          have hinv : Function.Involutive g := by
            intro x
            by_cases hx : x = v
            · dsimp [g]; rw [dif_pos hx, dif_pos rfl]; exact hx.symm
            · have hne : (μ'.val ⟨x, hx⟩).val ≠ v := (μ'.val ⟨x, hx⟩).2
              dsimp [g]; rw [dif_neg hx, dif_neg hne]
              exact congrArg Subtype.val (μ'.2 ⟨x, hx⟩)
          let μ : Matching α := ⟨⟨g, g, hinv, hinv⟩, hinv⟩
          have hacc : IsAcceptable G μ := by
            intro x
            by_cases hx : x = v
            · left; change g x = x; dsimp [g]; rw [dif_pos hx, hx]
            · rcases hacc' ⟨x, hx⟩ with hself | hadj
              · left; change g x = x; dsimp [g]; rw [dif_neg hx]; exact congrArg Subtype.val hself
              · right; change G.Adj x (g x); dsimp [g]; rw [dif_neg hx]; exact hadj
          refine ⟨μ, hacc, fun i j hb ↦ ?_⟩
          obtain ⟨hμi, hdegi, _⟩ := strong2Block_maxRank_deg_le_two hdeg hacc hb
          have hiv : i ≠ v := by intro h; rw [h] at hdegi; omega
          have hiu : i ≠ u := by
            intro h
            have : g u = u := h ▸ hμi
            dsimp [g] at this; rw [dif_neg huv_ne] at this
            exact hu_match (Subtype.ext this)
          have hjv : j ≠ v := fun h ↦ hiu (hv_uniq i (h ▸ hb.1.symm))
          have hgi : μ.val i = (μ'.val ⟨i, hiv⟩).val := by change g i = _; dsimp [g]; rw [dif_neg hiv]
          have hgj : μ.val j = (μ'.val ⟨j, hjv⟩).val := by change g j = _; dsimp [g]; rw [dif_neg hjv]
          have hinv_adj : ¬ G.Adj i v := fun h ↦ hiu (hv_uniq i h.symm)
          by_cases hju : j = u
          · -- `j = u`: `u` has degree ≤ 2 and neighbors `v` and `(μ' u').val`, so `i = (μ' u').val`!
            have hu_adj_m : G.Adj u (μ'.val u').val := by
              rcases hacc' u' with hself | hadj
              · exact absurd hself hu_match
              · exact hadj
            have hne_mv : (μ'.val u').val ≠ v := (μ'.val u').2
            have hsub : ({v, (μ'.val u').val} : Finset α) ⊆ G.neighborFinset u := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hvu.symm
              · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hu_adj_m
            have heq_nbr : G.neighborFinset u = {v, (μ'.val u').val} := by
              symm
              apply Finset.eq_of_subset_of_card_le hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hne_mv.symm]
              exact hdeg u
            have hi_mem : i ∈ ({v, (μ'.val u').val} : Finset α) := by
              rw [← heq_nbr]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hju ▸ hb.1.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
            rcases hi_mem with rfl | hi_eq
            · exact hiv rfl
            · have : μ'.val ⟨i, hiv⟩ = u' := by
                have h1 : (⟨i, hiv⟩ : β) = μ'.val u' := Subtype.ext hi_eq
                rw [h1, μ'.2]
              exact hb.2.1 (by rw [hgi, this, hju])
          · -- `j ≠ u, v`: lifts directly to `G'`!
            have hjnv_adj : ¬ G.Adj j v := fun h ↦ hju (hv_uniq j h.symm)
            have hri := (hrank_eq ⟨i, hiv⟩ hinv_adj).2
            have hrj := (hrank_eq ⟨j, hjv⟩ hjnv_adj).2
            refine hnb' ⟨i, hiv⟩ ⟨j, hjv⟩ ⟨hb.1, ?_, ?_, ?_⟩
            · intro h; exact hb.2.1 (by rw [hgi]; exact congrArg Subtype.val h)
            · change p'.rankMax ⟨i, hiv⟩ ⟨j, hjv⟩ + 2 ≤ p'.rankMax ⟨i, hiv⟩ (μ'.val ⟨i, hiv⟩)
              rw [hri ⟨j, hjv⟩, hri (μ'.val ⟨i, hiv⟩), ← hgi]; exact hb.2.2.1
            · change p'.rankMax ⟨j, hjv⟩ ⟨i, hiv⟩ ≤ p'.rankMax ⟨j, hjv⟩ (μ'.val ⟨j, hjv⟩)
              rw [hrj ⟨i, hiv⟩, hrj (μ'.val ⟨j, hjv⟩), ← hgj]; exact hb.2.2.2
        · -- Subcase A2b: `u` is unmatched in `μ'`: pair `u ↔ v`!
          push_neg at hu_match
          let g : α → α := fun x ↦
            if hx : x = v then u else if x = u then v else (μ'.val ⟨x, hx⟩).val
          have hμ'_ne_u : ∀ (x : β), x ≠ u' → μ'.val x ≠ u' := by
            intro x hxu h; exact hxu (by rw [← μ'.2 x, h, hu_match])
          have hinv : Function.Involutive g := by
            intro x
            by_cases hxv : x = v
            · dsimp [g]; rw [dif_pos hxv, dif_neg huv_ne, if_pos rfl, hxv]
            · by_cases hxu : x = u
              · dsimp [g]; rw [dif_neg hxv, if_pos hxu, dif_pos rfl, hxu]
              · have hx_ne : (⟨x, hxv⟩ : β) ≠ u' := fun h ↦ hxu (congrArg Subtype.val h)
                have hmv : (μ'.val ⟨x, hxv⟩).val ≠ v := (μ'.val ⟨x, hxv⟩).2
                have hmu : (μ'.val ⟨x, hxv⟩).val ≠ u := fun h ↦ hμ'_ne_u ⟨x, hxv⟩ hx_ne (Subtype.ext h)
                dsimp [g]; rw [dif_neg hxv, if_neg hxu, dif_neg hmv, if_neg hmu]
                exact congrArg Subtype.val (μ'.2 ⟨x, hxv⟩)
          let μ : Matching α := ⟨⟨g, g, hinv, hinv⟩, hinv⟩
          have hacc : IsAcceptable G μ := by
            intro x
            by_cases hxv : x = v
            · right; change G.Adj x (g x); dsimp [g]; rw [dif_pos hxv, hxv]; exact hvu
            · by_cases hxu : x = u
              · right; change G.Adj x (g x); dsimp [g]; rw [dif_neg hxv, if_pos hxu, hxu]; exact hvu.symm
              · rcases hacc' ⟨x, hxv⟩ with hself | hadj
                · left; change g x = x; dsimp [g]; rw [dif_neg hxv, if_neg hxu]
                  exact congrArg Subtype.val hself
                · right; change G.Adj x (g x); dsimp [g]; rw [dif_neg hxv, if_neg hxu]; exact hadj
          refine ⟨μ, hacc, fun i j hb ↦ ?_⟩
          obtain ⟨hμi, hdegi, _⟩ := strong2Block_maxRank_deg_le_two hdeg hacc hb
          have hiv : i ≠ v := by intro h; rw [h] at hdegi; omega
          have hiu : i ≠ u := by
            intro h
            have : g u = u := h ▸ hμi
            dsimp [g] at this; rw [dif_neg huv_ne, if_pos rfl] at this
            exact huv_ne this.symm
          have hjv : j ≠ v := fun h ↦ hiu (hv_uniq i (h ▸ hb.1.symm))
          have hgi : μ.val i = (μ'.val ⟨i, hiv⟩).val := by
            change g i = _; dsimp [g]; rw [dif_neg hiv, if_neg hiu]
          have hinv_adj : ¬ G.Adj i v := fun h ↦ hiu (hv_uniq i h.symm)
          have hri := (hrank_eq ⟨i, hiv⟩ hinv_adj).2
          by_cases hju : j = u
          · -- `j = u`: in `G'`, `u'` is unmatched so `(i, u')` already strongly 2-blocked `μ'`!
            have hiu_adj : G'.Adj ⟨i, hiv⟩ u' := by change G.Adj i u; exact hju ▸ hb.1
            have hru_le : p'.rankMax u' ⟨i, hiv⟩ ≤ p'.rankMax u' (μ'.val u') := by
              rw [hu_match, TieProfile.rankMax_self]
              exact (rankMax_le_degree p' hiu_adj.symm).trans (Nat.le_succ _)
            refine hnb' ⟨i, hiv⟩ u' ⟨hiu_adj, ?_, ?_, hru_le⟩
            · intro h; exact hiu (by rw [← hμi, hgi]; exact congrArg Subtype.val h)
            · change p'.rankMax ⟨i, hiv⟩ u' + 2 ≤ p'.rankMax ⟨i, hiv⟩ (μ'.val ⟨i, hiv⟩)
              rw [hri u', hri (μ'.val ⟨i, hiv⟩), ← hgi]
              dsimp [u']; rw [← hju]; exact hb.2.2.1
          · -- `j ≠ u, v`: lifts directly to `G'`!
            have hgj : μ.val j = (μ'.val ⟨j, hjv⟩).val := by
              change g j = _; dsimp [g]; rw [dif_neg hjv, if_neg hju]
            have hjnv_adj : ¬ G.Adj j v := fun h ↦ hju (hv_uniq j h.symm)
            have hrj := (hrank_eq ⟨j, hjv⟩ hjnv_adj).2
            refine hnb' ⟨i, hiv⟩ ⟨j, hjv⟩ ⟨hb.1, ?_, ?_, ?_⟩
            · intro h; exact hb.2.1 (by rw [hgi]; exact congrArg Subtype.val h)
            · change p'.rankMax ⟨i, hiv⟩ ⟨j, hjv⟩ + 2 ≤ p'.rankMax ⟨i, hiv⟩ (μ'.val ⟨i, hiv⟩)
              rw [hri ⟨j, hjv⟩, hri (μ'.val ⟨i, hiv⟩), ← hgi]; exact hb.2.2.1
            · change p'.rankMax ⟨j, hjv⟩ ⟨i, hiv⟩ ≤ p'.rankMax ⟨j, hjv⟩ (μ'.val ⟨j, hjv⟩)
              rw [hrj ⟨i, hiv⟩, hrj (μ'.val ⟨j, hjv⟩), ← hgj]; exact hb.2.2.2
    · -- Subcase B: every vertex has degree `= 2` (`2`-regular graph).
      push_neg at hlow
      have hreg : ∀ v, G.degree v = 2 := fun v ↦ le_antisymm (hdeg v) (hlow v)
      obtain ⟨L, hL3, f, hinj, hcyc⟩ := exists_isolated_cycle_of_two_regular G inferInstance hreg
      obtain ⟨τ, hτ_acc, hτ_nb⟩ := exists_cycle_strong2Stable_maxRank p hL3 f hinj hcyc
        (fun r ↦ hreg (f r))
      let C : Finset α := Finset.univ.image f
      -- No edge crosses between `C` and `V \ C`.
      have hno_cross : ∀ (r : Fin L) (w : α), G.Adj (f r) w → w ∈ C := by
        intro r w hfw
        let nxt : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        let prv : Fin L := ⟨(r.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
        have hnp_eq : (prv.val + 1) % L = r.val := by
          dsimp [prv]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show r.val + (L - 1) + 1 = r.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        have hprv_adj : G.Adj (f r) (f prv) := by
          have := hcyc prv
          have hfin : (⟨(prv.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r := Fin.ext hnp_eq
          rw [hfin] at this; exact this.symm
        have hne_np : nxt ≠ prv := by
          intro h
          have hv := congrArg Fin.val h; dsimp [nxt, prv] at hv
          have h2 : (r.val + 2) % L = r.val := by
            have ha : ((r.val + 1) % L + 1) % L = (r.val + 2) % L := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [← ha, hv]; exact hnp_eq
          by_cases hlt : r.val + 2 < L
          · rw [Nat.mod_eq_of_lt hlt] at h2; omega
          · have hlt2 : r.val + 2 - L < L := by omega
            have heq : r.val + 2 = (r.val + 2 - L) + L := by omega
            have hmod : (r.val + 2) % L = r.val + 2 - L := by
              conv_lhs => rw [heq]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
            rw [hmod] at h2; omega
        have hnbr_eq : G.neighborFinset (f r) = {f nxt, f prv} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcyc r)
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hprv_adj
          · rw [SimpleGraph.card_neighborFinset_eq_degree, hreg (f r),
              Finset.card_pair (fun h ↦ hne_np (hinj h))]
        have hw_mem : w ∈ ({f nxt, f prv} : Finset α) := by
          rw [← hnbr_eq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hfw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
        rcases hw_mem with rfl | rfl
        · exact Finset.mem_image.mpr ⟨nxt, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨prv, Finset.mem_univ _, rfl⟩
      -- Apply IH to `β = {w : α // w ∉ C}`.
      let β := {w : α // w ∉ C}
      let G' : SimpleGraph β := {
        Adj := fun a b ↦ G.Adj a.val b.val
        symm := fun _ _ h ↦ h.symm
        loopless := fun a h ↦ G.loopless a.val h
      }
      let p' : TieProfile G' := ⟨fun a b ↦ p.tier a.val b.val⟩
      have hcard_lt : Fintype.card β < n := by
        rw [← hcard]
        have hf0 : f ⟨0, by omega⟩ ∈ C := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        have h1 : Fintype.card β = (Finset.univ \ C).card := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro w hw; exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩, Finset.mem_univ _, rfl⟩
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨f ⟨0, by omega⟩, hf0⟩
        have hCle : C.card ≤ Fintype.card α := Finset.card_le_univ C
        omega
      have hrank'_eq : ∀ w : β, G'.degree w = G.degree w.val ∧
          ∀ z : β, p'.rankMax w z = p.rankMax w.val z.val := by
        intro w
        have hno_C : ∀ x, G.Adj w.val x → x ∉ C := by
          intro x hwx hxC
          rcases Finset.mem_image.mp hxC with ⟨r, _, rfl⟩
          exact w.2 (hno_cross r w.val hwx.symm)
        have hdeg_eq : G'.degree w = G.degree w.val := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a ha; exact (SimpleGraph.mem_neighborFinset G _ _).mpr
              ((SimpleGraph.mem_neighborFinset G' _ _).mp ha)
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            have hwx := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
            exact ⟨⟨x, hno_C x hwx⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, rfl⟩
        refine ⟨hdeg_eq, fun z ↦ ?_⟩
        unfold TieProfile.rankMax
        by_cases hadj : G.Adj w.val z.val
        · rw [if_pos hadj, if_pos hadj]
          refine Finset.card_bij (fun (a : β) _ ↦ a.val) ?_ ?_ ?_
          · intro a ha
            have ⟨hm, ht⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G' _ _).mp hm), ht⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            have ⟨hm, ht⟩ := Finset.mem_filter.mp hx
            have hwx := (SimpleGraph.mem_neighborFinset _ _ _).mp hm
            exact ⟨⟨x, hno_C x hwx⟩, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwx, ht⟩, rfl⟩
        · rw [if_neg hadj, if_neg hadj, hdeg_eq]
      have hdeg' : ∀ w : β, G'.degree w ≤ 2 := fun w ↦ by
        rw [(hrank'_eq w).1]; exact hdeg w.val
      obtain ⟨μ', hacc', hnb'⟩ := ih (Fintype.card β) hcard_lt β rfl G' p' hdeg'
      -- Combine `τ` on `C` and `μ'` on `V \ C`.
      have hpre : ∀ x, x ∈ C → ∃ r : Fin L, f r = x := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, _, hr⟩; exact ⟨r, hr⟩
      let g : α → α := fun x ↦
        if hx : x ∈ C then f (τ.val (hpre x hx).choose) else (μ'.val ⟨x, hx⟩).val
      have hg_f : ∀ r : Fin L, g (f r) = f (τ.val r) := by
        intro r
        have hmem : f r ∈ C := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        dsimp [g]; rw [dif_pos hmem]
        have hch : (hpre (f r) hmem).choose = r := hinj (hpre (f r) hmem).choose_spec
        rw [hch]
      have hg_out : ∀ (x : α) (hx : x ∉ C), g x = (μ'.val ⟨x, hx⟩).val := fun x hx ↦ by
        dsimp [g]; rw [dif_neg hx]
      have hinv : Function.Involutive g := by
        intro x
        by_cases hx : x ∈ C
        · obtain ⟨r, rfl⟩ := hpre x hx
          rw [hg_f r, hg_f (τ.val r), τ.2]
        · rw [hg_out x hx, hg_out _ (μ'.val ⟨x, hx⟩).2]
          exact congrArg Subtype.val (μ'.2 ⟨x, hx⟩)
      let μ : Matching α := ⟨⟨g, g, hinv, hinv⟩, hinv⟩
      refine ⟨μ, fun x ↦ ?_, fun i j hb ↦ ?_⟩
      · by_cases hx : x ∈ C
        · obtain ⟨r, rfl⟩ := hpre x hx
          change g (f r) = f r ∨ G.Adj (f r) (g (f r))
          rw [hg_f r]
          rcases hτ_acc r with hfix | hadj
          · left; rw [hfix]
          · right; exact hadj
        · change g x = x ∨ G.Adj x (g x)
          rw [hg_out x hx]
          rcases hacc' ⟨x, hx⟩ with hfix | hadj
          · left; exact congrArg Subtype.val hfix
          · right; exact hadj
      · by_cases hi : i ∈ C
        · obtain ⟨r, rfl⟩ := hpre i hi
          have hj : j ∈ C := hno_cross r j hb.1
          obtain ⟨s, rfl⟩ := hpre j hj
          have hgi : μ.val (f r) = f (τ.val r) := hg_f r
          have hgj : μ.val (f s) = f (τ.val s) := hg_f s
          refine hτ_nb r s hb.1 (fun h ↦ hb.2.1 (by rw [hgi, h])) ?_ ?_
          · rw [← hgi]; exact hb.2.2.1
          · rw [← hgj]; exact hb.2.2.2
        · have hj : j ∉ C := fun hjC ↦ by
            obtain ⟨s, rfl⟩ := hpre j hjC
            exact hi (hno_cross s i hb.1.symm)
          have hgi : μ.val i = (μ'.val ⟨i, hi⟩).val := hg_out i hi
          have hgj : μ.val j = (μ'.val ⟨j, hj⟩).val := hg_out j hj
          refine hnb' ⟨i, hi⟩ ⟨j, hj⟩ ⟨hb.1, ?_, ?_, ?_⟩
          · intro h; exact hb.2.1 (by rw [hgi]; exact congrArg Subtype.val h)
          · change p'.rankMax ⟨i, hi⟩ ⟨j, hj⟩ + 2 ≤ p'.rankMax ⟨i, hi⟩ (μ'.val ⟨i, hi⟩)
            rw [(hrank'_eq ⟨i, hi⟩).2 ⟨j, hj⟩, (hrank'_eq ⟨i, hi⟩).2 (μ'.val ⟨i, hi⟩), ← hgi]
            exact hb.2.2.1
          · change p'.rankMax ⟨j, hj⟩ ⟨i, hi⟩ ≤ p'.rankMax ⟨j, hj⟩ (μ'.val ⟨j, hj⟩)
            rw [(hrank'_eq ⟨j, hj⟩).2 ⟨i, hi⟩, (hrank'_eq ⟨j, hj⟩).2 (μ'.val ⟨j, hj⟩), ← hgj]
            exact hb.2.2.2

/-- For `Δ = 2`, `strongDegreeThreshold .maxRank 2 = 2`. -/
theorem strongDegreeThreshold_maxRank_two :
    strongDegreeThreshold .maxRank 2 = 2 := by
  apply le_antisymm
  · refine strongDegreeThreshold_le .maxRank 2 (by omega) fun α _ _ G _ p hdeg ↦
      exists_strong2Stable_maxRank_of_deg_le_two (Fintype.card α) α rfl G p hdeg
  · have hK3 := strongCompleteThreshold_maxRank_of_ge_three (N := 3) (by omega)
    have hle := strongGraphThreshold_le_strongDegreeThreshold .maxRank
      (⊤ : SimpleGraph (Fin 3)) (Δ := 2) fun v ↦ by
        rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    unfold strongCompleteThreshold at hK3; omega

/-- **Theorem T4.3(b): Exact strong `k`-stability degree threshold under Convention (c) (`maxRank`):**
`strongDegreeThreshold .maxRank Δ = if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1`. -/
theorem strongDegreeThreshold_maxRank (Δ : ℕ) :
    strongDegreeThreshold .maxRank Δ =
      if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1 := by
  split_ifs with h1 h2
  · exact strongDegreeThreshold_le_one .maxRank h1
  · subst h2; exact strongDegreeThreshold_maxRank_two
  · exact strongDegreeThreshold_maxRank_of_ge_three (by omega)
end StrongDegree

/-! ### Part (2)(b): Exact Strong Complete-Graph Threshold for `dense` and `midRank`

For BOTH `c = .dense` and `c = .midRank`, and every `N ≥ 1`:
* `N ≤ 2`: `strongCompleteThreshold c N = 1`
* `N = 3`: `strongCompleteThreshold c 3 = 2`
* `N = 4`: `strongCompleteThreshold c 4 = 3`
* `N ≥ 5` odd: `strongCompleteThreshold c N = N - 1`
* `N ≥ 6` even: `strongCompleteThreshold c N = N - 2`
-/

section StrongCompleteDenseMid

/-- `y` is the unique strictly best neighbor of `x` on `K_N`. -/
private def IsStrictTop {N : ℕ} (p : TieProfile (⊤ : SimpleGraph (Fin N))) (x y : Fin N) : Prop :=
  x ≠ y ∧ ∀ z : Fin N, z ≠ x → z ≠ y → p.tier x y < p.tier x z

/-- `y` is the unique strictly worst neighbor of `x` on `K_N`. -/
private def IsStrictBottom {N : ℕ} (p : TieProfile (⊤ : SimpleGraph (Fin N))) (x y : Fin N) : Prop :=
  x ≠ y ∧ ∀ z : Fin N, z ≠ x → z ≠ y → p.tier x z < p.tier x y

private theorem isStrictTop_unique {N : ℕ} {p : TieProfile (⊤ : SimpleGraph (Fin N))}
    {x y₁ y₂ : Fin N} (h₁ : IsStrictTop p x y₁) (h₂ : IsStrictTop p x y₂) : y₁ = y₂ := by
  by_contra hne
  have h12 := h₁.2 y₂ h₂.1.symm (Ne.symm hne)
  have h21 := h₂.2 y₁ h₁.1.symm hne
  omega

private theorem isStrictBottom_unique {N : ℕ} {p : TieProfile (⊤ : SimpleGraph (Fin N))}
    {x y₁ y₂ : Fin N} (h₁ : IsStrictBottom p x y₁) (h₂ : IsStrictBottom p x y₂) : y₁ = y₂ := by
  by_contra hne
  have h12 := h₁.2 y₂ h₂.1.symm (Ne.symm hne)
  have h21 := h₂.2 y₁ h₁.1.symm hne
  omega

private theorem rank_lt_of_tier_lt {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (c : TieConvention)
    {i j w : α} (hij : G.Adj i j) (hiw : G.Adj i w) (hlt : p.tier i j < p.tier i w) :
    p.rank c i j < p.rank c i w := by
  have hle := (rank_add_scaleK_one_le_iff p c hij (Or.inr hiw)).mpr (Or.inr ⟨hiw, hlt⟩)
  cases c <;> dsimp [TieProfile.scaleK] at hle <;> omega

private theorem rankDense_le_card_pred {N : ℕ} (p : TieProfile (⊤ : SimpleGraph (Fin N)))
    (i j : Fin N) (hij : i ≠ j) : p.rankDense i j ≤ N - 1 := by
  have hlt := (rank_add_scaleK_one_le_iff p .dense ((SimpleGraph.top_adj _ _).mpr hij)
    (Or.inl rfl)).mpr (Or.inl rfl)
  have hself := p.rank_self_le_scale .dense i
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hself
  dsimp [TieProfile.rank, TieProfile.scaleK] at hlt hself
  omega

private theorem rankMid2_le_two_mul_pred {N : ℕ} (p : TieProfile (⊤ : SimpleGraph (Fin N)))
    (i j : Fin N) (hij : i ≠ j) : p.rankMid2 i j ≤ 2 * (N - 1) := by
  have hlt := (rank_add_scaleK_one_le_iff p .midRank ((SimpleGraph.top_adj _ _).mpr hij)
    (Or.inl rfl)).mpr (Or.inl rfl)
  have hself := p.rank_self_le_scale .midRank i
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hself
  dsimp [TieProfile.rank, TieProfile.scaleK] at hlt hself
  omega

/-- On `K_N`, if `p.tier i` is injective on `i`'s neighbors, then `rankDense i i = N`
and `rankMid2 i i = 2 * N`. -/
private theorem rank_self_of_strict_vertex {N : ℕ} (hN : 1 ≤ N)
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i : Fin N}
    (hinj : Set.InjOn (p.tier i) ((⊤ : SimpleGraph (Fin N)).neighborFinset i)) :
    p.rankDense i i = N ∧ p.rankMid2 i i = 2 * N := by
  have hdeg : (⊤ : SimpleGraph (Fin N)).degree i = N - 1 := by
    rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
  constructor
  · unfold TieProfile.rankDense
    rw [if_neg (SimpleGraph.loopless _ i), Finset.card_image_of_injOn hinj,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    omega
  · unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
    rw [if_neg (SimpleGraph.loopless _ i), if_neg (SimpleGraph.loopless _ i), hdeg]
    omega

/-- On `K_N`, if `p.tier i` is injective on `i`'s neighbors, then for any `j ≠ i`:
`rankDense i j = 1 + lt` and `rankMid2 i j = 2 * (1 + lt)`. -/
private theorem rank_adj_of_strict_vertex {N : ℕ}
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i j : Fin N} (hij : i ≠ j)
    (hinj : Set.InjOn (p.tier i) ((⊤ : SimpleGraph (Fin N)).neighborFinset i)) :
    p.rankDense i j = 1 + (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ p.tier i w < p.tier i j)).card ∧
    p.rankMid2 i j = 2 * (1 + (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ p.tier i w < p.tier i j)).card) := by
  have hadj : (⊤ : SimpleGraph (Fin N)).Adj i j := (SimpleGraph.top_adj _ _).mpr hij
  have hj_mem : j ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset i :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  have hlt_sub : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w < p.tier i j)) ⊆ (⊤ : SimpleGraph (Fin N)).neighborFinset i :=
    Finset.filter_subset _ _
  have hlt_inj : Set.InjOn (p.tier i) (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w < p.tier i j)) := hinj.mono hlt_sub
  have hle_eq : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i j)) =
      insert j (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ p.tier i w < p.tier i j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · intro ⟨hwm, hle⟩
      by_cases heq : p.tier i w = p.tier i j
      · left; exact hinj hwm hj_mem heq
      · right; exact ⟨hwm, by omega⟩
    · rintro (rfl | ⟨hwm, hlt⟩)
      · exact ⟨hj_mem, le_rfl⟩
      · exact ⟨hwm, le_of_lt hlt⟩
  have hj_not_lt : j ∉ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w < p.tier i j) := by
    simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
  constructor
  · unfold TieProfile.rankDense
    rw [if_pos hadj, Finset.card_image_of_injOn hlt_inj]
  · unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
    rw [if_pos hadj, if_pos hadj, hle_eq, Finset.card_insert_of_notMem hj_not_lt]; omega

/-- On `K_N`, if `rankDense i j = 1` and `rankDense i i = N`, then `j` is `i`'s unique top. -/
private theorem isStrictTop_of_rankDense_self_eq {N : ℕ}
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i j : Fin N} (hij : i ≠ j)
    (hrj : p.rankDense i j = 1) (hri : p.rankDense i i = N) :
    IsStrictTop p i j := by
  refine ⟨hij, fun z hzi hzj ↦ ?_⟩
  have himg_card : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).image (p.tier i)).card = N - 1 := by
    unfold TieProfile.rankDense at hri
    rw [if_neg (SimpleGraph.loopless _ i)] at hri
    omega
  have hnbr_card : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).card = N - 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree, Fintype.card_fin]
  have hinj : Set.InjOn (p.tier i) ((⊤ : SimpleGraph (Fin N)).neighborFinset i) :=
    Finset.injOn_of_card_image_eq (by rw [himg_card, hnbr_card])
  have hj_mem : j ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset i :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hij)
  have hz_mem : z ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset i :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hzi.symm)
  have hne_tier : p.tier i j ≠ p.tier i z := fun h ↦ hzj (hinj hj_mem hz_mem h).symm
  have hno_lt : ¬ p.tier i z < p.tier i j := by
    intro hlt
    unfold TieProfile.rankDense at hrj
    rw [if_pos ((SimpleGraph.top_adj _ _).mpr hij)] at hrj
    have hmem : p.tier i z ∈ (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ p.tier i w < p.tier i j)).image (p.tier i) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_mem, hlt⟩, rfl⟩
    have hpos : 0 < ((((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ p.tier i w < p.tier i j)).image (p.tier i)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  omega

/-- On `K_N`, if `rankMid2 i j = 2`, then `j` is `i`'s unique strictly best neighbor. -/
private theorem isStrictTop_of_rankMid2_eq_two {N : ℕ}
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i j : Fin N} (hij : i ≠ j)
    (hrj : p.rankMid2 i j = 2) : IsStrictTop p i j := by
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax at hrj
  rw [if_pos ((SimpleGraph.top_adj _ _).mpr hij), if_pos ((SimpleGraph.top_adj _ _).mpr hij)] at hrj
  have hj_le : j ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i j) :=
    Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.top_adj _ _).mpr hij), le_rfl⟩
  have hle_pos : 1 ≤ (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i j)).card :=
    Finset.card_pos.mpr ⟨j, hj_le⟩
  have hle_eq : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i j)).card = 1 := by omega
  refine ⟨hij, fun z hzi hzj ↦ ?_⟩
  by_contra hnot; push_neg at hnot
  have hz_le : z ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i j) :=
    Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.top_adj _ _).mpr hzi.symm), hnot⟩
  have hpair : ({j, z} : Finset (Fin N)) ⊆
      ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter (fun w ↦ p.tier i w ≤ p.tier i j) := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hj_le
    · rw [Finset.mem_singleton.mp hw']; exact hz_le
  have hc := Finset.card_le_card hpair
  rw [Finset.card_pair hzj.symm] at hc; omega

/-- Base cases `N = 1, 2` for ANY convention `c`: `strongCompleteThreshold c N = 1`. -/
theorem strongCompleteThreshold_le_two (c : TieConvention) {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 2) :
    strongCompleteThreshold c N = 1 := by
  apply le_antisymm
  · refine strongGraphThreshold_le c (⊤ : SimpleGraph (Fin N)) le_rfl fun p ↦ ?_
    by_cases h1 : N = 1
    · subst h1
      exact ⟨⟨Equiv.refl _, fun _ ↦ rfl⟩,
        emptyMatching_isStrongKStable c p (fun i ↦ by
          rw [SimpleGraph.complete_graph_degree, Fintype.card_fin])⟩
    · have h2 : N = 2 := by omega
      subst h2
      obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin ⟨1, rfl⟩
      exact ⟨μ, perfect_matching_isStrongKStable c p μ hfpf⟩
  · exact (strongGraphThreshold_spec c (⊤ : SimpleGraph (Fin N))).1

/-- Upper bound `strongCompleteThreshold c N ≤ N - 1` for `c ∈ {.dense, .midRank}` and `N ≥ 3`. -/
private theorem strongCompleteThreshold_dense_mid_le_pred
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank) {N : ℕ} (hN : 3 ≤ N) :
    strongCompleteThreshold c N ≤ N - 1 := by
  refine strongGraphThreshold_le c (⊤ : SimpleGraph (Fin N)) (by omega) fun p ↦ ?_
  rcases Nat.even_or_odd N with heven | hodd
  · obtain ⟨μ, hfpf⟩ := exists_perfect_matching_fin heven
    exact ⟨μ, perfect_matching_isStrongKStable c p μ hfpf⟩
  · have hmatched_no_block : ∀ (μ : Matching (Fin N)) (i j : Fin N),
        μ.val i ≠ i → ¬ p.IsStrongKBlockingPair c (N - 1) μ i j := by
      intro μ i j hmi ⟨hij, _, hi, _⟩
      have hij_ne : i ≠ j := (SimpleGraph.top_adj _ _).mp hij
      rcases hc with rfl | rfl
      · have hpos := p.rankDense_pos i j hij
        have hle := rankDense_le_card_pred p i (μ.val i) hmi.symm
        dsimp [TieProfile.rank, TieProfile.scaleK] at hi; omega
      · have hpos := p.rankMid2_pos i j hij
        have hle := rankMid2_le_two_mul_pred p i (μ.val i) hmi.symm
        dsimp [TieProfile.rank, TieProfile.scaleK] at hi; omega
    have hunmatched_top : ∀ (u j : Fin N), u ≠ j →
        p.rank c u j + TieProfile.scaleK c (N - 1) ≤ p.rank c u u →
        IsStrictTop p u j := by
      intro u j huj hgain
      have hadj : (⊤ : SimpleGraph (Fin N)).Adj u j := (SimpleGraph.top_adj _ _).mpr huj
      rcases hc with rfl | rfl
      · have hpos := p.rankDense_pos u j hadj
        have hself := p.rank_self_le_scale .dense u
        rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hself
        dsimp [TieProfile.rank, TieProfile.scaleK] at hgain hself
        exact isStrictTop_of_rankDense_self_eq p huj (by omega) (by omega)
      · have hpos := p.rankMid2_pos u j hadj
        have hself := p.rank_self_le_scale .midRank u
        rw [SimpleGraph.complete_graph_degree, Fintype.card_fin] at hself
        dsimp [TieProfile.rank, TieProfile.scaleK] at hgain hself
        exact isStrictTop_of_rankMid2_eq_two p huj (by omega)
    by_cases hnotop : ∃ u : Fin N, ∀ v : Fin N, ¬ IsStrictTop p u v
    · obtain ⟨u, hu⟩ := hnotop
      let S : Finset (Fin N) := Finset.univ.erase u
      have hSeven : Even S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
      obtain ⟨μ, hμ_in, hμ_out⟩ := exists_fpf_invol_on_even S hSeven
      refine ⟨μ, fun i ↦ by
        by_cases hiu : i = u
        · subst hiu; exact Or.inl (hμ_out i (Finset.notMem_erase _ _))
        · exact Or.inr ((SimpleGraph.top_adj _ _).mpr
            (hμ_in i (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩)).2.symm),
        fun i j hblk ↦ ?_⟩
      by_cases hiu : i = u
      · subst hiu
        have hne : i ≠ j := (SimpleGraph.top_adj _ _).mp hblk.1
        have hgain := hblk.2.2.1
        rw [hμ_out i (Finset.notMem_erase _ _)] at hgain
        exact hu j (hunmatched_top i j hne hgain)
      · exact hmatched_no_block μ i j
          (hμ_in i (Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩)).2 hblk
    · push_neg at hnotop
      let t : Fin N → Fin N := fun u ↦ (hnotop u).choose
      have ht_top : ∀ u, IsStrictTop p u (t u) := fun u ↦ (hnotop u).choose_spec
      have ht_ne : ∀ u, t u ≠ u := fun u ↦ (ht_top u).1.symm
      have hex_not_inv : ∃ u : Fin N, t (t u) ≠ u := by
        by_contra hall_inv; push_neg at hall_inv
        have hev : Even (Finset.univ : Finset (Fin N)).card :=
          even_card_of_fpf_invol Finset.univ t (fun x _ ↦ hall_inv x)
            (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ ht_ne x)
        rw [Finset.card_univ, Fintype.card_fin] at hev
        exact (Nat.not_even_iff_odd.mpr hodd) hev
      obtain ⟨u, hu_ninv⟩ := hex_not_inv
      set v := t u
      set w := t v
      have hvu : v ≠ u := ht_ne u
      have hwv : w ≠ v := ht_ne v
      have hwu : w ≠ u := hu_ninv
      let S : Finset (Fin N) := ((Finset.univ.erase u).erase v).erase w
      have hSeven : Even S.card := by
        have hv1 : v ∈ (Finset.univ : Finset (Fin N)).erase u :=
          Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩
        have hw1 : w ∈ ((Finset.univ : Finset (Fin N)).erase u).erase v :=
          Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩
        rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hv1,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        rcases hodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := exists_fpf_invol_on_even S hSeven
      have hu_notS : u ∉ S := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
      have hv_notS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hw_notS : w ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      let f : Equiv.Perm (Fin N) := Equiv.swap v w * μ'.val
      have hcomm : ∀ x, f x = if x = v then w else if x = w then v else μ'.val x := by
        intro x; change Equiv.swap v w (μ'.val x) = _
        by_cases hxv : x = v
        · subst hxv; rw [hμ'_out v hv_notS, if_pos rfl]; exact Equiv.swap_apply_left v w
        · rw [if_neg hxv]
          by_cases hxw : x = w
          · subst hxw; rw [hμ'_out w hw_notS, if_pos rfl]; exact Equiv.swap_apply_right v w
          · rw [if_neg hxw]
            have h1 : μ'.val x ≠ v := fun h ↦ hxv (by
              have := congrArg μ'.val h; rwa [μ'.2, hμ'_out v hv_notS] at this)
            have h2 : μ'.val x ≠ w := fun h ↦ hxw (by
              have := congrArg μ'.val h; rwa [μ'.2, hμ'_out w hw_notS] at this)
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hfinv : Function.Involutive f := by
        intro x; rw [hcomm x]
        by_cases hxv : x = v
        · subst hxv; rw [if_pos rfl, hcomm w, if_neg hwv, if_pos rfl]
        · rw [if_neg hxv]
          by_cases hxw : x = w
          · subst hxw; rw [if_pos rfl, hcomm v, if_pos rfl]
          · rw [if_neg hxw]
            have h1 : μ'.val x ≠ v := fun h ↦ hxv (by
              have := congrArg μ'.val h; rwa [μ'.2, hμ'_out v hv_notS] at this)
            have h2 : μ'.val x ≠ w := fun h ↦ hxw (by
              have := congrArg μ'.val h; rwa [μ'.2, hμ'_out w hw_notS] at this)
            rw [hcomm (μ'.val x), if_neg h1, if_neg h2, μ'.2 x]
      let μ : Matching (Fin N) := ⟨f, hfinv⟩
      have hμ_u : μ.val u = u := by
        change f u = u; rw [hcomm u, if_neg hvu.symm, if_neg hwu.symm, hμ'_out u hu_notS]
      have hμ_v : μ.val v = w := by change f v = w; rw [hcomm v, if_pos rfl]
      have hμ_w : μ.val w = v := by change f w = v; rw [hcomm w, if_neg hwv, if_pos rfl]
      refine ⟨μ, fun x ↦ ?_, fun i j hblk ↦ ?_⟩
      · by_cases hxu : x = u
        · subst hxu; exact Or.inl hμ_u
        · by_cases hxv : x = v
          · subst hxv; rw [hμ_v]; exact Or.inr ((SimpleGraph.top_adj _ _).mpr hwv.symm)
          · by_cases hxw : x = w
            · subst hxw; rw [hμ_w]; exact Or.inr ((SimpleGraph.top_adj _ _).mpr hwv)
            · have hxS : x ∈ S := Finset.mem_erase.mpr
                ⟨hxw, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩⟩⟩
              have hfx : μ.val x = μ'.val x := by
                change f x = μ'.val x; rw [hcomm x, if_neg hxv, if_neg hxw]
              rw [hfx]; exact Or.inr ((SimpleGraph.top_adj _ _).mpr (hμ'_in x hxS).2.symm)
      · by_cases hiu : i = u
        · subst hiu
          have hij_ne : i ≠ j := (SimpleGraph.top_adj _ _).mp hblk.1
          have hgain := hblk.2.2.1; rw [hμ_u] at hgain
          have hj_eq_v : j = v := isStrictTop_unique (hunmatched_top i j hij_ne hgain) (ht_top i)
          subst hj_eq_v
          have hv_acc := hblk.2.2.2; rw [hμ_v] at hv_acc
          have hlt := rank_lt_of_tier_lt p c ((SimpleGraph.top_adj _ _).mpr hwv.symm)
            ((SimpleGraph.top_adj _ _).mpr hvu) ((ht_top v).2 i hvu.symm hwu.symm)
          omega
        · have hmi : μ.val i ≠ i := by
            by_cases hiv : i = v
            · subst hiv; rw [hμ_v]; exact hwv
            · by_cases hiw : i = w
              · subst hiw; rw [hμ_w]; exact hwv.symm
              · have hiS : i ∈ S := Finset.mem_erase.mpr
                  ⟨hiw, Finset.mem_erase.mpr ⟨hiv, Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩⟩⟩
                change f i ≠ i; rw [hcomm i, if_neg hiv, if_neg hiw]
                exact (hμ'_in i hiS).2
          exact hmatched_no_block μ i j hmi hblk

/-- Strict profile `core3_pairs_strict` on `K_N` (`N ≥ 3` odd):
`{0, 1, 2}` form a cyclic top-2 (`0: 1 > 2 > ...`, `1: 2 > 0 > ...`, `2: 0 > 1 > ...`),
and `(3, 4), (5, 6), ..., (N-2, N-1)` are mutual `#1` pairs. -/
private def oddStrictCoreProfile (N : ℕ) : TieProfile (⊤ : SimpleGraph (Fin N)) where
  tier i j :=
    if i.val = 0 then
      if j.val = 1 then 0 else if j.val = 2 then 1 else j.val
    else if i.val = 1 then
      if j.val = 2 then 0 else if j.val = 0 then 1 else j.val
    else if i.val = 2 then
      if j.val = 0 then 0 else if j.val = 1 then 1 else j.val
    else
      let mate := if i.val % 2 = 1 then i.val + 1 else i.val - 1
      if j.val = mate then 0 else j.val + 1

private theorem oddStrictCoreProfile_inj {N : ℕ} (i : Fin N) :
    Set.InjOn ((oddStrictCoreProfile N).tier i)
      ((⊤ : SimpleGraph (Fin N)).neighborFinset i) := by
  intro a ha b hb heq
  have hai : a.val ≠ i.val := fun h ↦
    ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)) (Fin.ext h.symm)
  have hbi : b.val ≠ i.val := fun h ↦
    ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)) (Fin.ext h.symm)
  dsimp [oddStrictCoreProfile] at heq
  apply Fin.ext
  split_ifs at heq <;> omega

/-- For odd `N ≥ 3` and `c ∈ {.dense, .midRank}`, `strongCompleteThreshold c N = N - 1`. -/
private theorem strongCompleteThreshold_dense_mid_odd
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank) {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) :
    strongCompleteThreshold c N = N - 1 := by
  apply le_antisymm (strongCompleteThreshold_dense_mid_le_pred hc hN)
  by_contra hlt; push_neg at hlt
  have hspec := strongGraphThreshold_spec c (⊤ : SimpleGraph (Fin N))
  have hbound : IsStrongGraphBound c (⊤ : SimpleGraph (Fin N)) (N - 2) := by
    intro p'
    obtain ⟨μ, hμ⟩ := hspec.2 p'
    refine ⟨μ, hμ.1, fun i j hb ↦ hμ.2 i j ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩⟩
    have hle_sc : TieProfile.scaleK c (strongGraphThreshold c (⊤ : SimpleGraph (Fin N))) ≤
        TieProfile.scaleK c (N - 2) := by
      unfold strongCompleteThreshold at hlt
      cases c <;> dsimp [TieProfile.scaleK] <;> omega
    have hgain := hb.2.2.1
    omega
  obtain ⟨μ, _, hnb⟩ := hbound (oddStrictCoreProfile N)
  -- Since `N` is odd, some vertex `u` is fixed by `μ`.
  have hex_fix : ∃ u : Fin N, μ.val u = u := by
    by_contra hnf; push_neg at hnf
    have hev : Even (Finset.univ : Finset (Fin N)).card :=
      even_card_of_fpf_invol Finset.univ μ.val (fun x _ ↦ μ.2 x)
        (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hnf x)
    rw [Finset.card_univ, Fintype.card_fin] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  obtain ⟨u, hu⟩ := hex_fix
  have hrank_self : ∀ x : Fin N,
      (oddStrictCoreProfile N).rank c x x = TieProfile.scaleK c N := by
    intro x
    have hs := rank_self_of_strict_vertex (by omega) (oddStrictCoreProfile N)
      (oddStrictCoreProfile_inj x)
    rcases hc with rfl | rfl
    · exact hs.1
    · exact hs.2
  have hrank_tier0 : ∀ (x y : Fin N), x ≠ y → (oddStrictCoreProfile N).tier x y = 0 →
      (oddStrictCoreProfile N).rank c x y = TieProfile.scaleK c 1 := by
    intro x y hxy ht0
    have hlt0 : (((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
        (fun w ↦ (oddStrictCoreProfile N).tier x w < (oddStrictCoreProfile N).tier x y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _; rw [ht0]; exact Nat.not_lt_zero _
    have hr := rank_adj_of_strict_vertex (oddStrictCoreProfile N) hxy (oddStrictCoreProfile_inj x)
    rcases hc with rfl | rfl
    · dsimp [TieProfile.rank, TieProfile.scaleK]; omega
    · dsimp [TieProfile.rank, TieProfile.scaleK]; omega
  have hrank_tier1 : ∀ (x y : Fin N), x ≠ y → (oddStrictCoreProfile N).tier x y = 1 →
      (oddStrictCoreProfile N).rank c x y ≤ TieProfile.scaleK c 2 := by
    intro x y hxy ht1
    -- At most 1 neighbor has tier < 1 (i.e. tier = 0), since tier is injective on neighbors.
    have hlt_le1 : (((⊤ : SimpleGraph (Fin N)).neighborFinset x).filter
        (fun w ↦ (oddStrictCoreProfile N).tier x w < (oddStrictCoreProfile N).tier x y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ⟨ham, hat⟩ := Finset.mem_filter.mp ha
      have ⟨hbm, hbt⟩ := Finset.mem_filter.mp hb
      exact oddStrictCoreProfile_inj x ham hbm (by omega)
    have hr := rank_adj_of_strict_vertex (oddStrictCoreProfile N) hxy (oddStrictCoreProfile_inj x)
    rcases hc with rfl | rfl
    · dsimp [TieProfile.rank, TieProfile.scaleK]; omega
    · dsimp [TieProfile.rank, TieProfile.scaleK]; omega
  have hrank_min_tier0 : ∀ (x y z : Fin N), x ≠ y → (oddStrictCoreProfile N).tier x y = 0 →
      (oddStrictCoreProfile N).rank c x y ≤ (oddStrictCoreProfile N).rank c x z := by
    intro x y z hxy ht0
    by_cases hxz : x = z
    · subst hxz
      rw [hrank_tier0 x y hxy ht0, hrank_self x]
      cases c <;> dsimp [TieProfile.scaleK] <;> omega
    · exact rank_le_of_tier_le (oddStrictCoreProfile N) c
        ((SimpleGraph.top_adj _ _).mpr hxz) ((SimpleGraph.top_adj _ _).mpr hxy) (by rw [ht0]; omega)
  by_cases hu3 : 3 ≤ u.val
  · -- `u` is a pair vertex `≥ 3`; its mate `m` is `u`'s and `m`'s unique tier-0 choice.
    have hm_lt : (if u.val % 2 = 1 then u.val + 1 else u.val - 1) < N := by
      rcases hodd with ⟨r, rfl⟩
      split_ifs <;> omega
    let m : Fin N := ⟨if u.val % 2 = 1 then u.val + 1 else u.val - 1, hm_lt⟩
    have hum : u ≠ m := by intro h; have := congrArg Fin.val h; dsimp [m] at this; split_ifs at this <;> omega
    have htu : (oddStrictCoreProfile N).tier u m = 0 := by
      unfold oddStrictCoreProfile; dsimp only
      have : m.val = if u.val % 2 = 1 then u.val + 1 else u.val - 1 := rfl
      rw [this]; split_ifs <;> omega
    have htm : (oddStrictCoreProfile N).tier m u = 0 := by
      have hm_eq : m.val = if u.val % 2 = 1 then u.val + 1 else u.val - 1 := rfl
      have hge3 : 3 ≤ m.val := by rw [hm_eq]; split_ifs <;> omega
      have hmate : (if m.val % 2 = 1 then m.val + 1 else m.val - 1) = u.val := by
        rw [hm_eq]; split_ifs <;> omega
      change (if m.val = 0 then _ else if m.val = 1 then _ else if m.val = 2 then _
        else if u.val = (if m.val % 2 = 1 then m.val + 1 else m.val - 1) then 0 else u.val + 1) = 0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hmate.symm]
    refine hnb u m ⟨(SimpleGraph.top_adj _ _).mpr hum, by rw [hu]; exact hum, ?_,
      hrank_min_tier0 m u (μ.val m) hum.symm htm⟩
    rw [hu, hrank_self u, hrank_tier0 u m hum htu]
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  · -- `u ∈ {0, 1, 2}`: let `a = (u + 1) mod 3`, `b = (u + 2) mod 3`.
    let v0 : Fin N := ⟨0, by omega⟩
    let v1 : Fin N := ⟨1, by omega⟩
    let v2 : Fin N := ⟨2, by omega⟩
    have hcore : ∀ (x y z : Fin N),
        x ≠ y → x ≠ z → y ≠ z →
        (oddStrictCoreProfile N).tier x y = 0 →
        (oddStrictCoreProfile N).tier x z = 1 →
        (oddStrictCoreProfile N).tier y z = 0 →
        (oddStrictCoreProfile N).tier y x = 1 →
        (oddStrictCoreProfile N).tier z x = 0 →
        (oddStrictCoreProfile N).tier z y = 1 →
        μ.val x = x → False := by
      intro x y z hxy hxz hyz htxy htxz htyz htyx htzx htzy hμx
      -- Step 1: if `μ y ≠ z`, then `rank y x ≤ rank y (μ y)` (since `z` is the only neighbor at tier 0),
      -- so `(x, y)` blocks!
      by_cases hμyz : μ.val y = z
      · -- Then `μ z = y`, so `(x, z)` blocks!
        have hμzy : μ.val z = y := by rw [← hμyz, μ.2]
        refine hnb x z ⟨(SimpleGraph.top_adj _ _).mpr hxz, by rw [hμx]; exact hxz, ?_,
          hrank_min_tier0 z x (μ.val z) hxz.symm htzx⟩
        rw [hμx, hrank_self x]
        have hle := hrank_tier1 x z hxz htxz
        cases c <;> dsimp [TieProfile.scaleK] at hle ⊢ <;> omega
      · refine hnb x y ⟨(SimpleGraph.top_adj _ _).mpr hxy, by rw [hμx]; exact hxy, ?_, ?_⟩
        · rw [hμx, hrank_self x, hrank_tier0 x y hxy htxy]
          cases c <;> dsimp [TieProfile.scaleK] <;> omega
        · by_cases hμyy : μ.val y = y
          · rw [hμyy, hrank_self y]
            have hle := hrank_tier1 y x hxy.symm htyx
            cases c <;> dsimp [TieProfile.scaleK] at hle ⊢ <;> omega
          · refine rank_le_of_tier_le (oddStrictCoreProfile N) c
              ((SimpleGraph.top_adj _ _).mpr (Ne.symm hμyy))
              ((SimpleGraph.top_adj _ _).mpr hxy.symm) ?_
            have hne0 : (oddStrictCoreProfile N).tier y (μ.val y) ≠ 0 := by
              intro ht0
              have hz_mem : z ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset y :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hyz)
              have hm_mem : μ.val y ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset y :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr (Ne.symm hμyy))
              exact hμyz (oddStrictCoreProfile_inj y hm_mem hz_mem (by omega))
            omega
    have hu_cases : u = v0 ∨ u = v1 ∨ u = v2 := by
      have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
      rcases this with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have h01 : v0 ≠ v1 := Fin.ne_of_val_ne (by dsimp [v0, v1]; omega)
    have h02 : v0 ≠ v2 := Fin.ne_of_val_ne (by dsimp [v0, v2]; omega)
    have h12 : v1 ≠ v2 := Fin.ne_of_val_ne (by dsimp [v1, v2]; omega)
    rcases hu_cases with h | h | h
    · rw [h] at hu
      exact hcore v0 v1 v2 h01 h02 h12
        (by simp [oddStrictCoreProfile, v0, v1]) (by simp [oddStrictCoreProfile, v0, v2])
        (by simp [oddStrictCoreProfile, v1, v2]) (by simp [oddStrictCoreProfile, v1, v0])
        (by simp [oddStrictCoreProfile, v2, v0]) (by simp [oddStrictCoreProfile, v2, v1]) hu
    · rw [h] at hu
      exact hcore v1 v2 v0 h12 h01.symm h02.symm
        (by simp [oddStrictCoreProfile, v1, v2]) (by simp [oddStrictCoreProfile, v1, v0])
        (by simp [oddStrictCoreProfile, v2, v0]) (by simp [oddStrictCoreProfile, v2, v1])
        (by simp [oddStrictCoreProfile, v0, v1]) (by simp [oddStrictCoreProfile, v0, v2]) hu
    · rw [h] at hu
      exact hcore v2 v0 v1 h02.symm h12.symm h01
        (by simp [oddStrictCoreProfile, v2, v0]) (by simp [oddStrictCoreProfile, v2, v1])
        (by simp [oddStrictCoreProfile, v0, v1]) (by simp [oddStrictCoreProfile, v0, v2])
        (by simp [oddStrictCoreProfile, v1, v2]) (by simp [oddStrictCoreProfile, v1, v0]) hu


/-- Hub + 3-cycle profile on `K_4`: vertex `0` ties `{1, 2, 3}` at tier 0;
`1: 0 > 2 > 3`, `2: 0 > 3 > 1`, `3: 0 > 1 > 2`. -/
private def hubTournament4 : TieProfile (⊤ : SimpleGraph (Fin 4)) where
  tier i j :=
    if i.val = 0 then 0
    else if i.val = 1 then
      if j.val = 0 then 0 else if j.val = 2 then 1 else 2
    else if i.val = 2 then
      if j.val = 0 then 0 else if j.val = 3 then 1 else 2
    else
      if j.val = 0 then 0 else if j.val = 1 then 1 else 2

/-- For `N = 4` and `c ∈ {.dense, .midRank}`, `strongCompleteThreshold c 4 = 3`. -/
private theorem strongCompleteThreshold_dense_mid_four
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank) :
    strongCompleteThreshold c 4 = 3 := by
  apply le_antisymm (strongCompleteThreshold_dense_mid_le_pred hc (N := 4) (by omega))
  by_contra hlt; push_neg at hlt
  have hspec := strongGraphThreshold_spec c (⊤ : SimpleGraph (Fin 4))
  have hbound : IsStrongGraphBound c (⊤ : SimpleGraph (Fin 4)) 2 := by
    intro p'
    obtain ⟨μ, hμ⟩ := hspec.2 p'
    refine ⟨μ, hμ.1, fun i j hb ↦ hμ.2 i j ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩⟩
    have hle_sc : TieProfile.scaleK c (strongGraphThreshold c (⊤ : SimpleGraph (Fin 4))) ≤
        TieProfile.scaleK c 2 := by
      unfold strongCompleteThreshold at hlt
      cases c <;> dsimp [TieProfile.scaleK] <;> omega
    have hgain := hb.2.2.1
    omega
  obtain ⟨μ, _, hnb⟩ := hbound hubTournament4
  have h0_min : ∀ (x z : Fin 4), x ≠ 0 →
      hubTournament4.rank c 0 x ≤ hubTournament4.rank c 0 z := by
    intro x z hx0
    by_cases hz0 : z = 0
    · subst hz0
      have h := (rank_add_scaleK_one_le_iff hubTournament4 c
        ((SimpleGraph.top_adj _ _).mpr hx0.symm) (Or.inl rfl)).mpr (Or.inl rfl)
      cases c <;> dsimp [TieProfile.scaleK] at h <;> omega
    · exact rank_le_of_tier_le hubTournament4 c
        ((SimpleGraph.top_adj _ _).mpr (Ne.symm hz0))
        ((SimpleGraph.top_adj _ _).mpr hx0.symm) (by simp [hubTournament4])
  have hinj_pos : ∀ i : Fin 4, i ≠ 0 →
      Set.InjOn (hubTournament4.tier i) ((⊤ : SimpleGraph (Fin 4)).neighborFinset i) := by
    intro i hi0 a ha b hb heq
    have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hai : a.val ≠ i.val := fun h ↦
      ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)) (Fin.ext h.symm)
    have hbi : b.val ≠ i.val := fun h ↦
      ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)) (Fin.ext h.symm)
    dsimp [hubTournament4] at heq
    apply Fin.ext
    split_ifs at heq <;> omega
  have hself_pos : ∀ i : Fin 4, i ≠ 0 →
      hubTournament4.rank c i i = TieProfile.scaleK c 4 := by
    intro i hi0
    have hs := rank_self_of_strict_vertex (by omega) hubTournament4 (hinj_pos i hi0)
    rcases hc with rfl | rfl <;> [exact hs.1; exact hs.2]
  have htop_0 : ∀ i : Fin 4, i ≠ 0 →
      hubTournament4.rank c i 0 = TieProfile.scaleK c 1 := by
    intro i hi0
    have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have ht0 : hubTournament4.tier i 0 = 0 := by
      dsimp [hubTournament4]; split_ifs <;> omega
    have hlt0 : (((⊤ : SimpleGraph (Fin 4)).neighborFinset i).filter
        (fun w ↦ hubTournament4.tier i w < hubTournament4.tier i 0)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _; rw [ht0]; exact Nat.not_lt_zero _
    have hr := rank_adj_of_strict_vertex hubTournament4 hi0 (hinj_pos i hi0)
    rcases hc with rfl | rfl <;> (dsimp [TieProfile.rank, TieProfile.scaleK]; omega)
  have hbot : ∀ (i w : Fin 4), i ≠ 0 → i ≠ w → hubTournament4.tier i w = 2 →
      hubTournament4.rank c i w = TieProfile.scaleK c 3 := by
    intro i w hi0 hiw htw
    have hlt2 : (((⊤ : SimpleGraph (Fin 4)).neighborFinset i).filter
        (fun z ↦ hubTournament4.tier i z < hubTournament4.tier i w)).card = 2 := by
      have hsub : (((⊤ : SimpleGraph (Fin 4)).neighborFinset i).filter
          (fun z ↦ hubTournament4.tier i z < hubTournament4.tier i w)) =
          ((⊤ : SimpleGraph (Fin 4)).neighborFinset i).erase w := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
          SimpleGraph.top_adj]
        constructor
        · intro ⟨hiz, hltz⟩; exact ⟨fun h ↦ by subst h; omega, hiz⟩
        · intro ⟨hzw, hiz⟩
          refine ⟨hiz, ?_⟩
          have hne : hubTournament4.tier i z ≠ hubTournament4.tier i w := fun h ↦
            hzw (hinj_pos i hi0 ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hiz))
              ((SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hiw)) h)
          have hle2 : hubTournament4.tier i z ≤ 2 := by
            dsimp [hubTournament4]; split_ifs <;> omega
          omega
      rw [hsub, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.top_adj _ _).mpr hiw)), SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.complete_graph_degree, Fintype.card_fin]
    have hr := rank_adj_of_strict_vertex hubTournament4 hiw (hinj_pos i hi0)
    rcases hc with rfl | rfl <;> (dsimp [TieProfile.rank, TieProfile.scaleK]; omega)
  have hno_unmatched : ∀ x : Fin 4, x ≠ 0 → μ.val x ≠ x := by
    intro x hx0 hfix
    refine hnb x 0 ⟨(SimpleGraph.top_adj _ _).mpr hx0, by rw [hfix]; exact hx0, ?_,
      h0_min x (μ.val 0) hx0⟩
    rw [hfix, hself_pos x hx0, htop_0 x hx0]
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  have hno_bot : ∀ (x w : Fin 4), x ≠ 0 → x ≠ w → hubTournament4.tier x w = 2 →
      μ.val x ≠ w := by
    intro x w hx0 hxw htw hμx
    have hw0 : w ≠ 0 := by
      intro h; subst h; have hx0' : x.val ≠ 0 := fun hh ↦ hx0 (Fin.ext hh)
      dsimp [hubTournament4] at htw
      rw [if_neg hx0'] at htw; split_ifs at htw
    refine hnb x 0 ⟨(SimpleGraph.top_adj _ _).mpr hx0, by rw [hμx]; exact hw0, ?_,
      h0_min x (μ.val 0) hx0⟩
    rw [hμx, hbot x w hx0 hxw htw, htop_0 x hx0]
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x; have hx := x.isLt
    have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    rcases this with h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; exact Fin.ext h
  rcases hfin4 (μ.val 0) with h0 | h1 | h2 | h3
  · have hμ1 : μ.val 1 ≠ 0 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, h0] at this; exact absurd this (by decide)
    have h11 := hno_unmatched 1 (by decide)
    have h13 := hno_bot 1 3 (by decide) (by decide) (by decide)
    have h21 := hno_bot 2 1 (by decide) (by decide) (by decide)
    rcases hfin4 (μ.val 1) with h | h | h | h
    · exact hμ1 h
    · exact h11 h
    · exact h21 (by rw [← h, μ.2])
    · exact h13 h
  · have h30 : μ.val 3 ≠ 0 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, h1] at this; exact absurd this (by decide)
    have h31 : μ.val 3 ≠ 1 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, ← h1, μ.2] at this; exact absurd this (by decide)
    have h32 := hno_bot 3 2 (by decide) (by decide) (by decide)
    have h33 := hno_unmatched 3 (by decide)
    rcases hfin4 (μ.val 3) with h | h | h | h
    · exact h30 h
    · exact h31 h
    · exact h32 h
    · exact h33 h
  · have h10 : μ.val 1 ≠ 0 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, h2] at this; exact absurd this (by decide)
    have h12 : μ.val 1 ≠ 2 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, ← h2, μ.2] at this; exact absurd this (by decide)
    have h13 := hno_bot 1 3 (by decide) (by decide) (by decide)
    have h11 := hno_unmatched 1 (by decide)
    rcases hfin4 (μ.val 1) with h | h | h | h
    · exact h10 h
    · exact h11 h
    · exact h12 h
    · exact h13 h
  · have h20 : μ.val 2 ≠ 0 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, h3] at this; exact absurd this (by decide)
    have h23 : μ.val 2 ≠ 3 := fun h ↦ by have := congrArg μ.val h; rw [μ.2, ← h3, μ.2] at this; exact absurd this (by decide)
    have h21 := hno_bot 2 1 (by decide) (by decide) (by decide)
    have h22 := hno_unmatched 2 (by decide)
    rcases hfin4 (μ.val 2) with h | h | h | h
    · exact h20 h
    · exact h21 h
    · exact h22 h
    · exact h23 h

/-- Hub + 3-cycle + mutual-pair profile on `K_N` (`N ≥ 6` even):
* `0`: ties `{1, 2, 3}` at tier 0, all `{4, ..., N-1}` at tier 1.
* `1`: `0 > 2 > {4..N-1} > 3` (`3` at tier `N`, rank `N - 1`).
* `2`: `0 > 3 > {4..N-1} > 1` (`1` at tier `N`, rank `N - 1`).
* `3`: `0 > 1 > {4..N-1} > 2` (`2` at tier `N`, rank `N - 1`).
* `i ≥ 4`: `mate` at tier `0`, other `j ≥ 4` at tier `j.val`, and `0, 1, 2, 3` at `N, N+1, N+2, N+3`. -/
private def hubCore4PairsProfile (N : ℕ) : TieProfile (⊤ : SimpleGraph (Fin N)) where
  tier i j :=
    if i.val = 0 then
      if j.val ≤ 3 then 0 else 1
    else if i.val = 1 then
      if j.val = 0 then 0 else if j.val = 2 then 1 else if j.val = 3 then N else j.val
    else if i.val = 2 then
      if j.val = 0 then 0 else if j.val = 3 then 1 else if j.val = 1 then N else j.val
    else if i.val = 3 then
      if j.val = 0 then 0 else if j.val = 1 then 1 else if j.val = 2 then N else j.val
    else
      let mate := if i.val % 2 = 0 then i.val + 1 else i.val - 1
      if j.val = mate then 0
      else if 4 ≤ j.val then j.val
      else N + j.val

private theorem hubCore4PairsProfile_inj {N : ℕ} (hN : 6 ≤ N) {i : Fin N} (hi0 : i.val ≠ 0) :
    Set.InjOn ((hubCore4PairsProfile N).tier i)
      ((⊤ : SimpleGraph (Fin N)).neighborFinset i) := by
  intro a ha b hb heq
  have hai : a.val ≠ i.val := fun h ↦
    ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)) (Fin.ext h.symm)
  have hbi : b.val ≠ i.val := fun h ↦
    ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)) (Fin.ext h.symm)
  dsimp only [hubCore4PairsProfile] at heq
  rw [if_neg hi0] at heq
  apply Fin.ext
  by_cases hi1 : i.val = 1
  · rw [if_pos hi1] at heq; split_ifs at heq <;> omega
  · rw [if_neg hi1] at heq
    by_cases hi2 : i.val = 2
    · rw [if_pos hi2] at heq; split_ifs at heq <;> omega
    · rw [if_neg hi2] at heq
      by_cases hi3 : i.val = 3
      · rw [if_pos hi3] at heq; split_ifs at heq <;> omega
      · rw [if_neg hi3] at heq; split_ifs at heq <;> omega

/-- Lower bound `N - 2 ≤ strongCompleteThreshold c N` for even `N ≥ 6` and `c ∈ {.dense, .midRank}`. -/
private theorem strongCompleteThreshold_dense_mid_even_ge
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank) {N : ℕ} (hN : 6 ≤ N) (heven : Even N) :
    N - 2 ≤ strongCompleteThreshold c N := by
  by_contra hlt; push_neg at hlt
  have hspec := strongGraphThreshold_spec c (⊤ : SimpleGraph (Fin N))
  have hbound : IsStrongGraphBound c (⊤ : SimpleGraph (Fin N)) (N - 3) := by
    intro p'
    obtain ⟨μ, hμ⟩ := hspec.2 p'
    refine ⟨μ, hμ.1, fun i j hb ↦ hμ.2 i j ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩⟩
    have hle_sc : TieProfile.scaleK c (strongGraphThreshold c (⊤ : SimpleGraph (Fin N))) ≤
        TieProfile.scaleK c (N - 3) := by
      unfold strongCompleteThreshold at hlt
      cases c <;> dsimp [TieProfile.scaleK] <;> omega
    have hgain := hb.2.2.1
    omega
  obtain ⟨μ, _, hnb⟩ := hbound (hubCore4PairsProfile N)
  let v0 : Fin N := ⟨0, by omega⟩
  let v1 : Fin N := ⟨1, by omega⟩
  let v2 : Fin N := ⟨2, by omega⟩
  let v3 : Fin N := ⟨3, by omega⟩
  have h0_min : ∀ (x z : Fin N), x ≠ v0 → x.val ≤ 3 →
      (hubCore4PairsProfile N).rank c v0 x ≤ (hubCore4PairsProfile N).rank c v0 z := by
    intro x z hx0 hx3
    by_cases hz0 : z = v0
    · subst hz0
      have h := (rank_add_scaleK_one_le_iff (hubCore4PairsProfile N) c
        ((SimpleGraph.top_adj _ _).mpr hx0.symm) (Or.inl rfl)).mpr (Or.inl rfl)
      cases c <;> dsimp [TieProfile.scaleK] at h <;> omega
    · refine rank_le_of_tier_le (hubCore4PairsProfile N) c
        ((SimpleGraph.top_adj _ _).mpr (Ne.symm hz0))
        ((SimpleGraph.top_adj _ _).mpr hx0.symm) ?_
      have htx : (hubCore4PairsProfile N).tier v0 x = 0 := by
        simp only [hubCore4PairsProfile, v0, if_true, if_pos hx3]
      rw [htx]; exact Nat.zero_le _
  have hself_pos : ∀ i : Fin N, i.val ≠ 0 →
      (hubCore4PairsProfile N).rank c i i = TieProfile.scaleK c N := by
    intro i hi0
    have hs := rank_self_of_strict_vertex (by omega) (hubCore4PairsProfile N)
      (hubCore4PairsProfile_inj hN hi0)
    rcases hc with rfl | rfl <;> [exact hs.1; exact hs.2]
  have htier0_rank : ∀ (i j : Fin N), i.val ≠ 0 → i ≠ j →
      (hubCore4PairsProfile N).tier i j = 0 →
      (hubCore4PairsProfile N).rank c i j = TieProfile.scaleK c 1 := by
    intro i j hi0 hij ht0
    have hlt0 : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun w ↦ (hubCore4PairsProfile N).tier i w < (hubCore4PairsProfile N).tier i j)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _; rw [ht0]; exact Nat.not_lt_zero _
    have hr := rank_adj_of_strict_vertex (hubCore4PairsProfile N) hij
      (hubCore4PairsProfile_inj hN hi0)
    rcases hc with rfl | rfl <;> (dsimp [TieProfile.rank, TieProfile.scaleK]; omega)
  have htier0_min : ∀ (i j z : Fin N), i.val ≠ 0 → i ≠ j →
      (hubCore4PairsProfile N).tier i j = 0 →
      (hubCore4PairsProfile N).rank c i j ≤ (hubCore4PairsProfile N).rank c i z := by
    intro i j z hi0 hij ht0
    by_cases hiz : i = z
    · subst hiz
      rw [htier0_rank i j hi0 hij ht0, hself_pos i hi0]
      cases c <;> dsimp [TieProfile.scaleK] <;> omega
    · exact rank_le_of_tier_le (hubCore4PairsProfile N) c
        ((SimpleGraph.top_adj _ _).mpr hiz) ((SimpleGraph.top_adj _ _).mpr hij) (by rw [ht0]; omega)
  have hbot_rank : ∀ (i w : Fin N), i.val ≠ 0 → i ≠ w →
      (∀ z : Fin N, z ≠ i → z ≠ w → (hubCore4PairsProfile N).tier i z < (hubCore4PairsProfile N).tier i w) →
      (hubCore4PairsProfile N).rank c i w = TieProfile.scaleK c (N - 1) := by
    intro i w hi0 hiw hmax
    have hsub : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun z ↦ (hubCore4PairsProfile N).tier i z < (hubCore4PairsProfile N).tier i w)) =
        ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase w := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        SimpleGraph.top_adj]
      constructor
      · intro ⟨hiz, hltz⟩; exact ⟨fun h ↦ by subst h; omega, hiz⟩
      · intro ⟨hzw, hiz⟩; exact ⟨hiz, hmax z hiz.symm hzw⟩
    have hcard : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
        (fun z ↦ (hubCore4PairsProfile N).tier i z < (hubCore4PairsProfile N).tier i w)).card = N - 2 := by
      rw [hsub, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.top_adj _ _).mpr hiw)), SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.complete_graph_degree, Fintype.card_fin]; omega
    have hr := rank_adj_of_strict_vertex (hubCore4PairsProfile N) hiw (hubCore4PairsProfile_inj hN hi0)
    rcases hc with rfl | rfl <;> (dsimp [TieProfile.rank, TieProfile.scaleK]; omega)
  -- Helper: evaluate tier for `v ≥ 4`.
  have htier_pair : ∀ (v z : Fin N), 4 ≤ v.val →
      (hubCore4PairsProfile N).tier v z =
        if z.val = (if v.val % 2 = 0 then v.val + 1 else v.val - 1) then 0
        else if 4 ≤ z.val then z.val else N + z.val := by
    intro v z hv4
    dsimp only [hubCore4PairsProfile]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hpair_no_23 : ∀ v : Fin N, 4 ≤ v.val → μ.val v ≠ v2 ∧ μ.val v ≠ v3 := by
    intro v hv4
    have hm_lt : (if v.val % 2 = 0 then v.val + 1 else v.val - 1) < N := by
      rcases heven with ⟨r, rfl⟩; split_ifs <;> omega
    let m : Fin N := ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, hm_lt⟩
    have hmv : m.val = if v.val % 2 = 0 then v.val + 1 else v.val - 1 := rfl
    have hvm : v ≠ m := by intro h; have := congrArg Fin.val h; rw [hmv] at this; split_ifs at this <;> omega
    have hm4 : 4 ≤ m.val := by rw [hmv]; split_ifs <;> omega
    have htv : (hubCore4PairsProfile N).tier v m = 0 := by
      rw [htier_pair v m hv4, if_pos hmv]
    have htm : (hubCore4PairsProfile N).tier m v = 0 := by
      have hmate : v.val = if m.val % 2 = 0 then m.val + 1 else m.val - 1 := by
        rw [hmv]; split_ifs <;> omega
      rw [htier_pair m v hm4, if_pos hmate]
    have htv2 : (hubCore4PairsProfile N).tier v v2 = N + 2 := by
      rw [htier_pair v v2 hv4]
      have h2m : v2.val ≠ (if v.val % 2 = 0 then v.val + 1 else v.val - 1) := by
        dsimp [v2]; split_ifs <;> omega
      rw [if_neg h2m, if_neg (by dsimp [v2]; omega)]
    have htv3 : (hubCore4PairsProfile N).tier v v3 = N + 3 := by
      rw [htier_pair v v3 hv4]
      have h3m : v3.val ≠ (if v.val % 2 = 0 then v.val + 1 else v.val - 1) := by
        dsimp [v3]; split_ifs <;> omega
      rw [if_neg h3m, if_neg (by dsimp [v3]; omega)]
    have hrank_v2 : TieProfile.scaleK c (N - 2) ≤ (hubCore4PairsProfile N).rank c v v2 := by
      have hv2_ne : v ≠ v2 := Fin.ne_of_val_ne (by dsimp [v2]; omega)
      have hv3_ne : v ≠ v3 := Fin.ne_of_val_ne (by dsimp [v3]; omega)
      have hsub : (((⊤ : SimpleGraph (Fin N)).neighborFinset v).erase v2).erase v3 ⊆
          ((⊤ : SimpleGraph (Fin N)).neighborFinset v).filter
            (fun z ↦ (hubCore4PairsProfile N).tier v z < (hubCore4PairsProfile N).tier v v2) := by
        intro z hz
        have ⟨hz3, hz'⟩ := Finset.mem_erase.mp hz
        have ⟨hz2, hzm⟩ := Finset.mem_erase.mp hz'
        refine Finset.mem_filter.mpr ⟨hzm, ?_⟩
        rw [htier_pair v z hv4, htv2]
        have hzv2 : z.val ≠ 2 := fun h ↦ hz2 (Fin.ext h)
        have hzv3 : z.val ≠ 3 := fun h ↦ hz3 (Fin.ext h)
        have hzlt := z.isLt
        split_ifs <;> omega
      have hcard_lhs : ((((⊤ : SimpleGraph (Fin N)).neighborFinset v).erase v2).erase v3).card = N - 3 := by
        have hv2m : v2 ∈ (⊤ : SimpleGraph (Fin N)).neighborFinset v :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hv2_ne)
        have hv3m : v3 ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset v).erase v2 :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [v2, v3]; omega),
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.top_adj _ _).mpr hv3_ne)⟩
        rw [Finset.card_erase_of_mem hv3m, Finset.card_erase_of_mem hv2m,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree,
          Fintype.card_fin]; omega
      have hcard_ge := Finset.card_le_card hsub
      rw [hcard_lhs] at hcard_ge
      have hr := rank_adj_of_strict_vertex (hubCore4PairsProfile N) hv2_ne
        (hubCore4PairsProfile_inj hN (by omega))
      rcases hc with rfl | rfl <;> (dsimp [TieProfile.rank, TieProfile.scaleK]; omega)
    have hrank_v3 : TieProfile.scaleK c (N - 2) ≤ (hubCore4PairsProfile N).rank c v v3 := by
      have hv3_ne : v ≠ v3 := Fin.ne_of_val_ne (by dsimp [v3]; omega)
      have hbot3 := hbot_rank v v3 (by omega) hv3_ne fun z _ hzv3 ↦ by
        rw [htier_pair v z hv4, htv3]
        have hzv3' : z.val ≠ 3 := fun h ↦ hzv3 (Fin.ext h)
        have hzlt := z.isLt
        split_ifs <;> omega
      rw [hbot3]; cases c <;> dsimp [TieProfile.scaleK] <;> omega
    constructor
    · intro hμv2
      refine hnb v m ⟨(SimpleGraph.top_adj _ _).mpr hvm, by rw [hμv2]; exact Fin.ne_of_val_ne (by dsimp [v2]; omega), ?_,
        htier0_min m v (μ.val m) (by omega) hvm.symm htm⟩
      rw [hμv2, htier0_rank v m (by omega) hvm htv]
      cases c <;> dsimp [TieProfile.scaleK] at hrank_v2 ⊢ <;> omega
    · intro hμv3
      refine hnb v m ⟨(SimpleGraph.top_adj _ _).mpr hvm, by rw [hμv3]; exact Fin.ne_of_val_ne (by dsimp [v3]; omega), ?_,
        htier0_min m v (μ.val m) (by omega) hvm.symm htm⟩
      rw [hμv3, htier0_rank v m (by omega) hvm htv]
      cases c <;> dsimp [TieProfile.scaleK] at hrank_v3 ⊢ <;> omega
  have hcore_no_unmatched : ∀ x : Fin N, x.val = 1 ∨ x.val = 2 ∨ x.val = 3 → μ.val x ≠ x := by
    intro x hx hfix
    have hx0 : x ≠ v0 := Fin.ne_of_val_ne (by dsimp [v0]; omega)
    have htx0 : (hubCore4PairsProfile N).tier x v0 = 0 := by
      dsimp only [hubCore4PairsProfile, v0]
      rcases hx with h | h | h <;> rw [h] <;> simp
    refine hnb x v0 ⟨(SimpleGraph.top_adj _ _).mpr hx0, by rw [hfix]; exact hx0, ?_,
      h0_min x (μ.val v0) hx0 (by omega)⟩
    rw [hfix, hself_pos x (by omega), htier0_rank x v0 (by omega) hx0 htx0]
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  have hcore_no_bot : ∀ (x w : Fin N), (x.val = 1 ∨ x.val = 2 ∨ x.val = 3) →
      x ≠ w → w ≠ v0 →
      (∀ z : Fin N, z ≠ x → z ≠ w → (hubCore4PairsProfile N).tier x z < (hubCore4PairsProfile N).tier x w) →
      μ.val x ≠ w := by
    intro x w hx hxw hw0 hmax hμx
    have hx0 : x ≠ v0 := Fin.ne_of_val_ne (by dsimp [v0]; omega)
    have htx0 : (hubCore4PairsProfile N).tier x v0 = 0 := by
      dsimp only [hubCore4PairsProfile, v0]
      rcases hx with h | h | h <;> rw [h] <;> simp
    refine hnb x v0 ⟨(SimpleGraph.top_adj _ _).mpr hx0, by rw [hμx]; exact hw0, ?_,
      h0_min x (μ.val v0) hx0 (by omega)⟩
    rw [hμx, hbot_rank x w (by omega) hxw hmax, htier0_rank x v0 (by omega) hx0 htx0]
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  have htier1 : ∀ z : Fin N, (hubCore4PairsProfile N).tier v1 z =
      if z.val = 0 then 0 else if z.val = 2 then 1 else if z.val = 3 then N else z.val := fun _ ↦ rfl
  have htier2 : ∀ z : Fin N, (hubCore4PairsProfile N).tier v2 z =
      if z.val = 0 then 0 else if z.val = 3 then 1 else if z.val = 1 then N else z.val := fun _ ↦ rfl
  have htier3 : ∀ z : Fin N, (hubCore4PairsProfile N).tier v3 z =
      if z.val = 0 then 0 else if z.val = 1 then 1 else if z.val = 2 then N else z.val := fun _ ↦ rfl
  have h1_no_3 : μ.val v1 ≠ v3 :=
    hcore_no_bot v1 v3 (Or.inl rfl) (Fin.ne_of_val_ne (by dsimp [v1, v3]; omega))
      (Fin.ne_of_val_ne (by dsimp [v0, v3]; omega)) fun z _ hzw ↦ by
        have hz3 : z.val ≠ 3 := fun h ↦ hzw (Fin.ext h)
        have hzlt := z.isLt
        rw [htier1 z, htier1 v3]
        change (if z.val = 0 then 0 else if z.val = 2 then 1 else if z.val = 3 then N else z.val) < N
        split_ifs <;> omega
  have h2_no_1 : μ.val v2 ≠ v1 :=
    hcore_no_bot v2 v1 (Or.inr (Or.inl rfl)) (Fin.ne_of_val_ne (by dsimp [v2, v1]; omega))
      (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega)) fun z _ hzw ↦ by
        have hz1 : z.val ≠ 1 := fun h ↦ hzw (Fin.ext h)
        have hzlt := z.isLt
        rw [htier2 z, htier2 v1]
        change (if z.val = 0 then 0 else if z.val = 3 then 1 else if z.val = 1 then N else z.val) < N
        split_ifs <;> omega
  have h3_no_2 : μ.val v3 ≠ v2 :=
    hcore_no_bot v3 v2 (Or.inr (Or.inr rfl)) (Fin.ne_of_val_ne (by dsimp [v3, v2]; omega))
      (Fin.ne_of_val_ne (by dsimp [v0, v2]; omega)) fun z _ hzw ↦ by
        have hz2 : z.val ≠ 2 := fun h ↦ hzw (Fin.ext h)
        have hzlt := z.isLt
        rw [htier3 z, htier3 v2]
        change (if z.val = 0 then 0 else if z.val = 1 then 1 else if z.val = 2 then N else z.val) < N
        split_ifs <;> omega
  have hμ2_lt4 : (μ.val v2).val < 4 := by
    by_contra hge; push_neg at hge
    exact (hpair_no_23 (μ.val v2) hge).1 (μ.2 v2)
  have hμ3_lt4 : (μ.val v3).val < 4 := by
    by_contra hge; push_neg at hge
    exact (hpair_no_23 (μ.val v3) hge).2 (μ.2 v3)
  have h2_no_2 : μ.val v2 ≠ v2 := hcore_no_unmatched v2 (Or.inr (Or.inl rfl))
  have h3_no_3 : μ.val v3 ≠ v3 := hcore_no_unmatched v3 (Or.inr (Or.inr rfl))
  have h2_no_3 : μ.val v2 ≠ v3 := fun h ↦ h3_no_2 (by rw [← h, μ.2])
  have hμ2_eq0 : μ.val v2 = v0 := by
    apply Fin.ext
    have h1 : (μ.val v2).val ≠ 1 := fun h ↦ h2_no_1 (Fin.ext h)
    have h2 : (μ.val v2).val ≠ 2 := fun h ↦ h2_no_2 (Fin.ext h)
    have h3 : (μ.val v2).val ≠ 3 := fun h ↦ h2_no_3 (Fin.ext h)
    dsimp [v0]; omega
  have h3_no_0 : μ.val v3 ≠ v0 := fun h ↦ by
    have := congrArg μ.val h; rw [μ.2, ← hμ2_eq0, μ.2] at this
    exact (Fin.ne_of_val_ne (by dsimp [v2, v3]; omega)) this.symm
  have h3_no_1 : μ.val v3 ≠ v1 := fun h ↦ h1_no_3 (by rw [← h, μ.2])
  have h0' : (μ.val v3).val ≠ 0 := fun h ↦ h3_no_0 (Fin.ext h)
  have h1' : (μ.val v3).val ≠ 1 := fun h ↦ h3_no_1 (Fin.ext h)
  have h2' : (μ.val v3).val ≠ 2 := fun h ↦ h3_no_2 (Fin.ext h)
  have h3' : (μ.val v3).val ≠ 3 := fun h ↦ h3_no_3 (Fin.ext h)
  omega


/-- On `K_N`, if `p.rankDense i y = N - 1` (`i ≠ y`), then `IsStrictBottom p i y`
and `p.tier i` is injective on `i`'s neighbors. -/
private theorem isStrictBottom_and_inj_of_rankDense_eq_pred {N : ℕ}
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i y : Fin N} (hiy : i ≠ y)
    (hry : p.rankDense i y = N - 1) :
    IsStrictBottom p i y ∧ Set.InjOn (p.tier i) ((⊤ : SimpleGraph (Fin N)).neighborFinset i) := by
  have hadj : (⊤ : SimpleGraph (Fin N)).Adj i y := (SimpleGraph.top_adj _ _).mpr hiy
  unfold TieProfile.rankDense at hry
  rw [if_pos hadj] at hry
  set ltSet := ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i y)
  have hsub : ltSet ⊆ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y := by
    intro w hw
    have ⟨hwm, hlt⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt, hwm⟩
  have herase_card : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y).card = N - 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree,
      Fintype.card_fin]; omega
  have hle1 : (ltSet.image (p.tier i)).card ≤ ltSet.card := Finset.card_image_le
  have hle2 : ltSet.card ≤ N - 2 := by rw [← herase_card]; exact Finset.card_le_card hsub
  have hlt_card : ltSet.card = N - 2 := by omega
  have hlt_eq : ltSet = ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hlt_card, herase_card])
  have hbot : IsStrictBottom p i y := by
    refine ⟨hiy, fun z hzi hzy ↦ ?_⟩
    have hz_mem : z ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y :=
      Finset.mem_erase.mpr ⟨hzy, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.top_adj _ _).mpr hzi.symm)⟩
    rw [← hlt_eq] at hz_mem
    exact (Finset.mem_filter.mp hz_mem).2
  have hinj_lt : Set.InjOn (p.tier i) ltSet :=
    Finset.injOn_of_card_image_eq (by omega)
  refine ⟨hbot, fun a ha b hb heq ↦ ?_⟩
  by_cases hay : a = y
  · subst hay
    by_cases hby : b = a
    · exact hby.symm
    · exfalso
      have hba : b ≠ i := ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)).symm
      have := hbot.2 b hba hby; omega
  · by_cases hby : b = y
    · subst hby; exfalso
      have hai : a ≠ i := ((SimpleGraph.top_adj _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)).symm
      have := hbot.2 a hai hay; omega
    · have ha' : a ∈ ltSet := by rw [hlt_eq]; exact Finset.mem_erase.mpr ⟨hay, ha⟩
      have hb' : b ∈ ltSet := by rw [hlt_eq]; exact Finset.mem_erase.mpr ⟨hby, hb⟩
      exact hinj_lt ha' hb' heq

/-- On `K_N`, if `p.rankMid2 i y = 2 * (N - 1)` (`i ≠ y`), then `IsStrictBottom p i y`. -/
private theorem isStrictBottom_of_rankMid2_eq_two_mul_pred {N : ℕ}
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) {i y : Fin N} (hiy : i ≠ y)
    (hry : p.rankMid2 i y = 2 * (N - 1)) : IsStrictBottom p i y := by
  have hadj : (⊤ : SimpleGraph (Fin N)).Adj i y := (SimpleGraph.top_adj _ _).mpr hiy
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax at hry
  rw [if_pos hadj, if_pos hadj] at hry
  set ltSet := ((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i y)
  have hsub : ltSet ⊆ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y := by
    intro w hw
    have ⟨hwm, hlt⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt, hwm⟩
  have hnbr_card : ((⊤ : SimpleGraph (Fin N)).neighborFinset i).card = N - 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.complete_graph_degree, Fintype.card_fin]
  have herase_card : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y).card = N - 2 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj), hnbr_card]; omega
  have hle_le : (((⊤ : SimpleGraph (Fin N)).neighborFinset i).filter
      (fun w ↦ p.tier i w ≤ p.tier i y)).card ≤ N - 1 := by
    rw [← hnbr_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hlt_le : ltSet.card ≤ N - 2 := by
    rw [← herase_card]; exact Finset.card_le_card hsub
  have hlt_eq : ltSet = ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hiy, fun z hzi hzy ↦ ?_⟩
  have hz_mem : z ∈ ((⊤ : SimpleGraph (Fin N)).neighborFinset i).erase y :=
    Finset.mem_erase.mpr ⟨hzy, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((SimpleGraph.top_adj _ _).mpr hzi.symm)⟩
  rw [← hlt_eq] at hz_mem
  exact (Finset.mem_filter.mp hz_mem).2

/-- On a perfect matching `μ` on `K_N` (`N ≥ 3`), any strong `(N - 2)`-blocking pair `(i, j)`
under `dense` or `midRank` forces `IsStrictTop p i j` and `IsStrictBottom p i (μ i)`. -/
private theorem strong_pred2_block_imp_top_bottom {N : ℕ} (hN : 3 ≤ N)
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank)
    (p : TieProfile (⊤ : SimpleGraph (Fin N))) (μ : Matching (Fin N))
    (hfpf : ∀ x, μ.val x ≠ x) {i j : Fin N}
    (hblk : p.IsStrongKBlockingPair c (N - 2) μ i j) :
    IsStrictTop p i j ∧ IsStrictBottom p i (μ.val i) := by
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).mp hblk.1
  have him : i ≠ μ.val i := (hfpf i).symm
  have hgain := hblk.2.2.1
  rcases hc with rfl | rfl
  · have hpos := p.rankDense_pos i j hblk.1
    have hle := rankDense_le_card_pred p i (μ.val i) him
    dsimp [TieProfile.rank, TieProfile.scaleK] at hgain
    have hbot_inj := isStrictBottom_and_inj_of_rankDense_eq_pred p him (by omega)
    have hself := (rank_self_of_strict_vertex (by omega) p hbot_inj.2).1
    exact ⟨isStrictTop_of_rankDense_self_eq p hij (by omega) hself, hbot_inj.1⟩
  · have hpos := p.rankMid2_pos i j hblk.1
    have hle := rankMid2_le_two_mul_pred p i (μ.val i) him
    dsimp [TieProfile.rank, TieProfile.scaleK] at hgain
    exact ⟨isStrictTop_of_rankMid2_eq_two p hij (by omega),
      isStrictBottom_of_rankMid2_eq_two_mul_pred p him (by omega)⟩

/-- Helper: given a fixed-point-free involution `μ'` on `S` and two distinct elements `a, b ∉ S`,
we can extend `μ'` by adding the pair `(a, b)`. -/
private theorem extend_fpf_invol_pair {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {a b : α} (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S)
    (μ' : Matching α) (hμ'_out : ∀ x ∉ S, μ'.val x = x) :
    ∃ μ : Matching α,
      μ.val a = b ∧ μ.val b = a ∧
      (∀ x ∈ S, μ.val x = μ'.val x) ∧
      (∀ x ∉ insert a (insert b S), μ.val x = x) := by
  let g : Equiv.Perm α := Equiv.swap a b * μ'.val
  have hcomm : ∀ x, g x = if x = a then b else if x = b then a else μ'.val x := by
    intro x; change Equiv.swap a b (μ'.val x) = _
    by_cases hxa : x = a
    · rw [hxa, hμ'_out a ha, if_pos rfl]; exact Equiv.swap_apply_left a b
    · rw [if_neg hxa]
      by_cases hxb : x = b
      · rw [hxb, hμ'_out b hb, if_pos rfl]; exact Equiv.swap_apply_right a b
      · rw [if_neg hxb]
        have h1 : μ'.val x ≠ a := fun h ↦ hxa (by
          have := congrArg μ'.val h; rwa [μ'.2, hμ'_out a ha] at this)
        have h2 : μ'.val x ≠ b := fun h ↦ hxb (by
          have := congrArg μ'.val h; rwa [μ'.2, hμ'_out b hb] at this)
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hginv : Function.Involutive g := by
    intro x; rw [hcomm x]
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl, hcomm b, if_neg hab.symm, if_pos rfl]
    · rw [if_neg hxa]
      by_cases hxb : x = b
      · subst hxb; rw [if_pos rfl, hcomm a, if_pos rfl]
      · rw [if_neg hxb]
        have h1 : μ'.val x ≠ a := fun h ↦ hxa (by
          have := congrArg μ'.val h; rwa [μ'.2, hμ'_out a ha] at this)
        have h2 : μ'.val x ≠ b := fun h ↦ hxb (by
          have := congrArg μ'.val h; rwa [μ'.2, hμ'_out b hb] at this)
        rw [hcomm (μ'.val x), if_neg h1, if_neg h2, μ'.2 x]
  refine ⟨⟨g, hginv⟩, ?_, ?_, ?_, ?_⟩
  · change g a = b; rw [hcomm a, if_pos rfl]
  · change g b = a; rw [hcomm b, if_neg hab.symm, if_pos rfl]
  · intro x hx
    change g x = μ'.val x
    have hxa : x ≠ a := fun h ↦ ha (by rwa [← h])
    have hxb : x ≠ b := fun h ↦ hb (by rwa [← h])
    rw [hcomm x, if_neg hxa, if_neg hxb]
  · intro x hx
    have hxa : x ≠ a := fun h ↦ hx (Finset.mem_insert.mpr (Or.inl h))
    have hxb : x ≠ b := fun h ↦ hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr h))))
    change g x = x
    rw [hcomm x, if_neg hxa, if_neg hxb, hμ'_out x hxS]

/-- Helper: on any even set `U` of cardinality `≥ 4`, we can find a fixed-point-free involution
on `U` that avoids a single forbidden edge `{u, v}` (`u ≠ v`). -/
private theorem exists_fpf_invol_avoiding_one_edge {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (hUeven : Even U.card) (hU4 : 4 ≤ U.card) {u v : α} (huv : u ≠ v) :
    ∃ μ : Matching α,
      (∀ x ∈ U, μ.val x ∈ U ∧ μ.val x ≠ x) ∧
      (∀ x ∉ U, μ.val x = x) ∧
      μ.val u ≠ v := by
  by_cases huU : u ∈ U
  · by_cases hvU : v ∈ U
    · have hrem_pos : 0 < ((U.erase u).erase v).card := by
        have hv1 : v ∈ U.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvU⟩
        rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem huU]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_pos
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hwU : w ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
      let S' := (U.erase u).erase w
      have hS'even : Even S'.card := by
        have hw1 : w ∈ U.erase u := Finset.mem_erase.mpr ⟨hwu, hwU⟩
        rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem huU]
        rcases hUeven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := exists_fpf_invol_on_even S' hS'even
      have hu_notS' : u ∉ S' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hw_notS' : w ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      obtain ⟨μ, hμu, hμw, hμS', hμout⟩ :=
        extend_fpf_invol_pair hwu.symm hu_notS' hw_notS' μ' hμ'_out
      have hins_eq : insert u (insert w S') = U := by
        ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, _, hxU⟩) <;> assumption
        · intro hxU
          by_cases hxu : x = u
          · left; exact hxu
          · by_cases hxw : x = w
            · right; left; exact hxw
            · right; right; exact ⟨hxw, hxu, hxU⟩
      refine ⟨μ, fun x hxU ↦ ?_, fun x hxU ↦ hμout x (by rwa [hins_eq]), by rw [hμu]; exact hwv⟩
      by_cases hxu : x = u
      · subst hxu; rw [hμu]; exact ⟨hwU, hwu⟩
      · by_cases hxw : x = w
        · subst hxw; rw [hμw]; exact ⟨huU, hwu.symm⟩
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, hxU⟩⟩
          rw [hμS' x hxS']
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hμ'_in x hxS').1).2).2,
            (hμ'_in x hxS').2⟩
    · obtain ⟨μ, hin, hout⟩ := exists_fpf_invol_on_even U hUeven
      exact ⟨μ, hin, hout, fun h ↦ hvU (h ▸ (hin u huU).1)⟩
  · obtain ⟨μ, hin, hout⟩ := exists_fpf_invol_on_even U hUeven
    exact ⟨μ, hin, hout, by rw [hout u huU]; exact huv⟩


/-- Helper: build an involution on `{a, b, c, d}` pairing `(a, b)` and `(c, d)`. -/
private theorem mk_fpf_invol_4 {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ μ : Matching α,
      μ.val a = b ∧ μ.val b = a ∧ μ.val c = d ∧ μ.val d = c ∧
      (∀ x ∉ ({a, b, c, d} : Finset α), μ.val x = x) := by
  let μ0 : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩
  obtain ⟨μ1, h1c, h1d, _, h1out⟩ :=
    extend_fpf_invol_pair hcd (Finset.notMem_empty c) (Finset.notMem_empty d) μ0 (fun _ _ ↦ rfl)
  have ha1 : a ∉ insert c (insert d (∅ : Finset α)) := by simp [hac, had]
  have hb1 : b ∉ insert c (insert d (∅ : Finset α)) := by simp [hbc, hbd]
  obtain ⟨μ, hμa, hμb, hμS, hμout⟩ := extend_fpf_invol_pair hab ha1 hb1 μ1 h1out
  refine ⟨μ, hμa, hμb, ?_, ?_, ?_⟩
  · rw [hμS c (by simp), h1c]
  · rw [hμS d (by simp), h1d]
  · intro x hx; exact hμout x (by simpa using hx)

/-- Helper: build an involution on 6 pairwise distinct vertices pairing `(u1, v1), (u2, v2), (u3, v3)`. -/
private theorem mk_fpf_invol_6 {α : Type*} [Fintype α] [DecidableEq α]
    {u1 u2 u3 v1 v2 v3 : α}
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv23 : v2 ≠ v3)
    (h11 : u1 ≠ v1) (h12 : u1 ≠ v2) (h13 : u1 ≠ v3)
    (h21 : u2 ≠ v1) (h22 : u2 ≠ v2) (h23 : u2 ≠ v3)
    (h31 : u3 ≠ v1) (h32 : u3 ≠ v2) (h33 : u3 ≠ v3) :
    ∃ μ : Matching α,
      μ.val u1 = v1 ∧ μ.val v1 = u1 ∧
      μ.val u2 = v2 ∧ μ.val v2 = u2 ∧
      μ.val u3 = v3 ∧ μ.val v3 = u3 ∧
      (∀ x ∉ ({u1, v1, u2, v2, u3, v3} : Finset α), μ.val x = x) := by
  obtain ⟨μ4, h2, h2', h3, h3', h4out⟩ := mk_fpf_invol_4 h22 hu23 h23 h32.symm hv23 h33
  have hu1_not : u1 ∉ ({u2, v2, u3, v3} : Finset α) := by simp [hu12, h12, hu13, h13]
  have hv1_not : v1 ∉ ({u2, v2, u3, v3} : Finset α) := by simp [h21.symm, hv12, h31.symm, hv13]
  obtain ⟨μ, hμ1, hμ1', hμS, hμout⟩ := extend_fpf_invol_pair h11 hu1_not hv1_not μ4 h4out
  refine ⟨μ, hμ1, hμ1', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hμS u2 (by simp), h2]
  · rw [hμS v2 (by simp), h2']
  · rw [hμS u3 (by simp), h3]
  · rw [hμS v3 (by simp), h3']
  · intro x hx; exact hμout x (by simpa using hx)

set_option maxHeartbeats 400000 in
/-- **Lemma A (Functional-graph perfect matching):**
Let `S` be a finite set of even cardinality `≥ 6`, and `f : α → Option α` satisfy `f x ≠ some x`
for all `x ∈ S`. If every `x ∈ S` has at least one non-bad partner `y ∈ S \ {x}`
(`f x ≠ some y ∧ f y ≠ some x`), then `S` admits a fixed-point-free involution avoiding all bad pairs. -/
private theorem exists_fpf_invol_avoiding_func {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α) (_ : S.card = n) (_ : Even n) (_ : 6 ≤ n)
      (f : α → Option α) (_ : ∀ x ∈ S, f x ≠ some x)
      (_ : ∀ x ∈ S, ∃ y ∈ S, y ≠ x ∧ f x ≠ some y ∧ f y ≠ some x),
      ∃ μ : Matching α,
        (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x ∧ f x ≠ some (μ.val x) ∧ f (μ.val x) ≠ some x) ∧
        (∀ x ∉ S, μ.val x = x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard hneven hn6 f hf_irrefl hno_iso
    let badNbr : Finset α → α → Finset α :=
      fun T x ↦ (T.erase x).filter (fun y ↦ f x = some y ∨ f y = some x)
    let inNbr : Finset α → α → Finset α :=
      fun T x ↦ (T.erase x).filter (fun y ↦ f y = some x)
    have hbad_le_in : ∀ x ∈ S, (badNbr S x).card ≤ (inNbr S x).card + 1 := by
      intro x _
      match hfx : f x with
      | none =>
        have hsub : badNbr S x ⊆ inNbr S x := by
          intro y hy
          have ⟨hym, hbad⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_filter.mpr ⟨hym, ?_⟩
          rcases hbad with h1 | h2
          · rw [hfx] at h1; exact absurd h1 (by simp)
          · exact h2
        have := Finset.card_le_card hsub; omega
      | some z =>
        have hsub : badNbr S x ⊆ insert z (inNbr S x) := by
          intro y hy
          have ⟨hym, hbad⟩ := Finset.mem_filter.mp hy
          rcases hbad with h1 | h2
          · rw [hfx] at h1; injection h1 with hzy; subst hzy; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hym, h2⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le z (inNbr S x)
        omega
    have hbad_eq_in_of_mem : ∀ x ∈ S, ∀ z, f x = some z → z ∈ inNbr S x →
        (badNbr S x).card = (inNbr S x).card := by
      intro x _ z hfx hz
      have heq : badNbr S x = inNbr S x := by
        ext y; simp only [badNbr, inNbr, Finset.mem_filter]
        constructor
        · rintro ⟨hym, h1 | h2⟩
          · rw [hfx] at h1; injection h1 with hzy; subst hzy; exact (Finset.mem_filter.mp hz)
          · exact ⟨hym, h2⟩
        · rintro ⟨hym, h2⟩; exact ⟨hym, Or.inr h2⟩
      rw [heq]
    have hin_disj : ∀ a b : α, a ≠ b → Disjoint (inNbr S a) (inNbr S b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro y hya hyb
      have h1 := (Finset.mem_filter.mp hya).2
      have h2 := (Finset.mem_filter.mp hyb).2
      rw [h1] at h2; injection h2 with h; exact hab h
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hsS, hs_max⟩ := Finset.exists_max_image S (fun x ↦ (badNbr S x).card) hS_ne
    let goodS : Finset α := (S.erase s).filter (fun y ↦ f s ≠ some y ∧ f y ≠ some s)
    have hgoodS_ne : goodS.Nonempty := by
      obtain ⟨y, hyS, hys, h1, h2⟩ := hno_iso s hsS
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hys, hyS⟩, h1, h2⟩⟩
    obtain ⟨t, ht_good, ht_max⟩ := Finset.exists_max_image goodS (fun x ↦ (badNbr S x).card) hgoodS_ne
    have hts : t ≠ s := (Finset.mem_erase.mp (Finset.mem_filter.mp ht_good).1).1
    have htS : t ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp ht_good).1).2
    have hfst : f s ≠ some t := (Finset.mem_filter.mp ht_good).2.1
    have hfts : f t ≠ some s := (Finset.mem_filter.mp ht_good).2.2
    let S' : Finset α := (S.erase s).erase t
    have hS'card : S'.card = n - 2 := by
      have ht1 : t ∈ S.erase s := Finset.mem_erase.mpr ⟨hts, htS⟩
      rw [Finset.card_erase_of_mem ht1, Finset.card_erase_of_mem hsS, hScard]; omega
    have hS'_no_iso : ∀ u ∈ S', ∃ y ∈ S', y ≠ u ∧ f u ≠ some y ∧ f y ≠ some u := by
      intro u huS'
      by_contra hall_bad; push_neg at hall_bad
      have hut : u ≠ t := (Finset.mem_erase.mp huS').1
      have hus : u ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp huS').2).1
      have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp huS').2).2
      have hbad_S'_eq : badNbr S' u = S'.erase u := by
        ext y; simp only [badNbr, Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro h; exact h.1
        · intro ⟨hyu, hyS'⟩
          refine ⟨⟨hyu, hyS'⟩, ?_⟩
          by_contra hnot; push_neg at hnot
          exact hnot.2 (hall_bad y hyS' hyu hnot.1)
      have hdu_S' : (badNbr S' u).card = n - 3 := by
        rw [hbad_S'_eq, Finset.card_erase_of_mem huS', hS'card]; omega
      have hsub_u : badNbr S' u ⊆ badNbr S u := by
        intro y hy
        have ⟨hym, hb⟩ := Finset.mem_filter.mp hy
        have ⟨hyu, hyS'⟩ := Finset.mem_erase.mp hym
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨hyu, (Finset.mem_erase.mp (Finset.mem_erase.mp hyS').2).2⟩, hb⟩
      have hdu_ge : n - 3 ≤ (badNbr S u).card := by
        rw [← hdu_S']; exact Finset.card_le_card hsub_u
      by_cases hsu_bad : f s = some u ∨ f u = some s
      · have hs_in : s ∈ badNbr S u :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hus.symm, hsS⟩, hsu_bad.symm⟩
        have hs_not : s ∉ badNbr S' u := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).2).1 rfl
        have hdu_ge2 : n - 2 ≤ (badNbr S u).card := by
          have hcard := Finset.card_le_card (Finset.insert_subset hs_in hsub_u)
          rw [Finset.card_insert_of_notMem hs_not, hdu_S'] at hcard; omega
        have hds_ge2 : n - 2 ≤ (badNbr S s).card := le_trans hdu_ge2 (hs_max u huS)
        have hins := hbad_le_in s hsS
        have hinu := hbad_le_in u huS
        have hdisj := hin_disj s u hus.symm
        have hunion_sub : inNbr S s ∪ inNbr S u ⊆ S :=
          Finset.union_subset (fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2)
            (fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2)
        have hsum_le : (inNbr S s).card + (inNbr S u).card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hScard]
          exact Finset.card_le_card hunion_sub
        by_cases hn8 : 8 ≤ n
        · omega
        · have hn6_eq : n = 6 := by omega
          have hunion_eq : inNbr S s ∪ inNbr S u = S :=
            Finset.eq_of_subset_of_card_le hunion_sub (by
              rw [Finset.card_union_of_disjoint hdisj, hScard]; omega)
          have hu_in_un : u ∈ inNbr S s ∪ inNbr S u := by rw [hunion_eq]; exact huS
          have hu_not_self : u ∉ inNbr S u := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hu_in_s : u ∈ inNbr S s := (Finset.mem_union.mp hu_in_un).resolve_right hu_not_self
          have hs_in_un : s ∈ inNbr S s ∪ inNbr S u := by rw [hunion_eq]; exact hsS
          have hs_not_self : s ∉ inNbr S s := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hs_in_u : s ∈ inNbr S u := (Finset.mem_union.mp hs_in_un).resolve_left hs_not_self
          have hfs_u : f s = some u := (Finset.mem_filter.mp hs_in_u).2
          have heq_s := hbad_eq_in_of_mem s hsS u hfs_u hu_in_s
          omega
      · push_neg at hsu_bad
        have hu_good : u ∈ goodS :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hus, huS⟩, hsu_bad.1, hsu_bad.2⟩
        have hdt_ge : n - 3 ≤ (badNbr S t).card := le_trans hdu_ge (ht_max u hu_good)
        have hds_ge : n - 3 ≤ (badNbr S s).card := le_trans hdu_ge (hs_max u huS)
        have hins := hbad_le_in s hsS
        have hint := hbad_le_in t htS
        have hinu := hbad_le_in u huS
        have hd_st := hin_disj s t hts.symm
        have hd_su := hin_disj s u hus.symm
        have hd_tu := hin_disj t u hut.symm
        have hd_stu : Disjoint (inNbr S s ∪ inNbr S t) (inNbr S u) :=
          Finset.disjoint_union_left.mpr ⟨hd_su, hd_tu⟩
        have hunion_sub : (inNbr S s ∪ inNbr S t) ∪ inNbr S u ⊆ S :=
          Finset.union_subset
            (Finset.union_subset
              (fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2)
              (fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2))
            (fun x hx ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2)
        have hsum_le : (inNbr S s).card + (inNbr S t).card + (inNbr S u).card ≤ n := by
          rw [← Finset.card_union_of_disjoint hd_st, ← Finset.card_union_of_disjoint hd_stu, ← hScard]
          exact Finset.card_le_card hunion_sub
        by_cases hn8 : 8 ≤ n
        · omega
        · have hn6_eq : n = 6 := by omega
          have hunion_eq : (inNbr S s ∪ inNbr S t) ∪ inNbr S u = S :=
            Finset.eq_of_subset_of_card_le hunion_sub (by
              rw [Finset.card_union_of_disjoint hd_stu, Finset.card_union_of_disjoint hd_st, hScard]
              omega)
          have hs_mem : s ∈ (inNbr S s ∪ inNbr S t) ∪ inNbr S u := by rw [hunion_eq]; exact hsS
          have hs_ns : s ∉ inNbr S s := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          rcases Finset.mem_union.mp hs_mem with hst | hsu
          · have hst' := (Finset.mem_union.mp hst).resolve_left hs_ns
            exact hfst (Finset.mem_filter.mp hst').2
          · exact hsu_bad.1 (Finset.mem_filter.mp hsu).2
    by_cases hn8 : 8 ≤ n
    · have hS'even : Even (n - 2) := by rcases hneven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      have hf' : ∀ x ∈ S', f x ≠ some x := fun x hx ↦
        hf_irrefl x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := ih (n - 2) (by omega) S' hS'card hS'even (by omega) f hf' hS'_no_iso
      have hs_notS' : s ∉ S' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have ht_notS' : t ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      obtain ⟨μ, hμs, hμt, hμS', hμout⟩ := extend_fpf_invol_pair hts.symm hs_notS' ht_notS' μ' hμ'_out
      have hins_eq : insert s (insert t S') = S := by
        ext x; simp only [S', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, _, hxS⟩) <;> assumption
        · intro hxS
          by_cases hxs : x = s
          · left; exact hxs
          · by_cases hxt : x = t
            · right; left; exact hxt
            · right; right; exact ⟨hxt, hxs, hxS⟩
      refine ⟨μ, fun x hxS ↦ ?_, fun x hxS ↦ hμout x (by rwa [hins_eq])⟩
      by_cases hxs : x = s
      · subst hxs; rw [hμs]; exact ⟨htS, hts, hfst, hfts⟩
      · by_cases hxt : x = t
        · subst hxt; rw [hμt]; exact ⟨hsS, hts.symm, hfts, hfst⟩
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxt, Finset.mem_erase.mpr ⟨hxs, hxS⟩⟩
          rw [hμS' x hxS']
          obtain ⟨hm1, hm2, hm3, hm4⟩ := hμ'_in x hxS'
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm1).2).2, hm2, hm3, hm4⟩
    · have hn6_eq : n = 6 := by rcases hneven with ⟨m, rfl⟩; omega
      have hS'4 : S'.card = 4 := by rw [hS'card]; omega
      obtain ⟨a, haS'⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
      obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS', hS'4]; omega : 0 < (S'.erase a).card)
      have hba : b ≠ a := (Finset.mem_erase.mp hb1).1
      have hbS' : b ∈ S' := (Finset.mem_erase.mp hb1).2
      obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem haS', hS'4]; omega :
          0 < ((S'.erase a).erase b).card)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc2).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1
      have hcS' : c ∈ S' := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).2
      obtain ⟨d, hd3⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hc2, Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem haS', hS'4]
        omega : 0 < (((S'.erase a).erase b).erase c).card)
      have hdc : d ≠ c := (Finset.mem_erase.mp hd3).1
      have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).2).1
      have hdS' : d ∈ S' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).2).2
      have hS'_eq : S' = {a, b, c, d} := by
        have hsub : ({a, b, c, d} : Finset α) ⊆ S' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({a, b, c, d} : Finset α).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
            Finset.card_pair hdc.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have haS : a ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp haS').2).2
      have hbS : b ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hbS').2).2
      have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hcS').2).2
      have hdS : d ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hdS').2).2
      have has : a ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp haS').2).1
      have hbs : b ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hbS').2).1
      have hcs : c ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hcS').2).1
      have hds : d ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hdS').2).1
      have hat : a ≠ t := (Finset.mem_erase.mp haS').1
      have hbt : b ≠ t := (Finset.mem_erase.mp hbS').1
      have hct : c ≠ t := (Finset.mem_erase.mp hcS').1
      have hdt : d ≠ t := (Finset.mem_erase.mp hdS').1
      have hS_eq : S = {s, t, a, b, c, d} := by
        ext x; constructor
        · intro hxS
          by_cases hxs : x = s; · simp [hxs]
          by_cases hxt : x = t; · simp [hxt]
          have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxt, Finset.mem_erase.mpr ⟨hxs, hxS⟩⟩
          rw [hS'_eq] at hxS'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS' ⊢
          rcases hxS' with rfl | rfl | rfl | rfl <;> simp
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      let Good : α → α → Prop := fun x y ↦ f x ≠ some y ∧ f y ≠ some x
      have hgood_symm : ∀ x y, Good x y → Good y x := fun _ _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      have hpack6 : ∀ {u1 v1 u2 v2 u3 v3 : α},
          u1 ≠ v1 → u1 ≠ u2 → u1 ≠ v2 → u1 ≠ u3 → u1 ≠ v3 →
          v1 ≠ u2 → v1 ≠ v2 → v1 ≠ u3 → v1 ≠ v3 →
          u2 ≠ v2 → u2 ≠ u3 → u2 ≠ v3 →
          v2 ≠ u3 → v2 ≠ v3 → u3 ≠ v3 →
          ({u1, v1, u2, v2, u3, v3} : Finset α) = S →
          Good u1 v1 → Good u2 v2 → Good u3 v3 →
          ∃ μ : Matching α,
            (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x ∧ f x ≠ some (μ.val x) ∧ f (μ.val x) ≠ some x) ∧
            (∀ x ∉ S, μ.val x = x) := by
        intro u1 v1 u2 v2 u3 v3 h11 h12 h12' h13 h13' h21 h22' h23 h23' h22 h2u3 h2v3 h3u3 h3v3 h33 heq g1 g2 g3
        obtain ⟨μ, m1, m1', m2, m2', m3, m3', mout⟩ :=
          mk_fpf_invol_6 h12 h13 h2u3 h22' h23' h3v3 h11 h12' h13' h21.symm h22 h2v3 h23.symm h3u3.symm h33
        refine ⟨μ, fun x hxS ↦ ?_, fun x hxS ↦ mout x (by rwa [heq])⟩
        rw [← heq] at hxS
        have hmem : ∀ z, z ∈ ({u1, v1, u2, v2, u3, v3} : Finset α) → z ∈ S := fun z hz ↦ by rwa [← heq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [m1]; exact ⟨hmem _ (by simp), h11.symm, g1.1, g1.2⟩
        · rw [m1']; exact ⟨hmem _ (by simp), h11, g1.2, g1.1⟩
        · rw [m2]; exact ⟨hmem _ (by simp), h22.symm, g2.1, g2.2⟩
        · rw [m2']; exact ⟨hmem _ (by simp), h22, g2.2, g2.1⟩
        · rw [m3]; exact ⟨hmem _ (by simp), h33.symm, g3.1, g3.2⟩
        · rw [m3']; exact ⟨hmem _ (by simp), h33, g3.2, g3.1⟩
      have htri_solve : ∀ {y1 y2 y3 x1 x2 x3 : α},
          y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
          x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
          y1 ≠ x1 → y1 ≠ x2 → y1 ≠ x3 →
          y2 ≠ x1 → y2 ≠ x2 → y2 ≠ x3 →
          y3 ≠ x1 → y3 ≠ x2 → y3 ≠ x3 →
          ({y1, y2, y3, x1, x2, x3} : Finset α) = S →
          ¬ Good x1 x2 → ¬ Good x2 x3 → ¬ Good x1 x3 →
          ∃ μ : Matching α,
            (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x ∧ f x ≠ some (μ.val x) ∧ f (μ.val x) ≠ some x) ∧
            (∀ x ∉ S, μ.val x = x) := by
        intro y1 y2 y3 x1 x2 x3 hy12 hy13 hy23 hx12 hx13 hx23 h11 h12 h13 h21 h22 h23 h31 h32 h33 heqS hb12 hb23 hb13
        have e12 : f x1 = some x2 ∨ f x2 = some x1 := by by_contra h; push_neg at h; exact hb12 h
        have e23 : f x2 = some x3 ∨ f x3 = some x2 := by by_contra h; push_neg at h; exact hb23 h
        have e13 : f x1 = some x3 ∨ f x3 = some x1 := by by_contra h; push_neg at h; exact hb13 h
        have hfx_in : ∀ z, (z = x1 ∨ z = x2 ∨ z = x3) →
            f z = some x1 ∨ f z = some x2 ∨ f z = some x3 := by
          intro z hz
          rcases e12 with h1 | h1 <;> rcases e23 with h2 | h2 <;> rcases e13 with h3 | h3
          · exfalso; rw [h1] at h3; injection h3 with h; exact hx23 h
          · rcases hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2); exact Or.inl h3]
          · exfalso; rw [h1] at h3; injection h3 with h; exact hx23 h
          · exfalso; rw [h2] at h3; injection h3 with h; exact hx12.symm h
          · exfalso; rw [h1] at h2; injection h2 with h; exact hx13 h
          · exfalso; rw [h1] at h2; injection h2 with h; exact hx13 h
          · rcases hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inr h3); exact Or.inl h1; exact Or.inr (Or.inl h2)]
          · exfalso; rw [h2] at h3; injection h3 with h; exact hx12.symm h
        have hfx_ne_y : ∀ x y, (x = x1 ∨ x = x2 ∨ x = x3) → (y = y1 ∨ y = y2 ∨ y = y3) → f x ≠ some y := by
          intro x y hx hy hxy
          rcases hfx_in x hx with h | h | h <;> rw [h] at hxy <;> injection hxy with heq <;>
            (rcases hy with rfl | rfl | rfl <;> first
              | exact h11 heq.symm | exact h12 heq.symm | exact h13 heq.symm
              | exact h21 heq.symm | exact h22 heq.symm | exact h23 heq.symm
              | exact h31 heq.symm | exact h32 heq.symm | exact h33 heq.symm)
        have hmk : ∀ {a1 a2 a3 : α},
            a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
            y1 ≠ a1 → y1 ≠ a2 → y1 ≠ a3 →
            y2 ≠ a1 → y2 ≠ a2 → y2 ≠ a3 →
            y3 ≠ a1 → y3 ≠ a2 → y3 ≠ a3 →
            ({y1, a1, y2, a2, y3, a3} : Finset α) = S →
            (a1 = x1 ∨ a1 = x2 ∨ a1 = x3) →
            (a2 = x1 ∨ a2 = x2 ∨ a2 = x3) →
            (a3 = x1 ∨ a3 = x2 ∨ a3 = x3) →
            f y1 ≠ some a1 → f y2 ≠ some a2 → f y3 ≠ some a3 →
            ∃ μ : Matching α,
              (∀ x ∈ S, μ.val x ∈ S ∧ μ.val x ≠ x ∧ f x ≠ some (μ.val x) ∧ f (μ.val x) ≠ some x) ∧
              (∀ x ∉ S, μ.val x = x) := by
          intro a1 a2 a3 ha12 ha13 ha23 q11 q12 q13 q21 q22 q23 q31 q32 q33 heq ma1 ma2 ma3 g1 g2 g3
          exact hpack6 q11 hy12 q12 hy13 q13 q21.symm ha12 q31.symm ha13 q22 hy23 q23 q32.symm ha23 q33 heq
            ⟨g1, hfx_ne_y a1 y1 ma1 (Or.inl rfl)⟩
            ⟨g2, hfx_ne_y a2 y2 ma2 (Or.inr (Or.inl rfl))⟩
            ⟨g3, hfx_ne_y a3 y3 ma3 (Or.inr (Or.inr rfl))⟩
        have hset6 : ∀ {p q r u v w : α},
            (p = y1 ∨ p = y2 ∨ p = y3 ∨ p = x1 ∨ p = x2 ∨ p = x3) →
            (q = y1 ∨ q = y2 ∨ q = y3 ∨ q = x1 ∨ q = x2 ∨ q = x3) →
            (r = y1 ∨ r = y2 ∨ r = y3 ∨ r = x1 ∨ r = x2 ∨ r = x3) →
            (u = y1 ∨ u = y2 ∨ u = y3 ∨ u = x1 ∨ u = x2 ∨ u = x3) →
            (v = y1 ∨ v = y2 ∨ v = y3 ∨ v = x1 ∨ v = x2 ∨ v = x3) →
            (w = y1 ∨ w = y2 ∨ w = y3 ∨ w = x1 ∨ w = x2 ∨ w = x3) →
            (y1 = p ∨ y1 = q ∨ y1 = r ∨ y1 = u ∨ y1 = v ∨ y1 = w) →
            (y2 = p ∨ y2 = q ∨ y2 = r ∨ y2 = u ∨ y2 = v ∨ y2 = w) →
            (y3 = p ∨ y3 = q ∨ y3 = r ∨ y3 = u ∨ y3 = v ∨ y3 = w) →
            (x1 = p ∨ x1 = q ∨ x1 = r ∨ x1 = u ∨ x1 = v ∨ x1 = w) →
            (x2 = p ∨ x2 = q ∨ x2 = r ∨ x2 = u ∨ x2 = v ∨ x2 = w) →
            (x3 = p ∨ x3 = q ∨ x3 = r ∨ x3 = u ∨ x3 = v ∨ x3 = w) →
            ({p, q, r, u, v, w} : Finset α) = S := by
          intro p q r u v w hp hq hr hu hv hw hy1 hy2 hy3 hx1 hx2 hx3
          rw [← heqS]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
        -- Try all 6 bijections `(y1, y2, y3) ↔ (x1, x2, x3)`:
        by_cases p1 : f y1 ≠ some x1 ∧ f y2 ≠ some x2 ∧ f y3 ≠ some x3
        · exact hmk hx12 hx13 hx23 h11 h12 h13 h21 h22 h23 h31 h32 h33
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) p1.1 p1.2.1 p1.2.2
        by_cases p2 : f y1 ≠ some x1 ∧ f y2 ≠ some x3 ∧ f y3 ≠ some x2
        · exact hmk hx13 hx12 hx23.symm h11 h13 h12 h21 h23 h22 h31 h33 h32
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) p2.1 p2.2.1 p2.2.2
        by_cases p3 : f y1 ≠ some x2 ∧ f y2 ≠ some x3 ∧ f y3 ≠ some x1
        · exact hmk hx23 hx12.symm hx13.symm h12 h13 h11 h22 h23 h21 h32 h33 h31
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) p3.1 p3.2.1 p3.2.2
        by_cases p4 : f y1 ≠ some x2 ∧ f y2 ≠ some x1 ∧ f y3 ≠ some x3
        · exact hmk hx12.symm hx23 hx13 h12 h11 h13 h22 h21 h23 h32 h31 h33
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) p4.1 p4.2.1 p4.2.2
        by_cases p5 : f y1 ≠ some x3 ∧ f y2 ≠ some x1 ∧ f y3 ≠ some x2
        · exact hmk hx13.symm hx23.symm hx12 h13 h11 h12 h23 h21 h22 h33 h31 h32
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) p5.1 p5.2.1 p5.2.2
        by_cases p6 : f y1 ≠ some x3 ∧ f y2 ≠ some x2 ∧ f y3 ≠ some x1
        · exact hmk hx23.symm hx13.symm hx12.symm h13 h12 h11 h23 h22 h21 h33 h32 h31
            (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
              (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
            (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) p6.1 p6.2.1 p6.2.2
        exfalso
        have hno_all_to : ∀ (xi xj xk : α),
            xi ∈ S → ({y1, y2, y3, xi, xj, xk} : Finset α) = S →
            ¬ Good xi xj → ¬ Good xi xk →
            ¬ (f y1 = some xi ∧ f y2 = some xi ∧ f y3 = some xi) := by
          intro xi xj xk hxiS heq' hbij hbik ⟨hy1i, hy2i, hy3i⟩
          obtain ⟨z, hzS, hzne, hfz1, hfz2⟩ := hno_iso xi hxiS
          rw [← heq'] at hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hfz2 hy1i
          · exact hfz2 hy2i
          · exact hfz2 hy3i
          · exact hzne rfl
          · exact hbij ⟨hfz1, hfz2⟩
          · exact hbik ⟨hfz1, hfz2⟩
        have hno1 := hno_all_to x1 x2 x3 (by rw [← heqS]; simp) heqS hb12 hb13
        have hno2 := hno_all_to x2 x1 x3 (by rw [← heqS]; simp)
          (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
          (fun h ↦ hb12 (hgood_symm _ _ h)) hb23
        have hno3 := hno_all_to x3 x1 x2 (by rw [← heqS]; simp)
          (hset6 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
          (fun h ↦ hb13 (hgood_symm _ _ h)) (fun h ↦ hb23 (hgood_symm _ _ h))
        by_cases q1 : f y1 = some x1
        · have q12 : f y1 ≠ some x2 := by rw [q1]; intro h; injection h with h'; exact hx12 h'
          have q13 : f y1 ≠ some x3 := by rw [q1]; intro h; injection h with h'; exact hx13 h'
          by_cases q2 : f y2 = some x1
          · have q22 : f y2 ≠ some x2 := by rw [q2]; intro h; injection h with h'; exact hx12 h'
            have q23 : f y2 ≠ some x3 := by rw [q2]; intro h; injection h with h'; exact hx13 h'
            by_cases q3 : f y3 = some x1
            · exact hno1 ⟨q1, q2, q3⟩
            · exact p3 ⟨q12, q23, q3⟩
          · by_cases q3 : f y3 = some x2
            · have q33 : f y3 ≠ some x3 := by rw [q3]; intro h; injection h with h'; exact hx23 h'
              exact p4 ⟨q12, q2, q33⟩
            · exact p5 ⟨q13, q2, q3⟩
        · by_cases q1' : f y1 = some x2
          · have q13 : f y1 ≠ some x3 := by rw [q1']; intro h; injection h with h'; exact hx23 h'
            by_cases q2 : f y2 = some x2
            · have q23 : f y2 ≠ some x3 := by rw [q2]; intro h; injection h with h'; exact hx23 h'
              by_cases q3 : f y3 = some x2
              · exact hno2 ⟨q1', q2, q3⟩
              · exact p2 ⟨q1, q23, q3⟩
            · by_cases q3 : f y3 = some x3
              · have q31 : f y3 ≠ some x1 := by rw [q3]; intro h; injection h with h'; exact hx13.symm h'
                exact p6 ⟨q13, q2, q31⟩
              · exact p1 ⟨q1, q2, q3⟩
          · by_cases q1'' : f y1 = some x3
            · by_cases q2 : f y2 = some x3
              · have q21 : f y2 ≠ some x1 := by rw [q2]; intro h; injection h with h'; exact hx13.symm h'
                by_cases q3 : f y3 = some x3
                · exact hno3 ⟨q1'', q2, q3⟩
                · exact p4 ⟨q1', q21, q3⟩
              · by_cases q3 : f y3 = some x1
                · have q32 : f y3 ≠ some x2 := by rw [q3]; intro h; injection h with h'; exact hx12 h'
                  exact p2 ⟨q1, q2, q32⟩
                · exact p3 ⟨q1', q2, q3⟩
            · -- `f y1 ∉ {some x1, some x2, some x3}`!
              by_cases q2 : f y2 = some x2
              · have q23 : f y2 ≠ some x3 := by rw [q2]; intro h; injection h with h'; exact hx23 h'
                by_cases q3 : f y3 = some x2
                · have q31 : f y3 ≠ some x1 := by rw [q3]; intro h; injection h with h'; exact hx12.symm h'
                  exact p3 ⟨q1', q23, q31⟩
                · exact p2 ⟨q1, q23, q3⟩
              · by_cases q3 : f y3 = some x3
                · have q31 : f y3 ≠ some x1 := by rw [q3]; intro h; injection h with h'; exact hx13.symm h'
                  exact p6 ⟨q1'', q2, q31⟩
                · exact p1 ⟨q1, q2, q3⟩
      have hsetS : ∀ {p q r u v w : α},
          (p = s ∨ p = t ∨ p = a ∨ p = b ∨ p = c ∨ p = d) →
          (q = s ∨ q = t ∨ q = a ∨ q = b ∨ q = c ∨ q = d) →
          (r = s ∨ r = t ∨ r = a ∨ r = b ∨ r = c ∨ r = d) →
          (u = s ∨ u = t ∨ u = a ∨ u = b ∨ u = c ∨ u = d) →
          (v = s ∨ v = t ∨ v = a ∨ v = b ∨ v = c ∨ v = d) →
          (w = s ∨ w = t ∨ w = a ∨ w = b ∨ w = c ∨ w = d) →
          (s = p ∨ s = q ∨ s = r ∨ s = u ∨ s = v ∨ s = w) →
          (t = p ∨ t = q ∨ t = r ∨ t = u ∨ t = v ∨ t = w) →
          (a = p ∨ a = q ∨ a = r ∨ a = u ∨ a = v ∨ a = w) →
          (b = p ∨ b = q ∨ b = r ∨ b = u ∨ b = v ∨ b = w) →
          (c = p ∨ c = q ∨ c = r ∨ c = u ∨ c = v ∨ c = w) →
          (d = p ∨ d = q ∨ d = r ∨ d = u ∨ d = v ∨ d = w) →
          ({p, q, r, u, v, w} : Finset α) = S := by
        intro p q r u v w hp hq hr hu hv hw hs' ht' ha' hb' hc' hd'
        rw [hS_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
      have hsetS' : ∀ {p q r u : α},
          (p = a ∨ p = b ∨ p = c ∨ p = d) → (q = a ∨ q = b ∨ q = c ∨ q = d) →
          (r = a ∨ r = b ∨ r = c ∨ r = d) → (u = a ∨ u = b ∨ u = c ∨ u = d) →
          (a = p ∨ a = q ∨ a = r ∨ a = u) → (b = p ∨ b = q ∨ b = r ∨ b = u) →
          (c = p ∨ c = q ∨ c = r ∨ c = u) → (d = p ∨ d = q ∨ d = r ∨ d = u) →
          ({p, q, r, u} : Finset α) = S' := by
        intro p q r u hp hq hr hu ha' hb' hc' hd'
        rw [hS'_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> assumption
        · rintro (rfl | rfl | rfl | rfl) <;> assumption
      by_cases m1 : Good a b ∧ Good c d
      · exact hpack6 hts.symm has.symm hbs.symm hcs.symm hds.symm hat.symm hbt.symm hct.symm hdt.symm
          hba.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm hS_eq.symm ⟨hfst, hfts⟩ m1.1 m1.2
      by_cases m2 : Good a c ∧ Good b d
      · exact hpack6 hts.symm has.symm hcs.symm hbs.symm hds.symm hat.symm hct.symm hbt.symm hdt.symm
          hca.symm hba.symm hda.symm hcb hdc.symm hdb.symm
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ⟨hfst, hfts⟩ m2.1 m2.2
      by_cases m3 : Good a d ∧ Good b c
      · exact hpack6 hts.symm has.symm hds.symm hbs.symm hcs.symm hat.symm hdt.symm hbt.symm hct.symm
          hda.symm hba.symm hca.symm hdb hdc hcb.symm
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ⟨hfst, hfts⟩ m3.1 m3.2
      have e1 : ¬ Good a b ∨ ¬ Good c d := not_and_or.mp m1
      have e2 : ¬ Good a c ∨ ¬ Good b d := not_and_or.mp m2
      have e3 : ¬ Good a d ∨ ¬ Good b c := not_and_or.mp m3
      have hno_iso4 : ∀ x ∈ S', ∀ x1 x2 x3 : α,
          ({x, x1, x2, x3} : Finset α) = S' → ¬ Good x x1 → ¬ Good x x2 → ¬ Good x x3 → False := by
        intro x hxS' x1 x2 x3 heq' h1 h2 h3
        obtain ⟨y, hyS', hyx, hxy1, hxy2⟩ := hS'_no_iso x hxS'
        rw [← heq'] at hyS'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyS'
        rcases hyS' with rfl | rfl | rfl | rfl
        · exact hyx rfl
        · exact h1 ⟨hxy1, hxy2⟩
        · exact h2 ⟨hxy1, hxy2⟩
        · exact h3 ⟨hxy1, hxy2⟩
      rcases e1 with hab | hcd <;> rcases e2 with hac | hbd <;> rcases e3 with had | hbc
      · exact absurd (hno_iso4 a haS' b c d hS'_eq.symm hab hac had) id
      · exact htri_solve hts.symm hds.symm hdt.symm hba.symm hca.symm hcb.symm
          has.symm hbs.symm hcs.symm hat.symm hbt.symm hct.symm hda hdb hdc
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hab hbc hac
      · exact htri_solve hts.symm hcs.symm hct.symm hba.symm hda.symm hdb.symm
          has.symm hbs.symm hds.symm hat.symm hbt.symm hdt.symm hca hcb hdc.symm
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hab hbd had
      · exact absurd (hno_iso4 b hbS' a c d
          (hsetS' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
          (fun h ↦ hab (hgood_symm _ _ h)) hbc hbd) id
      · exact htri_solve hts.symm hbs.symm hbt.symm hca.symm hda.symm hdc.symm
          has.symm hcs.symm hds.symm hat.symm hct.symm hdt.symm hba hcb.symm hdb.symm
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hac hcd had
      · exact absurd (hno_iso4 c hcS' a b d
          (hsetS' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
          (fun h ↦ hac (hgood_symm _ _ h)) (fun h ↦ hbc (hgood_symm _ _ h)) hcd) id
      · exact absurd (hno_iso4 d hdS' a b c
          (hsetS' (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
          (fun h ↦ had (hgood_symm _ _ h)) (fun h ↦ hbd (hgood_symm _ _ h))
          (fun h ↦ hcd (hgood_symm _ _ h))) id
      · exact htri_solve hts.symm has.symm hat.symm hcb.symm hdb.symm hdc.symm
          hbs.symm hcs.symm hds.symm hbt.symm hct.symm hdt.symm hba.symm hca.symm hda.symm
          (hsetS (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hbc hcd hbd


/-- On `K_N` (`N ≥ 3`), a vertex cannot be both the strict top and strict bottom of `x`. -/
private theorem isStrictTop_ne_isStrictBottom {N : ℕ} (hN : 3 ≤ N)
    {p : TieProfile (⊤ : SimpleGraph (Fin N))} {x y₁ y₂ : Fin N}
    (ht : IsStrictTop p x y₁) (hb : IsStrictBottom p x y₂) : y₁ ≠ y₂ := by
  intro heq; subst heq
  have hcard : 0 < (((Finset.univ : Finset (Fin N)).erase x).erase y₁).card := by
    have hy1 : y₁ ∈ (Finset.univ : Finset (Fin N)).erase x :=
      Finset.mem_erase.mpr ⟨ht.1.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  have hzy : z ≠ y₁ := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have h1 := ht.2 z hzx hzy
  have h2 := hb.2 z hzx hzy
  omega

/-- Upper bound `strongCompleteThreshold c N ≤ N - 2` for even `N ≥ 6` and `c ∈ {.dense, .midRank}`. -/
private theorem strongCompleteThreshold_dense_mid_even_le
    {c : TieConvention} (hc : c = .dense ∨ c = .midRank) {N : ℕ} (hN : 6 ≤ N) (heven : Even N) :
    strongCompleteThreshold c N ≤ N - 2 := by
  classical
  refine strongGraphThreshold_le c (⊤ : SimpleGraph (Fin N)) (by omega) fun p ↦ ?_
  -- Define functional map `f x = some y` iff `IsStrictBottom p x y`.
  let f : Fin N → Option (Fin N) := fun x ↦
    if h : ∃ y : Fin N, IsStrictBottom p x y then some h.choose else none
  have hf_iff : ∀ x y : Fin N, f x = some y ↔ IsStrictBottom p x y := by
    intro x y
    dsimp only [f]
    split_ifs with h
    · constructor
      · intro heq; injection heq with h'; rw [← h']; exact h.choose_spec
      · intro hb; congr 1; exact isStrictBottom_unique h.choose_spec hb
    · constructor
      · intro heq; exact absurd heq (by simp)
      · intro hb; exact absurd ⟨y, hb⟩ h
  have hf_irrefl : ∀ x ∈ (Finset.univ : Finset (Fin N)), f x ≠ some x := by
    intro x _ hfx
    exact ((hf_iff x x).mp hfx).1 rfl
  -- Helper: any perfect matching `μ` is acceptable on `K_N`.
  have hacc_of_fpf : ∀ μ : Matching (Fin N), (∀ x, μ.val x ≠ x) →
      IsAcceptable (⊤ : SimpleGraph (Fin N)) μ := fun μ hfpf x ↦
    Or.inr ((SimpleGraph.top_adj _ _).mpr (hfpf x).symm)
  by_cases hno_iso : ∀ x ∈ (Finset.univ : Finset (Fin N)),
      ∃ y ∈ (Finset.univ : Finset (Fin N)), y ≠ x ∧ f x ≠ some y ∧ f y ≠ some x
  · -- **Case A (Lemma A):** no isolated vertex in `K_N - F`, so a perfect matching avoids all `IsStrictBottom`.
    obtain ⟨μ, hμ_in, _⟩ := exists_fpf_invol_avoiding_func N Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]) heven hN f hf_irrefl hno_iso
    have hfpf : ∀ x, μ.val x ≠ x := fun x ↦ (hμ_in x (Finset.mem_univ x)).2.1
    refine ⟨μ, hacc_of_fpf μ hfpf, fun i j hblk ↦ ?_⟩
    have hbot := (strong_pred2_block_imp_top_bottom (by omega) hc p μ hfpf hblk).2
    exact (hμ_in i (Finset.mem_univ i)).2.2.1 ((hf_iff i (μ.val i)).mpr hbot)
  · -- **Case B (Lemma B):** there is a vertex `s` such that every `x ≠ s` has `IsStrictBottom p s x ∨ IsStrictBottom p x s`.
    push_neg at hno_iso
    obtain ⟨s, _, hs_iso⟩ := hno_iso
    have hs_all : ∀ x : Fin N, x ≠ s → IsStrictBottom p s x ∨ IsStrictBottom p x s := by
      intro x hxs
      by_contra hnot; push_neg at hnot
      have h1 : f s ≠ some x := fun h ↦ hnot.1 ((hf_iff s x).mp h)
      have h2 : f x ≠ some s := fun h ↦ hnot.2 ((hf_iff x s).mp h)
      exact h2 (hs_iso x (Finset.mem_univ x) hxs h1)
    -- **Subcase B1:** `∃ a ≠ s`, `¬ IsStrictBottom p s a` and `a` has no strict top.
    by_cases hB1 : ∃ a : Fin N, a ≠ s ∧ ¬ IsStrictBottom p s a ∧ ∀ b : Fin N, ¬ IsStrictTop p a b
    · obtain ⟨a, has, hs_nbot_a, ha_notop⟩ := hB1
      let U : Finset (Fin N) := (Finset.univ.erase s).erase a
      have hUcard : U.card = N - 2 := by
        have ha1 : a ∈ (Finset.univ : Finset (Fin N)).erase s :=
          Finset.mem_erase.mpr ⟨has, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem ha1, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]; omega
      have hUeven : Even U.card := by
        rw [hUcard]; rcases heven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      have hU4 : 4 ≤ U.card := by omega
      -- At most one vertex `w_s ∈ U` satisfies `IsStrictBottom p s w_s`, and it has at most one `y_0` with `IsStrictBottom p w_s y_0`.
      have hex_U_pm : ∃ μ' : Matching (Fin N),
          (∀ x ∈ U, μ'.val x ∈ U ∧ μ'.val x ≠ x ∧ ¬ IsStrictBottom p x (μ'.val x)) ∧
          (∀ x ∉ U, μ'.val x = x) := by
        by_cases hws : ∃ w ∈ U, IsStrictBottom p s w ∧ ∃ y ∈ U, IsStrictBottom p w y
        · obtain ⟨w, hwU, hw_sbot, y, hyU, hwy_bot⟩ := hws
          obtain ⟨μ', hin, hout, hne⟩ := exists_fpf_invol_avoiding_one_edge U hUeven hU4 hwy_bot.1
          refine ⟨μ', fun x hxU ↦ ⟨(hin x hxU).1, (hin x hxU).2, fun hbot_x ↦ ?_⟩, hout⟩
          by_cases hxw : x = w
          · subst hxw; exact hne (isStrictBottom_unique hbot_x hwy_bot)
          · have hxs : x ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1
            have hnbot_sx : ¬ IsStrictBottom p s x := fun h ↦ hxw (isStrictBottom_unique h hw_sbot)
            have hbot_xs : IsStrictBottom p x s := (hs_all x hxs).resolve_left hnbot_sx
            have hμxs : μ'.val x = s := isStrictBottom_unique hbot_x hbot_xs
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hin x hxU).1).2).1 hμxs
        · push_neg at hws
          obtain ⟨μ', hin, hout⟩ := exists_fpf_invol_on_even U hUeven
          refine ⟨μ', fun x hxU ↦ ⟨(hin x hxU).1, (hin x hxU).2, fun hbot_x ↦ ?_⟩, hout⟩
          by_cases hsb : IsStrictBottom p s x
          · exact hws x hxU hsb (μ'.val x) (hin x hxU).1 hbot_x
          · have hxs : x ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1
            have hbot_xs : IsStrictBottom p x s := (hs_all x hxs).resolve_left hsb
            have hμxs : μ'.val x = s := isStrictBottom_unique hbot_x hbot_xs
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hin x hxU).1).2).1 hμxs
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := hex_U_pm
      have hs_notU : s ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have ha_notU : a ∉ U := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      obtain ⟨μ, hμs, hμa, hμU, _⟩ := extend_fpf_invol_pair has.symm hs_notU ha_notU μ' hμ'_out
      have hfpf : ∀ x, μ.val x ≠ x := fun x ↦ by
        by_cases hxs : x = s; · subst hxs; rw [hμs]; exact has
        by_cases hxa : x = a; · subst hxa; rw [hμa]; exact has.symm
        have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩⟩
        rw [hμU x hxU]; exact (hμ'_in x hxU).2.1
      refine ⟨μ, hacc_of_fpf μ hfpf, fun i j hblk ↦ ?_⟩
      obtain ⟨htop_ij, hbot_i⟩ := strong_pred2_block_imp_top_bottom (by omega) hc p μ hfpf hblk
      by_cases his : i = s
      · subst his; rw [hμs] at hbot_i; exact hs_nbot_a hbot_i
      · by_cases hia : i = a
        · subst hia; exact ha_notop j htop_ij
        · have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hia, Finset.mem_erase.mpr ⟨his, Finset.mem_univ _⟩⟩
          rw [hμU i hiU] at hbot_i
          exact (hμ'_in i hiU).2.2 hbot_i
    -- **Subcase B2:** `∃ w ≠ s, IsStrictBottom p s w ∧ (¬ IsStrictBottom p w s ∨ ∀ b, ¬ IsStrictTop p w b)`.
    by_cases hB2 : ∃ w : Fin N, w ≠ s ∧ IsStrictBottom p s w ∧
        (¬ IsStrictBottom p w s ∨ ∀ b : Fin N, ¬ IsStrictTop p w b)
    · obtain ⟨w, hws, hbot_sw, hw_safe⟩ := hB2
      let U : Finset (Fin N) := (Finset.univ.erase s).erase w
      have hUeven : Even U.card := by
        have hw1 : w ∈ (Finset.univ : Finset (Fin N)).erase s :=
          Finset.mem_erase.mpr ⟨hws, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin]
        rcases heven with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      obtain ⟨μ', hμ'_in, hμ'_out⟩ := exists_fpf_invol_on_even U hUeven
      have hs_notU : s ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hw_notU : w ∉ U := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      obtain ⟨μ, hμs, hμw, hμU, _⟩ := extend_fpf_invol_pair hws.symm hs_notU hw_notU μ' hμ'_out
      have hfpf : ∀ x, μ.val x ≠ x := fun x ↦ by
        by_cases hxs : x = s; · subst hxs; rw [hμs]; exact hws
        by_cases hxw : x = w; · subst hxw; rw [hμw]; exact hws.symm
        have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩⟩
        rw [hμU x hxU]; exact (hμ'_in x hxU).2
      have hU_bot_s : ∀ x ∈ U, IsStrictBottom p x s := fun x hxU ↦ by
        have hxw : x ≠ w := (Finset.mem_erase.mp hxU).1
        have hxs : x ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1
        exact (hs_all x hxs).resolve_left fun h ↦ hxw (isStrictBottom_unique h hbot_sw)
      refine ⟨μ, hacc_of_fpf μ hfpf, fun i j hblk ↦ ?_⟩
      obtain ⟨htop_ij, hbot_i⟩ := strong_pred2_block_imp_top_bottom (by omega) hc p μ hfpf hblk
      by_cases his : i = s
      · subst i
        have hjs : j ≠ s := htop_ij.1.symm
        have hjw : j ≠ w := isStrictTop_ne_isStrictBottom (by omega) htop_ij hbot_sw
        have hjU : j ∈ U := Finset.mem_erase.mpr ⟨hjw, Finset.mem_erase.mpr ⟨hjs, Finset.mem_univ _⟩⟩
        have hbot_js : IsStrictBottom p j s := hU_bot_s j hjU
        have hμj_inU : μ.val j ∈ U := by rw [hμU j hjU]; exact (hμ'_in j hjU).1
        have hμj_ne_s : μ.val j ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hμj_inU).2).1
        have hlt := rank_lt_of_tier_lt p c
          ((SimpleGraph.top_adj _ _).mpr (hfpf j).symm)
          ((SimpleGraph.top_adj _ _).mpr hjs) (hbot_js.2 (μ.val j) (hfpf j) hμj_ne_s)
        have hacc_j := hblk.2.2.2; omega
      · by_cases hiw : i = w
        · subst hiw; rw [hμw] at hbot_i
          rcases hw_safe with h1 | h2
          · exact h1 hbot_i
          · exact h2 j htop_ij
        · have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hiw, Finset.mem_erase.mpr ⟨his, Finset.mem_univ _⟩⟩
          have hbot_is := hU_bot_s i hiU
          have hμi_eq_s : μ.val i = s := isStrictBottom_unique hbot_i hbot_is
          rw [hμU i hiU] at hμi_eq_s
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hμ'_in i hiU).1).2).1 hμi_eq_s
    -- **Subcase B3:** EVERY `x ≠ s` has `IsStrictBottom p x s` AND a unique `IsStrictTop p x (best x)`!
    push_neg at hB1 hB2
    have hall_bot_s : ∀ x : Fin N, x ≠ s → IsStrictBottom p x s := by
      intro x hxs
      by_cases hsb : IsStrictBottom p s x
      · exact (hB2 x hxs hsb).1
      · exact (hs_all x hxs).resolve_left hsb
    have hall_top : ∀ x : Fin N, x ≠ s → ∃ b : Fin N, IsStrictTop p x b := by
      intro x hxs
      by_cases hsb : IsStrictBottom p s x
      · exact (hB2 x hxs hsb).2
      · exact hB1 x hxs hsb
    let best : Fin N → Fin N := fun x ↦
      if h : x ≠ s then (hall_top x h).choose else s
    have hbest_top : ∀ x : Fin N, x ≠ s → IsStrictTop p x (best x) := fun x hxs ↦ by
      dsimp only [best]; rw [dif_pos hxs]; exact (hall_top x hxs).choose_spec
    have hbest_ne_self : ∀ x : Fin N, x ≠ s → best x ≠ x := fun x hxs ↦ (hbest_top x hxs).1.symm
    have hbest_ne_s : ∀ x : Fin N, x ≠ s → best x ≠ s := fun x hxs ↦
      isStrictTop_ne_isStrictBottom (by omega) (hbest_top x hxs) (hall_bot_s x hxs)
    -- `univ.erase s` has ODD cardinality `N - 1`, so `best` is NOT a fixed-point-free involution on it!
    have hex_ninv : ∃ a ∈ (Finset.univ : Finset (Fin N)).erase s, best (best a) ≠ a := by
      by_contra hall_inv; push_neg at hall_inv
      have hev : Even ((Finset.univ : Finset (Fin N)).erase s).card :=
        even_card_of_fpf_invol (Finset.univ.erase s) best hall_inv
          (fun x hx ↦ Finset.mem_erase.mpr ⟨hbest_ne_s x (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩)
          (fun x hx ↦ hbest_ne_self x (Finset.mem_erase.mp hx).1)
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin] at hev
      rcases heven with ⟨m, rfl⟩; rcases hev with ⟨r, hr⟩; omega
    obtain ⟨a, ha_mem, ha_ninv⟩ := hex_ninv
    have has : a ≠ s := (Finset.mem_erase.mp ha_mem).1
    set b := best a
    set d := best b
    have hbs : b ≠ s := hbest_ne_s a has
    have hba : b ≠ a := hbest_ne_self a has
    have hds : d ≠ s := hbest_ne_s b hbs
    have hdb : d ≠ b := hbest_ne_self b hbs
    have hda : d ≠ a := ha_ninv
    -- Match `(s, a)`, `(b, d)`, and match the remaining `N - 4` vertices arbitrarily!
    let U : Finset (Fin N) := (((Finset.univ.erase s).erase a).erase b).erase d
    have hUeven : Even U.card := by
      have ha1 : a ∈ (Finset.univ : Finset (Fin N)).erase s := Finset.mem_erase.mpr ⟨has, Finset.mem_univ _⟩
      have hb1 : b ∈ ((Finset.univ : Finset (Fin N)).erase s).erase a :=
        Finset.mem_erase.mpr ⟨hba, Finset.mem_erase.mpr ⟨hbs, Finset.mem_univ _⟩⟩
      have hd1 : d ∈ (((Finset.univ : Finset (Fin N)).erase s).erase a).erase b :=
        Finset.mem_erase.mpr ⟨hdb, Finset.mem_erase.mpr ⟨hda, Finset.mem_erase.mpr ⟨hds, Finset.mem_univ _⟩⟩⟩
      rw [Finset.card_erase_of_mem hd1, Finset.card_erase_of_mem hb1,
        Finset.card_erase_of_mem ha1, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin]
      rcases heven with ⟨m, rfl⟩; exact ⟨m - 2, by omega⟩
    obtain ⟨μ0, hμ0_in, hμ0_out⟩ := exists_fpf_invol_on_even U hUeven
    have hb_notU : b ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hd_notU : d ∉ U := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    obtain ⟨μ1, h1b, h1d, h1U, h1out⟩ := extend_fpf_invol_pair hdb.symm hb_notU hd_notU μ0 hμ0_out
    have hs_not1 : s ∉ insert b (insert d U) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hbs.symm, hds.symm, fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2).1 rfl⟩
    have ha_not1 : a ∉ insert b (insert d U) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hba.symm, hda.symm, fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl⟩
    obtain ⟨μ, hμs, hμa, hμ1, _⟩ := extend_fpf_invol_pair has.symm hs_not1 ha_not1 μ1 h1out
    have hμb : μ.val b = d := by rw [hμ1 b (Finset.mem_insert_self _ _), h1b]
    have hμd : μ.val d = b := by rw [hμ1 d (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h1d]
    have hμU : ∀ x ∈ U, μ.val x = μ0.val x := fun x hx ↦ by
      rw [hμ1 x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)), h1U x hx]
    have hfpf : ∀ x, μ.val x ≠ x := fun x ↦ by
      by_cases hxs : x = s; · subst hxs; rw [hμs]; exact has
      by_cases hxa : x = a; · subst hxa; rw [hμa]; exact has.symm
      by_cases hxb : x = b; · subst hxb; rw [hμb]; exact hdb
      by_cases hxd : x = d; · subst hxd; rw [hμd]; exact hdb.symm
      have hxU : x ∈ U := Finset.mem_erase.mpr
        ⟨hxd, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩⟩⟩⟩
      rw [hμU x hxU]; exact (hμ0_in x hxU).2
    refine ⟨μ, hacc_of_fpf μ hfpf, fun i j hblk ↦ ?_⟩
    obtain ⟨htop_ij, hbot_i⟩ := strong_pred2_block_imp_top_bottom (by omega) hc p μ hfpf hblk
    by_cases his : i = s
    · subst i
      rw [hμs] at hbot_i
      have hjs : j ≠ s := htop_ij.1.symm
      have hja : j ≠ a := isStrictTop_ne_isStrictBottom (by omega) htop_ij hbot_i
      have hbot_js : IsStrictBottom p j s := hall_bot_s j hjs
      have hμj_ne_s : μ.val j ≠ s := fun h ↦ hja (by have := congrArg μ.val h; rwa [μ.2, hμs] at this)
      have hlt := rank_lt_of_tier_lt p c
        ((SimpleGraph.top_adj _ _).mpr (hfpf j).symm)
        ((SimpleGraph.top_adj _ _).mpr hjs) (hbot_js.2 (μ.val j) (hfpf j) hμj_ne_s)
      have hacc_j := hblk.2.2.2; omega
    · by_cases hia : i = a
      · subst hia
        have hjb : j = b := isStrictTop_unique htop_ij (hbest_top i has)
        subst hjb
        have hacc_b := hblk.2.2.2; rw [hμb] at hacc_b
        have hlt := rank_lt_of_tier_lt p c
          ((SimpleGraph.top_adj _ _).mpr hdb.symm)
          ((SimpleGraph.top_adj _ _).mpr hba) ((hbest_top b hbs).2 i hba.symm hda.symm)
        omega
      · have hbot_is := hall_bot_s i his
        have hμi_eq_s : μ.val i = s := isStrictBottom_unique hbot_i hbot_is
        have := congrArg μ.val hμi_eq_s; rw [μ.2, hμs] at this
        exact hia this

/-- **Theorem T4.5(a): Exact strong `k`-stability threshold on `K_N` under Convention (a) (`dense`):**
`1` for `N ≤ 2`, `3` for `N = 4`, `N - 1` for odd `N ≥ 3`, and `N - 2` for even `N ≥ 6`. -/
theorem strongCompleteThreshold_dense {N : ℕ} (hN : 1 ≤ N) :
    strongCompleteThreshold .dense N =
      if N ≤ 2 then 1 else if N = 4 then 3 else if Odd N then N - 1 else N - 2 := by
  split_ifs with h2 h4 hodd
  · exact strongCompleteThreshold_le_two .dense hN h2
  · subst h4; exact strongCompleteThreshold_dense_mid_four (Or.inl rfl)
  · exact strongCompleteThreshold_dense_mid_odd (Or.inl rfl) (by omega) hodd
  · have heven : Even N := (Nat.not_odd_iff_even).mp hodd
    have h6 : 6 ≤ N := by rcases heven with ⟨m, rfl⟩; omega
    exact le_antisymm
      (strongCompleteThreshold_dense_mid_even_le (Or.inl rfl) h6 heven)
      (strongCompleteThreshold_dense_mid_even_ge (Or.inl rfl) h6 heven)

/-- **Theorem T4.5(b): Exact strong `k`-stability threshold on `K_N` under Convention (d) (`midRank`):**
`1` for `N ≤ 2`, `3` for `N = 4`, `N - 1` for odd `N ≥ 3`, and `N - 2` for even `N ≥ 6`. -/
theorem strongCompleteThreshold_midRank {N : ℕ} (hN : 1 ≤ N) :
    strongCompleteThreshold .midRank N =
      if N ≤ 2 then 1 else if N = 4 then 3 else if Odd N then N - 1 else N - 2 := by
  split_ifs with h2 h4 hodd
  · exact strongCompleteThreshold_le_two .midRank hN h2
  · subst h4; exact strongCompleteThreshold_dense_mid_four (Or.inr rfl)
  · exact strongCompleteThreshold_dense_mid_odd (Or.inr rfl) (by omega) hodd
  · have heven : Even N := (Nat.not_odd_iff_even).mp hodd
    have h6 : 6 ≤ N := by rcases heven with ⟨m, rfl⟩; omega
    exact le_antisymm
      (strongCompleteThreshold_dense_mid_even_le (Or.inr rfl) h6 heven)
      (strongCompleteThreshold_dense_mid_even_ge (Or.inr rfl) h6 heven)

end StrongCompleteDenseMid

/-! ### Theorem T1.4 & T1.5: Non-Complete Graphs Achieving the Full Degree Bound Under `comp`, `maxRank`, and `midRank` -/

section WeakNonComplete

/-- **Theorem T1.4 (Triangle-Factor Theorem for `maxRank` and `midRank`):**
Let `G` be a finite `2r`-regular graph (`r ≥ 1`) containing a triangle `{a, b, c}` such that
`G \ {a, b, c}` admits a perfect matching `M` (expressed as an involution `M : Matching α`
matching every vertex outside `{a, b, c}` to an adjacent vertex outside `{a, b, c}`).
Then for both `c = .maxRank` and `c = .midRank`,
`tiesGraphThreshold c G = r + 1 = tiesDegreeThreshold c (2 * r)`. -/
theorem tiesGraphThreshold_triangle_factor {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hreg : ∀ v : α, G.degree v = 2 * r)
    {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (M : Matching α)
    (hM : ∀ x : α, x ∉ ({a, b, c} : Finset α) →
      G.Adj x (M.val x) ∧ M.val x ∉ ({a, b, c} : Finset α))
    {conv : TieConvention} (hconv : conv = .maxRank ∨ conv = .midRank) :
    tiesGraphThreshold conv G = r + 1 := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ca : c ≠ a := hca.ne
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree conv G (Δ := 2 * r) (fun v ↦ (hreg v).le)
    omega
  · refine le_tiesGraphThreshold fun k hk hbound ↦ ?_
    by_contra hlt
    have hkr : k ≤ r := by omega
    have hexS : ∀ u u_next u_prev : α, G.Adj u u_next → G.Adj u u_prev → u_next ≠ u_prev →
        ∃ S : Finset α, S ⊆ ((G.neighborFinset u).erase u_next).erase u_prev ∧ S.card = r - 1 := by
      intro u un up hun hup hnp
      refine Finset.exists_subset_card_eq ?_
      have h1 : un ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hun
      have h2 : up ∈ (G.neighborFinset u).erase un :=
        Finset.mem_erase.mpr ⟨hnp.symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr hup⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      omega
    obtain ⟨Sa, hSa_sub, hSa_card⟩ := hexS a b c hab hca.symm hne_bc
    obtain ⟨Sb, hSb_sub, hSb_card⟩ := hexS b c a hbc hab.symm hne_ca
    obtain ⟨Sc, hSc_sub, hSc_card⟩ := hexS c a b hca hbc.symm hne_ab
    let coreTier (un up : α) (S : Finset α) (w : α) : ℕ :=
      if w = un then 0 else if w ∈ S then 1 else if w = up then 2 else 3
    let p : TieProfile G := ⟨fun u w ↦
      if u = a then coreTier b c Sa w
      else if u = b then coreTier c a Sb w
      else if u = c then coreTier a b Sc w
      else if w = M.val u then 0 else 1⟩
    obtain ⟨μ, hμ_k⟩ := hbound p
    have hμ : p.IsKStable conv r μ := hμ_k.mono hkr
    have hcore_ranks : ∀ (u un up : α) (S : Finset α),
        G.Adj u un → G.Adj u up → un ≠ up →
        S ⊆ ((G.neighborFinset u).erase un).erase up → S.card = r - 1 →
        (∀ w, p.tier u w = coreTier un up S w) →
        p.rankMax u un = 1 ∧ p.rankMid2 u un = 2 ∧
        p.rankMax u up = r + 1 ∧ p.rankMid2 u up = 2 * r + 2 := by
      intro u un up S hun hup hnp hS_sub hS_card htier
      have hun_N : un ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hun
      have hup_N : up ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hup
      have hS_N : S ⊆ G.neighborFinset u :=
        hS_sub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hun_notS : un ∉ S := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hS_sub h)).2).1 rfl
      have hup_notS : up ∉ S := fun h ↦
        (Finset.mem_erase.mp (hS_sub h)).1 rfl
      have hlt0 : (G.neighborFinset u).filter (fun w ↦ p.tier u w < 0) = ∅ := by
        ext w; simp
      have hle0 : (G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ 0) = {un} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton, htier, coreTier]
        constructor
        · rintro ⟨_, hw⟩
          split_ifs at hw with h1 h2 h3 <;> first | exact h1 | omega
        · rintro rfl; exact ⟨hun_N, by simp⟩
      have hlt2 : (G.neighborFinset u).filter (fun w ↦ p.tier u w < 2) = insert un S := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, htier, coreTier]
        constructor
        · rintro ⟨_, hw⟩
          split_ifs at hw with h1 h2 h3
          · exact Or.inl h1
          · exact Or.inr h2
          · omega
          · omega
        · rintro (rfl | hw)
          · exact ⟨hun_N, by simp⟩
          · have hwn : w ≠ un := fun heq ↦ hun_notS (heq ▸ hw)
            exact ⟨hS_N hw, by rw [if_neg hwn, if_pos hw]; omega⟩
      have hle2 : (G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ 2) = insert up (insert un S) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, htier, coreTier]
        constructor
        · rintro ⟨_, hw⟩
          split_ifs at hw with h1 h2 h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3
          · omega
        · rintro (rfl | rfl | hw)
          · exact ⟨hup_N, by rw [if_neg hnp.symm, if_neg hup_notS, if_pos rfl]⟩
          · exact ⟨hun_N, by simp⟩
          · have hwn : w ≠ un := fun heq ↦ hun_notS (heq ▸ hw)
            exact ⟨hS_N hw, by rw [if_neg hwn, if_pos hw]; omega⟩
      have htier_un : p.tier u un = 0 := by rw [htier]; dsimp only [coreTier]; rw [if_pos rfl]
      have htier_up : p.tier u up = 2 := by
        rw [htier]; dsimp only [coreTier]; rw [if_neg hnp.symm, if_neg hup_notS, if_pos rfl]
      have hrc_un : p.rankComp u un = 1 := by
        unfold TieProfile.rankComp; rw [if_pos hun, htier_un, hlt0]; simp
      have hrm_un : p.rankMax u un = 1 := by
        unfold TieProfile.rankMax; rw [if_pos hun, htier_un, hle0]; simp
      have hrc_up : p.rankComp u up = r + 1 := by
        unfold TieProfile.rankComp
        rw [if_pos hup, htier_up, hlt2, Finset.card_insert_of_notMem hun_notS, hS_card]; omega
      have hrm_up : p.rankMax u up = r + 1 := by
        unfold TieProfile.rankMax
        rw [if_pos hup, htier_up, hle2,
          Finset.card_insert_of_notMem (by simp [hnp.symm, hup_notS]),
          Finset.card_insert_of_notMem hun_notS, hS_card]; omega
      exact ⟨hrm_un, by unfold TieProfile.rankMid2; omega, hrm_up, by unfold TieProfile.rankMid2; omega⟩
    have houter_forced : ∀ x : α, x ∉ ({a, b, c} : Finset α) → μ.val x = M.val x := by
      intro x hx_out
      by_contra hne_μ
      set y := M.val x
      have ⟨hxy_adj, hy_out⟩ := hM x hx_out
      have hMy : M.val y = x := M.2 x
      have houter_ranks : ∀ z : α, z ∉ ({a, b, c} : Finset α) →
          p.rankMax z (M.val z) = 1 ∧ p.rankMid2 z (M.val z) = 2 ∧
          (∀ w : α, w ≠ M.val z → 2 * r ≤ p.rankMax z w ∧ 2 * r + 2 ≤ p.rankMid2 z w) := by
        intro z hz_out
        have hza : z ≠ a := fun h ↦ hz_out (by simp [h])
        have hzb : z ≠ b := fun h ↦ hz_out (by simp [h])
        have hzc : z ≠ c := fun h ↦ hz_out (by simp [h])
        have htz : ∀ w, p.tier z w = if w = M.val z then 0 else 1 := fun w ↦ by
          change (if z = a then _ else if z = b then _ else if z = c then _ else _) = _
          rw [if_neg hza, if_neg hzb, if_neg hzc]
        have hz_adj := (hM z hz_out).1
        have hMz_N : M.val z ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hz_adj
        have hrc0 : p.rankComp z (M.val z) = 1 := by
          unfold TieProfile.rankComp; rw [if_pos hz_adj, htz, if_pos rfl]
          have : (G.neighborFinset z).filter (fun w ↦ p.tier z w < 0) = ∅ := by ext w; simp
          rw [this]; simp
        have hrm0 : p.rankMax z (M.val z) = 1 := by
          unfold TieProfile.rankMax; rw [if_pos hz_adj, htz, if_pos rfl]
          have : (G.neighborFinset z).filter (fun w ↦ p.tier z w ≤ 0) = {M.val z} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_singleton, htz]
            constructor
            · rintro ⟨_, hw⟩; split_ifs at hw with h <;> [exact h; omega]
            · rintro rfl; exact ⟨hMz_N, by simp⟩
          rw [this]; simp
        refine ⟨hrm0, by unfold TieProfile.rankMid2; omega, fun w hw ↦ ?_⟩
        by_cases hzw : G.Adj z w
        · have htw : p.tier z w = 1 := by rw [htz, if_neg hw]
          have hrc1 : p.rankComp z w = 2 := by
            unfold TieProfile.rankComp; rw [if_pos hzw, htw]
            have : (G.neighborFinset z).filter (fun u ↦ p.tier z u < 1) = {M.val z} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_singleton, htz]
              constructor
              · rintro ⟨_, hu⟩; split_ifs at hu with h <;> [exact h; omega]
              · rintro rfl; exact ⟨hMz_N, by simp⟩
            rw [this]; simp
          have hrm1 : p.rankMax z w = 2 * r := by
            unfold TieProfile.rankMax; rw [if_pos hzw, htw]
            have : (G.neighborFinset z).filter (fun u ↦ p.tier z u ≤ 1) = G.neighborFinset z := by
              ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp, htz]
              intro _; split_ifs <;> omega
            rw [this, SimpleGraph.card_neighborFinset_eq_degree, hreg z]
          exact ⟨by omega, by unfold TieProfile.rankMid2; omega⟩
        · have hrc1 : p.rankComp z w = 2 * r + 1 := by
            unfold TieProfile.rankComp; rw [if_neg hzw, hreg z]
          have hrm1 : p.rankMax z w = 2 * r + 1 := by
            unfold TieProfile.rankMax; rw [if_neg hzw, hreg z]
          exact ⟨by omega, by unfold TieProfile.rankMid2; omega⟩
      obtain ⟨hx_m0, hx_d0, hx_other⟩ := houter_ranks x hx_out
      obtain ⟨hy_m0, hy_d0, hy_other⟩ := houter_ranks y hy_out
      change p.rankMax x y = 1 at hx_m0
      change p.rankMid2 x y = 2 at hx_d0
      rw [hMy] at hy_m0 hy_d0 hy_other
      have hμy_ne : μ.val y ≠ x := fun h ↦
        hne_μ (by have := congrArg μ.val h; rw [μ.2] at this; exact this.symm)
      have ⟨hx_m1, hx_d1⟩ := hx_other (μ.val x) hne_μ
      have ⟨hy_m1, hy_d1⟩ := hy_other (μ.val y) hμy_ne
      exact hμ.2 x y ⟨hxy_adj, hne_μ,
        by rcases hconv with rfl | rfl <;> dsimp [TieProfile.rank, TieProfile.scaleK] <;> omega,
        by rcases hconv with rfl | rfl <;> dsimp [TieProfile.rank, TieProfile.scaleK] <;> omega⟩
    have hcore_closed : ∀ u ∈ ({a, b, c} : Finset α), μ.val u ∈ ({a, b, c} : Finset α) := by
      intro u hu
      by_contra hnot
      have h1 := houter_forced (μ.val u) hnot
      rw [μ.2 u] at h1
      have h2 := (hM (μ.val u) hnot).2
      rw [← h1] at h2
      exact h2 hu
    have hcard3 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ca.symm]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
    obtain ⟨u0, hu0_mem, hu0_out⟩ := exists_unmatched_in_odd ({a, b, c} : Finset α)
      (by rw [hcard3]; exact ⟨1, rfl⟩) μ
    have hu0_fix : μ.val u0 = u0 := hu0_out.resolve_right (fun h ↦ h (hcore_closed u0 hu0_mem))
    have hblock_core : ∀ (u un up : α) (Su Sp : Finset α),
        G.Adj u un → G.Adj u up → G.Adj up un → un ≠ up → u ≠ up →
        Su ⊆ ((G.neighborFinset u).erase un).erase up → Su.card = r - 1 →
        Sp ⊆ ((G.neighborFinset up).erase u).erase un → Sp.card = r - 1 →
        (∀ w, p.tier u w = coreTier un up Su w) →
        (∀ w, p.tier up w = coreTier u un Sp w) →
        μ.val u = u → μ.val up ∈ ({a, b, c} : Finset α) →
        ({a, b, c} : Finset α) = {u, un, up} → False := by
      intro u un up Su Sp hun hup hpn hnp hup_ne hSu_sub hSu_card hSp_sub hSp_card htu htp hfix hμp hset
      obtain ⟨_, _, hu_mp, hu_dp⟩ := hcore_ranks u un up Su hun hup hnp hSu_sub hSu_card htu
      obtain ⟨hp_mu, hp_du, hp_mn, hp_dn⟩ := hcore_ranks up u un Sp hup.symm hpn hun.ne hSp_sub hSp_card htp
      have hu_ms : p.rankMax u u = 2 * r + 1 := by rw [TieProfile.rankMax_self, hreg u]
      have hu_ds : p.rankMid2 u u = 4 * r + 2 := by rw [TieProfile.rankMid2_self, hreg u]; omega
      have hp_ms : p.rankMax up up = 2 * r + 1 := by rw [TieProfile.rankMax_self, hreg up]
      have hp_ds : p.rankMid2 up up = 4 * r + 2 := by rw [TieProfile.rankMid2_self, hreg up]; omega
      have hμp_ne_u : μ.val up ≠ u := fun h ↦ by
        have := congrArg μ.val h; rw [μ.2, hfix] at this; exact hup_ne this.symm
      rw [hset] at hμp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hμp
      have hμp_bound : r + 1 ≤ p.rankMax up (μ.val up) ∧ 2 * r + 2 ≤ p.rankMid2 up (μ.val up) := by
        rcases hμp with h1 | h2 | h3
        · exact absurd h1 hμp_ne_u
        · rw [h2]; exact ⟨by omega, by omega⟩
        · rw [h3]; exact ⟨by omega, by omega⟩
      exact hμ.2 up u ⟨hup.symm, hμp_ne_u,
        by rcases hconv with rfl | rfl <;> dsimp [TieProfile.rank, TieProfile.scaleK] <;> omega,
        by rcases hconv with rfl | rfl <;> dsimp [TieProfile.rank, TieProfile.scaleK] <;> rw [hfix] <;> omega⟩
    have hta : ∀ w, p.tier a w = coreTier b c Sa w := fun w ↦ by
      change (if a = a then _ else _) = _; rw [if_pos rfl]
    have htb : ∀ w, p.tier b w = coreTier c a Sb w := fun w ↦ by
      change (if b = a then _ else if b = b then _ else _) = _; rw [if_neg hne_ab.symm, if_pos rfl]
    have htc : ∀ w, p.tier c w = coreTier a b Sc w := fun w ↦ by
      change (if c = a then _ else if c = b then _ else if c = c then _ else _) = _
      rw [if_neg hne_ca, if_neg hne_bc.symm, if_pos rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu0_mem
    rcases hu0_mem with hu0a | hu0b | hu0c
    · rw [hu0a] at hu0_fix
      exact hblock_core a b c Sa Sc hab hca.symm hbc.symm hne_bc hne_ca.symm
        hSa_sub hSa_card hSc_sub hSc_card hta htc hu0_fix
        (hcore_closed c (by simp)) rfl
    · rw [hu0b] at hu0_fix
      have hset_bca : ({a, b, c} : Finset α) = {b, c, a} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
               fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
      exact hblock_core b c a Sb Sa hbc hab.symm hca.symm hne_ca hne_ab.symm
        hSb_sub hSb_card hSa_sub hSa_card htb hta hu0_fix
        (hcore_closed a (by simp)) hset_bca
    · rw [hu0c] at hu0_fix
      have hset_cab : ({a, b, c} : Finset α) = {c, a, b} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
               fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
      exact hblock_core c a b Sc Sb hca hbc.symm hab.symm hne_ab hne_bc.symm
        hSc_sub hSc_card hSb_sub hSb_card htc htb hu0_fix
        (hcore_closed b (by simp)) hset_cab

/-- The complete tripartite graph `K_{r,r,r}` on `Fin 3 × Fin r`: two vertices are adjacent iff
they lie in different parts. For `r ≥ 2`, `K_{r,r,r}` is `2r`-regular, non-complete, and has
clique number `3`. -/
def completeTripartite (r : ℕ) : SimpleGraph (Fin 3 × Fin r) where
  Adj u v := u.1 ≠ v.1
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance completeTripartite_decidableRel (r : ℕ) :
    DecidableRel (completeTripartite r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

theorem tiesCompleteTripartite_degree (r : ℕ) (u : Fin 3 × Fin r) :
    (completeTripartite r).degree u = 2 * r := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (completeTripartite r).neighborFinset u =
      ((Finset.univ : Finset (Fin 3)).erase u.1) ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext ⟨p, j⟩
    simp [SimpleGraph.mem_neighborFinset, completeTripartite, ne_comm]
  rw [heq, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ u.1),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

theorem completeTripartite_ne_top {r : ℕ} (hr : 2 ≤ r) :
    completeTripartite r ≠ ⊤ := by
  intro heq
  have hne : ((0 : Fin 3), (⟨0, by omega⟩ : Fin r)) ≠ ((0 : Fin 3), (⟨1, by omega⟩ : Fin r)) := by
    intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this
  have hadj : (completeTripartite r).Adj (0, ⟨0, by omega⟩) (0, ⟨1, by omega⟩) := by
    rw [heq]; exact (SimpleGraph.top_adj _ _).mpr hne
  exact hadj rfl

/-- Cyclic 2-tier profile on `K_{r,r,r}`: vertices in part `p` place all `r` vertices of part
`(p + 1) % 3` in tier `0` and all `r` vertices of part `(p + 2) % 3` in tier `1`. -/
private def cyclicTripartiteProfile (r : ℕ) : TieProfile (completeTripartite r) where
  tier u v := if v.1 = u.1 + 1 then 0 else 1

/-- **Theorem T1.5(a): Under Convention (b) (`comp`), `K_{r,r,r}` achieves the full degree bound
`r + 1 = (Δ + 2) / 2` for every odd `r ≥ 1`.** -/
theorem tiesGraphThreshold_comp_tripartite {r : ℕ} (hodd : Odd r) :
    tiesGraphThreshold .comp (completeTripartite r) = r + 1 := by
  have hr : 1 ≤ r := by rcases hodd with ⟨t, rfl⟩; omega
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .comp (completeTripartite r) (Δ := 2 * r)
      (fun v ↦ (tiesCompleteTripartite_degree r v).le)
    omega
  · refine le_tiesGraphThreshold fun k hk hbound ↦ ?_
    by_contra hlt
    have hkr : k ≤ r := by omega
    let p := cyclicTripartiteProfile r
    obtain ⟨μ, hμ_k⟩ := hbound p
    have hμ : p.IsKStable .comp r μ := hμ_k.mono hkr
    have hcard_odd : Odd (Finset.univ : Finset (Fin 3 × Fin r)).card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rcases hodd with ⟨t, rfl⟩; exact ⟨3 * t + 1, by omega⟩
    obtain ⟨u, _, hu_out⟩ := exists_unmatched_in_odd (Finset.univ : Finset (Fin 3 × Fin r)) hcard_odd μ
    have hu_fix : μ.val u = u := hu_out.resolve_right (fun h ↦ h (Finset.mem_univ _))
    have hfin3_ne1 : ∀ q : Fin 3, q ≠ q + 1 := by decide
    have hfin3_ne2 : ∀ q : Fin 3, q ≠ q + 2 := by decide
    have hfin3_21 : ∀ q : Fin 3, q + 2 ≠ q + 1 := by decide
    have hfin3_2p1 : ∀ q : Fin 3, q = (q + 2) + 1 := by decide
    have hrc_next : ∀ x y : Fin 3 × Fin r, y.1 = x.1 + 1 → p.rankComp x y = 1 := by
      intro x y hxy
      have hadj : (completeTripartite r).Adj x y := by
        show x.1 ≠ y.1; rw [hxy]; exact hfin3_ne1 x.1
      unfold TieProfile.rankComp
      rw [if_pos hadj]
      have hty : p.tier x y = 0 := if_pos hxy
      rw [hty]
      have : ((completeTripartite r).neighborFinset x).filter (fun w ↦ p.tier x w < 0) = ∅ := by
        ext w; simp
      rw [this]; simp
    have hrc_prev : ∀ x y : Fin 3 × Fin r, y.1 = x.1 + 2 → p.rankComp x y = r + 1 := by
      intro x y hxy
      have hadj : (completeTripartite r).Adj x y := by
        show x.1 ≠ y.1; rw [hxy]; exact hfin3_ne2 x.1
      have hne1 : y.1 ≠ x.1 + 1 := by rw [hxy]; exact hfin3_21 x.1
      unfold TieProfile.rankComp
      rw [if_pos hadj]
      have hty : p.tier x y = 1 := if_neg hne1
      rw [hty]
      have hfilt : ((completeTripartite r).neighborFinset x).filter (fun w ↦ p.tier x w < 1) =
          ({x.1 + 1} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin r)) := by
        ext ⟨q, j⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, completeTripartite,
          Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true, p,
          cyclicTripartiteProfile]
        constructor
        · rintro ⟨_, hq⟩
          split_ifs at hq with h <;> [exact h; omega]
        · rintro rfl
          exact ⟨hfin3_ne1 x.1, by simp⟩
      rw [hfilt, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
    let C : Finset (Fin 3 × Fin r) := ({u.1 + 2} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin r))
    let A' : Finset (Fin 3 × Fin r) := (({u.1} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin r))).erase u
    have hmaps : Set.MapsTo μ.val (C : Set (Fin 3 × Fin r)) (A' : Set (Fin 3 × Fin r)) := by
      intro v hvC
      simp only [Finset.mem_coe, C, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, and_true] at hvC
      have hv_next_u : u.1 = v.1 + 1 := by rw [hvC]; exact hfin3_2p1 u.1
      have hvu_adj : (completeTripartite r).Adj v u := by
        show v.1 ≠ u.1; rw [hvC]; exact (hfin3_ne2 u.1).symm
      have hμv_ne_u : μ.val v ≠ u := fun h ↦ by
        have := congrArg μ.val h; rw [μ.2, hu_fix] at this; exact hvu_adj (congrArg Prod.fst this)
      have hμv_part : (μ.val v).1 = u.1 := by
        by_contra hne_part
        have hrv_μ : r + 1 ≤ p.rankComp v (μ.val v) := by
          by_cases hadj : (completeTripartite r).Adj v (μ.val v)
          · have hprev : (μ.val v).1 = v.1 + 2 := by
              have hne_v : (μ.val v).1 ≠ v.1 := hadj.symm
              revert hne_part hne_v hvC
              generalize (μ.val v).1 = q; generalize v.1 = pv; generalize u.1 = pu
              fin_cases pu <;> fin_cases pv <;> fin_cases q <;> decide
            rw [hrc_prev v (μ.val v) hprev]
          · unfold TieProfile.rankComp; rw [if_neg hadj, tiesCompleteTripartite_degree]; omega
        have hrv_u := hrc_next v u hv_next_u
        have hru_v := hrc_prev u v hvC
        have hru_u : p.rankComp u u = 2 * r + 1 := by
          rw [TieProfile.rankComp_self, tiesCompleteTripartite_degree]
        exact hμ.2 u v ⟨hvu_adj.symm, by rw [hu_fix]; exact hvu_adj.symm.ne,
          by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hu_fix]; omega,
          by dsimp [TieProfile.rank, TieProfile.scaleK]; omega⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨hμv_ne_u, Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hμv_part, Finset.mem_univ _⟩⟩)
    have hinj : Set.InjOn μ.val (C : Set (Fin 3 × Fin r)) := fun x _ y _ h ↦ by
      have := congrArg μ.val h; rwa [μ.2, μ.2] at this
    have hle := Finset.card_le_card_of_injOn μ.val hmaps hinj
    have hCcard : C.card = r := by simp [C]
    have hA'card : A'.card = r - 1 := by
      have hu_in : u ∈ ({u.1} : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin r)) :=
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hu_in, Finset.card_product, Finset.card_singleton,
        Finset.card_univ, Fintype.card_fin]; omega
    omega

/-- Underlying involution for the outer perfect matching on `K_{2t+1, 2t+1, 2t+1} \ {(0,0), (1,0), (2,0)}`. -/
private def tripartiteOuterFun (t : ℕ) : Fin 3 × Fin (2 * t + 1) → Fin 3 × Fin (2 * t + 1)
  | (p, j) =>
    if j.val = 0 then (p, j)
    else if h1 : j.val ≤ t then
      match p.val with
      | 0 => (1, j)
      | 1 => (0, j)
      | _ => (1, ⟨j.val + t, by omega⟩)
    else
      match p.val with
      | 0 => (2, j)
      | 1 => (2, ⟨j.val - t, by have := j.isLt; omega⟩)
      | _ => (0, j)

private theorem tripartiteOuterFun_invol (t : ℕ) (x : Fin 3 × Fin (2 * t + 1)) :
    tripartiteOuterFun t (tripartiteOuterFun t x) = x := by
  rcases x with ⟨p, j⟩
  have hlt := j.isLt
  fin_cases p <;> by_cases h0 : j.val = 0 <;> by_cases h1 : j.val ≤ t
  · simp [tripartiteOuterFun, h0]
  · omega
  · simp [tripartiteOuterFun, h0, h1]
  · simp [tripartiteOuterFun, h0, h1]
  · simp [tripartiteOuterFun, h0]
  · omega
  · simp [tripartiteOuterFun, h0, h1]
  · simp only [tripartiteOuterFun, h0, h1, ↓reduceIte, ↓reduceDIte]
    have h0' : j.val - t ≠ 0 := by omega
    have h1' : j.val - t ≤ t := by omega
    simp only [h0', h1', ↓reduceIte, ↓reduceDIte]
    ext
    · rfl
    · dsimp; omega
  · simp [tripartiteOuterFun, h0]
  · omega
  · simp only [tripartiteOuterFun, h0, h1, ↓reduceIte, ↓reduceDIte]
    have h0' : j.val + t ≠ 0 := by omega
    have h1' : ¬ (j.val + t ≤ t) := by omega
    simp only [h0', h1', ↓reduceIte, ↓reduceDIte]
    ext
    · rfl
    · dsimp; omega
  · simp [tripartiteOuterFun, h0, h1]

/-- Explicit outer perfect matching on `K_{2t+1, 2t+1, 2t+1} \ {(0,0), (1,0), (2,0)}`. -/
private def tripartiteOuterMatching (t : ℕ) : Matching (Fin 3 × Fin (2 * t + 1)) :=
  ⟨⟨tripartiteOuterFun t, tripartiteOuterFun t, tripartiteOuterFun_invol t, tripartiteOuterFun_invol t⟩,
   tripartiteOuterFun_invol t⟩

/-- **Theorem T1.5(b): Under `maxRank` and `midRank`, `K_{r,r,r}` achieves the full degree bound
`r + 1 = (Δ + 2) / 2` for every odd `r ≥ 1`.** -/
theorem tiesGraphThreshold_maxRank_midRank_tripartite {r : ℕ} (hodd : Odd r)
    {c : TieConvention} (hc : c = .maxRank ∨ c = .midRank) :
    tiesGraphThreshold c (completeTripartite r) = r + 1 := by
  rcases hodd with ⟨t, rfl⟩
  let a : Fin 3 × Fin (2 * t + 1) := (0, ⟨0, by omega⟩)
  let b : Fin 3 × Fin (2 * t + 1) := (1, ⟨0, by omega⟩)
  let d : Fin 3 × Fin (2 * t + 1) := (2, ⟨0, by omega⟩)
  refine tiesGraphThreshold_triangle_factor (completeTripartite (2 * t + 1)) (by omega)
    (tiesCompleteTripartite_degree (2 * t + 1)) (a := a) (b := b) (c := d)
    (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide) (show (2 : Fin 3) ≠ 0 by decide)
    (tripartiteOuterMatching t) ?_ hc
  intro ⟨p, j⟩ hnot
  have hj0 : j.val ≠ 0 := by
    intro h0
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h0
    rw [hj_eq] at hnot
    fin_cases p <;> exact hnot (by simp [a, b, d])
  have hnot_mem : ∀ (q : Fin 3) (k : Fin (2 * t + 1)), k.val ≠ 0 →
      (q, k) ∉ ({a, b, d} : Finset (Fin 3 × Fin (2 * t + 1))) := by
    intro q k hk hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, a, b, d] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact hk (congrArg Fin.val h)
  change (completeTripartite (2 * t + 1)).Adj (p, j) (tripartiteOuterFun t (p, j)) ∧
    tripartiteOuterFun t (p, j) ∉ ({a, b, d} : Finset (Fin 3 × Fin (2 * t + 1)))
  fin_cases p <;> by_cases h1 : j.val ≤ t <;>
    simp only [tripartiteOuterFun, hj0, h1, ↓reduceIte, ↓reduceDIte, completeTripartite]
  · exact ⟨by decide, hnot_mem _ _ hj0⟩
  · exact ⟨by decide, hnot_mem _ _ hj0⟩
  · exact ⟨by decide, hnot_mem _ _ hj0⟩
  · exact ⟨by decide, hnot_mem _ _ (by dsimp; omega)⟩
  · exact ⟨by decide, hnot_mem _ _ (by dsimp; omega)⟩
  · exact ⟨by decide, hnot_mem _ _ hj0⟩

/-- **Corollary T1.5: For all three non-dense conventions `c ∈ {.comp, .maxRank, .midRank}` and
every odd `r ≥ 1`, the `2r`-regular complete tripartite graph `K_{r,r,r}` (non-complete for
`r ≥ 3`, with clique number `3`) attains the exact global degree threshold
`tiesDegreeThreshold c (2 * r) = r + 1`.** -/
theorem tiesGraphThreshold_tripartite_eq_degree {r : ℕ} (hodd : Odd r)
    {c : TieConvention} (hc : c ≠ .dense) :
    tiesGraphThreshold c (completeTripartite r) = tiesDegreeThreshold c (2 * r) := by
  rw [tiesDegreeThreshold_eq]
  have hval : (2 * r + 2) / 2 = r + 1 := by omega
  rw [hval]
  cases c with
  | dense => exact absurd rfl hc
  | comp => exact tiesGraphThreshold_comp_tripartite hodd
  | maxRank => exact tiesGraphThreshold_maxRank_midRank_tripartite hodd (Or.inl rfl)
  | midRank => exact tiesGraphThreshold_maxRank_midRank_tripartite hodd (Or.inr rfl)

end WeakNonComplete

/-! ### Lemma E2b (Audit 2 Finding 4): Strong `1`-Stability Equals Classical Irving (1994) Strong Stability -/

section StrongOneEquiv

/-- Weak preference of `i` for neighbor `j` over `y` (where `y` is a neighbor or `i` itself). -/
def TieProfile.WeakPref {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : TieProfile G) (i j y : α) : Prop :=
  y = i ∨ (G.Adj i y ∧ p.tier i j ≤ p.tier i y)

/-- Classical Irving (1994) strong stability for preferences with ties: acceptable, and no edge
`{i, j}` with `μ i ≠ j` where one endpoint strictly prefers the other and the other weakly
prefers the first. -/
def TieProfile.IsStronglyStable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : TieProfile G) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, G.Adj i j → μ.val i ≠ j →
    ¬ (p.StrictPref i j (μ.val i) ∧ p.WeakPref j i (μ.val j))

theorem rank_le_iff_weakPref {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (P : TieProfile G) (c : TieConvention)
    {u v y : α} (huv : G.Adj u v) (hy : y = u ∨ G.Adj u y) :
    P.rank c u v ≤ P.rank c u y ↔ P.WeakPref u v y := by
  have hscale_pos : 1 ≤ TieProfile.scaleK c 1 := by cases c <;> simp [TieProfile.scaleK]
  constructor
  · intro hle
    rcases hy with rfl | huy
    · exact Or.inl rfl
    · right; refine ⟨huy, ?_⟩
      by_contra hlt
      have hgt : P.tier u y < P.tier u v := by omega
      have hstrict : P.StrictPref u y v := Or.inr ⟨huv, hgt⟩
      have hgap := (rank_add_scaleK_one_le_iff P c huy (Or.inr huv)).mpr hstrict
      omega
  · intro hweak
    rcases hweak with rfl | ⟨huy, htle⟩
    · have hgap := (rank_add_scaleK_one_le_iff P c huv (Or.inl rfl)).mpr (Or.inl rfl)
      omega
    · rcases lt_or_eq_of_le htle with hlt | heq
      · have hgap := (rank_add_scaleK_one_le_iff P c huv (Or.inr huy)).mpr (Or.inr ⟨huy, hlt⟩)
        omega
      · have hEq : P.rank c u v = P.rank c u y := by
          cases c <;> dsimp [TieProfile.rank, TieProfile.rankDense, TieProfile.rankComp,
            TieProfile.rankMax, TieProfile.rankMid2] <;> simp [huv, huy, heq]
        omega

/-- **Lemma E2b:** At `k = 1`, strong `k`-stability under ANY of the four rank conventions `c`
coincides with classical Irving (1994) strong stability (`TieProfile.IsStronglyStable`). -/
theorem isStrongKStable_one_iff_isStronglyStable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (c : TieConvention)
    (μ : Matching α) :
    p.IsStrongKStable c 1 μ ↔ p.IsStronglyStable μ := by
  constructor
  · rintro ⟨hacc, hnb⟩
    refine ⟨hacc, fun i j hadj hne ⟨hsp, hwp⟩ ↦ ?_⟩
    have hi := (rank_add_scaleK_one_le_iff p c hadj (hacc i)).mpr hsp
    have hj := (rank_le_iff_weakPref p c hadj.symm (hacc j)).mpr hwp
    exact hnb i j ⟨hadj, hne, hi, hj⟩
  · rintro ⟨hacc, hnb⟩
    refine ⟨hacc, fun i j ⟨hadj, hne, hi, hj⟩ ↦ ?_⟩
    have hsp := (rank_add_scaleK_one_le_iff p c hadj (hacc i)).mp hi
    have hwp := (rank_le_iff_weakPref p c hadj.symm (hacc j)).mp hj
    exact hnb i j hadj hne ⟨hsp, hwp⟩

end StrongOneEquiv

/-! ### Lemma E4: Subgraph Monotonicity and Disjoint-Union Decomposition (Weak and Strong, All 4 Conventions) -/

section SubgraphMono

/-- Extend a `TieProfile G` along an injective graph homomorphism `f : G → H`, placing every new
`H`-neighbor strictly below all `G`-neighbors (at tier `1 + sup_{w ∈ N_G(u)} p.tier u w`). -/
private noncomputable def extendTieProfile {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α → β) (p : TieProfile G) : TieProfile H where
  tier x y := by
    classical
    exact if hx : ∃ u : α, f u = x then
      let u := hx.choose
      if hy : ∃ v : α, f v = y ∧ G.Adj u v then
        p.tier u hy.choose
      else
        1 + (G.neighborFinset u).sup (p.tier u)
    else 0

/-- Restrict an acceptable matching `μ` on `H` back to `G` along an injective homomorphism `f`:
keep an edge `{u, v}` iff `G.Adj u v` and `μ (f u) = f v`. -/
private noncomputable def restrictMatching {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (f : α → β) (hf_inj : Function.Injective f) (μ : Matching β) : Matching α := by
  classical
  let g : α → α := fun u ↦
    if h : ∃ v : α, G.Adj u v ∧ μ.val (f u) = f v then h.choose else u
  have hg_invol : ∀ u, g (g u) = u := by
    intro u
    by_cases h1 : ∃ v : α, G.Adj u v ∧ μ.val (f u) = f v
    · have hg1 : g u = h1.choose := dif_pos h1
      rw [hg1]
      set v := h1.choose
      have ⟨huv, hμu⟩ := h1.choose_spec
      have h2 : ∃ w : α, G.Adj v w ∧ μ.val (f v) = f w :=
        ⟨u, huv.symm, by rw [← hμu, μ.2]⟩
      have hg2 : g v = h2.choose := dif_pos h2
      rw [hg2]
      have hspec := h2.choose_spec
      exact hf_inj (by rw [← hspec.2, ← hμu, μ.2])
    · have hg1 : g u = u := dif_neg h1
      rw [hg1, hg1]
  exact ⟨⟨g, g, hg_invol, hg_invol⟩, hg_invol⟩

private theorem extendTieProfile_rank_eq_and_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : α → β) (hf_inj : Function.Injective f) (hf_adj : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    (p : TieProfile G) (c : TieConvention) :
    (∀ u v : α, G.Adj u v → (extendTieProfile H f p).rank c (f u) (f v) = p.rank c u v) ∧
    (∀ u : α, ∀ z : β, (z = f u ∨ H.Adj (f u) z) →
      (¬ ∃ v : α, G.Adj u v ∧ z = f v) →
      p.rank c u u ≤ (extendTieProfile H f p).rank c (f u) z) := by
  classical
  let p' := extendTieProfile H f p
  have htier_adj : ∀ u v : α, G.Adj u v → p'.tier (f u) (f v) = p.tier u v := by
    intro u v huv
    dsimp only [p', extendTieProfile]
    have hx : ∃ u' : α, f u' = f u := ⟨u, rfl⟩
    rw [dif_pos hx]
    have hu_eq : hx.choose = u := hf_inj hx.choose_spec
    have hy : ∃ v' : α, f v' = f v ∧ G.Adj hx.choose v' := ⟨v, rfl, hu_eq.symm ▸ huv⟩
    rw [dif_pos hy]
    have hv_eq : hy.choose = v := hf_inj hy.choose_spec.1
    rw [hv_eq, hu_eq]
  have htier_new : ∀ u : α, ∀ z : β, (¬ ∃ v : α, G.Adj u v ∧ z = f v) →
      p'.tier (f u) z = 1 + (G.neighborFinset u).sup (p.tier u) := by
    intro u z hnot
    dsimp only [p', extendTieProfile]
    have hx : ∃ u' : α, f u' = f u := ⟨u, rfl⟩
    rw [dif_pos hx]
    have hu_eq : hx.choose = u := hf_inj hx.choose_spec
    have hny : ¬ ∃ v' : α, f v' = z ∧ G.Adj hx.choose v' := by
      rintro ⟨v', hv1, hv2⟩; exact hnot ⟨v', hu_eq ▸ hv2, hv1.symm⟩
    rw [dif_neg hny, hu_eq]
  have htier_lt_M : ∀ u v : α, G.Adj u v → p.tier u v < 1 + (G.neighborFinset u).sup (p.tier u) := by
    intro u v huv
    have hle : p.tier u v ≤ (G.neighborFinset u).sup (p.tier u) :=
      Finset.le_sup (f := p.tier u) ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv)
    omega
  have hN_sub : ∀ u : α, (G.neighborFinset u).image f ⊆ H.neighborFinset (f u) := by
    intro u y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hf_adj u v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv))
  have hdeg_le : ∀ u : α, G.degree u ≤ H.degree (f u) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    calc (G.neighborFinset u).card
        = ((G.neighborFinset u).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (H.neighborFinset (f u)).card := Finset.card_le_card (hN_sub u)
  -- Filter equalities for `G`-neighbors `v`.
  have hfilt_lt : ∀ u v : α, G.Adj u v →
      (H.neighborFinset (f u)).filter (fun w ↦ p'.tier (f u) w < p'.tier (f u) (f v)) =
        ((G.neighborFinset u).filter (fun w ↦ p.tier u w < p.tier u v)).image f := by
    intro u v huv
    rw [htier_adj u v huv]
    ext y; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huy, hlt⟩
      by_cases hex : ∃ w : α, G.Adj u w ∧ y = f w
      · obtain ⟨w, huw, rfl⟩ := hex
        rw [htier_adj u w huw] at hlt
        exact ⟨w, ⟨huw, hlt⟩, rfl⟩
      · rw [htier_new u y hex] at hlt
        have := htier_lt_M u v huv; omega
    · rintro ⟨w, ⟨huw, hlt⟩, rfl⟩
      exact ⟨hf_adj u w huw, by rw [htier_adj u w huw]; exact hlt⟩
  have hfilt_le : ∀ u v : α, G.Adj u v →
      (H.neighborFinset (f u)).filter (fun w ↦ p'.tier (f u) w ≤ p'.tier (f u) (f v)) =
        ((G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ p.tier u v)).image f := by
    intro u v huv
    rw [htier_adj u v huv]
    ext y; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huy, hle⟩
      by_cases hex : ∃ w : α, G.Adj u w ∧ y = f w
      · obtain ⟨w, huw, rfl⟩ := hex
        rw [htier_adj u w huw] at hle
        exact ⟨w, ⟨huw, hle⟩, rfl⟩
      · rw [htier_new u y hex] at hle
        have := htier_lt_M u v huv; omega
    · rintro ⟨w, ⟨huw, hle⟩, rfl⟩
      exact ⟨hf_adj u w huw, by rw [htier_adj u w huw]; exact hle⟩
  have hrc_eq : ∀ u v : α, G.Adj u v → p'.rankComp (f u) (f v) = p.rankComp u v := by
    intro u v huv
    unfold TieProfile.rankComp
    rw [if_pos (hf_adj u v huv), if_pos huv, hfilt_lt u v huv, Finset.card_image_of_injective _ hf_inj]
  have hrm_eq : ∀ u v : α, G.Adj u v → p'.rankMax (f u) (f v) = p.rankMax u v := by
    intro u v huv
    unfold TieProfile.rankMax
    rw [if_pos (hf_adj u v huv), if_pos huv, hfilt_le u v huv, Finset.card_image_of_injective _ hf_inj]
  have hrd_eq : ∀ u v : α, G.Adj u v → p'.rankDense (f u) (f v) = p.rankDense u v := by
    intro u v huv
    unfold TieProfile.rankDense
    rw [if_pos (hf_adj u v huv), if_pos huv, hfilt_lt u v huv, Finset.image_image]
    congr 2
    refine Finset.image_congr fun w hw ↦ ?_
    exact htier_adj u w ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hw).1)
  refine ⟨fun u v huv ↦ ?_, fun u z hz hnot ↦ ?_⟩
  · cases c with
    | dense => exact hrd_eq u v huv
    | comp => exact hrc_eq u v huv
    | maxRank => exact hrm_eq u v huv
    | midRank => dsimp [TieProfile.rank, TieProfile.rankMid2]; rw [hrc_eq u v huv, hrm_eq u v huv]
  · rcases hz with rfl | huz
    · -- `z = f u` (unmatched in `H`)
      cases c with
      | dense =>
        dsimp [TieProfile.rank]; rw [TieProfile.rankDense_self, TieProfile.rankDense_self]
        have hsub : (G.neighborFinset u).image (p.tier u) ⊆ (H.neighborFinset (f u)).image (p'.tier (f u)) := by
          intro t ht
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
          have huw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          exact Finset.mem_image.mpr ⟨f w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hf_adj u w huw),
            htier_adj u w huw⟩
        have := Finset.card_le_card hsub
        change 1 + _ ≤ 1 + (Finset.image (p'.tier (f u)) _).card; omega
      | comp =>
        dsimp [TieProfile.rank]; rw [TieProfile.rankComp_self, TieProfile.rankComp_self]
        have := hdeg_le u; omega
      | maxRank =>
        dsimp [TieProfile.rank]; rw [TieProfile.rankMax_self, TieProfile.rankMax_self]
        have := hdeg_le u; omega
      | midRank =>
        dsimp [TieProfile.rank]; rw [TieProfile.rankMid2_self, TieProfile.rankMid2_self]
        have := hdeg_le u; omega
    · -- `z` is a NEW neighbor of `f u` (`H.Adj (f u) z`, not in `f(N_G(u))`)
      have htz : p'.tier (f u) z = 1 + (G.neighborFinset u).sup (p.tier u) := htier_new u z hnot
      have hfilt_M : (H.neighborFinset (f u)).filter (fun w ↦ p'.tier (f u) w < p'.tier (f u) z) =
          (G.neighborFinset u).image f := by
        rw [htz]
        ext y; simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨huy, hlt⟩
          by_cases hex : ∃ w : α, G.Adj u w ∧ y = f w
          · obtain ⟨w, huw, rfl⟩ := hex; exact ⟨w, huw, rfl⟩
          · rw [htier_new u y hex] at hlt; omega
        · rintro ⟨w, huw, rfl⟩
          exact ⟨hf_adj u w huw, by rw [htier_adj u w huw]; exact htier_lt_M u w huw⟩
      have hrc_z : p.rankComp u u ≤ p'.rankComp (f u) z := by
        rw [TieProfile.rankComp_self]; unfold TieProfile.rankComp
        rw [if_pos huz, hfilt_M, Finset.card_image_of_injective _ hf_inj,
          SimpleGraph.card_neighborFinset_eq_degree]; omega
      have hrm_z : p.rankMax u u ≤ p'.rankMax (f u) z := by
        rw [TieProfile.rankMax_self]; unfold TieProfile.rankMax
        rw [if_pos huz]
        have hsub : insert z ((G.neighborFinset u).image f) ⊆
            (H.neighborFinset (f u)).filter (fun w ↦ p'.tier (f u) w ≤ p'.tier (f u) z) := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_image, SimpleGraph.mem_neighborFinset] at hy
          rcases hy with rfl | ⟨w, huw, rfl⟩
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huz, le_rfl⟩
          · exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hf_adj u w huw),
              by rw [htier_adj u w huw, htz]; exact (htier_lt_M u w huw).le⟩
        have hz_not : z ∉ (G.neighborFinset u).image f := by
          intro hm; obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hm
          exact hnot ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mp hw, heq.symm⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hz_not, Finset.card_image_of_injective _ hf_inj,
          SimpleGraph.card_neighborFinset_eq_degree] at hcard
        omega
      cases c with
      | dense =>
        dsimp [TieProfile.rank]; rw [TieProfile.rankDense_self]; unfold TieProfile.rankDense
        rw [if_pos huz, hfilt_M, Finset.image_image]
        have hEq : ((G.neighborFinset u).image (p'.tier (f u) ∘ f)) = (G.neighborFinset u).image (p.tier u) :=
          Finset.image_congr fun w hw ↦ htier_adj u w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        rw [hEq]
      | comp => exact hrc_z
      | maxRank => exact hrm_z
      | midRank =>
        exact Nat.add_le_add hrc_z hrm_z

/-- **Lemma E4(a) (Weak subgraph monotonicity, all 4 conventions):**
An injective graph homomorphism `G → H` implies `tiesGraphThreshold c G ≤ tiesGraphThreshold c H`. -/
theorem tiesGraphThreshold_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : TieConvention) (f : α → β) (hf_inj : Function.Injective f)
    (hf_adj : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    tiesGraphThreshold c G ≤ tiesGraphThreshold c H := by
  classical
  refine tiesGraphThreshold_le (tiesGraphThreshold_spec c H).1 fun p ↦ ?_
  obtain ⟨μ', hμ'⟩ := (tiesGraphThreshold_spec c H).2 (extendTieProfile H f p)
  let μ := restrictMatching G f hf_inj μ'
  have ⟨heq, hle⟩ := extendTieProfile_rank_eq_and_le f hf_inj hf_adj p c
  have hμ_spec : ∀ u : α, (μ.val u = u ∧ ¬ ∃ v : α, G.Adj u v ∧ μ'.val (f u) = f v) ∨
      (G.Adj u (μ.val u) ∧ μ'.val (f u) = f (μ.val u)) := by
    intro u
    dsimp only [μ, restrictMatching, Equiv.coe_fn_mk]
    split_ifs with h
    · exact Or.inr h.choose_spec
    · exact Or.inl ⟨rfl, h⟩
  have hacc : IsAcceptable G μ := fun u ↦ by
    rcases hμ_spec u with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hrk_le : ∀ u : α, p.rank c u (μ.val u) ≤ (extendTieProfile H f p).rank c (f u) (μ'.val (f u)) := by
    intro u
    rcases hμ_spec u with ⟨hfix, hnot⟩ | ⟨hadj, heqμ⟩
    · rw [hfix]; exact hle u (μ'.val (f u)) (hμ'.1 (f u)) hnot
    · rw [heqμ, heq u (μ.val u) hadj]
  refine ⟨μ, hacc, fun i j ⟨hij, hne, hi, hj⟩ ↦ ?_⟩
  have hμ'_ne : μ'.val (f i) ≠ f j := by
    intro heq'
    rcases hμ_spec i with ⟨_, hnot⟩ | ⟨_, heqμ⟩
    · exact hnot ⟨j, hij, heq'⟩
    · exact hne (hf_inj (heqμ.symm.trans heq'))
  have hri := heq i j hij
  have hrj := heq j i hij.symm
  have hli := hrk_le i
  have hlj := hrk_le j
  exact hμ'.2 (f i) (f j) ⟨hf_adj i j hij, hμ'_ne, by omega, by omega⟩

/-- **Lemma E4(b) (Edge-subgraph monotonicity, all 4 conventions):**
`G ≤ H → tiesGraphThreshold c G ≤ tiesGraphThreshold c H`. -/
theorem tiesGraphThreshold_mono {α : Type*} [Fintype α]
    {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : TieConvention) (hGH : G ≤ H) :
    tiesGraphThreshold c G ≤ tiesGraphThreshold c H :=
  tiesGraphThreshold_le_of_injective c id Function.injective_id fun _ _ h ↦ hGH h

/-- **Lemma E4(c) (Disjoint-union decomposition, all 4 conventions):**
`tiesGraphThreshold c (disjointUnion G H) = max (tiesGraphThreshold c G) (tiesGraphThreshold c H)`. -/
theorem tiesGraphThreshold_disjointUnion {α β : Type*} [Fintype α] [Fintype β]
    (c : TieConvention) (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    tiesGraphThreshold c (disjointUnion G H) =
      max (tiesGraphThreshold c G) (tiesGraphThreshold c H) := by
  classical
  apply le_antisymm
  · refine tiesGraphThreshold_le (lt_of_lt_of_le (tiesGraphThreshold_spec c G).1 (le_max_left _ _)) fun p ↦ ?_
    let pG : TieProfile G := ⟨fun u v ↦ p.tier (Sum.inl u) (Sum.inl v)⟩
    let pH : TieProfile H := ⟨fun u v ↦ p.tier (Sum.inr u) (Sum.inr v)⟩
    obtain ⟨μG, hμG_raw⟩ := (tiesGraphThreshold_spec c G).2 pG
    obtain ⟨μH, hμH_raw⟩ := (tiesGraphThreshold_spec c H).2 pH
    have hμG := hμG_raw.mono (le_max_left _ (tiesGraphThreshold c H))
    have hμH := hμH_raw.mono (le_max_right (tiesGraphThreshold c G) _)
    let fμ : α ⊕ β → α ⊕ β := Sum.map μG.val μH.val
    have hf_invol : ∀ x, fμ (fμ x) = x := fun x ↦ by
      cases x with
      | inl a => simp only [fμ, Sum.map_inl]; exact congrArg Sum.inl (μG.2 a)
      | inr b => simp only [fμ, Sum.map_inr]; exact congrArg Sum.inr (μH.2 b)
    let μ : Matching (α ⊕ β) := ⟨⟨fμ, fμ, hf_invol, hf_invol⟩, hf_invol⟩
    have hacc : IsAcceptable (disjointUnion G H) μ := fun x ↦ by
      cases x with
      | inl a =>
        rcases hμG.1 a with h | h
        · left; change Sum.inl (μG.val a) = Sum.inl a; rw [h]
        · right; exact h
      | inr b =>
        rcases hμH.1 b with h | h
        · left; change Sum.inr (μH.val b) = Sum.inr b; rw [h]
        · right; exact h
    have hN_inl : ∀ a : α, (disjointUnion G H).neighborFinset (Sum.inl a) =
        (G.neighborFinset a).image Sum.inl := by
      intro a; ext x; cases x with
      | inl a' => simp [SimpleGraph.mem_neighborFinset, disjointUnion]
      | inr b' => simp [SimpleGraph.mem_neighborFinset, disjointUnion]
    have hN_inr : ∀ b : β, (disjointUnion G H).neighborFinset (Sum.inr b) =
        (H.neighborFinset b).image Sum.inr := by
      intro b; ext x; cases x with
      | inl a' => simp [SimpleGraph.mem_neighborFinset, disjointUnion]
      | inr b' => simp [SimpleGraph.mem_neighborFinset, disjointUnion]
    have hdeg_inl : ∀ a : α, (disjointUnion G H).degree (Sum.inl a) = G.degree a := fun a ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hN_inl, Finset.card_image_of_injective _ Sum.inl_injective]
    have hdeg_inr : ∀ b : β, (disjointUnion G H).degree (Sum.inr b) = H.degree b := fun b ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hN_inr, Finset.card_image_of_injective _ Sum.inr_injective]
    have hrk_inl : ∀ a x : α, p.rank c (Sum.inl a) (Sum.inl x) = pG.rank c a x := by
      intro a x
      have hrc : p.rankComp (Sum.inl a) (Sum.inl x) = pG.rankComp a x := by
        unfold TieProfile.rankComp
        by_cases hadj : G.Adj a x
        · have hadj' : (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inl, Finset.filter_image,
            Finset.card_image_of_injective _ Sum.inl_injective]
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_neg hadj', if_neg hadj, hdeg_inl]
      have hrm : p.rankMax (Sum.inl a) (Sum.inl x) = pG.rankMax a x := by
        unfold TieProfile.rankMax
        by_cases hadj : G.Adj a x
        · have hadj' : (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inl, Finset.filter_image,
            Finset.card_image_of_injective _ Sum.inl_injective]
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_neg hadj', if_neg hadj, hdeg_inl]
      have hrd : p.rankDense (Sum.inl a) (Sum.inl x) = pG.rankDense a x := by
        unfold TieProfile.rankDense
        by_cases hadj : G.Adj a x
        · have hadj' : (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inl, Finset.filter_image, Finset.image_image]; rfl
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inl a) (Sum.inl x) := hadj
          rw [if_neg hadj', if_neg hadj, hN_inl, Finset.image_image]; rfl
      cases c <;> simp [TieProfile.rank, TieProfile.rankMid2, hrc, hrm, hrd]
    have hrk_inr : ∀ b y : β, p.rank c (Sum.inr b) (Sum.inr y) = pH.rank c b y := by
      intro b y
      have hrc : p.rankComp (Sum.inr b) (Sum.inr y) = pH.rankComp b y := by
        unfold TieProfile.rankComp
        by_cases hadj : H.Adj b y
        · have hadj' : (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inr, Finset.filter_image,
            Finset.card_image_of_injective _ Sum.inr_injective]
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_neg hadj', if_neg hadj, hdeg_inr]
      have hrm : p.rankMax (Sum.inr b) (Sum.inr y) = pH.rankMax b y := by
        unfold TieProfile.rankMax
        by_cases hadj : H.Adj b y
        · have hadj' : (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inr, Finset.filter_image,
            Finset.card_image_of_injective _ Sum.inr_injective]
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_neg hadj', if_neg hadj, hdeg_inr]
      have hrd : p.rankDense (Sum.inr b) (Sum.inr y) = pH.rankDense b y := by
        unfold TieProfile.rankDense
        by_cases hadj : H.Adj b y
        · have hadj' : (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_pos hadj', if_pos hadj, hN_inr, Finset.filter_image, Finset.image_image]; rfl
        · have hadj' : ¬ (disjointUnion G H).Adj (Sum.inr b) (Sum.inr y) := hadj
          rw [if_neg hadj', if_neg hadj, hN_inr, Finset.image_image]; rfl
      cases c <;> simp [TieProfile.rank, TieProfile.rankMid2, hrc, hrm, hrd]
    refine ⟨μ, hacc, fun i j ⟨hadj, hne, hi, hj⟩ ↦ ?_⟩
    cases i with
    | inl a =>
      cases j with
      | inl a' =>
        change p.rank c (Sum.inl a) (Sum.inl a') + _ ≤ p.rank c (Sum.inl a) (Sum.inl (μG.val a)) at hi
        change p.rank c (Sum.inl a') (Sum.inl a) + _ ≤ p.rank c (Sum.inl a') (Sum.inl (μG.val a')) at hj
        rw [hrk_inl, hrk_inl] at hi; rw [hrk_inl, hrk_inl] at hj
        exact hμG.2 a a' ⟨hadj, fun h ↦ hne (congrArg Sum.inl h), hi, hj⟩
      | inr b' => exact hadj
    | inr b =>
      cases j with
      | inl a' => exact hadj
      | inr b' =>
        change p.rank c (Sum.inr b) (Sum.inr b') + _ ≤ p.rank c (Sum.inr b) (Sum.inr (μH.val b)) at hi
        change p.rank c (Sum.inr b') (Sum.inr b) + _ ≤ p.rank c (Sum.inr b') (Sum.inr (μH.val b')) at hj
        rw [hrk_inr, hrk_inr] at hi; rw [hrk_inr, hrk_inr] at hj
        exact hμH.2 b b' ⟨hadj, fun h ↦ hne (congrArg Sum.inr h), hi, hj⟩
  · exact max_le
      (tiesGraphThreshold_le_of_injective c Sum.inl Sum.inl_injective fun _ _ h ↦ h)
      (tiesGraphThreshold_le_of_injective c Sum.inr Sum.inr_injective fun _ _ h ↦ h)

/-- **Lemma E4(d) (Strong subgraph monotonicity, all 4 conventions):**
An injective graph homomorphism `G → H` implies `strongGraphThreshold c G ≤ strongGraphThreshold c H`. -/
theorem strongGraphThreshold_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : TieConvention) (f : α → β) (hf_inj : Function.Injective f)
    (hf_adj : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    strongGraphThreshold c G ≤ strongGraphThreshold c H := by
  classical
  refine strongGraphThreshold_le c G (strongGraphThreshold_spec c H).1 fun p ↦ ?_
  obtain ⟨μ', hμ'⟩ := (strongGraphThreshold_spec c H).2 (extendTieProfile H f p)
  let μ := restrictMatching G f hf_inj μ'
  have ⟨heq, hle⟩ := extendTieProfile_rank_eq_and_le f hf_inj hf_adj p c
  have hμ_spec : ∀ u : α, (μ.val u = u ∧ ¬ ∃ v : α, G.Adj u v ∧ μ'.val (f u) = f v) ∨
      (G.Adj u (μ.val u) ∧ μ'.val (f u) = f (μ.val u)) := by
    intro u; dsimp only [μ, restrictMatching, Equiv.coe_fn_mk]; split_ifs with h
    · exact Or.inr h.choose_spec
    · exact Or.inl ⟨rfl, h⟩
  have hacc : IsAcceptable G μ := fun u ↦ by
    rcases hμ_spec u with ⟨h1, _⟩ | ⟨h2, _⟩; exact Or.inl h1; exact Or.inr h2
  have hrk_le : ∀ u : α, p.rank c u (μ.val u) ≤ (extendTieProfile H f p).rank c (f u) (μ'.val (f u)) := by
    intro u
    rcases hμ_spec u with ⟨hfix, hnot⟩ | ⟨hadj, heqμ⟩
    · rw [hfix]; exact hle u (μ'.val (f u)) (hμ'.1 (f u)) hnot
    · rw [heqμ, heq u (μ.val u) hadj]
  refine ⟨μ, hacc, fun i j ⟨hij, hne, hi, hj⟩ ↦ ?_⟩
  have hμ'_ne : μ'.val (f i) ≠ f j := by
    intro heq'
    rcases hμ_spec i with ⟨_, hnot⟩ | ⟨_, heqμ⟩
    · exact hnot ⟨j, hij, heq'⟩
    · exact hne (hf_inj (heqμ.symm.trans heq'))
  have hri := heq i j hij; have hrj := heq j i hij.symm
  have hli := hrk_le i; have hlj := hrk_le j
  exact hμ'.2 (f i) (f j) ⟨hf_adj i j hij, hμ'_ne, by omega, by omega⟩

theorem strongGraphThreshold_mono {α : Type*} [Fintype α] [DecidableEq α]
    {G H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : TieConvention) (hGH : G ≤ H) :
    strongGraphThreshold c G ≤ strongGraphThreshold c H :=
  strongGraphThreshold_le_of_injective c id Function.injective_id fun _ _ h ↦ hGH h

end SubgraphMono

/-! ### Theorem T1.6: Even-Order Complete Multipartite Graphs with Ties (`K_{2m,2m,2m} = 2m`, All 4 Conventions) -/

section EvenMultipartiteTies

/-- For any neighbor `j` of `i`, `p.rank c i j ≤ scaleK c (G.degree i)` across all 4 conventions. -/
private theorem rank_adj_le_scale_deg {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (c : TieConvention) (p : TieProfile G) {i j : α} (hij : G.Adj i j) :
    p.rank c i j ≤ TieProfile.scaleK c (G.degree i) := by
  have hrc : p.rankComp i j ≤ G.degree i := by
    unfold TieProfile.rankComp; rw [if_pos hij]
    have hsub : (G.neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i j) ⊆
        (G.neighborFinset i).erase j := by
      intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, h1⟩
    have hj_mem : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset _ _ _).mpr hij
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj_mem, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hpos : 0 < G.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega
  have hrm : p.rankMax i j ≤ G.degree i := by
    unfold TieProfile.rankMax; rw [if_pos hij]
    have hc := Finset.card_le_card (Finset.filter_subset (fun w ↦ p.tier i w ≤ p.tier i j) (G.neighborFinset i))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc; exact hc
  have hrd : p.rankDense i j ≤ G.degree i := by
    unfold TieProfile.rankDense; rw [if_pos hij]
    have hc1 := Finset.card_image_le (f := p.tier i)
      (s := (G.neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i j))
    have hsub : (G.neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i j) ⊆
        (G.neighborFinset i).erase j := by
      intro w hw; have ⟨h1, h2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, h1⟩
    have hj_mem : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset _ _ _).mpr hij
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj_mem, SimpleGraph.card_neighborFinset_eq_degree] at hc2
    have hpos : 0 < G.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨j, hj_mem⟩
    omega
  cases c with
  | dense => exact hrd
  | comp => exact hrc
  | maxRank => exact hrm
  | midRank => dsimp [TieProfile.rank, TieProfile.rankMid2, TieProfile.scaleK]; omega

/-- Single-edge matching swapping `a` and `b`. -/
private def mkEdgeTies {α : Type*} [DecidableEq α] (a b : α) : Matching α :=
  ⟨Equiv.swap a b, fun x ↦ Equiv.swap_apply_self a b x⟩

private lemma isAcceptable_mkEdgeTies {α : Type*} [DecidableEq α] {G : SimpleGraph α} {a b : α}
    (hab : G.Adj a b) : IsAcceptable G (mkEdgeTies a b) := by
  intro x
  by_cases hxa : x = a
  · subst hxa; right; rw [mkEdgeTies, Equiv.swap_apply_left]; exact hab
  by_cases hxb : x = b
  · subst hxb; right; rw [mkEdgeTies, Equiv.swap_apply_right]; exact hab.symm
  · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- Existence of a maximal mutual-`≤ sk` acceptable matching for any rank function `r : α → α → ℕ`. -/
private lemma exists_max_good_tie_matching {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (r : α → α → ℕ) (sk : ℕ) :
    ∃ μ : Matching α, IsAcceptable G μ ∧
      (∀ x, μ.val x ≠ x → r x (μ.val x) ≤ sk) ∧
      (∀ i j, μ.val i = i → μ.val j = j → G.Adj i j → ¬ (r i j ≤ sk ∧ r j i ≤ sk)) := by
  let IsGood (μ : Matching α) : Prop :=
    IsAcceptable G μ ∧ ∀ x, μ.val x ≠ x → r x (μ.val x) ≤ sk
  let moved (μ : Matching α) : ℕ := (Finset.univ.filter fun x ↦ μ.val x ≠ x).card
  have hex : ∃ n : ℕ, ∃ μ : Matching α, IsGood μ ∧ moved μ = n :=
    ⟨0, emptyMatching α, ⟨isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h⟩, by simp [moved, emptyMatching]⟩
  have hle : ∀ n, (∃ μ : Matching α, IsGood μ ∧ moved μ = n) → n ≤ Fintype.card α := by
    rintro n ⟨μ, _, rfl⟩
    calc moved μ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card α := Finset.card_univ
  -- Pick a good matching maximizing `moved μ`.
  classical
  let S : Finset (Matching α) := Finset.univ.filter IsGood
  have hSne : S.Nonempty := ⟨emptyMatching α, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isAcceptable_emptyMatching G, fun _ h ↦ absurd rfl h⟩⟩
  obtain ⟨μ, hμS, hμ_max⟩ := Finset.exists_max_image S moved hSne
  have ⟨hacc, hgd⟩ := (Finset.mem_filter.mp hμS).2
  refine ⟨μ, hacc, hgd, fun i j hfi hfj hij ⟨hri, hrj⟩ ↦ ?_⟩
  have hne : i ≠ j := hij.ne
  have hdisj : ∀ x, (mkEdgeTies i j).val x ≠ x → μ.val x = x := by
    intro x hx
    by_cases h1 : x = i; · rw [h1]; exact hfi
    by_cases h2 : x = j; · rw [h2]; exact hfj
    exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
  let μ' := unionDisjoint μ (mkEdgeTies i j) hdisj
  have hμ'_good : IsGood μ' := by
    refine ⟨isAcceptable_unionDisjoint hdisj hacc (isAcceptable_mkEdgeTies hij), fun x hx ↦ ?_⟩
    by_cases hmx : μ.val x ≠ x
    · rw [unionDisjoint_apply_of_moved hdisj hmx]; exact hgd x hmx
    · push_neg at hmx
      rw [unionDisjoint_apply_of_fixed hdisj hmx] at hx ⊢
      by_cases h1 : x = i
      · subst h1; rw [mkEdgeTies, Equiv.swap_apply_left]; exact hri
      by_cases h2 : x = j
      · subst h2; rw [mkEdgeTies, Equiv.swap_apply_right]; exact hrj
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
  have hμ'_S : μ' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ'_good⟩
  have hlt : moved μ < moved μ' := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · have hmx := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [unionDisjoint_apply_of_moved hdisj hmx]; exact hmx
    · have hi_in : i ∈ Finset.univ.filter fun x ↦ μ'.val x ≠ x := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [unionDisjoint_apply_of_fixed hdisj hfi, mkEdgeTies, Equiv.swap_apply_left]
        exact hne.symm
      rw [← heq] at hi_in
      exact (Finset.mem_filter.mp hi_in).2 hfi
  have := hμ_max μ' hμ'_S
  omega

/-- Greedy matching covering `B` into an independent set `A` complete to `B` (`|B| ≤ |A|`),
so every `b ∈ B` has `r b (ν b) ≤ r b a` for every `ν`-unmatched `a ∈ A` (no injectivity needed!). -/
private lemma exists_greedy_bipartite_cover_ties {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (r : α → α → ℕ) :
    ∀ (n : ℕ) (A B : Finset α),
      B.card = n → B.card ≤ A.card → Disjoint A B →
      (∀ b ∈ B, ∀ a ∈ A, G.Adj b a) →
      ∃ ν : Matching α, IsAcceptable G ν ∧
        (∀ x, ν.val x ≠ x → x ∈ A ∨ x ∈ B) ∧
        (∀ b ∈ B, ν.val b ∈ A) ∧
        (∀ b ∈ B, ∀ a ∈ A, ν.val a = a → r b (ν.val b) ≤ r b a) := by
  intro n
  induction n with
  | zero =>
    intro A B hB _ _ _
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB; subst hBe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G,
      fun _ h ↦ absurd rfl h, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro A B hB hle hdisj hadj
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨a0, ha0, ha0_min⟩ := Finset.exists_min_image A (r b0) hA_ne
    let B' := B.erase b0
    let A' := A.erase a0
    have hB'_card : B'.card = m := by rw [Finset.card_erase_of_mem hb0, hB]; omega
    have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem ha0
    obtain ⟨ν', hacc', hsupp', hcov', hgreed'⟩ := ih A' B' hB'_card (by omega)
      (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      (fun b hb a ha ↦ hadj b (Finset.mem_of_mem_erase hb) a (Finset.mem_of_mem_erase ha))
    have hba0_adj : G.Adj b0 a0 := hadj b0 hb0 a0 ha0
    have hba0_ne : b0 ≠ a0 := hba0_adj.ne
    have hfix_b0 : ν'.val b0 = b0 := by
      by_contra hm
      rcases hsupp' b0 hm with h | h
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hb0
      · exact (Finset.mem_erase.mp h).1 rfl
    have hfix_a0 : ν'.val a0 = a0 := by
      by_contra hm
      rcases hsupp' a0 hm with h | h
      · exact (Finset.mem_erase.mp h).1 rfl
      · exact Finset.disjoint_left.mp hdisj ha0 (Finset.mem_of_mem_erase h)
    have hdisj_ν : ∀ x, (mkEdgeTies b0 a0).val x ≠ x → ν'.val x = x := by
      intro x hx
      by_cases h1 : x = b0; · rw [h1]; exact hfix_b0
      by_cases h2 : x = a0; · rw [h2]; exact hfix_a0
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    let ν := unionDisjoint ν' (mkEdgeTies b0 a0) hdisj_ν
    have hν_b0 : ν.val b0 = a0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_b0, mkEdgeTies, Equiv.swap_apply_left]
    have hν_a0 : ν.val a0 = b0 := by
      rw [unionDisjoint_apply_of_fixed hdisj_ν hfix_a0, mkEdgeTies, Equiv.swap_apply_right]
    refine ⟨ν, isAcceptable_unionDisjoint hdisj_ν hacc' (isAcceptable_mkEdgeTies hba0_adj), ?_, ?_, ?_⟩
    · intro x hx
      by_cases h1 : x = b0; · right; exact h1 ▸ hb0
      by_cases h2 : x = a0; · left; exact h2 ▸ ha0
      by_cases hm : ν'.val x ≠ x
      · rcases hsupp' x hm with h | h
        · left; exact Finset.mem_of_mem_erase h
        · right; exact Finset.mem_of_mem_erase h
      · push_neg at hm
        rw [unionDisjoint_apply_of_fixed hdisj_ν hm] at hx
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hx
    · intro b hb
      by_cases h1 : b = b0
      · rw [h1, hν_b0]; exact ha0
      · have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨h1, hb⟩
        have hcov_b : ν'.val b ∈ A' := hcov' b hb'
        have hm : ν'.val b ≠ b := fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase (h ▸ hcov_b)) hb
        rw [unionDisjoint_apply_of_moved hdisj_ν hm]
        exact Finset.mem_of_mem_erase hcov_b
    · intro b hb a ha hfix_a
      have ha_ne : a ≠ a0 := fun h ↦ by rw [h, hν_a0] at hfix_a; exact hba0_ne hfix_a
      have ha' : a ∈ A' := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
      have hfix'_a : ν'.val a = a := by
        by_contra hm; rw [unionDisjoint_apply_of_moved hdisj_ν hm] at hfix_a; exact hm hfix_a
      by_cases h1 : b = b0
      · rw [h1, hν_b0]; exact ha0_min a ha
      · have hb' : b ∈ B' := Finset.mem_erase.mpr ⟨h1, hb⟩
        have hcov_b : ν'.val b ∈ A' := hcov' b hb'
        have hm : ν'.val b ≠ b := fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase (h ▸ hcov_b)) hb
        rw [unionDisjoint_apply_of_moved hdisj_ν hm]
        exact hgreed' b hb' a ha' hfix'_a

/-- Pure graph-theoretic perfect-matching lemma for balanced colorings of complete multipartite graphs. -/
private lemma exists_pm_of_balanced_coloring_ties {α β : Type*} [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} (col : α → β) (hcol : ∀ u v, G.Adj u v ↔ col u ≠ col v) :
    ∀ (m : ℕ) (S : Finset α),
      S.card = 2 * m →
      (∀ q : β, (S.filter fun x ↦ col x = q).card ≤ m) →
      ∃ ν : Matching α, IsAcceptable G ν ∧ (∀ x, ν.val x ≠ x ↔ x ∈ S) := by
  intro m
  induction m with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega); subst hSe
    exact ⟨emptyMatching α, isAcceptable_emptyMatching G, fun x ↦ by simp [emptyMatching]⟩
  | succ r ih =>
    intro S hS hbal
    let C := S.image col
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
    have hC_ne : C.Nonempty := hS_ne.image col
    let cnt : β → ℕ := fun q ↦ (S.filter fun x ↦ col x = q).card
    obtain ⟨c1, hc1_C, hc1_max⟩ := Finset.exists_max_image C cnt hC_ne
    have hC2_ne : (C.erase c1).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : S ⊆ S.filter fun x ↦ col x = c1 := by
        intro x hx; refine Finset.mem_filter.mpr ⟨hx, ?_⟩
        by_contra hne
        have hmem : col x ∈ C.erase c1 := Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem col hx⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have := Finset.card_le_card hsub; have := hbal c1; omega
    obtain ⟨c2, hc2_C2, hc2_max⟩ := Finset.exists_max_image (C.erase c1) cnt hC2_ne
    have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2_C2).1
    have hc2_C : c2 ∈ C := Finset.mem_of_mem_erase hc2_C2
    obtain ⟨x, hxS, hcx⟩ := Finset.mem_image.mp hc1_C
    obtain ⟨y, hyS, hcy⟩ := Finset.mem_image.mp hc2_C
    have hxy_adj : G.Adj x y := (hcol x y).mpr (by rw [hcx, hcy]; exact hc21.symm)
    have hxy_ne : x ≠ y := hxy_adj.ne
    let S' := (S.erase x).erase y
    have hy1 : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyS⟩
    have hS'_card : S'.card = 2 * r := by
      rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem hxS, hS]; omega
    have hbal' : ∀ q : β, (S'.filter fun z ↦ col z = q).card ≤ r := by
      intro q
      by_cases hq1 : q = c1
      · rw [hq1]
        have hx_in : x ∈ S.filter fun z ↦ col z = c1 := Finset.mem_filter.mpr ⟨hxS, hcx⟩
        have hsub : (S'.filter fun z ↦ col z = c1) ⊆ (S.filter fun z ↦ col z = c1).erase x := by
          intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1; have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h2.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx_in] at hle; have := hbal c1; omega
      by_cases hq2 : q = c2
      · rw [hq2]
        have hy_in : y ∈ S.filter fun z ↦ col z = c2 := Finset.mem_filter.mpr ⟨hyS, hcy⟩
        have hsub : (S'.filter fun z ↦ col z = c2) ⊆ (S.filter fun z ↦ col z = c2).erase y := by
          intro z hz; rw [Finset.mem_filter] at hz; rw [Finset.mem_erase, Finset.mem_filter]
          have h1 := Finset.mem_erase.mp hz.1; have h2 := Finset.mem_erase.mp h1.2
          exact ⟨h1.1, h2.2, hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hy_in] at hle; have := hbal c2; omega
      · by_contra hgt; push_neg at hgt
        have hsub : (S'.filter fun z ↦ col z = q) ⊆ (S.filter fun z ↦ col z = q) :=
          Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hcnt_q : r + 1 ≤ cnt q := (by omega : r + 1 ≤ _).trans (Finset.card_le_card hsub)
        have hq_C : q ∈ C := by
          dsimp only [cnt] at hcnt_q
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun z ↦ col z = q).card)
          rw [Finset.mem_filter] at hz; exact Finset.mem_image.mpr ⟨z, hz.1, hz.2⟩
        have hge2 : cnt q ≤ cnt c2 := hc2_max q (Finset.mem_erase.mpr ⟨hq1, hq_C⟩)
        have hge1 : cnt c2 ≤ cnt c1 := hc1_max c2 hc2_C
        let F1 := S.filter fun z ↦ col z = c1
        let F2 := S.filter fun z ↦ col z = c2
        let F3 := S.filter fun z ↦ col z = q
        have hd12 : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact hc21 ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
        have hd12_3 : Disjoint (F1 ∪ F2) F3 := by
          rw [Finset.disjoint_left]; intro z h12 h3
          have hz3 := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact hq1 (hz3.symm.trans (Finset.mem_filter.mp h1).2)
          · exact hq2 (hz3.symm.trans (Finset.mem_filter.mp h2).2)
        have hle_S : (F1 ∪ F2 ∪ F3).card ≤ S.card := Finset.card_le_card (Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _))
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12] at hle_S
        change cnt c1 + cnt c2 + cnt q ≤ S.card at hle_S; omega
    obtain ⟨ν', hacc', hsupp'⟩ := ih S' hS'_card hbal'
    have hfix_x : ν'.val x = x := by
      by_contra hm; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ((hsupp' x).mp hm))).1 rfl
    have hfix_y : ν'.val y = y := by
      by_contra hm; exact (Finset.mem_erase.mp ((hsupp' y).mp hm)).1 rfl
    have hdisj : ∀ z, (mkEdgeTies x y).val z ≠ z → ν'.val z = z := by
      intro z hz
      by_cases hzx : z = x; · rw [hzx]; exact hfix_x
      by_cases hzy : z = y; · rw [hzy]; exact hfix_y
      exact absurd (Equiv.swap_apply_of_ne_of_ne hzx hzy) hz
    refine ⟨unionDisjoint ν' (mkEdgeTies x y) hdisj,
      isAcceptable_unionDisjoint hdisj hacc' (isAcceptable_mkEdgeTies hxy_adj), fun z ↦ ?_⟩
    by_cases hzx : z = x
    · rw [hzx, unionDisjoint_apply_of_fixed hdisj hfix_x, mkEdgeTies, Equiv.swap_apply_left]
      exact ⟨fun _ ↦ hxS, fun _ ↦ hxy_ne.symm⟩
    by_cases hzy : z = y
    · rw [hzy, unionDisjoint_apply_of_fixed hdisj hfix_y, mkEdgeTies, Equiv.swap_apply_right]
      exact ⟨fun _ ↦ hyS, fun _ ↦ hxy_ne⟩
    · have hfix_e : (mkEdgeTies x y).val z = z := Equiv.swap_apply_of_ne_of_ne hzx hzy
      by_cases hm : ν'.val z ≠ z
      · rw [unionDisjoint_apply_of_moved hdisj hm]
        exact ⟨fun _ ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ((hsupp' z).mp hm)), fun _ ↦ hm⟩
      · push_neg at hm
        rw [unionDisjoint_apply_of_fixed hdisj hm, hfix_e]
        exact ⟨fun h ↦ absurd rfl h, fun hzS ↦
          absurd hm ((hsupp' z).mpr (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzS⟩⟩))⟩

/-- **Theorem T1.6(a) (Even-order complete multipartite graphs with ties, all 4 conventions):**
Every even-order complete multipartite graph `G` with `Δ(G) ≤ 2 * k` (`1 ≤ k`) satisfies
`TieGraphBound conv G k` for ALL four tie conventions `conv`. -/
theorem tieGraphBound_of_even_multipartite {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} [DecidableRel G.Adj] (conv : TieConvention)
    (col : α → β) (hcol : ∀ u v, G.Adj u v ↔ col u ≠ col v)
    (heven : 2 ∣ Fintype.card α) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ 2 * k) :
    TieGraphBound conv G k := by
  classical
  intro p
  set sk := TieProfile.scaleK conv k
  have hsk_pos : 1 ≤ sk := by cases conv <;> dsimp [sk, TieProfile.scaleK] <;> omega
  have hscale_deg : ∀ v, TieProfile.scaleK conv (G.degree v) ≤ 2 * sk := by
    intro v; have := hdeg v; cases conv <;> dsimp [sk, TieProfile.scaleK] <;> omega
  obtain ⟨μ₀, hacc0, hgd0, hmax0⟩ := exists_max_good_tie_matching G (p.rank conv) sk
  let U := Finset.univ.filter fun x ↦ μ₀.val x = x
  let P := Finset.univ.filter fun x ↦ μ₀.val x ≠ x
  have hPU : P.card + U.card = Fintype.card α := by
    have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset α))
      (p := fun v : α ↦ μ₀.val v = v)
    rw [Finset.card_univ] at this
    change U.card + P.card = Fintype.card α at this; omega
  have hP_even : Even P.card := even_card_of_fpf_invol P μ₀.val (fun x _ ↦ μ₀.2 x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
      (Finset.mem_filter.mp hx).2 (by have := μ₀.2 x; rw [h] at this; exact this)⟩)
    (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hU_even : ∃ m, U.card = 2 * m := by
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hP_even
    exact ⟨a - b, by omega⟩
  obtain ⟨m, hm⟩ := hU_even
  by_cases hbal : ∀ q : β, (U.filter fun x ↦ col x = q).card ≤ m
  · obtain ⟨ν, haccν, hsupp⟩ := exists_pm_of_balanced_coloring_ties col hcol m U hm hbal
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦
      (Finset.mem_filter.mp ((hsupp x).mp hx)).2
    refine ⟨unionDisjoint μ₀ ν hdisj, isAcceptable_unionDisjoint hdisj hacc0 haccν, ?_⟩
    intro i j ⟨hadj, _, hi_g, hj_g⟩
    have hfi : μ₀.val i = i := by
      by_contra hmi; rw [unionDisjoint_apply_of_moved hdisj hmi] at hi_g
      have := hgd0 i hmi; have := p.rank_pos conv i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra hmj; rw [unionDisjoint_apply_of_moved hdisj hmj] at hj_g
      have := hgd0 j hmj; have := p.rank_pos conv j i hadj.symm; omega
    rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_g
    rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_g
    have hmi : ν.val i ≠ i := (hsupp i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩)
    have hmj : ν.val j ≠ j := (hsupp j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩)
    have hri := (rank_adj_le_scale_deg conv p ((haccν i).resolve_left hmi)).trans (hscale_deg i)
    have hrj := (rank_adj_le_scale_deg conv p ((haccν j).resolve_left hmj)).trans (hscale_deg j)
    exact hmax0 i j hfi hfj hadj ⟨by omega, by omega⟩
  · push_neg at hbal
    obtain ⟨q0, hq0⟩ := hbal
    let A := U.filter fun x ↦ col x = q0
    let B := U.filter fun x ↦ col x ≠ q0
    have hAB_card : A.card + B.card = U.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := U) (p := fun x ↦ col x = q0)
    have hB_le_A : B.card ≤ A.card := by
      change A.card + B.card = U.card at hAB_card
      change m < A.card at hq0
      omega
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hA hB
      exact (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
    have hAB_adj : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a := fun b hb a ha ↦
      (hcol b a).mpr (by rw [(Finset.mem_filter.mp ha).2]; exact (Finset.mem_filter.mp hb).2)
    obtain ⟨ν, haccν, hsupp, hcov, hgreed⟩ :=
      exists_greedy_bipartite_cover_ties (p.rank conv) B.card A B rfl hB_le_A hAB_disj hAB_adj
    have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
      intro x hx; rcases hsupp x hx with h | h <;>
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    refine ⟨unionDisjoint μ₀ ν hdisj, isAcceptable_unionDisjoint hdisj hacc0 haccν, ?_⟩
    intro i j ⟨hadj, _, hi_g, hj_g⟩
    have hfi : μ₀.val i = i := by
      by_contra hmi; rw [unionDisjoint_apply_of_moved hdisj hmi] at hi_g
      have := hgd0 i hmi; have := p.rank_pos conv i j hadj; omega
    have hfj : μ₀.val j = j := by
      by_contra hmj; rw [unionDisjoint_apply_of_moved hdisj hmj] at hj_g
      have := hgd0 j hmj; have := p.rank_pos conv j i hadj.symm; omega
    rw [unionDisjoint_apply_of_fixed hdisj hfi] at hi_g
    rw [unionDisjoint_apply_of_fixed hdisj hfj] at hj_g
    have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩
    by_cases hmi : ν.val i ≠ i
    · by_cases hmj : ν.val j ≠ j
      · have hri := (rank_adj_le_scale_deg conv p ((haccν i).resolve_left hmi)).trans (hscale_deg i)
        have hrj := (rank_adj_le_scale_deg conv p ((haccν j).resolve_left hmj)).trans (hscale_deg j)
        exact hmax0 i j hfi hfj hadj ⟨by omega, by omega⟩
      · push_neg at hmj
        have hjA : j ∈ A := by
          refine Finset.mem_filter.mpr ⟨hjU, ?_⟩
          by_contra hjB_c
          have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hjU, hjB_c⟩
          have hcov_j := hcov j hjB; rw [hmj] at hcov_j
          exact Finset.disjoint_left.mp hAB_disj hcov_j hjB
        have hiB : i ∈ B := by
          refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
          intro hci; exact (hcol i j).mp hadj (hci.trans (Finset.mem_filter.mp hjA).2.symm)
        have hle := hgreed i hiB j hjA hmj; omega
    · push_neg at hmi
      have hiA : i ∈ A := by
        refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
        by_contra hiB_c
        have hiB : i ∈ B := Finset.mem_filter.mpr ⟨hiU, hiB_c⟩
        have hcov_i := hcov i hiB; rw [hmi] at hcov_i
        exact Finset.disjoint_left.mp hAB_disj hcov_i hiB
      have hjB : j ∈ B := by
        refine Finset.mem_filter.mpr ⟨hjU, ?_⟩
        intro hcj; exact (hcol i j).mp hadj ((Finset.mem_filter.mp hiA).2.trans hcj.symm)
      have hle := hgreed j hjB i hiA hmi; omega

/-- **Theorem T1.6(b) (Exact threshold of `K_{t,t,t}` for all even `t ≥ 2`, all 4 conventions):**
For every even `t ≥ 2` and every tie convention `c`,
`tiesGraphThreshold c (completeTripartite t) = t = graphThreshold (Roommates.completeTripartite t)`.
In particular, `K^c_ties(K_{2,2,2}) = 2` and `K^c_ties(K_{4,4,4}) = 4` for all four conventions. -/
theorem tiesGraphThreshold_tripartite_even (c : TieConvention) {t : ℕ} (ht : 2 ≤ t) (heven : 2 ∣ t) :
    tiesGraphThreshold c (completeTripartite t) = t := by
  apply le_antisymm
  · refine tiesGraphThreshold_le (by omega) ?_
    refine tieGraphBound_of_even_multipartite c Prod.fst (fun _ _ ↦ Iff.rfl) ?_ (by omega) ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact dvd_mul_of_dvd_right heven 3
    · intro v; rw [tiesCompleteTripartite_degree]
  · calc t = Roommates.graphThreshold (Roommates.completeTripartite t) :=
            (Roommates.graphThreshold_completeTripartite_eq_even ht heven).symm
      _ ≤ tiesGraphThreshold c (Roommates.completeTripartite t) :=
            graphThreshold_le_tiesGraphThreshold c (Roommates.completeTripartite t)
      _ ≤ tiesGraphThreshold c (completeTripartite t) :=
            tiesGraphThreshold_le_of_injective c id Function.injective_id fun _ _ h ↦ h

end EvenMultipartiteTies

/-! ### Theorems T1.7–T1.9: Structural Necessary Conditions for Ties to Raise `K(G)` (All 4 Conventions) -/

section StructuralTieBounds

/-- Helper: `p.rank c i i ≤ scaleK c (G.degree i + 1)` across all 4 conventions. -/
private theorem rank_self_le_scale_deg_add_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) (p : TieProfile G) (i : α) :
    p.rank c i i ≤ TieProfile.scaleK c (G.degree i + 1) := by
  have hd : p.rankDense i i ≤ G.degree i + 1 := by
    rw [TieProfile.rankDense_self]
    have h1 := Finset.card_image_le (f := p.tier i) (s := G.neighborFinset i)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
  have hc : p.rankComp i i = G.degree i + 1 := p.rankComp_self i
  have hm : p.rankMax i i = G.degree i + 1 := p.rankMax_self i
  cases c with
  | dense => exact hd
  | comp => dsimp [TieProfile.rank, TieProfile.scaleK]; omega
  | maxRank => dsimp [TieProfile.rank, TieProfile.scaleK]; omega
  | midRank => dsimp [TieProfile.rank, TieProfile.rankMid2, TieProfile.scaleK]; omega

/-- Helper: `1 ≤ p.rank c i j` (in fact `scaleK c 1 ≤ p.rank c i j`) for every neighbor `j`. -/
private theorem scaleK_one_le_rank_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) (p : TieProfile G)
    {i j : α} (hij : G.Adj i j) :
    TieProfile.scaleK c 1 ≤ p.rank c i j := by
  have hd := p.rankDense_pos i j hij
  have hc := p.rankComp_pos i j hij
  have hm := p.rankMax_pos i j hij
  cases c with
  | dense => exact hd
  | comp => exact hc
  | maxRank => exact hm
  | midRank => dsimp [TieProfile.rank, TieProfile.rankMid2, TieProfile.scaleK]; omega

/-- **Theorem T1.7 (Bipartite graphs with ties, all 4 conventions):**
Every bipartite graph `G` satisfies `TieGraphBound c G 1` and `tiesGraphThreshold c G = 1`
under all four conventions. Ties never raise the threshold on bipartite graphs. -/
theorem tieGraphBound_one_of_bipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention)
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    TieGraphBound c G 1 := by
  intro p
  obtain ⟨μ, hμ⟩ := Roommates.graphBound_one_of_bipartite col hcol (tieBreakProfile p)
  have hdense : p.IsKStable .dense 1 μ := isKStable_dense_of_tieBreak p (by omega) hμ
  have hweak : p.IsWeaklyStable μ := (isKStable_one_iff_isWeaklyStable p .dense μ).mp hdense
  exact ⟨μ, (isKStable_one_iff_isWeaklyStable p c μ).mpr hweak⟩

theorem tiesGraphThreshold_eq_one_of_bipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention)
    (col : α → Bool) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    tiesGraphThreshold c G = 1 :=
  le_antisymm (tiesGraphThreshold_le (by omega) (tieGraphBound_one_of_bipartite c col hcol))
    (le_tiesGraphThreshold fun _ hk _ ↦ hk)

/-- **Theorem T1.8 (Independent high-degree set with ties, all 4 conventions):**
For every `k ≥ 1` and every convention `c`, if the high-degree set `{v : 2k ≤ deg_G(v)}` is an
independent set in `G`, then `TieGraphBound c G k` and `tiesGraphThreshold c G ≤ k`.
Contrapositively, whenever ties raise the threshold above `k`, the vertices of degree `≥ 2k`
must span at least one edge. -/
theorem tieGraphBound_of_highDeg_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (hind : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → False) :
    TieGraphBound c G k := by
  classical
  intro p
  set sk := TieProfile.scaleK c k
  have h1_pos : 1 ≤ TieProfile.scaleK c 1 := by
    cases c <;> simp [TieProfile.scaleK]
  have hsk_ge1 : TieProfile.scaleK c 1 ≤ sk := by
    cases c <;> dsimp [sk, TieProfile.scaleK] <;> omega
  obtain ⟨μ₀, hacc₀, hgood₀, hmax₀⟩ := exists_max_good_tie_matching G (p.rank c) sk
  -- Build the bipartite residual graph G' on U = {x | μ₀ x = x}:
  -- keep edges {u, v} of G inside U where every low-degree endpoint ranks the other ≤ sk.
  let G' : SimpleGraph α := {
    Adj := fun u v ↦ μ₀.val u = u ∧ μ₀.val v = v ∧ G.Adj u v ∧
      (G.degree u < 2 * k → p.rank c u v ≤ sk) ∧
      (G.degree v < 2 * k → p.rank c v u ≤ sk)
    symm := fun _ _ ⟨hu, hv, hadj, h1, h2⟩ ↦ ⟨hv, hu, hadj.symm, h2, h1⟩
    loopless := fun _ ⟨_, _, hadj, _, _⟩ ↦ G.loopless _ hadj
  }
  have hcol : ∀ u v, G'.Adj u v → decide (2 * k ≤ G.degree u) ≠ decide (2 * k ≤ G.degree v) := by
    intro u v ⟨hu, hv, hadj, h1, h2⟩ heq
    by_cases hdu : 2 * k ≤ G.degree u
    · have hdv : 2 * k ≤ G.degree v := by simpa [hdu] using heq.symm
      exact hind u v hadj hdu hdv
    · have hdv : ¬ 2 * k ≤ G.degree v := by simpa [hdu] using heq.symm
      exact hmax₀ u v hu hv hadj ⟨h1 (by omega), h2 (by omega)⟩
  let p' : TieProfile G' := ⟨p.tier⟩
  obtain ⟨μ₁, hμ₁⟩ := tieGraphBound_one_of_bipartite c (fun x ↦ decide (2 * k ≤ G.degree x)) hcol p'
  have hμ₁_weak : p'.IsWeaklyStable μ₁ := (isKStable_one_iff_isWeaklyStable p' c μ₁).mp hμ₁
  have hdisj : ∀ x, μ₁.val x ≠ x → μ₀.val x = x := by
    intro x hx
    rcases hμ₁_weak.1 x with hfix | hadj'
    · exact absurd hfix hx
    · exact hadj'.1
  let μ := Roommates.unionDisjoint μ₀ μ₁ hdisj
  have hacc₁ : IsAcceptable G μ₁ := fun x ↦ (hμ₁_weak.1 x).imp_right fun h ↦ h.2.2.1
  refine ⟨μ, Roommates.isAcceptable_unionDisjoint hdisj hacc₀ hacc₁, ?_⟩
  · intro i j ⟨hij, hne, hi, hj⟩
    by_cases hi0 : μ₀.val i ≠ i
    · have heq := Roommates.unionDisjoint_apply_of_moved hdisj hi0
      have hg := hgood₀ i hi0; have hpos := scaleK_one_le_rank_adj c p hij
      rw [heq] at hi; omega
    push_neg at hi0
    by_cases hj0 : μ₀.val j ≠ j
    · have heq := Roommates.unionDisjoint_apply_of_moved hdisj hj0
      have hg := hgood₀ j hj0; have hpos := scaleK_one_le_rank_adj c p hij.symm
      rw [heq] at hj; omega
    push_neg at hj0
    have hμi : μ.val i = μ₁.val i := Roommates.unionDisjoint_apply_of_fixed hdisj hi0
    have hμj : μ.val j = μ₁.val j := Roommates.unionDisjoint_apply_of_fixed hdisj hj0
    rw [hμi] at hi hne; rw [hμj] at hj
    by_cases hadj' : G'.Adj i j
    · -- G'.Adj i j contradicts weak 1-stability of μ₁ on G'!
      have hmi_acc : μ₁.val i = i ∨ G.Adj i (μ₁.val i) := by
        rcases hμ₁_weak.1 i with hf | ha; exact Or.inl hf; exact Or.inr ha.2.2.1
      have hmj_acc : μ₁.val j = j ∨ G.Adj j (μ₁.val j) := by
        rcases hμ₁_weak.1 j with hf | ha; exact Or.inl hf; exact Or.inr ha.2.2.1
      have hsp_i : p.StrictPref i j (μ₁.val i) :=
        (rank_add_scaleK_one_le_iff p c hij hmi_acc).mp (by omega)
      have hsp_j : p.StrictPref j i (μ₁.val j) :=
        (rank_add_scaleK_one_le_iff p c hij.symm hmj_acc).mp (by omega)
      have hsp'_i : p'.StrictPref i j (μ₁.val i) := by
        rcases hμ₁_weak.1 i with hf | ha
        · exact Or.inl hf
        · rcases hsp_i with hf | ⟨_, hlt⟩
          · exact Or.inl hf
          · exact Or.inr ⟨ha, hlt⟩
      have hsp'_j : p'.StrictPref j i (μ₁.val j) := by
        rcases hμ₁_weak.1 j with hf | ha
        · exact Or.inl hf
        · rcases hsp_j with hf | ⟨_, hlt⟩
          · exact Or.inl hf
          · exact Or.inr ⟨ha, hlt⟩
      exact hμ₁_weak.2 i j hadj' hne ⟨hsp'_i, hsp'_j⟩
    · -- ¬ G'.Adj i j means either i or j has degree < 2k and ranks the other > sk
      have hfail : ¬ ((G.degree i < 2 * k → p.rank c i j ≤ sk) ∧
          (G.degree j < 2 * k → p.rank c j i ≤ sk)) := fun h ↦ hadj' ⟨hi0, hj0, hij, h.1, h.2⟩
      have hcase : (G.degree i < 2 * k ∧ sk < p.rank c i j) ∨
          (G.degree j < 2 * k ∧ sk < p.rank c j i) := by
        by_cases h1 : G.degree i < 2 * k → p.rank c i j ≤ sk
        · right
          have h2 : ¬ (G.degree j < 2 * k → p.rank c j i ≤ sk) := fun h ↦ hfail ⟨h1, h⟩
          push_neg at h2; exact h2
        · left; push_neg at h1; exact h1
      rcases hcase with ⟨hdi, hr⟩ | ⟨hdj, hr⟩
      · rcases hμ₁_weak.1 i with hfix | ha
        · rw [hfix] at hi
          have hself := rank_self_le_scale_deg_add_one c p i
          have h2sk : TieProfile.scaleK c (G.degree i + 1) ≤ 2 * sk := by
            cases c <;> dsimp [sk, TieProfile.scaleK] <;> omega
          omega
        · have hle : p.rank c i (μ₁.val i) ≤ sk := ha.2.2.2.1 hdi
          have hpos := scaleK_one_le_rank_adj c p hij; omega
      · rcases hμ₁_weak.1 j with hfix | ha
        · rw [hfix] at hj
          have hself := rank_self_le_scale_deg_add_one c p j
          have h2sk : TieProfile.scaleK c (G.degree j + 1) ≤ 2 * sk := by
            cases c <;> dsimp [sk, TieProfile.scaleK] <;> omega
          omega
        · have hle : p.rank c j (μ₁.val j) ≤ sk := ha.2.2.2.1 hdj
          have hpos := scaleK_one_le_rank_adj c p hij.symm; omega

theorem tiesGraphThreshold_le_of_highDeg_indep {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (hind : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → False) :
    tiesGraphThreshold c G ≤ k :=
  tiesGraphThreshold_le hk (tieGraphBound_of_highDeg_indep c hk hind)

end StructuralTieBounds

/-! ### Theorem T1.10: Unbounded Separation Between `maxRank` and `strict`/`dense`/`comp` (`sunClique r`) -/

section SunCliqueSeparation

/-- Vertex type of `sunClique r = K_{2r+3}^{+(2r+1)}`:
a clique of `2r + 3` vertices (`Sum.inl i`), each with `2r + 1` pendant leaves (`Sum.inr (i, ℓ)`). -/
abbrev SunCliqueV (r : ℕ) := Fin (2 * r + 3) ⊕ (Fin (2 * r + 3) × Fin (2 * r + 1))

/-- The sun-clique graph `K_{2r+3}^{+(2r+1)}`: clique on `Fin (2r + 3)` plus `2r + 1` pendant leaves
attached to each clique vertex. -/
def sunClique (r : ℕ) : SimpleGraph (SunCliqueV r) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (j, _) => i = j
    | Sum.inr (i, _), Sum.inl j => i = j
    | Sum.inr _, Sum.inr _ => False
  symm := by
    intro u v h
    rcases u with i | ⟨i, ℓ⟩ <;> rcases v with j | ⟨j, ℓ'⟩ <;> simp_all [eq_comm]
  loopless := by
    intro u
    rcases u with i | ⟨i, ℓ⟩ <;> simp

instance (r : ℕ) : DecidableRel (sunClique r).Adj := by
  intro u v
  rcases u with i | ⟨i, ℓ⟩ <;> rcases v with j | ⟨j, ℓ'⟩ <;> dsimp [sunClique] <;> infer_instance

private lemma sunClique_degree_inl (r : ℕ) (i : Fin (2 * r + 3)) :
    (sunClique r).degree (Sum.inl i) = 4 * r + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ : Finset (SunCliqueV r) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (SunCliqueV r) :=
    (Finset.univ : Finset (Fin (2 * r + 1))).map
      ⟨fun ℓ ↦ Sum.inr (i, ℓ), fun a b h ↦ by injection h with h'; exact (Prod.mk.inj h').2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₂
    cases h
  have heq : (sunClique r).neighborFinset (Sum.inl i) = S₁ ∪ S₂ := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S₁, S₂, Finset.mem_map,
      Finset.mem_erase, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    rcases x with j | ⟨j, ℓ⟩
    · constructor
      · intro h; left; exact ⟨j, ⟨h.symm, trivial⟩, rfl⟩
      · rintro (⟨k, hk, h⟩ | ⟨_, h⟩)
        · cases h; exact hk.1.symm
        · cases h
    · constructor
      · intro h; right; exact ⟨ℓ, by simp [sunClique] at h; rw [h]⟩
      · rintro (⟨_, _, h⟩ | ⟨ℓ', h⟩)
        · cases h
        · injection h with h'; simp [sunClique, (Prod.mk.inj h').1]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_fin]
  omega

private lemma sunClique_degree_inr (r : ℕ) (p : Fin (2 * r + 3) × Fin (2 * r + 1)) :
    (sunClique r).degree (Sum.inr p) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (sunClique r).neighborFinset (Sum.inr p) = {Sum.inl p.1} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases x with j | ⟨j, ℓ⟩
    · simp [sunClique, eq_comm]
    · simp [sunClique]
  rw [heq, Finset.card_singleton]

private lemma sunClique_degree_le (r : ℕ) (v : SunCliqueV r) :
    (sunClique r).degree v ≤ 4 * r + 3 := by
  rcases v with i | p
  · rw [sunClique_degree_inl]
  · rw [sunClique_degree_inr]; omega

/-- Upper bound for `dense` (hence strict) and `comp` on `sunClique r`:
`TieGraphBound c (sunClique r) (r + 2)`. -/
theorem tieGraphBound_sunClique_dense_comp (r : ℕ) {c : TieConvention}
    (hc : c = .dense ∨ c = .comp) :
    TieGraphBound c (sunClique r) (r + 2) := by
  classical
  intro p
  have hsk : TieProfile.scaleK c (r + 2) = r + 2 := by
    rcases hc with rfl | rfl <;> rfl
  -- Clique-only subgraph on SunCliqueV r
  let Gc : SimpleGraph (SunCliqueV r) := {
    Adj := fun u v ↦ match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | _, _ => False
    symm := by intro u v h; rcases u with i | p1 <;> rcases v with j | p2 <;> simp_all [ne_comm]
    loopless := by intro u; rcases u with i | p1 <;> simp
  }
  obtain ⟨μ₀, hacc₀, hgood₀, hmax₀⟩ := exists_max_good_tie_matching Gc (p.rank c) (r + 2)
  -- Every unmatched clique vertex i picks its best leaf ℓ*(i) minimizing p.tier (inl i) (inr (i, ℓ))
  have hbest : ∀ i : Fin (2 * r + 3), ∃ ℓ : Fin (2 * r + 1),
      ∀ ℓ' : Fin (2 * r + 1), p.tier (Sum.inl i) (Sum.inr (i, ℓ)) ≤ p.tier (Sum.inl i) (Sum.inr (i, ℓ')) := by
    intro i
    have hne : (Finset.univ : Finset (Fin (2 * r + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨ℓ, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun ℓ ↦ p.tier (Sum.inl i) (Sum.inr (i, ℓ))) hne
    exact ⟨ℓ, fun ℓ' ↦ hmin ℓ' (Finset.mem_univ ℓ')⟩
  choose bestLeaf hbestLeaf using hbest
  -- Build the leaf-extension matching ν matching each μ₀-fixed clique vertex i to (i, bestLeaf i)
  let νfun : SunCliqueV r → SunCliqueV r := fun v ↦
    match v with
    | Sum.inl i => if μ₀.val (Sum.inl i) = Sum.inl i then Sum.inr (i, bestLeaf i) else Sum.inl i
    | Sum.inr (i, ℓ) => if μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i then Sum.inl i else Sum.inr (i, ℓ)
  have hν_inv : Function.Involutive νfun := by
    intro v
    rcases v with i | ⟨i, ℓ⟩
    · dsimp [νfun]
      by_cases h : μ₀.val (Sum.inl i) = Sum.inl i
      · simp [h]
      · simp [h]
    · dsimp [νfun]
      by_cases h : μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i
      · simp [h.1, h.2]
      · simp [h]
  let ν : Matching (SunCliqueV r) := ⟨Function.Involutive.toPerm νfun hν_inv, hν_inv⟩
  have hμ₀_fix_inr : ∀ i ℓ, μ₀.val (Sum.inr (i, ℓ)) = Sum.inr (i, ℓ) := by
    intro i ℓ
    rcases hacc₀ (Sum.inr (i, ℓ)) with hf | ha
    · exact hf
    · cases ha
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := by
    intro x hx
    rcases x with i | ⟨i, ℓ⟩
    · dsimp [ν, νfun] at hx
      by_contra hne; rw [if_neg hne] at hx; exact hx rfl
    · exact hμ₀_fix_inr i ℓ
  have hacc₀_G : IsAcceptable (sunClique r) μ₀ := by
    intro x
    rcases hacc₀ x with hf | ha
    · exact Or.inl hf
    · right
      rcases x with i | p1 <;> cases h_eq : μ₀.val _ <;> simp_all [Gc, sunClique]
  have hacc_ν : IsAcceptable (sunClique r) ν := by
    intro x
    rcases x with i | ⟨i, ℓ⟩
    · dsimp [ν, νfun]
      by_cases h : μ₀.val (Sum.inl i) = Sum.inl i
      · right; rw [if_pos h]; simp [sunClique]
      · left; rw [if_neg h]
    · dsimp [ν, νfun]
      by_cases h : μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i
      · right; rw [if_pos h]; simp [sunClique]
      · left; rw [if_neg h]
  let μ := Roommates.unionDisjoint μ₀ ν hdisj
  -- Key rank bound for matching i to its best leaf: rank c (inl i) (inr (i, bestLeaf i)) ≤ 2r + 3
  have hbest_rank : ∀ i : Fin (2 * r + 3),
      p.rank c (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 2 * r + 3 := by
    intro i
    have hadj_leaf : (sunClique r).Adj (Sum.inl i) (Sum.inr (i, bestLeaf i)) := by simp [sunClique]
    have hcomp_le : p.rankComp (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 2 * r + 3 := by
      unfold TieProfile.rankComp; rw [if_pos hadj_leaf]
      have hsub : ((sunClique r).neighborFinset (Sum.inl i)).filter
          (fun w ↦ p.tier (Sum.inl i) w < p.tier (Sum.inl i) (Sum.inr (i, bestLeaf i))) ⊆
          (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro w hw
        have ⟨hwN, hwlt⟩ := Finset.mem_filter.mp hw
        have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
        rcases w with j | ⟨j, ℓ⟩
        · simp only [sunClique] at hwadj
          exact Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hwadj.symm, Finset.mem_univ j⟩, rfl⟩
        · simp only [sunClique] at hwadj; subst hwadj
          have hle := hbestLeaf i ℓ; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hcard
      omega
    have hdense_le : p.rankDense (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤
        p.rankComp (Sum.inl i) (Sum.inr (i, bestLeaf i)) := by
      unfold TieProfile.rankDense TieProfile.rankComp
      rw [if_pos hadj_leaf, if_pos hadj_leaf]
      have := Finset.card_image_le (f := p.tier (Sum.inl i))
        (s := ((sunClique r).neighborFinset (Sum.inl i)).filter
          (fun w ↦ p.tier (Sum.inl i) w < p.tier (Sum.inl i) (Sum.inr (i, bestLeaf i))))
      omega
    rcases hc with rfl | rfl
    · exact hdense_le.trans hcomp_le
    · exact hcomp_le
  refine ⟨μ, Roommates.isAcceptable_unionDisjoint hdisj hacc₀_G hacc_ν, ?_⟩
  intro u v ⟨huv, _, hu, hv⟩
  rw [hsk] at hu hv
  -- Neither u nor v can be a leaf (degree 1 => rank ≤ 2, while 1 + (r + 2) ≥ 3)
  have hleaf_le : ∀ i ℓ, p.rank c (Sum.inr (i, ℓ)) (μ.val (Sum.inr (i, ℓ))) ≤ 2 := by
    intro i ℓ
    have h1eq : TieProfile.scaleK c 1 = 1 := by rcases hc with rfl | rfl <;> rfl
    have h2eq : TieProfile.scaleK c 2 = 2 := by rcases hc with rfl | rfl <;> rfl
    rcases (Roommates.isAcceptable_unionDisjoint hdisj hacc₀_G hacc_ν) (Sum.inr (i, ℓ)) with hf | ha
    · change μ.val (Sum.inr (i, ℓ)) = Sum.inr (i, ℓ) at hf
      rw [hf]
      have hs := rank_self_le_scale_deg_add_one c p (Sum.inr (i, ℓ))
      rw [sunClique_degree_inr] at hs
      change p.rank c (Sum.inr (i, ℓ)) (Sum.inr (i, ℓ)) ≤ TieProfile.scaleK c 2 at hs
      omega
    · have hs := rank_adj_le_scale_deg c p ha
      rw [sunClique_degree_inr] at hs
      change p.rank c (Sum.inr (i, ℓ)) (μ.val (Sum.inr (i, ℓ))) ≤ TieProfile.scaleK c 1 at hs
      omega
  have hu_inl : ∀ i ℓ, u ≠ Sum.inr (i, ℓ) := by
    intro i ℓ heq; subst heq
    have h1 := scaleK_one_le_rank_adj c p huv
    have h1eq : TieProfile.scaleK c 1 = 1 := by rcases hc with rfl | rfl <;> rfl
    have hle := hleaf_le i ℓ; omega
  have hv_inl : ∀ i ℓ, v ≠ Sum.inr (i, ℓ) := by
    intro i ℓ heq; subst heq
    have h1 := scaleK_one_le_rank_adj c p huv.symm
    have h1eq : TieProfile.scaleK c 1 = 1 := by rcases hc with rfl | rfl <;> rfl
    have hle := hleaf_le i ℓ; omega
  rcases u with i | ⟨i, ℓ⟩
  · rcases v with j | ⟨j, ℓ⟩
    · have hij : i ≠ j := huv
      have h1eq : TieProfile.scaleK c 1 = 1 := by rcases hc with rfl | rfl <;> rfl
      have hpos_u := scaleK_one_le_rank_adj c p huv
      have hpos_v := scaleK_one_le_rank_adj c p huv.symm
      by_cases hi0 : μ₀.val (Sum.inl i) ≠ Sum.inl i
      · rw [Roommates.unionDisjoint_apply_of_moved hdisj hi0] at hu
        have hg := hgood₀ (Sum.inl i) hi0; omega
      push_neg at hi0
      by_cases hj0 : μ₀.val (Sum.inl j) ≠ Sum.inl j
      · rw [Roommates.unionDisjoint_apply_of_moved hdisj hj0] at hv
        have hg := hgood₀ (Sum.inl j) hj0; omega
      push_neg at hj0
      rw [Roommates.unionDisjoint_apply_of_fixed hdisj hi0] at hu
      rw [Roommates.unionDisjoint_apply_of_fixed hdisj hj0] at hv
      have hνi : ν.val (Sum.inl i) = Sum.inr (i, bestLeaf i) := by dsimp [ν, νfun]; rw [if_pos hi0]
      have hνj : ν.val (Sum.inl j) = Sum.inr (j, bestLeaf j) := by dsimp [ν, νfun]; rw [if_pos hj0]
      rw [hνi] at hu; rw [hνj] at hv
      have hbi := hbest_rank i; have hbj := hbest_rank j
      exact hmax₀ (Sum.inl i) (Sum.inl j) hi0 hj0 hij ⟨by omega, by omega⟩
    · exact absurd rfl (hv_inl j ℓ)
  · exact absurd rfl (hu_inl i ℓ)

/-- Explicit `maxRank` profile on `sunClique r` with no `(2r + 1)`-stable matching. -/
private def sunCliqueMaxProfile (r : ℕ) : TieProfile (sunClique r) where
  tier u v := match u, v with
    | Sum.inl i, Sum.inl j => if j.val = (i.val + 1) % (2 * r + 3) then 0 else 1
    | Sum.inl _, Sum.inr _ => 2
    | Sum.inr _, _ => 0

private lemma sunCliqueMaxProfile_rankMax_succ (r : ℕ) (i j : Fin (2 * r + 3))
    (hsucc : j.val = (i.val + 1) % (2 * r + 3)) :
    (sunCliqueMaxProfile r).rankMax (Sum.inl i) (Sum.inl j) = 1 := by
  have hij : i ≠ j := by
    intro heq; subst heq
    have hi_lt := i.isLt
    by_cases hlast : i.val + 1 = 2 * r + 3
    · rw [hlast, Nat.mod_self] at hsucc; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
  unfold TieProfile.rankMax
  rw [if_pos (show (sunClique r).Adj (Sum.inl i) (Sum.inl j) from hij)]
  have hfilt : ((sunClique r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (sunCliqueMaxProfile r).tier (Sum.inl i) w ≤
        (sunCliqueMaxProfile r).tier (Sum.inl i) (Sum.inl j)) = {Sum.inl j} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with k | ⟨k, ℓ⟩
    · simp only [sunClique, sunCliqueMaxProfile, hsucc, ↓reduceIte]
      constructor
      · rintro ⟨_, hle⟩
        split_ifs at hle with hk
        · congr 1; exact Fin.ext (hk.trans hsucc.symm)
        · omega
      · intro h; injection h with hk; subst hk; simp [hij, hsucc]
    · simp [sunClique, sunCliqueMaxProfile, hsucc]
  rw [hfilt, Finset.card_singleton]

private lemma sunCliqueMaxProfile_rankMax_clique_other (r : ℕ) (i j : Fin (2 * r + 3))
    (hij : i ≠ j) (hnsucc : j.val ≠ (i.val + 1) % (2 * r + 3)) :
    (sunCliqueMaxProfile r).rankMax (Sum.inl i) (Sum.inl j) = 2 * r + 2 := by
  unfold TieProfile.rankMax
  rw [if_pos (show (sunClique r).Adj (Sum.inl i) (Sum.inl j) from hij)]
  have hfilt : ((sunClique r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (sunCliqueMaxProfile r).tier (Sum.inl i) w ≤
        (sunCliqueMaxProfile r).tier (Sum.inl i) (Sum.inl j)) =
      (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
      Finset.mem_erase, Finset.mem_univ, Function.Embedding.coeFn_mk]
    rcases w with k | ⟨k, ℓ⟩
    · simp only [sunClique, sunCliqueMaxProfile, hnsucc, ↓reduceIte]
      constructor
      · rintro ⟨hne, _⟩; exact ⟨k, ⟨hne.symm, trivial⟩, rfl⟩
      · rintro ⟨k', hk', h⟩; cases h; refine ⟨hk'.1.symm, ?_⟩; split_ifs <;> omega
    · simp [sunClique, sunCliqueMaxProfile, hnsucc]
  rw [hfilt, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

private lemma sunCliqueMaxProfile_rankMax_leaf (r : ℕ) (i : Fin (2 * r + 3)) (ℓ : Fin (2 * r + 1)) :
    (sunCliqueMaxProfile r).rankMax (Sum.inl i) (Sum.inr (i, ℓ)) = 4 * r + 3 := by
  unfold TieProfile.rankMax
  rw [if_pos (show (sunClique r).Adj (Sum.inl i) (Sum.inr (i, ℓ)) from rfl)]
  have hfilt : ((sunClique r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (sunCliqueMaxProfile r).tier (Sum.inl i) w ≤
        (sunCliqueMaxProfile r).tier (Sum.inl i) (Sum.inr (i, ℓ))) =
      (sunClique r).neighborFinset (Sum.inl i) := by
    apply Finset.filter_true_of_mem
    intro w _
    rcases w with k | ⟨k, ℓ'⟩
    · simp only [sunCliqueMaxProfile]; split_ifs <;> omega
    · simp [sunCliqueMaxProfile]
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, sunClique_degree_inl]

/-- No `(2r + 1)`-stable matching exists for `sunCliqueMaxProfile r` under `maxRank`. -/
theorem not_tieGraphBound_sunClique_maxRank (r : ℕ) :
    ¬ TieGraphBound .maxRank (sunClique r) (2 * r + 1) := by
  intro hbound
  obtain ⟨μ, hacc, hstab⟩ := hbound (sunCliqueMaxProfile r)
  -- Since 2r + 3 is odd, some clique vertex i is NOT matched to another clique vertex.
  let S : Finset (Fin (2 * r + 3)) := Finset.univ.filter fun i ↦
    ∃ j : Fin (2 * r + 3), j ≠ i ∧ μ.val (Sum.inl i) = Sum.inl j
  have hS_ne : S ≠ Finset.univ := by
    intro hSu
    -- μ restricts to a fixed-point-free involution on Fin (2r + 3), contradicting oddness.
    have hinv_inl : ∀ i : Fin (2 * r + 3), ∃ j : Fin (2 * r + 3), j ≠ i ∧ μ.val (Sum.inl i) = Sum.inl j := by
      intro i
      have hi : i ∈ S := hSu ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    choose f hfne hfeq using hinv_inl
    have hf_inv : Function.Involutive f := by
      intro i
      have h1 : Sum.inl (f (f i)) = μ.val (Sum.inl (f i)) := (hfeq (f i)).symm
      rw [← hfeq i, μ.prop (Sum.inl i)] at h1
      exact Sum.inl.inj h1
    have heven := even_card_of_fpf_invol Finset.univ f
      (fun i _ ↦ hf_inv i)
      (fun i _ ↦ Finset.mem_univ (f i))
      (fun i _ ↦ hfne i)
    rw [Finset.card_fin] at heven
    rcases heven with ⟨m, hm⟩
    omega
  have hex : ∃ i : Fin (2 * r + 3), i ∉ S := by
    by_contra hall; push_neg at hall
    exact hS_ne (Finset.eq_univ_of_forall hall)
  obtain ⟨i, hiS⟩ := hex
  -- Take prev with (prev + 1) % (2r + 3) = i
  let prev : Fin (2 * r + 3) := ⟨(i.val + (2 * r + 2)) % (2 * r + 3), Nat.mod_lt _ (by omega)⟩
  have hsucc : i.val = (prev.val + 1) % (2 * r + 3) := by
    dsimp [prev]
    have hi_lt := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : (i.val + (2 * r + 2)) % (2 * r + 3) = i.val - 1 := by
        have : i.val + (2 * r + 2) = (2 * r + 3) + (i.val - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi_lt]
  have hprev_ne_i : prev ≠ i := by
    intro h
    have hv : prev.val = i.val := congrArg Fin.val h
    rw [hv] at hsucc
    have hi_lt := i.isLt
    by_cases hlast : i.val + 1 = 2 * r + 3
    · rw [hlast, Nat.mod_self] at hsucc; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
  have hnsucc_rev : prev.val ≠ (i.val + 1) % (2 * r + 3) := by
    have hi_lt := i.isLt
    intro heq
    rw [heq] at hsucc
    have h2 : ((i.val + 1) % (2 * r + 3) + 1) % (2 * r + 3) = (i.val + 2) % (2 * r + 3) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2] at hsucc
    by_cases hlt2 : i.val + 2 < 2 * r + 3
    · rw [Nat.mod_eq_of_lt hlt2] at hsucc; omega
    · have hsub : i.val + 2 = (2 * r + 3) + (i.val + 2 - (2 * r + 3)) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hsucc; omega
  have hμ_i_ge : 4 * r + 3 ≤ (sunCliqueMaxProfile r).rankMax (Sum.inl i) (μ.val (Sum.inl i)) := by
    rcases hacc (Sum.inl i) with hf | ha
    · rw [hf, TieProfile.rankMax_self, sunClique_degree_inl]; omega
    · rcases h_eq : μ.val (Sum.inl i) with j | ⟨j, ℓ⟩
      · rw [h_eq] at ha
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, ha.symm, h_eq⟩) hiS
      · rw [h_eq] at ha; simp only [sunClique] at ha; subst ha
        rw [sunCliqueMaxProfile_rankMax_leaf]
  have hμ_prev_ne : μ.val (Sum.inl prev) ≠ Sum.inl i := by
    intro heq
    have h1 := congrArg μ.val heq
    rw [μ.prop] at h1
    exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, prev, hprev_ne_i, h1.symm⟩)
  have hμ_prev_ge : 2 * r + 2 ≤ (sunCliqueMaxProfile r).rankMax (Sum.inl prev) (μ.val (Sum.inl prev)) := by
    rcases hacc (Sum.inl prev) with hf | ha
    · rw [hf, TieProfile.rankMax_self, sunClique_degree_inl]; omega
    · rcases h_eq : μ.val (Sum.inl prev) with j | ⟨j, ℓ⟩
      · rw [h_eq] at ha hμ_prev_ne
        have hj_nsucc : j.val ≠ (prev.val + 1) % (2 * r + 3) := by
          intro h; exact hμ_prev_ne (congrArg Sum.inl (Fin.ext (h.trans hsucc.symm)))
        rw [sunCliqueMaxProfile_rankMax_clique_other r prev j ha hj_nsucc]
      · rw [h_eq] at ha; simp only [sunClique] at ha; subst ha
        rw [sunCliqueMaxProfile_rankMax_leaf]; omega
  have hr_pi : (sunCliqueMaxProfile r).rankMax (Sum.inl prev) (Sum.inl i) = 1 :=
    sunCliqueMaxProfile_rankMax_succ r prev i hsucc
  have hr_ip : (sunCliqueMaxProfile r).rankMax (Sum.inl i) (Sum.inl prev) = 2 * r + 2 :=
    sunCliqueMaxProfile_rankMax_clique_other r i prev hprev_ne_i.symm hnsucc_rev
  exact hstab (Sum.inl prev) (Sum.inl i) ⟨hprev_ne_i, hμ_prev_ne, by
    change (sunCliqueMaxProfile r).rankMax (Sum.inl prev) (Sum.inl i) + (2 * r + 1) ≤
      (sunCliqueMaxProfile r).rankMax (Sum.inl prev) (μ.val (Sum.inl prev))
    omega, by
    change (sunCliqueMaxProfile r).rankMax (Sum.inl i) (Sum.inl prev) + (2 * r + 1) ≤
      (sunCliqueMaxProfile r).rankMax (Sum.inl i) (μ.val (Sum.inl i))
    omega⟩

/-- **Theorem T1.10(a):** Exact `maxRank` threshold of `sunClique r = K_{2r+3}^{+(2r+1)}` is `2r + 2`,
while its `strict` (= `dense`) and `comp` thresholds are at most `r + 2`. -/
theorem tiesGraphThreshold_sunClique_maxRank_eq (r : ℕ) :
    tiesGraphThreshold .maxRank (sunClique r) = 2 * r + 2 := by
  apply le_antisymm
  · refine tiesGraphThreshold_le (by omega) ?_
    have hspec := (tiesDegreeThreshold_spec .maxRank (4 * r + 3)).2
    rw [tiesDegreeThreshold_eq] at hspec
    have hceil : (4 * r + 3 + 2) / 2 = 2 * r + 2 := by omega
    rw [hceil] at hspec
    exact fun p ↦ hspec (SunCliqueV r) (sunClique r) p (sunClique_degree_le r)
  · refine le_tiesGraphThreshold fun k hk hbound ↦ ?_
    by_contra hlt
    exact not_tieGraphBound_sunClique_maxRank r fun p ↦
      let ⟨μ, hμ⟩ := hbound p
      ⟨μ, hμ.mono (by omega)⟩

theorem tiesGraphThreshold_sunClique_dense_le (r : ℕ) :
    tiesGraphThreshold .dense (sunClique r) ≤ r + 2 :=
  tiesGraphThreshold_le (by omega) (tieGraphBound_sunClique_dense_comp r (Or.inl rfl))

theorem graphThreshold_sunClique_le (r : ℕ) :
    graphThreshold (sunClique r) ≤ r + 2 := by
  rw [← tiesGraphThreshold_dense_eq]; exact tiesGraphThreshold_sunClique_dense_le r

theorem tiesGraphThreshold_sunClique_comp_le (r : ℕ) :
    tiesGraphThreshold .comp (sunClique r) ≤ r + 2 :=
  tiesGraphThreshold_le (by omega) (tieGraphBound_sunClique_dense_comp r (Or.inr rfl))

/-- **Theorem T1.10(b) (Unbounded separation between `maxRank` and `strict`/`comp`):**
For every `M : ℕ`, `sunClique M` satisfies
`graphThreshold (sunClique M) + M ≤ tiesGraphThreshold .maxRank (sunClique M)` and
`tiesGraphThreshold .comp (sunClique M) + M ≤ tiesGraphThreshold .maxRank (sunClique M)`.
In particular (`M = 2`, on `K_7^{+5}` with 42 vertices), `tiesGraphThreshold .maxRank G ≤ graphThreshold G + 1`
is FALSE in general. -/
theorem sunClique_maxRank_gap (M : ℕ) :
    graphThreshold (sunClique M) + M ≤ tiesGraphThreshold .maxRank (sunClique M) ∧
    tiesGraphThreshold .comp (sunClique M) + M ≤ tiesGraphThreshold .maxRank (sunClique M) := by
  have h1 := graphThreshold_sunClique_le M
  have h2 := tiesGraphThreshold_sunClique_comp_le M
  have h3 := tiesGraphThreshold_sunClique_maxRank_eq M
  omega

theorem not_maxRank_le_strict_add_one :
    ¬ (∀ (r : ℕ), tiesGraphThreshold .maxRank (sunClique r) ≤ graphThreshold (sunClique r) + 1) := by
  intro h
  have h2 := h 2
  have hgap := (sunClique_maxRank_gap 2).1
  omega

/-- Under `midRank`, `sunClique r` satisfies `TieGraphBound .midRank (sunClique r) ((3 * r + 4) / 2)`. -/
theorem tieGraphBound_sunClique_midRank (r : ℕ) :
    TieGraphBound .midRank (sunClique r) ((3 * r + 4) / 2) := by
  classical
  intro p
  let k : ℕ := (3 * r + 4) / 2
  have hk_ge2 : 2 ≤ k := by omega
  have hsk : TieProfile.scaleK .midRank k = 2 * k := rfl
  let Gc : SimpleGraph (SunCliqueV r) := {
    Adj := fun u v ↦ match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | _, _ => False
    symm := by intro u v h; rcases u with i | p1 <;> rcases v with j | p2 <;> simp_all [ne_comm]
    loopless := by intro u; rcases u with i | p1 <;> simp
  }
  obtain ⟨μ₀, hacc₀, hgood₀, hmax₀⟩ := exists_max_good_tie_matching Gc (p.rank .midRank) (2 * k)
  have hbest : ∀ i : Fin (2 * r + 3), ∃ ℓ : Fin (2 * r + 1),
      ∀ ℓ' : Fin (2 * r + 1), p.tier (Sum.inl i) (Sum.inr (i, ℓ)) ≤ p.tier (Sum.inl i) (Sum.inr (i, ℓ')) := by
    intro i
    obtain ⟨ℓ, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun ℓ : Fin (2 * r + 1) ↦ p.tier (Sum.inl i) (Sum.inr (i, ℓ)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨ℓ, fun ℓ' ↦ hmin ℓ' (Finset.mem_univ ℓ')⟩
  choose bestLeaf hbestLeaf using hbest
  let νfun : SunCliqueV r → SunCliqueV r := fun v ↦
    match v with
    | Sum.inl i => if μ₀.val (Sum.inl i) = Sum.inl i then Sum.inr (i, bestLeaf i) else Sum.inl i
    | Sum.inr (i, ℓ) => if μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i then Sum.inl i else Sum.inr (i, ℓ)
  have hν_inv : Function.Involutive νfun := by
    intro v; rcases v with i | ⟨i, ℓ⟩
    · dsimp [νfun]; by_cases h : μ₀.val (Sum.inl i) = Sum.inl i <;> simp [h]
    · dsimp [νfun]; by_cases h : μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i
      · simp [h.1, h.2]
      · simp [h]
  let ν : Matching (SunCliqueV r) := ⟨Function.Involutive.toPerm νfun hν_inv, hν_inv⟩
  have hμ₀_fix_inr : ∀ i ℓ, μ₀.val (Sum.inr (i, ℓ)) = Sum.inr (i, ℓ) := fun i ℓ ↦ by
    rcases hacc₀ (Sum.inr (i, ℓ)) with hf | ha; exact hf; cases ha
  have hdisj : ∀ x, ν.val x ≠ x → μ₀.val x = x := fun x hx ↦ by
    rcases x with i | ⟨i, ℓ⟩
    · dsimp [ν, νfun] at hx; by_contra hne; rw [if_neg hne] at hx; exact hx rfl
    · exact hμ₀_fix_inr i ℓ
  have hacc₀_G : IsAcceptable (sunClique r) μ₀ := fun x ↦ by
    rcases hacc₀ x with hf | ha
    · exact Or.inl hf
    · right; rcases x with i | p1 <;> cases h_eq : μ₀.val _ <;> simp_all [Gc, sunClique]
  have hacc_ν : IsAcceptable (sunClique r) ν := fun x ↦ by
    rcases x with i | ⟨i, ℓ⟩
    · dsimp [ν, νfun]; by_cases h : μ₀.val (Sum.inl i) = Sum.inl i
      · right; rw [if_pos h]; simp [sunClique]
      · left; rw [if_neg h]
    · dsimp [ν, νfun]; by_cases h : μ₀.val (Sum.inl i) = Sum.inl i ∧ ℓ = bestLeaf i
      · right; rw [if_pos h]; simp [sunClique]
      · left; rw [if_neg h]
  let μ := Roommates.unionDisjoint μ₀ ν hdisj
  have hbest_rank : ∀ i : Fin (2 * r + 3),
      p.rank .midRank (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 6 * r + 6 := fun i ↦ by
    have hadj_leaf : (sunClique r).Adj (Sum.inl i) (Sum.inr (i, bestLeaf i)) := by simp [sunClique]
    have hcomp_le : p.rankComp (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 2 * r + 3 := by
      unfold TieProfile.rankComp; rw [if_pos hadj_leaf]
      have hsub : ((sunClique r).neighborFinset (Sum.inl i)).filter
          (fun w ↦ p.tier (Sum.inl i) w < p.tier (Sum.inl i) (Sum.inr (i, bestLeaf i))) ⊆
          (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro w hw
        have ⟨hwN, hwlt⟩ := Finset.mem_filter.mp hw
        have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
        rcases w with j | ⟨j, ℓ⟩
        · simp only [sunClique] at hwadj
          exact Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨hwadj.symm, Finset.mem_univ j⟩, rfl⟩
        · simp only [sunClique] at hwadj; subst hwadj; have := hbestLeaf i ℓ; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hcard; omega
    have hmax_le : p.rankMax (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 4 * r + 3 := by
      have h := rank_adj_le_scale_deg .maxRank p hadj_leaf
      rw [sunClique_degree_inl] at h; exact h
    change p.rankComp (Sum.inl i) (Sum.inr (i, bestLeaf i)) +
      p.rankMax (Sum.inl i) (Sum.inr (i, bestLeaf i)) ≤ 6 * r + 6
    omega
  refine ⟨μ, Roommates.isAcceptable_unionDisjoint hdisj hacc₀_G hacc_ν, fun u v ⟨huv, _, hu, hv⟩ ↦ ?_⟩
  rw [hsk] at hu hv
  have hleaf_le : ∀ i ℓ, p.rank .midRank (Sum.inr (i, ℓ)) (μ.val (Sum.inr (i, ℓ))) ≤ 4 := fun i ℓ ↦ by
    rcases (Roommates.isAcceptable_unionDisjoint hdisj hacc₀_G hacc_ν) (Sum.inr (i, ℓ)) with hf | ha
    · change μ.val (Sum.inr (i, ℓ)) = Sum.inr (i, ℓ) at hf; rw [hf]
      have hs := rank_self_le_scale_deg_add_one .midRank p (Sum.inr (i, ℓ))
      rw [sunClique_degree_inr] at hs; exact hs
    · have hs := rank_adj_le_scale_deg .midRank p ha
      rw [sunClique_degree_inr] at hs
      change p.rank .midRank (Sum.inr (i, ℓ)) (μ.val (Sum.inr (i, ℓ))) ≤ 2 at hs; omega
  rcases u with i | ⟨i, ℓ⟩
  · rcases v with j | ⟨j, ℓ⟩
    · have hij : i ≠ j := huv
      have hpos_u : 2 ≤ p.rank .midRank (Sum.inl i) (Sum.inl j) := scaleK_one_le_rank_adj .midRank p huv
      have hpos_v : 2 ≤ p.rank .midRank (Sum.inl j) (Sum.inl i) := scaleK_one_le_rank_adj .midRank p huv.symm
      by_cases hi0 : μ₀.val (Sum.inl i) ≠ Sum.inl i
      · rw [Roommates.unionDisjoint_apply_of_moved hdisj hi0] at hu
        have hg := hgood₀ (Sum.inl i) hi0; omega
      push_neg at hi0
      by_cases hj0 : μ₀.val (Sum.inl j) ≠ Sum.inl j
      · rw [Roommates.unionDisjoint_apply_of_moved hdisj hj0] at hv
        have hg := hgood₀ (Sum.inl j) hj0; omega
      push_neg at hj0
      rw [Roommates.unionDisjoint_apply_of_fixed hdisj hi0] at hu
      rw [Roommates.unionDisjoint_apply_of_fixed hdisj hj0] at hv
      have hνi : ν.val (Sum.inl i) = Sum.inr (i, bestLeaf i) := by dsimp [ν, νfun]; rw [if_pos hi0]
      have hνj : ν.val (Sum.inl j) = Sum.inr (j, bestLeaf j) := by dsimp [ν, νfun]; rw [if_pos hj0]
      rw [hνi] at hu; rw [hνj] at hv
      have hbi := hbest_rank i; have hbj := hbest_rank j
      exact hmax₀ (Sum.inl i) (Sum.inl j) hi0 hj0 hij ⟨by omega, by omega⟩
    · have hpos : 2 ≤ p.rank .midRank (Sum.inr (j, ℓ)) (Sum.inl i) := scaleK_one_le_rank_adj .midRank p huv.symm
      have hle := hleaf_le j ℓ; omega
  · have hpos : 2 ≤ p.rank .midRank (Sum.inr (i, ℓ)) v := scaleK_one_le_rank_adj .midRank p huv
    have hle := hleaf_le i ℓ; omega

theorem tiesGraphThreshold_sunClique_midRank_le (r : ℕ) :
    tiesGraphThreshold .midRank (sunClique r) ≤ (3 * r + 4) / 2 :=
  tiesGraphThreshold_le (by omega) (tieGraphBound_sunClique_midRank r)

/-- Unbounded separation `maxRank - midRank` on `sunClique`: for every `M`,
`sunClique (2 * M + 2)` satisfies `midRank + M + 1 ≤ maxRank` (at `M = 0`, 42 vertices, `midRank ≤ 5 < 6 = maxRank`). -/
theorem sunClique_maxRank_midRank_gap (M : ℕ) :
    tiesGraphThreshold .midRank (sunClique (2 * M + 2)) + (M + 1) ≤
    tiesGraphThreshold .maxRank (sunClique (2 * M + 2)) := by
  have h1 := tiesGraphThreshold_sunClique_midRank_le (2 * M + 2)
  have h2 := tiesGraphThreshold_sunClique_maxRank_eq (2 * M + 2)
  omega

end SunCliqueSeparation

/-! ### Theorem T4.6: Exact Strong `k`-Stability Degree Thresholds for `midRank` and `dense` -/

section StrongDegreeDenseMid

private lemma rankComp_le_rankMax_adj {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} (huv : G.Adj u v) :
    p.rankComp u v ≤ p.rankMax u v := by
  unfold TieProfile.rankComp TieProfile.rankMax
  rw [if_pos huv, if_pos huv]
  let Slt := (G.neighborFinset u).filter (fun w ↦ p.tier u w < p.tier u v)
  let Sle := (G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ p.tier u v)
  have hv_le : v ∈ Sle := Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv, le_rfl⟩
  have hsub : Slt ⊆ Sle.erase v := by
    intro w hw
    have ⟨hN, hlt⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hN, le_of_lt hlt⟩⟩
    intro heq; subst heq; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv_le] at hcard
  have hpos : 1 ≤ Sle.card := Finset.card_pos.mpr ⟨v, hv_le⟩
  change 1 + Slt.card ≤ Sle.card
  omega

private lemma rankMid2_bounds_adj {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} (huv : G.Adj u v) :
    2 ≤ p.rankMid2 u v ∧ p.rankMid2 u v ≤ 2 * G.degree u := by
  have hpos := p.rankMid2_pos u v huv
  have hcm := rankComp_le_rankMax_adj p huv
  have hm := rankMax_le_degree p huv
  unfold TieProfile.rankMid2 at hpos ⊢
  omega

private lemma rankMid2_eq_two_iff_rankMax_eq_one {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} (huv : G.Adj u v) :
    p.rankMid2 u v = 2 ↔ p.rankMax u v = 1 := by
  have hc := p.rankComp_pos u v huv
  have hm := p.rankMax_pos u v huv
  have hcm := rankComp_le_rankMax_adj p huv
  unfold TieProfile.rankMid2
  omega

/-- At `k = Δ` on any graph with max degree `≤ Δ`, strong `Δ`-blocking under `midRank` and
under `maxRank` are equivalent. -/
theorem isStrongKBlockingPair_midRank_iff_maxRank_at_maxDeg {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : TieProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) (u v : α) :
    p.IsStrongKBlockingPair .midRank Δ μ u v ↔ p.IsStrongKBlockingPair .maxRank Δ μ u v := by
  unfold TieProfile.IsStrongKBlockingPair
  refine and_congr_right fun huv ↦ and_congr_right fun hne ↦ ?_
  have hweak : p.rank .midRank v u ≤ p.rank .midRank v (μ.val v) ↔
      p.rank .maxRank v u ≤ p.rank .maxRank v (μ.val v) := by
    rw [rank_le_iff_weakPref p .midRank huv.symm (hacc v),
        rank_le_iff_weakPref p .maxRank huv.symm (hacc v)]
  refine and_congr ?_ hweak
  dsimp [TieProfile.rank, TieProfile.scaleK]
  have hmid_uv := rankMid2_bounds_adj p huv
  have hmax_uv_pos := p.rankMax_pos u v huv
  rcases hacc u with hself | hadj_u
  · rw [hself, TieProfile.rankMid2_self, TieProfile.rankMax_self]
    have hdu := hdeg u
    have hiff := rankMid2_eq_two_iff_rankMax_eq_one p huv
    constructor <;> intro h <;> omega
  · have hmid_μ := rankMid2_bounds_adj p hadj_u
    have hmax_μ := rankMax_le_degree p hadj_u
    have hdu := hdeg u
    constructor <;> intro h <;> omega

theorem isStrongKStable_midRank_iff_maxRank_at_maxDeg {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : TieProfile G) (μ : Matching α) :
    p.IsStrongKStable .midRank Δ μ ↔ p.IsStrongKStable .maxRank Δ μ := by
  unfold TieProfile.IsStrongKStable
  refine and_congr_right fun hacc ↦ ?_
  constructor <;> intro h u v hbp
  · exact h u v ((isStrongKBlockingPair_midRank_iff_maxRank_at_maxDeg hdeg p hacc u v).mpr hbp)
  · exact h u v ((isStrongKBlockingPair_midRank_iff_maxRank_at_maxDeg hdeg p hacc u v).mp hbp)

/-- **Theorem T4.6(a): Exact strong `k`-stability degree threshold under Convention (d) (`midRank`):**
`strongDegreeThreshold .midRank Δ = if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1`. -/
theorem strongDegreeThreshold_midRank (Δ : ℕ) :
    strongDegreeThreshold .midRank Δ =
      if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1 := by
  split_ifs with h1 h2
  · exact strongDegreeThreshold_le_one .midRank h1
  · subst h2
    apply le_antisymm
    · refine strongDegreeThreshold_le .midRank 2 (by omega) fun α _ _ G _ p hdeg ↦ ?_
      have hmax := (strongDegreeThreshold_spec .maxRank 2).2
      rw [strongDegreeThreshold_maxRank] at hmax
      dsimp at hmax
      obtain ⟨μ, hμ⟩ := hmax α G p hdeg
      exact ⟨μ, (isStrongKStable_midRank_iff_maxRank_at_maxDeg hdeg p μ).mpr hμ⟩
    · have hK3 := strongCompleteThreshold_midRank (N := 3) (by omega)
      have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
      simp only [hodd3, ↓reduceIte] at hK3
      norm_num at hK3
      have hle := strongGraphThreshold_le_strongDegreeThreshold .midRank
        (⊤ : SimpleGraph (Fin 3)) (Δ := 2) fun v ↦ by
          rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
      unfold strongCompleteThreshold at hK3; omega
  · apply le_antisymm (strongDegreeThreshold_le_succ .midRank Δ)
    by_contra hlt
    have hle : strongDegreeThreshold .midRank Δ ≤ Δ := by omega
    have hbm : IsStrongDegreeBound .midRank Δ Δ :=
      (strongDegreeThreshold_spec .midRank Δ).2.of_le hle
    have hbmax : IsStrongDegreeBound .maxRank Δ Δ := fun α _ _ G _ p hdeg ↦
      let ⟨μ, hμ⟩ := hbm α G p hdeg
      ⟨μ, (isStrongKStable_midRank_iff_maxRank_at_maxDeg hdeg p μ).mp hμ⟩
    have hle_max := strongDegreeThreshold_le .maxRank Δ (by omega) hbmax
    rw [strongDegreeThreshold_maxRank_of_ge_three (by omega)] at hle_max
    omega

private lemma rankDense_le_degree {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α} (huv : G.Adj u v) :
    p.rankDense u v ≤ G.degree u := by
  unfold TieProfile.rankDense
  rw [if_pos huv]
  let S := (G.neighborFinset u).filter (fun w ↦ p.tier u w < p.tier u v)
  have hv_not : v ∉ S := by simp [S]
  have hsub : S ⊆ (G.neighborFinset u).erase v := by
    intro w hw
    have ⟨hN, hlt⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_erase.mpr ⟨?_, hN⟩
    intro heq; subst heq; omega
  have hcard : (S.image (p.tier u)).card ≤ S.card := Finset.card_image_le
  have hle_erase : S.card ≤ ((G.neighborFinset u).erase v).card := Finset.card_le_card hsub
  have hvN : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv
  rw [Finset.card_erase_of_mem hvN, SimpleGraph.card_neighborFinset_eq_degree] at hle_erase
  have hdeg_pos : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, hvN⟩
  change 1 + (S.image (p.tier u)).card ≤ G.degree u
  omega

private lemma rankDense_self_eq_succ_of_injOn {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (u : α)
    (hinj : Set.InjOn (p.tier u) (G.neighborFinset u : Set α)) :
    p.rankDense u u = G.degree u + 1 := by
  rw [TieProfile.rankDense_self, Finset.card_image_of_injOn hinj,
      SimpleGraph.card_neighborFinset_eq_degree]
  omega

private lemma rankDense_eq_one_of_tier_zero {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v : α}
    (huv : G.Adj u v) (h0 : p.tier u v = 0) :
    p.rankDense u v = 1 := by
  unfold TieProfile.rankDense
  rw [if_pos huv, h0]
  have hemp : (G.neighborFinset u).filter (fun w ↦ p.tier u w < 0) = ∅ := by
    ext w; simp
  rw [hemp]; simp

/-- For `Δ = 2`, strong `2`-blocking under `dense` implies strong `2`-blocking under `maxRank`. -/
private lemma isStrongKBlockingPair_dense_to_maxRank_two {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    (p : TieProfile G) {μ : Matching α} (hacc : IsAcceptable G μ) {u v : α}
    (hbp : p.IsStrongKBlockingPair .dense 2 μ u v) :
    p.IsStrongKBlockingPair .maxRank 2 μ u v := by
  rcases hbp with ⟨huv, hne, hu, hv⟩
  refine ⟨huv, hne, ?_, ?_⟩
  · dsimp [TieProfile.rank, TieProfile.scaleK] at hu ⊢
    have hpos := p.rankDense_pos u v huv
    rcases hacc u with hself | hadj_u
    · rw [hself] at hu ⊢
      have hdu := hdeg u
      have hself_le : p.rankDense u u ≤ G.degree u + 1 := by
        rw [TieProfile.rankDense_self, ← SimpleGraph.card_neighborFinset_eq_degree]
        have := Finset.card_image_le (f := p.tier u) (s := G.neighborFinset u)
        omega
      have hdeg2 : G.degree u = 2 := by omega
      have hrd_u : p.rankDense u u = 3 := by omega
      have hrd_v : p.rankDense u v = 1 := by omega
      -- Since image has card 2 = (neighborFinset u).card, p.tier u is injective on neighborFinset u
      have himg_eq : ((G.neighborFinset u).image (p.tier u)).card = (G.neighborFinset u).card := by
        rw [TieProfile.rankDense_self] at hrd_u
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2]; omega
      have hinj : Set.InjOn (p.tier u) (G.neighborFinset u : Set α) :=
        Finset.injOn_of_card_image_eq himg_eq
      -- Since rankDense u v = 1, no neighbor has tier strictly less than v; by injectivity, v is unique ≤
      have hno_lt : ∀ w, G.Adj u w → ¬ (p.tier u w < p.tier u v) := by
        intro w hw hlt
        unfold TieProfile.rankDense at hrd_v
        rw [if_pos huv] at hrd_v
        have hwmem : p.tier u w ∈ ((G.neighborFinset u).filter (fun z ↦ p.tier u z < p.tier u v)).image (p.tier u) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw, hlt⟩)
        have hpos_img : 1 ≤ (((G.neighborFinset u).filter (fun z ↦ p.tier u z < p.tier u v)).image (p.tier u)).card :=
          Finset.card_pos.mpr ⟨_, hwmem⟩
        omega
      have hmax_v : p.rankMax u v = 1 := by
        unfold TieProfile.rankMax; rw [if_pos huv]
        have hfilt : (G.neighborFinset u).filter (fun z ↦ p.tier u z ≤ p.tier u v) = {v} := by
          ext z
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hle⟩
            have heq : p.tier u z = p.tier u v := by
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact absurd hlt (hno_lt z hz)
              · exact heq
            exact hinj ((SimpleGraph.mem_neighborFinset _ _ _).mpr hz)
              ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv) heq
          · rintro rfl; exact ⟨huv, le_rfl⟩
        rw [hfilt, Finset.card_singleton]
      rw [TieProfile.rankMax_self, hdeg2, hmax_v]
    · have hle_d := rankDense_le_degree p hadj_u
      have hdu := hdeg u
      omega
  · rw [rank_le_iff_weakPref p .maxRank huv.symm (hacc v)]
    exact (rank_le_iff_weakPref p .dense huv.symm (hacc v)).mp hv

theorem strongDegreeThreshold_dense_two :
    strongDegreeThreshold .dense 2 = 2 := by
  apply le_antisymm
  · refine strongDegreeThreshold_le .dense 2 (by omega) fun α _ _ G _ p hdeg ↦ ?_
    have hmax := (strongDegreeThreshold_spec .maxRank 2).2
    rw [strongDegreeThreshold_maxRank] at hmax
    dsimp at hmax
    obtain ⟨μ, hacc, hnb⟩ := hmax α G p hdeg
    exact ⟨μ, hacc, fun u v hbp ↦ hnb u v (isStrongKBlockingPair_dense_to_maxRank_two hdeg p hacc hbp)⟩
  · have hK3 := strongCompleteThreshold_dense (N := 3) (by omega)
    have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
    simp only [hodd3, ↓reduceIte] at hK3
    norm_num at hK3
    have hle := strongGraphThreshold_le_strongDegreeThreshold .dense
      (⊤ : SimpleGraph (Fin 3)) (Δ := 2) fun v ↦ by
        rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
    unfold strongCompleteThreshold at hK3; omega

/-- Strict-order-on-lobes profile on `oddLobeGraph m` (`Δ = 2m + 1`) witnessing
`strongDegreeThreshold .dense (2m + 1) ≥ 2m + 2`. -/
private noncomputable def oddLobeDenseProfile (m : ℕ) : TieProfile (oddLobeGraph m) where
  tier u v :=
    let code : OddLobeV m → ℕ := fun z ↦ (Fintype.equivFin (OddLobeV m) z).val
    match u with
    | Sum.inl () => 0
    | Sum.inr (_, Sum.inl ()) => if v = Sum.inl () then 0 else 1 + code v
    | Sum.inr (r1, Sum.inr te1) =>
        if v = Sum.inr (r1, Sum.inr (oddLobeMate te1)) then 0 else 1 + code v

private theorem oddLobeDenseProfile_inj_lobe (m : ℕ) (r : Fin 2)
    (u : Unit ⊕ (Fin (m + 1) × Fin 2)) :
    Function.Injective ((oddLobeDenseProfile m).tier (Sum.inr (r, u))) := by
  intro x y hxy
  have hcode_inj : Function.Injective (fun z : OddLobeV m ↦ (Fintype.equivFin (OddLobeV m) z).val) :=
    fun a b h ↦ (Fintype.equivFin (OddLobeV m)).injective (Fin.ext h)
  rcases u with ⟨⟩ | te
  · dsimp only [oddLobeDenseProfile] at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · omega
    · omega
    · exact hcode_inj (Nat.add_left_cancel hxy)
  · dsimp only [oddLobeDenseProfile] at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · omega
    · omega
    · exact hcode_inj (Nat.add_left_cancel hxy)

private theorem strongDegreeThreshold_dense_odd {m : ℕ} (hm : 1 ≤ m) :
    2 * m + 2 ≤ strongDegreeThreshold .dense (2 * m + 1) := by
  by_contra hlt
  have hle : strongDegreeThreshold .dense (2 * m + 1) ≤ 2 * m + 1 := by omega
  let p := oddLobeDenseProfile m
  obtain ⟨μ, hacc, hnb⟩ :=
    ((strongDegreeThreshold_spec .dense (2 * m + 1)).2.of_le hle)
      (OddLobeV m) (oddLobeGraph m) p (oddLobeGraph_degree_le hm)
  obtain ⟨r, u, _, hμu⟩ := oddLobeGraph_exists_unmatched_lobe hacc
  have hdeg_u : (oddLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 1 :=
    oddLobeGraph_degree_lobe hm r u
  have hru_self : p.rankDense (Sum.inr (r, u)) (Sum.inr (r, u)) = 2 * m + 2 := by
    rw [rankDense_self_eq_succ_of_injOn p _ (oddLobeDenseProfile_inj_lobe m r u).injOn, hdeg_u]
  rcases u with ⟨⟩ | te
  · have hadj : (oddLobeGraph m).Adj (Sum.inr (r, Sum.inl ())) (Sum.inl ()) := trivial
    have hru_v : p.rankDense (Sum.inr (r, Sum.inl ())) (Sum.inl ()) = 1 :=
      rankDense_eq_one_of_tier_zero p hadj (by simp [p, oddLobeDenseProfile])
    have hrx_le : p.rank .dense (Sum.inl ()) (Sum.inr (r, Sum.inl ())) ≤
        p.rank .dense (Sum.inl ()) (μ.val (Sum.inl ())) := by
      rw [rank_le_iff_weakPref p .dense hadj.symm (hacc (Sum.inl ()))]
      rcases hacc (Sum.inl ()) with hf | ha
      · exact Or.inl hf
      · exact Or.inr ⟨ha, by simp [p, oddLobeDenseProfile]⟩
    exact hnb (Sum.inr (r, Sum.inl ())) (Sum.inl ())
      ⟨hadj, by rw [hμu]; intro h; simp at h,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        hrx_le⟩
  · let v : OddLobeV m := Sum.inr (r, Sum.inr (oddLobeMate te))
    have hadj : (oddLobeGraph m).Adj (Sum.inr (r, Sum.inr te)) v :=
      oddLobeGraph_adj_mate hm r te
    have hru_v : p.rankDense (Sum.inr (r, Sum.inr te)) v = 1 :=
      rankDense_eq_one_of_tier_zero p hadj (by simp [p, oddLobeDenseProfile, v])
    have hrv_le : p.rank .dense v (Sum.inr (r, Sum.inr te)) ≤
        p.rank .dense v (μ.val v) := by
      rw [rank_le_iff_weakPref p .dense hadj.symm (hacc v)]
      rcases hacc v with hf | ha
      · exact Or.inl hf
      · refine Or.inr ⟨ha, ?_⟩
        have h0 : p.tier v (Sum.inr (r, Sum.inr te)) = 0 := by
          dsimp [p, oddLobeDenseProfile, v]
          rw [oddLobeMate_involutive, if_pos rfl]
        rw [h0]; exact Nat.zero_le _
    exact hnb (Sum.inr (r, Sum.inr te)) v
      ⟨hadj, by rw [hμu]; exact (oddLobeGraph m).ne_of_adj hadj,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        hrv_le⟩

/-- Strict-order-on-lobes profile on `evenLobeGraph m` (`Δ = 2m + 2`) witnessing
`strongDegreeThreshold .dense (2m + 2) ≥ 2m + 3`. -/
private noncomputable def evenLobeDenseProfile (m : ℕ) : TieProfile (evenLobeGraph m) where
  tier u v :=
    let code : EvenLobeV m → ℕ := fun z ↦ (Fintype.equivFin (EvenLobeV m) z).val
    match u with
    | Sum.inl () => 0
    | Sum.inr (r, Sum.inl _) =>
        if v = Sum.inl () then 0
        else if v = Sum.inr (r, Sum.inr (Sum.inl ())) then 1
        else 2 + code v
    | Sum.inr (r, Sum.inr (Sum.inl ())) =>
        if v = Sum.inr (r, Sum.inl 0) then 0 else 1 + code v
    | Sum.inr (r, Sum.inr (Sum.inr (t, e))) =>
        if v = Sum.inr (r, Sum.inr (Sum.inr (t, ⟨1 - e.val, by omega⟩))) then 0 else 1 + code v

private theorem evenLobeDenseProfile_inj_lobe (m : ℕ) (r : Fin 2)
    (u : Fin 2 ⊕ (Unit ⊕ (Fin m × Fin 2))) :
    Function.Injective ((evenLobeDenseProfile m).tier (Sum.inr (r, u))) := by
  intro x y hxy
  have hcode_inj : Function.Injective (fun z : EvenLobeV m ↦ (Fintype.equivFin (EvenLobeV m) z).val) :=
    fun a b h ↦ (Fintype.equivFin (EvenLobeV m)).injective (Fin.ext h)
  rcases u with a | ⟨⟩ | ⟨t, e⟩
  · dsimp only [evenLobeDenseProfile] at hxy
    split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2'
    all_goals first
      | exact hx1.trans hy1.symm
      | exact hx2.trans hy2'.symm
      | exact hcode_inj (Nat.add_left_cancel hxy)
      | omega
  · dsimp only [evenLobeDenseProfile] at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · omega
    · omega
    · exact hcode_inj (Nat.add_left_cancel hxy)
  · dsimp only [evenLobeDenseProfile] at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · omega
    · omega
    · exact hcode_inj (Nat.add_left_cancel hxy)

private theorem strongDegreeThreshold_dense_even {m : ℕ} (hm : 1 ≤ m) :
    2 * m + 3 ≤ strongDegreeThreshold .dense (2 * m + 2) := by
  by_contra hlt
  have hle : strongDegreeThreshold .dense (2 * m + 2) ≤ 2 * m + 2 := by omega
  let p := evenLobeDenseProfile m
  obtain ⟨μ, hacc, hnb⟩ :=
    ((strongDegreeThreshold_spec .dense (2 * m + 2)).2.of_le hle)
      (EvenLobeV m) (evenLobeGraph m) p (evenLobeGraph_degree_le hm)
  obtain ⟨r, u, hno_x, hμu⟩ := evenLobeGraph_exists_unmatched_lobe hacc
  have hdeg_u : (evenLobeGraph m).degree (Sum.inr (r, u)) = 2 * m + 2 :=
    evenLobeGraph_degree_lobe m r u
  have hru_self : p.rankDense (Sum.inr (r, u)) (Sum.inr (r, u)) = 2 * m + 3 := by
    rw [rankDense_self_eq_succ_of_injOn p _ (evenLobeDenseProfile_inj_lobe m r u).injOn, hdeg_u]
  rcases u with a | ⟨⟩ | ⟨t, e⟩
  · have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inl a)) (Sum.inl ()) := trivial
    have hru_v : p.rankDense (Sum.inr (r, Sum.inl a)) (Sum.inl ()) = 1 :=
      rankDense_eq_one_of_tier_zero p hadj (by simp [p, evenLobeDenseProfile])
    have hrx_le : p.rank .dense (Sum.inl ()) (Sum.inr (r, Sum.inl a)) ≤
        p.rank .dense (Sum.inl ()) (μ.val (Sum.inl ())) := by
      rw [rank_le_iff_weakPref p .dense hadj.symm (hacc (Sum.inl ()))]
      rcases hacc (Sum.inl ()) with hf | ha
      · exact Or.inl hf
      · exact Or.inr ⟨ha, by simp [p, evenLobeDenseProfile]⟩
    exact hnb (Sum.inr (r, Sum.inl a)) (Sum.inl ())
      ⟨hadj, by rw [hμu]; intro h; simp at h,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        hrx_le⟩
  · let zr : EvenLobeV m := Sum.inr (r, Sum.inl 0)
    have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inr (Sum.inl ()))) zr := rfl
    have hrw_z : p.rankDense (Sum.inr (r, Sum.inr (Sum.inl ()))) zr = 1 :=
      rankDense_eq_one_of_tier_zero p hadj (by simp [p, evenLobeDenseProfile, zr])
    have hrz_le : p.rank .dense zr (Sum.inr (r, Sum.inr (Sum.inl ()))) ≤
        p.rank .dense zr (μ.val zr) := by
      rw [rank_le_iff_weakPref p .dense hadj.symm (hacc zr)]
      rcases hacc zr with hf | ha
      · exact Or.inl hf
      · refine Or.inr ⟨ha, ?_⟩
        have hne_x : μ.val zr ≠ Sum.inl () := hno_x (Sum.inl 0)
        have hlhs : p.tier zr (Sum.inr (r, Sum.inr (Sum.inl ()))) = 1 := by
          simp [p, evenLobeDenseProfile, zr]
        rw [hlhs]
        dsimp only [p, evenLobeDenseProfile, zr]
        rw [if_neg hne_x]
        split_ifs <;> omega
    exact hnb (Sum.inr (r, Sum.inr (Sum.inl ()))) zr
      ⟨hadj, by rw [hμu]; intro h; have := congrArg Prod.snd (Sum.inr.inj h); exact absurd this (by simp),
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hrw_z]; omega,
        hrz_le⟩
  · let e' : Fin 2 := ⟨1 - e.val, by omega⟩
    have hee' : e ≠ e' := by intro h; have := congrArg Fin.val h; dsimp [e'] at this; omega
    let v : EvenLobeV m := Sum.inr (r, Sum.inr (Sum.inr (t, e')))
    have hadj : (evenLobeGraph m).Adj (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v :=
      ⟨rfl, fun h ↦ hee' (congrArg Prod.snd (Sum.inr.inj h))⟩
    have hru_v : p.rankDense (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v = 1 :=
      rankDense_eq_one_of_tier_zero p hadj (by simp [p, evenLobeDenseProfile, v, e'])
    have hrv_le : p.rank .dense v (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) ≤
        p.rank .dense v (μ.val v) := by
      rw [rank_le_iff_weakPref p .dense hadj.symm (hacc v)]
      rcases hacc v with hf | ha
      · exact Or.inl hf
      · refine Or.inr ⟨ha, ?_⟩
        have h0 : p.tier v (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) = 0 := by
          dsimp [p, evenLobeDenseProfile, v, e']
          have he_back : (⟨1 - (1 - e.val), by omega⟩ : Fin 2) = e := Fin.ext (by dsimp; omega)
          rw [he_back, if_pos rfl]
        rw [h0]; exact Nat.zero_le _
    exact hnb (Sum.inr (r, Sum.inr (Sum.inr (t, e)))) v
      ⟨hadj, by rw [hμu]; exact (evenLobeGraph m).ne_of_adj hadj,
        by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμu, hru_self, hru_v]; omega,
        hrv_le⟩

/-- **Theorem T4.6(b): Exact strong `k`-stability degree threshold under Convention (a) (`dense`):**
`strongDegreeThreshold .dense Δ = if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1`. -/
theorem strongDegreeThreshold_dense (Δ : ℕ) :
    strongDegreeThreshold .dense Δ =
      if Δ ≤ 1 then 1 else if Δ = 2 then 2 else Δ + 1 := by
  split_ifs with h1 h2
  · exact strongDegreeThreshold_le_one .dense h1
  · subst h2; exact strongDegreeThreshold_dense_two
  · apply le_antisymm (strongDegreeThreshold_le_succ .dense Δ)
    rcases Nat.even_or_odd Δ with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm' : 1 ≤ m - 1 := by omega
      have hΔeq : Δ = 2 * (m - 1) + 2 := by omega
      rw [hΔeq]; exact strongDegreeThreshold_dense_even hm'
    · have hm' : 1 ≤ m := by omega
      rw [hm]; exact strongDegreeThreshold_dense_odd hm'

end StrongDegreeDenseMid

/-! ### Theorem T1.9 (Research A): Asymmetric Bipartite High-Degree Bound with Ties (All 4 Conventions) -/

section HighDegBipartiteTies

/-- **Theorem T1.9(a) (Asymmetric bipartite high-degree bound with ties, all 4 conventions):**
For every convention `c` and `k ≥ 1`, if the high-degree set `H = {v : 2 * k ≤ G.degree v}` has a
2-coloring `col : α → Bool` with no monochromatic `G`-edge inside `H`, and every `v ∈ H` with
`col v = false` satisfies `G.degree v ≤ 2 * k` (with no degree cap on `col v = true`), then every
tie profile on `G` admits a `k`-stable matching under `c`. This strictly generalizes `T1.8`
(where `B = ∅`) and extends `Roommates.graphBound_of_highDeg_bipartite_asym` to all 4 tie
conventions. -/
theorem tieGraphBound_of_highDeg_bipartite_asym {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v)
    (hcap : ∀ v, 2 * k ≤ G.degree v → col v = false → G.degree v ≤ 2 * k) :
    TieGraphBound c G k := by
  classical
  intro p
  set sk := TieProfile.scaleK c k
  have h1_pos : 1 ≤ TieProfile.scaleK c 1 := by
    cases c <;> simp [TieProfile.scaleK]
  have hsk_ge1 : TieProfile.scaleK c 1 ≤ sk := by
    cases c <;> dsimp [sk, TieProfile.scaleK] <;> omega
  have hscale_2k : TieProfile.scaleK c (2 * k) = 2 * sk := by
    cases c <;> rfl
  have hscale_mono : ∀ {a b : ℕ}, a ≤ b → TieProfile.scaleK c a ≤ TieProfile.scaleK c b := by
    intro a b hab
    cases c <;> dsimp [TieProfile.scaleK] <;> omega
  obtain ⟨μ₀, hacc₀, hgood₀, hmax₀⟩ := exists_max_good_tie_matching G (p.rank c) sk
  let isA : α → Prop := fun v ↦ 2 * k ≤ G.degree v ∧ col v = true
  let isB : α → Prop := fun v ↦ 2 * k ≤ G.degree v ∧ col v = false
  let isL : α → Prop := fun v ↦ G.degree v < 2 * k
  -- Stage 1 bipartite graph B₁ on U = {x | μ₀ x = x}: A-B edges and A-L edges with rank_L(A) ≤ sk.
  let B₁ : SimpleGraph α := {
    Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
      ((isA u ∧ isB v) ∨ (isB u ∧ isA v) ∨
       (isA u ∧ isL v ∧ p.rank c v u ≤ sk) ∨ (isL u ∧ isA v ∧ p.rank c u v ≤ sk))
    symm := by
      intro u v ⟨hadj, hu, hv, hcase⟩
      refine ⟨hadj.symm, hv, hu, ?_⟩
      rcases hcase with h | h | h | h
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))
    loopless := fun _ h ↦ G.loopless _ h.1
  }
  let c₁ : α → Bool := fun v ↦ decide (isA v)
  have hc₁ : ∀ u v, B₁.Adj u v → c₁ u ≠ c₁ v := by
    intro u v ⟨_, _, _, hcase⟩
    rcases hcase with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isA v := fun h ↦ Bool.noConfusion (hv.2.symm.trans h.2)
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Bool.noConfusion (hu.2.symm.trans h.2)
      simp [c₁, hnu, hv]
    · have hnv : ¬ isA v := fun h ↦ Nat.not_le_of_gt hv h.1
      simp [c₁, hu, hnv]
    · have hnu : ¬ isA u := fun h ↦ Nat.not_le_of_gt hu h.1
      simp [c₁, hnu, hv]
  let p₁ : TieProfile B₁ := ⟨p.tier⟩
  obtain ⟨ν₁, hν₁⟩ := tieGraphBound_one_of_bipartite c c₁ hc₁ p₁
  have hν₁_weak : p₁.IsWeaklyStable ν₁ := (isKStable_one_iff_isWeaklyStable p₁ c ν₁).mp hν₁
  have hdisj₁ : ∀ x, ν₁.val x ≠ x → μ₀.val x = x := fun x hx ↦
    ((hν₁_weak.1 x).resolve_left hx).2.1
  have hν₁_Gacc : IsAcceptable G ν₁ := fun x ↦ (hν₁_weak.1 x).imp id (fun h ↦ h.1)
  -- Stage 2 bipartite graph B₂ on U \ moved(ν₁): B-L edges with rank_L(B) ≤ sk.
  let B₂ : SimpleGraph α := {
    Adj := fun u v ↦ G.Adj u v ∧ μ₀.val u = u ∧ μ₀.val v = v ∧
      ν₁.val u = u ∧ ν₁.val v = v ∧
      ((isB u ∧ isL v ∧ p.rank c v u ≤ sk) ∨ (isL u ∧ isB v ∧ p.rank c u v ≤ sk))
    symm := by
      intro u v ⟨hadj, hmu, hmv, hnu, hnv, hcase⟩
      refine ⟨hadj.symm, hmv, hmu, hnv, hnu, ?_⟩
      rcases hcase with h | h
      · exact Or.inr ⟨h.2.1, h.1, h.2.2⟩
      · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    loopless := fun _ h ↦ G.loopless _ h.1
  }
  let c₂ : α → Bool := fun v ↦ decide (isB v)
  have hc₂ : ∀ u v, B₂.Adj u v → c₂ u ≠ c₂ v := by
    intro u v ⟨_, _, _, _, _, hcase⟩
    rcases hcase with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
    · have hnv : ¬ isB v := fun h ↦ Nat.not_le_of_gt hv h.1
      simp [c₂, hu, hnv]
    · have hnu : ¬ isB u := fun h ↦ Nat.not_le_of_gt hu h.1
      simp [c₂, hnu, hv]
  let p₂ : TieProfile B₂ := ⟨p.tier⟩
  obtain ⟨ν₂, hν₂⟩ := tieGraphBound_one_of_bipartite c c₂ hc₂ p₂
  have hν₂_weak : p₂.IsWeaklyStable ν₂ := (isKStable_one_iff_isWeaklyStable p₂ c ν₂).mp hν₂
  let μ₁ := Roommates.unionDisjoint μ₀ ν₁ hdisj₁
  have hμ₁_acc : IsAcceptable G μ₁ := Roommates.isAcceptable_unionDisjoint hdisj₁ hacc₀ hν₁_Gacc
  have hdisj₂ : ∀ x, ν₂.val x ≠ x → μ₁.val x = x := by
    intro x hx
    have hB₂x := (hν₂_weak.1 x).resolve_left hx
    rw [Roommates.unionDisjoint_apply_of_fixed hdisj₁ hB₂x.2.1, hB₂x.2.2.2.1]
  have hν₂_Gacc : IsAcceptable G ν₂ := fun x ↦ (hν₂_weak.1 x).imp id (fun h ↦ h.1)
  let μ := Roommates.unionDisjoint μ₁ ν₂ hdisj₂
  have hμ_of_μ₀ : ∀ x, μ₀.val x ≠ x → μ.val x = μ₀.val x := by
    intro x hx
    have h1 : μ₁.val x = μ₀.val x := Roommates.unionDisjoint_apply_of_moved hdisj₁ hx
    have h2 : μ₁.val x ≠ x := by rw [h1]; exact hx
    rw [Roommates.unionDisjoint_apply_of_moved hdisj₂ h2, h1]
  have hμ_of_ν₁ : ∀ x, μ₀.val x = x → ν₁.val x ≠ x → μ.val x = ν₁.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = ν₁.val x := Roommates.unionDisjoint_apply_of_fixed hdisj₁ h0
    have hne : μ₁.val x ≠ x := by rw [hμ₁x]; exact h1
    rw [Roommates.unionDisjoint_apply_of_moved hdisj₂ hne, hμ₁x]
  have hμ_of_ν₂ : ∀ x, μ₀.val x = x → ν₁.val x = x → μ.val x = ν₂.val x := by
    intro x h0 h1
    have hμ₁x : μ₁.val x = x := by rw [Roommates.unionDisjoint_apply_of_fixed hdisj₁ h0, h1]
    exact Roommates.unionDisjoint_apply_of_fixed hdisj₂ hμ₁x
  have hν₂_fix_A : ∀ x, isA x → ν₂.val x = x := by
    intro x hxA
    by_contra hxne
    have hcase := ((hν₂_weak.1 x).resolve_left hxne).2.2.2.2.2
    rcases hcase with ⟨hxB, _, _⟩ | ⟨hxL, _, _⟩
    · exact Bool.noConfusion (hxA.2.symm.trans hxB.2)
    · exact Nat.not_le_of_gt hxL hxA.1
  have hμ_eq_ν₁_of_A : ∀ x, isA x → μ₀.val x = x → μ.val x = ν₁.val x := by
    intro x hxA h0
    by_cases h1 : ν₁.val x = x
    · rw [hμ_of_ν₂ x h0 h1, hν₂_fix_A x hxA, h1]
    · exact hμ_of_ν₁ x h0 h1
  -- Every L-vertex in U that is matched in μ has rank ≤ sk (permanently shielded).
  have hL_shield : ∀ x, isL x → μ₀.val x = x → μ.val x ≠ x → p.rank c x (μ.val x) ≤ sk := by
    intro x hxL h0 hμx
    by_cases h1 : ν₁.val x = x
    · rw [hμ_of_ν₂ x h0 h1] at hμx ⊢
      have hcase := ((hν₂_weak.1 x).resolve_left hμx).2.2.2.2.2
      rcases hcase with ⟨hxB, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL hxB.1)
      · exact hrk
    · rw [hμ_of_ν₁ x h0 h1]
      have hcase := ((hν₁_weak.1 x).resolve_left h1).2.2.2
      rcases hcase with ⟨hxA, _⟩ | ⟨hxB, _⟩ | ⟨hxA, _, _⟩ | ⟨_, _, hrk⟩
      · exact False.elim (Nat.not_le_of_gt hxL hxA.1)
      · exact False.elim (Nat.not_le_of_gt hxL hxB.1)
      · exact False.elim (Nat.not_le_of_gt hxL hxA.1)
      · exact hrk
  -- Any L-vertex participating in a k-blocking pair of μ must be unmatched and rank the other ≤ sk.
  have hL_unmatched_and_top : ∀ x y, isL x → μ₀.val x = x → G.Adj x y →
      p.rank c x y + sk ≤ p.rank c x (μ.val x) →
      μ.val x = x ∧ ν₁.val x = x ∧ ν₂.val x = x ∧ p.rank c x y ≤ sk := by
    intro x y hxL h0 hadj hgain
    have hμx : μ.val x = x := by
      by_contra hne
      have hrk := hL_shield x hxL h0 hne
      have hpos := scaleK_one_le_rank_adj c p hadj
      omega
    have hν₁x : ν₁.val x = x := by
      by_contra h1
      have hμeq := hμ_of_ν₁ x h0 h1
      exact h1 (hμeq.symm.trans hμx)
    have hν₂x : ν₂.val x = x := by
      rw [← hμ_of_ν₂ x h0 hν₁x]; exact hμx
    have hrk : p.rank c x y ≤ sk := by
      rw [hμx] at hgain
      have hself := rank_self_le_scale_deg_add_one c p x
      have hle2k : G.degree x + 1 ≤ 2 * k := by change G.degree x < 2 * k at hxL; omega
      have h2sk : TieProfile.scaleK c (G.degree x + 1) ≤ 2 * sk := by
        rw [← hscale_2k]; exact hscale_mono hle2k
      omega
    exact ⟨hμx, hν₁x, hν₂x, hrk⟩
  -- Lift a B₁-edge strictly improved in p to a weak 1-blocker of ν₁ on B₁.
  have hno_blk_B₁ : ∀ a b, B₁.Adj a b → ν₁.val a ≠ b →
      p.rank c a b + sk ≤ p.rank c a (ν₁.val a) →
      (ν₁.val b = b ∨ p.rank c b a + sk ≤ p.rank c b (ν₁.val b)) → False := by
    intro a b hBab hne ha_gain hb_cond
    have hsp_a : p₁.StrictPref a b (ν₁.val a) := by
      rcases hν₁_weak.1 a with hf | ha
      · exact Or.inl hf
      · have hspG := (rank_add_scaleK_one_le_iff p c hBab.1 (Or.inr ha.1)).mp (by omega)
        rcases hspG with hf | ⟨_, hlt⟩
        · exact Or.inl hf
        · exact Or.inr ⟨ha, hlt⟩
    have hsp_b : p₁.StrictPref b a (ν₁.val b) := by
      rcases hb_cond with hf | hb_gain
      · exact Or.inl hf
      · rcases hν₁_weak.1 b with hf | hb
        · exact Or.inl hf
        · have hspG := (rank_add_scaleK_one_le_iff p c hBab.1.symm (Or.inr hb.1)).mp (by omega)
          rcases hspG with hf | ⟨_, hlt⟩
          · exact Or.inl hf
          · exact Or.inr ⟨hb, hlt⟩
    exact hν₁_weak.2 a b hBab hne ⟨hsp_a, hsp_b⟩
  -- Lift a B₂-edge strictly improved in p to a weak 1-blocker of ν₂ on B₂.
  have hno_blk_B₂ : ∀ a b, B₂.Adj a b → ν₂.val a ≠ b →
      p.rank c a b + sk ≤ p.rank c a (ν₂.val a) →
      (ν₂.val b = b ∨ p.rank c b a + sk ≤ p.rank c b (ν₂.val b)) → False := by
    intro a b hBab hne ha_gain hb_cond
    have hsp_a : p₂.StrictPref a b (ν₂.val a) := by
      rcases hν₂_weak.1 a with hf | ha
      · exact Or.inl hf
      · have hspG := (rank_add_scaleK_one_le_iff p c hBab.1 (Or.inr ha.1)).mp (by omega)
        rcases hspG with hf | ⟨_, hlt⟩
        · exact Or.inl hf
        · exact Or.inr ⟨ha, hlt⟩
    have hsp_b : p₂.StrictPref b a (ν₂.val b) := by
      rcases hb_cond with hf | hb_gain
      · exact Or.inl hf
      · rcases hν₂_weak.1 b with hf | hb
        · exact Or.inl hf
        · have hspG := (rank_add_scaleK_one_le_iff p c hBab.1.symm (Or.inr hb.1)).mp (by omega)
          rcases hspG with hf | ⟨_, hlt⟩
          · exact Or.inl hf
          · exact Or.inr ⟨hb, hlt⟩
    exact hν₂_weak.2 a b hBab hne ⟨hsp_a, hsp_b⟩
  -- Case contradictions for (A, B), (A, L), (B, L).
  have hno_AB : ∀ a b, isA a → isB b → G.Adj a b → μ₀.val a = a → μ₀.val b = b →
      μ.val a ≠ b → p.rank c a b + sk ≤ p.rank c a (μ.val a) →
      p.rank c b a + sk ≤ p.rank c b (μ.val b) → False := by
    intro a b haA hbB hadj h0a h0b hne ha_gain hb_gain
    have hBab : B₁.Adj a b := ⟨hadj, h0a, h0b, Or.inl ⟨haA, hbB⟩⟩
    have hμa : μ.val a = ν₁.val a := hμ_eq_ν₁_of_A a haA h0a
    rw [hμa] at hne ha_gain
    by_cases h1b : ν₁.val b = b
    · exact hno_blk_B₁ a b hBab hne ha_gain (Or.inl h1b)
    · have hμb : μ.val b = ν₁.val b := hμ_of_ν₁ b h0b h1b
      rw [hμb] at hb_gain
      exact hno_blk_B₁ a b hBab hne ha_gain (Or.inr hb_gain)
  have hno_AL : ∀ a d, isA a → isL d → G.Adj a d → μ₀.val a = a → μ₀.val d = d →
      μ.val a ≠ d → p.rank c a d + sk ≤ p.rank c a (μ.val a) →
      p.rank c d a + sk ≤ p.rank c d (μ.val d) → False := by
    intro a d haA hdL hadj h0a h0d hne ha_gain hd_gain
    obtain ⟨_, h1d, _, hrda⟩ := hL_unmatched_and_top d a hdL h0d hadj.symm hd_gain
    have hBad : B₁.Adj a d := ⟨hadj, h0a, h0d, Or.inr (Or.inr (Or.inl ⟨haA, hdL, hrda⟩))⟩
    have hμa : μ.val a = ν₁.val a := hμ_eq_ν₁_of_A a haA h0a
    rw [hμa] at hne ha_gain
    exact hno_blk_B₁ a d hBad hne ha_gain (Or.inl h1d)
  have hno_BL : ∀ b d, isB b → isL d → G.Adj b d → μ₀.val b = b → μ₀.val d = d →
      μ.val b ≠ d → p.rank c b d + sk ≤ p.rank c b (μ.val b) →
      p.rank c d b + sk ≤ p.rank c d (μ.val d) → False := by
    intro b d hbB hdL hadj h0b h0d hne hb_gain hd_gain
    obtain ⟨_, h1d, h2d, hrdb⟩ := hL_unmatched_and_top d b hdL h0d hadj.symm hd_gain
    by_cases h1b : ν₁.val b = b
    · have hBbd : B₂.Adj b d := ⟨hadj, h0b, h0d, h1b, h1d, Or.inl ⟨hbB, hdL, hrdb⟩⟩
      have hμb : μ.val b = ν₂.val b := hμ_of_ν₂ b h0b h1b
      rw [hμb] at hne hb_gain
      exact hno_blk_B₂ b d hBbd hne hb_gain (Or.inl h2d)
    · have hμb : μ.val b = ν₁.val b := hμ_of_ν₁ b h0b h1b
      have hGadj_b : G.Adj b (ν₁.val b) := ((hν₁_weak.1 b).resolve_left h1b).1
      have hrk_μb : p.rank c b (ν₁.val b) ≤ TieProfile.scaleK c (G.degree b) :=
        rank_adj_le_scale_deg c p hGadj_b
      have hdeg_b : G.degree b ≤ 2 * k := hcap b hbB.1 hbB.2
      have h2sk : TieProfile.scaleK c (G.degree b) ≤ 2 * sk := by
        rw [← hscale_2k]; exact hscale_mono hdeg_b
      have hnot_good : ¬(p.rank c b d ≤ sk ∧ p.rank c d b ≤ sk) := hmax₀ b d h0b h0d hadj
      have hrbd_gt : sk < p.rank c b d := by
        by_contra hle; exact hnot_good ⟨Nat.le_of_not_lt hle, hrdb⟩
      rw [hμb] at hb_gain
      omega
  -- Final assembly: μ is acceptable and k-stable.
  refine ⟨μ, Roommates.isAcceptable_unionDisjoint hdisj₂ hμ₁_acc hν₂_Gacc, fun i j hb ↦ ?_⟩
  obtain ⟨hadj, hne_m, hi_gain, hj_gain⟩ := hb
  have h0i : μ₀.val i = i := by
    by_contra h
    rw [hμ_of_μ₀ i h] at hi_gain
    have := hgood₀ i h; have := scaleK_one_le_rank_adj c p hadj; omega
  have h0j : μ₀.val j = j := by
    by_contra h
    rw [hμ_of_μ₀ j h] at hj_gain
    have := hgood₀ j h; have := scaleK_one_le_rank_adj c p hadj.symm; omega
  have hne_ji : μ.val j ≠ i := fun h ↦ hne_m (by rw [← h, μ.prop j])
  by_cases hiH : 2 * k ≤ G.degree i
  · by_cases hjH : 2 * k ≤ G.degree j
    · have hcol_ne := hbip i j hadj hiH hjH
      cases hci : col i <;> cases hcj : col j
      · exact hcol_ne (by rw [hci, hcj])
      · exact hno_AB j i ⟨hjH, hcj⟩ ⟨hiH, hci⟩ hadj.symm h0j h0i hne_ji hj_gain hi_gain
      · exact hno_AB i j ⟨hiH, hci⟩ ⟨hjH, hcj⟩ hadj h0i h0j hne_m hi_gain hj_gain
      · exact hcol_ne (by rw [hci, hcj])
    · have hjL : isL j := Nat.lt_of_not_ge hjH
      cases hci : col i
      · exact hno_BL i j ⟨hiH, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
      · exact hno_AL i j ⟨hiH, hci⟩ hjL hadj h0i h0j hne_m hi_gain hj_gain
  · have hiL : isL i := Nat.lt_of_not_ge hiH
    by_cases hjH : 2 * k ≤ G.degree j
    · cases hcj : col j
      · exact hno_BL j i ⟨hjH, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
      · exact hno_AL j i ⟨hjH, hcj⟩ hiL hadj.symm h0j h0i hne_ji hj_gain hi_gain
    · have hjL : isL j := Nat.lt_of_not_ge hjH
      obtain ⟨_, _, _, hrij⟩ := hL_unmatched_and_top i j hiL h0i hadj hi_gain
      obtain ⟨_, _, _, hrji⟩ := hL_unmatched_and_top j i hjL h0j hadj.symm hj_gain
      exact hmax₀ i j h0i h0j hadj ⟨hrij, hrji⟩

/-- Threshold wrapper for `tieGraphBound_of_highDeg_bipartite_asym`. -/
theorem tiesGraphThreshold_le_of_highDeg_bipartite_asym {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → 2 * k ≤ G.degree u → 2 * k ≤ G.degree v → col u ≠ col v)
    (hcap : ∀ v, 2 * k ≤ G.degree v → col v = false → G.degree v ≤ 2 * k) :
    tiesGraphThreshold c G ≤ k :=
  tiesGraphThreshold_le hk (tieGraphBound_of_highDeg_bipartite_asym c hk col hbip hcap)

/-- **Theorem T1.9(b) (Bipartite maximum-degree subgraph bound with ties, all 4 conventions):**
If `Δ(G) ≤ 2 * k` (`k ≥ 1`) and the subgraph induced by `{v : G.degree v = 2 * k}` is bipartite,
then `TieGraphBound c G k` and `tiesGraphThreshold c G ≤ k` under all four conventions.
Equivalently, any graph with `Δ(G) ≤ 2 * k` and `tiesGraphThreshold c G = k + 1` must contain an
odd cycle of degree-`2 * k` vertices. -/
theorem tieGraphBound_of_maxDeg_bipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → G.degree u = 2 * k → G.degree v = 2 * k → col u ≠ col v) :
    TieGraphBound c G k :=
  tieGraphBound_of_highDeg_bipartite_asym c hk col
    (fun u v hadj hu hv ↦ hbip u v hadj (le_antisymm (hdeg u) hu) (le_antisymm (hdeg v) hv))
    (fun v _ _ ↦ hdeg v)

/-- Threshold wrapper for `tieGraphBound_of_maxDeg_bipartite`. -/
theorem tiesGraphThreshold_le_of_maxDeg_bipartite {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (c : TieConvention) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ 2 * k) (col : α → Bool)
    (hbip : ∀ u v, G.Adj u v → G.degree u = 2 * k → G.degree v = 2 * k → col u ≠ col v) :
    tiesGraphThreshold c G ≤ k :=
  tiesGraphThreshold_le hk (tieGraphBound_of_maxDeg_bipartite c hk hdeg col hbip)

/-- Degree of a vertex `(i, j)` in `completeMultipartite a`: `(∑ l, a l) - a i`. -/
private theorem tiesCompleteMultipartite_degree {r : ℕ} (a : Fin r → ℕ)
    (v : (i : Fin r) × Fin (a i)) :
    (completeMultipartite a).degree v = (∑ l : Fin r, a l) - a v.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : ∀ i : Fin r,
      (Finset.univ.filter (fun u : (l : Fin r) × Fin (a l) ↦ u.1 = i)).card = a i := by
    intro i
    have hbij : (Finset.univ.filter (fun u : (l : Fin r) × Fin (a l) ↦ u.1 = i)).card =
        (Finset.univ : Finset (Fin (a i))).card := by
      refine Finset.card_bij
        (fun (u : (l : Fin r) × Fin (a l)) (hu : u ∈ Finset.univ.filter (fun u ↦ u.1 = i)) ↦
          (Finset.mem_filter.mp hu).2 ▸ u.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 : u₁.1 = i := (Finset.mem_filter.mp hu₁).2
        have h2 : u₂.1 = i := (Finset.mem_filter.mp hu₂).2
        cases u₁ with
        | mk i₁ j₁ =>
          cases u₂ with
          | mk i₂ j₂ =>
            dsimp only at h1 h2 heq
            subst h1; subst h2
            simp only at heq
            subst heq; rfl
      · intro j _
        exact ⟨⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_fin]
  have hcard : (Finset.univ : Finset ((i : Fin r) × Fin (a i))).card = ∑ l : Fin r, a l := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u : (i : Fin r) × Fin (a i) ↦ u.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun l _ ↦ hpart l
  have hnb : (completeMultipartite a).neighborFinset v =
      Finset.univ.filter (fun u : (i : Fin r) × Fin (a i) ↦ ¬ u.1 = v.1) := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, completeMultipartite, ne_comm]
  have hsame := hpart v.1
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (Finset.univ : Finset ((i : Fin r) × Fin (a i))))
    (p := fun u ↦ u.1 = v.1)
  rw [hnb]
  omega

/-- **Theorem T1.9(c) (Asymmetric complete multipartite bound with ties, all 4 conventions):**
In `K_{a_0, …, a_{r-1}}` (`N = ∑ l, a l`), if at most two parts `i₀, i₁` have vertex degree
`N - a i ≥ 2 * k` and part `i₁` has degree at most `2 * k` (with no cap on part `i₀`), then
`TieGraphBound c (completeMultipartite a) k` and `tiesGraphThreshold c (completeMultipartite a) ≤ k`. -/
theorem tieGraphBound_completeMultipartite_of_two_large_parts {r : ℕ} (a : Fin r → ℕ)
    (c : TieConvention) {k : ℕ} (hk : 1 ≤ k) (i₀ i₁ : Fin r)
    (hother : ∀ i : Fin r, i ≠ i₀ → i ≠ i₁ → (∑ l : Fin r, a l) - a i < 2 * k)
    (hi₁ : (∑ l : Fin r, a l) - a i₁ ≤ 2 * k) :
    TieGraphBound c (completeMultipartite a) k := by
  refine tieGraphBound_of_highDeg_bipartite_asym c hk (fun v ↦ decide (v.1 = i₀)) ?_ ?_
  · intro u v hadj hu hv
    rw [tiesCompleteMultipartite_degree] at hu hv
    have hu_in : u.1 = i₀ ∨ u.1 = i₁ := by
      by_contra h; push_neg at h
      exact Nat.not_le_of_gt (hother u.1 h.1 h.2) hu
    have hv_in : v.1 = i₀ ∨ v.1 = i₁ := by
      by_contra h; push_neg at h
      exact Nat.not_le_of_gt (hother v.1 h.1 h.2) hv
    change u.1 ≠ v.1 at hadj
    rcases hu_in with hu0 | hu1 <;> rcases hv_in with hv0 | hv1
    · exact False.elim (hadj (hu0.trans hv0.symm))
    · have hne : v.1 ≠ i₀ := by rw [← hu0]; exact hadj.symm
      simp [hu0, hne]
    · have hne : u.1 ≠ i₀ := by rw [← hv0]; exact hadj
      simp [hv0, hne]
    · exact False.elim (hadj (hu1.trans hv1.symm))
  · intro v hv hcol
    rw [tiesCompleteMultipartite_degree] at hv ⊢
    have hne : v.1 ≠ i₀ := by simpa using hcol
    have hvi₁ : v.1 = i₁ := by
      by_contra hne₁
      exact Nat.not_le_of_gt (hother v.1 hne hne₁) hv
    rw [hvi₁]
    exact hi₁

theorem tiesGraphThreshold_completeMultipartite_le_of_two_large_parts {r : ℕ} (a : Fin r → ℕ)
    (c : TieConvention) {k : ℕ} (hk : 1 ≤ k) (i₀ i₁ : Fin r)
    (hother : ∀ i : Fin r, i ≠ i₀ → i ≠ i₁ → (∑ l : Fin r, a l) - a i < 2 * k)
    (hi₁ : (∑ l : Fin r, a l) - a i₁ ≤ 2 * k) :
    tiesGraphThreshold c (completeMultipartite a) ≤ k :=
  tiesGraphThreshold_le hk
    (tieGraphBound_completeMultipartite_of_two_large_parts a c hk i₀ i₁ hother hi₁)

end HighDegBipartiteTies
/-! ### Theorems T1.11–T1.12: Refuting `comp ≤ midRank` and `comp ≤ maxRank`, and `comp` Gap ≥ 2 Over Strict -/

section CompSepGraph

/-- Vertex type for the `comp`-separation graph `G_sep(k)` (`k ≥ 2`):
a triangle `K_3` (`Sum.inl i`), where each `i : Fin 3` has `2k - 2` private copies of `K_{k,k}`,
each attached to `i` by a single edge at root `a = 0`. -/
abbrev CompSepV (k : ℕ) :=
  Fin 3 ⊕ (Fin 3 × Fin (2 * k - 2) × (Fin k ⊕ Fin k))

/-- Adjacency of `G_sep(k)`:
* `K_3` on `Sum.inl i` (`i : Fin 3`),
* root edge between `Sum.inl i` and `Sum.inr (i, t, Sum.inl a)` when `a.val = 0`,
* complete bipartite `K_{k,k}` between `Sum.inr (i, t, Sum.inl a)` and `Sum.inr (i, t, Sum.inr b)`. -/
def compSepGraph (k : ℕ) : SimpleGraph (CompSepV k) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (i', _, Sum.inl a) => i = i' ∧ a.val = 0
    | Sum.inr (i', _, Sum.inl a), Sum.inl i => i = i' ∧ a.val = 0
    | Sum.inr (i, t, Sum.inl _), Sum.inr (i', t', Sum.inr _) => i = i' ∧ t = t'
    | Sum.inr (i, t, Sum.inr _), Sum.inr (i', t', Sum.inl _) => i = i' ∧ t = t'
    | _, _ => False
  symm := by
    rintro (i | ⟨i, t, a | b⟩) (j | ⟨j, s, c | d⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
  loopless := by
    rintro (i | ⟨i, t, a | b⟩) h
    · exact h rfl
    · exact h
    · exact h

instance compSepGraph_decidableAdj (k : ℕ) : DecidableRel (compSepGraph k).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact inferInstanceAs (Decidable (i ≠ j))
    | inr p =>
      rcases p with ⟨i', t', a | b⟩
      · exact inferInstanceAs (Decidable (i = i' ∧ a.val = 0))
      · exact isFalse id
  | inr p =>
    rcases p with ⟨i, t, a | b⟩
    · cases v with
      | inl j => exact inferInstanceAs (Decidable (j = i ∧ a.val = 0))
      | inr q =>
        rcases q with ⟨j, s, c | d⟩
        · exact isFalse id
        · exact inferInstanceAs (Decidable (i = j ∧ t = s))
    · cases v with
      | inl _ => exact isFalse id
      | inr q =>
        rcases q with ⟨j, s, c | d⟩
        · exact inferInstanceAs (Decidable (i = j ∧ t = s))
        · exact isFalse id

private theorem compSepGraph_degree_core {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) :
    (compSepGraph k).degree (Sum.inl i) = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 : Finset (CompSepV k) :=
    (Finset.univ.filter (fun j : Fin 3 ↦ i ≠ j)).image Sum.inl
  let S2 : Finset (CompSepV k) :=
    Finset.univ.image (fun t : Fin (2 * k - 2) ↦
      (Sum.inr (i, t, Sum.inl ⟨0, by omega⟩) : CompSepV k))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    simp at h
  have hnb : (compSepGraph k).neighborFinset (Sum.inl i) = S1 ∪ S2 := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases x with
    | inl j =>
      constructor
      · intro h; exact Or.inl ⟨j, h, rfl⟩
      · rintro (⟨j', hj', heq⟩ | ⟨_, h⟩)
        · cases heq; exact hj'
        · simp at h
    | inr p =>
      rcases p with ⟨i', t', a | b⟩
      · constructor
        · rintro ⟨rfl, ha0⟩
          have ha_eq : (⟨0, by omega⟩ : Fin k) = a := Fin.ext ha0.symm
          exact Or.inr ⟨t', by rw [ha_eq]⟩
        · rintro (⟨_, _, h⟩ | ⟨t, heq⟩)
          · simp at h
          · cases heq; exact ⟨rfl, rfl⟩
      · constructor
        · intro h; exact False.elim h
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> simp at h
  rw [hnb, Finset.card_union_of_disjoint hdisj]
  have hc1 : S1.card = 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    have hfilt : (Finset.univ.filter (fun j : Fin 3 ↦ i ≠ j)) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hc2 : S2.card = 2 * k - 2 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin _
    · intro t1 t2 h; injection h with h'; injection h' with _ h''; exact (Prod.mk.inj h'').1
  rw [hc1, hc2]; omega

private theorem compSepGraph_degree_gadA {k : ℕ} (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin k) :
    (compSepGraph k).degree (Sum.inr (i, t, Sum.inl a)) = if a.val = 0 then k + 1 else k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let SB : Finset (CompSepV k) :=
    Finset.univ.image (fun b : Fin k ↦ (Sum.inr (i, t, Sum.inr b) : CompSepV k))
  have hcB : SB.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin k
    · intro b1 b2 h; injection h with h'; injection h' with _ h''
      have := (Prod.mk.inj h'').2; exact Sum.inr.inj this
  by_cases ha0 : a.val = 0
  · rw [if_pos ha0]
    have hnot : (Sum.inl i : CompSepV k) ∉ SB := by
      intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; simp at heq
    have hnb : (compSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inl a)) =
        insert (Sum.inl i) SB := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SB, Finset.mem_image,
        Finset.mem_univ, true_and]
      cases x with
      | inl j =>
        constructor
        · rintro ⟨rfl, _⟩; exact Or.inl rfl
        · rintro (heq | ⟨_, h⟩)
          · cases heq; exact ⟨rfl, ha0⟩
          · simp at h
      | inr p =>
        rcases p with ⟨j, s, c | d⟩
        · constructor
          · intro h; exact False.elim h
          · rintro (h | ⟨_, h⟩) <;> simp at h
        · constructor
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨d, rfl⟩
          · rintro (h | ⟨b, heq⟩)
            · simp at h
            · cases heq; exact ⟨rfl, rfl⟩
    rw [hnb, Finset.card_insert_of_notMem hnot, hcB]
  · rw [if_neg ha0]
    have hnb : (compSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inl a)) = SB := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, SB, Finset.mem_image, Finset.mem_univ, true_and]
      cases x with
      | inl j =>
        constructor
        · rintro ⟨_, h0⟩; exact absurd h0 ha0
        · rintro ⟨_, h⟩; simp at h
      | inr p =>
        rcases p with ⟨j, s, c | d⟩
        · constructor
          · intro h; exact False.elim h
          · rintro ⟨_, h⟩; simp at h
        · constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨d, rfl⟩
          · rintro ⟨b, heq⟩; cases heq; exact ⟨rfl, rfl⟩
    rw [hnb, hcB]

private theorem compSepGraph_degree_gadB {k : ℕ} (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin k) :
    (compSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let SA : Finset (CompSepV k) :=
    Finset.univ.image (fun a : Fin k ↦ (Sum.inr (i, t, Sum.inl a) : CompSepV k))
  have hcA : SA.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin k
    · intro a1 a2 h; injection h with h'; injection h' with _ h''
      have := (Prod.mk.inj h'').2; exact Sum.inl.inj this
  have hnb : (compSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inr b)) = SA := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, SA, Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | inl j =>
      constructor
      · intro h; exact False.elim h
      · rintro ⟨_, h⟩; simp at h
    | inr p =>
      rcases p with ⟨j, s, c | d⟩
      · constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨c, rfl⟩
        · rintro ⟨a, heq⟩; cases heq; exact ⟨rfl, rfl⟩
      · constructor
        · intro h; exact False.elim h
        · rintro ⟨_, h⟩; simp at h
  rw [hnb, hcA]

private theorem compSepGraph_degree_le {k : ℕ} (hk : 2 ≤ k) (v : CompSepV k) :
    (compSepGraph k).degree v ≤ 2 * k := by
  rcases v with i | ⟨i, t, a | b⟩
  · rw [compSepGraph_degree_core hk]
  · rw [compSepGraph_degree_gadA]; split_ifs <;> omega
  · rw [compSepGraph_degree_gadB]; omega

private def compSepNxt (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
private def compSepPrv (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Adversarial `comp` profile on `compSepGraph k` (`k ≥ 2`) with no `k`-stable matching. -/
private def compSepCompProfile (k : ℕ) : TieProfile (compSepGraph k) where
  tier
    | Sum.inl i, Sum.inl j =>
        if j = compSepNxt i then 0 else 1
    | Sum.inl _, Sum.inr (_, t, Sum.inl _) =>
        if t.val < k - 1 then 0 else 2
    | Sum.inl _, _ => 2
    | Sum.inr (_, _, Sum.inl _), Sum.inr (_, _, Sum.inr _) => 0
    | Sum.inr (_, _, Sum.inl _), _ => 1
    | Sum.inr (_, _, Sum.inr _), _ => 0

private theorem not_tieGraphBound_compSepGraph_comp {k : ℕ} (hk : 2 ≤ k) :
    ¬ TieGraphBound .comp (compSepGraph k) k := by
  intro hbound
  obtain ⟨μ, hacc, hnb⟩ := hbound (compSepCompProfile k)
  let p := compSepCompProfile k
  -- Step 1: No core vertex `Sum.inl i` can be matched to a gadget root.
  have hno_root : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin k),
      μ.val (Sum.inl i) ≠ Sum.inr (i, t, Sum.inl a) := by
    intro i t a hmatch
    have hroot : a.val = 0 := by
      rcases hacc (Sum.inl i) with hself | hadj
      · rw [hmatch] at hself; simp at hself
      · rw [hmatch] at hadj; exact hadj.2
    have hμroot : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inl i := by
      rw [← hmatch, μ.2]
    -- Every `b : Fin k` in gadget `(i, t)` is matched either to itself or to some `a' ≠ a` in `A`.
    have hex_unm : ∃ b : Fin k, μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, Sum.inr b) := by
      by_contra hall
      push_neg at hall
      -- Define an injection `Fin k → {a' : Fin k // a' ≠ a}` via `μ`.
      have hmap : ∀ b : Fin k, ∃ a' : Fin k, a' ≠ a ∧
          μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, Sum.inl a') := by
        intro b
        rcases hacc (Sum.inr (i, t, Sum.inr b)) with hself | hadj
        · exact absurd hself (hall b)
        · cases hmb : μ.val (Sum.inr (i, t, Sum.inr b)) with
          | inl _ => rw [hmb] at hadj; exact False.elim hadj
          | inr q =>
            rcases q with ⟨j, s, a' | b'⟩
            · rw [hmb] at hadj; rcases hadj with ⟨rfl, rfl⟩
              refine ⟨a', ?_, rfl⟩
              intro heq; subst heq
              have := congrArg μ.val hmb; rw [μ.2, hμroot] at this; simp at this
            · rw [hmb] at hadj; exact False.elim hadj
      choose f hfne hfeq using hmap
      have hinj : Function.Injective f := by
        intro b1 b2 h
        have h1 : μ.val (Sum.inr (i, t, Sum.inr b1)) = μ.val (Sum.inr (i, t, Sum.inr b2)) := by
          rw [hfeq b1, hfeq b2, h]
        have h2 := μ.val.injective h1
        injection h2 with h3; injection h3 with _ h4
        exact Sum.inr.inj (Prod.mk.inj h4).2
      have hsub : (Finset.univ.image f) ⊆ Finset.univ.erase a := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hfne b, Finset.mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_fin] at hcard
      omega
    obtain ⟨b, hμb⟩ := hex_unm
    let root : CompSepV k := Sum.inr (i, t, Sum.inl a)
    let bv : CompSepV k := Sum.inr (i, t, Sum.inr b)
    have hadj_rb : (compSepGraph k).Adj root bv := ⟨rfl, rfl⟩
    have hr_rb : p.rankComp root bv = 1 := by
      unfold TieProfile.rankComp; rw [if_pos hadj_rb]
      have hempty : ((compSepGraph k).neighborFinset root).filter
          (fun w ↦ p.tier root w < p.tier root bv) = ∅ := by
        ext w; simp [p, compSepCompProfile, root, bv]
      rw [hempty, Finset.card_empty]
    have hr_ri : p.rankComp root (Sum.inl i) = k + 1 := by
      have hadj_ri : (compSepGraph k).Adj root (Sum.inl i) := ⟨rfl, hroot⟩
      unfold TieProfile.rankComp; rw [if_pos hadj_ri]
      have hfilt : ((compSepGraph k).neighborFinset root).filter
          (fun w ↦ p.tier root w < p.tier root (Sum.inl i)) =
          Finset.univ.image (fun b' : Fin k ↦ (Sum.inr (i, t, Sum.inr b') : CompSepV k)) := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          Finset.mem_univ, true_and]
        cases w with
        | inl j => simp [p, compSepCompProfile, root]
        | inr q =>
          rcases q with ⟨j, s, c | d⟩
          · simp [compSepGraph, root]
          · constructor
            · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨d, rfl⟩
            · rintro ⟨d', heq⟩
              cases heq; exact ⟨⟨rfl, rfl⟩, by simp [p, compSepCompProfile, root]⟩
      rw [hfilt, Finset.card_image_of_injective]
      · rw [Finset.card_fin]; omega
      · intro b1 b2 h; injection h with h'; injection h' with _ h''
        exact Sum.inr.inj (Prod.mk.inj h'').2
    have hr_br : p.rankComp bv root = 1 := by
      unfold TieProfile.rankComp; rw [if_pos hadj_rb.symm]
      have hempty : ((compSepGraph k).neighborFinset bv).filter
          (fun w ↦ p.tier bv w < p.tier bv root) = ∅ := by
        ext w; simp [p, compSepCompProfile, bv]
      rw [hempty, Finset.card_empty]
    have hr_bb : p.rankComp bv bv = k + 1 := by
      rw [TieProfile.rankComp_self, compSepGraph_degree_gadB]
    exact hnb root bv ⟨hadj_rb, by rw [hμroot]; intro h; simp at h,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμroot, hr_rb, hr_ri]; omega,
      by dsimp [TieProfile.rank, TieProfile.scaleK]; rw [hμb, hr_br, hr_bb]; omega⟩
  -- Step 2: Every core vertex maps into the core `{Sum.inl 0, Sum.inl 1, Sum.inl 2}`.
  have hcore_closed : ∀ i : Fin 3, ∃ j : Fin 3, μ.val (Sum.inl i) = Sum.inl j := by
    intro i
    rcases hacc (Sum.inl i) with hself | hadj
    · exact ⟨i, hself⟩
    · cases hm : μ.val (Sum.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr q =>
        rcases q with ⟨i', t', a | b⟩
        · rw [hm] at hadj; rcases hadj with ⟨rfl, _⟩
          exact absurd hm (hno_root i t' a)
        · rw [hm] at hadj; exact False.elim hadj
  -- Step 3: Since `|Fin 3| = 3` is odd, some core vertex `i` is unmatched (`μ (Sum.inl i) = Sum.inl i`).
  have hex_fix : ∃ i : Fin 3, μ.val (Sum.inl i) = Sum.inl i := by
    by_contra hno
    push_neg at hno
    obtain ⟨j0, hj0⟩ := hcore_closed 0
    obtain ⟨j1, hj1⟩ := hcore_closed 1
    obtain ⟨j2, hj2⟩ := hcore_closed 2
    have h0ne : j0 ≠ 0 := fun h ↦ hno 0 (h ▸ hj0)
    have h1ne : j1 ≠ 1 := fun h ↦ hno 1 (h ▸ hj1)
    have h2ne : j2 ≠ 2 := fun h ↦ hno 2 (h ▸ hj2)
    have h01 : j0 = 1 → j1 = 0 := fun h ↦ Sum.inl.inj (by rw [← hj1, ← h, ← hj0, μ.2])
    have h02 : j0 = 2 → j2 = 0 := fun h ↦ Sum.inl.inj (by rw [← hj2, ← h, ← hj0, μ.2])
    have h12 : j1 = 2 → j2 = 1 := fun h ↦ Sum.inl.inj (by rw [← hj2, ← h, ← hj1, μ.2])
    have h10 : j1 = 0 → j0 = 1 := fun h ↦ Sum.inl.inj (by rw [← hj0, ← h, ← hj1, μ.2])
    have h20 : j2 = 0 → j0 = 2 := fun h ↦ Sum.inl.inj (by rw [← hj0, ← h, ← hj2, μ.2])
    have h21 : j2 = 1 → j1 = 2 := fun h ↦ Sum.inl.inj (by rw [← hj1, ← h, ← hj2, μ.2])
    omega
  obtain ⟨i, hμi⟩ := hex_fix
  let q : Fin 3 := compSepPrv i
  have hqi_ne : q ≠ i := by fin_cases i <;> decide
  have hnxt_q : compSepNxt q = i := by fin_cases i <;> decide
  have hprv_ne_nxt : q ≠ compSepNxt i := by fin_cases i <;> decide
  -- Compute `p.rankComp (Sum.inl q) (Sum.inl i) = 1`.
  have hadj_qi : (compSepGraph k).Adj (Sum.inl q) (Sum.inl i) := hqi_ne
  have hr_qi : p.rankComp (Sum.inl q) (Sum.inl i) = 1 := by
    unfold TieProfile.rankComp; rw [if_pos hadj_qi]
    have hempty : ((compSepGraph k).neighborFinset (Sum.inl q)).filter
        (fun w ↦ p.tier (Sum.inl q) w < p.tier (Sum.inl q) (Sum.inl i)) = ∅ := by
      ext w; simp [p, compSepCompProfile, hnxt_q]
    rw [hempty, Finset.card_empty]
  -- Helper: any core vertex `u` has exactly `k` neighbors of tier 0.
  have hcard_tier0 : ∀ u : Fin 3,
      (((compSepGraph k).neighborFinset (Sum.inl u)).filter
        (fun w ↦ p.tier (Sum.inl u) w = 0)).card = k := by
    intro u
    let T0 : Finset (CompSepV k) :=
      insert (Sum.inl (compSepNxt u))
        ((Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).image
          (fun t ↦ (Sum.inr (u, t, Sum.inl ⟨0, by omega⟩) : CompSepV k)))
    have hfilt : ((compSepGraph k).neighborFinset (Sum.inl u)).filter
        (fun w ↦ p.tier (Sum.inl u) w = 0) = T0 := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, T0, Finset.mem_insert,
        Finset.mem_image, Finset.mem_univ, true_and]
      cases w with
      | inl j =>
        have hnu : u ≠ compSepNxt u := by fin_cases u <;> decide
        constructor
        · rintro ⟨_, ht0⟩
          dsimp [p, compSepCompProfile] at ht0
          split_ifs at ht0 with h
          exact Or.inl (congrArg Sum.inl h)
        · rintro (heq | ⟨_, _, h⟩)
          · cases heq; exact ⟨hnu, by simp [p, compSepCompProfile]⟩
          · simp at h
      | inr v =>
        rcases v with ⟨u', t', a | b⟩
        · constructor
          · rintro ⟨⟨rfl, ha0⟩, ht0⟩
            dsimp [p, compSepCompProfile] at ht0
            split_ifs at ht0 with hlt
            have ha_eq : (⟨0, by omega⟩ : Fin k) = a := Fin.ext ha0.symm
            exact Or.inr ⟨t', hlt, by rw [ha_eq]⟩
          · rintro (h | ⟨t, hlt, heq⟩)
            · simp at h
            · cases heq; exact ⟨⟨rfl, rfl⟩, by simp [p, compSepCompProfile, hlt]⟩
        · constructor
          · intro h; exact False.elim h.1
          · rintro (h | ⟨_, _, h⟩) <;> simp at h
    rw [hfilt]
    have hnot : (Sum.inl (compSepNxt u) : CompSepV k) ∉
        (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).image
          (fun t ↦ (Sum.inr (u, t, Sum.inl ⟨0, by omega⟩) : CompSepV k)) := by
      intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; simp at heq
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
    · have hfc : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card = k - 1 := by
        have hbij : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card =
            (Finset.univ : Finset (Fin (k - 1))).card := by
          refine Finset.card_bij
            (fun t ht ↦ (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (k - 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun t1 _ t2 _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun s _ ↦ ⟨⟨s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
        rw [hbij, Finset.card_fin]
      rw [hfc]; omega
    · intro t1 t2 h; injection h with h'; injection h' with _ h''; exact (Prod.mk.inj h'').1
  -- Compute `p.rankComp (Sum.inl i) (Sum.inl q) = k + 1`.
  have hr_iq : p.rankComp (Sum.inl i) (Sum.inl q) = k + 1 := by
    unfold TieProfile.rankComp; rw [if_pos hadj_qi.symm]
    have htq : p.tier (Sum.inl i) (Sum.inl q) = 1 := by
      simp [p, compSepCompProfile, hprv_ne_nxt]
    have hfilt : ((compSepGraph k).neighborFinset (Sum.inl i)).filter
        (fun w ↦ p.tier (Sum.inl i) w < p.tier (Sum.inl i) (Sum.inl q)) =
        ((compSepGraph k).neighborFinset (Sum.inl i)).filter
          (fun w ↦ p.tier (Sum.inl i) w = 0) := by
      ext w; simp [htq, Nat.lt_one_iff]
    rw [hfilt, hcard_tier0 i]; omega
  -- `p.rankComp (Sum.inl i) (Sum.inl i) = 2 * k + 1`.
  have hr_ii : p.rankComp (Sum.inl i) (Sum.inl i) = 2 * k + 1 := by
    rw [TieProfile.rankComp_self, compSepGraph_degree_core hk]
  -- `p.rankComp (Sum.inl q) (μ.val (Sum.inl q)) ≥ k + 1`.
  obtain ⟨jq, hjq⟩ := hcore_closed q
  have hjq_ne_i : jq ≠ i := by
    intro h; subst h
    have := congrArg μ.val hjq; rw [μ.2, hμi] at this
    exact hqi_ne (Sum.inl.inj this)
  have hr_qmu : k + 1 ≤ p.rankComp (Sum.inl q) (μ.val (Sum.inl q)) := by
    rw [hjq]
    by_cases hqq : jq = q
    · rw [hqq, TieProfile.rankComp_self, compSepGraph_degree_core hk]; omega
    · have hadj_qj : (compSepGraph k).Adj (Sum.inl q) (Sum.inl jq) := Ne.symm hqq
      unfold TieProfile.rankComp; rw [if_pos hadj_qj]
      have htjq : p.tier (Sum.inl q) (Sum.inl jq) = 1 := by
        simp [p, compSepCompProfile, hnxt_q, hjq_ne_i]
      have hfilt : ((compSepGraph k).neighborFinset (Sum.inl q)).filter
          (fun w ↦ p.tier (Sum.inl q) w < p.tier (Sum.inl q) (Sum.inl jq)) =
          ((compSepGraph k).neighborFinset (Sum.inl q)).filter
            (fun w ↦ p.tier (Sum.inl q) w = 0) := by
        ext w; simp [htjq, Nat.lt_one_iff]
      rw [hfilt, hcard_tier0 q]; omega
  exact hnb (Sum.inl q) (Sum.inl i) ⟨hadj_qi, by rw [hjq]; exact fun h ↦ hjq_ne_i (Sum.inl.inj h),
    by change p.rankComp (Sum.inl q) (Sum.inl i) + k ≤ p.rankComp (Sum.inl q) (μ.val (Sum.inl q))
       rw [hr_qi]; omega,
    by change p.rankComp (Sum.inl i) (Sum.inl q) + k ≤ p.rankComp (Sum.inl i) (μ.val (Sum.inl i))
       rw [hμi, hr_iq, hr_ii]; omega⟩

/-- **Theorem T1.11(a):** For every `k ≥ 2`, `tiesGraphThreshold .comp (compSepGraph k) = k + 1`. -/
theorem tiesGraphThreshold_compSepGraph_comp {k : ℕ} (hk : 2 ≤ k) :
    tiesGraphThreshold .comp (compSepGraph k) = k + 1 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .comp (compSepGraph k) (compSepGraph_degree_le hk)
    omega
  · by_contra hlt
    have hle : tiesGraphThreshold .comp (compSepGraph k) ≤ k := by omega
    exact not_tieGraphBound_compSepGraph_comp hk
      ((tiesGraphThreshold_spec .comp (compSepGraph k)).2.of_le hle)


/-- Helper for `compSepGraph`: for `c ≠ .comp` and `k ≥ 2`, at any gadget root `root = (i, t, inl 0)`,
choosing `b* : Fin k` maximizing `p.tier root (i, t, inr b)` guarantees `root` cannot `k`-block
with `b*` when matched to `Sum.inl i`. -/
private theorem compSepGraph_exists_safe_b {k : ℕ} (hk : 2 ≤ k) (c : TieConvention)
    (hc : c ≠ .comp) (p : TieProfile (compSepGraph k)) (i : Fin 3) (t : Fin (2 * k - 2)) :
    ∃ bstar : Fin k,
      ¬ (p.rank c (Sum.inr (i, t, Sum.inl ⟨0, by omega⟩)) (Sum.inr (i, t, Sum.inr bstar)) +
          TieProfile.scaleK c k ≤
        p.rank c (Sum.inr (i, t, Sum.inl ⟨0, by omega⟩)) (Sum.inl i)) := by
  let root : CompSepV k := Sum.inr (i, t, Sum.inl ⟨0, by omega⟩)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨bstar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun b : Fin k ↦ p.tier root (Sum.inr (i, t, Sum.inr b))) hne
  refine ⟨bstar, ?_⟩
  let bstv : CompSepV k := Sum.inr (i, t, Sum.inr bstar)
  have hadj_rb : (compSepGraph k).Adj root bstv := ⟨rfl, rfl⟩
  have hadj_ri : (compSepGraph k).Adj root (Sum.inl i) := ⟨rfl, rfl⟩
  have hdeg_root : (compSepGraph k).degree root = k + 1 := by
    dsimp [root]; rw [compSepGraph_degree_gadA]; simp
  have hrmax_ge : k ≤ p.rankMax root bstv := by
    unfold TieProfile.rankMax; rw [if_pos hadj_rb]
    let SB : Finset (CompSepV k) :=
      Finset.univ.image (fun b : Fin k ↦ (Sum.inr (i, t, Sum.inr b) : CompSepV k))
    have hsub : SB ⊆ ((compSepGraph k).neighborFinset root).filter
        (fun w ↦ p.tier root w ≤ p.tier root bstv) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, rfl⟩, hmax b (Finset.mem_univ b)⟩
    have hcard := Finset.card_le_card hsub
    have hcB : SB.card = k := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin k
      · intro b1 b2 h; injection h with h'; injection h' with _ h''
        exact Sum.inr.inj (Prod.mk.inj h'').2
    omega
  change ¬ (p.rank c root bstv + TieProfile.scaleK c k ≤ p.rank c root (Sum.inl i))
  cases c with
  | comp => exact absurd rfl hc
  | maxRank =>
    have hri_le : p.rankMax root (Sum.inl i) ≤ k + 1 := by
      have h := rank_adj_le_scale_deg .maxRank p hadj_ri
      dsimp [TieProfile.rank, TieProfile.scaleK] at h; rw [hdeg_root] at h; exact h
    dsimp [TieProfile.rank, TieProfile.scaleK]; omega
  | midRank =>
    have hrc_pos : 1 ≤ p.rankComp root bstv := p.rankComp_pos root bstv hadj_rb
    have hri_le : p.rankMid2 root (Sum.inl i) ≤ 2 * (k + 1) := by
      have h := rank_adj_le_scale_deg .midRank p hadj_ri
      dsimp [TieProfile.rank, TieProfile.scaleK] at h; rw [hdeg_root] at h; exact h
    dsimp [TieProfile.rank, TieProfile.rankMid2, TieProfile.scaleK] at hri_le ⊢; omega
  | dense =>
    dsimp [TieProfile.rank, TieProfile.scaleK]
    by_cases hlt : ∃ b1 : Fin k, p.tier root (Sum.inr (i, t, Sum.inr b1)) < p.tier root bstv
    · obtain ⟨b1, hb1⟩ := hlt
      have hrd_ge2 : 2 ≤ p.rankDense root bstv := by
        unfold TieProfile.rankDense; rw [if_pos hadj_rb]
        have hne_img : ((((compSepGraph k).neighborFinset root).filter
            (fun w ↦ p.tier root w < p.tier root bstv)).image (p.tier root)).Nonempty := by
          refine ⟨p.tier root (Sum.inr (i, t, Sum.inr b1)), Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, rfl⟩, hb1⟩
        have hpos := Finset.card_pos.mpr hne_img; omega
      have hri_le : p.rankDense root (Sum.inl i) ≤ k + 1 := by
        have h := rank_adj_le_scale_deg .dense p hadj_ri
        dsimp [TieProfile.rank, TieProfile.scaleK] at h; rw [hdeg_root] at h; exact h
      omega
    · push_neg at hlt
      have hall_eq : ∀ b1 : Fin k, p.tier root (Sum.inr (i, t, Sum.inr b1)) = p.tier root bstv := by
        intro b1; exact le_antisymm (hmax b1 (Finset.mem_univ b1)) (hlt b1)
      have hrd_pos : 1 ≤ p.rankDense root bstv := p.rankDense_pos root bstv hadj_rb
      have hri_le : p.rankDense root (Sum.inl i) ≤ 2 := by
        unfold TieProfile.rankDense; rw [if_pos hadj_ri]
        have hsub : (((compSepGraph k).neighborFinset root).filter
            (fun w ↦ p.tier root w < p.tier root (Sum.inl i))).image (p.tier root) ⊆
            {p.tier root bstv} := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          have ⟨hwnb, hwlt⟩ := Finset.mem_filter.mp hw
          have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwnb
          cases w with
          | inl j =>
            have hj : j = i := hwadj.1
            subst hj; omega
          | inr q =>
            rcases q with ⟨j, s, a' | b'⟩
            · exact False.elim hwadj
            · rcases hwadj with ⟨rfl, rfl⟩
              exact Finset.mem_singleton.mpr (hall_eq b')
        have hc1 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hc1; omega
      omega

/-- Build a `CompSepV k` matching from a core matching `coreM` on `Fin 3`, a chosen gadget index
`bestRoot i` for each `i : Fin 3`, and a safe `bestB i t` for each gadget `(i, t)`. -/
private def compSepBuildMatching {k : ℕ} (hk : 2 ≤ k) (coreM : Matching (Fin 3))
    (bestRoot : Fin 3 → Fin (2 * k - 2)) (bestB : Fin 3 → Fin (2 * k - 2) → Fin k) :
    Matching (CompSepV k) := by
  let z : Fin k := ⟨0, by omega⟩
  let f : CompSepV k → CompSepV k
    | Sum.inl i =>
        if coreM.val i ≠ i then Sum.inl (coreM.val i)
        else Sum.inr (i, bestRoot i, Sum.inl z)
    | Sum.inr (i, t, Sum.inl a) =>
        if coreM.val i = i ∧ t = bestRoot i then
          if a = z then Sum.inl i
          else Sum.inr (i, t, Sum.inr (Equiv.swap z (bestB i t) a))
        else Sum.inr (i, t, Sum.inr a)
    | Sum.inr (i, t, Sum.inr b) =>
        if coreM.val i = i ∧ t = bestRoot i then
          if b = bestB i t then Sum.inr (i, t, Sum.inr b)
          else Sum.inr (i, t, Sum.inl (Equiv.swap z (bestB i t) b))
        else Sum.inr (i, t, Sum.inl b)
  have hinv : Function.Involutive f := by
    intro x
    cases x with
    | inl i =>
      dsimp [f]
      by_cases hne : coreM.val i ≠ i
      · rw [if_pos hne]
        have hne2 : coreM.val (coreM.val i) ≠ coreM.val i := by
          rw [coreM.2]; exact hne.symm
        dsimp [f]; rw [if_pos hne2, coreM.2]
      · push_neg at hne
        rw [if_neg (not_not.mpr hne)]
        dsimp [f]; rw [if_pos ⟨hne, rfl⟩]
    | inr p =>
      rcases p with ⟨i, t, a | b⟩
      · dsimp [f]
        by_cases hatt : coreM.val i = i ∧ t = bestRoot i
        · rw [if_pos hatt]
          by_cases haz : a = z
          · rw [if_pos haz]; subst haz
            dsimp [f]; rw [if_neg (not_not.mpr hatt.1), ← hatt.2]
          · rw [if_neg haz]
            have hsw_ne : Equiv.swap z (bestB i t) a ≠ bestB i t := by
              intro h
              have := congrArg (Equiv.swap z (bestB i t)) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
              exact haz this
            dsimp [f]; rw [if_pos hatt, if_neg hsw_ne, Equiv.swap_apply_self]
        · rw [if_neg hatt]; dsimp [f]; rw [if_neg hatt]
      · dsimp [f]
        by_cases hatt : coreM.val i = i ∧ t = bestRoot i
        · rw [if_pos hatt]
          by_cases hbb : b = bestB i t
          · rw [if_pos hbb]; dsimp [f]; rw [if_pos hatt, if_pos hbb]
          · rw [if_neg hbb]
            have hsw_ne : Equiv.swap z (bestB i t) b ≠ z := by
              intro h
              have := congrArg (Equiv.swap z (bestB i t)) h
              rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
              exact hbb this
            dsimp [f]; rw [if_pos hatt, if_neg hsw_ne, Equiv.swap_apply_self]
        · rw [if_neg hatt]; dsimp [f]; rw [if_neg hatt]
  exact ⟨⟨f, f, hinv, hinv⟩, hinv⟩

/-- **Theorem T1.11(b):** For every `k ≥ 2` and every convention `c ≠ .comp`
(`dense`, `midRank`, `maxRank`), `TieGraphBound c (compSepGraph k) k`. -/
theorem tieGraphBound_compSepGraph_of_ne_comp {k : ℕ} (hk : 2 ≤ k) (c : TieConvention)
    (hc : c ≠ .comp) : TieGraphBound c (compSepGraph k) k := by
  intro p
  let z : Fin k := ⟨0, by omega⟩
  let sk := TieProfile.scaleK c k
  have h2k_pos : 0 < 2 * k - 2 := by omega
  -- For each `i : Fin 3`, pick `bestRoot i` minimizing `p.tier (Sum.inl i) (root i t)`.
  have hbestRoot : ∀ i : Fin 3, ∃ t0 : Fin (2 * k - 2),
      ∀ t : Fin (2 * k - 2),
        p.tier (Sum.inl i) (Sum.inr (i, t0, Sum.inl z)) ≤
          p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) := by
    intro i
    obtain ⟨t0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * k - 2)))
      (fun t ↦ p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl z)))
      ⟨⟨0, h2k_pos⟩, Finset.mem_univ _⟩
    exact ⟨t0, fun t ↦ hmin t (Finset.mem_univ t)⟩
  choose bestRoot hbestRoot_min using hbestRoot
  -- For each gadget `(i, t)`, pick a safe `bestB i t`.
  have hsafeB : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ bstar : Fin k,
        ¬ (p.rank c (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr bstar)) + sk ≤
          p.rank c (Sum.inr (i, t, Sum.inl z)) (Sum.inl i)) :=
    fun i t ↦ compSepGraph_exists_safe_b hk c hc p i t
  choose bestB hbestB_safe using hsafeB
  -- Core choice: either there is a good edge `(i0, j0)` in `K_3`, or none.
  let isGoodCore (i j : Fin 3) : Prop :=
    i ≠ j ∧ p.rank c (Sum.inl i) (Sum.inl j) ≤ sk ∧ p.rank c (Sum.inl j) (Sum.inl i) ≤ sk
  -- Helper: any core matching `coreM` where every matched core vertex has `rank ≤ sk` and no two
  -- unmatched core vertices form a good core edge yields a `k`-stable matching on `compSepGraph k`.
  have hbuild_ok : ∀ coreM : Matching (Fin 3),
      (∀ i : Fin 3, coreM.val i ≠ i → p.rank c (Sum.inl i) (Sum.inl (coreM.val i)) ≤ sk) →
      (∀ i j : Fin 3, i ≠ j → coreM.val i = i → coreM.val j = j → ¬ isGoodCore i j) →
      p.IsKStable c k (compSepBuildMatching hk coreM bestRoot bestB) := by
    intro coreM hshield hnogood
    let μ := compSepBuildMatching hk coreM bestRoot bestB
    -- Helper: any vertex of degree `k` matched to a neighbor is shielded (`rank ≤ sk`).
    have hdegk_shield : ∀ (v w : CompSepV k),
        (compSepGraph k).degree v = k → (compSepGraph k).Adj v (μ.val v) →
        (compSepGraph k).Adj v w → ¬ (p.rank c v w + sk ≤ p.rank c v (μ.val v)) := by
      intro v w hdv hμv hvw hle
      have h1 := scaleK_one_le_rank_adj c p hvw
      have h2 := rank_adj_le_scale_deg c p hμv
      rw [hdv] at h2
      have h1pos : 1 ≤ TieProfile.scaleK c 1 := by cases c <;> simp [TieProfile.scaleK]
      omega
    refine ⟨?_, ?_⟩
    · -- Acceptability
      intro u
      cases u with
      | inl i =>
        dsimp [μ, compSepBuildMatching]
        by_cases hne : coreM.val i ≠ i
        · rw [if_pos hne]; exact Or.inr hne.symm
        · push_neg at hne; rw [if_neg (not_not.mpr hne)]; exact Or.inr ⟨rfl, rfl⟩
      | inr q =>
        rcases q with ⟨i, t, a | b⟩
        · dsimp [μ, compSepBuildMatching]
          split_ifs with hatt haz
          · subst haz; exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · dsimp [μ, compSepBuildMatching]
          split_ifs with hatt hbb
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
    · -- No `k`-blocking pair `(u, v)`
      intro u v ⟨hadj, hne, hu_imp, hv_imp⟩
      -- Note: `μ` matches every core vertex to a neighbor (`≤ 2k` rank).
      have hcore_not_root_imp : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
          μ.val (Sum.inl i) ≠ Sum.inr (i, t, Sum.inl z) →
          ¬ (p.rank c (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) + sk ≤
            p.rank c (Sum.inl i) (μ.val (Sum.inl i))) := by
        intro i t _ himp
        dsimp [μ, compSepBuildMatching] at himp
        by_cases hcm : coreM.val i ≠ i
        · rw [if_pos hcm] at himp
          have h1 := scaleK_one_le_rank_adj c p (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) from ⟨rfl, rfl⟩)
          have h2 := hshield i hcm
          have h1pos : 1 ≤ TieProfile.scaleK c 1 := by cases c <;> simp [TieProfile.scaleK]
          omega
        · push_neg at hcm
          rw [if_neg (not_not.mpr hcm)] at himp
          have hle := rank_le_of_tier_le p c
            (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) from ⟨rfl, rfl⟩)
            (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) from ⟨rfl, rfl⟩)
            (hbestRoot_min i t)
          have hsk_pos : 1 ≤ sk := by cases c <;> dsimp [sk, TieProfile.scaleK] <;> omega
          dsimp [z] at hle himp; omega
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          -- Core edge `(Sum.inl i, Sum.inl j)`
          have hij : i ≠ j := hadj
          by_cases hci : coreM.val i ≠ i
          · have h1 := scaleK_one_le_rank_adj c p hadj
            have h2 := hshield i hci
            have hμi : μ.val (Sum.inl i) = Sum.inl (coreM.val i) := by
              dsimp [μ, compSepBuildMatching]; rw [if_pos hci]
            rw [hμi] at hu_imp
            have h1pos : 1 ≤ TieProfile.scaleK c 1 := by cases c <;> simp [TieProfile.scaleK]
            omega
          · push_neg at hci
            by_cases hcj : coreM.val j ≠ j
            · have h1 := scaleK_one_le_rank_adj c p hadj.symm
              have h2 := hshield j hcj
              have hμj : μ.val (Sum.inl j) = Sum.inl (coreM.val j) := by
                dsimp [μ, compSepBuildMatching]; rw [if_pos hcj]
              rw [hμj] at hv_imp
              have h1pos : 1 ≤ TieProfile.scaleK c 1 := by cases c <;> simp [TieProfile.scaleK]
              omega
            · push_neg at hcj
              have hμi : μ.val (Sum.inl i) = Sum.inr (i, bestRoot i, Sum.inl z) := by
                dsimp [μ, compSepBuildMatching]; rw [if_neg (not_not.mpr hci)]
              have hμj : μ.val (Sum.inl j) = Sum.inr (j, bestRoot j, Sum.inl z) := by
                dsimp [μ, compSepBuildMatching]; rw [if_neg (not_not.mpr hcj)]
              rw [hμi] at hu_imp; rw [hμj] at hv_imp
              have hri := rank_adj_le_scale_deg c p
                (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) from ⟨rfl, rfl⟩)
              have hrj := rank_adj_le_scale_deg c p
                (show (compSepGraph k).Adj (Sum.inl j) (Sum.inr (j, bestRoot j, Sum.inl z)) from ⟨rfl, rfl⟩)
              rw [compSepGraph_degree_core hk] at hri hrj
              have h2sk : TieProfile.scaleK c (2 * k) = 2 * sk := by
                cases c <;> simp [sk, TieProfile.scaleK]
              rw [h2sk] at hri hrj
              exact hnogood i j hij hci hcj ⟨hij, by omega, by omega⟩
        | inr q =>
          rcases q with ⟨i', t', a | b⟩
          · rcases hadj with ⟨rfl, ha0⟩
            have haz : a = z := Fin.ext ha0
            subst haz
            exact hcore_not_root_imp i t' hne hu_imp
          · exact False.elim hadj
      | inr q =>
        rcases q with ⟨i, t, a | b⟩
        · cases v with
          | inl j =>
            rcases hadj with ⟨rfl, ha0⟩
            have haz : a = z := Fin.ext ha0
            subst haz
            have hne' : μ.val (Sum.inl j) ≠ Sum.inr (j, t, Sum.inl z) := by
              intro h; apply hne; rw [← h, μ.2]
            exact hcore_not_root_imp j t hne' hv_imp
          | inr q2 =>
            rcases q2 with ⟨j, s, c' | b⟩
            · exact False.elim hadj
            · rcases hadj with ⟨rfl, rfl⟩
              -- Edge `(a, b)` inside gadget `(i, t)`!
              by_cases hatt : coreM.val i = i ∧ t = bestRoot i
              · by_cases hbb : b = bestB i t
                · subst hbb
                  by_cases haz : a = z
                  · subst haz
                    have hμa : μ.val (Sum.inr (i, t, Sum.inl z)) = Sum.inl i := by
                      dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_pos rfl]
                    rw [hμa] at hu_imp
                    exact hbestB_safe i t hu_imp
                  · -- `a ≠ z`: degree `k`, matched to a neighbor!
                    have hda : (compSepGraph k).degree (Sum.inr (i, t, Sum.inl a)) = k := by
                      rw [compSepGraph_degree_gadA, if_neg (fun h ↦ haz (Fin.ext h))]
                    have hμa_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a))
                        (μ.val (Sum.inr (i, t, Sum.inl a))) := by
                      dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_neg haz]; exact ⟨rfl, rfl⟩
                    exact hdegk_shield (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr (bestB i t)))
                      hda hμa_adj ⟨rfl, rfl⟩ hu_imp
                · -- `b ≠ bestB i t`: degree `k`, matched to a neighbor!
                  have hdb : (compSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k :=
                    compSepGraph_degree_gadB i t b
                  have hμb_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b))
                      (μ.val (Sum.inr (i, t, Sum.inr b))) := by
                    dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_neg hbb]; exact ⟨rfl, rfl⟩
                  exact hdegk_shield (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a))
                    hdb hμb_adj ⟨rfl, rfl⟩ hv_imp
              · -- Unattached gadget: `b` has degree `k` and is matched to `a = b`!
                have hdb : (compSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k :=
                  compSepGraph_degree_gadB i t b
                have hμb_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b))
                    (μ.val (Sum.inr (i, t, Sum.inr b))) := by
                  dsimp [μ, compSepBuildMatching]; rw [if_neg hatt]; exact ⟨rfl, rfl⟩
                exact hdegk_shield (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a))
                  hdb hμb_adj ⟨rfl, rfl⟩ hv_imp
        · cases v with
          | inl _ => exact False.elim hadj
          | inr q2 =>
            rcases q2 with ⟨j, s, a | d⟩
            · rcases hadj with ⟨rfl, rfl⟩
              -- Symmetric to `(a, b)` inside gadget `(i, t)`!
              by_cases hatt : coreM.val i = i ∧ t = bestRoot i
              · by_cases hbb : b = bestB i t
                · subst hbb
                  by_cases haz : a = z
                  · subst haz
                    have hμa : μ.val (Sum.inr (i, t, Sum.inl z)) = Sum.inl i := by
                      dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_pos rfl]
                    rw [hμa] at hv_imp
                    exact hbestB_safe i t hv_imp
                  · have hda : (compSepGraph k).degree (Sum.inr (i, t, Sum.inl a)) = k := by
                      rw [compSepGraph_degree_gadA, if_neg (fun h ↦ haz (Fin.ext h))]
                    have hμa_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a))
                        (μ.val (Sum.inr (i, t, Sum.inl a))) := by
                      dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_neg haz]; exact ⟨rfl, rfl⟩
                    exact hdegk_shield (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr (bestB i t)))
                      hda hμa_adj ⟨rfl, rfl⟩ hv_imp
                · have hdb : (compSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k :=
                    compSepGraph_degree_gadB i t b
                  have hμb_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b))
                      (μ.val (Sum.inr (i, t, Sum.inr b))) := by
                    dsimp [μ, compSepBuildMatching]; rw [if_pos hatt, if_neg hbb]; exact ⟨rfl, rfl⟩
                  exact hdegk_shield (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a))
                    hdb hμb_adj ⟨rfl, rfl⟩ hu_imp
              · have hdb : (compSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k :=
                  compSepGraph_degree_gadB i t b
                have hμb_adj : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b))
                    (μ.val (Sum.inr (i, t, Sum.inr b))) := by
                  dsimp [μ, compSepBuildMatching]; rw [if_neg hatt]; exact ⟨rfl, rfl⟩
                exact hdegk_shield (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a))
                  hdb hμb_adj ⟨rfl, rfl⟩ hu_imp
            · exact False.elim hadj
  -- Case split on whether a good core edge exists.
  by_cases hgood : ∃ i j : Fin 3, isGoodCore i j
  · obtain ⟨i0, j0, hij, hri, hrj⟩ := hgood
    let coreM : Matching (Fin 3) := ⟨Equiv.swap i0 j0, fun x ↦ Equiv.swap_apply_self i0 j0 x⟩
    refine ⟨compSepBuildMatching hk coreM bestRoot bestB, hbuild_ok coreM ?_ ?_⟩
    · intro i hne
      dsimp [coreM] at hne ⊢
      by_cases hi : i = i0
      · subst hi; rw [Equiv.swap_apply_left]; exact hri
      · by_cases hj : i = j0
        · subst hj; rw [Equiv.swap_apply_right]; exact hrj
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj] at hne; exact absurd rfl hne
    · intro i j hne hi hj
      dsimp [coreM] at hi hj
      have hi1 : i ≠ i0 := fun h ↦ by subst h; rw [Equiv.swap_apply_left] at hi; exact hij hi.symm
      have hi2 : i ≠ j0 := fun h ↦ by subst h; rw [Equiv.swap_apply_right] at hi; exact hij hi
      have hj1 : j ≠ i0 := fun h ↦ by subst h; rw [Equiv.swap_apply_left] at hj; exact hij hj.symm
      have hj2 : j ≠ j0 := fun h ↦ by subst h; rw [Equiv.swap_apply_right] at hj; exact hij hj
      -- At most one vertex in `Fin 3` is distinct from both `i0` and `j0`.
      omega
  · push_neg at hgood
    let coreM : Matching (Fin 3) := ⟨Equiv.refl (Fin 3), fun _ ↦ rfl⟩
    refine ⟨compSepBuildMatching hk coreM bestRoot bestB, hbuild_ok coreM ?_ ?_⟩
    · intro i hne; exact absurd rfl hne
    · intro i j _ _ _; exact hgood i j

theorem tiesGraphThreshold_compSepGraph_le_of_ne_comp {k : ℕ} (hk : 2 ≤ k) (c : TieConvention)
    (hc : c ≠ .comp) : tiesGraphThreshold c (compSepGraph k) ≤ k :=
  tiesGraphThreshold_le (by omega) (tieGraphBound_compSepGraph_of_ne_comp hk c hc)

/-- **Corollary T1.11(c) (Refutation of `comp ≤ midRank` and `comp ≤ maxRank`):**
For every `k ≥ 2`, `compSepGraph k` strictly reverses both `comp ≤ midRank` and `comp ≤ maxRank`
(and separates `comp` from `dense` / strict). -/
theorem tiesGraphThreshold_compSepGraph_lt_comp {k : ℕ} (hk : 2 ≤ k) (c : TieConvention)
    (hc : c ≠ .comp) :
    tiesGraphThreshold c (compSepGraph k) < tiesGraphThreshold .comp (compSepGraph k) := by
  have h1 := tiesGraphThreshold_compSepGraph_le_of_ne_comp hk c hc
  have h2 := tiesGraphThreshold_compSepGraph_comp hk
  omega

theorem exists_tiesGraphThreshold_comp_gt_midRank :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .midRank G < tiesGraphThreshold .comp G :=
  ⟨CompSepV 2, inferInstance, compSepGraph 2, inferInstance,
    tiesGraphThreshold_compSepGraph_lt_comp (k := 2) (by omega) .midRank (by decide)⟩

theorem exists_tiesGraphThreshold_comp_gt_maxRank :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .maxRank G < tiesGraphThreshold .comp G :=
  ⟨CompSepV 2, inferInstance, compSepGraph 2, inferInstance,
    tiesGraphThreshold_compSepGraph_lt_comp (k := 2) (by omega) .maxRank (by decide)⟩


/-- Abstract Hall's-marriage lemma for the attached `K_{k,k}` gadget (`k ≥ 7`, strict profile):
given injective rank functions `r0` (for the root `0`), `rA` (for `A`), and `rB` (for `B`) taking
values `≥ 1`, there exist an unmatched `bstar : Fin k` with `3 ≤ r0 bstar` and a bijection
`e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}` avoiding all `(k - 1)`-blocking patterns. -/
private theorem attached_k_minus_one_matching {k : ℕ} (hk : 7 ≤ k)
    (r0 : Fin k → ℕ) (hr0_pos : ∀ b, 1 ≤ r0 b) (hr0_inj : Function.Injective r0)
    (rA : Fin k → Fin k → ℕ) (hrA_inj : ∀ a, Function.Injective (rA a))
    (rB : Fin k → Fin k → ℕ) (hrB_pos : ∀ b a, 1 ≤ rB b a) (hrB_inj : ∀ b, Function.Injective (rB b)) :
    ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
      3 ≤ r0 bstar ∧
      (∀ b : {b : Fin k // b ≠ bstar},
        ¬ (r0 b.1 ≤ 2 ∧ rB b.1 ⟨0, by omega⟩ = 1 ∧ rB b.1 (e.symm b).1 = k)) ∧
      (∀ a : {a : Fin k // a.val ≠ 0},
        ¬ (rB bstar a.1 ≤ 2 ∧ rA a.1 bstar = 1 ∧ rA a.1 (e a).1 = k)) ∧
      (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
        e a ≠ b →
        ¬ (rA a.1 b.1 = 1 ∧ rA a.1 (e a).1 = k ∧ rB b.1 a.1 = 1 ∧ rB b.1 (e.symm b).1 = k)) := by
  classical
  -- Helper: any injective `f : β → ℕ` with `∀ x, 1 ≤ f x` has at most 2 elements with `f x ≤ 2`.
  have hcard_le2 : ∀ {β : Type} [Fintype β] (f : β → ℕ),
      (∀ x, 1 ≤ f x) → Function.Injective f → (Finset.univ.filter (fun x ↦ f x ≤ 2)).card ≤ 2 := by
    intro β _ f hfpos hfinj
    have hsub : (Finset.univ.filter (fun x ↦ f x ≤ 2)).image f ⊆ ({1, 2} : Finset ℕ) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have h1 := hfpos x; have h2 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj] at hc
    exact hc.trans (Finset.card_le_two)
  -- Pick `bstar : Fin k` with `3 ≤ r0 bstar` (possible since `k ≥ 7 > 2`).
  have hex_bstar : ∃ bstar : Fin k, 3 ≤ r0 bstar := by
    by_contra hall; push_neg at hall
    have hfilt : Finset.univ.filter (fun b : Fin k ↦ r0 b ≤ 2) = Finset.univ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hall b; omega
    have hc := hcard_le2 r0 hr0_pos hr0_inj
    rw [hfilt, Finset.card_fin] at hc; omega
  obtain ⟨bstar, hbstar⟩ := hex_bstar
  let A' := {a : Fin k // a.val ≠ 0}
  let B' := {b : Fin k // b ≠ bstar}
  have hcardA' : Fintype.card A' = k - 1 := by
    have h : Fintype.card A' = (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp [Fin.ext_iff]
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hcardB' : Fintype.card B' = k - 1 := by
    have h : Fintype.card B' = (Finset.univ.erase bstar).card := by
      rw [Fintype.card_subtype]
      congr 1; ext b; simp
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  -- Mutual-#1 pairs in `A' × B'`: `a ∈ A'` has a mutual-#1 partner in `B'` iff `∃ b : B', rA a b = 1 ∧ rB b a = 1`.
  let isM1 (a : A') (b : B') : Prop := rA a.1 b.1 = 1 ∧ rB b.1 a.1 = 1
  let A1 : Finset A' := Finset.univ.filter (fun a ↦ ∃ b : B', isM1 a b)
  let B1 : Finset B' := Finset.univ.filter (fun b ↦ ∃ a : A', isM1 a b)
  -- For each `a ∈ A1`, its mutual-#1 partner `m1B a` is unique.
  have hm1_uniqB : ∀ a : A', ∀ b1 b2 : B', isM1 a b1 → isM1 a b2 → b1 = b2 :=
    fun a b1 b2 h1 h2 ↦ Subtype.ext (hrA_inj a.1 (h1.1.trans h2.1.symm))
  have hm1_uniqA : ∀ b : B', ∀ a1 a2 : A', isM1 a1 b → isM1 a2 b → a1 = a2 :=
    fun b a1 a2 h1 h2 ↦ Subtype.ext (hrB_inj b.1 (h1.2.trans h2.2.symm))
  let m1B (a : A') (ha : a ∈ A1) : B' := Classical.choose (Finset.mem_filter.mp ha).2
  have hm1B_spec : ∀ (a : A') (ha : a ∈ A1), isM1 a (m1B a ha) :=
    fun a ha ↦ Classical.choose_spec (Finset.mem_filter.mp ha).2
  have hm1B_mem : ∀ (a : A') (ha : a ∈ A1), m1B a ha ∈ B1 :=
    fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hm1B_spec a ha⟩
  let A0 : Finset A' := Finset.univ \ A1
  let B0 : Finset B' := Finset.univ \ B1
  have hcard1 : A1.card = B1.card := by
    refine Finset.card_bij (fun a ha ↦ m1B a ha) (fun a ha ↦ hm1B_mem a ha) ?_ ?_
    · intro a1 ha1 a2 ha2 heq
      dsimp only at heq
      exact hm1_uniqA (m1B a1 ha1) a1 a2 (hm1B_spec a1 ha1) (by rw [heq]; exact hm1B_spec a2 ha2)
    · intro b hb
      obtain ⟨a, hab⟩ := (Finset.mem_filter.mp hb).2
      have ha : a ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
      exact ⟨a, ha, hm1_uniqB a (m1B a ha) b (hm1B_spec a ha) hab⟩
  have hcard0 : A0.card = B0.card := by
    have hA : A0.card + A1.card = k - 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A1)
      simpa [A0, hcardA'] using this
    have hB : B0.card + B1.card = k - 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B1)
      simpa [B0, hcardB'] using this
    omega
  -- Choose `Adrop ⊆ A1` of size `d := 6 - min A0.card 6`, split into `AdropA` (`d / 2`) and `AdropB` (`d - d / 2`).
  set m := A0.card
  set d := 6 - min m 6
  have hd_le_A1 : d ≤ A1.card := by
    have hA : A0.card + A1.card = k - 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A1)
      simpa [A0, hcardA'] using this
    omega
  obtain ⟨Adrop, hAdrop_sub, hAdrop_card⟩ := Finset.exists_subset_card_eq hd_le_A1
  obtain ⟨AdropA, hAdropA_sub, hAdropA_card⟩ :=
    Finset.exists_subset_card_eq (s := Adrop) (n := d / 2) (by omega)
  let AdropB : Finset A' := Adrop \ AdropA
  have hAdropB_card : AdropB.card = d - d / 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hAdropA_sub
    change AdropB.card + AdropA.card = Adrop.card at h
    omega
  let Akeep : Finset A' := A1 \ Adrop
  -- Map `Akeep`, `Adrop`, `AdropB` into `B1` via `m1B`.
  let mapA1 (S : Finset A') (hS : S ⊆ A1) : Finset B' :=
    S.attach.image (fun x ↦ m1B x.1 (hS x.2))
  have hmap_card : ∀ (S : Finset A') (hS : S ⊆ A1), (mapA1 S hS).card = S.card := by
    intro S hS
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y heq
      dsimp only at heq
      apply Subtype.ext
      exact hm1_uniqA (m1B x.1 (hS x.2)) x.1 y.1 (hm1B_spec x.1 (hS x.2))
        (by rw [heq]; exact hm1B_spec y.1 (hS y.2))
  let Bdrop : Finset B' := mapA1 Adrop hAdrop_sub
  let BdropB : Finset B' := mapA1 AdropB (Finset.sdiff_subset.trans hAdrop_sub)
  let Bkeep : Finset B' := mapA1 Akeep Finset.sdiff_subset
  let Arem : Finset A' := A0 ∪ Adrop
  let Brem : Finset B' := B0 ∪ Bdrop
  have hdisjA : Disjoint A0 Adrop := by
    rw [Finset.disjoint_left]
    intro a ha0 had
    exact (Finset.mem_sdiff.mp ha0).2 (hAdrop_sub had)
  have hdisjB : Disjoint B0 Bdrop := by
    rw [Finset.disjoint_left]
    intro b hb0 hbd
    rcases Finset.mem_image.mp hbd with ⟨x, _, rfl⟩
    exact (Finset.mem_sdiff.mp hb0).2 (hm1B_mem x.1 (hAdrop_sub x.2))
  have hcardArem : Arem.card = m + d := by
    rw [Finset.card_union_of_disjoint hdisjA, hAdrop_card]
  have hcardBrem : Brem.card = m + d := by
    rw [Finset.card_union_of_disjoint hdisjB, hmap_card Adrop hAdrop_sub, hAdrop_card, ← hcard0]
  have hm'_ge6 : 6 ≤ m + d := by omega
  -- Shield sets `SA ⊆ Arem` and `SB ⊆ Brem`, each of cardinality `≤ 4`!
  let SA : Finset A' := (A0.filter (fun a ↦ rB bstar a.1 ≤ 2)) ∪ AdropA
  let SB : Finset B' := (B0.filter (fun b ↦ r0 b.1 ≤ 2)) ∪ BdropB
  have hSA_card : SA.card ≤ 4 := by
    have h1 : (A0.filter (fun a ↦ rB bstar a.1 ≤ 2)).card ≤ m :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (A0.filter (fun a ↦ rB bstar a.1 ≤ 2)).card ≤ 2 := by
      have hsub : A0.filter (fun a ↦ rB bstar a.1 ≤ 2) ⊆
          Finset.univ.filter (fun a : A' ↦ rB bstar a.1 ≤ 2) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      refine (Finset.card_le_card hsub).trans ?_
      exact hcard_le2 (fun a : A' ↦ rB bstar a.1) (fun a ↦ hrB_pos bstar a.1)
        (fun a1 a2 h ↦ Subtype.ext (hrB_inj bstar h))
    have hu : SA.card ≤ (A0.filter (fun a ↦ rB bstar a.1 ≤ 2)).card + AdropA.card :=
      Finset.card_union_le _ _
    rw [hAdropA_card] at hu
    omega
  have hSB_card : SB.card ≤ 4 := by
    have h1 : (B0.filter (fun b ↦ r0 b.1 ≤ 2)).card ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun b : B' ↦ r0 b.1 ≤ 2) B0)
      omega
    have h2 : (B0.filter (fun b ↦ r0 b.1 ≤ 2)).card ≤ 2 := by
      have hsub : B0.filter (fun b ↦ r0 b.1 ≤ 2) ⊆
          Finset.univ.filter (fun b : B' ↦ r0 b.1 ≤ 2) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      refine (Finset.card_le_card hsub).trans ?_
      exact hcard_le2 (fun b : B' ↦ r0 b.1) (fun b ↦ hr0_pos b.1)
        (fun b1 b2 h ↦ Subtype.ext (hr0_inj h))
    have hu : SB.card ≤ (B0.filter (fun b ↦ r0 b.1 ≤ 2)).card + BdropB.card :=
      Finset.card_union_le _ _
    rw [hmap_card AdropB (Finset.sdiff_subset.trans hAdrop_sub), hAdropB_card] at hu
    omega
  -- Allowed relation `t : {a // a ∈ Arem} → Finset B'`:
  -- `b ∈ t a ↔ b ∈ Brem ∧ (a ∈ SA → rA a b ≠ k) ∧ (b ∈ SB → rB b a ≠ k)`.
  let allowed (a : A') (b : B') : Prop :=
    (a ∈ SA → rA a.1 b.1 ≠ k) ∧ (b ∈ SB → rB b.1 a.1 ≠ k)
  let t (x : {a : A' // a ∈ Arem}) : Finset B' :=
    Brem.filter (fun b ↦ allowed x.1 b)
  -- Hall's condition holds on `t` by `|S| * |T| ≤ min |S| 4 + min |T| 4`!
  have hHall : ∀ S : Finset {a : A' // a ∈ Arem}, S.card ≤ (S.biUnion t).card := by
    intro S
    by_contra hlt
    push_neg at hlt
    let U : Finset B' := S.biUnion t
    have hU_sub : U ⊆ Brem := by
      intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨x, _, hxb⟩
      exact (Finset.mem_filter.mp hxb).1
    let T : Finset B' := Brem \ U
    have hT_card : T.card + U.card = m + d := by
      have := Finset.card_sdiff_add_card_eq_card hU_sub
      simpa [T, hcardBrem] using this
    have hS_pos : 1 ≤ S.card := by omega
    have hU_lt : U.card < S.card := hlt
    have hT_pos : 1 ≤ T.card := by
      have hS_le : S.card ≤ m + d := by
        calc S.card ≤ Fintype.card {a : A' // a ∈ Arem} := Finset.card_le_univ S
        _ = Arem.card := Fintype.card_coe Arem
        _ = m + d := hcardArem
      omega
    have hsum_ge7 : 7 ≤ S.card + T.card := by omega
    -- Every `(x, b) ∈ S ×ˢ T` violates `allowed x.1 b`:
    let F1 : Finset ({a : A' // a ∈ Arem} × B') :=
      (S ×ˢ T).filter (fun p ↦ p.1.1 ∈ SA ∧ rA p.1.1.1 p.2.1 = k)
    let F2 : Finset ({a : A' // a ∈ Arem} × B') :=
      (S ×ˢ T).filter (fun p ↦ p.2 ∈ SB ∧ rB p.2.1 p.1.1.1 = k)
    have hcov : S ×ˢ T ⊆ F1 ∪ F2 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hxS, hbT⟩
      have hbBrem : p.2 ∈ Brem := (Finset.mem_sdiff.mp hbT).1
      have hbNotU : p.2 ∉ U := (Finset.mem_sdiff.mp hbT).2
      have hnot : ¬ allowed p.1.1 p.2 := by
        intro hal
        exact hbNotU (Finset.mem_biUnion.mpr ⟨p.1, hxS, Finset.mem_filter.mpr ⟨hbBrem, hal⟩⟩)
      dsimp [allowed] at hnot
      by_cases h1 : p.1.1 ∈ SA ∧ rA p.1.1.1 p.2.1 = k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ?_⟩)
        by_contra h2; apply hnot
        exact ⟨fun ha heq ↦ h1 ⟨ha, heq⟩, fun hb heq ↦ h2 ⟨hb, heq⟩⟩
    -- `F1.card ≤ min S.card 4` via injection `Prod.fst : F1 → S` (and into `SA`)!
    have hF1_inj : Set.InjOn Prod.fst (F1 : Set ({a : A' // a ∈ Arem} × B')) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hp2).2.2
      apply Prod.ext heq
      apply Subtype.ext
      rw [heq] at h1
      exact hrA_inj p2.1.1.1 (h1.trans h2.symm)
    have hF1_le_S : F1.card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hF1_inj]
      exact Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hF1_le_4 : F1.card ≤ 4 := by
      have hinj2 : Set.InjOn (fun p : {a : A' // a ∈ Arem} × B' ↦ p.1.1) (F1 : Set _) := by
        intro p1 hp1 p2 hp2 heq
        exact hF1_inj hp1 hp2 (Subtype.ext heq)
      rw [← Finset.card_image_of_injOn hinj2]
      exact (Finset.card_le_card fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2.1).trans hSA_card
    -- `F2.card ≤ min T.card 4` via injection `Prod.snd : F2 → T` (and into `SB`)!
    have hF2_inj : Set.InjOn Prod.snd (F2 : Set ({a : A' // a ∈ Arem} × B')) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := (Finset.mem_filter.mp hp1).2.2
      have h2 := (Finset.mem_filter.mp hp2).2.2
      apply Prod.ext _ heq
      apply Subtype.ext; apply Subtype.ext
      rw [heq] at h1
      exact hrB_inj p2.2.1 (h1.trans h2.symm)
    have hF2_le_T : F2.card ≤ T.card := by
      rw [← Finset.card_image_of_injOn hF2_inj]
      exact Finset.card_le_card fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hF2_le_4 : F2.card ≤ 4 := by
      rw [← Finset.card_image_of_injOn hF2_inj]
      exact (Finset.card_le_card fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2.1).trans hSB_card
    have hprod_le : S.card * T.card ≤ F1.card + F2.card := by
      calc S.card * T.card = (S ×ˢ T).card := (Finset.card_product S T).symm
      _ ≤ (F1 ∪ F2).card := Finset.card_le_card hcov
      _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
    -- Arithmetic contradiction: `|S| ≥ 1, |T| ≥ 1, |S| + |T| ≥ 7` implies `|S| * |T| > min |S| 4 + min |T| 4`!
    by_cases hS1 : S.card = 1
    · rw [hS1] at hprod_le hsum_ge7 hF1_le_S; omega
    · by_cases hT1 : T.card = 1
      · rw [hT1] at hprod_le hsum_ge7 hF2_le_T; omega
      · by_cases hS2 : S.card = 2
        · rw [hS2] at hprod_le hsum_ge7 hF1_le_S; omega
        · by_cases hT2 : T.card = 2
          · rw [hT2] at hprod_le hsum_ge7 hF2_le_T; omega
          · have hge : 3 * 3 ≤ S.card * T.card := Nat.mul_le_mul (by omega) (by omega)
            omega
  -- Apply Hall's Marriage Theorem to get an injective `fRem : {a // a ∈ Arem} → B'` into `Brem`!
  obtain ⟨fRem, hfRem_inj, hfRem_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  -- Combine `m1B` on `Akeep` with `fRem` on `Arem` to define `g : A' → B'`!
  have hAkeep_disj_Arem : Disjoint Akeep Arem := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have ⟨haA1, haNotD⟩ := Finset.mem_sdiff.mp ha1
    rcases Finset.mem_union.mp ha2 with ha0 | haD
    · exact (Finset.mem_sdiff.mp ha0).2 haA1
    · exact haNotD haD
  have hAkeep_union_Arem : Akeep ∪ Arem = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : a ∈ A1
    · by_cases hd : a ∈ Adrop
      · exact Or.inr (Finset.mem_union_right _ hd)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h1, hd⟩)
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩))
  have hBkeep_disj_Brem : Disjoint Bkeep Brem := by
    rw [Finset.disjoint_left]
    intro b hbk hbr
    rcases Finset.mem_image.mp hbk with ⟨x, _, rfl⟩
    have hxA1 : x.1 ∈ A1 := (Finset.mem_sdiff.mp x.2).1
    have hxNotD : x.1 ∉ Adrop := (Finset.mem_sdiff.mp x.2).2
    rcases Finset.mem_union.mp hbr with hb0 | hbd
    · exact (Finset.mem_sdiff.mp hb0).2 (hm1B_mem x.1 hxA1)
    · rcases Finset.mem_image.mp hbd with ⟨y, _, hyb⟩
      have hxy : y.1 = x.1 := hm1_uniqA (m1B x.1 hxA1) y.1 x.1
        (hyb ▸ hm1B_spec y.1 (hAdrop_sub y.2)) (hm1B_spec x.1 hxA1)
      exact hxNotD (hxy ▸ y.2)
  let g : A' → B' := fun a ↦
    if h : a ∈ Akeep then m1B a (Finset.mem_sdiff.mp h).1
    else fRem ⟨a, by
      have hu : a ∈ Akeep ∪ Arem := by rw [hAkeep_union_Arem]; exact Finset.mem_univ a
      exact (Finset.mem_union.mp hu).resolve_left h⟩
  have hg_inj : Function.Injective g := by
    intro a1 a2 heq
    dsimp [g] at heq
    by_cases h1 : a1 ∈ Akeep <;> by_cases h2 : a2 ∈ Akeep
    · rw [dif_pos h1, dif_pos h2] at heq
      exact hm1_uniqA (m1B a1 (Finset.mem_sdiff.mp h1).1) a1 a2
        (hm1B_spec a1 (Finset.mem_sdiff.mp h1).1) (heq ▸ hm1B_spec a2 (Finset.mem_sdiff.mp h2).1)
    · rw [dif_pos h1, dif_neg h2] at heq
      have ha2 : a2 ∈ Arem :=
        (Finset.mem_union.mp (by rw [hAkeep_union_Arem]; exact Finset.mem_univ a2)).resolve_left h2
      have hmem1 : m1B a1 (Finset.mem_sdiff.mp h1).1 ∈ Bkeep :=
        Finset.mem_image.mpr ⟨⟨a1, h1⟩, Finset.mem_attach _ _, rfl⟩
      have hmem2 : fRem ⟨a2, ha2⟩ ∈ Brem := (Finset.mem_filter.mp (hfRem_mem ⟨a2, ha2⟩)).1
      exact False.elim (Finset.disjoint_left.mp hBkeep_disj_Brem hmem1 (by rw [heq]; exact hmem2))
    · rw [dif_neg h1, dif_pos h2] at heq
      have ha1 : a1 ∈ Arem :=
        (Finset.mem_union.mp (by rw [hAkeep_union_Arem]; exact Finset.mem_univ a1)).resolve_left h1
      have hmem2 : m1B a2 (Finset.mem_sdiff.mp h2).1 ∈ Bkeep :=
        Finset.mem_image.mpr ⟨⟨a2, h2⟩, Finset.mem_attach _ _, rfl⟩
      have hmem1 : fRem ⟨a1, ha1⟩ ∈ Brem := (Finset.mem_filter.mp (hfRem_mem ⟨a1, ha1⟩)).1
      exact False.elim (Finset.disjoint_left.mp hBkeep_disj_Brem hmem2 (by rw [← heq]; exact hmem1))
    · rw [dif_neg h1, dif_neg h2] at heq
      exact congrArg Subtype.val (hfRem_inj heq)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [hcardA', hcardB']⟩
  let e : A' ≃ B' := Equiv.ofBijective g hg_bij
  -- Verify all four conditions on `(bstar, e)`!
  have he_apply : ∀ a : A', e a = g a := fun _ ↦ rfl
  have he_keep : ∀ (a : A') (ha : a ∈ Akeep), e a = m1B a (Finset.mem_sdiff.mp ha).1 := by
    intro a ha; rw [he_apply]; dsimp [g]; rw [dif_pos ha]
  have he_rem : ∀ (a : A') (ha : a ∈ Arem),
      allowed a (e a) ∧ e a ∈ Brem := by
    intro a ha
    have hnot : a ∉ Akeep := Finset.disjoint_right.mp hAkeep_disj_Arem ha
    have hmem := hfRem_mem ⟨a, ha⟩
    have heq : e a = fRem ⟨a, ha⟩ := by rw [he_apply]; dsimp [g]; rw [dif_neg hnot]
    rw [heq]
    exact ⟨(Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩
  refine ⟨bstar, e, hbstar, ?_, ?_, ?_⟩
  · -- Condition 2: no `(0, b)` blocker for `b : B'`
    intro b ⟨hr0b, hrB0, hrBe⟩
    let a : A' := e.symm b
    have heb : e a = b := e.apply_symm_apply b
    have hrBa : rB b.1 a.1 = k := hrBe
    by_cases hkeep : a ∈ Akeep
    · have hb_eq := he_keep a hkeep
      rw [heb] at hb_eq
      have hm1 := hm1B_spec a (Finset.mem_sdiff.mp hkeep).1
      rw [← hb_eq] at hm1
      have := hm1.2; omega
    · have ha_rem : a ∈ Arem := by
        have hu : a ∈ Akeep ∪ Arem := by rw [hAkeep_union_Arem]; exact Finset.mem_univ a
        exact (Finset.mem_union.mp hu).resolve_left hkeep
      have hal : allowed a b := by
        have h := (he_rem a ha_rem).1; rwa [heb] at h
      by_cases hb1 : b ∈ B1
      · obtain ⟨a', ha'⟩ := (Finset.mem_filter.mp hb1).2
        have hneq : a'.1 ≠ ⟨0, by omega⟩ := fun h ↦ a'.2 (congrArg Fin.val h)
        exact hneq (hrB_inj b.1 (ha'.2.trans hrB0.symm))
      · have hb0 : b ∈ B0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1⟩
        have hbSB : b ∈ SB :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb0, hr0b⟩)
        exact hal.2 hbSB hrBa
  · -- Condition 3: no `(a, bstar)` blocker for `a : A'`
    intro a ⟨hrBba, hrAbst, hrAe⟩
    by_cases hkeep : a ∈ Akeep
    · have hm1 := hm1B_spec a (Finset.mem_sdiff.mp hkeep).1
      rw [he_keep a hkeep] at hrAe
      have := hm1.1; omega
    · have ha_rem : a ∈ Arem := by
        have hu : a ∈ Akeep ∪ Arem := by rw [hAkeep_union_Arem]; exact Finset.mem_univ a
        exact (Finset.mem_union.mp hu).resolve_left hkeep
      have hal : allowed a (e a) := (he_rem a ha_rem).1
      by_cases ha1 : a ∈ A1
      · have hm1 := hm1B_spec a ha1
        have hneq : (m1B a ha1).1 ≠ bstar := (m1B a ha1).2
        exact hneq (hrA_inj a.1 (hm1.1.trans hrAbst.symm))
      · have ha0 : a ∈ A0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha1⟩
        have haSA : a ∈ SA :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha0, hrBba⟩)
        exact hal.1 haSA hrAe
  · -- Condition 4: no `(a, b)` blocker inside `A' × B'`
    intro a b hne ⟨hrA1, hrAk, hrB1, hrBk⟩
    have hm1ab : isM1 a b := ⟨hrA1, hrB1⟩
    have haA1 : a ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hm1ab⟩
    have hb_eq : m1B a haA1 = b := hm1_uniqB a (m1B a haA1) b (hm1B_spec a haA1) hm1ab
    by_cases hkeep : a ∈ Akeep
    · have := he_keep a hkeep
      exact hne (this.trans hb_eq)
    · have haD : a ∈ Adrop := by
        by_contra hnot
        exact hkeep (Finset.mem_sdiff.mpr ⟨haA1, hnot⟩)
      by_cases haDA : a ∈ AdropA
      · have ha_rem : a ∈ Arem := Finset.mem_union_right _ haD
        have hal : allowed a (e a) := (he_rem a ha_rem).1
        exact hal.1 (Finset.mem_union_right _ haDA) hrAk
      · have haDB : a ∈ AdropB := Finset.mem_sdiff.mpr ⟨haD, haDA⟩
        have hbDB : b ∈ BdropB :=
          Finset.mem_image.mpr ⟨⟨a, haDB⟩, Finset.mem_attach _ _, hb_eq⟩
        let a2 : A' := e.symm b
        have he2 : e a2 = b := e.apply_symm_apply b
        by_cases hkeep2 : a2 ∈ Akeep
        · have hb_mem_keep : b ∈ Bkeep := by
            rw [← he2, he_keep a2 hkeep2]
            exact Finset.mem_image.mpr ⟨⟨a2, hkeep2⟩, Finset.mem_attach _ _, rfl⟩
          have hb_mem_rem : b ∈ Brem :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨a, haD⟩, Finset.mem_attach _ _, hb_eq⟩)
          exact Finset.disjoint_left.mp hBkeep_disj_Brem hb_mem_keep hb_mem_rem
        · have ha2_rem : a2 ∈ Arem := by
            have hu : a2 ∈ Akeep ∪ Arem := by rw [hAkeep_union_Arem]; exact Finset.mem_univ a2
            exact (Finset.mem_union.mp hu).resolve_left hkeep2
          have hal2 : allowed a2 b := by
            have h := (he_rem a2 ha2_rem).1; rwa [he2] at h
          exact hal2.2 (Finset.mem_union_right _ hbDB) hrBk


/-- **Theorem T1.12 (Strict threshold of `compSepGraph k` is at most `k - 1` for `k ≥ 7`):**
For every `k ≥ 7`, every strict preference profile on `compSepGraph k` admits a `(k - 1)`-stable
matching. Combined with Theorem T1.11(a) (`tiesGraphThreshold .comp (compSepGraph k) = k + 1`),
this proves in Lean that Convention (b) (`comp`) can raise the stability threshold by at least `2`
over the strict threshold. -/
theorem graphBound_compSepGraph_strict_of_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    Roommates.GraphBound (compSepGraph k) (k - 1) := by
  classical
  intro p
  let z : Fin k := ⟨0, by omega⟩
  have h2k_pos : 0 < 2 * k - 2 := by omega
  -- Step 1: For each core vertex `i : Fin 3`, pick `bestRoot i` minimizing `p.rank (Sum.inl i) (root i t)`.
  have hbestRoot : ∀ i : Fin 3, ∃ t0 : Fin (2 * k - 2),
      p.rank (Sum.inl i) (Sum.inr (i, t0, Sum.inl z)) ≤ 3 := by
    intro i
    obtain ⟨t0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * k - 2)))
      (fun t ↦ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)))
      ⟨⟨0, h2k_pos⟩, Finset.mem_univ _⟩
    refine ⟨t0, ?_⟩
    -- At most 2 neighbors of `Sum.inl i` are NOT roots (namely the 2 other core vertices),
    -- so among the ranks `{1, 2, 3}`, at least one must be achieved by a root!
    by_contra hgt
    push_neg at hgt
    have hall_gt3 : ∀ t : Fin (2 * k - 2), 4 ≤ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) :=
      fun t ↦ Nat.lt_of_lt_of_le hgt (hmin t (Finset.mem_univ t))
    have hdeg_i : (compSepGraph k).degree (Sum.inl i) = 2 * k :=
      compSepGraph_degree_core (by omega) i
    obtain ⟨w1, hw1_adj, hw1_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 1) (by omega) (by omega)
    obtain ⟨w2, hw2_adj, hw2_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 2) (by omega) (by omega)
    obtain ⟨w3, hw3_adj, hw3_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 3) (by omega) (by omega)
    have hcore_of_le3 : ∀ w, (compSepGraph k).Adj (Sum.inl i) w →
        p.rank (Sum.inl i) w ≤ 3 → ∃ j : Fin 3, j ≠ i ∧ w = Sum.inl j := by
      intro w hadj hle
      cases w with
      | inl j => exact ⟨j, hadj.symm, rfl⟩
      | inr q =>
        rcases q with ⟨i', t', a | b⟩
        · rcases hadj with ⟨rfl, ha0⟩
          have haz : a = z := Fin.ext ha0; subst haz
          have := hall_gt3 t'; omega
        · exact False.elim hadj
    obtain ⟨j1, hj1_ne, rfl⟩ := hcore_of_le3 w1 hw1_adj (by omega)
    obtain ⟨j2, hj2_ne, rfl⟩ := hcore_of_le3 w2 hw2_adj (by omega)
    obtain ⟨j3, hj3_ne, rfl⟩ := hcore_of_le3 w3 hw3_adj (by omega)
    have h12 : j1 ≠ j2 := fun h ↦ by subst h; omega
    have h13 : j1 ≠ j3 := fun h ↦ by subst h; omega
    have h23 : j2 ≠ j3 := fun h ↦ by subst h; omega
    omega
  choose bestRoot hbestRoot_le using hbestRoot
  -- Step 2: For each `i : Fin 3`, apply `attached_k_minus_one_matching` to the attached gadget `(i, bestRoot i)`.
  have hatt_exists : ∀ i : Fin 3,
      ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
        3 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr bstar)) ∧
        (∀ b : {b : Fin k // b ≠ bstar},
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) ≤ 2 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl z)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)) = k)) ∧
        (∀ a : {a : Fin k // a.val ≠ 0},
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inr bstar)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) ≤ 2 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr bstar)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) = k)) ∧
        (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
          e a ≠ b →
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) = k ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)) = k)) := by
    intro i
    let t := bestRoot i
    refine attached_k_minus_one_matching hk
      (fun b ↦ p.rank (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b)))
      (fun b ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b1 b2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inr.inj (Prod.mk.inj h2).2)
      (fun a b ↦ p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)))
      (fun a b1 b2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inr.inj (Prod.mk.inj h2).2)
      (fun b a ↦ p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)))
      (fun b a ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b a1 a2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inl.inj (Prod.mk.inj h2).2)
  choose bstar eAtt hbstar_ge hcondB hcondA hcondAB using hatt_exists
  -- Step 3: For each unattached gadget `(i, t)`, obtain a 1-stable matching on `K_{k,k}` via T1.7.
  let bipK : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y ↦ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
      symm := by intro x y h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      loopless := by rintro (a | b) h <;> simp at h }
  have hunatt_exists : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ μg : Matching (Fin k ⊕ Fin k),
        Roommates.IsAcceptable bipK μg ∧
        ∀ (a b : Fin k), μg.val (Sum.inl a) ≠ Sum.inr b →
          ¬ (p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) <
               p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, μg.val (Sum.inl a))) ∧
             p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) <
               p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, μg.val (Sum.inr b)))) := by
    intro i t
    let q : TieProfile bipK := ⟨fun x y ↦ p.rank (Sum.inr (i, t, x)) (Sum.inr (i, t, y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .dense
      (G := bipK) (fun x ↦ x.isLeft)
      (by rintro (a | b) (c | d) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2 ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .dense μg).mp hμg
    refine ⟨μg, hweak.1, fun a b hne ⟨ha_lt, hb_lt⟩ ↦ ?_⟩
    exact hweak.2 (Sum.inl a) (Sum.inr b) (Or.inl ⟨rfl, rfl⟩) hne
      ⟨by rcases hweak.1 (Sum.inl a) with hf | hadj_a
          · exact Or.inl hf
          · exact Or.inr ⟨hadj_a, ha_lt⟩,
       by rcases hweak.1 (Sum.inr b) with hf | hadj_b
          · exact Or.inl hf
          · exact Or.inr ⟨hadj_b, hb_lt⟩⟩
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_exists
  -- Step 4: Assemble the global matching `μ : Matching (CompSepV k)`!
  let f : CompSepV k → CompSepV k
    | Sum.inl i => Sum.inr (i, bestRoot i, Sum.inl z)
    | Sum.inr (i, t, x) =>
        if ht : t = bestRoot i then
          match x with
          | Sum.inl a =>
              if ha0 : a.val = 0 then Sum.inl i
              else Sum.inr (i, t, Sum.inr (eAtt i ⟨a, ha0⟩).1)
          | Sum.inr b =>
              if hbb : b = bstar i then Sum.inr (i, t, Sum.inr b)
              else Sum.inr (i, t, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)
        else Sum.inr (i, t, (μUnatt i t).val x)
  have hinv : Function.Involutive f := by
    intro u
    cases u with
    | inl i =>
      dsimp [f]; rw [if_pos rfl, dif_pos rfl]
    | inr q =>
      rcases q with ⟨i, t, x⟩
      by_cases ht : t = bestRoot i
      · cases x with
        | inl a =>
          dsimp [f]; rw [if_pos ht]
          by_cases ha0 : a.val = 0
          · rw [dif_pos ha0]; dsimp [f]; rw [ht]
            have ha_eq : z = a := Fin.ext ha0.symm
            rw [ha_eq]
          · rw [dif_neg ha0]; dsimp [f]; rw [if_pos ht]
            have hne : (eAtt i ⟨a, ha0⟩).1 ≠ bstar i := (eAtt i ⟨a, ha0⟩).2
            rw [dif_neg hne]
            have hsymm : ((eAtt i).symm ⟨(eAtt i ⟨a, ha0⟩).1, hne⟩).1 = a := by
              change ((eAtt i).symm (eAtt i ⟨a, ha0⟩)).1 = a
              rw [(eAtt i).symm_apply_apply]
            rw [hsymm]
        | inr b =>
          dsimp [f]; rw [if_pos ht]
          by_cases hbb : b = bstar i
          · rw [dif_pos hbb]; dsimp [f]; rw [if_pos ht, dif_pos hbb]
          · rw [dif_neg hbb]; dsimp [f]; rw [if_pos ht]
            have hne0 : ((eAtt i).symm ⟨b, hbb⟩).1.val ≠ 0 := ((eAtt i).symm ⟨b, hbb⟩).2
            rw [dif_neg hne0]
            have happ : (eAtt i ⟨((eAtt i).symm ⟨b, hbb⟩).1, hne0⟩).1 = b := by
              change (eAtt i ((eAtt i).symm ⟨b, hbb⟩)).1 = b
              rw [(eAtt i).apply_symm_apply]
            rw [happ]
      · dsimp [f]; rw [if_neg ht]; dsimp [f]; rw [if_neg ht, (μUnatt i t).2]
  let μ : Matching (CompSepV k) := ⟨⟨f, f, hinv, hinv⟩, hinv⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    intro u
    cases u with
    | inl i => exact Or.inr ⟨rfl, rfl⟩
    | inr q =>
      rcases q with ⟨i, t, x⟩
      change f (Sum.inr (i, t, x)) = Sum.inr (i, t, x) ∨
        (compSepGraph k).Adj (Sum.inr (i, t, x)) (f (Sum.inr (i, t, x)))
      by_cases ht : t = bestRoot i
      · cases x with
        | inl a =>
          dsimp [f]; rw [if_pos ht]
          by_cases ha0 : a.val = 0
          · rw [dif_pos ha0]; exact Or.inr ⟨rfl, ha0⟩
          · rw [dif_neg ha0]; exact Or.inr ⟨rfl, rfl⟩
        | inr b =>
          dsimp [f]; rw [if_pos ht]
          by_cases hbb : b = bstar i
          · rw [dif_pos hbb]; exact Or.inl rfl
          · rw [dif_neg hbb]; exact Or.inr ⟨rfl, rfl⟩
      · dsimp [f]; rw [if_neg ht]
        rcases hμUnatt_acc i t x with hself | hadj
        · left; rw [hself]
        · right
          cases x with
          | inl a =>
            cases hm : (μUnatt i t).val (Sum.inl a) with
            | inl c => rw [hm] at hadj; simp [bipK] at hadj
            | inr b => exact ⟨rfl, rfl⟩
          | inr b =>
            cases hm : (μUnatt i t).val (Sum.inr b) with
            | inl a => exact ⟨rfl, rfl⟩
            | inr d => rw [hm] at hadj; simp [bipK] at hadj
  · -- No `(k - 1)`-blocking pair `(u, v)`!
    -- Helper: every core vertex `Sum.inl i` has `p.rank (Sum.inl i) (μ (Sum.inl i)) ≤ 3 ≤ k - 1`,
    -- hence can NEVER `(k - 1)`-block with ANY neighbor!
    have hcore_shield : ∀ (i : Fin 3) (w : CompSepV k), (compSepGraph k).Adj (Sum.inl i) w →
        ¬ (p.rank (Sum.inl i) w + (k - 1) ≤ p.rank (Sum.inl i) (μ.val (Sum.inl i))) := by
      intro i w hadj hle
      have h1 := p.rank_pos (Sum.inl i) w hadj
      have h2 : p.rank (Sum.inl i) (μ.val (Sum.inl i)) ≤ 3 := hbestRoot_le i
      omega
    -- Helper: inside an attached/unattached gadget `(i, t)`, check `(inl a, inr b)`.
    have hgad_no_block : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a b : Fin k),
        μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) →
        ¬ (p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) + (k - 1) ≤
             p.rank (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) ∧
           p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) + (k - 1) ≤
             p.rank (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b)))) := by
      intro i t a b hne ⟨ha_imp, hb_imp⟩
      by_cases ht : t = bestRoot i
      · subst ht
        have hda_pos : 1 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inl a)) (Sum.inr (i, bestRoot i, Sum.inr b)) :=
          p.rank_pos _ _ ⟨rfl, rfl⟩
        have hdb_pos : 1 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inr b)) (Sum.inr (i, bestRoot i, Sum.inl a)) :=
          p.rank_pos _ _ ⟨rfl, rfl⟩
        by_cases ha0 : a.val = 0
        · have haz : a = z := Fin.ext ha0; subst haz
          have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl z)) = Sum.inl i := by
            dsimp [μ, f]; rw [if_pos rfl, dif_pos rfl]
          rw [hμa] at ha_imp
          have hr_ai : p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ≤ k + 1 := by
            have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ⟨rfl, rfl⟩
            rw [compSepGraph_degree_gadA] at this; simpa using this
          by_cases hbb : b = bstar i
          · subst hbb
            have := hbstar_ge i; omega
          · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
                Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_neg hbb]
            rw [hμb] at hb_imp
            have hr_b_le : p.rank (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ≤ k := by
              have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ⟨rfl, rfl⟩
              rwa [compSepGraph_degree_gadB] at this
            exact hcondB i ⟨b, hbb⟩ ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl a)) =
              Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1) := by
            dsimp [μ, f]; rw [if_pos rfl, dif_neg ha0]
          rw [hμa] at ha_imp
          have hr_a_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl a))
              (Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1)) ≤ k := by
            have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inl a))
              (Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1)) ⟨rfl, rfl⟩
            rw [compSepGraph_degree_gadA, if_neg ha0] at this; exact this
          by_cases hbb : b = bstar i
          · subst hbb
            have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) =
                Sum.inr (i, bestRoot i, Sum.inr (bstar i)) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_pos rfl]
            rw [hμb] at hb_imp
            have hr_bb : p.rank (Sum.inr (i, bestRoot i, Sum.inr (bstar i)))
                (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) = k + 1 := by
              rw [p.rank_self, compSepGraph_degree_gadB]
            exact hcondA i ⟨a, ha0⟩ ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
          · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
                Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_neg hbb]
            rw [hμb] at hb_imp
            have hr_b_le : p.rank (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ≤ k := by
              have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ⟨rfl, rfl⟩
              rwa [compSepGraph_degree_gadB] at this
            have hea_ne : eAtt i ⟨a, ha0⟩ ≠ ⟨b, hbb⟩ := by
              intro h; apply hne
              rw [hμa]; exact congrArg (fun x ↦ Sum.inr (i, bestRoot i, Sum.inr x.1)) h
            exact hcondAB i ⟨a, ha0⟩ ⟨b, hbb⟩ hea_ne
              ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · -- Unattached gadget `(i, t)`: `μUnatt i t` is 1-stable!
        have hμa : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inl a)) := by
          dsimp [μ, f]; rw [if_neg ht]
        have hμb : μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inr b)) := by
          dsimp [μ, f]; rw [if_neg ht]
        rw [hμa] at ha_imp hne; rw [hμb] at hb_imp
        have hne' : (μUnatt i t).val (Sum.inl a) ≠ Sum.inr b := fun h ↦ hne (by rw [h])
        exact hμUnatt_stab i t a b hne' ⟨by omega, by omega⟩
    intro u v ⟨hadj, hne, hu_imp, hv_imp⟩
    cases u with
    | inl i => exact hcore_shield i v hadj hu_imp
    | inr q =>
      rcases q with ⟨i, t, a | b⟩
      · cases v with
        | inl j => exact hcore_shield j (Sum.inr (i, t, Sum.inl a)) hadj.symm hv_imp
        | inr q2 =>
          rcases q2 with ⟨j, s, c' | b⟩
          · exact False.elim hadj
          · rcases hadj with ⟨rfl, rfl⟩
            exact hgad_no_block i t a b hne ⟨hu_imp, hv_imp⟩
      · cases v with
        | inl _ => exact False.elim hadj
        | inr q2 =>
          rcases q2 with ⟨j, s, a | d⟩
          · rcases hadj with ⟨rfl, rfl⟩
            have hne' : μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) :=
              fun h ↦ hne (by rw [← h, μ.2])
            exact hgad_no_block i t a b hne' ⟨hv_imp, hu_imp⟩
          · exact False.elim hadj

theorem graphThreshold_compSepGraph_le_of_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) ≤ k - 1 :=
  Roommates.graphThreshold_le (by omega) (graphBound_compSepGraph_strict_of_ge_seven hk)

theorem tiesGraphThreshold_compSepGraph_dense_le_of_ge_seven {k : ℕ} (hk : 7 ≤ k) :
    tiesGraphThreshold .dense (compSepGraph k) ≤ k - 1 := by
  rw [tiesGraphThreshold_dense_eq]
  exact graphThreshold_compSepGraph_le_of_ge_seven hk

/-- **Corollary T1.12(b) (`comp` raises the threshold by at least 2 over strict):**
For every `k ≥ 7`, `graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k)`
(and likewise for `tiesGraphThreshold .dense`). -/
theorem tiesGraphThreshold_compSepGraph_gap_ge_two {k : ℕ} (hk : 7 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k) := by
  have h1 := graphThreshold_compSepGraph_le_of_ge_seven hk
  have h2 := tiesGraphThreshold_compSepGraph_comp (by omega : 2 ≤ k)
  omega

theorem exists_tiesGraphThreshold_comp_gap_ge_two :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Roommates.graphThreshold G + 2 ≤ tiesGraphThreshold .comp G :=
  ⟨CompSepV 7, inferInstance, compSepGraph 7, inferInstance,
    tiesGraphThreshold_compSepGraph_gap_ge_two (k := 7) le_rfl⟩

end CompSepGraph

/-! ## Section: Refuting `midRank ≤ maxRank` (`MidMaxSepGraph`, Theorem T1.13)

For `k ≥ 3`, we build `midMaxSepGraph k` (`M_sep(k)`, order `3 + 3(2k - 2)(4k - 2)`, max degree `2k`;
at `k = 3`, `123` vertices): a core triangle `K_3` where each core vertex `i : Fin 3` has `2k - 2`
private copies of a circulant bipartite gadget `H_k = (A, B)` (`|A| = |B| = 2k - 1`) attached by
a single edge `(i, a_0)`. Every `b ∈ B` has degree `k`, every `a ∈ A \ {a_0}` has degree `≤ k`,
and `H_k \ {a_0, b*}` has a 1-line perfect matching (`Fin.succAbove b*`) for every `b* ∈ B`.
Under `midRank` (and `comp`), `tiesGraphThreshold = k + 1`; under `maxRank`, `tiesGraphThreshold ≤ k`.
-/

section MidMaxSepGraph

/-- Vertex type of `midMaxSepGraph k`: `3` core vertices plus `3 * (2k - 2)` private copies of `H_k`. -/
abbrev MidMaxSepV (k : ℕ) :=
  Fin 3 ⊕ (Fin 3 × Fin (2 * k - 2) × (Fin (2 * k - 1) ⊕ Fin (2 * k - 1)))

/-- Circulant bipartite adjacency on `H_k` (`|A| = |B| = 2k - 1`, `k ≥ 3`):
root `a = 0` is adjacent to all `b ∈ B`; non-root `a = a' + 1` is adjacent to `b` iff
`(b + (2k - 2) - a') % (2k - 2) < k - 1`. -/
def midMaxGadAdj (k : ℕ) (a b : Fin (2 * k - 1)) : Prop :=
  a.val = 0 ∨ (b.val + (2 * k - 2) - (a.val - 1)) % (2 * k - 2) < k - 1

instance (k : ℕ) : DecidableRel (midMaxGadAdj k) := fun a b ↦ by
  unfold midMaxGadAdj; infer_instance

/-- `midMaxSepGraph k` (`M_sep(k)`): core `K_3` + `2k - 2` private copies of `H_k` per core vertex. -/
def midMaxSepGraph (k : ℕ) : SimpleGraph (MidMaxSepV k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (j, _, Sum.inl a) => i = j ∧ a.val = 0
    | Sum.inr (j, _, Sum.inl a), Sum.inl i => i = j ∧ a.val = 0
    | Sum.inr (i, t, Sum.inl a), Sum.inr (j, s, Sum.inr b) => i = j ∧ t = s ∧ midMaxGadAdj k a b
    | Sum.inr (i, t, Sum.inr b), Sum.inr (j, s, Sum.inl a) => i = j ∧ t = s ∧ midMaxGadAdj k a b
    | _, _ => False
  symm u v h := by
    rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
    · exact h.symm
    · exact h
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact False.elim h
  loopless u := by
    cases u with
    | inl i => exact fun h ↦ h rfl
    | inr q => rcases q with ⟨i, t, a | b⟩ <;> exact id

instance (k : ℕ) : DecidableRel (midMaxSepGraph k).Adj := fun u v ↦ by
  cases u with
  | inl i =>
    cases v with
    | inl j => change Decidable (i ≠ j); infer_instance
    | inr q =>
      rcases q with ⟨j, s, a | b⟩
      · change Decidable (i = j ∧ a.val = 0); infer_instance
      · exact isFalse id
  | inr q =>
    rcases q with ⟨i, t, a | b⟩
    · cases v with
      | inl j => change Decidable (j = i ∧ a.val = 0); infer_instance
      | inr q2 =>
        rcases q2 with ⟨j, s, c | d⟩
        · exact isFalse id
        · change Decidable (i = j ∧ t = s ∧ midMaxGadAdj k a d); infer_instance
    · cases v with
      | inl _ => exact isFalse id
      | inr q2 =>
        rcases q2 with ⟨j, s, c | d⟩
        · change Decidable (i = j ∧ t = s ∧ midMaxGadAdj k c b); infer_instance
        · exact isFalse id

private lemma midMaxSepV_card (k : ℕ) :
    Fintype.card (MidMaxSepV k) = 3 + 3 * (2 * k - 2) * (2 * (2 * k - 1)) := by
  simp [MidMaxSepV, Fintype.card_sum, Fintype.card_prod, Nat.mul_assoc, two_mul]

private lemma midMaxSepGraph_degree_core {k : ℕ} (hk : 3 ≤ k) (i : Fin 3) :
    (midMaxSepGraph k).degree (Sum.inl i) = 2 * k := by
  classical
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  rw [SimpleGraph.degree]
  let S1 : Finset (MidMaxSepV k) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (MidMaxSepV k) := Finset.univ.map
    ⟨fun t : Fin (2 * k - 2) ↦ Sum.inr (i, t, Sum.inl a0),
      fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hset : (midMaxSepGraph k).neighborFinset (Sum.inl i) = S1 ∪ S2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2,
      Finset.mem_map, Finset.mem_erase, Finset.mem_univ, Function.Embedding.coeFn_mk]
    cases v with
    | inl j =>
      simp only [midMaxSepGraph, true_and, and_true, reduceCtorEq, exists_false, or_false]
      constructor
      · intro h; exact ⟨j, h.symm, rfl⟩
      · rintro ⟨j', hj', h⟩; cases h; exact hj'.symm
    | inr q =>
      rcases q with ⟨j, t, a | b⟩
      · simp only [midMaxSepGraph, reduceCtorEq, and_false, exists_false, false_or, true_and]
        constructor
        · rintro ⟨rfl, ha0⟩
          have ha_eq : a0 = a := Fin.ext ha0.symm
          exact ⟨t, by rw [ha_eq]⟩
        · rintro ⟨t', ht'⟩; cases ht'; exact ⟨rfl, rfl⟩
      · simp [midMaxSepGraph]
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_fin]
  omega

private lemma midMaxSepGraph_degree_gadA_zero {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin (2 * k - 1)) (ha0 : a.val = 0) :
    (midMaxSepGraph k).degree (Sum.inr (i, t, Sum.inl a)) = 2 * k := by
  classical
  rw [SimpleGraph.degree]
  let S : Finset (MidMaxSepV k) :=
    insert (Sum.inl i) (Finset.univ.map ⟨fun b : Fin (2 * k - 1) ↦ Sum.inr (i, t, Sum.inr b),
      fun _ _ h ↦ by cases h; rfl⟩)
  have hset : (midMaxSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inl a)) = S := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, S, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases v with
    | inl j =>
      simp only [midMaxSepGraph, ha0, and_true, reduceCtorEq, exists_false, or_false]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by cases h; rfl⟩
    | inr q =>
      rcases q with ⟨j, s, c | b⟩
      · simp [midMaxSepGraph]
      · simp only [midMaxSepGraph, midMaxGadAdj, ha0, true_or, and_true, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨b, rfl⟩
        · rintro ⟨b', h⟩; cases h; exact ⟨rfl, rfl⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_fin]
  · omega
  · simp

private lemma mod_sub_card {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (x : ℕ) :
    (Finset.univ.filter (fun y : Fin m ↦ (x + m - y.val) % m < r)).card = r := by
  let xm := x % m
  have hxm : xm < m := Nat.mod_lt x hm
  have hsub : ∀ y : Fin m, (x + m - y.val) % m = (xm + m - y.val) % m := by
    intro y
    have hy := y.isLt
    have hx_eq : x = m * (x / m) + xm := (Nat.div_add_mod x m).symm
    have h1 : x + m - y.val = m * (x / m) + (xm + m - y.val) := by omega
    rw [h1, Nat.mul_add_mod]
  let f : Fin m → Fin m := fun y ↦ ⟨(xm + m - y.val) % m, Nat.mod_lt _ hm⟩
  have hf_inv : ∀ y : Fin m, f (f y) = y := by
    intro y; apply Fin.ext; dsimp [f]
    have hy := y.isLt
    by_cases h1 : y.val ≤ xm
    · have hA : (xm + m - y.val) % m = xm - y.val := by
        have : xm + m - y.val = (xm - y.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hA]
      have : xm + m - (xm - y.val) = y.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have hA : (xm + m - y.val) % m = xm + m - y.val := Nat.mod_eq_of_lt (by omega)
      rw [hA]
      have : xm + m - (xm + m - y.val) = y.val := by omega
      rw [this, Nat.mod_eq_of_lt hy]
  have hf_inj : Function.Injective f := fun y₁ y₂ h ↦ by
    have := congrArg f h; rwa [hf_inv, hf_inv] at this
  have hfilt : (Finset.univ.filter (fun y : Fin m ↦ (x + m - y.val) % m < r)).image f =
      Finset.univ.filter (fun z : Fin m ↦ z.val < r) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [f, hsub y] using hy
    · intro hz
      refine ⟨f z, ?_, hf_inv z⟩
      rw [hsub (f z)]
      have hfz : (xm + m - (f z).val) % m = z.val := congrArg Fin.val (hf_inv z)
      rw [hfz]; exact hz
  have hc := congrArg Finset.card hfilt
  rw [Finset.card_image_of_injective _ hf_inj] at hc
  rw [hc]
  have hcard : (Finset.univ.filter (fun z : Fin m ↦ z.val < r)).card =
      (Finset.range r).card := by
    refine Finset.card_bij (fun z _ ↦ z.val) (fun z hz ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
    have hn' := Finset.mem_range.mp hn
    exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
  rw [hcard, Finset.card_range]

private lemma midMaxSepGraph_degree_gadB {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin (2 * k - 1)) :
    (midMaxSepGraph k).degree (Sum.inr (i, t, Sum.inr b)) = k := by
  classical
  let m := 2 * k - 2
  have hm : 0 < m := by omega
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  rw [SimpleGraph.degree]
  let S : Finset (Fin (2 * k - 1)) := Finset.univ.filter (fun a ↦ midMaxGadAdj k a b)
  have hnb : (midMaxSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inr b)) =
      S.map ⟨fun a ↦ Sum.inr (i, t, Sum.inl a), fun _ _ h ↦ by cases h; rfl⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases v with
    | inl _ => simp [midMaxSepGraph]
    | inr q =>
      rcases q with ⟨j, s, a | d⟩
      · simp only [midMaxSepGraph]
        constructor
        · rintro ⟨rfl, rfl, h⟩; exact ⟨a, h, rfl⟩
        · rintro ⟨a', ha', h⟩; cases h; exact ⟨rfl, rfl, ha'⟩
      · simp [midMaxSepGraph]
  rw [hnb, Finset.card_map]
  have ha0_mem : a0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  rw [← Finset.card_erase_add_one ha0_mem]
  have hcard : (S.erase a0).card =
      (Finset.univ.filter (fun y : Fin m ↦ (b.val + m - y.val) % m < k - 1)).card := by
    refine Finset.card_bij (fun a ha ↦ ⟨a.val - 1, by
        have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
        have hpos : a.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega⟩) ?_ ?_ ?_
    · intro a ha
      have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
      have hpos : a.val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      have hadj := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.resolve_left hpos⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp ha₁).1 (Fin.ext h0)
      have h2 : a₂.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp ha₂).1 (Fin.ext h0)
      have hval : a₁.val - 1 = a₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro y hy
      refine ⟨⟨y.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp [a0] at this; omega
      · exact Or.inr (by simpa [m] using (Finset.mem_filter.mp hy).2)
      · exact Fin.ext (by simp)
  rw [hcard, mod_sub_card hm (by omega : k - 1 ≤ m) b.val]
  omega

private lemma midMaxSepGraph_degree_gadA_pos_le {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin (2 * k - 1)) (ha0 : a.val ≠ 0) :
    (midMaxSepGraph k).degree (Sum.inr (i, t, Sum.inl a)) ≤ k := by
  classical
  let m := 2 * k - 2
  have hm : 0 < m := by omega
  rw [SimpleGraph.degree]
  let S : Finset (Fin (2 * k - 1)) := Finset.univ.filter (fun b ↦ midMaxGadAdj k a b)
  have hnb : (midMaxSepGraph k).neighborFinset (Sum.inr (i, t, Sum.inl a)) =
      S.map ⟨fun b ↦ Sum.inr (i, t, Sum.inr b), fun _ _ h ↦ by cases h; rfl⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, S, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    cases v with
    | inl j => simp [midMaxSepGraph, ha0]
    | inr q =>
      rcases q with ⟨j, s, c | b⟩
      · simp [midMaxSepGraph]
      · simp only [midMaxSepGraph]
        constructor
        · rintro ⟨rfl, rfl, h⟩; exact ⟨b, h, rfl⟩
        · rintro ⟨b', hb', h⟩; cases h; exact ⟨rfl, rfl, hb'⟩
  rw [hnb, Finset.card_map]
  let bm : Fin (2 * k - 1) := ⟨m, by omega⟩
  have hsplit : S.card ≤ (S.erase bm).card + 1 := by
    by_cases hmem : bm ∈ S
    · rw [Finset.card_erase_add_one hmem]
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  -- Count `S.erase bm` via bijection with `y : Fin m` satisfying `(m - y + (m - (a-1))) % m < k - 1`.
  have hcard : (S.erase bm).card =
      (Finset.univ.filter (fun y : Fin m ↦ ((2 * m - (a.val - 1)) + m - y.val) % m < k - 1)).card := by
    refine Finset.card_bij (fun b hb ↦ ⟨(m - b.val) % m, Nat.mod_lt _ hm⟩) ?_ ?_ ?_
    · intro b hb
      have hne : b ≠ bm := (Finset.mem_erase.mp hb).1
      have hblt : b.val < m := by have := b.isLt; have : b.val ≠ m := fun h ↦ hne (Fin.ext h); omega
      have hadj := ((Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2).resolve_left ha0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmod : ((2 * m - (a.val - 1)) + m - (m - b.val) % m) % m = (b.val + m - (a.val - 1)) % m := by
        by_cases hb0 : b.val = 0
        · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.zero_add]
          have h1 : 2 * m - (a.val - 1) + m = (m - (a.val - 1)) + m * 2 := by omega
          rw [h1, Nat.add_mul_mod_self_left]
        · have hsub : (m - b.val) % m = m - b.val := Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          have h1 : 2 * m - (a.val - 1) + m - (m - b.val) = (b.val + m - (a.val - 1)) + m := by omega
          rw [h1, Nat.add_mod_right]
      rwa [hmod]
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁.val < m := by have := b₁.isLt; have : b₁.val ≠ m := fun h ↦ (Finset.mem_erase.mp hb₁).1 (Fin.ext h); omega
      have h2 : b₂.val < m := by have := b₂.isLt; have : b₂.val ≠ m := fun h ↦ (Finset.mem_erase.mp hb₂).1 (Fin.ext h); omega
      have hval : (m - b₁.val) % m = (m - b₂.val) % m := congrArg Fin.val heq
      by_cases hz1 : b₁.val = 0 <;> by_cases hz2 : b₂.val = 0
      · exact Fin.ext (by omega)
      · rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; exact Fin.ext (by omega)
    · intro y hy
      let bv := (m - y.val) % m
      have hbv : bv < m := Nat.mod_lt _ hm
      have hinv : (m - bv) % m = y.val := by
        by_cases hy0 : y.val = 0
        · simp [bv, hy0]
        · have hbveq : bv = m - y.val := Nat.mod_eq_of_lt (by omega)
          rw [hbveq]
          have : m - (m - y.val) = y.val := by omega
          rw [this, Nat.mod_eq_of_lt y.isLt]
      refine ⟨⟨bv, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [bm] at this; omega,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩⟩, Fin.ext hinv⟩
      have hycond := (Finset.mem_filter.mp hy).2
      have hmod : (bv + m - (a.val - 1)) % m = ((2 * m - (a.val - 1)) + m - y.val) % m := by
        by_cases hy0 : y.val = 0
        · have hbveq : bv = 0 := by simp [bv, hy0]
          rw [hbveq, hy0, Nat.zero_add, Nat.sub_zero]
          have h1 : 2 * m - (a.val - 1) + m = (m - (a.val - 1)) + m * 2 := by omega
          rw [h1, Nat.add_mul_mod_self_left]
        · have hbveq : bv = m - y.val := Nat.mod_eq_of_lt (by omega)
          rw [hbveq]
          have h1 : 2 * m - (a.val - 1) + m - y.val = (m - y.val + m - (a.val - 1)) + m := by omega
          rw [h1, Nat.add_mod_right]
      rwa [hmod]
  rw [hcard, mod_sub_card hm (by omega : k - 1 ≤ m) (2 * m - (a.val - 1))] at hsplit
  omega

private lemma midMaxSepGraph_degree_le {k : ℕ} (hk : 3 ≤ k) (v : MidMaxSepV k) :
    (midMaxSepGraph k).degree v ≤ 2 * k := by
  rcases v with i | ⟨i, t, a | b⟩
  · rw [midMaxSepGraph_degree_core hk i]
  · by_cases ha0 : a.val = 0
    · rw [midMaxSepGraph_degree_gadA_zero hk i t a ha0]
    · have := midMaxSepGraph_degree_gadA_pos_le hk i t a ha0; omega
  · have := midMaxSepGraph_degree_gadB hk i t b; omega

/-- Explicit witness profile on `midMaxSepGraph k` (`k ≥ 3`) proving `¬ TieGraphBound c (midMaxSepGraph k) k`
for both `c = .midRank` and `c = .comp`. -/
private def midMaxSepProfile (k : ℕ) : TieProfile (midMaxSepGraph k) where
  tier u v := match u, v with
    | Sum.inl i, Sum.inl j =>
      if j.val = (i.val + 1) % 3 then 0 else 2
    | Sum.inl _, Sum.inr (_, t, _) =>
      if t.val < k - 1 then 1 else 3
    | Sum.inr (_, _, Sum.inl a), Sum.inl _ =>
      if a.val = 0 then 1 else 0
    | Sum.inr (_, _, Sum.inl _), Sum.inr (_, _, Sum.inr _) => 0
    | Sum.inr (_, _, Sum.inr _), Sum.inr (_, _, Sum.inl a) =>
      if a.val = 0 then 0 else 1
    | _, _ => 0

private lemma midMaxSepProfile_core_ranks {k : ℕ} (hk : 3 ≤ k) (i : Fin 3) :
    let p := midMaxSepProfile k
    let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    p.rankComp (Sum.inl i) (Sum.inl j1) = 1 ∧
    p.rankMax (Sum.inl i) (Sum.inl j1) = 1 ∧
    p.rankComp (Sum.inl i) (Sum.inl j2) = k + 1 ∧
    p.rankMax (Sum.inl i) (Sum.inl j2) = k + 1 := by
  classical
  intro p j1 j2
  let G := midMaxSepGraph k
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  have hj1_ne : i ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hj2_ne : i ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j2] at this; omega
  have hadj1 : G.Adj (Sum.inl i) (Sum.inl j1) := hj1_ne
  have hadj2 : G.Adj (Sum.inl i) (Sum.inl j2) := hj2_ne
  have ht1 : p.tier (Sum.inl i) (Sum.inl j1) = 0 := by simp [p, midMaxSepProfile, j1]
  have ht2 : p.tier (Sum.inl i) (Sum.inl j2) = 2 := by
    have : j2.val ≠ (i.val + 1) % 3 := by dsimp [j2]; omega
    simp [p, midMaxSepProfile, this]
  have hset0 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w ≤ 0) =
      {Sum.inl j1} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, t, a | b⟩
    · simp only [G, midMaxSepGraph, p, midMaxSepProfile, Sum.inl.injEq]
      constructor
      · rintro ⟨_, hle⟩
        by_cases h1 : j.val = (i.val + 1) % 3
        · exact Fin.ext h1
        · rw [if_neg h1] at hle; omega
      · rintro rfl; exact ⟨hj1_ne, by simp [j1]⟩
    · simp only [G, midMaxSepGraph, p, midMaxSepProfile, reduceCtorEq, iff_false, not_and]
      intro _; split_ifs <;> omega
    · simp [G, midMaxSepGraph]
  let Slt : Finset (MidMaxSepV k) :=
    insert (Sum.inl j1) ((Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).map
      ⟨fun t ↦ Sum.inr (i, t, Sum.inl a0), fun _ _ h ↦ by cases h; rfl⟩)
  have hsetLt2 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w < 2) = Slt := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Slt, Finset.mem_insert,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, t, a | b⟩
    · simp only [G, midMaxSepGraph, p, midMaxSepProfile, Sum.inl.injEq, reduceCtorEq,
        and_false, exists_false, or_false]
      constructor
      · rintro ⟨_, hlt⟩
        by_cases h1 : j.val = (i.val + 1) % 3
        · exact Fin.ext h1
        · rw [if_neg h1] at hlt; omega
      · rintro rfl; exact ⟨hj1_ne, by simp [j1]⟩
    · simp only [G, midMaxSepGraph, p, midMaxSepProfile, reduceCtorEq, false_or]
      constructor
      · rintro ⟨⟨rfl, ha0⟩, hlt⟩
        by_cases ht : t.val < k - 1
        · exact ⟨t, ht, by have : a0 = a := Fin.ext ha0.symm; rw [this]⟩
        · rw [if_neg ht] at hlt; omega
      · rintro ⟨t', ht', h⟩; cases h; exact ⟨⟨rfl, rfl⟩, by simp [ht']⟩
    · simp [G, midMaxSepGraph]
  have hsetLe2 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w ≤ 2) =
      insert (Sum.inl j2) Slt := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, ← hsetLt2,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hle⟩
      by_cases hlt : p.tier (Sum.inl i) w < 2
      · exact Or.inr ⟨hadj, hlt⟩
      · left
        have heq : p.tier (Sum.inl i) w = 2 := by omega
        rcases w with j | ⟨j, t, a | b⟩
        · simp only [p, midMaxSepProfile] at heq
          by_cases h1 : j.val = (i.val + 1) % 3
          · rw [if_pos h1] at heq; omega
          · have hi := i.isLt; have hj := j.isLt
            have hne' : i.val ≠ j.val := fun h ↦ hadj (Fin.ext h)
            exact congrArg Sum.inl (Fin.ext (by dsimp [j2]; omega))
        · simp only [p, midMaxSepProfile] at heq; split_ifs at heq <;> omega
        · exact False.elim hadj
    · rintro (rfl | ⟨hadj, hlt⟩)
      · exact ⟨hadj2, by omega⟩
      · exact ⟨hadj, by omega⟩
  have hcard_t : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card = k - 1 := by
    have : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card = (Finset.range (k - 1)).card :=
      Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [this, Finset.card_range]
  have hcard_Slt : Slt.card = k := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard_t]; omega
  have hj2_not : Sum.inl j2 ∉ Slt := by
    simp only [Slt, Finset.mem_insert, Finset.mem_map, reduceCtorEq, and_false, exists_false,
      or_false, Sum.inl.injEq]
    intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj1, ht1]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj1, ht1, hset0, Finset.card_singleton]
  · unfold TieProfile.rankComp; rw [if_pos hadj2, ht2, hsetLt2, hcard_Slt]; omega
  · unfold TieProfile.rankMax; rw [if_pos hadj2, ht2, hsetLe2, Finset.card_insert_of_notMem hj2_not, hcard_Slt]

private lemma midMaxSepProfile_root_ranks {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin (2 * k - 1)) :
    let p := midMaxSepProfile k
    let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
    let r : MidMaxSepV k := Sum.inr (i, t, Sum.inl a0)
    p.rankComp r (Sum.inr (i, t, Sum.inr b)) = 1 ∧
    p.rankMax r (Sum.inr (i, t, Sum.inr b)) = 2 * k - 1 ∧
    p.rankComp r (Sum.inl i) = 2 * k ∧
    p.rankMax r (Sum.inl i) = 2 * k := by
  classical
  intro p a0 r
  let G := midMaxSepGraph k
  have hadj_b : G.Adj r (Sum.inr (i, t, Sum.inr b)) := ⟨rfl, rfl, Or.inl rfl⟩
  have hadj_i : G.Adj r (Sum.inl i) := ⟨rfl, rfl⟩
  have htb : p.tier r (Sum.inr (i, t, Sum.inr b)) = 0 := rfl
  have hti : p.tier r (Sum.inl i) = 1 := by simp [p, midMaxSepProfile, r, a0]
  have hset0 : (G.neighborFinset r).filter (fun w ↦ p.tier r w ≤ 0) =
      Finset.univ.map ⟨fun b' : Fin (2 * k - 1) ↦ Sum.inr (i, t, Sum.inr b'),
        fun _ _ h ↦ by cases h; rfl⟩ := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, s, c | d⟩
    · simp [G, midMaxSepGraph, p, midMaxSepProfile, r, a0]
    · simp [G, midMaxSepGraph, r]
    · simp only [G, midMaxSepGraph, midMaxGadAdj, p, midMaxSepProfile, r, a0, true_or, and_true,
        le_refl]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨d, by rw [h1, h2]⟩, fun ⟨d', h⟩ ↦ by cases h; exact ⟨rfl, rfl⟩⟩
  have hsetLt1 : (G.neighborFinset r).filter (fun w ↦ p.tier r w < 1) =
      (G.neighborFinset r).filter (fun w ↦ p.tier r w ≤ 0) := by
    congr 1; ext w; omega
  have hsetLe1 : (G.neighborFinset r).filter (fun w ↦ p.tier r w ≤ 1) = G.neighborFinset r := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro _; rcases w with j | ⟨j, s, c | d⟩ <;> simp [p, midMaxSepProfile, r, a0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj_b, htb]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj_b, htb, hset0, Finset.card_map, Finset.card_fin]
  · unfold TieProfile.rankComp; rw [if_pos hadj_i, hti, hsetLt1, hset0, Finset.card_map, Finset.card_fin]; omega
  · unfold TieProfile.rankMax
    rw [if_pos hadj_i, hti, hsetLe1, SimpleGraph.card_neighborFinset_eq_degree,
      midMaxSepGraph_degree_gadA_zero hk i t a0 rfl]

private lemma midMaxSepProfile_gadB_ranks {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin (2 * k - 1)) :
    let p := midMaxSepProfile k
    let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
    let u : MidMaxSepV k := Sum.inr (i, t, Sum.inr b)
    let r : MidMaxSepV k := Sum.inr (i, t, Sum.inl a0)
    p.rankComp u r = 1 ∧ p.rankMax u r = 1 := by
  classical
  intro p a0 u r
  let G := midMaxSepGraph k
  have hadj : G.Adj u r := ⟨rfl, rfl, Or.inl rfl⟩
  have htr : p.tier u r = 0 := by simp [p, midMaxSepProfile, u, r, a0]
  have hset0 : (G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ 0) = {r} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, c | d⟩
    · simp [G, midMaxSepGraph, u]
    · simp only [G, midMaxSepGraph, p, midMaxSepProfile, u, r, Sum.inr.injEq, Prod.mk.injEq,
        Sum.inl.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl, _⟩, hif⟩
        by_cases hc : c.val = 0
        · exact ⟨rfl, rfl, Fin.ext hc⟩
        · rw [if_neg hc] at hif; omega
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl, Or.inl rfl⟩, by simp [a0]⟩
    · simp [G, midMaxSepGraph, u, r]
  refine ⟨?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj, htr]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj, htr, hset0, Finset.card_singleton]

/-- Lower bound on `midMaxSepGraph k` (`k ≥ 3`): for `c ∈ {.comp, .midRank}`, `midMaxSepProfile k`
admits no `k`-stable matching. -/
private lemma not_tieGraphBound_midMaxSepGraph_comp_or_midRank {k : ℕ} (hk : 3 ≤ k)
    (c : TieConvention) (hc : c = .comp ∨ c = .midRank) :
    ¬ TieGraphBound c (midMaxSepGraph k) k := by
  classical
  intro hbound
  obtain ⟨μ, hacc, hstab⟩ := hbound (midMaxSepProfile k)
  let G := midMaxSepGraph k
  let p := midMaxSepProfile k
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  -- Step 1: No core vertex `i` can be matched to any gadget root `(i, t, a0)`.
  have hcore_not_gad : ∀ i : Fin 3, ∀ t : Fin (2 * k - 2),
      μ.val (Sum.inl i) ≠ Sum.inr (i, t, Sum.inl a0) := by
    intro i t hmatch
    let r : MidMaxSepV k := Sum.inr (i, t, Sum.inl a0)
    have hμr : μ.val r = Sum.inl i := by change μ.val (Sum.inr (i, t, Sum.inl a0)) = Sum.inl i; rw [← hmatch, μ.2]
    -- Pigeonhole: among `2k - 1` B-vertices in gadget `(i, t)`, at least one is unmatched.
    have hex_free : ∃ b : Fin (2 * k - 1), μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, Sum.inr b) := by
      by_contra hall
      push_neg at hall
      have hmatchA : ∀ b : Fin (2 * k - 1),
          ∃ a : Fin (2 * k - 1), a.val ≠ 0 ∧ μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, Sum.inl a) := by
        intro b
        have hadj : G.Adj (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b))) :=
          (hacc _).resolve_left (hall b)
        cases h : μ.val (Sum.inr (i, t, Sum.inr b)) with
        | inl _ => rw [h] at hadj; exact False.elim hadj
        | inr q =>
          rcases q with ⟨j, s, a | d⟩
          · rw [h] at hadj; rcases hadj with ⟨rfl, rfl, _⟩
            refine ⟨a, ?_, rfl⟩
            intro h0
            have haeq : a = a0 := Fin.ext h0
            have hreq : μ.val (Sum.inr (i, t, Sum.inr b)) = r := by rw [h, haeq]
            have := congrArg μ.val hreq; rw [μ.2, hμr] at this; cases this
          · rw [h] at hadj; exact False.elim hadj
      let f : Fin (2 * k - 1) → Fin (2 * k - 2) := fun b ↦
        ⟨(Classical.choose (hmatchA b)).val - 1, by
          have hpos := (Classical.choose_spec (hmatchA b)).1; omega⟩
      have hf_inj : Function.Injective f := by
        intro b₁ b₂ heq
        have h1 := Classical.choose_spec (hmatchA b₁)
        have h2 := Classical.choose_spec (hmatchA b₂)
        have hval : (Classical.choose (hmatchA b₁)).val - 1 = (Classical.choose (hmatchA b₂)).val - 1 :=
          congrArg Fin.val heq
        have haeq : Classical.choose (hmatchA b₁) = Classical.choose (hmatchA b₂) :=
          Fin.ext (by omega)
        have hm_eq : μ.val (Sum.inr (i, t, Sum.inr b₁)) = μ.val (Sum.inr (i, t, Sum.inr b₂)) := by
          rw [h1.2, h2.2, haeq]
        have := congrArg μ.val hm_eq; rw [μ.2, μ.2] at this
        cases this; rfl
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin] at hcard; omega
    obtain ⟨b, hb_free⟩ := hex_free
    let u : MidMaxSepV k := Sum.inr (i, t, Sum.inr b)
    obtain ⟨hrc_rb, hrm_rb, hrc_ri, hrm_ri⟩ := midMaxSepProfile_root_ranks hk i t b
    obtain ⟨hrc_ur, hrm_ur⟩ := midMaxSepProfile_gadB_ranks hk i t b
    have hdeg_b := midMaxSepGraph_degree_gadB hk i t b
    have hadj_rb : G.Adj r u := ⟨rfl, rfl, Or.inl rfl⟩
    have hne_rb : μ.val r ≠ u := by rw [hμr]; simp [u]
    refine hstab r u ⟨hadj_rb, hne_rb, ?_, ?_⟩
    · rw [hμr]
      rcases hc with rfl | rfl
      · change (midMaxSepProfile k).rankComp r u + k ≤ (midMaxSepProfile k).rankComp r (Sum.inl i)
        dsimp only [r, u, a0] at hrc_rb hrc_ri ⊢; rw [hrc_rb, hrc_ri]; omega
      · change ((midMaxSepProfile k).rankComp r u + (midMaxSepProfile k).rankMax r u) + 2 * k ≤
            (midMaxSepProfile k).rankComp r (Sum.inl i) + (midMaxSepProfile k).rankMax r (Sum.inl i)
        dsimp only [r, u, a0] at hrc_rb hrm_rb hrc_ri hrm_ri ⊢
        rw [hrc_rb, hrm_rb, hrc_ri, hrm_ri]; omega
    · rw [hb_free]
      rcases hc with rfl | rfl
      · change (midMaxSepProfile k).rankComp u r + k ≤ (midMaxSepProfile k).rankComp u u
        dsimp only [r, u, a0] at hrc_ur ⊢
        rw [hrc_ur, TieProfile.rankComp_self, hdeg_b]; omega
      · change ((midMaxSepProfile k).rankComp u r + (midMaxSepProfile k).rankMax u r) + 2 * k ≤
            (midMaxSepProfile k).rankComp u u + (midMaxSepProfile k).rankMax u u
        dsimp only [r, u, a0] at hrc_ur hrm_ur ⊢
        rw [hrc_ur, hrm_ur, TieProfile.rankComp_self, TieProfile.rankMax_self, hdeg_b]; omega
  -- Step 2: Every core vertex is either unmatched or matched to another core vertex.
  have hcore_closed : ∀ i : Fin 3, ∃ j : Fin 3, μ.val (Sum.inl i) = Sum.inl j := by
    intro i
    rcases hacc (Sum.inl i) with hself | hadj
    · exact ⟨i, hself⟩
    · cases h : μ.val (Sum.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr q =>
        rw [h] at hadj
        rcases q with ⟨j, t, a | b⟩
        · rcases hadj with ⟨rfl, ha0⟩
          have haeq : a = a0 := Fin.ext ha0
          rw [haeq] at h
          exact False.elim (hcore_not_gad i t h)
        · exact False.elim hadj
  -- Step 3: On `K_3`, some core vertex `i` is unmatched, forcing a `k`-blocking core edge.
  have hcore_self_rank : ∀ i : Fin 3,
      p.rank c (Sum.inl i) (Sum.inl i) = TieProfile.scaleK c (2 * k + 1) := by
    intro i
    have hdeg := midMaxSepGraph_degree_core hk i
    rcases hc with rfl | rfl
    · simp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankComp_self, hdeg]
    · simp [TieProfile.rank, TieProfile.scaleK, TieProfile.rankMid2_self, hdeg]
  have hcore_gain : ∀ i : Fin 3,
      let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
      p.rank c (Sum.inl i) (Sum.inl j1) + TieProfile.scaleK c k ≤ p.rank c (Sum.inl i) (Sum.inl j2) ∧
      p.rank c (Sum.inl i) (Sum.inl j2) + TieProfile.scaleK c k ≤ p.rank c (Sum.inl i) (Sum.inl i) ∧
      p.rank c (Sum.inl i) (Sum.inl j1) + TieProfile.scaleK c k ≤ p.rank c (Sum.inl i) (Sum.inl i) := by
    intro i j1 j2
    obtain ⟨hrc1, hrm1, hrc2, hrm2⟩ := midMaxSepProfile_core_ranks hk i
    have hsr := hcore_self_rank i
    dsimp only [p, j1, j2] at hrc1 hrm1 hrc2 hrm2 hsr ⊢
    rcases hc with rfl | rfl
    · change (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j1) + k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j2) ∧
        (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j2) + k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i) ∧
        (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j1) + k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i)
      change (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i) = 2 * k + 1 at hsr
      dsimp only [j1, j2] at hsr ⊢; rw [hrc1, hrc2, hsr]; omega
    · change ((midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j1) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl j1)) + 2 * k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j2) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl j2) ∧
        ((midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j2) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl j2)) + 2 * k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl i) ∧
        ((midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl j1) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl j1)) + 2 * k ≤
          (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i) +
            (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl i)
      change (midMaxSepProfile k).rankComp (Sum.inl i) (Sum.inl i) +
          (midMaxSepProfile k).rankMax (Sum.inl i) (Sum.inl i) = 2 * (2 * k + 1) at hsr
      dsimp only [j1, j2] at hsr ⊢; rw [hrc1, hrm1, hrc2, hrm2, hsr]; omega
  obtain ⟨m0, hm0⟩ := hcore_closed 0
  obtain ⟨m1, hm1⟩ := hcore_closed 1
  obtain ⟨m2, hm2⟩ := hcore_closed 2
  have hex_free_core : ∃ i : Fin 3, μ.val (Sum.inl i) = Sum.inl i := by
    have h01 : m0 = 1 → m1 = 0 := fun h ↦ by
      have := congrArg μ.val hm0; rw [μ.2, h, hm1] at this; exact (Sum.inl.inj this).symm
    have h02 : m0 = 2 → m2 = 0 := fun h ↦ by
      have := congrArg μ.val hm0; rw [μ.2, h, hm2] at this; exact (Sum.inl.inj this).symm
    by_cases h0 : m0 = 0
    · exact ⟨0, h0 ▸ hm0⟩
    · by_cases h1 : m1 = 1
      · exact ⟨1, h1 ▸ hm1⟩
      · by_cases h2 : m2 = 2
        · exact ⟨2, h2 ▸ hm2⟩
        · exfalso
          have hm0_val : m0.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hm1_val : m1.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
          have hm2_val : m2.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
          have h0' : m0 = 1 ∨ m0 = 2 := by
            have := m0.isLt
            by_cases h : m0.val = 1
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext (by omega))
          rcases h0' with rfl | rfl
          · have hm1' := h01 rfl
            have h2' : m2 = 0 ∨ m2 = 1 := by
              have := m2.isLt
              by_cases h : m2.val = 0
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by omega))
            rcases h2' with rfl | rfl
            · have := congrArg μ.val hm2; rw [μ.2, hm0] at this; cases this
            · have := congrArg μ.val hm2; rw [μ.2, hm1, hm1'] at this; cases this
          · have hm2' := h02 rfl
            have h1' : m1 = 0 ∨ m1 = 2 := by
              have := m1.isLt
              by_cases h : m1.val = 0
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by omega))
            rcases h1' with rfl | rfl
            · have := congrArg μ.val hm1; rw [μ.2, hm0] at this; cases this
            · have := congrArg μ.val hm1; rw [μ.2, hm2, hm2'] at this; cases this
  obtain ⟨i, hi_free⟩ := hex_free_core
  let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let j2 : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hji_ne : i ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j2] at this; omega
  have hj2_1 : (⟨(j2.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i := by
    apply Fin.ext; dsimp [j2]; have := i.isLt; omega
  have hj2_2 : (⟨(j2.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = j1 := by
    apply Fin.ext; dsimp [j1, j2]; have := i.isLt; omega
  obtain ⟨mj2, hmj2⟩ := hcore_closed j2
  have hmj2_ne_i : mj2 ≠ i := by
    intro h; subst h
    have := congrArg μ.val hmj2; rw [μ.2, hi_free] at this; exact hji_ne (Sum.inl.inj this).symm
  have hmj2_cases : mj2 = j2 ∨ mj2 = j1 := by
    have hi := i.isLt; have hmj := mj2.isLt
    have hne : mj2.val ≠ i.val := fun h ↦ hmj2_ne_i (Fin.ext h)
    by_cases h : mj2.val = j2.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by dsimp [j1, j2] at h ⊢; omega))
  refine hstab (Sum.inl i) (Sum.inl j2) ⟨hji_ne, by rw [hi_free]; exact fun h ↦ hji_ne (Sum.inl.inj h), ?_, ?_⟩
  · rw [hi_free]; exact (hcore_gain i).2.1
  · rw [hmj2]
    have hg2 := hcore_gain j2
    rw [hj2_1, hj2_2] at hg2
    rcases hmj2_cases with h | h <;> rw [h]
    · exact hg2.2.2
    · exact hg2.1

private lemma rankMax_le_of_tier_le {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : TieProfile G) {u v₁ v₂ : α} (h1 : G.Adj u v₁) (h2 : G.Adj u v₂)
    (ht : p.tier u v₁ ≤ p.tier u v₂) : p.rankMax u v₁ ≤ p.rankMax u v₂ := by
  classical
  unfold TieProfile.rankMax
  rw [if_pos h1, if_pos h2]
  exact Finset.card_le_card (fun w hw ↦ by
    have ⟨hn, hle⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hn, le_trans hle ht⟩)

private lemma rankMax_adj_le_deg {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (p : TieProfile G) {u v : α} (h : G.Adj u v) : p.rankMax u v ≤ G.degree u := by
  classical
  unfold TieProfile.rankMax
  rw [if_pos h, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- For `k ≥ 3`, `midMaxSepGraph k` admits a `k`-stable matching under `maxRank` for every tie profile. -/
theorem tieGraphBound_midMaxSepGraph_maxRank {k : ℕ} (hk : 3 ≤ k) :
    TieGraphBound .maxRank (midMaxSepGraph k) k := by
  open scoped Classical in
  intro p
  let G := midMaxSepGraph k
  let a0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  have h2k2 : 0 < 2 * k - 2 := by omega
  have h2k1 : 0 < 2 * k - 1 := by omega
  -- Best gadget root for each core vertex `i`, and worst `B`-neighbor for each gadget root `(i, t)`.
  have hbest_ex : ∀ i : Fin 3, ∃ t : Fin (2 * k - 2), ∀ s : Fin (2 * k - 2),
      p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl a0)) ≤
      p.tier (Sum.inl i) (Sum.inr (i, s, Sum.inl a0)) := fun i ↦ by
    obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ
      (fun t : Fin (2 * k - 2) ↦ p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl a0)))
      ⟨⟨0, h2k2⟩, Finset.mem_univ _⟩
    exact ⟨t, fun s ↦ ht s (Finset.mem_univ s)⟩
  let bestRoot : Fin 3 → Fin (2 * k - 2) := fun i ↦ Classical.choose (hbest_ex i)
  have hbest : ∀ i s, p.tier (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl a0)) ≤
      p.tier (Sum.inl i) (Sum.inr (i, s, Sum.inl a0)) :=
    fun i ↦ Classical.choose_spec (hbest_ex i)
  have hworst_ex : ∀ (i : Fin 3) (t : Fin (2 * k - 2)), ∃ b : Fin (2 * k - 1), ∀ b' : Fin (2 * k - 1),
      p.tier (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr b')) ≤
      p.tier (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr b)) := fun i t ↦ by
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
      (fun b : Fin (2 * k - 1) ↦ p.tier (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr b)))
      ⟨⟨0, h2k1⟩, Finset.mem_univ _⟩
    exact ⟨b, fun b' ↦ hb b' (Finset.mem_univ b')⟩
  let worstB : Fin 3 → Fin (2 * k - 2) → Fin (2 * k - 1) := fun i t ↦ Classical.choose (hworst_ex i t)
  have hworst : ∀ i t b', p.tier (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr b')) ≤
      p.tier (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr (worstB i t))) :=
    fun i t ↦ Classical.choose_spec (hworst_ex i t)
  -- Key lower bound: `rankMax` of `worstB i t` from root `(i, t, a0)` is at least `2k - 1`.
  have hworst_rank : ∀ i t,
      2 * k - 1 ≤ p.rankMax (Sum.inr (i, t, Sum.inl a0)) (Sum.inr (i, t, Sum.inr (worstB i t))) := by
    intro i t
    let r : MidMaxSepV k := Sum.inr (i, t, Sum.inl a0)
    have hadj : G.Adj r (Sum.inr (i, t, Sum.inr (worstB i t))) := ⟨rfl, rfl, Or.inl rfl⟩
    unfold TieProfile.rankMax
    rw [if_pos hadj]
    let S : Finset (MidMaxSepV k) := Finset.univ.map
      ⟨fun b : Fin (2 * k - 1) ↦ Sum.inr (i, t, Sum.inr b), fun _ _ h ↦ by cases h; rfl⟩
    have hsub : S ⊆ (G.neighborFinset r).filter
        (fun w ↦ p.tier r w ≤ p.tier r (Sum.inr (i, t, Sum.inr (worstB i t)))) := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨b', _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨rfl, rfl, Or.inl rfl⟩, hworst i t b'⟩
    calc 2 * k - 1 = S.card := by simp [S]
      _ ≤ _ := Finset.card_le_card hsub
  -- Unattached bijection `eUnatt : Fin (2k-1) ≃ Fin (2k-1)` with `midMaxGadAdj k a (eUnatt a)`.
  let eUnatt : Fin (2 * k - 1) ≃ Fin (2 * k - 1) :=
    { toFun := fun a ↦ if a.val = 0 then ⟨2 * k - 2, by omega⟩ else ⟨a.val - 1, by omega⟩
      invFun := fun b ↦ if hb : b.val = 2 * k - 2 then a0 else ⟨b.val + 1, by have := b.isLt; omega⟩
      left_inv := fun a ↦ by
        apply Fin.ext; by_cases h : a.val = 0
        · simp [h, a0]
        · have hne : a.val - 1 ≠ 2 * k - 2 := by have := a.isLt; omega
          simp [h, hne]; omega
      right_inv := fun b ↦ by
        apply Fin.ext; by_cases h : b.val = 2 * k - 2
        · simp [h, a0]
        · simp [h] }
  have heUnatt_adj : ∀ a : Fin (2 * k - 1), midMaxGadAdj k a (eUnatt a) := by
    intro a; by_cases h : a.val = 0
    · exact Or.inl h
    · right
      have heq : (eUnatt a).val = a.val - 1 := by
        show (if a.val = 0 then (⟨2 * k - 2, by omega⟩ : Fin (2 * k - 1)) else ⟨a.val - 1, by omega⟩).val = a.val - 1
        rw [if_neg h]
      rw [heq]
      have h1 : a.val - 1 + (2 * k - 2) - (a.val - 1) = 2 * k - 2 := by omega
      rw [h1, Nat.mod_self]; omega
  -- Attached bijection `eAtt b* : {a // a.val ≠ 0} ≃ {b // b ≠ b*}` via `Fin.succAbove b*`.
  let mkAtt : ∀ bstar : Fin (2 * k - 1),
      {a : Fin (2 * k - 1) // a.val ≠ 0} ≃ {b : Fin (2 * k - 1) // b ≠ bstar} := fun bstar ↦ by
    have hsucc_eq : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    let bstar' : Fin ((2 * k - 2) + 1) := bstar.cast hsucc_eq
    let fwd : {a : Fin (2 * k - 1) // a.val ≠ 0} → {b : Fin (2 * k - 1) // b ≠ bstar} := fun a ↦
      ⟨(bstar'.succAbove ⟨a.1.val - 1, by omega⟩).cast hsucc_eq.symm, by
        intro h
        have hval : (bstar'.succAbove ⟨a.1.val - 1, by omega⟩).val = bstar'.val := by
          simpa [bstar'] using congrArg Fin.val h
        exact Fin.succAbove_ne bstar' _ (Fin.ext hval)⟩
    have hbij : Function.Bijective fwd := by
      refine (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨?_, ?_⟩
      · intro a₁ a₂ heq
        have hval : (bstar'.succAbove ⟨a₁.1.val - 1, by omega⟩).val =
            (bstar'.succAbove ⟨a₂.1.val - 1, by omega⟩).val := congrArg (fun x ↦ x.1.val) heq
        have hfin := Fin.succAbove_right_injective (p := bstar') (Fin.ext hval)
        have hsub : a₁.1.val - 1 = a₂.1.val - 1 := congrArg Fin.val hfin
        exact Subtype.ext (Fin.ext (by have := a₁.2; have := a₂.2; omega))
      · have hcA : Fintype.card {a : Fin (2 * k - 1) // a.val ≠ 0} = 2 * k - 2 := by
          have : Fintype.card {a : Fin (2 * k - 1) // a.val ≠ 0} =
              Fintype.card {a : Fin (2 * k - 1) // a ≠ a0} :=
            Fintype.card_congr ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg Fin.val h)⟩,
              fun x ↦ ⟨x.1, fun h ↦ x.2 (Fin.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [this, Fintype.card_subtype_compl, Fintype.card_ofSubsingleton, Fintype.card_fin]
          omega
        have hcB : Fintype.card {b : Fin (2 * k - 1) // b ≠ bstar} = 2 * k - 2 := by
          rw [Fintype.card_subtype_compl, Fintype.card_ofSubsingleton, Fintype.card_fin]; omega
        rw [hcA, hcB]
    exact Equiv.ofBijective fwd hbij
  have hmkAtt_adj : ∀ bstar a, midMaxGadAdj k a.1 (mkAtt bstar a).1 := by
    intro bstar a; right
    have hsucc_eq : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    let bstar' : Fin ((2 * k - 2) + 1) := bstar.cast hsucc_eq
    let idx : Fin (2 * k - 2) := ⟨a.1.val - 1, by omega⟩
    have hval : (mkAtt bstar a).1.val = (bstar'.succAbove idx).val := rfl
    rw [hval]
    by_cases hlt : idx.castSucc < bstar'
    · rw [Fin.succAbove_of_castSucc_lt bstar' idx hlt]
      have h1 : (a.1.val - 1) + (2 * k - 2) - (a.1.val - 1) = 2 * k - 2 := by omega
      change (idx.val + (2 * k - 2) - (a.1.val - 1)) % (2 * k - 2) < k - 1
      dsimp [idx]; rw [h1, Nat.mod_self]; omega
    · rw [Fin.succAbove_of_le_castSucc bstar' idx (not_lt.mp hlt)]
      have h1 : (a.1.val - 1 + 1) + (2 * k - 2) - (a.1.val - 1) = 1 + (2 * k - 2) := by omega
      change ((idx.val + 1) + (2 * k - 2) - (a.1.val - 1)) % (2 * k - 2) < k - 1
      dsimp [idx]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  -- Helper: assemble a valid `k`-stable matching given which core vertices match core vs gadget.
  -- Core pairing function `corePartner : Fin 3 → Option (Fin 3)` (either `some j` with `j ≠ i`,
  -- or `none` meaning `i` attaches to `bestRoot i`).
  have build_matching : ∀ (cp : Fin 3 → Option (Fin 3)),
      (∀ i j, cp i = some j → j ≠ i ∧ cp j = some i ∧ p.rankMax (Sum.inl i) (Sum.inl j) ≤ k) →
      (∀ i j, i ≠ j → cp i = none → cp j = none →
        ¬(p.rankMax (Sum.inl i) (Sum.inl j) ≤ k ∧ p.rankMax (Sum.inl j) (Sum.inl i) ≤ k)) →
      ∃ μ : Matching (MidMaxSepV k), p.IsKStable .maxRank k μ := by
    intro cp hcp_some hcp_none
    let isAtt (i : Fin 3) (t : Fin (2 * k - 2)) : Prop := cp i = none ∧ t = bestRoot i
    let f : MidMaxSepV k → MidMaxSepV k := fun v ↦ match v with
      | Sum.inl i => match cp i with
        | some j => Sum.inl j
        | none => Sum.inr (i, bestRoot i, Sum.inl a0)
      | Sum.inr (i, t, Sum.inl a) =>
        if isAtt i t then
          if h0 : a.val = 0 then Sum.inl i
          else Sum.inr (i, t, Sum.inr (mkAtt (worstB i t) ⟨a, h0⟩).1)
        else Sum.inr (i, t, Sum.inr (eUnatt a))
      | Sum.inr (i, t, Sum.inr b) =>
        if isAtt i t then
          if hb : b = worstB i t then Sum.inr (i, t, Sum.inr b)
          else Sum.inr (i, t, Sum.inl ((mkAtt (worstB i t)).symm ⟨b, hb⟩).1)
        else Sum.inr (i, t, Sum.inl (eUnatt.symm b))
    have hf_inv : Function.Involutive f := by
      intro v
      rcases v with i | ⟨i, t, a | b⟩
      · cases hci : cp i with
        | some j =>
          have ⟨_, hcj, _⟩ := hcp_some i j hci
          simp [f, hci, hcj]
        | none => simp [f, isAtt, hci, a0]
      · by_cases hat : isAtt i t
        · by_cases h0 : a.val = 0
          · have haeq : a = a0 := Fin.ext h0
            have h1 : f (Sum.inr (i, t, Sum.inl a)) = Sum.inl i := by simp only [f, if_pos hat, dif_pos h0]
            rw [h1]; simp only [f, hat.1, ← hat.2, haeq]
          · have hne := (mkAtt (worstB i t) ⟨a, h0⟩).2
            simp only [f, if_pos hat, dif_neg h0, dif_neg hne]
            have hsym := (mkAtt (worstB i t)).symm_apply_apply ⟨a, h0⟩
            have hval : ((mkAtt (worstB i t)).symm ⟨(mkAtt (worstB i t) ⟨a, h0⟩).1, hne⟩).1 = a :=
              congrArg Subtype.val hsym
            rw [hval]
        · simp [f, if_neg hat]
      · by_cases hat : isAtt i t
        · by_cases hb : b = worstB i t
          · simp [f, if_pos hat, dif_pos hb]
          · have h0 := ((mkAtt (worstB i t)).symm ⟨b, hb⟩).2
            simp only [f, if_pos hat, dif_neg hb, dif_neg h0]
            have happ := (mkAtt (worstB i t)).apply_symm_apply ⟨b, hb⟩
            have hval : (mkAtt (worstB i t) ⟨((mkAtt (worstB i t)).symm ⟨b, hb⟩).1, h0⟩).1 = b :=
              congrArg Subtype.val happ
            rw [hval]
        · simp [f, if_neg hat]
    let μ : Matching (MidMaxSepV k) := ⟨hf_inv.toPerm f, hf_inv⟩
    have hμ_eq : ∀ v, μ.val v = f v := fun _ ↦ rfl
    have hacc : IsAcceptable G μ := by
      intro v; rw [hμ_eq]
      rcases v with i | ⟨i, t, a | b⟩
      · cases hci : cp i with
        | some j => right; have ⟨hne, _, _⟩ := hcp_some i j hci; simp only [f, hci]; exact hne.symm
        | none => right; simp only [f, hci]; exact ⟨rfl, rfl⟩
      · by_cases hat : isAtt i t
        · by_cases h0 : a.val = 0
          · right; simp only [f, if_pos hat, dif_pos h0]; exact ⟨rfl, h0⟩
          · right; simp only [f, if_pos hat, dif_neg h0]
            exact ⟨rfl, rfl, hmkAtt_adj (worstB i t) ⟨a, h0⟩⟩
        · right; simp only [f, if_neg hat]; exact ⟨rfl, rfl, heUnatt_adj a⟩
      · by_cases hat : isAtt i t
        · by_cases hb : b = worstB i t
          · left; simp only [f, if_pos hat, dif_pos hb]
          · right; simp only [f, if_pos hat, dif_neg hb]
            have hinv := hmkAtt_adj (worstB i t) ((mkAtt (worstB i t)).symm ⟨b, hb⟩)
            have heq : (mkAtt (worstB i t) ((mkAtt (worstB i t)).symm ⟨b, hb⟩)).1 = b :=
              congrArg Subtype.val ((mkAtt (worstB i t)).apply_symm_apply ⟨b, hb⟩)
            rw [heq] at hinv; exact ⟨rfl, rfl, hinv⟩
        · right; simp only [f, if_neg hat]
          have := heUnatt_adj (eUnatt.symm b); rw [Equiv.apply_symm_apply] at this
          exact ⟨rfl, rfl, this⟩
    -- Stability helper: any matched vertex with `rankMax ≤ k` cannot gain `k`.
    have hshield_le_k : ∀ u v, G.Adj u v → p.rankMax u (μ.val u) ≤ k →
        ¬(p.rankMax u v + k ≤ p.rankMax u (μ.val u)) := fun u v hadj hle hgain ↦ by
      have hpos := p.rankMax_pos u v hadj; omega
    -- Every non-root `a` is matched (hence `rankMax ≤ deg ≤ k`).
    have hgadA_pos_shield : ∀ i t a, a.val ≠ 0 → p.rankMax (Sum.inr (i, t, Sum.inl a))
        (μ.val (Sum.inr (i, t, Sum.inl a))) ≤ k := fun i t a ha0 ↦ by
      have hadj : (midMaxSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) := by
        rw [hμ_eq]
        by_cases hat : isAtt i t
        · simp only [f, if_pos hat, dif_neg ha0]; exact ⟨rfl, rfl, hmkAtt_adj (worstB i t) ⟨a, ha0⟩⟩
        · simp only [f, if_neg hat]; exact ⟨rfl, rfl, heUnatt_adj a⟩
      have h1 := rankMax_adj_le_deg p hadj
      have h2 := midMaxSepGraph_degree_gadA_pos_le hk i t a ha0
      exact le_trans h1 (by convert h2)
    -- Every matched `b` has `rankMax ≤ deg = k`.
    have hgadB_matched_shield : ∀ i t b, μ.val (Sum.inr (i, t, Sum.inr b)) ≠ Sum.inr (i, t, Sum.inr b) →
        p.rankMax (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b))) ≤ k := fun i t b hne ↦ by
      have hadj : (midMaxSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b))) :=
        (hacc _).resolve_left hne
      have h1 := rankMax_adj_le_deg p hadj
      have h2 := midMaxSepGraph_degree_gadB hk i t b
      exact le_trans h1 (by convert le_of_eq h2)
    -- Core-to-gadget edge `(i, r(i, t))` never blocks.
    have hno_core_root : ∀ i t, ¬Roommates.IsKBlockingPair G (p.rank .maxRank)
        (TieProfile.scaleK .maxRank k) μ (Sum.inl i) (Sum.inr (i, t, Sum.inl a0)) := by
      intro i t ⟨hadj, hne, hi_gain, _⟩
      cases hci : cp i with
      | some j =>
        have ⟨_, _, hrle⟩ := hcp_some i j hci
        have hμi : μ.val (Sum.inl i) = Sum.inl j := by rw [hμ_eq]; simp only [f, hci]
        exact hshield_le_k _ _ hadj (by rwa [hμi]) hi_gain
      | none =>
        have hμi : μ.val (Sum.inl i) = Sum.inr (i, bestRoot i, Sum.inl a0) := by
          rw [hμ_eq]; simp only [f, hci]
        have hrle := rankMax_le_of_tier_le p
          (show (midMaxSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl a0)) from ⟨rfl, rfl⟩)
          hadj (hbest i t)
        change p.rankMax (Sum.inl i) (Sum.inr (i, t, Sum.inl a0)) + k ≤
          p.rankMax (Sum.inl i) (μ.val (Sum.inl i)) at hi_gain
        rw [hμi] at hi_gain; omega
    -- Internal gadget edge `(a, b)` never blocks.
    have hno_gad_edge : ∀ i t a b, ¬Roommates.IsKBlockingPair G (p.rank .maxRank)
        (TieProfile.scaleK .maxRank k) μ (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) := by
      intro i t a b ⟨hadj, _, ha_gain, hb_gain⟩
      by_cases ha0 : a.val = 0
      · by_cases hat : isAtt i t
        · by_cases hb : b = worstB i t
          · have haeq : a = a0 := Fin.ext ha0
            have hμa : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inl i := by
              rw [hμ_eq]; simp only [f, if_pos hat, dif_pos ha0]
            have hdeg := midMaxSepGraph_degree_gadA_zero hk i t a ha0
            have hle_deg := rankMax_adj_le_deg p
              (show (midMaxSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inl i) from ⟨rfl, ha0⟩)
            have hwr := hworst_rank i t
            change p.rankMax (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) + k ≤
              p.rankMax (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) at ha_gain
            rw [hμa, haeq, hb] at ha_gain
            rw [haeq] at hle_deg hdeg; omega
          · have hbm : μ.val (Sum.inr (i, t, Sum.inr b)) ≠ Sum.inr (i, t, Sum.inr b) := by
              rw [hμ_eq]; simp only [f, if_pos hat, dif_neg hb]; intro h; cases h
            exact hshield_le_k _ _ hadj.symm (hgadB_matched_shield i t b hbm) hb_gain
        · have hbm : μ.val (Sum.inr (i, t, Sum.inr b)) ≠ Sum.inr (i, t, Sum.inr b) := by
            rw [hμ_eq]; simp only [f, if_neg hat]; intro h; cases h
          exact hshield_le_k _ _ hadj.symm (hgadB_matched_shield i t b hbm) hb_gain
      · exact hshield_le_k _ _ hadj (hgadA_pos_shield i t a ha0) ha_gain
    -- Assemble global `k`-stability by case split on `(u, v)`.
    refine ⟨μ, hacc, fun u v hblk ↦ ?_⟩
    have hblk_sym : Roommates.IsKBlockingPair G (p.rank .maxRank) (TieProfile.scaleK .maxRank k) μ v u :=
      ⟨hblk.1.symm, fun h ↦ hblk.2.1 (by rw [← h, μ.2]), hblk.2.2.2, hblk.2.2.1⟩
    rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
    · -- Core edge `(i, j)`.
      obtain ⟨hadj, _, hi_gain, hj_gain⟩ := hblk
      cases hci : cp i with
      | some i' =>
        have ⟨_, _, hrle⟩ := hcp_some i i' hci
        have hμi : μ.val (Sum.inl i) = Sum.inl i' := by rw [hμ_eq]; simp only [f, hci]
        exact hshield_le_k _ _ hadj (by rwa [hμi]) hi_gain
      | none =>
        cases hcj : cp j with
        | some j' =>
          have ⟨_, _, hrle⟩ := hcp_some j j' hcj
          have hμj : μ.val (Sum.inl j) = Sum.inl j' := by rw [hμ_eq]; simp only [f, hcj]
          exact hshield_le_k _ _ hadj.symm (by rwa [hμj]) hj_gain
        | none =>
          have hμi : μ.val (Sum.inl i) = Sum.inr (i, bestRoot i, Sum.inl a0) := by
            rw [hμ_eq]; simp only [f, hci]
          have hμj : μ.val (Sum.inl j) = Sum.inr (j, bestRoot j, Sum.inl a0) := by
            rw [hμ_eq]; simp only [f, hcj]
          have hdi := midMaxSepGraph_degree_core hk i
          have hdj := midMaxSepGraph_degree_core hk j
          have hri := rankMax_adj_le_deg p
            (show (midMaxSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl a0)) from ⟨rfl, rfl⟩)
          have hrj := rankMax_adj_le_deg p
            (show (midMaxSepGraph k).Adj (Sum.inl j) (Sum.inr (j, bestRoot j, Sum.inl a0)) from ⟨rfl, rfl⟩)
          change p.rankMax (Sum.inl i) (Sum.inl j) + k ≤ p.rankMax (Sum.inl i) (μ.val (Sum.inl i)) at hi_gain
          change p.rankMax (Sum.inl j) (Sum.inl i) + k ≤ p.rankMax (Sum.inl j) (μ.val (Sum.inl j)) at hj_gain
          rw [hμi] at hi_gain; rw [hμj] at hj_gain
          exact hcp_none i j hadj hci hcj ⟨by omega, by omega⟩
    · rcases hblk.1 with ⟨rfl, ha0⟩
      have haeq : c = a0 := Fin.ext ha0; rw [haeq] at hblk
      exact hno_core_root i s hblk
    · exact False.elim hblk.1
    · rcases hblk.1 with ⟨rfl, ha0⟩
      have haeq : a = a0 := Fin.ext ha0; rw [haeq] at hblk_sym
      exact hno_core_root j t hblk_sym
    · exact False.elim hblk.1
    · rcases hblk.1 with ⟨rfl, rfl, _⟩; exact hno_gad_edge i t a d hblk
    · exact False.elim hblk.1
    · rcases hblk.1 with ⟨rfl, rfl, _⟩; exact hno_gad_edge i t c b hblk_sym
    · exact False.elim hblk.1
  -- Case split on whether some core edge is mutually `≤ k` under `maxRank`.
  by_cases hmut : ∃ i j : Fin 3, i ≠ j ∧
      p.rankMax (Sum.inl i) (Sum.inl j) ≤ k ∧ p.rankMax (Sum.inl j) (Sum.inl i) ≤ k
  · obtain ⟨i₀, j₀, hne₀, hle₁, hle₂⟩ := hmut
    let cp : Fin 3 → Option (Fin 3) := fun x ↦
      if x = i₀ then some j₀ else if x = j₀ then some i₀ else none
    refine build_matching cp ?_ ?_
    · intro x y hxy
      by_cases hx1 : x = i₀
      · subst hx1; simp only [cp, if_pos rfl, Option.some.injEq] at hxy; subst hxy
        exact ⟨hne₀.symm, by simp [cp, if_neg hne₀.symm], hle₁⟩
      · by_cases hx2 : x = j₀
        · subst hx2; simp [cp, hne₀.symm] at hxy; subst hxy
          exact ⟨hne₀, by simp [cp], hle₂⟩
        · simp [cp, if_neg hx1, if_neg hx2] at hxy
    · intro x y hxy hcx hcy
      have hx1 : x ≠ i₀ := fun h ↦ by simp [cp, h] at hcx
      have hx2 : x ≠ j₀ := fun h ↦ by rw [h] at hcx; simp [cp, hne₀.symm] at hcx
      have hy1 : y ≠ i₀ := fun h ↦ by simp [cp, h] at hcy
      have hy2 : y ≠ j₀ := fun h ↦ by rw [h] at hcy; simp [cp, hne₀.symm] at hcy
      -- On `Fin 3`, there is only one vertex outside `{i₀, j₀}`, contradicting `x ≠ y`.
      exfalso
      have := i₀.isLt; have := j₀.isLt; have := x.isLt; have := y.isLt
      have : i₀.val ≠ j₀.val := fun h ↦ hne₀ (Fin.ext h)
      have : x.val ≠ i₀.val := fun h ↦ hx1 (Fin.ext h)
      have : x.val ≠ j₀.val := fun h ↦ hx2 (Fin.ext h)
      have : y.val ≠ i₀.val := fun h ↦ hy1 (Fin.ext h)
      have : y.val ≠ j₀.val := fun h ↦ hy2 (Fin.ext h)
      exact hxy (Fin.ext (by omega))
  · push_neg at hmut
    refine build_matching (fun _ ↦ none) (fun _ _ h ↦ by cases h) ?_
    intro i j hij _ _ ⟨h1, h2⟩
    exact Nat.not_le_of_gt (hmut i j hij h1) h2

/-- **Theorem T1.13(a):** For every `k ≥ 3`, `tiesGraphThreshold .midRank (midMaxSepGraph k) = k + 1`
(and `tiesGraphThreshold .comp (midMaxSepGraph k) = k + 1`). -/
theorem tiesGraphThreshold_midMaxSepGraph_midRank {k : ℕ} (hk : 3 ≤ k) :
    tiesGraphThreshold .midRank (midMaxSepGraph k) = k + 1 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .midRank (midMaxSepGraph k) (midMaxSepGraph_degree_le hk)
    omega
  · by_contra hlt
    have hle : tiesGraphThreshold .midRank (midMaxSepGraph k) ≤ k := by omega
    exact not_tieGraphBound_midMaxSepGraph_comp_or_midRank hk .midRank (Or.inr rfl)
      ((tiesGraphThreshold_spec .midRank (midMaxSepGraph k)).2.of_le hle)

theorem tiesGraphThreshold_midMaxSepGraph_comp {k : ℕ} (hk : 3 ≤ k) :
    tiesGraphThreshold .comp (midMaxSepGraph k) = k + 1 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .comp (midMaxSepGraph k) (midMaxSepGraph_degree_le hk)
    omega
  · by_contra hlt
    have hle : tiesGraphThreshold .comp (midMaxSepGraph k) ≤ k := by omega
    exact not_tieGraphBound_midMaxSepGraph_comp_or_midRank hk .comp (Or.inl rfl)
      ((tiesGraphThreshold_spec .comp (midMaxSepGraph k)).2.of_le hle)

/-- **Theorem T1.13(b) (Refuting `midRank ≤ maxRank` for every `k ≥ 3`):**
On `midMaxSepGraph k` (order `3 + 3(2k - 2)(4k - 2)`; `123` vertices at `k = 3`),
`tiesGraphThreshold .maxRank (midMaxSepGraph k) < tiesGraphThreshold .midRank (midMaxSepGraph k)`. -/
theorem tiesGraphThreshold_midMaxSepGraph_maxRank_lt_midRank {k : ℕ} (hk : 3 ≤ k) :
    tiesGraphThreshold .maxRank (midMaxSepGraph k) <
    tiesGraphThreshold .midRank (midMaxSepGraph k) := by
  have hle : tiesGraphThreshold .maxRank (midMaxSepGraph k) ≤ k :=
    tiesGraphThreshold_le (by omega) (tieGraphBound_midMaxSepGraph_maxRank hk)
  rw [tiesGraphThreshold_midMaxSepGraph_midRank hk]
  omega

/-- **Corollary T1.13(c) (123-vertex witness refuting `K_ties^midRank ≤ K_ties^maxRank`):** -/
theorem exists_tiesGraphThreshold_midRank_gt_maxRank :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 123 ∧
      tiesGraphThreshold .maxRank G < tiesGraphThreshold .midRank G :=
  ⟨MidMaxSepV 3, inferInstance, midMaxSepGraph 3, inferInstance,
    by rw [midMaxSepV_card], tiesGraphThreshold_midMaxSepGraph_maxRank_lt_midRank (k := 3) le_rfl⟩

end MidMaxSepGraph

/-! ## Section: Unbounded Gaps `comp - strict` and `midRank - strict` (Theorems T1.14 & T1.15)

We first prove the unified attached-gadget lemma `attached_strict_gap_matching` via an
unpopular-vertex greedy phase followed by Hall's Marriage Theorem (`min_deg_A + min_deg_B ≥ s`).
Instantiating with `L = 0` yields unbounded `K_ties^comp - K_strict ≥ g + 1` on `compSepGraph k`
for all `g ≥ 1` and `k ≥ 6g^2 + 10g + 3` (Theorem T1.14). Instantiating with `L = k / 2` yields
unbounded `K_ties^midRank - K_strict ≥ g + 1` on `midSepLeafGraph k` (Theorem T1.15).
-/

section UnboundedGap

/-- Greedy matching on a `Finset`: if every `a ∈ S` has at least `S.card` available partners,
there exists an injective map `f` on `S` sending each `a ∈ S` into `avail a`. -/
private lemma exists_greedy_inj_on_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (S : Finset α) (avail : α → Finset β)
    (hcard : ∀ a ∈ S, S.card ≤ (avail a).card) :
    ∃ f : α → β, (∀ a ∈ S, f a ∈ avail a) ∧ Set.InjOn f S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary β, by simp, by simp⟩
  | @insert a₀ S' ha₀ ih =>
    have hcard' : ∀ a ∈ S', S'.card ≤ (avail a).card := fun a ha ↦ by
      have := hcard a (Finset.mem_insert_of_mem ha)
      rw [Finset.card_insert_of_notMem ha₀] at this; omega
    obtain ⟨f, hf_mem, hf_inj⟩ := ih hcard'
    let used : Finset β := S'.image f
    have hused_le : used.card ≤ S'.card := Finset.card_image_le
    have hav_a0 : S'.card + 1 ≤ (avail a₀).card := by
      have := hcard a₀ (Finset.mem_insert_self a₀ S')
      rwa [Finset.card_insert_of_notMem ha₀] at this
    have hdiff_nonempty : (avail a₀ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : avail a₀ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub; omega
    obtain ⟨b₀, hb₀⟩ := hdiff_nonempty
    have hb₀_av : b₀ ∈ avail a₀ := (Finset.mem_sdiff.mp hb₀).1
    have hb₀_not : b₀ ∉ used := (Finset.mem_sdiff.mp hb₀).2
    let f' : α → β := fun a ↦ if a = a₀ then b₀ else f a
    refine ⟨f', ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [f', hb₀_av]
      · have hne : a ≠ a₀ := fun h ↦ ha₀ (h ▸ ha')
        simp [f', hne, hf_mem a ha']
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa | hx' <;>
        rcases Finset.mem_insert.mp hy with hya | hy'
      · rw [hxa, hya]
      · have hne : y ≠ a₀ := fun h ↦ ha₀ (h ▸ hy')
        simp only [f', if_pos hxa, if_neg hne] at hxy
        exact False.elim (hb₀_not (Finset.mem_image.mpr ⟨y, hy', hxy.symm⟩))
      · have hne : x ≠ a₀ := fun h ↦ ha₀ (h ▸ hx')
        simp only [f', if_neg hne, if_pos hya] at hxy
        exact False.elim (hb₀_not (Finset.mem_image.mpr ⟨x, hx', hxy⟩))
      · have hnx : x ≠ a₀ := fun h ↦ ha₀ (h ▸ hx')
        have hny : y ≠ a₀ := fun h ↦ ha₀ (h ▸ hy')
        simp only [f', if_neg hnx, if_neg hny] at hxy
        exact hf_inj hx' hy' hxy

/-- Bipartite Hall matching from minimum-degree sum: if `|A| = |B| = s` and `dA + dB ≥ s`
with every `a ∈ A` having at least `dA` neighbors in `B` and every `b ∈ B` having at least `dB`
neighbors in `A`, then there exists a bijection `{a // a ∈ A} ≃ {b // b ∈ B}` using only `R`-edges. -/
private lemma exists_bij_of_min_deg_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (hcard : A.card = B.card) (dA dB : ℕ) (hsum : A.card ≤ dA + dB)
    (hdegA : ∀ a ∈ A, dA ≤ (B.filter (R a)).card)
    (hdegB : ∀ b ∈ B, dB ≤ (A.filter (fun a ↦ R a b)).card) :
    ∃ e : {a // a ∈ A} ≃ {b // b ∈ B}, ∀ a, R a.1 (e a).1 := by
  classical
  let nbr : {a // a ∈ A} → Finset {b // b ∈ B} := fun a ↦
    Finset.univ.filter (fun b : {b // b ∈ B} ↦ R a.1 b.1)
  have hhall : ∀ S : Finset {a // a ∈ A}, S.card ≤ (S.biUnion nbr).card := by
    intro S
    by_cases hS0 : S = ∅
    · simp [hS0]
    · by_cases hS_le : S.card ≤ dA
      · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        have hnbr_a0 : dA ≤ (nbr a₀).card := by
          have heq : (nbr a₀).card = (B.filter (R a₀.1)).card := by
            refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
            · exact Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩
            · have ⟨hbB, hR⟩ := Finset.mem_filter.mp hb
              exact ⟨⟨b, hbB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩
          rw [heq]; exact hdegA a₀.1 a₀.2
        exact le_trans hS_le (le_trans hnbr_a0 (Finset.card_le_card (Finset.subset_biUnion_of_mem nbr ha₀)))
      · -- `S.card > dA`, so every `b ∈ B` has a neighbor in `S`, giving `S.biUnion nbr = univ`.
        have hallB : S.biUnion nbr = Finset.univ := by
          ext b
          simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, nbr, Finset.mem_filter, true_and]
          by_contra hnone
          push_neg at hnone
          let SA : Finset α := S.image Subtype.val
          have hSA_sub : SA ⊆ A := fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
          have hSA_card : SA.card = S.card :=
            Finset.card_image_of_injective S Subtype.val_injective
          have hdisj : Disjoint SA (A.filter (fun a ↦ R a b.1)) := by
            rw [Finset.disjoint_left]
            intro x hxSA hxF
            rcases Finset.mem_image.mp hxSA with ⟨a, haS, rfl⟩
            exact hnone a haS (Finset.mem_filter.mp hxF).2
          have hunion_sub : SA ∪ A.filter (fun a ↦ R a b.1) ⊆ A :=
            Finset.union_subset hSA_sub (Finset.filter_subset _ _)
          have hle := Finset.card_le_card hunion_sub
          rw [Finset.card_union_of_disjoint hdisj, hSA_card] at hle
          have hdb := hdegB b.1 b.2
          omega
        rw [hallB, Finset.card_univ, Fintype.card_coe, ← hcard]
        have hle := Finset.card_le_univ S
        rwa [Fintype.card_coe] at hle
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp only [Fintype.card_coe, hcard]⟩
  exact ⟨Equiv.ofBijective f hbij, fun a ↦ (Finset.mem_filter.mp (hf_mem a)).2⟩

private lemma card_filter_le_of_inj_pos {k t : ℕ} {f : Fin k → ℕ}
    (hinj : Function.Injective f) (hpos : ∀ x, 1 ≤ f x) :
    (Finset.univ.filter (fun x : Fin k ↦ f x ≤ t)).card ≤ t := by
  let S := Finset.univ.filter (fun x : Fin k ↦ f x ≤ t)
  have himg : S.image f ⊆ Finset.Icc 1 t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hpos x, (Finset.mem_filter.mp hx).2⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (Finset.Icc 1 t).card := Finset.card_le_card himg
    _ = t := by simp

private lemma card_filter_gt_of_inj_le {k t : ℕ} {f : Fin k → ℕ}
    (hinj : Function.Injective f) (hle : ∀ x, f x ≤ k) (ht : t ≤ k) :
    (Finset.univ.filter (fun x : Fin k ↦ t < f x)).card ≤ k - t := by
  let S := Finset.univ.filter (fun x : Fin k ↦ t < f x)
  have himg : S.image f ⊆ Finset.Icc (t + 1) k := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2, hle x⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (Finset.Icc (t + 1) k).card := Finset.card_le_card himg
    _ = k - t := by rw [Nat.card_Icc]; omega

/-- Unified attached-gadget strict matching lemma (Unpopular-Vertex + Hall):
for any `g ≥ 1`, `2 * L ≤ k`, and `6 * g * g + 10 * g + 3 ≤ k`, given strict rank functions on an
attached `K_{k, k}` gadget whose root has `L` extra pendant leaves (so root degree `k + L + 1`),
there exist an unmatched `b* : Fin k` and a bijection `e : {a // a.val ≠ 0} ≃ {b // b ≠ b*}`
leaving zero `(k - g)`-blocking pairs inside the gadget. -/
private theorem attached_strict_gap_matching {k g L : ℕ}
    (hg : 1 ≤ g) (hL : 2 * L ≤ k) (hk : 6 * g * g + 10 * g + 3 ≤ k)
    (r0 : Fin k → ℕ) (rA : Fin k → Fin k → ℕ) (rB : Fin k → Fin k → ℕ)
    (hr0_inj : Function.Injective r0) (hr0_pos : ∀ b, 1 ≤ r0 b)
    (hrA_inj : ∀ a : Fin k, a.val ≠ 0 → Function.Injective (rA a))
    (hrA_pos : ∀ a : Fin k, a.val ≠ 0 → ∀ b, 1 ≤ rA a b)
    (hrA_le : ∀ a : Fin k, a.val ≠ 0 → ∀ b, rA a b ≤ k)
    (hrB_inj : ∀ b : Fin k, Function.Injective (rB b))
    (hrB_pos : ∀ b a, 1 ≤ rB b a)
    (hrB_le : ∀ b a, rB b a ≤ k) :
    ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
      k ≤ r0 bstar ∧
      (∀ b : {b : Fin k // b ≠ bstar}, r0 b.1 ≤ L + g + 1 → rB b.1 (e.symm b).1 ≤ k - g) ∧
      (∀ a : {a : Fin k // a.val ≠ 0}, rB bstar a.1 ≤ g + 1 → rA a.1 (e a).1 ≤ k - g) ∧
      (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
        ¬(rA a.1 b.1 + (k - g) ≤ rA a.1 (e a).1 ∧
          rB b.1 a.1 + (k - g) ≤ rB b.1 (e.symm b).1)) := by
  classical
  have hk_pos : 0 < k := by omega
  haveI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let k' : ℕ := k - g
  -- Step 1: Pick `bstar` maximizing `r0 b`; since `r0` is injective and ≥ 1, `r0 bstar ≥ k`.
  obtain ⟨bstar, _, hbstar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) r0
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  have hr0_bstar : k ≤ r0 bstar := by
    have himg : (Finset.univ : Finset (Fin k)).image r0 ⊆ Finset.Icc 1 (r0 bstar) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hr0_pos b, hbstar_max b (Finset.mem_univ b)⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hr0_inj, Finset.card_univ, Fintype.card_fin] at hc
    simpa using hc
  let a0 : Fin k := ⟨0, hk_pos⟩
  let A' : Finset (Fin k) := Finset.univ.erase a0
  let B' : Finset (Fin k) := Finset.univ.erase bstar
  have hA'_card : A'.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
  have hB'_card : B'.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ bstar), Finset.card_univ, Fintype.card_fin]
  have hmem_A' : ∀ a : Fin k, a ∈ A' ↔ a.val ≠ 0 := fun a ↦ by
    simp only [A', Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h0 h ↦ h0 (congrArg Fin.val h)⟩
  have hmem_B' : ∀ b : Fin k, b ∈ B' ↔ b ≠ bstar := fun b ↦ by
    simp [B']
  -- Step 2: Define `B_hot`, `A_hot`, and `A_unpop`, with double-counting bound `|A_unpop| ≤ 4g - 1`.
  let B_hot : Finset (Fin k) := B'.filter (fun b ↦ r0 b ≤ L + g + 1)
  let A_hot : Finset (Fin k) := A'.filter (fun a ↦ rB bstar a ≤ g + 1)
  have hB_hot_card : B_hot.card ≤ L + g + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      (card_filter_le_of_inj_pos hr0_inj hr0_pos)
  have hA_hot_card : A_hot.card ≤ g + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      (card_filter_le_of_inj_pos (hrB_inj bstar) (hrB_pos bstar))
  let badB : Fin k → Finset (Fin k) := fun a ↦ B'.filter (fun b ↦ k' < rB b a)
  let A_unpop : Finset (Fin k) := A'.filter (fun a ↦ k - 1 < 4 * (badB a).card)
  have hA_unpop_card : A_unpop.card ≤ 4 * g - 1 := by
    have hsum_eq : ∑ a ∈ A', (badB a).card = ∑ b ∈ B', (A'.filter (fun a ↦ k' < rB b a)).card := by
      simp_rw [badB, Finset.card_filter]
      exact Finset.sum_comm
    have hsum_le : ∑ a ∈ A', (badB a).card ≤ (k - 1) * g := by
      rw [hsum_eq]
      calc ∑ b ∈ B', (A'.filter (fun a ↦ k' < rB b a)).card
          ≤ ∑ _b ∈ B', g := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have hsub : A'.filter (fun a ↦ k' < rB b a) ⊆ Finset.univ.filter (fun a ↦ k' < rB b a) :=
              Finset.filter_subset_filter _ (Finset.subset_univ _)
            have hle := card_filter_gt_of_inj_le (hrB_inj b) (hrB_le b) (by omega : k' ≤ k)
            have : k - k' = g := by omega
            exact le_trans (Finset.card_le_card hsub) (this ▸ hle)
        _ = (k - 1) * g := by rw [Finset.sum_const, smul_eq_mul, hB'_card]
    have hlow : A_unpop.card * k ≤ 4 * ∑ a ∈ A_unpop, (badB a).card := by
      rw [Finset.mul_sum]
      calc A_unpop.card * k = ∑ _a ∈ A_unpop, k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ A_unpop, 4 * (badB a).card := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have hlt := (Finset.mem_filter.mp ha).2; omega
    have hmono : ∑ a ∈ A_unpop, (badB a).card ≤ ∑ a ∈ A', (badB a).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hmul : A_unpop.card * k ≤ 4 * ((k - 1) * g) := by omega
    have hstrict : A_unpop.card * k < (4 * g) * k := by
      have : 4 * ((k - 1) * g) + 4 * g = (4 * g) * k := by
        have h1 : (k - 1) + 1 = k := by omega
        calc 4 * ((k - 1) * g) + 4 * g = (4 * g) * ((k - 1) + 1) := by ring
          _ = (4 * g) * k := by rw [h1]
      omega
    have hlt_u : A_unpop.card < 4 * g := Nat.lt_of_mul_lt_mul_right hstrict
    omega
  -- Step 3: Greedily match `A_unpop` into `B' \ B_hot` with `rA a b ≤ k'`.
  let avail : Fin k → Finset (Fin k) := fun a ↦ (B' \ B_hot).filter (fun b ↦ rA a b ≤ k')
  have havail_card : ∀ a ∈ A_unpop, A_unpop.card ≤ (avail a).card := by
    intro a ha
    have ha0 : a.val ≠ 0 := (hmem_A' a).mp (Finset.mem_filter.mp ha).1
    have hbadA : ((B' \ B_hot).filter (fun b ↦ k' < rA a b)).card ≤ g := by
      have hsub : (B' \ B_hot).filter (fun b ↦ k' < rA a b) ⊆ Finset.univ.filter (fun b ↦ k' < rA a b) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle := card_filter_gt_of_inj_le (hrA_inj a ha0) (hrA_le a ha0) (by omega : k' ≤ k)
      have : k - k' = g := by omega
      exact le_trans (Finset.card_le_card hsub) (this ▸ hle)
    have hpart : (avail a).card + ((B' \ B_hot).filter (fun b ↦ k' < rA a b)).card = (B' \ B_hot).card := by
      have hfilt : (B' \ B_hot).filter (fun b ↦ k' < rA a b) =
          (B' \ B_hot).filter (fun b ↦ ¬(rA a b ≤ k')) := by
        congr 1; ext b; exact not_le.symm
      rw [hfilt]
      exact Finset.filter_card_add_filter_neg_card_eq_card _
    have hsdiff : (B' \ B_hot).card = B'.card - B_hot.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hgg : g ≤ g * g := Nat.le_mul_self g
    have h6gg : 6 * g ≤ 6 * g * g := by
      calc 6 * g ≤ 6 * (g * g) := Nat.mul_le_mul_left 6 hgg
        _ = 6 * g * g := by ring
    omega
  obtain ⟨f_unpop, hf_mem, hf_inj⟩ := exists_greedy_inj_on_finset A_unpop avail havail_card
  -- Step 4: Residual sets `A_rem`, `B_rem`, and `A_danger`, then Hall's Marriage Theorem on safe graph `R`.
  let B_used : Finset (Fin k) := A_unpop.image f_unpop
  have hB_used_sub : B_used ⊆ B' := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf_mem a ha)).1).1
  have hB_used_card : B_used.card = A_unpop.card := Finset.card_image_of_injOn hf_inj
  let A_rem : Finset (Fin k) := A' \ A_unpop
  let B_rem : Finset (Fin k) := B' \ B_used
  have hA_rem_card : A_rem.card = (k - 1) - A_unpop.card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hA'_card]
  have hB_rem_card : B_rem.card = (k - 1) - A_unpop.card := by
    rw [Finset.card_sdiff_of_subset hB_used_sub, hB'_card, hB_used_card]
  have hrem_eq : A_rem.card = B_rem.card := by rw [hA_rem_card, hB_rem_card]
  let A_danger : Finset (Fin k) :=
    A_rem.filter (fun a ↦ a ∈ A_hot ∨ ∃ b ∈ B_used, rB b a ≤ g)
  have hA_danger_card : A_danger.card ≤ 4 * g * g + 1 := by
    have hsub : A_danger ⊆ A_hot ∪ B_used.biUnion (fun b ↦ Finset.univ.filter (fun a ↦ rB b a ≤ g)) := by
      intro a ha
      rcases (Finset.mem_filter.mp ha).2 with hh | ⟨b, hb, hle⟩
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)
    have hbiu : (B_used.biUnion (fun b ↦ Finset.univ.filter (fun a ↦ rB b a ≤ g))).card ≤ B_used.card * g :=
      calc _ ≤ ∑ b ∈ B_used, (Finset.univ.filter (fun a ↦ rB b a ≤ g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B_used, g := Finset.sum_le_sum fun b _ ↦ card_filter_le_of_inj_pos (hrB_inj b) (hrB_pos b)
        _ = B_used.card * g := by rw [Finset.sum_const, smul_eq_mul]
    have hunion := Finset.card_union_le A_hot (B_used.biUnion (fun b ↦ Finset.univ.filter (fun a ↦ rB b a ≤ g)))
    have hle_tot := le_trans (Finset.card_le_card hsub) hunion
    have hprod : B_used.card * g ≤ (4 * g - 1) * g := by
      rw [hB_used_card]; exact Nat.mul_le_mul_right g hA_unpop_card
    have hident : g + 1 + (4 * g - 1) * g = 4 * g * g + 1 := by
      have : (4 * g - 1) * g + g = 4 * g * g := by
        calc (4 * g - 1) * g + g = ((4 * g - 1) + 1) * g := by ring
          _ = 4 * g * g := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * g)]
      omega
    omega
  let R : Fin k → Fin k → Prop := fun a b ↦ rB b a ≤ k' ∧ (a ∈ A_danger → rA a b ≤ k')
  let dA : ℕ := A_rem.card - ((k - 1) / 4 + g)
  let dB : ℕ := A_rem.card - (4 * g * g + g + 1)
  have hsum_deg : A_rem.card ≤ dA + dB := by
    have h1 : 4 * ((k - 1) / 4) ≤ k - 1 := Nat.mul_div_le (k - 1) 4
    have hq_rel : 3 * (6 * g * g) = 18 * (g * g) ∧ 4 * (4 * g * g) = 16 * (g * g) := by constructor <;> ring
    have h46 : 4 * (4 * g * g) ≤ 3 * (6 * g * g) := by omega
    have h3k : 3 * (6 * g * g) + 30 * g + 9 ≤ 3 * k := by omega
    omega
  have hdegA : ∀ a ∈ A_rem, dA ≤ (B_rem.filter (R a)).card := by
    intro a ha
    have haA' : a ∈ A' := (Finset.mem_sdiff.mp ha).1
    have ha0 : a.val ≠ 0 := (hmem_A' a).mp haA'
    have ha_pop : 4 * (badB a).card ≤ k - 1 := by
      have hnot : a ∉ A_unpop := (Finset.mem_sdiff.mp ha).2
      have : ¬(k - 1 < 4 * (badB a).card) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨haA', h⟩)
      omega
    have hbad1 : (B_rem.filter (fun b ↦ k' < rB b a)).card ≤ (k - 1) / 4 := by
      have hsub : B_rem.filter (fun b ↦ k' < rB b a) ⊆ badB a :=
        Finset.filter_subset_filter _ Finset.sdiff_subset
      have h1 := Finset.card_le_card hsub; omega
    have hbad2 : (B_rem.filter (fun b ↦ k' < rA a b)).card ≤ g := by
      have hsub : B_rem.filter (fun b ↦ k' < rA a b) ⊆ Finset.univ.filter (fun b ↦ k' < rA a b) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle := card_filter_gt_of_inj_le (hrA_inj a ha0) (hrA_le a ha0) (by omega : k' ≤ k)
      have : k - k' = g := by omega
      exact le_trans (Finset.card_le_card hsub) (this ▸ hle)
    have hnotR : B_rem.filter (fun b ↦ ¬R a b) ⊆
        B_rem.filter (fun b ↦ k' < rB b a) ∪ B_rem.filter (fun b ↦ k' < rA a b) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_mem, hnR⟩
      by_cases h1 : rB b a ≤ k'
      · have h2 : k' < rA a b := by by_contra hle; exact hnR ⟨h1, fun _ ↦ not_lt.mp hle⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb_mem, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb_mem, not_le.mp h1⟩)
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := B_rem) (p := R a)
    have hnot_le := le_trans (Finset.card_le_card hnotR) (Finset.card_union_le _ _)
    omega
  have hdegB : ∀ b ∈ B_rem, dB ≤ (A_rem.filter (fun a ↦ R a b)).card := by
    intro b _
    have hbad1 : (A_rem.filter (fun a ↦ k' < rB b a)).card ≤ g := by
      have hsub : A_rem.filter (fun a ↦ k' < rB b a) ⊆ Finset.univ.filter (fun a ↦ k' < rB b a) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle := card_filter_gt_of_inj_le (hrB_inj b) (hrB_le b) (by omega : k' ≤ k)
      have : k - k' = g := by omega
      exact le_trans (Finset.card_le_card hsub) (this ▸ hle)
    have hnotR : A_rem.filter (fun a ↦ ¬R a b) ⊆ A_rem.filter (fun a ↦ k' < rB b a) ∪ A_danger := by
      intro a ha
      have ⟨ha_mem, hnR⟩ := Finset.mem_filter.mp ha
      by_cases h1 : rB b a ≤ k'
      · refine Finset.mem_union_right _ ?_
        by_contra hnd; exact hnR ⟨h1, fun hd ↦ False.elim (hnd hd)⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha_mem, not_le.mp h1⟩)
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := A_rem) (p := fun a ↦ R a b)
    have hnot_le := le_trans (Finset.card_le_card hnotR) (Finset.card_union_le _ _)
    omega
  obtain ⟨e_rem, he_rem⟩ := exists_bij_of_min_deg_sum A_rem B_rem R hrem_eq dA dB hsum_deg hdegA hdegB
  -- Step 5: Combine `f_unpop` on `A_unpop` and `e_rem` on `A_rem` into a bijection `e : A' ≃ B'`.
  let fwd : {a : Fin k // a.val ≠ 0} → {b : Fin k // b ≠ bstar} := fun a ↦
    if h : a.1 ∈ A_unpop then
      ⟨f_unpop a.1, (hmem_B' _).mp (hB_used_sub (Finset.mem_image.mpr ⟨a.1, h, rfl⟩))⟩
    else
      have hrem : a.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, h⟩
      ⟨(e_rem ⟨a.1, hrem⟩).1, (hmem_B' _).mp (Finset.mem_sdiff.mp (e_rem ⟨a.1, hrem⟩).2).1⟩
  have hfwd_inj : Function.Injective fwd := by
    intro a₁ a₂ heq
    have hval : (fwd a₁).1 = (fwd a₂).1 := congrArg Subtype.val heq
    by_cases h1 : a₁.1 ∈ A_unpop <;> by_cases h2 : a₂.1 ∈ A_unpop
    · simp only [fwd, dif_pos h1, dif_pos h2] at hval
      exact Subtype.ext (hf_inj h1 h2 hval)
    · exfalso
      have hr2 : a₂.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a₂.1).mpr a₂.2, h2⟩
      simp only [fwd, dif_pos h1, dif_neg h2] at hval
      have hnot := (Finset.mem_sdiff.mp (e_rem ⟨a₂.1, hr2⟩).2).2
      exact hnot (hval ▸ Finset.mem_image.mpr ⟨a₁.1, h1, rfl⟩)
    · exfalso
      have hr1 : a₁.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a₁.1).mpr a₁.2, h1⟩
      simp only [fwd, dif_neg h1, dif_pos h2] at hval
      have hnot := (Finset.mem_sdiff.mp (e_rem ⟨a₁.1, hr1⟩).2).2
      exact hnot (hval.symm ▸ Finset.mem_image.mpr ⟨a₂.1, h2, rfl⟩)
    · have hr1 : a₁.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a₁.1).mpr a₁.2, h1⟩
      have hr2 : a₂.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a₂.1).mpr a₂.2, h2⟩
      simp only [fwd, dif_neg h1, dif_neg h2] at hval
      have heq_rem : e_rem ⟨a₁.1, hr1⟩ = e_rem ⟨a₂.1, hr2⟩ := Subtype.ext hval
      have hinj : (⟨a₁.1, hr1⟩ : {a // a ∈ A_rem}) = ⟨a₂.1, hr2⟩ := e_rem.injective heq_rem
      exact Subtype.ext (congrArg (Subtype.val : {a // a ∈ A_rem} → Fin k) hinj)
  have hfwd_bij : Function.Bijective fwd := by
    refine (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, ?_⟩
    have hcA : Fintype.card {a : Fin k // a.val ≠ 0} = A'.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (hmem_A' x.1).mpr x.2⟩,
        fun x ↦ ⟨x.1, (hmem_A' x.1).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcB : Fintype.card {b : Fin k // b ≠ bstar} = B'.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (hmem_B' x.1).mpr x.2⟩,
        fun x ↦ ⟨x.1, (hmem_B' x.1).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcA, hcB, hA'_card, hB'_card]
  let e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar} := Equiv.ofBijective fwd hfwd_bij
  -- Properties of `e`:
  have he_unpop : ∀ a : {a : Fin k // a.val ≠ 0}, a.1 ∈ A_unpop →
      (e a).1 = f_unpop a.1 ∧ (e a).1 ∈ B_used ∧ L + g + 1 < r0 (e a).1 ∧ rA a.1 (e a).1 ≤ k' := by
    intro a ha
    have heq : (e a).1 = f_unpop a.1 := by simp [e, fwd, dif_pos ha]
    have hmem := hf_mem a.1 ha
    have ⟨hsdiff, hrA_le'⟩ := Finset.mem_filter.mp hmem
    have ⟨hbB', hnot_hot⟩ := Finset.mem_sdiff.mp hsdiff
    have hr0_gt : L + g + 1 < r0 (f_unpop a.1) := by
      by_contra hle; exact hnot_hot (Finset.mem_filter.mpr ⟨hbB', not_lt.mp hle⟩)
    exact ⟨heq, heq ▸ Finset.mem_image.mpr ⟨a.1, ha, rfl⟩, heq ▸ hr0_gt, heq ▸ hrA_le'⟩
  have he_rem_prop : ∀ a : {a : Fin k // a.val ≠ 0}, a.1 ∉ A_unpop →
      (e a).1 ∈ B_rem ∧ rB (e a).1 a.1 ≤ k' ∧ (a.1 ∈ A_danger → rA a.1 (e a).1 ≤ k') := by
    intro a hna
    have hrem : a.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hna⟩
    have heq : (e a).1 = (e_rem ⟨a.1, hrem⟩).1 := by simp [e, fwd, dif_neg hna]
    have hR := he_rem ⟨a.1, hrem⟩
    exact ⟨heq ▸ (e_rem ⟨a.1, hrem⟩).2, heq ▸ hR.1, fun hd ↦ heq ▸ hR.2 hd⟩
  -- Step 6: Verify all 4 postconditions!
  refine ⟨bstar, e, hr0_bstar, ?_, ?_, ?_⟩
  · intro b hr0_le
    let a := e.symm b
    have hea : (e a).1 = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
    by_cases ha : a.1 ∈ A_unpop
    · have hgt := (he_unpop a ha).2.2.1; rw [hea] at hgt; omega
    · have hle := (he_rem_prop a ha).2.1; rwa [hea] at hle
  · intro a hrb_le
    by_cases ha : a.1 ∈ A_unpop
    · exact (he_unpop a ha).2.2.2
    · have hrem : a.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, ha⟩
      have hhot : a.1 ∈ A_hot := Finset.mem_filter.mpr ⟨(hmem_A' a.1).mpr a.2, hrb_le⟩
      have hdang : a.1 ∈ A_danger := Finset.mem_filter.mpr ⟨hrem, Or.inl hhot⟩
      exact (he_rem_prop a ha).2.2 hdang
  · intro a b ⟨ha_gain, hb_gain⟩
    have ha_gt : k' < rA a.1 (e a).1 := by have := hrA_pos a.1 a.2 b.1; omega
    have ha_not_unpop : a.1 ∉ A_unpop := fun hu ↦ by have := (he_unpop a hu).2.2.2; omega
    let a_b := e.symm b
    have he_ab : (e a_b).1 = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
    have hb_gt : k' < rB b.1 a_b.1 := by
      have := hrB_pos b.1 a.1; dsimp only [a_b] at *; omega
    have hab_unpop : a_b.1 ∈ A_unpop := by
      by_contra hna
      have hle := (he_rem_prop a_b hna).2.1; rw [he_ab] at hle; omega
    have hb_used : b.1 ∈ B_used := he_ab ▸ (he_unpop a_b hab_unpop).2.1
    have hrb_le_g : rB b.1 a.1 ≤ g := by
      have := hrB_le b.1 a_b.1; dsimp only [a_b] at *; omega
    have hrem_a : a.1 ∈ A_rem := Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, ha_not_unpop⟩
    have hdang : a.1 ∈ A_danger := Finset.mem_filter.mpr ⟨hrem_a, Or.inr ⟨b.1, hb_used, hrb_le_g⟩⟩
    have hle_a := (he_rem_prop a ha_not_unpop).2.2 hdang
    omega

/-- **Theorem T1.14(a) (Unbounded strict gap on `compSepGraph k`):**
For every `g ≥ 1` and `k ≥ 6 * g * g + 10 * g + 3`, every strict preference profile on
`compSepGraph k` admits a `(k - g)`-stable matching. -/
theorem graphBound_compSepGraph_strict_gap {k g : ℕ}
    (hg : 1 ≤ g) (hk : 6 * g * g + 10 * g + 3 ≤ k) :
    Roommates.GraphBound (compSepGraph k) (k - g) := by
  classical
  have h6g : 6 * g ≤ 6 * g * g := by
    have hgg : g ≤ g * g := Nat.le_mul_self g
    calc 6 * g ≤ 6 * (g * g) := Nat.mul_le_mul_left 6 hgg
      _ = 6 * g * g := by ring
  have hk_pos : 0 < k := by omega
  have h2k2_pos : 0 < 2 * k - 2 := by omega
  let z : Fin k := ⟨0, hk_pos⟩
  let k' : ℕ := k - g
  intro p
  -- Step 1: Each core vertex `i` chooses its best gadget root `bestRoot i`, getting rank `≤ 3 ≤ k'`.
  have hbest_ex : ∀ i : Fin 3, ∃ t : Fin (2 * k - 2),
      p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) ≤ 3 := by
    intro i
    obtain ⟨t, _, ht_min⟩ := Finset.exists_min_image Finset.univ
      (fun t : Fin (2 * k - 2) ↦ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)))
      ⟨⟨0, h2k2_pos⟩, Finset.mem_univ _⟩
    refine ⟨t, ?_⟩
    by_contra hgt
    push_neg at hgt
    have hlow : ∀ s : Fin (2 * k - 2), 4 ≤ p.rank (Sum.inl i) (Sum.inr (i, s, Sum.inl z)) :=
      fun s ↦ by have := ht_min s (Finset.mem_univ s); omega
    let f : Fin (2 * k - 2) → ℕ := fun s ↦ p.rank (Sum.inl i) (Sum.inr (i, s, Sum.inl z))
    have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦ by
      have h1 := p.rank_inj _ _ _
        (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, s₁, Sum.inl z)) from ⟨rfl, rfl⟩)
        (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, s₂, Sum.inl z)) from ⟨rfl, rfl⟩) heq
      cases h1; rfl
    have himg : (Finset.univ : Finset (Fin (2 * k - 2))).image f ⊆ Finset.Icc 4 (2 * k) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      have hle := p.rank_le _ _ (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, s, Sum.inl z)) from ⟨rfl, rfl⟩)
      rw [compSepGraph_degree_core (by omega) i] at hle
      exact Finset.mem_Icc.mpr ⟨hlow s, hle⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hc
    omega
  choose bestRoot hbestRoot_le using hbest_ex
  -- Step 2: Apply `attached_strict_gap_matching` (`L = 0`) to each attached gadget `(i, bestRoot i)`.
  have hatt_ex : ∀ i : Fin 3,
      let t := bestRoot i
      ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
        k ≤ p.rank (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr bstar)) ∧
        (∀ b : {b : Fin k // b ≠ bstar},
          p.rank (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b.1)) ≤ 0 + g + 1 →
          p.rank (Sum.inr (i, t, Sum.inr b.1)) (Sum.inr (i, t, Sum.inl (e.symm b).1)) ≤ k') ∧
        (∀ a : {a : Fin k // a.val ≠ 0},
          p.rank (Sum.inr (i, t, Sum.inr bstar)) (Sum.inr (i, t, Sum.inl a.1)) ≤ g + 1 →
          p.rank (Sum.inr (i, t, Sum.inl a.1)) (Sum.inr (i, t, Sum.inr (e a).1)) ≤ k') ∧
        (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
          ¬(p.rank (Sum.inr (i, t, Sum.inl a.1)) (Sum.inr (i, t, Sum.inr b.1)) + k' ≤
              p.rank (Sum.inr (i, t, Sum.inl a.1)) (Sum.inr (i, t, Sum.inr (e a).1)) ∧
            p.rank (Sum.inr (i, t, Sum.inr b.1)) (Sum.inr (i, t, Sum.inl a.1)) + k' ≤
              p.rank (Sum.inr (i, t, Sum.inr b.1)) (Sum.inr (i, t, Sum.inl (e.symm b).1)))) := by
    intro i t
    refine attached_strict_gap_matching (L := 0) hg (by omega) hk
      (fun b ↦ p.rank (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b)))
      (fun a b ↦ p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)))
      (fun b a ↦ p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)))
      (fun b₁ b₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b₁)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b₂)) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun b ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun a _ b₁ b₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b₁)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b₂)) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun a _ b ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun a ha0 b ↦ by
        have hle := p.rank_le _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) from ⟨rfl, rfl⟩)
        rw [compSepGraph_degree_gadA, if_neg ha0] at hle; exact hle)
      (fun b a₁ a₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a₁)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a₂)) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun b a ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b a ↦ by
        have hle := p.rank_le _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) from ⟨rfl, rfl⟩)
        rwa [compSepGraph_degree_gadB] at hle)
  choose bstar eAtt hbstar_ge hcondB hcondA hcondAB using hatt_ex
  -- Step 3: Unattached gadgets get a 1-stable matching on `K_{k, k}` via T1.7.
  let bipK : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y ↦ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
      symm := by intro x y h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      loopless := by rintro (a | b) h <;> simp at h }
  have hunatt_ex : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ μg : Matching (Fin k ⊕ Fin k),
        Roommates.IsAcceptable bipK μg ∧
        ∀ (a b : Fin k), μg.val (Sum.inl a) ≠ Sum.inr b →
          ¬(p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) <
              p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, μg.val (Sum.inl a))) ∧
            p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) <
              p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, μg.val (Sum.inr b)))) := by
    intro i t
    let q : TieProfile bipK := ⟨fun x y ↦ p.rank (Sum.inr (i, t, x)) (Sum.inr (i, t, y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .dense (G := bipK) (fun x ↦ x.isLeft)
      (by rintro (a | b) (c | d) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2 ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .dense μg).mp hμg
    refine ⟨μg, hweak.1, fun a b hne ⟨ha_lt, hb_lt⟩ ↦ hweak.2 (Sum.inl a) (Sum.inr b) (Or.inl ⟨rfl, rfl⟩) hne
      ⟨by rcases hweak.1 (Sum.inl a) with hf | h; exact Or.inl hf; exact Or.inr ⟨h, ha_lt⟩,
       by rcases hweak.1 (Sum.inr b) with hf | h; exact Or.inl hf; exact Or.inr ⟨h, hb_lt⟩⟩⟩
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_ex
  -- Step 4: Assemble global matching `μ` and verify `k'`-stability.
  let f : CompSepV k → CompSepV k
    | Sum.inl i => Sum.inr (i, bestRoot i, Sum.inl z)
    | Sum.inr (i, t, x) =>
      if t = bestRoot i then
        match x with
        | Sum.inl a =>
          if ha0 : a.val = 0 then Sum.inl i else Sum.inr (i, t, Sum.inr (eAtt i ⟨a, ha0⟩).1)
        | Sum.inr b =>
          if hbb : b = bstar i then Sum.inr (i, t, Sum.inr b)
          else Sum.inr (i, t, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)
      else Sum.inr (i, t, (μUnatt i t).val x)
  have hinv : Function.Involutive f := by
    intro u; rcases u with i | ⟨i, t, a | b⟩
    · simp [f, z]
    · by_cases ht : t = bestRoot i
      · subst ht; by_cases ha0 : a.val = 0
        · have haz : a = z := Fin.ext ha0
          have h1 : f (Sum.inr (i, bestRoot i, Sum.inl a)) = Sum.inl i := by
            simp only [f, if_pos rfl, dif_pos ha0]
          rw [h1]; simp only [f, haz]
        · have hne := (eAtt i ⟨a, ha0⟩).2
          simp only [f, if_pos rfl, dif_neg ha0, dif_neg hne]
          have hv : ((eAtt i).symm ⟨(eAtt i ⟨a, ha0⟩).1, hne⟩).1 = a :=
            congrArg Subtype.val ((eAtt i).symm_apply_apply ⟨a, ha0⟩)
          rw [hv]
      · simp only [f, if_neg ht]; rw [(μUnatt i t).2]
    · by_cases ht : t = bestRoot i
      · subst ht; by_cases hbb : b = bstar i
        · simp [f, hbb]
        · have hne := ((eAtt i).symm ⟨b, hbb⟩).2
          simp only [f, if_pos rfl, dif_neg hbb, dif_neg hne]
          have hv : (eAtt i ⟨((eAtt i).symm ⟨b, hbb⟩).1, hne⟩).1 = b :=
            congrArg Subtype.val ((eAtt i).apply_symm_apply ⟨b, hbb⟩)
          rw [hv]
      · simp only [f, if_neg ht]; rw [(μUnatt i t).2]
  let μ : Matching (CompSepV k) := ⟨hinv.toPerm f, hinv⟩
  have hμ_eq : ∀ v, μ.val v = f v := fun _ ↦ rfl
  have hacc : Roommates.IsAcceptable (compSepGraph k) μ := by
    intro u; rw [hμ_eq]; rcases u with i | ⟨i, t, a | b⟩
    · right; exact ⟨rfl, rfl⟩
    · by_cases ht : t = bestRoot i
      · by_cases ha0 : a.val = 0
        · right; simp only [f, if_pos ht, dif_pos ha0]; exact ⟨rfl, ha0⟩
        · right; simp only [f, if_pos ht, dif_neg ha0]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg ht]
        rcases hμUnatt_acc i t (Sum.inl a) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inl a) with
          | inl _ => rw [h2] at h; simp [bipK] at h
          | inr _ => exact ⟨rfl, rfl⟩
    · by_cases ht : t = bestRoot i
      · by_cases hbb : b = bstar i
        · left; simp only [f, if_pos ht, dif_pos hbb]
        · right; simp only [f, if_pos ht, dif_neg hbb]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg ht]
        rcases hμUnatt_acc i t (Sum.inr b) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inr b) with
          | inl _ => exact ⟨rfl, rfl⟩
          | inr _ => rw [h2] at h; simp [bipK] at h
  have hcore_shield : ∀ (i : Fin 3) (v : CompSepV k), (compSepGraph k).Adj (Sum.inl i) v →
      ¬(p.rank (Sum.inl i) v + k' ≤ p.rank (Sum.inl i) (μ.val (Sum.inl i))) := fun i v hadj hgain ↦ by
    have h1 := p.rank_pos _ _ hadj
    have h2 : p.rank (Sum.inl i) (μ.val (Sum.inl i)) ≤ 3 := hbestRoot_le i
    omega
  have hgad_no_blk : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a b : Fin k),
      μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) →
      ¬(p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) + k' ≤
          p.rank (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) ∧
        p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) + k' ≤
          p.rank (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b)))) := by
    intro i t a b hne ⟨ha_imp, hb_imp⟩
    by_cases ht : t = bestRoot i
    · subst ht
      by_cases ha0 : a.val = 0
      · have haz : a = z := Fin.ext ha0; subst haz
        have hμz : μ.val (Sum.inr (i, bestRoot i, Sum.inl z)) = Sum.inl i := by
          rw [hμ_eq]; simp [f, z]
        have hrz_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ≤ k + 1 := by
          have := p.rank_le _ _ (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) from ⟨rfl, rfl⟩)
          rw [compSepGraph_degree_gadA, if_pos rfl] at this; exact this
        rw [hμz] at ha_imp
        by_cases hbb : b = bstar i
        · subst hbb
          have hge := hbstar_ge i
          omega
        · have hr0_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr b)) ≤ 0 + g + 1 := by
            omega
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
              Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
            rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg hbb]
          have hle := hcondB i ⟨b, hbb⟩ hr0_le
          dsimp only at hle
          have hpos := p.rank_pos _ _ (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inr b))
            (Sum.inr (i, bestRoot i, Sum.inl z)) from ⟨rfl, rfl⟩)
          rw [hμb] at hb_imp; omega
      · have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl a)) =
            Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1) := by
          rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg ha0]
        by_cases hbb : b = bstar i
        · subst hbb
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) =
              Sum.inr (i, bestRoot i, Sum.inr (bstar i)) := by
            rw [hμ_eq]; simp [f]
          rw [hμb, p.rank_self, compSepGraph_degree_gadB] at hb_imp
          have hle := hcondA i ⟨a, ha0⟩ (by dsimp only; omega)
          dsimp only at hle
          have hpos := p.rank_pos _ _ (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl a))
            (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) from ⟨rfl, rfl⟩)
          rw [hμa] at ha_imp; omega
        · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
              Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
            rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg hbb]
          rw [hμa] at ha_imp; rw [hμb] at hb_imp
          exact hcondAB i ⟨a, ha0⟩ ⟨b, hbb⟩ ⟨ha_imp, hb_imp⟩
    · have hμa : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inl a)) := by
        rw [hμ_eq]; simp only [f, if_neg ht]
      have hμb : μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inr b)) := by
        rw [hμ_eq]; simp only [f, if_neg ht]
      rw [hμa] at ha_imp hne; rw [hμb] at hb_imp
      have hne' : (μUnatt i t).val (Sum.inl a) ≠ Sum.inr b := fun h ↦ hne (by rw [h])
      exact hμUnatt_stab i t a b hne' ⟨by omega, by omega⟩
  refine ⟨μ, hacc, fun u v ⟨hadj, hne, hu_imp, hv_imp⟩ ↦ ?_⟩
  rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
  · exact hcore_shield i (Sum.inl j) hadj hu_imp
  · exact hcore_shield i (Sum.inr (j, s, Sum.inl c)) hadj hu_imp
  · exact False.elim hadj
  · exact hcore_shield j (Sum.inr (i, t, Sum.inl a)) hadj.symm hv_imp
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩; exact hgad_no_blk i t a d hne ⟨hu_imp, hv_imp⟩
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩
    exact hgad_no_blk i t c b (fun h ↦ hne (by rw [← h, μ.2])) ⟨hv_imp, hu_imp⟩
  · exact False.elim hadj

/-- **Theorem T1.14(b) (Unbounded gap `K_ties^comp - K_strict`):**
For every `g ≥ 1` and `k ≥ 6 * g * g + 10 * g + 3`,
`graphThreshold (compSepGraph k) + (g + 1) ≤ tiesGraphThreshold .comp (compSepGraph k)`. -/
theorem tiesGraphThreshold_compSepGraph_gap_unbounded {k g : ℕ}
    (hg : 1 ≤ g) (hk : 6 * g * g + 10 * g + 3 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + (g + 1) ≤
    tiesGraphThreshold .comp (compSepGraph k) := by
  have hgg : g ≤ g * g := Nat.le_mul_self g
  have h6 : 6 * g ≤ 6 * g * g := by
    calc 6 * g ≤ 6 * (g * g) := Nat.mul_le_mul_left 6 hgg
      _ = 6 * g * g := by ring
  have h1 : Roommates.graphThreshold (compSepGraph k) ≤ k - g :=
    Roommates.graphThreshold_le (by omega) (graphBound_compSepGraph_strict_gap hg hk)
  have h2 : tiesGraphThreshold .comp (compSepGraph k) = k + 1 :=
    tiesGraphThreshold_compSepGraph_comp (by omega : 2 ≤ k)
  omega

/-- **Corollary T1.14(c) (`comp - strict` is arbitrarily large):** -/
theorem forall_exists_tiesGraphThreshold_comp_gap (G_gap : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Roommates.graphThreshold G + G_gap ≤ tiesGraphThreshold .comp G := by
  let g := max G_gap 1
  let k := 6 * g * g + 10 * g + 3
  refine ⟨CompSepV k, inferInstance, compSepGraph k, inferInstance, ?_⟩
  have h := tiesGraphThreshold_compSepGraph_gap_unbounded (g := g) (k := k) (le_max_right _ _) le_rfl
  omega

/-! ### Theorem T1.15: Unbounded gap `K_ties^midRank - K_strict` (`midSepLeafGraph k`)

We attach `L = k / 2` pendant leaves to the root of every `K_{k, k}` gadget in `compSepGraph k`.
Every vertex has degree `≤ 2k`. For all `k ≥ 2`, `tiesGraphThreshold .midRank (midSepLeafGraph k) = k + 1`;
for all `g ≥ 1` and `k ≥ 6g^2 + 10g + 3`, `attached_strict_gap_matching` with `L = k / 2` yields
`GraphBound (midSepLeafGraph k) (k - g)`, giving `K_ties^midRank - K_strict ≥ g + 1`. -/

/-- Vertex type of `midSepLeafGraph k`: core `Fin 3` plus `3 * (2k - 2)` gadgets `(K_{k,k} + k/2 leaves)`. -/
abbrev MidSepLeafV (k : ℕ) :=
  Fin 3 ⊕ (Fin 3 × Fin (2 * k - 2) × ((Fin k ⊕ Fin k) ⊕ Fin (k / 2)))

/-- `midSepLeafGraph k`: core `K_3`, each core vertex `i` attached to `2k - 2` copies of `K_{k,k}`
whose root `a = 0` also carries `k / 2` private degree-1 pendant leaves. -/
def midSepLeafGraph (k : ℕ) : SimpleGraph (MidSepLeafV k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (j, _, Sum.inl (Sum.inl a)) => i = j ∧ a.val = 0
    | Sum.inr (j, _, Sum.inl (Sum.inl a)), Sum.inl i => i = j ∧ a.val = 0
    | Sum.inr (i, t, Sum.inl (Sum.inl _)), Sum.inr (j, s, Sum.inl (Sum.inr _)) => i = j ∧ t = s
    | Sum.inr (i, t, Sum.inl (Sum.inr _)), Sum.inr (j, s, Sum.inl (Sum.inl _)) => i = j ∧ t = s
    | Sum.inr (i, t, Sum.inl (Sum.inl a)), Sum.inr (j, s, Sum.inr _) => i = j ∧ t = s ∧ a.val = 0
    | Sum.inr (i, t, Sum.inr _), Sum.inr (j, s, Sum.inl (Sum.inl a)) => i = j ∧ t = s ∧ a.val = 0
    | _, _ => False
  symm u v h := by
    rcases u with i | ⟨i, t, (a | b) | l⟩ <;> rcases v with j | ⟨j, s, (c | d) | l'⟩
    · exact h.symm
    · exact h
    · exact False.elim h
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
    · exact False.elim h
    · exact False.elim h
  loopless u := by
    rcases u with i | ⟨i, t, (a | b) | l⟩
    · exact fun h ↦ h rfl
    · exact id
    · exact id
    · exact id

instance (k : ℕ) : DecidableRel (midSepLeafGraph k).Adj := fun u v ↦ by
  rcases u with i | ⟨i, t, (a | b) | l⟩ <;> rcases v with j | ⟨j, s, (c | d) | l'⟩
  · change Decidable (i ≠ j); infer_instance
  · change Decidable (i = j ∧ c.val = 0); infer_instance
  · exact isFalse id
  · exact isFalse id
  · change Decidable (j = i ∧ a.val = 0); infer_instance
  · exact isFalse id
  · change Decidable (i = j ∧ t = s); infer_instance
  · change Decidable (i = j ∧ t = s ∧ a.val = 0); infer_instance
  · exact isFalse id
  · change Decidable (i = j ∧ t = s); infer_instance
  · exact isFalse id
  · exact isFalse id
  · exact isFalse id
  · change Decidable (i = j ∧ t = s ∧ c.val = 0); infer_instance
  · exact isFalse id
  · exact isFalse id

private lemma midSepLeafV_card (k : ℕ) :
    Fintype.card (MidSepLeafV k) = 3 + 3 * (2 * k - 2) * (k + k + k / 2) := by
  simp [MidSepLeafV, Fintype.card_sum, Fintype.card_prod, Nat.mul_assoc]

private lemma midSepLeafGraph_degree_core {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) :
    (midSepLeafGraph k).degree (Sum.inl i) = 2 * k := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  rw [SimpleGraph.degree]
  let S1 : Finset (MidSepLeafV k) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (MidSepLeafV k) := Finset.univ.map
    ⟨fun t : Fin (2 * k - 2) ↦ Sum.inr (i, t, Sum.inl (Sum.inl z)), fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hset : (midSepLeafGraph k).neighborFinset (Sum.inl i) = S1 ∪ S2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2, Finset.mem_map,
      Finset.mem_erase, Finset.mem_univ, Function.Embedding.coeFn_mk]
    rcases v with j | ⟨j, t, (a | b) | l⟩
    · simp only [midSepLeafGraph, true_and, and_true, reduceCtorEq, exists_false, or_false]
      exact ⟨fun h ↦ ⟨j, h.symm, rfl⟩, fun ⟨j', hj', h⟩ ↦ by cases h; exact hj'.symm⟩
    · simp only [midSepLeafGraph, reduceCtorEq, and_false, exists_false, false_or, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t, by subst h1; have : z = a := Fin.ext h2.symm; rw [this]⟩,
        fun ⟨t', h⟩ ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    · simp [midSepLeafGraph]
    · simp [midSepLeafGraph]
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Finset.card_fin]; omega

private lemma midSepLeafGraph_degree_gadA {k : ℕ} (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin k) :
    (midSepLeafGraph k).degree (Sum.inr (i, t, Sum.inl (Sum.inl a))) =
      if a.val = 0 then k + k / 2 + 1 else k := by
  classical
  rw [SimpleGraph.degree]
  let SB : Finset (MidSepLeafV k) := Finset.univ.map
    ⟨fun b : Fin k ↦ Sum.inr (i, t, Sum.inl (Sum.inr b)), fun _ _ h ↦ by cases h; rfl⟩
  by_cases ha0 : a.val = 0
  · rw [if_pos ha0]
    let SL : Finset (MidSepLeafV k) := Finset.univ.map
      ⟨fun l : Fin (k / 2) ↦ Sum.inr (i, t, Sum.inr l), fun _ _ h ↦ by cases h; rfl⟩
    have hdisj : Disjoint SB SL := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
    have hnot : Sum.inl i ∉ SB ∪ SL := by simp [SB, SL]
    have hset : (midSepLeafGraph k).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl a))) =
        insert (Sum.inl i) (SB ∪ SL) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_union, SB, SL,
        Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rcases v with j | ⟨j, s, (c | b) | l⟩
      · simp [midSepLeafGraph, ha0]
      · simp [midSepLeafGraph]
      · simp only [midSepLeafGraph, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨b, rfl⟩
        · rintro (⟨b', h⟩ | ⟨_, h⟩) <;> cases h; exact ⟨rfl, rfl⟩
      · simp only [midSepLeafGraph, ha0, and_true, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨l, rfl⟩
        · rintro (⟨_, h⟩ | ⟨l', h⟩) <;> cases h; exact ⟨rfl, rfl⟩
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, Finset.card_fin, Finset.card_fin]
  · rw [if_neg ha0]
    have hset : (midSepLeafGraph k).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl a))) = SB := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, SB, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      rcases v with j | ⟨j, s, (c | b) | l⟩
      · simp [midSepLeafGraph, ha0]
      · simp [midSepLeafGraph]
      · simp only [midSepLeafGraph]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨b, by rw [h1, h2]⟩, fun ⟨b', h⟩ ↦ by cases h; exact ⟨rfl, rfl⟩⟩
      · simp [midSepLeafGraph, ha0]
    rw [hset, Finset.card_map, Finset.card_fin]

private lemma midSepLeafGraph_degree_gadB {k : ℕ} (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin k) :
    (midSepLeafGraph k).degree (Sum.inr (i, t, Sum.inl (Sum.inr b))) = k := by
  classical
  rw [SimpleGraph.degree]
  let SA : Finset (MidSepLeafV k) := Finset.univ.map
    ⟨fun a : Fin k ↦ Sum.inr (i, t, Sum.inl (Sum.inl a)), fun _ _ h ↦ by cases h; rfl⟩
  have hset : (midSepLeafGraph k).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inr b))) = SA := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SA, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rcases v with j | ⟨j, s, (a | d) | l⟩
    · simp [midSepLeafGraph]
    · simp only [midSepLeafGraph]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨a, by rw [h1, h2]⟩, fun ⟨a', h⟩ ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    · simp [midSepLeafGraph]
    · simp [midSepLeafGraph]
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma midSepLeafGraph_degree_leaf {k : ℕ} (hk : 1 ≤ k) (i : Fin 3)
    (t : Fin (2 * k - 2)) (l : Fin (k / 2)) :
    (midSepLeafGraph k).degree (Sum.inr (i, t, Sum.inr l)) = 1 := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  rw [SimpleGraph.degree]
  have hset : (midSepLeafGraph k).neighborFinset (Sum.inr (i, t, Sum.inr l)) =
      {Sum.inr (i, t, Sum.inl (Sum.inl z))} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases v with j | ⟨j, s, (a | b) | l'⟩
    · simp [midSepLeafGraph]
    · simp only [midSepLeafGraph, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, Fin.ext h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, congrArg Fin.val h3⟩⟩
    · simp [midSepLeafGraph]
    · simp [midSepLeafGraph]
  rw [hset, Finset.card_singleton]

private lemma midSepLeafGraph_degree_le {k : ℕ} (hk : 2 ≤ k) (v : MidSepLeafV k) :
    (midSepLeafGraph k).degree v ≤ 2 * k := by
  rcases v with i | ⟨i, t, (a | b) | l⟩
  · rw [midSepLeafGraph_degree_core hk]
  · rw [midSepLeafGraph_degree_gadA]; split_ifs <;> omega
  · rw [midSepLeafGraph_degree_gadB]; omega
  · rw [midSepLeafGraph_degree_leaf (by omega)]; omega

/-- Explicit witness profile on `midSepLeafGraph k` (`k ≥ 2`) proving
`¬ TieGraphBound .midRank (midSepLeafGraph k) k`. -/
private def midSepLeafProfile (k : ℕ) : TieProfile (midSepLeafGraph k) where
  tier u v := match u, v with
    | Sum.inl i, Sum.inl j => if j.val = (i.val + 1) % 3 then 0 else 2
    | Sum.inl _, Sum.inr (_, t, _) => if t.val < k - 1 then 1 else 3
    | Sum.inr (_, _, Sum.inl (Sum.inl a)), Sum.inl _ => if a.val = 0 then 2 else 0
    | Sum.inr (_, _, Sum.inl (Sum.inl _)), Sum.inr (_, _, Sum.inl (Sum.inr _)) => 0
    | Sum.inr (_, _, Sum.inl (Sum.inl _)), Sum.inr (_, _, Sum.inr _) => 1
    | Sum.inr (_, _, Sum.inl (Sum.inr _)), Sum.inr (_, _, Sum.inl (Sum.inl a)) =>
      if a.val = 0 then 0 else 1
    | _, _ => 0

private lemma midSepLeafProfile_core_ranks {k : ℕ} (hk : 2 ≤ k) (i : Fin 3) :
    let p := midSepLeafProfile k
    let j1 : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    p.rankComp (Sum.inl i) (Sum.inl j1) = 1 ∧
    p.rankMax (Sum.inl i) (Sum.inl j1) = 1 ∧
    p.rankComp (Sum.inl i) (Sum.inl j2) = k + 1 ∧
    p.rankMax (Sum.inl i) (Sum.inl j2) = k + 1 := by
  classical
  intro p j1 j2
  let G := midSepLeafGraph k
  let z : Fin k := ⟨0, by omega⟩
  have hj1_ne : i ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hj2_ne : i ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j2] at this; omega
  have hadj1 : G.Adj (Sum.inl i) (Sum.inl j1) := hj1_ne
  have hadj2 : G.Adj (Sum.inl i) (Sum.inl j2) := hj2_ne
  have ht1 : p.tier (Sum.inl i) (Sum.inl j1) = 0 := by simp [p, midSepLeafProfile, j1]
  have ht2 : p.tier (Sum.inl i) (Sum.inl j2) = 2 := by
    have : j2.val ≠ (i.val + 1) % 3 := by dsimp [j2]; omega
    simp [p, midSepLeafProfile, this]
  have hset0 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w ≤ 0) = {Sum.inl j1} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, t, (a | b) | l⟩
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, Sum.inl.injEq]
      constructor
      · rintro ⟨_, hle⟩
        by_cases h1 : j.val = (i.val + 1) % 3
        · exact Fin.ext h1
        · rw [if_neg h1] at hle; omega
      · rintro rfl; exact ⟨hj1_ne, by simp [j1]⟩
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, reduceCtorEq, iff_false, not_and]
      intro _; split_ifs <;> omega
    · simp [G, midSepLeafGraph]
    · simp [G, midSepLeafGraph]
  let Slt : Finset (MidSepLeafV k) :=
    insert (Sum.inl j1) ((Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).map
      ⟨fun t ↦ Sum.inr (i, t, Sum.inl (Sum.inl z)), fun _ _ h ↦ by cases h; rfl⟩)
  have hsetLt2 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w < 2) = Slt := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Slt, Finset.mem_insert,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, t, (a | b) | l⟩
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, Sum.inl.injEq, reduceCtorEq,
        and_false, exists_false, or_false]
      constructor
      · rintro ⟨_, hlt⟩
        by_cases h1 : j.val = (i.val + 1) % 3
        · exact Fin.ext h1
        · rw [if_neg h1] at hlt; omega
      · rintro rfl; exact ⟨hj1_ne, by simp [j1]⟩
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, reduceCtorEq, false_or]
      constructor
      · rintro ⟨⟨rfl, ha0⟩, hlt⟩
        by_cases ht : t.val < k - 1
        · exact ⟨t, ht, by have : z = a := Fin.ext ha0.symm; rw [this]⟩
        · rw [if_neg ht] at hlt; omega
      · rintro ⟨t', ht', h⟩; cases h; exact ⟨⟨rfl, rfl⟩, by simp [ht']⟩
    · simp [G, midSepLeafGraph]
    · simp [G, midSepLeafGraph]
  have hsetLe2 : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w ≤ 2) =
      insert (Sum.inl j2) Slt := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, ← hsetLt2,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hle⟩
      by_cases hlt : p.tier (Sum.inl i) w < 2
      · exact Or.inr ⟨hadj, hlt⟩
      · left
        have heq : p.tier (Sum.inl i) w = 2 := by omega
        rcases w with j | ⟨j, t, (a | b) | l⟩
        · simp only [p, midSepLeafProfile] at heq
          by_cases h1 : j.val = (i.val + 1) % 3
          · rw [if_pos h1] at heq; omega
          · have hi := i.isLt; have hj := j.isLt
            have hne' : i.val ≠ j.val := fun h ↦ hadj (Fin.ext h)
            exact congrArg Sum.inl (Fin.ext (by dsimp [j2]; omega))
        · simp only [p, midSepLeafProfile] at heq; split_ifs at heq <;> omega
        · exact False.elim hadj
        · exact False.elim hadj
    · rintro (rfl | ⟨hadj, hlt⟩)
      · exact ⟨hadj2, by omega⟩
      · exact ⟨hadj, by omega⟩
  have hcard_t : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card = k - 1 := by
    have : (Finset.univ.filter (fun t : Fin (2 * k - 2) ↦ t.val < k - 1)).card = (Finset.range (k - 1)).card :=
      Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [this, Finset.card_range]
  have hcard_Slt : Slt.card = k := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard_t]; omega
  have hj2_not : Sum.inl j2 ∉ Slt := by
    simp only [Slt, Finset.mem_insert, Finset.mem_map, reduceCtorEq, and_false, exists_false,
      or_false, Sum.inl.injEq]
    intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj1, ht1]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj1, ht1, hset0, Finset.card_singleton]
  · unfold TieProfile.rankComp; rw [if_pos hadj2, ht2, hsetLt2, hcard_Slt]; omega
  · unfold TieProfile.rankMax; rw [if_pos hadj2, ht2, hsetLe2, Finset.card_insert_of_notMem hj2_not, hcard_Slt]

private lemma midSepLeafProfile_root_ranks {k : ℕ} (hk : 2 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin k) :
    let p := midSepLeafProfile k
    let z : Fin k := ⟨0, by omega⟩
    let r : MidSepLeafV k := Sum.inr (i, t, Sum.inl (Sum.inl z))
    p.rankComp r (Sum.inr (i, t, Sum.inl (Sum.inr b))) = 1 ∧
    p.rankMax r (Sum.inr (i, t, Sum.inl (Sum.inr b))) = k ∧
    p.rankComp r (Sum.inl i) = k + k / 2 + 1 ∧
    p.rankMax r (Sum.inl i) = k + k / 2 + 1 := by
  classical
  intro p z r
  let G := midSepLeafGraph k
  have hadj_b : G.Adj r (Sum.inr (i, t, Sum.inl (Sum.inr b))) := ⟨rfl, rfl⟩
  have hadj_i : G.Adj r (Sum.inl i) := ⟨rfl, rfl⟩
  have htb : p.tier r (Sum.inr (i, t, Sum.inl (Sum.inr b))) = 0 := rfl
  have hti : p.tier r (Sum.inl i) = 2 := by simp [p, midSepLeafProfile, r, z]
  let SB : Finset (MidSepLeafV k) := Finset.univ.map
    ⟨fun b' : Fin k ↦ Sum.inr (i, t, Sum.inl (Sum.inr b')), fun _ _ h ↦ by cases h; rfl⟩
  let SL : Finset (MidSepLeafV k) := Finset.univ.map
    ⟨fun l : Fin (k / 2) ↦ Sum.inr (i, t, Sum.inr l), fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint SB SL := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hset0 : (G.neighborFinset r).filter (fun w ↦ p.tier r w ≤ 0) = SB := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SB, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, s, (c | d) | l⟩
    · simp [G, midSepLeafGraph, p, midSepLeafProfile, r, z]
    · simp [G, midSepLeafGraph, r]
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, r, le_refl, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨d, by rw [h1, h2]⟩, fun ⟨d', h⟩ ↦ by cases h; exact ⟨rfl, rfl⟩⟩
    · simp [G, midSepLeafGraph, p, midSepLeafProfile, r]
  have hsetLt2 : (G.neighborFinset r).filter (fun w ↦ p.tier r w < 2) = SB ∪ SL := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_union, SB, SL,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, s, (c | d) | l⟩
    · simp [G, midSepLeafGraph, p, midSepLeafProfile, r, z]
    · simp [G, midSepLeafGraph, r]
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, r]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, _⟩; exact Or.inl ⟨d, rfl⟩
      · rintro (⟨d', h⟩ | ⟨_, h⟩) <;> cases h; exact ⟨⟨rfl, rfl⟩, by omega⟩
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, r, z]
      constructor
      · rintro ⟨⟨rfl, rfl, _⟩, _⟩; exact Or.inr ⟨l, rfl⟩
      · rintro (⟨_, h⟩ | ⟨l', h⟩) <;> cases h; exact ⟨⟨rfl, rfl, trivial⟩, by omega⟩
  have hsetLe2 : (G.neighborFinset r).filter (fun w ↦ p.tier r w ≤ 2) = G.neighborFinset r := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro _; rcases w with j | ⟨j, s, (c | d) | l⟩ <;> simp [p, midSepLeafProfile, r, z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj_b, htb]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj_b, htb, hset0, Finset.card_map, Finset.card_fin]
  · unfold TieProfile.rankComp
    rw [if_pos hadj_i, hti, hsetLt2, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, Finset.card_fin, Finset.card_fin]; omega
  · unfold TieProfile.rankMax
    rw [if_pos hadj_i, hti, hsetLe2, SimpleGraph.card_neighborFinset_eq_degree,
      midSepLeafGraph_degree_gadA, if_pos rfl]

private lemma midSepLeafProfile_gadB_ranks {k : ℕ} (hk : 2 ≤ k)
    (i : Fin 3) (t : Fin (2 * k - 2)) (b : Fin k) :
    let p := midSepLeafProfile k
    let z : Fin k := ⟨0, by omega⟩
    let u : MidSepLeafV k := Sum.inr (i, t, Sum.inl (Sum.inr b))
    let r : MidSepLeafV k := Sum.inr (i, t, Sum.inl (Sum.inl z))
    p.rankComp u r = 1 ∧ p.rankMax u r = 1 := by
  classical
  intro p z u r
  let G := midSepLeafGraph k
  have hadj : G.Adj u r := ⟨rfl, rfl⟩
  have htr : p.tier u r = 0 := by simp [p, midSepLeafProfile, u, r, z]
  have hset0 : (G.neighborFinset u).filter (fun w ↦ p.tier u w ≤ 0) = {r} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (c | d) | l⟩
    · simp [G, midSepLeafGraph, u]
    · simp only [G, midSepLeafGraph, p, midSepLeafProfile, u, r, Sum.inr.injEq, Prod.mk.injEq,
        Sum.inl.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, hif⟩
        by_cases hc : c.val = 0
        · exact ⟨rfl, rfl, Fin.ext hc⟩
        · rw [if_neg hc] at hif; omega
      · rintro ⟨rfl, rfl, rfl⟩; simp [z]
    · simp [G, midSepLeafGraph, u, r]
    · simp [G, midSepLeafGraph, u, r]
  refine ⟨?_, ?_⟩
  · unfold TieProfile.rankComp; rw [if_pos hadj, htr]; simp
  · unfold TieProfile.rankMax; rw [if_pos hadj, htr, hset0, Finset.card_singleton]

private lemma not_tieGraphBound_midSepLeafGraph_midRank {k : ℕ} (hk : 2 ≤ k) :
    ¬ TieGraphBound .midRank (midSepLeafGraph k) k := by
  classical
  intro hbound
  let G := midSepLeafGraph k
  let p := midSepLeafProfile k
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨μ, hμ_valid, hμ_nb⟩ := hbound p
  have hcore_not_gad : ∀ i : Fin 3, ∀ t : Fin (2 * k - 2),
      μ.val (Sum.inl i) ≠ Sum.inr (i, t, Sum.inl (Sum.inl z)) := by
    intro i t hmatch
    let r : MidSepLeafV k := Sum.inr (i, t, Sum.inl (Sum.inl z))
    have hμr : μ.val r = Sum.inl i := by
      have := congrArg μ.val hmatch; rw [μ.property] at this; exact this.symm
    have hex_b : ∃ b : Fin k, μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))) =
        Sum.inr (i, t, Sum.inl (Sum.inr b)) := by
      by_contra hall; push_neg at hall
      have hex_a : ∀ b : Fin k, ∃ a : {a : Fin k // a ≠ z},
          μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))) = Sum.inr (i, t, Sum.inl (Sum.inl a.1)) := by
        intro b
        have hadj := (hμ_valid _).resolve_left (hall b)
        generalize hw : μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))) = w at hadj ⊢
        rcases w with _ | ⟨j, s, (a | _) | _⟩ <;> try exact False.elim hadj
        have h12 : i = j ∧ t = s := hadj
        refine ⟨⟨a, fun haz ↦ ?_⟩, by rw [← h12.1, ← h12.2]⟩
        have hwr : μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))) = r := by
          rw [hw, ← h12.1, ← h12.2, haz]
        have hμw := congrArg μ.val hwr
        rw [μ.property, hμr] at hμw
        exact Sum.noConfusion hμw.symm
      let g : Fin k → {a : Fin k // a ≠ z} := fun b ↦ (hex_a b).choose
      have hginj : Function.Injective g := by
        intro b1 b2 hgb
        have h1 := (hex_a b1).choose_spec
        have h2 := (hex_a b2).choose_spec
        have heq_w : μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b1))) =
            μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b2))) := by
          rw [h1, h2]; change Sum.inr (i, t, Sum.inl (Sum.inl (g b1).1)) = _; rw [hgb]
        have := congrArg μ.val heq_w; rw [μ.property, μ.property] at this
        cases this; rfl
      have hle := Fintype.card_le_of_injective g hginj
      have hcard_sub : Fintype.card {a : Fin k // a ≠ z} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin,
          show Fintype.card {a : Fin k // a = z} = 1 from Fintype.card_unique]
      rw [Fintype.card_fin, hcard_sub] at hle; omega
    obtain ⟨b, hμb⟩ := hex_b
    let u : MidSepLeafV k := Sum.inr (i, t, Sum.inl (Sum.inr b))
    obtain ⟨hrr1, hrr2, hrr3, hrr4⟩ := midSepLeafProfile_root_ranks hk i t b
    obtain ⟨hbr1, hbr2⟩ := midSepLeafProfile_gadB_ranks hk i t b
    have hru : p.rankMid2 r u = k + 1 := by
      unfold TieProfile.rankMid2; dsimp only [p, r, u, z] at hrr1 hrr2 ⊢; rw [hrr1, hrr2]; omega
    have hri : p.rankMid2 r (Sum.inl i) = 2 * k + 2 * (k / 2) + 2 := by
      unfold TieProfile.rankMid2; dsimp only [p, r, z] at hrr3 hrr4 ⊢; rw [hrr3, hrr4]; omega
    have hur : p.rankMid2 u r = 2 := by
      unfold TieProfile.rankMid2; dsimp only [p, r, u, z] at hbr1 hbr2 ⊢; rw [hbr1, hbr2]
    have huu : p.rankMid2 u u = 2 * (k + 1) := by
      unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
      dsimp only [u]; simp only [SimpleGraph.irrefl, ↓reduceIte, midSepLeafGraph_degree_gadB]; omega
    exact hμ_nb r u ⟨⟨rfl, rfl⟩,
      by rw [hμr]; exact Sum.noConfusion,
      by rw [hμr]; change p.rankMid2 r u + 2 * k ≤ p.rankMid2 r (Sum.inl i); omega,
      by rw [hμb]; change p.rankMid2 u r + 2 * k ≤ p.rankMid2 u u; omega⟩
  have hcore_stay : ∀ i : Fin 3, ∃ j : Fin 3, μ.val (Sum.inl i) = Sum.inl j := by
    intro i
    by_cases hfix : μ.val (Sum.inl i) = Sum.inl i
    · exact ⟨i, hfix⟩
    · have hadj := (hμ_valid _).resolve_left hfix
      generalize hw : μ.val (Sum.inl i) = w at hadj hfix ⊢
      rcases w with j | ⟨j, t, (a | b) | l⟩
      · exact ⟨j, rfl⟩
      · have h12 : i = j ∧ a.val = 0 := hadj
        have hEq : (Sum.inr (j, t, Sum.inl (Sum.inl a)) : MidSepLeafV k) =
            Sum.inr (i, t, Sum.inl (Sum.inl z)) := by
          have haz : a = z := Fin.ext h12.2
          rw [← h12.1, haz]
        exact False.elim (hcore_not_gad i t (hw.trans hEq))
      · exact False.elim hadj
      · exact False.elim hadj
  have hself : ∀ x : Fin 3, p.rankMid2 (Sum.inl x) (Sum.inl x) = 4 * k + 2 := by
    intro x; unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
    simp only [SimpleGraph.irrefl, ↓reduceIte, midSepLeafGraph_degree_core hk]; omega
  have hcheck : ∀ i j1 j2 : Fin 3,
      j1.val = (i.val + 1) % 3 → j2.val = (i.val + 2) % 3 →
      μ.val (Sum.inl i) = Sum.inl j2 → μ.val (Sum.inl j1) = Sum.inl j1 → False := by
    intro i j1 j2 hj1 hj2 hμi hμj1
    have hadj : G.Adj (Sum.inl i) (Sum.inl j1) := by
      intro h; have := congrArg Fin.val h; omega
    obtain ⟨hri1, hri2, hri3, hri4⟩ := midSepLeafProfile_core_ranks hk i
    obtain ⟨_, _, hrj3, hrj4⟩ := midSepLeafProfile_core_ranks hk j1
    have hj1_eq : (⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = j1 := Fin.ext hj1.symm
    have hj2_eq : (⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = j2 := Fin.ext hj2.symm
    have hi_eq : (⟨(j1.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i :=
      Fin.ext (by dsimp only; omega)
    have hj2_ne_j1 : j2 ≠ j1 := by intro h; have := congrArg Fin.val h; omega
    exact hμ_nb (Sum.inl i) (Sum.inl j1) ⟨hadj,
      by rw [hμi]; intro h; exact hj2_ne_j1 (Sum.inl.inj h),
      by rw [hμi]; change p.rankMid2 (Sum.inl i) (Sum.inl j1) + 2 * k ≤ p.rankMid2 (Sum.inl i) (Sum.inl j2)
         unfold TieProfile.rankMid2; rw [← hj1_eq, ← hj2_eq]; dsimp only [p] at hri1 hri2 hri3 hri4 ⊢
         rw [hri1, hri2, hri3, hri4]; omega,
      by rw [hμj1]; change p.rankMid2 (Sum.inl j1) (Sum.inl i) + 2 * k ≤ p.rankMid2 (Sum.inl j1) (Sum.inl j1)
         rw [hself]; unfold TieProfile.rankMid2; rw [← hi_eq]; dsimp only [p] at hrj3 hrj4 ⊢
         rw [hrj3, hrj4]; omega⟩
  have htwo_fixed : ∀ i j1 : Fin 3, j1.val = (i.val + 1) % 3 →
      μ.val (Sum.inl i) = Sum.inl i → μ.val (Sum.inl j1) = Sum.inl j1 → False := by
    intro i j1 hj1 hμi hμj1
    have hadj : G.Adj (Sum.inl i) (Sum.inl j1) := by
      intro h; have := congrArg Fin.val h; omega
    obtain ⟨hri1, hri2, _, _⟩ := midSepLeafProfile_core_ranks hk i
    obtain ⟨_, _, hrj3, hrj4⟩ := midSepLeafProfile_core_ranks hk j1
    have hj1_eq : (⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = j1 := Fin.ext hj1.symm
    have hi_eq : (⟨(j1.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i :=
      Fin.ext (by dsimp only; omega)
    exact hμ_nb (Sum.inl i) (Sum.inl j1) ⟨hadj,
      by rw [hμi]; intro h; exact hadj (Sum.inl.inj h),
      by rw [hμi]; change p.rankMid2 (Sum.inl i) (Sum.inl j1) + 2 * k ≤ p.rankMid2 (Sum.inl i) (Sum.inl i)
         rw [hself]; unfold TieProfile.rankMid2; rw [← hj1_eq]; dsimp only [p] at hri1 hri2 ⊢
         rw [hri1, hri2]; omega,
      by rw [hμj1]; change p.rankMid2 (Sum.inl j1) (Sum.inl i) + 2 * k ≤ p.rankMid2 (Sum.inl j1) (Sum.inl j1)
         rw [hself]; unfold TieProfile.rankMid2; rw [← hi_eq]; dsimp only [p] at hrj3 hrj4 ⊢
         rw [hrj3, hrj4]; omega⟩
  obtain ⟨c0, hc0⟩ := hcore_stay 0
  obtain ⟨c1, hc1⟩ := hcore_stay 1
  obtain ⟨c2, hc2⟩ := hcore_stay 2
  have hinv_fin : ∀ x y : Fin 3, μ.val (Sum.inl x) = Sum.inl y → μ.val (Sum.inl y) = Sum.inl x := by
    intro x y h; have := congrArg μ.val h; rw [μ.property] at this; exact this.symm
  have h0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
  rcases h0_cases with rfl | rfl | rfl
  · have h1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
    rcases h1_cases with rfl | rfl | rfl
    · have := hinv_fin 1 0 hc1; rw [hc0] at this; exact absurd (Sum.inl.inj this) (by decide)
    · exact htwo_fixed 0 1 rfl hc0 hc1
    · exact hcheck 2 0 1 rfl rfl (hinv_fin 1 2 hc1) hc0
  · have hμ1 : μ.val (Sum.inl 1) = Sum.inl 0 := hinv_fin 0 1 hc0
    have h2_cases : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by omega
    rcases h2_cases with rfl | rfl | rfl
    · have := hinv_fin 2 0 hc2; rw [hc0] at this; exact absurd (Sum.inl.inj this) (by decide)
    · have := hinv_fin 2 1 hc2; rw [hμ1] at this; exact absurd (Sum.inl.inj this) (by decide)
    · exact hcheck 1 2 0 rfl rfl hμ1 hc2
  · have hμ2 : μ.val (Sum.inl 2) = Sum.inl 0 := hinv_fin 0 2 hc0
    have h1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
    rcases h1_cases with rfl | rfl | rfl
    · have := hinv_fin 1 0 hc1; rw [hc0] at this; exact absurd (Sum.inl.inj this) (by decide)
    · exact hcheck 0 1 2 rfl rfl hc0 hc1
    · have := hinv_fin 1 2 hc1; rw [hμ2] at this; exact absurd (Sum.inl.inj this) (by decide)

/-- **Theorem T1.15(a):** For every `k ≥ 2`, `tiesGraphThreshold .midRank (midSepLeafGraph k) = k + 1`. -/
theorem tiesGraphThreshold_midSepLeafGraph_midRank {k : ℕ} (hk : 2 ≤ k) :
    tiesGraphThreshold .midRank (midSepLeafGraph k) = k + 1 := by
  apply le_antisymm
  · have h := tiesGraphThreshold_le_of_degree .midRank (midSepLeafGraph k) (midSepLeafGraph_degree_le hk)
    omega
  · by_contra hlt
    have hle : tiesGraphThreshold .midRank (midSepLeafGraph k) ≤ k := by omega
    exact not_tieGraphBound_midSepLeafGraph_midRank hk
      ((tiesGraphThreshold_spec .midRank (midSepLeafGraph k)).2.of_le hle)

/-- **Theorem T1.15(b) (Unbounded strict gap on `midSepLeafGraph k`):**
For every `g ≥ 1` and `k ≥ 6 * g * g + 10 * g + 3`, every strict preference profile on
`midSepLeafGraph k` admits a `(k - g)`-stable matching. -/
theorem graphBound_midSepLeafGraph_strict_gap {k g : ℕ}
    (hg : 1 ≤ g) (hk : 6 * g * g + 10 * g + 3 ≤ k) :
    Roommates.GraphBound (midSepLeafGraph k) (k - g) := by
  classical
  have h6g : 6 * g ≤ 6 * g * g := by
    calc 6 * g ≤ 6 * (g * g) := Nat.mul_le_mul_left 6 (Nat.le_mul_self g)
      _ = 6 * g * g := by ring
  have hk_pos : 0 < k := by omega
  have h2k2_pos : 0 < 2 * k - 2 := by omega
  let z : Fin k := ⟨0, hk_pos⟩
  let k' : ℕ := k - g
  intro p
  have hbest_ex : ∀ i : Fin 3, ∃ t : Fin (2 * k - 2),
      p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl (Sum.inl z))) ≤ 3 := by
    intro i
    obtain ⟨t, _, ht_min⟩ := Finset.exists_min_image Finset.univ
      (fun t : Fin (2 * k - 2) ↦ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl (Sum.inl z))))
      ⟨⟨0, h2k2_pos⟩, Finset.mem_univ _⟩
    refine ⟨t, ?_⟩
    by_contra hgt; push_neg at hgt
    let fn : Fin (2 * k - 2) → ℕ := fun s ↦ p.rank (Sum.inl i) (Sum.inr (i, s, Sum.inl (Sum.inl z)))
    have hfn_inj : Function.Injective fn := fun s₁ s₂ heq ↦ by
      have h1 := p.rank_inj _ _ _
        (show (midSepLeafGraph k).Adj (Sum.inl i) (Sum.inr (i, s₁, Sum.inl (Sum.inl z))) from ⟨rfl, rfl⟩)
        (show (midSepLeafGraph k).Adj (Sum.inl i) (Sum.inr (i, s₂, Sum.inl (Sum.inl z))) from ⟨rfl, rfl⟩) heq
      cases h1; rfl
    have himg : (Finset.univ : Finset (Fin (2 * k - 2))).image fn ⊆ Finset.Icc 4 (2 * k) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      have hle := p.rank_le _ _ (show (midSepLeafGraph k).Adj (Sum.inl i) (Sum.inr (i, s, Sum.inl (Sum.inl z))) from ⟨rfl, rfl⟩)
      rw [midSepLeafGraph_degree_core (by omega) i] at hle
      exact Finset.mem_Icc.mpr ⟨by dsimp only [fn]; have := ht_min s (Finset.mem_univ s); omega, hle⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at hc; omega
  choose bestRoot hbestRoot_le using hbest_ex
  have hatt_ex : ∀ i : Fin 3,
      let t := bestRoot i
      ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
        k ≤ p.rank (Sum.inr (i, t, Sum.inl (Sum.inl z))) (Sum.inr (i, t, Sum.inl (Sum.inr bstar))) ∧
        (∀ b : {b : Fin k // b ≠ bstar},
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inl z))) (Sum.inr (i, t, Sum.inl (Sum.inr b.1))) ≤ k / 2 + g + 1 →
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b.1))) (Sum.inr (i, t, Sum.inl (Sum.inl (e.symm b).1))) ≤ k') ∧
        (∀ a : {a : Fin k // a.val ≠ 0},
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inr bstar))) (Sum.inr (i, t, Sum.inl (Sum.inl a.1))) ≤ g + 1 →
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a.1))) (Sum.inr (i, t, Sum.inl (Sum.inr (e a).1))) ≤ k') ∧
        (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
          ¬(p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a.1))) (Sum.inr (i, t, Sum.inl (Sum.inr b.1))) + k' ≤
              p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a.1))) (Sum.inr (i, t, Sum.inl (Sum.inr (e a).1))) ∧
            p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b.1))) (Sum.inr (i, t, Sum.inl (Sum.inl a.1))) + k' ≤
              p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b.1))) (Sum.inr (i, t, Sum.inl (Sum.inl (e.symm b).1))))) := by
    intro i t
    refine attached_strict_gap_matching (L := k / 2) hg (Nat.mul_div_le k 2) hk
      (fun b ↦ p.rank (Sum.inr (i, t, Sum.inl (Sum.inl z))) (Sum.inr (i, t, Sum.inl (Sum.inr b))))
      (fun a b ↦ p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (Sum.inr b))))
      (fun b a ↦ p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (Sum.inl a))))
      (fun b₁ b₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inl z))) (Sum.inr (i, t, Sum.inl (Sum.inr b₁))) from ⟨rfl, rfl⟩)
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inl z))) (Sum.inr (i, t, Sum.inl (Sum.inr b₂))) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun _ ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun a _ b₁ b₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (Sum.inr b₁))) from ⟨rfl, rfl⟩)
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (Sum.inr b₂))) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun _ _ _ ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun a ha0 b ↦ by
        have hle := p.rank_le _ _ (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inl a)))
          (Sum.inr (i, t, Sum.inl (Sum.inr b))) from ⟨rfl, rfl⟩)
        rw [midSepLeafGraph_degree_gadA, if_neg ha0] at hle; exact hle)
      (fun b a₁ a₂ h ↦ by
        have := p.rank_inj _ _ _
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (Sum.inl a₁))) from ⟨rfl, rfl⟩)
          (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (Sum.inl a₂))) from ⟨rfl, rfl⟩) h
        cases this; rfl)
      (fun _ _ ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b a ↦ by
        have hle := p.rank_le _ _ (show (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inl (Sum.inr b)))
          (Sum.inr (i, t, Sum.inl (Sum.inl a))) from ⟨rfl, rfl⟩)
        rwa [midSepLeafGraph_degree_gadB] at hle)
  choose bstar eAtt hbstar_ge hcondB hcondA hcondAB using hatt_ex
  let bipK : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y ↦ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
      symm := by intro x y h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      loopless := by rintro (a | b) h <;> simp at h }
  have hunatt_ex : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ μg : Matching (Fin k ⊕ Fin k),
        Roommates.IsAcceptable bipK μg ∧
        ∀ (a b : Fin k), μg.val (Sum.inl a) ≠ Sum.inr b →
          ¬(p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (Sum.inr b))) <
              p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (μg.val (Sum.inl a)))) ∧
            p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (Sum.inl a))) <
              p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (μg.val (Sum.inr b))))) := by
    intro i t
    let q : TieProfile bipK := ⟨fun x y ↦ p.rank (Sum.inr (i, t, Sum.inl x)) (Sum.inr (i, t, Sum.inl y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .dense (G := bipK) (fun x ↦ x.isLeft)
      (by rintro (a | b) (c | d) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2 ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .dense μg).mp hμg
    refine ⟨μg, hweak.1, fun a b hne ⟨ha_lt, hb_lt⟩ ↦ hweak.2 (Sum.inl a) (Sum.inr b) (Or.inl ⟨rfl, rfl⟩) hne
      ⟨by rcases hweak.1 (Sum.inl a) with hf | h; exact Or.inl hf; exact Or.inr ⟨h, ha_lt⟩,
       by rcases hweak.1 (Sum.inr b) with hf | h; exact Or.inl hf; exact Or.inr ⟨h, hb_lt⟩⟩⟩
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_ex
  let f : MidSepLeafV k → MidSepLeafV k
    | Sum.inl i => Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z))
    | Sum.inr (i, t, Sum.inr l) => Sum.inr (i, t, Sum.inr l)
    | Sum.inr (i, t, Sum.inl x) =>
      if t = bestRoot i then
        match x with
        | Sum.inl a =>
          if ha0 : a.val = 0 then Sum.inl i else Sum.inr (i, t, Sum.inl (Sum.inr (eAtt i ⟨a, ha0⟩).1))
        | Sum.inr b =>
          if hbb : b = bstar i then Sum.inr (i, t, Sum.inl (Sum.inr b))
          else Sum.inr (i, t, Sum.inl (Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1))
      else Sum.inr (i, t, Sum.inl ((μUnatt i t).val x))
  have hinv : Function.Involutive f := by
    intro u; rcases u with i | ⟨i, t, (a | b) | l⟩
    · simp [f, z]
    · by_cases ht : t = bestRoot i
      · subst ht; by_cases ha0 : a.val = 0
        · have haz : a = z := Fin.ext ha0
          have h1 : f (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl a))) = Sum.inl i := by
            simp only [f, if_pos rfl, dif_pos ha0]
          rw [h1]; simp only [f, haz]
        · have hne := (eAtt i ⟨a, ha0⟩).2
          simp only [f, if_pos rfl, dif_neg ha0, dif_neg hne]
          have hv : ((eAtt i).symm ⟨(eAtt i ⟨a, ha0⟩).1, hne⟩).1 = a :=
            congrArg Subtype.val ((eAtt i).symm_apply_apply ⟨a, ha0⟩)
          rw [hv]
      · simp only [f, if_neg ht]; rw [(μUnatt i t).2]
    · by_cases ht : t = bestRoot i
      · subst ht; by_cases hbb : b = bstar i
        · simp [f, hbb]
        · have hne := ((eAtt i).symm ⟨b, hbb⟩).2
          simp only [f, if_pos rfl, dif_neg hbb, dif_neg hne]
          have hv : (eAtt i ⟨((eAtt i).symm ⟨b, hbb⟩).1, hne⟩).1 = b :=
            congrArg Subtype.val ((eAtt i).apply_symm_apply ⟨b, hbb⟩)
          rw [hv]
      · simp only [f, if_neg ht]; rw [(μUnatt i t).2]
    · rfl
  let μ : Matching (MidSepLeafV k) := ⟨hinv.toPerm f, hinv⟩
  have hμ_eq : ∀ v, μ.val v = f v := fun _ ↦ rfl
  have hacc : Roommates.IsAcceptable (midSepLeafGraph k) μ := by
    intro u; rw [hμ_eq]; rcases u with i | ⟨i, t, (a | b) | l⟩
    · right; exact ⟨rfl, rfl⟩
    · by_cases ht : t = bestRoot i
      · by_cases ha0 : a.val = 0
        · right; simp only [f, if_pos ht, dif_pos ha0]; exact ⟨rfl, ha0⟩
        · right; simp only [f, if_pos ht, dif_neg ha0]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg ht]
        rcases hμUnatt_acc i t (Sum.inl a) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inl a) with
          | inl _ => rw [h2] at h; simp [bipK] at h
          | inr _ => exact ⟨rfl, rfl⟩
    · by_cases ht : t = bestRoot i
      · by_cases hbb : b = bstar i
        · left; simp only [f, if_pos ht, dif_pos hbb]
        · right; simp only [f, if_pos ht, dif_neg hbb]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg ht]
        rcases hμUnatt_acc i t (Sum.inr b) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inr b) with
          | inl _ => exact ⟨rfl, rfl⟩
          | inr _ => rw [h2] at h; simp [bipK] at h
    · left; rfl
  have hcore_shield : ∀ (i : Fin 3) (v : MidSepLeafV k), (midSepLeafGraph k).Adj (Sum.inl i) v →
      ¬(p.rank (Sum.inl i) v + k' ≤ p.rank (Sum.inl i) (μ.val (Sum.inl i))) := fun i v hadj hgain ↦ by
    have h1 := p.rank_pos _ _ hadj
    have h2 : p.rank (Sum.inl i) (μ.val (Sum.inl i)) ≤ 3 := hbestRoot_le i; omega
  have hleaf_shield : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (l : Fin (k / 2)) (v : MidSepLeafV k),
      (midSepLeafGraph k).Adj (Sum.inr (i, t, Sum.inr l)) v →
      ¬(p.rank (Sum.inr (i, t, Sum.inr l)) v + k' ≤
        p.rank (Sum.inr (i, t, Sum.inr l)) (μ.val (Sum.inr (i, t, Sum.inr l)))) := fun i t l v hadj hgain ↦ by
    have h1 := p.rank_pos _ _ hadj
    have hμl : μ.val (Sum.inr (i, t, Sum.inr l)) = Sum.inr (i, t, Sum.inr l) := rfl
    rw [hμl, p.rank_self, midSepLeafGraph_degree_leaf (by omega)] at hgain; omega
  have hgad_no_blk : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a b : Fin k),
      μ.val (Sum.inr (i, t, Sum.inl (Sum.inl a))) ≠ Sum.inr (i, t, Sum.inl (Sum.inr b)) →
      ¬(p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a))) (Sum.inr (i, t, Sum.inl (Sum.inr b))) + k' ≤
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inl a))) (μ.val (Sum.inr (i, t, Sum.inl (Sum.inl a)))) ∧
        p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b))) (Sum.inr (i, t, Sum.inl (Sum.inl a))) + k' ≤
          p.rank (Sum.inr (i, t, Sum.inl (Sum.inr b))) (μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))))) := by
    intro i t a b hne ⟨ha_imp, hb_imp⟩
    by_cases ht : t = bestRoot i
    · subst ht
      by_cases ha0 : a.val = 0
      · have haz : a = z := Fin.ext ha0; subst haz
        have hμz : μ.val (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z))) = Sum.inl i := by
          rw [hμ_eq]; simp [f, z]
        have hrz_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z))) (Sum.inl i) ≤ k + k / 2 + 1 := by
          have := p.rank_le _ _ (show (midSepLeafGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z))) (Sum.inl i) from ⟨rfl, rfl⟩)
          rw [midSepLeafGraph_degree_gadA, if_pos rfl] at this; exact this
        rw [hμz] at ha_imp
        by_cases hbb : b = bstar i
        · subst hbb; have hge := hbstar_ge i; omega
        · have hr0_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z)))
              (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr b))) ≤ k / 2 + g + 1 := by omega
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr b))) =
              Sum.inr (i, bestRoot i, Sum.inl (Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) := by
            rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg hbb]
          have hle := hcondB i ⟨b, hbb⟩ hr0_le; dsimp only at hle
          have hpos := p.rank_pos _ _ (show (midSepLeafGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr b)))
            (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl z))) from ⟨rfl, rfl⟩)
          rw [hμb] at hb_imp; omega
      · have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl a))) =
            Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (eAtt i ⟨a, ha0⟩).1)) := by
          rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg ha0]
        by_cases hbb : b = bstar i
        · subst hbb
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bstar i)))) =
              Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bstar i))) := by rw [hμ_eq]; simp [f]
          rw [hμb, p.rank_self, midSepLeafGraph_degree_gadB] at hb_imp
          have hle := hcondA i ⟨a, ha0⟩ (by dsimp only; omega); dsimp only at hle
          have hpos := p.rank_pos _ _ (show (midSepLeafGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl (Sum.inl a)))
            (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bstar i)))) from ⟨rfl, rfl⟩)
          rw [hμa] at ha_imp; omega
        · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr b))) =
              Sum.inr (i, bestRoot i, Sum.inl (Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) := by
            rw [hμ_eq]; simp only [f, if_pos rfl, dif_neg hbb]
          rw [hμa] at ha_imp; rw [hμb] at hb_imp
          exact hcondAB i ⟨a, ha0⟩ ⟨b, hbb⟩ ⟨ha_imp, hb_imp⟩
    · have hμa : μ.val (Sum.inr (i, t, Sum.inl (Sum.inl a))) =
          Sum.inr (i, t, Sum.inl ((μUnatt i t).val (Sum.inl a))) := by rw [hμ_eq]; simp only [f, if_neg ht]
      have hμb : μ.val (Sum.inr (i, t, Sum.inl (Sum.inr b))) =
          Sum.inr (i, t, Sum.inl ((μUnatt i t).val (Sum.inr b))) := by rw [hμ_eq]; simp only [f, if_neg ht]
      rw [hμa] at ha_imp hne; rw [hμb] at hb_imp
      exact hμUnatt_stab i t a b (fun h ↦ hne (by rw [h])) ⟨by omega, by omega⟩
  refine ⟨μ, hacc, fun u v ⟨hadj, hne, hu_imp, hv_imp⟩ ↦ ?_⟩
  rcases u with i | ⟨i, t, (a | b) | l⟩ <;> rcases v with j | ⟨j, s, (c | d) | l'⟩
  · exact hcore_shield i (Sum.inl j) hadj hu_imp
  · exact hcore_shield i (Sum.inr (j, s, Sum.inl (Sum.inl c))) hadj hu_imp
  · exact False.elim hadj
  · exact False.elim hadj
  · exact hcore_shield j (Sum.inr (i, t, Sum.inl (Sum.inl a))) hadj.symm hv_imp
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩; exact hgad_no_blk i t a d hne ⟨hu_imp, hv_imp⟩
  · exact hleaf_shield j s l' _ hadj.symm hv_imp
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩
    exact hgad_no_blk i t c b (fun h ↦ hne (by rw [← h, μ.2])) ⟨hv_imp, hu_imp⟩
  · exact False.elim hadj
  · exact False.elim hadj
  · exact False.elim hadj
  · exact hleaf_shield i t l _ hadj hu_imp
  · exact False.elim hadj
  · exact False.elim hadj

/-- **Theorem T1.15(c) (Unbounded gap `K_ties^midRank - K_strict`):**
For every `g ≥ 1` and `k ≥ 6 * g * g + 10 * g + 3`,
`graphThreshold (midSepLeafGraph k) + (g + 1) ≤ tiesGraphThreshold .midRank (midSepLeafGraph k)`. -/
theorem tiesGraphThreshold_midSepLeafGraph_gap_unbounded {k g : ℕ}
    (hg : 1 ≤ g) (hk : 6 * g * g + 10 * g + 3 ≤ k) :
    Roommates.graphThreshold (midSepLeafGraph k) + (g + 1) ≤
    tiesGraphThreshold .midRank (midSepLeafGraph k) := by
  have h6 : 6 * g ≤ 6 * g * g := by
    calc 6 * g ≤ 6 * (g * g) := Nat.mul_le_mul_left 6 (Nat.le_mul_self g)
      _ = 6 * g * g := by ring
  have h1 : Roommates.graphThreshold (midSepLeafGraph k) ≤ k - g :=
    Roommates.graphThreshold_le (by omega) (graphBound_midSepLeafGraph_strict_gap hg hk)
  have h2 : tiesGraphThreshold .midRank (midSepLeafGraph k) = k + 1 :=
    tiesGraphThreshold_midSepLeafGraph_midRank (by omega : 2 ≤ k)
  omega

/-- **Corollary T1.15(d) (`midRank - strict` is arbitrarily large):** -/
theorem forall_exists_tiesGraphThreshold_midRank_gap (d : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Roommates.graphThreshold G + d ≤ tiesGraphThreshold .midRank G := by
  let g := max d 1
  let k := 6 * g * g + 10 * g + 3
  refine ⟨MidSepLeafV k, inferInstance, midSepLeafGraph k, inferInstance, ?_⟩
  have h := tiesGraphThreshold_midSepLeafGraph_gap_unbounded (k := k) (g := g) (le_max_right d 1) le_rfl
  omega

end UnboundedGap

/-! ## Section: Sharpness of Theorem T1.9 (`hcap` Cannot Be Dropped, Theorem T1.16)

Theorem T1.9 (`tieGraphBound_of_highDeg_bipartite_asym`) proves `TieGraphBound c G k` when the
high-degree set `H_k = {v | deg v ≥ 2k}` induces a bipartite graph with a 2-coloring `col` such
that every `v ∈ H_k` with `col v = false` satisfies the one-sided degree cap `deg v ≤ 2k`.
We prove for every `k ≥ 2` that this degree cap is necessary under `comp`: `hcapSharpGraph k`
(`45` vertices at `k = 2`) has `G[H_k] = K_{2, 2}` (bipartite, with degrees `2k, 3k` on each side),
yet `¬ TieGraphBound .comp (hcapSharpGraph k) k`. -/

section HcapSharp

/-- Number of private `K_{k, k}` blocking gadgets attached to each of the 5 core vertices. -/
def hcapNumGad (k : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => 2 * k - 2
  | ⟨1, _⟩ => 3 * k - 3
  | ⟨2, _⟩ => 2 * k - 2
  | ⟨3, _⟩ => 3 * k - 3
  | ⟨4, _⟩ => k - 2

/-- Vertex type of `hcapSharpGraph k`: 5 core vertices plus `hcapNumGad k i` copies of `K_{k,k}` at `i`. -/
abbrev HcapSharpV (k : ℕ) :=
  Fin 5 ⊕ (Σ i : Fin 5, Fin (hcapNumGad k i) × (Fin k ⊕ Fin k))

/-- Core adjacency on `Fin 5`: `K_{2,2}` on `{0, 1} × {2, 3}` plus vertex `4` joined to `{1, 3}`. -/
def hcapCoreAdj (i j : Fin 5) : Prop :=
  ((i.val = 0 ∨ i.val = 1) ∧ (j.val = 2 ∨ j.val = 3)) ∨
  ((j.val = 0 ∨ j.val = 1) ∧ (i.val = 2 ∨ i.val = 3)) ∨
  ((i.val = 1 ∨ i.val = 3) ∧ j.val = 4) ∨
  ((j.val = 1 ∨ j.val = 3) ∧ i.val = 4)

instance : DecidableRel hcapCoreAdj := fun i j ↦ by
  unfold hcapCoreAdj; infer_instance

/-- `hcapSharpGraph k`: 5-vertex core with `hcapNumGad k i` private `K_{k,k}` gadgets at each core `i`. -/
def hcapSharpGraph (k : ℕ) : SimpleGraph (HcapSharpV k) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => hcapCoreAdj i j
    | Sum.inl i, Sum.inr ⟨j, _, Sum.inl a⟩ => i = j ∧ a.val = 0
    | Sum.inr ⟨j, _, Sum.inl a⟩, Sum.inl i => i = j ∧ a.val = 0
    | Sum.inr ⟨i, t, Sum.inl _⟩, Sum.inr ⟨j, s, Sum.inr _⟩ =>
      ∃ h : i = j, cast (congrArg (fun x ↦ Fin (hcapNumGad k x)) h) t = s
    | Sum.inr ⟨i, t, Sum.inr _⟩, Sum.inr ⟨j, s, Sum.inl _⟩ =>
      ∃ h : i = j, cast (congrArg (fun x ↦ Fin (hcapNumGad k x)) h) t = s
    | _, _ => False
  symm u v h := by
    rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
    · rcases h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · exact h
    · exact False.elim h
    · exact h
    · exact False.elim h
    · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exact False.elim h
    · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exact False.elim h
  loopless u := by
    rcases u with i | ⟨i, t, a | b⟩
    · unfold hcapCoreAdj; omega
    · exact id
    · exact id

instance (k : ℕ) : DecidableRel (hcapSharpGraph k).Adj := fun u v ↦ by
  rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
  · change Decidable (hcapCoreAdj i j); infer_instance
  · change Decidable (i = j ∧ c.val = 0); infer_instance
  · exact isFalse id
  · change Decidable (j = i ∧ a.val = 0); infer_instance
  · exact isFalse id
  · change Decidable (∃ h : i = j, cast (congrArg (fun x ↦ Fin (hcapNumGad k x)) h) t = s)
    by_cases h : i = j
    · subst h; exact decidable_of_iff (t = s) ⟨fun hts ↦ ⟨rfl, hts⟩, fun ⟨_, hts⟩ ↦ hts⟩
    · exact isFalse (fun ⟨h', _⟩ ↦ h h')
  · exact isFalse id
  · change Decidable (∃ h : i = j, cast (congrArg (fun x ↦ Fin (hcapNumGad k x)) h) t = s)
    by_cases h : i = j
    · subst h; exact decidable_of_iff (t = s) ⟨fun hts ↦ ⟨rfl, hts⟩, fun ⟨_, hts⟩ ↦ hts⟩
    · exact isFalse (fun ⟨h', _⟩ ↦ h h')
  · exact isFalse id

lemma hcapSharpV_card_two : Fintype.card (HcapSharpV 2) = 45 := by
  decide

private lemma hcapSharpGraph_degree_core {k : ℕ} (hk : 2 ≤ k) (i : Fin 5) :
    (hcapSharpGraph k).degree (Sum.inl i) =
      (if i.val = 1 ∨ i.val = 3 then 3 else 2) + hcapNumGad k i := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  rw [SimpleGraph.degree]
  let S1 : Finset (HcapSharpV k) :=
    (Finset.univ.filter (fun j : Fin 5 ↦ hcapCoreAdj i j)).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (HcapSharpV k) := Finset.univ.map
    ⟨fun t : Fin (hcapNumGad k i) ↦ Sum.inr ⟨i, t, Sum.inl z⟩,
     fun t₁ t₂ h ↦ by
       have h' := Sum.inr.inj h
       have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h').2
       exact (Prod.mk.inj h2).1⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hset : (hcapSharpGraph k).neighborFinset (Sum.inl i) = S1 ∪ S2 := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases v with j | ⟨j, t, a | b⟩
    · simp only [hcapSharpGraph, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ ↦ h ▸ hj'⟩
    · simp only [hcapSharpGraph, reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨rfl, ha0⟩; exact ⟨t, by have : z = a := Fin.ext ha0.symm; rw [this]⟩
      · rintro ⟨t', h⟩
        have h' := Sum.inr.inj h
        rcases Sigma.mk.inj_iff.mp h' with ⟨rfl, hheq⟩
        have hp := Prod.mk.inj (eq_of_heq hheq)
        have ha : z = a := Sum.inl.inj hp.2
        exact ⟨rfl, by rw [← ha]⟩
    · simp only [hcapSharpGraph, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        Sigma.mk.inj_iff, false_iff]
      rintro ⟨_, rfl, h⟩; cases eq_of_heq h
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_fin]
  have hcore : (Finset.univ.filter (fun j : Fin 5 ↦ hcapCoreAdj i j)).card =
      if i.val = 1 ∨ i.val = 3 then 3 else 2 := by
    fin_cases i <;> decide
  rw [hcore]

private lemma hcapSharpGraph_degree_gadA {k : ℕ} (i : Fin 5) (t : Fin (hcapNumGad k i)) (a : Fin k) :
    (hcapSharpGraph k).degree (Sum.inr ⟨i, t, Sum.inl a⟩) = if a.val = 0 then k + 1 else k := by
  classical
  rw [SimpleGraph.degree]
  let SB : Finset (HcapSharpV k) := Finset.univ.map
    ⟨fun b : Fin k ↦ Sum.inr ⟨i, t, Sum.inr b⟩,
     fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)).2⟩
  by_cases ha0 : a.val = 0
  · rw [if_pos ha0]
    have hnot : Sum.inl i ∉ SB := by simp [SB]
    have hset : (hcapSharpGraph k).neighborFinset (Sum.inr ⟨i, t, Sum.inl a⟩) = insert (Sum.inl i) SB := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, SB, Finset.mem_map,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rcases v with j | ⟨j, s, c | b⟩
      · simp [hcapSharpGraph, ha0]
      · simp only [hcapSharpGraph, reduceCtorEq, false_or, Sum.inr.injEq, Sigma.mk.inj_iff, false_iff]
        rintro ⟨_, rfl, h⟩; cases eq_of_heq h
      · simp only [hcapSharpGraph, reduceCtorEq, false_or]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨b, rfl⟩
        · rintro ⟨b', h⟩
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
          exact ⟨rfl, (Prod.mk.inj (eq_of_heq hheq)).1⟩
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_fin]
  · rw [if_neg ha0]
    have hset : (hcapSharpGraph k).neighborFinset (Sum.inr ⟨i, t, Sum.inl a⟩) = SB := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, SB, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      rcases v with j | ⟨j, s, c | b⟩
      · simp [hcapSharpGraph, ha0]
      · simp only [hcapSharpGraph, Sum.inr.injEq, Sigma.mk.inj_iff, false_iff]
        rintro ⟨_, rfl, h⟩; cases eq_of_heq h
      · simp only [hcapSharpGraph]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨b, rfl⟩
        · rintro ⟨b', h⟩
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
          exact ⟨rfl, (Prod.mk.inj (eq_of_heq hheq)).1⟩
    rw [hset, Finset.card_map, Finset.card_fin]

private lemma hcapSharpGraph_degree_gadB {k : ℕ} (i : Fin 5) (t : Fin (hcapNumGad k i)) (b : Fin k) :
    (hcapSharpGraph k).degree (Sum.inr ⟨i, t, Sum.inr b⟩) = k := by
  classical
  rw [SimpleGraph.degree]
  let SA : Finset (HcapSharpV k) := Finset.univ.map
    ⟨fun a : Fin k ↦ Sum.inr ⟨i, t, Sum.inl a⟩,
     fun _ _ h ↦ Sum.inl.inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)).2⟩
  have hset : (hcapSharpGraph k).neighborFinset (Sum.inr ⟨i, t, Sum.inr b⟩) = SA := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SA, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rcases v with j | ⟨j, s, a | d⟩
    · simp [hcapSharpGraph]
    · simp only [hcapSharpGraph]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a', h⟩
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
        exact ⟨rfl, (Prod.mk.inj (eq_of_heq hheq)).1⟩
    · simp only [hcapSharpGraph, Sum.inr.injEq, Sigma.mk.inj_iff, false_iff]
      rintro ⟨_, rfl, h⟩; cases eq_of_heq h
  rw [hset, Finset.card_map, Finset.card_fin]

/-- **Theorem T1.16(a):** In `hcapSharpGraph k` (`k ≥ 2`), the high-degree induced subgraph
`G[H_k]` (`H_k = {v | deg v ≥ 2k}`) is bipartite (isomorphic to `K_{2, 2}`). -/
theorem hcapSharpGraph_high_bipartite {k : ℕ} (hk : 2 ≤ k) :
    ∃ color : HcapSharpV k → Bool,
      ∀ u v, 2 * k ≤ (hcapSharpGraph k).degree u →
             2 * k ≤ (hcapSharpGraph k).degree v →
             (hcapSharpGraph k).Adj u v → color u ≠ color v := by
  refine ⟨fun u ↦ match u with | Sum.inl i => decide (i.val = 0 ∨ i.val = 1) | Sum.inr _ => false, ?_⟩
  intro u v hu hv hadj
  rcases u with i | ⟨i, t, a | b⟩
  · rcases v with j | ⟨j, s, c | d⟩
    · rw [hcapSharpGraph_degree_core hk] at hu hv
      have hi4 : i.val ≠ 4 := by intro h; have : i = 4 := Fin.ext h; subst this; simp [hcapNumGad] at hu; omega
      have hj4 : j.val ≠ 4 := by intro h; have : j = 4 := Fin.ext h; subst this; simp [hcapNumGad] at hv; omega
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · have h1' : decide (i.val = 0 ∨ i.val = 1) = true := decide_eq_true h1
        have h2' : decide (j.val = 0 ∨ j.val = 1) = false := decide_eq_false (by omega)
        simp only [h1', h2']; decide
      · have h1' : decide (j.val = 0 ∨ j.val = 1) = true := decide_eq_true h1
        have h2' : decide (i.val = 0 ∨ i.val = 1) = false := decide_eq_false (by omega)
        simp only [h1', h2']; decide
      · exact absurd h2 hj4
      · exact absurd h2 hi4
    · rw [hcapSharpGraph_degree_gadA] at hv; split_ifs at hv <;> omega
    · rw [hcapSharpGraph_degree_gadB] at hv; omega
  · rw [hcapSharpGraph_degree_gadA] at hu; split_ifs at hu <;> omega
  · rw [hcapSharpGraph_degree_gadB] at hu; omega

/-- Core tier table on `Fin 5`: `0: 2>3`, `1: 3>4>2`, `2: 1>0`, `3: 0>4>1`, `4: {1,3}` tied at `0`. -/
private def hcapCoreTier (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 2 => 0 | 0, 3 => 2
  | 1, 3 => 0 | 1, 4 => 2 | 1, 2 => 4
  | 2, 1 => 0 | 2, 0 => 2
  | 3, 0 => 0 | 3, 4 => 2 | 3, 1 => 4
  | 4, 1 => 0 | 4, 3 => 0
  | _, _ => 6

/-- Explicit witness profile on `hcapSharpGraph k` (`k ≥ 2`) proving `¬ TieGraphBound .comp _ k`. -/
private def hcapSharpProfile (k : ℕ) : TieProfile (hcapSharpGraph k) where
  tier u v := match u, v with
    | Sum.inl i, Sum.inl j => hcapCoreTier i j
    | Sum.inl i, Sum.inr ⟨_, t, _⟩ =>
      if i.val = 4 then 1
      else if t.val < k - 1 then 1
      else if t.val < 2 * k - 2 then 3
      else 5
    | Sum.inr ⟨_, _, Sum.inl a⟩, Sum.inl _ => if a.val = 0 then 1 else 0
    | Sum.inr ⟨_, _, Sum.inl _⟩, Sum.inr ⟨_, _, Sum.inr _⟩ => 0
    | Sum.inr ⟨_, _, Sum.inr _⟩, Sum.inr ⟨_, _, Sum.inl a⟩ => if a.val = 0 then 0 else 1
    | _, _ => 0

private lemma hcapSharpProfile_core_rankComp {k : ℕ} (hk : 2 ≤ k) (i j : Fin 5) (hadj : hcapCoreAdj i j) :
    let T := hcapCoreTier i j
    (hcapSharpProfile k).rankComp (Sum.inl i) (Sum.inl j) =
      (Finset.univ.filter (fun j' : Fin 5 ↦ hcapCoreAdj i j' ∧ hcapCoreTier i j' < T)).card +
      (if i.val = 4 ∨ T = 0 then 0 else if T = 2 then k - 1 else 2 * k - 2) + 1 := by
  classical
  intro T
  let G := hcapSharpGraph k
  let p := hcapSharpProfile k
  let z : Fin k := ⟨0, by omega⟩
  unfold TieProfile.rankComp
  rw [if_pos (show G.Adj (Sum.inl i) (Sum.inl j) from hadj)]
  have hT : p.tier (Sum.inl i) (Sum.inl j) = T := rfl
  rw [hT]
  let S1 : Finset (HcapSharpV k) :=
    (Finset.univ.filter (fun j' : Fin 5 ↦ hcapCoreAdj i j' ∧ hcapCoreTier i j' < T)).map
      ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (HcapSharpV k) :=
    (Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦
      p.tier (Sum.inl i) (Sum.inr ⟨i, t, Sum.inl z⟩) < T)).map
      ⟨fun t ↦ Sum.inr ⟨i, t, Sum.inl z⟩,
       fun _ _ h ↦ (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)).1⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hset : (G.neighborFinset (Sum.inl i)).filter (fun w ↦ p.tier (Sum.inl i) w < T) = S1 ∪ S2 := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j' | ⟨j', t, a | b⟩
    · simp only [G, hcapSharpGraph, p, hcapSharpProfile, Sum.inl.injEq, reduceCtorEq,
        and_false, exists_false, or_false]
      exact ⟨fun h ↦ ⟨j', h, rfl⟩, fun ⟨_, h, h2⟩ ↦ h2 ▸ h⟩
    · simp only [G, hcapSharpGraph, reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨⟨rfl, ha0⟩, hlt⟩
        have haz : z = a := Fin.ext ha0.symm
        exact ⟨t, by simpa [haz] using hlt, by rw [haz]⟩
      · rintro ⟨t', hlt, h⟩
        rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
        have hp := Prod.mk.inj (eq_of_heq hheq)
        have ht' : t' = t := hp.1
        have ha : z = a := Sum.inl.inj hp.2
        exact ⟨⟨rfl, by rw [← ha]⟩, by simpa [ht', ha] using hlt⟩
    · simp only [G, hcapSharpGraph, false_and, reduceCtorEq, and_false, exists_false, false_or,
        Sum.inr.injEq, Sigma.mk.inj_iff, false_iff]
      rintro ⟨_, _, rfl, h⟩; cases eq_of_heq h
  have hcard2 : S2.card = if i.val = 4 ∨ T = 0 then 0 else if T = 2 then k - 1 else 2 * k - 2 := by
    rw [Finset.card_map]
    have hcount : ∀ m : ℕ, m ≤ hcapNumGad k i →
        (Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦ t.val < m)).card = m := fun m hm ↦ by
      have : (Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦ t.val < m)).card = (Finset.range m).card :=
        Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      rw [this, Finset.card_range]
    have hT_vals : (i.val = 4 ∧ T = 0) ∨ (i.val ≠ 4 ∧ T = 0) ∨ (i.val ≠ 4 ∧ T = 2) ∨
        ((i.val = 1 ∨ i.val = 3) ∧ T = 4) :=
      (show ∀ a b : Fin 5, hcapCoreAdj a b →
          (a.val = 4 ∧ hcapCoreTier a b = 0) ∨ (a.val ≠ 4 ∧ hcapCoreTier a b = 0) ∨
          (a.val ≠ 4 ∧ hcapCoreTier a b = 2) ∨ ((a.val = 1 ∨ a.val = 3) ∧ hcapCoreTier a b = 4)
        from by decide) i j hadj
    rcases hT_vals with ⟨hi4, hT0⟩ | ⟨hi4, hT0⟩ | ⟨hi4, hT2⟩ | ⟨hi13, hT4⟩
    · rw [if_pos (Or.inl hi4)]; apply Finset.card_eq_zero.mpr; ext t; simp [hT0]
    · rw [if_pos (Or.inr hT0)]; apply Finset.card_eq_zero.mpr; ext t; simp [hT0]
    · rw [if_neg (by omega), if_pos hT2]
      have hfilt : (Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦
          p.tier (Sum.inl i) (Sum.inr ⟨i, t, Sum.inl z⟩) < 2)) =
          Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦ t.val < k - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, hcapSharpProfile, if_neg hi4]
        split_ifs <;> omega
      rw [hT2, hfilt]; apply hcount; fin_cases i <;> simp [hcapNumGad] at hi4 ⊢ <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]
      have hfilt : (Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦
          p.tier (Sum.inl i) (Sum.inr ⟨i, t, Sum.inl z⟩) < 4)) =
          Finset.univ.filter (fun t : Fin (hcapNumGad k i) ↦ t.val < 2 * k - 2) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, hcapSharpProfile,
          if_neg (show i.val ≠ 4 by omega)]
        split_ifs <;> omega
      rw [hT4, hfilt]; apply hcount; fin_cases i <;> simp [hcapNumGad] at hi13 ⊢ <;> omega
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard2]; omega

/-- **Theorem T1.16(b):** For every `k ≥ 2`, `¬ TieGraphBound .comp (hcapSharpGraph k) k`. -/
theorem not_tieGraphBound_hcapSharpGraph_comp {k : ℕ} (hk : 2 ≤ k) :
    ¬ TieGraphBound .comp (hcapSharpGraph k) k := by
  classical
  intro hbound
  let G := hcapSharpGraph k
  let p := hcapSharpProfile k
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨μ, hμ_valid, hμ_nb⟩ := hbound p
  have hcore_not_gad : ∀ (i : Fin 5) (t : Fin (hcapNumGad k i)),
      μ.val (Sum.inl i) ≠ Sum.inr ⟨i, t, Sum.inl z⟩ := by
    intro i t hmatch
    let r : HcapSharpV k := Sum.inr ⟨i, t, Sum.inl z⟩
    have hμr : μ.val r = Sum.inl i := by
      have := congrArg μ.val hmatch; rw [μ.property] at this; exact this.symm
    have hex_b : ∃ b : Fin k, μ.val (Sum.inr ⟨i, t, Sum.inr b⟩) = Sum.inr ⟨i, t, Sum.inr b⟩ := by
      by_contra hall; push_neg at hall
      have hex_a : ∀ b : Fin k, ∃ a : {a : Fin k // a ≠ z},
          μ.val (Sum.inr ⟨i, t, Sum.inr b⟩) = Sum.inr ⟨i, t, Sum.inl a.1⟩ := by
        intro b
        have hadj := (hμ_valid _).resolve_left (hall b)
        generalize hw : μ.val (Sum.inr ⟨i, t, Sum.inr b⟩) = w at hadj ⊢
        rcases w with _ | ⟨j, s, a | _⟩ <;> try exact False.elim hadj
        rcases hadj with ⟨rfl, rfl⟩
        refine ⟨⟨a, fun haz ↦ ?_⟩, rfl⟩
        have hμw := congrArg μ.val (show μ.val (Sum.inr ⟨i, t, Sum.inr b⟩) = r by rw [hw, haz]; rfl)
        rw [μ.property, hμr] at hμw; exact Sum.noConfusion hμw.symm
      let g : Fin k → {a : Fin k // a ≠ z} := fun b ↦ (hex_a b).choose
      have hginj : Function.Injective g := fun b₁ b₂ hgb ↦ by
        have h1 := (hex_a b₁).choose_spec; have h2 := (hex_a b₂).choose_spec
        have heq : μ.val (Sum.inr ⟨i, t, Sum.inr b₁⟩) = μ.val (Sum.inr ⟨i, t, Sum.inr b₂⟩) := by
          rw [h1, h2]
          change (Sum.inr ⟨i, t, Sum.inl (g b₁).1⟩ : HcapSharpV k) = Sum.inr ⟨i, t, Sum.inl (g b₂).1⟩
          rw [hgb]
        have := congrArg μ.val heq; rw [μ.property, μ.property] at this
        exact Sum.inr.inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj this)).2)).2
      have hle := Fintype.card_le_of_injective g hginj
      have hcard_sub : Fintype.card {a : Fin k // a ≠ z} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin,
          show Fintype.card {a : Fin k // a = z} = 1 from Fintype.card_unique]
      rw [Fintype.card_fin, hcard_sub] at hle; omega
    obtain ⟨b, hμb⟩ := hex_b
    let u : HcapSharpV k := Sum.inr ⟨i, t, Sum.inr b⟩
    have hru : p.rankComp r u = 1 := by
      unfold TieProfile.rankComp; rw [if_pos (show G.Adj r u from ⟨rfl, rfl⟩)]; simp [p, hcapSharpProfile, r, u]
    have hri : p.rankComp r (Sum.inl i) = k + 1 := by
      unfold TieProfile.rankComp
      rw [if_pos (show G.Adj r (Sum.inl i) from ⟨rfl, rfl⟩)]
      have hti : p.tier r (Sum.inl i) = 1 := by simp [p, hcapSharpProfile, r, z]
      let SB : Finset (HcapSharpV k) := Finset.univ.map
        ⟨fun b' : Fin k ↦ Sum.inr ⟨i, t, Sum.inr b'⟩,
         fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)).2⟩
      have hfilt : (G.neighborFinset r).filter (fun w ↦ p.tier r w < 1) = SB := by
        ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SB, Finset.mem_map,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        rcases w with j | ⟨j, s, c | d⟩
        · simp [G, hcapSharpGraph, p, hcapSharpProfile, r, z]
        · simp only [G, hcapSharpGraph, r, false_and, Sum.inr.injEq, Sigma.mk.inj_iff, false_iff]
          rintro ⟨_, rfl, h⟩; cases eq_of_heq h
        · simp only [G, hcapSharpGraph, p, hcapSharpProfile, r, Nat.zero_lt_one, and_true]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨d, rfl⟩
          · rintro ⟨d', h⟩; rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
            exact ⟨rfl, (Prod.mk.inj (eq_of_heq hheq)).1⟩
      rw [hti, hfilt, Finset.card_map, Finset.card_fin]; omega
    have hur : p.rankComp u r = 1 := by
      unfold TieProfile.rankComp; rw [if_pos (show G.Adj u r from ⟨rfl, rfl⟩)]
      simp [p, hcapSharpProfile, u, r, z]
    have huu : p.rankComp u u = k + 1 := by
      unfold TieProfile.rankComp; rw [if_neg (G.loopless _)]; dsimp only [u]; rw [hcapSharpGraph_degree_gadB]
    exact hμ_nb r u ⟨⟨rfl, rfl⟩, by rw [hμr]; exact Sum.noConfusion,
      by rw [hμr]; change p.rankComp r u + k ≤ p.rankComp r (Sum.inl i); omega,
      by rw [hμb]; change p.rankComp u r + k ≤ p.rankComp u u; omega⟩
  have hcore_stay : ∀ i : Fin 5, ∃ j : Fin 5, μ.val (Sum.inl i) = Sum.inl j := fun i ↦ by
    by_cases hfix : μ.val (Sum.inl i) = Sum.inl i
    · exact ⟨i, hfix⟩
    · have hadj := (hμ_valid _).resolve_left hfix
      generalize hw : μ.val (Sum.inl i) = w at hadj hfix ⊢
      rcases w with j | ⟨j, t, a | b⟩
      · exact ⟨j, rfl⟩
      · rcases hadj with ⟨rfl, ha0⟩
        exact False.elim (hcore_not_gad i t (hw.trans (by have haz : a = z := Fin.ext ha0; rw [haz])))
      · exact False.elim hadj
  have hself : ∀ i : Fin 5, p.rankComp (Sum.inl i) (Sum.inl i) =
      (if i.val = 1 ∨ i.val = 3 then 3 else 2) + hcapNumGad k i + 1 := fun i ↦ by
    unfold TieProfile.rankComp; rw [if_neg (G.loopless _), hcapSharpGraph_degree_core hk]
  have hrk : ∀ i j : Fin 5, hcapCoreAdj i j →
      p.rankComp (Sum.inl i) (Sum.inl j) =
        (Finset.univ.filter (fun j' : Fin 5 ↦ hcapCoreAdj i j' ∧ hcapCoreTier i j' < hcapCoreTier i j)).card +
        (if i.val = 4 ∨ hcapCoreTier i j = 0 then 0 else if hcapCoreTier i j = 2 then k - 1 else 2 * k - 2) + 1 :=
    hcapSharpProfile_core_rankComp hk
  have hinv_fin : ∀ x y : Fin 5, μ.val (Sum.inl x) = Sum.inl y → μ.val (Sum.inl y) = Sum.inl x :=
    fun x y h ↦ by have := congrArg μ.val h; rw [μ.property] at this; exact this.symm
  have hval_fin : ∀ x y : Fin 5, μ.val (Sum.inl x) = Sum.inl y → x = y ∨ hcapCoreAdj x y :=
    fun x y h ↦ by
      rcases hμ_valid (Sum.inl x) with h0 | h1
      · left; rw [h] at h0; exact (Sum.inl.inj h0).symm
      · right; rw [h] at h1; exact h1
  have hblk : ∀ x y px py : Fin 5, hcapCoreAdj x y → px ≠ y →
      μ.val (Sum.inl x) = Sum.inl px → μ.val (Sum.inl y) = Sum.inl py →
      p.rankComp (Sum.inl x) (Sum.inl y) + k ≤ p.rankComp (Sum.inl x) (Sum.inl px) →
      p.rankComp (Sum.inl y) (Sum.inl x) + k ≤ p.rankComp (Sum.inl y) (Sum.inl py) → False :=
    fun x y px py hadj hne hx hy h1 h2 ↦
      hμ_nb (Sum.inl x) (Sum.inl y) ⟨hadj, by rw [hx]; intro h; exact hne (Sum.inl.inj h),
        by rw [hx]; exact h1, by rw [hy]; exact h2⟩
  have hr_eval : ∀ (i j : Fin 5) (h : hcapCoreAdj i j) (c : ℕ),
      (Finset.univ.filter (fun j' : Fin 5 ↦ hcapCoreAdj i j' ∧ hcapCoreTier i j' < hcapCoreTier i j)).card = c →
      p.rankComp (Sum.inl i) (Sum.inl j) =
        c + (if i.val = 4 ∨ hcapCoreTier i j = 0 then 0 else if hcapCoreTier i j = 2 then k - 1 else 2 * k - 2) + 1 := by
    intro i j h c hc; rw [hrk i j h, hc]
  have h02 : p.rankComp (Sum.inl 0) (Sum.inl 2) = 1 := by rw [hr_eval 0 2 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have h03 : p.rankComp (Sum.inl 0) (Sum.inl 3) = k + 1 := by rw [hr_eval 0 3 (by decide) 1 (by decide)]; simp [hcapCoreTier]; omega
  have h13 : p.rankComp (Sum.inl 1) (Sum.inl 3) = 1 := by rw [hr_eval 1 3 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have h14 : p.rankComp (Sum.inl 1) (Sum.inl 4) = k + 1 := by rw [hr_eval 1 4 (by decide) 1 (by decide)]; simp [hcapCoreTier]; omega
  have h12 : p.rankComp (Sum.inl 1) (Sum.inl 2) = 2 * k + 1 := by rw [hr_eval 1 2 (by decide) 2 (by decide)]; simp [hcapCoreTier]; omega
  have h21 : p.rankComp (Sum.inl 2) (Sum.inl 1) = 1 := by rw [hr_eval 2 1 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have h20 : p.rankComp (Sum.inl 2) (Sum.inl 0) = k + 1 := by rw [hr_eval 2 0 (by decide) 1 (by decide)]; simp [hcapCoreTier]; omega
  have h30 : p.rankComp (Sum.inl 3) (Sum.inl 0) = 1 := by rw [hr_eval 3 0 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have h34 : p.rankComp (Sum.inl 3) (Sum.inl 4) = k + 1 := by rw [hr_eval 3 4 (by decide) 1 (by decide)]; simp [hcapCoreTier]; omega
  have h31 : p.rankComp (Sum.inl 3) (Sum.inl 1) = 2 * k + 1 := by rw [hr_eval 3 1 (by decide) 2 (by decide)]; simp [hcapCoreTier]; omega
  have h41 : p.rankComp (Sum.inl 4) (Sum.inl 1) = 1 := by rw [hr_eval 4 1 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have h43 : p.rankComp (Sum.inl 4) (Sum.inl 3) = 1 := by rw [hr_eval 4 3 (by decide) 0 (by decide)]; simp [hcapCoreTier]
  have hs0 : p.rankComp (Sum.inl 0) (Sum.inl 0) = 2 * k + 1 := by rw [hself 0]; simp [hcapNumGad]; omega
  have hs1 : p.rankComp (Sum.inl 1) (Sum.inl 1) = 3 * k + 1 := by rw [hself 1]; simp [hcapNumGad]; omega
  have hs2 : p.rankComp (Sum.inl 2) (Sum.inl 2) = 2 * k + 1 := by rw [hself 2]; simp [hcapNumGad]; omega
  have hs3 : p.rankComp (Sum.inl 3) (Sum.inl 3) = 3 * k + 1 := by rw [hself 3]; simp [hcapNumGad]; omega
  have hs4 : p.rankComp (Sum.inl 4) (Sum.inl 4) = k + 1 := by rw [hself 4]; simp [hcapNumGad]; omega
  obtain ⟨c4, hc4⟩ := hcore_stay 4
  have hc4_cases : c4 = 4 ∨ c4 = 3 ∨ c4 = 1 :=
    (show ∀ c : Fin 5, (4 = c ∨ hcapCoreAdj 4 c) → c = 4 ∨ c = 3 ∨ c = 1 from by decide) c4 (hval_fin 4 c4 hc4)
  rcases hc4_cases with rfl | rfl | rfl
  · obtain ⟨c1, hc1⟩ := hcore_stay 1
    have hne4 : c1 ≠ 4 := fun h4 ↦ by
      have := hinv_fin 1 4 (h4 ▸ hc1); rw [hc4] at this; exact absurd (Sum.inl.inj this) (by decide)
    have hc1_cases : c1 = 1 ∨ c1 = 2 ∨ c1 = 3 :=
      (show ∀ c : Fin 5, (1 = c ∨ hcapCoreAdj 1 c) → c ≠ 4 → c = 1 ∨ c = 2 ∨ c = 3 from by decide)
        c1 (hval_fin 1 c1 hc1) hne4
    rcases hc1_cases with rfl | rfl | rfl
    · exact hblk 1 4 1 4 (by decide) (by decide) hc1 hc4 (by omega) (by omega)
    · exact hblk 1 4 2 4 (by decide) (by decide) hc1 hc4 (by omega) (by omega)
    · exact hblk 3 4 1 4 (by decide) (by decide) (hinv_fin 1 3 hc1) hc4 (by omega) (by omega)
  · have hμ3 : μ.val (Sum.inl 3) = Sum.inl 4 := hinv_fin 4 3 hc4
    obtain ⟨c0, hc0⟩ := hcore_stay 0
    have hne3 : c0 ≠ 3 := fun h3 ↦ by
      have := hinv_fin 0 3 (h3 ▸ hc0); rw [hμ3] at this; exact absurd (Sum.inl.inj this) (by decide)
    have hc0_cases : c0 = 0 ∨ c0 = 2 :=
      (show ∀ c : Fin 5, (0 = c ∨ hcapCoreAdj 0 c) → c ≠ 3 → c = 0 ∨ c = 2 from by decide)
        c0 (hval_fin 0 c0 hc0) hne3
    rcases hc0_cases with rfl | rfl
    · exact hblk 0 3 0 4 (by decide) (by decide) hc0 hμ3 (by omega) (by omega)
    · have hμ2 : μ.val (Sum.inl 2) = Sum.inl 0 := hinv_fin 0 2 hc0
      obtain ⟨c1, hc1⟩ := hcore_stay 1
      have hne2 : c1 ≠ 2 := fun h2 ↦ by
        have := hinv_fin 1 2 (h2 ▸ hc1); rw [hμ2] at this; exact absurd (Sum.inl.inj this) (by decide)
      have hne3' : c1 ≠ 3 := fun h3 ↦ by
        have := hinv_fin 1 3 (h3 ▸ hc1); rw [hμ3] at this; exact absurd (Sum.inl.inj this) (by decide)
      have hne4' : c1 ≠ 4 := fun h4 ↦ by
        have := hinv_fin 1 4 (h4 ▸ hc1); rw [hc4] at this; exact absurd (Sum.inl.inj this) (by decide)
      have hc1_eq : c1 = 1 :=
        (show ∀ c : Fin 5, (1 = c ∨ hcapCoreAdj 1 c) → c ≠ 2 → c ≠ 3 → c ≠ 4 → c = 1 from by decide)
          c1 (hval_fin 1 c1 hc1) hne2 hne3' hne4'
      subst hc1_eq
      exact hblk 1 2 1 0 (by decide) (by decide) hc1 hμ2 (by omega) (by omega)
  · have hμ1 : μ.val (Sum.inl 1) = Sum.inl 4 := hinv_fin 4 1 hc4
    obtain ⟨c3, hc3⟩ := hcore_stay 3
    have hne1 : c3 ≠ 1 := fun h1 ↦ by
      have := hinv_fin 3 1 (h1 ▸ hc3); rw [hμ1] at this; exact absurd (Sum.inl.inj this) (by decide)
    have hne4' : c3 ≠ 4 := fun h4 ↦ by
      have := hinv_fin 3 4 (h4 ▸ hc3); rw [hc4] at this; exact absurd (Sum.inl.inj this) (by decide)
    have hc3_cases : c3 = 3 ∨ c3 = 0 :=
      (show ∀ c : Fin 5, (3 = c ∨ hcapCoreAdj 3 c) → c ≠ 1 → c ≠ 4 → c = 3 ∨ c = 0 from by decide)
        c3 (hval_fin 3 c3 hc3) hne1 hne4'
    rcases hc3_cases with rfl | rfl
    · exact hblk 1 3 4 3 (by decide) (by decide) hμ1 hc3 (by omega) (by omega)
    · have hμ0 : μ.val (Sum.inl 0) = Sum.inl 3 := hinv_fin 3 0 hc3
      obtain ⟨c2, hc2⟩ := hcore_stay 2
      have hne0 : c2 ≠ 0 := fun h0 ↦ by
        have := hinv_fin 2 0 (h0 ▸ hc2); rw [hμ0] at this; exact absurd (Sum.inl.inj this) (by decide)
      have hne1' : c2 ≠ 1 := fun h1 ↦ by
        have := hinv_fin 2 1 (h1 ▸ hc2); rw [hμ1] at this; exact absurd (Sum.inl.inj this) (by decide)
      have hc2_eq : c2 = 2 :=
        (show ∀ c : Fin 5, (2 = c ∨ hcapCoreAdj 2 c) → c ≠ 0 → c ≠ 1 → c = 2 from by decide)
          c2 (hval_fin 2 c2 hc2) hne0 hne1'
      subst hc2_eq
      exact hblk 0 2 3 2 (by decide) (by decide) hμ0 hc2 (by omega) (by omega)

/-- **Corollary T1.16(c) (45-vertex counterexample at `k = 2`):**
The degree cap `hcap` in Theorem T1.9 cannot be dropped: there is a 45-vertex graph whose
high-degree set `H_2 = {v | deg v ≥ 4}` induces a bipartite graph (`K_{2,2}`) yet
`¬ TieGraphBound .comp G 2`. -/
theorem exists_high_bipartite_not_tieGraphBound_comp :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      Fintype.card α = 45 ∧
      (∃ color : α → Bool, ∀ u v, 4 ≤ G.degree u → 4 ≤ G.degree v → G.Adj u v → color u ≠ color v) ∧
      ¬ TieGraphBound .comp G 2 :=
  ⟨HcapSharpV 2, inferInstance, hcapSharpGraph 2, inferInstance,
    hcapSharpV_card_two, hcapSharpGraph_high_bipartite (k := 2) le_rfl,
    not_tieGraphBound_hcapSharpGraph_comp (k := 2) le_rfl⟩

end HcapSharp
end Roommates.Ties

/-!
## Round 6 Extensions (appended without modifying any earlier declaration)

- **Section R6.1 (`CompSepGeFive`):** Extends Theorem T1.12 from `7 ≤ k` down to `5 ≤ k`,
  giving a `243`-vertex Lean witness (`compSepGraph 5`) for `K_strict + 2 ≤ K_comp`.
-/

namespace Roommates.Ties

section CompSepGeFive

private abbrev S4Tup := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def s4At (p : S4Tup) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2

private def s4Perms : List S4Tup :=
  [ (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0) ]

private def s4Surv2 (fa2 fa3 fb2 fb3 : Fin 4) : List S4Tup :=
  s4Perms.filter (fun p ↦
    decide (s4At p 2 ≠ fa2) && decide (s4At p 3 ≠ fa3) &&
    decide (s4At p fb2 ≠ 2) && decide (s4At p fb3 ≠ 3))

private def s4Surv3 (fa3 fb3 : Fin 4) : List S4Tup :=
  s4Perms.filter (fun p ↦ decide (s4At p 3 ≠ fa3) && decide (s4At p fb3 ≠ 3))

private def s4KillCnt (L : List S4Tup) (i x y : Fin 4) : ℕ :=
  L.countP (fun p ↦ decide (s4At p i = x) && decide (s4At p y = i))

private def s4Pairs (nz : List (Fin 4)) : List (Fin 4 × Fin 4) :=
  nz.flatMap (fun x ↦ nz.map (fun y ↦ (x, y)))

private def s4MaxKill (L : List S4Tup) (i : Fin 4) (nz : List (Fin 4)) : ℕ :=
  (s4Pairs nz).foldl (fun acc xy ↦ max acc (s4KillCnt L i xy.1 xy.2)) 0

private def s4IsInj (p : S4Tup) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all (fun i ↦
    ([0, 1, 2, 3] : List (Fin 4)).all (fun j ↦
      decide (s4At p i ≠ s4At p j) || decide (i = j)))

private lemma s4Perms_all_inj : s4Perms.all s4IsInj = true := by decide

private lemma s4Perms_inj :
    ∀ p ∈ s4Perms, ∀ i j : Fin 4, s4At p i = s4At p j → i = j := by
  intro p hp i j hij
  have hall := List.all_eq_true.mp s4Perms_all_inj p hp
  have hi : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases i <;> simp
  have hj : j ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases j <;> simp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall i hi) j hj
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hne | heq
  · exact False.elim (hne hij)
  · exact heq

private lemma foldl_max_ge {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ), a ≤ l.foldl (fun acc x ↦ max acc (f x)) a ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x ↦ max acc (f x)) a
  | [], a => ⟨le_rfl, fun _ h ↦ by cases h⟩
  | z :: zs, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge f zs (max a (f z))
    refine ⟨le_trans (le_max_left a (f z)) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right a (f x)) h1
    · exact h2 x hmem

private lemma s4KillCnt_le_maxKill (L : List S4Tup) (i : Fin 4) (nz : List (Fin 4))
    {x y : Fin 4} (hx : x ∈ nz) (hy : y ∈ nz) :
    s4KillCnt L i x y ≤ s4MaxKill L i nz :=
  (foldl_max_ge (fun xy : Fin 4 × Fin 4 ↦ s4KillCnt L i xy.1 xy.2) (s4Pairs nz) 0).2
    (x, y) (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)

private lemma list_countP_or_le {α : Type} (q1 q2 : α → Bool) :
    ∀ L : List α, L.countP (fun a ↦ q1 a || q2 a) ≤ L.countP q1 + L.countP q2
  | [] => by simp
  | a :: as => by
    have ih := list_countP_or_le q1 q2 as
    cases h1 : q1 a <;> cases h2 : q2 a <;> simp [h1, h2] <;> omega

private lemma list_exists_not_of_countP_lt {α : Type} (q : α → Bool) :
    ∀ L : List α, L.countP q < L.length → ∃ a ∈ L, q a = false
  | [], h => by simp at h
  | a :: as, h => by
    cases hq : q a
    · exact ⟨a, List.mem_cons_self .., hq⟩
    · simp only [List.countP_cons, hq, ite_true, List.length_cons] at h
      obtain ⟨b, hb, hqb⟩ := list_exists_not_of_countP_lt q as (by omega)
      exact ⟨b, List.mem_cons_of_mem a hb, hqb⟩

private lemma s4_d2_maxKill_lt :
    ∀ fa2 fa3 fb2 fb3 : Fin 4,
      s4MaxKill (s4Surv2 fa2 fa3 fb2 fb3) 0 [1, 2, 3] +
      s4MaxKill (s4Surv2 fa2 fa3 fb2 fb3) 1 [0, 2, 3] <
      (s4Surv2 fa2 fa3 fb2 fb3).length := by
  decide

private lemma s4_d3_maxKill_lt :
    ∀ fa3 fb3 : Fin 4,
      s4MaxKill (s4Surv3 fa3 fb3) 0 [1, 2, 3] +
      s4MaxKill (s4Surv3 fa3 fb3) 1 [0, 2, 3] +
      s4MaxKill (s4Surv3 fa3 fb3) 2 [0, 1, 3] <
      (s4Surv3 fa3 fb3).length := by
  decide

private lemma fin4_mem_nz0 {x : Fin 4} (hx : x ≠ 0) : x ∈ ([1, 2, 3] : List (Fin 4)) := by
  fin_cases x <;> simp_all

private lemma fin4_mem_nz1 {x : Fin 4} (hx : x ≠ 1) : x ∈ ([0, 2, 3] : List (Fin 4)) := by
  fin_cases x <;> simp_all

private lemma fin4_mem_nz2 {x : Fin 4} (hx : x ≠ 2) : x ∈ ([0, 1, 3] : List (Fin 4)) := by
  fin_cases x <;> simp_all

private lemma s4_exists_perm_d2 (fa2 fa3 fb2 fb3 x0 y0 x1 y1 : Fin 4)
    (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (hx1 : x1 ≠ 1) (hy1 : y1 ≠ 1) :
    ∃ σ : Equiv.Perm (Fin 4),
      σ 2 ≠ fa2 ∧ σ 3 ≠ fa3 ∧ σ.symm 2 ≠ fb2 ∧ σ.symm 3 ≠ fb3 ∧
      ¬ (σ 0 = x0 ∧ σ.symm 0 = y0) ∧ ¬ (σ 1 = x1 ∧ σ.symm 1 = y1) := by
  let L := s4Surv2 fa2 fa3 fb2 fb3
  let q0 : S4Tup → Bool := fun p ↦ decide (s4At p 0 = x0) && decide (s4At p y0 = 0)
  let q1 : S4Tup → Bool := fun p ↦ decide (s4At p 1 = x1) && decide (s4At p y1 = 1)
  have hlt : L.countP (fun p ↦ q0 p || q1 p) < L.length := by
    have h1 := list_countP_or_le q0 q1 L
    have h2 : L.countP q0 ≤ s4MaxKill L 0 [1, 2, 3] :=
      s4KillCnt_le_maxKill L 0 [1, 2, 3] (fin4_mem_nz0 hx0) (fin4_mem_nz0 hy0)
    have h3 : L.countP q1 ≤ s4MaxKill L 1 [0, 2, 3] :=
      s4KillCnt_le_maxKill L 1 [0, 2, 3] (fin4_mem_nz1 hx1) (fin4_mem_nz1 hy1)
    have h4 : s4MaxKill L 0 [1, 2, 3] + s4MaxKill L 1 [0, 2, 3] < L.length :=
      s4_d2_maxKill_lt fa2 fa3 fb2 fb3
    omega
  obtain ⟨p, hpL, hpf⟩ := list_exists_not_of_countP_lt _ L hlt
  have hp_mem : p ∈ s4Perms := (List.mem_filter.mp hpL).1
  have hp_cond := (List.mem_filter.mp hpL).2
  have hinj : Function.Injective (s4At p) := s4Perms_inj p hp_mem
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (s4At p) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hσ_eq : ∀ i, σ i = s4At p i := fun _ ↦ rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, q0, q1] at hpf
  refine ⟨σ, hp_cond.1.1.1, hp_cond.1.1.2, ?_, ?_, ?_, ?_⟩
  · intro h; apply hp_cond.1.2; rw [← hσ_eq, ← h, σ.apply_symm_apply]
  · intro h; apply hp_cond.2; rw [← hσ_eq, ← h, σ.apply_symm_apply]
  · rintro ⟨ha, hb⟩
    rcases hpf.1 with h1 | h2
    · exact h1 ha
    · exact h2 (by rw [← hσ_eq, ← hb, σ.apply_symm_apply])
  · rintro ⟨ha, hb⟩
    rcases hpf.2 with h1 | h2
    · exact h1 ha
    · exact h2 (by rw [← hσ_eq, ← hb, σ.apply_symm_apply])

private lemma s4_exists_perm_d3 (fa3 fb3 x0 y0 x1 y1 x2 y2 : Fin 4)
    (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0) (hx1 : x1 ≠ 1) (hy1 : y1 ≠ 1) (hx2 : x2 ≠ 2) (hy2 : y2 ≠ 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      σ 3 ≠ fa3 ∧ σ.symm 3 ≠ fb3 ∧
      ¬ (σ 0 = x0 ∧ σ.symm 0 = y0) ∧ ¬ (σ 1 = x1 ∧ σ.symm 1 = y1) ∧ ¬ (σ 2 = x2 ∧ σ.symm 2 = y2) := by
  let L := s4Surv3 fa3 fb3
  let q0 : S4Tup → Bool := fun p ↦ decide (s4At p 0 = x0) && decide (s4At p y0 = 0)
  let q1 : S4Tup → Bool := fun p ↦ decide (s4At p 1 = x1) && decide (s4At p y1 = 1)
  let q2 : S4Tup → Bool := fun p ↦ decide (s4At p 2 = x2) && decide (s4At p y2 = 2)
  have hlt : L.countP (fun p ↦ (q0 p || q1 p) || q2 p) < L.length := by
    have h01 := list_countP_or_le q0 q1 L
    have h012 := list_countP_or_le (fun p ↦ q0 p || q1 p) q2 L
    have h0 : L.countP q0 ≤ s4MaxKill L 0 [1, 2, 3] :=
      s4KillCnt_le_maxKill L 0 [1, 2, 3] (fin4_mem_nz0 hx0) (fin4_mem_nz0 hy0)
    have h1 : L.countP q1 ≤ s4MaxKill L 1 [0, 2, 3] :=
      s4KillCnt_le_maxKill L 1 [0, 2, 3] (fin4_mem_nz1 hx1) (fin4_mem_nz1 hy1)
    have h2 : L.countP q2 ≤ s4MaxKill L 2 [0, 1, 3] :=
      s4KillCnt_le_maxKill L 2 [0, 1, 3] (fin4_mem_nz2 hx2) (fin4_mem_nz2 hy2)
    have h4 : s4MaxKill L 0 [1, 2, 3] + s4MaxKill L 1 [0, 2, 3] + s4MaxKill L 2 [0, 1, 3] < L.length :=
      s4_d3_maxKill_lt fa3 fb3
    omega
  obtain ⟨p, hpL, hpf⟩ := list_exists_not_of_countP_lt _ L hlt
  have hp_mem : p ∈ s4Perms := (List.mem_filter.mp hpL).1
  have hp_cond := (List.mem_filter.mp hpL).2
  have hinj : Function.Injective (s4At p) := s4Perms_inj p hp_mem
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (s4At p) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hσ_eq : ∀ i, σ i = s4At p i := fun _ ↦ rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, q0, q1, q2] at hpf
  refine ⟨σ, hp_cond.1, ?_, ?_, ?_, ?_⟩
  · intro h; apply hp_cond.2; rw [← hσ_eq, ← h, σ.apply_symm_apply]
  · rintro ⟨ha, hb⟩
    rcases hpf.1.1 with h1 | h2
    · exact h1 ha
    · exact h2 (by rw [← hσ_eq, ← hb, σ.apply_symm_apply])
  · rintro ⟨ha, hb⟩
    rcases hpf.1.2 with h1 | h2
    · exact h1 ha
    · exact h2 (by rw [← hσ_eq, ← hb, σ.apply_symm_apply])
  · rintro ⟨ha, hb⟩
    rcases hpf.2 with h1 | h2
    · exact h1 ha
    · exact h2 (by rw [← hσ_eq, ← hb, σ.apply_symm_apply])

/-- Direct Hall bijection for `|A| = |B| ≥ 4` when `|Ah| ≤ 2`, `|Bh| ≤ 2`, and each hot element
forbids at most one specific opposite partner (`wA`, `wB`). -/
private lemma hall_bij_worst_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (Ah : Finset α) (Bh : Finset β)
    (wA : α → Option β) (wB : β → Option α)
    (hcard : A.card = B.card) (hm4 : 4 ≤ A.card)
    (hAh_le : Ah.card ≤ 2) (hBh_le : Bh.card ≤ 2) :
    ∃ e : {a // a ∈ A} ≃ {b // b ∈ B},
      ∀ a, (a.1 ∈ Ah → wA a.1 ≠ some (e a).1) ∧ ((e a).1 ∈ Bh → wB (e a).1 ≠ some a.1) := by
  classical
  let R : α → β → Prop := fun a b ↦ (a ∈ Ah → wA a ≠ some b) ∧ (b ∈ Bh → wB b ≠ some a)
  let nbr : {a // a ∈ A} → Finset {b // b ∈ B} := fun a ↦
    Finset.univ.filter (fun b : {b // b ∈ B} ↦ R a.1 b.1)
  have hhall : ∀ S : Finset {a // a ∈ A}, S.card ≤ (S.biUnion nbr).card := by
    intro S
    by_cases hS0 : S = ∅
    · simp [hS0]
    let SA : Finset α := S.image Subtype.val
    have hSA_sub : SA ⊆ A := fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hSA_card : SA.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    let Z : Finset β := B.filter (fun b ↦ ∀ a ∈ SA, ¬R a b)
    have hN_card : (S.biUnion nbr).card + Z.card = B.card := by
      let NB : Finset β := B.filter (fun b ↦ ∃ a ∈ SA, R a b)
      have hNB_eq : (S.biUnion nbr).card = NB.card := by
        refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_)
        · rcases Finset.mem_biUnion.mp hb with ⟨a, haS, hbn⟩
          exact Finset.mem_filter.mpr ⟨b.2, ⟨a.1, Finset.mem_image.mpr ⟨a, haS, rfl⟩, (Finset.mem_filter.mp hbn).2⟩⟩
        · rcases Finset.mem_filter.mp hb with ⟨hbB, ⟨a, haSA, hRab⟩⟩
          rcases Finset.mem_image.mp haSA with ⟨a', ha'S, rfl⟩
          exact ⟨⟨b, hbB⟩, Finset.mem_biUnion.mpr ⟨a', ha'S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRab⟩⟩, rfl⟩
      rw [hNB_eq]
      have hZ_eq : Z = B.filter (fun b ↦ ¬∃ a ∈ SA, R a b) := by ext b; simp [Z]
      rw [hZ_eq]
      exact Finset.filter_card_add_filter_neg_card_eq_card _
    have hnotR : ∀ a b, ¬R a b → (a ∈ Ah ∧ wA a = some b) ∨ (b ∈ Bh ∧ wB b = some a) := by
      intro a b hn
      by_cases h1 : a ∈ Ah ∧ wA a = some b
      · exact Or.inl h1
      · right
        by_contra h2
        apply hn
        refine ⟨fun ha hw ↦ h1 ⟨ha, hw⟩, fun hb hw ↦ h2 ⟨hb, hw⟩⟩
    by_cases hS1 : S.card = 1
    · obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hS1
      have hSA_eq : SA = {a0.1} := by simp [SA, ha0]
      let optB : Finset β := match wA a0.1 with | none => ∅ | some b0 => {b0}
      have hoptB : optB.card ≤ 1 := by cases h : wA a0.1 <;> simp [optB, h]
      have hZ_sub : Z ⊆ Bh ∪ optB := by
        intro b hb
        have hn := (Finset.mem_filter.mp hb).2 a0.1 (by simp [hSA_eq])
        rcases hnotR a0.1 b hn with ⟨_, hw⟩ | ⟨hbh, _⟩
        · exact Finset.mem_union_right _ (by simp [optB, hw])
        · exact Finset.mem_union_left _ hbh
      have hZ_le := le_trans (Finset.card_le_card hZ_sub) (Finset.card_union_le _ _)
      omega
    · by_cases hS4 : 4 ≤ S.card
      · have hZ_empty : Z = ∅ := by
          ext b; simp only [Finset.notMem_empty, iff_false]
          intro hbZ
          let optA : Finset α := match wB b with | none => ∅ | some a0 => {a0}
          have hoptA : optA.card ≤ 1 := by cases h : wB b <;> simp [optA, h]
          have hSA_sub' : SA ⊆ Ah ∪ optA := by
            intro a ha
            rcases hnotR a b ((Finset.mem_filter.mp hbZ).2 a ha) with ⟨hah, _⟩ | ⟨_, hw⟩
            · exact Finset.mem_union_left _ hah
            · exact Finset.mem_union_right _ (by simp [optA, hw])
          have hle := le_trans (Finset.card_le_card hSA_sub') (Finset.card_union_le _ _)
          omega
        rw [hZ_empty, Finset.card_empty] at hN_card
        have hle := Finset.card_le_card hSA_sub
        omega
      · let badA : Finset (α × β) :=
          Ah.biUnion (fun a ↦ match wA a with | none => ∅ | some b => {(a, b)})
        let badB : Finset (α × β) :=
          Bh.biUnion (fun b ↦ match wB b with | none => ∅ | some a => {(a, b)})
        have hbadA_le : badA.card ≤ Ah.card := by
          let fA : α → ℕ := fun a ↦ (match wA a with | none => (∅ : Finset (α × β)) | some b => {(a, b)}).card
          calc badA.card ≤ ∑ a ∈ Ah, fA a := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ Ah, 1 := Finset.sum_le_sum (fun a _ ↦ by dsimp only [fA]; cases wA a <;> simp)
            _ = Ah.card := by simp
        have hbadB_le : badB.card ≤ Bh.card := by
          let fB : β → ℕ := fun b ↦ (match wB b with | none => (∅ : Finset (α × β)) | some a => {(a, b)}).card
          calc badB.card ≤ ∑ b ∈ Bh, fB b := Finset.card_biUnion_le
            _ ≤ ∑ _b ∈ Bh, 1 := Finset.sum_le_sum (fun b _ ↦ by dsimp only [fB]; cases wB b <;> simp)
            _ = Bh.card := by simp
        have hprod_sub : SA ×ˢ Z ⊆ badA ∪ badB := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨haSA, hbZ⟩
          rcases hnotR p.1 p.2 ((Finset.mem_filter.mp hbZ).2 p.1 haSA) with ⟨hah, hw⟩ | ⟨hbh, hw⟩
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hah, by simp [hw]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hbh, by simp [hw]⟩)
        have hprod_le : SA.card * Z.card ≤ 4 := by
          have hc := le_trans (Finset.card_le_card hprod_sub) (Finset.card_union_le _ _)
          rw [Finset.card_product] at hc
          omega
        have hS_pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
        have hS_cases : S.card = 2 ∨ S.card = 3 := by omega
        rcases hS_cases with h2 | h3
        · rw [hSA_card, h2] at hprod_le; omega
        · rw [hSA_card, h3] at hprod_le; omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp only [Fintype.card_coe, hcard]⟩
  exact ⟨Equiv.ofBijective f hbij, fun a ↦ (Finset.mem_filter.mp (hf_mem a)).2⟩

end CompSepGeFive

section MidGtComp

/-- Adjacency predicate of the 7-vertex, 12-edge census graph `idx = 672`
(`W_4` on `{0, 3, 4, 5, 6}` with hub `0` and 4-cycle `3-5-4-6-3`, plus ear `1` on `{3, 5}`
and ear `2` on `{4, 6}`). -/
def midGtCompAdjB (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 3 | 3, 0 | 0, 4 | 4, 0 | 0, 5 | 5, 0 | 0, 6 | 6, 0 => true
  | 1, 3 | 3, 1 | 1, 5 | 5, 1 => true
  | 2, 4 | 4, 2 | 2, 6 | 6, 2 => true
  | 3, 5 | 5, 3 | 3, 6 | 6, 3 | 4, 5 | 5, 4 | 4, 6 | 6, 4 => true
  | _, _ => false

/-- The 7-vertex, 12-edge witness graph separating `midRank` (`3`) above `comp` (`2`). -/
def midGtCompGraph : SimpleGraph (Fin 7) where
  Adj u v := midGtCompAdjB u v = true
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

instance : DecidableRel midGtCompGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (midGtCompAdjB u v = true))

private lemma midGtCompGraph_deg (v : Fin 7) :
    midGtCompGraph.degree v = if v.val = 1 ∨ v.val = 2 then 2 else 4 := by
  revert v; decide

private lemma midGtCompGraph_adj_cases :
    (∀ x, (x = 0 ∨ midGtCompGraph.Adj 0 x) → x = 0 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) ∧
    (∀ x, (x = 1 ∨ midGtCompGraph.Adj 1 x) → x = 1 ∨ x = 3 ∨ x = 5) ∧
    (∀ x, (x = 2 ∨ midGtCompGraph.Adj 2 x) → x = 2 ∨ x = 4 ∨ x = 6) ∧
    (∀ x, (x = 3 ∨ midGtCompGraph.Adj 3 x) → x = 3 ∨ x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6) ∧
    (∀ x, (x = 4 ∨ midGtCompGraph.Adj 4 x) → x = 4 ∨ x = 0 ∨ x = 2 ∨ x = 5 ∨ x = 6) ∧
    (∀ x, (x = 5 ∨ midGtCompGraph.Adj 5 x) → x = 5 ∨ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4) ∧
    (∀ x, (x = 6 ∨ midGtCompGraph.Adj 6 x) → x = 6 ∨ x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro x hx; rcases hx with rfl | h
     · simp
     · fin_cases x <;> first | exact absurd h (by decide) | simp)

/-- Witness tie profile on `midGtCompGraph` (census `idx = 672`) with no `midRank` `2`-stable matching. -/
private def midGtCompProfile : TieProfile midGtCompGraph where
  tier u v :=
    match u.val, v.val with
    | 0, 5 => 0 | 0, _ => 1
    | 1, 3 => 0 | 1, _ => 1
    | 2, 6 => 0 | 2, _ => 1
    | 3, 1 => 0 | 3, _ => 1
    | 4, 0 => 0 | 4, 6 => 1 | 4, 5 => 2 | 4, _ => 3
    | 5, 4 => 0 | 5, 3 => 1 | 5, 0 => 2 | 5, _ => 3
    | 6, 2 => 0 | 6, _ => 1
    | _, _ => 0

private lemma midGtComp_rankMid2_table :
    midGtCompProfile.rankMid2 0 5 = 2 ∧ midGtCompProfile.rankMid2 0 3 = 6 ∧
    midGtCompProfile.rankMid2 0 4 = 6 ∧ midGtCompProfile.rankMid2 0 6 = 6 ∧
    midGtCompProfile.rankMid2 0 0 = 10 ∧
    midGtCompProfile.rankMid2 1 3 = 2 ∧ midGtCompProfile.rankMid2 1 5 = 4 ∧
    midGtCompProfile.rankMid2 1 1 = 6 ∧
    midGtCompProfile.rankMid2 2 6 = 2 ∧ midGtCompProfile.rankMid2 2 4 = 4 ∧
    midGtCompProfile.rankMid2 2 2 = 6 ∧
    midGtCompProfile.rankMid2 3 1 = 2 ∧ midGtCompProfile.rankMid2 3 0 = 6 ∧
    midGtCompProfile.rankMid2 3 5 = 6 ∧ midGtCompProfile.rankMid2 3 6 = 6 ∧
    midGtCompProfile.rankMid2 3 3 = 10 ∧
    midGtCompProfile.rankMid2 4 0 = 2 ∧ midGtCompProfile.rankMid2 4 6 = 4 ∧
    midGtCompProfile.rankMid2 4 5 = 6 ∧ midGtCompProfile.rankMid2 4 2 = 8 ∧
    midGtCompProfile.rankMid2 4 4 = 10 ∧
    midGtCompProfile.rankMid2 5 4 = 2 ∧ midGtCompProfile.rankMid2 5 3 = 4 ∧
    midGtCompProfile.rankMid2 5 0 = 6 ∧ midGtCompProfile.rankMid2 5 1 = 8 ∧
    midGtCompProfile.rankMid2 5 5 = 10 ∧
    midGtCompProfile.rankMid2 6 2 = 2 ∧ midGtCompProfile.rankMid2 6 0 = 6 ∧
    midGtCompProfile.rankMid2 6 3 = 6 ∧ midGtCompProfile.rankMid2 6 4 = 6 ∧
    midGtCompProfile.rankMid2 6 6 = 10 := by
  decide

/-- `midGtCompGraph` has no `midRank` `2`-stable matching for `midGtCompProfile`. -/
theorem not_tieGraphBound_midGtCompGraph_midRank :
    ¬ TieGraphBound .midRank midGtCompGraph 2 := by
  intro hb
  obtain ⟨μ, hacc, hstab⟩ := hb midGtCompProfile
  have h0 := midGtCompGraph_adj_cases.1 _ (hacc 0)
  have h1 := midGtCompGraph_adj_cases.2.1 _ (hacc 1)
  have h2 := midGtCompGraph_adj_cases.2.2.1 _ (hacc 2)
  have h3 := midGtCompGraph_adj_cases.2.2.2.1 _ (hacc 3)
  have h4 := midGtCompGraph_adj_cases.2.2.2.2.1 _ (hacc 4)
  have h5 := midGtCompGraph_adj_cases.2.2.2.2.2.1 _ (hacc 5)
  have h6 := midGtCompGraph_adj_cases.2.2.2.2.2.2 _ (hacc 6)
  have hT := midGtComp_rankMid2_table
  have hblk : ∀ u v : Fin 7, midGtCompGraph.Adj u v → μ.val u ≠ v →
      midGtCompProfile.rankMid2 u v + 4 ≤ midGtCompProfile.rankMid2 u (μ.val u) →
      midGtCompProfile.rankMid2 v u + 4 ≤ midGtCompProfile.rankMid2 v (μ.val v) → False :=
    fun u v hadj hne hu hv ↦ hstab u v ⟨hadj, hne, hu, hv⟩
  have hsym : ∀ u v : Fin 7, μ.val u = v ↔ μ.val v = u := fun u v ↦
    ⟨fun h ↦ by rw [← h, μ.2], fun h ↦ by rw [← h, μ.2]⟩
  have h1_ne1 : μ.val 1 ≠ 1 := by
    intro heq
    have h3_ne1 : μ.val 3 ≠ 1 := fun h ↦ by rw [(hsym 3 1).mp h] at heq; exact absurd heq (by decide)
    apply hblk 1 3 (by decide) (by rw [heq]; decide) (by rw [heq]; omega)
    rcases h3 with h | h | h | h | h <;> first | exact absurd h h3_ne1 | (rw [h]; omega)
  have h2_ne2 : μ.val 2 ≠ 2 := by
    intro heq
    have h6_ne2 : μ.val 6 ≠ 2 := fun h ↦ by rw [(hsym 6 2).mp h] at heq; exact absurd heq (by decide)
    apply hblk 2 6 (by decide) (by rw [heq]; decide) (by rw [heq]; omega)
    rcases h6 with h | h | h | h | h <;> first | exact absurd h h6_ne2 | (rw [h]; omega)
  have h1_ne5 : μ.val 1 ≠ 5 := by
    intro h15
    have h51 : μ.val 5 = 1 := (hsym 1 5).mp h15
    rcases h2 with h22 | h24 | h26
    · exact h2_ne2 h22
    · have h42 : μ.val 4 = 2 := (hsym 2 4).mp h24
      rcases h0 with h00 | h03 | h04 | h05 | h06
      · exact hblk 4 0 (by decide) (by rw [h42]; decide) (by rw [h42]; omega) (by rw [h00]; omega)
      · have h30 : μ.val 3 = 0 := (hsym 0 3).mp h03
        have h66 : μ.val 6 = 6 := by
          rcases h6 with h | h | h | h | h
          · exact h
          · rw [(hsym 6 0).mp h] at h03; exact absurd h03 (by decide)
          · rw [(hsym 6 2).mp h] at h24; exact absurd h24 (by decide)
          · rw [(hsym 6 3).mp h] at h30; exact absurd h30 (by decide)
          · rw [(hsym 6 4).mp h] at h42; exact absurd h42 (by decide)
        exact hblk 4 6 (by decide) (by rw [h42]; decide) (by rw [h42]; omega) (by rw [h66]; omega)
      · rw [(hsym 0 4).mp h04] at h42; exact absurd h42 (by decide)
      · rw [(hsym 0 5).mp h05] at h51; exact absurd h51 (by decide)
      · have h60 : μ.val 6 = 0 := (hsym 0 6).mp h06
        have h33 : μ.val 3 = 3 := by
          rcases h3 with h | h | h | h | h
          · exact h
          · rw [(hsym 3 0).mp h] at h06; exact absurd h06 (by decide)
          · rw [(hsym 3 1).mp h] at h15; exact absurd h15 (by decide)
          · rw [(hsym 3 5).mp h] at h51; exact absurd h51 (by decide)
          · rw [(hsym 3 6).mp h] at h60; exact absurd h60 (by decide)
        exact hblk 3 5 (by decide) (by rw [h33]; decide) (by rw [h33]; omega) (by rw [h51]; omega)
    · have h62 : μ.val 6 = 2 := (hsym 2 6).mp h26
      have h40 : μ.val 4 = 0 := by
        rcases h4 with h44 | h40 | h42 | h45 | h46
        · exact False.elim (hblk 4 5 (by decide) (by rw [h44]; decide) (by rw [h44]; omega) (by rw [h51]; omega))
        · exact h40
        · rw [(hsym 4 2).mp h42] at h26; exact absurd h26 (by decide)
        · rw [(hsym 4 5).mp h45] at h51; exact absurd h51 (by decide)
        · rw [(hsym 4 6).mp h46] at h62; exact absurd h62 (by decide)
      have h04 : μ.val 0 = 4 := (hsym 4 0).mp h40
      have h33 : μ.val 3 = 3 := by
        rcases h3 with h | h | h | h | h
        · exact h
        · rw [(hsym 3 0).mp h] at h04; exact absurd h04 (by decide)
        · rw [(hsym 3 1).mp h] at h15; exact absurd h15 (by decide)
        · rw [(hsym 3 5).mp h] at h51; exact absurd h51 (by decide)
        · rw [(hsym 3 6).mp h] at h62; exact absurd h62 (by decide)
      exact hblk 3 5 (by decide) (by rw [h33]; decide) (by rw [h33]; omega) (by rw [h51]; omega)
  have h13 : μ.val 1 = 3 := by rcases h1 with h | h | h; exact absurd h h1_ne1; exact h; exact absurd h h1_ne5
  have h31 : μ.val 3 = 1 := (hsym 1 3).mp h13
  have h2_ne4 : μ.val 2 ≠ 4 := by
    intro h24
    have h42 : μ.val 4 = 2 := (hsym 2 4).mp h24
    rcases h6 with h66 | h60 | h62 | h63 | h64
    · exact hblk 4 6 (by decide) (by rw [h42]; decide) (by rw [h42]; omega) (by rw [h66]; omega)
    · have h06 : μ.val 0 = 6 := (hsym 6 0).mp h60
      have h55 : μ.val 5 = 5 := by
        rcases h5 with h | h | h | h | h
        · exact h
        · rw [(hsym 5 0).mp h] at h06; exact absurd h06 (by decide)
        · rw [(hsym 5 1).mp h] at h13; exact absurd h13 (by decide)
        · rw [(hsym 5 3).mp h] at h31; exact absurd h31 (by decide)
        · rw [(hsym 5 4).mp h] at h42; exact absurd h42 (by decide)
      exact hblk 0 5 (by decide) (by rw [h06]; decide) (by rw [h06]; omega) (by rw [h55]; omega)
    · rw [(hsym 6 2).mp h62] at h24; exact absurd h24 (by decide)
    · rw [(hsym 6 3).mp h63] at h31; exact absurd h31 (by decide)
    · rw [(hsym 6 4).mp h64] at h42; exact absurd h42 (by decide)
  have h26 : μ.val 2 = 6 := by rcases h2 with h | h | h; exact absurd h h2_ne2; exact absurd h h2_ne4; exact h
  have h62 : μ.val 6 = 2 := (hsym 2 6).mp h26
  rcases h0 with h00 | h03 | h04 | h05 | h06
  · rcases h4 with h44 | h40 | h42 | h45 | h46
    · exact hblk 0 4 (by decide) (by rw [h00]; decide) (by rw [h00]; omega) (by rw [h44]; omega)
    · rw [(hsym 4 0).mp h40] at h00; exact absurd h00 (by decide)
    · rw [(hsym 4 2).mp h42] at h26; exact absurd h26 (by decide)
    · exact hblk 0 4 (by decide) (by rw [h00]; decide) (by rw [h00]; omega) (by rw [h45]; omega)
    · rw [(hsym 4 6).mp h46] at h62; exact absurd h62 (by decide)
  · rw [(hsym 0 3).mp h03] at h31; exact absurd h31 (by decide)
  · have h40 : μ.val 4 = 0 := (hsym 0 4).mp h04
    have h55 : μ.val 5 = 5 := by
      rcases h5 with h | h | h | h | h
      · exact h
      · rw [(hsym 5 0).mp h] at h04; exact absurd h04 (by decide)
      · rw [(hsym 5 1).mp h] at h13; exact absurd h13 (by decide)
      · rw [(hsym 5 3).mp h] at h31; exact absurd h31 (by decide)
      · rw [(hsym 5 4).mp h] at h40; exact absurd h40 (by decide)
    exact hblk 0 5 (by decide) (by rw [h04]; decide) (by rw [h04]; omega) (by rw [h55]; omega)
  · have h50 : μ.val 5 = 0 := (hsym 0 5).mp h05
    have h44 : μ.val 4 = 4 := by
      rcases h4 with h | h | h | h | h
      · exact h
      · rw [(hsym 4 0).mp h] at h05; exact absurd h05 (by decide)
      · rw [(hsym 4 2).mp h] at h26; exact absurd h26 (by decide)
      · rw [(hsym 4 5).mp h] at h50; exact absurd h50 (by decide)
      · rw [(hsym 4 6).mp h] at h62; exact absurd h62 (by decide)
    exact hblk 4 5 (by decide) (by rw [h44]; decide) (by rw [h44]; omega) (by rw [h50]; omega)
  · rw [(hsym 0 6).mp h06] at h62; exact absurd h62 (by decide)

/-! ### Part 2: `TieGraphBound .comp midGtCompGraph 2` -/

private lemma midGtComp_deg4_two_ge3 (p : TieProfile midGtCompGraph) (v a b c d : Fin 7)
    (hn : midGtCompGraph.neighborFinset v = {a, b, c, d})
    (hcd : c ≠ d)
    (ha : 3 ≤ p.rankComp v a) (hb : 3 ≤ p.rankComp v b) :
    p.rankComp v c ≤ 2 ∧ p.rankComp v d ≤ 2 := by
  have hva : midGtCompGraph.Adj v a := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hn]; simp)
  have hvb : midGtCompGraph.Adj v b := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hn]; simp)
  have hvc : midGtCompGraph.Adj v c := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hn]; simp)
  have hvd : midGtCompGraph.Adj v d := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hn]; simp)
  have hcb_ca : (p.tier v c < p.tier v a ∧ p.tier v c < p.tier v b) ∧
                (p.tier v d < p.tier v a ∧ p.tier v d < p.tier v b) := by
    by_cases hle : p.tier v a ≤ p.tier v b
    · unfold TieProfile.rankComp at ha; rw [if_pos hva, hn] at ha
      have hsub : ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v a) ⊆ {c, d} := by
        intro w hw; rw [Finset.mem_filter] at hw
        rcases Finset.mem_insert.mp hw.1 with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · exact h2
      have hcard_cd : ({c, d} : Finset (Fin 7)).card = 2 := Finset.card_pair hcd
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hc : c ∈ ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v a) := by rw [heq]; simp
      have hd : d ∈ ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v a) := by rw [heq]; simp
      have hca := (Finset.mem_filter.mp hc).2
      have hda := (Finset.mem_filter.mp hd).2
      exact ⟨⟨hca, by omega⟩, ⟨hda, by omega⟩⟩
    · unfold TieProfile.rankComp at hb; rw [if_pos hvb, hn] at hb
      have hsub : ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v b) ⊆ {c, d} := by
        intro w hw; rw [Finset.mem_filter] at hw
        rcases Finset.mem_insert.mp hw.1 with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · exact h2
      have hcard_cd : ({c, d} : Finset (Fin 7)).card = 2 := Finset.card_pair hcd
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hc : c ∈ ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v b) := by rw [heq]; simp
      have hd : d ∈ ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v b) := by rw [heq]; simp
      have hcb := (Finset.mem_filter.mp hc).2
      have hdb := (Finset.mem_filter.mp hd).2
      exact ⟨⟨by omega, hcb⟩, ⟨by omega, hdb⟩⟩
  constructor
  · unfold TieProfile.rankComp; rw [if_pos hvc, hn]
    have hsub : ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v c) ⊆ {d} := by
      intro w hw; rw [Finset.mem_filter] at hw
      rcases Finset.mem_insert.mp hw.1 with rfl | h1
      · omega
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · omega
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · omega
          · exact h3
    have hle := Finset.card_le_card hsub; simp at hle; omega
  · unfold TieProfile.rankComp; rw [if_pos hvd, hn]
    have hsub : ({a, b, c, d} : Finset (Fin 7)).filter (fun w ↦ p.tier v w < p.tier v d) ⊆ {c} := by
      intro w hw; rw [Finset.mem_filter] at hw
      rcases Finset.mem_insert.mp hw.1 with rfl | h1
      · omega
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · omega
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact Finset.mem_singleton.mpr rfl
          · rw [Finset.mem_singleton.mp h3] at hw; omega
    have hle := Finset.card_le_card hsub; simp at hle; omega

private lemma midGtComp_nf0 : midGtCompGraph.neighborFinset 0 = {3, 4, 5, 6} := by decide
private lemma midGtComp_nf3 : midGtCompGraph.neighborFinset 3 = {0, 1, 5, 6} := by decide
private lemma midGtComp_nf4 : midGtCompGraph.neighborFinset 4 = {0, 2, 5, 6} := by decide
private lemma midGtComp_nf5 : midGtCompGraph.neighborFinset 5 = {0, 1, 3, 4} := by decide
private lemma midGtComp_nf6 : midGtCompGraph.neighborFinset 6 = {0, 2, 3, 4} := by decide

private lemma midGtComp_rankComp_le_of_tier_le (p : TieProfile midGtCompGraph) {u v w : Fin 7}
    (huv : midGtCompGraph.Adj u v) (huw : midGtCompGraph.Adj u w) (ht : p.tier u v ≤ p.tier u w) :
    p.rankComp u v ≤ p.rankComp u w := by
  unfold TieProfile.rankComp; rw [if_pos huv, if_pos huw]
  have hsub : (midGtCompGraph.neighborFinset u).filter (fun z ↦ p.tier u z < p.tier u v) ⊆
      (midGtCompGraph.neighborFinset u).filter (fun z ↦ p.tier u z < p.tier u w) := by
    intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  have := Finset.card_le_card hsub; omega

private lemma midGtComp_aut_push (p : TieProfile midGtCompGraph) (φ : Fin 7 → Fin 7)
    (hinv : Function.Involutive φ)
    (hadj : ∀ u v, midGtCompGraph.Adj u v ↔ midGtCompGraph.Adj (φ u) (φ v))
    (hex : ∃ μ : Matching (Fin 7),
      (⟨fun u v ↦ p.tier (φ u) (φ v)⟩ : TieProfile midGtCompGraph).IsKStable .comp 2 μ) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  let p' : TieProfile midGtCompGraph := ⟨fun u v ↦ p.tier (φ u) (φ v)⟩
  obtain ⟨μ', hacc', hstab'⟩ := hex
  have hrank : ∀ u v, p'.rankComp u v = p.rankComp (φ u) (φ v) := by
    intro u v; unfold TieProfile.rankComp
    by_cases huv : midGtCompGraph.Adj u v
    · rw [if_pos huv, if_pos ((hadj u v).mp huv)]; congr 1
      refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
        exact ⟨(hadj u w).mp hw.1, hw.2⟩
      · intro w1 _ w2 _ heq; exact hinv.injective heq
      · intro w hw; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        refine ⟨φ w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, ?_⟩, hinv w⟩
        · rw [hadj, hinv]; exact hw.1
        · dsimp [p']; rw [hinv]; exact hw.2
    · rw [if_neg huv, if_neg (fun h ↦ huv ((hadj u v).mpr h))]; congr 1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact (hadj u w).mp hw
      · intro w1 _ w2 _ heq; exact hinv.injective heq
      · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨φ w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by rw [hadj, hinv]; exact hw), hinv w⟩
  let f : Fin 7 → Fin 7 := fun u ↦ φ (μ'.val (φ u))
  have hf_inv : Function.Involutive f := fun u ↦ by dsimp [f]; rw [hinv, μ'.2, hinv]
  let μ : Matching (Fin 7) := ⟨hf_inv.toPerm, hf_inv⟩
  refine ⟨μ, fun u ↦ ?_, fun u v ⟨huv, hne, hu, hv⟩ ↦ ?_⟩
  · rcases hacc' (φ u) with hfix | ha
    · left; change φ (μ'.val (φ u)) = u; rw [hfix, hinv]
    · right; change midGtCompGraph.Adj u (φ (μ'.val (φ u))); rw [hadj, hinv]; exact ha
  · refine hstab' (φ u) (φ v) ⟨(hadj u v).mp huv, ?_, ?_, ?_⟩
    · intro h; apply hne; change φ (μ'.val (φ u)) = v; rw [h, hinv]
    · change p'.rankComp (φ u) (φ v) + 2 ≤ p'.rankComp (φ u) (μ'.val (φ u))
      rw [hrank, hrank, hinv, hinv]; simpa [μ, f, hinv] using hu
    · change p'.rankComp (φ v) (φ u) + 2 ≤ p'.rankComp (φ v) (μ'.val (φ v))
      rw [hrank, hrank, hinv, hinv]; simpa [μ, f, hinv] using hv

private def midGtCompPhi1 : Fin 7 → Fin 7
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 5

private def midGtCompPhi2 : Fin 7 → Fin 7
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 4

private def midGtCompPhi3 : Fin 7 → Fin 7 := fun u ↦ midGtCompPhi1 (midGtCompPhi2 u)

private lemma midGtCompPhi1_inv : Function.Involutive midGtCompPhi1 := fun x ↦ by revert x; decide
private lemma midGtCompPhi2_inv : Function.Involutive midGtCompPhi2 := fun x ↦ by revert x; decide
private lemma midGtCompPhi3_inv : Function.Involutive midGtCompPhi3 := fun x ↦ by revert x; decide
private lemma midGtCompPhi1_adj : ∀ u v, midGtCompGraph.Adj u v ↔ midGtCompGraph.Adj (midGtCompPhi1 u) (midGtCompPhi1 v) := by decide
private lemma midGtCompPhi2_adj : ∀ u v, midGtCompGraph.Adj u v ↔ midGtCompGraph.Adj (midGtCompPhi2 u) (midGtCompPhi2 v) := by decide
private lemma midGtCompPhi3_adj : ∀ u v, midGtCompGraph.Adj u v ↔ midGtCompGraph.Adj (midGtCompPhi3 u) (midGtCompPhi3 v) := by decide


private lemma midGtComp_rankComp_adj_le_deg (p : TieProfile midGtCompGraph) {i j : Fin 7}
    (hij : midGtCompGraph.Adj i j) : p.rankComp i j ≤ midGtCompGraph.degree i := by
  classical
  unfold TieProfile.rankComp; rw [if_pos hij]
  have hsub : (midGtCompGraph.neighborFinset i).filter (fun w ↦ p.tier i w < p.tier i j) ⊆
      (midGtCompGraph.neighborFinset i).erase j := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hw; omega, hw.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hij),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hpos : 0 < midGtCompGraph.degree i := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨j, (SimpleGraph.mem_neighborFinset _ _ _).mpr hij⟩
  omega

private lemma midGtComp_rk_le (p : TieProfile midGtCompGraph) (u v : Fin 7) (h : midGtCompGraph.Adj u v) :
    p.rankComp u v ≤ if u.val = 1 ∨ u.val = 2 then 2 else 4 := by
  have := midGtComp_rankComp_adj_le_deg p h; rwa [midGtCompGraph_deg] at this

private lemma midGtComp_rk_self (p : TieProfile midGtCompGraph) (u : Fin 7) :
    p.rankComp u u = (if u.val = 1 ∨ u.val = 2 then 2 else 4) + 1 := by
  rw [p.rankComp_self, midGtCompGraph_deg]

private def mkF3 (a b c d e g : Fin 7) : Fin 7 → Fin 7 := fun x ↦
  if x = a then b else if x = b then a
  else if x = c then d else if x = d then c
  else if x = e then g else if x = g then e else x

private def mkF2 (a b c d : Fin 7) : Fin 7 → Fin 7 := fun x ↦
  if x = a then b else if x = b then a
  else if x = c then d else if x = d then c else x

/-- Clean 12-edge verifier: any matching `f` is `comp` `2`-stable once each of the 12 undirected
edges cannot `2`-block, using automatic degree bounds on matched vertices. -/
private lemma midGtComp_stable_12 (p : TieProfile midGtCompGraph) (f : Fin 7 → Fin 7)
    (hinv : Function.Involutive f)
    (hacc : ∀ x, f x = x ∨ midGtCompGraph.Adj x (f x))
    (h12 : ∀ u v : Fin 7, midGtCompGraph.Adj u v → u < v → f u ≠ v →
      p.rankComp u v + 2 ≤ p.rankComp u (f u) →
      p.rankComp v u + 2 ≤ p.rankComp v (f v) → False) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  let μ : Matching (Fin 7) := ⟨hinv.toPerm, hinv⟩
  refine ⟨μ, hacc, fun u v ⟨huv, hne, hu, hv⟩ ↦ ?_⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact h12 u v huv hlt hne hu hv
  · exact midGtCompGraph.loopless u huv
  · exact h12 v u huv.symm hgt (fun h ↦ hne (by change f u = v; rw [← h, hinv])) hv hu

/-- Automatic edge-nonblocking consequences from a `comp` `2`-blocking pair `(u, v)`. -/
private lemma midGtComp_blk_info (p : TieProfile midGtCompGraph) (f : Fin 7 → Fin 7)
    (hacc : ∀ x, f x = x ∨ midGtCompGraph.Adj x (f x))
    {u v : Fin 7} (huv : midGtCompGraph.Adj u v)
    (hu : p.rankComp u v + 2 ≤ p.rankComp u (f u))
    (hv : p.rankComp v u + 2 ≤ p.rankComp v (f v)) :
    3 ≤ p.rankComp u (f u) ∧ 3 ≤ p.rankComp v (f v) ∧
    (f u ≠ u → p.rankComp u v ≤ 2) ∧ (f v ≠ v → p.rankComp v u ≤ 2) ∧
    (u = 1 ∨ u = 2 → f u = u) ∧ (v = 1 ∨ v = 2 → f v = v) := by
  have hpu := p.rankComp_pos u v huv
  have hpv := p.rankComp_pos v u huv.symm
  refine ⟨by omega, by omega, fun hne ↦ ?_, fun hne ↦ ?_, fun h12 ↦ ?_, fun h12 ↦ ?_⟩
  · have := midGtComp_rk_le p u (f u) ((hacc u).resolve_left hne); split_ifs at this <;> omega
  · have := midGtComp_rk_le p v (f v) ((hacc v).resolve_left hne); split_ifs at this <;> omega
  · by_contra hne
    have := midGtComp_rk_le p u (f u) ((hacc u).resolve_left hne)
    rcases h12 with rfl | rfl <;> simp at this <;> omega
  · by_contra hne
    have := midGtComp_rk_le p v (f v) ((hacc v).resolve_left hne)
    rcases h12 with rfl | rfl <;> simp at this <;> omega

/-- Ear `u ∈ {1, 2}` has `rankComp u v ≤ 2` for every neighbor `v`. -/
private lemma midGtComp_ear_rk_le2 (p : TieProfile midGtCompGraph) {u v : Fin 7}
    (hu : u = 1 ∨ u = 2) (huv : midGtCompGraph.Adj u v) : p.rankComp u v ≤ 2 := by
  have := midGtComp_rk_le p u v huv
  rcases hu with rfl | rfl <;> simp at this <;> exact this

/-- The 12 directed edges `u < v` of `midGtCompGraph`. -/
private lemma midGtComp_edges_12 : ∀ u v : Fin 7, midGtCompGraph.Adj u v → u < v →
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) ∨ (u = 0 ∧ v = 6) ∨
    (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 6) ∨
    (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 6) := by
  decide

/-- Uniform matcher helper: tries matching `f` and supplies `midGtComp_blk_info` on each of the 12 edges. -/
private lemma midGtComp_try (p : TieProfile midGtCompGraph) (f : Fin 7 → Fin 7)
    (hinv : ∀ x, f (f x) = x)
    (hacc : ∀ x, f x = x ∨ midGtCompGraph.Adj x (f x))
    (hcheck : ∀ u v : Fin 7,
      ((u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) ∨ (u = 0 ∧ v = 6) ∨
       (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 6) ∨
       (u = 3 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 5) ∨ (u = 4 ∧ v = 6)) →
      f u ≠ v →
      p.rankComp u v + 2 ≤ p.rankComp u (f u) →
      p.rankComp v u + 2 ≤ p.rankComp v (f v) →
      3 ≤ p.rankComp u (f u) → 3 ≤ p.rankComp v (f v) →
      (f u ≠ u → p.rankComp u v ≤ 2) → (f v ≠ v → p.rankComp v u ≤ 2) →
      (u = 1 ∨ u = 2 → f u = u) → (v = 1 ∨ v = 2 → f v = v) → False) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ :=
  midGtComp_stable_12 p f hinv hacc fun u v huv hlt hne hu hv ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := midGtComp_blk_info p f hacc huv hu hv
    exact hcheck u v (midGtComp_edges_12 u v huv hlt) hne hu hv h1 h2 h3 h4 h5 h6

private lemma midGtComp_case_spoke (p : TieProfile midGtCompGraph)
    (h03 : p.rankComp 0 3 ≤ 2 ∧ p.rankComp 3 0 ≤ 2) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  obtain ⟨h03a, h03b⟩ := h03
  by_cases h45 : p.rankComp 4 5 ≤ 2 ∧ p.rankComp 5 4 ≤ 2
  · obtain ⟨h45a, h45b⟩ := h45
    refine midGtComp_try p (mkF3 0 3 4 5 2 6) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne _ _ h3u h3v _ _ h12u _ <;>
    (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v h12u
     first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
  · by_cases h46 : p.rankComp 4 6 ≤ 2 ∧ p.rankComp 6 4 ≤ 2
    · obtain ⟨h46a, h46b⟩ := h46
      refine midGtComp_try p (mkF3 0 3 4 6 1 5) (by decide) (by decide) ?_
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        hne _ _ h3u h3v _ _ h12u _ <;>
      (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v h12u
       first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
    · by_cases h15 : p.rankComp 5 1 ≤ 2
      · by_cases h24 : p.rankComp 4 2 ≤ 2
        · refine midGtComp_try p (mkF3 0 3 1 5 2 4) (by decide) (by decide) ?_
          rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            hne _ _ h3u h3v _ _ h12u _ <;>
          (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v h12u
           first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
        · by_cases h26 : p.rankComp 6 2 ≤ 2
          · refine midGtComp_try p (mkF3 0 3 1 5 2 6) (by decide) (by decide) ?_
            rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              hne _ _ h3u h3v _ _ h12u _ <;>
            (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v h12u
             first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
          · refine midGtComp_try p (mkF3 0 3 1 5 4 6) (by decide) (by decide) ?_
            rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              hne _ _ h3u h3v hmu hmv h12u _ <;>
            (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
             try (have := hmu (by decide))
             try (have := hmv (by decide))
             first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
      · refine midGtComp_try p (mkF3 0 3 2 6 4 5) (by decide) (by decide) ?_
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          hne _ _ h3u h3v hmu hmv h12u _ <;>
        (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
         try (have := hmu (by decide))
         try (have := hmv (by decide))
         first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

private lemma midGtComp_case_ear_rim (p : TieProfile midGtCompGraph)
    (h35 : p.rankComp 3 5 ≤ 2 ∧ p.rankComp 5 3 ≤ 2)
    (h06 : ¬ (p.rankComp 0 6 ≤ 2 ∧ p.rankComp 6 0 ≤ 2)) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  obtain ⟨h35a, h35b⟩ := h35
  by_cases h46 : p.rankComp 4 6 ≤ 2 ∧ p.rankComp 6 4 ≤ 2
  · obtain ⟨h46a, h46b⟩ := h46
    refine midGtComp_try p (mkF2 3 5 4 6) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne _ _ h3u h3v _ _ _ _ <;>
    (simp only [mkF2, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v
     first | exact hne rfl | omega)
  · refine midGtComp_try p (mkF3 3 5 0 4 2 6) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne _ _ h3u h3v hmu hmv h12u _ <;>
    (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
     try (have := hmu (by decide))
     try (have := hmv (by decide))
     first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

private lemma midGtComp_case_cross_rim (p : TieProfile midGtCompGraph)
    (h36 : p.rankComp 3 6 ≤ 2 ∧ p.rankComp 6 3 ≤ 2)
    (h04 : ¬ (p.rankComp 0 4 ≤ 2 ∧ p.rankComp 4 0 ≤ 2))
    (h05 : ¬ (p.rankComp 0 5 ≤ 2 ∧ p.rankComp 5 0 ≤ 2)) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  obtain ⟨h36a, h36b⟩ := h36
  by_cases h45 : p.rankComp 4 5 ≤ 2 ∧ p.rankComp 5 4 ≤ 2
  · obtain ⟨h45a, h45b⟩ := h45
    refine midGtComp_try p (mkF2 3 6 4 5) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne _ _ h3u h3v _ _ _ _ <;>
    (simp only [mkF2, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v
     first | exact hne rfl | omega)
  · by_cases h15 : p.rankComp 5 1 ≤ 2
    · by_cases h24 : p.rankComp 4 2 ≤ 2
      · refine midGtComp_try p (mkF3 3 6 1 5 2 4) (by decide) (by decide) ?_
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          hne _ _ h3u h3v _ _ h12u _ <;>
        (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v h12u
         first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
      · refine midGtComp_try p (mkF3 3 6 0 4 1 5) (by decide) (by decide) ?_
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          hne _ _ h3u h3v hmu hmv h12u _ <;>
        (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
         try (have := hmu (by decide))
         try (have := hmv (by decide))
         first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
    · refine midGtComp_try p (mkF3 3 6 0 5 2 4) (by decide) (by decide) ?_
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        hne _ _ h3u h3v hmu hmv h12u _ <;>
      (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
       try (have := hmu (by decide))
       try (have := hmv (by decide))
       first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

/-- Subcase 4b (canonical): no good edge in `W_4`, `(1, 3)` and `(2, 6)` good,
and neither `(1, 5)` nor `(2, 4)` good (`rankComp 5 1 ≥ 3`, `rankComp 4 2 ≥ 3`). -/
private lemma midGtComp_case_triangle (p : TieProfile midGtCompGraph)
    (h03 : ¬ (p.rankComp 0 3 ≤ 2 ∧ p.rankComp 3 0 ≤ 2))
    (h04 : ¬ (p.rankComp 0 4 ≤ 2 ∧ p.rankComp 4 0 ≤ 2))
    (h05 : ¬ (p.rankComp 0 5 ≤ 2 ∧ p.rankComp 5 0 ≤ 2))
    (h06 : ¬ (p.rankComp 0 6 ≤ 2 ∧ p.rankComp 6 0 ≤ 2))
    (h35 : ¬ (p.rankComp 3 5 ≤ 2 ∧ p.rankComp 5 3 ≤ 2))
    (h36 : ¬ (p.rankComp 3 6 ≤ 2 ∧ p.rankComp 6 3 ≤ 2))
    (h45 : ¬ (p.rankComp 4 5 ≤ 2 ∧ p.rankComp 5 4 ≤ 2))
    (h46 : ¬ (p.rankComp 4 6 ≤ 2 ∧ p.rankComp 6 4 ≤ 2))
    (h13 : p.rankComp 3 1 ≤ 2) (h26 : p.rankComp 6 2 ≤ 2)
    (h15 : ¬ p.rankComp 5 1 ≤ 2) (h24 : ¬ p.rankComp 4 2 ≤ 2) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  -- Helper: check if a matching on `T = {0, 4, 5}` (with `(1, 3)` and `(2, 6)`) already works!
  -- Specifically:
  -- * `mkF3 1 3 2 6 0 4` (5 unmatched): blocked only by `(0, 5)` or `(4, 5)`.
  -- * `mkF3 1 3 2 6 4 5` (0 unmatched): blocked only by `(0, 4)` or `(0, 5)`.
  -- * `mkF3 1 3 2 6 0 5` (4 unmatched): blocked only by `(0, 4)` or `(4, 5)`.
  have hS := midGtComp_rk_self p
  have h13' : p.rankComp 1 3 ≤ 2 := midGtComp_ear_rk_le2 p (Or.inl rfl) (by decide)
  have h26' : p.rankComp 2 6 ≤ 2 := midGtComp_ear_rk_le2 p (Or.inr rfl) (by decide)
  by_cases hm1 : (p.rankComp 0 5 + 2 ≤ p.rankComp 0 4 ∧ p.rankComp 5 0 ≤ 3) ∨
                 (p.rankComp 4 5 + 2 ≤ p.rankComp 4 0 ∧ p.rankComp 5 4 ≤ 3)
  · by_cases hm2 : (p.rankComp 0 4 ≤ 3 ∧ p.rankComp 4 0 + 2 ≤ p.rankComp 4 5) ∨
                   (p.rankComp 0 5 ≤ 3 ∧ p.rankComp 5 0 + 2 ≤ p.rankComp 5 4)
    · by_cases hm3 : (p.rankComp 0 4 + 2 ≤ p.rankComp 0 5 ∧ p.rankComp 4 0 ≤ 3) ∨
                     (p.rankComp 4 5 ≤ 3 ∧ p.rankComp 5 4 + 2 ≤ p.rankComp 5 0)
      · -- All three matchings on `{0, 4, 5}` are blocked => directed 3-cycle!
        have hpos04 := p.rankComp_pos 0 4 (by decide)
        have hpos05 := p.rankComp_pos 0 5 (by decide)
        have hpos40 := p.rankComp_pos 4 0 (by decide)
        have hpos45 := p.rankComp_pos 4 5 (by decide)
        have hpos50 := p.rankComp_pos 5 0 (by decide)
        have hpos54 := p.rankComp_pos 5 4 (by decide)
        -- Two orientations:
        --   (A) `0 -> 5 -> 4 -> 0`: `r 0 4 = 3, r 5 0 = 3, r 4 5 = 3`
        --   (B) `0 -> 4 -> 5 -> 0`: `r 0 5 = 3, r 4 0 = 3, r 5 4 = 3`
        -- In EITHER orientation, both `r 5 3 ≤ 2` and `r 4 6 ≤ 2` hold! Wait: check!
        -- In (A): `r 5 0 = 3, r 5 1 ≥ 3` => `r 5 3 ≤ 2`; `r 4 5 = 3, r 4 2 ≥ 3` => `r 4 6 ≤ 2`; `r 0 4 = 3` => `r 0 3 ≤ 2 ∨ r 0 6 ≤ 2`.
        -- In (B): `r 5 4 = 3, r 5 1 ≥ 3` => `r 5 3 ≤ 2`; `r 4 0 = 3, r 4 2 ≥ 3` => `r 4 6 ≤ 2`; `r 0 5 = 3` => `r 0 3 ≤ 2 ∨ r 0 6 ≤ 2`!!
        -- OH!! BOTH ORIENTATIONS GIVE THE EXACT SAME THREE FACTS (`r 5 3 ≤ 2`, `r 4 6 ≤ 2`, `r 0 3 ≤ 2 ∨ r 0 6 ≤ 2`)!!
        have h53 : p.rankComp 5 3 ≤ 2 := by
          have h5_ge3 : 3 ≤ p.rankComp 5 0 ∨ 3 ≤ p.rankComp 5 4 := by omega
          rcases h5_ge3 with h50 | h54
          · exact (midGtComp_deg4_two_ge3 p 5 0 1 3 4 midGtComp_nf5 (by decide) h50 (by omega)).1
          · exact (midGtComp_deg4_two_ge3 p 5 4 1 3 0 (by rw [midGtComp_nf5]; decide) (by decide) h54 (by omega)).1
        have h46 : p.rankComp 4 6 ≤ 2 := by
          have h4_ge3 : 3 ≤ p.rankComp 4 5 ∨ 3 ≤ p.rankComp 4 0 := by omega
          rcases h4_ge3 with h45' | h40'
          · exact (midGtComp_deg4_two_ge3 p 4 5 2 0 6 (by rw [midGtComp_nf4]; decide) (by decide) h45' (by omega)).2
          · exact (midGtComp_deg4_two_ge3 p 4 0 2 5 6 midGtComp_nf4 (by decide) h40' (by omega)).2
        have h0_3or6 : p.rankComp 0 3 ≤ 2 ∨ p.rankComp 0 6 ≤ 2 := by
          have h0_ge3 : 3 ≤ p.rankComp 0 4 ∨ 3 ≤ p.rankComp 0 5 := by omega
          by_contra hboth
          push_neg at hboth
          have h045 := midGtComp_deg4_two_ge3 p 0 3 6 4 5 (by rw [midGtComp_nf0]; decide) (by decide) (by omega) (by omega)
          omega
        rcases h0_3or6 with h03_le | h06_le
        · have h30_ge : 3 ≤ p.rankComp 3 0 := by omega
          have h35_ge : 3 ≤ p.rankComp 3 5 := by omega
          have h36_le : p.rankComp 3 6 ≤ 2 :=
            (midGtComp_deg4_two_ge3 p 3 0 5 1 6 (by rw [midGtComp_nf3]; decide) (by decide) h30_ge h35_ge).2
          have h63_ge : 3 ≤ p.rankComp 6 3 := by omega
          have h64_ge : 3 ≤ p.rankComp 6 4 := by omega
          have h60_le : p.rankComp 6 0 ≤ 2 :=
            (midGtComp_deg4_two_ge3 p 6 3 4 0 2 (by rw [midGtComp_nf6]; decide) (by decide) h63_ge h64_ge).1
          refine midGtComp_try p (mkF3 0 6 1 3 4 5) (by decide) (by decide) ?_
          rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            hne _ _ h3u h3v hmu hmv h12u _ <;>
          (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
           try (have := hmu (by decide))
           try (have := hmv (by decide))
           first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
        · have h60_ge : 3 ≤ p.rankComp 6 0 := by omega
          have h64_ge : 3 ≤ p.rankComp 6 4 := by omega
          have h63_le : p.rankComp 6 3 ≤ 2 :=
            (midGtComp_deg4_two_ge3 p 6 0 4 2 3 (by rw [midGtComp_nf6]; decide) (by decide) h60_ge h64_ge).2
          have h36_ge : 3 ≤ p.rankComp 3 6 := by omega
          have h35_ge : 3 ≤ p.rankComp 3 5 := by omega
          have h30_le : p.rankComp 3 0 ≤ 2 :=
            (midGtComp_deg4_two_ge3 p 3 5 6 0 1 (by rw [midGtComp_nf3]; decide) (by decide) h35_ge h36_ge).1
          refine midGtComp_try p (mkF3 0 3 2 6 4 5) (by decide) (by decide) ?_
          rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            hne _ _ h3u h3v hmu hmv h12u _ <;>
          (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
           try (have := hmu (by decide))
           try (have := hmv (by decide))
           first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
      · have hS4 : p.rankComp 4 4 = 5 := by simpa using hS 4
        refine midGtComp_try p (mkF3 1 3 2 6 0 5) (by decide) (by decide) ?_
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          hne hu hv h3u h3v _ _ h12u _ <;>
        (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne hu hv h3u h3v h12u
         first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
    · have hS0 : p.rankComp 0 0 = 5 := by simpa using hS 0
      refine midGtComp_try p (mkF3 1 3 2 6 4 5) (by decide) (by decide) ?_
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        hne hu hv h3u h3v _ _ h12u _ <;>
      (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne hu hv h3u h3v h12u
       first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
  · have hS5 : p.rankComp 5 5 = 5 := by simpa using hS 5
    refine midGtComp_try p (mkF3 1 3 2 6 0 4) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne hu hv h3u h3v _ _ h12u _ <;>
    (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne hu hv h3u h3v h12u
     first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

/-- Pulling back a `TieProfile` along an involutive automorphism commutes with `rankComp`. -/
private lemma midGtComp_aut_rankComp (p : TieProfile midGtCompGraph) (φ : Fin 7 → Fin 7)
    (hinv : Function.Involutive φ)
    (hadj : ∀ u v, midGtCompGraph.Adj u v ↔ midGtCompGraph.Adj (φ u) (φ v))
    (hdeg : ∀ u, midGtCompGraph.degree (φ u) = midGtCompGraph.degree u)
    (u v : Fin 7) :
    (⟨fun a b ↦ p.tier (φ a) (φ b)⟩ : TieProfile midGtCompGraph).rankComp u v =
      p.rankComp (φ u) (φ v) := by
  unfold TieProfile.rankComp
  by_cases huv : midGtCompGraph.Adj u v
  · rw [if_pos huv, if_pos ((hadj u v).mp huv)]; congr 1
    refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact ⟨(hadj u w).mp hw.1, hw.2⟩
    · intro w1 _ w2 _ heq; exact hinv.injective heq
    · intro w hw; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨φ w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, ?_⟩, hinv w⟩
      · rw [hadj, hinv]; exact hw.1
      · dsimp; rw [hinv]; exact hw.2
  · rw [if_neg huv, if_neg (fun h' ↦ huv ((hadj u v).mpr h')), hdeg u]

private lemma midGtCompPhi1_deg : ∀ u, midGtCompGraph.degree (midGtCompPhi1 u) = midGtCompGraph.degree u := by
  intro u; rw [midGtCompGraph_deg, midGtCompGraph_deg]; revert u; decide

private lemma midGtCompPhi2_deg : ∀ u, midGtCompGraph.degree (midGtCompPhi2 u) = midGtCompGraph.degree u := by
  intro u; rw [midGtCompGraph_deg, midGtCompGraph_deg]; revert u; decide

private lemma midGtCompPhi3_deg : ∀ u, midGtCompGraph.degree (midGtCompPhi3 u) = midGtCompGraph.degree u := by
  intro u; rw [midGtCompGraph_deg, midGtCompGraph_deg]; revert u; decide

/-- Subcase 4a: both `(1, 3)` and `(2, 4)` are good (`rankComp 3 1 ≤ 2`, `rankComp 4 2 ≤ 2`). -/
private lemma midGtComp_case_nonadj_ears (p : TieProfile midGtCompGraph)
    (h13 : p.rankComp 3 1 ≤ 2) (h24 : p.rankComp 4 2 ≤ 2) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  have h13' : p.rankComp 1 3 ≤ 2 := midGtComp_ear_rk_le2 p (Or.inl rfl) (by decide)
  have h24' : p.rankComp 2 4 ≤ 2 := midGtComp_ear_rk_le2 p (Or.inr rfl) (by decide)
  by_cases hle : p.rankComp 0 5 ≤ p.rankComp 0 6
  · refine midGtComp_try p (mkF3 1 3 2 4 0 5) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne hu _ h3u h3v hmu hmv h12u _ <;>
    (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne hu h3u h3v hmu hmv h12u
     try (have := hmu (by decide))
     try (have := hmv (by decide))
     first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)
  · refine midGtComp_try p (mkF3 1 3 2 4 0 6) (by decide) (by decide) ?_
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      hne hu _ h3u h3v hmu hmv h12u _ <;>
    (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne hu h3u h3v hmu hmv h12u
     try (have := hmu (by decide))
     try (have := hmv (by decide))
     first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

/-- Subcase 4c: no good edge in `W_4` and ear `1` has no good edge (`rankComp 3 1 ≥ 3`, `rankComp 5 1 ≥ 3`). -/
private lemma midGtComp_case_no_ear1 (p : TieProfile midGtCompGraph)
    (h03 : ¬ (p.rankComp 0 3 ≤ 2 ∧ p.rankComp 3 0 ≤ 2))
    (h04 : ¬ (p.rankComp 0 4 ≤ 2 ∧ p.rankComp 4 0 ≤ 2))
    (h05 : ¬ (p.rankComp 0 5 ≤ 2 ∧ p.rankComp 5 0 ≤ 2))
    (h06 : ¬ (p.rankComp 0 6 ≤ 2 ∧ p.rankComp 6 0 ≤ 2))
    (h35 : ¬ (p.rankComp 3 5 ≤ 2 ∧ p.rankComp 5 3 ≤ 2))
    (h36 : ¬ (p.rankComp 3 6 ≤ 2 ∧ p.rankComp 6 3 ≤ 2))
    (h45 : ¬ (p.rankComp 4 5 ≤ 2 ∧ p.rankComp 5 4 ≤ 2))
    (h46 : ¬ (p.rankComp 4 6 ≤ 2 ∧ p.rankComp 6 4 ≤ 2))
    (h13 : ¬ p.rankComp 3 1 ≤ 2) (h15 : ¬ p.rankComp 5 1 ≤ 2) :
    ∃ μ : Matching (Fin 7), p.IsKStable .comp 2 μ := by
  refine midGtComp_try p (mkF3 2 4 0 6 3 5) (by decide) (by decide) ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    hne _ _ h3u h3v hmu hmv h12u _ <;>
  (simp only [mkF3, Fin.reduceEq, ite_true, ite_false] at hne h3u h3v hmu hmv h12u
   try (have := hmu (by decide))
   try (have := hmv (by decide))
   first | exact hne rfl | exact absurd (h12u (by decide)) (by decide) | omega)

/-- Every tie profile on `midGtCompGraph` admits a `comp` `2`-stable matching. -/
theorem tieGraphBound_midGtCompGraph_comp :
    TieGraphBound .comp midGtCompGraph 2 := by
  intro p
  have hφ1 := midGtComp_aut_rankComp p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj midGtCompPhi1_deg
  have hφ2 := midGtComp_aut_rankComp p midGtCompPhi2 midGtCompPhi2_inv midGtCompPhi2_adj midGtCompPhi2_deg
  have hφ3 := midGtComp_aut_rankComp p midGtCompPhi3 midGtCompPhi3_inv midGtCompPhi3_adj midGtCompPhi3_deg
  -- Case 1: some spoke `(0, x)` (`x ∈ {3, 4, 5, 6}`) is mutually `≤ 2`.
  by_cases h03 : p.rankComp 0 3 ≤ 2 ∧ p.rankComp 3 0 ≤ 2
  · exact midGtComp_case_spoke p h03
  by_cases h04 : p.rankComp 0 4 ≤ 2 ∧ p.rankComp 4 0 ≤ 2
  · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
      (midGtComp_case_spoke _ (by rw [hφ1, hφ1]; exact h04))
  by_cases h05 : p.rankComp 0 5 ≤ 2 ∧ p.rankComp 5 0 ≤ 2
  · exact midGtComp_aut_push p midGtCompPhi2 midGtCompPhi2_inv midGtCompPhi2_adj
      (midGtComp_case_spoke _ (by rw [hφ2, hφ2]; exact h05))
  by_cases h06 : p.rankComp 0 6 ≤ 2 ∧ p.rankComp 6 0 ≤ 2
  · exact midGtComp_aut_push p midGtCompPhi3 midGtCompPhi3_inv midGtCompPhi3_adj
      (midGtComp_case_spoke _ (by rw [hφ3, hφ3]; exact h06))
  -- Case 2: some ear-rim `(3, 5)` or `(4, 6)` is mutually `≤ 2`.
  by_cases h35 : p.rankComp 3 5 ≤ 2 ∧ p.rankComp 5 3 ≤ 2
  · exact midGtComp_case_ear_rim p h35 h06
  by_cases h46 : p.rankComp 4 6 ≤ 2 ∧ p.rankComp 6 4 ≤ 2
  · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
      (midGtComp_case_ear_rim _
        (by rw [hφ1, hφ1]; exact h46)
        (by rw [hφ1, hφ1]; exact h05))
  -- Case 3: some cross-rim `(3, 6)` or `(4, 5)` is mutually `≤ 2`.
  by_cases h36 : p.rankComp 3 6 ≤ 2 ∧ p.rankComp 6 3 ≤ 2
  · exact midGtComp_case_cross_rim p h36 h04 h05
  by_cases h45 : p.rankComp 4 5 ≤ 2 ∧ p.rankComp 5 4 ≤ 2
  · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
      (midGtComp_case_cross_rim _
        (by rw [hφ1, hφ1]; exact h45)
        (by rw [hφ1, hφ1]; exact h03)
        (by rw [hφ1, hφ1]; exact h06))
  -- Case 4: no good edge in `W_4`.
  by_cases h13 : p.rankComp 3 1 ≤ 2
  · by_cases h24 : p.rankComp 4 2 ≤ 2
    · exact midGtComp_case_nonadj_ears p h13 h24
    · by_cases h15 : p.rankComp 5 1 ≤ 2
      · by_cases h26 : p.rankComp 6 2 ≤ 2
        · exact midGtComp_aut_push p midGtCompPhi2 midGtCompPhi2_inv midGtCompPhi2_adj
            (midGtComp_case_nonadj_ears _ (by rw [hφ2]; exact h15) (by rw [hφ2]; exact h26))
        · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
            (midGtComp_case_no_ear1 _
              (by rw [hφ1, hφ1]; exact h04) (by rw [hφ1, hφ1]; exact h03)
              (by rw [hφ1, hφ1]; exact h06) (by rw [hφ1, hφ1]; exact h05)
              (by rw [hφ1, hφ1]; exact h46) (by rw [hφ1, hφ1]; exact h45)
              (by rw [hφ1, hφ1]; exact h36) (by rw [hφ1, hφ1]; exact h35)
              (by rw [hφ1]; exact h24) (by rw [hφ1]; exact h26))
      · by_cases h26 : p.rankComp 6 2 ≤ 2
        · exact midGtComp_case_triangle p h03 h04 h05 h06 h35 h36 h45 h46 h13 h26 h15 h24
        · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
            (midGtComp_case_no_ear1 _
              (by rw [hφ1, hφ1]; exact h04) (by rw [hφ1, hφ1]; exact h03)
              (by rw [hφ1, hφ1]; exact h06) (by rw [hφ1, hφ1]; exact h05)
              (by rw [hφ1, hφ1]; exact h46) (by rw [hφ1, hφ1]; exact h45)
              (by rw [hφ1, hφ1]; exact h36) (by rw [hφ1, hφ1]; exact h35)
              (by rw [hφ1]; exact h24) (by rw [hφ1]; exact h26))
  · by_cases h15 : p.rankComp 5 1 ≤ 2
    · by_cases h26 : p.rankComp 6 2 ≤ 2
      · exact midGtComp_aut_push p midGtCompPhi2 midGtCompPhi2_inv midGtCompPhi2_adj
          (midGtComp_case_nonadj_ears _ (by rw [hφ2]; exact h15) (by rw [hφ2]; exact h26))
      · by_cases h24 : p.rankComp 4 2 ≤ 2
        · exact midGtComp_aut_push p midGtCompPhi2 midGtCompPhi2_inv midGtCompPhi2_adj
            (midGtComp_case_triangle _
              (by rw [hφ2, hφ2]; exact h05) (by rw [hφ2, hφ2]; exact h06)
              (by rw [hφ2, hφ2]; exact h03) (by rw [hφ2, hφ2]; exact h04)
              (by rw [hφ2, hφ2]; exact fun ⟨a, b⟩ ↦ h35 ⟨b, a⟩)
              (by rw [hφ2, hφ2]; exact fun ⟨a, b⟩ ↦ h45 ⟨b, a⟩)
              (by rw [hφ2, hφ2]; exact fun ⟨a, b⟩ ↦ h36 ⟨b, a⟩)
              (by rw [hφ2, hφ2]; exact fun ⟨a, b⟩ ↦ h46 ⟨b, a⟩)
              (by rw [hφ2]; exact h15) (by rw [hφ2]; exact h24)
              (by rw [hφ2]; exact h13) (by rw [hφ2]; exact h26))
        · exact midGtComp_aut_push p midGtCompPhi1 midGtCompPhi1_inv midGtCompPhi1_adj
            (midGtComp_case_no_ear1 _
              (by rw [hφ1, hφ1]; exact h04) (by rw [hφ1, hφ1]; exact h03)
              (by rw [hφ1, hφ1]; exact h06) (by rw [hφ1, hφ1]; exact h05)
              (by rw [hφ1, hφ1]; exact h46) (by rw [hφ1, hφ1]; exact h45)
              (by rw [hφ1, hφ1]; exact h36) (by rw [hφ1, hφ1]; exact h35)
              (by rw [hφ1]; exact h24) (by rw [hφ1]; exact h26))
    · exact midGtComp_case_no_ear1 p h03 h04 h05 h06 h35 h36 h45 h46 h13 h15

/-- Separation `midRank > comp`: on the 7-vertex, 12-edge graph `midGtCompGraph`,
`tiesGraphThreshold .comp = 2 < 3 ≤ tiesGraphThreshold .midRank`. -/
theorem exists_tiesGraphThreshold_midRank_gt_comp :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .comp G < tiesGraphThreshold .midRank G := by
  refine ⟨Fin 7, inferInstance, midGtCompGraph, inferInstance, ?_⟩
  have hcomp : tiesGraphThreshold .comp midGtCompGraph ≤ 2 :=
    tiesGraphThreshold_le (by omega) tieGraphBound_midGtCompGraph_comp
  have hmid : 3 ≤ tiesGraphThreshold .midRank midGtCompGraph :=
    le_tiesGraphThreshold fun j _ hj ↦ by
      by_contra hlt
      exact not_tieGraphBound_midGtCompGraph_midRank fun p ↦ let ⟨μ, hμ⟩ := hj p; ⟨μ, hμ.mono (by omega)⟩
  omega

end MidGtComp

section CompSepGeFiveMain

/-- Given `S.card = 4`, `H ⊆ S` disjoint from `img f`, with `d + H.card ≤ 4`,
construct `φ : Fin 4 ≃ {x // x ∈ S}` placing `f i` at `i` (`i < d`) and every `h ∈ H` at an index `≥ 4 - H.card`. -/
private lemma extend_fin_equiv4 {α : Type*} [DecidableEq α] {S H : Finset α}
    (hS : S.card = 4) (hH_sub : H ⊆ S)
    {d : ℕ} (f : Fin d → α) (hf_mem : ∀ i, f i ∈ S) (hf_inj : Function.Injective f)
    (hf_disj : ∀ i, f i ∉ H) :
    ∃ φ : Fin 4 ≃ {x // x ∈ S},
      (∀ i : Fin d, (φ ⟨i.1, by
        have h1 : (Finset.univ.image f).card ≤ S.card :=
          Finset.card_le_card (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hf_mem j)
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hS] at h1; omega⟩).1 = f i) ∧
      (∀ x : {x // x ∈ S}, x.1 ∈ H → 4 - H.card ≤ (φ.symm x).1) := by
  classical
  let img : Finset α := Finset.univ.image f
  have himg_sub : img ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_mem i
  have himg_card : img.card = d := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hdisj : Disjoint img H := by
    rw [Finset.disjoint_left]
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_disj i
  have hiu_sub : img ∪ H ⊆ S := Finset.union_subset himg_sub hH_sub
  have hiu_card : (img ∪ H).card = d + H.card := by
    rw [Finset.card_union_of_disjoint hdisj, himg_card]
  have hdH : d + H.card ≤ 4 := by
    have := Finset.card_le_card hiu_sub; omega
  let mid : Finset α := S \ (img ∪ H)
  have hmid_card : mid.card = 4 - d - H.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hiu_sub
    change mid.card + (img ∪ H).card = S.card at h1
    omega
  obtain ⟨ψM⟩ := Fintype.truncEquivFinOfCardEq (α := {x // x ∈ mid}) (n := 4 - d - H.card) (by simp [hmid_card])
  obtain ⟨ψH⟩ := Fintype.truncEquivFinOfCardEq (α := {x // x ∈ H}) (n := H.card) (by simp)
  let g : Fin 4 → {x // x ∈ S} := fun j ↦
    if hj1 : j.1 < d then ⟨f ⟨j.1, hj1⟩, hf_mem _⟩
    else if hj2 : j.1 < 4 - H.card then
      ⟨(ψM.symm ⟨j.1 - d, by omega⟩).1, (Finset.mem_sdiff.mp (ψM.symm ⟨j.1 - d, by omega⟩).2).1⟩
    else
      ⟨(ψH.symm ⟨j.1 - (4 - H.card), by omega⟩).1, hH_sub (ψH.symm ⟨j.1 - (4 - H.card), by omega⟩).2⟩
  have hg_mem_img : ∀ j (h : j.1 < d), (g j).1 ∈ img := fun j h ↦ by
    simp only [g, dif_pos h]; exact Finset.mem_image.mpr ⟨⟨j.1, h⟩, Finset.mem_univ _, rfl⟩
  have hg_mem_mid : ∀ j (h1 : ¬ j.1 < d) (h2 : j.1 < 4 - H.card), (g j).1 ∈ mid := fun j h1 h2 ↦ by
    simp only [g, dif_neg h1, dif_pos h2]; exact (ψM.symm _).2
  have hg_mem_H : ∀ j (h1 : ¬ j.1 < d) (h2 : ¬ j.1 < 4 - H.card), (g j).1 ∈ H := fun j h1 h2 ↦ by
    simp only [g, dif_neg h1, dif_neg h2]; exact (ψH.symm _).2
  have hg_inj : Function.Injective g := by
    intro j1 j2 heq
    have hval : (g j1).1 = (g j2).1 := congrArg Subtype.val heq
    by_cases a1 : j1.1 < d <;> by_cases b1 : j2.1 < d
    · simp only [g, dif_pos a1, dif_pos b1, Subtype.mk.injEq] at heq
      have := congrArg Fin.val (hf_inj heq); exact Fin.ext this
    · exfalso; by_cases b2 : j2.1 < 4 - H.card
      · exact (Finset.mem_sdiff.mp (hg_mem_mid j2 b1 b2)).2 (Finset.mem_union_left _ (hval ▸ hg_mem_img j1 a1))
      · exact Finset.disjoint_left.mp hdisj (hg_mem_img j1 a1) (hval ▸ hg_mem_H j2 b1 b2)
    · exfalso; by_cases a2 : j1.1 < 4 - H.card
      · exact (Finset.mem_sdiff.mp (hg_mem_mid j1 a1 a2)).2 (Finset.mem_union_left _ (hval.symm ▸ hg_mem_img j2 b1))
      · exact Finset.disjoint_left.mp hdisj (hg_mem_img j2 b1) (hval.symm ▸ hg_mem_H j1 a1 a2)
    · by_cases a2 : j1.1 < 4 - H.card <;> by_cases b2 : j2.1 < 4 - H.card
      · simp only [g, dif_neg a1, dif_pos a2, dif_neg b1, dif_pos b2, Subtype.mk.injEq] at heq
        have hfin := congrArg Fin.val (ψM.symm.injective (Subtype.ext heq)); dsimp at hfin
        exact Fin.ext (by omega)
      · exfalso
        exact (Finset.mem_sdiff.mp (hg_mem_mid j1 a1 a2)).2 (Finset.mem_union_right _ (hval ▸ hg_mem_H j2 b1 b2))
      · exfalso
        exact (Finset.mem_sdiff.mp (hg_mem_mid j2 b1 b2)).2 (Finset.mem_union_right _ (hval.symm ▸ hg_mem_H j1 a1 a2))
      · simp only [g, dif_neg a1, dif_neg a2, dif_neg b1, dif_neg b2, Subtype.mk.injEq] at heq
        have hfin := congrArg Fin.val (ψH.symm.injective (Subtype.ext heq)); dsimp at hfin
        exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hS]⟩
  let φ : Fin 4 ≃ {x // x ∈ S} := Equiv.ofBijective g hbij
  refine ⟨φ, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · change (g ⟨i.1, _⟩).1 = f i; simp [g, i.2]
  · by_contra hlt; push_neg at hlt
    let j := φ.symm x
    have hgj : (g j).1 = x.1 := by
      have : φ j = x := φ.apply_symm_apply x; exact congrArg Subtype.val this
    by_cases h1 : j.1 < d
    · exact Finset.disjoint_left.mp hdisj (hg_mem_img j h1) (hgj ▸ hx)
    · exact (Finset.mem_sdiff.mp (hg_mem_mid j h1 hlt)).2 (Finset.mem_union_right _ (hgj ▸ hx))

/-- Core size-4 case (`|A4| = |B4| = 4`): given `d` disjoint mutual-best pairs in `(A4 \ Ah) × (B4 \ Bh)`
with `|Ah| ≤ 2`, `|Bh| ≤ 2`, and worst partners `wA, wB` such that no mutual-best pair is each other's
worst partner, there exists a bijection avoiding `wA` on `Ah`, `wB` on `Bh`, and simultaneous worst-worst
on every mutual-best pair. -/
private lemma size4_bij {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A4 : Finset α) (B4 : Finset β) (Ah : Finset α) (Bh : Finset β)
    (wA : α → Option β) (wB : β → Option α)
    (hA4 : A4.card = 4) (hB4 : B4.card = 4)
    (hAh_sub : Ah ⊆ A4) (hBh_sub : Bh ⊆ B4)
    (hAh_le : Ah.card ≤ 2) (hBh_le : Bh.card ≤ 2)
    (d : ℕ) (fA : Fin d → α) (fB : Fin d → β)
    (hfA_mem : ∀ i, fA i ∈ A4) (hfB_mem : ∀ i, fB i ∈ B4)
    (hfA_inj : Function.Injective fA) (hfB_inj : Function.Injective fB)
    (hfA_disj : ∀ i, fA i ∉ Ah) (hfB_disj : ∀ i, fB i ∉ Bh)
    (hwA_ne : ∀ i, wA (fA i) ≠ some (fB i))
    (hwB_ne : ∀ i, wB (fB i) ≠ some (fA i)) :
    ∃ e : {a // a ∈ A4} ≃ {b // b ∈ B4},
      (∀ a, a.1 ∈ Ah → wA a.1 ≠ some (e a).1) ∧
      (∀ b, b.1 ∈ Bh → wB b.1 ≠ some (e.symm b).1) ∧
      (∀ i : Fin d, ¬ (wA (fA i) = some (e ⟨fA i, hfA_mem i⟩).1 ∧
                       wB (fB i) = some (e.symm ⟨fB i, hfB_mem i⟩).1)) := by
  classical
  have hd_le : d ≤ 4 := by
    have h1 : (Finset.univ.image fA).card ≤ A4.card :=
      Finset.card_le_card (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfA_mem i)
    rw [Finset.card_image_of_injective _ hfA_inj, Finset.card_fin, hA4] at h1; exact h1
  obtain ⟨φA, hφA, hφA_hot⟩ := extend_fin_equiv4 hA4 hAh_sub fA hfA_mem hfA_inj hfA_disj
  obtain ⟨φB, hφB, hφB_hot⟩ := extend_fin_equiv4 hB4 hBh_sub fB hfB_mem hfB_inj hfB_disj
  let toB (i : Fin 4) (a : α) : Fin 4 :=
    match wA a with
    | none => ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    | some b => if hb : b ∈ B4 then φB.symm ⟨b, hb⟩ else ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
  let toA (i : Fin 4) (b : β) : Fin 4 :=
    match wB b with
    | none => ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    | some a => if ha : a ∈ A4 then φA.symm ⟨a, ha⟩ else ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
  have htoB_eq : ∀ (i : Fin 4) (a : α) (b : {b // b ∈ B4}),
      wA a = some b.1 → toB i a = φB.symm b := by
    intro i a b hw; simp only [toB, hw, dif_pos b.2, Subtype.coe_eta]
  have htoA_eq : ∀ (i : Fin 4) (b : β) (a : {a // a ∈ A4}),
      wB b = some a.1 → toA i b = φA.symm a := by
    intro i b a hw; simp only [toA, hw, dif_pos a.2, Subtype.coe_eta]
  have htoB_ne : ∀ (i : Fin d), toB ⟨i.1, by omega⟩ (fA i) ≠ ⟨i.1, by omega⟩ := by
    intro i h
    dsimp only [toB] at h
    cases hw : wA (fA i) with
    | none => simp only [hw] at h; have := congrArg Fin.val h; dsimp at this; omega
    | some b =>
      simp only [hw] at h
      split_ifs at h with hb
      · apply hwA_ne i
        have h1 : (φB (φB.symm ⟨b, hb⟩)).1 = (φB ⟨i.1, by omega⟩).1 := congrArg (fun x ↦ (φB x).1) h
        rw [φB.apply_symm_apply, hφB i] at h1
        dsimp at h1; rw [hw, h1]
      · have := congrArg Fin.val h; dsimp at this; omega
  have htoA_ne : ∀ (i : Fin d), toA ⟨i.1, by omega⟩ (fB i) ≠ ⟨i.1, by omega⟩ := by
    intro i h
    dsimp only [toA] at h
    cases hw : wB (fB i) with
    | none => simp only [hw] at h; have := congrArg Fin.val h; dsimp at this; omega
    | some a =>
      simp only [hw] at h
      split_ifs at h with ha
      · apply hwB_ne i
        have h1 : (φA (φA.symm ⟨a, ha⟩)).1 = (φA ⟨i.1, by omega⟩).1 := congrArg (fun x ↦ (φA x).1) h
        rw [φA.apply_symm_apply, hφA i] at h1
        dsimp at h1; rw [hw, h1]
      · have := congrArg Fin.val h; dsimp at this; omega
  by_cases hd4 : d = 4
  · subst hd4
    refine ⟨φA.symm.trans φB, ?_, ?_, ?_⟩
    · intro a ha
      exfalso
      have h1 : (φA (φA.symm a)).1 = fA (φA.symm a) := hφA (φA.symm a)
      rw [φA.apply_symm_apply] at h1
      exact hfA_disj (φA.symm a) (h1 ▸ ha)
    · intro b hb
      exfalso
      have h1 : (φB (φB.symm b)).1 = fB (φB.symm b) := hφB (φB.symm b)
      rw [φB.apply_symm_apply] at h1
      exact hfB_disj (φB.symm b) (h1 ▸ hb)
    · intro i ⟨hw1, _⟩
      have hAeq : φA.symm ⟨fA i, hfA_mem i⟩ = i := by
        apply φA.injective; rw [φA.apply_symm_apply]; exact Subtype.ext (hφA i).symm
      change wA (fA i) = some (φB (φA.symm ⟨fA i, hfA_mem i⟩)).1 at hw1
      rw [hAeq, hφB i] at hw1
      exact hwA_ne i hw1
  · by_cases hd3 : d = 3
    · subst hd3
      obtain ⟨σ, h3a, h3b, h0, h1, h2⟩ := s4_exists_perm_d3
        (toB 3 (φA 3).1) (toA 3 (φB 3).1)
        (toB 0 (fA 0)) (toA 0 (fB 0))
        (toB 1 (fA 1)) (toA 1 (fB 1))
        (toB 2 (fA 2)) (toA 2 (fB 2))
        (htoB_ne 0) (htoA_ne 0) (htoB_ne 1) (htoA_ne 1) (htoB_ne 2) (htoA_ne 2)
      let e : {a // a ∈ A4} ≃ {b // b ∈ B4} := (φA.symm.trans σ).trans φB
      refine ⟨e, ?_, ?_, ?_⟩
      · intro a ha hw
        have hj3 : φA.symm a = 3 := by
          by_contra hne
          have hlt : (φA.symm a).1 < 3 := by omega
          have h1' : a.1 = fA ⟨(φA.symm a).1, hlt⟩ := by
            have := hφA ⟨(φA.symm a).1, hlt⟩; simp at this; exact this
          exact hfA_disj ⟨(φA.symm a).1, hlt⟩ (h1' ▸ ha)
        have ha3 : a = φA 3 := by rw [← hj3, φA.apply_symm_apply]
        have heq : toB 3 (φA 3).1 = σ 3 := by
          have := htoB_eq 3 a.1 (e a) hw
          rw [ha3] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← ha3, hj3]
        exact h3a heq.symm
      · intro b hb hw
        have hj3 : φB.symm b = 3 := by
          by_contra hne
          have hlt : (φB.symm b).1 < 3 := by omega
          have h1' : b.1 = fB ⟨(φB.symm b).1, hlt⟩ := by
            have := hφB ⟨(φB.symm b).1, hlt⟩; simp at this; exact this
          exact hfB_disj ⟨(φB.symm b).1, hlt⟩ (h1' ▸ hb)
        have hb3 : b = φB 3 := by rw [← hj3, φB.apply_symm_apply]
        have heq : toA 3 (φB 3).1 = σ.symm 3 := by
          have := htoA_eq 3 b.1 (e.symm b) hw
          rw [hb3] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← hb3, hj3]
        exact h3b heq.symm
      · intro i ⟨hw1, hw2⟩
        have hAi : φA.symm ⟨fA i, hfA_mem i⟩ = ⟨i.1, by omega⟩ := by
          apply φA.injective; rw [φA.apply_symm_apply]; exact Subtype.ext (hφA i).symm
        have hBi : φB.symm ⟨fB i, hfB_mem i⟩ = ⟨i.1, by omega⟩ := by
          apply φB.injective; rw [φB.apply_symm_apply]; exact Subtype.ext (hφB i).symm
        have h1' : σ ⟨i.1, by omega⟩ = toB ⟨i.1, by omega⟩ (fA i) := by
          rw [htoB_eq _ _ _ hw1]; dsimp [e]; rw [Equiv.symm_apply_apply, hAi]
        have h2' : σ.symm ⟨i.1, by omega⟩ = toA ⟨i.1, by omega⟩ (fB i) := by
          rw [htoA_eq _ _ _ hw2]; dsimp [e]; rw [Equiv.symm_apply_apply, hBi]
        fin_cases i
        · exact h0 ⟨h1', h2'⟩
        · exact h1 ⟨h1', h2'⟩
        · exact h2 ⟨h1', h2'⟩
    · have hd2 : d ≤ 2 := by omega
      let x0 : Fin 4 := if h : 0 < d then toB 0 (fA ⟨0, h⟩) else 1
      let y0 : Fin 4 := if h : 0 < d then toA 0 (fB ⟨0, h⟩) else 1
      let x1 : Fin 4 := if h : 1 < d then toB 1 (fA ⟨1, h⟩) else 2
      let y1 : Fin 4 := if h : 1 < d then toA 1 (fB ⟨1, h⟩) else 2
      have hx0 : x0 ≠ 0 := by dsimp [x0]; split_ifs with h; exact htoB_ne ⟨0, h⟩; decide
      have hy0 : y0 ≠ 0 := by dsimp [y0]; split_ifs with h; exact htoA_ne ⟨0, h⟩; decide
      have hx1 : x1 ≠ 1 := by dsimp [x1]; split_ifs with h; exact htoB_ne ⟨1, h⟩; decide
      have hy1 : y1 ≠ 1 := by dsimp [y1]; split_ifs with h; exact htoA_ne ⟨1, h⟩; decide
      obtain ⟨σ, h2a, h3a, h2b, h3b, h0, h1⟩ := s4_exists_perm_d2
        (toB 2 (φA 2).1) (toB 3 (φA 3).1) (toA 2 (φB 2).1) (toA 3 (φB 3).1)
        x0 y0 x1 y1 hx0 hy0 hx1 hy1
      let e : {a // a ∈ A4} ≃ {b // b ∈ B4} := (φA.symm.trans σ).trans φB
      refine ⟨e, ?_, ?_, ?_⟩
      · intro a ha hw
        have hge := hφA_hot a ha
        have hj : φA.symm a = 2 ∨ φA.symm a = 3 := by
          have : 2 ≤ (φA.symm a).1 := by omega
          rcases Nat.lt_or_eq_of_le (show (φA.symm a).1 ≤ 3 by omega) with hlt | heq
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext heq
        rcases hj with hj2 | hj3
        · have ha2 : a = φA 2 := by rw [← hj2, φA.apply_symm_apply]
          have heq : toB 2 (φA 2).1 = σ 2 := by
            have := htoB_eq 2 a.1 (e a) hw
            rw [ha2] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← ha2, hj2]
          exact h2a heq.symm
        · have ha3 : a = φA 3 := by rw [← hj3, φA.apply_symm_apply]
          have heq : toB 3 (φA 3).1 = σ 3 := by
            have := htoB_eq 3 a.1 (e a) hw
            rw [ha3] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← ha3, hj3]
          exact h3a heq.symm
      · intro b hb hw
        have hge := hφB_hot b hb
        have hj : φB.symm b = 2 ∨ φB.symm b = 3 := by
          have : 2 ≤ (φB.symm b).1 := by omega
          rcases Nat.lt_or_eq_of_le (show (φB.symm b).1 ≤ 3 by omega) with hlt | heq
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext heq
        rcases hj with hj2 | hj3
        · have hb2 : b = φB 2 := by rw [← hj2, φB.apply_symm_apply]
          have heq : toA 2 (φB 2).1 = σ.symm 2 := by
            have := htoA_eq 2 b.1 (e.symm b) hw
            rw [hb2] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← hb2, hj2]
          exact h2b heq.symm
        · have hb3 : b = φB 3 := by rw [← hj3, φB.apply_symm_apply]
          have heq : toA 3 (φB 3).1 = σ.symm 3 := by
            have := htoA_eq 3 b.1 (e.symm b) hw
            rw [hb3] at this; rw [this]; dsimp [e]; rw [Equiv.symm_apply_apply, ← hb3, hj3]
          exact h3b heq.symm
      · intro i ⟨hw1, hw2⟩
        have hAi : φA.symm ⟨fA i, hfA_mem i⟩ = ⟨i.1, by omega⟩ := by
          apply φA.injective; rw [φA.apply_symm_apply]; exact Subtype.ext (hφA i).symm
        have hBi : φB.symm ⟨fB i, hfB_mem i⟩ = ⟨i.1, by omega⟩ := by
          apply φB.injective; rw [φB.apply_symm_apply]; exact Subtype.ext (hφB i).symm
        have h1' : σ ⟨i.1, by omega⟩ = toB ⟨i.1, by omega⟩ (fA i) := by
          rw [htoB_eq _ _ _ hw1]; dsimp [e]; rw [Equiv.symm_apply_apply, hAi]
        have h2' : σ.symm ⟨i.1, by omega⟩ = toA ⟨i.1, by omega⟩ (fB i) := by
          rw [htoA_eq _ _ _ hw2]; dsimp [e]; rw [Equiv.symm_apply_apply, hBi]
        have hi2 : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hi2 with hi0 | hi1
        · have hd0 : 0 < d := by omega
          have hi_eq : i = ⟨0, hd0⟩ := Fin.ext hi0
          rw [hi_eq] at h1' h2'
          exact h0 ⟨by simpa [x0, hd0] using h1', by simpa [y0, hd0] using h2'⟩
        · have hd1 : 1 < d := by omega
          have hi_eq : i = ⟨1, hd1⟩ := Fin.ext hi1
          rw [hi_eq] at h1' h2'
          exact h1 ⟨by simpa [x1, hd1] using h1', by simpa [y1, hd1] using h2'⟩

/-- Attached-gadget `(k - 1)`-stability matching lemma for ALL `k ≥ 5` (down from `k ≥ 7`). -/
private theorem attached_k_minus_one_matching_of_ge_five {k : ℕ} (hk : 5 ≤ k)
    (r0 : Fin k → ℕ) (hr0_pos : ∀ b, 1 ≤ r0 b) (hr0_inj : Function.Injective r0)
    (rA : Fin k → Fin k → ℕ) (hrA_inj : ∀ a, Function.Injective (rA a))
    (rB : Fin k → Fin k → ℕ) (hrB_pos : ∀ b a, 1 ≤ rB b a) (hrB_inj : ∀ b, Function.Injective (rB b)) :
    ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
      3 ≤ r0 bstar ∧
      (∀ b : {b : Fin k // b ≠ bstar},
        ¬ (r0 b.1 ≤ 2 ∧ rB b.1 ⟨0, by omega⟩ = 1 ∧ rB b.1 (e.symm b).1 = k)) ∧
      (∀ a : {a : Fin k // a.val ≠ 0},
        ¬ (rB bstar a.1 ≤ 2 ∧ rA a.1 bstar = 1 ∧ rA a.1 (e a).1 = k)) ∧
      (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
        e a ≠ b →
        ¬ (rA a.1 b.1 = 1 ∧ rA a.1 (e a).1 = k ∧ rB b.1 a.1 = 1 ∧ rB b.1 (e.symm b).1 = k)) := by
  classical
  -- Step 1: Pick `bstar` maximizing `r0`, so `3 ≤ r0 bstar`.
  obtain ⟨bstar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) r0
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hr0_bstar : 3 ≤ r0 bstar := by
    by_contra hlt; push_neg at hlt
    have hsub : Finset.univ.image r0 ⊆ ({1, 2} : Finset ℕ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      have h1 := hr0_pos b
      have h2 := hmax b (Finset.mem_univ b)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hr0_inj, Finset.card_fin] at hc
    have h2 : ({1, 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  -- Step 2: Sets `A'`, `B'`, hot subsets `Ah`, `Bh`, worst maps `wA`, `wB`.
  let A' : Finset (Fin k) := Finset.univ.filter (fun a : Fin k ↦ a.val ≠ 0)
  let B' : Finset (Fin k) := Finset.univ.filter (fun b : Fin k ↦ b ≠ bstar)
  have hA'_card : A'.card = k - 1 := by
    have heq : A' = Finset.univ.erase ⟨0, by omega⟩ := by
      ext a; simp [A', Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hB'_card : B'.card = k - 1 := by
    have heq : B' = Finset.univ.erase bstar := by ext b; simp [B']
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let Ah : Finset (Fin k) := A'.filter (fun a ↦ rB bstar a ≤ 2)
  let Bh : Finset (Fin k) := B'.filter (fun b ↦ r0 b ≤ 2)
  have hAh_le : Ah.card ≤ 2 := by
    have hsub : Ah.image (rB bstar) ⊆ ({1, 2} : Finset ℕ) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have h1 := hrB_pos bstar a; have h2 := (Finset.mem_filter.mp ha).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (hrB_inj bstar)] at hc
    exact le_trans hc Finset.card_le_two
  have hBh_le : Bh.card ≤ 2 := by
    have hsub : Bh.image r0 ⊆ ({1, 2} : Finset ℕ) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      have h1 := hr0_pos b; have h2 := (Finset.mem_filter.mp hb).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hr0_inj] at hc
    exact le_trans hc Finset.card_le_two
  let wA : Fin k → Option (Fin k) := fun a ↦
    if h : ∃ b : Fin k, rA a b = k then some (Classical.choose h) else none
  let wB : Fin k → Option (Fin k) := fun b ↦
    if h : ∃ a : Fin k, rB b a = k then some (Classical.choose h) else none
  have hwA_eq : ∀ a b, rA a b = k → wA a = some b := fun a b h ↦ by
    have hex : ∃ b', rA a b' = k := ⟨b, h⟩
    simp only [wA, dif_pos hex, Option.some.injEq]
    exact hrA_inj a ((Classical.choose_spec hex).trans h.symm)
  have hwB_eq : ∀ b a, rB b a = k → wB b = some a := fun b a h ↦ by
    have hex : ∃ a', rB b a' = k := ⟨a, h⟩
    simp only [wB, dif_pos hex, Option.some.injEq]
    exact hrB_inj b ((Classical.choose_spec hex).trans h.symm)
  -- Step 3: Mutual rank-1 pairs `M1 ⊆ (A' \ Ah) × (B' \ Bh)`.
  let M1 : Finset (Fin k × Fin k) :=
    ((A' \ Ah) ×ˢ (B' \ Bh)).filter (fun p ↦ rA p.1 p.2 = 1 ∧ rB p.2 p.1 = 1)
  have hM1_fst_inj : Set.InjOn Prod.fst (M1 : Set (Fin k × Fin k)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hfst : p1.1 = p2.1 := heq
    rw [← hfst] at h2
    exact Prod.ext hfst (hrA_inj p1.1 (h1.1.trans h2.1.symm))
  have hM1_snd_inj : Set.InjOn Prod.snd (M1 : Set (Fin k × Fin k)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hsnd : p1.2 = p2.2 := heq
    rw [← hsnd] at h2
    exact Prod.ext (hrB_inj p1.2 (h1.2.trans h2.2.symm)) hsnd
  -- Choose `M0 ⊆ M1` to pre-match directly so that `A_rem = A' \ M0.image fst` has card `≥ 4`,
  -- and if `M0 ≠ M1` then `A_rem.card = 4`!
  let preCard : ℕ := min M1.card (k - 5)
  have hpre_le : preCard ≤ M1.card := Nat.min_le_left _ _
  obtain ⟨M0, hM0_sub, hM0_card⟩ := Finset.exists_subset_card_eq hpre_le
  let A0 : Finset (Fin k) := M0.image Prod.fst
  let B0 : Finset (Fin k) := M0.image Prod.snd
  have hA0_sub : A0 ⊆ A' \ Ah := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hM0_sub hp)).1).1
  have hB0_sub : B0 ⊆ B' \ Bh := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hM0_sub hp)).1).2
  have hA0_sub' : A0 ⊆ A' := fun a ha ↦ (Finset.mem_sdiff.mp (hA0_sub ha)).1
  have hB0_sub' : B0 ⊆ B' := fun b hb ↦ (Finset.mem_sdiff.mp (hB0_sub hb)).1
  have hA0_card : A0.card = preCard := by
    rw [Finset.card_image_of_injOn (hM1_fst_inj.mono (Finset.coe_subset.mpr hM0_sub)), hM0_card]
  have hB0_card : B0.card = preCard := by
    rw [Finset.card_image_of_injOn (hM1_snd_inj.mono (Finset.coe_subset.mpr hM0_sub)), hM0_card]
  let Arem : Finset (Fin k) := A' \ A0
  let Brem : Finset (Fin k) := B' \ B0
  have hArem_card : Arem.card = (k - 1) - preCard := by
    have := Finset.card_sdiff_add_card_eq_card hA0_sub'
    change Arem.card + A0.card = A'.card at this; omega
  have hBrem_card : Brem.card = (k - 1) - preCard := by
    have := Finset.card_sdiff_add_card_eq_card hB0_sub'
    change Brem.card + B0.card = B'.card at this; omega
  have hAh_rem : Ah ⊆ Arem := fun a ha ↦ Finset.mem_sdiff.mpr
    ⟨(Finset.mem_filter.mp ha).1, fun h0 ↦ (Finset.mem_sdiff.mp (hA0_sub h0)).2 ha⟩
  have hBh_rem : Bh ⊆ Brem := fun b hb ↦ Finset.mem_sdiff.mpr
    ⟨(Finset.mem_filter.mp hb).1, fun h0 ↦ (Finset.mem_sdiff.mp (hB0_sub h0)).2 hb⟩
  -- Build the matching `eRem : Arem ≃ Brem` (Case 1: `M0 = M1` via Hall; Case 2: `Arem.card = 4` via `size4_bij`).
  have heRem : ∃ eRem : {a // a ∈ Arem} ≃ {b // b ∈ Brem},
      (∀ a, a.1 ∈ Ah → wA a.1 ≠ some (eRem a).1) ∧
      (∀ b, b.1 ∈ Bh → wB b.1 ≠ some (eRem.symm b).1) ∧
      (∀ p (hp : p ∈ M1 \ M0), ¬ (wA p.1 = some (eRem ⟨p.1, by
          have hp1 := (Finset.mem_sdiff.mp hp).1
          have hpnot := (Finset.mem_sdiff.mp hp).2
          have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1, fun h0 ↦ ?_⟩
          rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
          exact hpnot ((hM1_fst_inj (hM0_sub hq0) hp1 hqeq) ▸ hq0)⟩).1 ∧
        wB p.2 = some (eRem.symm ⟨p.2, by
          have hp1 := (Finset.mem_sdiff.mp hp).1
          have hpnot := (Finset.mem_sdiff.mp hp).2
          have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1, fun h0 ↦ ?_⟩
          rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
          exact hpnot ((hM1_snd_inj (hM0_sub hq0) hp1 hqeq) ▸ hq0)⟩).1)) := by
    by_cases hM : M1.card ≤ k - 5
    · -- Case 1: `preCard = M1.card`, so `M0 = M1`, `M1 \ M0 = ∅`, and `Arem.card ≥ 4`!
      have hM0_eq : M0 = M1 := Finset.eq_of_subset_of_card_le hM0_sub (by omega)
      obtain ⟨eRem, hhall⟩ := hall_bij_worst_pair Arem Brem Ah Bh wA wB
        (by omega) (by omega) hAh_le hBh_le
      refine ⟨eRem, fun a ha ↦ (hhall a).1 ha, fun b hb ↦ ?_, fun p hp ↦ ?_⟩
      · have := (hhall (eRem.symm b)).2 (by simpa using hb)
        simpa using this
      · simp [hM0_eq] at hp
    · -- Case 2: `preCard = k - 5`, so `Arem.card = 4` and `Brem.card = 4`!
      have hA4 : Arem.card = 4 := by omega
      have hB4 : Brem.card = 4 := by omega
      let Mrem := M1 \ M0
      obtain ⟨ψ⟩ := Fintype.truncEquivFinOfCardEq (α := {p // p ∈ Mrem}) (n := Mrem.card) (by simp)
      let fA : Fin Mrem.card → Fin k := fun i ↦ (ψ.symm i).1.1
      let fB : Fin Mrem.card → Fin k := fun i ↦ (ψ.symm i).1.2
      have hfA_mem : ∀ i, fA i ∈ Arem := fun i ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i).2).1
        have hpnot := (Finset.mem_sdiff.mp (ψ.symm i).2).2
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1, fun h0 ↦ ?_⟩
        rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
        exact hpnot ((hM1_fst_inj (hM0_sub hq0) hp1 hqeq) ▸ hq0)
      have hfB_mem : ∀ i, fB i ∈ Brem := fun i ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i).2).1
        have hpnot := (Finset.mem_sdiff.mp (ψ.symm i).2).2
        have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hmem).1, fun h0 ↦ ?_⟩
        rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
        exact hpnot ((hM1_snd_inj (hM0_sub hq0) hp1 hqeq) ▸ hq0)
      have hfA_inj : Function.Injective fA := fun i1 i2 heq ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i1).2).1
        have hp2 := (Finset.mem_sdiff.mp (ψ.symm i2).2).1
        exact ψ.symm.injective (Subtype.ext (hM1_fst_inj hp1 hp2 heq))
      have hfB_inj : Function.Injective fB := fun i1 i2 heq ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i1).2).1
        have hp2 := (Finset.mem_sdiff.mp (ψ.symm i2).2).1
        exact ψ.symm.injective (Subtype.ext (hM1_snd_inj hp1 hp2 heq))
      have hfA_disj : ∀ i, fA i ∉ Ah := fun i ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i).2).1
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).2
      have hfB_disj : ∀ i, fB i ∉ Bh := fun i ↦ by
        have hp1 := (Finset.mem_sdiff.mp (ψ.symm i).2).1
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2).2
      have hwA_ne : ∀ i, wA (fA i) ≠ some (fB i) := fun i h ↦ by
        have hr : rA (fA i) (fB i) = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ψ.symm i).2).1).2.1
        dsimp only [wA] at h
        split_ifs at h with hex
        · have heq : Classical.choose hex = fB i := Option.some.inj h
          have hspec := Classical.choose_spec hex; rw [heq] at hspec; omega
      have hwB_ne : ∀ i, wB (fB i) ≠ some (fA i) := fun i h ↦ by
        have hr : rB (fB i) (fA i) = 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ψ.symm i).2).1).2.2
        dsimp only [wB] at h
        split_ifs at h with hex
        · have heq : Classical.choose hex = fA i := Option.some.inj h
          have hspec := Classical.choose_spec hex; rw [heq] at hspec; omega
      obtain ⟨eRem, hAh', hBh', hM'⟩ := size4_bij Arem Brem Ah Bh wA wB hA4 hB4
        hAh_rem hBh_rem hAh_le hBh_le Mrem.card fA fB hfA_mem hfB_mem hfA_inj hfB_inj
        hfA_disj hfB_disj hwA_ne hwB_ne
      refine ⟨eRem, hAh', hBh', fun p hp ↦ ?_⟩
      let i := ψ ⟨p, hp⟩
      have hi1 : fA i = p.1 := congrArg (fun x ↦ x.1.1) (ψ.symm_apply_apply ⟨p, hp⟩)
      have hi2 : fB i = p.2 := congrArg (fun x ↦ x.1.2) (ψ.symm_apply_apply ⟨p, hp⟩)
      rintro ⟨h1, h2⟩
      apply hM' i
      refine ⟨?_, ?_⟩
      · have hsub : (⟨fA i, hfA_mem i⟩ : {a // a ∈ Arem}) = ⟨p.1, hi1 ▸ hfA_mem i⟩ := Subtype.ext hi1
        rw [hsub]; exact (congrArg wA hi1).trans h1
      · have hsub : (⟨fB i, hfB_mem i⟩ : {b // b ∈ Brem}) = ⟨p.2, hi2 ▸ hfB_mem i⟩ := Subtype.ext hi2
        rw [hsub]; exact (congrArg wB hi2).trans h2
  -- Step 4: Glue `M0` (`A0 ≃ B0`) and `eRem` (`Arem ≃ Brem`) into `e : {a // a.val ≠ 0} ≃ {b // b ≠ bstar}`.
  obtain ⟨eRem, heRem_Ah, heRem_Bh, heRem_M⟩ := heRem
  have hM0_toB : ∀ a : Fin k, a ∈ A0 → ∃ b ∈ B0, (a, b) ∈ M0 := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨⟨a', b⟩, hp, rfl⟩
    exact ⟨b, Finset.mem_image.mpr ⟨(a', b), hp, rfl⟩, hp⟩
  have hM0_toA : ∀ b : Fin k, b ∈ B0 → ∃ a ∈ A0, (a, b) ∈ M0 := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨⟨a, b'⟩, hp, rfl⟩
    exact ⟨a, Finset.mem_image.mpr ⟨(a, b'), hp, rfl⟩, hp⟩
  let toFun : {a : Fin k // a.val ≠ 0} → {b : Fin k // b ≠ bstar} := fun a ↦
    if ha : a.1 ∈ A0 then
      ⟨Classical.choose (hM0_toB a.1 ha),
        (Finset.mem_filter.mp (hB0_sub' (Classical.choose_spec (hM0_toB a.1 ha)).1)).2⟩
    else
      ⟨(eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, ha⟩⟩).1,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eRem _).2).1).2⟩
  let invFun : {b : Fin k // b ≠ bstar} → {a : Fin k // a.val ≠ 0} := fun b ↦
    if hb : b.1 ∈ B0 then
      ⟨Classical.choose (hM0_toA b.1 hb),
        (Finset.mem_filter.mp (hA0_sub' (Classical.choose_spec (hM0_toA b.1 hb)).1)).2⟩
    else
      ⟨(eRem.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hb⟩⟩).1,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eRem.symm _).2).1).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro a; apply Subtype.ext; dsimp only [toFun, invFun]
    by_cases ha : a.1 ∈ A0
    · rw [dif_pos ha]
      have hspec := Classical.choose_spec (hM0_toB a.1 ha)
      rw [dif_pos hspec.1]
      have hspec2 := Classical.choose_spec (hM0_toA _ hspec.1)
      exact congrArg Prod.fst (hM1_snd_inj (hM0_sub hspec2.2) (hM0_sub hspec.2) rfl)
    · rw [dif_neg ha]
      have hnotB : (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, ha⟩⟩).1 ∉ B0 :=
        (Finset.mem_sdiff.mp (eRem _).2).2
      rw [dif_neg hnotB]
      change (eRem.symm (eRem _)).1 = a.1
      rw [eRem.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro b; apply Subtype.ext; dsimp only [toFun, invFun]
    by_cases hb : b.1 ∈ B0
    · rw [dif_pos hb]
      have hspec := Classical.choose_spec (hM0_toA b.1 hb)
      rw [dif_pos hspec.1]
      have hspec2 := Classical.choose_spec (hM0_toB _ hspec.1)
      exact congrArg Prod.snd (hM1_fst_inj (hM0_sub hspec2.2) (hM0_sub hspec.2) rfl)
    · rw [dif_neg hb]
      have hnotA : (eRem.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hb⟩⟩).1 ∉ A0 :=
        (Finset.mem_sdiff.mp (eRem.symm _).2).2
      rw [dif_neg hnotA]
      change (eRem (eRem.symm _)).1 = b.1
      rw [eRem.apply_symm_apply]
  let e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar} := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨bstar, e, hr0_bstar, ?_, ?_, ?_⟩
  · -- Condition 1: `b ∈ Bh` cannot get `rB b (e.symm b) = k`.
    intro b ⟨hr0b, _, hrbk⟩
    have hb_mem : b.1 ∈ Bh := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hr0b⟩
    have hb_not0 : b.1 ∉ B0 := fun h0 ↦ (Finset.mem_sdiff.mp (hB0_sub h0)).2 hb_mem
    have heinv : (e.symm b).1 = (eRem.symm ⟨b.1, hBh_rem hb_mem⟩).1 := by
      change (invFun b).1 = _; simp [invFun, dif_neg hb_not0]
    rw [heinv] at hrbk
    exact heRem_Bh ⟨b.1, hBh_rem hb_mem⟩ hb_mem (hwB_eq b.1 _ hrbk)
  · -- Condition 2: `a ∈ Ah` cannot get `rA a (e a) = k`.
    intro a ⟨hrba, _, hrak⟩
    have ha_mem : a.1 ∈ Ah := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, hrba⟩
    have ha_not0 : a.1 ∉ A0 := fun h0 ↦ (Finset.mem_sdiff.mp (hA0_sub h0)).2 ha_mem
    have hea : (e a).1 = (eRem ⟨a.1, hAh_rem ha_mem⟩).1 := by
      change (toFun a).1 = _; simp [toFun, dif_neg ha_not0]
    rw [hea] at hrak
    exact heRem_Ah ⟨a.1, hAh_rem ha_mem⟩ ha_mem (hwA_eq a.1 _ hrak)
  · -- Condition 3: mutual rank-1 `(a, b)` with `e a ≠ b` cannot have both `rA a (e a) = k` and `rB b (e.symm b) = k`.
    intro a b hne ⟨hrab, hrak, hrba, hrbk⟩
    by_cases ha_hot : a.1 ∈ Ah
    · have ha_not0 : a.1 ∉ A0 := fun h0 ↦ (Finset.mem_sdiff.mp (hA0_sub h0)).2 ha_hot
      have hea : (e a).1 = (eRem ⟨a.1, hAh_rem ha_hot⟩).1 := by
        change (toFun a).1 = _; simp [toFun, dif_neg ha_not0]
      rw [hea] at hrak
      exact heRem_Ah ⟨a.1, hAh_rem ha_hot⟩ ha_hot (hwA_eq a.1 _ hrak)
    by_cases hb_hot : b.1 ∈ Bh
    · have hb_not0 : b.1 ∉ B0 := fun h0 ↦ (Finset.mem_sdiff.mp (hB0_sub h0)).2 hb_hot
      have heinv : (e.symm b).1 = (eRem.symm ⟨b.1, hBh_rem hb_hot⟩).1 := by
        change (invFun b).1 = _; simp [invFun, dif_neg hb_not0]
      rw [heinv] at hrbk
      exact heRem_Bh ⟨b.1, hBh_rem hb_hot⟩ hb_hot (hwB_eq b.1 _ hrbk)
    -- So `(a.1, b.1) ∈ M1`!
    have hpM1 : (a.1, b.1) ∈ M1 := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, ha_hot⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hb_hot⟩⟩,
       ⟨hrab, hrba⟩⟩
    by_cases hpM0 : (a.1, b.1) ∈ M0
    · -- Pre-matched in `M0` ⇒ `e a = b`, contradicting `hne`!
      have ha0 : a.1 ∈ A0 := Finset.mem_image.mpr ⟨(a.1, b.1), hpM0, rfl⟩
      apply hne; apply Subtype.ext
      change (toFun a).1 = b.1; simp only [toFun, dif_pos ha0]
      have hspec := Classical.choose_spec (hM0_toB a.1 ha0)
      exact congrArg Prod.snd (hM1_fst_inj (hM0_sub hspec.2) (hM0_sub hpM0) rfl)
    · -- In `M1 \ M0`: `a.1 ∉ A0` and `b.1 ∉ B0`!
      have ha_not0 : a.1 ∉ A0 := fun h0 ↦ by
        rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
        exact hpM0 ((hM1_fst_inj (hM0_sub hq0) hpM1 hqeq) ▸ hq0)
      have hb_not0 : b.1 ∉ B0 := fun h0 ↦ by
        rcases Finset.mem_image.mp h0 with ⟨q, hq0, hqeq⟩
        exact hpM0 ((hM1_snd_inj (hM0_sub hq0) hpM1 hqeq) ▸ hq0)
      have hea : (e a).1 = (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, ha_not0⟩⟩).1 := by
        change (toFun a).1 = _; simp [toFun, dif_neg ha_not0]
      have heinv : (e.symm b).1 = (eRem.symm ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hb_not0⟩⟩).1 := by
        change (invFun b).1 = _; simp [invFun, dif_neg hb_not0]
      rw [hea] at hrak; rw [heinv] at hrbk
      exact heRem_M (a.1, b.1) (Finset.mem_sdiff.mpr ⟨hpM1, hpM0⟩)
        ⟨hwA_eq a.1 _ hrak, hwB_eq b.1 _ hrbk⟩

/-- Strict `(k - 1)`-stability on `compSepGraph k` for every `k ≥ 5` (sharp threshold `k = 5`, 243 vertices). -/
theorem graphBound_compSepGraph_strict_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    Roommates.GraphBound (compSepGraph k) (k - 1) := by
  classical
  intro p
  let z : Fin k := ⟨0, by omega⟩
  have h2k_pos : 0 < 2 * k - 2 := by omega
  -- Step 1: For each core vertex `i : Fin 3`, pick `bestRoot i` minimizing `p.rank (Sum.inl i) (root i t)`.
  have hbestRoot : ∀ i : Fin 3, ∃ t0 : Fin (2 * k - 2),
      p.rank (Sum.inl i) (Sum.inr (i, t0, Sum.inl z)) ≤ 3 := by
    intro i
    obtain ⟨t0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * k - 2)))
      (fun t ↦ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)))
      ⟨⟨0, h2k_pos⟩, Finset.mem_univ _⟩
    refine ⟨t0, ?_⟩
    -- At most 2 neighbors of `Sum.inl i` are NOT roots (namely the 2 other core vertices),
    -- so among the ranks `{1, 2, 3}`, at least one must be achieved by a root!
    by_contra hgt
    push_neg at hgt
    have hall_gt3 : ∀ t : Fin (2 * k - 2), 4 ≤ p.rank (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) :=
      fun t ↦ Nat.lt_of_lt_of_le hgt (hmin t (Finset.mem_univ t))
    have hdeg_i : (compSepGraph k).degree (Sum.inl i) = 2 * k :=
      compSepGraph_degree_core (by omega) i
    obtain ⟨w1, hw1_adj, hw1_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 1) (by omega) (by omega)
    obtain ⟨w2, hw2_adj, hw2_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 2) (by omega) (by omega)
    obtain ⟨w3, hw3_adj, hw3_r⟩ := p.exists_rank_eq (Sum.inl i) (r := 3) (by omega) (by omega)
    have hcore_of_le3 : ∀ w, (compSepGraph k).Adj (Sum.inl i) w →
        p.rank (Sum.inl i) w ≤ 3 → ∃ j : Fin 3, j ≠ i ∧ w = Sum.inl j := by
      intro w hadj hle
      cases w with
      | inl j => exact ⟨j, hadj.symm, rfl⟩
      | inr q =>
        rcases q with ⟨i', t', a | b⟩
        · rcases hadj with ⟨rfl, ha0⟩
          have haz : a = z := Fin.ext ha0; subst haz
          have := hall_gt3 t'; omega
        · exact False.elim hadj
    obtain ⟨j1, hj1_ne, rfl⟩ := hcore_of_le3 w1 hw1_adj (by omega)
    obtain ⟨j2, hj2_ne, rfl⟩ := hcore_of_le3 w2 hw2_adj (by omega)
    obtain ⟨j3, hj3_ne, rfl⟩ := hcore_of_le3 w3 hw3_adj (by omega)
    have h12 : j1 ≠ j2 := fun h ↦ by subst h; omega
    have h13 : j1 ≠ j3 := fun h ↦ by subst h; omega
    have h23 : j2 ≠ j3 := fun h ↦ by subst h; omega
    omega
  choose bestRoot hbestRoot_le using hbestRoot
  -- Step 2: For each `i : Fin 3`, apply `attached_k_minus_one_matching` to the attached gadget `(i, bestRoot i)`.
  have hatt_exists : ∀ i : Fin 3,
      ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
        3 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr bstar)) ∧
        (∀ b : {b : Fin k // b ≠ bstar},
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) ≤ 2 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl z)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)) = k)) ∧
        (∀ a : {a : Fin k // a.val ≠ 0},
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inr bstar)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) ≤ 2 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr bstar)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) = k)) ∧
        (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
          e a ≠ b →
          ¬ (p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) = k ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) = 1 ∧
             p.rank (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)) = k)) := by
    intro i
    let t := bestRoot i
    refine attached_k_minus_one_matching_of_ge_five hk
      (fun b ↦ p.rank (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b)))
      (fun b ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b1 b2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inr.inj (Prod.mk.inj h2).2)
      (fun a b ↦ p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)))
      (fun a b1 b2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inr.inj (Prod.mk.inj h2).2)
      (fun b a ↦ p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)))
      (fun b a ↦ p.rank_pos _ _ ⟨rfl, rfl⟩)
      (fun b a1 a2 h ↦ by
        have := p.rank_inj _ _ _ (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a1)) from ⟨rfl, rfl⟩)
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a2)) from ⟨rfl, rfl⟩) h
        injection this with h1; injection h1 with _ h2; exact Sum.inl.inj (Prod.mk.inj h2).2)
  choose bstar eAtt hbstar_ge hcondB hcondA hcondAB using hatt_exists
  -- Step 3: For each unattached gadget `(i, t)`, obtain a 1-stable matching on `K_{k,k}` via T1.7.
  let bipK : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y ↦ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
      symm := by intro x y h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      loopless := by rintro (a | b) h <;> simp at h }
  have hunatt_exists : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ μg : Matching (Fin k ⊕ Fin k),
        Roommates.IsAcceptable bipK μg ∧
        ∀ (a b : Fin k), μg.val (Sum.inl a) ≠ Sum.inr b →
          ¬ (p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) <
               p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, μg.val (Sum.inl a))) ∧
             p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) <
               p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, μg.val (Sum.inr b)))) := by
    intro i t
    let q : TieProfile bipK := ⟨fun x y ↦ p.rank (Sum.inr (i, t, x)) (Sum.inr (i, t, y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .dense
      (G := bipK) (fun x ↦ x.isLeft)
      (by rintro (a | b) (c | d) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2 ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .dense μg).mp hμg
    refine ⟨μg, hweak.1, fun a b hne ⟨ha_lt, hb_lt⟩ ↦ ?_⟩
    exact hweak.2 (Sum.inl a) (Sum.inr b) (Or.inl ⟨rfl, rfl⟩) hne
      ⟨by rcases hweak.1 (Sum.inl a) with hf | hadj_a
          · exact Or.inl hf
          · exact Or.inr ⟨hadj_a, ha_lt⟩,
       by rcases hweak.1 (Sum.inr b) with hf | hadj_b
          · exact Or.inl hf
          · exact Or.inr ⟨hadj_b, hb_lt⟩⟩
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_exists
  -- Step 4: Assemble the global matching `μ : Matching (CompSepV k)`!
  let f : CompSepV k → CompSepV k
    | Sum.inl i => Sum.inr (i, bestRoot i, Sum.inl z)
    | Sum.inr (i, t, x) =>
        if ht : t = bestRoot i then
          match x with
          | Sum.inl a =>
              if ha0 : a.val = 0 then Sum.inl i
              else Sum.inr (i, t, Sum.inr (eAtt i ⟨a, ha0⟩).1)
          | Sum.inr b =>
              if hbb : b = bstar i then Sum.inr (i, t, Sum.inr b)
              else Sum.inr (i, t, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)
        else Sum.inr (i, t, (μUnatt i t).val x)
  have hinv : Function.Involutive f := by
    intro u
    cases u with
    | inl i =>
      dsimp [f]; rw [if_pos rfl, dif_pos rfl]
    | inr q =>
      rcases q with ⟨i, t, x⟩
      by_cases ht : t = bestRoot i
      · cases x with
        | inl a =>
          dsimp [f]; rw [if_pos ht]
          by_cases ha0 : a.val = 0
          · rw [dif_pos ha0]; dsimp [f]; rw [ht]
            have ha_eq : z = a := Fin.ext ha0.symm
            rw [ha_eq]
          · rw [dif_neg ha0]; dsimp [f]; rw [if_pos ht]
            have hne : (eAtt i ⟨a, ha0⟩).1 ≠ bstar i := (eAtt i ⟨a, ha0⟩).2
            rw [dif_neg hne]
            have hsymm : ((eAtt i).symm ⟨(eAtt i ⟨a, ha0⟩).1, hne⟩).1 = a := by
              change ((eAtt i).symm (eAtt i ⟨a, ha0⟩)).1 = a
              rw [(eAtt i).symm_apply_apply]
            rw [hsymm]
        | inr b =>
          dsimp [f]; rw [if_pos ht]
          by_cases hbb : b = bstar i
          · rw [dif_pos hbb]; dsimp [f]; rw [if_pos ht, dif_pos hbb]
          · rw [dif_neg hbb]; dsimp [f]; rw [if_pos ht]
            have hne0 : ((eAtt i).symm ⟨b, hbb⟩).1.val ≠ 0 := ((eAtt i).symm ⟨b, hbb⟩).2
            rw [dif_neg hne0]
            have happ : (eAtt i ⟨((eAtt i).symm ⟨b, hbb⟩).1, hne0⟩).1 = b := by
              change (eAtt i ((eAtt i).symm ⟨b, hbb⟩)).1 = b
              rw [(eAtt i).apply_symm_apply]
            rw [happ]
      · dsimp [f]; rw [if_neg ht]; dsimp [f]; rw [if_neg ht, (μUnatt i t).2]
  let μ : Matching (CompSepV k) := ⟨⟨f, f, hinv, hinv⟩, hinv⟩
  refine ⟨μ, ?_, ?_⟩
  · -- Acceptability
    intro u
    cases u with
    | inl i => exact Or.inr ⟨rfl, rfl⟩
    | inr q =>
      rcases q with ⟨i, t, x⟩
      change f (Sum.inr (i, t, x)) = Sum.inr (i, t, x) ∨
        (compSepGraph k).Adj (Sum.inr (i, t, x)) (f (Sum.inr (i, t, x)))
      by_cases ht : t = bestRoot i
      · cases x with
        | inl a =>
          dsimp [f]; rw [if_pos ht]
          by_cases ha0 : a.val = 0
          · rw [dif_pos ha0]; exact Or.inr ⟨rfl, ha0⟩
          · rw [dif_neg ha0]; exact Or.inr ⟨rfl, rfl⟩
        | inr b =>
          dsimp [f]; rw [if_pos ht]
          by_cases hbb : b = bstar i
          · rw [dif_pos hbb]; exact Or.inl rfl
          · rw [dif_neg hbb]; exact Or.inr ⟨rfl, rfl⟩
      · dsimp [f]; rw [if_neg ht]
        rcases hμUnatt_acc i t x with hself | hadj
        · left; rw [hself]
        · right
          cases x with
          | inl a =>
            cases hm : (μUnatt i t).val (Sum.inl a) with
            | inl c => rw [hm] at hadj; simp [bipK] at hadj
            | inr b => exact ⟨rfl, rfl⟩
          | inr b =>
            cases hm : (μUnatt i t).val (Sum.inr b) with
            | inl a => exact ⟨rfl, rfl⟩
            | inr d => rw [hm] at hadj; simp [bipK] at hadj
  · -- No `(k - 1)`-blocking pair `(u, v)`!
    -- Helper: every core vertex `Sum.inl i` has `p.rank (Sum.inl i) (μ (Sum.inl i)) ≤ 3 ≤ k - 1`,
    -- hence can NEVER `(k - 1)`-block with ANY neighbor!
    have hcore_shield : ∀ (i : Fin 3) (w : CompSepV k), (compSepGraph k).Adj (Sum.inl i) w →
        ¬ (p.rank (Sum.inl i) w + (k - 1) ≤ p.rank (Sum.inl i) (μ.val (Sum.inl i))) := by
      intro i w hadj hle
      have h1 := p.rank_pos (Sum.inl i) w hadj
      have h2 : p.rank (Sum.inl i) (μ.val (Sum.inl i)) ≤ 3 := hbestRoot_le i
      omega
    -- Helper: inside an attached/unattached gadget `(i, t)`, check `(inl a, inr b)`.
    have hgad_no_block : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a b : Fin k),
        μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) →
        ¬ (p.rank (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) + (k - 1) ≤
             p.rank (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) ∧
           p.rank (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) + (k - 1) ≤
             p.rank (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b)))) := by
      intro i t a b hne ⟨ha_imp, hb_imp⟩
      by_cases ht : t = bestRoot i
      · subst ht
        have hda_pos : 1 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inl a)) (Sum.inr (i, bestRoot i, Sum.inr b)) :=
          p.rank_pos _ _ ⟨rfl, rfl⟩
        have hdb_pos : 1 ≤ p.rank (Sum.inr (i, bestRoot i, Sum.inr b)) (Sum.inr (i, bestRoot i, Sum.inl a)) :=
          p.rank_pos _ _ ⟨rfl, rfl⟩
        by_cases ha0 : a.val = 0
        · have haz : a = z := Fin.ext ha0; subst haz
          have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl z)) = Sum.inl i := by
            dsimp [μ, f]; rw [if_pos rfl, dif_pos rfl]
          rw [hμa] at ha_imp
          have hr_ai : p.rank (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ≤ k + 1 := by
            have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ⟨rfl, rfl⟩
            rw [compSepGraph_degree_gadA] at this; simpa using this
          by_cases hbb : b = bstar i
          · subst hbb
            have := hbstar_ge i; omega
          · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
                Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_neg hbb]
            rw [hμb] at hb_imp
            have hr_b_le : p.rank (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ≤ k := by
              have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ⟨rfl, rfl⟩
              rwa [compSepGraph_degree_gadB] at this
            exact hcondB i ⟨b, hbb⟩ ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl a)) =
              Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1) := by
            dsimp [μ, f]; rw [if_pos rfl, dif_neg ha0]
          rw [hμa] at ha_imp
          have hr_a_le : p.rank (Sum.inr (i, bestRoot i, Sum.inl a))
              (Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1)) ≤ k := by
            have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inl a))
              (Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1)) ⟨rfl, rfl⟩
            rw [compSepGraph_degree_gadA, if_neg ha0] at this; exact this
          by_cases hbb : b = bstar i
          · subst hbb
            have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) =
                Sum.inr (i, bestRoot i, Sum.inr (bstar i)) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_pos rfl]
            rw [hμb] at hb_imp
            have hr_bb : p.rank (Sum.inr (i, bestRoot i, Sum.inr (bstar i)))
                (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) = k + 1 := by
              rw [p.rank_self, compSepGraph_degree_gadB]
            exact hcondA i ⟨a, ha0⟩ ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
          · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
                Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
              dsimp [μ, f]; rw [if_pos rfl, dif_neg hbb]
            rw [hμb] at hb_imp
            have hr_b_le : p.rank (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ≤ k := by
              have := p.rank_le (Sum.inr (i, bestRoot i, Sum.inr b))
                (Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)) ⟨rfl, rfl⟩
              rwa [compSepGraph_degree_gadB] at this
            have hea_ne : eAtt i ⟨a, ha0⟩ ≠ ⟨b, hbb⟩ := by
              intro h; apply hne
              rw [hμa]; exact congrArg (fun x ↦ Sum.inr (i, bestRoot i, Sum.inr x.1)) h
            exact hcondAB i ⟨a, ha0⟩ ⟨b, hbb⟩ hea_ne
              ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · -- Unattached gadget `(i, t)`: `μUnatt i t` is 1-stable!
        have hμa : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inl a)) := by
          dsimp [μ, f]; rw [if_neg ht]
        have hμb : μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inr b)) := by
          dsimp [μ, f]; rw [if_neg ht]
        rw [hμa] at ha_imp hne; rw [hμb] at hb_imp
        have hne' : (μUnatt i t).val (Sum.inl a) ≠ Sum.inr b := fun h ↦ hne (by rw [h])
        exact hμUnatt_stab i t a b hne' ⟨by omega, by omega⟩
    intro u v ⟨hadj, hne, hu_imp, hv_imp⟩
    cases u with
    | inl i => exact hcore_shield i v hadj hu_imp
    | inr q =>
      rcases q with ⟨i, t, a | b⟩
      · cases v with
        | inl j => exact hcore_shield j (Sum.inr (i, t, Sum.inl a)) hadj.symm hv_imp
        | inr q2 =>
          rcases q2 with ⟨j, s, c' | b⟩
          · exact False.elim hadj
          · rcases hadj with ⟨rfl, rfl⟩
            exact hgad_no_block i t a b hne ⟨hu_imp, hv_imp⟩
      · cases v with
        | inl _ => exact False.elim hadj
        | inr q2 =>
          rcases q2 with ⟨j, s, a | d⟩
          · rcases hadj with ⟨rfl, rfl⟩
            have hne' : μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) :=
              fun h ↦ hne (by rw [← h, μ.2])
            exact hgad_no_block i t a b hne' ⟨hv_imp, hu_imp⟩
          · exact False.elim hadj


theorem graphThreshold_compSepGraph_le_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) ≤ k - 1 :=
  Roommates.graphThreshold_le (by omega) (graphBound_compSepGraph_strict_of_ge_five hk)

theorem tiesGraphThreshold_compSepGraph_dense_le_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    tiesGraphThreshold .dense (compSepGraph k) ≤ k - 1 := by
  rw [tiesGraphThreshold_dense_eq]
  exact graphThreshold_compSepGraph_le_of_ge_five hk

/-- Sharpened Corollary T1.12 (`5 ≤ k`): for every `k ≥ 5`,
`graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k)`
(at `k = 5`, a 243-vertex witness; `k = 4` fails). -/
theorem tiesGraphThreshold_compSepGraph_gap_ge_two_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    Roommates.graphThreshold (compSepGraph k) + 2 ≤ tiesGraphThreshold .comp (compSepGraph k) := by
  have h1 := graphThreshold_compSepGraph_le_of_ge_five hk
  have h2 := tiesGraphThreshold_compSepGraph_comp (by omega : 2 ≤ k)
  omega

end CompSepGeFiveMain

/-! ### Unbounded Separation `K_ties^comp - K_ties^midRank` on `compSepGraph k` -/

section CompMidUnbounded

/-- Elementary `midRank` lower-tail cardinality bound: in any finite neighborhood `N` with tier
function `tier`, at most `t - 1` neighbors satisfy `rankMid2 ≤ t`. -/
private lemma card_filter_rankMid2_le {α : Type*} [DecidableEq α]
    (N : Finset α) (tier : α → ℕ) (t : ℕ) :
    (N.filter (fun v ↦
      (1 + (N.filter (fun w ↦ tier w < tier v)).card) +
      (N.filter (fun w ↦ tier w ≤ tier v)).card ≤ t)).card ≤ t - 1 := by
  classical
  set S := N.filter (fun v ↦
    (1 + (N.filter (fun w ↦ tier w < tier v)).card) +
    (N.filter (fun w ↦ tier w ≤ tier v)).card ≤ t)
  by_cases hS : S.Nonempty
  · obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S tier hS
    have hsub : S ⊆ N.filter (fun w ↦ tier w ≤ tier v) := fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hvmax w hw⟩
    have hle1 : S.card ≤ (N.filter (fun w ↦ tier w ≤ tier v)).card := Finset.card_le_card hsub
    have hle2 := (Finset.mem_filter.mp hvS).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-- Elementary `midRank` upper-tail cardinality bound: in any finite neighborhood `N` with tier
function `tier`, at most `t - 1` neighbors satisfy `2 * |N| + 2 ≤ rankMid2 + t`. -/
private lemma card_filter_rankMid2_ge {α : Type*} [DecidableEq α]
    (N : Finset α) (tier : α → ℕ) (t : ℕ) :
    (N.filter (fun v ↦
      2 * N.card + 2 ≤
      ((1 + (N.filter (fun w ↦ tier w < tier v)).card) +
      (N.filter (fun w ↦ tier w ≤ tier v)).card) + t)).card ≤ t - 1 := by
  classical
  set S := N.filter (fun v ↦
    2 * N.card + 2 ≤
    ((1 + (N.filter (fun w ↦ tier w < tier v)).card) +
    (N.filter (fun w ↦ tier w ≤ tier v)).card) + t)
  by_cases hS : S.Nonempty
  · obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S tier hS
    set A := N.filter (fun w ↦ tier w < tier v)
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro w hwS hwA
      have h1 := hvmin w hwS
      have h2 := (Finset.mem_filter.mp hwA).2
      omega
    have hunion_sub : S ∪ A ⊆ N := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sum : S.card + A.card ≤ N.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    have hmax_le : (N.filter (fun w ↦ tier w ≤ tier v)).card ≤ N.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hge : 2 * N.card + 2 ≤ (1 + A.card + (N.filter (fun w ↦ tier w ≤ tier v)).card) + t :=
      (Finset.mem_filter.mp hvS).2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-- Attached-gadget `midRank` matching lemma (Unpopular-Vertex + Hall):
for any `g ≥ 1` and `16 * g * g ≤ k`, given `rankMid2` functions on an attached `K_{k, k}` gadget
satisfying the `midRank` cardinality bounds, there exist an unmatched `b* : Fin k` and a bijection
`e : {a // a.val ≠ 0} ≃ {b // b ≠ b*}` leaving zero `midRank` `(k - g)`-blocking pairs inside the gadget. -/
private theorem attached_midRank_gap_matching {k g : ℕ}
    (hg : 1 ≤ g) (hk : 16 * g * g ≤ k)
    (r0 : Fin k → ℕ) (rA : Fin k → Fin k → ℕ) (rB : Fin k → Fin k → ℕ)
    (hr0_hot : (Finset.univ.filter (fun b : Fin k ↦ r0 b ≤ 2 * g + 2)).card ≤ 2 * g + 1)
    (hrB_hot : ∀ b : Fin k, (Finset.univ.filter (fun a : Fin k ↦ rB b a ≤ 2 * g + 2)).card ≤ 2 * g + 1)
    (hrB_tempt : ∀ b : Fin k, (Finset.univ.filter (fun a : Fin k ↦ rB b a ≤ 2 * g)).card ≤ 2 * g - 1)
    (hrA_bad : ∀ a : Fin k, a.val ≠ 0 →
      (Finset.univ.filter (fun b : Fin k ↦ 2 * k + 2 ≤ rA a b + 2 * g)).card ≤ 2 * g - 1)
    (hrB_bad : ∀ b : Fin k,
      (Finset.univ.filter (fun a : Fin k ↦ 2 * k + 2 ≤ rB b a + 2 * g)).card ≤ 2 * g - 1)
    (hrA_pos : ∀ a : Fin k, a.val ≠ 0 → ∀ b, 2 ≤ rA a b)
    (hrB_pos : ∀ b a, 2 ≤ rB b a)
    (hrB_le : ∀ b a, rB b a ≤ 2 * k) :
    ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
      2 * g + 3 ≤ r0 bstar ∧
      (∀ b : {b : Fin k // b ≠ bstar}, r0 b.1 ≤ 2 * g + 2 → rB b.1 (e.symm b).1 + 2 * g < 2 * k + 2) ∧
      (∀ a : {a : Fin k // a.val ≠ 0}, rB bstar a.1 ≤ 2 * g + 2 → rA a.1 (e a).1 + 2 * g < 2 * k + 2) ∧
      (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
        ¬(rA a.1 b.1 + 2 * (k - g) ≤ rA a.1 (e a).1 ∧
          rB b.1 a.1 + 2 * (k - g) ≤ rB b.1 (e.symm b).1)) := by
  classical
  have hgg : g ≤ g * g := Nat.le_mul_self g
  have hk_ge_16g : 16 * g ≤ k := by nlinarith
  have hk_pos : 0 < k := by omega
  haveI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  have hbstar_ex : (Finset.univ.filter (fun b : Fin k ↦ ¬(r0 b ≤ 2 * g + 2))).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ Finset.univ.filter (fun b : Fin k ↦ r0 b ≤ 2 * g + 2) := by
      intro b _
      by_contra hnot
      have hmem : b ∈ Finset.univ.filter (fun b : Fin k ↦ ¬(r0 b ≤ 2 * g + 2)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)⟩
      rw [hempty] at hmem; exact Finset.notMem_empty b hmem
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨bstar, hbstar_mem⟩ := hbstar_ex
  have hr0_bstar : 2 * g + 3 ≤ r0 bstar := by
    have hnot := (Finset.mem_filter.mp hbstar_mem).2; omega
  let a0 : Fin k := ⟨0, hk_pos⟩
  let A' : Finset (Fin k) := Finset.univ.erase a0
  let B' : Finset (Fin k) := Finset.univ.erase bstar
  have hA'_card : A'.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
  have hB'_card : B'.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ bstar), Finset.card_univ, Fintype.card_fin]
  have hmem_A' : ∀ a : Fin k, a ∈ A' ↔ a.val ≠ 0 := fun a ↦ by
    simp only [A', Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h0 h ↦ h0 (congrArg Fin.val h)⟩
  have hmem_B' : ∀ b : Fin k, b ∈ B' ↔ b ≠ bstar := fun b ↦ by simp [B']
  let B_hot : Finset (Fin k) := B'.filter (fun b ↦ r0 b ≤ 2 * g + 2)
  let A_hot : Finset (Fin k) := A'.filter (fun a ↦ rB bstar a ≤ 2 * g + 2)
  have hB_hot_card : B_hot.card ≤ 2 * g + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) hr0_hot
  have hA_hot_card : A_hot.card ≤ 2 * g + 1 :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hrB_hot bstar)
  let badA : Fin k → Finset (Fin k) := fun a ↦ B'.filter (fun b ↦ 2 * k + 2 ≤ rA a b + 2 * g)
  let badB : Fin k → Finset (Fin k) := fun b ↦ A'.filter (fun a ↦ 2 * k + 2 ≤ rB b a + 2 * g)
  let temptB : Fin k → Finset (Fin k) := fun b ↦ A'.filter (fun a ↦ rB b a ≤ 2 * g)
  let badB_of_a : Fin k → Finset (Fin k) := fun a ↦ B'.filter (fun b ↦ 2 * k + 2 ≤ rB b a + 2 * g)
  have hbadA_card : ∀ a ∈ A', (badA a).card ≤ 2 * g - 1 := fun a ha ↦
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      (hrA_bad a ((hmem_A' a).mp ha))
  have hbadB_card : ∀ b ∈ B', (badB b).card ≤ 2 * g - 1 := fun b _ ↦
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hrB_bad b)
  have htemptB_card : ∀ b ∈ B', (temptB b).card ≤ 2 * g - 1 := fun b _ ↦
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) (hrB_tempt b)
  let thresh : ℕ := k / 2
  let A_unpop : Finset (Fin k) := A'.filter (fun a ↦ thresh < (badB_of_a a).card)
  have hA_unpop_card : A_unpop.card ≤ 4 * g - 3 := by
    have hsum_eq : ∑ a ∈ A', (badB_of_a a).card = ∑ b ∈ B', (badB b).card := by
      simp_rw [badB_of_a, badB, Finset.card_filter]
      rw [Finset.sum_comm]
    have hsum_ub : ∑ b ∈ B', (badB b).card ≤ (k - 1) * (2 * g - 1) := by
      calc ∑ b ∈ B', (badB b).card ≤ ∑ _b ∈ B', (2 * g - 1) := Finset.sum_le_sum hbadB_card
        _ = B'.card * (2 * g - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (k - 1) * (2 * g - 1) := by rw [hB'_card]
    have hsum_lb : A_unpop.card * (thresh + 1) ≤ ∑ a ∈ A', (badB_of_a a).card := by
      calc A_unpop.card * (thresh + 1)
          = ∑ _a ∈ A_unpop, (thresh + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ A_unpop, (badB_of_a a).card := by
            refine Finset.sum_le_sum (fun a ha ↦ ?_)
            have := (Finset.mem_filter.mp ha).2; omega
        _ ≤ ∑ a ∈ A', (badB_of_a a).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hprod : A_unpop.card * (thresh + 1) ≤ (k - 1) * (2 * g - 1) :=
      le_trans hsum_lb (hsum_eq ▸ hsum_ub)
    have h2t : k - 1 < 2 * (thresh + 1) := by omega
    have hstrict : A_unpop.card * (thresh + 1) < (4 * g - 2) * (thresh + 1) := by
      have h1 : (k - 1) * (2 * g - 1) < (2 * (thresh + 1)) * (2 * g - 1) :=
        Nat.mul_lt_mul_of_pos_right h2t (by omega)
      have h2 : (2 * (thresh + 1)) * (2 * g - 1) = (4 * g - 2) * (thresh + 1) := by
        have h4 : 4 * g - 2 = 2 * (2 * g - 1) := by omega
        rw [h4]; ring
      omega
    have hlt : A_unpop.card < 4 * g - 2 := Nat.lt_of_mul_lt_mul_right hstrict
    omega
  let avail : Fin k → Finset (Fin k) := fun a ↦ (B' \ B_hot) \ badA a
  have havail_card : ∀ a ∈ A_unpop, A_unpop.card ≤ (avail a).card := fun a ha ↦ by
    have ha' : a ∈ A' := (Finset.mem_filter.mp ha).1
    have h1 : B'.card ≤ ((B' \ B_hot).card) + B_hot.card := by
      have := Finset.card_sdiff_add_card_inter B' B_hot
      have hinter : (B' ∩ B_hot).card ≤ B_hot.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : (B' \ B_hot).card ≤ (avail a).card + (badA a).card := by
      have := Finset.card_sdiff_add_card_inter (B' \ B_hot) (badA a)
      have hinter : ((B' \ B_hot) ∩ badA a).card ≤ (badA a).card := Finset.card_le_card Finset.inter_subset_right
      change (B' \ B_hot).card ≤ ((B' \ B_hot) \ badA a).card + (badA a).card
      omega
    have hba := hbadA_card a ha'
    omega
  obtain ⟨fU, hfU_mem, hfU_inj⟩ := exists_greedy_inj_on_finset A_unpop avail havail_card
  let B_used : Finset (Fin k) := A_unpop.image fU
  have hB_used_card : B_used.card = A_unpop.card := Finset.card_image_of_injOn hfU_inj
  have hB_used_sub : B_used ⊆ B' := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hfU_mem a ha)).1).1
  let A_rem : Finset (Fin k) := A' \ A_unpop
  let B_rem : Finset (Fin k) := B' \ B_used
  have hA_unpop_sub : A_unpop ⊆ A' := Finset.filter_subset _ _
  have hA_rem_card : A_rem.card = k - 1 - A_unpop.card := by
    rw [Finset.card_sdiff_of_subset hA_unpop_sub, hA'_card]
  have hB_rem_card : B_rem.card = k - 1 - A_unpop.card := by
    rw [Finset.card_sdiff_of_subset hB_used_sub, hB'_card, hB_used_card]
  have hrem_eq : A_rem.card = B_rem.card := by omega
  let A_danger : Finset (Fin k) := A_hot ∪ B_used.biUnion temptB
  have hA_danger_card : A_danger.card ≤ (2 * g + 1) + A_unpop.card * (2 * g - 1) := by
    have hu : A_danger.card ≤ A_hot.card + (B_used.biUnion temptB).card := Finset.card_union_le A_hot (B_used.biUnion temptB)
    have hbi : (B_used.biUnion temptB).card ≤ ∑ b ∈ B_used, (temptB b).card := Finset.card_biUnion_le
    have hsum : ∑ b ∈ B_used, (temptB b).card ≤ B_used.card * (2 * g - 1) := by
      calc ∑ b ∈ B_used, (temptB b).card
          ≤ ∑ _b ∈ B_used, (2 * g - 1) := Finset.sum_le_sum (fun b hb ↦ htemptB_card b (hB_used_sub hb))
        _ = B_used.card * (2 * g - 1) := by rw [Finset.sum_const, smul_eq_mul]
    rw [hB_used_card] at hsum
    omega
  let R : Fin k → Fin k → Prop := fun a b ↦
    rB b a + 2 * g < 2 * k + 2 ∧ (a ∈ A_danger → rA a b + 2 * g < 2 * k + 2)
  let dA : ℕ := A_rem.card - (thresh + (2 * g - 1))
  let dB : ℕ := A_rem.card - ((2 * g - 1) + ((2 * g + 1) + A_unpop.card * (2 * g - 1)))
  have hsum_deg : A_rem.card ≤ dA + dB := by
    have hprod_le : A_unpop.card * (2 * g) ≤ (4 * g - 3) * (2 * g) :=
      Nat.mul_le_mul_right (2 * g) hA_unpop_card
    have hprod_eq : (4 * g - 3) * (2 * g) + 6 * g = 8 * g * g := by
      have h3 : 3 ≤ 4 * g := by omega
      zify [h3]; ring
    have h16 : 16 * g * g = 2 * (8 * g * g) := by ring
    have h8 : thresh + 8 * g * g ≤ k := by omega
    have hrem_ub : thresh + (2 * g - 1) + ((2 * g - 1) + ((2 * g + 1) + A_unpop.card * (2 * g - 1))) ≤ A_rem.card := by
      have h1 : A_unpop.card * (2 * g - 1) + A_unpop.card = A_unpop.card * (2 * g) := by
        have h2g : 2 * g = (2 * g - 1) + 1 := by omega
        calc A_unpop.card * (2 * g - 1) + A_unpop.card
            = A_unpop.card * ((2 * g - 1) + 1) := by ring
          _ = A_unpop.card * (2 * g) := by rw [← h2g]
      omega
    omega
  have hdegA : ∀ a ∈ A_rem, dA ≤ (B_rem.filter (R a)).card := fun a ha ↦ by
    have haA' : a ∈ A' := (Finset.mem_sdiff.mp ha).1
    have ha_not_unpop : a ∉ A_unpop := (Finset.mem_sdiff.mp ha).2
    have hbadB_a_le : (badB_of_a a).card ≤ thresh := by
      by_contra hgt; push_neg at hgt
      exact ha_not_unpop (Finset.mem_filter.mpr ⟨haA', hgt⟩)
    have hbadA_a_le : (badA a).card ≤ 2 * g - 1 := hbadA_card a haA'
    have hsub : B_rem \ (badB_of_a a ∪ badA a) ⊆ B_rem.filter (R a) := by
      intro b hb
      have hbrem := (Finset.mem_sdiff.mp hb).1
      have hbnot := (Finset.mem_sdiff.mp hb).2
      have hbB' : b ∈ B' := (Finset.mem_sdiff.mp hbrem).1
      have hnot1 : b ∉ badB_of_a a := fun h ↦ hbnot (Finset.mem_union_left _ h)
      have hnot2 : b ∉ badA a := fun h ↦ hbnot (Finset.mem_union_right _ h)
      refine Finset.mem_filter.mpr ⟨hbrem, ?_, fun _ ↦ ?_⟩
      · by_contra hle; push_neg at hle
        exact hnot1 (Finset.mem_filter.mpr ⟨hbB', hle⟩)
      · by_contra hle; push_neg at hle
        exact hnot2 (Finset.mem_filter.mpr ⟨hbB', hle⟩)
    have hle1 := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_add_card_inter B_rem (badB_of_a a ∪ badA a)
    have hinter : (B_rem ∩ (badB_of_a a ∪ badA a)).card ≤ (badB_of_a a ∪ badA a).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hunion := Finset.card_union_le (badB_of_a a) (badA a)
    omega
  have hdegB : ∀ b ∈ B_rem, dB ≤ (A_rem.filter (fun a ↦ R a b)).card := fun b hb ↦ by
    have hbB' : b ∈ B' := (Finset.mem_sdiff.mp hb).1
    have hbadB_b_le : (badB b).card ≤ 2 * g - 1 := hbadB_card b hbB'
    have hsub : A_rem \ (badB b ∪ A_danger) ⊆ A_rem.filter (fun a ↦ R a b) := by
      intro a ha
      have harem := (Finset.mem_sdiff.mp ha).1
      have hanot := (Finset.mem_sdiff.mp ha).2
      have haA' : a ∈ A' := (Finset.mem_sdiff.mp harem).1
      have hnot1 : a ∉ badB b := fun h ↦ hanot (Finset.mem_union_left _ h)
      have hnot2 : a ∉ A_danger := fun h ↦ hanot (Finset.mem_union_right _ h)
      refine Finset.mem_filter.mpr ⟨harem, ?_, fun hda ↦ False.elim (hnot2 hda)⟩
      by_contra hle; push_neg at hle
      exact hnot1 (Finset.mem_filter.mpr ⟨haA', hle⟩)
    have hle1 := Finset.card_le_card hsub
    have hdiff := Finset.card_sdiff_add_card_inter A_rem (badB b ∪ A_danger)
    have hinter : (A_rem ∩ (badB b ∪ A_danger)).card ≤ (badB b ∪ A_danger).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hunion := Finset.card_union_le (badB b) A_danger
    omega
  obtain ⟨eRem, heRem⟩ := exists_bij_of_min_deg_sum A_rem B_rem R hrem_eq dA dB hsum_deg hdegA hdegB
  let toFun : {a : Fin k // a.val ≠ 0} → {b : Fin k // b ≠ bstar} := fun a ↦
    if hu : a.1 ∈ A_unpop then
      ⟨fU a.1, (hmem_B' _).mp (hB_used_sub (Finset.mem_image_of_mem fU hu))⟩
    else
      ⟨(eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hu⟩⟩).1,
       (hmem_B' _).mp (Finset.mem_sdiff.mp (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hu⟩⟩).2).1⟩
  have htoFun_inj : Function.Injective toFun := by
    intro a₁ a₂ h
    by_cases h1 : a₁.1 ∈ A_unpop <;> by_cases h2 : a₂.1 ∈ A_unpop
    · simp only [toFun, dif_pos h1, dif_pos h2, Subtype.mk.injEq] at h
      exact Subtype.ext (hfU_inj h1 h2 h)
    · simp only [toFun, dif_pos h1, dif_neg h2, Subtype.mk.injEq] at h
      have hm1 : fU a₁.1 ∈ B_used := Finset.mem_image_of_mem fU h1
      have hm2 : (eRem ⟨a₂.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a₂.1).mpr a₂.2, h2⟩⟩).1 ∉ B_used :=
        (Finset.mem_sdiff.mp (eRem _).2).2
      rw [h] at hm1; exact False.elim (hm2 hm1)
    · simp only [toFun, dif_neg h1, dif_pos h2, Subtype.mk.injEq] at h
      have hm2 : fU a₂.1 ∈ B_used := Finset.mem_image_of_mem fU h2
      have hm1 : (eRem ⟨a₁.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a₁.1).mpr a₁.2, h1⟩⟩).1 ∉ B_used :=
        (Finset.mem_sdiff.mp (eRem _).2).2
      rw [← h] at hm2; exact False.elim (hm1 hm2)
    · simp only [toFun, dif_neg h1, dif_neg h2, Subtype.mk.injEq] at h
      have heq := congrArg Subtype.val (eRem.injective (Subtype.ext h))
      exact Subtype.ext heq
  have hcard_eq : Fintype.card {a : Fin k // a.val ≠ 0} = Fintype.card {b : Fin k // b ≠ bstar} := by
    have hc1 : Fintype.card {a : Fin k // a.val ≠ 0} = A'.card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp [hmem_A']
    have hc2 : Fintype.card {b : Fin k // b ≠ bstar} = B'.card := by
      rw [Fintype.card_subtype]; congr 1; ext b; simp [hmem_B']
    omega
  let e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar} :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, hcard_eq⟩)
  have he_unpop : ∀ (a : {a : Fin k // a.val ≠ 0}), a.1 ∈ A_unpop → (e a).1 = fU a.1 := fun a ha ↦ by
    change (toFun a).1 = fU a.1; simp [toFun, ha]
  have he_rem : ∀ (a : {a : Fin k // a.val ≠ 0}) (ha : a.1 ∉ A_unpop),
      (e a).1 = (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, ha⟩⟩).1 := fun a ha ↦ by
    change (toFun a).1 = _; simp [toFun, ha]
  have hunpop_goodA : ∀ (a : {a : Fin k // a.val ≠ 0}), a.1 ∈ A_unpop → rA a.1 (e a).1 + 2 * g < 2 * k + 2 := by
    intro a ha
    rw [he_unpop a ha]
    have hnot_bad : fU a.1 ∉ badA a.1 := (Finset.mem_sdiff.mp (hfU_mem a.1 ha)).2
    have hfB' : fU a.1 ∈ B' := hB_used_sub (Finset.mem_image_of_mem fU ha)
    by_contra hle; push_neg at hle
    exact hnot_bad (Finset.mem_filter.mpr ⟨hfB', hle⟩)
  have hBrem_R : ∀ (b : {b : Fin k // b ≠ bstar}), b.1 ∉ B_used →
      (e.symm b).1 ∉ A_unpop ∧ R (e.symm b).1 b.1 := by
    intro b hb_not
    set a := e.symm b
    have hea : e a = b := e.apply_symm_apply b
    have ha_not : a.1 ∉ A_unpop := by
      intro hau
      have hb_eq : b.1 = fU a.1 := by rw [← hea, he_unpop a hau]
      exact hb_not (hb_eq ▸ Finset.mem_image_of_mem fU hau)
    refine ⟨ha_not, ?_⟩
    have hb_eq : b.1 = (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, ha_not⟩⟩).1 := by
      rw [← hea, he_rem a ha_not]
    rw [hb_eq]; exact heRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, ha_not⟩⟩
  refine ⟨bstar, e, hr0_bstar, ?_, ?_, ?_⟩
  · intro b hr0b
    have hb_not_used : b.1 ∉ B_used := by
      intro hbu
      rcases Finset.mem_image.mp hbu with ⟨a, ha, hfa⟩
      have hnot_hot : fU a ∉ B_hot := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hfU_mem a ha)).1).2
      rw [hfa] at hnot_hot
      exact hnot_hot (Finset.mem_filter.mpr ⟨(hmem_B' b.1).mpr b.2, hr0b⟩)
    exact (hBrem_R b hb_not_used).2.1
  · intro a hrBa
    by_cases hau : a.1 ∈ A_unpop
    · exact hunpop_goodA a hau
    · rw [he_rem a hau]
      have hR := heRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hau⟩⟩
      exact hR.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hmem_A' a.1).mpr a.2, hrBa⟩))
  · intro a b ⟨hA_imp, hB_imp⟩
    by_cases hb_used : b.1 ∈ B_used
    · by_cases hau : a.1 ∈ A_unpop
      · have hgood := hunpop_goodA a hau
        have hpos := hrA_pos a.1 a.2 b.1
        omega
      · by_cases htempt : rB b.1 a.1 ≤ 2 * g
        · have hda : a.1 ∈ A_danger :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨b.1, hb_used, Finset.mem_filter.mpr ⟨(hmem_A' a.1).mpr a.2, htempt⟩⟩)
          have hR := heRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hau⟩⟩
          have hgood : rA a.1 (eRem ⟨a.1, Finset.mem_sdiff.mpr ⟨(hmem_A' a.1).mpr a.2, hau⟩⟩).1 + 2 * g < 2 * k + 2 :=
            hR.2 hda
          rw [he_rem a hau] at hA_imp
          have hpos := hrA_pos a.1 a.2 b.1
          omega
        · have hle := hrB_le b.1 (e.symm b).1
          omega
    · have hR := (hBrem_R b hb_used).2.1
      have hpos := hrB_pos b.1 a.1
      omega

private lemma rankMid2_le_of_tier_le {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v w : α}
    (huv : G.Adj u v) (huw : G.Adj u w) (ht : p.tier u v ≤ p.tier u w) :
    p.rankMid2 u v ≤ p.rankMid2 u w := by
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos huv, if_pos huw]
  have h1 : ((G.neighborFinset u).filter fun x ↦ p.tier u x < p.tier u v) ⊆
      (G.neighborFinset u).filter fun x ↦ p.tier u x < p.tier u w :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 ht⟩
  have h2 : ((G.neighborFinset u).filter fun x ↦ p.tier u x ≤ p.tier u v) ⊆
      (G.neighborFinset u).filter fun x ↦ p.tier u x ≤ p.tier u w :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2 ht⟩
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  omega

private lemma tier_lt_of_rankMid2_lt {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v w : α}
    (huv : G.Adj u v) (huw : G.Adj u w) (hlt : p.rankMid2 u v < p.rankMid2 u w) :
    p.tier u v < p.tier u w := by
  by_contra hle
  push_neg at hle
  have := rankMid2_le_of_tier_le p huw huv hle
  omega

private lemma card_filter_rankMid2_le_of_inj {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (u : α) {k : ℕ}
    (φ : Fin k → α) (hinj : Function.Injective φ) (hadj : ∀ x, G.Adj u (φ x)) (t : ℕ) :
    (Finset.univ.filter (fun x : Fin k ↦ p.rankMid2 u (φ x) ≤ t)).card ≤ t - 1 := by
  classical
  let N := G.neighborFinset u
  let S := Finset.univ.filter (fun x : Fin k ↦ p.rankMid2 u (φ x) ≤ t)
  have hsub : S.image φ ⊆ N.filter (fun v ↦
      (1 + (N.filter (fun w ↦ p.tier u w < p.tier u v)).card) +
      (N.filter (fun w ↦ p.tier u w ≤ p.tier u v)).card ≤ t) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have hle := (Finset.mem_filter.mp hx).2
    unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax at hle
    simp only [if_pos (hadj x)] at hle
    exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u (φ x)).mpr (hadj x), hle⟩
  calc S.card = (S.image φ).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ t - 1 := card_filter_rankMid2_le N (p.tier u) t

private lemma card_filter_rankMid2_ge_of_inj {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) (u : α) {k : ℕ}
    (hdeg : G.degree u = k) (φ : Fin k → α) (hinj : Function.Injective φ) (hadj : ∀ x, G.Adj u (φ x)) (t : ℕ) :
    (Finset.univ.filter (fun x : Fin k ↦ 2 * k + 2 ≤ p.rankMid2 u (φ x) + t)).card ≤ t - 1 := by
  classical
  let N := G.neighborFinset u
  have hNcard : N.card = k := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  let S := Finset.univ.filter (fun x : Fin k ↦ 2 * k + 2 ≤ p.rankMid2 u (φ x) + t)
  have hsub : S.image φ ⊆ N.filter (fun v ↦
      2 * N.card + 2 ≤
      ((1 + (N.filter (fun w ↦ p.tier u w < p.tier u v)).card) +
      (N.filter (fun w ↦ p.tier u w ≤ p.tier u v)).card) + t) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have hge := (Finset.mem_filter.mp hx).2
    unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax at hge
    simp only [if_pos (hadj x)] at hge
    rw [hNcard]
    exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u (φ x)).mpr (hadj x), hge⟩
  calc S.card = (S.image φ).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ t - 1 := card_filter_rankMid2_ge N (p.tier u) t

/-- **Theorem T1.18(a) (Unbounded `comp - midRank` gap upper bound):**
For every `g ≥ 1` and `16 * g * g ≤ k`, `compSepGraph k` admits a `midRank` `(k - g)`-stable
matching for every tie profile. -/
theorem tieGraphBound_compSepGraph_midRank_gap {k g : ℕ}
    (hg : 1 ≤ g) (hk : 16 * g * g ≤ k) :
    TieGraphBound .midRank (compSepGraph k) (k - g) := by
  classical
  intro p
  have hgg : g ≤ g * g := Nat.le_mul_self g
  have hk_ge_16g : 16 * g ≤ k := by nlinarith
  have hk_pos : 0 < k := by omega
  have h2k_pos : 0 < 2 * k - 2 := by omega
  let z : Fin k := ⟨0, hk_pos⟩
  let k' : ℕ := k - g
  have hk'_ge2 : 2 ≤ k' := by omega
  -- Step 1: For each core `i`, pick `bestRoot i` minimizing `tier` among all `2 * k - 2` roots.
  have hbest_ex : ∀ i : Fin 3, ∃ t : Fin (2 * k - 2),
      ∀ t' : Fin (2 * k - 2),
        p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) ≤
        p.tier (Sum.inl i) (Sum.inr (i, t', Sum.inl z)) := fun i ↦ by
    obtain ⟨t, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * k - 2)))
      (fun t ↦ p.tier (Sum.inl i) (Sum.inr (i, t, Sum.inl z))) ⟨⟨0, h2k_pos⟩, Finset.mem_univ _⟩
    exact ⟨t, fun t' ↦ hmin t' (Finset.mem_univ t')⟩
  choose bestRoot hbestRoot using hbest_ex
  -- Core rank bound: if core `i` strictly prefers core `j` over `bestRoot i`, then `rankMid2 i j ≤ 4`.
  have hcore_le4 : ∀ (i j : Fin 3), i ≠ j →
      p.rankMid2 (Sum.inl i) (Sum.inl j) < p.rankMid2 (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) →
      p.rankMid2 (Sum.inl i) (Sum.inl j) ≤ 4 := by
    intro i j hij hlt
    have hadj_ij : (compSepGraph k).Adj (Sum.inl i) (Sum.inl j) := hij
    have hadj_ir : (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) := ⟨rfl, rfl⟩
    have ht_lt := tier_lt_of_rankMid2_lt p hadj_ij hadj_ir hlt
    have hmax_le : p.rankMax (Sum.inl i) (Sum.inl j) ≤ 2 := by
      unfold TieProfile.rankMax
      rw [if_pos hadj_ij]
      have hsub : ((compSepGraph k).neighborFinset (Sum.inl i)).filter
          (fun w ↦ p.tier (Sum.inl i) w ≤ p.tier (Sum.inl i) (Sum.inl j)) ⊆
          (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        intro w hw
        have ⟨hwN, hwle⟩ := Finset.mem_filter.mp hw
        have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
        rcases w with c | ⟨i', t', a | b⟩
        · exact Finset.mem_map.mpr ⟨c, Finset.mem_erase.mpr ⟨hwadj.symm, Finset.mem_univ c⟩, rfl⟩
        · rcases hwadj with ⟨rfl, ha0⟩
          have haz : a = z := Fin.ext ha0
          subst haz
          have hbr := hbestRoot i t'
          omega
        · exact False.elim hwadj
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hc
      exact hc
    have hcm := rankComp_le_rankMax_adj p hadj_ij
    unfold TieProfile.rankMid2
    omega
  -- Decide core matching: either pair two mutually blocking cores `(i₀, j₀)` or attach all 3 cores.
  let corePairPref (i j : Fin 3) : Prop :=
    i ≠ j ∧
    p.rankMid2 (Sum.inl i) (Sum.inl j) + 2 * k' ≤ p.rankMid2 (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) ∧
    p.rankMid2 (Sum.inl j) (Sum.inl i) + 2 * k' ≤ p.rankMid2 (Sum.inl j) (Sum.inr (j, bestRoot j, Sum.inl z))
  have hcm_ex : ∃ cm : Fin 3 → Option (Fin 3),
      (∀ i j, cm i = some j ↔ cm j = some i) ∧
      (∀ i, cm i ≠ some i) ∧
      (∀ i j, cm i = some j → p.rankMid2 (Sum.inl i) (Sum.inl j) ≤ 4) ∧
      (∀ i j, i ≠ j → cm i = none → cm j = none → ¬ corePairPref i j) := by
    by_cases hpair : ∃ i j : Fin 3, corePairPref i j
    · obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := hpair
      let cm : Fin 3 → Option (Fin 3) := fun x ↦
        if x = i₀ then some j₀ else if x = j₀ then some i₀ else none
      refine ⟨cm, ?_, ?_, ?_, ?_⟩
      · intro i j; dsimp only [cm]
        by_cases h1 : i = i₀ <;> by_cases h2 : i = j₀ <;> by_cases h3 : j = i₀ <;> by_cases h4 : j = j₀ <;>
          simp_all [eq_comm]
      · intro i h; dsimp only [cm] at h
        by_cases h1 : i = i₀
        · rw [if_pos h1] at h; cases h; exact hij₀ h1.symm
        · rw [if_neg h1] at h
          by_cases h2 : i = j₀
          · rw [if_pos h2] at h; cases h; exact hij₀ h2
          · rw [if_neg h2] at h; cases h
      · intro i j h; dsimp only [cm] at h
        by_cases h1 : i = i₀
        · rw [if_pos h1] at h; rw [h1, ← Option.some.inj h]; exact hcore_le4 i₀ j₀ hij₀ (by omega)
        · rw [if_neg h1] at h
          by_cases h2 : i = j₀
          · rw [if_pos h2] at h; rw [h2, ← Option.some.inj h]; exact hcore_le4 j₀ i₀ hij₀.symm (by omega)
          · rw [if_neg h2] at h; cases h
      · intro i j hij hni hnj
        dsimp only [cm] at hni hnj
        have hi1 : i ≠ i₀ := by intro h; rw [if_pos h] at hni; cases hni
        have hi2 : i ≠ j₀ := by intro h; rw [if_neg hi1, if_pos h] at hni; cases hni
        have hj1 : j ≠ i₀ := by intro h; rw [if_pos h] at hnj; cases hnj
        have hj2 : j ≠ j₀ := by intro h; rw [if_neg hj1, if_pos h] at hnj; cases hnj
        omega
    · push_neg at hpair
      exact ⟨fun _ ↦ none, by simp, by simp, by simp, fun i j _ _ _ ↦ hpair i j⟩
  obtain ⟨cm, hcm_symm, hcm_ne, hcm_le4, hcm_none⟩ := hcm_ex
  -- Step 2: Attached gadget matching for each core `i` on `bestRoot i`.
  have hatt_ex : ∀ i : Fin 3,
      ∃ (bstar : Fin k) (e : {a : Fin k // a.val ≠ 0} ≃ {b : Fin k // b ≠ bstar}),
        2 * g + 3 ≤ p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr bstar)) ∧
        (∀ b : {b : Fin k // b ≠ bstar},
          p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) ≤ 2 * g + 2 →
          p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)) + 2 * g < 2 * k + 2) ∧
        (∀ a : {a : Fin k // a.val ≠ 0},
          p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inr bstar)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) ≤ 2 * g + 2 →
          p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) + 2 * g < 2 * k + 2) ∧
        (∀ (a : {a : Fin k // a.val ≠ 0}) (b : {b : Fin k // b ≠ bstar}),
          ¬(p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr b.1)) + 2 * k' ≤
              p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl a.1)) (Sum.inr (i, bestRoot i, Sum.inr (e a).1)) ∧
            p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl a.1)) + 2 * k' ≤
              p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inr b.1)) (Sum.inr (i, bestRoot i, Sum.inl (e.symm b).1)))) := by
    intro i
    let t := bestRoot i
    refine attached_midRank_gap_matching hg hk
      (fun b ↦ p.rankMid2 (Sum.inr (i, t, Sum.inl z)) (Sum.inr (i, t, Sum.inr b)))
      (fun a b ↦ p.rankMid2 (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)))
      (fun b a ↦ p.rankMid2 (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)))
      (card_filter_rankMid2_le_of_inj p (Sum.inr (i, t, Sum.inl z))
        (fun b ↦ Sum.inr (i, t, Sum.inr b)) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ ⟨rfl, rfl⟩) (2 * g + 2))
      (fun b ↦ card_filter_rankMid2_le_of_inj p (Sum.inr (i, t, Sum.inr b))
        (fun a ↦ Sum.inr (i, t, Sum.inl a)) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ ⟨rfl, rfl⟩) (2 * g + 2))
      (fun b ↦ card_filter_rankMid2_le_of_inj p (Sum.inr (i, t, Sum.inr b))
        (fun a ↦ Sum.inr (i, t, Sum.inl a)) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ ⟨rfl, rfl⟩) (2 * g))
      (fun a ha0 ↦ card_filter_rankMid2_ge_of_inj p (Sum.inr (i, t, Sum.inl a))
        (by rw [compSepGraph_degree_gadA, if_neg ha0])
        (fun b ↦ Sum.inr (i, t, Sum.inr b)) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ ⟨rfl, rfl⟩) (2 * g))
      (fun b ↦ card_filter_rankMid2_ge_of_inj p (Sum.inr (i, t, Sum.inr b))
        (compSepGraph_degree_gadB i t b)
        (fun a ↦ Sum.inr (i, t, Sum.inl a)) (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ ⟨rfl, rfl⟩) (2 * g))
      (fun a _ b ↦ scaleK_one_le_rank_adj .midRank p
        (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) from ⟨rfl, rfl⟩))
      (fun b a ↦ scaleK_one_le_rank_adj .midRank p
        (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) from ⟨rfl, rfl⟩))
      (fun b a ↦ by
        have h := rank_adj_le_scale_deg .midRank p
          (show (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) from ⟨rfl, rfl⟩)
        rw [compSepGraph_degree_gadB] at h; exact h)
  choose bstar eAtt hbstar_ge hcondB hcondA hcondAB using hatt_ex
  -- Step 3: Unattached gadgets get a weakly stable matching on `K_{k, k}` via T1.7.
  let bipK : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y ↦ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)
      symm := by intro x y h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]
      loopless := by rintro (a | b) h <;> simp at h }
  have hunatt_ex : ∀ (i : Fin 3) (t : Fin (2 * k - 2)),
      ∃ μg : Matching (Fin k ⊕ Fin k),
        Roommates.IsAcceptable bipK μg ∧
        ∀ (a b : Fin k), μg.val (Sum.inl a) ≠ Sum.inr b →
          ¬(p.rankMid2 (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) <
              p.rankMid2 (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, μg.val (Sum.inl a))) ∧
            p.rankMid2 (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) <
              p.rankMid2 (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, μg.val (Sum.inr b)))) := by
    intro i t
    let q : TieProfile bipK := ⟨fun x y ↦ p.tier (Sum.inr (i, t, x)) (Sum.inr (i, t, y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .midRank (G := bipK) (fun x ↦ x.isLeft)
      (by rintro (a | b) (c | d) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp at h1 h2 ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .midRank μg).mp hμg
    refine ⟨μg, hweak.1, fun a b hne ⟨ha_lt, hb_lt⟩ ↦ hweak.2 (Sum.inl a) (Sum.inr b) (Or.inl ⟨rfl, rfl⟩) hne ⟨?_, ?_⟩⟩
    · rcases hweak.1 (Sum.inl a) with hf | hadj
      · exact Or.inl hf
      · right; refine ⟨hadj, ?_⟩
        have hadjG : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, μg.val (Sum.inl a))) := by
          cases h2 : μg.val (Sum.inl a) with
          | inl _ => rw [h2] at hadj; simp [bipK] at hadj
          | inr _ => exact ⟨rfl, rfl⟩
        exact tier_lt_of_rankMid2_lt p ⟨rfl, rfl⟩ hadjG ha_lt
    · rcases hweak.1 (Sum.inr b) with hf | hadj
      · exact Or.inl hf
      · right; refine ⟨hadj, ?_⟩
        have hadjG : (compSepGraph k).Adj (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, μg.val (Sum.inr b))) := by
          cases h2 : μg.val (Sum.inr b) with
          | inl _ => exact ⟨rfl, rfl⟩
          | inr _ => rw [h2] at hadj; simp [bipK] at hadj
        exact tier_lt_of_rankMid2_lt p ⟨rfl, rfl⟩ hadjG hb_lt
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_ex
  -- Step 4: Assemble global matching `μ` and verify `midRank` `k'`-stability.
  let f : CompSepV k → CompSepV k
    | Sum.inl i =>
      match cm i with
      | some j => Sum.inl j
      | none => Sum.inr (i, bestRoot i, Sum.inl z)
    | Sum.inr (i, t, x) =>
      if cm i = none ∧ t = bestRoot i then
        match x with
        | Sum.inl a =>
          if ha0 : a.val = 0 then Sum.inl i else Sum.inr (i, t, Sum.inr (eAtt i ⟨a, ha0⟩).1)
        | Sum.inr b =>
          if hbb : b = bstar i then Sum.inr (i, t, Sum.inr b)
          else Sum.inr (i, t, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1)
      else Sum.inr (i, t, (μUnatt i t).val x)
  have hinv : Function.Involutive f := by
    intro u; rcases u with i | ⟨i, t, a | b⟩
    · cases hci : cm i with
      | some j =>
        have hcj : cm j = some i := (hcm_symm i j).mp hci
        simp [f, hci, hcj]
      | none =>
        simp [f, hci, z]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩
        by_cases ha0 : a.val = 0
        · have haz : a = z := Fin.ext ha0
          subst haz; simp [f, hci, z]
        · have hne := (eAtt i ⟨a, ha0⟩).2
          simp only [f, hci, and_self, ↓reduceIte, dif_neg ha0, dif_neg hne]
          have hv : ((eAtt i).symm ⟨(eAtt i ⟨a, ha0⟩).1, hne⟩).1 = a :=
            congrArg Subtype.val ((eAtt i).symm_apply_apply ⟨a, ha0⟩)
          rw [hv]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩
        by_cases hbb : b = bstar i
        · simp [f, hci, hbb]
        · have hne := ((eAtt i).symm ⟨b, hbb⟩).2
          simp only [f, hci, and_self, ↓reduceIte, dif_neg hbb, dif_neg hne]
          have hv : (eAtt i ⟨((eAtt i).symm ⟨b, hbb⟩).1, hne⟩).1 = b :=
            congrArg Subtype.val ((eAtt i).apply_symm_apply ⟨b, hbb⟩)
          rw [hv]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
  let μ : Matching (CompSepV k) := ⟨hinv.toPerm f, hinv⟩
  have hμ_eq : ∀ v, μ.val v = f v := fun _ ↦ rfl
  have hacc : Roommates.IsAcceptable (compSepGraph k) μ := by
    intro u; rw [hμ_eq]; rcases u with i | ⟨i, t, a | b⟩
    · cases hci : cm i with
      | some j =>
        right; simp only [f, hci]
        intro hij; subst hij; exact hcm_ne i hci
      | none =>
        right; simp only [f, hci]; exact ⟨rfl, rfl⟩
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · by_cases ha0 : a.val = 0
        · right; simp only [f, if_pos hct, dif_pos ha0]; exact ⟨rfl, ha0⟩
        · right; simp only [f, if_pos hct, dif_neg ha0]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg hct]
        rcases hμUnatt_acc i t (Sum.inl a) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inl a) with
          | inl _ => rw [h2] at h; simp [bipK] at h
          | inr _ => exact ⟨rfl, rfl⟩
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · by_cases hbb : b = bstar i
        · left; simp only [f, if_pos hct, dif_pos hbb]
        · right; simp only [f, if_pos hct, dif_neg hbb]; exact ⟨rfl, rfl⟩
      · simp only [f, if_neg hct]
        rcases hμUnatt_acc i t (Sum.inr b) with h | h
        · left; rw [h]
        · right; cases h2 : (μUnatt i t).val (Sum.inr b) with
          | inl _ => exact ⟨rfl, rfl⟩
          | inr _ => rw [h2] at h; simp [bipK] at h
  -- Core-root non-blocking: core `i` never `midRank` `k'`-blocks with any root `(i, t, inl a)`.
  have hcore_no_root : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a : Fin k), a.val = 0 →
      ¬(p.rankMid2 (Sum.inl i) (Sum.inr (i, t, Sum.inl a)) + 2 * k' ≤
        p.rankMid2 (Sum.inl i) (μ.val (Sum.inl i))) := by
    intro i t a ha0 hgain
    have haz : a = z := Fin.ext ha0
    subst haz
    rw [hμ_eq] at hgain
    cases hci : cm i with
    | some j =>
      simp only [f, hci] at hgain
      have hle4 := hcm_le4 i j hci
      have hpos : 2 ≤ p.rankMid2 (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) :=
        scaleK_one_le_rank_adj .midRank p (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) from ⟨rfl, rfl⟩)
      omega
    | none =>
      simp only [f, hci] at hgain
      have hle := rankMid2_le_of_tier_le p
        (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, Sum.inl z)) from ⟨rfl, rfl⟩)
        (show (compSepGraph k).Adj (Sum.inl i) (Sum.inr (i, t, Sum.inl z)) from ⟨rfl, rfl⟩)
        (hbestRoot i t)
      omega
  -- Core-core non-blocking: no two cores `(i, j)` `midRank` `k'`-block.
  have hcore_no_core : ∀ (i j : Fin 3), i ≠ j →
      ¬(p.rankMid2 (Sum.inl i) (Sum.inl j) + 2 * k' ≤ p.rankMid2 (Sum.inl i) (μ.val (Sum.inl i)) ∧
        p.rankMid2 (Sum.inl j) (Sum.inl i) + 2 * k' ≤ p.rankMid2 (Sum.inl j) (μ.val (Sum.inl j))) := by
    intro i j hij ⟨hi_imp, hj_imp⟩
    rw [hμ_eq] at hi_imp hj_imp
    cases hci : cm i with
    | some i' =>
      simp only [f, hci] at hi_imp
      have hle4 := hcm_le4 i i' hci
      have hpos : 2 ≤ p.rankMid2 (Sum.inl i) (Sum.inl j) := scaleK_one_le_rank_adj .midRank p hij
      omega
    | none =>
      cases hcj : cm j with
      | some j' =>
        simp only [f, hcj] at hj_imp
        have hle4 := hcm_le4 j j' hcj
        have hpos : 2 ≤ p.rankMid2 (Sum.inl j) (Sum.inl i) := scaleK_one_le_rank_adj .midRank p hij.symm
        omega
      | none =>
        simp only [f, hci] at hi_imp
        simp only [f, hcj] at hj_imp
        exact hcm_none i j hij hci hcj ⟨hij, hi_imp, hj_imp⟩
  -- Gadget non-blocking: no edge `(a, b)` inside gadget `(i, t)` `midRank` `k'`-blocks.
  have hgad_no_blk : ∀ (i : Fin 3) (t : Fin (2 * k - 2)) (a b : Fin k),
      μ.val (Sum.inr (i, t, Sum.inl a)) ≠ Sum.inr (i, t, Sum.inr b) →
      ¬(p.rankMid2 (Sum.inr (i, t, Sum.inl a)) (Sum.inr (i, t, Sum.inr b)) + 2 * k' ≤
          p.rankMid2 (Sum.inr (i, t, Sum.inl a)) (μ.val (Sum.inr (i, t, Sum.inl a))) ∧
        p.rankMid2 (Sum.inr (i, t, Sum.inr b)) (Sum.inr (i, t, Sum.inl a)) + 2 * k' ≤
          p.rankMid2 (Sum.inr (i, t, Sum.inr b)) (μ.val (Sum.inr (i, t, Sum.inr b)))) := by
    intro i t a b hne ⟨ha_imp, hb_imp⟩
    by_cases hct : cm i = none ∧ t = bestRoot i
    · rcases hct with ⟨hci, rfl⟩
      by_cases ha0 : a.val = 0
      · have haz : a = z := Fin.ext ha0; subst haz
        have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl z)) = Sum.inl i := by
          rw [hμ_eq]; simp [f, hci, z]
        have hr0_core_le : p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) ≤ 2 * k + 2 := by
          have h := rank_adj_le_scale_deg .midRank p
            (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inl i) from ⟨rfl, rfl⟩)
          rw [compSepGraph_degree_gadA] at h; simp only [z, ↓reduceIte] at h; exact h
        rw [hμa] at ha_imp
        by_cases hbb : b = bstar i
        · subst hbb; have := hbstar_ge i; omega
        · have hr0_le : p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl z)) (Sum.inr (i, bestRoot i, Sum.inr b)) ≤ 2 * g + 2 := by
            omega
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
              Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
            rw [hμ_eq]; simp only [f, hci, and_self, ↓reduceIte, dif_neg hbb]
          have hlt := hcondB i ⟨b, hbb⟩ hr0_le
          dsimp only at hlt
          have hpos : 2 ≤ p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inr b)) (Sum.inr (i, bestRoot i, Sum.inl z)) :=
            scaleK_one_le_rank_adj .midRank p
              (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inr b)) (Sum.inr (i, bestRoot i, Sum.inl z)) from ⟨rfl, rfl⟩)
          rw [hμb] at hb_imp; omega
      · have hμa : μ.val (Sum.inr (i, bestRoot i, Sum.inl a)) =
            Sum.inr (i, bestRoot i, Sum.inr (eAtt i ⟨a, ha0⟩).1) := by
          rw [hμ_eq]; simp only [f, hci, and_self, ↓reduceIte, dif_neg ha0]
        by_cases hbb : b = bstar i
        · subst hbb
          have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) =
              Sum.inr (i, bestRoot i, Sum.inr (bstar i)) := by
            rw [hμ_eq]; simp [f, hci]
          rw [hμb, TieProfile.rankMid2_self, compSepGraph_degree_gadB] at hb_imp
          have hlt := hcondA i ⟨a, ha0⟩ (by dsimp only; omega)
          dsimp only at hlt
          have hpos : 2 ≤ p.rankMid2 (Sum.inr (i, bestRoot i, Sum.inl a)) (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) :=
            scaleK_one_le_rank_adj .midRank p
              (show (compSepGraph k).Adj (Sum.inr (i, bestRoot i, Sum.inl a)) (Sum.inr (i, bestRoot i, Sum.inr (bstar i))) from ⟨rfl, rfl⟩)
          rw [hμa] at ha_imp; omega
        · have hμb : μ.val (Sum.inr (i, bestRoot i, Sum.inr b)) =
              Sum.inr (i, bestRoot i, Sum.inl ((eAtt i).symm ⟨b, hbb⟩).1) := by
            rw [hμ_eq]; simp only [f, hci, and_self, ↓reduceIte, dif_neg hbb]
          rw [hμa] at ha_imp; rw [hμb] at hb_imp
          exact hcondAB i ⟨a, ha0⟩ ⟨b, hbb⟩ ⟨ha_imp, hb_imp⟩
    · have hμa : μ.val (Sum.inr (i, t, Sum.inl a)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inl a)) := by
        rw [hμ_eq]; simp only [f, if_neg hct]
      have hμb : μ.val (Sum.inr (i, t, Sum.inr b)) = Sum.inr (i, t, (μUnatt i t).val (Sum.inr b)) := by
        rw [hμ_eq]; simp only [f, if_neg hct]
      rw [hμa] at ha_imp hne; rw [hμb] at hb_imp
      have hne' : (μUnatt i t).val (Sum.inl a) ≠ Sum.inr b := fun h ↦ hne (by rw [h])
      exact hμUnatt_stab i t a b hne' ⟨by omega, by omega⟩
  refine ⟨μ, hacc, fun u v ⟨hadj, hne, hu_imp, hv_imp⟩ ↦ ?_⟩
  change p.rankMid2 u v + 2 * k' ≤ p.rankMid2 u (μ.val u) at hu_imp
  change p.rankMid2 v u + 2 * k' ≤ p.rankMid2 v (μ.val v) at hv_imp
  rcases u with i | ⟨i, t, a | b⟩ <;> rcases v with j | ⟨j, s, c | d⟩
  · exact hcore_no_core i j hadj ⟨hu_imp, hv_imp⟩
  · rcases hadj with ⟨rfl, hc0⟩; exact hcore_no_root i s c hc0 hu_imp
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, ha0⟩; exact hcore_no_root j t a ha0 hv_imp
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩; exact hgad_no_blk i t a d hne ⟨hu_imp, hv_imp⟩
  · exact False.elim hadj
  · rcases hadj with ⟨rfl, rfl⟩
    exact hgad_no_blk i t c b (fun h ↦ hne (by rw [← h, μ.2])) ⟨hv_imp, hu_imp⟩
  · exact False.elim hadj

/-- **Theorem T1.18(b) (Unbounded gap `K_ties^comp - K_ties^midRank`):**
For every `g ≥ 1` and `16 * g * g ≤ k`,
`tiesGraphThreshold .midRank (compSepGraph k) + (g + 1) ≤ tiesGraphThreshold .comp (compSepGraph k)`.
In particular, at `g = 1, k = 16` (`2883` vertices), `K_ties^midRank + 2 ≤ K_ties^comp`. -/
theorem tiesGraphThreshold_compSepGraph_comp_midRank_gap_unbounded {k g : ℕ}
    (hg : 1 ≤ g) (hk : 16 * g * g ≤ k) :
    tiesGraphThreshold .midRank (compSepGraph k) + (g + 1) ≤
    tiesGraphThreshold .comp (compSepGraph k) := by
  have hgg : g ≤ g * g := Nat.le_mul_self g
  have hk_ge_16g : 16 * g ≤ k := by nlinarith
  have h1 : tiesGraphThreshold .midRank (compSepGraph k) ≤ k - g :=
    tiesGraphThreshold_le (by omega) (tieGraphBound_compSepGraph_midRank_gap hg hk)
  have h2 : tiesGraphThreshold .comp (compSepGraph k) = k + 1 :=
    tiesGraphThreshold_compSepGraph_comp (by omega)
  omega

/-- For every `M : ℕ`, there exists a finite graph `G` with
`tiesGraphThreshold .midRank G + M ≤ tiesGraphThreshold .comp G`
(refuting any uniform upper bound on `K_ties^comp - K_ties^midRank`). -/
theorem forall_exists_tiesGraphThreshold_comp_midRank_gap (M : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .midRank G + M ≤ tiesGraphThreshold .comp G := by
  let g : ℕ := M + 1
  let k : ℕ := 16 * g * g
  refine ⟨CompSepV k, inferInstance, compSepGraph k, inferInstance, ?_⟩
  have h := tiesGraphThreshold_compSepGraph_comp_midRank_gap_unbounded (g := g) (k := k) (by omega) le_rfl
  omega

end CompMidUnbounded

/-! ### Unbounded Separation `K_ties^midRank - K_ties^comp` on `midCompGraph r` -/

section MidGtCompUnbounded

/-- Vertex type of the bipartite tree gadget `H(r)`:
left side = root `a0` (`Sum.inl ()`) + `2 * r + 4` leaves of `b0` (`Sum.inr ℓ`);
right side = `b0` (`Sum.inl ()`) + `r + 1` leaves of `a0` (`Sum.inr ℓ`). -/
abbrev LeafGadV (r : ℕ) := (Unit ⊕ Fin (2 * r + 4)) ⊕ (Unit ⊕ Fin (r + 1))

/-- Vertex type of `midCompGraph r` (`3 + 3 * (2 * r + 2) * (3 * r + 7)` vertices;
`45` at `r = 0`, `123` at `r = 1`). -/
abbrev MidCompV (r : ℕ) := Fin 3 ⊕ (Fin 3 × Fin (2 * r + 2) × LeafGadV r)

private def leafGadAdj {r : ℕ} : LeafGadV r → LeafGadV r → Prop
  | Sum.inl (Sum.inl ()), Sum.inr (Sum.inl ()) => True
  | Sum.inr (Sum.inl ()), Sum.inl (Sum.inl ()) => True
  | Sum.inl (Sum.inl ()), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inl (Sum.inl ()) => True
  | Sum.inl (Sum.inr _), Sum.inr (Sum.inl ()) => True
  | Sum.inr (Sum.inl ()), Sum.inl (Sum.inr _) => True
  | _, _ => False

private instance decLeafGadAdj (r : ℕ) : DecidableRel (@leafGadAdj r) := by
  intro x y
  rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ) <;> rcases y with (⟨⟩ | m) | (⟨⟩ | m) <;>
    simp only [leafGadAdj] <;> infer_instance

private def leafGadGraph (r : ℕ) : SimpleGraph (LeafGadV r) where
  Adj := leafGadAdj
  symm := by
    rintro ((⟨⟩ | ℓ) | (⟨⟩ | ℓ)) ((⟨⟩ | m) | (⟨⟩ | m)) h <;> exact h
  loopless := by
    rintro ((⟨⟩ | ℓ) | (⟨⟩ | ℓ)) h <;> exact h

private instance decLeafGadGraph (r : ℕ) : DecidableRel (leafGadGraph r).Adj := decLeafGadAdj r

/-- Graph family `midCompGraph r` proving unbounded `K_ties^midRank - K_ties^comp`:
a `K_3` core with `2 * r + 2` copies of the leaf-tree gadget `leafGadGraph r` attached at `a0`
to each core vertex. For every `r : ℕ`, `K_ties^comp ≤ 2` while `K_ties^midRank ≥ r + 3`. -/
def midCompGraph (r : ℕ) : SimpleGraph (MidCompV r) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (i', _, Sum.inl (Sum.inl ())) => i = i'
    | Sum.inr (i', _, Sum.inl (Sum.inl ())), Sum.inl i => i = i'
    | Sum.inr (i, t, x), Sum.inr (i', t', y) => i = i' ∧ t = t' ∧ leafGadAdj x y
    | _, _ => False
  symm := by
    rintro (i | ⟨i, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩) (j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩) h <;>
      first
      | exact h.symm
      | exact h
      | exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩
  loopless := by
    rintro (i | ⟨i, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩) h
    · exact h rfl
    all_goals exact h.2.2

instance decMidCompGraph (r : ℕ) : DecidableRel (midCompGraph r).Adj := by
  intro u v
  rcases u with i | ⟨i, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩ <;>
    rcases v with j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩ <;>
    simp only [midCompGraph, leafGadAdj] <;> infer_instance

private lemma rankComp_le_of_tier_le {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v w : α}
    (huv : G.Adj u v) (huw : G.Adj u w) (ht : p.tier u v ≤ p.tier u w) :
    p.rankComp u v ≤ p.rankComp u w := by
  unfold TieProfile.rankComp
  rw [if_pos huv, if_pos huw]
  have hsub : ((G.neighborFinset u).filter fun x ↦ p.tier u x < p.tier u v) ⊆
      (G.neighborFinset u).filter fun x ↦ p.tier u x < p.tier u w :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 ht⟩
  have hc := Finset.card_le_card hsub
  omega

private lemma tier_lt_of_rankComp_lt {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (p : TieProfile G) {u v w : α}
    (huv : G.Adj u v) (huw : G.Adj u w) (hlt : p.rankComp u v < p.rankComp u w) :
    p.tier u v < p.tier u w := by
  by_contra hle
  push_neg at hle
  have := rankComp_le_of_tier_le p huw huv hle
  omega

private lemma midCompGraph_degree_leafA (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) (ℓ : Fin (r + 1)) :
    (midCompGraph r).degree (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) =
      {Sum.inr (i, t, Sum.inl (Sum.inl ()))} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩
    · simp [midCompGraph]
    · simp only [midCompGraph, leafGadAdj, and_true, Sum.inr.injEq, Prod.mk.injEq, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
  rw [heq, Finset.card_singleton]

private lemma midCompGraph_degree_leafB (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) (ℓ : Fin (2 * r + 4)) :
    (midCompGraph r).degree (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) =
      {Sum.inr (i, t, Sum.inr (Sum.inl ()))} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩
    · simp [midCompGraph]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
    · simp only [midCompGraph, leafGadAdj, and_true, Sum.inr.injEq, Prod.mk.injEq, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [midCompGraph, leafGadAdj]
  rw [heq, Finset.card_singleton]

/-- **Theorem T1.19(a):** For every `r : ℕ`, `midCompGraph r` satisfies `TieGraphBound .comp · 2`
(constant threshold `≤ 2`). -/
theorem tieGraphBound_midCompGraph_comp (r : ℕ) :
    TieGraphBound .comp (midCompGraph r) 2 := by
  classical
  intro p
  let a0 : LeafGadV r := Sum.inl (Sum.inl ())
  let b0 : LeafGadV r := Sum.inr (Sum.inl ())
  -- Step 1: Best root per core `i` and best `leafB` per attached `b0`.
  have hbestR_ex : ∀ i : Fin 3, ∃ t : Fin (2 * r + 2),
      ∀ t' : Fin (2 * r + 2),
        p.tier (Sum.inl i) (Sum.inr (i, t, a0)) ≤ p.tier (Sum.inl i) (Sum.inr (i, t', a0)) := fun i ↦ by
    obtain ⟨t, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * r + 2)))
      (fun t ↦ p.tier (Sum.inl i) (Sum.inr (i, t, a0))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨t, fun t' ↦ hmin t' (Finset.mem_univ t')⟩
  choose bestRoot hbestRoot using hbestR_ex
  have hbestLB_ex : ∀ i : Fin 3, ∃ ℓ : Fin (2 * r + 4),
      ∀ ℓ' : Fin (2 * r + 4),
        p.tier (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr ℓ))) ≤
        p.tier (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr ℓ'))) := fun i ↦ by
    obtain ⟨ℓ, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * r + 4)))
      (fun ℓ ↦ p.tier (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr ℓ))))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨ℓ, fun ℓ' ↦ hmin ℓ' (Finset.mem_univ ℓ')⟩
  choose bestLB hbestLB using hbestLB_ex
  have hbestRoot_le3 : ∀ i : Fin 3, p.rankComp (Sum.inl i) (Sum.inr (i, bestRoot i, a0)) ≤ 3 := by
    intro i
    have hadj : (midCompGraph r).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, a0)) := rfl
    unfold TieProfile.rankComp; rw [if_pos hadj]
    have hsub : ((midCompGraph r).neighborFinset (Sum.inl i)).filter
        (fun w ↦ p.tier (Sum.inl i) w < p.tier (Sum.inl i) (Sum.inr (i, bestRoot i, a0))) ⊆
        (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro w hw
      have ⟨hwN, hwlt⟩ := Finset.mem_filter.mp hw
      have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
      rcases w with c | ⟨i', t', (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
      · exact Finset.mem_map.mpr ⟨c, Finset.mem_erase.mpr ⟨hwadj.symm, Finset.mem_univ c⟩, rfl⟩
      · have hi' : i = i' := hwadj; subst hi'; have := hbestRoot i t'; change p.tier (Sum.inl i) (Sum.inr (i, t', a0)) < _ at hwlt; omega
      · exact False.elim hwadj
      · exact False.elim hwadj
      · exact False.elim hwadj
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hc
    omega
  have hbestLB_le2 : ∀ i : Fin 3,
      p.rankComp (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bestLB i)))) ≤ 2 := by
    intro i
    have hadj : (midCompGraph r).Adj (Sum.inr (i, bestRoot i, b0))
        (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bestLB i)))) := ⟨rfl, rfl, trivial⟩
    unfold TieProfile.rankComp; rw [if_pos hadj]
    have hsub : ((midCompGraph r).neighborFinset (Sum.inr (i, bestRoot i, b0))).filter
        (fun w ↦ p.tier (Sum.inr (i, bestRoot i, b0)) w <
          p.tier (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bestLB i))))) ⊆
        {Sum.inr (i, bestRoot i, a0)} := by
      intro w hw
      have ⟨hwN, hwlt⟩ := Finset.mem_filter.mp hw
      have hwadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
      rcases w with c | ⟨i', t', (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
      · exact False.elim hwadj
      · rcases hwadj with ⟨rfl, rfl, _⟩; exact Finset.mem_singleton_self _
      · rcases hwadj with ⟨rfl, rfl, _⟩; have := hbestLB i ℓ; omega
      · exact False.elim hwadj.2.2
      · exact False.elim hwadj.2.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc; omega
  -- Step 2: Core matching `cm : Fin 3 → Option (Fin 3)`.
  let corePairPref (i j : Fin 3) : Prop :=
    i ≠ j ∧
    p.rankComp (Sum.inl i) (Sum.inl j) + 2 ≤ p.rankComp (Sum.inl i) (Sum.inr (i, bestRoot i, a0)) ∧
    p.rankComp (Sum.inl j) (Sum.inl i) + 2 ≤ p.rankComp (Sum.inl j) (Sum.inr (j, bestRoot j, a0))
  have hcm_ex : ∃ cm : Fin 3 → Option (Fin 3),
      (∀ i j, cm i = some j ↔ cm j = some i) ∧
      (∀ i, cm i ≠ some i) ∧
      (∀ i j, cm i = some j → p.rankComp (Sum.inl i) (Sum.inl j) ≤ 1) ∧
      (∀ i j, i ≠ j → cm i = none → cm j = none → ¬ corePairPref i j) := by
    by_cases hpair : ∃ i j : Fin 3, corePairPref i j
    · obtain ⟨i₀, j₀, hij₀, hi₀, hj₀⟩ := hpair
      let cm : Fin 3 → Option (Fin 3) := fun x ↦
        if x = i₀ then some j₀ else if x = j₀ then some i₀ else none
      refine ⟨cm, ?_, ?_, ?_, ?_⟩
      · intro i j; dsimp only [cm]
        by_cases h1 : i = i₀ <;> by_cases h2 : i = j₀ <;> by_cases h3 : j = i₀ <;> by_cases h4 : j = j₀ <;>
          simp_all [eq_comm]
      · intro i h; dsimp only [cm] at h
        by_cases h1 : i = i₀
        · rw [if_pos h1] at h; cases h; exact hij₀ h1.symm
        · rw [if_neg h1] at h
          by_cases h2 : i = j₀
          · rw [if_pos h2] at h; cases h; exact hij₀ h2
          · rw [if_neg h2] at h; cases h
      · intro i j h; dsimp only [cm] at h
        by_cases h1 : i = i₀
        · rw [if_pos h1] at h; rw [h1, ← Option.some.inj h]; have := hbestRoot_le3 i₀; omega
        · rw [if_neg h1] at h
          by_cases h2 : i = j₀
          · rw [if_pos h2] at h; rw [h2, ← Option.some.inj h]; have := hbestRoot_le3 j₀; omega
          · rw [if_neg h2] at h; cases h
      · intro i j hij hni hnj
        dsimp only [cm] at hni hnj
        have hi1 : i ≠ i₀ := by intro h; rw [if_pos h] at hni; cases hni
        have hi2 : i ≠ j₀ := by intro h; rw [if_neg hi1, if_pos h] at hni; cases hni
        have hj1 : j ≠ i₀ := by intro h; rw [if_pos h] at hnj; cases hnj
        have hj2 : j ≠ j₀ := by intro h; rw [if_neg hj1, if_pos h] at hnj; cases hnj
        omega
    · push_neg at hpair
      exact ⟨fun _ ↦ none, by simp, by simp, by simp, fun i j _ _ _ ↦ hpair i j⟩
  obtain ⟨cm, hcm_symm, hcm_ne, hcm_le1, hcm_none⟩ := hcm_ex
  -- Step 3: Unattached gadgets get a weakly stable matching via T1.7 (bipartite `leafGadGraph r`).
  have hunatt_ex : ∀ (i : Fin 3) (t : Fin (2 * r + 2)),
      ∃ μg : Matching (LeafGadV r),
        Roommates.IsAcceptable (leafGadGraph r) μg ∧
        ∀ (x y : LeafGadV r), leafGadAdj x y → μg.val x ≠ y →
          ¬(p.rankComp (Sum.inr (i, t, x)) (Sum.inr (i, t, y)) <
              p.rankComp (Sum.inr (i, t, x)) (Sum.inr (i, t, μg.val x)) ∧
            p.rankComp (Sum.inr (i, t, y)) (Sum.inr (i, t, x)) <
              p.rankComp (Sum.inr (i, t, y)) (Sum.inr (i, t, μg.val y))) := by
    intro i t
    let q : TieProfile (leafGadGraph r) := ⟨fun x y ↦ p.tier (Sum.inr (i, t, x)) (Sum.inr (i, t, y))⟩
    obtain ⟨μg, hμg⟩ := tieGraphBound_one_of_bipartite .comp (G := leafGadGraph r) (fun x ↦ x.isLeft)
      (by rintro ((⟨⟩ | ℓ) | (⟨⟩ | ℓ)) ((⟨⟩ | m) | (⟨⟩ | m)) h <;> simp [leafGadGraph, leafGadAdj] at h ⊢) q
    have hweak : q.IsWeaklyStable μg := (isKStable_one_iff_isWeaklyStable q .comp μg).mp hμg
    have hmkAdj : ∀ (a b : LeafGadV r), leafGadAdj a b → (midCompGraph r).Adj (Sum.inr (i, t, a)) (Sum.inr (i, t, b)) := by
      rintro ((⟨⟩ | ℓ) | (⟨⟩ | ℓ)) ((⟨⟩ | m) | (⟨⟩ | m)) h <;> exact ⟨rfl, rfl, h⟩
    refine ⟨μg, hweak.1, fun x y hadj hne ⟨hx_lt, hy_lt⟩ ↦ hweak.2 x y hadj hne ⟨?_, ?_⟩⟩
    · rcases hweak.1 x with hf | hax
      · exact Or.inl hf
      · exact Or.inr ⟨hax, tier_lt_of_rankComp_lt p (hmkAdj x y hadj) (hmkAdj x (μg.val x) hax) hx_lt⟩
    · rcases hweak.1 y with hf | hay
      · exact Or.inl hf
      · exact Or.inr ⟨hay, tier_lt_of_rankComp_lt p (hmkAdj y x ((leafGadGraph r).symm hadj)) (hmkAdj y (μg.val y) hay) hy_lt⟩
  choose μUnatt hμUnatt_acc hμUnatt_stab using hunatt_ex
  -- Step 4: Global matching `μ`.
  let f : MidCompV r → MidCompV r
    | Sum.inl i =>
      match cm i with
      | some j => Sum.inl j
      | none => Sum.inr (i, bestRoot i, a0)
    | Sum.inr (i, t, x) =>
      if cm i = none ∧ t = bestRoot i then
        match x with
        | Sum.inl (Sum.inl ()) => Sum.inl i
        | Sum.inr (Sum.inl ()) => Sum.inr (i, t, Sum.inl (Sum.inr (bestLB i)))
        | Sum.inl (Sum.inr ℓ) =>
          if ℓ = bestLB i then Sum.inr (i, t, b0) else Sum.inr (i, t, Sum.inl (Sum.inr ℓ))
        | Sum.inr (Sum.inr ℓ) => Sum.inr (i, t, Sum.inr (Sum.inr ℓ))
      else Sum.inr (i, t, (μUnatt i t).val x)
  have hinv : Function.Involutive f := by
    intro u; rcases u with i | ⟨i, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · cases hci : cm i with
      | some j => have hcj := (hcm_symm i j).mp hci; simp [f, hci, hcj]
      | none => simp [f, hci, a0]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩; simp [f, hci, a0]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩
        by_cases hℓ : ℓ = bestLB i
        · subst hℓ; simp [f, hci, b0]
        · simp [f, hci, hℓ]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩; simp [f, hci, b0]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases hct with ⟨hci, rfl⟩; simp [f, hci]
      · simp only [f, if_neg hct]; rw [(μUnatt i t).2]
  let μ : Matching (MidCompV r) := ⟨hinv.toPerm f, hinv⟩
  have hμ_eq : ∀ v, μ.val v = f v := fun _ ↦ rfl
  have hacc : Roommates.IsAcceptable (midCompGraph r) μ := by
    intro u; rw [hμ_eq]; rcases u with i | ⟨i, t, x⟩
    · cases hci : cm i with
      | some j => right; simp only [f, hci]; intro h; subst h; exact hcm_ne i hci
      | none => right; simp only [f, hci, a0]; rfl
    · by_cases hct : cm i = none ∧ t = bestRoot i
      · rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ)
        · right; simp only [f, if_pos hct]; rfl
        · by_cases hℓ : ℓ = bestLB i
          · right; simp only [f, if_pos hct, if_pos hℓ, b0]; exact ⟨rfl, rfl, trivial⟩
          · left; simp only [f, if_pos hct, if_neg hℓ]
        · right; simp only [f, if_pos hct]; exact ⟨rfl, rfl, trivial⟩
        · left; simp only [f, if_pos hct]
      · simp only [f, if_neg hct]
        rcases hμUnatt_acc i t x with h | h
        · left; rw [h]
        · right
          rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ) <;> rcases h2 : (μUnatt i t).val _ with (⟨⟩ | m) | (⟨⟩ | m) <;>
            rw [h2] at h <;> exact ⟨rfl, rfl, h⟩
  -- Leaf shield: any leaf (`leafA` or `leafB`) has degree 1, so `rankComp(leaf, μ leaf) ≤ 2`, never 2-blocks.
  have hleafA_shield : ∀ (i : Fin 3) (t : Fin (2 * r + 2)) (ℓ : Fin (r + 1)) (v : MidCompV r),
      (midCompGraph r).Adj (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) v →
      ¬(p.rankComp (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) v + 2 ≤
        p.rankComp (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) (μ.val (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))))) := by
    intro i t ℓ v hadj hgain
    have hpos : 1 ≤ p.rankComp (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) v := scaleK_one_le_rank_adj .comp p hadj
    have hle : p.rankComp (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) (μ.val (Sum.inr (i, t, Sum.inr (Sum.inr ℓ)))) ≤ 2 := by
      rcases hacc (Sum.inr (i, t, Sum.inr (Sum.inr ℓ))) with hf | ha
      · rw [hf, TieProfile.rankComp_self, midCompGraph_degree_leafA]
      · have h : p.rankComp _ _ ≤ (midCompGraph r).degree _ := rank_adj_le_scale_deg .comp p ha
        rw [midCompGraph_degree_leafA] at h; omega
    omega
  have hleafB_shield : ∀ (i : Fin 3) (t : Fin (2 * r + 2)) (ℓ : Fin (2 * r + 4)) (v : MidCompV r),
      (midCompGraph r).Adj (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) v →
      ¬(p.rankComp (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) v + 2 ≤
        p.rankComp (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) (μ.val (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))))) := by
    intro i t ℓ v hadj hgain
    have hpos : 1 ≤ p.rankComp (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) v := scaleK_one_le_rank_adj .comp p hadj
    have hle : p.rankComp (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) (μ.val (Sum.inr (i, t, Sum.inl (Sum.inr ℓ)))) ≤ 2 := by
      rcases hacc (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) with hf | ha
      · rw [hf, TieProfile.rankComp_self, midCompGraph_degree_leafB]
      · have h : p.rankComp _ _ ≤ (midCompGraph r).degree _ := rank_adj_le_scale_deg .comp p ha
        rw [midCompGraph_degree_leafB] at h; omega
    omega
  -- Core-root shield: core `i` never 2-blocks with any root `(i, t, a0)`.
  have hcore_no_root : ∀ (i : Fin 3) (t : Fin (2 * r + 2)),
      ¬(p.rankComp (Sum.inl i) (Sum.inr (i, t, a0)) + 2 ≤ p.rankComp (Sum.inl i) (μ.val (Sum.inl i))) := by
    intro i t hgain
    rw [hμ_eq] at hgain
    cases hci : cm i with
    | some j =>
      simp only [f, hci] at hgain
      have := hcm_le1 i j hci
      have hpos : 1 ≤ p.rankComp (Sum.inl i) (Sum.inr (i, t, a0)) := scaleK_one_le_rank_adj .comp p rfl
      omega
    | none =>
      simp only [f, hci] at hgain
      have hle := rankComp_le_of_tier_le p
        (show (midCompGraph r).Adj (Sum.inl i) (Sum.inr (i, bestRoot i, a0)) from rfl)
        (show (midCompGraph r).Adj (Sum.inl i) (Sum.inr (i, t, a0)) from rfl)
        (hbestRoot i t)
      omega
  -- Core-core shield.
  have hcore_no_core : ∀ (i j : Fin 3), i ≠ j →
      ¬(p.rankComp (Sum.inl i) (Sum.inl j) + 2 ≤ p.rankComp (Sum.inl i) (μ.val (Sum.inl i)) ∧
        p.rankComp (Sum.inl j) (Sum.inl i) + 2 ≤ p.rankComp (Sum.inl j) (μ.val (Sum.inl j))) := by
    intro i j hij ⟨hi, hj⟩
    rw [hμ_eq] at hi hj
    cases hci : cm i with
    | some i' =>
      simp only [f, hci] at hi; have := hcm_le1 i i' hci
      have hpos : 1 ≤ p.rankComp (Sum.inl i) (Sum.inl j) := scaleK_one_le_rank_adj .comp p hij
      omega
    | none =>
      cases hcj : cm j with
      | some j' =>
        simp only [f, hcj] at hj; have := hcm_le1 j j' hcj
        have hpos : 1 ≤ p.rankComp (Sum.inl j) (Sum.inl i) := scaleK_one_le_rank_adj .comp p hij.symm
        omega
      | none =>
        simp only [f, hci] at hi; simp only [f, hcj] at hj
        exact hcm_none i j hij hci hcj ⟨hij, hi, hj⟩
  -- Gadget-edge shield.
  have hgad_no_blk : ∀ (i : Fin 3) (t : Fin (2 * r + 2)) (x y : LeafGadV r),
      leafGadAdj x y → μ.val (Sum.inr (i, t, x)) ≠ Sum.inr (i, t, y) →
      ¬(p.rankComp (Sum.inr (i, t, x)) (Sum.inr (i, t, y)) + 2 ≤
          p.rankComp (Sum.inr (i, t, x)) (μ.val (Sum.inr (i, t, x))) ∧
        p.rankComp (Sum.inr (i, t, y)) (Sum.inr (i, t, x)) + 2 ≤
          p.rankComp (Sum.inr (i, t, y)) (μ.val (Sum.inr (i, t, y)))) := by
    intro i t x y hadj hne ⟨hx_imp, hy_imp⟩
    by_cases hct : cm i = none ∧ t = bestRoot i
    · rcases hct with ⟨hci, rfl⟩
      rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ) <;> rcases y with (⟨⟩ | m) | (⟨⟩ | m)
      · exact False.elim hadj
      · exact False.elim hadj
      · -- (a0, b0)
        change p.rankComp (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, a0)) + 2 ≤
          p.rankComp (Sum.inr (i, bestRoot i, b0)) (μ.val (Sum.inr (i, bestRoot i, b0))) at hy_imp
        have hμb : μ.val (Sum.inr (i, bestRoot i, b0)) =
            Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bestLB i))) := by
          rw [hμ_eq]; simp [f, hci, b0]
        have hle2 := hbestLB_le2 i
        have hpos : 1 ≤ p.rankComp (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, a0)) :=
          scaleK_one_le_rank_adj .comp p ⟨rfl, rfl, trivial⟩
        rw [hμb] at hy_imp; omega
      · exact hleafA_shield i (bestRoot i) m (Sum.inr (i, bestRoot i, a0)) ⟨rfl, rfl, trivial⟩ hy_imp
      · exact False.elim hadj
      · exact False.elim hadj
      · exact hleafB_shield i (bestRoot i) ℓ (Sum.inr (i, bestRoot i, b0)) ⟨rfl, rfl, trivial⟩ hx_imp
      · exact False.elim hadj
      · -- (b0, a0)
        change p.rankComp (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, a0)) + 2 ≤
          p.rankComp (Sum.inr (i, bestRoot i, b0)) (μ.val (Sum.inr (i, bestRoot i, b0))) at hx_imp
        have hμb : μ.val (Sum.inr (i, bestRoot i, b0)) =
            Sum.inr (i, bestRoot i, Sum.inl (Sum.inr (bestLB i))) := by
          rw [hμ_eq]; simp [f, hci, b0]
        have hle2 := hbestLB_le2 i
        have hpos : 1 ≤ p.rankComp (Sum.inr (i, bestRoot i, b0)) (Sum.inr (i, bestRoot i, a0)) :=
          scaleK_one_le_rank_adj .comp p ⟨rfl, rfl, trivial⟩
        rw [hμb] at hx_imp; omega
      · exact hleafB_shield i (bestRoot i) m (Sum.inr (i, bestRoot i, b0)) ⟨rfl, rfl, trivial⟩ hy_imp
      · exact False.elim hadj
      · exact False.elim hadj
      · exact hleafA_shield i (bestRoot i) ℓ (Sum.inr (i, bestRoot i, a0)) ⟨rfl, rfl, trivial⟩ hx_imp
      · exact False.elim hadj
      · exact False.elim hadj
      · exact False.elim hadj
    · have hμx : μ.val (Sum.inr (i, t, x)) = Sum.inr (i, t, (μUnatt i t).val x) := by
        rw [hμ_eq]; simp only [f, if_neg hct]
      have hμy : μ.val (Sum.inr (i, t, y)) = Sum.inr (i, t, (μUnatt i t).val y) := by
        rw [hμ_eq]; simp only [f, if_neg hct]
      rw [hμx] at hx_imp hne; rw [hμy] at hy_imp
      have hne' : (μUnatt i t).val x ≠ y := fun h ↦ hne (by rw [h])
      exact hμUnatt_stab i t x y hadj hne' ⟨by omega, by omega⟩
  refine ⟨μ, hacc, fun u v ⟨hadj, hne, hu_imp, hv_imp⟩ ↦ ?_⟩
  change p.rankComp u v + 2 ≤ p.rankComp u (μ.val u) at hu_imp
  change p.rankComp v u + 2 ≤ p.rankComp v (μ.val v) at hv_imp
  rcases u with i | ⟨i, t, x⟩ <;> rcases v with j | ⟨j, s, y⟩
  · exact hcore_no_core i j hadj ⟨hu_imp, hv_imp⟩
  · rcases y with (⟨⟩ | ℓ) | (⟨⟩ | ℓ)
    · have hij : i = j := hadj; subst hij; exact hcore_no_root i s hu_imp
    · exact False.elim hadj
    · exact False.elim hadj
    · exact False.elim hadj
  · rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ)
    · have hij : j = i := hadj; subst hij; exact hcore_no_root j t hv_imp
    · exact False.elim hadj
    · exact False.elim hadj
    · exact False.elim hadj
  · have hxy : i = j ∧ t = s ∧ leafGadAdj x y := by
      rcases x with (⟨⟩ | ℓ) | (⟨⟩ | ℓ) <;> rcases y with (⟨⟩ | m) | (⟨⟩ | m) <;> exact hadj
    rcases hxy with ⟨rfl, rfl, hxy⟩
    exact hgad_no_blk i t x y hxy hne ⟨hu_imp, hv_imp⟩

private lemma midCompGraph_degree_core (r : ℕ) (i : Fin 3) :
    (midCompGraph r).degree (Sum.inl i) = 2 * r + 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S1 : Finset (MidCompV r) := (Finset.univ.erase i).map ⟨Sum.inl, Sum.inl_injective⟩
  let S2 : Finset (MidCompV r) :=
    (Finset.univ : Finset (Fin (2 * r + 2))).map
      ⟨fun t ↦ Sum.inr (i, t, Sum.inl (Sum.inl ())), fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    cases h
  have heq : (midCompGraph r).neighborFinset (Sum.inl i) = S1 ∪ S2 := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2,
      Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp [midCompGraph, ne_comm]
    · simp [midCompGraph, eq_comm]
    · simp [midCompGraph]
    · simp [midCompGraph]
    · simp [midCompGraph]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

private lemma midCompGraph_degree_a0 (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) :
    (midCompGraph r).degree (Sum.inr (i, t, Sum.inl (Sum.inl ()))) = r + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S0 : Finset (MidCompV r) := {Sum.inl i, Sum.inr (i, t, Sum.inr (Sum.inl ()))}
  let SL : Finset (MidCompV r) :=
    (Finset.univ : Finset (Fin (r + 1))).map
      ⟨fun ℓ ↦ Sum.inr (i, t, Sum.inr (Sum.inr ℓ)), fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint S0 SL := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_map.mp h2 with ⟨ℓ, _, rfl⟩
    simp [S0] at h1
  have heq : (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ()))) = S0 ∪ SL := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S0, SL,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp only [midCompGraph, Sum.inl.injEq, reduceCtorEq, or_false, exists_false]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
    · constructor
      · rintro ⟨rfl, rfl, _⟩; exact Or.inl (Or.inr rfl)
      · rintro ((h | h) | ⟨_, h⟩)
        · cases h
        · cases h; exact ⟨rfl, rfl, trivial⟩
        · cases h
    · constructor
      · rintro ⟨rfl, rfl, _⟩; exact Or.inr ⟨ℓ, rfl⟩
      · rintro ((h | h) | ⟨m, h⟩)
        · cases h
        · cases h
        · cases h; exact ⟨rfl, rfl, trivial⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair (by simp),
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private lemma midCompGraph_degree_b0 (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) :
    (midCompGraph r).degree (Sum.inr (i, t, Sum.inr (Sum.inl ()))) = 2 * r + 5 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S0 : Finset (MidCompV r) := {Sum.inr (i, t, Sum.inl (Sum.inl ()))}
  let SL : Finset (MidCompV r) :=
    (Finset.univ : Finset (Fin (2 * r + 4))).map
      ⟨fun ℓ ↦ Sum.inr (i, t, Sum.inl (Sum.inr ℓ)), fun _ _ h ↦ by cases h; rfl⟩
  have hdisj : Disjoint S0 SL := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_map.mp h2 with ⟨ℓ, _, rfl⟩
    simp [S0] at h1
  have heq : (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ()))) = S0 ∪ SL := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, S0, SL,
      Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp [midCompGraph]
    · constructor
      · rintro ⟨rfl, rfl, _⟩; exact Or.inl rfl
      · rintro (h | ⟨_, h⟩)
        · cases h; exact ⟨rfl, rfl, trivial⟩
        · cases h
    · constructor
      · rintro ⟨rfl, rfl, _⟩; exact Or.inr ⟨ℓ, rfl⟩
      · rintro (h | ⟨m, h⟩)
        · cases h
        · cases h; exact ⟨rfl, rfl, trivial⟩
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

/-- Adversarial tie profile on `midCompGraph r` having no `midRank` `(r + 2)`-stable matching:
* Core `i`: `(i+1)%3` at tier 0, first `r+1` roots at tier 1, `(i+2)%3` at tier 2, remaining `r+1` roots at tier 3.
* Root `a0`: `b0` at tier 0, all `r+1` `leafA`s at tier 1, `core i` at tier 2.
* `b0`: `a0` at tier 0, all `2r+4` `leafB`s tied at tier 1. -/
def midCompProfile (r : ℕ) : TieProfile (midCompGraph r) where
  tier
    | Sum.inl i, Sum.inl j =>
      if j.val = (i.val + 1) % 3 then 0 else 2
    | Sum.inl _, Sum.inr (_, t, _) =>
      if t.val < r + 1 then 1 else 3
    | Sum.inr (_, _, Sum.inl (Sum.inl ())), Sum.inr (_, _, Sum.inr (Sum.inl ())) => 0
    | Sum.inr (_, _, Sum.inl (Sum.inl ())), Sum.inr (_, _, Sum.inr (Sum.inr _)) => 1
    | Sum.inr (_, _, Sum.inl (Sum.inl ())), Sum.inl _ => 2
    | Sum.inr (_, _, Sum.inr (Sum.inl ())), Sum.inr (_, _, Sum.inl (Sum.inl ())) => 0
    | Sum.inr (_, _, Sum.inr (Sum.inl ())), Sum.inr (_, _, Sum.inl (Sum.inr _)) => 1
    | _, _ => 0

private lemma midCompProfile_rankMid2_core_succ (r : ℕ) (i j : Fin 3) (hsucc : j.val = (i.val + 1) % 3) :
    (midCompProfile r).rankMid2 (Sum.inl i) (Sum.inl j) = 2 := by
  have hij : i ≠ j := by intro h; subst h; omega
  have hadj : (midCompGraph r).Adj (Sum.inl i) (Sum.inl j) := hij
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  have hlt : ((midCompGraph r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inl i) w < (midCompProfile r).tier (Sum.inl i) (Sum.inl j)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _; simp [midCompProfile, hsucc]
  have hle : ((midCompGraph r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inl i) w ≤ (midCompProfile r).tier (Sum.inl i) (Sum.inl j)) = {Sum.inl j} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with c | ⟨i', t, x⟩
    · simp only [midCompGraph, midCompProfile, hsucc, ↓reduceIte, Sum.inl.injEq]
      constructor
      · rintro ⟨_, hc⟩; split_ifs at hc with hcs
        · exact Fin.ext (hcs.trans hsucc.symm)
        · omega
      · rintro rfl; exact ⟨hij, by simp [hsucc]⟩
    · simp only [midCompProfile, hsucc, ↓reduceIte, reduceCtorEq, iff_false]
      rintro ⟨_, h⟩; split_ifs at h <;> omega
  rw [hlt, hle, Finset.card_empty, Finset.card_singleton]

private lemma midCompProfile_rankMid2_core_prev (r : ℕ) (i j : Fin 3) (hprev : j.val = (i.val + 2) % 3) :
    (midCompProfile r).rankMid2 (Sum.inl i) (Sum.inl j) = 2 * r + 6 := by
  have hij : i ≠ j := by intro h; subst h; omega
  have hnsucc : j.val ≠ (i.val + 1) % 3 := by omega
  have hadj : (midCompGraph r).Adj (Sum.inl i) (Sum.inl j) := hij
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  let succFin : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let S1 : Finset (MidCompV r) := {Sum.inl succFin}
  let S2 : Finset (MidCompV r) :=
    (Finset.univ : Finset (Fin (r + 1))).map
      ⟨fun u ↦ Sum.inr (i, ⟨u.val, by omega⟩, Sum.inl (Sum.inl ())), fun u₁ u₂ h ↦ by
        have h1 : (⟨u₁.val, by omega⟩ : Fin (2 * r + 2)) = ⟨u₂.val, by omega⟩ := by
          injection h with h'; injection h' with _ h''; injection h'' with h''' _
        exact Fin.ext (congrArg (Fin.val : Fin (2 * r + 2) → ℕ) h1)⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_map.mp h2 with ⟨_, _, rfl⟩; simp [S1] at h1
  have hlt : ((midCompGraph r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inl i) w < (midCompProfile r).tier (Sum.inl i) (Sum.inl j)) = S1 ∪ S2 := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_union, S1, S2,
      Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with c | ⟨i', t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp only [midCompGraph, midCompProfile, hnsucc, ↓reduceIte, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro ⟨_, hc⟩; split_ifs at hc with hcs
        · exact Fin.ext hcs
        · omega
      · rintro rfl; exact ⟨by intro h; have := congrArg Fin.val h; dsimp [succFin] at this; omega, by simp [succFin]⟩
    · simp only [midCompGraph, midCompProfile, hnsucc, ↓reduceIte, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨rfl, ht⟩; split_ifs at ht with htl
        · exact ⟨⟨t.val, htl⟩, rfl, Fin.ext rfl⟩
        · omega
      · rintro ⟨u, rfl, ht⟩; refine ⟨rfl, ?_⟩
        have htv : t.val = u.val := congrArg Fin.val ht.symm
        rw [if_pos (by omega)]; omega
    · simp [midCompGraph]
    · simp [midCompGraph]
    · simp [midCompGraph]
  have hnot_mem : Sum.inl j ∉ S1 ∪ S2 := by
    simp only [Finset.mem_union, S1, S2, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
    intro h; have := congrArg Fin.val h; dsimp [succFin] at this; omega
  have hle : ((midCompGraph r).neighborFinset (Sum.inl i)).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inl i) w ≤ (midCompProfile r).tier (Sum.inl i) (Sum.inl j)) =
      insert (Sum.inl j) (S1 ∪ S2) := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
      S1, S2, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases w with c | ⟨i', t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp only [midCompGraph, midCompProfile, hnsucc, ↓reduceIte, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro ⟨hci, _⟩
        by_cases hcs : c.val = (i.val + 1) % 3
        · exact Or.inr (Fin.ext hcs)
        · left; exact Fin.ext (by have : c.val ≠ i.val := fun h ↦ hci (Fin.ext h).symm; omega)
      · rintro (rfl | rfl)
        · exact ⟨hij, by simp [hnsucc]⟩
        · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [succFin] at this; omega, by simp [succFin]⟩
    · simp only [midCompGraph, midCompProfile, hnsucc, ↓reduceIte, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨rfl, ht⟩; split_ifs at ht with htl
        · exact ⟨⟨t.val, htl⟩, rfl, Fin.ext rfl⟩
        · omega
      · rintro ⟨u, rfl, ht⟩; refine ⟨rfl, ?_⟩
        have htv : t.val = u.val := congrArg Fin.val ht.symm
        rw [if_pos (by omega)]; omega
    · simp [midCompGraph]
    · simp [midCompGraph]
    · simp [midCompGraph]
  rw [hlt, hle, Finset.card_insert_of_notMem hnot_mem, Finset.card_union_of_disjoint hdisj,
    Finset.card_singleton, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private lemma midCompProfile_rankMid2_a0_b0 (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) :
    (midCompProfile r).rankMid2 (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inr (i, t, Sum.inr (Sum.inl ()))) = 2 := by
  have hadj : (midCompGraph r).Adj (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inr (i, t, Sum.inr (Sum.inl ()))) :=
    ⟨rfl, rfl, trivial⟩
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  have hlt : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) w <
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inr (i, t, Sum.inr (Sum.inl ())))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro w _; simp [midCompProfile]
  have hle : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) w ≤
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inr (i, t, Sum.inr (Sum.inl ())))) =
      {Sum.inr (i, t, Sum.inr (Sum.inl ()))} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp [midCompGraph, midCompProfile]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
    · simp only [midCompGraph, leafGadAdj, midCompProfile, le_refl, and_true, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [midCompGraph, leafGadAdj, midCompProfile]
  rw [hlt, hle, Finset.card_empty, Finset.card_singleton]

private lemma midCompProfile_rankMid2_a0_core (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) :
    (midCompProfile r).rankMid2 (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inl i) = 2 * r + 6 := by
  have hadj : (midCompGraph r).Adj (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inl i) := rfl
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  have hle : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) w ≤
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inl i)) =
      (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ()))) := by
    apply Finset.filter_true_of_mem; intro w _
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩ <;> simp [midCompProfile]
  have hlt : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) w <
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inl i)) =
      ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ())))).erase (Sum.inl i) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp only [midCompGraph, midCompProfile, lt_self_iff_false, and_false, false_iff]
      rintro ⟨hne, h⟩; exact hne (congrArg Sum.inl h)
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj, midCompProfile]
    · simp [midCompGraph, leafGadAdj, midCompProfile]
  have hmem : Sum.inl i ∈ (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inl (Sum.inl ()))) :=
    (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
  rw [hlt, hle, Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
    midCompGraph_degree_a0]
  omega

private lemma midCompProfile_rankMid2_b0_a0 (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) :
    (midCompProfile r).rankMid2 (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inl ()))) = 2 := by
  have hadj : (midCompGraph r).Adj (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inl ()))) :=
    ⟨rfl, rfl, trivial⟩
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  have hlt : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) w <
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inl ())))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro w _; simp [midCompProfile]
  have hle : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) w ≤
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inl ())))) =
      {Sum.inr (i, t, Sum.inl (Sum.inl ()))} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
    · simp [midCompGraph]
    · simp only [midCompGraph, leafGadAdj, midCompProfile, le_refl, and_true, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [midCompGraph, leafGadAdj, midCompProfile]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
  rw [hlt, hle, Finset.card_empty, Finset.card_singleton]

private lemma midCompProfile_rankMid2_b0_leafB (r : ℕ) (i : Fin 3) (t : Fin (2 * r + 2)) (ℓ : Fin (2 * r + 4)) :
    (midCompProfile r).rankMid2 (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) = 2 * r + 7 := by
  have hadj : (midCompGraph r).Adj (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inr ℓ))) :=
    ⟨rfl, rfl, trivial⟩
  unfold TieProfile.rankMid2 TieProfile.rankComp TieProfile.rankMax
  simp only [if_pos hadj]
  have hlt : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) w <
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inr ℓ)))) =
      {Sum.inr (i, t, Sum.inl (Sum.inl ()))} := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases w with j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩
    · simp [midCompGraph]
    · simp only [midCompGraph, leafGadAdj, midCompProfile, Nat.zero_lt_one, and_true, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [midCompGraph, leafGadAdj, midCompProfile]
    · simp [midCompGraph, leafGadAdj]
    · simp [midCompGraph, leafGadAdj]
  have hle : ((midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ())))).filter
      (fun w ↦ (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) w ≤
        (midCompProfile r).tier (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (Sum.inr (i, t, Sum.inl (Sum.inr ℓ)))) =
      (midCompGraph r).neighborFinset (Sum.inr (i, t, Sum.inr (Sum.inl ()))) := by
    apply Finset.filter_true_of_mem; intro w _
    rcases w with j | ⟨j, s, (⟨⟩ | m) | (⟨⟩ | m)⟩ <;> simp [midCompProfile]
  rw [hlt, hle, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, midCompGraph_degree_b0]
  omega

/-- **Theorem T1.19(b):** For every `r : ℕ`, `midCompProfile r` has no `midRank` `(r + 2)`-stable matching. -/
theorem not_tieGraphBound_midCompGraph_midRank (r : ℕ) :
    ¬ TieGraphBound .midRank (midCompGraph r) (r + 2) := by
  intro hbound
  obtain ⟨μ, hacc, hstab⟩ := hbound (midCompProfile r)
  -- Step 1: No core `i` can be matched to any root `(i, t, a0)`.
  have hcore_not_root : ∀ (i : Fin 3) (t : Fin (2 * r + 2)),
      μ.val (Sum.inl i) ≠ Sum.inr (i, t, Sum.inl (Sum.inl ())) := by
    intro i t hmatch
    have hμa : μ.val (Sum.inr (i, t, Sum.inl (Sum.inl ()))) = Sum.inl i := by
      rw [← hmatch, μ.2]
    have hμb_ne : μ.val (Sum.inr (i, t, Sum.inr (Sum.inl ()))) ≠ Sum.inr (i, t, Sum.inl (Sum.inl ())) := by
      intro h; have h1 := congrArg μ.val h; rw [μ.2, hμa] at h1; cases h1
    have hb_ge : 2 * r + 7 ≤ (midCompProfile r).rankMid2
        (Sum.inr (i, t, Sum.inr (Sum.inl ()))) (μ.val (Sum.inr (i, t, Sum.inr (Sum.inl ())))) := by
      rcases hacc (Sum.inr (i, t, Sum.inr (Sum.inl ()))) with hf | ha
      · rw [hf, TieProfile.rankMid2_self, midCompGraph_degree_b0]; omega
      · cases h2 : μ.val (Sum.inr (i, t, Sum.inr (Sum.inl ()))) with
        | inl _ => rw [h2] at ha; exact False.elim ha
        | inr q =>
          rcases q with ⟨j, s, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
          · rw [h2] at ha; rcases ha with ⟨rfl, rfl, _⟩; exact False.elim (hμb_ne h2)
          · rw [h2] at ha; rcases ha with ⟨rfl, rfl, _⟩
            rw [midCompProfile_rankMid2_b0_leafB]
          · rw [h2] at ha; exact False.elim ha.2.2
          · rw [h2] at ha; exact False.elim ha.2.2
    have hblk : Roommates.IsKBlockingPair (midCompGraph r) ((midCompProfile r).rank .midRank)
        (TieProfile.scaleK .midRank (r + 2)) μ
        (Sum.inr (i, t, Sum.inl (Sum.inl ()))) (Sum.inr (i, t, Sum.inr (Sum.inl ()))) := by
      refine ⟨⟨rfl, rfl, trivial⟩, ?_, ?_, ?_⟩
      · rw [hμa]; simp
      · change (midCompProfile r).rankMid2 _ _ + 2 * (r + 2) ≤ (midCompProfile r).rankMid2 _ _
        rw [hμa, midCompProfile_rankMid2_a0_b0, midCompProfile_rankMid2_a0_core]; omega
      · change (midCompProfile r).rankMid2 _ _ + 2 * (r + 2) ≤ (midCompProfile r).rankMid2 _ _
        rw [midCompProfile_rankMid2_b0_a0]; omega
    exact hstab _ _ hblk
  -- Step 2: Every core `i` is matched to a core (or itself), so by oddness of 3 some core `i` is fixed.
  have hcore_in : ∀ i : Fin 3, ∃ j : Fin 3, μ.val (Sum.inl i) = Sum.inl j := by
    intro i
    rcases hacc (Sum.inl i) with hf | ha
    · exact ⟨i, hf⟩
    · cases h2 : μ.val (Sum.inl i) with
      | inl j => exact ⟨j, rfl⟩
      | inr q =>
        rcases q with ⟨j, t, (⟨⟩ | ℓ) | (⟨⟩ | ℓ)⟩
        · rw [h2] at ha; have hij : i = j := ha; subst hij; exact False.elim (hcore_not_root i t h2)
        · rw [h2] at ha; exact False.elim ha
        · rw [h2] at ha; exact False.elim ha
        · rw [h2] at ha; exact False.elim ha
  have hex_fix : ∃ i : Fin 3, μ.val (Sum.inl i) = Sum.inl i := by
    obtain ⟨j0, h0⟩ := hcore_in 0
    obtain ⟨j1, h1⟩ := hcore_in 1
    obtain ⟨j2, h2⟩ := hcore_in 2
    by_cases hj00 : j0 = 0
    · exact ⟨0, hj00 ▸ h0⟩
    · by_cases hj01 : j0 = 1
      · rw [hj01] at h0
        have h10 : μ.val (Sum.inl 1) = Sum.inl 0 := by rw [← h0, μ.2]
        have hj2 : j2 = 2 := by
          have hne0 : j2 ≠ 0 := by intro h; rw [h] at h2; have := congrArg μ.val h2; rw [μ.2, h0] at this; cases this
          have hne1 : j2 ≠ 1 := by intro h; rw [h] at h2; have := congrArg μ.val h2; rw [μ.2, h10] at this; cases this
          omega
        exact ⟨2, hj2 ▸ h2⟩
      · have hj02 : j0 = 2 := by omega
        rw [hj02] at h0
        have h20 : μ.val (Sum.inl 2) = Sum.inl 0 := by rw [← h0, μ.2]
        have hj1 : j1 = 1 := by
          have hne0 : j1 ≠ 0 := by intro h; rw [h] at h1; have := congrArg μ.val h1; rw [μ.2, h0] at this; cases this
          have hne2 : j1 ≠ 2 := by intro h; rw [h] at h1; have := congrArg μ.val h1; rw [μ.2, h20] at this; cases this
          omega
        exact ⟨1, hj1 ▸ h1⟩
  obtain ⟨i, hi_fix⟩ := hex_fix
  let j : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hji_ne : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
  have hi_succ_j : i.val = (j.val + 1) % 3 := by dsimp [j]; omega
  have hj_prev_i : j.val = (i.val + 2) % 3 := rfl
  obtain ⟨k, hjk⟩ := hcore_in j
  have hk_ne_i : k ≠ i := by
    intro hki; rw [hki] at hjk
    have := congrArg μ.val hjk; rw [μ.2, hi_fix] at this; exact hji_ne (Sum.inl.inj this)
  have hj_ge : 2 * r + 6 ≤ (midCompProfile r).rankMid2 (Sum.inl j) (μ.val (Sum.inl j)) := by
    rw [hjk]
    by_cases hkj : k = j
    · subst hkj; rw [TieProfile.rankMid2_self, midCompGraph_degree_core]; omega
    · have hk_prev : k.val = (j.val + 2) % 3 := by
        have h1 : k.val ≠ i.val := fun h ↦ hk_ne_i (Fin.ext h)
        have h2 : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
        dsimp [j] at h2 ⊢; omega
      rw [midCompProfile_rankMid2_core_prev r j k hk_prev]
  have hblk : Roommates.IsKBlockingPair (midCompGraph r) ((midCompProfile r).rank .midRank)
      (TieProfile.scaleK .midRank (r + 2)) μ (Sum.inl j) (Sum.inl i) := by
    refine ⟨hji_ne, ?_, ?_, ?_⟩
    · rw [hjk]; intro h; exact hk_ne_i (Sum.inl.inj h)
    · change (midCompProfile r).rankMid2 _ _ + 2 * (r + 2) ≤ (midCompProfile r).rankMid2 _ _
      rw [midCompProfile_rankMid2_core_succ r j i hi_succ_j]; omega
    · change (midCompProfile r).rankMid2 _ _ + 2 * (r + 2) ≤ (midCompProfile r).rankMid2 _ _
      rw [hi_fix, TieProfile.rankMid2_self, midCompGraph_degree_core,
        midCompProfile_rankMid2_core_prev r i j hj_prev_i]; omega
  exact hstab _ _ hblk

/-- **Theorem T1.19(c) (Unbounded gap `K_ties^midRank - K_ties^comp`):**
For every `r : ℕ`, `tiesGraphThreshold .comp (midCompGraph r) ≤ 2` while
`r + 3 ≤ tiesGraphThreshold .midRank (midCompGraph r)`, giving
`tiesGraphThreshold .comp (midCompGraph r) + (r + 1) ≤ tiesGraphThreshold .midRank (midCompGraph r)`.
At `r = 1` (`123` vertices), `K_ties^comp ≤ 2` and `K_ties^midRank ≥ 4` (gap `≥ 2`). -/
theorem tiesGraphThreshold_midCompGraph_comp_le (r : ℕ) :
    tiesGraphThreshold .comp (midCompGraph r) ≤ 2 :=
  tiesGraphThreshold_le (by omega) (tieGraphBound_midCompGraph_comp r)

theorem tiesGraphThreshold_midCompGraph_midRank_ge (r : ℕ) :
    r + 3 ≤ tiesGraphThreshold .midRank (midCompGraph r) := by
  by_contra hlt
  have hle : tiesGraphThreshold .midRank (midCompGraph r) ≤ r + 2 := by omega
  exact not_tieGraphBound_midCompGraph_midRank r
    ((tiesGraphThreshold_spec .midRank (midCompGraph r)).2.of_le hle)

theorem tiesGraphThreshold_midCompGraph_gap (r : ℕ) :
    tiesGraphThreshold .comp (midCompGraph r) + (r + 1) ≤
    tiesGraphThreshold .midRank (midCompGraph r) := by
  have h1 := tiesGraphThreshold_midCompGraph_comp_le r
  have h2 := tiesGraphThreshold_midCompGraph_midRank_ge r
  omega

/-- For every `M : ℕ`, there exists a finite graph `G` with
`tiesGraphThreshold .comp G + M ≤ tiesGraphThreshold .midRank G`
(refuting any uniform upper bound on `K_ties^midRank - K_ties^comp`). -/
theorem forall_exists_tiesGraphThreshold_midRank_comp_gap (M : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
      tiesGraphThreshold .comp G + M ≤ tiesGraphThreshold .midRank G := by
  refine ⟨MidCompV M, inferInstance, midCompGraph M, inferInstance, ?_⟩
  have h := tiesGraphThreshold_midCompGraph_gap M
  omega

end MidGtCompUnbounded

end Roommates.Ties
